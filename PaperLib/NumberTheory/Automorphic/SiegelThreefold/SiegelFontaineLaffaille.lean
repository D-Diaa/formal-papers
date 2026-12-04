/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import PaperLib.NumberTheory.Automorphic.CrysSpinWeight4
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.BlochKatoSelmer
public import PaperLib.NumberTheory.Automorphic.SymplecticGsp4.SiegelBorelContraction
public import PaperLib.NumberTheory.GaloisDeformation.FontaineLaffLift
public import PaperLib.NumberTheory.GaloisDeformation.SmoothCrystLocal
public import TauCeti.RingTheory.Deformation.ArtinLocalAlg

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Fontaine--Laffaille Symplectic Local Deformation Ring for $\mathrm{GSp}(4)$

Formalizes rank-$4$ symplectic Fontaine--Laffaille filtered $\varphi$-modules, exact symplectic
duality and Hodge filtration dimensions on $\mathfrak{sp}_4$, the local Bloch--Kato tangent
dimension identity, and formal smoothness of the fixed-similitude crystalline symplectic framed
deformation ring $R_v^{\square, \mathrm{crys}, \nu}$ over $\mathcal{O}$ under standard Lean axioms:

1. **Symplectic Fontaine--Laffaille Modules**: `IsRegularSiegelFLRange`, `SymplecticFLModule`,
   `IsSymplecticFontaineLaffaille`, strong divisibility, Lagrangian self-duality
   $(\mathrm{Fil}^i)^\perp = \mathrm{Fil}^{k_1 + k_2 - 2 - i}$, and multiplicity-$1$ graded pieces.
2. **$\mathfrak{sp}_4$ Duality & Hodge Filtration**: `sp4CoordEquiv`, `sp4TraceForm`,
   `sp4SelfDualEquiv`, `sp4AdjointFil`, `sp4Borel`, `sp4BorelNilradical`, proving
   $\dim \mathrm{Fil}^0 = 6$, $\dim(\mathfrak{sp}_4 / \mathrm{Fil}^0) = 4 = \dim(\mathrm{Sp}_4/B)$,
   and $(\mathrm{Fil}^r)^\perp = \mathrm{Fil}^{1 - r}$.
3. **Local Bloch--Kato & Smooth Framed Ring**: `sp4FLDiff`, `sp4FramedFLDiff`,
   $\dim_k H^1_f = \dim_k H^0 + 4$, $\dim_k T_v^{\square, \mathrm{crys}, \nu} = 14$, Cayley--Hensel
   symplectic lifting, smoothness of `sympFramedCrystLiftFunctor`, and relative dimension $14$.
4. **Weight-$(6, 3)$, $\ell = 11$ Ground Realization & Sharpness**: `groundSympFLWeight63`
   ($H^0 = 0$, $\dim H^1_f = 4$, $\dim T_v^{\square} = 14$) and sharpness counterexamples.

## References

* J.-M. Fontaine and G. Laffaille, Ann. Sci. Éc. Norm. Supér. (4) **15** (1982), 547--608.
* S. Bloch and K. Kato, Prog. Math. **86**, Birkhäuser, 1990, pp. 333--400.
* A. Genestier and J. Tilouine, *Astérisque* **302** (2005), 177--290.
* L. Clozel, M. Harris, and R. Taylor, Publ. Math. IHÉS **108** (2008), 1--181, §2.4.1.
* G. Boxer, F. Calegari, T. Gee, and V. Pilloni, Publ. Math. IHÉS **134** (2021), 153--501, §7.2.
-/

public section

noncomputable section

universe u v

open CategoryTheory IsLocalRing Matrix Module TauCeti.Deformation
open LinearMap (BilinForm)
open NumberTheory.Automorphic.CrysSpinWeight4
open NumberTheory.GaloisDeformation.FontaineLaffLift
open NumberTheory.GaloisDeformation.SmoothCrystLocal
open PaperLib.NumberTheory.Automorphic.SiegelThreefold.BlochKatoSelmer
open PaperLib.NumberTheory.Automorphic.SymplecticGsp4.SiegelBorelContraction
open PaperLib.NumberTheory.Automorphic.SymplecticGsp4.SymplecticSpinorCharpoly
open scoped BigOperators Matrix

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelFontaineLaffaille

private theorem forall_fin4 {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i : Fin 4, P i
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2 | ⟨3, _⟩ => h3

private theorem symplecticJ4_entries (R : Type*) [CommRing R] :
    (symplecticJ4 R 0 0 = 0 ∧ symplecticJ4 R 0 1 = 0 ∧
      symplecticJ4 R 0 2 = 0 ∧ symplecticJ4 R 0 3 = 1) ∧
    (symplecticJ4 R 1 0 = 0 ∧ symplecticJ4 R 1 1 = 0 ∧
      symplecticJ4 R 1 2 = 1 ∧ symplecticJ4 R 1 3 = 0) ∧
    (symplecticJ4 R 2 0 = 0 ∧ symplecticJ4 R 2 1 = -1 ∧
      symplecticJ4 R 2 2 = 0 ∧ symplecticJ4 R 2 3 = 0) ∧
    (symplecticJ4 R 3 0 = -1 ∧ symplecticJ4 R 3 1 = 0 ∧
      symplecticJ4 R 3 2 = 0 ∧ symplecticJ4 R 3 3 = 0) :=
  ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩

private theorem symplecticJ4_mul_apply {R : Type*} [CommRing R] (X : Matrix (Fin 4) (Fin 4) R) :
    (∀ j, (symplecticJ4 R * X) 0 j = X 3 j) ∧ (∀ j, (symplecticJ4 R * X) 1 j = X 2 j) ∧
    (∀ j, (symplecticJ4 R * X) 2 j = -X 1 j) ∧ (∀ j, (symplecticJ4 R * X) 3 j = -X 0 j) := by
  rcases symplecticJ4_entries R with ⟨⟨e00, e01, e02, e03⟩, ⟨e10, e11, e12, e13⟩,
    ⟨e20, e21, e22, e23⟩, ⟨e30, e31, e32, e33⟩⟩
  refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩ <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_four, e00, e01, e02, e03, e10, e11, e12, e13,
      e20, e21, e22, e23, e30, e31, e32, e33] <;> ring

private theorem mul_symplecticJ4_apply {R : Type*} [CommRing R] (X : Matrix (Fin 4) (Fin 4) R) :
    (∀ i, (X * symplecticJ4 R) i 0 = -X i 3) ∧ (∀ i, (X * symplecticJ4 R) i 1 = -X i 2) ∧
    (∀ i, (X * symplecticJ4 R) i 2 = X i 1) ∧ (∀ i, (X * symplecticJ4 R) i 3 = X i 0) := by
  rcases symplecticJ4_entries R with ⟨⟨e00, e01, e02, e03⟩, ⟨e10, e11, e12, e13⟩,
    ⟨e20, e21, e22, e23⟩, ⟨e30, e31, e32, e33⟩⟩
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩ <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_four, e00, e01, e02, e03, e10, e11, e12, e13,
      e20, e21, e22, e23, e30, e31, e32, e33] <;> ring

private theorem symplecticJ4_transpose (R : Type*) [CommRing R] :
    (symplecticJ4 R).transpose = -symplecticJ4 R := by
  rcases symplecticJ4_entries R with ⟨⟨e00, e01, e02, e03⟩, ⟨e10, e11, e12, e13⟩,
    ⟨e20, e21, e22, e23⟩, ⟨e30, e31, e32, e33⟩⟩
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.transpose_apply, Matrix.neg_apply, e00, e01, e02, e03, e10, e11, e12, e13,
      e20, e21, e22, e23, e30, e31, e32, e33]

private theorem symplecticJ4_mul_self (R : Type*) [CommRing R] :
    symplecticJ4 R * symplecticJ4 R = -(1 : Matrix (Fin 4) (Fin 4) R) := by
  have hj := symplecticJ4_mul_apply (symplecticJ4 R)
  rcases symplecticJ4_entries R with ⟨⟨e00, e01, e02, e03⟩, ⟨e10, e11, e12, e13⟩,
    ⟨e20, e21, e22, e23⟩, ⟨e30, e31, e32, e33⟩⟩
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [hj.1, hj.2.1, hj.2.2.1, hj.2.2.2, e00, e01, e02, e03, e10, e11, e12, e13,
      e20, e21, e22, e23, e30, e31, e32, e33]

private theorem map_symplecticJ4 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    f.mapMatrix (symplecticJ4 R) = symplecticJ4 S := by
  rcases symplecticJ4_entries R with ⟨⟨e00, e01, e02, e03⟩, ⟨e10, e11, e12, e13⟩,
    ⟨e20, e21, e22, e23⟩, ⟨e30, e31, e32, e33⟩⟩
  rcases symplecticJ4_entries S with ⟨⟨f00, f01, f02, f03⟩, ⟨f10, f11, f12, f13⟩,
    ⟨f20, f21, f22, f23⟩, ⟨f30, f31, f32, f33⟩⟩
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [RingHom.mapMatrix_apply, Matrix.map_apply, e00, e01, e02, e03, e10, e11, e12, e13,
      e20, e21, e22, e23, e30, e31, e32, e33, f00, f01, f02, f03, f10, f11, f12, f13,
      f20, f21, f22, f23, f30, f31, f32, f33]

private theorem map_symplecticSimilitude4 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {M : Matrix (Fin 4) (Fin 4) R} {μ : R} (hM : IsSymplecticSimilitude4 M μ) :
    IsSymplecticSimilitude4 (f.mapMatrix M) (f μ) := by
  have hsim := congrArg f.mapMatrix hM
  have htr : f.mapMatrix M.transpose = (f.mapMatrix M).transpose := by
    ext a b; simp [RingHom.mapMatrix_apply]
  have hsm : f.mapMatrix (μ • symplecticJ4 R) = f μ • symplecticJ4 S := by
    rw [← map_symplecticJ4 f]
    ext a b; simp [RingHom.mapMatrix_apply, Matrix.smul_apply, smul_eq_mul, map_mul]
  rw [map_mul, map_mul, htr, map_symplecticJ4, hsm] at hsim
  exact hsim

/-! ### 1. Regular-Weight Symplectic Fontaine--Laffaille Filtered $\varphi$-Modules -/

section SymplecticFontaineLaffailleModules

/-- Integer-valued tuple of spinor Hodge--Tate weights `(0, k₂ - 2, k₁ - 1, k₁ + k₂ - 3)`
associated with a genus-$2$ Siegel weight `w = (k₁, k₂)`. -/
@[expose]
def siegelWeightInt (w : SiegelWeight) : Fin 4 → ℤ :=
  fun i ↦ (spinHodge w i : ℤ)

/-- Zeroth spinor Hodge--Tate weight equals `0`. -/
@[simp] theorem siegelWeightInt_zero (w : SiegelWeight) : siegelWeightInt w 0 = 0 := rfl

/-- First spinor Hodge--Tate weight equals `w.k2 - 2`. -/
@[simp] theorem siegelWeightInt_one (w : SiegelWeight) :
    siegelWeightInt w 1 = ((w.k2 - 2 : ℕ) : ℤ) := rfl

/-- Second spinor Hodge--Tate weight equals `w.k1 - 1`. -/
@[simp] theorem siegelWeightInt_two (w : SiegelWeight) :
    siegelWeightInt w 2 = ((w.k1 - 1 : ℕ) : ℤ) := rfl

/-- Third spinor Hodge--Tate weight equals `w.k1 + w.k2 - 3`. -/
@[simp] theorem siegelWeightInt_three (w : SiegelWeight) :
    siegelWeightInt w 3 = ((w.k1 + w.k2 - 3 : ℕ) : ℤ) := rfl

/-- **Regular Symplectic Fontaine--Laffaille Weight Range** for general Siegel weight
`w = (k₁, k₂)` and prime `ℓ`: `3 ≤ k₂ ≤ k₁`, `3 ≤ ℓ`, and `k₁ + k₂ - 3 < ℓ - 1`. -/
@[expose]
def IsRegularSiegelFLRange (w : SiegelWeight) (ℓ : ℕ) : Prop :=
  IsRegularWt w ∧ 3 ≤ ℓ ∧ w.k1 + w.k2 - 3 < ℓ - 1

/-- Exact arithmetic and `SmoothCrystLocal.IsStrictlyOrderedFLWeight` characterization of
`IsRegularSiegelFLRange w ℓ`, together with symplectic weight duality
`w_i + w_{3 - i} = k₁ + k₂ - 3`. -/
theorem isRegularSiegelFLRange_iff (w : SiegelWeight) (ℓ : ℕ) :
    (IsRegularSiegelFLRange w ℓ ↔
      3 ≤ w.k2 ∧ w.k2 ≤ w.k1 ∧ w.k1 + w.k2 - 1 ≤ ℓ) ∧
    (IsRegularSiegelFLRange w ℓ ↔
      IsRegularWt w ∧ IsStrictlyOrderedFLWeight ℓ (siegelWeightInt w)) ∧
    (IsRegularWt w →
      ∀ i : Fin 4,
        siegelWeightInt w i + siegelWeightInt w (Fin.rev i) = ((w.k1 + w.k2 - 3 : ℕ) : ℤ)) := by
  have h1 : IsRegularSiegelFLRange w ℓ ↔ 3 ≤ w.k2 ∧ w.k2 ≤ w.k1 ∧ w.k1 + w.k2 - 1 ≤ ℓ := by
    change (3 ≤ w.k2 ∧ w.k2 ≤ w.k1) ∧ 3 ≤ ℓ ∧ w.k1 + w.k2 - 3 < ℓ - 1 ↔ _; omega
  have h2 : IsRegularSiegelFLRange w ℓ ↔
      IsRegularWt w ∧ IsStrictlyOrderedFLWeight ℓ (siegelWeightInt w) :=
    ⟨fun ⟨hreg, hℓ, hlt⟩ ↦ ⟨hreg, isStrictlyOrderedFLWeight_of_endpoints (by omega) hℓ
      (fun _ _ h ↦ Nat.cast_lt.mpr (spinHodge_strictMono hreg h))
      (by change siegelWeightInt w 3 - siegelWeightInt w 0 ≤ (ℓ : ℤ) - 2
          rw [siegelWeightInt_three, siegelWeightInt_zero]; omega)⟩,
     fun ⟨hreg, _, hℓ, hdiff⟩ ↦ by
      have h03 := hdiff 0 3; rw [siegelWeightInt_three, siegelWeightInt_zero] at h03
      exact ⟨hreg, hℓ, by omega⟩⟩
  have h3 : IsRegularWt w → ∀ i : Fin 4,
      siegelWeightInt w i + siegelWeightInt w (Fin.rev i) = ((w.k1 + w.k2 - 3 : ℕ) : ℤ) :=
    fun hreg i ↦ by
      have hk2 : 2 ≤ w.k2 := by have := hreg.1; omega
      change (spinHodge w i : ℤ) + (spinHodge w (Fin.rev i) : ℤ) = ((motivicWt w : ℕ) : ℤ)
      exact_mod_cast (hodge_duality_and_vertices hk2 hreg.2).1 i
  exact ⟨h1, h2, h3⟩

/-- Pure-data carrier for a rank-$4$ symplectic Fontaine--Laffaille filtered $\varphi$-module
over `R` with weight `wt = (k₁, k₂)`, prime `ℓ`, Frobenius `frobMat`, and similitude `μ`. -/
@[ext]
structure SymplecticFLModule (R : Type*) [CommRing R] where
  /-- Cohomological genus-$2$ Siegel weight `w = (k₁, k₂)`. -/
  wt : SiegelWeight
  /-- Unramified prime `ℓ` governing divided Frobenius scaling. -/
  prime : ℕ
  /-- Adapted divided-Frobenius matrix `A ∈ M₄(R)`. -/
  frobMat : Matrix (Fin 4) (Fin 4) R
  /-- Symplectic similitude multiplier `μ ∈ R`. -/
  similitude : R

/-- Associated `FontaineLaffLift.DividedFrobeniusModule` on `Fin 4 → R`. -/
@[expose] def SymplecticFLModule.toDividedFrob {R : Type*} [CommRing R]
    (M : SymplecticFLModule R) : DividedFrobeniusModule R (Fin 4 → R) (RingHom.id R) :=
  adaptedDividedFrobenius R M.prime 0 ((M.wt.k1 + M.wt.k2 - 3 : ℕ) : ℤ)
    (siegelWeightInt M.wt) M.frobMat

/-- Underlying alternating symplectic pairing `ω₄` on `Fin 4 → R` with Gram matrix `J₄`. -/
@[expose] def SymplecticFLModule.pairing {R : Type*} [CommRing R] (_M : SymplecticFLModule R) :
    BilinForm R (Fin 4 → R) := stdSymplecticForm4 R

/-- Matrix-pairing identity `stdSymplecticForm4 R u v = u ⬝ᵥ (symplecticJ4 R *ᵥ v)`. -/
theorem stdSymplecticForm4_eq_dotProduct_symplecticJ4 {R : Type*} [CommRing R]
    (u v : Fin 4 → R) :
    stdSymplecticForm4 R u v = u ⬝ᵥ (symplecticJ4 R *ᵥ v) := by
  rcases symplecticJ4_entries R with ⟨⟨e00, e01, e02, e03⟩, ⟨e10, e11, e12, e13⟩,
    ⟨e20, e21, e22, e23⟩, ⟨e30, e31, e32, e33⟩⟩
  rw [stdSymplecticForm4_apply]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, e00, e01, e02, e03, e10, e11, e12, e13,
    e20, e21, e22, e23, e30, e31, e32, e33]
  ring

/-- Standalone predicate characterizing a strongly divisible symplectic Fontaine--Laffaille module
of regular weight `M.wt` in the short Fontaine--Laffaille range `k₁ + k₂ - 3 < ℓ - 1`. -/
@[expose]
def IsSymplecticFontaineLaffaille {R : Type*} [CommRing R] (M : SymplecticFLModule R) : Prop :=
  IsRegularSiegelFLRange M.wt M.prime ∧
    IsSymplecticSimilitude4 M.frobMat M.similitude ∧
    IsUnit M.similitude

private theorem siegelWeightInt_bounds {w : SiegelWeight} (hreg : IsRegularWt w) :
    ∀ j : Fin 4, (0 : ℤ) ≤ siegelWeightInt w j ∧
      siegelWeightInt w j ≤ ((w.k1 + w.k2 - 3 : ℕ) : ℤ) := by
  have hk2 : 3 ≤ w.k2 := hreg.1
  have hk12 : w.k2 ≤ w.k1 := hreg.2
  exact forall_fin4
    ⟨le_rfl, by simp⟩
    ⟨by simp, by simp; omega⟩
    ⟨by simp, by simp; omega⟩
    ⟨by simp, le_rfl⟩

/-- **Symplectic Fontaine--Laffaille Strong Divisibility, Equivariance, and Lagrangian Filtration
Self-Duality**: for every `M : SymplecticFLModule R` satisfying `IsSymplecticFontaineLaffaille M`:
1. `M.frobMat.det = M.similitude ^ 2` and `IsUnit M.frobMat.det`;
2. `M.toDividedFrob` is short strongly divisible (`FontaineLaffLift.IsShortStronglyDivisible`);
3. `M.pairing` is alternating, nondegenerate, and satisfies Frobenius similitude equivariance
   `ω₄(A u, A v) = μ · ω₄(u, v)`;
4. **Exact Symplectic Filtration Orthogonality**: for every `i : ℤ`,
   `(Fil^i M)⊥ = Fil^{k₁ + k₂ - 2 - i} M`, and in particular the middle step
   `Fil^{k₁ - 1} M` is Lagrangian (`(Fil^{k₁ - 1} M)⊥ = Fil^{k₁ - 1} M`). -/
theorem isSymplecticFontaineLaffaille_strongDiv_and_lagrangian {R : Type*} [CommRing R]
    {M : SymplecticFLModule R} (hM : IsSymplecticFontaineLaffaille M) :
    M.frobMat.det = M.similitude ^ 2 ∧
      IsUnit M.frobMat.det ∧
      IsShortStronglyDivisible M.toDividedFrob ∧
      M.pairing.IsAlt ∧
      M.pairing.Nondegenerate ∧
      (∀ u v : Fin 4 → R,
        M.pairing (M.frobMat *ᵥ u) (M.frobMat *ᵥ v) = M.similitude * M.pairing u v) ∧
      (∀ i : ℤ,
        M.pairing.orthogonal (M.toDividedFrob.toFiltered.fil i) =
          M.toDividedFrob.toFiltered.fil (((M.wt.k1 + M.wt.k2 - 3 : ℕ) : ℤ) + 1 - i)) ∧
      M.pairing.orthogonal (M.toDividedFrob.toFiltered.fil ((M.wt.k1 - 1 : ℕ) : ℤ)) =
        M.toDividedFrob.toFiltered.fil ((M.wt.k1 - 1 : ℕ) : ℤ) := by
  rcases hM with ⟨⟨hreg, hℓ3, hrange⟩, hsim, hμ⟩
  have hdet : M.frobMat.det = M.similitude ^ 2 := det_eq_sq_of_symplecticSimilitude4 M.frobMat hsim
  have hdet_u : IsUnit M.frobMat.det := hdet ▸ hμ.pow 2
  have hab : (0 : ℤ) ≤ ((M.wt.k1 + M.wt.k2 - 3 : ℕ) : ℤ) := Int.natCast_nonneg _
  have hbounds := siegelWeightInt_bounds hreg
  have hSD : IsStronglyDivisible M.toDividedFrob :=
    (isStronglyDivisible_adapted_iff_isUnit_det M.frobMat (by omega) hab hbounds).mpr hdet_u
  have hShort : IsShortFiltered M.prime M.toDividedFrob.toFiltered :=
    ⟨isAdmissibleFiltered_adapted hab hbounds, hℓ3,
      by change ((M.wt.k1 + M.wt.k2 - 3 : ℕ) : ℤ) - 0 ≤ (M.prime : ℤ) - 2; omega⟩
  have halt : M.pairing.IsAlt := fun u ↦ by
    change stdSymplecticForm4 R u u = 0; rw [stdSymplecticForm4_apply]; ring
  have hnd : M.pairing.Nondegenerate := nondegenerate_stdSymplecticForm4 R
  have hequiv : ∀ u v : Fin 4 → R,
      M.pairing (M.frobMat *ᵥ u) (M.frobMat *ᵥ v) = M.similitude * M.pairing u v := fun u v ↦ by
    change stdSymplecticForm4 R (M.frobMat *ᵥ u) (M.frobMat *ᵥ v) =
      M.similitude * stdSymplecticForm4 R u v
    rw [stdSymplecticForm4_eq_dotProduct_symplecticJ4,
      stdSymplecticForm4_eq_dotProduct_symplecticJ4]
    calc (M.frobMat *ᵥ u) ⬝ᵥ (symplecticJ4 R *ᵥ (M.frobMat *ᵥ v))
        = (u ᵥ* M.frobMat.transpose) ⬝ᵥ ((symplecticJ4 R * M.frobMat) *ᵥ v) := by
            rw [Matrix.vecMul_transpose, Matrix.mulVec_mulVec]
      _ = u ⬝ᵥ ((M.frobMat.transpose * symplecticJ4 R * M.frobMat) *ᵥ v) := by
            rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, Matrix.mul_assoc,
              ← Matrix.dotProduct_mulVec]
      _ = u ⬝ᵥ ((M.similitude • symplecticJ4 R) *ᵥ v) := by rw [hsim]
      _ = M.similitude * (u ⬝ᵥ (symplecticJ4 R *ᵥ v)) := by
            rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hdual := (isRegularSiegelFLRange_iff M.wt M.prime).2.2 hreg
  have horth : ∀ i : ℤ,
      M.pairing.orthogonal (M.toDividedFrob.toFiltered.fil i) =
        M.toDividedFrob.toFiltered.fil (((M.wt.k1 + M.wt.k2 - 3 : ℕ) : ℤ) + 1 - i) := fun i ↦ by
    ext v; rw [BilinForm.mem_orthogonal_iff]
    change (∀ u : Fin 4 → R, (∀ j : Fin 4, siegelWeightInt M.wt j < i → u j = 0) →
        stdSymplecticForm4 R u v = 0) ↔
      ∀ j : Fin 4, siegelWeightInt M.wt j < ((M.wt.k1 + M.wt.k2 - 3 : ℕ) : ℤ) + 1 - i → v j = 0
    constructor
    · intro hv j hj
      have hrev_ge : i ≤ siegelWeightInt M.wt (Fin.rev j) := by have := hdual j; omega
      have heval := hv (Pi.single (Fin.rev j) 1) fun r hr ↦
        Pi.single_eq_of_ne (fun heq ↦ by subst heq; omega) _
      fin_cases j <;> simpa [Fin.rev, stdSymplecticForm4_apply, Pi.single_apply] using heval
    · intro hv u hu
      have hterm : ∀ j : Fin 4, u j * v (Fin.rev j) = 0 := fun j ↦ by
        by_cases hlt : siegelWeightInt M.wt j < i
        · rw [hu j hlt, zero_mul]
        · have := hdual j; rw [hv (Fin.rev j) (by omega), mul_zero]
      have h0 : u 0 * v 3 = 0 := hterm 0; have h1 : u 1 * v 2 = 0 := hterm 1
      have h2 : u 2 * v 1 = 0 := hterm 2; have h3 : u 3 * v 0 = 0 := hterm 3
      rw [stdSymplecticForm4_apply, h0, h1, h2, h3]; ring
  have hlag : M.pairing.orthogonal (M.toDividedFrob.toFiltered.fil ((M.wt.k1 - 1 : ℕ) : ℤ)) =
      M.toDividedFrob.toFiltered.fil ((M.wt.k1 - 1 : ℕ) : ℤ) := by
    rw [horth]; ext v
    have hk2 : 3 ≤ M.wt.k2 := hreg.1; have hk12 : M.wt.k2 ≤ M.wt.k1 := hreg.2
    refine forall_congr' (forall_fin4 ?_ ?_ ?_ ?_)
    · simp only [siegelWeightInt_zero]; constructor <;> intro h _hlt <;> exact h (by omega)
    · simp only [siegelWeightInt_one]; constructor <;> intro h _hlt <;> exact h (by omega)
    · simp only [siegelWeightInt_two]; constructor <;> intro h _hlt <;> exact h (by omega)
    · simp only [siegelWeightInt_three]; constructor <;> intro h _hlt <;> exact h (by omega)
  exact ⟨hdet, hdet_u, ⟨hSD, hShort⟩, halt, hnd, hequiv, horth, hlag⟩

/-- Over any field `k`, the four graded Hodge--Tate multiplicities of `M.toDividedFrob` at a
regular weight `w = (k₁, k₂)` are `1` at `{0, k₂ - 2, k₁ - 1, k₁ + k₂ - 3}` and `0` elsewhere,
summing to `4`. -/
theorem symplecticFLModule_hodgeMultiplicity {k : Type*} [Field k] (M : SymplecticFLModule k)
    (hreg : IsRegularWt M.wt) :
    let F := M.toDividedFrob.toFiltered
    (∀ i : ℤ, hodgeMultiplicity F i =
      if i ∈ ({0, ((M.wt.k2 - 2 : ℕ) : ℤ), ((M.wt.k1 - 1 : ℕ) : ℤ),
        ((M.wt.k1 + M.wt.k2 - 3 : ℕ) : ℤ)} : Finset ℤ) then 1 else 0) ∧
    (∑ i ∈ Finset.Icc F.minWeight F.maxWeight, hodgeMultiplicity F i) = 4 := by
  intro F
  have hk2 : 3 ≤ M.wt.k2 := hreg.1
  have hk12 : M.wt.k2 ≤ M.wt.k1 := hreg.2
  have hAdm : IsAdmissibleFiltered F :=
    isAdmissibleFiltered_adapted (Int.natCast_nonneg _) (siegelWeightInt_bounds hreg)
  have hFilDim : ∀ i : ℤ,
      Module.finrank k (F.fil i) =
        (Finset.univ.filter fun j : Fin 4 ↦ i ≤ siegelWeightInt M.wt j).card := fun i ↦ by
    have heq : F.fil i = coordSub k
        (Finset.univ.filter fun j : Fin 4 ↦ i ≤ siegelWeightInt M.wt j) := by
      ext v
      change (∀ j : Fin 4, siegelWeightInt M.wt j < i → v j = 0) ↔
        ∀ j : Fin 4, j ∉ Finset.univ.filter (fun j : Fin 4 ↦ i ≤ siegelWeightInt M.wt j) →
          v j = 0
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
    rw [heq, finrank_coordSub]
  have hMult : ∀ i : ℤ, hodgeMultiplicity F i =
      Module.finrank k (F.fil i) - Module.finrank k (F.fil (i + 1)) := fun i ↦ by
    let e : F.fil (i + 1) ≃ₗ[k] grSubmodule F i := LinearEquiv.ofBijective
      { toFun := fun x ↦ ⟨⟨x.1, hAdm.2.1 i x.2⟩, x.2⟩
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      ⟨fun _ _ h ↦ Subtype.ext (congrArg (fun z : grSubmodule F i ↦ z.1.1) h),
        fun z ↦ ⟨⟨z.1.1, z.2⟩, rfl⟩⟩
    have hq := Submodule.finrank_quotient_add_finrank (grSubmodule F i)
    rw [← e.finrank_eq] at hq
    change Module.finrank k (F.fil i ⧸ grSubmodule F i) = _; omega
  have hCard : ∀ t : ℤ,
      (Finset.univ.filter fun j : Fin 4 ↦ t ≤ siegelWeightInt M.wt j).card =
        if t ≤ 0 then 4 else if t ≤ ((M.wt.k2 - 2 : ℕ) : ℤ) then 3
        else if t ≤ ((M.wt.k1 - 1 : ℕ) : ℤ) then 2
        else if t ≤ ((M.wt.k1 + M.wt.k2 - 3 : ℕ) : ℤ) then 1 else 0 := fun t ↦ by
    rw [Finset.card_filter, Fin.sum_univ_four]
    simp only [siegelWeightInt_zero, siegelWeightInt_one, siegelWeightInt_two,
      siegelWeightInt_three]
    by_cases h0 : t ≤ 0 <;> by_cases h1 : t ≤ ((M.wt.k2 - 2 : ℕ) : ℤ) <;>
      by_cases h2 : t ≤ ((M.wt.k1 - 1 : ℕ) : ℤ) <;>
      by_cases h3 : t ≤ ((M.wt.k1 + M.wt.k2 - 3 : ℕ) : ℤ) <;> simp [h0, h1, h2, h3] <;> omega
  refine ⟨fun i ↦ ?_, (sum_hodgeMultiplicity_eq_finrank hAdm).trans (Module.finrank_fin_fun k)⟩
  rw [hMult i, hFilDim i, hFilDim (i + 1), hCard i, hCard (i + 1)]
  simp only [Finset.mem_insert, Finset.mem_singleton]; split_ifs <;> omega

end SymplecticFontaineLaffailleModules

/-! ### 2. Symplectic Lie Algebra $\mathfrak{sp}_4$ Duality and Regular Hodge Filtration Steps -/

section Sp4DualityAndHodgeFiltration

private def sp4MatOf {R : Type*} [CommRing R] (v : Fin 10 → R) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of ![![-v 3, -v 6, -v 8, -v 9], ![-v 2, -v 5, -v 7, -v 8],
              ![ v 1,  v 4,  v 5,  v 6], ![ v 0,  v 1,  v 2,  v 3]]

private def sp4CoordOf {R : Type*} [CommRing R] (X : Matrix (Fin 4) (Fin 4) R) : Fin 10 → R :=
  ![X 3 0, X 3 1, X 3 2, X 3 3, X 2 1, X 2 2, X 2 3, -X 1 2, -X 1 3, -X 0 3]

private theorem sp4MatOf_mem {R : Type*} [CommRing R] (v : Fin 10 → R) :
    sp4MatOf v ∈ sp4LieSubmodule R := by
  rcases symplecticJ4_entries R with ⟨⟨e00, e01, e02, e03⟩, ⟨e10, e11, e12, e13⟩,
    ⟨e20, e21, e22, e23⟩, ⟨e30, e31, e32, e33⟩⟩
  change (sp4MatOf v).transpose * symplecticJ4 R + symplecticJ4 R * sp4MatOf v = 0
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [sp4MatOf, Matrix.mul_apply, Fin.sum_univ_four,
      e00, e01, e02, e03, e10, e11, e12, e13, e20, e21, e22, e23, e30, e31, e32, e33]

/-- Explicit $R$-linear coordinate isomorphism `(Fin 10 → R) ≃ₗ[R] sp4LieSubmodule R` for the
anti-diagonal symplectic form `symplecticJ4 R`. -/
def sp4CoordEquiv (R : Type*) [CommRing R] : (Fin 10 → R) ≃ₗ[R] sp4LieSubmodule R where
  toFun v := ⟨sp4MatOf v, sp4MatOf_mem v⟩
  invFun X := sp4CoordOf X.1
  map_add' u v := Subtype.ext <| by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sp4MatOf]; all_goals ring
  map_smul' r v := Subtype.ext <| by ext i j; fin_cases i <;> fin_cases j <;> simp [sp4MatOf]
  left_inv v := by ext i; fin_cases i <;> simp [sp4CoordOf, sp4MatOf]
  right_inv X := by
    have hL := mul_symplecticJ4_apply X.1.transpose; have hR := symplecticJ4_mul_apply X.1
    have hE : ∀ i j : Fin 4, (X.1.transpose * symplecticJ4 R) i j +
        (symplecticJ4 R * X.1) i j = 0 := fun i j ↦ congrFun (congrFun X.2 i) j
    have h01 : -X.1 2 0 + X.1 3 1 = 0 := by simpa [hL.2.1, hR.1] using hE 0 1
    have h02 : X.1 1 0 + X.1 3 2 = 0 := by simpa [hL.2.2.1, hR.1] using hE 0 2
    have h03 : X.1 0 0 + X.1 3 3 = 0 := by simpa [hL.2.2.2, hR.1] using hE 0 3
    have h12 : X.1 1 1 + X.1 2 2 = 0 := by simpa [hL.2.2.1, hR.2.1] using hE 1 2
    have h13 : X.1 0 1 + X.1 2 3 = 0 := by simpa [hL.2.2.2, hR.2.1] using hE 1 3
    have h23 : X.1 0 2 + -X.1 1 3 = 0 := by simpa [hL.2.2.2, hR.2.2.1] using hE 2 3
    apply Subtype.ext; ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [sp4MatOf, sp4CoordOf, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Fin.mk_one, Fin.zero_eta, Fin.reduceFinMk, Fin.isValue, neg_neg]
    · exact (eq_neg_of_add_eq_zero_left h03).symm
    · exact (eq_neg_of_add_eq_zero_left h13).symm
    · exact (eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h23)).symm
    · exact (eq_neg_of_add_eq_zero_left h02).symm
    · exact (eq_neg_of_add_eq_zero_left h12).symm
    · exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg, add_comm] using h01)

/-- Matrix formula for `sp4CoordEquiv R v`. -/
@[simp]
theorem sp4CoordEquiv_apply_val (R : Type*) [CommRing R] (v : Fin 10 → R) :
    (sp4CoordEquiv R v : Matrix (Fin 4) (Fin 4) R) =
      Matrix.of ![![-v 3, -v 6, -v 8, -v 9], ![-v 2, -v 5, -v 7, -v 8],
                  ![ v 1,  v 4,  v 5,  v 6], ![ v 0,  v 1,  v 2,  v 3]] := by rfl

/-- Coordinate-mask finrank formula for coordinate-aligned subspaces of `sp4LieSubmodule K`. -/
theorem finrank_sp4Submodule_of_coordMask {K : Type*} [Field K]
    (W : Submodule K (sp4LieSubmodule K)) (s : Finset (Fin 10))
    (hmask : ∀ v : Fin 10 → K,
      sp4CoordEquiv K v ∈ W ↔ ∀ i : Fin 10, i ∉ s → v i = 0) :
    Module.finrank K W = s.card := by
  let mkFun : (s → K) → (Fin 10 → K) := fun f i ↦ if hi : i ∈ s then f ⟨i, hi⟩ else 0
  let e : (s → K) ≃ₗ[K] W :=
    { toFun := fun f ↦
        ⟨sp4CoordEquiv K (mkFun f), (hmask _).mpr fun i hi ↦ dite_eq_right hi⟩
      invFun := fun X j ↦ (sp4CoordEquiv K).symm X.1 j.1
      map_add' := fun f g ↦ Subtype.ext <| by
        change sp4CoordEquiv K (mkFun (f + g)) = sp4CoordEquiv K (mkFun f) +
          sp4CoordEquiv K (mkFun g)
        rw [← map_add]; congr 1; ext i; by_cases hi : i ∈ s <;> simp [mkFun, hi]
      map_smul' := fun c f ↦ Subtype.ext <| by
        change sp4CoordEquiv K (mkFun (c • f)) = c • sp4CoordEquiv K (mkFun f)
        rw [← map_smul]; congr 1; ext i; by_cases hi : i ∈ s <;> simp [mkFun, hi]
      left_inv := fun f ↦ funext fun ⟨j, hj⟩ ↦ by simp [mkFun, hj]
      right_inv := fun ⟨X, hX⟩ ↦ Subtype.ext <| by
        have hv : ∀ i, i ∉ s → (sp4CoordEquiv K).symm X i = 0 :=
          (hmask _).mp (by simpa using hX)
        change sp4CoordEquiv K (mkFun fun j ↦ (sp4CoordEquiv K).symm X j.1) = X
        have hfun : mkFun (fun j ↦ (sp4CoordEquiv K).symm X j.1) = (sp4CoordEquiv K).symm X :=
          funext fun i ↦ by by_cases hi : i ∈ s <;> simp [mkFun, hi, hv]
        rw [hfun, LinearEquiv.apply_symm_apply] }
  rw [e.symm.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

/-- Adjoint-invariant symmetric trace bilinear form `(X, Y) ↦ Tr(X Y)` on `sp4LieSubmodule R`. -/
@[expose]
def sp4TraceForm (R : Type*) [CommRing R] : BilinForm R (sp4LieSubmodule R) :=
  LinearMap.mk₂ R (fun X Y ↦ (X.1 * Y.1).trace)
    (fun _ _ _ ↦ by rw [Submodule.coe_add, Matrix.add_mul, Matrix.trace_add])
    (fun _ _ _ ↦ by rw [SetLike.val_smul, Matrix.smul_mul, Matrix.trace_smul])
    (fun _ _ _ ↦ by rw [Submodule.coe_add, Matrix.mul_add, Matrix.trace_add])
    (fun _ _ _ ↦ by rw [SetLike.val_smul, Matrix.mul_smul, Matrix.trace_smul])

/-- Evaluation formula for `sp4TraceForm`. -/
@[simp]
theorem sp4TraceForm_apply {R : Type*} [CommRing R] (X Y : sp4LieSubmodule R) :
    sp4TraceForm R X Y = (X.1 * Y.1).trace := rfl

/-- Explicit quadratic coordinate expansion of `sp4TraceForm R` under `sp4CoordEquiv R`. -/
theorem sp4TraceForm_coordEquiv (R : Type*) [CommRing R] (v w : Fin 10 → R) :
    sp4TraceForm R (sp4CoordEquiv R v) (sp4CoordEquiv R w) =
      -(v 0 * w 9) - 2 * (v 1 * w 8) + 2 * (v 2 * w 6) + 2 * (v 3 * w 3) -
        v 4 * w 7 + 2 * (v 5 * w 5) + 2 * (v 6 * w 2) - v 7 * w 4 -
        2 * (v 8 * w 1) - v 9 * w 0 := by
  rw [sp4TraceForm_apply, sp4CoordEquiv_apply_val, sp4CoordEquiv_apply_val]
  rw [Matrix.trace, Fin.sum_univ_four]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_four]
  change (-v 3 * -w 3 + -v 6 * -w 2 + -v 8 * w 1 + -v 9 * w 0) +
      (-v 2 * -w 6 + -v 5 * -w 5 + -v 7 * w 4 + -v 8 * w 1) +
      (v 1 * -w 8 + v 4 * -w 7 + v 5 * w 5 + v 6 * w 2) +
      (v 0 * -w 9 + v 1 * -w 8 + v 2 * w 6 + v 3 * w 3) = _
  ring

/-- Canonical self-duality isomorphism
`sp4LieSubmodule K ≃ₗ[K] Module.Dual K (sp4LieSubmodule K)` induced by `sp4TraceForm K`
when `2 ≠ 0`. -/
def sp4SelfDualEquiv (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) :
    sp4LieSubmodule K ≃ₗ[K] Module.Dual K (sp4LieSubmodule K) :=
  have hinj : Function.Injective (sp4TraceForm K) := by
    rw [injective_iff_map_eq_zero]
    intro X hX
    apply Subtype.ext
    exact eq_zero_of_sp4_trace_zero h2 X.2 fun Y hY ↦ LinearMap.congr_fun hX ⟨Y, hY⟩
  have _ : Module.Finite K (sp4LieSubmodule K) := Module.Finite.equiv (sp4CoordEquiv K)
  have hrank : Module.finrank K (sp4LieSubmodule K) =
      Module.finrank K (Module.Dual K (sp4LieSubmodule K)) :=
    (Subspace.dual_finrank_eq (K := K) (V := sp4LieSubmodule K)).symm
  LinearEquiv.ofBijective (sp4TraceForm K)
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).mp hinj⟩

/-- Every matrix in `sp4LieSubmodule R` has trace zero, and `sp4LieSubmodule R` is closed under
matrix commutators `[X, Y] = X Y - Y X`. -/
theorem sp4_trace_zero_and_commutator_mem {R : Type*} [CommRing R]
    {X Y : Matrix (Fin 4) (Fin 4) R} (hX : X ∈ sp4LieSubmodule R) (hY : Y ∈ sp4LieSubmodule R) :
    X.trace = 0 ∧ X * Y - Y * X ∈ sp4LieSubmodule R := by
  have htr : X.trace = 0 := by
    let v := (sp4CoordEquiv R).symm ⟨X, hX⟩
    have hv : (sp4CoordEquiv R v : Matrix (Fin 4) (Fin 4) R) = X :=
      congrArg Subtype.val ((sp4CoordEquiv R).apply_symm_apply ⟨X, hX⟩)
    rw [← hv, sp4CoordEquiv_apply_val, Matrix.trace, Fin.sum_univ_four]
    change -v 3 + -v 5 + v 5 + v 3 = 0
    ring
  have hcomm : X * Y - Y * X ∈ sp4LieSubmodule R := by
    change (X * Y - Y * X).transpose * symplecticJ4 R + symplecticJ4 R * (X * Y - Y * X) = 0
    have hX' : X.transpose * symplecticJ4 R = -(symplecticJ4 R * X) := eq_neg_of_add_eq_zero_left hX
    have hY' : Y.transpose * symplecticJ4 R = -(symplecticJ4 R * Y) := eq_neg_of_add_eq_zero_left hY
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.mul_assoc, Matrix.mul_assoc, hX', hY', Matrix.mul_neg, Matrix.mul_neg,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, hY', hX', Matrix.neg_mul, Matrix.neg_mul,
      neg_neg, neg_neg, Matrix.mul_assoc, Matrix.mul_assoc]
    abel
  exact ⟨htr, hcomm⟩

/-- Symplectic conjugation preserves `sp4LieSubmodule R` for every unit-similitude matrix
`M ∈ GSp₄(R)`. -/
theorem conj_mem_sp4LieSubmodule {R : Type*} [CommRing R]
    {M : Matrix.GeneralLinearGroup (Fin 4) R} {μ : R}
    (hM : IsSymplecticSimilitude4 (M : Matrix (Fin 4) (Fin 4) R) μ)
    {X : Matrix (Fin 4) (Fin 4) R} (hX : X ∈ sp4LieSubmodule R) :
    (M : Matrix (Fin 4) (Fin 4) R) * X * (↑M⁻¹ : Matrix (Fin 4) (Fin 4) R) ∈
      sp4LieSubmodule R := by
  let Minv : Matrix (Fin 4) (Fin 4) R := ↑M⁻¹
  change (M.1 * X * Minv).transpose * symplecticJ4 R + symplecticJ4 R * (M.1 * X * Minv) = 0
  have hMM : Minv * M.1 = 1 := Units.inv_mul M; have hMM' : M.1 * Minv = 1 := Units.mul_inv M
  have hMt : M.1.transpose * Minv.transpose = 1 := by
    rw [← Matrix.transpose_mul, hMM, Matrix.transpose_one]
  have hMt' : Minv.transpose * M.1.transpose = 1 := by
    rw [← Matrix.transpose_mul, hMM', Matrix.transpose_one]
  have hmul : M.1.transpose * ((M.1 * X * Minv).transpose * symplecticJ4 R +
      symplecticJ4 R * (M.1 * X * Minv)) * M.1 = 0 := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.transpose_mul, Matrix.transpose_mul]
    have h1 : M.1.transpose * (Minv.transpose * (X.transpose * M.1.transpose) * symplecticJ4 R) *
        M.1 = μ • (X.transpose * symplecticJ4 R) := by
      calc _ = (M.1.transpose * Minv.transpose) * X.transpose *
                (M.1.transpose * symplecticJ4 R * M.1) := by simp only [Matrix.mul_assoc]
        _ = μ • (X.transpose * symplecticJ4 R) := by rw [hMt, Matrix.one_mul, hM, Matrix.mul_smul]
    have h2 : M.1.transpose * (symplecticJ4 R * (M.1 * X * Minv)) * M.1 =
        μ • (symplecticJ4 R * X) := by
      calc _ = (M.1.transpose * symplecticJ4 R * M.1) * X * (Minv * M.1) := by
                simp only [Matrix.mul_assoc]
        _ = μ • (symplecticJ4 R * X) := by rw [hM, hMM, Matrix.mul_one, Matrix.smul_mul]
    rw [h1, h2, ← smul_add, hX, smul_zero]
  have h3 := congrArg (fun A ↦ Minv.transpose * A * Minv) hmul
  rw [Matrix.mul_zero, Matrix.zero_mul] at h3
  calc (M.1 * X * Minv).transpose * symplecticJ4 R + symplecticJ4 R * (M.1 * X * Minv)
      = (Minv.transpose * M.1.transpose) * ((M.1 * X * Minv).transpose * symplecticJ4 R +
          symplecticJ4 R * (M.1 * X * Minv)) * (M.1 * Minv) := by
          rw [hMt', hMM', Matrix.one_mul, Matrix.mul_one]
    _ = 0 := by simpa only [Matrix.mul_assoc] using h3

/-- **Exact Symplectic Duality on $\mathfrak{sp}_4$ ($\dim = 10$)**: over any field `K` with
`2 ≠ 0`, `sp4LieSubmodule K` has dimension `10`, and `sp4TraceForm K` is symmetric,
$\mathrm{GSp}_4$-conjugation-invariant, and nondegenerate, inducing canonical self-duality
`sp4LieSubmodule K ≃ₗ[K] Module.Dual K (sp4LieSubmodule K)`. -/
theorem sp4TraceForm_symm_nondegenerate_and_selfDual (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) :
    Module.finrank K (sp4LieSubmodule K) = 10 ∧
      (∀ X Y : sp4LieSubmodule K, sp4TraceForm K X Y = sp4TraceForm K Y X) ∧
      (sp4TraceForm K).Nondegenerate ∧
      (∀ (g : Matrix.GeneralLinearGroup (Fin 4) K) (μ : K)
        (hg : IsSymplecticSimilitude4 (g : Matrix (Fin 4) (Fin 4) K) μ)
        (X Y : sp4LieSubmodule K),
        sp4TraceForm K ⟨g.1 * X.1 * (↑g⁻¹ : Matrix (Fin 4) (Fin 4) K),
            conj_mem_sp4LieSubmodule hg X.2⟩
          ⟨g.1 * Y.1 * (↑g⁻¹ : Matrix (Fin 4) (Fin 4) K),
            conj_mem_sp4LieSubmodule hg Y.2⟩ = sp4TraceForm K X Y) ∧
      Nonempty (sp4LieSubmodule K ≃ₗ[K] Module.Dual K (sp4LieSubmodule K)) := by
  have hsymm : ∀ X Y : sp4LieSubmodule K, sp4TraceForm K X Y = sp4TraceForm K Y X := fun X Y ↦
    Matrix.trace_mul_comm X.1 Y.1
  have hnd : (sp4TraceForm K).Nondegenerate :=
    ⟨fun X hX ↦ Subtype.ext (eq_zero_of_sp4_trace_zero h2 X.2 fun Y hY ↦ hX ⟨Y, hY⟩),
     fun Y hY ↦ Subtype.ext (eq_zero_of_sp4_trace_zero h2 Y.2 fun X hX ↦ by
       rw [Matrix.trace_mul_comm]; exact hY ⟨X, hX⟩)⟩
  refine ⟨finrank_sp4LieSubmodule K, hsymm, hnd, fun g μ _ X Y ↦ ?_,
    ⟨sp4SelfDualEquiv K h2⟩⟩
  change (g.1 * X.1 * (↑g⁻¹ : Matrix (Fin 4) (Fin 4) K) *
      (g.1 * Y.1 * (↑g⁻¹ : Matrix (Fin 4) (Fin 4) K))).trace = (X.1 * Y.1).trace
  calc (g.1 * X.1 * (↑g⁻¹ : Matrix (Fin 4) (Fin 4) K) *
          (g.1 * Y.1 * (↑g⁻¹ : Matrix (Fin 4) (Fin 4) K))).trace
      = (g.1 * X.1 * ((↑g⁻¹ : Matrix (Fin 4) (Fin 4) K) * g.1) * Y.1 *
          (↑g⁻¹ : Matrix (Fin 4) (Fin 4) K)).trace := by simp only [Matrix.mul_assoc]
    _ = ((g.1 * (X.1 * Y.1)) * (↑g⁻¹ : Matrix (Fin 4) (Fin 4) K)).trace := by
          rw [Units.inv_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = ((↑g⁻¹ : Matrix (Fin 4) (Fin 4) K) * (g.1 * (X.1 * Y.1))).trace :=
          Matrix.trace_mul_comm _ _
    _ = (X.1 * Y.1).trace := by rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]

/-- Adjoint Hodge filtration $\mathrm{Fil}^r \mathfrak{sp}_4(w) = \{X \in \mathfrak{sp}_4(R) \mid
\forall i, j,\, w_j - w_i < r \implies X_{i, j} = 0\}$ for Siegel weight `w = (k₁, k₂)`. -/
@[expose]
def sp4AdjointFil (R : Type*) [CommRing R] (w : SiegelWeight) (r : ℤ) :
    Submodule R (sp4LieSubmodule R) where
  carrier := {X | ∀ i j : Fin 4, siegelWeightInt w j - siegelWeightInt w i < r → X.1 i j = 0}
  zero_mem' _ _ _ := rfl
  add_mem' {X Y} hX hY i j hij := by
    change X.1 i j + Y.1 i j = 0; rw [hX i j hij, hY i j hij, add_zero]
  smul_mem' c {X} hX i j hij := by change c * X.1 i j = 0; rw [hX i j hij, mul_zero]

/-- Upper-triangular Borel subalgebra $\mathfrak{b} \le \mathfrak{sp}_4(R)$ ($\dim = 6$). -/
@[expose]
def sp4Borel (R : Type*) [CommRing R] : Submodule R (sp4LieSubmodule R) where
  carrier := {X | ∀ i j : Fin 4, j < i → X.1 i j = 0}
  zero_mem' _ _ _ := rfl
  add_mem' {X Y} hX hY i j hij := by
    change X.1 i j + Y.1 i j = 0; rw [hX i j hij, hY i j hij, add_zero]
  smul_mem' c {X} hX i j hij := by change c * X.1 i j = 0; rw [hX i j hij, mul_zero]

/-- Strictly upper-triangular Borel nilradical $\mathfrak{n} \le \mathfrak{sp}_4(R)$
($\dim = 4$). -/
@[expose]
def sp4BorelNilradical (R : Type*) [CommRing R] : Submodule R (sp4LieSubmodule R) where
  carrier := {X | ∀ i j : Fin 4, j ≤ i → X.1 i j = 0}
  zero_mem' _ _ _ := rfl
  add_mem' {X Y} hX hY i j hij := by
    change X.1 i j + Y.1 i j = 0; rw [hX i j hij, hY i j hij, add_zero]
  smul_mem' c {X} hX i j hij := by change c * X.1 i j = 0; rw [hX i j hij, mul_zero]

/-- **Exact Hodge Filtration Dimensions and Symplectic Trace Orthogonality on $\mathfrak{sp}_4$**:
for every regular Siegel weight `w = (k₁, k₂)` over a field `K` with `2 ≠ 0`:
1. `sp4AdjointFil K w 0 = sp4Borel K` ($\dim = 6$) and `sp4AdjointFil K w 1 = sp4BorelNilradical K`
   ($\dim = 4$);
2. $\dim_K(\mathfrak{sp}_4 / \mathrm{Fil}^0) = 4 = \dim_K(\mathfrak{sp}_4 / \mathfrak{b})$
   (matching $\dim(\mathrm{Sp}_4 / B) = 4$) and $\dim_K(\mathfrak{sp}_4 / \mathrm{Fil}^1) = 6$;
3. **Exact Symplectic Filtration Self-Duality**: for every `r : ℤ`,
   `(sp4TraceForm K).orthogonal (sp4AdjointFil K w r) = sp4AdjointFil K w (1 - r)`. -/
theorem sp4AdjointFil_regular_dims_and_duality (K : Type*) [Field K] (h2 : (2 : K) ≠ 0)
    {w : SiegelWeight} (hreg : IsRegularWt w) :
    sp4AdjointFil K w 0 = sp4Borel K ∧
      sp4AdjointFil K w 1 = sp4BorelNilradical K ∧
      Module.finrank K (sp4AdjointFil K w 0) = 6 ∧
      Module.finrank K (sp4AdjointFil K w 1) = 4 ∧
      Module.finrank K (sp4LieSubmodule K ⧸ sp4AdjointFil K w 0) = 4 ∧
      Module.finrank K (sp4LieSubmodule K ⧸ sp4Borel K) = 4 ∧
      Module.finrank K (sp4LieSubmodule K ⧸ sp4AdjointFil K w 1) = 6 ∧
      (∀ r : ℤ,
        (sp4TraceForm K).orthogonal (sp4AdjointFil K w r) = sp4AdjointFil K w (1 - r)) := by
  have hsm : StrictMono (siegelWeightInt w) := fun i j hij ↦
    Nat.cast_lt.mpr (spinHodge_strictMono hreg hij)
  have hlt0 : ∀ i j : Fin 4, siegelWeightInt w j - siegelWeightInt w i < 0 ↔ j < i :=
    fun i j ↦ by rw [sub_lt_zero]; exact hsm.lt_iff_lt
  have hlt1 : ∀ i j : Fin 4, siegelWeightInt w j - siegelWeightInt w i < 1 ↔ j ≤ i :=
    fun i j ↦ ⟨fun h ↦ hsm.le_iff_le.mp (by omega), fun h ↦ by have := hsm.monotone h; omega⟩
  have hEqB : sp4AdjointFil K w 0 = sp4Borel K := by
    ext X; change (∀ i j, siegelWeightInt w j - siegelWeightInt w i < 0 → X.1 i j = 0) ↔
      (∀ i j, j < i → X.1 i j = 0); simp_rw [hlt0]
  have hEqN : sp4AdjointFil K w 1 = sp4BorelNilradical K := by
    ext X; change (∀ i j, siegelWeightInt w j - siegelWeightInt w i < 1 → X.1 i j = 0) ↔
      (∀ i j, j ≤ i → X.1 i j = 0); simp_rw [hlt1]
  have h0 : siegelWeightInt w 0 + siegelWeightInt w 3 = ((w.k1 + w.k2 - 3 : ℕ) : ℤ) :=
    (isRegularSiegelFLRange_iff w 3).2.2 hreg 0
  have h1 : siegelWeightInt w 1 + siegelWeightInt w 2 = ((w.k1 + w.k2 - 3 : ℕ) : ℤ) :=
    (isRegularSiegelFLRange_iff w 3).2.2 hreg 1
  let cWt : Fin 10 → ℤ :=
    ![siegelWeightInt w 0 - siegelWeightInt w 3, siegelWeightInt w 1 - siegelWeightInt w 3,
      siegelWeightInt w 2 - siegelWeightInt w 3, 0, siegelWeightInt w 1 - siegelWeightInt w 2,
      0, siegelWeightInt w 3 - siegelWeightInt w 2, siegelWeightInt w 2 - siegelWeightInt w 1,
      siegelWeightInt w 3 - siegelWeightInt w 1, siegelWeightInt w 3 - siegelWeightInt w 0]
  have hfil_mask : ∀ (r : ℤ) (v : Fin 10 → K),
      sp4CoordEquiv K v ∈ sp4AdjointFil K w r ↔
        ∀ idx : Fin 10, idx ∉ Finset.univ.filter (fun k : Fin 10 ↦ r ≤ cWt k) → v idx = 0 :=
    fun r v ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
      change (∀ i j : Fin 4, siegelWeightInt w j - siegelWeightInt w i < r →
          (sp4CoordEquiv K v).1 i j = 0) ↔ ∀ idx : Fin 10, cWt idx < r → v idx = 0
      rw [sp4CoordEquiv_apply_val]
      refine ⟨fun h idx hidx ↦ ?_, fun hv i j hij ↦ ?_⟩
      · match idx with
        | 0 => exact h 3 0 hidx | 1 => exact h 3 1 hidx | 2 => exact h 3 2 hidx
        | 3 => exact h 3 3 (by simpa [cWt] using hidx) | 4 => exact h 2 1 hidx
        | 5 => exact h 2 2 (by simpa [cWt] using hidx) | 6 => exact h 2 3 hidx
        | 7 => exact neg_eq_zero.mp (h 1 2 hidx) | 8 => exact neg_eq_zero.mp (h 1 3 hidx)
        | 9 => exact neg_eq_zero.mp (h 0 3 hidx)
      · match i, j with
        | 0, 0 => exact neg_eq_zero.mpr (hv 3 (by simpa [cWt] using hij))
        | 0, 1 => exact neg_eq_zero.mpr (hv 6 (by change _ - _ < r; omega))
        | 0, 2 => exact neg_eq_zero.mpr (hv 8 (by change _ - _ < r; omega))
        | 0, 3 => exact neg_eq_zero.mpr (hv 9 hij)
        | 1, 0 => exact neg_eq_zero.mpr (hv 2 (by change _ - _ < r; omega))
        | 1, 1 => exact neg_eq_zero.mpr (hv 5 (by simpa [cWt] using hij))
        | 1, 2 => exact neg_eq_zero.mpr (hv 7 hij) | 1, 3 => exact neg_eq_zero.mpr (hv 8 hij)
        | 2, 0 => exact hv 1 (by change _ - _ < r; omega) | 2, 1 => exact hv 4 hij
        | 2, 2 => exact hv 5 (by simpa [cWt] using hij) | 2, 3 => exact hv 6 hij
        | 3, 0 => exact hv 0 hij | 3, 1 => exact hv 1 hij | 3, 2 => exact hv 2 hij
        | 3, 3 => exact hv 3 (by simpa [cWt] using hij)
  have hfil_rank : ∀ r : ℤ, Module.finrank K (sp4AdjointFil K w r) =
      (Finset.univ.filter fun k : Fin 10 ↦ r ≤ cWt k).card := fun r ↦
    finrank_sp4Submodule_of_coordMask (sp4AdjointFil K w r) _ (hfil_mask r)
  have hk2 : 3 ≤ w.k2 := hreg.1; have hk12 : w.k2 ≤ w.k1 := hreg.2
  have hfil0 : Module.finrank K (sp4AdjointFil K w 0) = 6 := by
    rw [hfil_rank 0, show Finset.univ.filter (fun k : Fin 10 ↦ (0 : ℤ) ≤ cWt k) =
      {3, 5, 6, 7, 8, 9} by ext k; fin_cases k <;> simp [cWt] <;> omega]; decide
  have hfil1 : Module.finrank K (sp4AdjointFil K w 1) = 4 := by
    rw [hfil_rank 1, show Finset.univ.filter (fun k : Fin 10 ↦ (1 : ℤ) ≤ cWt k) =
      {6, 7, 8, 9} by ext k; fin_cases k <;> simp [cWt] <;> omega]; decide
  have hq0 : Module.finrank K (sp4LieSubmodule K ⧸ sp4AdjointFil K w 0) = 4 := by
    have hs := Submodule.finrank_quotient_add_finrank (sp4AdjointFil K w 0)
    rw [hfil0, finrank_sp4LieSubmodule K] at hs; omega
  have hq1 : Module.finrank K (sp4LieSubmodule K ⧸ sp4AdjointFil K w 1) = 6 := by
    have hs := Submodule.finrank_quotient_add_finrank (sp4AdjointFil K w 1)
    rw [hfil1, finrank_sp4LieSubmodule K] at hs; omega
  have horth : ∀ r : ℤ,
      (sp4TraceForm K).orthogonal (sp4AdjointFil K w r) = sp4AdjointFil K w (1 - r) := fun r ↦ by
    have hle : sp4AdjointFil K w (1 - r) ≤ (sp4TraceForm K).orthogonal (sp4AdjointFil K w r) := by
      intro Y hY; rw [BilinForm.mem_orthogonal_iff]; intro X hX
      rw [sp4TraceForm_apply, Matrix.trace]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [Matrix.diag_apply, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hij : siegelWeightInt w j - siegelWeightInt w i < r
      · rw [hX i j hij, zero_mul]
      · rw [hY j i (by omega), mul_zero]
    let fRes : sp4LieSubmodule K →ₗ[K] Module.Dual K (sp4AdjointFil K w r) :=
      (sp4AdjointFil K w r).subtype.dualMap.comp (sp4TraceForm K)
    have hker : LinearMap.ker fRes = (sp4TraceForm K).orthogonal (sp4AdjointFil K w r) := by
      ext Y; rw [LinearMap.mem_ker, BilinForm.mem_orthogonal_iff]
      refine ⟨fun hY X hX ↦ ?_, fun hY ↦ LinearMap.ext fun ⟨X, hX⟩ ↦ ?_⟩
      · have hv := LinearMap.congr_fun hY ⟨X, hX⟩
        change sp4TraceForm K Y X = 0 at hv; rwa [sp4TraceForm_apply, Matrix.trace_mul_comm] at hv
      · change sp4TraceForm K Y X = 0; rw [sp4TraceForm_apply, Matrix.trace_mul_comm]; exact hY X hX
    have hsurj : Function.Surjective fRes :=
      (LinearMap.dualMap_surjective_iff.mpr (Submodule.injective_subtype _)).comp
        (sp4SelfDualEquiv K h2).surjective
    have _ : Module.Finite K (sp4LieSubmodule K) := Module.Finite.equiv (sp4CoordEquiv K)
    have hsum_orth : Module.finrank K ((sp4TraceForm K).orthogonal (sp4AdjointFil K w r)) +
        Module.finrank K (sp4AdjointFil K w r) = 10 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker fRes
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Subspace.dual_finrank_eq, hker,
        finrank_sp4LieSubmodule K] at hrn
      omega
    let σ : Fin 10 → Fin 10 := ![9, 8, 6, 3, 7, 5, 2, 4, 1, 0]
    have hσ_neg : ∀ k : Fin 10, cWt (σ k) = -cWt k := fun k ↦ by
      fin_cases k <;> simp [σ, cWt]
    have hσ_inv : ∀ k : Fin 10, σ (σ k) = k := fun k ↦ by fin_cases k <;> decide
    have hcard_eq : (Finset.univ.filter fun k : Fin 10 ↦ 1 - r ≤ cWt k).card =
        (Finset.univ.filter fun k : Fin 10 ↦ ¬ (r ≤ cWt k)).card :=
      Finset.card_bij (fun k _ ↦ σ k)
        (fun k hk ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hk ⊢
          rw [hσ_neg k]; omega)
        (fun a _ b _ hab ↦ by simpa [hσ_inv] using congrArg σ hab)
        (fun b hb ↦ ⟨σ b, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hb ⊢
          rw [hσ_neg b]; omega, hσ_inv b⟩)
    have hcard_sum : (Finset.univ.filter fun k : Fin 10 ↦ r ≤ cWt k).card +
        (Finset.univ.filter fun k : Fin 10 ↦ 1 - r ≤ cWt k).card = 10 := by
      rw [hcard_eq, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
    have hfin_eq : Module.finrank K (sp4AdjointFil K w (1 - r)) =
        Module.finrank K ((sp4TraceForm K).orthogonal (sp4AdjointFil K w r)) := by
      rw [hfil_rank r] at hsum_orth; rw [hfil_rank (1 - r)]; omega
    exact (Submodule.eq_of_le_of_finrank_eq hle hfin_eq).symm
  exact ⟨hEqB, hEqN, hfil0, hfil1, hq0, hEqB ▸ hq0, hq1, horth⟩

end Sp4DualityAndHodgeFiltration

/-! ### 3. Local Bloch--Kato Tangent Identity and Smooth Crystalline Framed Ring -/

section LocalBlochKatoAndSmoothDeformation

private theorem diag_mem_sp4LieSubmodule {R : Type*} [CommRing R] (X : sp4LieSubmodule R) :
    Matrix.diagonal (fun i ↦ X.1 i i) ∈ sp4LieSubmodule R := by
  have hL := mul_symplecticJ4_apply X.1.transpose; have hR := symplecticJ4_mul_apply X.1
  have hE : ∀ i j : Fin 4, (X.1.transpose * symplecticJ4 R) i j +
      (symplecticJ4 R * X.1) i j = 0 := fun i j ↦ congrFun (congrFun X.2 i) j
  have h03 : X.1 0 0 + X.1 3 3 = 0 := by simpa [hL.2.2.2, hR.1] using hE 0 3
  have h12 : X.1 1 1 + X.1 2 2 = 0 := by simpa [hL.2.2.1, hR.2.1] using hE 1 2
  rcases symplecticJ4_entries R with ⟨⟨e00, e01, e02, e03⟩, ⟨e10, e11, e12, e13⟩,
    ⟨e20, e21, e22, e23⟩, ⟨e30, e31, e32, e33⟩⟩
  change (Matrix.diagonal fun i ↦ X.1 i i).transpose * symplecticJ4 R +
    symplecticJ4 R * Matrix.diagonal (fun i ↦ X.1 i i) = 0
  rw [Matrix.diagonal_transpose]; ext i j
  rw [Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.zero_apply]
  fin_cases i <;> fin_cases j <;>
    simp [e00, e01, e02, e03, e10, e11, e12, e13, e20, e21, e22, e23, e30, e31, e32, e33,
      h03, h12, add_comm]
  · linear_combination -h12
  · linear_combination -h03

/-- Diagonal (Levi) projection `X ↦ diag(X_{0,0}, X_{1,1}, X_{2,2}, X_{3,3})` restricted to
`sp4LieSubmodule R`. -/
def sp4LeviProj (R : Type*) [CommRing R] : sp4LieSubmodule R →ₗ[R] sp4LieSubmodule R where
  toFun X := ⟨Matrix.diagonal (fun i ↦ X.1 i i), diag_mem_sp4LieSubmodule X⟩
  map_add' X Y := Subtype.ext <| Matrix.ext fun i j ↦ by
    by_cases h : i = j <;> simp [Matrix.diagonal, h]
  map_smul' c X := Subtype.ext <| Matrix.ext fun i j ↦ by
    by_cases h : i = j <;> simp [Matrix.diagonal, h]

/-- Matrix entries of `sp4LeviProj R X`. -/
@[simp]
theorem sp4LeviProj_apply_val {R : Type*} [CommRing R] (X : sp4LieSubmodule R) :
    (sp4LeviProj R X : Matrix (Fin 4) (Fin 4) R) = Matrix.diagonal (fun i ↦ X.1 i i) := by rfl

private theorem frob_inv_mul {R : Type*} [CommRing R] (M : SymplecticFLModule R)
    (hM : IsSymplecticFontaineLaffaille M) :
    (-(↑hM.2.2.unit⁻¹ : R) • (symplecticJ4 R * M.frobMat.transpose * symplecticJ4 R)) *
      M.frobMat = 1 := by
  have h1 : symplecticJ4 R * M.frobMat.transpose * symplecticJ4 R * M.frobMat =
      M.similitude • (-1 : Matrix (Fin 4) (Fin 4) R) := by
    calc _ = symplecticJ4 R * (M.frobMat.transpose * symplecticJ4 R * M.frobMat) := by
              simp only [Matrix.mul_assoc]
      _ = M.similitude • (-1 : Matrix (Fin 4) (Fin 4) R) := by
            rw [hM.2.1, Matrix.mul_smul, symplecticJ4_mul_self]
  rw [Matrix.smul_mul, h1, smul_smul, neg_mul, hM.2.2.val_inv_mul, neg_one_smul, neg_neg]

private theorem frob_mul_inv {R : Type*} [CommRing R] (M : SymplecticFLModule R)
    (hM : IsSymplecticFontaineLaffaille M) :
    M.frobMat * (-(↑hM.2.2.unit⁻¹ : R) •
      (symplecticJ4 R * M.frobMat.transpose * symplecticJ4 R)) = 1 := by
  obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det M.frobMat).mpr
    (isSymplecticFontaineLaffaille_strongDiv_and_lagrangian hM).2.1
  let B := -(↑hM.2.2.unit⁻¹ : R) • (symplecticJ4 R * M.frobMat.transpose * symplecticJ4 R)
  have heq : B = (↑u⁻¹ : Matrix (Fin 4) (Fin 4) R) := calc
    B = B * (M.frobMat * (↑u⁻¹ : Matrix (Fin 4) (Fin 4) R)) := by rw [← hu, Units.mul_inv, mul_one]
    _ = (↑u⁻¹ : Matrix (Fin 4) (Fin 4) R) := by rw [← Matrix.mul_assoc, frob_inv_mul M hM, one_mul]
  change M.frobMat * B = 1; rw [heq, ← hu]; exact Units.mul_inv u

/-- Invertible `GL₄(R)` element attached to `M.frobMat` when `IsSymplecticFontaineLaffaille M`. -/
def SymplecticFLModule.frobGL {R : Type*} [CommRing R] (M : SymplecticFLModule R)
    (hM : IsSymplecticFontaineLaffaille M) : Matrix.GeneralLinearGroup (Fin 4) R where
  val := M.frobMat
  inv := -(↑hM.2.2.unit⁻¹ : R) • (symplecticJ4 R * M.frobMat.transpose * symplecticJ4 R)
  val_inv := frob_mul_inv M hM
  inv_val := frob_inv_mul M hM

/-- Underlying matrix of `M.frobGL hM` equals `M.frobMat`. -/
@[simp]
theorem SymplecticFLModule.frobGL_val {R : Type*} [CommRing R] (M : SymplecticFLModule R)
    (hM : IsSymplecticFontaineLaffaille M) :
    (M.frobGL hM : Matrix (Fin 4) (Fin 4) R) = M.frobMat := by rfl

private theorem frobGL_conj_levi_mem {k : Type*} [Field k] (M : SymplecticFLModule k)
    (hM : IsSymplecticFontaineLaffaille M) (X : sp4LieSubmodule k) :
    (M.frobGL hM).1 * (sp4LeviProj k X).1 * (↑(M.frobGL hM)⁻¹ : Matrix (Fin 4) (Fin 4) k) ∈
      sp4LieSubmodule k :=
  conj_mem_sp4LieSubmodule (M := M.frobGL hM) (μ := M.similitude)
    (by rw [SymplecticFLModule.frobGL_val]; exact hM.2.1) (sp4LeviProj k X).2

/-- **Symplectic Fontaine--Laffaille $\mathrm{Ext}$ Differential**
`δ_f : Fil^0(sp₄) →ₗ[k] sp₄` sending `X ↦ X - Φ · Levi(X) · Φ⁻¹`. -/
def sp4FLDiff {k : Type*} [Field k] (M : SymplecticFLModule k)
    (hM : IsSymplecticFontaineLaffaille M) :
    sp4AdjointFil k M.wt 0 →ₗ[k] sp4LieSubmodule k where
  toFun X :=
    X.1 - ⟨(M.frobGL hM).1 * (sp4LeviProj k X.1).1 * (↑(M.frobGL hM)⁻¹ : Matrix (Fin 4) (Fin 4) k),
      frobGL_conj_levi_mem M hM X.1⟩
  map_add' X Y := Subtype.ext <| by
    let Φ : Matrix (Fin 4) (Fin 4) k := (M.frobGL hM).1
    let Φinv : Matrix (Fin 4) (Fin 4) k := ↑(M.frobGL hM)⁻¹
    change (X.1.1 + Y.1.1) - Φ * (sp4LeviProj k (X.1 + Y.1)).1 * Φinv =
      (X.1.1 - Φ * (sp4LeviProj k X.1).1 * Φinv) + (Y.1.1 - Φ * (sp4LeviProj k Y.1).1 * Φinv)
    rw [map_add, Submodule.coe_add, Matrix.mul_add, Matrix.add_mul]; abel
  map_smul' c X := Subtype.ext <| by
    let Φ : Matrix (Fin 4) (Fin 4) k := (M.frobGL hM).1
    let Φinv : Matrix (Fin 4) (Fin 4) k := ↑(M.frobGL hM)⁻¹
    change c • X.1.1 - Φ * (sp4LeviProj k (c • X.1)).1 * Φinv =
      c • (X.1.1 - Φ * (sp4LeviProj k X.1).1 * Φinv)
    rw [map_smul, Submodule.coe_smul_of_tower, Matrix.mul_smul, Matrix.smul_mul, smul_sub]

/-- Underlying matrix formula for `sp4FLDiff M hM X`. -/
@[simp]
theorem sp4FLDiff_apply_val {k : Type*} [Field k] (M : SymplecticFLModule k)
    (hM : IsSymplecticFontaineLaffaille M) (X : sp4AdjointFil k M.wt 0) :
    (sp4FLDiff M hM X : Matrix (Fin 4) (Fin 4) k) =
      X.1.1 - M.frobMat * (sp4LeviProj k X.1).1 *
        (↑(M.frobGL hM)⁻¹ : Matrix (Fin 4) (Fin 4) k) := by
  change X.1.1 - (M.frobGL hM).1 * (sp4LeviProj k X.1).1 *
    (↑(M.frobGL hM)⁻¹ : Matrix (Fin 4) (Fin 4) k) = _
  rw [SymplecticFLModule.frobGL_val]

/-- Local Fontaine--Laffaille invariants $H^0(G_{\mathbb{Q}_\ell}, \mathrm{ad}^0 \bar{\rho})
= \ker(\delta_f)$. -/
def sp4FLH0 {k : Type*} [Field k] (M : SymplecticFLModule k)
    (hM : IsSymplecticFontaineLaffaille M) : Submodule k (sp4AdjointFil k M.wt 0) :=
  LinearMap.ker (sp4FLDiff M hM)

/-- Local Bloch--Kato / Fontaine--Laffaille tangent space $H^1_f = \mathrm{coker}(\delta_f)$. -/
abbrev sp4FLH1f {k : Type*} [Field k] (M : SymplecticFLModule k)
    (hM : IsSymplecticFontaineLaffaille M) : Type _ :=
  sp4LieSubmodule k ⧸ LinearMap.range (sp4FLDiff M hM)

/-- Framed symplectic Fontaine--Laffaille differential `X ↦ (sp4FLDiff M hM X, X.1)`. -/
def sp4FramedFLDiff {k : Type*} [Field k] (M : SymplecticFLModule k)
    (hM : IsSymplecticFontaineLaffaille M) :
    sp4AdjointFil k M.wt 0 →ₗ[k] sp4LieSubmodule k × sp4LieSubmodule k where
  toFun X := (sp4FLDiff M hM X, X.1)
  map_add' X Y := Prod.ext (map_add (sp4FLDiff M hM) X Y) rfl
  map_smul' c X := Prod.ext (map_smul (sp4FLDiff M hM) c X) rfl

/-- Framed local crystalline symplectic tangent space $T_v^{\square, \mathrm{crys}, \nu}$. -/
abbrev sp4FramedFLTangent {k : Type*} [Field k] (M : SymplecticFLModule k)
    (hM : IsSymplecticFontaineLaffaille M) : Type _ :=
  (sp4LieSubmodule k × sp4LieSubmodule k) ⧸ LinearMap.range (sp4FramedFLDiff M hM)

/-- **Local Bloch--Kato Tangent Dimension Identity & Framed Tangent Cancellation for
$\mathrm{GSp}(4)$**: for every regular-weight symplectic Fontaine--Laffaille module `M` over a
field `k` with `2 ≠ 0`:
1. `sp4FramedFLDiff M hM` is unconditionally injective (`ker = ⊥`);
2. $\dim_k H^1_f(G_{\mathbb{Q}_\ell}, \mathrm{ad}^0 \bar{\rho}) =
   \dim_k H^0(G_{\mathbb{Q}_\ell}, \mathrm{ad}^0 \bar{\rho}) + 4$;
3. $\dim_k T_v^{\square, \mathrm{crys}, \nu} = 14 = \dim \mathrm{Sp}_4 + \dim(\mathrm{Sp}_4 / B)$;
4. When $H^0 = 0$, $\dim_k H^1_f(G_{\mathbb{Q}_\ell}, \mathrm{ad}^0 \bar{\rho}) = 4$. -/
theorem sp4_blochKato_tangent_dim_and_framed_relDim {k : Type*} [Field k] (h2 : (2 : k) ≠ 0)
    (M : SymplecticFLModule k) (hM : IsSymplecticFontaineLaffaille M) :
    Function.Injective (sp4FramedFLDiff M hM) ∧
      Module.finrank k (sp4FLH1f M hM) = Module.finrank k (sp4FLH0 M hM) + 4 ∧
      Module.finrank k (sp4FramedFLTangent M hM) = 14 ∧
      (Module.finrank k (sp4FLH0 M hM) = 0 → Module.finrank k (sp4FLH1f M hM) = 4) := by
  have h10 : Module.finrank k (sp4LieSubmodule k) = 10 := finrank_sp4LieSubmodule k
  have hfil6 : Module.finrank k (sp4AdjointFil k M.wt 0) = 6 :=
    (sp4AdjointFil_regular_dims_and_duality k h2 hM.1.1).2.2.1
  have _ : Module.Finite k (sp4LieSubmodule k) := Module.Finite.equiv (sp4CoordEquiv k)
  have _ : Module.Finite k (sp4AdjointFil k M.wt 0) := inferInstance
  have hinj : Function.Injective (sp4FramedFLDiff M hM) :=
    fun _ _ h ↦ Subtype.ext (congrArg Prod.snd h)
  have hrn_dom : Module.finrank k (LinearMap.range (sp4FLDiff M hM)) +
      Module.finrank k (sp4FLH0 M hM) = 6 :=
    (LinearMap.finrank_range_add_finrank_ker (sp4FLDiff M hM)).trans hfil6
  have hrn_cod : Module.finrank k (sp4FLH1f M hM) +
      Module.finrank k (LinearMap.range (sp4FLDiff M hM)) = 10 := by
    simpa [h10] using Submodule.finrank_quotient_add_finrank (LinearMap.range (sp4FLDiff M hM))
  have hfr_rng : Module.finrank k (LinearMap.range (sp4FramedFLDiff M hM)) = 6 := by
    rw [(LinearEquiv.ofInjective (sp4FramedFLDiff M hM) hinj).symm.finrank_eq, hfil6]
  have hfr_cod : Module.finrank k (sp4FramedFLTangent M hM) +
      Module.finrank k (LinearMap.range (sp4FramedFLDiff M hM)) = 20 := by
    simpa [Module.finrank_prod, h10] using
      Submodule.finrank_quotient_add_finrank (LinearMap.range (sp4FramedFLDiff M hM))
  exact ⟨hinj, by omega, by omega, fun h0 ↦ by omega⟩

/-- **Cayley--Hensel Symplectic Square-Zero Lifting**: across any ring surjection `π : A' →+* A`
with `(ker π)² = ⊥` and `IsUnit (2 : A')`, every `M ∈ GSp₄(A)` of similitude `π ν'` lifts to
`M' ∈ GSp₄(A')` of exact similitude `ν'`. -/
theorem exists_sympSim_lift_of_ker_sq_eq_bot {A' A : Type*} [CommRing A'] [CommRing A]
    {π : A' →+* A} (hsurj : Function.Surjective π) (hsq : RingHom.ker π ^ 2 = ⊥)
    (h2u : IsUnit (2 : A')) (M : Matrix.GeneralLinearGroup (Fin 4) A) (ν' : A')
    (hM : IsSymplecticSimilitude4 (M : Matrix (Fin 4) (Fin 4) A) (π ν')) :
    ∃ M' : Matrix.GeneralLinearGroup (Fin 4) A',
      Matrix.GeneralLinearGroup.map π M' = M ∧
      IsSymplecticSimilitude4 (M' : Matrix (Fin 4) (Fin 4) A') ν' := by
  obtain ⟨M₀, hM₀⟩ := gl_map_surjective_of_ker_sq_eq_bot hsurj hsq 4 M
  let B : Matrix (Fin 4) (Fin 4) A' := M₀.1.transpose * symplecticJ4 A' * M₀.1
  let Δ : Matrix (Fin 4) (Fin 4) A' := B - ν' • symplecticJ4 A'
  have hΔ_ker : ∀ i j : Fin 4, Δ i j ∈ RingHom.ker π := fun i j ↦ by
    have hM₀_mat : π.mapMatrix M₀.1 = (M : Matrix (Fin 4) (Fin 4) A) :=
      Matrix.ext fun a b ↦
        congrFun (congrFun (congrArg (fun g : Matrix.GeneralLinearGroup (Fin 4) A ↦ g.1) hM₀) a) b
    have htr : π.mapMatrix M₀.1.transpose = (π.mapMatrix M₀.1).transpose := by
      ext a b; simp [RingHom.mapMatrix_apply]
    have hsm : π.mapMatrix (ν' • symplecticJ4 A') = π ν' • symplecticJ4 A := by
      rw [← map_symplecticJ4 π]; ext a b; exact map_mul π ν' (symplecticJ4 A' a b)
    have hmapΔ : π.mapMatrix Δ = 0 := by
      dsimp only [Δ, B]; rw [map_sub, map_mul, map_mul, htr, hM₀_mat, map_symplecticJ4, hsm, hM,
        sub_self]
    exact RingHom.mem_ker.mpr (congrFun (congrFun hmapΔ i) j)
  have hΔ_skew : Δ.transpose = -Δ := by
    dsimp only [Δ, B]
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, symplecticJ4_transpose, Matrix.transpose_smul,
      symplecticJ4_transpose, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, smul_neg]; abel
  let inv2 : A' := (h2u.unit⁻¹ : A'ˣ)
  let Minv : Matrix (Fin 4) (Fin 4) A' := ↑M₀⁻¹
  let E : Matrix (Fin 4) (Fin 4) A' := inv2 • (Minv * symplecticJ4 A' * Minv.transpose * Δ)
  have hE_ker : ∀ i j : Fin 4, E i j ∈ RingHom.ker π := fun i j ↦ by
    have hmapΔ : π.mapMatrix Δ = 0 := Matrix.ext fun a b ↦ RingHom.mem_ker.mp (hΔ_ker a b)
    have hmapE : π.mapMatrix E = 0 := by
      dsimp only [E]
      have hsm : π.mapMatrix (inv2 • (Minv * symplecticJ4 A' * Minv.transpose * Δ)) =
          π inv2 • π.mapMatrix (Minv * symplecticJ4 A' * Minv.transpose * Δ) := by
        ext a b; exact map_mul π inv2 _
      rw [hsm, map_mul, hmapΔ, Matrix.mul_zero, smul_zero]
    exact RingHom.mem_ker.mpr (congrFun (congrFun hmapE i) j)
  have hE_quad : E.transpose * B * E = 0 := by
    ext i l; rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ ↦ by
      rw [Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hprod : E.transpose i j * E k l = 0 := Ideal.mem_bot.mp <|
        hsq ▸ sq (RingHom.ker π) ▸ Ideal.mul_mem_mul (hE_ker j i) (hE_ker k l)
      calc E.transpose i j * B j k * E k l = (E.transpose i j * E k l) * B j k := by ring
        _ = 0 := by rw [hprod, zero_mul]
  refine ⟨M₀ * oneAddKerUnit hsq E hE_ker,
    by rw [map_mul, hM₀, (val_and_map_oneAddKerUnit hsq E hE_ker).2, mul_one], ?_⟩
  change (M₀.1 * (1 + E)).transpose * symplecticJ4 A' * (M₀.1 * (1 + E)) = ν' • symplecticJ4 A'
  have hMt : M₀.1.transpose * Minv.transpose = 1 := by
    rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]
  have hBE : B * E = -(inv2 • Δ) := by
    dsimp only [B, E]; rw [Matrix.mul_smul]
    calc inv2 • (M₀.1.transpose * symplecticJ4 A' * M₀.1 *
            (Minv * symplecticJ4 A' * Minv.transpose * Δ))
        = inv2 • (M₀.1.transpose * (symplecticJ4 A' * symplecticJ4 A') * Minv.transpose * Δ) := by
            simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc M₀.1 Minv, Units.mul_inv M₀,
              Matrix.one_mul]
      _ = -(inv2 • Δ) := by
            rw [symplecticJ4_mul_self, Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul,
              Matrix.neg_mul, hMt, Matrix.one_mul, smul_neg]
  have hBt : B.transpose = -B := by
    dsimp only [B]; rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      symplecticJ4_transpose, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  have hEB : E.transpose * B = -(inv2 • Δ) := by
    calc E.transpose * B = -(B * E).transpose := by
          rw [Matrix.transpose_mul, hBt, Matrix.mul_neg, neg_neg]
      _ = -(inv2 • Δ) := by
            rw [hBE, Matrix.transpose_neg, Matrix.transpose_smul, hΔ_skew, smul_neg, neg_neg]
  have h2Δ : inv2 • Δ + inv2 • Δ = Δ := by
    rw [← add_smul, ← two_mul, h2u.mul_val_inv, one_smul]
  have hB : B = ν' • symplecticJ4 A' + Δ := by dsimp only [B, Δ]; abel
  calc (M₀.1 * (1 + E)).transpose * symplecticJ4 A' * (M₀.1 * (1 + E))
      = (1 + E).transpose * B * (1 + E) := by
          rw [Matrix.transpose_mul]; simp only [B, Matrix.mul_assoc]
    _ = B + B * E + E.transpose * B + E.transpose * B * E := by
          rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.add_mul, Matrix.one_mul,
            Matrix.mul_add, Matrix.mul_one, Matrix.add_mul]; abel
    _ = ν' • symplecticJ4 A' := by
          rw [hE_quad, add_zero, hBE, hEB, hB]
          have h1 : ν' • symplecticJ4 A' + Δ + -(inv2 • Δ) + -(inv2 • Δ) =
              ν' • symplecticJ4 A' + (Δ - (inv2 • Δ + inv2 • Δ)) := by abel
          rw [h1, h2Δ, sub_self, add_zero]

private theorem exists_sympSim_lift_pow_two {A' : Type*} [CommRing A']
    (I : Ideal A') (h2u : IsUnit (2 : A')) (ν' : A') :
    ∀ m : ℕ, ∀ (M : Matrix.GeneralLinearGroup (Fin 4) (A' ⧸ I)),
      IsSymplecticSimilitude4 (M : Matrix (Fin 4) (Fin 4) (A' ⧸ I)) (Ideal.Quotient.mk I ν') →
      ∃ M' : Matrix.GeneralLinearGroup (Fin 4) (A' ⧸ I ^ (2 ^ m)),
        Matrix.GeneralLinearGroup.map
          (Ideal.Quotient.factor (Ideal.pow_le_self (by positivity : 2 ^ m ≠ 0))) M' = M ∧
        IsSymplecticSimilitude4 (M' : Matrix (Fin 4) (Fin 4) (A' ⧸ I ^ (2 ^ m)))
          (Ideal.Quotient.mk (I ^ (2 ^ m)) ν')
  | 0, M, hM => by
      let e : A' ⧸ I ^ 1 ≃+* A' ⧸ I := Ideal.quotEquivOfEq (pow_one I)
      refine ⟨Matrix.GeneralLinearGroup.map e.symm.toRingHom M, ?_,
        by simpa [e] using map_symplecticSimilitude4 e.symm.toRingHom hM⟩
      have hcomp : (Ideal.Quotient.factor (Ideal.pow_le_self (by positivity : 2 ^ 0 ≠ 0))).comp
          e.symm.toRingHom = RingHom.id _ := by ext x; rfl
      rw [← MonoidHom.comp_apply, ← Matrix.GeneralLinearGroup.map_comp, hcomp]; simp
  | m + 1, M, hM => by
      obtain ⟨M₁, hM₁_map, hM₁_sim⟩ := exists_sympSim_lift_pow_two I h2u ν' m M hM
      have hle : I ^ (2 ^ (m + 1)) ≤ I ^ (2 ^ m) :=
        Ideal.pow_le_pow_right (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ m))
      let π : A' ⧸ I ^ (2 ^ (m + 1)) →+* A' ⧸ I ^ (2 ^ m) := Ideal.Quotient.factor hle
      have hsq : RingHom.ker π ^ 2 = ⊥ := eq_bot_iff.mpr fun x hx ↦ by
        rw [sq] at hx
        refine Submodule.mul_induction_on hx (fun a ha b hb ↦ ?_)
          (fun _ _ ha hb ↦ Ideal.add_mem _ ha hb)
        obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective a
        obtain ⟨b', rfl⟩ := Ideal.Quotient.mk_surjective b
        rw [Ideal.mem_bot, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
        have hmul := Ideal.mul_mem_mul (Ideal.Quotient.eq_zero_iff_mem.mp ha)
          (Ideal.Quotient.eq_zero_iff_mem.mp hb)
        rwa [← pow_add, show 2 ^ m + 2 ^ m = 2 ^ (m + 1) by ring] at hmul
      have h2q : IsUnit (2 : A' ⧸ I ^ (2 ^ (m + 1))) := by
        simpa only [map_ofNat] using h2u.map (Ideal.Quotient.mk (I ^ (2 ^ (m + 1))))
      obtain ⟨M₂, hM₂_map, hM₂_sim⟩ := exists_sympSim_lift_of_ker_sq_eq_bot
        (Ideal.Quotient.factor_surjective hle) hsq h2q M₁
        (Ideal.Quotient.mk (I ^ (2 ^ (m + 1))) ν') hM₁_sim
      refine ⟨M₂, ?_, hM₂_sim⟩
      have hfac :
          (Ideal.Quotient.factor (Ideal.pow_le_self (by positivity : 2 ^ m ≠ 0))).comp π =
          Ideal.Quotient.factor (Ideal.pow_le_self (by positivity : 2 ^ (m + 1) ≠ 0)) := by
        ext x; rfl
      rw [← hfac, Matrix.GeneralLinearGroup.map_comp, MonoidHom.comp_apply, hM₂_map, hM₁_map]

private theorem exists_sympSim_lift_artinLocalAlg {O : Type u} [CommRing O] {k : Type v} [Field k]
    [Algebra O k] (h2 : (2 : k) ≠ 0) {A' A : ArtinLocalAlg O k} (f : A' ⟶ A)
    (hf : Function.Surjective f.hom.left.hom) (M : Matrix.GeneralLinearGroup (Fin 4) A.obj.left)
    (ν' : A'.obj.left)
    (hM : IsSymplecticSimilitude4 (M : Matrix (Fin 4) (Fin 4) A.obj.left) (f.hom.left.hom ν')) :
    ∃ M' : Matrix.GeneralLinearGroup (Fin 4) A'.obj.left,
      Matrix.GeneralLinearGroup.map f.hom.left.hom.toRingHom M' = M ∧
      IsSymplecticSimilitude4 (M' : Matrix (Fin 4) (Fin 4) A'.obj.left) ν' := by
  let π : A'.obj.left →+* A.obj.left := f.hom.left.hom.toRingHom
  let I : Ideal A'.obj.left := RingHom.ker π
  have hI_le : I ≤ maximalIdeal A'.obj.left := fun x hx ↦
    ArtinLocalAlg.augmentation_eq_zero_iff.mp <| by
      rw [← ArtinLocalAlg.augmentation_hom_apply f x]
      change A.augmentation (π x) = 0; rw [RingHom.mem_ker.mp hx, map_zero]
  obtain ⟨N, hN⟩ : IsNilpotent (maximalIdeal A'.obj.left) :=
    IsLocalRing.ringJacobson_eq_maximalIdeal A'.obj.left ▸
      IsArtinianRing.isNilpotent_jacobson A'.obj.left
  have hIpow : I ^ (2 ^ N) = ⊥ := eq_bot_iff.mpr <|
    (Ideal.pow_right_mono hI_le _).trans
      ((Ideal.pow_le_pow_right (Nat.le_of_lt Nat.lt_two_pow_self)).trans
        (hN.trans Ideal.zero_eq_bot).le)
  have h2u : IsUnit (2 : A'.obj.left) :=
    ArtinLocalAlg.isUnit_iff_augmentation_ne_zero.mpr (by simpa [map_ofNat] using h2)
  let eA : A'.obj.left ⧸ I ≃+* A.obj.left := RingHom.quotientKerEquivOfSurjective hf
  let Mq := Matrix.GeneralLinearGroup.map eA.symm.toRingHom M
  have hMq : IsSymplecticSimilitude4 (Mq : Matrix (Fin 4) (Fin 4) (A'.obj.left ⧸ I))
      (Ideal.Quotient.mk I ν') := by
    have hνq : eA.symm (f.hom.left.hom ν') = Ideal.Quotient.mk I ν' := eA.symm_apply_eq.mpr rfl
    simpa [Mq, hνq] using map_symplecticSimilitude4 eA.symm.toRingHom hM
  obtain ⟨M₁, hM₁_map, hM₁_sim⟩ := exists_sympSim_lift_pow_two I h2u ν' N Mq hMq
  let eBot : A'.obj.left ⧸ I ^ (2 ^ N) ≃+* A'.obj.left :=
    (Ideal.quotEquivOfEq hIpow).trans (RingEquiv.quotientBot A'.obj.left)
  refine ⟨Matrix.GeneralLinearGroup.map eBot.toRingHom M₁, ?_,
    by simpa [eBot] using map_symplecticSimilitude4 eBot.toRingHom hM₁_sim⟩
  have hcomp : π.comp eBot.toRingHom =
      eA.toRingHom.comp
        (Ideal.Quotient.factor (Ideal.pow_le_self (by positivity : 2 ^ N ≠ 0))) := by
    ext x
    exact congrArg π ((RingEquiv.quotientBot A'.obj.left).apply_symm_apply x)
  change Matrix.GeneralLinearGroup.map π (Matrix.GeneralLinearGroup.map eBot.toRingHom M₁) = M
  rw [← MonoidHom.comp_apply, ← Matrix.GeneralLinearGroup.map_comp, hcomp,
    Matrix.GeneralLinearGroup.map_comp, MonoidHom.comp_apply, hM₁_map]
  dsimp only [Mq]; rw [← MonoidHom.comp_apply, ← Matrix.GeneralLinearGroup.map_comp]
  have hid : eA.toRingHom.comp eA.symm.toRingHom = RingHom.id _ := by ext x; simp
  rw [hid]; simp

/-- Pure-data carrier for a fixed-similitude crystalline symplectic framed lift over an Artinian
local `O`-algebra `A`. -/
@[ext]
structure SympFramedCrystLift {O : Type u} [CommRing O] {k : Type v} [Field k] [Algebra O k]
    (A : ArtinLocalAlg O k) where
  /-- Adapted symplectic Hodge-filtration basis frame in $\mathrm{Sp}_4(A)$. -/
  filFrame : Matrix.GeneralLinearGroup (Fin 4) A.obj.left
  /-- Strongly divisible symplectic divided-Frobenius matrix in $\mathrm{GSp}_4^{\nu}(A)$. -/
  divFrob : Matrix.GeneralLinearGroup (Fin 4) A.obj.left
  /-- Ambient symplectic representation framing matrix in $\mathrm{Sp}_4(A)$. -/
  frameSp : Matrix.GeneralLinearGroup (Fin 4) A.obj.left

/-- Standalone predicate characterizing a fixed-similitude crystalline symplectic framed lift of
`M₀` over `A : ArtinLocalAlg O k` with prescribed similitude lift `νLift : O`. -/
@[expose]
def IsSympFramedCrystLift {O : Type u} [CommRing O] {k : Type v} [Field k] [Algebra O k]
    (M₀ : SymplecticFLModule k) (νLift : O) (A : ArtinLocalAlg O k)
    (L : SympFramedCrystLift A) : Prop :=
  IsSymplecticSimilitude4 (L.filFrame : Matrix (Fin 4) (Fin 4) A.obj.left) 1 ∧
    IsSymplecticSimilitude4 (L.divFrob : Matrix (Fin 4) (Fin 4) A.obj.left)
      (algebraMap O A.obj.left νLift) ∧
    IsSymplecticSimilitude4 (L.frameSp : Matrix (Fin 4) (Fin 4) A.obj.left) 1 ∧
    Matrix.GeneralLinearGroup.map A.augmentation.toRingHom L.filFrame = 1 ∧
    A.augmentation.toRingHom.mapMatrix (L.divFrob : Matrix (Fin 4) (Fin 4) A.obj.left) =
      M₀.frobMat ∧
    Matrix.GeneralLinearGroup.map A.augmentation.toRingHom L.frameSp = 1

/-- Covariant fixed-similitude crystalline symplectic framed deformation functor
`ArtinLocalAlg O k ⥤ Type v`. -/
@[expose]
def sympFramedCrystLiftFunctor (O : Type u) [CommRing O] {k : Type v} [Field k] [Algebra O k]
    (M₀ : SymplecticFLModule k) (νLift : O) : ArtinLocalAlg O k ⥤ Type v where
  obj A := { L : SympFramedCrystLift A // IsSympFramedCrystLift M₀ νLift A L }
  map {A B} f := TypeCat.ofHom fun L ↦
    let π := f.hom.left.hom.toRingHom
    have hcomp : B.augmentation.toRingHom.comp π = A.augmentation.toRingHom :=
      congrArg AlgHom.toRingHom (ArtinLocalAlg.augmentation_comp f)
    ⟨{ filFrame := Matrix.GeneralLinearGroup.map π L.1.filFrame
       divFrob := Matrix.GeneralLinearGroup.map π L.1.divFrob
       frameSp := Matrix.GeneralLinearGroup.map π L.1.frameSp },
      ⟨by simpa using map_symplecticSimilitude4 π L.2.1,
       by simpa [π, AlgHom.commutes] using map_symplecticSimilitude4 π L.2.2.1,
       by simpa using map_symplecticSimilitude4 π L.2.2.2.1,
       by rw [← MonoidHom.comp_apply, ← Matrix.GeneralLinearGroup.map_comp, hcomp]
          exact L.2.2.2.2.1,
       (Matrix.ext fun a b ↦
         congrArg (fun φ : A.obj.left →+* k ↦ φ (L.1.divFrob.1 a b)) hcomp).trans L.2.2.2.2.2.1,
       by rw [← MonoidHom.comp_apply, ← Matrix.GeneralLinearGroup.map_comp, hcomp]
          exact L.2.2.2.2.2.2⟩⟩
  map_id _ := by ext <;> rfl
  map_comp _ _ := by ext <;> rfl

/-- Exact relative dimension `14 = 10 + 4 = dim(Sp₄) + dim(Sp₄ / B)` of the fixed-similitude
crystalline symplectic framed deformation ring `R_v^{□,crys,ν}` over `O`. -/
@[expose]
def sympCrystFramedRelDim : ℕ := 14

/-- Smooth formal power-series model $R_v^{\square, \mathrm{crys}, \nu} \simeq
\mathcal{O}\llbracket X_1, \dots, X_{14} \rrbracket$ of relative dimension `14` over `O`. -/
abbrev sympCrystFramedRing (O : Type*) : Type _ :=
  MvPowerSeries (Fin sympCrystFramedRelDim) O

/-- **Formal Smoothness and Exact Relative Dimension `14` of $R_v^{\square, \mathrm{crys}, \nu}$**:
for every regular-weight symplectic Fontaine--Laffaille module `M₀` over `k` (`2 ≠ 0`) with
similitude lift `νLift : O` (`algebraMap O k νLift = M₀.similitude`):
1. `(sympFramedCrystLiftFunctor O M₀ νLift).obj (residue O k)` is a singleton (`(H_0)`);
2. `(sympFramedCrystLiftFunctor O M₀ νLift).map f` is surjective for every surjection `f : A' ⟶ A`
   in `ArtinLocalAlg O k` (**formal smoothness**);
3. When `[IsDomain O]`, `sympCrystFramedRing O = MvPowerSeries (Fin 14) O` is an integral domain
   and reduced, its augmentation cotangent space has exact `O`-rank `14`, and every Artinian
   evaluation `artinMaxIdealEval A x` lifts across `f`. -/
theorem sympFramedCrystLiftFunctor_formally_smooth_and_relDim {O : Type u} [CommRing O]
    [IsDomain O] {k : Type v} [Field k] [Algebra O k] (h2 : (2 : k) ≠ 0)
    (M₀ : SymplecticFLModule k) (hM₀ : IsSymplecticFontaineLaffaille M₀)
    (νLift : O) (hν : algebraMap O k νLift = M₀.similitude)
    {A' A : ArtinLocalAlg O k} (f : A' ⟶ A) (hf : Function.Surjective f.hom.left.hom) :
    Nonempty ((sympFramedCrystLiftFunctor O M₀ νLift).obj (ArtinLocalAlg.residue O k)) ∧
      Subsingleton ((sympFramedCrystLiftFunctor O M₀ νLift).obj (ArtinLocalAlg.residue O k)) ∧
      Function.Surjective ((sympFramedCrystLiftFunctor O M₀ νLift).map f) ∧
      IsDomain (sympCrystFramedRing O) ∧
      IsReduced (sympCrystFramedRing O) ∧
      Module.finrank O (augIdealMvPowerSeries O sympCrystFramedRelDim).Cotangent = 14 ∧
      (∀ x : Fin sympCrystFramedRelDim → maximalIdeal A.obj.left,
        ∃ x' : Fin sympCrystFramedRelDim → maximalIdeal A'.obj.left,
          f.hom.left.hom.comp (artinMaxIdealEval A' x') = artinMaxIdealEval A x) := by
  have haug_id : ∀ x : k, (ArtinLocalAlg.residue O k).augmentation.toRingHom x = x :=
    fun x ↦ DFunLike.congr_fun (congrArg AlgHom.toRingHom ArtinLocalAlg.augmentation_residue) x
  have hgl_eq : ∀ {u : Matrix.GeneralLinearGroup (Fin 4) (ArtinLocalAlg.residue O k).obj.left}
      {v : Matrix.GeneralLinearGroup (Fin 4) k},
      Matrix.GeneralLinearGroup.map (ArtinLocalAlg.residue O k).augmentation.toRingHom u = v →
      u = v := fun h ↦ Units.ext <| Matrix.ext fun i j ↦ (haug_id _).symm.trans
    (congrFun (congrFun (congrArg (fun g : Matrix.GeneralLinearGroup (Fin 4) k ↦ g.1) h) i) j)
  have honeSim : IsSymplecticSimilitude4 (1 : Matrix (Fin 4) (Fin 4) k) 1 := by
    change (1 : Matrix (Fin 4) (Fin 4) k).transpose * symplecticJ4 k * 1 =
      (1 : k) • symplecticJ4 k; simp
  have hnonempty : Nonempty ((sympFramedCrystLiftFunctor O M₀ νLift).obj
      (ArtinLocalAlg.residue O k)) :=
    ⟨⟨⟨1, M₀.frobGL hM₀, 1⟩, ⟨honeSim,
      by change IsSymplecticSimilitude4 M₀.frobMat (algebraMap O k νLift); rw [hν]; exact hM₀.2.1,
      honeSim, map_one _, Matrix.ext fun i j ↦ haug_id _, map_one _⟩⟩⟩
  have hsub : Subsingleton ((sympFramedCrystLiftFunctor O M₀ νLift).obj
      (ArtinLocalAlg.residue O k)) := ⟨fun L₁ L₂ ↦ Subtype.ext <| by
    have hfrob : ∀ L : { L : SympFramedCrystLift (ArtinLocalAlg.residue O k) //
        IsSympFramedCrystLift M₀ νLift (ArtinLocalAlg.residue O k) L },
        L.1.divFrob = M₀.frobGL hM₀ := fun L ↦ Units.ext <| Matrix.ext fun i j ↦
      (haug_id _).symm.trans (congrFun (congrFun L.2.2.2.2.2.1 i) j)
    exact SympFramedCrystLift.ext ((hgl_eq L₁.2.2.2.2.1).trans (hgl_eq L₂.2.2.2.2.1).symm)
      ((hfrob L₁).trans (hfrob L₂).symm)
      ((hgl_eq L₁.2.2.2.2.2.2).trans (hgl_eq L₂.2.2.2.2.2.2).symm)⟩
  have hsurj : Function.Surjective ((sympFramedCrystLiftFunctor O M₀ νLift).map f) := fun L ↦ by
    obtain ⟨fil', hfil_map, hfil_sim⟩ :=
      exists_sympSim_lift_artinLocalAlg h2 f hf L.1.filFrame 1 (by simpa using L.2.1)
    obtain ⟨frob', hfrob_map, hfrob_sim⟩ := exists_sympSim_lift_artinLocalAlg h2 f hf L.1.divFrob
      (algebraMap O A'.obj.left νLift) (by simpa [AlgHom.commutes] using L.2.2.1)
    obtain ⟨fr', hfr_map, hfr_sim⟩ :=
      exists_sympSim_lift_artinLocalAlg h2 f hf L.1.frameSp 1 (by simpa using L.2.2.2.1)
    have hcomp : A.augmentation.toRingHom.comp f.hom.left.hom.toRingHom =
        A'.augmentation.toRingHom := congrArg AlgHom.toRingHom (ArtinLocalAlg.augmentation_comp f)
    refine ⟨⟨⟨fil', frob', fr'⟩, ⟨hfil_sim, hfrob_sim, hfr_sim,
      by rw [← hcomp, Matrix.GeneralLinearGroup.map_comp, MonoidHom.comp_apply, hfil_map]
         exact L.2.2.2.2.1,
      by
        have hcompM : A'.augmentation.toRingHom.mapMatrix frob'.1 =
            A.augmentation.toRingHom.mapMatrix (f.hom.left.hom.toRingHom.mapMatrix frob'.1) :=
          Matrix.ext fun a b ↦
            (congrArg (fun φ : A'.obj.left →+* k ↦ φ (frob'.1 a b)) hcomp).symm
        have hfrob_mat : f.hom.left.hom.toRingHom.mapMatrix frob'.1 = L.1.divFrob.1 :=
          Matrix.ext fun i j ↦ congrFun (congrFun (congrArg
            (fun g : Matrix.GeneralLinearGroup (Fin 4) A.obj.left ↦ g.1) hfrob_map) i) j
        rw [hcompM, hfrob_mat]; exact L.2.2.2.2.2.1,
      by rw [← hcomp, Matrix.GeneralLinearGroup.map_comp, MonoidHom.comp_apply, hfr_map]
         exact L.2.2.2.2.2.2⟩⟩,
      Subtype.ext (SympFramedCrystLift.ext hfil_map hfrob_map hfr_map)⟩
  have hps := mvPowerSeries_domain_and_map_inj O Function.injective_id sympCrystFramedRelDim
  have hrank : Module.finrank O (augIdealMvPowerSeries O sympCrystFramedRelDim).Cotangent = 14 :=
    (LinearEquiv.finrank_eq (augIdealCotangentEquiv O sympCrystFramedRelDim)).trans
      (Module.finrank_fin_fun O)
  exact ⟨hnonempty, hsub, hsurj, hps.1, hps.2.1, hrank,
    fun x ↦ (artinMaxIdealEval_smooth f hf x).2.2⟩

end LocalBlochKatoAndSmoothDeformation

/-! ### 4. Ground Realization at Weight `(6, 3)`, `ℓ = 11` and Sharpness Checks -/

section GroundAndSharpness

/-- Concrete regular-weight symplectic Fontaine--Laffaille module at genus-$2$ Siegel weight
`w = (6, 3)` (Hodge--Tate weights `{0, 1, 5, 6}`) and prime `ℓ = 11` (`6 < 10`) over `ZMod 11`,
with divided Frobenius `symplecticJ4 (ZMod 11)` and similitude `1`. -/
@[expose]
def groundSympFLWeight63 : SymplecticFLModule (ZMod 11) where
  wt := ⟨6, 3⟩
  prime := 11
  frobMat := symplecticJ4 (ZMod 11)
  similitude := 1

/-- **Concrete Ground Realization (`w = (6, 3)`, `ℓ = 11`)**: `groundSympFLWeight63` satisfies
`IsSymplecticFontaineLaffaille`, strong divisibility, Lagrangian middle filtration `Fil^5`,
exact adjoint filtration ranks `dim Fil^0 = 6`, `dim(sp₄ / Fil^0) = 4`, vanishing invariants
`dim H⁰ = 0`, and exact tangent dimensions `dim H¹_f = 4`, `dim T_v^{□,crys,ν} = 14`. -/
theorem ground_siegelFontaineLaffaille_weight63_l11 :
    let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
    ∃ hM : IsSymplecticFontaineLaffaille groundSympFLWeight63,
      IsShortStronglyDivisible groundSympFLWeight63.toDividedFrob ∧
      groundSympFLWeight63.pairing.orthogonal
        (groundSympFLWeight63.toDividedFrob.toFiltered.fil 5) =
        groundSympFLWeight63.toDividedFrob.toFiltered.fil 5 ∧
      Module.finrank (ZMod 11) (sp4AdjointFil (ZMod 11) ⟨6, 3⟩ 0) = 6 ∧
      Module.finrank (ZMod 11)
        (sp4LieSubmodule (ZMod 11) ⧸ sp4AdjointFil (ZMod 11) ⟨6, 3⟩ 0) = 4 ∧
      Module.finrank (ZMod 11) (sp4FLH0 groundSympFLWeight63 hM) = 0 ∧
      Module.finrank (ZMod 11) (sp4FLH1f groundSympFLWeight63 hM) = 4 ∧
      Module.finrank (ZMod 11) (sp4FramedFLTangent groundSympFLWeight63 hM) = 14 := by
  intro _
  have h2 : (2 : ZMod 11) ≠ 0 := by decide
  have hsim : IsSymplecticSimilitude4 (symplecticJ4 (ZMod 11)) 1 := by
    change (symplecticJ4 (ZMod 11)).transpose * symplecticJ4 (ZMod 11) * symplecticJ4 (ZMod 11) =
      (1 : ZMod 11) • symplecticJ4 (ZMod 11)
    rw [symplecticJ4_transpose, Matrix.neg_mul, symplecticJ4_mul_self, neg_neg, Matrix.one_mul,
      one_smul]
  have hM : IsSymplecticFontaineLaffaille groundSympFLWeight63 :=
    ⟨⟨⟨by decide, by decide⟩, by decide, by decide⟩, hsim, isUnit_one⟩
  have hsd := isSymplecticFontaineLaffaille_strongDiv_and_lagrangian hM
  have hfil := sp4AdjointFil_regular_dims_and_duality (ZMod 11) h2 hM.1.1
  have hbk := sp4_blochKato_tangent_dim_and_framed_relDim h2 groundSympFLWeight63 hM
  have hH0_bot : sp4FLH0 groundSympFLWeight63 hM = ⊥ := by
    rw [eq_bot_iff]; intro X hX; rw [Submodule.mem_bot]
    have hdiff : (sp4FLDiff groundSympFLWeight63 hM X).1 = 0 := congrArg Subtype.val hX
    have hΦinv : (↑(groundSympFLWeight63.frobGL hM)⁻¹ : Matrix (Fin 4) (Fin 4) (ZMod 11)) =
        -symplecticJ4 (ZMod 11) := by
      have h1 : (groundSympFLWeight63.frobGL hM).1 * (-symplecticJ4 (ZMod 11)) = 1 := by
        rw [SymplecticFLModule.frobGL_val]
        change symplecticJ4 (ZMod 11) * (-symplecticJ4 (ZMod 11)) = 1
        rw [Matrix.mul_neg, symplecticJ4_mul_self, neg_neg]
      calc (↑(groundSympFLWeight63.frobGL hM)⁻¹ : Matrix (Fin 4) (Fin 4) (ZMod 11))
          = (↑(groundSympFLWeight63.frobGL hM)⁻¹ : Matrix (Fin 4) (Fin 4) (ZMod 11)) *
              ((groundSympFLWeight63.frobGL hM).1 * (-symplecticJ4 (ZMod 11))) := by
              rw [h1, Matrix.mul_one]
        _ = -symplecticJ4 (ZMod 11) := by rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
    have heq : X.1.1 = symplecticJ4 (ZMod 11) * (sp4LeviProj (ZMod 11) X.1).1 *
        (-symplecticJ4 (ZMod 11)) := by
      rw [sp4FLDiff_apply_val, hΦinv] at hdiff; exact sub_eq_zero.mp hdiff
    let v : Fin 10 → ZMod 11 := (sp4CoordEquiv (ZMod 11)).symm X.1
    have hv : (sp4CoordEquiv (ZMod 11) v : Matrix (Fin 4) (Fin 4) (ZMod 11)) = X.1.1 :=
      congrArg Subtype.val ((sp4CoordEquiv (ZMod 11)).apply_symm_apply X.1)
    have hD : (sp4LeviProj (ZMod 11) X.1).1 = Matrix.diagonal ![-v 3, -v 5, v 5, v 3] := by
      rw [sp4LeviProj_apply_val, ← hv]
      ext i j; fin_cases i <;> fin_cases j <;> simp [sp4CoordEquiv_apply_val, Matrix.diagonal]
    have hJDJ : symplecticJ4 (ZMod 11) * Matrix.diagonal ![-v 3, -v 5, v 5, v 3] *
        (-symplecticJ4 (ZMod 11)) = Matrix.diagonal ![v 3, v 5, -v 5, -v 3] := by
      rcases symplecticJ4_entries (ZMod 11) with ⟨⟨e00, e01, e02, e03⟩, ⟨e10, e11, e12, e13⟩,
        ⟨e20, e21, e22, e23⟩, ⟨e30, e31, e32, e33⟩⟩
      rw [Matrix.mul_neg]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, e00, e01, e02, e03, e10, e11, e12, e13,
          e20, e21, e22, e23, e30, e31, e32, e33, Matrix.diagonal]
    rw [← hv, hD, hJDJ] at heq
    have hIJ : ∀ i j : Fin 4, (sp4CoordEquiv (ZMod 11) v).1 i j =
        (Matrix.diagonal ![v 3, v 5, -v 5, -v 3] : Matrix (Fin 4) (Fin 4) (ZMod 11)) i j :=
      fun i j ↦ congrFun (congrFun heq i) j
    have hv3 : v 3 = 0 := by
      have h00 : -v 3 = v 3 := by simpa [sp4CoordEquiv_apply_val, Matrix.diagonal] using hIJ 0 0
      exact (mul_eq_zero.mp (by linear_combination -h00 : (2 : ZMod 11) * v 3 = 0)).resolve_left h2
    have hv5 : v 5 = 0 := by
      have h11 : -v 5 = v 5 := by simpa [sp4CoordEquiv_apply_val, Matrix.diagonal] using hIJ 1 1
      exact (mul_eq_zero.mp (by linear_combination -h11 : (2 : ZMod 11) * v 5 = 0)).resolve_left h2
    have hcoord0 : v = 0 := by
      ext i
      match i with
      | 0 => simpa [sp4CoordEquiv_apply_val, Matrix.diagonal] using hIJ 3 0
      | 1 => simpa [sp4CoordEquiv_apply_val, Matrix.diagonal] using hIJ 3 1
      | 2 => simpa [sp4CoordEquiv_apply_val, Matrix.diagonal] using hIJ 3 2
      | 3 => exact hv3 | 4 => simpa [sp4CoordEquiv_apply_val, Matrix.diagonal] using hIJ 2 1
      | 5 => exact hv5 | 6 => simpa [sp4CoordEquiv_apply_val, Matrix.diagonal] using hIJ 2 3
      | 7 => simpa [sp4CoordEquiv_apply_val, Matrix.diagonal] using hIJ 1 2
      | 8 => simpa [sp4CoordEquiv_apply_val, Matrix.diagonal] using hIJ 1 3
      | 9 => simpa [sp4CoordEquiv_apply_val, Matrix.diagonal] using hIJ 0 3
    apply Subtype.ext; apply Subtype.ext; rw [← hv, hcoord0, map_zero]; rfl
  have hH0_rank : Module.finrank (ZMod 11) (sp4FLH0 groundSympFLWeight63 hM) = 0 := by
    rw [hH0_bot, finrank_bot]
  exact ⟨hM, hsd.2.2.1, hsd.2.2.2.2.2.2.2, hfil.2.2.1, hfil.2.2.2.2.1, hH0_rank,
    hbk.2.2.2 hH0_rank, hbk.2.2.1⟩

/-- **Sharpness Counterexamples**:
1. Outside Fontaine--Laffaille range (`k₁ + k₂ - 3 ≥ ℓ - 1`): `¬ IsRegularSiegelFLRange ⟨6, 3⟩ 7`.
2. Irregular weight collision (`k₂ = 2`): `¬ IsRegularWt ⟨6, 2⟩`, `dim Fil^0 = 7 ≠ 6`,
   `dim(sp₄ / Fil^0) = 3 ≠ 4`.
3. Non-symplectic failures: `Matrix.single 0 0 1 ∉ sp4LieSubmodule (ZMod 11)`,
   `diag(1, 2, 1, 1)` fails `IsSymplecticSimilitude4 _ 1`, and `crystFramedRelDim 1 4 = 22 ≠ 14`. -/
theorem siegelFontaineLaffaille_sharpness_counterexamples :
    IsRegularWt ⟨6, 3⟩ ∧ ¬ IsRegularSiegelFLRange ⟨6, 3⟩ 7 ∧ ¬ IsRegularWt ⟨6, 2⟩ ∧
      Module.finrank (ZMod 11) (sp4AdjointFil (ZMod 11) ⟨6, 2⟩ 0) = 7 ∧
      Module.finrank (ZMod 11)
        (sp4LieSubmodule (ZMod 11) ⧸ sp4AdjointFil (ZMod 11) ⟨6, 2⟩ 0) = 3 ∧
      Matrix.single (0 : Fin 4) (0 : Fin 4) (1 : ZMod 11) ∉ sp4LieSubmodule (ZMod 11) ∧
      ¬ IsSymplecticSimilitude4
          (Matrix.diagonal (![1, 2, 1, 1] : Fin 4 → ZMod 11)) (1 : ZMod 11) ∧
      crystFramedRelDim 1 4 = 22 ∧ crystFramedRelDim 1 4 ≠ sympCrystFramedRelDim := by
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hfil7 : Module.finrank (ZMod 11) (sp4AdjointFil (ZMod 11) ⟨6, 2⟩ 0) = 7 := by
    refine (finrank_sp4Submodule_of_coordMask (sp4AdjointFil (ZMod 11) ⟨6, 2⟩ 0)
      ({2, 3, 5, 6, 7, 8, 9} : Finset (Fin 10)) fun v ↦ ?_).trans (by decide)
    change (∀ i j : Fin 4, siegelWeightInt ⟨6, 2⟩ j - siegelWeightInt ⟨6, 2⟩ i < 0 →
        (sp4CoordEquiv (ZMod 11) v).1 i j = 0) ↔
      ∀ i, i ∉ ({2, 3, 5, 6, 7, 8, 9} : Finset (Fin 10)) → v i = 0
    rw [sp4CoordEquiv_apply_val]
    refine ⟨fun h i hi ↦ ?_, fun hv i j hij ↦ ?_⟩
    · match i with
      | 0 => exact h 3 0 (by decide) | 1 => exact h 3 1 (by decide) | 4 => exact h 2 1 (by decide)
      | 2 | 3 | 5 | 6 | 7 | 8 | 9 => exact absurd (by decide) hi
    · match i, j with
      | 2, 0 => exact hv 1 (by decide) | 2, 1 => exact hv 4 (by decide)
      | 3, 0 => exact hv 0 (by decide) | 3, 1 => exact hv 1 (by decide)
      | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 1 | 1, 2 | 1, 3 | 2, 2 | 2, 3 | 3, 2 | 3, 3 =>
          exact absurd hij (by decide)
  have hq3 : Module.finrank (ZMod 11)
      (sp4LieSubmodule (ZMod 11) ⧸ sp4AdjointFil (ZMod 11) ⟨6, 2⟩ 0) = 3 := by
    have _ : Module.Finite (ZMod 11) (sp4LieSubmodule (ZMod 11)) :=
      Module.Finite.equiv (sp4CoordEquiv (ZMod 11))
    have hs := Submodule.finrank_quotient_add_finrank (sp4AdjointFil (ZMod 11) ⟨6, 2⟩ 0)
    rw [hfil7, finrank_sp4LieSubmodule (ZMod 11)] at hs; omega
  have hnotSp : Matrix.single (0 : Fin 4) (0 : Fin 4) (1 : ZMod 11) ∉
      sp4LieSubmodule (ZMod 11) := fun hmem ↦ by
    have htr := (sp4_trace_zero_and_commutator_mem hmem hmem).1
    rw [show (Matrix.single (0 : Fin 4) (0 : Fin 4) (1 : ZMod 11)).trace = 1 by
      simp [Matrix.trace]] at htr
    exact one_ne_zero htr
  have hnotSim : ¬ IsSymplecticSimilitude4
      (Matrix.diagonal (![1, 2, 1, 1] : Fin 4 → ZMod 11)) (1 : ZMod 11) := fun hsim ↦ by
    have h12 : (2 : ZMod 11) = 1 := by
      have h := congrFun (congrFun hsim 1) 2
      have hJ : symplecticJ4 (ZMod 11) 1 2 = 1 := rfl
      rw [Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul,
        Matrix.smul_apply, smul_eq_mul, hJ] at h; simpa using h
    exact absurd h12 (by decide)
  exact ⟨⟨by norm_num, by norm_num⟩, fun h ↦ by have := h.2.2; norm_num at this,
    fun h ↦ by have := h.1; norm_num at this, hfil7, hq3, hnotSp, hnotSim, by decide, by decide⟩

end GroundAndSharpness

end PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelFontaineLaffaille
