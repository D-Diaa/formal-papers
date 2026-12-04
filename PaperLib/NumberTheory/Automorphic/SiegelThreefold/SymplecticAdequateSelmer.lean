/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import PaperLib.NumberTheory.Automorphic.CrysSpinWeight4
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SymplecticAdequateBase
public import PaperLib.NumberTheory.Automorphic.SymplecticGsp4.SiegelBorelContraction
public import PaperLib.NumberTheory.GaloisDeformation.BorelQuotientGsp4
public import PaperLib.NumberTheory.GaloisDeformation.OddSymplecticBal
public import PaperLib.NumberTheory.GaloisDeformation.SmoothCrystLocal
public import PaperLib.NumberTheory.GaloisDeformation.SorensenRaiseGp4
public import PaperLib.NumberTheory.GaloisDeformation.SymplecticDefRing
public import PaperLib.NumberTheory.GaloisDeformation.ThorneDualVanish

import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Symplectic Ramakrishna Auxiliary Primes, Dual Selmer Annihilation, and Local-Global Balance

This module builds the cohomological and local deformation infrastructure for symplectic
Ramakrishna and Khare--Wintenberger adequate lifting into $\mathrm{GSp}_4$, under strictly
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `IsSympSteinbergAuxPrime`, `antiDiagKlingenSteinberg`, `antiDiagSiegelSteinberg`,
  `IsSympSmoothOrdAuxPrime`: symplectic Steinberg and smooth-ordinary auxiliary prime conditions
  in anti-diagonal $J_4$-coordinates.
* `sp4TraceFunctional`, `sympDualSelmerCut`: trace-duality functionals on dual Selmer spaces
  $H^1_{\mathcal{L}^\perp}$ and annihilator subspaces cut out by auxiliary Ramakrishna places.
* `klingenRegularWeights`, `klingenHodgeGrading`, `klingenWeightQuad`, `klingenSiegelWeight`:
  regular Klingen--Siegel Hodge--Tate weights $(0, 1, 2m + 1, 2m + 2)$ of Siegel weight
  $(2m + 2, 3)$ ($m \ge 1$).
* `antiDiagOddConj`, `antiDiagOddConjGL`, `antiDiagOddAdjoint`, `antiDiagOddPlusSubmodule`,
  `antiDiagOddMinusSubmodule`: anti-diagonal odd complex conjugation $\mathrm{diag}(1, -1, 1, -1)$
  matching the Klingen CM Galois seed and its $+1$/$-1$ adjoint eigensubmodules on
  $\mathfrak{sp}_4(K)$.
* `ramakrishnaGlobalExcess`: global fixed-similitude Greenberg--Wiles--Ramakrishna
  tangent/obstruction balance across crystalline, Steinberg, smooth-ordinary, and archimedean
  places.

## Main results

* `antiDiagKlingenSteinberg_spec`, `antiDiagSiegelSteinberg_spec`,
  `tameInertia_of_sympSmoothOrdAuxPrime`: verification of Steinberg monodromy, symplectic
  similitude, Lie membership, and tame inertia Sylow $\ell$-subgroups.
* `exists_single_sp4_ramakrishna_drop`, `ramakrishna_symplectic_dual_selmer_annihilation`,
  `ramakrishna_dual_selmer_annihilation_of_adequate`, `sympDualSelmerCut_ne_bot_of_lt_finrank`:
  adequacy-driven annihilation of $H^1_{\mathcal{L}^\perp}$ in $\dim H^1_{\mathcal{L}^\perp}$
  auxiliary places and exact sharpness lower bound.
* `klingenRegularWeights_crys_and_fl`: simultaneous verification of `CrysSpinWeight4.IsRegularWt`,
  `SmoothCrystLocal.IsStrictlyOrderedFLWeight`, `SymplecticDefRing.IsCrystallineRange`,
  `BorelQuotientGsp4.IsRegularSymplecticHodge`, Borel filtration dimension $6$, flag quotient
  dimension $4$, and local framed Selmer excess $4 d_v$.
* `finrank_antiDiagOddSubmodules`: over any field $K$ with $(2 : K) \ne 0$,
  $\dim_K \mathfrak{sp}_4(K)^{c = +1} = 4$ and $\dim_K \mathfrak{sp}_4(K)^{c = -1} = 6$,
  giving `IsCompl` decomposition $4 + 6 = 10$.
* `symplectic_ramakrishna_euler_balance`: exact fixed-similitude local-global tangent/obstruction
  balance $h^1 - h^2 = 4 d - 4 d + 2 q = 2 q \ge 0$ (in particular $h^1 - h^2 = 0 \ge 0$ for pure
  Ramakrishna Steinberg auxiliary sets, yielding unobstructedness once $H^1_{\mathcal{L}_Q^\perp}
  = 0$).

## References

* R. Ramakrishna, *Deforming Galois representations and the conjectures of Serre and
  Fontaine--Mazur*, Ann. of Math. (2) **156** (2002), 115--154.
* C. Khare and J.-P. Wintenberger, *On Serre's conjecture for 2-dimensional mod $p$
  representations of $\mathrm{Gal}(\overline{\mathbb{Q}}/\mathbb{Q})$*, Ann. of Math. (2) **169**
  (2009), 229--253.
* A. Genestier and J. Tilouine, *Systèmes de Taylor--Wiles pour $\mathrm{GSp}_4$*, Astérisque
  **302** (2005), 177--290.
* G. Boxer, F. Calegari, T. Gee, and V. Pilloni, *Abelian surfaces over totally real fields are
  potentially modular*, Publ. Math. IHÉS **134** (2021), 153--501.
* J. Thorne, *On the adequacy of Galois representations and applications to potential modularity*,
  J. Inst. Math. Jussieu **11** (2012), 855--920.
-/

public section

noncomputable section

open Matrix
open NumberTheory.Automorphic.CrysSpinWeight4
open NumberTheory.GaloisDeformation.BorelQuotientGsp4
  hiding sp4LieSubmodule finrank_sp4LieSubmodule borelGsp4Submodule borelSp4Submodule
open NumberTheory.GaloisDeformation.OddSymplecticBal
  hiding trace_eq_zero_of_mem_sp4
open NumberTheory.GaloisDeformation.SmoothCrystLocal
open NumberTheory.GaloisDeformation.SorensenRaiseGp4
open NumberTheory.GaloisDeformation.SymplecticDefRing
  hiding sp4CoordEquiv trace_eq_zero_of_mem_sp4 borelSp4Submodule borelGsp4Submodule
open NumberTheory.GaloisDeformation.ThorneDualVanish
open NumberTheory.GaloisRepresentations.ThorneAdequateAvoid
open PaperLib.NumberTheory.Automorphic.SymplecticGsp4.SymplecticSpinorCharpoly
open PaperLib.NumberTheory.Automorphic.SymplecticGsp4.SiegelBorelContraction
open PaperLib.NumberTheory.Automorphic.SiegelThreefold.SymplecticAdequateBase
open scoped BigOperators Matrix

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold.SymplecticAdequateSelmer

/-! ### 1. Symplectic Auxiliary Ramakrishna Primes and Dual Selmer Annihilation -/

section RamakrishnaDualSelmer

private theorem symplecticJ4_eq_mat_selmer (R : Type*) [CommRing R] :
    symplecticJ4 R = !![0, 0, 0, 1; 0, 0, 1, 0; 0, -1, 0, 0; -1, 0, 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private theorem isSymplecticSimilitude4_diag {R : Type*} [CommRing R]
    (d : Fin 4 → R) (ν : R) (h03 : d 0 * d 3 = ν) (h12 : d 1 * d 2 = ν) :
    IsSymplecticSimilitude4 (Matrix.diagonal d) ν := by
  change (Matrix.diagonal d)ᵀ * symplecticJ4 R * Matrix.diagonal d = ν • symplecticJ4 R
  rw [Matrix.diagonal_transpose, symplecticJ4_eq_mat_selmer R]
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp [h03, h12, mul_comm]

private theorem sp4Lie_rel_entry {R : Type*} [CommRing R]
    (X : Matrix (Fin 4) (Fin 4) R) (i j : Fin 4) :
    (Xᵀ * symplecticJ4 R + symplecticJ4 R * X) i j =
      (match j with | 0 => -X 3 i | 1 => -X 2 i | 2 => X 1 i | 3 => X 0 i) +
      (match i with | 0 => X 3 j | 1 => X 2 j | 2 => -X 1 j | 3 => -X 0 j) := by
  rw [symplecticJ4_eq_mat_selmer R]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.vecMul, dotProduct, Fin.sum_univ_four]

/-- Symplectic Ramakrishna/Steinberg auxiliary prime condition: a prime $q \ne \ell$ ($\ell \ge 5$)
equipped with a Steinberg Frobenius-monodromy pair $(F, N)$ with
$F \in \mathrm{GSp}_4(\mathbb{F}_\ell)$ and $N \in \mathfrak{sp}_4(\mathbb{F}_\ell)$ satisfying
$N \ne 0$, $N^2 = 0$, $F N = q N F$. -/
@[expose]
def IsSympSteinbergAuxPrime (ℓ : ℕ) (P : SteinbergPair (ZMod ℓ)) : Prop :=
  Nat.Prime ℓ ∧ 5 ≤ ℓ ∧ Nat.Prime P.qNat ∧ P.qNat ≠ ℓ ∧
    IsSteinbergMonod P ∧
    (∃ ν : (ZMod ℓ)ˣ, IsSymplecticSimilitude4 P.frob (ν : ZMod ℓ)) ∧
    P.monod ∈ sp4LieSubmodule (ZMod ℓ)

/-- Explicit anti-diagonal Klingen-Steinberg pair $(F, N)$ over any commutative ring `R` with
$F = \mathrm{diag}(q a, b, q a^2 b^{-1}, a)$ and $N = E_{0, 3} \in \mathfrak{sp}_4(R)$. -/
@[expose]
def antiDiagKlingenSteinberg {R : Type*} [CommRing R] (q : ℕ) (a : R) (b : Rˣ) :
    SteinbergPair R where
  frob := Matrix.diagonal ![(q : R) * a, (b : R), (q : R) * a * a * ((b⁻¹ : Rˣ) : R), a]
  monod := Matrix.single (0 : Fin 4) (3 : Fin 4) (1 : R)
  qNat := q

/-- Explicit anti-diagonal Siegel-Steinberg pair $(F, N)$ over any commutative ring `R` with
$F = \mathrm{diag}(q a, q b, a, b)$ and $N = E_{0, 2} + E_{1, 3} \in \mathfrak{sp}_4(R)$. -/
@[expose]
def antiDiagSiegelSteinberg {R : Type*} [CommRing R] (q : ℕ) (a b : R) :
    SteinbergPair R where
  frob := Matrix.diagonal ![(q : R) * a, (q : R) * b, a, b]
  monod := Matrix.single (0 : Fin 4) (2 : Fin 4) (1 : R) +
    Matrix.single (1 : Fin 4) (3 : Fin 4) (1 : R)
  qNat := q

/-- `antiDiagKlingenSteinberg` satisfies `IsSteinbergMonod`, symplectic similitude
$\nu = q a^2$, Lie membership $N \in \mathfrak{sp}_4(R)$, and `HasSteinbergRatio`. -/
theorem antiDiagKlingenSteinberg_spec {R : Type*} [CommRing R] [Nontrivial R]
    {q : ℕ} (hq : 2 ≤ q) (a : R) (b : Rˣ) :
    IsSteinbergMonod (antiDiagKlingenSteinberg q a b) ∧
      IsSymplecticSimilitude4 (antiDiagKlingenSteinberg q a b).frob ((q : R) * a * a) ∧
      (antiDiagKlingenSteinberg q a b).monod ∈ sp4LieSubmodule R ∧
      HasSteinbergRatio q ![(q : R) * a, (b : R), (q : R) * a * a * ((b⁻¹ : Rˣ) : R), a] := by
  refine ⟨⟨hq, ?_, ?_, ?_⟩, ?_, ?_, ⟨0, 3, by decide, rfl⟩⟩
  · intro h0
    have h03 := congrFun (congrFun h0 0) 3
    simp [antiDiagKlingenSteinberg] at h03
  · exact Matrix.single_mul_single_of_ne (c := (1 : R)) 0 3 0 (by decide) 1
  · ext i j
    fin_cases i
    all_goals fin_cases j
    all_goals simp [antiDiagKlingenSteinberg, Matrix.mul_apply, Fin.sum_univ_four]
  · refine isSymplecticSimilitude4_diag _ ((q : R) * a * a) rfl ?_
    change (b : R) * ((q : R) * a * a * ((b⁻¹ : Rˣ) : R)) = (q : R) * a * a
    calc
      (b : R) * ((q : R) * a * a * ((b⁻¹ : Rˣ) : R))
          = ((q : R) * a * a) * ((b : R) * ((b⁻¹ : Rˣ) : R)) := by ring
      _ = (q : R) * a * a := by rw [Units.mul_inv, mul_one]
  · change _ = 0
    ext i j
    rw [sp4Lie_rel_entry]
    fin_cases i
    all_goals fin_cases j
    all_goals simp [antiDiagKlingenSteinberg]

/-- `antiDiagSiegelSteinberg` satisfies `IsSteinbergMonod`, symplectic similitude
$\nu = q a b$, Lie membership $N \in \mathfrak{sp}_4(R)$, and `HasSteinbergRatio`. -/
theorem antiDiagSiegelSteinberg_spec {R : Type*} [CommRing R] [Nontrivial R]
    {q : ℕ} (hq : 2 ≤ q) (a b : R) :
    IsSteinbergMonod (antiDiagSiegelSteinberg q a b) ∧
      IsSymplecticSimilitude4 (antiDiagSiegelSteinberg q a b).frob ((q : R) * a * b) ∧
      (antiDiagSiegelSteinberg q a b).monod ∈ sp4LieSubmodule R ∧
      HasSteinbergRatio q ![(q : R) * a, (q : R) * b, a, b] := by
  refine ⟨⟨hq, ?_, ?_, ?_⟩, ?_, ?_, ⟨0, 2, by decide, rfl⟩⟩
  · intro h0
    have h02 := congrFun (congrFun h0 0) 2
    simp [antiDiagSiegelSteinberg] at h02
  · ext i j
    fin_cases i
    all_goals fin_cases j
    all_goals simp [antiDiagSiegelSteinberg, Matrix.mul_apply, Fin.sum_univ_four]
  · ext i j
    fin_cases i
    all_goals fin_cases j
    all_goals simp [antiDiagSiegelSteinberg, Matrix.mul_apply, Fin.sum_univ_four]
  · exact isSymplecticSimilitude4_diag _ ((q : R) * a * b) rfl (by dsimp; ring)
  · change _ = 0
    ext i j
    rw [sp4Lie_rel_entry]
    fin_cases i
    all_goals fin_cases j
    all_goals simp [antiDiagSiegelSteinberg]

/-- Symplectic smooth-ordinary (Taylor--Wiles) auxiliary prime condition: $q \equiv 1 \pmod{\ell^N}$
with a regular semisimple symplectic Frobenius $F \in \mathrm{GSp}_4(\mathbb{F}_\ell)$ having four
distinct simple eigenvalues $\alpha_0, \alpha_1, \alpha_2, \alpha_3$. -/
@[expose]
def IsSympSmoothOrdAuxPrime (ℓ N q : ℕ) [Fact ℓ.Prime]
    (F : Matrix (Fin 4) (Fin 4) (ZMod ℓ)) (ν : (ZMod ℓ)ˣ) (α : Fin 4 → ZMod ℓ) : Prop :=
  IsAuxiliaryPrime ℓ N q ∧ IsSymplecticSimilitude4 F (ν : ZMod ℓ) ∧
    Function.Injective α ∧ ∀ i : Fin 4, IsSimpleEigenroot F (α i)

/-- Every symplectic smooth-ordinary auxiliary prime supplies a tame inertia element of exact order
$\ell^N$ in $(\mathbb{Z}/q\mathbb{Z})^\times$ and a Sylow $\ell$-subgroup of order divisible by
$\ell^N$. -/
theorem tameInertia_of_sympSmoothOrdAuxPrime {ℓ N q : ℕ} [Fact ℓ.Prime] [Fact q.Prime]
    {F : Matrix (Fin 4) (Fin 4) (ZMod ℓ)} {ν : (ZMod ℓ)ˣ} {α : Fin 4 → ZMod ℓ}
    (haux : IsSympSmoothOrdAuxPrime ℓ N q F ν α) (S : Sylow ℓ (ZMod q)ˣ) :
    (∃ u : (ZMod q)ˣ, orderOf u = ℓ ^ N) ∧ ℓ ^ N ∣ Nat.card S ∧ 1 < Nat.card S :=
  tameInertia_and_sylow_of_auxiliaryPrime haux.1 S

/-- Local symplectic trace functional $v \mapsto \mathrm{tr}(\mathrm{res}_i(v) \cdot Y)$ on a
dual-Selmer ambient vector space `V` evaluated against `Y ∈ sp4LieSubmodule K`. -/
@[expose]
def sp4TraceFunctional {K V I : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    (resEval : V →ₗ[K] (I → sp4LieSubmodule K)) (i : I) (Y : sp4LieSubmodule K) :
    V →ₗ[K] K where
  toFun v := ((resEval v i).1 * Y.1).trace
  map_add' v₁ v₂ := by
    rw [map_add, Pi.add_apply, Submodule.coe_add, Matrix.add_mul, Matrix.trace_add]
  map_smul' c v := by
    rw [map_smul, Pi.smul_apply, Submodule.coe_smul, Matrix.smul_mul, Matrix.trace_smul,
      smul_eq_mul, RingHom.id_apply, smul_eq_mul]

/-- Pointwise evaluation formula for `sp4TraceFunctional`. -/
@[simp]
theorem sp4TraceFunctional_apply {K V I : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    (resEval : V →ₗ[K] (I → sp4LieSubmodule K)) (i : I) (Y : sp4LieSubmodule K) (v : V) :
    sp4TraceFunctional resEval i Y v = ((resEval v i).1 * Y.1).trace :=
  rfl

/-- Dual Selmer subspace $H^1_{\mathcal{L}_Q^\perp} \le S$ cut out by a finite list `Q` of
auxiliary Ramakrishna places `(i, Y)` with $Y \in \mathfrak{sp}_4(K)$. -/
@[expose]
def sympDualSelmerCut {K V I : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    (S : Submodule K V) (resEval : V →ₗ[K] (I → sp4LieSubmodule K))
    (Q : List (I × sp4LieSubmodule K)) : Submodule K V :=
  match Q with
  | [] => S
  | p :: rest => sympDualSelmerCut (S ⊓ LinearMap.ker (sp4TraceFunctional resEval p.1 p.2))
      resEval rest

/-- Base equation `sympDualSelmerCut S resEval [] = S`. -/
@[simp]
theorem sympDualSelmerCut_nil {K V I : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    (S : Submodule K V) (resEval : V →ₗ[K] (I → sp4LieSubmodule K)) :
    sympDualSelmerCut S resEval [] = S :=
  rfl

/-- Cons step equation for `sympDualSelmerCut`. -/
@[simp]
theorem sympDualSelmerCut_cons {K V I : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    (S : Submodule K V) (resEval : V →ₗ[K] (I → sp4LieSubmodule K))
    (p : I × sp4LieSubmodule K) (rest : List (I × sp4LieSubmodule K)) :
    sympDualSelmerCut S resEval (p :: rest) =
      sympDualSelmerCut (S ⊓ LinearMap.ker (sp4TraceFunctional resEval p.1 p.2)) resEval rest :=
  rfl

/-- **Single symplectic Ramakrishna killing step**: over a field $K$ with $2 \ne 0$, if
$\dim_K S > 0$, `resEval` is injective on $S$, and each Chebotarev pool $P(i) \subseteq
\mathfrak{sp}_4(K)$ spans $\mathfrak{sp}_4(K)$, then some auxiliary place $(i, Y)$ with
$Y \in P(i)$ drops $\dim_K S$ by exactly $1$. -/
theorem exists_single_sp4_ramakrishna_drop {K V I : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (h2 : (2 : K) ≠ 0) {S : Submodule K V} (hpos : 0 < Module.finrank K S)
    (resEval : V →ₗ[K] (I → sp4LieSubmodule K)) (hinj : S ⊓ LinearMap.ker resEval = ⊥)
    {P : I → Set (sp4LieSubmodule K)} (hspan : ∀ i : I, Submodule.span K (P i) = ⊤) :
    ∃ (i : I) (Y : sp4LieSubmodule K),
      Y ∈ P i ∧
        Module.finrank K
            (S ⊓ LinearMap.ker (sp4TraceFunctional resEval i Y) : Submodule K V) + 1 =
          Module.finrank K S := by
  have hSne : S ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hpos
    omega
  obtain ⟨v, hvS, hvne⟩ := S.ne_bot_iff.mp hSne
  have hvres : resEval v ≠ 0 := fun h0 ↦ by
    have hmem : v ∈ S ⊓ LinearMap.ker resEval := ⟨hvS, LinearMap.mem_ker.mpr h0⟩
    rw [hinj, Submodule.mem_bot] at hmem
    exact hvne hmem
  have hex_i : ∃ i : I, resEval v i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hvres (funext hall)
  rcases hex_i with ⟨i, hvi⟩
  have hvi_mat : (resEval v i).1 ≠ 0 := fun h0 ↦ hvi (Subtype.ext h0)
  have hex_Y : ∃ Y ∈ P i, ((resEval v i).1 * Y.1).trace ≠ 0 := by
    by_contra hall
    push Not at hall
    let trForm : sp4LieSubmodule K →ₗ[K] K :=
      { toFun := fun Y ↦ ((resEval v i).1 * Y.1).trace
        map_add' := fun Y₁ Y₂ ↦ by
          change ((resEval v i).1 * (Y₁.1 + Y₂.1)).trace = _
          rw [Matrix.mul_add, Matrix.trace_add]
        map_smul' := fun c Y ↦ by
          change ((resEval v i).1 * (c • Y.1)).trace = c * ((resEval v i).1 * Y.1).trace
          rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] }
    have hle : Submodule.span K (P i) ≤ LinearMap.ker trForm := by
      rw [Submodule.span_le]
      exact fun Y hY ↦ hall Y hY
    rw [hspan i] at hle
    have hall_tr : ∀ Y ∈ sp4LieSubmodule K, ((resEval v i).1 * Y).trace = 0 := fun Y hY ↦
      hle (Submodule.mem_top : (⟨Y, hY⟩ : sp4LieSubmodule K) ∈ ⊤)
    exact hvi_mat (eq_zero_of_sp4_trace_zero h2 (resEval v i).2 hall_tr)
  rcases hex_Y with ⟨Y, hYP, htr_ne⟩
  let φ : S →ₗ[K] K := (sp4TraceFunctional resEval i Y).comp S.subtype
  have hφv : φ ⟨v, hvS⟩ ≠ 0 := htr_ne
  have hφ_surj : Function.Surjective φ := fun c ↦
    ⟨(c * (φ ⟨v, hvS⟩)⁻¹) • ⟨v, hvS⟩, by
      rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hφv, mul_one]⟩
  have hrk := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.mpr hφ_surj, finrank_top, Module.finrank_self] at hrk
  let W' : Submodule K V := S ⊓ LinearMap.ker (sp4TraceFunctional resEval i Y)
  let ψ : LinearMap.ker φ →ₗ[K] W' :=
    LinearMap.codRestrict W' (S.subtype.comp (LinearMap.ker φ).subtype)
      (fun x ↦ ⟨x.1.2, x.2⟩)
  let e : LinearMap.ker φ ≃ₗ[K] W' :=
    LinearEquiv.ofBijective ψ
      ⟨fun x y hxy ↦ Subtype.ext (Subtype.ext (congrArg (fun z : W' ↦ z.val) hxy)),
       fun y ↦ ⟨⟨⟨y.1, y.2.1⟩, y.2.2⟩, rfl⟩⟩
  rw [LinearEquiv.finrank_eq e] at hrk
  dsimp only [W'] at hrk
  exact ⟨i, Y, hYP, by omega⟩

/-- **Ramakrishna Symplectic Dual Selmer Annihilation Theorem**: over any field $K$ with
$2 \ne 0$, for any finite-dimensional dual Selmer subspace $S \le V$ with injective evaluation
`resEval` on $S$ and spanning Chebotarev pools $P(i) \subseteq \mathfrak{sp}_4(K)$, there exists
a finite list $Q$ of exact length $\dim_K S$ drawn from $P$ such that
`sympDualSelmerCut S resEval Q = ⊥`. -/
theorem ramakrishna_symplectic_dual_selmer_annihilation {K V I : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (h2 : (2 : K) ≠ 0) (S : Submodule K V)
    (resEval : V →ₗ[K] (I → sp4LieSubmodule K)) (hinj : S ⊓ LinearMap.ker resEval = ⊥)
    {P : I → Set (sp4LieSubmodule K)} (hspan : ∀ i : I, Submodule.span K (P i) = ⊤) :
    ∃ Q : List (I × sp4LieSubmodule K),
      Q.length = Module.finrank K S ∧ (∀ p ∈ Q, p.2 ∈ P p.1) ∧
        sympDualSelmerCut S resEval Q = ⊥ := by
  suffices hgen : ∀ (k : ℕ) (W : Submodule K V), Module.finrank K W = k →
      W ⊓ LinearMap.ker resEval = ⊥ →
      ∃ Q : List (I × sp4LieSubmodule K),
        Q.length = k ∧ (∀ p ∈ Q, p.2 ∈ P p.1) ∧ sympDualSelmerCut W resEval Q = ⊥ from
    hgen (Module.finrank K S) S rfl hinj
  intro k
  induction k with
  | zero =>
    intro W hW _
    exact ⟨[], rfl, fun _ hp ↦ (List.not_mem_nil hp).elim, Submodule.finrank_eq_zero.mp hW⟩
  | succ k ih =>
    intro W hW hinjW
    obtain ⟨i, Y, hYP, hdrop⟩ :=
      exists_single_sp4_ramakrishna_drop h2 (by omega : 0 < Module.finrank K W)
        resEval hinjW hspan
    let W' : Submodule K V := W ⊓ LinearMap.ker (sp4TraceFunctional resEval i Y)
    have hW' : Module.finrank K W' = k := by
      change Module.finrank K W' + 1 = Module.finrank K W at hdrop
      omega
    have hinjW' : W' ⊓ LinearMap.ker resEval = ⊥ := (Submodule.eq_bot_iff _).mpr fun x hx ↦ by
      have hxW : x ∈ W ⊓ LinearMap.ker resEval := ⟨hx.1.1, hx.2⟩
      rwa [hinjW, Submodule.mem_bot] at hxW
    obtain ⟨Q', hlen', hmem', hcut'⟩ := ih W' hW' hinjW'
    refine ⟨(i, Y) :: Q', by simp [hlen'], ?_, by simpa using hcut'⟩
    intro p hp
    exact (List.mem_cons.mp hp).elim (fun h ↦ h ▸ hYP) (hmem' p)

/-- **Adequacy-Driven Ramakrishna Dual Selmer Killing**: for any symplectic adequate subgroup
$\Gamma \le \mathrm{GSp}_4(\mathbb{F}_\ell)$ ($\ell > 10$), the symplectic projections of
prime-to-$\ell$ elements of $\Gamma$ kill any finite-dimensional dual Selmer group
$S = H^1_{\mathcal{L}^\perp}$ in $\dim_{\mathbb{F}_\ell} S$ auxiliary places. -/
theorem ramakrishna_dual_selmer_annihilation_of_adequate {ℓ : ℕ} [Fact ℓ.Prime]
    {Γ : Subgroup (Matrix.GeneralLinearGroup (Fin 4) (ZMod ℓ))}
    (hadeq : IsSymplecticAdequate ℓ Γ)
    {V I : Type*} [AddCommGroup V] [Module (ZMod ℓ) V] [FiniteDimensional (ZMod ℓ) V]
    (S : Submodule (ZMod ℓ) V)
    (resEval : V →ₗ[ZMod ℓ] (I → sp4LieSubmodule (ZMod ℓ)))
    (hinj : S ⊓ LinearMap.ker resEval = ⊥) :
    ∃ Q : List (I × sp4LieSubmodule (ZMod ℓ)),
      Q.length = Module.finrank (ZMod ℓ) S ∧
        (∀ p ∈ Q, p.2 ∈ sp4LieProj (ZMod ℓ) '' coprimeElems ℓ Γ) ∧
        sympDualSelmerCut S resEval Q = ⊥ := by
  have hgt : thorneBound 4 < ℓ := hadeq.1
  rw [thorneBound_apply] at hgt
  have h2 : (2 : ZMod ℓ) ≠ 0 := by
    intro h0
    have hle : ℓ ≤ 2 := Nat.le_of_dvd (by omega)
      ((ZMod.natCast_eq_zero_iff 2 ℓ).mp (by simpa using h0))
    omega
  exact ramakrishna_symplectic_dual_selmer_annihilation h2 S resEval hinj
    (P := fun _ ↦ sp4LieProj (ZMod ℓ) '' coprimeElems ℓ Γ)
    (fun _ ↦ sp4LieProj_coprimeElems_span_top hadeq)

/-- **Sharpness lower bound on auxiliary prime count**: every auxiliary place drops the dual Selmer
dimension by at most $1$, so fewer than $\dim_K S$ auxiliary places cannot annihilate $S$. -/
theorem sympDualSelmerCut_ne_bot_of_lt_finrank {K V I : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (S : Submodule K V) (resEval : V →ₗ[K] (I → sp4LieSubmodule K))
    (Q : List (I × sp4LieSubmodule K)) :
    Module.finrank K S ≤ Module.finrank K (sympDualSelmerCut S resEval Q) + Q.length ∧
      (Q.length < Module.finrank K S → sympDualSelmerCut S resEval Q ≠ ⊥) := by
  have hbound : ∀ (L : List (I × sp4LieSubmodule K)) (W : Submodule K V),
      Module.finrank K W ≤ Module.finrank K (sympDualSelmerCut W resEval L) + L.length := by
    intro L
    induction L with
    | nil =>
      intro W
      rw [sympDualSelmerCut_nil, List.length_nil, add_zero]
    | cons p rest ih =>
      intro W
      let φ : W →ₗ[K] K := (sp4TraceFunctional resEval p.1 p.2).comp W.subtype
      let W' : Submodule K V := W ⊓ LinearMap.ker (sp4TraceFunctional resEval p.1 p.2)
      let ψ : LinearMap.ker φ →ₗ[K] W' :=
        LinearMap.codRestrict W' (W.subtype.comp (LinearMap.ker φ).subtype)
          (fun x ↦ ⟨x.1.2, x.2⟩)
      let e : LinearMap.ker φ ≃ₗ[K] W' :=
        LinearEquiv.ofBijective ψ
          ⟨fun x y hxy ↦ Subtype.ext (Subtype.ext (congrArg (fun z : W' ↦ z.val) hxy)),
           fun y ↦ ⟨⟨⟨y.1, y.2.1⟩, y.2.2⟩, rfl⟩⟩
      have hrk := LinearMap.finrank_range_add_finrank_ker φ
      have hrange_le : Module.finrank K (LinearMap.range φ) ≤ 1 := by
        calc
          Module.finrank K (LinearMap.range φ) ≤ Module.finrank K K := Submodule.finrank_le _
          _ = 1 := Module.finrank_self K
      rw [LinearEquiv.finrank_eq e] at hrk
      have hih := ih W'
      dsimp only [W'] at hrk hih
      rw [sympDualSelmerCut_cons, List.length_cons]
      omega
  have hS := hbound Q S
  refine ⟨hS, fun hlt hbot ↦ ?_⟩
  rw [hbot, finrank_bot, zero_add] at hS
  omega

end RamakrishnaDualSelmer

/-! ### 2. Unobstructed Crystalline Local Deformation Conditions and Global Euler Balance -/

section LocalDeformationAndEulerBalance

/-- Cohomological Siegel weight $(2m + 2, 3)$ attached to the Klingen weight parameter $m \ge 1$. -/
@[expose]
def klingenSiegelWeight (m : ℕ) : SiegelWeight :=
  ⟨2 * m + 2, 3⟩

/-- Ascending regular Klingen--Siegel Hodge--Tate weights $(0, 1, 2m + 1, 2m + 2)$. -/
@[expose]
def klingenRegularWeights (m : ℕ) : Fin 4 → ℤ :=
  ![0, 1, 2 * (m : ℤ) + 1, 2 * (m : ℤ) + 2]

/-- Descending anti-diagonal Hodge grading $(2m + 2, 2m + 1, 1, 0)$ for `BorelQuotientGsp4`. -/
@[expose]
def klingenHodgeGrading (m : ℕ) : Gsp4HodgeGrading :=
  ⟨2 * (m : ℤ) + 2, 2 * (m : ℤ) + 1, 1, 0⟩

/-- Symplectic Hodge--Tate quadruple $(2m + 2, 2m + 1, 1, 0)$ for `SymplecticDefRing`. -/
@[expose]
def klingenWeightQuad (m : ℕ) : SymplecticHodgeQuad :=
  siegelWeightQuad (2 * (m : ℤ) + 2) 3

/-- Coordinate evaluation of `klingenRegularWeights m`. -/
@[simp]
theorem klingenRegularWeights_eval (m : ℕ) :
    klingenRegularWeights m 0 = 0 ∧ klingenRegularWeights m 1 = 1 ∧
      klingenRegularWeights m 2 = 2 * (m : ℤ) + 1 ∧
      klingenRegularWeights m 3 = 2 * (m : ℤ) + 2 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **Regularity and Fontaine--Laffaille crystalline local deformation package**: for every
$m \ge 1$ and every prime $\ell$ satisfying $2 m + 4 \le \ell$ (so $\ell > 7$ when $m \ge 2$,
and $2 m + 2 \le \ell - 2$):
1. $(2 m + 2, 3)$ is a regular cohomological Siegel weight whose spinor weights match
   `klingenRegularWeights m = (0, 1, 2m + 1, 2m + 2)` with motivic similitude weight $2 m + 2$;
2. `klingenRegularWeights m` is strictly ordered in the Fontaine--Laffaille short range;
3. `klingenHodgeGrading m` is regular symplectic, so over any field $k$,
   $\mathrm{Fil}^0_w(\mathfrak{sp}_4(k)) = \mathfrak{b}_{\mathfrak{sp}_4}(k)$ has dimension $6$
   and Borel tangent quotient dimension $4$, yielding local framed Selmer excess $4 d_v$;
4. when $7 < \ell$, `klingenWeightQuad m` lies in `IsCrystallineRange ℓ` and every positive
   $C_2$-root weight difference is a unit in $\mathbb{Z}/\ell\mathbb{Z}$. -/
theorem klingenRegularWeights_crys_and_fl {m ℓ : ℕ} [Fact ℓ.Prime]
    (hm : 1 ≤ m) (hFL : 2 * m + 4 ≤ ℓ) (k : Type*) [Field k] :
    IsRegularWt (klingenSiegelWeight m) ∧
      motivicWt (klingenSiegelWeight m) = 2 * m + 2 ∧
      (∀ i : Fin 4, (spinHodge (klingenSiegelWeight m) i : ℤ) = klingenRegularWeights m i) ∧
      IsStrictlyOrderedFLWeight ℓ (klingenRegularWeights m) ∧
      IsRegularSymplecticHodge (klingenHodgeGrading m) ∧
      hodgeFil0Sp4 k (klingenHodgeGrading m) =
        NumberTheory.GaloisDeformation.BorelQuotientGsp4.borelSp4Submodule k ∧
      Module.finrank k (hodgeFil0Sp4 k (klingenHodgeGrading m)) = 6 ∧
      Module.finrank k
        ((NumberTheory.GaloisDeformation.BorelQuotientGsp4.sp4LieSubmodule k) ⧸
          (hodgeFil0Sp4 k (klingenHodgeGrading m)).comap
            (NumberTheory.GaloisDeformation.BorelQuotientGsp4.sp4LieSubmodule k).subtype) = 4 ∧
      (7 < ℓ → IsCrystallineRange ℓ (klingenWeightQuad m) ∧
        ∀ i : Fin 4, IsUnit ((posRootDiff (klingenWeightQuad m) i : ℤ) : ZMod ℓ)) := by
  have hreg_wt : IsRegularWt (klingenSiegelWeight m) :=
    ⟨le_rfl, show 3 ≤ 2 * m + 2 by omega⟩
  have hmot : motivicWt (klingenSiegelWeight m) = 2 * m + 2 :=
    show (2 * m + 2) + 3 - 3 = 2 * m + 2 by omega
  have hspin : ∀ i : Fin 4,
      (spinHodge (klingenSiegelWeight m) i : ℤ) = klingenRegularWeights m i := by
    intro i
    fin_cases i
    · rfl
    · rfl
    · exact show ((2 * m + 2 - 1 : ℕ) : ℤ) = 2 * (m : ℤ) + 1 by omega
    · exact show ((2 * m + 2 + 3 - 3 : ℕ) : ℤ) = 2 * (m : ℤ) + 2 by omega
  have hstrict : StrictMono (klingenRegularWeights m) := by
    refine Fin.strictMono_iff_lt_succ.mpr fun ⟨i, hi⟩ ↦ ?_
    match i, hi with
    | 0, _ => dsimp [klingenRegularWeights]; omega
    | 1, _ => dsimp [klingenRegularWeights]; omega
    | 2, _ => dsimp [klingenRegularWeights]; omega
  have hfl : IsStrictlyOrderedFLWeight ℓ (klingenRegularWeights m) :=
    isStrictlyOrderedFLWeight_of_endpoints (by decide) (by omega) hstrict (by
      change klingenRegularWeights m 3 - klingenRegularWeights m 0 ≤ (ℓ : ℤ) - 2
      dsimp [klingenRegularWeights]
      omega)
  have hreg_grad : IsRegularSymplecticHodge (klingenHodgeGrading m) :=
    ⟨by change (0 : ℤ) < 1; omega,
     by change (1 : ℤ) < 2 * (m : ℤ) + 1; omega,
     by change (2 * (m : ℤ) + 1) < 2 * (m : ℤ) + 2; omega,
     by change (2 * (m : ℤ) + 2) + 0 = (2 * (m : ℤ) + 1) + 1; omega⟩
  refine ⟨hreg_wt, hmot, hspin, hfl, hreg_grad,
    hodgeFil0Sp4_eq_borelSp4_of_regular k hreg_grad,
    finrank_hodgeFil0Sp4_of_regular k hreg_grad,
    finrank_sp4_quot_hodgeFil0_of_regular k hreg_grad, fun h7 ↦ ?_⟩
  have hcrys : IsCrystallineRange ℓ (klingenWeightQuad m) := by
    refine ⟨h7,
      (isSymplecticQuad_siegel_iff (2 * (m : ℤ) + 2) 3).mpr ⟨by omega, by omega⟩, ?_⟩
    exact show ((2 * (m : ℤ) + 2) + 3 - 3) - 0 ≤ (ℓ : ℤ) - 2 by omega
  exact ⟨hcrys, fun i ↦ isUnit_posRootDiff_zmod hcrys i⟩

/-- Anti-diagonal odd symplectic complex conjugation $c_{\mathrm{odd}}^{\mathrm{anti}} =
\mathrm{diag}(1, -1, 1, -1)$ matching the Klingen CM Galois seed at complex conjugation
($\chi_{\mathrm{cyc}}(c) = -1$, $\psi_{\mathrm{CM}}(c) = -1$). -/
@[expose]
def antiDiagOddConj (R : Type*) [CommRing R] : Matrix (Fin 4) (Fin 4) R :=
  Matrix.diagonal ![(1 : R), -1, 1, -1]

/-- `antiDiagOddConj R` packaged as an element of `gsp4Subgroup R` of order $2$ and similitude
$-1$. -/
def antiDiagOddConjGL (R : Type*) [CommRing R] : gsp4Subgroup R :=
  ⟨{ val := antiDiagOddConj R
     inv := antiDiagOddConj R
     val_inv := by
       rw [antiDiagOddConj, Matrix.diagonal_mul_diagonal]
       refine (congrArg Matrix.diagonal (funext fun i ↦ ?_)).trans Matrix.diagonal_one
       fin_cases i
       all_goals simp
     inv_val := by
       rw [antiDiagOddConj, Matrix.diagonal_mul_diagonal]
       refine (congrArg Matrix.diagonal (funext fun i ↦ ?_)).trans Matrix.diagonal_one
       fin_cases i
       all_goals simp },
   (mem_gsp4Subgroup_iff _).mpr
     ⟨-1, isSymplecticSimilitude4_diag ![(1 : R), -1, 1, -1] (-1) (by simp) (by simp)⟩⟩

/-- Underlying matrix formula for `antiDiagOddConjGL R`. -/
@[simp]
theorem antiDiagOddConjGL_val (R : Type*) [CommRing R] :
    (antiDiagOddConjGL R).1.1 = antiDiagOddConj R :=
  (rfl)

/-- Involution, determinant, and odd similitude $\nu(c_{\mathrm{odd}}^{\mathrm{anti}}) = -1$
for `antiDiagOddConjGL R`. -/
theorem antiDiagOddConjGL_spec (R : Type*) [CommRing R] :
    antiDiagOddConjGL R * antiDiagOddConjGL R = 1 ∧
      gsp4SimilitudeHom R (antiDiagOddConjGL R) = -1 ∧
      (antiDiagOddConjGL R).1.1.det = 1 := by
  refine ⟨Subtype.ext <| Units.ext ?_, Units.ext ?_, ?_⟩
  · change antiDiagOddConj R * antiDiagOddConj R = 1
    rw [antiDiagOddConj, Matrix.diagonal_mul_diagonal]
    refine (congrArg Matrix.diagonal (funext fun i ↦ ?_)).trans Matrix.diagonal_one
    fin_cases i
    all_goals simp
  · have h1 := gsp4SimilitudeVal_eq (isSymplecticSimilitude4_gsp4Subgroup (antiDiagOddConjGL R))
    have h2 := gsp4SimilitudeVal_eq
      (isSymplecticSimilitude4_diag ![(1 : R), -1, 1, -1] (-1) (by simp) (by simp))
    rw [antiDiagOddConjGL_val, antiDiagOddConj] at h1
    exact h1.symm.trans h2
  · change (Matrix.diagonal ![(1 : R), -1, 1, -1]).det = 1
    rw [Matrix.det_diagonal, Fin.prod_univ_four]
    simp

/-- Adjoint involution $\mathrm{Ad}(c_{\mathrm{odd}}^{\mathrm{anti}})$ on $\mathfrak{sp}_4(K)$. -/
@[expose]
def antiDiagOddAdjoint (K : Type*) [Field K] : Module.End K (sp4LieSubmodule K) :=
  gsp4AdjointAct K (antiDiagOddConjGL K)

/-- Involutive identity $\mathrm{Ad}(c_{\mathrm{odd}}^{\mathrm{anti}})^2 = \mathrm{id}$. -/
@[simp]
theorem antiDiagOddAdjoint_comp_self (K : Type*) [Field K] :
    antiDiagOddAdjoint K ∘ₗ antiDiagOddAdjoint K = LinearMap.id := by
  change gsp4AdjointAct K (antiDiagOddConjGL K) * gsp4AdjointAct K (antiDiagOddConjGL K) = 1
  rw [← map_mul, (antiDiagOddConjGL_spec K).1, map_one]

/-- The $+1$-eigensubmodule $\mathfrak{sp}_4(K)^{c_{\mathrm{odd}}^{\mathrm{anti}} = +1}$. -/
@[expose]
def antiDiagOddPlusSubmodule (K : Type*) [Field K] : Submodule K (sp4LieSubmodule K) :=
  LinearMap.ker (antiDiagOddAdjoint K - LinearMap.id)

/-- The $-1$-eigensubmodule $\mathfrak{sp}_4(K)^{c_{\mathrm{odd}}^{\mathrm{anti}} = -1}$. -/
@[expose]
def antiDiagOddMinusSubmodule (K : Type*) [Field K] : Submodule K (sp4LieSubmodule K) :=
  LinearMap.ker (antiDiagOddAdjoint K + LinearMap.id)

private theorem sp4_antiDiag_entry_rels {R : Type*} [CommRing R]
    {X : Matrix (Fin 4) (Fin 4) R} (hX : X ∈ sp4LieSubmodule R) :
    X 3 3 = -X 0 0 ∧ X 2 2 = -X 1 1 ∧
      X 1 3 = X 0 2 ∧ X 2 3 = -X 0 1 ∧ X 3 1 = X 2 0 ∧ X 3 2 = -X 1 0 := by
  have h : ∀ i j : Fin 4, (Xᵀ * symplecticJ4 R + symplecticJ4 R * X) i j = 0 :=
    fun i j ↦ congrFun (congrFun hX i) j
  have h03 := h 0 3; rw [sp4Lie_rel_entry] at h03
  have h12 := h 1 2; rw [sp4Lie_rel_entry] at h12
  have h23 := h 2 3; rw [sp4Lie_rel_entry] at h23
  have h13 := h 1 3; rw [sp4Lie_rel_entry] at h13
  have h01 := h 0 1; rw [sp4Lie_rel_entry] at h01
  have h02 := h 0 2; rw [sp4Lie_rel_entry] at h02
  exact ⟨by linear_combination h03, by linear_combination h12, by linear_combination -h23,
    by linear_combination h13, by linear_combination h01, by linear_combination h02⟩

private def antiDiagPlusMat {K : Type*} [Field K] (v : Fin 4 → K) : Matrix (Fin 4) (Fin 4) K :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => v 0 | 0, 2 => v 2 | 1, 1 => v 1 | 1, 3 => v 2
    | 2, 0 => v 3 | 2, 2 => -v 1 | 3, 1 => v 3 | 3, 3 => -v 0
    | _, _ => 0

private theorem antiDiagPlusMat_mem_sp4 {K : Type*} [Field K] (v : Fin 4 → K) :
    antiDiagPlusMat v ∈ sp4LieSubmodule K := by
  change _ = 0
  ext i j
  rw [sp4Lie_rel_entry]
  fin_cases i <;> fin_cases j <;> simp [antiDiagPlusMat]

private theorem antiDiagPlusMat_fixed {K : Type*} [Field K] (v : Fin 4 → K) :
    ⟨antiDiagPlusMat v, antiDiagPlusMat_mem_sp4 v⟩ ∈ antiDiagOddPlusSubmodule K := by
  rw [antiDiagOddPlusSubmodule, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
    sub_eq_zero]
  apply Subtype.ext
  change antiDiagOddConj K * antiDiagPlusMat v * antiDiagOddConj K = antiDiagPlusMat v
  rw [antiDiagOddConj]
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp [antiDiagPlusMat]

private theorem antiDiagPlusMat_add {K : Type*} [Field K] (u v : Fin 4 → K) :
    antiDiagPlusMat (u + v) = antiDiagPlusMat u + antiDiagPlusMat v := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [antiDiagPlusMat, add_comm]

private theorem antiDiagPlusMat_smul {K : Type*} [Field K] (c : K) (v : Fin 4 → K) :
    antiDiagPlusMat (c • v) = c • antiDiagPlusMat v := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [antiDiagPlusMat]

private def antiDiagOddPlusEquivFin4 (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) :
    (Fin 4 → K) ≃ₗ[K] antiDiagOddPlusSubmodule K where
  toFun v := ⟨⟨antiDiagPlusMat v, antiDiagPlusMat_mem_sp4 v⟩, antiDiagPlusMat_fixed v⟩
  map_add' u v := Subtype.ext <| Subtype.ext <| antiDiagPlusMat_add u v
  map_smul' c v := Subtype.ext <| Subtype.ext <| antiDiagPlusMat_smul c v
  invFun x := ![x.1.1 0 0, x.1.1 1 1, x.1.1 0 2, x.1.1 2 0]
  left_inv v := by
    funext i
    fin_cases i <;> rfl
  right_inv x := by
    rcases x with ⟨⟨X, hX⟩, hfix⟩
    rcases sp4_antiDiag_entry_rels hX with ⟨h33, h22, h13, h23, h31, h32⟩
    have hmat : antiDiagOddConj K * X * antiDiagOddConj K = X :=
      congrArg Subtype.val (sub_eq_zero.mp hfix)
    have hz : ∀ (i j : Fin 4),
        (![(1 : K), -1, 1, -1] i) * (![(1 : K), -1, 1, -1] j) = -1 → X i j = 0 := by
      intro i j hprod
      have hij := congrFun (congrFun hmat i) j
      rw [antiDiagOddConj, Matrix.mul_diagonal, Matrix.diagonal_mul] at hij
      have h2x : (2 : K) * X i j = 0 := by linear_combination X i j * hprod - hij
      exact (mul_eq_zero.mp h2x).resolve_left h2
    have h01 : X 0 1 = 0 := hz 0 1 (by simp)
    have h03 : X 0 3 = 0 := hz 0 3 (by simp)
    have h10 : X 1 0 = 0 := hz 1 0 (by simp)
    have h12 : X 1 2 = 0 := hz 1 2 (by simp)
    have h21 : X 2 1 = 0 := hz 2 1 (by simp)
    have h30 : X 3 0 = 0 := hz 3 0 (by simp)
    refine Subtype.ext <| Subtype.ext <| Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp [antiDiagPlusMat, h33, h22, h13, h23, h31, h32, h01, h03, h10, h12, h21, h30]

private def antiDiagMinusMat {K : Type*} [Field K] (v : Fin 6 → K) : Matrix (Fin 4) (Fin 4) K :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 1 => v 0 | 0, 3 => v 1 | 1, 0 => v 3 | 1, 2 => v 2
    | 2, 1 => v 4 | 2, 3 => -v 0 | 3, 0 => v 5 | 3, 2 => -v 3
    | _, _ => 0

private theorem antiDiagMinusMat_mem_sp4 {K : Type*} [Field K] (v : Fin 6 → K) :
    antiDiagMinusMat v ∈ sp4LieSubmodule K := by
  change _ = 0
  ext i j
  rw [sp4Lie_rel_entry]
  fin_cases i <;> fin_cases j <;> simp [antiDiagMinusMat]

private theorem antiDiagMinusMat_anti {K : Type*} [Field K] (v : Fin 6 → K) :
    ⟨antiDiagMinusMat v, antiDiagMinusMat_mem_sp4 v⟩ ∈ antiDiagOddMinusSubmodule K := by
  rw [antiDiagOddMinusSubmodule, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply,
    add_eq_zero_iff_eq_neg]
  apply Subtype.ext
  change antiDiagOddConj K * antiDiagMinusMat v * antiDiagOddConj K = -antiDiagMinusMat v
  rw [antiDiagOddConj]
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.neg_apply]
  fin_cases i <;> fin_cases j <;> simp [antiDiagMinusMat]

private theorem antiDiagMinusMat_add {K : Type*} [Field K] (u v : Fin 6 → K) :
    antiDiagMinusMat (u + v) = antiDiagMinusMat u + antiDiagMinusMat v := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [antiDiagMinusMat, add_comm]

private theorem antiDiagMinusMat_smul {K : Type*} [Field K] (c : K) (v : Fin 6 → K) :
    antiDiagMinusMat (c • v) = c • antiDiagMinusMat v := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [antiDiagMinusMat]

private def antiDiagOddMinusEquivFin6 (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) :
    (Fin 6 → K) ≃ₗ[K] antiDiagOddMinusSubmodule K where
  toFun v := ⟨⟨antiDiagMinusMat v, antiDiagMinusMat_mem_sp4 v⟩, antiDiagMinusMat_anti v⟩
  map_add' u v := Subtype.ext <| Subtype.ext <| antiDiagMinusMat_add u v
  map_smul' c v := Subtype.ext <| Subtype.ext <| antiDiagMinusMat_smul c v
  invFun x := ![x.1.1 0 1, x.1.1 0 3, x.1.1 1 2, x.1.1 1 0, x.1.1 2 1, x.1.1 3 0]
  left_inv v := by
    funext i
    fin_cases i <;> rfl
  right_inv x := by
    rcases x with ⟨⟨X, hX⟩, hanti⟩
    rcases sp4_antiDiag_entry_rels hX with ⟨h33, h22, h13, h23, h31, h32⟩
    have hmat : antiDiagOddConj K * X * antiDiagOddConj K = -X :=
      congrArg Subtype.val (add_eq_zero_iff_eq_neg.mp hanti)
    have hz : ∀ (i j : Fin 4),
        (![(1 : K), -1, 1, -1] i) * (![(1 : K), -1, 1, -1] j) = 1 → X i j = 0 := by
      intro i j hprod
      have hij := congrFun (congrFun hmat i) j
      rw [antiDiagOddConj, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.neg_apply] at hij
      have h2x : (2 : K) * X i j = 0 := by linear_combination hij - X i j * hprod
      exact (mul_eq_zero.mp h2x).resolve_left h2
    have h00 : X 0 0 = 0 := hz 0 0 (by simp)
    have h11 : X 1 1 = 0 := hz 1 1 (by simp)
    have h02 : X 0 2 = 0 := hz 0 2 (by simp)
    have h20 : X 2 0 = 0 := hz 2 0 (by simp)
    refine Subtype.ext <| Subtype.ext <| Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp [antiDiagMinusMat, h33, h22, h13, h23, h31, h32, h00, h11, h02, h20]

/-- **Anti-diagonal odd conjugation eigenspace dimensions in ANY characteristic $\ne 2$**:
over any field $K$ with $(2 : K) \ne 0$ (including $\mathbb{F}_\ell$ for every odd prime $\ell$),
$\mathfrak{sp}_4(K) = \mathfrak{sp}_4(K)^{c = +1} \oplus \mathfrak{sp}_4(K)^{c = -1}$ with
$\dim_K \mathfrak{sp}_4(K)^{c = +1} = 4$ and $\dim_K \mathfrak{sp}_4(K)^{c = -1} = 6$. -/
theorem finrank_antiDiagOddSubmodules {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    IsCompl (antiDiagOddPlusSubmodule K) (antiDiagOddMinusSubmodule K) ∧
      Module.finrank K (antiDiagOddPlusSubmodule K) = 4 ∧
      Module.finrank K (antiDiagOddMinusSubmodule K) = 6 := by
  have hcpl : IsCompl (antiDiagOddPlusSubmodule K) (antiDiagOddMinusSubmodule K) := by
    refine IsCompl.of_eq ?_ ?_
    · rw [eq_bot_iff]
      intro X ⟨hP, hM⟩
      rw [Submodule.mem_bot]
      have hp : antiDiagOddAdjoint K X = X := sub_eq_zero.mp hP
      have hm : antiDiagOddAdjoint K X = -X := add_eq_zero_iff_eq_neg.mp hM
      have hneg : X = -X := hp.symm.trans hm
      have h2X : (2 : K) • X = 0 := by
        rw [two_smul]
        conv_lhs => rhs; rw [hneg]
        exact add_neg_cancel X
      exact (smul_eq_zero.mp h2X).resolve_left h2
    · rw [eq_top_iff]
      intro X _
      let xp : sp4LieSubmodule K := (2 : K)⁻¹ • (X + antiDiagOddAdjoint K X)
      let xm : sp4LieSubmodule K := (2 : K)⁻¹ • (X - antiDiagOddAdjoint K X)
      have hsq : antiDiagOddAdjoint K (antiDiagOddAdjoint K X) = X :=
        LinearMap.congr_fun (antiDiagOddAdjoint_comp_self K) X
      have hxp : xp ∈ antiDiagOddPlusSubmodule K := by
        rw [antiDiagOddPlusSubmodule, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
          sub_eq_zero]
        dsimp only [xp]
        rw [map_smul, map_add, hsq, add_comm]
      have hxm : xm ∈ antiDiagOddMinusSubmodule K := by
        rw [antiDiagOddMinusSubmodule, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply,
          add_eq_zero_iff_eq_neg]
        dsimp only [xm]
        rw [map_smul, map_sub, hsq, ← smul_neg, neg_sub]
      have hsum : xp + xm = X := by
        dsimp only [xp, xm]
        rw [← smul_add, show (X + antiDiagOddAdjoint K X) + (X - antiDiagOddAdjoint K X) =
          (2 : K) • X by rw [two_smul]; abel, smul_smul, inv_mul_cancel₀ h2, one_smul]
      exact hsum ▸ Submodule.add_mem_sup hxp hxm
  exact ⟨hcpl,
    by rw [(antiDiagOddPlusEquivFin4 K h2).symm.finrank_eq, Module.finrank_fin_fun],
    by rw [(antiDiagOddMinusEquivFin6 K h2).symm.finrank_eq, Module.finrank_fin_fun]⟩

/-- Global fixed-similitude Greenberg--Wiles--Ramakrishna tangent/obstruction balance
$h^1_{\mathcal{L}_Q} - h^1_{\mathcal{L}_Q^\perp}$ over a totally real field $F$ of degree $d$,
with crystalline regular weights at $v \mid \ell$, minimal/Steinberg conditions (local excess $0$)
at ramified and Steinberg auxiliary places, and $q$ smooth-ordinary Taylor--Wiles primes (each
contributing `finrank torusSp4Submodule = 2`). -/
@[expose]
def ramakrishnaGlobalExcess (K : Type*) [Field K] (d q : ℕ) : ℤ :=
  (d : ℤ) * (Module.finrank K
      ((NumberTheory.GaloisDeformation.BorelQuotientGsp4.sp4LieSubmodule K) ⧸
        (NumberTheory.GaloisDeformation.BorelQuotientGsp4.borelSp4Submodule K).comap
          (NumberTheory.GaloisDeformation.BorelQuotientGsp4.sp4LieSubmodule K).subtype) : ℤ) -
    (d : ℤ) * (Module.finrank K (antiDiagOddPlusSubmodule K) : ℤ) +
    (q : ℤ) * (Module.finrank K (torusSp4Submodule K) : ℤ)

/-- Closed formula `ramakrishnaGlobalExcess K d q = 2 * q` over any field `K` with `2 ≠ 0`. -/
theorem ramakrishnaGlobalExcess_eq {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (d q : ℕ) :
    ramakrishnaGlobalExcess K d q = 2 * (q : ℤ) := by
  have hplus4 : Module.finrank K (antiDiagOddPlusSubmodule K) = 4 :=
    (finrank_antiDiagOddSubmodules h2).2.1
  have hquot4 : Module.finrank K
      ((NumberTheory.GaloisDeformation.BorelQuotientGsp4.sp4LieSubmodule K) ⧸
        (NumberTheory.GaloisDeformation.BorelQuotientGsp4.borelSp4Submodule K).comap
          (NumberTheory.GaloisDeformation.BorelQuotientGsp4.sp4LieSubmodule K).subtype) = 4 :=
    finrank_sp4_quot_borelSp4 K
  have htor2 : Module.finrank K (torusSp4Submodule K) = 2 :=
    finrank_torusSp4Submodule K
  rw [ramakrishnaGlobalExcess, hquot4, hplus4, htor2]
  ring

/-- **Exact Fixed-Similitude Local-Global Tangent/Obstruction Balance** (Genestier--Tilouine,
Ramakrishna, Khare--Wintenberger): over any field $K$ with $(2 : K) \ne 0$, for any totally real
degree $d \ge 1$ and $q$ smooth-ordinary auxiliary primes (plus arbitrarily many Steinberg/minimal
auxiliary primes of local excess $0$):
1. `ramakrishnaGlobalExcess K d q = 2 * q ≥ 0` (and equals `0` for pure Ramakrishna Steinberg
   lifting $q = 0$);
2. the global Euler summary matches `OddSymplecticBal.IsOddRegularSymplectic` with
   `selmerEulerChar = 0` and `patchingDefectL0 = 0`;
3. for any primal/dual Selmer dimensions $(h^1, h^2)$ satisfying the Greenberg--Wiles relation
   $h^1 - h^2 = \mathrm{ramakrishnaGlobalExcess}\ K\ d\ q$, we have $h^1 \ge h^2$ and
   vanishing dual Selmer $h^2 = 0$ forces exact tangent dimension $h^1 = 2 q$ ($h^1 = 0$ when
   $q = 0$). -/
theorem symplectic_ramakrishna_euler_balance {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {d : ℕ} (hd : 1 ≤ d) (degs : List ℕ) (hsum : degs.sum = d)
    (hpos : ∀ dv ∈ degs, 1 ≤ dv)
    (q h1 h2_dual : ℕ) (hgw : (h1 : ℤ) - (h2_dual : ℤ) = ramakrishnaGlobalExcess K d q) :
    ramakrishnaGlobalExcess K d q = 2 * (q : ℤ) ∧
      0 ≤ ramakrishnaGlobalExcess K d q ∧
      IsOddRegularSymplectic
        { fieldDegree := d, localDegrees := degs, ambientLieDim := 10,
          localFilDim := 6, archPlusDim := Module.finrank K (antiDiagOddPlusSubmodule K) } ∧
      selmerEulerChar
        { fieldDegree := d, localDegrees := degs, ambientLieDim := 10,
          localFilDim := 6, archPlusDim := Module.finrank K (antiDiagOddPlusSubmodule K) } = 0 ∧
      h2_dual ≤ h1 ∧
      (h2_dual = 0 → h1 = 2 * q) := by
  have hplus4 : Module.finrank K (antiDiagOddPlusSubmodule K) = 4 :=
    (finrank_antiDiagOddSubmodules h2).2.1
  have hquot4 : Module.finrank K
      ((NumberTheory.GaloisDeformation.BorelQuotientGsp4.sp4LieSubmodule K) ⧸
        (NumberTheory.GaloisDeformation.BorelQuotientGsp4.borelSp4Submodule K).comap
          (NumberTheory.GaloisDeformation.BorelQuotientGsp4.sp4LieSubmodule K).subtype) = 4 :=
    finrank_sp4_quot_borelSp4 K
  have htor2 : Module.finrank K (torusSp4Submodule K) = 2 :=
    finrank_torusSp4Submodule K
  have hex : ramakrishnaGlobalExcess K d q = 2 * (q : ℤ) := by
    rw [ramakrishnaGlobalExcess, hquot4, hplus4, htor2]
    ring
  have hreg : IsOddRegularSymplectic
      { fieldDegree := d, localDegrees := degs, ambientLieDim := 10,
        localFilDim := 6, archPlusDim := Module.finrank K (antiDiagOddPlusSubmodule K) } :=
    ⟨⟨hd, hsum, hpos⟩, rfl, rfl, hplus4⟩
  have hchi : selmerEulerChar
      { fieldDegree := d, localDegrees := degs, ambientLieDim := 10,
        localFilDim := 6, archPlusDim := Module.finrank K (antiDiagOddPlusSubmodule K) } = 0 :=
    (oddRegular_global_balance hreg).2.2.1
  rw [hex] at hgw
  exact ⟨hex, by omega, hreg, hchi, by omega, fun h0 ↦ by omega⟩

end LocalDeformationAndEulerBalance

end PaperLib.NumberTheory.Automorphic.SiegelThreefold.SymplecticAdequateSelmer

end
