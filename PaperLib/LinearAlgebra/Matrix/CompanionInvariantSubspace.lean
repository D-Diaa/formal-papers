module

public import PaperLib.LinearAlgebra.Matrix.CompanionMatrix

/-!
# Invariant Subspaces and the Beukers–Heckman Irreducibility Criterion

This module develops the invariant-subspace structure of Frobenius companion matrices over rings,
commutative rings, and fields, culminating in the universal Beukers–Heckman irreducibility theorem:

- Over an arbitrary ring `R`, we define joint companion invariance
  (`Matrix.IsJointCompanionInvariant`) on submodules over any scalar semiring acting on `Fin n → R`,
  companion-irreducibility (`Matrix.IsCompanionIrreducible`) via right `R`-submodules
  `Submodule Rᵐᵒᵖ (Fin n → R)`, and coordinate-hyperplane non-containment
  (`Matrix.eq_bot_of_companion_mulVec_mem_of_last_eq_zero`).
- Over a commutative ring `R`, joint invariance and companion-irreducibility agree with `mulVecLin`
  invariance (`Matrix.isJointCompanionInvariant_iff_map_mulVecLin`) and `R`-submodule quantification
  (`Matrix.isCompanionIrreducible_iff_forall`). Whenever `h.coeff k = 1` and `h.degree ≤ k` (in
  particular when `h` is monic of degree `k`), `Matrix.commonDivisorMap m k h` is injective
  (`Matrix.injective_commonDivisorMap_of_coeff`, `Matrix.injective_commonDivisorMap`) and induces
  `(Fin m → R) ≃ₗ[R] commonDivisorSubmodule m k h` (`Matrix.commonDivisorSubmoduleEquivOfCoeff`,
  `Matrix.commonDivisorSubmoduleEquiv`); over `[Nontrivial R]`, common divisors yield proper jointly
  invariant submodules (`Matrix.isJointCompanionInvariant_commonDivisorSubmodule`,
  `Matrix.commonDivisorSubmodule_ne_bot`, `Matrix.commonDivisorSubmodule_ne_top`).
- Over a field `K`, generator invariance equals `Subgroup.closure` invariance
  (`Matrix.submodule_map_mulVecLin_le_closure_iff`), and monic `f, g` of degree `d + 1` are
  companion-irreducible iff `IsCoprime f g ∨ (f = g ∧ Irreducible f)`
  (`Matrix.isCompanionIrreducible_iff`), specializing to `IsCoprime f g` when `f ≠ g` or
  `[IsAlgClosed K]` in dimension `d + 2`, with rational witnesses for the quintic mirror and
  shared-root quadratic pairs.

## Main declarations

- `Matrix.IsJointCompanionInvariant`, `Matrix.IsCompanionIrreducible`,
  `Matrix.isJointCompanionInvariant_iff_map_mulVecLin`, `Matrix.isCompanionIrreducible_iff_forall`:
  joint companion invariance and companion-irreducibility over rings and commutative rings.
- `Matrix.commonDivisorMap`, `Matrix.commonDivisorSubmodule`,
  `Matrix.commonDivisorSubmoduleEquivOfCoeff`, `Matrix.commonDivisorSubmoduleEquiv`:
  common-divisor coefficient map, submodule, and linear equivalences from `Fin m → R`.
- `Matrix.eq_bot_of_companion_mulVec_mem_of_last_eq_zero`,
  `Matrix.eq_bot_of_companion_invariant_of_last_eq_zero`,
  `Matrix.injective_commonDivisorMap_of_coeff`, `Matrix.injective_commonDivisorMap`,
  `Matrix.companion_invariant_commonDivisorSubmodule`,
  `Matrix.isJointCompanionInvariant_commonDivisorSubmodule`,
  `Matrix.commonDivisorSubmodule_ne_bot`, `Matrix.single_zero_notMem_commonDivisorSubmodule`,
  `Matrix.commonDivisorSubmodule_ne_top`:
  hyperplane non-containment, injectivity, joint invariance, and properness.
- `Matrix.submodule_map_mulVecLin_le_closure_iff`, `Matrix.isCompanionIrreducible_iff`,
  `Matrix.isCompanionIrreducible_iff_forall_closure_companionGL`,
  `Matrix.isCompanionIrreducible_iff_isCoprime_of_ne`,
  `Matrix.isCompanionIrreducible_iff_isCoprime_of_isAlgClosed`,
  `Matrix.isCompanionIrreducible_quinticMirror_rat`,
  `Matrix.closure_companionGL_quinticMirror_rat_eq_bot_or_eq_top`,
  `Matrix.not_isCompanionIrreducible_sharedRoot_rat`,
  `Matrix.not_isJointCompanionInvariant_span_single_zero_rat`:
  subgroup-closure invariance, Beukers–Heckman criterion, specializations, and `ℚ` witnesses.
-/

public section

open Polynomial Matrix

namespace PaperLib.Matrix

section Ring

variable {R : Type*} [Ring R]

/-- Over any ring `R` and scalar semiring `S` acting on `Fin n → R`, an `S`-submodule `W` of
`Fin n → R` is jointly `(companion n f, companion n g)`-invariant if left-multiplication by both
`companion n f` and `companion n g` preserves `W`. -/
@[expose]
def IsJointCompanionInvariant (n : ℕ) (f g : R[X]) {S : Type*} [Semiring S] [Module S (Fin n → R)]
    (W : Submodule S (Fin n → R)) : Prop :=
  (∀ x ∈ W, companion n f *ᵥ x ∈ W) ∧ (∀ x ∈ W, companion n g *ᵥ x ∈ W)

/-- Definitional unfolding of `Matrix.IsJointCompanionInvariant`. -/
lemma isJointCompanionInvariant_def (n : ℕ) (f g : R[X]) {S : Type*} [Semiring S]
    [Module S (Fin n → R)] (W : Submodule S (Fin n → R)) :
    IsJointCompanionInvariant n f g W =
      ((∀ x ∈ W, companion n f *ᵥ x ∈ W) ∧ (∀ x ∈ W, companion n g *ᵥ x ∈ W)) :=
  rfl

/-- Logical characterization of `Matrix.IsJointCompanionInvariant`. -/
@[grind =]
lemma isJointCompanionInvariant_iff {n : ℕ} {f g : R[X]} {S : Type*} [Semiring S]
    [Module S (Fin n → R)] {W : Submodule S (Fin n → R)} :
    IsJointCompanionInvariant n f g W ↔
      (∀ x ∈ W, companion n f *ᵥ x ∈ W) ∧ (∀ x ∈ W, companion n g *ᵥ x ∈ W) :=
  Iff.rfl

/-- Symmetry of `Matrix.IsJointCompanionInvariant` in the polynomial pair `(f, g)`. -/
theorem IsJointCompanionInvariant.symm {n : ℕ} {f g : R[X]} {S : Type*} [Semiring S]
    [Module S (Fin n → R)] {W : Submodule S (Fin n → R)} (h : IsJointCompanionInvariant n f g W) :
    IsJointCompanionInvariant n g f W :=
  ⟨h.2, h.1⟩

/-- Swapping `(f, g)` preserves `Matrix.IsJointCompanionInvariant`. -/
theorem isJointCompanionInvariant_comm {n : ℕ} {f g : R[X]} {S : Type*} [Semiring S]
    [Module S (Fin n → R)] {W : Submodule S (Fin n → R)} :
    IsJointCompanionInvariant n f g W ↔ IsJointCompanionInvariant n g f W :=
  ⟨IsJointCompanionInvariant.symm, IsJointCompanionInvariant.symm⟩

/-- The zero submodule `⊥` is jointly companion-invariant for every polynomial pair `(f, g)`. -/
theorem isJointCompanionInvariant_bot (n : ℕ) (f g : R[X]) {S : Type*} [Semiring S]
    [Module S (Fin n → R)] :
    IsJointCompanionInvariant n f g (⊥ : Submodule S (Fin n → R)) := by
  simp [isJointCompanionInvariant_iff]

/-- The full module `⊤` is jointly companion-invariant for every polynomial pair `(f, g)`. -/
theorem isJointCompanionInvariant_top (n : ℕ) (f g : R[X]) {S : Type*} [Semiring S]
    [Module S (Fin n → R)] :
    IsJointCompanionInvariant n f g (⊤ : Submodule S (Fin n → R)) := by
  simp [isJointCompanionInvariant_iff]

/-- Over any ring `R`, a polynomial pair `(f, g)` is companion-irreducible in dimension `n` if
every jointly `(companion n f, companion n g)`-invariant right `R`-submodule `W` of `Fin n → R`
equals `⊥` or `⊤`. -/
@[expose]
def IsCompanionIrreducible (n : ℕ) (f g : R[X]) : Prop :=
  ∀ W : Submodule Rᵐᵒᵖ (Fin n → R), IsJointCompanionInvariant n f g W → W = ⊥ ∨ W = ⊤

/-- Definitional unfolding of `Matrix.IsCompanionIrreducible`. -/
lemma isCompanionIrreducible_def (n : ℕ) (f g : R[X]) :
    IsCompanionIrreducible n f g =
      ∀ W : Submodule Rᵐᵒᵖ (Fin n → R), IsJointCompanionInvariant n f g W → W = ⊥ ∨ W = ⊤ :=
  rfl

/-- Symmetry of `Matrix.IsCompanionIrreducible` in the polynomial pair `(f, g)`. -/
theorem IsCompanionIrreducible.symm {n : ℕ} {f g : R[X]} (h : IsCompanionIrreducible n f g) :
    IsCompanionIrreducible n g f :=
  fun W hW ↦ h W hW.symm

/-- Swapping `(f, g)` preserves `Matrix.IsCompanionIrreducible`. -/
theorem isCompanionIrreducible_comm {n : ℕ} {f g : R[X]} :
    IsCompanionIrreducible n f g ↔ IsCompanionIrreducible n g f :=
  ⟨IsCompanionIrreducible.symm, IsCompanionIrreducible.symm⟩

/-- Over any ring `R`, an additive subgroup `S` of `Fin (d + 1) → R` that is closed under
left-multiplication by `companion (d + 1) f` and contained in the coordinate hyperplane
`x (Fin.last d) = 0` is trivial. -/
theorem eq_bot_of_companion_mulVec_mem_of_last_eq_zero {d : ℕ} {f : R[X]}
    {S : AddSubgroup (Fin (d + 1) → R)}
    (hinv : ∀ x ∈ S, companion (d + 1) f *ᵥ x ∈ S)
    (hlast : ∀ x ∈ S, x (Fin.last d) = 0) :
    S = ⊥ := by
  rw [AddSubgroup.eq_bot_iff_forall]
  intro x hx
  have hpow : ∀ s : ℕ, (companion (d + 1) f ^ s) *ᵥ x ∈ S := fun s ↦ by
    induction s with
    | zero => rwa [pow_zero, one_mulVec]
    | succ s ih => rw [pow_succ', ← mulVec_mulVec]; exact hinv _ ih
  have hcoord : ∀ t : ℕ, t ≤ d → ∀ s : ℕ,
      ((companion (d + 1) f ^ s) *ᵥ x) ⟨d - t, Nat.lt_succ_of_le (Nat.sub_le d t)⟩ = 0 := by
    intro t
    induction t with
    | zero =>
      intro _ s
      have heq : (⟨d - 0, Nat.lt_succ_of_le (Nat.sub_le d 0)⟩ : Fin (d + 1)) = Fin.last d :=
        Fin.ext (Nat.sub_zero d)
      exact heq ▸ hlast _ (hpow s)
    | succ t ih =>
      intro ht s
      let j : Fin d := ⟨d - (t + 1), by omega⟩
      have hcast : j.castSucc = ⟨d - (t + 1), Nat.lt_succ_of_le (Nat.sub_le d (t + 1))⟩ := rfl
      have hsucc : j.succ = ⟨d - t, Nat.lt_succ_of_le (Nat.sub_le d t)⟩ :=
        Fin.ext (by simp only [Fin.val_succ, j]; omega)
      rw [← hcast, ← companion_mulVec_succ_of_last_eq_zero f (hlast _ (hpow s)) j, mulVec_mulVec,
        ← pow_succ', hsucc]
      exact ih (Nat.le_of_succ_le ht) (s + 1)
  ext i
  have hi : i = ⟨d - (d - i.1), Nat.lt_succ_of_le (Nat.sub_le d (d - i.1))⟩ :=
    Fin.ext (by change i.1 = d - (d - i.1); omega)
  have h0 := hcoord (d - i.1) (Nat.sub_le d i.1) 0
  rw [pow_zero, one_mulVec, ← hi] at h0
  exact h0

end Ring

section CommRing

variable {R : Type*} [CommRing R]

/-- Over a commutative ring `R`, joint companion invariance of an `R`-submodule `W` of `Fin n → R`
is equivalent to both `(companion n f).mulVecLin` and `(companion n g).mulVecLin` mapping `W` into
`W`. -/
theorem isJointCompanionInvariant_iff_map_mulVecLin {n : ℕ} {f g : R[X]}
    {W : Submodule R (Fin n → R)} :
    IsJointCompanionInvariant n f g W ↔
      W.map (companion n f).mulVecLin ≤ W ∧ W.map (companion n g).mulVecLin ≤ W := by
  rw [isJointCompanionInvariant_iff, Submodule.map_le_iff_le_comap, Submodule.map_le_iff_le_comap]
  rfl

/-- First `mulVecLin` invariance projection from `Matrix.IsJointCompanionInvariant`. -/
theorem IsJointCompanionInvariant.left {n : ℕ} {f g : R[X]} {W : Submodule R (Fin n → R)}
    (h : IsJointCompanionInvariant n f g W) :
    W.map (companion n f).mulVecLin ≤ W :=
  (isJointCompanionInvariant_iff_map_mulVecLin.mp h).1

/-- Second `mulVecLin` invariance projection from `Matrix.IsJointCompanionInvariant`. -/
theorem IsJointCompanionInvariant.right {n : ℕ} {f g : R[X]} {W : Submodule R (Fin n → R)}
    (h : IsJointCompanionInvariant n f g W) :
    W.map (companion n g).mulVecLin ≤ W :=
  (isJointCompanionInvariant_iff_map_mulVecLin.mp h).2

private lemma op_smul_eq_smul {n : ℕ} (r : R) (x : Fin n → R) :
    MulOpposite.op r • x = r • x :=
  funext fun i ↦ mul_comm (x i) r

/-- Over a commutative ring `R`, companion-irreducibility of `(f, g)` in dimension `n` is
equivalent to every jointly companion-invariant `R`-submodule `W` of `Fin n → R` equaling `⊥` or
`⊤`. -/
@[grind =]
theorem isCompanionIrreducible_iff_forall {n : ℕ} {f g : R[X]} :
    IsCompanionIrreducible n f g ↔
      ∀ W : Submodule R (Fin n → R), IsJointCompanionInvariant n f g W → W = ⊥ ∨ W = ⊤ := by
  refine ⟨fun h W hW ↦ ?_, fun h W hW ↦ ?_⟩
  · let W' : Submodule Rᵐᵒᵖ (Fin n → R) :=
      { W.toAddSubmonoid with
        smul_mem' := fun r x hx ↦ op_smul_eq_smul r.unop x ▸ W.smul_mem r.unop hx }
    exact (h W' hW).imp
      (fun h0 ↦ (Submodule.eq_bot_iff W).mpr ((Submodule.eq_bot_iff W').mp h0))
      (fun h1 : W' = ⊤ ↦ Submodule.eq_top_iff'.mpr fun x ↦ Submodule.eq_top_iff'.mp h1 x)
  · let W' : Submodule R (Fin n → R) :=
      { W.toAddSubmonoid with
        smul_mem' := fun r x hx ↦ op_smul_eq_smul r x ▸ W.smul_mem (MulOpposite.op r) hx }
    exact (h W' hW).imp
      (fun h0 ↦ (Submodule.eq_bot_iff W).mpr ((Submodule.eq_bot_iff W').mp h0))
      (fun h1 : W' = ⊤ ↦ Submodule.eq_top_iff'.mpr fun x ↦ Submodule.eq_top_iff'.mp h1 x)

/-- The `R`-linear map `(Fin m → R) →ₗ[R] (Fin (m + k) → R)` sending a coefficient vector `r` to
the first `m + k` coefficients of `h * ∑ j : Fin m, C (r j) * X ^ j.1`. -/
@[expose]
noncomputable def commonDivisorMap (m k : ℕ) (h : R[X]) : (Fin m → R) →ₗ[R] (Fin (m + k) → R) where
  toFun r i := (h * ∑ j : Fin m, C (r j) * X ^ j.1).coeff i.1
  map_add' r₁ r₂ := by
    ext i
    have hsum : (∑ j : Fin m, C ((r₁ + r₂) j) * X ^ j.1) =
        (∑ j : Fin m, C (r₁ j) * X ^ j.1) + ∑ j : Fin m, C (r₂ j) * X ^ j.1 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [Pi.add_apply, map_add, add_mul]
    rw [hsum, mul_add, coeff_add, Pi.add_apply]
  map_smul' c r := by
    ext i
    have hsum : (∑ j : Fin m, C ((c • r) j) * X ^ j.1) =
        C c * ∑ j : Fin m, C (r j) * X ^ j.1 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc]
    rw [hsum, mul_left_comm, coeff_C_mul, RingHom.id_apply, Pi.smul_apply, smul_eq_mul]

/-- Definitional evaluation of `Matrix.commonDivisorMap` on a vector `r : Fin m → R`. -/
lemma commonDivisorMap_def (m k : ℕ) (h : R[X]) (r : Fin m → R) :
    commonDivisorMap m k h r = fun i ↦ (h * ∑ j : Fin m, C (r j) * X ^ j.1).coeff i.1 :=
  rfl

/-- Coordinate evaluation of `Matrix.commonDivisorMap`. -/
@[simp, grind =]
lemma commonDivisorMap_apply (m k : ℕ) (h : R[X]) (r : Fin m → R) (i : Fin (m + k)) :
    commonDivisorMap m k h r i = (h * ∑ j : Fin m, C (r j) * X ^ j.1).coeff i.1 :=
  rfl

/-- The common-divisor submodule of `Fin (m + k) → R` associated to `(m, k, h)`, defined as the
range of `Matrix.commonDivisorMap m k h`. -/
@[expose]
noncomputable def commonDivisorSubmodule (m k : ℕ) (h : R[X]) : Submodule R (Fin (m + k) → R) :=
  LinearMap.range (commonDivisorMap m k h)

/-- Definitional unfolding of `Matrix.commonDivisorSubmodule`. -/
lemma commonDivisorSubmodule_def (m k : ℕ) (h : R[X]) :
    commonDivisorSubmodule m k h = LinearMap.range (commonDivisorMap m k h) :=
  rfl

/-- Membership characterization for `Matrix.commonDivisorSubmodule`. -/
@[grind =]
lemma mem_commonDivisorSubmodule_iff {m k : ℕ} {h : R[X]} {x : Fin (m + k) → R} :
    x ∈ commonDivisorSubmodule m k h ↔ ∃ r : Fin m → R, commonDivisorMap m k h r = x :=
  LinearMap.mem_range

/-- Over any commutative ring `R`, an `R`-submodule `W` of `Fin (d + 1) → R` that is invariant
under `(companion (d + 1) f).mulVecLin` and contained in the hyperplane `x (Fin.last d) = 0`
equals `⊥`. -/
theorem eq_bot_of_companion_invariant_of_last_eq_zero {d : ℕ} {f : R[X]}
    {W : Submodule R (Fin (d + 1) → R)}
    (hinv : W.map (companion (d + 1) f).mulVecLin ≤ W)
    (hlast : ∀ x ∈ W, x (Fin.last d) = 0) :
    W = ⊥ := by
  have hadd : W.toAddSubgroup = ⊥ :=
    eq_bot_of_companion_mulVec_mem_of_last_eq_zero
      (fun x hx ↦ Submodule.map_le_iff_le_comap.mp hinv hx) hlast
  exact (Submodule.eq_bot_iff W).mpr ((AddSubgroup.eq_bot_iff_forall W.toAddSubgroup).mp hadd)

/-- Any `R`-submodule `W` of `Fin n → R` invariant under `(companion n f).mulVecLin` is invariant
under left-multiplication by `Polynomial.aeval (companion n f) p` for every `p : R[X]`. -/
theorem aeval_companion_mulVec_mem {n : ℕ} {f : R[X]} {W : Submodule R (Fin n → R)}
    (hinv : W.map (companion n f).mulVecLin ≤ W) (p : R[X]) {w : Fin n → R} (hw : w ∈ W) :
    (Polynomial.aeval (companion n f) p) *ᵥ w ∈ W := by
  have hpow : ∀ s : ℕ, (companion n f ^ s) *ᵥ w ∈ W := fun s ↦ by
    induction s with
    | zero => rwa [pow_zero, one_mulVec]
    | succ s ih => rw [pow_succ', ← mulVec_mulVec]; exact Submodule.map_le_iff_le_comap.mp hinv ih
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq => simpa only [map_add, add_mulVec] using W.add_mem ihp ihq
  | monomial s a =>
    rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_mulVec]
    exact W.smul_mem a (hpow s)

/-- If an `R`-submodule `W` of `Fin (d + 1) → R` is invariant under
`(companion (d + 1) f).mulVecLin` and contains `Pi.single 0 1`, then `W = ⊤`. -/
theorem eq_top_of_companion_invariant_of_single_zero_mem {d : ℕ} {f : R[X]}
    {W : Submodule R (Fin (d + 1) → R)}
    (hinv : W.map (companion (d + 1) f).mulVecLin ≤ W) (h0 : Pi.single 0 1 ∈ W) :
    W = ⊤ :=
  Submodule.eq_top_iff'.mpr fun x ↦
    let ⟨q, hq⟩ := surjective_aeval_companion_mulVec_single_zero d f x
    hq ▸ aeval_companion_mulVec_mem hinv q h0

private lemma degree_sum_fin_lt {m : ℕ} (r : Fin m → R) :
    (∑ j : Fin m, C (r j) * X ^ j.1).degree < (m : WithBot ℕ) :=
  (degree_lt_iff_coeff_zero _ _).mpr fun i hi ↦ by
    rw [coeff_sum_fin_C_mul_X_pow, dite_eq_right (Nat.not_lt.mpr hi)]

private lemma degree_mul_lt_of_degree_eq_of_degree_lt {m k : ℕ} {h q : R[X]}
    (hdeg : h.degree = (k : WithBot ℕ)) (hq : q.degree < (m : WithBot ℕ)) :
    (h * q).degree < ((m + k : ℕ) : WithBot ℕ) := by
  refine lt_of_le_of_lt (degree_mul_le h q) ?_
  rw [hdeg]
  cases hqd : q.degree with
  | bot => exact WithBot.bot_lt_coe (m + k)
  | coe d =>
    rw [hqd] at hq
    have hd : d < m := WithBot.coe_lt_coe.mp hq
    exact WithBot.coe_lt_coe.mpr (by omega : k + d < m + k)

/-- Over any commutative ring `R` (including the zero ring), if `h : R[X]` satisfies
`h.coeff k = 1` and `h.degree ≤ k`, then the linear map `Matrix.commonDivisorMap m k h` is
injective. -/
theorem injective_commonDivisorMap_of_coeff {m k : ℕ} {h : R[X]} (hhc : h.coeff k = 1)
    (hdeg : h.degree ≤ (k : ℕ)) :
    Function.Injective (commonDivisorMap m k h) := by
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · exact Function.injective_of_subsingleton _
  · have hdeg' : h.degree = (k : ℕ) :=
      le_antisymm hdeg (le_degree_of_ne_zero (hhc.symm ▸ one_ne_zero))
    have hh : h.Monic := by
      rw [Monic, leadingCoeff, natDegree_eq_of_degree_eq_some hdeg', hhc]
    rw [injective_iff_map_eq_zero]
    intro r hr
    let q : R[X] := ∑ j : Fin m, C (r j) * X ^ j.1
    have hmul_deg : (h * q).degree < (m + k : ℕ) :=
      degree_mul_lt_of_degree_eq_of_degree_lt hdeg' (degree_sum_fin_lt r)
    have hmul_zero : q * h = 0 := by
      rw [mul_comm]
      ext i
      rw [coeff_zero]
      by_cases hi : i < m + k
      · have eval_i := congrFun hr ⟨i, hi⟩
        rwa [commonDivisorMap_apply, Pi.zero_apply] at eval_i
      · exact coeff_eq_zero_of_degree_lt
          (lt_of_lt_of_le hmul_deg (WithBot.coe_le_coe.mpr (Nat.not_lt.mp hi)))
    have hq_zero : q = 0 := hh.mul_left_eq_zero_iff.mp hmul_zero
    ext j
    have hj := congrArg (fun p : R[X] ↦ p.coeff j.1) hq_zero
    dsimp only [q] at hj
    rwa [coeff_sum_fin_C_mul_X_pow, dite_eq_left j.2, coeff_zero] at hj

/-- Explicit `R`-linear equivalence `(Fin m → R) ≃ₗ[R] commonDivisorSubmodule m k h` over any
commutative ring `R` (including the zero ring) when `h.coeff k = 1` and `h.degree ≤ k`. -/
@[expose]
noncomputable def commonDivisorSubmoduleEquivOfCoeff {m k : ℕ} {h : R[X]}
    (hhc : h.coeff k = 1) (hdeg : h.degree ≤ (k : ℕ)) :
    (Fin m → R) ≃ₗ[R] commonDivisorSubmodule m k h :=
  LinearEquiv.ofInjective (commonDivisorMap m k h) (injective_commonDivisorMap_of_coeff hhc hdeg)

/-- Definitional unfolding of `Matrix.commonDivisorSubmoduleEquivOfCoeff`. -/
lemma commonDivisorSubmoduleEquivOfCoeff_def {m k : ℕ} {h : R[X]}
    (hhc : h.coeff k = 1) (hdeg : h.degree ≤ (k : ℕ)) :
    commonDivisorSubmoduleEquivOfCoeff hhc hdeg =
      LinearEquiv.ofInjective (commonDivisorMap m k h)
        (injective_commonDivisorMap_of_coeff hhc hdeg) :=
  rfl

/-- Coercing `commonDivisorSubmoduleEquivOfCoeff hhc hdeg r` to `Fin (m + k) → R` recovers
`commonDivisorMap m k h r`. -/
@[simp]
theorem coe_commonDivisorSubmoduleEquivOfCoeff_apply {m k : ℕ} {h : R[X]}
    (hhc : h.coeff k = 1) (hdeg : h.degree ≤ (k : ℕ)) (r : Fin m → R) :
    (commonDivisorSubmoduleEquivOfCoeff hhc hdeg r : Fin (m + k) → R) =
      commonDivisorMap m k h r :=
  rfl

/-- Applying `commonDivisorMap m k h` to `(commonDivisorSubmoduleEquivOfCoeff hhc hdeg).symm x`
recovers `x`. -/
@[simp]
theorem commonDivisorMap_commonDivisorSubmoduleEquivOfCoeff_symm_apply {m k : ℕ} {h : R[X]}
    (hhc : h.coeff k = 1) (hdeg : h.degree ≤ (k : ℕ)) (x : commonDivisorSubmodule m k h) :
    commonDivisorMap m k h ((commonDivisorSubmoduleEquivOfCoeff hhc hdeg).symm x) = x :=
  LinearEquiv.ofInjective_symm_apply (commonDivisorMap m k h) x

/-- For any monic polynomial `h : R[X]` of degree `k` over a commutative ring `R`, the linear map
`Matrix.commonDivisorMap m k h` is injective. -/
theorem injective_commonDivisorMap {m k : ℕ} {h : R[X]} (hh : h.Monic)
    (hdeg : h.degree = (k : ℕ)) :
    Function.Injective (commonDivisorMap m k h) := by
  refine injective_commonDivisorMap_of_coeff ?_ hdeg.le
  rw [← natDegree_eq_of_degree_eq_some hdeg, coeff_natDegree, hh.leadingCoeff]

/-- Explicit `R`-linear equivalence `(Fin m → R) ≃ₗ[R] commonDivisorSubmodule m k h` induced by a
monic polynomial `h : R[X]` of degree `k`. -/
@[expose]
noncomputable def commonDivisorSubmoduleEquiv {m k : ℕ} {h : R[X]} (hh : h.Monic)
    (hdeg : h.degree = (k : ℕ)) :
    (Fin m → R) ≃ₗ[R] commonDivisorSubmodule m k h :=
  LinearEquiv.ofInjective (commonDivisorMap m k h) (injective_commonDivisorMap hh hdeg)

/-- Definitional unfolding of `Matrix.commonDivisorSubmoduleEquiv`. -/
lemma commonDivisorSubmoduleEquiv_def {m k : ℕ} {h : R[X]} (hh : h.Monic)
    (hdeg : h.degree = (k : ℕ)) :
    commonDivisorSubmoduleEquiv hh hdeg =
      LinearEquiv.ofInjective (commonDivisorMap m k h) (injective_commonDivisorMap hh hdeg) :=
  rfl

/-- Coercing `commonDivisorSubmoduleEquiv hh hdeg r` to `Fin (m + k) → R` recovers
`commonDivisorMap m k h r`. -/
@[simp]
theorem coe_commonDivisorSubmoduleEquiv_apply {m k : ℕ} {h : R[X]} (hh : h.Monic)
    (hdeg : h.degree = (k : ℕ)) (r : Fin m → R) :
    (commonDivisorSubmoduleEquiv hh hdeg r : Fin (m + k) → R) = commonDivisorMap m k h r :=
  rfl

/-- Applying `commonDivisorMap m k h` to `(commonDivisorSubmoduleEquiv hh hdeg).symm x` recovers
`x`. -/
@[simp]
theorem commonDivisorMap_commonDivisorSubmoduleEquiv_symm_apply {m k : ℕ} {h : R[X]}
    (hh : h.Monic) (hdeg : h.degree = (k : ℕ)) (x : commonDivisorSubmodule m k h) :
    commonDivisorMap m k h ((commonDivisorSubmoduleEquiv hh hdeg).symm x) = x :=
  LinearEquiv.ofInjective_symm_apply (commonDivisorMap m k h) x

end CommRing

section CommRingNontrivial

variable {R : Type*} [CommRing R] [Nontrivial R]

private lemma coeff_vec_companion_mulVec {n : ℕ} (hn : 1 ≤ n) {f P : R[X]}
    (hf : f.Monic) (hfdeg : f.degree = (n : ℕ)) (hP : P.degree < (n : ℕ)) :
    companion n f *ᵥ (fun i : Fin n ↦ P.coeff i.1) =
      fun i : Fin n ↦ ((X * P) %ₘ f).coeff i.1 := by
  rcases n with _ | d
  · omega
  have hvec : (fun i : Fin (d + 1) ↦ P.coeff i.1) =
      (Polynomial.aeval (companion (d + 1) f) P) *ᵥ Pi.single 0 1 :=
    funext fun i ↦ (aeval_companion_mulVec_single_zero_of_degree_lt f hP i).symm
  have hf_zero : Polynomial.aeval (companion (d + 1) f) f = 0 :=
    (aeval_companion_eq_zero_iff_dvd hf hfdeg f).mpr dvd_rfl
  have hxp_eval : Polynomial.aeval (companion (d + 1) f) (X * P) =
      Polynomial.aeval (companion (d + 1) f) ((X * P) %ₘ f) := by
    conv_lhs => rw [← modByMonic_add_div (X * P) f]
    rw [map_add, map_mul, hf_zero, zero_mul, add_zero]
  have hrem_deg : ((X * P) %ₘ f).degree < (d + 1 : ℕ) :=
    hfdeg ▸ degree_modByMonic_lt (X * P) hf
  have hmul : companion (d + 1) f * Polynomial.aeval (companion (d + 1) f) P =
      Polynomial.aeval (companion (d + 1) f) (X * P) := by
    rw [map_mul, aeval_X]
  rw [hvec, mulVec_mulVec, hmul, hxp_eval]
  exact funext fun i ↦ aeval_companion_mulVec_single_zero_of_degree_lt f hrem_deg i

/-- Over a nontrivial commutative ring `R`, if `h` is monic of degree `k` and divides a monic
polynomial `f` of degree `m + k`, then `commonDivisorSubmodule m k h` is invariant under
`(companion (m + k) f).mulVecLin`. -/
theorem companion_invariant_commonDivisorSubmodule {m k : ℕ} {h f : R[X]}
    (hh : h.Monic) (hdeg : h.degree = (k : ℕ)) (hf : f.Monic)
    (hfdeg : f.degree = (m + k : ℕ)) (hfdvd : h ∣ f) :
    (commonDivisorSubmodule m k h).map (companion (m + k) f).mulVecLin ≤
      commonDivisorSubmodule m k h := by
  rw [Submodule.map_le_iff_le_comap]
  rintro x ⟨r, rfl⟩
  rcases m with _ | m'
  · have hr0 : r = 0 := Subsingleton.elim r 0
    rw [Submodule.mem_comap, mulVecLin_apply, hr0, map_zero, mulVec_zero]
    exact (commonDivisorSubmodule 0 k h).zero_mem
  · obtain ⟨f₁, hf_eq⟩ := hfdvd
    have hf₁ : f₁.Monic := hh.of_mul_monic_left (hf_eq ▸ hf)
    have hf₁_deg : f₁.degree = (m' + 1 : ℕ) := by
      have hsum : (h * f₁).degree = h.degree + f₁.degree := hf₁.degree_mul
      rw [← hf_eq, hfdeg, hdeg] at hsum
      cases hfd : f₁.degree with
      | bot => exact absurd (degree_eq_bot.mp hfd) hf₁.ne_zero
      | coe d =>
        rw [hfd] at hsum
        have hd : m' + 1 + k = k + d := WithBot.coe_inj.mp hsum
        exact WithBot.coe_inj.mpr (by omega : d = m' + 1)
    let q : R[X] := ∑ j : Fin (m' + 1), C (r j) * X ^ j.1
    let rem : R[X] := (X * q) %ₘ f₁
    have hrem_deg : rem.degree < (m' + 1 : ℕ) := hf₁_deg ▸ degree_modByMonic_lt (X * q) hf₁
    have hhq_deg : (h * q).degree < (m' + 1 + k : ℕ) :=
      degree_mul_lt_of_degree_eq_of_degree_lt hdeg (degree_sum_fin_lt r)
    have hhrem_deg : (h * rem).degree < (m' + 1 + k : ℕ) :=
      degree_mul_lt_of_degree_eq_of_degree_lt hdeg hrem_deg
    have hmod_eq : (X * (h * q)) %ₘ f = h * rem := by
      have hdvd_sub : f ∣ X * (h * q) - h * rem := by
        refine ⟨(X * q) /ₘ f₁, ?_⟩
        have hdiv : rem + f₁ * ((X * q) /ₘ f₁) = X * q := modByMonic_add_div (X * q) f₁
        calc X * (h * q) - h * rem = h * (X * q) - h * rem := by ring
          _ = h * (rem + f₁ * ((X * q) /ₘ f₁)) - h * rem := by rw [hdiv]
          _ = (h * f₁) * ((X * q) /ₘ f₁) := by ring
          _ = f * ((X * q) /ₘ f₁) := by rw [hf_eq]
      rw [modByMonic_eq_of_dvd_sub hf hdvd_sub,
        (modByMonic_eq_self_iff hf).mpr (hfdeg.symm ▸ hhrem_deg)]
    let r' : Fin (m' + 1) → R := fun j ↦ rem.coeff j.1
    have hrem_sum : rem = ∑ j : Fin (m' + 1), C (r' j) * X ^ j.1 := by
      ext i
      rw [coeff_sum_fin_C_mul_X_pow]
      split_ifs with hi
      · rfl
      · exact coeff_eq_zero_of_degree_lt
          (lt_of_lt_of_le hrem_deg (WithBot.coe_le_coe.mpr (Nat.not_lt.mp hi)))
    rw [Submodule.mem_comap, mulVecLin_apply, mem_commonDivisorSubmodule_iff]
    refine ⟨r', ?_⟩
    have hstep := coeff_vec_companion_mulVec (by omega : 1 ≤ m' + 1 + k) hf hfdeg hhq_deg
    rw [hmod_eq] at hstep
    ext i
    rw [commonDivisorMap_apply, ← hrem_sum]
    exact (congrFun hstep i).symm

/-- Over a nontrivial commutative ring `R`, if `h` is monic of degree `k` and divides monic
polynomials `f, g` of degree `m + k`, then `commonDivisorSubmodule m k h` is jointly
`(companion (m + k) f, companion (m + k) g)`-invariant. -/
theorem isJointCompanionInvariant_commonDivisorSubmodule {m k : ℕ} {h f g : R[X]}
    (hh : h.Monic) (hdeg : h.degree = (k : ℕ))
    (hf : f.Monic) (hfdeg : f.degree = (m + k : ℕ))
    (hg : g.Monic) (hgdeg : g.degree = (m + k : ℕ))
    (hfdvd : h ∣ f) (hgdvd : h ∣ g) :
    IsJointCompanionInvariant (m + k) f g (commonDivisorSubmodule m k h) :=
  isJointCompanionInvariant_iff_map_mulVecLin.mpr
    ⟨companion_invariant_commonDivisorSubmodule hh hdeg hf hfdeg hfdvd,
      companion_invariant_commonDivisorSubmodule hh hdeg hg hgdeg hgdvd⟩

/-- Over a nontrivial commutative ring `R`, for `1 ≤ m` and any monic polynomial `h : R[X]` of
degree `k`, `commonDivisorSubmodule m k h` is nonzero. -/
theorem commonDivisorSubmodule_ne_bot {m k : ℕ} (hm : 1 ≤ m) {h : R[X]} (hh : h.Monic)
    (hdeg : h.degree = (k : ℕ)) :
    commonDivisorSubmodule m k h ≠ ⊥ := by
  intro hbot
  let e0 : Fin m → R := Pi.single ⟨0, hm⟩ 1
  have he0_mem : commonDivisorMap m k h e0 ∈ commonDivisorSubmodule m k h := ⟨e0, rfl⟩
  rw [hbot, Submodule.mem_bot] at he0_mem
  have he0_eq : e0 = 0 :=
    injective_commonDivisorMap hh hdeg (he0_mem.trans (map_zero _).symm)
  have hval := congrFun he0_eq ⟨0, hm⟩
  dsimp only [e0] at hval
  rw [Pi.single_eq_same, Pi.zero_apply] at hval
  exact one_ne_zero hval

/-- Over a nontrivial commutative ring `R`, for `1 ≤ k` and any monic polynomial `h : R[X]` of
degree `k`, the initial standard basis vector `Pi.single ⟨0, _⟩ 1` does not belong to
`commonDivisorSubmodule m k h`. -/
theorem single_zero_notMem_commonDivisorSubmodule (m : ℕ) {k : ℕ} (hk : 1 ≤ k) {h : R[X]}
    (hh : h.Monic) (hdeg : h.degree = (k : ℕ)) :
    Pi.single ⟨0, Nat.add_pos_right m hk⟩ (1 : R) ∉ commonDivisorSubmodule m k h := by
  rintro ⟨r, hr⟩
  let q : R[X] := ∑ j : Fin m, C (r j) * X ^ j.1
  have hhq_deg : (h * q).degree < (m + k : ℕ) :=
    degree_mul_lt_of_degree_eq_of_degree_lt hdeg (degree_sum_fin_lt r)
  have hmul_one : h * q = 1 := by
    ext i
    by_cases hi : i < m + k
    · have hi_eq := congrFun hr ⟨i, hi⟩
      rw [commonDivisorMap_apply] at hi_eq
      rw [hi_eq]
      rcases i with _ | i'
      · rw [Pi.single_eq_same, AddMonoidAlgebra.coeff_one_zero]
      · have hne : (⟨i' + 1, hi⟩ : Fin (m + k)) ≠ ⟨0, Nat.add_pos_right m hk⟩ :=
          fun h0 ↦ Nat.succ_ne_zero i' (congrArg Fin.val h0)
        rw [Pi.single_eq_of_ne hne, coeff_one, ite_eq_right (Nat.succ_ne_zero i')]
    · rw [coeff_eq_zero_of_degree_lt
          (lt_of_lt_of_le hhq_deg (WithBot.coe_le_coe.mpr (Nat.not_lt.mp hi))),
        coeff_one, ite_eq_right (by omega : i ≠ 0)]
  have hq_ne : q ≠ 0 := fun hq0 ↦ zero_ne_one (by rwa [hq0, mul_zero] at hmul_one)
  have hdeg_prod : (q * h).degree = q.degree + h.degree := hh.degree_mul
  rw [mul_comm, hmul_one, degree_one, hdeg] at hdeg_prod
  have hq_nonneg : 0 ≤ q.degree := zero_le_degree_iff.mpr hq_ne
  cases hqd : q.degree with
  | bot => rw [hqd] at hq_nonneg; exact absurd hq_nonneg (by decide)
  | coe d =>
    rw [hqd] at hdeg_prod
    have h0 : 0 = d + k := WithBot.coe_inj.mp hdeg_prod
    omega

/-- Over a nontrivial commutative ring `R`, for `1 ≤ k` and any monic polynomial `h : R[X]` of
degree `k`, `commonDivisorSubmodule m k h` is a proper submodule (`≠ ⊤`). -/
theorem commonDivisorSubmodule_ne_top {m k : ℕ} (hk : 1 ≤ k) {h : R[X]} (hh : h.Monic)
    (hdeg : h.degree = (k : ℕ)) :
    commonDivisorSubmodule m k h ≠ ⊤ :=
  fun htop ↦ single_zero_notMem_commonDivisorSubmodule m hk hh hdeg (htop ▸ Submodule.mem_top)

end CommRingNontrivial

section ClosureField

variable {K α : Type*} [Field K] [Fintype α] [DecidableEq α]

private lemma map_inv_mulVecLin_le_of_map_mulVecLin_le (g : GL α K) (W : Submodule K (α → K))
    (hgW : W.map (g : Matrix α α K).mulVecLin ≤ W) :
    W.map (↑g⁻¹ : Matrix α α K).mulVecLin ≤ W := by
  have hgW' : ∀ v ∈ W, (g : Matrix α α K).mulVecLin v ∈ W :=
    Submodule.map_le_iff_le_comap.mp hgW
  let L : W →ₗ[K] W := LinearMap.restrict (g : Matrix α α K).mulVecLin hgW'
  have hL_inj : Function.Injective L := by
    intro u v huv
    have hval : (g : Matrix α α K) *ᵥ u.1 = (g : Matrix α α K) *ᵥ v.1 := congrArg Subtype.val huv
    have hinv := congrArg ((↑g⁻¹ : Matrix α α K) *ᵥ ·) hval
    rw [mulVec_mulVec, mulVec_mulVec, Units.inv_mul, one_mulVec, one_mulVec] at hinv
    exact Subtype.ext hinv
  have hL_surj : Function.Surjective L := LinearMap.surjective_of_injective hL_inj
  rw [Submodule.map_le_iff_le_comap]
  intro w hw
  obtain ⟨u, hu⟩ := hL_surj ⟨w, hw⟩
  have hu_val : (g : Matrix α α K) *ᵥ u.1 = w := congrArg Subtype.val hu
  rw [Submodule.mem_comap, mulVecLin_apply, ← hu_val, mulVec_mulVec, Units.inv_mul, one_mulVec]
  exact u.2

/-- Over a field `K` and finite index type `α`, a subspace `W ≤ K^α` is invariant under every
element of `Subgroup.closure S` if and only if `W` is invariant under every generator in `S`. -/
theorem submodule_map_mulVecLin_le_closure_iff (S : Set (GL α K)) (W : Submodule K (α → K)) :
    (∀ g ∈ Subgroup.closure S, W.map (g : Matrix α α K).mulVecLin ≤ W) ↔
      (∀ s ∈ S, W.map (s : Matrix α α K).mulVecLin ≤ W) := by
  refine ⟨fun h s hs ↦ h s (Subgroup.subset_closure hs), fun hS g hg ↦ ?_⟩
  induction hg using Subgroup.closure_induction with
  | mem s hs => exact hS s hs
  | one => rw [Units.val_one, mulVecLin_one, Submodule.map_id]
  | mul x y _ _ ihx ihy =>
    rw [Units.val_mul, mulVecLin_mul, Submodule.map_comp]
    exact (Submodule.map_mono ihy).trans ihx
  | inv x _ ihx => exact map_inv_mulVecLin_le_of_map_mulVecLin_le x W ihx

end ClosureField

section Field

variable {K : Type*} [Field K]

private lemma monic_normalize_of_ne_zero {u : K[X]} (hu : u ≠ 0) :
    (C u.leadingCoeff⁻¹ * u).Monic := by
  rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hu)]

private lemma one_le_degree_of_ne_zero_of_not_isUnit {p : K[X]} (hp0 : p ≠ 0)
    (hpu : ¬ IsUnit p) :
    (1 : ℕ) ≤ p.degree := by
  cases hpd : p.degree with
  | bot => exact absurd (degree_eq_bot.mp hpd) hp0
  | coe k =>
    rcases k with _ | k'
    · exact absurd (isUnit_iff_degree_eq_zero.mpr hpd) hpu
    · exact WithBot.coe_le_coe.mpr (Nat.succ_pos k')

private lemma not_isCompanionIrreducible_of_dvd {n : ℕ} {f g h : K[X]}
    (hf : f.Monic) (hfdeg : f.degree = (n : ℕ)) (hg : g.Monic) (hgdeg : g.degree = (n : ℕ))
    (hh : h.Monic) (hfdvd : h ∣ f) (hgdvd : h ∣ g)
    (hpos : (1 : ℕ) ≤ h.degree) (hlt : h.degree < (n : ℕ)) :
    ¬ IsCompanionIrreducible n f g := by
  have hdeg : h.degree = (h.natDegree : ℕ) := degree_eq_natDegree hh.ne_zero
  have hk : 1 ≤ h.natDegree := WithBot.coe_le_coe.mp (hpos.trans_eq hdeg)
  have hkn : h.natDegree < n := WithBot.coe_lt_coe.mp (hdeg.symm.trans_lt hlt)
  have hm : 1 ≤ n - h.natDegree := by omega
  have hn_eq : n - h.natDegree + h.natDegree = n := by omega
  have hfdeg' : f.degree = (n - h.natDegree + h.natDegree : ℕ) := hn_eq.symm ▸ hfdeg
  have hgdeg' : g.degree = (n - h.natDegree + h.natDegree : ℕ) := hn_eq.symm ▸ hgdeg
  intro hirr
  rw [← hn_eq, isCompanionIrreducible_iff_forall] at hirr
  rcases hirr (commonDivisorSubmodule (n - h.natDegree) h.natDegree h)
      (isJointCompanionInvariant_commonDivisorSubmodule hh hdeg hf hfdeg' hg hgdeg'
        hfdvd hgdvd) with
    hbot | htop
  · exact commonDivisorSubmodule_ne_bot hm hh hdeg hbot
  · exact commonDivisorSubmodule_ne_top hk hh hdeg htop

private lemma eq_of_monic_of_dvd_of_degree_eq {n : ℕ} {f h : K[X]}
    (hf : f.Monic) (hfdeg : f.degree = (n : ℕ)) (hh : h.Monic) (hhdeg : h.degree = (n : ℕ))
    (hdvd : h ∣ f) :
    f = h := by
  obtain ⟨q, hq⟩ := hdvd
  have hq_monic : q.Monic := hh.of_mul_monic_left (hq ▸ hf)
  have hq_deg : q.degree = 0 := by
    have hsum : (h * q).degree = h.degree + q.degree := hq_monic.degree_mul
    rw [← hq, hfdeg, hhdeg] at hsum
    cases hqd : q.degree with
    | bot => exact absurd (degree_eq_bot.mp hqd) hq_monic.ne_zero
    | coe r =>
      rw [hqd] at hsum
      have hr : n = n + r := WithBot.coe_inj.mp hsum
      exact WithBot.coe_inj.mpr (by omega : r = 0)
  rw [hq, eq_one_of_monic_natDegree_zero hq_monic
      (natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq hq_deg)), mul_one]

private lemma eq_top_of_isCoprime_of_aeval_mem {d : ℕ} {f q : K[X]} (hf : f.Monic)
    (hfdeg : f.degree = (d + 1 : ℕ)) {W : Submodule K (Fin (d + 1) → K)}
    (hWf : W.map (companion (d + 1) f).mulVecLin ≤ W) (hcop : IsCoprime f q)
    (hqW : (Polynomial.aeval (companion (d + 1) f) q) *ᵥ Pi.single 0 1 ∈ W) :
    W = ⊤ := by
  obtain ⟨a, b, hab⟩ := hcop
  have hf0 : Polynomial.aeval (companion (d + 1) f) f = 0 :=
    (aeval_companion_eq_zero_iff_dvd hf hfdeg f).mpr dvd_rfl
  have hone := congrArg (Polynomial.aeval (companion (d + 1) f)) hab
  rw [map_add, map_mul, map_mul, hf0, mul_zero, zero_add, map_one] at hone
  have he0 : Pi.single 0 1 ∈ W := by
    have hmem := aeval_companion_mulVec_mem hWf b hqW
    rwa [mulVec_mulVec, hone, one_mulVec] at hmem
  exact eq_top_of_companion_invariant_of_single_zero_mem hWf he0

/-- **Universal Beukers–Heckman Irreducibility Theorem**: over any field `K` and in any dimension
`d + 1 ≥ 1`, a pair of monic polynomials `f, g : K[X]` of degree `d + 1` is companion-irreducible
if and only if `IsCoprime f g` or `f = g ∧ Irreducible f`. -/
theorem isCompanionIrreducible_iff {d : ℕ} {f g : K[X]} (hf : f.Monic)
    (hfdeg : f.degree = (d + 1 : ℕ)) (hg : g.Monic) (hgdeg : g.degree = (d + 1 : ℕ)) :
    IsCompanionIrreducible (d + 1) f g ↔ IsCoprime f g ∨ (f = g ∧ Irreducible f) := by
  refine ⟨fun hirr ↦ ?_, fun h ↦ isCompanionIrreducible_iff_forall.mpr fun W hW ↦ ?_⟩
  · classical
    by_cases hcop : IsCoprime f g
    · exact Or.inl hcop
    · refine Or.inr ?_
      let u : K[X] := EuclideanDomain.gcd f g
      have hudvd_f : u ∣ f := EuclideanDomain.gcd_dvd_left f g
      have hudvd_g : u ∣ g := EuclideanDomain.gcd_dvd_right f g
      have hu_ne : u ≠ 0 := fun hu0 ↦ hf.ne_zero (eq_zero_of_zero_dvd (hu0 ▸ hudvd_f))
      have hu_not_unit : ¬ IsUnit u := by
        rintro ⟨v, hv⟩
        apply hcop
        refine ⟨↑v⁻¹ * EuclideanDomain.gcdA f g, ↑v⁻¹ * EuclideanDomain.gcdB f g, ?_⟩
        have hbez := EuclideanDomain.gcd_eq_gcd_ab f g
        calc (↑v⁻¹ * EuclideanDomain.gcdA f g) * f + (↑v⁻¹ * EuclideanDomain.gcdB f g) * g
            = ↑v⁻¹ * (f * EuclideanDomain.gcdA f g + g * EuclideanDomain.gcdB f g) := by ring
          _ = ↑v⁻¹ * u := by rw [← hbez]
          _ = ↑v⁻¹ * ↑v := by rw [hv]
          _ = 1 := Units.inv_mul v
      let h : K[X] := C u.leadingCoeff⁻¹ * u
      have hh : h.Monic := monic_normalize_of_ne_zero hu_ne
      have hu_eq : u = C u.leadingCoeff * h := by
        rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ (leadingCoeff_ne_zero.mpr hu_ne), map_one,
          one_mul]
      have hhdvd_u : h ∣ u := ⟨C u.leadingCoeff, hu_eq.trans (mul_comm _ _)⟩
      have hfdvd : h ∣ f := dvd_trans hhdvd_u hudvd_f
      have hgdvd : h ∣ g := dvd_trans hhdvd_u hudvd_g
      have hh_not_unit : ¬ IsUnit h := fun hh_unit ↦ hu_not_unit (hu_eq ▸
        IsUnit.mul (isUnit_C.mpr ((leadingCoeff_ne_zero.mpr hu_ne).isUnit)) hh_unit)
      have hh_pos : (1 : ℕ) ≤ h.degree :=
        one_le_degree_of_ne_zero_of_not_isUnit hh.ne_zero hh_not_unit
      have hh_le : h.degree ≤ (d + 1 : ℕ) := hfdeg ▸ degree_le_of_dvd hfdvd hf.ne_zero
      rcases lt_or_eq_of_le hh_le with hh_lt | hh_eq
      · exact absurd hirr
          (not_isCompanionIrreducible_of_dvd hf hfdeg hg hgdeg hh hfdvd hgdvd hh_pos hh_lt)
      · have hf_eq_h : f = h := eq_of_monic_of_dvd_of_degree_eq hf hfdeg hh hh_eq hfdvd
        have hg_eq_h : g = h := eq_of_monic_of_dvd_of_degree_eq hg hgdeg hh hh_eq hgdvd
        have hfg : f = g := hf_eq_h.trans hg_eq_h.symm
        refine ⟨hfg, fun hfu ↦ Nat.succ_ne_zero d
          (WithBot.coe_inj.mp (hfdeg.symm.trans (isUnit_iff_degree_eq_zero.mp hfu))),
          fun a b hab ↦ ?_⟩
        by_contra! hnot
        obtain ⟨ha_nu, hb_nu⟩ := hnot
        have ha_ne : a ≠ 0 := fun ha0 ↦ hf.ne_zero (by rw [hab, ha0, zero_mul])
        have hb_ne : b ≠ 0 := fun hb0 ↦ hf.ne_zero (by rw [hab, hb0, mul_zero])
        let c : K := a.leadingCoeff
        let h₁ : K[X] := C c⁻¹ * a
        have hh₁ : h₁.Monic := monic_normalize_of_ne_zero ha_ne
        have ha_eq : a = C c * h₁ := by
          rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ (leadingCoeff_ne_zero.mpr ha_ne), map_one,
            one_mul]
        have hh₁_dvd_f : h₁ ∣ f := ⟨C c * b, by
          calc f = a * b := hab
            _ = (C c * h₁) * b := by rw [ha_eq]
            _ = h₁ * (C c * b) := by ring⟩
        have hh₁_deg_eq : h₁.degree = a.degree :=
          degree_C_mul (inv_ne_zero (leadingCoeff_ne_zero.mpr ha_ne))
        have ha_pos : (1 : ℕ) ≤ a.degree :=
          one_le_degree_of_ne_zero_of_not_isUnit ha_ne ha_nu
        have hb_pos : (1 : ℕ) ≤ b.degree :=
          one_le_degree_of_ne_zero_of_not_isUnit hb_ne hb_nu
        have hh₁_lt : h₁.degree < (d + 1 : ℕ) := by
          rw [hh₁_deg_eq, ← hfdeg, hab, degree_mul]
          cases had : a.degree with
          | bot => exact absurd (degree_eq_bot.mp had) ha_ne
          | coe ka =>
            cases hbd : b.degree with
            | bot => exact absurd (degree_eq_bot.mp hbd) hb_ne
            | coe kb =>
              have hkb : 1 ≤ kb := WithBot.coe_le_coe.mp (hbd ▸ hb_pos)
              exact WithBot.coe_lt_coe.mpr (by omega : ka < ka + kb)
        exact not_isCompanionIrreducible_of_dvd hf hfdeg hg hgdeg hh₁ hh₁_dvd_f
          (hfg ▸ hh₁_dvd_f) (hh₁_deg_eq ▸ ha_pos) hh₁_lt hirr
  · by_cases hWbot : W = ⊥
    · exact Or.inl hWbot
    · refine Or.inr ?_
      rcases h with hcop | ⟨rfl, hfirr⟩
      · have hex_last : ∃ v ∈ W, v (Fin.last d) ≠ 0 := by
          by_contra! hall
          exact hWbot (eq_bot_of_companion_invariant_of_last_eq_zero hW.left hall)
        obtain ⟨v, hvW, hv_last⟩ := hex_last
        let w : Fin (d + 1) → K := (v (Fin.last d))⁻¹ • v
        have hwW : w ∈ W := W.smul_mem _ hvW
        have hw_last : w (Fin.last d) = 1 := by
          simp only [w, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hv_last]
        have hzW : (companion (d + 1) f - companion (d + 1) g) *ᵥ w ∈ W := by
          rw [sub_mulVec]
          exact W.sub_mem (hW.1 _ hwW) (hW.2 _ hwW)
        have hdeg_sub : (g - f).degree < (d + 1 : ℕ) := by
          rw [← hgdeg]
          exact degree_sub_lt_left (hgdeg.trans hfdeg.symm) hg.ne_zero
            (hg.leadingCoeff.trans hf.leadingCoeff.symm)
        have haeval_eq : (Polynomial.aeval (companion (d + 1) f) (g - f)) *ᵥ Pi.single 0 1 =
            (companion (d + 1) f - companion (d + 1) g) *ᵥ w := by
          ext i
          rw [aeval_companion_mulVec_single_zero_of_degree_lt f hdeg_sub i, coeff_sub,
            companion_sub_companion_mulVec, hw_last, mul_one]
        have hcop_sub : IsCoprime f (g - f) := by
          obtain ⟨a, b, hab⟩ := hcop
          exact ⟨a + b, b, by linear_combination hab⟩
        rw [← haeval_eq] at hzW
        exact eq_top_of_isCoprime_of_aeval_mem hf hfdeg hW.left hcop_sub hzW
      · obtain ⟨w, hwW, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWbot
        obtain ⟨q, hq⟩ := surjective_aeval_companion_mulVec_single_zero d f w
        have hq' : (Polynomial.aeval (companion (d + 1) f) q) *ᵥ Pi.single 0 1 = w := hq
        have hndvd : ¬ (f ∣ q) := by
          intro hdvd
          have hq0 := (aeval_companion_eq_zero_iff_dvd hf hfdeg q).mpr hdvd
          rw [hq0, zero_mulVec] at hq'
          exact hw_ne hq'.symm
        have hrel : IsRelPrime f q := by
          intro c hcf hcq
          obtain ⟨s, hs⟩ := hcf
          rcases hfirr.isUnit_or_isUnit hs with hcu | ⟨u, rfl⟩
          · exact hcu
          · refine absurd (dvd_trans ⟨↑u⁻¹, ?_⟩ hcq) hndvd
            rw [hs, mul_assoc, Units.mul_inv, mul_one]
        rw [← hq'] at hwW
        exact eq_top_of_isCoprime_of_aeval_mem hf hfdeg hW.left hrel.isCoprime hwW

/-- When `f.coeff 0` and `g.coeff 0` are units in `K`, companion-irreducibility of `(f, g)` in
dimension `d + 1` is equivalent to irreducibility of `Fin (d + 1) → K` under the subgroup
`Subgroup.closure {companionGL d f hf0, companionGL d g hg0} ≤ GL (Fin (d + 1)) K`. -/
theorem isCompanionIrreducible_iff_forall_closure_companionGL {d : ℕ} {f g : K[X]}
    (hf0 : IsUnit (f.coeff 0)) (hg0 : IsUnit (g.coeff 0)) :
    IsCompanionIrreducible (d + 1) f g ↔
      ∀ W : Submodule K (Fin (d + 1) → K),
        (∀ h ∈ Subgroup.closure
            ({companionGL d f hf0, companionGL d g hg0} : Set (GL (Fin (d + 1)) K)),
          W.map (h : Matrix (Fin (d + 1)) (Fin (d + 1)) K).mulVecLin ≤ W) →
          W = ⊥ ∨ W = ⊤ := by
  rw [isCompanionIrreducible_iff_forall]
  refine forall_congr' fun W ↦ imp_congr_left ?_
  rw [submodule_map_mulVecLin_le_closure_iff, Set.forall_mem_insert, Set.forall_mem_singleton,
    coe_companionGL, coe_companionGL, isJointCompanionInvariant_iff_map_mulVecLin]

/-- Over any field `K`, two distinct monic polynomials `f, g : K[X]` of degree `d + 1` are
companion-irreducible in dimension `d + 1` if and only if they are coprime. -/
theorem isCompanionIrreducible_iff_isCoprime_of_ne {d : ℕ} {f g : K[X]} (hf : f.Monic)
    (hfdeg : f.degree = (d + 1 : ℕ)) (hg : g.Monic) (hgdeg : g.degree = (d + 1 : ℕ))
    (hne : f ≠ g) :
    IsCompanionIrreducible (d + 1) f g ↔ IsCoprime f g := by
  rw [isCompanionIrreducible_iff hf hfdeg hg hgdeg]
  exact ⟨fun h ↦ h.resolve_right fun hfg ↦ hne hfg.1, Or.inl⟩

end Field

section IsAlgClosed

variable {K : Type*} [Field K] [IsAlgClosed K]

/-- Over an algebraically closed field `K` and in any dimension `d + 2 ≥ 2`, two monic polynomials
`f, g : K[X]` of degree `d + 2` are companion-irreducible if and only if they are coprime. -/
theorem isCompanionIrreducible_iff_isCoprime_of_isAlgClosed {d : ℕ} {f g : K[X]} (hf : f.Monic)
    (hfdeg : f.degree = (d + 2 : ℕ)) (hg : g.Monic) (hgdeg : g.degree = (d + 2 : ℕ)) :
    IsCompanionIrreducible (d + 2) f g ↔ IsCoprime f g := by
  rw [isCompanionIrreducible_iff (d := d + 1) hf hfdeg hg hgdeg]
  refine ⟨fun h ↦ h.resolve_right fun ⟨_, hfirr⟩ ↦ ?_, Or.inl⟩
  have h1 : f.degree = (1 : ℕ) := by simpa using IsAlgClosed.degree_eq_one_of_irreducible K hfirr
  have hd : d + 2 = 1 := WithBot.coe_inj.mp (hfdeg.symm.trans h1)
  omega

end IsAlgClosed

section RationalWitnesses

/-- Concrete positive separation witness over `ℚ`: the quintic mirror pair
`((X - 1) ^ 4, cyclotomic 5 ℚ)` is companion-irreducible in dimension `4`. -/
theorem isCompanionIrreducible_quinticMirror_rat :
    IsCompanionIrreducible 4 ((X - 1 : ℚ[X]) ^ 4) (Polynomial.cyclotomic 5 ℚ) := by
  have hx1 : (X - 1 : ℚ[X]) = X - C 1 := by rw [map_one]
  have hf : ((X - 1 : ℚ[X]) ^ 4).Monic := hx1 ▸ (monic_X_sub_C (1 : ℚ)).pow 4
  have hfdeg : ((X - 1 : ℚ[X]) ^ 4).degree = (3 + 1 : ℕ) := by
    rw [hx1, degree_pow, degree_X_sub_C]; rfl
  have hg : (Polynomial.cyclotomic 5 ℚ).Monic := Polynomial.cyclotomic.monic 5 ℚ
  have hgdeg : (Polynomial.cyclotomic 5 ℚ).degree = (3 + 1 : ℕ) := by
    rw [Polynomial.degree_cyclotomic]; decide
  rw [isCompanionIrreducible_iff hf hfdeg hg hgdeg]
  refine Or.inl (IsCoprime.pow_left ?_)
  have hp5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine ⟨-C (1 / 5 : ℚ) * (X ^ 3 + 2 * X ^ 2 + 3 * X + 4), C (1 / 5 : ℚ), ?_⟩
  rw [Polynomial.cyclotomic_prime ℚ 5]
  have hsum : (∑ i ∈ Finset.range 5, (X : ℚ[X]) ^ i) = 1 + X + X ^ 2 + X ^ 3 + X ^ 4 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero]
    ring
  rw [hsum]
  have hpoly : -C (1 / 5 : ℚ) * (X ^ 3 + 2 * X ^ 2 + 3 * X + 4) * (X - 1) +
      C (1 / 5 : ℚ) * (1 + X + X ^ 2 + X ^ 3 + X ^ 4) = C (1 / 5 : ℚ) * (5 : ℚ[X]) := by ring
  have hfive : (5 : ℚ[X]) = C (5 : ℚ) := by
    simpa only [Nat.cast_ofNat] using (C_eq_natCast (R := ℚ) 5).symm
  rw [hpoly, hfive, ← map_mul]
  norm_num

/-- Subgroup-irreducibility witness over `ℚ` for the quintic mirror monodromy pair
`((X - 1) ^ 4, cyclotomic 5 ℚ)` inside `GL (Fin 4) ℚ`. -/
theorem closure_companionGL_quinticMirror_rat_eq_bot_or_eq_top
    (hf0 : IsUnit (((X - 1 : ℚ[X]) ^ 4).coeff 0))
    (hg0 : IsUnit ((Polynomial.cyclotomic 5 ℚ).coeff 0))
    (W : Submodule ℚ (Fin 4 → ℚ))
    (hW : ∀ h ∈ Subgroup.closure
        ({companionGL 3 ((X - 1 : ℚ[X]) ^ 4) hf0,
          companionGL 3 (Polynomial.cyclotomic 5 ℚ) hg0} : Set (GL (Fin 4) ℚ)),
      W.map (h : Matrix (Fin 4) (Fin 4) ℚ).mulVecLin ≤ W) :
    W = ⊥ ∨ W = ⊤ :=
  (isCompanionIrreducible_iff_forall_closure_companionGL hf0 hg0).mp
    isCompanionIrreducible_quinticMirror_rat W hW

/-- Concrete negative separation witness over `ℚ`: the shared-root quadratic pair
`(X ^ 2 - 1, (X - 1) ^ 2)` is not companion-irreducible in dimension `2`. -/
theorem not_isCompanionIrreducible_sharedRoot_rat :
    ¬ IsCompanionIrreducible 2 (X ^ 2 - 1 : ℚ[X]) ((X - 1 : ℚ[X]) ^ 2) := by
  have hx2 : (X ^ 2 - 1 : ℚ[X]) = X ^ 2 - C 1 := by rw [map_one]
  have hx1 : (X - 1 : ℚ[X]) = X - C 1 := by rw [map_one]
  have hf : (X ^ 2 - 1 : ℚ[X]).Monic := hx2 ▸ monic_X_pow_sub_C (1 : ℚ) (by decide)
  have hfdeg : (X ^ 2 - 1 : ℚ[X]).degree = (1 + 1 : ℕ) := by
    rw [hx2, degree_X_pow_sub_C (by decide)]
  have hg : ((X - 1 : ℚ[X]) ^ 2).Monic := hx1 ▸ (monic_X_sub_C (1 : ℚ)).pow 2
  have hgdeg : ((X - 1 : ℚ[X]) ^ 2).degree = (1 + 1 : ℕ) := by
    rw [hx1, degree_pow, degree_X_sub_C]; rfl
  have hne : (X ^ 2 - 1 : ℚ[X]) ≠ (X - 1 : ℚ[X]) ^ 2 := fun heq ↦ by
    have hev := congrArg (Polynomial.eval (-1 : ℚ)) heq
    norm_num [eval_sub, eval_pow, eval_X, eval_one] at hev
  rw [isCompanionIrreducible_iff_isCoprime_of_ne hf hfdeg hg hgdeg hne]
  rintro ⟨a, b, hab⟩
  have hev := congrArg (Polynomial.eval (1 : ℚ)) hab
  norm_num [eval_add, eval_mul, eval_sub, eval_pow, eval_X, eval_one] at hev

/-- Concrete negative separation witness for `Matrix.IsJointCompanionInvariant` over `ℚ`: the line
spanned by `Pi.single 0 1` in `Fin 2 → ℚ` is not jointly companion-invariant for
`(X ^ 2, X ^ 2)`. -/
theorem not_isJointCompanionInvariant_span_single_zero_rat :
    ¬ IsJointCompanionInvariant 2 (X ^ 2 : ℚ[X]) (X ^ 2 : ℚ[X])
        (Submodule.span ℚ {Pi.single 0 1}) := by
  intro hinv
  have he0 : (Pi.single 0 1 : Fin 2 → ℚ) ∈ Submodule.span ℚ {Pi.single 0 1} :=
    Submodule.subset_span (Set.mem_singleton _)
  have he1 : companion 2 (X ^ 2 : ℚ[X]) *ᵥ (Pi.single 0 1 : Fin 2 → ℚ) ∈
      Submodule.span ℚ {Pi.single 0 1} := hinv.1 _ he0
  have hcast : (0 : Fin 2) = (0 : Fin 1).castSucc := rfl
  rw [hcast, companion_mulVec_single_castSucc, Submodule.mem_span_singleton] at he1
  obtain ⟨c, hc⟩ := he1
  have h1 := congrFun hc 1
  simp only [Pi.smul_apply, Pi.single_apply] at h1
  norm_num at h1

end RationalWitnesses

end PaperLib.Matrix
