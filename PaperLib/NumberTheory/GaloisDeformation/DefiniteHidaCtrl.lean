module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Polynomial.Quotient

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.OrzechProperty
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Definite Unitary Hida Control and Ordinary Polarized Automorphy Lifting

This module develops Hida's ordinary projector on finite modules, diamond Iwasawa weight ideals,
the Hida and Geraghty exact weight-specialization control isomorphism for definite unitary
algebraic modular forms, and ordinary polarized automorphy lifting in three dimensions following
Hida (1988, 1998), Geraghty (2019, Proposition 2.22 and Theorem 4.3.2), and Thorne (2012,
Theorem 7.1):

1. **Hida's ordinary projector**: factorial iterates `hidaIter u m`, finite pigeonhole idempotent
   stabilization `IsHidaIdem u m`, Fitting decomposition into `ordSubmod u m` and `nilSubmod u m`,
   stabilization-index invariance, Hecke commutation, and exactness on short exact sequences.
2. **Diamond weight ideals**: arithmetic weight scalars `weightVal l w`, univariate and
   multivariable weight ideals `weightIdeal l w` and `mvWeightIdeal l lam`, Taylor shift
   equivalences, regularity, and rank-preserving specialization `specQuotEquiv`.
3. **Definite unitary Hida control**: neat diamond actions `IsNeatAction`, free group-ring
   isomorphisms `neatGroupRingEquiv`, specialized operators `specEndo`, and Geraghty's exact
   control isomorphism `hidaCtrlEquiv` with weight-independent rank.
4. **Patched freeness and polarized automorphy lifting**: augmentation coinvariants `augIdealPoly`,
   Orzech and reducedness algebra isomorphisms `patchedIsoOfEqRank` and `patchedIsoOfReduced`, and
   classicality `polarOrdAutomorphyLift` of polarized ordinary representations `IsPolarOrdRep`.
5. **Ground realizations and sharpness**: explicit matrices modulo `9` and `25`, weight `(5, 1)`
   control, and four sharpness counterexamples for torsion stabilizers, positive-slope operators,
   non-iterated units, and non-reduced dual-number quotients.

## Source correspondence

* Subsection `\label{oz05-dhc:sec-ord}`: `hidaExp`, `hidaIter`, `IsHidaIdem`, `ordSubmod`,
  `nilSubmod`, `ordAutEquiv`, `ordMap`, `exact_ordMap_of_shortExact`.
* Subsection `\label{oz05-dhc:sec-iwasawa}`: `weightVal`, `weightPoly`, `weightIdeal`,
  `weightEval`, `mvWeightGen`, `mvWeightIdeal`, `mvWeightEval`, `specMap`, `specQuotEquiv`.
* Subsection `\label{oz05-dhc:sec-control}`: `IsNeatAction`, `diamondOp`, `diamondAlgHom`,
  `neatOrbitEquiv`, `neatGroupRingEquiv`, `specEndo`, `ordWeightSubmod`, `hidaCtrlEquiv`.
* Subsection `\label{oz05-dhc:sec-lifting}`: `augIdealPoly`, `augEvalPoly`, `patchedCoinvMap`,
  `patchedIsoOfEqRank`, `patchedIsoOfReduced`, `IsPolarOrdRep`, `polarOrdAutomorphyLift`.
* Subsection `\label{oz05-dhc:sec-ground}`: `uMatModNine`, `uMatModTwentyFive`, `groundFamIdem`,
  `groundPolarRep`, `superSingMat`, `unitFiveMat`, `dualQuotHom`.
-/

@[expose] public section

open Polynomial

namespace NumberTheory.GaloisDeformation.DefiniteHidaCtrl

/-! ### 1. Hida's Ordinary Projector on Finite Modules -/

section OrdinaryProjector

/-- Factorial exponent `m!` governing Hida's ordinary iterate `u ^ (m!)`. -/
def hidaExp (m : ℕ) : ℕ := Nat.factorial m

/-- Simp evaluation of `hidaExp` at zero. -/
@[scoped simp]
theorem hidaExp_zero : hidaExp 0 = 1 := rfl

/-- Hida's `m`-th factorial iterate `(u ^ (m!))` of a module endomorphism `u : M →ₗ[R] M`. -/
def hidaIter {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (u : M →ₗ[R] M) (m : ℕ) : M →ₗ[R] M := u ^ hidaExp m

/-- Simp evaluation of `hidaIter` at `m = 0`, yielding `u ^ 1 = u`. -/
@[scoped simp]
theorem hidaIter_zero {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (u : M →ₗ[R] M) : hidaIter u 0 = u := pow_one u

/-- Pointwise evaluation of `hidaIter u m` as `(u ^ m!) x`. -/
@[scoped simp]
theorem hidaIter_apply {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (u : M →ₗ[R] M) (m : ℕ) (x : M) : hidaIter u m x = (u ^ hidaExp m) x := rfl

/-- Predicate asserting that `hidaIter u m` is idempotent with positive index `1 ≤ m`. -/
def IsHidaIdem {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (u : M →ₗ[R] M) (m : ℕ) : Prop := 1 ≤ m ∧ IsIdempotentElem (hidaIter u m)

/-- The ordinary submodule `e_ord(M) = range(u ^ m!)` associated to `(u, m)`. -/
def ordSubmod {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (u : M →ₗ[R] M) (m : ℕ) : Submodule R M := LinearMap.range (hidaIter u m)

/-- The nilpotent complement submodule `ker(u ^ m!)` associated to `(u, m)`. -/
def nilSubmod {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (u : M →ₗ[R] M) (m : ℕ) : Submodule R M := LinearMap.ker (hidaIter u m)

/-- Membership in `nilSubmod u m` holds if and only if `hidaIter u m x = 0`. -/
@[scoped simp]
theorem mem_nilSubmod_iff {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (u : M →ₗ[R] M) (m : ℕ) (x : M) : x ∈ nilSubmod u m ↔ hidaIter u m x = 0 := Iff.rfl

private theorem pow_add_eq_pow_of_step {α : Type*} [Monoid α] (a : α) {i d : ℕ}
    (hd : a ^ (i + d) = a ^ i) : ∀ q r : ℕ, a ^ (i + r + d * q) = a ^ (i + r) := by
  intro q r
  induction q with
  | zero => simp
  | succ q ih =>
    have hstep : i + r + d * (q + 1) = (i + d) + (r + d * q) := by ring
    have hback : i + (r + d * q) = i + r + d * q := by omega
    rw [hstep, pow_add, hd, ← pow_add, hback, ih]

private theorem idempotent_pow_of_pow_eq {α : Type*} [Monoid α] (a : α) {i j : ℕ}
    (hij : i < j) (hfeq : a ^ i = a ^ j) : ∃ n : ℕ, 1 ≤ n ∧ IsIdempotentElem (a ^ n) := by
  let d : ℕ := j - i
  have hd_pos : 1 ≤ d := Nat.sub_pos_of_lt hij
  have hid : i + d = j := Nat.add_sub_of_le (Nat.le_of_lt hij)
  have hpow : a ^ (i + d) = a ^ i := hid ▸ hfeq.symm
  let n : ℕ := d * (i + 1)
  refine ⟨n, Nat.mul_pos hd_pos (Nat.succ_le_succ (Nat.zero_le i)), ?_⟩
  change a ^ n * a ^ n = a ^ n
  rw [← pow_add]
  have hle : i ≤ d * (i + 1) := by
    have hd1 := Nat.mul_le_mul_right (i + 1) hd_pos
    omega
  have hn_eq : n = i + (d * (i + 1) - i) := (Nat.add_sub_of_le hle).symm
  have h2n : n + n = i + (d * (i + 1) - i) + d * (i + 1) := by
    change d * (i + 1) + d * (i + 1) = i + (d * (i + 1) - i) + d * (i + 1)
    omega
  rw [h2n, pow_add_eq_pow_of_step a hpow (i + 1) (d * (i + 1) - i), ← hn_eq]

private theorem isIdempotentElem_pow_pos {α : Type*} [Monoid α] {e : α}
    (he : IsIdempotentElem e) {k : ℕ} (hk : 1 ≤ k) : e ^ k = e := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, ih (Nat.succ_pos j), he.eq]

/-- **Hida's Finite Stabilization Theorem** (Hida 1988, Section 1): on any finite `R`-module `M`,
every `R`-linear endomorphism `u : M →ₗ[R] M` admits `m ≥ 1` with `IsHidaIdem u m`. -/
theorem exists_isHidaIdem_of_fintype {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    [Finite M] (u : M →ₗ[R] M) : ∃ m : ℕ, IsHidaIdem u m := by
  classical
  cases nonempty_fintype M
  have hlt : Fintype.card (M → M) < Fintype.card (Fin (Fintype.card (M → M) + 1)) := by simp
  obtain ⟨x, y, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin (Fintype.card (M → M) + 1) => ((u ^ k.val : M →ₗ[R] M) : M → M)) hlt
  have hlin_eq : u ^ x.val = u ^ y.val := LinearMap.ext fun z => congr_fun hfeq z
  obtain ⟨n, hn_pos, hpow_idem⟩ : ∃ n : ℕ, 1 ≤ n ∧ IsIdempotentElem (u ^ n) := by
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hxy | hyx
    · exact idempotent_pow_of_pow_eq u hxy hlin_eq
    · exact idempotent_pow_of_pow_eq u hyx hlin_eq.symm
  refine ⟨n, hn_pos, ?_⟩
  obtain ⟨q, hq⟩ := Nat.dvd_factorial hn_pos (le_refl n)
  have hfac_pos : 1 ≤ n.factorial := Nat.factorial_pos n
  have hq_pos : 1 ≤ q := by
    rcases Nat.eq_zero_or_pos q with rfl | hqp
    · rw [Nat.mul_zero] at hq
      omega
    · exact hqp
  have hiter_eq : hidaIter u n = u ^ n := by
    change u ^ n.factorial = u ^ n
    rw [hq, pow_mul]
    exact isIdempotentElem_pow_pos hpow_idem hq_pos
  change hidaIter u n * hidaIter u n = hidaIter u n
  rw [hiter_eq]
  exact hpow_idem.eq

/-- Any two Hida stabilization indices produce the exact same idempotent projector. -/
theorem hidaIter_eq_of_isHidaIdem {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {u : M →ₗ[R] M} {m₁ m₂ : ℕ} (h₁ : IsHidaIdem u m₁) (h₂ : IsHidaIdem u m₂) :
    hidaIter u m₁ = hidaIter u m₂ := by
  have hlhs : (hidaIter u m₁) ^ hidaExp m₂ = hidaIter u m₁ :=
    isIdempotentElem_pow_pos h₁.2 (Nat.factorial_pos m₂)
  have hrhs : (hidaIter u m₂) ^ hidaExp m₁ = hidaIter u m₂ :=
    isIdempotentElem_pow_pos h₂.2 (Nat.factorial_pos m₁)
  calc
    hidaIter u m₁ = (u ^ hidaExp m₁) ^ hidaExp m₂ := hlhs.symm
    _ = u ^ (hidaExp m₁ * hidaExp m₂) := (pow_mul u (hidaExp m₁) (hidaExp m₂)).symm
    _ = u ^ (hidaExp m₂ * hidaExp m₁) := by rw [Nat.mul_comm]
    _ = (u ^ hidaExp m₂) ^ hidaExp m₁ := pow_mul u (hidaExp m₂) (hidaExp m₁)
    _ = hidaIter u m₂ := hrhs

/-- Every element of `ordSubmod u m` is fixed by `hidaIter u m` under `IsHidaIdem u m`. -/
theorem hidaIter_eq_self_of_mem_ordSubmod {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] {u : M →ₗ[R] M} {m : ℕ} (hm : IsHidaIdem u m) {x : M}
    (hx : x ∈ ordSubmod u m) : hidaIter u m x = x := by
  rcases hx with ⟨y, rfl⟩
  change (hidaIter u m * hidaIter u m) y = hidaIter u m y
  rw [hm.2.eq]

/-- **Fitting Decomposition under Hida's Projector**: `ordSubmod u m` and `nilSubmod u m` are
complementary submodules whenever `IsHidaIdem u m` holds. -/
theorem isCompl_ordSubmod_nilSubmod {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {u : M →ₗ[R] M} {m : ℕ} (hm : IsHidaIdem u m) :
    IsCompl (ordSubmod u m) (nilSubmod u m) := by
  refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
  · ext x
    simp only [Submodule.mem_inf, Submodule.mem_bot]
    refine ⟨fun ⟨hord, hnil⟩ => (hidaIter_eq_self_of_mem_ordSubmod hm hord).symm.trans hnil,
      fun h0 => ?_⟩
    rw [h0]
    exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
  · ext x
    simp only [Submodule.mem_top, iff_true, Submodule.mem_sup]
    refine ⟨hidaIter u m x, ⟨x, rfl⟩, x - hidaIter u m x, ?_, add_sub_cancel _ _⟩
    rw [mem_nilSubmod_iff, map_sub, hidaIter_eq_self_of_mem_ordSubmod hm ⟨x, rfl⟩, sub_self]

/-- Linear automorphism induced by `u` on `ordSubmod u m` whenever `IsHidaIdem u m` holds. -/
def ordAutEquiv {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {u : M →ₗ[R] M} {m : ℕ} (hm : IsHidaIdem u m) : ordSubmod u m ≃ₗ[R] ordSubmod u m := by
  have hk_pos : 1 ≤ hidaExp m := Nat.factorial_pos m
  let invPow : M →ₗ[R] M := u ^ (hidaExp m - 1)
  have hu_mem : ∀ x ∈ ordSubmod u m, u x ∈ ordSubmod u m := by
    rintro x ⟨y, rfl⟩
    exact ⟨u y, LinearMap.congr_fun ((Commute.refl u).pow_left (hidaExp m)).eq y⟩
  have hinv_mem : ∀ x ∈ ordSubmod u m, invPow x ∈ ordSubmod u m := by
    rintro x ⟨y, rfl⟩
    exact ⟨invPow y,
      LinearMap.congr_fun ((Commute.refl u).pow_pow (hidaExp m) (hidaExp m - 1)).eq y⟩
  have hmul_u : u * invPow = hidaIter u m := by
    change u ^ 1 * u ^ (hidaExp m - 1) = u ^ hidaExp m
    rw [← pow_add, Nat.add_sub_of_le hk_pos]
  have hmul_inv : invPow * u = hidaIter u m := by
    change u ^ (hidaExp m - 1) * u ^ 1 = u ^ hidaExp m
    rw [← pow_add, Nat.sub_add_cancel hk_pos]
  refine { u.restrict hu_mem with
    invFun := invPow.restrict hinv_mem
    left_inv := fun ⟨x, hx⟩ => Subtype.ext <| by
      change (invPow * u) x = x
      rw [hmul_inv]
      exact hidaIter_eq_self_of_mem_ordSubmod hm hx
    right_inv := fun ⟨x, hx⟩ => Subtype.ext <| by
      change (u * invPow) x = x
      rw [hmul_u]
      exact hidaIter_eq_self_of_mem_ordSubmod hm hx }

/-- Pointwise evaluation of `ordAutEquiv hm` agrees with applying `u`. -/
@[scoped simp]
theorem coe_ordAutEquiv_apply {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {u : M →ₗ[R] M} {m : ℕ} (hm : IsHidaIdem u m) (x : ordSubmod u m) :
    ((ordAutEquiv hm x : ordSubmod u m) : M) = u x := rfl

/-- Any `t` commuting with `u` commutes with `hidaIter u m` and preserves `ordSubmod u m`. -/
theorem commute_hidaIter_of_commute {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {t u : M →ₗ[R] M} (htu : Commute t u) (m : ℕ) :
    Commute t (hidaIter u m) ∧ ∀ x ∈ ordSubmod u m, t x ∈ ordSubmod u m := by
  have hc : Commute t (hidaIter u m) := htu.pow_right (hidaExp m)
  refine ⟨hc, ?_⟩
  rintro x ⟨y, rfl⟩
  exact ⟨t y, (LinearMap.congr_fun hc.eq y).symm⟩

/-- Intertwining a `U`-action along `f : A →ₗ[R] B` intertwines `hidaIter`. -/
theorem comp_hidaIter_eq_of_intertwine {R A B : Type*} [Semiring R] [AddCommMonoid A]
    [AddCommMonoid B] [Module R A] [Module R B] {uA : A →ₗ[R] A} {uB : B →ₗ[R] B}
    (f : A →ₗ[R] B) (hf : f.comp uA = uB.comp f) (m : ℕ) :
    f.comp (hidaIter uA m) = (hidaIter uB m).comp f := by
  change f.comp (uA ^ hidaExp m) = (uB ^ hidaExp m).comp f
  induction hidaExp m with
  | zero => exact LinearMap.ext fun x => by simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    calc
      f.comp (uA ^ k * uA) = (f.comp (uA ^ k)).comp uA := rfl
      _ = ((uB ^ k).comp f).comp uA := by rw [ih]
      _ = (uB ^ k).comp (f.comp uA) := rfl
      _ = (uB ^ k).comp (uB.comp f) := by rw [hf]
      _ = (uB ^ k * uB).comp f := rfl

/-- Restricted `R`-linear map between ordinary submodules induced by an intertwining map `f`. -/
def ordMap {R A B : Type*} [Semiring R] [AddCommMonoid A] [AddCommMonoid B]
    [Module R A] [Module R B] {uA : A →ₗ[R] A} {uB : B →ₗ[R] B}
    (f : A →ₗ[R] B) (hf : f.comp uA = uB.comp f) (m : ℕ) :
    ordSubmod uA m →ₗ[R] ordSubmod uB m where
  toFun x := ⟨f x.1, by
    rcases x.2 with ⟨y, hy⟩
    have hint := (LinearMap.congr_fun (comp_hidaIter_eq_of_intertwine f hf m) y).symm
    exact ⟨f y, by simpa [hy] using hint⟩⟩
  map_add' x y := Subtype.ext (map_add f x.1 y.1)
  map_smul' r x := Subtype.ext (map_smul f r x.1)

/-- **Exactness of Hida's Ordinary Projector** (Hida 1988, Section 1 and Geraghty 2019, Section 2):
compatible short exact sequences induce short exact sequences on `ordSubmod`. -/
theorem exact_ordMap_of_shortExact {R A B C : Type*} [Ring R] [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [Module R A] [Module R B] [Module R C]
    {uA : A →ₗ[R] A} {uB : B →ₗ[R] B} {uC : C →ₗ[R] C} {f : A →ₗ[R] B} {g : B →ₗ[R] C} {m : ℕ}
    (hf_inj : Function.Injective f) (hg_surj : Function.Surjective g)
    (hexact : LinearMap.range f = LinearMap.ker g)
    (hfu : f.comp uA = uB.comp f) (hgu : g.comp uB = uC.comp g) (hmB : IsHidaIdem uB m) :
    Function.Injective (ordMap f hfu m) ∧ Function.Surjective (ordMap g hgu m) ∧
      LinearMap.range (ordMap f hfu m) = LinearMap.ker (ordMap g hgu m) := by
  refine ⟨fun ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ hfeq => Subtype.ext (hf_inj (congr_arg Subtype.val hfeq)),
    ?_, ?_⟩
  · rintro ⟨z, ⟨c, rfl⟩⟩
    obtain ⟨b, rfl⟩ := hg_surj c
    exact ⟨⟨hidaIter uB m b, ⟨b, rfl⟩⟩,
      Subtype.ext (LinearMap.congr_fun (comp_hidaIter_eq_of_intertwine g hgu m) b)⟩
  · ext ⟨b, hb⟩
    simp only [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨⟨a, ha⟩, hab⟩
      apply Subtype.ext
      have hfab : f a = b := congr_arg Subtype.val hab
      change g b = 0
      rw [← hfab]
      exact (hexact ▸ ⟨a, rfl⟩ : f a ∈ LinearMap.ker g)
    · intro hgb
      have hker : b ∈ LinearMap.ker g := congr_arg Subtype.val hgb
      rw [← hexact] at hker
      obtain ⟨a, rfl⟩ := hker
      refine ⟨⟨hidaIter uA m a, ⟨a, rfl⟩⟩, Subtype.ext ?_⟩
      have hint := LinearMap.congr_fun (comp_hidaIter_eq_of_intertwine f hfu m) a
      exact hint.trans (hidaIter_eq_self_of_mem_ordSubmod hmB hb)

end OrdinaryProjector

/-! ### 2. Diamond Torus Algebra and Arithmetic Weight Ideals -/

noncomputable section WeightIdeals

/-- Arithmetic diamond weight evaluation scalar `(1 + l)^w - 1` in a commutative ring `R`. -/
def weightVal (l w : ℕ) (R : Type*) [CommRing R] : R := (1 + (l : R)) ^ w - 1

/-- At weight `w = 0`, the arithmetic weight scalar `weightVal l 0 R` equals zero. -/
@[scoped simp]
theorem weightVal_zero (l : ℕ) (R : Type*) [CommRing R] : weightVal l 0 R = 0 := by
  change (1 + (l : R)) ^ 0 - 1 = 0
  simp

/-- At weight `w = 1`, `weightVal l 1 R` recovers the uniformizer cast `(l : R)`. -/
theorem weightVal_one (l : ℕ) (R : Type*) [CommRing R] : weightVal l 1 R = (l : R) := by
  change (1 + (l : R)) ^ 1 - 1 = (l : R)
  ring

/-- Monic linear diamond weight polynomial `X - C ((1 + l)^w - 1)` in `R[X]`. -/
def weightPoly (l w : ℕ) (R : Type*) [CommRing R] : R[X] := X - C (weightVal l w R)

/-- Every arithmetic weight generator `weightPoly l w R` is monic and regular in `R[X]`. -/
theorem monic_and_regular_weightPoly (l w : ℕ) (R : Type*) [CommRing R] :
    (weightPoly l w R).Monic ∧ ∀ p : R[X], weightPoly l w R * p = 0 → p = 0 := by
  have hm : (weightPoly l w R).Monic := monic_X_sub_C (weightVal l w R)
  refine ⟨hm, fun p hp => hm.isRegular.left ?_⟩
  change weightPoly l w R * p = weightPoly l w R * 0
  rw [hp, mul_zero]

/-- Principal arithmetic weight ideal `P_w = (X - ((1 + l)^w - 1))` inside `R[X]`. -/
def weightIdeal (l w : ℕ) (R : Type*) [CommRing R] : Ideal R[X] :=
  Ideal.span {weightPoly l w R}

/-- Arithmetic weight specialization `R`-algebra homomorphism `ev_w : R[X] →ₐ[R] R`. -/
def weightEval (l w : ℕ) (R : Type*) [CommRing R] : R[X] →ₐ[R] R := aeval (weightVal l w R)

/-- Simp evaluation of `weightEval` on the indeterminate `X`. -/
@[scoped simp]
theorem weightEval_X (l w : ℕ) (R : Type*) [CommRing R] :
    weightEval l w R X = weightVal l w R := aeval_X (weightVal l w R)

/-- Surjectivity and exact kernel identification `ker(weightEval) = weightIdeal` in `R[X]`. -/
theorem ker_weightEval_eq_weightIdeal (l w : ℕ) (R : Type*) [CommRing R] :
    RingHom.ker (weightEval l w R).toRingHom = weightIdeal l w R ∧
      Function.Surjective (weightEval l w R) := by
  refine ⟨?_, fun r => ⟨C r, by simp [weightEval]⟩⟩
  ext p
  change aeval (weightVal l w R) p = 0 ↔ p ∈ Ideal.span {X - C (weightVal l w R)}
  rw [coe_aeval_eq_eval, Ideal.mem_span_singleton, dvd_iff_isRoot, IsRoot.def]

/-- Quotient `R`-algebra isomorphism `(R[X] ⧸ weightIdeal l w R) ≃ₐ[R] R`. -/
def weightQuotEquiv (l w : ℕ) (R : Type*) [CommRing R] :
    (R[X] ⧸ weightIdeal l w R) ≃ₐ[R] R := quotientSpanXSubCAlgEquiv (weightVal l w R)

/-- Simp evaluation of `weightQuotEquiv` on quotient classes. -/
@[scoped simp]
theorem weightQuotEquiv_mk (l w : ℕ) (R : Type*) [CommRing R] (p : R[X]) :
    weightQuotEquiv l w R (Ideal.Quotient.mk (weightIdeal l w R) p) = weightEval l w R p := by
  change quotientSpanXSubCAlgEquiv (weightVal l w R)
    (Ideal.Quotient.mk (Ideal.span {X - C (weightVal l w R)}) p) = aeval (weightVal l w R) p
  rw [quotientSpanXSubCAlgEquiv_mk, coe_aeval_eq_eval]

/-- Taylor shift `R`-algebra automorphism identifying `weightPoly l w R` with `X`. -/
def weightTaylorEquiv (l w : ℕ) (R : Type*) [CommRing R] : R[X] ≃ₐ[R] R[X] :=
  taylorEquiv (weightVal l w R)

/-- Applying `weightTaylorEquiv` sends `weightPoly l w R` to the augmentation generator `X`. -/
theorem weightTaylorEquiv_weightPoly (l w : ℕ) (R : Type*) [CommRing R] :
    weightTaylorEquiv l w R (weightPoly l w R) = X := by
  change taylor (weightVal l w R) (X - C (weightVal l w R)) = X
  rw [map_sub, taylor_X, taylor_C]
  ring

/-- `i`-th multivariable diamond weight generator `X_i - ((1 + l)^(lam i) - 1)`. -/
def mvWeightGen {n : ℕ} (l : ℕ) (lam : Fin n → ℕ) (R : Type*) [CommRing R]
    (i : Fin n) : MvPolynomial (Fin n) R :=
  MvPolynomial.X i - MvPolynomial.C (weightVal l (lam i) R)

/-- Multivariable arithmetic diamond weight ideal `P_lam` generated by `mvWeightGen l lam R i`. -/
def mvWeightIdeal {n : ℕ} (l : ℕ) (lam : Fin n → ℕ) (R : Type*) [CommRing R] :
    Ideal (MvPolynomial (Fin n) R) := Ideal.span (Set.range (mvWeightGen l lam R))

/-- Multivariable weight specialization `R`-algebra homomorphism on `Fin n` variables. -/
def mvWeightEval {n : ℕ} (l : ℕ) (lam : Fin n → ℕ) (R : Type*) [CommRing R] :
    MvPolynomial (Fin n) R →ₐ[R] R := MvPolynomial.aeval (fun i => weightVal l (lam i) R)

/-- Simp evaluation of `mvWeightEval` on the `i`-th coordinate variable `MvPolynomial.X i`. -/
@[scoped simp]
theorem mvWeightEval_X {n : ℕ} (l : ℕ) (lam : Fin n → ℕ) (R : Type*) [CommRing R] (i : Fin n) :
    mvWeightEval l lam R (MvPolynomial.X i) = weightVal l (lam i) R :=
  MvPolynomial.aeval_X (fun j => weightVal l (lam j) R) i

/-- Every multivariable weight generator maps into zero under `mvWeightEval`. -/
@[scoped simp]
theorem mvWeightEval_mvWeightGen {n : ℕ} (l : ℕ) (lam : Fin n → ℕ) (R : Type*) [CommRing R]
    (i : Fin n) : mvWeightEval l lam R (mvWeightGen l lam R i) = 0 := by
  change mvWeightEval l lam R (MvPolynomial.X i - MvPolynomial.C (weightVal l (lam i) R)) = 0
  simp

private theorem sub_C_mvWeightEval_mem {n : ℕ} (l : ℕ) (lam : Fin n → ℕ) (R : Type*)
    [CommRing R] (P : MvPolynomial (Fin n) R) :
    P - MvPolynomial.C (mvWeightEval l lam R P) ∈ mvWeightIdeal l lam R := by
  induction P using MvPolynomial.induction_on with
  | C r =>
    have hev : mvWeightEval l lam R (MvPolynomial.C r) = r := by simp [mvWeightEval]
    rw [hev, sub_self]
    exact Ideal.zero_mem _
  | add p q hp hq =>
    rw [map_add, MvPolynomial.C_add]
    have hrew : p + q - (MvPolynomial.C (mvWeightEval l lam R p) +
        MvPolynomial.C (mvWeightEval l lam R q)) =
        (p - MvPolynomial.C (mvWeightEval l lam R p)) +
          (q - MvPolynomial.C (mvWeightEval l lam R q)) := by ring
    rw [hrew]
    exact Ideal.add_mem _ hp hq
  | mul_X p i hp =>
    rw [map_mul, mvWeightEval_X, MvPolynomial.C_mul]
    have hgen : mvWeightGen l lam R i ∈ mvWeightIdeal l lam R := Ideal.subset_span ⟨i, rfl⟩
    have hsplit : p * MvPolynomial.X i -
        MvPolynomial.C (mvWeightEval l lam R p) * MvPolynomial.C (weightVal l (lam i) R) =
        p * mvWeightGen l lam R i + (p - MvPolynomial.C (mvWeightEval l lam R p)) *
          MvPolynomial.C (weightVal l (lam i) R) := by
      change p * MvPolynomial.X i -
          MvPolynomial.C (mvWeightEval l lam R p) * MvPolynomial.C (weightVal l (lam i) R) =
          p * (MvPolynomial.X i - MvPolynomial.C (weightVal l (lam i) R)) +
            (p - MvPolynomial.C (mvWeightEval l lam R p)) *
              MvPolynomial.C (weightVal l (lam i) R)
      ring
    rw [hsplit]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ p hgen) (Ideal.mul_mem_right _ _ hp)

/-- **Multivariable Weight Ideal Exactness**: for every rank-`n` weight tuple `lam : Fin n → ℕ`,
`mvWeightEval l lam R` is surjective with exact kernel `mvWeightIdeal l lam R`. -/
theorem ker_mvWeightEval_eq_mvWeightIdeal {n : ℕ} (l : ℕ) (lam : Fin n → ℕ) (R : Type*)
    [CommRing R] :
    RingHom.ker (mvWeightEval l lam R).toRingHom = mvWeightIdeal l lam R ∧
      Function.Surjective (mvWeightEval l lam R) := by
  refine ⟨le_antisymm (fun P hP => ?_) ?_, fun r => ⟨MvPolynomial.C r, by simp [mvWeightEval]⟩⟩
  · have hmem := sub_C_mvWeightEval_mem l lam R P
    change mvWeightEval l lam R P = 0 at hP
    simpa [hP] using hmem
  · rw [mvWeightIdeal, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact mvWeightEval_mvWeightGen l lam R i

/-- Coordinatewise `R`-linear weight specialization map `(ι → R[X]) →ₗ[R] (ι → R)`. -/
def specMap (l w : ℕ) (R ι : Type*) [CommRing R] : (ι → R[X]) →ₗ[R] (ι → R) where
  toFun F i := weightEval l w R (F i)
  map_add' F G := funext fun i => map_add (weightEval l w R) (F i) (G i)
  map_smul' r F := funext fun i => (weightEval l w R).toLinearMap.map_smul r (F i)

/-- Weight-`w` principal submodule `P_w • M` inside `ι → R[X]`, viewed over `R`. -/
def weightSubmod (l w : ℕ) (R ι : Type*) [CommRing R] : Submodule R (ι → R[X]) :=
  ((weightIdeal l w R) • (⊤ : Submodule R[X] (ι → R[X]))).restrictScalars R

/-- On any finite free `R[X]`-family `ι → R[X]`, `ker (specMap l w R ι) = weightSubmod l w R ι`. -/
theorem ker_specMap_eq_weightSubmod (l w : ℕ) (R ι : Type*) [CommRing R] [Finite ι] :
    LinearMap.ker (specMap l w R ι) = weightSubmod l w R ι := by
  classical
  cases nonempty_fintype ι
  have hker_eq := (ker_weightEval_eq_weightIdeal l w R).1
  apply le_antisymm
  · intro F hF
    change (F : ι → R[X]) ∈ (weightIdeal l w R) • (⊤ : Submodule R[X] (ι → R[X]))
    have hcoord : ∀ i : ι, F i ∈ weightIdeal l w R := fun i => hker_eq ▸ congr_fun hF i
    have hsum : F = ∑ i : ι, F i • Pi.single i (1 : R[X]) := by
      ext j
      simp [Pi.single_apply]
    rw [hsum]
    exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem_smul (hcoord i) Submodule.mem_top
  · intro F hF
    change (F : ι → R[X]) ∈ (weightIdeal l w R) • (⊤ : Submodule R[X] (ι → R[X])) at hF
    refine Submodule.smul_induction_on hF (fun p hp G hG => funext fun i => ?_)
      (fun x y hx hy => Submodule.add_mem _ hx hy)
    change weightEval l w R (p * G i) = 0
    have hp0 : weightEval l w R p = 0 := by
      change p ∈ RingHom.ker (weightEval l w R).toRingHom
      rw [hker_eq]
      exact hp
    rw [map_mul, hp0, zero_mul]

/-- **Free Family Weight Specialization Equivalence**: quotienting `ι → R[X]` by
`weightSubmod l w R ι` yields an `R`-linear equivalence onto `ι → R`. -/
def specQuotEquiv (l w : ℕ) (R ι : Type*) [CommRing R] [Finite ι] :
    ((ι → R[X]) ⧸ weightSubmod l w R ι) ≃ₗ[R] (ι → R) :=
  (Submodule.quotEquivOfEq (weightSubmod l w R ι) (LinearMap.ker (specMap l w R ι))
    (ker_specMap_eq_weightSubmod l w R ι).symm).trans
    ((specMap l w R ι).quotKerEquivOfSurjective fun v =>
      ⟨fun i => C (v i), funext fun i => by simp [specMap, weightEval]⟩)

/-- Evaluation of `specQuotEquiv` on quotient classes agrees with `specMap`. -/
@[scoped simp]
theorem specQuotEquiv_mk (l w : ℕ) (R ι : Type*) [CommRing R] [Finite ι]
    (F : ι → R[X]) : specQuotEquiv l w R ι (Submodule.Quotient.mk F) = specMap l w R ι F := rfl

/-- **Rank Invariance Under Weight Specialization**: for any nontrivial commutative ring `R` and
finite index type `ι`, the `R`-module rank of `(ι → R[X]) ⧸ weightSubmod l w R ι` equals both
`Fintype.card ι` and the `R[X]`-module rank of `ι → R[X]`, independent of `(l, w)`. -/
theorem rank_specQuot_eq_card (l w : ℕ) (R ι : Type*) [CommRing R] [Nontrivial R] [Fintype ι] :
    Module.rank R ((ι → R[X]) ⧸ weightSubmod l w R ι) = Fintype.card ι ∧
      Module.rank R ((ι → R[X]) ⧸ weightSubmod l w R ι) = Module.rank R[X] (ι → R[X]) := by
  have hr₁ : Module.rank R ((ι → R[X]) ⧸ weightSubmod l w R ι) = Fintype.card ι := by
    rw [(specQuotEquiv l w R ι).rank_eq, rank_fun']
  have hr₂ : Module.rank R[X] (ι → R[X]) = Fintype.card ι := rank_fun'
  exact ⟨hr₁, hr₁.trans hr₂.symm⟩

end WeightIdeals

/-! ### 3. Definite Unitary Double-Coset Freeness and Hida–Geraghty Exact Control -/

noncomputable section HidaControl

universe u

/-- Neatness predicate asserting that `Δ` acts freely on `X` (trivial point stabilizers). -/
def IsNeatAction (Δ X : Type*) [Group Δ] [MulAction Δ X] : Prop :=
  ∀ (g : Δ) (x : X), g • x = x → g = 1

/-- Left diamond translation operator `(g • f)(x) = f(g⁻¹ • x)` on `X → R`. -/
def diamondOp (R : Type*) [Semiring R] {Δ X : Type*} [Group Δ] [MulAction Δ X]
    (g : Δ) : (X → R) →ₗ[R] (X → R) where
  toFun f x := f (g⁻¹ • x)
  map_add' f₁ f₂ := funext fun x => Pi.add_apply f₁ f₂ (g⁻¹ • x)
  map_smul' r f := funext fun x => Pi.smul_apply r f (g⁻¹ • x)

/-- Pointwise evaluation of `diamondOp R g` on `f : X → R`. -/
@[scoped simp]
theorem diamondOp_apply (R : Type*) [Semiring R] {Δ X : Type*} [Group Δ] [MulAction Δ X]
    (g : Δ) (f : X → R) (x : X) : diamondOp R g f x = f (g⁻¹ • x) := rfl

/-- Group-ring `R`-algebra representation `MonoidAlgebra R Δ →ₐ[R] ((X → R) →ₗ[R] (X → R))`. -/
def diamondAlgHom (R Δ X : Type*) [CommSemiring R] [Group Δ] [MulAction Δ X] :
    MonoidAlgebra R Δ →ₐ[R] ((X → R) →ₗ[R] (X → R)) :=
  MonoidAlgebra.lift R ((X → R) →ₗ[R] (X → R)) Δ
    { toFun := diamondOp R
      map_one' := by
        ext f x
        simp [diamondOp]
      map_mul' := fun g h => by
        ext f x
        change f ((g * h)⁻¹ • x) = f (h⁻¹ • (g⁻¹ • x))
        rw [mul_inv_rev, mul_smul] }

/-- Simp evaluation of `diamondAlgHom` on a group basis element `MonoidAlgebra.single g 1`. -/
@[scoped simp]
theorem diamondAlgHom_single (R Δ X : Type*) [CommSemiring R] [Group Δ] [MulAction Δ X] (g : Δ) :
    diamondAlgHom R Δ X (MonoidAlgebra.single g 1) = diamondOp R g := by
  change MonoidAlgebra.lift R ((X → R) →ₗ[R] (X → R)) Δ _ (MonoidAlgebra.single g 1) =
    diamondOp R g
  simp

/-- Left multiplication of any group `Δ` on itself satisfies `IsNeatAction Δ Δ`. -/
theorem isNeatAction_self (Δ : Type*) [Group Δ] : IsNeatAction Δ Δ :=
  fun g x hgx => mul_right_cancel (by simpa [one_mul] using hgx : g * x = 1 * x)

/-- Under `IsNeatAction Δ X`, the orbit parameterization `Δ × Quotient(orbitRel Δ X) → X` is
bijective. -/
theorem bijective_orbitParam_of_isNeatAction {Δ X : Type*} [Group Δ] [MulAction Δ X]
    (hneat : IsNeatAction Δ X) :
    Function.Bijective
      (fun p : Δ × Quotient (MulAction.orbitRel Δ X) => p.1 • Quotient.out p.2) := by
  refine ⟨?_, fun x => ?_⟩
  · rintro ⟨g₁, q₁⟩ ⟨g₂, q₂⟩ heq
    change g₁ • Quotient.out q₁ = g₂ • Quotient.out q₂ at heq
    have hrel : MulAction.orbitRel Δ X (Quotient.out q₁) (Quotient.out q₂) :=
      ⟨g₁⁻¹ * g₂, by
        change (g₁⁻¹ * g₂) • Quotient.out q₂ = Quotient.out q₁
        rw [mul_smul, ← heq, inv_smul_smul]⟩
    have hq_eq : q₁ = q₂ := by
      rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]
      exact Quotient.sound hrel
    subst hq_eq
    have hg : g₂⁻¹ * g₁ = 1 :=
      hneat (g₂⁻¹ * g₁) (Quotient.out q₁) (by rw [mul_smul, heq, inv_smul_smul])
    exact Prod.ext (inv_mul_eq_one.mp hg).symm rfl
  · let q : Quotient (MulAction.orbitRel Δ X) := Quotient.mk (MulAction.orbitRel Δ X) x
    obtain ⟨g, hg⟩ := (Quotient.exact (Quotient.out_eq q).symm : MulAction.orbitRel Δ X x _)
    exact ⟨(g, q), hg⟩

/-- Explicit equivalence `Δ × Quotient (MulAction.orbitRel Δ X) ≃ X` for a neat action. -/
def neatOrbitEquiv {Δ X : Type*} [Group Δ] [MulAction Δ X] (hneat : IsNeatAction Δ X) :
    Δ × Quotient (MulAction.orbitRel Δ X) ≃ X :=
  Equiv.ofBijective (fun p : Δ × Quotient (MulAction.orbitRel Δ X) => p.1 • Quotient.out p.2)
    (bijective_orbitParam_of_isNeatAction hneat)

/-- Forward evaluation of `neatOrbitEquiv`. -/
@[scoped simp]
theorem neatOrbitEquiv_apply {Δ X : Type*} [Group Δ] [MulAction Δ X]
    (hneat : IsNeatAction Δ X) (p : Δ × Quotient (MulAction.orbitRel Δ X)) :
    neatOrbitEquiv hneat p = p.1 • Quotient.out p.2 := rfl

private theorem coeff_finset_sum {R Δ ι : Type*} [Semiring R] (s : Finset ι)
    (f : ι → MonoidAlgebra R Δ) (g : Δ) :
    (∑ i ∈ s, f i).coeff g = ∑ i ∈ s, (f i).coeff g :=
  map_sum ({ toFun := fun ψ => ψ.coeff g, map_zero' := by simp, map_add' := fun a b => by simp } :
    MonoidAlgebra R Δ →+ R) f s

private theorem coeff_single_one_mul_group {R Δ : Type*} [Semiring R] [Group Δ]
    (h g : Δ) (ψ : MonoidAlgebra R Δ) :
    (MonoidAlgebra.single h (1 : R) * ψ).coeff g = ψ.coeff (h⁻¹ * g) := by
  classical
  induction ψ using MonoidAlgebra.induction_linear with
  | zero => simp
  | add ψ₁ ψ₂ ih₁ ih₂ =>
    rw [mul_add]
    change (MonoidAlgebra.single h (1 : R) * ψ₁).coeff g +
      (MonoidAlgebra.single h (1 : R) * ψ₂).coeff g = ψ₁.coeff (h⁻¹ * g) + ψ₂.coeff (h⁻¹ * g)
    rw [ih₁, ih₂]
  | single m r =>
    rw [MonoidAlgebra.single_mul_single, one_mul]
    simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases hmg : h * m = g
    · have hm : m = h⁻¹ * g := eq_inv_mul_of_mul_eq hmg
      simp only [hm, mul_inv_cancel_left, ↓reduceIte]
    · have hm : m ≠ h⁻¹ * g := fun hcontra => hmg (mul_eq_of_eq_inv_mul hcontra)
      simp only [hmg, hm, ↓reduceIte]

/-- **Definite Unitary Group-Ring Freeness Isomorphism** (Geraghty 2019, Section 2.2): under a
neat diamond action `IsNeatAction Δ X`, `X → R` is `R`-linearly isomorphic to the free group-ring
module `Quotient (MulAction.orbitRel Δ X) → MonoidAlgebra R Δ`. -/
def neatGroupRingEquiv (R : Type*) [CommSemiring R] {Δ X : Type*} [Group Δ] [Fintype Δ]
    [DecidableEq Δ] [MulAction Δ X] (hneat : IsNeatAction Δ X) :
    (Quotient (MulAction.orbitRel Δ X) → MonoidAlgebra R Δ) ≃ₗ[R] (X → R) where
  toFun Φ x := (Φ ((neatOrbitEquiv hneat).symm x).2).coeff ((neatOrbitEquiv hneat).symm x).1
  map_add' Φ₁ Φ₂ := funext fun x => by simp
  map_smul' r Φ := funext fun x =>
    MonoidAlgebra.coeff_smul_apply r (Φ ((neatOrbitEquiv hneat).symm x).2)
      ((neatOrbitEquiv hneat).symm x).1
  invFun f q := ∑ g : Δ, MonoidAlgebra.single g (f (g • Quotient.out q))
  left_inv Φ := by
    ext q g₀
    rw [coeff_finset_sum]
    simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    have heq : (neatOrbitEquiv hneat).symm (g₀ • Quotient.out q) = (g₀, q) :=
      (neatOrbitEquiv hneat).symm_apply_apply (g₀, q)
    rw [heq]
  right_inv f := by
    ext x
    let p := (neatOrbitEquiv hneat).symm x
    have hp : p.1 • Quotient.out p.2 = x := (neatOrbitEquiv hneat).apply_symm_apply x
    change (∑ g : Δ, MonoidAlgebra.single g (f (g • Quotient.out p.2))).coeff p.1 = f x
    rw [coeff_finset_sum]
    simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    exact congr_arg f hp

/-- Equivariance and cardinality divisibility for `neatGroupRingEquiv`. -/
theorem neatGroupRingEquiv_equivariant_and_card (R : Type*) [CommSemiring R] {Δ X : Type*}
    [Group Δ] [Fintype Δ] [DecidableEq Δ] [Fintype X] [MulAction Δ X]
    [Fintype (Quotient (MulAction.orbitRel Δ X))]
    (hneat : IsNeatAction Δ X) (h : Δ)
    (Φ : Quotient (MulAction.orbitRel Δ X) → MonoidAlgebra R Δ) :
    neatGroupRingEquiv R hneat (fun q => MonoidAlgebra.single h (1 : R) * Φ q) =
      diamondOp R h (neatGroupRingEquiv R hneat Φ) ∧
      Fintype.card X = Fintype.card Δ * Fintype.card (Quotient (MulAction.orbitRel Δ X)) := by
  refine ⟨funext fun x => ?_, ?_⟩
  · let p := (neatOrbitEquiv hneat).symm x
    have hp : p.1 • Quotient.out p.2 = x := (neatOrbitEquiv hneat).apply_symm_apply x
    have hshift : (neatOrbitEquiv hneat).symm (h⁻¹ • x) = (h⁻¹ * p.1, p.2) := by
      apply (neatOrbitEquiv hneat).injective
      rw [(neatOrbitEquiv hneat).apply_symm_apply]
      change h⁻¹ • x = (h⁻¹ * p.1) • Quotient.out p.2
      rw [mul_smul, hp]
    change (MonoidAlgebra.single h (1 : R) * Φ p.2).coeff p.1 =
      (Φ ((neatOrbitEquiv hneat).symm (h⁻¹ • x)).2).coeff
        ((neatOrbitEquiv hneat).symm (h⁻¹ • x)).1
    rw [hshift, coeff_single_one_mul_group]
  · exact (Fintype.card_congr (neatOrbitEquiv hneat)).symm.trans
      (Fintype.card_prod Δ (Quotient (MulAction.orbitRel Δ X)))

/-- Weight-`(l, w)` specialized `R`-linear operator on `ι → R`. -/
def specEndo (l w : ℕ) {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (U : (ι → R[X]) →ₗ[R[X]] (ι → R[X])) : (ι → R) →ₗ[R] (ι → R) :=
  Matrix.toLin' ((LinearMap.toMatrix' U).map (weightEval l w R))

/-- `specMap l w R ι` intertwines any `U` on `ι → R[X]` with `specEndo l w U` on `ι → R`. -/
theorem specMap_comp_eq_specEndo (l w : ℕ) {R ι : Type*} [CommRing R] [Fintype ι]
    [DecidableEq ι] (U : (ι → R[X]) →ₗ[R[X]] (ι → R[X])) (F : ι → R[X]) :
    specMap l w R ι (U F) = specEndo l w U (specMap l w R ι F) := by
  have hU : U F = Matrix.toLin' (LinearMap.toMatrix' U) F := by rw [Matrix.toLin'_toMatrix']
  rw [hU]
  ext i
  simp only [specMap, LinearMap.coe_mk, AddHom.coe_mk, specEndo, Matrix.toLin'_apply,
    Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul]

private theorem specEndo_mul_aux (l w : ℕ) {R ι : Type*} [CommRing R] [Fintype ι]
    [DecidableEq ι] (U V : (ι → R[X]) →ₗ[R[X]] (ι → R[X])) :
    specEndo l w (U * V) = specEndo l w U * specEndo l w V := by
  apply LinearMap.ext
  intro v
  let F : ι → R[X] := fun j => C (v j)
  have hF : specMap l w R ι F = v := funext fun j => by simp [specMap, F, weightEval]
  rw [← hF, ← specMap_comp_eq_specEndo]
  change specMap l w R ι (U (V F)) = specEndo l w U (specEndo l w V (specMap l w R ι F))
  rw [specMap_comp_eq_specEndo, specMap_comp_eq_specEndo]

/-- Multiplicativity and idempotence preservation for `specEndo`. -/
theorem specEndo_mul_and_idempotent (l w : ℕ) {R ι : Type*} [CommRing R] [Fintype ι]
    [DecidableEq ι] (U V : (ι → R[X]) →ₗ[R[X]] (ι → R[X])) :
    specEndo l w (U * V) = specEndo l w U * specEndo l w V ∧
      (IsIdempotentElem U → IsIdempotentElem (specEndo l w U)) := by
  refine ⟨specEndo_mul_aux l w U V, fun hU => ?_⟩
  change specEndo l w U * specEndo l w U = specEndo l w U
  rw [← specEndo_mul_aux l w U U, hU.eq]

/-- Principal weight-multiplication `R`-linear endomorphism `y ↦ weightPoly l w R • y`. -/
def ordWeightSmul (l w : ℕ) {R ι : Type*} [CommRing R]
    (E : (ι → R[X]) →ₗ[R[X]] (ι → R[X])) : LinearMap.range E →ₗ[R] LinearMap.range E where
  toFun y := ⟨weightPoly l w R • y.1, Submodule.smul_mem _ (weightPoly l w R) y.2⟩
  map_add' y₁ y₂ := Subtype.ext (smul_add (weightPoly l w R) y₁.1 y₂.1)
  map_smul' r y := Subtype.ext <| funext fun i => by
    change weightPoly l w R * (r • y.1 i) = r • (weightPoly l w R * y.1 i)
    rw [Algebra.smul_def, Algebra.smul_def]
    ring

/-- Underlying vector evaluation of `ordWeightSmul`. -/
@[scoped simp]
theorem coe_ordWeightSmul_apply (l w : ℕ) {R ι : Type*} [CommRing R]
    (E : (ι → R[X]) →ₗ[R[X]] (ι → R[X])) (y : LinearMap.range E) :
    ((ordWeightSmul l w E y : LinearMap.range E) : ι → R[X]) = weightPoly l w R • y.1 := rfl

/-- Weight-`w` principal submodule `P_w • range(E)` inside `LinearMap.range E`. -/
def ordWeightSubmod (l w : ℕ) {R ι : Type*} [CommRing R]
    (E : (ι → R[X]) →ₗ[R[X]] (ι → R[X])) : Submodule R (LinearMap.range E) :=
  LinearMap.range (ordWeightSmul l w E)

/-- Restricted `R`-linear specialization map from `LinearMap.range E` to
`LinearMap.range (specEndo l w E)`. -/
def hidaCtrlMap (l w : ℕ) {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (E : (ι → R[X]) →ₗ[R[X]] (ι → R[X])) :
    LinearMap.range E →ₗ[R] LinearMap.range (specEndo l w E) where
  toFun x := ⟨specMap l w R ι x.1, by
    rcases x.2 with ⟨G, hG⟩
    exact ⟨specMap l w R ι G, by rw [← specMap_comp_eq_specEndo, hG]⟩⟩
  map_add' x y := Subtype.ext (map_add (specMap l w R ι) x.1 y.1)
  map_smul' r x := Subtype.ext (map_smul (specMap l w R ι) r x.1)

/-- **Direct-Summand Intersection Lemma**: for idempotent `E`, `hidaCtrlMap l w E` is surjective
with exact kernel `ordWeightSubmod l w E`. -/
theorem ker_and_surj_hidaCtrlMap (l w : ℕ) {R ι : Type*} [CommRing R] [Fintype ι]
    [DecidableEq ι] {E : (ι → R[X]) →ₗ[R[X]] (ι → R[X])} (hE : IsIdempotentElem E) :
    LinearMap.ker (hidaCtrlMap l w E) = ordWeightSubmod l w E ∧
      Function.Surjective (hidaCtrlMap l w E) := by
  have hker_eval := (ker_weightEval_eq_weightIdeal l w R).1
  refine ⟨le_antisymm ?_ ?_, ?_⟩
  · intro x hx
    have hcoord : ∀ i : ι, ∃ q : R[X], x.1 i = weightPoly l w R * q := fun i => by
      have hmem : x.1 i ∈ weightIdeal l w R := by
        rw [← hker_eval]
        exact congr_fun (congr_arg Subtype.val hx) i
      exact Ideal.mem_span_singleton.mp hmem
    let Q : ι → R[X] := fun i => Classical.choose (hcoord i)
    have hQ : x.1 = weightPoly l w R • Q := funext fun i => Classical.choose_spec (hcoord i)
    have hfix : E x.1 = x.1 := by
      rcases x.2 with ⟨G, hG⟩
      rw [← hG]
      exact LinearMap.congr_fun hE.eq G
    refine ⟨⟨E Q, ⟨Q, rfl⟩⟩, Subtype.ext ?_⟩
    change weightPoly l w R • E Q = x.1
    rw [← map_smul E (weightPoly l w R) Q, ← hQ, hfix]
  · rintro x ⟨z, rfl⟩
    apply Subtype.ext
    funext i
    change weightEval l w R (weightPoly l w R * z.1 i) = 0
    have hw0 : weightEval l w R (weightPoly l w R) = 0 := by simp [weightPoly, weightEval]
    rw [map_mul, hw0, zero_mul]
  · rintro ⟨v, ⟨u, rfl⟩⟩
    let U : ι → R[X] := fun i => C (u i)
    have hspecU : specMap l w R ι U = u := funext fun i => by simp [specMap, U, weightEval]
    refine ⟨⟨E U, ⟨U, rfl⟩⟩, Subtype.ext ?_⟩
    change specMap l w R ι (E U) = specEndo l w E u
    rw [specMap_comp_eq_specEndo, hspecU]

/-- **Hida–Geraghty Exact Weight-Specialization Control Isomorphism** (Geraghty 2019, Prop. 2.22
and Hida 1998, Section 3). -/
def hidaCtrlEquiv (l w : ℕ) {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    {E : (ι → R[X]) →ₗ[R[X]] (ι → R[X])} (hE : IsIdempotentElem E) :
    (LinearMap.range E ⧸ ordWeightSubmod l w E) ≃ₗ[R] LinearMap.range (specEndo l w E) :=
  (Submodule.quotEquivOfEq (ordWeightSubmod l w E) (LinearMap.ker (hidaCtrlMap l w E))
    (ker_and_surj_hidaCtrlMap l w hE).1.symm).trans
    ((hidaCtrlMap l w E).quotKerEquivOfSurjective (ker_and_surj_hidaCtrlMap l w hE).2)

/-- Evaluation of `hidaCtrlEquiv` on quotient classes agrees with `hidaCtrlMap`. -/
@[scoped simp]
theorem hidaCtrlEquiv_mk (l w : ℕ) {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    {E : (ι → R[X]) →ₗ[R[X]] (ι → R[X])} (hE : IsIdempotentElem E) (x : LinearMap.range E) :
    hidaCtrlEquiv l w hE (Submodule.Quotient.mk x) = hidaCtrlMap l w E x := rfl

/-- **Weight-Independence of Ordinary Rank** (Geraghty 2019, Proposition 2.22). -/
theorem rank_ordSpec_eq_of_freeBasis (l w d : ℕ) {R ι : Type u} [CommRing R] [Nontrivial R]
    [Fintype ι] [DecidableEq ι] {E : (ι → R[X]) →ₗ[R[X]] (ι → R[X])}
    (hE : IsIdempotentElem E) (b : (Fin d → R[X]) ≃ₗ[R[X]] LinearMap.range E) :
    Module.rank R (LinearMap.range (specEndo l w E)) = d ∧
      Module.rank R (LinearMap.range (specEndo l w E)) =
        Module.rank R[X] (LinearMap.range E) := by
  have hker_eval := (ker_weightEval_eq_weightIdeal l w R).1
  have hmap_sub :
      Submodule.map (b.restrictScalars R).toLinearMap (weightSubmod l w R (Fin d)) =
        ordWeightSubmod l w E := by
    apply le_antisymm
    · rintro y ⟨F, hF, rfl⟩
      rw [← ker_specMap_eq_weightSubmod] at hF
      have hcoord : ∀ j : Fin d, ∃ q : R[X], F j = weightPoly l w R * q := fun j => by
        have hmem : F j ∈ weightIdeal l w R := by
          rw [← hker_eval]
          exact congr_fun hF j
        exact Ideal.mem_span_singleton.mp hmem
      let Q : Fin d → R[X] := fun j => Classical.choose (hcoord j)
      have hQ : F = weightPoly l w R • Q := funext fun j => Classical.choose_spec (hcoord j)
      refine ⟨b Q, Subtype.ext ?_⟩
      change weightPoly l w R • (b Q).1 = (b F).1
      exact (congr_arg Subtype.val (hQ ▸ map_smul b (weightPoly l w R) Q)).symm
    · rintro y ⟨z, rfl⟩
      refine ⟨weightPoly l w R • b.symm z, ?_, Subtype.ext ?_⟩
      · rw [← ker_specMap_eq_weightSubmod]
        funext j
        change weightEval l w R (weightPoly l w R * b.symm z j) = 0
        have hw0 : weightEval l w R (weightPoly l w R) = 0 := by simp [weightPoly, weightEval]
        rw [map_mul, hw0, zero_mul]
      · exact congr_arg Subtype.val ((map_smul b (weightPoly l w R) (b.symm z)).trans
          (congr_arg (weightPoly l w R • ·) (b.apply_symm_apply z)))
  let quotEquiv : ((Fin d → R[X]) ⧸ weightSubmod l w R (Fin d)) ≃ₗ[R]
      (LinearMap.range E ⧸ ordWeightSubmod l w E) :=
    Submodule.Quotient.equiv (weightSubmod l w R (Fin d)) (ordWeightSubmod l w E)
      (b.restrictScalars R) hmap_sub
  let totalEquiv : (Fin d → R) ≃ₗ[R] LinearMap.range (specEndo l w E) :=
    (specQuotEquiv l w R (Fin d)).symm.trans (quotEquiv.trans (hidaCtrlEquiv l w hE))
  have hr₁ : Module.rank R (LinearMap.range (specEndo l w E)) = d := by
    rw [← totalEquiv.rank_eq, rank_fun']
    simp
  have hr₂ : Module.rank R[X] (LinearMap.range E) = d := by
    rw [← b.rank_eq, rank_fun']
    simp
  exact ⟨hr₁, hr₁.trans hr₂.symm⟩

end HidaControl

/-! ### 4. Patched Freeness and Ordinary Polarized U(3) Automorphy Lifting -/

noncomputable section AutomorphyLifting

/-- Augmentation ideal `(y_0, ..., y_{q-1})` of `MvPolynomial (Fin q) O`. -/
def augIdealPoly (q : ℕ) (O : Type*) [CommRing O] : Ideal (MvPolynomial (Fin q) O) :=
  mvWeightIdeal 0 (Function.const (Fin q) 0) O

/-- Augmentation `O`-algebra specialization `MvPolynomial (Fin q) O →ₐ[O] O` sending `y_i ↦ 0`. -/
def augEvalPoly (q : ℕ) (O : Type*) [CommRing O] : MvPolynomial (Fin q) O →ₐ[O] O :=
  mvWeightEval 0 (Function.const (Fin q) 0) O

/-- Simp evaluation of `augEvalPoly` on any patching variable `MvPolynomial.X i`. -/
@[scoped simp]
theorem augEvalPoly_X (q : ℕ) (O : Type*) [CommRing O] (i : Fin q) :
    augEvalPoly q O (MvPolynomial.X i) = 0 := by
  change mvWeightEval 0 (Function.const (Fin q) 0) O (MvPolynomial.X i) = 0
  simp only [mvWeightEval_X, Function.const_apply, weightVal_zero]

/-- Coordinatewise coinvariant projection `(ι → MvPolynomial (Fin q) O) →ₗ[O] (ι → O)`. -/
def patchedCoinvMap (q : ℕ) (O ι : Type*) [CommRing O] :
    (ι → MvPolynomial (Fin q) O) →ₗ[O] (ι → O) where
  toFun F i := augEvalPoly q O (F i)
  map_add' F G := funext fun i => map_add (augEvalPoly q O) (F i) (G i)
  map_smul' r F := funext fun i => (augEvalPoly q O).toLinearMap.map_smul r (F i)

/-- Pointwise evaluation of `patchedCoinvMap` via `augEvalPoly`. -/
@[scoped simp]
theorem patchedCoinvMap_apply (q : ℕ) (O ι : Type*) [CommRing O]
    (F : ι → MvPolynomial (Fin q) O) (i : ι) :
    patchedCoinvMap q O ι F i = augEvalPoly q O (F i) := rfl

/-- Surjectivity and exact kernel of `patchedCoinvMap` on `ι → MvPolynomial (Fin q) O`. -/
theorem patchedCoinvMap_surj_and_ker (q : ℕ) (O ι : Type*) [CommRing O] :
    Function.Surjective (patchedCoinvMap q O ι) ∧
      ∀ F : ι → MvPolynomial (Fin q) O,
        F ∈ LinearMap.ker (patchedCoinvMap q O ι) ↔ ∀ i : ι, F i ∈ augIdealPoly q O := by
  have hker := (ker_mvWeightEval_eq_mvWeightIdeal 0 (Function.const (Fin q) 0) O).1
  refine ⟨fun v => ⟨fun i => MvPolynomial.C (v i), funext fun i => by
    simp [augEvalPoly, mvWeightEval]⟩, fun F => ⟨fun hF i => ?_, fun hF => ?_⟩⟩
  · change F i ∈ mvWeightIdeal 0 (Function.const (Fin q) 0) O
    rw [← hker]
    exact congr_fun hF i
  · ext i
    exact (hker ▸ hF i : F i ∈ RingHom.ker (mvWeightEval 0 (Function.const (Fin q) 0) O).toRingHom)

/-- Orzech bijectivity for any surjective `O`-algebra map between equal-rank free `O`-algebras. -/
theorem bijective_of_surj_eqRank {O R T : Type*} [CommRing O] [CommRing R] [CommRing T]
    [Algebra O R] [Algebra O T] {r : ℕ}
    (eR : R ≃ₗ[O] (Fin r → O)) (eT : T ≃ₗ[O] (Fin r → O))
    (φ : R →ₐ[O] T) (hφ : Function.Surjective φ) : Function.Bijective φ := by
  let endo : (Fin r → O) →ₗ[O] (Fin r → O) :=
    eT.toLinearMap.comp (φ.toLinearMap.comp eR.symm.toLinearMap)
  have hendo_bij : Function.Bijective endo :=
    OrzechProperty.bijective_of_surjective_endomorphism endo
      (eT.surjective.comp (hφ.comp eR.symm.surjective))
  refine ⟨fun x y hxy => eR.injective (hendo_bij.1 ?_), hφ⟩
  change eT (φ (eR.symm (eR x))) = eT (φ (eR.symm (eR y)))
  rw [eR.symm_apply_apply, eR.symm_apply_apply, hxy]

/-- **Patched Orzech `R ≃ T` Isomorphism**: equal-rank finite free `O`-algebras upgrade any
surjective `O`-algebra homomorphism `φ : R →ₐ[O] T` to an isomorphism `R ≃ₐ[O] T`. -/
def patchedIsoOfEqRank {O R T : Type*} [CommRing O] [CommRing R] [CommRing T]
    [Algebra O R] [Algebra O T] {r : ℕ}
    (eR : R ≃ₗ[O] (Fin r → O)) (eT : T ≃ₗ[O] (Fin r → O))
    (φ : R →ₐ[O] T) (hφ : Function.Surjective φ) : R ≃ₐ[O] T :=
  AlgEquiv.ofBijective φ (bijective_of_surj_eqRank eR eT φ hφ)

/-- Forward evaluation of `patchedIsoOfEqRank`. -/
@[scoped simp]
theorem patchedIsoOfEqRank_apply {O R T : Type*} [CommRing O] [CommRing R] [CommRing T]
    [Algebra O R] [Algebra O T] {r : ℕ} (eR : R ≃ₗ[O] (Fin r → O)) (eT : T ≃ₗ[O] (Fin r → O))
    (φ : R →ₐ[O] T) (hφ : Function.Surjective φ) (x : R) :
    patchedIsoOfEqRank eR eT φ hφ x = φ x := rfl

/-- **Patched Reduced `R ≃ T` Isomorphism**: a surjective `O`-algebra map from a reduced ring `R`
whose kernel consists of nilpotent elements upgrades to `R ≃ₐ[O] T`. -/
def patchedIsoOfReduced {O R T : Type*} [CommRing O] [CommRing R] [CommRing T]
    [IsReduced R] [Algebra O R] [Algebra O T] (φ : R →ₐ[O] T) (hφ : Function.Surjective φ)
    (hnil : ∀ x ∈ RingHom.ker φ.toRingHom, IsNilpotent x) : R ≃ₐ[O] T :=
  AlgEquiv.ofBijective φ ⟨fun x y hxy =>
    sub_eq_zero.mp ((hnil (x - y) (by simp [map_sub, hxy])).eq_zero), hφ⟩

/-- Forward evaluation of `patchedIsoOfReduced`. -/
@[scoped simp]
theorem patchedIsoOfReduced_apply {O R T : Type*} [CommRing O] [CommRing R] [CommRing T]
    [IsReduced R] [Algebra O R] [Algebra O T] (φ : R →ₐ[O] T) (hφ : Function.Surjective φ)
    (hnil : ∀ x ∈ RingHom.ker φ.toRingHom, IsNilpotent x) (x : R) :
    patchedIsoOfReduced φ hφ hnil x = φ x := rfl

/-- Upper-triangular Borel flag condition on `3 × 3` matrices `Matrix (Fin 3) (Fin 3) O`. -/
def IsUpperTriThree {O : Type*} [Zero O] (A : Matrix (Fin 3) (Fin 3) O) : Prop :=
  ∀ i j : Fin 3, j < i → A i j = 0

/-- Every `3 × 3` diagonal matrix satisfies `IsUpperTriThree`. -/
theorem isUpperTriThree_diagonal {O : Type*} [Zero O] (d : Fin 3 → O) :
    IsUpperTriThree (Matrix.diagonal d) := by
  intro i j hij
  exact Matrix.diagonal_apply_ne d (ne_of_gt hij : i ≠ j)

/-- Conjugate self-dual, locally Borel-ordinary `3`-dimensional matrix representation predicate
modeling polarized ordinary Galois representations `G → GL_3(O)` (Geraghty 2019, Section 2.1). -/
def IsPolarOrdRep {G O : Type*} [Group G] [CommRing O]
    (conj : G → G) (D : Subgroup G) (J : (Matrix (Fin 3) (Fin 3) O)ˣ)
    (chi : Fin 3 → D →* Oˣ) (rho : G →* Matrix (Fin 3) (Fin 3) O) : Prop :=
  (∀ g : G, J.val * (rho (conj g)).transpose * J⁻¹.val = rho g⁻¹) ∧
    (∀ d : D, IsUpperTriThree (rho d.1)) ∧
    (∀ (d : D) (i : Fin 3), rho d.1 i i = (chi i d : O))

/-- Conjugate self-dual and local diagonal trace formulas for `IsPolarOrdRep`. -/
theorem trace_conj_and_local_of_isPolarOrdRep {G O : Type*} [Group G] [CommRing O]
    {conj : G → G} {D : Subgroup G} {J : (Matrix (Fin 3) (Fin 3) O)ˣ}
    {chi : Fin 3 → D →* Oˣ} {rho : G →* Matrix (Fin 3) (Fin 3) O}
    (hpol : IsPolarOrdRep conj D J chi rho) (g : G) (d : D) :
    Matrix.trace (rho g⁻¹) = Matrix.trace (rho (conj g)) ∧
      Matrix.trace (rho d.1) = ∑ i : Fin 3, (chi i d : O) := by
  refine ⟨?_, Finset.sum_congr rfl fun i hi => hpol.2.2 d i⟩
  rw [← hpol.1 g]
  calc
    Matrix.trace (J.val * (rho (conj g)).transpose * J⁻¹.val) =
        Matrix.trace (J⁻¹.val * (J.val * (rho (conj g)).transpose)) :=
      Matrix.trace_mul_comm (J.val * (rho (conj g)).transpose) J⁻¹.val
    _ = Matrix.trace ((J⁻¹.val * J.val) * (rho (conj g)).transpose) := by rw [Matrix.mul_assoc]
    _ = Matrix.trace ((1 : Matrix (Fin 3) (Fin 3) O) * (rho (conj g)).transpose) := by
      rw [Units.inv_mul]
    _ = Matrix.trace (rho (conj g)).transpose := by rw [Matrix.one_mul]
    _ = Matrix.trace (rho (conj g)) := Matrix.trace_transpose (rho (conj g))

/-- Classical weight-`(l, w)` ordinary automorphy predicate matching Frobenius traces of `rho`. -/
def IsOrdAutomorphic (l w : ℕ) {G V O ι : Type*} [Group G] [CommRing O] [Fintype ι]
    [DecidableEq ι] (E : (ι → O[X]) →ₗ[O[X]] (ι → O[X]))
    (tFam : V → (ι → O[X]) →ₗ[O[X]] (ι → O[X])) (frob : V → G)
    (rho : G →* Matrix (Fin 3) (Fin 3) O) : Prop :=
  ∃ f : LinearMap.range (specEndo l w E), f ≠ 0 ∧
    ∀ v : V, specEndo l w (tFam v) f.1 = Matrix.trace (rho (frob v)) • f.1

/-- **Polarized Ordinary `U(3)` Automorphy Lifting and Classicality Theorem** (Geraghty 2019,
Theorem 4.3.2 and Thorne 2012, Theorem 7.1): given a polarized ordinary representation `rho`, an
equal-rank deformation-to-Hecke surjection `φ : R →ₐ[O] T`, a trace point `psi : R →ₐ[O] O`, and a
Hida eigenform `F_fam` with non-zero `(l, w)` specialization, `rho` is ordinary automorphic. -/
theorem polarOrdAutomorphyLift (l w r : ℕ) {G V O R T ι : Type*} [Group G] [CommRing O]
    [CommRing R] [CommRing T] [Algebra O R] [Algebra O T] [Fintype ι] [DecidableEq ι]
    {conj : G → G} {D : Subgroup G} {J : (Matrix (Fin 3) (Fin 3) O)ˣ}
    {chi : Fin 3 → D →* Oˣ} {rho : G →* Matrix (Fin 3) (Fin 3) O}
    (hpol : IsPolarOrdRep conj D J chi rho)
    (eR : R ≃ₗ[O] (Fin r → O)) (eT : T ≃ₗ[O] (Fin r → O))
    {φ : R →ₐ[O] T} (hφ : Function.Surjective φ)
    (psi : R →ₐ[O] O) (trUniv : V → R) (frob : V → G)
    (htr : ∀ v : V, psi (trUniv v) = Matrix.trace (rho (frob v)))
    {E : (ι → O[X]) →ₗ[O[X]] (ι → O[X])}
    (tFam : V → (ι → O[X]) →ₗ[O[X]] (ι → O[X]))
    (θFam : T →ₐ[O] O[X])
    (hθ_spec : (weightEval l w O).comp θFam =
      psi.comp (patchedIsoOfEqRank eR eT φ hφ).symm.toAlgHom)
    (F_fam : LinearMap.range E)
    (heig : ∀ v : V, tFam v F_fam.1 = θFam (φ (trUniv v)) • F_fam.1)
    (hnz : hidaCtrlMap l w E F_fam ≠ 0) :
    IsOrdAutomorphic l w E tFam frob rho ∧
      (∀ d : D, Matrix.trace (rho d.1) = ∑ i : Fin 3, (chi i d : O)) ∧
      ∃! θ : T →ₐ[O] O, θ.comp φ = psi := by
  let iso : R ≃ₐ[O] T := patchedIsoOfEqRank eR eT φ hφ
  let θ₀ : T →ₐ[O] O := psi.comp iso.symm.toAlgHom
  have hθ₀_comp : θ₀.comp φ = psi := AlgHom.ext fun x => congr_arg psi (iso.symm_apply_apply x)
  refine ⟨⟨hidaCtrlMap l w E F_fam, hnz, fun v => ?_⟩,
    fun d => (trace_conj_and_local_of_isPolarOrdRep hpol 1 d).2, ⟨θ₀, hθ₀_comp, fun θ' hθ' => ?_⟩⟩
  · change specEndo l w (tFam v) (specMap l w O ι F_fam.1) =
      Matrix.trace (rho (frob v)) • specMap l w O ι F_fam.1
    rw [← specMap_comp_eq_specEndo, heig v]
    ext i
    change weightEval l w O (θFam (φ (trUniv v)) * F_fam.1 i) =
      Matrix.trace (rho (frob v)) * weightEval l w O (F_fam.1 i)
    have hcomp : weightEval l w O (θFam (φ (trUniv v))) = θ₀ (φ (trUniv v)) :=
      AlgHom.congr_fun hθ_spec (φ (trUniv v))
    have hθ_tr : θ₀ (φ (trUniv v)) = psi (trUniv v) := AlgHom.congr_fun hθ₀_comp (trUniv v)
    rw [map_mul, hcomp, hθ_tr, htr v]
  · ext t
    obtain ⟨x, rfl⟩ := hφ t
    exact (AlgHom.congr_fun hθ' x).trans (AlgHom.congr_fun hθ₀_comp x).symm

end AutomorphyLifting

/-! ### 5. Ground Matrix Realizations and Sharpness Counterexamples -/

noncomputable section GroundAndSharpness

/-- Ground `3 × 3` `U_3`-matrix `diag(2, 3, 1)` over `ZMod 9`. -/
def uMatModNine : Matrix (Fin 3) (Fin 3) (ZMod 9) := Matrix.diagonal ![2, 3, 1]

/-- Hida projector evaluation for `uMatModNine` at `m = 3`, stabilizing to `diag(1, 0, 1)`. -/
theorem isHidaIdem_uMatModNine :
    IsHidaIdem (Matrix.toLin' uMatModNine) 3 ∧
      hidaIter (Matrix.toLin' uMatModNine) 3 =
        Matrix.toLin' (Matrix.diagonal ![(1 : ZMod 9), 0, 1]) := by
  have hpow : uMatModNine ^ hidaExp 3 = Matrix.diagonal ![(1 : ZMod 9), 0, 1] := by
    rw [uMatModNine, hidaExp, Matrix.diagonal_pow]
    decide
  have hiter : hidaIter (Matrix.toLin' uMatModNine) 3 =
      Matrix.toLin' (Matrix.diagonal ![(1 : ZMod 9), 0, 1]) := by
    rw [hidaIter, ← Matrix.toLin'_pow, hpow]
  refine ⟨⟨by decide, ?_⟩, hiter⟩
  change (hidaIter (Matrix.toLin' uMatModNine) 3).comp
    (hidaIter (Matrix.toLin' uMatModNine) 3) = hidaIter (Matrix.toLin' uMatModNine) 3
  rw [hiter, ← Matrix.toLin'_mul]
  exact congr_arg Matrix.toLin' (by decide)

/-- Ground `3 × 3` `U_5`-matrix `diag(1, 5, 6)` over `ZMod 25`. -/
def uMatModTwentyFive : Matrix (Fin 3) (Fin 3) (ZMod 25) := Matrix.diagonal ![1, 5, 6]

/-- Hida projector evaluation for `uMatModTwentyFive` at `m = 5` (`5! = 120`). -/
theorem isHidaIdem_uMatModTwentyFive :
    IsHidaIdem (Matrix.toLin' uMatModTwentyFive) 5 ∧
      hidaIter (Matrix.toLin' uMatModTwentyFive) 5 =
        Matrix.toLin' (Matrix.diagonal ![(1 : ZMod 25), 0, 1]) := by
  have hpow : uMatModTwentyFive ^ hidaExp 5 = Matrix.diagonal ![(1 : ZMod 25), 0, 1] := by
    rw [uMatModTwentyFive, hidaExp, Matrix.diagonal_pow]
    decide
  have hiter : hidaIter (Matrix.toLin' uMatModTwentyFive) 5 =
      Matrix.toLin' (Matrix.diagonal ![(1 : ZMod 25), 0, 1]) := by
    rw [hidaIter, ← Matrix.toLin'_pow, hpow]
  refine ⟨⟨by decide, ?_⟩, hiter⟩
  change (hidaIter (Matrix.toLin' uMatModTwentyFive) 5).comp
    (hidaIter (Matrix.toLin' uMatModTwentyFive) 5) = hidaIter (Matrix.toLin' uMatModTwentyFive) 5
  rw [hiter, ← Matrix.toLin'_mul]
  exact congr_arg Matrix.toLin' (by decide)

/-- Ground polynomial ordinary projector `diag(1, 0, 1)` on the rank-`3` family `Fin 3 → ℤ[X]`. -/
def groundFamIdem : (Fin 3 → ℤ[X]) →ₗ[ℤ[X]] (Fin 3 → ℤ[X]) :=
  Matrix.toLin' (Matrix.diagonal ![(1 : ℤ[X]), 0, 1])

/-- Closed `0`-binder Hida weight-`(5, 1)` specialization (`X - 5`) for `groundFamIdem`. -/
theorem ground_weightFive_control :
    IsIdempotentElem groundFamIdem ∧ weightPoly 5 1 ℤ = X - C 5 ∧
      specEndo 5 1 groundFamIdem = Matrix.toLin' (Matrix.diagonal ![(1 : ℤ), 0, 1]) := by
  refine ⟨?_, by simp [weightPoly, weightVal_one], ?_⟩
  · change (Matrix.toLin' (Matrix.diagonal ![(1 : ℤ[X]), 0, 1])).comp
      (Matrix.toLin' (Matrix.diagonal ![(1 : ℤ[X]), 0, 1])) =
      Matrix.toLin' (Matrix.diagonal ![(1 : ℤ[X]), 0, 1])
    rw [← Matrix.toLin'_mul, Matrix.diagonal_mul_diagonal]
    refine congr_arg Matrix.toLin' (congr_arg Matrix.diagonal (funext fun i => ?_))
    fin_cases i
    · simp
    · simp
    · simp
  · change Matrix.toLin' ((LinearMap.toMatrix' (Matrix.toLin'
      (Matrix.diagonal ![(1 : ℤ[X]), 0, 1]))).map (weightEval 5 1 ℤ)) =
      Matrix.toLin' (Matrix.diagonal ![(1 : ℤ), 0, 1])
    rw [LinearMap.toMatrix'_toLin']
    apply congr_arg Matrix.toLin'
    ext i j
    by_cases hij : i = j
    · subst hij
      fin_cases i
      · simp [Matrix.diagonal]
      · simp [Matrix.diagonal]
      · simp [Matrix.diagonal]
    · simp [Matrix.diagonal, hij]

/-- Helper unit character on `ZMod 2` sending `0 ↦ 1` and `1 ↦ -1` in `ℤˣ`. -/
def zmodTwoSign (a : ZMod 2) : ℤˣ := if a = 0 then 1 else -1

/-- Multiplicativity of `zmodTwoSign` under addition in `ZMod 2`. -/
theorem zmodTwoSign_add (a b : ZMod 2) :
    zmodTwoSign (a + b) = zmodTwoSign a * zmodTwoSign b :=
  (by decide : ∀ x y : ZMod 2, zmodTwoSign (x + y) = zmodTwoSign x * zmodTwoSign y) a b

/-- Ground sign character `Multiplicative (ZMod 2) →* ℤˣ` sending the generator to `-1`. -/
def groundSignChar : Multiplicative (ZMod 2) →* ℤˣ where
  toFun g := zmodTwoSign (Multiplicative.toAdd g)
  map_one' := rfl
  map_mul' g h := zmodTwoSign_add (Multiplicative.toAdd g) (Multiplicative.toAdd h)

/-- Ground polarized ordinary representation `Multiplicative (ZMod 2) →* M_3(ℤ)`. -/
def groundPolarRep : Multiplicative (ZMod 2) →* Matrix (Fin 3) (Fin 3) ℤ where
  toFun g := Matrix.diagonal ![(groundSignChar g : ℤ), 1, (groundSignChar g : ℤ)]
  map_one' := by
    rw [← Matrix.diagonal_one]
    refine congr_arg Matrix.diagonal (funext fun i => ?_)
    fin_cases i
    · rfl
    · rfl
    · rfl
  map_mul' g h := by
    rw [Matrix.diagonal_mul_diagonal]
    refine congr_arg Matrix.diagonal (funext fun i => ?_)
    fin_cases i
    · simp [map_mul]
    · simp
    · simp [map_mul]

/-- Family Hecke operator on `Fin 3 → ℤ[X]` matching Frobenius traces of `groundPolarRep`. -/
def groundHeckeFam (v : Multiplicative (ZMod 2)) : (Fin 3 → ℤ[X]) →ₗ[ℤ[X]] (Fin 3 → ℤ[X]) :=
  Matrix.toLin' (Matrix.diagonal ![C (Matrix.trace (groundPolarRep v)), 0,
    C (Matrix.trace (groundPolarRep v))])

/-- Closed `0`-binder ground realization of `IsPolarOrdRep` and `IsOrdAutomorphic` at `(5, 1)`. -/
theorem isPolarOrdRep_and_automorphic_ground :
    IsPolarOrdRep (fun g : Multiplicative (ZMod 2) => g⁻¹) ⊤ 1
      (fun i =>
        { toFun := fun d => if i = 1 then 1 else groundSignChar d.1
          map_one' := by if hi : i = 1 then simp [hi] else simp [hi]
          map_mul' := fun d₁ d₂ => by if hi : i = 1 then simp [hi] else simp [hi, map_mul] })
      groundPolarRep ∧
      IsOrdAutomorphic 5 1 groundFamIdem groundHeckeFam id groundPolarRep := by
  refine ⟨⟨fun g => ?_, fun d => isUpperTriThree_diagonal _, fun d i => ?_⟩, ?_⟩
  · simp only [Units.val_one, inv_one, Matrix.one_mul, Matrix.mul_one]
    exact Matrix.diagonal_transpose ![(groundSignChar g⁻¹ : ℤ), 1, (groundSignChar g⁻¹ : ℤ)]
  · fin_cases i
    · rfl
    · rfl
    · rfl
  · let e0 : Fin 3 → ℤ[X] := ![1, 0, 0]
    have he0_mem : e0 ∈ LinearMap.range groundFamIdem := ⟨e0, funext fun i => by
      change (Matrix.diagonal ![(1 : ℤ[X]), 0, 1]).mulVec e0 i = e0 i
      rw [Matrix.mulVec_diagonal]
      fin_cases i
      · simp [e0]
      · simp [e0]
      · simp [e0]⟩
    let f0 : LinearMap.range (specEndo 5 1 groundFamIdem) :=
      hidaCtrlMap 5 1 groundFamIdem ⟨e0, he0_mem⟩
    have hf0_ne : f0 ≠ 0 := fun hzero => by
      have hval0 : weightEval 5 1 ℤ (1 : ℤ[X]) = 0 := congr_fun (congr_arg Subtype.val hzero) 0
      norm_num [weightEval] at hval0
    refine ⟨f0, hf0_ne, fun v => ?_⟩
    have hact : groundHeckeFam v e0 = C (Matrix.trace (groundPolarRep v)) • e0 :=
      funext fun i => by
        change (Matrix.diagonal ![C (Matrix.trace (groundPolarRep v)), 0,
          C (Matrix.trace (groundPolarRep v))]).mulVec e0 i =
          C (Matrix.trace (groundPolarRep v)) * e0 i
        rw [Matrix.mulVec_diagonal]
        fin_cases i
        · simp [e0]
        · simp [e0]
        · simp [e0]
    change specEndo 5 1 (groundHeckeFam v) (specMap 5 1 ℤ (Fin 3) e0) =
      Matrix.trace (groundPolarRep v) • specMap 5 1 ℤ (Fin 3) e0
    rw [← specMap_comp_eq_specEndo, hact]
    funext i
    change weightEval 5 1 ℤ (C (Matrix.trace (groundPolarRep v)) * e0 i) =
      Matrix.trace (groundPolarRep v) * weightEval 5 1 ℤ (e0 i)
    rw [map_mul]
    simp [weightEval]

/-- **Sharpness Counterexample 1 (Failure of Neatness and Group-Ring Freeness under Torsion)**:
the `2`-torsion subgroup generated by `3` inside `Multiplicative (ZMod 6)` gives a `3`-point
quotient on which `IsNeatAction` fails and `(X → ZMod 2)` is not free over the group ring. -/
theorem not_isNeatAction_and_not_free_of_torsion :
    let H : Subgroup (Multiplicative (ZMod 6)) :=
      Subgroup.zpowers (Multiplicative.ofAdd (3 : ZMod 6))
    ¬ IsNeatAction (Multiplicative (ZMod 6)) (Multiplicative (ZMod 6) ⧸ H) ∧
      ∀ d : ℕ,
        IsEmpty ((Fin d → MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 6))) ≃ₗ[ZMod 2]
          ((Multiplicative (ZMod 6) ⧸ H) → ZMod 2)) := by
  intro H
  refine ⟨?_, fun d => ⟨fun e => ?_⟩⟩
  · intro hneat
    let g : Multiplicative (ZMod 6) := Multiplicative.ofAdd (3 : ZMod 6)
    have hfix : g • (1 : Multiplicative (ZMod 6) ⧸ H) = (1 : Multiplicative (ZMod 6) ⧸ H) :=
      (QuotientGroup.eq_one_iff g).mpr (Subgroup.mem_zpowers g)
    exact (by decide : g ≠ 1) (hneat g 1 hfix)
  · let eqTwoH : Bool ≃ H :=
      { toFun := fun b => cond b ⟨Multiplicative.ofAdd 3, Subgroup.mem_zpowers _⟩ 1
        invFun := fun h => decide (Multiplicative.toAdd h.1 = (3 : ZMod 6))
        left_inv := fun b => by
          cases b
          · change decide ((0 : ZMod 6) = 3) = false
            decide
          · change decide ((3 : ZMod 6) = 3) = true
            decide
        right_inv := fun h => by
          apply Subtype.ext
          obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp h.2
          have hk_add : Multiplicative.toAdd h.1 = k • (3 : ZMod 6) := by
            rw [← hk]
            rfl
          rcases Int.emod_two_eq_zero_or_one k with hk0 | hk1
          · obtain ⟨q, hq⟩ : 2 ∣ k := Int.dvd_of_emod_eq_zero hk0
            have h0 : Multiplicative.toAdd h.1 = 0 := by
              rw [hk_add, hq, mul_comm (2 : ℤ) q, mul_zsmul]
              have h23 : (2 : ℤ) • (3 : ZMod 6) = 0 := by decide
              rw [h23, smul_zero]
            have hd : decide (Multiplicative.toAdd h.1 = (3 : ZMod 6)) = false := by
              rw [h0]
              decide
            change (cond (decide (Multiplicative.toAdd h.1 = (3 : ZMod 6)))
              (⟨Multiplicative.ofAdd 3, Subgroup.mem_zpowers _⟩ : H) 1).1 = h.1
            rw [hd]
            exact (Multiplicative.toAdd.injective h0).symm
          · have hk_split : k = (k / 2) * 2 + 1 := by omega
            have h3 : Multiplicative.toAdd h.1 = 3 := by
              rw [hk_add, hk_split, add_zsmul, one_zsmul, mul_zsmul]
              have h23 : (2 : ℤ) • (3 : ZMod 6) = 0 := by decide
              rw [h23, smul_zero, zero_add]
            have hd : decide (Multiplicative.toAdd h.1 = (3 : ZMod 6)) = true := by
              rw [h3]
              decide
            change (cond (decide (Multiplicative.toAdd h.1 = (3 : ZMod 6)))
              (⟨Multiplicative.ofAdd 3, Subgroup.mem_zpowers _⟩ : H) 1).1 = h.1
            rw [hd]
            exact (Multiplicative.toAdd.injective h3).symm }
    have hcard_set : Nat.card H = 2 := by simp [← Nat.card_congr eqTwoH]
    have hcardG : Nat.card (Multiplicative (ZMod 6)) = 6 := by
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    have hmul_card : Nat.card (Multiplicative (ZMod 6) ⧸ H) * 2 = 6 := by
      rw [← hcard_set, ← Subgroup.card_eq_card_quotient_mul_card_subgroup H, hcardG]
    have hcardQ : Nat.card (Multiplicative (ZMod 6) ⧸ H) = 3 := by omega
    have hfinG : Finite (Multiplicative (ZMod 6)) :=
      Finite.of_equiv (ZMod 6) Multiplicative.toAdd.symm
    have hfinQ : Finite (Multiplicative (ZMod 6) ⧸ H) :=
      Finite.of_surjective (QuotientGroup.mk' H) (QuotientGroup.mk'_surjective H)
    have hcard_rhs : Nat.card ((Multiplicative (ZMod 6) ⧸ H) → ZMod 2) = 8 := by
      rw [Nat.card_fun, Nat.card_zmod, hcardQ]
      norm_num
    have hcard_alg : Nat.card (MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 6))) = 64 := by
      let heq_f : MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 6)) ≃ (ZMod 6 → ZMod 2) :=
        MonoidAlgebra.coeffEquiv.trans
          ((Finsupp.domCongr Multiplicative.toAdd).toEquiv.trans Finsupp.equivFunOnFinite)
      rw [Nat.card_congr heq_f, Nat.card_fun, Nat.card_zmod, Nat.card_zmod]
      norm_num
    have hcard_eq : 64 ^ d = 8 := by
      have hlhs :
          Nat.card (Fin d → MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 6))) = 64 ^ d := by
        rw [Nat.card_fun, hcard_alg, Nat.card_fin]
      rw [← hlhs, ← hcard_rhs]
      exact Nat.card_congr e.toEquiv
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · norm_num at hcard_eq
    · have hge : 64 ≤ 64 ^ d := Nat.le_self_pow (Nat.ne_of_gt hd_pos) 64
      omega

/-- Positive-slope supersingular `2 × 2` matrix `diag(3, 6)` over `ZMod 9`. -/
def superSingMat : Matrix (Fin 2) (Fin 2) (ZMod 9) := Matrix.diagonal ![3, 6]

/-- **Sharpness Counterexample 2 (Vanishing of `e_ord` on Positive-Slope Eigenspaces)**:
`superSingMat` is non-zero, yet `hidaIter` at `m = 2` maps the entire module into zero. -/
theorem ordSubmod_eq_bot_superSingMat :
    Matrix.toLin' superSingMat ≠ 0 ∧ IsHidaIdem (Matrix.toLin' superSingMat) 2 ∧
      ordSubmod (Matrix.toLin' superSingMat) 2 = ⊥ ∧
      nilSubmod (Matrix.toLin' superSingMat) 2 = ⊤ := by
  have hpow : superSingMat ^ hidaExp 2 = 0 := by
    change Matrix.diagonal ![(3 : ZMod 9), 6] ^ 2 = 0
    rw [Matrix.diagonal_pow]
    decide
  have hiter0 : hidaIter (Matrix.toLin' superSingMat) 2 = 0 := by
    change (Matrix.toLin' superSingMat) ^ hidaExp 2 = 0
    rw [← Matrix.toLin'_pow, hpow, map_zero]
  refine ⟨fun hzero => (by decide : (Matrix.toLin' superSingMat ![1, 0]) 0 ≠ 0)
    (congr_fun (LinearMap.congr_fun hzero ![1, 0]) 0), ⟨by decide, ?_⟩,
    by rw [ordSubmod, hiter0, LinearMap.range_zero],
    by rw [nilSubmod, hiter0, LinearMap.ker_zero]⟩
  change hidaIter (Matrix.toLin' superSingMat) 2 * hidaIter (Matrix.toLin' superSingMat) 2 =
    hidaIter (Matrix.toLin' superSingMat) 2
  rw [hiter0, mul_zero]

/-- `2 × 2` `U_5`-matrix `diag(2, 0)` over `ZMod 5` with non-idempotent unit eigenvalue `2`. -/
def unitFiveMat : Matrix (Fin 2) (Fin 2) (ZMod 5) := Matrix.diagonal ![2, 0]

/-- Top-left entry evaluation of `unitFiveMat` in `ZMod 5`. -/
@[scoped simp]
theorem unitFiveMat_zero_zero : unitFiveMat 0 0 = 2 := rfl

/-- **Sharpness Counterexample 3 (Non-Idempotence of Single `U_l` Without Factorial Iteration)**:
`Matrix.toLin' unitFiveMat` is not idempotent, whereas its `4!` Hida iterate is idempotent. -/
theorem not_idempotent_unitFiveMat_and_isHidaIdem :
    ¬ IsIdempotentElem (Matrix.toLin' unitFiveMat) ∧
      IsHidaIdem (Matrix.toLin' unitFiveMat) 4 ∧
      hidaIter (Matrix.toLin' unitFiveMat) 4 =
        Matrix.toLin' (Matrix.diagonal ![(1 : ZMod 5), 0]) := by
  have hpow4 : unitFiveMat ^ hidaExp 4 = Matrix.diagonal ![(1 : ZMod 5), 0] := by
    change Matrix.diagonal ![(2 : ZMod 5), 0] ^ 24 = Matrix.diagonal ![(1 : ZMod 5), 0]
    rw [Matrix.diagonal_pow]
    decide
  have hiter4 : hidaIter (Matrix.toLin' unitFiveMat) 4 =
      Matrix.toLin' (Matrix.diagonal ![(1 : ZMod 5), 0]) := by
    change (Matrix.toLin' unitFiveMat) ^ hidaExp 4 = _
    rw [← Matrix.toLin'_pow, hpow4]
  refine ⟨fun hidem => ?_, ⟨by decide, ?_⟩, hiter4⟩
  · have heq : LinearMap.toMatrix' ((Matrix.toLin' unitFiveMat).comp (Matrix.toLin' unitFiveMat)) =
        LinearMap.toMatrix' (Matrix.toLin' unitFiveMat) := congr_arg LinearMap.toMatrix' hidem.eq
    rw [← Matrix.toLin'_mul, LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_toLin'] at heq
    exact (by decide : (unitFiveMat * unitFiveMat) 0 0 ≠ unitFiveMat 0 0)
      (congr_fun (congr_fun heq 0) 0)
  · change (hidaIter (Matrix.toLin' unitFiveMat) 4).comp
      (hidaIter (Matrix.toLin' unitFiveMat) 4) = hidaIter (Matrix.toLin' unitFiveMat) 4
    rw [hiter4, ← Matrix.toLin'_mul]
    exact congr_arg Matrix.toLin' (by decide)

/-- Dual-number augmentation ring surjection `(ℤ[X] ⧸ (X^2)) →+* ℤ` sending `X ↦ 0`. -/
def dualQuotHom : (ℤ[X] ⧸ Ideal.span ({X ^ 2} : Set ℤ[X])) →+* ℤ :=
  Ideal.Quotient.lift (Ideal.span ({X ^ 2} : Set ℤ[X])) (evalRingHom (0 : ℤ)) (by
    intro p hp
    rcases Ideal.mem_span_singleton.mp hp with ⟨q, rfl⟩
    simp)

/-- Constant polynomial evaluation of `dualQuotHom` in `ℤ`. -/
@[scoped simp]
theorem dualQuotHom_mk_C (c : ℤ) :
    dualQuotHom (Ideal.Quotient.mk (Ideal.span ({X ^ 2} : Set ℤ[X])) (C c)) = c := by
  change Ideal.Quotient.lift _ (evalRingHom (0 : ℤ)) _ (Ideal.Quotient.mk _ (C c)) = c
  simp

/-- **Sharpness Counterexample 4 (Failure of `R ≃ T` Injectivity Without Balanced Freeness or
Reducedness)**: `dualQuotHom` is surjective, yet fails to be injective because the non-zero
nilpotent tangent element `mk X` maps into zero. -/
theorem surjective_and_not_injective_dualQuotHom :
    Function.Surjective dualQuotHom ∧ ¬ Function.Injective dualQuotHom ∧
      ∃ z : ℤ[X] ⧸ Ideal.span ({X ^ 2} : Set ℤ[X]), z ≠ 0 ∧ dualQuotHom z = 0 := by
  let eps : ℤ[X] ⧸ Ideal.span ({X ^ 2} : Set ℤ[X]) :=
    Ideal.Quotient.mk (Ideal.span ({X ^ 2} : Set ℤ[X])) X
  have heps_ne : eps ≠ 0 := fun hz => by
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz)
    have hder := congr_arg (fun p : ℤ[X] => eval 0 (derivative p)) hq
    simp [derivative_mul] at hder
  have heps_ev : dualQuotHom eps = 0 := by
    change Ideal.Quotient.lift _ (evalRingHom (0 : ℤ)) _ (Ideal.Quotient.mk _ X) = 0
    simp
  exact ⟨fun c => ⟨Ideal.Quotient.mk _ (C c), dualQuotHom_mk_C c⟩,
    fun hinj => heps_ne (hinj (heps_ev.trans (map_zero dualQuotHom).symm)),
    ⟨eps, heps_ne, heps_ev⟩⟩

end GroundAndSharpness

end NumberTheory.GaloisDeformation.DefiniteHidaCtrl
