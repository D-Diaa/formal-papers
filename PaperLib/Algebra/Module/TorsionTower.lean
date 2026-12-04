/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.Prod
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Ideal.Span

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.LinearAlgebra.TensorProduct.Quotient

/-!
# Polynomial Torsion Width, Cyclic Tor Products, and Three-Tower Gysin Bounds

Under standard Lean axioms, this module develops infrastructure for nilpotent endomorphism torsion
widths, explicit `Tor` calculations over $k[X]$, graded torsion summand span bounds, three-tower
Gysin exact-sequence width inequalities, and subgroup-closure obstructions:

1. **Torsion submodules and torsion width (`Module.End`)**: `torsionSubmodule U`,
   `HasTorsionWidthLE U N`, and `torsionWidth U`, with monotonicity, conjugation invariance,
   binary and indexed product laws, vanishing on $k[X]$, and exact evaluation $n$ on $k[X]/(X^n)$.
2. **Explicit cyclic `Tor` and connected-sum maximum law (`Polynomial`)**:
   $\ker$ ($\mathrm{Tor}_1$) and cokernel / tensor product ($\mathrm{Tor}_0$) of multiplication by
   $X^n$ on $k[X]/(X^m)$ are $k[X]$-isomorphic to $k[X]/(X^{\min(n, m)})$, yielding the Künneth /
   `Tor` connected-sum maximum law for tower-plus-torsion $k[X]$-modules.
3. **Graded span bounds and three-tower Gysin width (`Module`)**: $\mathbb{Q}$-graded
   torsion span bounds, $\mathbb{Z}$-graded `iterNegTwoInt` / `iterNegFourInt` iteration and
   $U^2 = V$ intertwining, the core Gysin tower-truncation lemma, and $\mathrm{Pin}(2)$-width
   bounds $\delta - \min(\delta, \beta) \le t + 1$, $\beta - \gamma \le t + 1$,
   $\delta - \gamma \le 2t + 2$, $\alpha - \delta \le 2t + 2$, and $\alpha - \gamma \le 4t + 4$.
4. **Subgroup-closure obstructions (`AddSubgroup`)** and concrete `[Nontrivial]` `ZMod 2`
   witnesses.

## Main definitions

- `Module.End.torsionSubmodule`, `Module.End.HasTorsionWidthLE`, `Module.End.torsionWidth`
- `Polynomial.cyclicQuotLsmulXPowKerEquiv`, `Polynomial.cyclicQuotLsmulXPowCokernelEquiv`,
  `Polynomial.cyclicQuotTensorProductEquiv`, `Polynomial.towerTorsionTensorProductEquiv`
- `Module.gradeCast`, `Module.iterNegTwoRat`, `Module.iterShiftInt`, `Module.iterNegTwoInt`,
  `Module.iterNegFourInt`

## Main results

- `Module.End.torsionWidth_prodMap`, `Module.End.torsionWidth_piMap`
- `Polynomial.torsionWidth_lsmul_X`, `Polynomial.torsionWidth_lsmul_X_quot`,
  `Polynomial.torsionWidth_lsmul_X_tensorProduct_towerTorsion`,
  `Polynomial.torsionWidth_lsmul_X_kunnethSum_towerTorsion`
- `Module.rat_graded_torsion_span_bound`, `Module.map_iterNegTwoInt_two_mul`,
  `Module.gysin_tower_truncation_mod`, `Module.gysin_tower_truncation`,
  `Module.gysin_three_tower_lower_bound`, `Module.gysin_three_tower_width`
- `AddSubgroup.torsionWidth_mem_closure_le`, `AddSubgroup.width_mem_closure_le`,
  `AddSubgroup.not_mem_closure_of_width_eq_two_mul`

## References

- D. Eisenbud, *Commutative Algebra with a View Toward Algebraic Geometry*, Graduate Texts in
  Mathematics **150**, Springer-Verlag, New York, 1995.
- C. Manolescu, *Pin(2)-equivariant Seiberg–Witten Floer homology and the Triangulation
  Conjecture*, J. Amer. Math. Soc. **29** (2016), 147–176.
-/

public section
open scoped TensorProduct

/-! ### 1. Endomorphism Torsion Submodules and Torsion Width -/

namespace Module.End
section Semiring

variable {R M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

private lemma ker_pow_mono (U : Module.End R M) :
    Monotone (fun n : ℕ ↦ LinearMap.ker (U ^ n)) := by
  intro m n hmn x hx; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [LinearMap.mem_ker] at hx ⊢; rw [add_comm, pow_add, _root_.mul_apply_eq_comp, hx, map_zero]

/-- The `U`-torsion submodule `⨆ n : ℕ, LinearMap.ker (U ^ n)` of an `R`-module `M`. -/
@[expose] def torsionSubmodule (U : Module.End R M) : Submodule R M :=
  ⨆ n : ℕ, LinearMap.ker (U ^ n)

/-- Definitional expansion of `Module.End.torsionSubmodule`. -/
theorem torsionSubmodule_def (U : Module.End R M) :
    torsionSubmodule U = ⨆ n : ℕ, LinearMap.ker (U ^ n) := rfl

/-- Membership in `Module.End.torsionSubmodule` holds iff some iterate `U ^ n` annihilates `x`. -/
@[simp, grind =] theorem mem_torsionSubmodule_iff (U : Module.End R M) (x : M) :
    x ∈ U.torsionSubmodule ↔ ∃ n : ℕ, (U ^ n) x = 0 := by
  rw [torsionSubmodule, Submodule.mem_iSup_of_directed _ (ker_pow_mono U).directed_le]; simp

/-- Every iterate kernel `LinearMap.ker (U ^ n)` is contained in `U.torsionSubmodule`. -/
theorem ker_pow_le_torsionSubmodule (U : Module.End R M) (n : ℕ) :
    LinearMap.ker (U ^ n) ≤ U.torsionSubmodule := le_iSup (fun k : ℕ ↦ LinearMap.ker (U ^ k)) n

/-- Predicate asserting that every `U`-torsion element is annihilated by `U ^ N`. -/
@[expose] def HasTorsionWidthLE (U : Module.End R M) (N : ℕ) : Prop :=
  U.torsionSubmodule ≤ LinearMap.ker (U ^ N)

/-- Definitional expansion of `Module.End.HasTorsionWidthLE`. -/
theorem hasTorsionWidthLE_def (U : Module.End R M) (N : ℕ) :
    U.HasTorsionWidthLE N = (U.torsionSubmodule ≤ LinearMap.ker (U ^ N)) := rfl

/-- Elementwise characterization of `Module.End.HasTorsionWidthLE`. -/
@[grind =] theorem hasTorsionWidthLE_iff (U : Module.End R M) (N : ℕ) :
    U.HasTorsionWidthLE N ↔ ∀ x : M, (∃ n : ℕ, (U ^ n) x = 0) → (U ^ N) x = 0 := by
  simp only [HasTorsionWidthLE, IsConcreteLE.le_iff, mem_torsionSubmodule_iff, LinearMap.mem_ker]

/-- Upward monotonicity of `Module.End.HasTorsionWidthLE` in the bound `N`. -/
theorem HasTorsionWidthLE.mono {U : Module.End R M} {N N' : ℕ} (h : U.HasTorsionWidthLE N)
    (hNN' : N ≤ N') : U.HasTorsionWidthLE N' := h.trans (ker_pow_mono U hNN')

/-- `HasTorsionWidthLE U 0` holds iff `U.torsionSubmodule` is trivial. -/
@[simp, grind =] theorem hasTorsionWidthLE_zero_iff (U : Module.End R M) :
    U.HasTorsionWidthLE 0 ↔ U.torsionSubmodule = ⊥ := by simp [HasTorsionWidthLE, one_eq_id]

/-- `HasTorsionWidthLE` is preserved by any `R`-linear equivalence intertwining `U₁` and `U₂`. -/
theorem hasTorsionWidthLE_congr {U₁ : Module.End R M} {U₂ : Module.End R N} (e : M ≃ₗ[R] N)
    (he : U₂ ∘ₗ e.toLinearMap = e.toLinearMap ∘ₗ U₁) (k : ℕ) :
    U₁.HasTorsionWidthLE k ↔ U₂.HasTorsionWidthLE k := by
  have hpow (m : ℕ) (x : M) : (U₂ ^ m) (e x) = e ((U₁ ^ m) x) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', pow_succ', _root_.mul_apply_eq_comp, _root_.mul_apply_eq_comp, ih]
      exact LinearMap.congr_fun he ((U₁ ^ m) x)
  rw [hasTorsionWidthLE_iff, hasTorsionWidthLE_iff]
  refine ⟨fun h y ⟨n, hn⟩ ↦ ?_, fun h x ⟨n, hn⟩ ↦ e.injective
    (by rw [← hpow, h (e x) ⟨n, by rw [hpow, hn, map_zero]⟩, map_zero])⟩
  simpa [← hpow] using congrArg e
    (h (e.symm y) ⟨n, e.injective (by rw [← hpow, e.apply_symm_apply, hn, map_zero])⟩)

/-- `HasTorsionWidthLE` is invariant under conjugation by an `R`-linear equivalence. -/
@[simp, grind =] theorem hasTorsionWidthLE_conjRingEquiv (e : M ≃ₗ[R] N) (U : Module.End R M)
    (k : ℕ) : HasTorsionWidthLE (e.conjRingEquiv U) k ↔ U.HasTorsionWidthLE k :=
  (hasTorsionWidthLE_congr e (by ext x; simp) k).symm

private lemma prodMap_pow_apply (U₁ : Module.End R M) (U₂ : Module.End R N) (n : ℕ) (x : M × N) :
    ((U₁.prodMap U₂ : Module.End R (M × N)) ^ n) x = ((U₁ ^ n) x.1, (U₂ ^ n) x.2) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', _root_.mul_apply_eq_comp, ih, LinearMap.prodMap_apply,
      ← _root_.mul_apply_eq_comp, ← _root_.mul_apply_eq_comp, ← pow_succ', ← pow_succ']

/-- Binary direct-product characterization of `Module.End.HasTorsionWidthLE`. -/
@[simp, grind =] theorem hasTorsionWidthLE_prodMap_iff (U₁ : Module.End R M) (U₂ : Module.End R N)
    (k : ℕ) :
    HasTorsionWidthLE (U₁.prodMap U₂) k ↔ U₁.HasTorsionWidthLE k ∧ U₂.HasTorsionWidthLE k := by
  simp only [hasTorsionWidthLE_iff, prodMap_pow_apply]
  exact ⟨fun h ↦ ⟨fun x ⟨n, hn⟩ ↦ congrArg Prod.fst (h (x, 0) ⟨n, Prod.ext hn (map_zero _)⟩),
    fun y ⟨n, hn⟩ ↦ congrArg Prod.snd (h (0, y) ⟨n, Prod.ext (map_zero _) hn⟩)⟩,
    fun ⟨h₁, h₂⟩ ⟨x, y⟩ ⟨n, hn⟩ ↦
      Prod.ext (h₁ x ⟨n, congrArg Prod.fst hn⟩) (h₂ y ⟨n, congrArg Prod.snd hn⟩)⟩

private lemma piMap_pow_apply {ι : Type*} {F : ι → Type*} [∀ i, AddCommMonoid (F i)]
    [∀ i, Module R (F i)] (U : ∀ i, Module.End R (F i)) (n : ℕ) (x : ∀ i, F i) (i : ι) :
    ((LinearMap.piMap U : Module.End R (∀ j, F j)) ^ n) x i = (U i ^ n) (x i) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', _root_.mul_apply_eq_comp, LinearMap.coe_piMap, Pi.map_apply, ih,
      ← _root_.mul_apply_eq_comp, ← pow_succ']

/-- Indexed product characterization of `Module.End.HasTorsionWidthLE`. -/
@[simp, grind =] theorem hasTorsionWidthLE_piMap_iff {ι : Type*} {F : ι → Type*}
    [∀ i, AddCommMonoid (F i)] [∀ i, Module R (F i)] (U : ∀ i, Module.End R (F i)) (k : ℕ) :
    HasTorsionWidthLE (LinearMap.piMap U : Module.End R (∀ i, F i)) k ↔
      ∀ i, (U i).HasTorsionWidthLE k := by
  classical
  simp only [hasTorsionWidthLE_iff]
  refine ⟨fun h i x ⟨n, hn⟩ ↦ ?_, fun h x ⟨n, hn⟩ ↦ ?_⟩
  · have hs : ((LinearMap.piMap U : Module.End R (∀ j, F j)) ^ n) (Pi.single i x) = 0 := by
      ext j; rw [piMap_pow_apply, Pi.zero_apply]
      rcases eq_or_ne j i with rfl | hji <;> simp [Pi.single_eq_of_ne, *]
    simpa [piMap_pow_apply] using congrFun (h (Pi.single i x) ⟨n, hs⟩) i
  · ext i; rw [piMap_pow_apply, Pi.zero_apply]
    exact h i (x i) ⟨n, by simpa [piMap_pow_apply] using congrFun hn i⟩

/-- The torsion width of `U : Module.End R M` (least `N` with `U.HasTorsionWidthLE N`, or `0`). -/
@[expose] noncomputable def torsionWidth (U : Module.End R M) : ℕ :=
  sInf {N : ℕ | U.HasTorsionWidthLE N}

/-- Definitional expansion of `Module.End.torsionWidth`. -/
theorem torsionWidth_def (U : Module.End R M) :
    U.torsionWidth = sInf {N : ℕ | U.HasTorsionWidthLE N} := rfl

/-- Under `∃ N, U.HasTorsionWidthLE N`, `U.HasTorsionWidthLE U.torsionWidth` holds. -/
theorem hasTorsionWidthLE_torsionWidth {U : Module.End R M} (h : ∃ N : ℕ, U.HasTorsionWidthLE N) :
    U.HasTorsionWidthLE U.torsionWidth := Nat.sInf_mem (s := {N : ℕ | U.HasTorsionWidthLE N}) h

/-- Guarded order characterization of `Module.End.torsionWidth`. -/
theorem torsionWidth_le_iff {U : Module.End R M} (h : ∃ N : ℕ, U.HasTorsionWidthLE N) (N : ℕ) :
    U.torsionWidth ≤ N ↔ U.HasTorsionWidthLE N :=
  ⟨fun hle ↦ (hasTorsionWidthLE_torsionWidth h).mono hle, fun hN ↦ Nat.sInf_le hN⟩

/-- Guarded exact value characterization of `Module.End.torsionWidth`. -/
theorem torsionWidth_eq_iff {U : Module.End R M} (h : ∃ N : ℕ, U.HasTorsionWidthLE N) (N : ℕ) :
    U.torsionWidth = N ↔ U.HasTorsionWidthLE N ∧ ∀ m < N, ¬ U.HasTorsionWidthLE m :=
  ⟨fun hEq ↦ ⟨hEq ▸ hasTorsionWidthLE_torsionWidth h, fun _ hm hmW ↦
    hm.not_ge (hEq ▸ Nat.sInf_le hmW)⟩, fun ⟨hN, hmin⟩ ↦ le_antisymm (Nat.sInf_le hN)
    (le_of_not_gt fun hlt ↦ hmin U.torsionWidth hlt (hasTorsionWidthLE_torsionWidth h))⟩

/-- If `U.torsionSubmodule = ⊥`, then `U.torsionWidth = 0`. -/
theorem torsionWidth_eq_zero_of_torsionSubmodule_eq_bot {U : Module.End R M}
    (h : U.torsionSubmodule = ⊥) : U.torsionWidth = 0 :=
  Nat.eq_zero_of_le_zero (Nat.sInf_le ((hasTorsionWidthLE_zero_iff U).mpr h))

/-- A subsingleton module has endomorphism torsion width `0`. -/
@[simp, grind =] theorem torsionWidth_of_subsingleton [Subsingleton M] (U : Module.End R M) :
    U.torsionWidth = 0 := torsionWidth_eq_zero_of_torsionSubmodule_eq_bot (Subsingleton.elim _ _)

/-- `torsionWidth` is invariant under intertwining `R`-linear equivalences. -/
theorem torsionWidth_congr {U₁ : Module.End R M} {U₂ : Module.End R N} (e : M ≃ₗ[R] N)
    (he : U₂ ∘ₗ e.toLinearMap = e.toLinearMap ∘ₗ U₁) : U₁.torsionWidth = U₂.torsionWidth := by
  simp only [torsionWidth]; congr 1; ext k; exact hasTorsionWidthLE_congr e he k

/-- `torsionWidth` is invariant under conjugation by an `R`-linear equivalence. -/
@[simp, grind =] theorem torsionWidth_conjRingEquiv (e : M ≃ₗ[R] N) (U : Module.End R M) :
    torsionWidth (e.conjRingEquiv U) = U.torsionWidth :=
  (torsionWidth_congr e (by ext x; simp)).symm

/-- Guarded binary product law for `Module.End.torsionWidth`. -/
theorem torsionWidth_prodMap {U₁ : Module.End R M} {U₂ : Module.End R N}
    (h₁ : ∃ N : ℕ, U₁.HasTorsionWidthLE N) (h₂ : ∃ N : ℕ, U₂.HasTorsionWidthLE N) :
    torsionWidth (U₁.prodMap U₂) = max U₁.torsionWidth U₂.torsionWidth := by
  obtain ⟨N₁, hN₁⟩ := h₁; obtain ⟨N₂, hN₂⟩ := h₂
  have hprod : ∃ k : ℕ, HasTorsionWidthLE (U₁.prodMap U₂) k := ⟨max N₁ N₂,
    (hasTorsionWidthLE_prodMap_iff U₁ U₂ _).mpr
      ⟨hN₁.mono (le_max_left _ _), hN₂.mono (le_max_right _ _)⟩⟩
  refine le_antisymm ((torsionWidth_le_iff hprod _).mpr ((hasTorsionWidthLE_prodMap_iff _ _ _).mpr
    ⟨(hasTorsionWidthLE_torsionWidth ⟨N₁, hN₁⟩).mono (le_max_left _ _),
      (hasTorsionWidthLE_torsionWidth ⟨N₂, hN₂⟩).mono (le_max_right _ _)⟩))
    (max_le ((torsionWidth_le_iff ⟨N₁, hN₁⟩ _).mpr
        ((hasTorsionWidthLE_prodMap_iff _ _ _).mp (hasTorsionWidthLE_torsionWidth hprod)).1)
      ((torsionWidth_le_iff ⟨N₂, hN₂⟩ _).mpr
        ((hasTorsionWidthLE_prodMap_iff _ _ _).mp (hasTorsionWidthLE_torsionWidth hprod)).2))

/-- Guarded finite indexed product law for `Module.End.torsionWidth`. -/
theorem torsionWidth_piMap {ι : Type*} [Fintype ι] {F : ι → Type*} [∀ i, AddCommMonoid (F i)]
    [∀ i, Module R (F i)] (U : ∀ i, Module.End R (F i))
    (h : ∀ i, ∃ N : ℕ, (U i).HasTorsionWidthLE N) :
    torsionWidth (LinearMap.piMap U : Module.End R (∀ i, F i)) =
      Finset.univ.sup (fun i ↦ (U i).torsionWidth) := by
  choose N hN using h
  have hpi : ∃ k : ℕ, HasTorsionWidthLE (LinearMap.piMap U : Module.End R (∀ i, F i)) k :=
    ⟨Finset.univ.sup N, (hasTorsionWidthLE_piMap_iff U _).mpr fun i ↦
      (hN i).mono (Finset.le_sup (Finset.mem_univ i))⟩
  exact le_antisymm ((torsionWidth_le_iff hpi _).mpr ((hasTorsionWidthLE_piMap_iff U _).mpr fun i ↦
    (hasTorsionWidthLE_torsionWidth ⟨N i, hN i⟩).mono
      (Finset.le_sup (f := fun j ↦ (U j).torsionWidth) (Finset.mem_univ i))))
    (Finset.sup_le fun i _ ↦ (torsionWidth_le_iff ⟨N i, hN i⟩ _).mpr
      ((hasTorsionWidthLE_piMap_iff U _).mp (hasTorsionWidthLE_torsionWidth hpi) i))
end Semiring
end Module.End

/-! ### 2. Polynomial Torsion Width and Explicit Cyclic `Tor` Calculations -/

namespace Polynomial
section CommSemiring
variable {k : Type*} [CommSemiring k]

/-- Over any commutative semiring `k`, `X ^ n * p = 0` iff `p = 0`. -/
@[simp] theorem X_pow_mul_eq_zero_iff (n : ℕ) (p : k[X]) : X ^ n * p = 0 ↔ p = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc, ← ih]
    exact ⟨fun h ↦ by
        ext i; simpa [coeff_X_mul] using congrArg (fun q : k[X] ↦ q.coeff (i + 1)) h,
      fun h ↦ by rw [h, mul_zero]⟩

private lemma lsmul_X_pow_apply {M : Type*} [AddCommMonoid M] [Module k[X] M] (m : ℕ) (x : M) :
    (LinearMap.lsmul k[X] M (X : k[X]) ^ m) x = (X ^ m : k[X]) • x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', _root_.mul_apply_eq_comp, ih, LinearMap.lsmul_apply, ← mul_smul, ← pow_succ']

/-- Multiplication by `X` on `k[X]` has trivial torsion submodule over any `CommSemiring k`. -/
@[simp] theorem torsionSubmodule_lsmul_X :
    Module.End.torsionSubmodule (LinearMap.lsmul k[X] k[X] X) = ⊥ := by
  rw [eq_bot_iff]; intro p hp; obtain ⟨n, hn⟩ := (Module.End.mem_torsionSubmodule_iff _ p).mp hp
  rw [lsmul_X_pow_apply, smul_eq_mul] at hn; exact (X_pow_mul_eq_zero_iff n p).mp hn

/-- Multiplication by `X` on `k[X]` has torsion width `0` over any `CommSemiring k`. -/
theorem torsionWidth_lsmul_X : Module.End.torsionWidth (LinearMap.lsmul k[X] k[X] X) = 0 :=
  Module.End.torsionWidth_eq_zero_of_torsionSubmodule_eq_bot torsionSubmodule_lsmul_X

private lemma lsmul_prodMap_eq {R M₁ M₂ : Type*} [CommSemiring R] [AddCommMonoid M₁] [Module R M₁]
    [AddCommMonoid M₂] [Module R M₂] (a : R) : LinearMap.lsmul R (M₁ × M₂) a =
      (LinearMap.lsmul R M₁ a).prodMap (LinearMap.lsmul R M₂ a) := LinearMap.ext fun _ ↦ rfl

private lemma lsmul_piMap_eq {R ι : Type*} {F : ι → Type*} [CommSemiring R]
    [∀ i, AddCommMonoid (F i)] [∀ i, Module R (F i)] (a : R) :
    LinearMap.lsmul R (∀ i, F i) a = LinearMap.piMap (fun i ↦ LinearMap.lsmul R (F i) a) :=
  LinearMap.ext fun _ ↦ rfl

private lemma hasTorsionWidthLE_lsmul {M₁ M₂ : Type*} [AddCommMonoid M₁] [Module k[X] M₁]
    [AddCommMonoid M₂] [Module k[X] M₂] (a : k[X]) {N : ℕ}
    (h₁ : Module.End.HasTorsionWidthLE (LinearMap.lsmul k[X] M₁ a) N)
    (h₂ : Module.End.HasTorsionWidthLE (LinearMap.lsmul k[X] M₂ a) N) :
    Module.End.HasTorsionWidthLE (LinearMap.lsmul k[X] (M₁ × M₂) a) N := by
  rw [lsmul_prodMap_eq]; exact (Module.End.hasTorsionWidthLE_prodMap_iff _ _ N).mpr ⟨h₁, h₂⟩

private lemma torsionWidth_lsmul_prod {M₁ M₂ : Type*} [AddCommMonoid M₁] [Module k[X] M₁]
    [AddCommMonoid M₂] [Module k[X] M₂] (a : k[X])
    (h₁ : ∃ N, Module.End.HasTorsionWidthLE (LinearMap.lsmul k[X] M₁ a) N)
    (h₂ : ∃ N, Module.End.HasTorsionWidthLE (LinearMap.lsmul k[X] M₂ a) N) :
    Module.End.torsionWidth (LinearMap.lsmul k[X] (M₁ × M₂) a) =
      max (Module.End.torsionWidth (LinearMap.lsmul k[X] M₁ a))
        (Module.End.torsionWidth (LinearMap.lsmul k[X] M₂ a)) := by
  rw [lsmul_prodMap_eq]; exact Module.End.torsionWidth_prodMap h₁ h₂

private lemma hasTorsionWidthLE_lsmul_congr {M₁ M₂ : Type*} [AddCommMonoid M₁] [Module k[X] M₁]
    [AddCommMonoid M₂] [Module k[X] M₂] (e : M₁ ≃ₗ[k[X]] M₂) (a : k[X]) (N : ℕ) :
    Module.End.HasTorsionWidthLE (LinearMap.lsmul k[X] M₁ a) N ↔
      Module.End.HasTorsionWidthLE (LinearMap.lsmul k[X] M₂ a) N :=
  Module.End.hasTorsionWidthLE_congr e (LinearMap.ext fun x ↦ (e.map_smul a x).symm) N

private lemma torsionWidth_lsmul_congr {M₁ M₂ : Type*} [AddCommMonoid M₁] [Module k[X] M₁]
    [AddCommMonoid M₂] [Module k[X] M₂] (e : M₁ ≃ₗ[k[X]] M₂) (a : k[X]) :
    Module.End.torsionWidth (LinearMap.lsmul k[X] M₁ a) =
      Module.End.torsionWidth (LinearMap.lsmul k[X] M₂ a) :=
  Module.End.torsionWidth_congr e (LinearMap.ext fun x ↦ (e.map_smul a x).symm)

end CommSemiring

section CommRing

variable {k : Type*} [CommRing k]

/-- Divisibility characterization of `X ^ m ∣ X ^ n * p` over any commutative ring `k`. -/
theorem X_pow_dvd_X_pow_mul_iff (n m : ℕ) (p : k[X]) :
    X ^ m ∣ X ^ n * p ↔ X ^ (m - min n m) ∣ p := by
  rcases le_total n m with hnm | hmn
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
    rw [min_eq_left (Nat.le_add_right n d), Nat.add_sub_cancel_left]
    exact ⟨fun ⟨r, hr⟩ ↦ ⟨r, sub_eq_zero.mp ((X_pow_mul_eq_zero_iff n (p - X ^ d * r)).mp
      (by rw [mul_sub, sub_eq_zero, hr, pow_add, mul_assoc]))⟩,
      fun ⟨r, hr⟩ ↦ ⟨r, by rw [hr, pow_add, mul_assoc]⟩⟩
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
    rw [min_eq_right (Nat.le_add_right m d), Nat.sub_self, pow_zero]
    exact ⟨fun _ ↦ one_dvd p, fun _ ↦ ⟨X ^ d * p, by rw [pow_add, mul_assoc]⟩⟩

private lemma X_pow_dvd_X_pow_iff [Nontrivial k] {n m : ℕ} : (X ^ n : k[X]) ∣ X ^ m ↔ n ≤ m := by
  refine ⟨fun ⟨q, hq⟩ ↦ ?_, pow_dvd_pow X⟩
  by_contra! hmn; have hcoeff := congrArg (fun p : k[X] ↦ p.coeff m) hq
  rw [coeff_X_pow_self, coeff_X_pow_mul'] at hcoeff; simp [hmn.not_ge] at hcoeff

/-- Multiplication by `X` on `k[X] ⧸ Ideal.span {X ^ n}` has torsion width at most `n`. -/
theorem hasTorsionWidthLE_lsmul_X_quot (n : ℕ) :
    Module.End.HasTorsionWidthLE
      (LinearMap.lsmul k[X] (k[X] ⧸ Ideal.span {(X ^ n : k[X])}) X) n := by
  rw [Module.End.hasTorsionWidthLE_iff]; intro x _
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x; rw [lsmul_X_pow_apply]
  change Ideal.Quotient.mk (Ideal.span {(X ^ n : k[X])}) (X ^ n * p) = 0
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right p _ (Ideal.subset_span rfl))

/-- Over `[Nontrivial k]`, `k[X] ⧸ Ideal.span {X ^ n}` does not have torsion width `m < n`. -/
theorem not_hasTorsionWidthLE_lsmul_X_quot [Nontrivial k] {n m : ℕ} (hmn : m < n) :
    ¬ Module.End.HasTorsionWidthLE
      (LinearMap.lsmul k[X] (k[X] ⧸ Ideal.span {(X ^ n : k[X])}) X) m := by
  intro hm; rw [Module.End.hasTorsionWidthLE_iff] at hm
  have hx := hm 1 ⟨n, by
    rw [lsmul_X_pow_apply]; change Ideal.Quotient.mk (Ideal.span {(X ^ n : k[X])}) (X ^ n * 1) = 0
    rw [mul_one, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span rfl⟩
  rw [lsmul_X_pow_apply] at hx
  change Ideal.Quotient.mk (Ideal.span {(X ^ n : k[X])}) (X ^ m * 1) = 0 at hx
  rw [mul_one, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton,
    X_pow_dvd_X_pow_iff] at hx; omega

/-- Over `[Nontrivial k]`, the torsion width of `X` on `k[X] ⧸ Ideal.span {X ^ n}` equals `n`. -/
theorem torsionWidth_lsmul_X_quot [Nontrivial k] (n : ℕ) :
    Module.End.torsionWidth (LinearMap.lsmul k[X] (k[X] ⧸ Ideal.span {(X ^ n : k[X])}) X) = n :=
  (Module.End.torsionWidth_eq_iff ⟨n, hasTorsionWidthLE_lsmul_X_quot n⟩ n).mpr
    ⟨hasTorsionWidthLE_lsmul_X_quot n, fun _ hm ↦ not_hasTorsionWidthLE_lsmul_X_quot hm⟩

/-- Explicit $\mathrm{Tor}_1$ kernel calculation over $k[X]$: the kernel of multiplication by
$X^n$ on $k[X] / (X^m)$ is $k[X]$-linearly isomorphic to $k[X] / (X^{\min(n, m)})$. -/
noncomputable def cyclicQuotLsmulXPowKerEquiv (n m : ℕ) :
    LinearMap.ker (LinearMap.lsmul k[X] (k[X] ⧸ Ideal.span {(X ^ m : k[X])}) (X ^ n)) ≃ₗ[k[X]]
      (k[X] ⧸ Ideal.span {(X ^ min n m : k[X])}) := by
  let I : Ideal k[X] := Ideal.span {(X ^ m : k[X])}
  let f : k[X] →ₗ[k[X]] LinearMap.ker (LinearMap.lsmul k[X] (k[X] ⧸ I) (X ^ n)) :=
    { toFun := fun q ↦ ⟨Ideal.Quotient.mk I (X ^ (m - min n m) * q), by
        rw [LinearMap.mem_ker, LinearMap.lsmul_apply]
        change Ideal.Quotient.mk I (X ^ n * (X ^ (m - min n m) * q)) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, X_pow_dvd_X_pow_mul_iff]
        exact dvd_mul_right _ _⟩
      map_add' := fun _ _ ↦ Subtype.ext (by simp [mul_add, map_add])
      map_smul' := fun r q ↦ Subtype.ext (by
        change Ideal.Quotient.mk I (X ^ (m - min n m) * (r * q)) =
          Ideal.Quotient.mk I r * Ideal.Quotient.mk I (X ^ (m - min n m) * q)
        rw [← (Ideal.Quotient.mk I).map_mul]; congr 1; ring) }
  have hker : LinearMap.ker f = Ideal.span {(X ^ min n m : k[X])} := by
    ext q; rw [LinearMap.mem_ker, Subtype.ext_iff, Submodule.coe_zero]
    change Ideal.Quotient.mk I (X ^ (m - min n m) * q) = 0 ↔ q ∈ Ideal.span {(X ^ min n m : k[X])}
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, Ideal.mem_span_singleton,
      X_pow_dvd_X_pow_mul_iff, min_eq_left (Nat.sub_le m (min n m)),
      Nat.sub_sub_self (min_le_right n m)]
  have hsurj : Function.Surjective f := by
    rintro ⟨y, hy⟩; obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [LinearMap.mem_ker, LinearMap.lsmul_apply] at hy
    change Ideal.Quotient.mk I (X ^ n * p) = 0 at hy
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, X_pow_dvd_X_pow_mul_iff] at hy
    obtain ⟨q, hq⟩ := hy; exact ⟨q, Subtype.ext (by dsimp [f]; rw [← hq])⟩
  exact (f.quotKerEquivOfSurjective hsurj).symm.trans (Submodule.quotEquivOfEq _ _ hker)

/-- Explicit $\mathrm{Tor}_0$ cokernel calculation over $k[X]$: the cokernel of multiplication by
$X^n$ on $k[X] / (X^m)$ is $k[X]$-linearly isomorphic to $k[X] / (X^{\min(n, m)})$. -/
noncomputable def cyclicQuotLsmulXPowCokernelEquiv (n m : ℕ) :
    ((k[X] ⧸ Ideal.span {(X ^ m : k[X])}) ⧸
      LinearMap.range (LinearMap.lsmul k[X] (k[X] ⧸ Ideal.span {(X ^ m : k[X])}) (X ^ n))) ≃ₗ[k[X]]
      (k[X] ⧸ Ideal.span {(X ^ min n m : k[X])}) := by
  let I : Ideal k[X] := Ideal.span {(X ^ m : k[X])}
  let J : Ideal k[X] := Ideal.span {(X ^ min n m : k[X])}
  let g : (k[X] ⧸ I) →ₗ[k[X]] (k[X] ⧸ J) :=
    Submodule.liftQ I J.mkQ (fun p hp ↦ by
      rw [LinearMap.mem_ker, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; change p ∈ J
      exact Ideal.mem_span_singleton.mpr
        ((pow_dvd_pow X (min_le_right n m)).trans (Ideal.mem_span_singleton.mp hp)))
  have hg_ker : LinearMap.ker g = LinearMap.range (LinearMap.lsmul k[X] (k[X] ⧸ I) (X ^ n)) := by
    ext y; obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [LinearMap.mem_ker]; change J.mkQ p = 0 ↔ _
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; change p ∈ J ↔ _
    rw [Ideal.mem_span_singleton, LinearMap.mem_range]
    refine ⟨fun ⟨q, hq⟩ ↦ ?_, fun ⟨z, hz⟩ ↦ ?_⟩
    · subst hq; rcases le_total n m with hnm | hmn
      · rw [min_eq_left hnm]; exact ⟨Ideal.Quotient.mk I q, rfl⟩
      · rw [min_eq_right hmn]; exact ⟨0, by rw [map_zero, eq_comm,
          Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]; exact dvd_mul_right _ _⟩
    · obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective z
      change Ideal.Quotient.mk I (X ^ n * q) = Ideal.Quotient.mk I p at hz
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hz.symm)
      simpa using dvd_add ((pow_dvd_pow X (min_le_right n m)).trans ⟨r, hr⟩)
        ((pow_dvd_pow X (min_le_left n m)).trans (dvd_mul_right _ q))
  have hg_surj : Function.Surjective g := fun y ↦ by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y; exact ⟨Ideal.Quotient.mk I p, rfl⟩
  exact (Submodule.quotEquivOfEq _ _ hg_ker.symm).trans (g.quotKerEquivOfSurjective hg_surj)

/-- Tensor product of two cyclic truncated polynomial modules over $k[X]$ is $k[X]$-linearly
isomorphic to $k[X] / (X^{\min(n, m)})$. -/
noncomputable def cyclicQuotTensorProductEquiv (n m : ℕ) :
    ((k[X] ⧸ Ideal.span {(X ^ n : k[X])}) ⊗[k[X]]
      (k[X] ⧸ Ideal.span {(X ^ m : k[X])})) ≃ₗ[k[X]]
      (k[X] ⧸ Ideal.span {(X ^ min n m : k[X])}) := by
  let I : Ideal k[X] := Ideal.span {(X ^ n : k[X])}
  let N := k[X] ⧸ Ideal.span {(X ^ m : k[X])}
  have hsmul : (I • (⊤ : Submodule k[X] N)) = LinearMap.range (LinearMap.lsmul k[X] N (X ^ n)) := by
    refine le_antisymm (Submodule.smul_le.mpr fun a ha z _ ↦ ?_) (fun _ ⟨z, h⟩ ↦ ?_)
    · obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp ha
      exact ⟨r • z, by rw [LinearMap.lsmul_apply, ← mul_smul, mul_comm]⟩
    · exact h ▸ Submodule.smul_mem_smul (Ideal.subset_span rfl) Submodule.mem_top
  exact (TensorProduct.quotTensorEquivQuotSMul N I) ≪≫ₗ
    (Submodule.quotEquivOfEq _ _ hsmul) ≪≫ₗ (cyclicQuotLsmulXPowCokernelEquiv n m)

/-- Tensor-product decomposition of two tower-plus-torsion `k[X]`-modules into a free tower `k[X]`,
the individual torsion summands, and the pairwise `Tor_0` cyclic quotients. -/
noncomputable def towerTorsionTensorProductEquiv {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂]
    (a : ι₁ → ℕ) (b : ι₂ → ℕ) :
    ((k[X] × (∀ i : ι₁, k[X] ⧸ Ideal.span {(X ^ a i : k[X])})) ⊗[k[X]]
      (k[X] × (∀ j : ι₂, k[X] ⧸ Ideal.span {(X ^ b j : k[X])}))) ≃ₗ[k[X]]
      (k[X] × ((∀ j : ι₂, k[X] ⧸ Ideal.span {(X ^ b j : k[X])}) ×
        ((∀ i : ι₁, k[X] ⧸ Ideal.span {(X ^ a i : k[X])}) ×
          (∀ i : ι₁, ∀ j : ι₂, k[X] ⧸ Ideal.span {(X ^ min (a i) (b j) : k[X])})))) := by
  classical
  let _ := Fintype.ofFinite ι₁; let _ := Fintype.ofFinite ι₂
  let T₁ := ∀ i : ι₁, k[X] ⧸ Ideal.span {(X ^ a i : k[X])}
  let T₂ := ∀ j : ι₂, k[X] ⧸ Ideal.span {(X ^ b j : k[X])}
  let e_T12 : T₁ ⊗[k[X]] T₂ ≃ₗ[k[X]]
      (∀ i : ι₁, ∀ j : ι₂, k[X] ⧸ Ideal.span {(X ^ min (a i) (b j) : k[X])}) :=
    (TensorProduct.piLeft k[X] T₂ (fun i ↦ k[X] ⧸ Ideal.span {(X ^ a i : k[X])})) ≪≫ₗ
      (LinearEquiv.piCongrRight fun i ↦
        (TensorProduct.piRight k[X] k[X] (k[X] ⧸ Ideal.span {(X ^ a i : k[X])})
          (fun j ↦ k[X] ⧸ Ideal.span {(X ^ b j : k[X])})) ≪≫ₗ
          (LinearEquiv.piCongrRight fun j ↦ cyclicQuotTensorProductEquiv (a i) (b j)))
  exact (TensorProduct.prodLeft k[X] k[X] k[X] T₁ (k[X] × T₂)) ≪≫ₗ
    ((TensorProduct.prodRight k[X] k[X] k[X] k[X] T₂ ≪≫ₗ
        ((TensorProduct.lid k[X] k[X]).prodCongr (TensorProduct.lid k[X] T₂))).prodCongr
      (TensorProduct.prodRight k[X] k[X] T₁ k[X] T₂ ≪≫ₗ
        ((TensorProduct.rid k[X] T₁).prodCongr e_T12))) ≪≫ₗ
    LinearEquiv.prodAssoc k[X] k[X] T₂ _

private lemma hasTorsionWidthLE_lsmul_X_piQuot {ι : Type*} [Fintype ι] (c : ι → ℕ) :
    Module.End.HasTorsionWidthLE
      (LinearMap.lsmul k[X] (∀ i : ι, k[X] ⧸ Ideal.span {(X ^ c i : k[X])}) X)
      (Finset.univ.sup c) := by
  rw [lsmul_piMap_eq]; exact (Module.End.hasTorsionWidthLE_piMap_iff _ _).mpr fun i ↦
    (hasTorsionWidthLE_lsmul_X_quot (c i)).mono (Finset.le_sup (Finset.mem_univ i))

private lemma torsionWidth_lsmul_X_piQuot {ι : Type*} [Fintype ι] [Nontrivial k] (c : ι → ℕ) :
    Module.End.torsionWidth
      (LinearMap.lsmul k[X] (∀ i : ι, k[X] ⧸ Ideal.span {(X ^ c i : k[X])}) X) =
      Finset.univ.sup c := by
  rw [lsmul_piMap_eq,
    Module.End.torsionWidth_piMap _ fun i ↦ ⟨c i, hasTorsionWidthLE_lsmul_X_quot (c i)⟩]
  simp [torsionWidth_lsmul_X_quot]

/-- Torsion width of a tower-plus-torsion `k[X]`-module `k[X] × (∀ i, k[X] ⧸ (X ^ a i))` equals
`Finset.univ.sup a` over any nontrivial commutative ring `k`. -/
theorem torsionWidth_lsmul_X_towerTorsion {ι : Type*} [Fintype ι] [Nontrivial k] (a : ι → ℕ) :
    Module.End.torsionWidth (LinearMap.lsmul k[X]
      (k[X] × (∀ i : ι, k[X] ⧸ Ideal.span {(X ^ a i : k[X])})) X) = Finset.univ.sup a := by
  rw [torsionWidth_lsmul_prod X
      ⟨0, (Module.End.hasTorsionWidthLE_zero_iff _).mpr torsionSubmodule_lsmul_X⟩
      ⟨_, hasTorsionWidthLE_lsmul_X_piQuot a⟩,
    torsionWidth_lsmul_X, torsionWidth_lsmul_X_piQuot a, Nat.zero_max]

private lemma hasTorsionWidthLE_lsmul_X_piPiMin {ι₁ ι₂ : Type*} [Fintype ι₁] (a : ι₁ → ℕ)
    (b : ι₂ → ℕ) :
    Module.End.HasTorsionWidthLE (LinearMap.lsmul k[X]
      (∀ i : ι₁, ∀ j : ι₂, k[X] ⧸ Ideal.span {(X ^ min (a i) (b j) : k[X])}) X)
      (Finset.univ.sup a) := by
  rw [lsmul_piMap_eq]; refine (Module.End.hasTorsionWidthLE_piMap_iff _ _).mpr fun i ↦ ?_
  rw [lsmul_piMap_eq]; exact (Module.End.hasTorsionWidthLE_piMap_iff _ _).mpr fun j ↦
    (hasTorsionWidthLE_lsmul_X_quot _).mono
      (le_trans (min_le_left _ _) (Finset.le_sup (Finset.mem_univ i)))

/-- Connected-sum maximum law (`Tor_0` component): for tower-plus-torsion `k[X]`-modules `M₁`
and `M₂`, the torsion width of `M₁ ⊗[k[X]] M₂` equals `max (torsionWidth M₁) (torsionWidth M₂)`. -/
theorem torsionWidth_lsmul_X_tensorProduct_towerTorsion {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂]
    [Nontrivial k] (a : ι₁ → ℕ) (b : ι₂ → ℕ) :
    let M₁ := k[X] × (∀ i : ι₁, k[X] ⧸ Ideal.span {(X ^ a i : k[X])})
    let M₂ := k[X] × (∀ j : ι₂, k[X] ⧸ Ideal.span {(X ^ b j : k[X])})
    Module.End.torsionWidth (LinearMap.lsmul k[X] (M₁ ⊗[k[X]] M₂) X) =
      max (Module.End.torsionWidth (LinearMap.lsmul k[X] M₁ X))
        (Module.End.torsionWidth (LinearMap.lsmul k[X] M₂ X)) := by
  intro M₁ M₂; let _ := Fintype.ofFinite ι₁; let _ := Fintype.ofFinite ι₂
  have h12 := hasTorsionWidthLE_lsmul_X_piPiMin (k := k) a b
  have h1_12 := hasTorsionWidthLE_lsmul X (hasTorsionWidthLE_lsmul_X_piQuot a) h12
  have h2_1_12 := hasTorsionWidthLE_lsmul X
    ((hasTorsionWidthLE_lsmul_X_piQuot b).mono (le_max_left _ _)) (h1_12.mono (le_max_right _ _))
  rw [torsionWidth_lsmul_congr (towerTorsionTensorProductEquiv (k := k) a b) X,
    torsionWidth_lsmul_prod X
      ⟨0, (Module.End.hasTorsionWidthLE_zero_iff _).mpr torsionSubmodule_lsmul_X⟩ ⟨_, h2_1_12⟩,
    torsionWidth_lsmul_prod X ⟨_, hasTorsionWidthLE_lsmul_X_piQuot b⟩ ⟨_, h1_12⟩,
    torsionWidth_lsmul_prod X ⟨_, hasTorsionWidthLE_lsmul_X_piQuot a⟩ ⟨_, h12⟩,
    torsionWidth_lsmul_X, torsionWidth_lsmul_X_piQuot a, torsionWidth_lsmul_X_piQuot b,
    Nat.zero_max, max_eq_left ((Module.End.torsionWidth_le_iff ⟨_, h12⟩ _).mpr h12), max_comm,
    torsionWidth_lsmul_X_towerTorsion, torsionWidth_lsmul_X_towerTorsion]

/-- Full Künneth / `Tor` connected-sum maximum law: for tower-plus-torsion `k[X]`-modules `M₁`
and `M₂`, `(M₁ ⊗[k[X]] M₂) × Tor₁` has torsion width `max (torsionWidth M₁) (torsionWidth M₂)`. -/
theorem torsionWidth_lsmul_X_kunnethSum_towerTorsion {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂]
    [Nontrivial k] (a : ι₁ → ℕ) (b : ι₂ → ℕ) :
    let M₁ := k[X] × (∀ i : ι₁, k[X] ⧸ Ideal.span {(X ^ a i : k[X])})
    let M₂ := k[X] × (∀ j : ι₂, k[X] ⧸ Ideal.span {(X ^ b j : k[X])})
    let Tor₁ := ∀ i : ι₁, ∀ j : ι₂,
      LinearMap.ker (LinearMap.lsmul k[X] (k[X] ⧸ Ideal.span {(X ^ b j : k[X])}) (X ^ a i))
    Module.End.torsionWidth (LinearMap.lsmul k[X] ((M₁ ⊗[k[X]] M₂) × Tor₁) X) =
      max (Module.End.torsionWidth (LinearMap.lsmul k[X] M₁ X))
        (Module.End.torsionWidth (LinearMap.lsmul k[X] M₂ X)) := by
  intro M₁ M₂ Tor₁; let _ := Fintype.ofFinite ι₁; let _ := Fintype.ofFinite ι₂
  let eTor : Tor₁ ≃ₗ[k[X]]
      (∀ i : ι₁, ∀ j : ι₂, k[X] ⧸ Ideal.span {(X ^ min (a i) (b j) : k[X])}) :=
    LinearEquiv.piCongrRight fun i ↦
      LinearEquiv.piCongrRight fun j ↦ cyclicQuotLsmulXPowKerEquiv (a i) (b j)
  have hTor := (hasTorsionWidthLE_lsmul_congr eTor X _).mpr
    (hasTorsionWidthLE_lsmul_X_piPiMin (k := k) a b)
  have hTen : ∃ N, Module.End.HasTorsionWidthLE (LinearMap.lsmul k[X] (M₁ ⊗[k[X]] M₂) X) N :=
    ⟨max (Finset.univ.sup b) (Finset.univ.sup a),
      (hasTorsionWidthLE_lsmul_congr (towerTorsionTensorProductEquiv (k := k) a b) X _).mpr
        (hasTorsionWidthLE_lsmul X
          (((Module.End.hasTorsionWidthLE_zero_iff _).mpr torsionSubmodule_lsmul_X).mono
            (Nat.zero_le _))
          (hasTorsionWidthLE_lsmul X ((hasTorsionWidthLE_lsmul_X_piQuot b).mono (le_max_left _ _))
            (hasTorsionWidthLE_lsmul X ((hasTorsionWidthLE_lsmul_X_piQuot a).mono
                (le_max_right _ _))
              ((hasTorsionWidthLE_lsmul_X_piPiMin a b).mono (le_max_right _ _)))))⟩
  rw [torsionWidth_lsmul_prod X hTen ⟨_, hTor⟩, torsionWidth_lsmul_X_tensorProduct_towerTorsion,
    torsionWidth_lsmul_X_towerTorsion, torsionWidth_lsmul_X_towerTorsion]
  exact max_eq_left (le_trans ((Module.End.torsionWidth_le_iff ⟨_, hTor⟩ _).mpr hTor)
    (le_max_left _ _))

end CommRing
end Polynomial

/-! ### 3. Graded Torsion Summand Span Bounds and Three-Tower Gysin Width Inequalities -/

namespace Module
section GradeCast

variable {R G : Type*} [Semiring R] (M : G → Type*) [∀ d, AddCommMonoid (M d)] [∀ d, Module R (M d)]

/-- Canonical `R`-linear equivalence transporting between homogeneous pieces along equality. -/
@[expose] def gradeCast {d₁ d₂ : G} (h : d₁ = d₂) : M d₁ ≃ₗ[R] M d₂ :=
  h ▸ LinearEquiv.refl R (M d₁)

/-- `gradeCast` along `rfl` is the identity. -/
@[simp] theorem gradeCast_refl (d : G) (x : M d) :
    gradeCast (R := R) M (rfl : d = d) x = x := rfl

/-- Composition of two `gradeCast` transports equals transport along `h₁.trans h₂`. -/
@[simp] theorem gradeCast_trans {d₁ d₂ d₃ : G} (h₁ : d₁ = d₂) (h₂ : d₂ = d₃) (x : M d₁) :
    gradeCast (R := R) M h₂ (gradeCast (R := R) M h₁ x) =
      gradeCast (R := R) M (h₁.trans h₂) x := by
  subst h₁; subst h₂; rfl

/-- `gradeCast` preserves and reflects zero. -/
theorem gradeCast_eq_zero_iff {d₁ d₂ : G} (h : d₁ = d₂) (x : M d₁) :
    gradeCast (R := R) M h x = 0 ↔ x = 0 := by subst h; rfl

private lemma gradeCast_natural {M₁ M₂ : G → Type*} [∀ d, AddCommMonoid (M₁ d)]
    [∀ d, Module R (M₁ d)] [∀ d, AddCommMonoid (M₂ d)] [∀ d, Module R (M₂ d)]
    (f : ∀ d, M₁ d →ₗ[R] M₂ d) {d₁ d₂ : G} (h : d₁ = d₂) (x : M₁ d₁) :
    gradeCast (R := R) M₂ h (f d₁ x) = f d₂ (gradeCast (R := R) M₁ h x) := by subst h; rfl

end GradeCast

section RatGradedSpan

variable {R : Type*} [Semiring R] (M : ℚ → Type*) [∀ q, AddCommMonoid (M q)] [∀ q, Module R (M q)]

/-- Iterated action of a degree-`(-2)` operator `U : ∀ q : ℚ, M q →ₗ[R] M (q - 2)`. -/
@[expose] def iterNegTwoRat (U : ∀ q : ℚ, M q →ₗ[R] M (q - 2)) (q : ℚ) :
    ∀ m : ℕ, M q →ₗ[R] M (q - 2 * (m : ℚ))
  | 0 => (gradeCast (R := R) M (by ring)).toLinearMap
  | m + 1 => (gradeCast (R := R) M (by push_cast; ring)).toLinearMap ∘ₗ
      U (q - 2 * (m : ℚ)) ∘ₗ iterNegTwoRat U q m

/-- Definitional expansion of `Module.iterNegTwoRat` at `0`. -/
theorem iterNegTwoRat_zero (U : ∀ q : ℚ, M q →ₗ[R] M (q - 2)) (q : ℚ) (x : M q) :
    iterNegTwoRat M U q 0 x = gradeCast (R := R) M (by ring) x := rfl

/-- Definitional expansion of `Module.iterNegTwoRat` at `m + 1`. -/
theorem iterNegTwoRat_succ (U : ∀ q : ℚ, M q →ₗ[R] M (q - 2)) (q : ℚ) (m : ℕ) (x : M q) :
    iterNegTwoRat M U q (m + 1) x =
      gradeCast (R := R) M (by push_cast; ring) (U (q - 2 * (m : ℚ)) (iterNegTwoRat M U q m x)) :=
  rfl

/-- Arithmetic span bound for graded torsion endpoints: `q_top - q_bot = 2 * ((n : ℚ) - 1)`
with `|q_top - q₀| ≤ S` and `|q_bot - q₀| ≤ S` gives `(n : ℚ) ≤ S + 1` and `(n : ℚ) ≤ 2 * S + 2`. -/
theorem rat_torsion_span_le_of_abs_le {q_top q_bot q₀ S : ℚ} {n : ℕ}
    (hdiff : q_top - q_bot = 2 * ((n : ℚ) - 1)) (htop : |q_top - q₀| ≤ S)
    (hbot : |q_bot - q₀| ≤ S) : (n : ℚ) ≤ S + 1 ∧ (n : ℚ) ≤ 2 * S + 2 := by
  have : 0 ≤ S := (abs_nonneg _).trans htop
  have : 2 * ((n : ℚ) - 1) ≤ 2 * S := by
    linarith [le_abs_self (q_top - q₀), neg_le_abs (q_bot - q₀)]
  exact ⟨by linarith, by linarith⟩

/-- Graded torsion summand span bound in a `ℚ`-graded module family in `[q₀ - S, q₀ + S]`. -/
theorem rat_graded_torsion_span_bound (U : ∀ q : ℚ, M q →ₗ[R] M (q - 2))
    {q_top q₀ S : ℚ} {n : ℕ} (hn : 1 ≤ n) {x_top : M q_top}
    (hx_bot : iterNegTwoRat M U q_top (n - 1) x_top ≠ 0)
    (hsupp : ∀ (q : ℚ) (x : M q), x ≠ 0 → |q - q₀| ≤ S) :
    (n : ℚ) ≤ S + 1 ∧ (n : ℚ) ≤ 2 * S + 2 :=
  rat_torsion_span_le_of_abs_le (by rw [Nat.cast_sub hn, Nat.cast_one]; ring)
    (hsupp q_top x_top fun h ↦ hx_bot (by rw [h, map_zero]))
    (hsupp _ (iterNegTwoRat M U q_top (n - 1) x_top) hx_bot)

end RatGradedSpan

section GysinIterates

variable {k : Type*} [Ring k] (M : ℤ → Type*) [∀ d, AddCommGroup (M d)] [∀ d, Module k (M d)]

/-- Iterated action of a degree-`(-s)` map `F : ∀ d : ℤ, M d →ₗ[k] M (d - s)` on `M`. -/
@[expose] def iterShiftInt (s : ℤ) (F : ∀ d : ℤ, M d →ₗ[k] M (d - s)) (d : ℤ) :
    ∀ m : ℕ, M d →ₗ[k] M (d - s * (m : ℤ))
  | 0 => (gradeCast (R := k) M (by ring)).toLinearMap
  | m + 1 => (gradeCast (R := k) M (by push_cast; ring)).toLinearMap ∘ₗ
      F (d - s * (m : ℤ)) ∘ₗ iterShiftInt s F d m

/-- Iterated action of a degree-`(-2)` map `U : ∀ d : ℤ, M d →ₗ[k] M (d - 2)`. -/
@[expose] def iterNegTwoInt (U : ∀ d : ℤ, M d →ₗ[k] M (d - 2)) (d : ℤ) (m : ℕ) :
    M d →ₗ[k] M (d - 2 * ↑m) :=
  iterShiftInt M 2 U d m

/-- Definitional expansion of `Module.iterNegTwoInt` at `0`. -/
theorem iterNegTwoInt_zero (U : ∀ d : ℤ, M d →ₗ[k] M (d - 2)) (d : ℤ) (y : M d) :
    iterNegTwoInt M U d 0 y = gradeCast (R := k) M (by ring) y := rfl

/-- Definitional expansion of `Module.iterNegTwoInt` at `m + 1`. -/
theorem iterNegTwoInt_succ (U : ∀ d : ℤ, M d →ₗ[k] M (d - 2)) (d : ℤ) (m : ℕ) (y : M d) :
    iterNegTwoInt M U d (m + 1) y =
      gradeCast (R := k) M (by push_cast; ring) (U (d - 2 * (m : ℤ)) (iterNegTwoInt M U d m y)) :=
  rfl

/-- Iterated action of a degree-`(-4)` map `V : ∀ d : ℤ, M d →ₗ[k] M (d - 4)`. -/
@[expose] def iterNegFourInt (V : ∀ d : ℤ, M d →ₗ[k] M (d - 4)) (d : ℤ) (m : ℕ) :
    M d →ₗ[k] M (d - 4 * ↑m) :=
  iterShiftInt M 4 V d m

/-- Definitional expansion of `Module.iterNegFourInt` at `0`. -/
theorem iterNegFourInt_zero (V : ∀ d : ℤ, M d →ₗ[k] M (d - 4)) (d : ℤ) (x : M d) :
    iterNegFourInt M V d 0 x = gradeCast (R := k) M (by ring) x := rfl

/-- Definitional expansion of `Module.iterNegFourInt` at `m + 1`. -/
theorem iterNegFourInt_succ (V : ∀ d : ℤ, M d →ₗ[k] M (d - 4)) (d : ℤ) (m : ℕ) (x : M d) :
    iterNegFourInt M V d (m + 1) x =
      gradeCast (R := k) M (by push_cast; ring) (V (d - 4 * (m : ℤ)) (iterNegFourInt M V d m x)) :=
  rfl

/-- Vanishing of `iterNegTwoInt` propagates upward to all `m ≥ t`. -/
theorem iterNegTwoInt_eq_zero_of_le (U : ∀ d : ℤ, M d →ₗ[k] M (d - 2))
    {d : ℤ} {t m : ℕ} (htm : t ≤ m) {y : M d} (hy : iterNegTwoInt M U d t y = 0) :
    iterNegTwoInt M U d m y = 0 := by
  induction m, htm using Nat.le_induction with
  | base => exact hy
  | succ m _ ih => rw [iterNegTwoInt_succ, ih, map_zero, map_zero]

private lemma gradeCast_deg_shift (s : ℤ) (f : ∀ d : ℤ, M d →ₗ[k] M (d - s)) {d₁ d₂ : ℤ}
    (h : d₁ = d₂) (x : M d₁) :
    gradeCast (R := k) M (congrArg (· - s) h) (f d₁ x) = f d₂ (gradeCast (R := k) M h x) := by
  subst h; rfl

private lemma iterNegTwoInt_two_succ (U : ∀ d : ℤ, M d →ₗ[k] M (d - 2)) (d : ℤ) (m : ℕ) (y : M d) :
    iterNegTwoInt M U d (2 * (m + 1)) y =
      gradeCast (R := k) M (by push_cast; ring) (U _ (U _ (iterNegTwoInt M U d (2 * m) y))) := by
  have hcast : ∀ {a b : ℕ} (hab : a = b),
      gradeCast (R := k) M (by subst hab; rfl) (iterNegTwoInt M U d a y) =
        iterNegTwoInt M U d b y := fun hab ↦ by subst hab; rfl
  have h1 : d - 2 * ((2 * m : ℕ) : ℤ) - 2 = d - 2 * ((2 * m + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [← hcast (show (2 * m + 1) + 1 = 2 * (m + 1) by ring), iterNegTwoInt_succ, iterNegTwoInt_succ,
    ← gradeCast_deg_shift M 2 U h1 (U _ (iterNegTwoInt M U d (2 * m) y)),
    gradeCast_trans, gradeCast_trans]

end GysinIterates

section GysinThreeTower

variable {k : Type*} [Ring k] (HS HM : ℤ → Type*) [∀ d, AddCommGroup (HS d)] [∀ d, Module k (HS d)]
  [∀ d, AddCommGroup (HM d)] [∀ d, Module k (HM d)] (Q : ∀ d : ℤ, HS d →ₗ[k] HS (d - 1))
  (V : ∀ d : ℤ, HS d →ₗ[k] HS (d - 4)) (U : ∀ d : ℤ, HM d →ₗ[k] HM (d - 2))
  (π : ∀ d : ℤ, HM d →ₗ[k] HS d)

/-- Intertwining of `2 * m` steps of `U` with `m` steps of `V` along `π`. -/
theorem map_iterNegTwoInt_two_mul
    (hπV : ∀ (d : ℤ) (y : HM d),
      gradeCast (R := k) HS (sub_sub d 2 2) (π ((d - 2) - 2) (U (d - 2) (U d y))) = V d (π d y))
    (d : ℤ) (m : ℕ) (y : HM d) :
    gradeCast (R := k) HS (by push_cast; ring) (π _ (iterNegTwoInt HM U d (2 * m) y)) =
      iterNegFourInt HS V d m (π d y) := by
  induction m with
  | zero => rw [iterNegTwoInt_zero, iterNegFourInt_zero, ← gradeCast_natural π, gradeCast_trans]
  | succ m ih =>
    have h4 : d - 2 * ((2 * m : ℕ) : ℤ) = d - 4 * (m : ℤ) := by push_cast; ring
    have h5 : (d - 2 * ((2 * m : ℕ) : ℤ)) - 2 - 2 = (d - 2 * ((2 * m : ℕ) : ℤ)) - 4 := sub_sub _ 2 2
    have h6 : (d - 4 * (m : ℤ)) - 4 = d - 4 * ((m + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [iterNegTwoInt_two_succ, ← gradeCast_natural π, gradeCast_trans]
    have hpi : ∀ {h : (d - 2 * ((2 * m : ℕ) : ℤ)) - 2 - 2 = d - 4 * ((m + 1 : ℕ) : ℤ)},
        gradeCast (R := k) HS h (π _ (U _ (U _ (iterNegTwoInt HM U d (2 * m) y)))) =
        gradeCast (R := k) HS h6 (gradeCast (R := k) HS (congrArg (· - 4) h4)
          (gradeCast (R := k) HS h5 (π _ (U _ (U _ (iterNegTwoInt HM U d (2 * m) y)))))) := by
      intro h; rw [gradeCast_trans, gradeCast_trans]
    rw [hpi, hπV, gradeCast_deg_shift HS 4 V h4, ih, iterNegFourInt_succ]

/-- Core Gysin tower-truncation lemma modulo a `V`-invariant submodule family `W`. -/
theorem gysin_tower_truncation_mod
    (hπV : ∀ (d : ℤ) (y : HM d),
      gradeCast (R := k) HS (sub_sub d 2 2) (π ((d - 2) - 2) (U (d - 2) (U d y))) = V d (π d y))
    (W : ∀ d : ℤ, Submodule k (HS d)) (hWV : ∀ (d : ℤ) (x : HS d), x ∈ W d → V d x ∈ W (d - 4))
    {d_top : ℤ} {m t : ℕ} (hm : 1 ≤ m) {x_top : HS d_top}
    (hxV : iterNegFourInt HS V d_top (m - 1) x_top ∉ W (d_top - 4 * ((m - 1 : ℕ) : ℤ)))
    (hy : ∃ y : HM d_top, π d_top y - x_top ∈ W d_top ∧ iterNegTwoInt HM U d_top t y = 0) :
    2 * m - 1 ≤ t := by
  have hcast : ∀ {a b : ℤ} (h : a = b) (w : HS a), w ∈ W a → gradeCast (R := k) HS h w ∈ W b :=
    fun h w hw ↦ by subst h; exact hw
  have hWiter (j : ℕ) (z : HS d_top) (hz : z ∈ W d_top) :
      iterNegFourInt HS V d_top j z ∈ W (d_top - 4 * (j : ℤ)) := by
    induction j with
    | zero => rw [iterNegFourInt_zero]; exact hcast _ z hz
    | succ j ih => rw [iterNegFourInt_succ]; exact hcast _ _ (hWV _ _ ih)
  obtain ⟨y, hyW, hyU⟩ := hy; by_contra! hlt
  have hzero := iterNegTwoInt_eq_zero_of_le HM U (by omega : t ≤ 2 * (m - 1)) hyU
  have hVzero : iterNegFourInt HS V d_top (m - 1) (π d_top y) = 0 := by
    rw [← map_iterNegTwoInt_two_mul HS HM V U π hπV d_top (m - 1) y, hzero, map_zero, map_zero]
  have hdiff := hWiter (m - 1) (π d_top y - x_top) hyW
  rw [map_sub, hVzero, zero_sub, neg_mem_iff] at hdiff; exact hxV hdiff

/-- Core Gysin tower-truncation lemma: if `Q d_top x_top = 0`,
`iterNegFourInt HS V d_top (m - 1) x_top ≠ 0` (`1 ≤ m`), and every preimage `y` under `π d_top`
satisfies `iterNegTwoInt HM U d_top t y = 0`, then `2 * m - 1 ≤ t`. -/
theorem gysin_tower_truncation (hQ : ∀ (d : ℤ) (x : HS d), Q d x = 0 → ∃ y : HM d, π d y = x)
    (hπV : ∀ (d : ℤ) (y : HM d),
      gradeCast (R := k) HS (sub_sub d 2 2) (π ((d - 2) - 2) (U (d - 2) (U d y))) = V d (π d y))
    {d_top : ℤ} {m t : ℕ} (hm : 1 ≤ m) {x_top : HS d_top} (hxQ : Q d_top x_top = 0)
    (hxV : iterNegFourInt HS V d_top (m - 1) x_top ≠ 0)
    (hyU : ∀ y : HM d_top, π d_top y = x_top → iterNegTwoInt HM U d_top t y = 0) :
    2 * m - 1 ≤ t := by
  obtain ⟨y, hy⟩ := hQ d_top x_top hxQ
  exact gysin_tower_truncation_mod HS HM V U π hπV (fun _ ↦ ⊥)
    (fun _ _ hx ↦ by rw [Submodule.mem_bot] at hx ⊢; rw [hx, map_zero])
    hm (by rw [Submodule.mem_bot]; exact hxV) ⟨y, by rw [Submodule.mem_bot, hy, sub_self], hyU y hy⟩

/-- Primal three-tower Gysin lower bound: deduces `δ - min δ β ≤ t + 1`, `β - γ ≤ t + 1`, and
`δ - γ ≤ 2 * t + 2` from exactness at `Q`, `V = U²`, `U^t`-torsion below `2 * δ`, and the `β`
and `γ` towers. -/
theorem gysin_three_tower_lower_bound {β γ δ : ℤ} {t : ℕ}
    (hQ : ∀ (d : ℤ) (x : HS d), Q d x = 0 → ∃ y : HM d, π d y = x)
    (hπV : ∀ (d : ℤ) (y : HM d),
      gradeCast (R := k) HS (sub_sub d 2 2) (π ((d - 2) - 2) (U (d - 2) (U d y))) = V d (π d y))
    (W : ∀ d : ℤ, Submodule k (HS d)) (hWV : ∀ (d : ℤ) (x : HS d), x ∈ W d → V d x ∈ W (d - 4))
    (hHM_decomp : ∀ (d : ℤ) (y : HM d), ∃ y_div y_tor : HM d,
      y = y_div + y_tor ∧ π d y_div ∈ W d ∧ iterNegTwoInt HM U d t y_tor = 0)
    (hHM_lt : ∀ (d : ℤ), d < 2 * δ → ∀ y : HM d, iterNegTwoInt HM U d t y = 0)
    (hb_tower : ∀ j : ℕ, 2 * β + 1 + 4 * (j : ℤ) < 2 * δ →
      ∃ x : HS (2 * β + 1 + 4 * (j : ℤ)), Q _ x = 0 ∧ iterNegFourInt HS V _ j x ≠ 0)
    (hc_tower : ∀ j : ℕ, 2 * γ + 2 + 4 * (j : ℤ) ≤ 2 * β →
      ∃ x : HS (2 * γ + 2 + 4 * (j : ℤ)), Q _ x = 0 ∧ iterNegFourInt HS V _ j x ∉ W _) :
    δ - min δ β ≤ (t : ℤ) + 1 ∧ β - γ ≤ (t : ℤ) + 1 ∧ δ - γ ≤ 2 * (t : ℤ) + 2 := by
  -- Step 1: Bound `δ - min δ β ≤ t + 1` via truncation of the `β`-tower below `2 * δ`.
  have hβδ : δ - min δ β ≤ (t : ℤ) + 1 := by
    by_cases hlt : β < δ
    · have hm1 : 1 ≤ ((δ - β).toNat + 1) / 2 := by omega
      have hlt_deg : 2 * β + 1 + 4 * ((((δ - β).toNat + 1) / 2 - 1 : ℕ) : ℤ) < 2 * δ := by omega
      obtain ⟨x, hxQ, hxV⟩ := hb_tower _ hlt_deg
      have := gysin_tower_truncation HS HM Q V U π hQ hπV hm1 hxQ hxV fun y _ ↦ hHM_lt _ hlt_deg y
      rw [min_eq_right hlt.le]; omega
    · rw [min_eq_left (not_lt.mp hlt)]; omega
  -- Step 2: Bound `β - γ ≤ t + 1` via modulo-`W` truncation of the `γ`-tower.
  have hγβ : β - γ ≤ (t : ℤ) + 1 := by
    by_cases hlt : γ < β
    · have hm1 : 1 ≤ ((β - γ).toNat + 1) / 2 := by omega
      have hle_deg : 2 * γ + 2 + 4 * ((((β - γ).toNat + 1) / 2 - 1 : ℕ) : ℤ) ≤ 2 * β := by omega
      obtain ⟨x, hxQ, hxV⟩ := hc_tower _ hle_deg
      obtain ⟨y, hy⟩ := hQ _ x hxQ; obtain ⟨y_div, y_tor, rfl, hdiv, htor⟩ := hHM_decomp _ y
      have hW : π _ y_tor - x ∈ W _ := by
        rwa [show π _ y_tor - x = - π _ y_div by rw [← hy, map_add]; abel, neg_mem_iff]
      have := gysin_tower_truncation_mod HS HM V U π hπV W hWV hm1 hxV ⟨y_tor, hW, htor⟩; omega
    · omega
  -- Step 3: Combine both bounds for `δ - γ ≤ 2 * t + 2`.
  exact ⟨hβδ, hγβ, by have := sub_le_sub_left (min_le_right δ β) δ; linarith⟩

/-- Full $\mathrm{Pin}(2)$-width inequality: combining primal `(β, γ, δ, t)` and
orientation-reversed `(-β, -α, -δ, t)` Gysin systems yields `δ - γ ≤ 2t + 2`,
`α - δ ≤ 2t + 2`, and `α - γ ≤ 4t + 4`. -/
theorem gysin_three_tower_width (HS' HM' : ℤ → Type*) [∀ d, AddCommGroup (HS' d)]
    [∀ d, Module k (HS' d)] [∀ d, AddCommGroup (HM' d)] [∀ d, Module k (HM' d)] {α β γ δ : ℤ}
    {t : ℕ} (hQ : ∀ (d : ℤ) (x : HS d), Q d x = 0 → ∃ y : HM d, π d y = x)
    (hπV : ∀ (d : ℤ) (y : HM d),
      gradeCast (R := k) HS (sub_sub d 2 2) (π ((d - 2) - 2) (U (d - 2) (U d y))) = V d (π d y))
    (W : ∀ d : ℤ, Submodule k (HS d)) (hWV : ∀ (d : ℤ) (x : HS d), x ∈ W d → V d x ∈ W (d - 4))
    (hHM_decomp : ∀ (d : ℤ) (y : HM d), ∃ y_div y_tor : HM d,
      y = y_div + y_tor ∧ π d y_div ∈ W d ∧ iterNegTwoInt HM U d t y_tor = 0)
    (hHM_lt : ∀ (d : ℤ), d < 2 * δ → ∀ y : HM d, iterNegTwoInt HM U d t y = 0)
    (hb_tower : ∀ j : ℕ, 2 * β + 1 + 4 * (j : ℤ) < 2 * δ →
      ∃ x : HS (2 * β + 1 + 4 * (j : ℤ)), Q _ x = 0 ∧ iterNegFourInt HS V _ j x ≠ 0)
    (hc_tower : ∀ j : ℕ, 2 * γ + 2 + 4 * (j : ℤ) ≤ 2 * β →
      ∃ x : HS (2 * γ + 2 + 4 * (j : ℤ)), Q _ x = 0 ∧ iterNegFourInt HS V _ j x ∉ W _)
    (Q' : ∀ d : ℤ, HS' d →ₗ[k] HS' (d - 1)) (V' : ∀ d : ℤ, HS' d →ₗ[k] HS' (d - 4))
    (U' : ∀ d : ℤ, HM' d →ₗ[k] HM' (d - 2)) (π' : ∀ d : ℤ, HM' d →ₗ[k] HS' d)
    (hQ' : ∀ (d : ℤ) (x : HS' d), Q' d x = 0 → ∃ y : HM' d, π' d y = x)
    (hπV' : ∀ (d : ℤ) (y : HM' d),
      gradeCast (R := k) HS' (sub_sub d 2 2) (π' ((d - 2) - 2) (U' (d - 2) (U' d y))) =
        V' d (π' d y))
    (W' : ∀ d : ℤ, Submodule k (HS' d))
    (hWV' : ∀ (d : ℤ) (x : HS' d), x ∈ W' d → V' d x ∈ W' (d - 4))
    (hHM_decomp' : ∀ (d : ℤ) (y : HM' d), ∃ y_div y_tor : HM' d,
      y = y_div + y_tor ∧ π' d y_div ∈ W' d ∧ iterNegTwoInt HM' U' d t y_tor = 0)
    (hHM_lt' : ∀ (d : ℤ), d < 2 * (-δ) → ∀ y : HM' d, iterNegTwoInt HM' U' d t y = 0)
    (hb_tower' : ∀ j : ℕ, 2 * (-β) + 1 + 4 * (j : ℤ) < 2 * (-δ) →
      ∃ x : HS' (2 * (-β) + 1 + 4 * (j : ℤ)), Q' _ x = 0 ∧ iterNegFourInt HS' V' _ j x ≠ 0)
    (hc_tower' : ∀ j : ℕ, 2 * (-α) + 2 + 4 * (j : ℤ) ≤ 2 * (-β) →
      ∃ x : HS' (2 * (-α) + 2 + 4 * (j : ℤ)), Q' _ x = 0 ∧ iterNegFourInt HS' V' _ j x ∉ W' _) :
    δ - γ ≤ 2 * (t : ℤ) + 2 ∧ α - δ ≤ 2 * (t : ℤ) + 2 ∧ α - γ ≤ 4 * (t : ℤ) + 4 := by
  have hp := gysin_three_tower_lower_bound HS HM Q V U π hQ hπV W hWV hHM_decomp hHM_lt
    hb_tower hc_tower
  have hd := gysin_three_tower_lower_bound HS' HM' Q' V' U' π' hQ' hπV' W' hWV' hHM_decomp'
    hHM_lt' hb_tower' hc_tower'
  exact ⟨hp.2.2, by linarith [hd.2.2], by linarith [hp.2.2, hd.2.2]⟩

end GysinThreeTower
end Module

/-! ### 4. Subgroup-Closure Obstruction Theorem -/

namespace AddSubgroup
section ClosureWidth

variable {Θ : Type*} [AddCommGroup Θ] {S : Set Θ} {N : ℕ} (t_inv : Θ → ℕ) (w_inv : Θ → ℤ)

/-- A sub-max, inversion-invariant invariant `t_inv ≤ N` on `S` stays `≤ N` on
`AddSubgroup.closure S`. -/
theorem torsionWidth_mem_closure_le (h0 : t_inv 0 ≤ N) (hneg : ∀ x : Θ, t_inv (-x) = t_inv x)
    (hadd : ∀ x y : Θ, t_inv (x + y) ≤ max (t_inv x) (t_inv y))
    (hS : ∀ z ∈ S, t_inv z ≤ N) {y : Θ} (hy : y ∈ AddSubgroup.closure S) : t_inv y ≤ N := by
  induction hy using AddSubgroup.closure_induction with
  | mem z hz => exact hS z hz
  | zero => exact h0
  | add x z _ _ hx hz => exact (hadd x z).trans (max_le hx hz)
  | neg x _ hx => exact (hneg x).trans_le hx

/-- If `w_inv ≤ 4 * t_inv + 4` and `t_inv ≤ N` on `S`, then `w_inv ≤ 4 * N + 4` on
`AddSubgroup.closure S`. -/
theorem width_mem_closure_le (h0 : t_inv 0 ≤ N) (hneg : ∀ x : Θ, t_inv (-x) = t_inv x)
    (hadd : ∀ x y : Θ, t_inv (x + y) ≤ max (t_inv x) (t_inv y))
    (hw : ∀ x : Θ, w_inv x ≤ 4 * (t_inv x : ℤ) + 4) (hS : ∀ z ∈ S, t_inv z ≤ N)
    {y : Θ} (hy : y ∈ AddSubgroup.closure S) : w_inv y ≤ 4 * (N : ℤ) + 4 := by
  have := Int.ofNat_le.mpr (torsionWidth_mem_closure_le t_inv h0 hneg hadd hS hy)
  linarith [hw y]

/-- Linear-growth subgroup-closure obstruction: `w_inv (Y n) = 2 * n` excludes `Y n` from
`AddSubgroup.closure S` for all `n > 2 * N + 2`. -/
theorem not_mem_closure_of_width_eq_two_mul (h0 : t_inv 0 ≤ N)
    (hneg : ∀ x : Θ, t_inv (-x) = t_inv x)
    (hadd : ∀ x y : Θ, t_inv (x + y) ≤ max (t_inv x) (t_inv y))
    (hw : ∀ x : Θ, w_inv x ≤ 4 * (t_inv x : ℤ) + 4) (hS : ∀ z ∈ S, t_inv z ≤ N)
    (Y : ℕ → Θ) (hY : ∀ n : ℕ, w_inv (Y n) = 2 * (n : ℤ)) {n : ℕ} (hn : 2 * N + 2 < n) :
    Y n ∉ AddSubgroup.closure S := fun hmem ↦ by
  have hle := width_mem_closure_le t_inv w_inv h0 hneg hadd hw hS hmem
  rw [hY n] at hle; omega

end ClosureWidth
end AddSubgroup

/-! ### 5. Concrete `[Nontrivial]` Witnesses over `ZMod 2` -/

namespace Polynomial
/-- Concrete `[Nontrivial]` witness: `(ZMod 2)[X] ⧸ (X ^ 2)` has torsion width `2`. -/
theorem torsionWidth_zmodTwo_quot_two :
    Module.End.torsionWidth
      (LinearMap.lsmul (ZMod 2)[X] ((ZMod 2)[X] ⧸ Ideal.span {(X ^ 2 : (ZMod 2)[X])}) X) = 2 :=
  torsionWidth_lsmul_X_quot 2

/-- Concrete `[Nontrivial]` negative witness: `(ZMod 2)[X] ⧸ (X ^ 2)` does not have width `1`. -/
theorem not_hasTorsionWidthLE_zmodTwo_quot_two_one :
    ¬ Module.End.HasTorsionWidthLE
      (LinearMap.lsmul (ZMod 2)[X] ((ZMod 2)[X] ⧸ Ideal.span {(X ^ 2 : (ZMod 2)[X])}) X) 1 :=
  not_hasTorsionWidthLE_lsmul_X_quot (k := ZMod 2) (n := 2) (m := 1) (by omega)

/-- Concrete `[Nontrivial]` witness: `(ZMod 2)[X] ⧸ (X ^ 3)` has torsion width `3`. -/
theorem torsionWidth_zmodTwo_quot_three :
    Module.End.torsionWidth
      (LinearMap.lsmul (ZMod 2)[X] ((ZMod 2)[X] ⧸ Ideal.span {(X ^ 3 : (ZMod 2)[X])}) X) = 3 :=
  torsionWidth_lsmul_X_quot 3
end Polynomial

namespace Module
private def raySub (d₀ d : ℤ) : Submodule (ZMod 2) (ZMod 2) := if d₀ ≤ d then ⊤ else ⊥

private def rayShift (d₀ s d : ℤ) : raySub d₀ d →ₗ[ZMod 2] raySub d₀ (d - s) where
  toFun x := if h : d₀ ≤ d - s then ⟨x.1, by simp [raySub, h]⟩ else 0
  map_add' _ _ := by by_cases h : d₀ ≤ d - s <;> simp [h]
  map_smul' _ _ := by by_cases h : d₀ ≤ d - s <;> simp [h]

private lemma gradeCast_raySub_val {d₀ a b : ℤ} (h : a = b) (z : raySub d₀ a) :
    (gradeCast (R := ZMod 2) (fun d ↦ ↥(raySub d₀ d)) h z : ZMod 2) = z.1 := by subst h; rfl

private lemma rayShift_two_two (d₀ d : ℤ) (y : raySub d₀ d) :
    gradeCast (R := ZMod 2) (fun x ↦ ↥(raySub d₀ x)) (sub_sub d 2 2)
      (rayShift d₀ 2 (d - 2) (rayShift d₀ 2 d y)) = rayShift d₀ 4 d y := by
  refine Subtype.ext ?_; rw [gradeCast_raySub_val]
  by_cases hd : d₀ ≤ d - 4
  · simp [rayShift, hd, show d₀ ≤ d - 2 by omega, show d₀ ≤ (d - 2) - 2 by omega]
  · simp [rayShift, hd, show ¬ d₀ ≤ (d - 2) - 2 by omega]

private lemma nontrivial_raySub {d₀ d : ℤ} (hd : d₀ ≤ d) : Nontrivial (raySub d₀ d) :=
  ⟨⟨⟨1, by simp [raySub, hd]⟩, ⟨0, by simp [raySub, hd]⟩, by simp⟩⟩

private lemma iterNegFourInt_zero_raySub_ne_zero {d : ℤ} (hd : 0 ≤ d) :
    iterNegFourInt (fun x ↦ ↥(raySub 0 x)) (rayShift 0 4) d 0 ⟨1, by simp [raySub, hd]⟩ ≠ 0 :=
  fun h0 ↦ (one_ne_zero (α := ZMod 2)) (by
    rw [iterNegFourInt_zero] at h0; simpa [gradeCast_raySub_val] using congrArg Subtype.val h0)

/-- Concrete `[Nontrivial]` witness over `ZMod 2` realizing `(α, β, γ, δ, t) = (0, 0, 0, 0, 0)`. -/
theorem zmod_two_gysin_trivial_witness :
    ∃ (H : ℤ → Type) (_ : ∀ d, AddCommGroup (H d)) (_ : ∀ d, Module (ZMod 2) (H d))
      (Q : ∀ d : ℤ, H d →ₗ[ZMod 2] H (d - 1)) (V : ∀ d : ℤ, H d →ₗ[ZMod 2] H (d - 4))
      (U : ∀ d : ℤ, H d →ₗ[ZMod 2] H (d - 2)) (π : ∀ d : ℤ, H d →ₗ[ZMod 2] H d),
      Nontrivial (H 0) ∧ (∀ (d : ℤ) (x : H d), Q d x = 0 → ∃ y : H d, π d y = x) ∧
      (∀ (d : ℤ) (y : H d),
        gradeCast (R := ZMod 2) H (sub_sub d 2 2) (π ((d - 2) - 2) (U (d - 2) (U d y))) =
          V d (π d y)) :=
  ⟨fun d ↦ raySub 0 d, inferInstance, inferInstance, fun _ ↦ 0, rayShift 0 4, rayShift 0 2,
    fun _ ↦ LinearMap.id, nontrivial_raySub le_rfl, fun _ x _ ↦ ⟨x, rfl⟩, rayShift_two_two 0⟩

/-- Concrete `[Nontrivial]` witness over `ZMod 2` realizing `(α, β, γ, δ, t) = (1, 0, -1, 1, 1)`
with both `β < δ` and `γ < β` strictly active in `Module.gysin_three_tower_lower_bound`. -/
theorem zmod_two_gysin_nontrivial_witness :
    ∃ (HS HM : ℤ → Type) (_ : ∀ d, AddCommGroup (HS d)) (_ : ∀ d, Module (ZMod 2) (HS d))
      (_ : ∀ d, AddCommGroup (HM d)) (_ : ∀ d, Module (ZMod 2) (HM d))
      (Q : ∀ d : ℤ, HS d →ₗ[ZMod 2] HS (d - 1)) (V : ∀ d : ℤ, HS d →ₗ[ZMod 2] HS (d - 4))
      (U : ∀ d : ℤ, HM d →ₗ[ZMod 2] HM (d - 2)) (π : ∀ d : ℤ, HM d →ₗ[ZMod 2] HS d),
      Nontrivial (HS 0) ∧ Nontrivial (HS 1) ∧
      (∀ (d : ℤ) (x : HS d), Q d x = 0 → ∃ y : HM d, π d y = x) ∧
      (∀ (d : ℤ) (y : HM d),
        gradeCast (R := ZMod 2) HS (sub_sub d 2 2) (π ((d - 2) - 2) (U (d - 2) (U d y))) =
          V d (π d y)) ∧
      (∀ (d : ℤ), d < 2 * (1 : ℤ) → ∀ y : HM d, iterNegTwoInt HM U d 1 y = 0) ∧
      (∀ j : ℕ, 2 * (0 : ℤ) + 1 + 4 * (j : ℤ) < 2 * (1 : ℤ) →
        ∃ x : HS (2 * (0 : ℤ) + 1 + 4 * (j : ℤ)), Q _ x = 0 ∧ iterNegFourInt HS V _ j x ≠ 0) ∧
      (∀ j : ℕ, 2 * (-1 : ℤ) + 2 + 4 * (j : ℤ) ≤ 2 * (0 : ℤ) →
        ∃ x : HS (2 * (-1 : ℤ) + 2 + 4 * (j : ℤ)), Q _ x = 0 ∧
          iterNegFourInt HS V _ j x ≠ 0) := by
  refine ⟨fun d ↦ raySub 0 d, fun d ↦ raySub 0 d, inferInstance, inferInstance, inferInstance,
    inferInstance, fun _ ↦ 0, rayShift 0 4, rayShift 0 2, fun _ ↦ LinearMap.id,
    nontrivial_raySub le_rfl, nontrivial_raySub (by omega), fun _ x _ ↦ ⟨x, rfl⟩,
    rayShift_two_two 0, fun d hd y ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · rw [iterNegTwoInt_succ, iterNegTwoInt_zero]; refine Subtype.ext ?_; rw [gradeCast_raySub_val]
    simp [rayShift, show ¬ (2 : ℤ) ≤ d by omega]
  · obtain rfl : j = 0 := by omega
    exact ⟨⟨1, by simp [raySub]⟩, rfl, iterNegFourInt_zero_raySub_ne_zero (by omega)⟩
  · obtain rfl : j = 0 := by omega
    exact ⟨⟨1, by simp [raySub]⟩, rfl, iterNegFourInt_zero_raySub_ne_zero (by omega)⟩
end Module
end
