/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Nat.PadicValNat
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Length
public import PaperLib.NumberTheory.Iwasawa.RubinEulerSystem.KolyvaginDerivativeMap

import Mathlib.GroupTheory.Index
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Rubin–Kolyvagin Inductive Selmer Bounding and Annihilation Theorem

This module formalizes the finite-length `ZMod (p ^ k)`-module Selmer/dual-Selmer exact sequence
framework, global-to-local Poitou–Tate reciprocity pairings, Kolyvagin prime-step length and
divisibility-index descent, Rubin's inductive Selmer-order bounding and annihilation theorem, the
rank-`0` vanishing criterion, and the bridge to Kolyvagin derivative classes from
`KolyvaginDerivativeMap` (K. Rubin, *Euler Systems*, Ch. II Thm. 2.2.2 & Ch. V §5.2; B. Mazur and
K. Rubin, *Kolyvagin Systems*, Mem. AMS 799, 2004), unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Finite-length `ZMod (p ^ k)`-modules**: unique maximal ideal `(p)`, simple cardinality `p`,
   `Nat.card M = p ^ modLength p k M`, length annihilation `p ^ modLength p k M • x = 0`,
   submodule classification `J = (p ^ (k - modLength p k J))`, orthogonal-complement divisibility,
   `elemOrder`, maximal-order existence, and Rubin's `p`-divisibility index `divIndex : ℕ∞` with
   `divIndex p k a = multiplicity p a.val` and unit-scaling invariance.
2. **Poitou–Tate reciprocity & prime-step descent**: `LocalGlobalReciprocity`, single-prime
   annihilation under orthogonality away from `ℓ`, `primeStep_descent_of_reciprocity`, and exact
   duality equality `primeStep_descent_exact_eq`.
3. **Rubin's inductive Selmer bounding & annihilation**: `rubin_inductive_selmer_length_le`,
   `rubin_selmer_card_le_pow_divIndex`, `rubin_selmer_annihilation`, and rank-`0` vanishing
   `rubin_selmer_subsingleton_of_divIndex_zero`.
4. **Bridge to `KolyvaginDerivativeMap`**: explicit `ZMod M`-module structure
   `moduleZModModSubmodule`, generator-change invariance
   `EulerNormFamily.divIndex_derivClassMod_changeGen`, and end-to-end Selmer annihilation
   `eulerNormFamily_selmer_annihilation`.
5. **Closed `0`-binder realizations (`p = 3, 5, 7`, lengths `0, 1, 2, 3`, plus end-to-end
   `EulerNormFamily` annihilation and generator-change invariance) and sharp counterexamples**
   (vanishing base class, reciprocity failure, non-injective localization).

## References

* K. Rubin, *Euler Systems*, Annals of Mathematics Studies **147**, Princeton University Press
  (2000), Chapter II Theorem 2.2.2 and Chapter V §5.2, ISBN 978-0-691-05076-8.
* B. Mazur and K. Rubin, *Kolyvagin Systems*, Memoirs of the American Mathematical Society
  **168**, no. 799 (2004), Chapters 4–5, ISBN 0-8218-3512-2.
-/

public noncomputable section

open scoped BigOperators

namespace PaperLib.NumberTheory.Iwasawa.RubinEulerSystem

/-! ### 1. Finite-Length `ZMod (p ^ k)`-Modules: Length, Cardinality, Order, and Index -/

section ZModPrimePowModules

private theorem neZero_prime_pow (p k : ℕ) [Fact p.Prime] : NeZero (p ^ k) :=
  ⟨pow_ne_zero k (Fact.out : p.Prime).ne_zero⟩

private theorem prime_pow_ge_nsmul_eq_zero {p k d : ℕ} {M : Type*} [AddCommGroup M]
    [Module (ZMod (p ^ k)) M] (hkd : k ≤ d) (y : M) : (p ^ d : ℕ) • y = 0 := by
  have hsub : d = (d - k) + k := by omega
  rw [hsub, pow_add, mul_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod (p ^ k)), ZMod.natCast_self,
    zero_smul]

/-- Kernel of `ZMod.castHom : ZMod (p ^ k) →+* ZMod (p ^ e)` for `e ≤ k`. -/
private theorem ker_castHom_prime_pow {p k e : ℕ} [Fact p.Prime] (hek : e ≤ k) :
    RingHom.ker (ZMod.castHom (pow_dvd_pow p hek) (ZMod (p ^ e))) =
      Ideal.span {(p : ZMod (p ^ k)) ^ e} := by
  have : NeZero (p ^ k) := neZero_prime_pow p k
  have : NeZero (p ^ e) := neZero_prime_pow p e
  let φ := ZMod.castHom (pow_dvd_pow p hek) (ZMod (p ^ e))
  ext a; simp only [RingHom.mem_ker, Ideal.mem_span_singleton]
  refine ⟨fun h0 ↦ ?_, fun ⟨q, hq⟩ ↦ by
    rw [hq, map_mul, map_pow, map_natCast, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]⟩
  obtain ⟨q, hq⟩ := (ZMod.natCast_eq_zero_iff a.val (p ^ e)).mp
    (by rw [← map_natCast φ a.val, ZMod.natCast_zmod_val a]; exact h0)
  exact ⟨(q : ZMod (p ^ k)), by rw [← ZMod.natCast_zmod_val a, hq, Nat.cast_mul, Nat.cast_pow]⟩

/-- Characterization of units in `ZMod (p ^ k)` (`1 ≤ k`): `IsUnit a ↔ ¬ p ∣ a.val`. -/
theorem zmodPrimePow_isUnit_iff {p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k) (a : ZMod (p ^ k)) :
    IsUnit a ↔ ¬ p ∣ a.val := by
  have : NeZero (p ^ k) := neZero_prime_pow p k
  have hcast : (a.val : ZMod (p ^ k)) = a := ZMod.natCast_zmod_val a
  conv_lhs => rw [← hcast]
  rw [ZMod.isUnit_iff_coprime, Nat.coprime_pow_right_iff (by omega), Nat.coprime_comm,
    (Fact.out : p.Prime).coprime_iff_not_dvd]

/-- Every non-unit in `ZMod (p ^ k)` (`1 ≤ k`) belongs to the principal ideal `(p)`. -/
theorem zmodPrimePow_mem_span_prime_of_not_isUnit {p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    {a : ZMod (p ^ k)} (ha : ¬ IsUnit a) :
    a ∈ Ideal.span {(p : ZMod (p ^ k))} := by
  have hdvd : p ∣ a.val := by
    by_contra hnd; exact ha ((zmodPrimePow_isUnit_iff hk a).mpr hnd)
  obtain ⟨q, hq⟩ := hdvd
  have : NeZero (p ^ k) := neZero_prime_pow p k
  rw [Ideal.mem_span_singleton]
  exact ⟨(q : ZMod (p ^ k)), by rw [← ZMod.natCast_zmod_val a, hq, Nat.cast_mul]⟩

/-- Every proper ideal of `ZMod (p ^ k)` (`1 ≤ k`) lies inside `Ideal.span {(p : ZMod (p^k))}`. -/
theorem zmodPrimePow_ideal_le_span_prime {p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    {I : Ideal (ZMod (p ^ k))} (hI : I ≠ ⊤) :
    I ≤ Ideal.span {(p : ZMod (p ^ k))} := fun _ ha ↦
  zmodPrimePow_mem_span_prime_of_not_isUnit hk fun hu ↦ hI (I.eq_top_of_isUnit_mem ha hu)

/-- `Ideal.span {(p : ZMod (p ^ k))}` is the unique maximal ideal of `ZMod (p ^ k)` for `1 ≤ k`,
and its quotient has cardinality `p`. -/
theorem zmodPrimePow_span_prime_isMaximal_and_card {p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k) :
    (Ideal.span {(p : ZMod (p ^ k))}).IsMaximal ∧
      Nat.card (ZMod (p ^ k) ⧸ Ideal.span {(p : ZMod (p ^ k))}) = p := by
  have : NeZero (p ^ k) := neZero_prime_pow p k
  have : NeZero (p ^ 1) := neZero_prime_pow p 1
  have hker : RingHom.ker (ZMod.castHom (pow_dvd_pow p hk) (ZMod (p ^ 1))) =
      Ideal.span {(p : ZMod (p ^ k))} := by
    simpa only [pow_one] using ker_castHom_prime_pow (p := p) (k := k) (e := 1) hk
  let e : (ZMod (p ^ k) ⧸ Ideal.span {(p : ZMod (p ^ k))}) ≃+* ZMod (p ^ 1) :=
    (Ideal.quotEquivOfEq hker.symm).trans
      (RingHom.quotientKerEquivOfSurjective (ZMod.ringHom_surjective _))
  have hcard : Nat.card (ZMod (p ^ k) ⧸ Ideal.span {(p : ZMod (p ^ k))}) = p := by
    rw [Nat.card_congr e.toEquiv, Nat.card_zmod, pow_one]
  have hne : Ideal.span {(p : ZMod (p ^ k))} ≠ ⊤ := fun htop ↦ by
    have h1 := Nat.card_eq_one_iff_unique.mpr ⟨Submodule.Quotient.subsingleton_iff.mpr htop, ⟨0⟩⟩
    have hp : 2 ≤ p := (Fact.out : p.Prime).two_le; omega
  exact ⟨⟨hne, fun J hJ ↦ by_contra fun h ↦
    (not_le_of_gt hJ) (zmodPrimePow_ideal_le_span_prime hk h)⟩, hcard⟩

/-- Every simple `ZMod (p ^ k)`-module `S` has `Nat.card S = p` and is annihilated by `p`. -/
theorem isSimpleModule_card_eq_prime {p k : ℕ} [Fact p.Prime] {S : Type*} [AddCommGroup S]
    [Module (ZMod (p ^ k)) S] [IsSimpleModule (ZMod (p ^ k)) S] :
    Nat.card S = p ∧ ∀ x : S, (p : ZMod (p ^ k)) • x = 0 := by
  have hnt : Nontrivial S := IsSimpleModule.nontrivial (ZMod (p ^ k)) S
  have hk : 1 ≤ k := by
    by_contra h0; have hk0 : k = 0 := by omega
    subst hk0; have : Subsingleton (ZMod (p ^ 0)) := by simp only [pow_zero]; infer_instance
    exact (not_subsingleton_iff_nontrivial.mpr hnt) (Module.subsingleton (ZMod (p ^ 0)) S)
  obtain ⟨I, hImax, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp ‹IsSimpleModule (ZMod (p ^ k)) S›
  have hIeq : I = Ideal.span {(p : ZMod (p ^ k))} :=
    hImax.eq_of_le (zmodPrimePow_span_prime_isMaximal_and_card hk).1.ne_top
      (zmodPrimePow_ideal_le_span_prime hk hImax.ne_top)
  refine ⟨by rw [Nat.card_congr e.toEquiv, hIeq]
             exact (zmodPrimePow_span_prime_isMaximal_and_card hk).2, fun y ↦ ?_⟩
  apply e.injective; rw [map_smul, map_zero]
  obtain ⟨r, hr⟩ := I.mkQ_surjective (e y)
  rw [← hr, ← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, hIeq, smul_eq_mul]
  exact Ideal.mul_mem_right r _ (Ideal.subset_span rfl)

/-- Finite `ZMod (p ^ k)`-modules are automatically finite-length. -/
theorem finite_isFiniteLength (p k : ℕ) {M : Type*} [AddCommGroup M] [Module (ZMod (p ^ k)) M]
    [Finite M] : IsFiniteLength (ZMod (p ^ k)) M := by
  have : Finite (Submodule (ZMod (p ^ k)) M) :=
    Finite.of_injective (fun N : Submodule (ZMod (p ^ k)) M ↦ (N : Set M)) SetLike.coe_injective
  rw [isFiniteLength_iff_isNoetherian_isArtinian, isNoetherian_iff]
  exact ⟨Finite.to_wellFoundedGT, Finite.to_wellFoundedLT⟩

/-- **Composition length** `modLength p k M : ℕ` of a `ZMod (p ^ k)`-module `M` (finite for every
finite `M`, matching `Module.length (ZMod (p ^ k)) M : ℕ∞`). -/
@[expose] def modLength (p k : ℕ) (M : Type*) [AddCommGroup M] [Module (ZMod (p ^ k)) M] : ℕ :=
  (Module.length (ZMod (p ^ k)) M).toNat

/-- For any finite `ZMod (p ^ k)`-module `M`, `(modLength p k M : ℕ∞) = Module.length _ M`. -/
theorem modLength_coe_eq (p k : ℕ) (M : Type*) [AddCommGroup M] [Module (ZMod (p ^ k)) M]
    [Finite M] : (modLength p k M : ℕ∞) = Module.length (ZMod (p ^ k)) M :=
  ENat.natCast_toNat (Module.length_ne_top_iff.mpr (finite_isFiniteLength p k))

/-- `modLength p k M = 0 ↔ Subsingleton M` for finite `ZMod (p ^ k)`-modules. -/
theorem modLength_eq_zero_iff (p k : ℕ) (M : Type*) [AddCommGroup M] [Module (ZMod (p ^ k)) M]
    [Finite M] : modLength p k M = 0 ↔ Subsingleton M := by
  rw [← Module.length_eq_zero_iff (R := ZMod (p ^ k)), ← modLength_coe_eq p k M, Nat.cast_eq_zero]

/-- `0 < modLength p k M ↔ Nontrivial M` for finite `ZMod (p ^ k)`-modules. -/
theorem modLength_pos_iff (p k : ℕ) (M : Type*) [AddCommGroup M] [Module (ZMod (p ^ k)) M]
    [Finite M] : 0 < modLength p k M ↔ Nontrivial M := by
  rw [Nat.pos_iff_ne_zero, ne_eq, modLength_eq_zero_iff, not_subsingleton_iff_nontrivial]

/-- Linear equivalences preserve `modLength`. -/
theorem modLength_congr {p k : ℕ} {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module (ZMod (p ^ k)) M] [Module (ZMod (p ^ k)) N] (e : M ≃ₗ[ZMod (p ^ k)] N) :
    modLength p k M = modLength p k N := by simp only [modLength, e.length_eq]

/-- Additivity of `modLength` in short exact sequences of finite `ZMod (p ^ k)`-modules. -/
theorem modLength_eq_add_of_exact {p k : ℕ} {N M P : Type*} [AddCommGroup N] [AddCommGroup M]
    [AddCommGroup P] [Module (ZMod (p ^ k)) N] [Module (ZMod (p ^ k)) M]
    [Module (ZMod (p ^ k)) P] [Finite N] [Finite M] [Finite P]
    (f : N →ₗ[ZMod (p ^ k)] M) (g : M →ₗ[ZMod (p ^ k)] P)
    (hf : Function.Injective f) (hg : Function.Surjective g) (hex : Function.Exact f g) :
    modLength p k M = modLength p k N + modLength p k P := by
  have h := Module.length_eq_add_of_exact f g hf hg hex
  rw [← modLength_coe_eq p k M, ← modLength_coe_eq p k N, ← modLength_coe_eq p k P,
    ← Nat.cast_add] at h
  exact Nat.cast_injective h

/-- Kernel–range length additivity: `modLength M = modLength (ker f) + modLength (range f)`. -/
theorem modLength_eq_add_ker_range {p k : ℕ} {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module (ZMod (p ^ k)) M] [Module (ZMod (p ^ k)) N] [Finite M] (f : M →ₗ[ZMod (p ^ k)] N) :
    modLength p k M = modLength p k (LinearMap.ker f) + modLength p k (LinearMap.range f) := by
  have : Finite (LinearMap.range f) :=
    Finite.of_surjective f.rangeRestrict f.surjective_rangeRestrict
  exact modLength_eq_add_of_exact (LinearMap.ker f).subtype f.rangeRestrict
    (Submodule.subtype_injective _) f.surjective_rangeRestrict
    (LinearMap.exact_iff.mpr (by ext x; simp))

/-- Monotonicity of `modLength` under injective linear maps. -/
theorem modLength_le_of_injective {p k : ℕ} {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module (ZMod (p ^ k)) M] [Module (ZMod (p ^ k)) N] [Finite N]
    (f : M →ₗ[ZMod (p ^ k)] N) (hf : Function.Injective f) :
    modLength p k M ≤ modLength p k N := by
  have : Finite M := Finite.of_injective f hf
  have h := Module.length_le_of_injective f hf
  rw [← modLength_coe_eq p k M, ← modLength_coe_eq p k N] at h
  exact Nat.cast_le.mp h

/-- Monotonicity of `modLength` on submodules: `N₁ ≤ N₂ → modLength N₁ ≤ modLength N₂`. -/
theorem modLength_submodule_le {p k : ℕ} {M : Type*} [AddCommGroup M] [Module (ZMod (p ^ k)) M]
    [Finite M] {N₁ N₂ : Submodule (ZMod (p ^ k)) M} (hle : N₁ ≤ N₂) :
    modLength p k N₁ ≤ modLength p k N₂ :=
  modLength_le_of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

/-- Product additivity: `modLength (M × N) = modLength M + modLength N`. -/
theorem modLength_prod (p k : ℕ) (M N : Type*) [AddCommGroup M] [AddCommGroup N]
    [Module (ZMod (p ^ k)) M] [Module (ZMod (p ^ k)) N] [Finite M] [Finite N] :
    modLength p k (M × N) = modLength p k M + modLength p k N := by
  have h := Module.length_prod (ZMod (p ^ k)) M N
  rw [← modLength_coe_eq p k (M × N), ← modLength_coe_eq p k M, ← modLength_coe_eq p k N,
    ← Nat.cast_add] at h
  exact Nat.cast_injective h

/-- Finite power multiplicativity: `modLength (Fin r → M) = r * modLength M`. -/
theorem modLength_pi_fin (p k r : ℕ) (M : Type*) [AddCommGroup M] [Module (ZMod (p ^ k)) M]
    [Finite M] : modLength p k (Fin r → M) = r * modLength p k M := by
  have h := Module.length_pi_of_fintype (ZMod (p ^ k)) (fun _ : Fin r ↦ M)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  rw [← modLength_coe_eq p k (Fin r → M), ← modLength_coe_eq p k M, ← Nat.cast_mul] at h
  exact Nat.cast_injective h

private theorem exists_submodule_simple_quotient {p k n : ℕ} {M : Type*} [AddCommGroup M]
    [Module (ZMod (p ^ k)) M] [Finite M] (hlen : modLength p k M = n + 1) :
    ∃ N : Submodule (ZMod (p ^ k)) M,
      modLength p k N = n ∧ IsSimpleModule (ZMod (p ^ k)) (M ⧸ N) := by
  obtain ⟨s, hs₁, hs₂⟩ :=
    isFiniteLength_iff_exists_compositionSeries.mp (finite_isFiniteLength p k (M := M))
  have hslen : s.length = n + 1 := by
    have h := Module.length_compositionSeries s hs₁ hs₂
    rw [← modLength_coe_eq p k M, hlen] at h
    exact Nat.cast_injective h
  let prevIdx : Fin (s.length + 1) := ⟨s.length - 1, by omega⟩
  let N : Submodule (ZMod (p ^ k)) M := s prevIdx
  have hcov : N ⋖ (⊤ : Submodule (ZMod (p ^ k)) M) := by
    have hstep := s.step ⟨s.length - 1, by omega⟩
    have hlast : s ⟨s.length - 1 + 1, by omega⟩ = ⊤ :=
      (congrArg s (Fin.ext (by dsimp; omega) : _ = Fin.last s.length)).trans hs₂
    change s prevIdx ⋖ s ⟨s.length - 1 + 1, by omega⟩ at hstep; rwa [hlast] at hstep
  have hsimple : IsSimpleModule (ZMod (p ^ k)) (M ⧸ N) :=
    isSimpleModule_iff_isCoatom.mpr (covBy_top_iff.mp hcov)
  have : Finite (M ⧸ N) := Finite.of_surjective N.mkQ (Submodule.mkQ_surjective N)
  have hqlen : modLength p k (M ⧸ N) = 1 := Nat.cast_injective
    ((modLength_coe_eq p k (M ⧸ N)).trans (Module.length_eq_one_iff.mpr hsimple))
  have hadd := modLength_eq_add_of_exact N.subtype N.mkQ (Submodule.subtype_injective N)
    (Submodule.mkQ_surjective N) (LinearMap.exact_subtype_mkQ N)
  exact ⟨N, by omega, hsimple⟩

/-- **Exact Cardinality–Length Identity**: for any finite `ZMod (p ^ k)`-module `M`,
`Nat.card M = p ^ modLength p k M`. -/
theorem card_eq_prime_pow_modLength {p k : ℕ} [Fact p.Prime] (M : Type*) [AddCommGroup M]
    [Module (ZMod (p ^ k)) M] [Finite M] :
    Nat.card M = p ^ modLength p k M := by
  suffices h : ∀ n : ℕ, ∀ (A : Type _) [AddCommGroup A] [Module (ZMod (p ^ k)) A] [Finite A],
      modLength p k A = n → Nat.card A = p ^ n from h (modLength p k M) M rfl
  intro n; induction n with
  | zero =>
    intro A _ _ _ h0
    rw [pow_zero]; exact Nat.card_eq_one_iff_unique.mpr ⟨(modLength_eq_zero_iff p k A).mp h0, ⟨0⟩⟩
  | succ n ih =>
    intro A _ _ _ hlen
    obtain ⟨N, hNlen, hsimple⟩ := exists_submodule_simple_quotient hlen
    have hlag : Nat.card N * Nat.card (A ⧸ N) = Nat.card A := by
      have hidx := AddSubgroup.card_mul_index N.toAddSubgroup
      rwa [AddSubgroup.index_eq_card] at hidx
    rw [← hlag, ih N hNlen, (isSimpleModule_card_eq_prime (p := p) (k := k)).1, pow_succ]

/-- **Exact Length Annihilation Theorem**: for any finite `ZMod (p ^ k)`-module `M`,
`p ^ (modLength p k M)` annihilates `M`. -/
theorem pow_modLength_smul_eq_zero {p k : ℕ} [Fact p.Prime] {M : Type*} [AddCommGroup M]
    [Module (ZMod (p ^ k)) M] [Finite M] (x : M) :
    (p ^ modLength p k M : ℕ) • x = 0 := by
  suffices h : ∀ n : ℕ, ∀ (A : Type _) [AddCommGroup A] [Module (ZMod (p ^ k)) A] [Finite A],
      modLength p k A = n → ∀ a : A, (p ^ n : ℕ) • a = 0 from
    h (modLength p k M) M rfl x
  intro n; induction n with
  | zero =>
    intro A _ _ _ h0 a; have := (modLength_eq_zero_iff p k A).mp h0; exact Subsingleton.elim _ _
  | succ n ih =>
    intro A _ _ _ hlen a
    obtain ⟨N, hNlen, hsimple⟩ := exists_submodule_simple_quotient hlen
    have hmem : p • a ∈ N := (Submodule.Quotient.mk_eq_zero N).mp (by
      simpa [Nat.cast_smul_eq_nsmul] using
        (isSimpleModule_card_eq_prime (p := p) (k := k)).2 (Submodule.Quotient.mk a : A ⧸ N))
    simpa [pow_succ', mul_nsmul] using congrArg Subtype.val (ih N hNlen ⟨p • a, hmem⟩)

/-- Any power `p ^ B` with `modLength p k M ≤ B` annihilates `M`. -/
theorem pow_smul_eq_zero_of_modLength_le {p k B : ℕ} [Fact p.Prime] {M : Type*} [AddCommGroup M]
    [Module (ZMod (p ^ k)) M] [Finite M] (hB : modLength p k M ≤ B) (x : M) :
    (p ^ B : ℕ) • x = 0 := by
  have hsub : B = (B - modLength p k M) + modLength p k M := by omega
  rw [hsub, pow_add, mul_nsmul, pow_modLength_smul_eq_zero]

/-- `modLength p k (ZMod (p ^ k)) = k`. -/
theorem modLength_zmodPrimePow (p k : ℕ) [Fact p.Prime] :
    modLength p k (ZMod (p ^ k)) = k := by
  have : NeZero (p ^ k) := neZero_prime_pow p k
  exact (Nat.pow_right_injective (Fact.out : p.Prime).two_le (by
    simpa [Nat.card_zmod] using card_eq_prime_pow_modLength (p := p) (k := k) (ZMod (p ^ k)))).symm

/-- For `e ≤ k`, `ZMod (p ^ k) ⧸ Ideal.span {(p : ZMod (p ^ k)) ^ e}` has exact length `e`. -/
theorem modLength_zmodPrimePow_quot_pow {p k e : ℕ} [Fact p.Prime] (hek : e ≤ k) :
    modLength p k (ZMod (p ^ k) ⧸ Ideal.span {(p : ZMod (p ^ k)) ^ e}) = e := by
  have : NeZero (p ^ e) := neZero_prime_pow p e
  let eqv : (ZMod (p ^ k) ⧸ Ideal.span {(p : ZMod (p ^ k)) ^ e}) ≃+* ZMod (p ^ e) :=
    (Ideal.quotEquivOfEq (ker_castHom_prime_pow hek).symm).trans
      (RingHom.quotientKerEquivOfSurjective (ZMod.ringHom_surjective _))
  have hcard := card_eq_prime_pow_modLength (p := p) (k := k)
    (ZMod (p ^ k) ⧸ Ideal.span {(p : ZMod (p ^ k)) ^ e})
  rw [Nat.card_congr eqv.toEquiv, Nat.card_zmod] at hcard
  exact (Nat.pow_right_injective (Fact.out : p.Prime).two_le hcard).symm

/-- For `m ≤ k`, the principal ideal `Ideal.span {(p : ZMod (p ^ k)) ^ m}` has length `k - m`. -/
theorem modLength_ideal_span_prime_pow {p k m : ℕ} [Fact p.Prime] (hmk : m ≤ k) :
    modLength p k (Ideal.span {(p : ZMod (p ^ k)) ^ m}) = k - m := by
  have hadd := modLength_eq_add_of_exact (Ideal.span {(p : ZMod (p ^ k)) ^ m}).subtype
    (Ideal.span {(p : ZMod (p ^ k)) ^ m}).mkQ (Submodule.subtype_injective _)
    (Submodule.mkQ_surjective _) (LinearMap.exact_subtype_mkQ _)
  rw [modLength_zmodPrimePow, modLength_zmodPrimePow_quot_pow hmk] at hadd
  omega

/-- Every nonzero element `a : ZMod (p ^ k)` satisfies `multiplicity p a.val < k` and factors as
`a = (p : ZMod (p ^ k)) ^ (multiplicity p a.val) * u` with `IsUnit u`. -/
theorem zmodPrimePow_eq_prime_pow_mul_unit {p k : ℕ} [Fact p.Prime] {a : ZMod (p ^ k)}
    (ha : a ≠ 0) :
    multiplicity p a.val < k ∧
      ∃ u : ZMod (p ^ k), IsUnit u ∧ a = (p : ZMod (p ^ k)) ^ multiplicity p a.val * u := by
  have : NeZero (p ^ k) := neZero_prime_pow p k
  have hav_ne : a.val ≠ 0 := fun h0 ↦ ha (by rw [← ZMod.natCast_zmod_val a, h0, Nat.cast_zero])
  have hk : 1 ≤ k := by_contra fun h0 ↦ by
    have hk0 : k = 0 := by omega
    subst hk0; have : Subsingleton (ZMod (p ^ 0)) := by simp only [pow_zero]; infer_instance
    exact ha (Subsingleton.elim a 0)
  set m := multiplicity p a.val
  have hlt : m < k := by_contra fun hge ↦ by
    have hdvd := (pow_dvd_pow p (Nat.le_of_not_lt hge)).trans (pow_multiplicity_dvd p a.val)
    have hlt_val : a.val < p ^ k := ZMod.val_lt a
    have hle_val : p ^ k ≤ a.val := Nat.le_of_dvd (Nat.pos_of_ne_zero hav_ne) hdvd; omega
  obtain ⟨q, hq⟩ := pow_multiplicity_dvd p a.val
  have hndvd : ¬ p ∣ q := fun hpq ↦ by
    have hle := (Nat.pow_dvd_iff_le_multiplicity (Fact.out : p.Prime).ne_one hav_ne).mp
      (by rw [hq, pow_succ]; exact mul_dvd_mul_left (p ^ m) hpq); omega
  have hu : IsUnit (q : ZMod (p ^ k)) := by
    rw [ZMod.isUnit_iff_coprime, Nat.coprime_pow_right_iff (by omega), Nat.coprime_comm]
    exact (Fact.out : p.Prime).coprime_iff_not_dvd.mpr hndvd
  exact ⟨hlt, (q : ZMod (p ^ k)), hu,
    by rw [← ZMod.natCast_zmod_val a, hq, Nat.cast_mul, Nat.cast_pow]⟩

/-- **Classification of submodules (ideals) of `ZMod (p ^ k)`**: every submodule `J` equals
`Ideal.span {(p : ZMod (p ^ k)) ^ (k - modLength p k J)}`. -/
theorem ideal_zmodPrimePow_eq_span_pow {p k : ℕ} [Fact p.Prime]
    (J : Submodule (ZMod (p ^ k)) (ZMod (p ^ k))) :
    J = Ideal.span {(p : ZMod (p ^ k)) ^ (k - modLength p k J)} := by
  classical
  have : NeZero (p ^ k) := neZero_prime_pow p k
  by_cases hbot : J = ⊥
  · subst hbot
    rw [(modLength_eq_zero_iff p k (⊥ : Submodule (ZMod (p ^ k)) (ZMod (p ^ k)))).mpr inferInstance,
      Nat.sub_zero, ← Nat.cast_pow, ZMod.natCast_self]; simp
  · have hex : ∃ m : ℕ, ∃ a ∈ J, a ≠ 0 ∧ multiplicity p a.val = m := by
      obtain ⟨a, haJ, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      exact ⟨multiplicity p a.val, a, haJ, ha0, rfl⟩
    let m := Nat.find hex
    obtain ⟨a, haJ, ha0, ham⟩ := Nat.find_spec hex
    obtain ⟨hlt, u, hu, ha_eq⟩ := zmodPrimePow_eq_prime_pow_mul_unit ha0
    rw [ham] at hlt ha_eq
    have hpm_mem : (p : ZMod (p ^ k)) ^ m ∈ J := by
      obtain ⟨uinv, huinv⟩ := hu.exists_right_inv
      have hsmul : uinv • a ∈ J := J.smul_mem uinv haJ
      rwa [ha_eq, smul_eq_mul, mul_comm uinv, mul_assoc, huinv, mul_one] at hsmul
    have hJ_eq : J = Ideal.span {(p : ZMod (p ^ k)) ^ m} :=
      le_antisymm (fun b hb ↦ by
        by_cases hb0 : b = 0
        · rw [hb0]; exact Submodule.zero_mem _
        · have hmb : m ≤ multiplicity p b.val := Nat.find_min' hex ⟨b, hb, hb0, rfl⟩
          obtain ⟨_, v, _, hb_eq⟩ := zmodPrimePow_eq_prime_pow_mul_unit hb0
          exact Ideal.mem_span_singleton.mpr ⟨(p : ZMod (p ^ k)) ^ (multiplicity p b.val - m) * v,
            by rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hmb, ← hb_eq]⟩)
        (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hpm_mem))
    have hlen : modLength p k J = k - m := by rw [hJ_eq, modLength_ideal_span_prime_pow hlt.le]
    rw [show k - modLength p k J = m by omega, hJ_eq]

/-- **Orthogonal-complement divisibility in `ZMod (p ^ k)`**: if `c` kills a submodule
`J ≤ ZMod (p ^ k)` of length `r = modLength p k J`, then `p ^ r ∣ c.val` and `c ∈ (p ^ r)`. -/
theorem dvd_pow_of_mul_submodule_eq_zero {p k : ℕ} [Fact p.Prime]
    {J : Submodule (ZMod (p ^ k)) (ZMod (p ^ k))} {c : ZMod (p ^ k)}
    (hortho : ∀ b ∈ J, c * b = 0) :
    p ^ modLength p k J ∣ c.val ∧ c ∈ Ideal.span {(p : ZMod (p ^ k)) ^ modLength p k J} := by
  have : NeZero (p ^ k) := neZero_prime_pow p k
  set r := modLength p k J
  have hr_le : r ≤ k := by
    have h := modLength_le_of_injective J.subtype (Submodule.subtype_injective J)
    rwa [modLength_zmodPrimePow] at h
  have hmem : (p : ZMod (p ^ k)) ^ (k - r) ∈ J :=
    (ideal_zmodPrimePow_eq_span_pow J).symm ▸ Ideal.subset_span rfl
  have hdvd_mul : p ^ k ∣ c.val * p ^ (k - r) :=
    (ZMod.natCast_eq_zero_iff _ _).mp
      (by rw [Nat.cast_mul, Nat.cast_pow, ZMod.natCast_zmod_val]; exact hortho _ hmem)
  have hpk : p ^ k = p ^ r * p ^ (k - r) := by rw [← pow_add, Nat.add_sub_of_le hr_le]
  obtain ⟨q, hq⟩ := (mul_dvd_mul_iff_right (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)).mp
    (show p ^ r * p ^ (k - r) ∣ c.val * p ^ (k - r) from hpk ▸ hdvd_mul)
  exact ⟨⟨q, hq⟩, Ideal.mem_span_singleton.mpr
    ⟨(q : ZMod (p ^ k)), by rw [← ZMod.natCast_zmod_val c, hq, Nat.cast_mul, Nat.cast_pow]⟩⟩

/-- **Element `p`-order exponent** `elemOrder p k x : ℕ`: length of the cyclic span `R • x`. -/
@[expose] def elemOrder (p k : ℕ) {M : Type*} [AddCommGroup M] [Module (ZMod (p ^ k)) M]
    (x : M) : ℕ := modLength p k (Submodule.span (ZMod (p ^ k)) ({x} : Set M))

private theorem finite_span_singleton (p k : ℕ) [Fact p.Prime] {M : Type*} [AddCommGroup M]
    [Module (ZMod (p ^ k)) M] (x : M) : Finite (Submodule.span (ZMod (p ^ k)) ({x} : Set M)) := by
  have : NeZero (p ^ k) := neZero_prime_pow p k
  let φ := LinearMap.toSpanSingleton (ZMod (p ^ k)) M x
  rw [LinearMap.span_singleton_eq_range (ZMod (p ^ k)) M x]
  exact Finite.of_surjective φ.rangeRestrict φ.surjective_rangeRestrict

/-- `elemOrder p k x = 0 ↔ x = 0`. -/
theorem elemOrder_eq_zero_iff {p k : ℕ} [Fact p.Prime] {M : Type*} [AddCommGroup M]
    [Module (ZMod (p ^ k)) M] (x : M) : elemOrder p k x = 0 ↔ x = 0 := by
  have : Finite (Submodule.span (ZMod (p ^ k)) ({x} : Set M)) := finite_span_singleton p k x
  rw [elemOrder, modLength_eq_zero_iff]
  refine ⟨fun hsub ↦ congrArg Subtype.val
    (Subsingleton.elim (⟨x, Submodule.subset_span rfl⟩ : Submodule.span (ZMod (p ^ k)) {x}) 0),
    fun hx ↦ hx ▸ ⟨fun a b ↦ Subtype.ext (by have ha := a.2; have hb := b.2; simp_all)⟩⟩

/-- `1 ≤ elemOrder p k x ↔ x ≠ 0`. -/
theorem one_le_elemOrder_iff {p k : ℕ} [Fact p.Prime] {M : Type*} [AddCommGroup M]
    [Module (ZMod (p ^ k)) M] (x : M) : 1 ≤ elemOrder p k x ↔ x ≠ 0 := by
  rw [Nat.one_le_iff_ne_zero, ne_eq, elemOrder_eq_zero_iff]

/-- `(p ^ elemOrder p k x : ℕ) • x = 0`. -/
theorem pow_elemOrder_smul_eq_zero {p k : ℕ} [Fact p.Prime] {M : Type*} [AddCommGroup M]
    [Module (ZMod (p ^ k)) M] (x : M) : (p ^ elemOrder p k x : ℕ) • x = 0 := by
  have : Finite (Submodule.span (ZMod (p ^ k)) ({x} : Set M)) := finite_span_singleton p k x
  exact congrArg Subtype.val (pow_modLength_smul_eq_zero (p := p) (k := k)
    (⟨x, Submodule.subset_span rfl⟩ : Submodule.span (ZMod (p ^ k)) ({x} : Set M)))

/-- If `f : M →ₗ N` is injective on `span {x}`, then `elemOrder p k x ≤ modLength (range f)`. -/
theorem elemOrder_le_modLength_range_of_injOn_span {p k : ℕ} {M N : Type*}
    [AddCommGroup M] [AddCommGroup N] [Module (ZMod (p ^ k)) M] [Module (ZMod (p ^ k)) N]
    [Finite M] (f : M →ₗ[ZMod (p ^ k)] N) {x : M}
    (hinj : ∀ r : ZMod (p ^ k), f (r • x) = 0 → r • x = 0) :
    elemOrder p k x ≤ modLength p k (LinearMap.range f) := by
  have : Finite (LinearMap.range f) :=
    Finite.of_surjective f.rangeRestrict f.surjective_rangeRestrict
  refine modLength_le_of_injective
    (f.rangeRestrict.comp (Submodule.span (ZMod (p ^ k)) ({x} : Set M)).subtype) ?_
  rw [injective_iff_map_eq_zero]
  rintro ⟨y, hy⟩ hy0
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hy
  exact Subtype.ext (hinj r (congrArg Subtype.val hy0))

/-- Every nontrivial finite `ZMod (p ^ k)`-module admits a nonzero element of maximal order. -/
theorem exists_max_elemOrder {p k : ℕ} [Fact p.Prime] {M : Type*} [AddCommGroup M]
    [Module (ZMod (p ^ k)) M] [Finite M] [Nontrivial M] :
    ∃ ψ : M, ψ ≠ 0 ∧ ∀ y : M, elemOrder p k y ≤ elemOrder p k ψ := by
  have : Fintype M := Fintype.ofFinite M
  obtain ⟨ψ, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun y : M ↦ elemOrder p k y)
    Finset.univ_nonempty
  obtain ⟨z, hz⟩ := exists_ne (0 : M)
  have hpos : 1 ≤ elemOrder p k ψ :=
    ((one_le_elemOrder_iff z).mpr hz).trans (hmax z (Finset.mem_univ z))
  exact ⟨ψ, (one_le_elemOrder_iff ψ).mp hpos, fun y ↦ hmax y (Finset.mem_univ y)⟩

/-- **Rubin / Mazur–Rubin `p`-divisibility index** `divIndex p k x : ℕ∞`: supremum of `d : ℕ`
such that `p ^ d ∣ x` in `M` (`⊤` when `x = 0`, `< k` when `x ≠ 0`). -/
@[expose] def divIndex (p k : ℕ) {M : Type*} [AddCommGroup M] [Module (ZMod (p ^ k)) M]
    (x : M) : ℕ∞ :=
  sSup {n : ℕ∞ | ∃ d : ℕ, n = (d : ℕ∞) ∧ ∃ y : M, ((p : ZMod (p ^ k)) ^ d) • y = x}

/-- Vanishing classes have infinite divisibility index: `divIndex p k 0 = ⊤`. -/
@[simp] theorem divIndex_zero (p k : ℕ) {M : Type*} [AddCommGroup M] [Module (ZMod (p ^ k)) M] :
    divIndex p k (0 : M) = ⊤ :=
  ENat.eq_top_iff_forall_ge.mpr fun d ↦ le_sSup ⟨d, rfl, 0, smul_zero _⟩

/-- Every nonzero class `x ≠ 0` in a `ZMod (p ^ k)`-module has finite divisibility index `< k`. -/
theorem divIndex_lt_of_ne_zero {p k : ℕ} {M : Type*} [AddCommGroup M] [Module (ZMod (p ^ k)) M]
    {x : M} (hx : x ≠ 0) : divIndex p k x < (k : ℕ∞) := by
  have hk_pos : 1 ≤ k := by
    by_contra h0; have hk0 : k = 0 := by omega
    subst hk0; have : Subsingleton (ZMod (p ^ 0)) := by simp only [pow_zero]; infer_instance
    exact hx (@Subsingleton.elim _ (Module.subsingleton (ZMod (p ^ 0)) M) x 0)
  have hle : divIndex p k x ≤ ((k - 1 : ℕ) : ℕ∞) := sSup_le fun _ ⟨d, h, y, hy⟩ ↦ by
    subst h
    rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul] at hy
    have hdlt : d < k := by
      by_contra hge; exact hx (hy.symm.trans (prime_pow_ge_nsmul_eq_zero (Nat.le_of_not_lt hge) y))
    exact Nat.cast_le.mpr (by omega)
  exact lt_of_le_of_lt hle (Nat.cast_lt.mpr (by omega))

/-- Every nonzero class `x ≠ 0` has finite `divIndex p k x ≠ ⊤` and witnesses
`(p ^ (divIndex p k x).toNat : ℕ) • y = x`. -/
theorem exists_pow_divIndex_smul {p k : ℕ} {M : Type*} [AddCommGroup M] [Module (ZMod (p ^ k)) M]
    {x : M} (hx : x ≠ 0) :
    divIndex p k x ≠ ⊤ ∧ ∃ y : M, (p ^ (divIndex p k x).toNat : ℕ) • y = x := by
  classical
  refine ⟨ne_top_of_lt (divIndex_lt_of_ne_zero hx), ?_⟩
  have hbd : ∀ d : ℕ, (∃ y : M, ((p : ZMod (p ^ k)) ^ d) • y = x) → d < k := fun d ⟨y, hy⟩ ↦ by
    rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul] at hy
    by_contra hge; exact hx (hy.symm.trans (prime_pow_ge_nsmul_eq_zero (Nat.le_of_not_lt hge) y))
  let F : Finset ℕ := (Finset.range k).filter fun d ↦ ∃ y : M, ((p : ZMod (p ^ k)) ^ d) • y = x
  have h0 : ∃ y : M, ((p : ZMod (p ^ k)) ^ 0) • y = x := ⟨x, by simp⟩
  have hFne : F.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hbd 0 h0), h0⟩⟩
  let m := F.max' hFne
  have hm_wit : ∃ y : M, ((p : ZMod (p ^ k)) ^ m) • y = x :=
    (Finset.mem_filter.mp (Finset.max'_mem F hFne)).2
  have hm_eq : divIndex p k x = (m : ℕ∞) := le_antisymm (sSup_le fun _ ⟨d, h, hy⟩ ↦ h ▸
    Nat.cast_le.mpr (Finset.le_max' F d
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hbd d hy), hy⟩))) (le_sSup ⟨m, rfl, hm_wit⟩)
  rw [hm_eq, ENat.toNat_natCast]
  obtain ⟨y, hy⟩ := hm_wit; rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul] at hy; exact ⟨y, hy⟩

/-- Divisibility criterion: if `(p ^ d : ℕ) • y = x`, then `(d : ℕ∞) ≤ divIndex p k x`. -/
theorem le_divIndex_of_pow_smul {p k d : ℕ} {M : Type*} [AddCommGroup M] [Module (ZMod (p ^ k)) M]
    {x y : M} (h : (p ^ d : ℕ) • y = x) : (d : ℕ∞) ≤ divIndex p k x :=
  le_sSup ⟨d, rfl, y, by rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]; exact h⟩

/-- Linear maps never decrease `divIndex`: `divIndex p k x ≤ divIndex p k (f x)`. -/
theorem divIndex_le_map {p k : ℕ} {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module (ZMod (p ^ k)) M] [Module (ZMod (p ^ k)) N] (f : M →ₗ[ZMod (p ^ k)] N) (x : M) :
    divIndex p k x ≤ divIndex p k (f x) :=
  sSup_le fun _ ⟨d, h, y, hy⟩ ↦ h ▸ le_sSup ⟨d, rfl, f y, by rw [← map_smul, hy]⟩

/-- Scaling by a unit `u ∈ (ZMod (p ^ k))ˣ` preserves `divIndex` and `elemOrder`. -/
theorem divIndex_unit_smul {p k : ℕ} {M : Type*} [AddCommGroup M]
    [Module (ZMod (p ^ k)) M] {u : ZMod (p ^ k)} (hu : IsUnit u) (x : M) :
    divIndex p k (u • x) = divIndex p k x ∧ elemOrder p k (u • x) = elemOrder p k x := by
  obtain ⟨uinv, huinv⟩ := hu.exists_left_inv
  have h1 : divIndex p k x ≤ divIndex p k (u • x) :=
    divIndex_le_map (u • (LinearMap.id : M →ₗ[ZMod (p ^ k)] M)) x
  have h2 : divIndex p k (u • x) ≤ divIndex p k x := by
    have h := divIndex_le_map (uinv • (LinearMap.id : M →ₗ[ZMod (p ^ k)] M)) (u • x)
    simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_smul, huinv, one_smul] at h; exact h
  have hspan : Submodule.span (ZMod (p ^ k)) ({u • x} : Set M) =
      Submodule.span (ZMod (p ^ k)) ({x} : Set M) := le_antisymm
    ((Submodule.span_singleton_le_iff_mem _ _).mpr (Submodule.smul_mem _ u
      (Submodule.subset_span rfl)))
    ((Submodule.span_singleton_le_iff_mem _ _).mpr (by
      have hmem := Submodule.smul_mem _ uinv (Submodule.subset_span (R := ZMod (p ^ k))
        (s := ({u • x} : Set M)) rfl)
      rwa [smul_smul, huinv, one_smul] at hmem))
  exact ⟨le_antisymm h2 h1, modLength_congr (LinearEquiv.ofEq _ _ hspan)⟩

/-- **Exact `ZMod (p ^ k)` valuation formula**: for any nonzero `a : ZMod (p ^ k)`,
`divIndex p k a = (multiplicity p a.val : ℕ∞)`. -/
theorem divIndex_zmod_eq_multiplicity {p k : ℕ} [Fact p.Prime] {a : ZMod (p ^ k)} (ha : a ≠ 0) :
    divIndex p k a = (multiplicity p a.val : ℕ∞) := by
  have : NeZero (p ^ k) := neZero_prime_pow p k
  obtain ⟨_, u, _, ha_eq⟩ := zmodPrimePow_eq_prime_pow_mul_unit ha
  refine le_antisymm (sSup_le ?_) ?_
  · rintro _ ⟨d, rfl, y, hy⟩
    rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul] at hy
    have hdvd_cast : ((p ^ d * y.val : ℕ) : ZMod (p ^ k)) = a := by
      simpa [Nat.cast_mul, Nat.cast_pow, ZMod.natCast_zmod_val, Nat.cast_smul_eq_nsmul] using hy
    have hdlt : d < k := by_contra fun hge ↦
      ha (hy.symm.trans (prime_pow_ge_nsmul_eq_zero (Nat.le_of_not_lt hge) y))
    have hpd_dvd : p ^ d ∣ a.val := by
      have hdiv := Nat.div_add_mod (p ^ d * y.val) (p ^ k)
      rw [show (p ^ d * y.val) % p ^ k = a.val from by
        have hv := congrArg ZMod.val hdvd_cast; rwa [ZMod.val_natCast] at hv] at hdiv
      exact (Nat.dvd_add_right ((pow_dvd_pow p hdlt.le).mul_right _)).mp
        (hdiv.symm ▸ dvd_mul_right _ _)
    have hav_ne : a.val ≠ 0 :=
      fun h0 ↦ ha (by rw [← ZMod.natCast_zmod_val a, h0, Nat.cast_zero])
    exact Nat.cast_le.mpr
      ((Nat.pow_dvd_iff_le_multiplicity (Fact.out : p.Prime).ne_one hav_ne).mp hpd_dvd)
  · exact le_divIndex_of_pow_smul (y := u)
      (by rw [← Nat.cast_smul_eq_nsmul (ZMod (p ^ k)), Nat.cast_pow, smul_eq_mul, ← ha_eq])

end ZModPrimePowModules

/-! ### 2. Global-to-Local Poitou–Tate Reciprocity and Prime-Step Descent Lemma -/

section PoitouTatePrimeStep

/-- **Global-to-local Poitou–Tate reciprocity pairing** over a finite set of places `ι`,
relating a global cohomology `ZMod (p ^ k)`-module `H` and dual Selmer `ZMod (p ^ k)`-module `X`
via local restriction maps `loc v : H →ₗ L v`, `dualLoc v : X →ₗ Ldual v`, and bilinear local
Tate pairings `pairing v : L v →ₗ Ldual v →ₗ ZMod (p ^ k)` summing to `0` over `v : ι`. -/
structure LocalGlobalReciprocity (p k : ℕ) {ι : Type*} [Fintype ι]
    (H X : Type*) (L Ldual : ι → Type*)
    [AddCommGroup H] [Module (ZMod (p ^ k)) H]
    [AddCommGroup X] [Module (ZMod (p ^ k)) X]
    [∀ v, AddCommGroup (L v)] [∀ v, Module (ZMod (p ^ k)) (L v)]
    [∀ v, AddCommGroup (Ldual v)] [∀ v, Module (ZMod (p ^ k)) (Ldual v)] where
  /-- Global-to-local restriction map `loc_v : H →ₗ L_v` at each place `v`. -/
  loc : ∀ v : ι, H →ₗ[ZMod (p ^ k)] L v
  /-- Dual-Selmer local restriction map `loc*_v : X →ₗ L*_v` at each place `v`. -/
  dualLoc : ∀ v : ι, X →ₗ[ZMod (p ^ k)] Ldual v
  /-- Local Tate duality bilinear pairing `⟨·, ·⟩_v : L_v × L*_v → ZMod (p ^ k)`. -/
  pairing : ∀ v : ι, L v →ₗ[ZMod (p ^ k)] Ldual v →ₗ[ZMod (p ^ k)] ZMod (p ^ k)
  /-- **Global Poitou–Tate reciprocity law**: `∑ v, ⟨loc_v(κ), loc*_v(φ)⟩_v = 0`. -/
  reciprocity : ∀ (κ : H) (φ : X), ∑ v : ι, pairing v (loc v κ) (dualLoc v φ) = 0

variable {p k : ℕ} {ι : Type*} [Fintype ι] {H X : Type*} {L Ldual : ι → Type*}
  [AddCommGroup H] [Module (ZMod (p ^ k)) H] [AddCommGroup X] [Module (ZMod (p ^ k)) X]
  [∀ v, AddCommGroup (L v)] [∀ v, Module (ZMod (p ^ k)) (L v)]
  [∀ v, AddCommGroup (Ldual v)] [∀ v, Module (ZMod (p ^ k)) (Ldual v)]

/-- **Poitou–Tate single-prime annihilation**: if `κ : H` is locally orthogonal to `φ : X` at
every place `v ≠ ℓ`, then the local pairing at `ℓ` vanishes: `⟨loc_ℓ(κ), loc*_ℓ(φ)⟩_ℓ = 0`. -/
theorem LocalGlobalReciprocity.pairing_at_eq_zero_of_ortho_away
    (P : LocalGlobalReciprocity p k H X L Ldual) {ℓ : ι} {κ : H} {φ : X}
    (hortho : ∀ v : ι, v ≠ ℓ → P.pairing v (P.loc v κ) (P.dualLoc v φ) = 0) :
    P.pairing ℓ (P.loc ℓ κ) (P.dualLoc ℓ φ) = 0 := by
  have hsum := P.reciprocity κ φ
  rwa [Finset.sum_eq_single ℓ (fun v _ hv ↦ hortho v hv)
    (fun h ↦ False.elim (h (Finset.mem_univ ℓ)))] at hsum

/-- **Prime-Step Descent Lemma** (Rubin 2000 Ch. V §5.2; Mazur–Rubin 2004 Thm. 4.5.6):
given `P : LocalGlobalReciprocity` with distinguished Kolyvagin prime `ℓ : ι` where
`L ℓ ≃ₗ ZMod (p ^ k)`, `Ldual ℓ ≃ₗ ZMod (p ^ k)`, and `P.pairing ℓ a b = eL a * eLdual b`:
if `H` is locally orthogonal to `X` away from `ℓ`, `ψ ∈ X` is nonzero on whose cyclic span
`P.dualLoc ℓ` is injective, and `κ' ∈ H` has nonzero localization `s_ℓ = eL (P.loc ℓ κ')`, then
for `X_ℓ = ker (P.dualLoc ℓ)` and `r = modLength p k (range (P.dualLoc ℓ))`:
`modLength X = modLength X_ℓ + r`, `1 ≤ elemOrder ψ ≤ r ≤ multiplicity p s_ℓ.val`, and
`divIndex p k κ' + r ≤ divIndex p k s_ℓ`. -/
theorem primeStep_descent_of_reciprocity [Fact p.Prime] [Finite X]
    (P : LocalGlobalReciprocity p k H X L Ldual) {ℓ : ι}
    (eL : L ℓ ≃ₗ[ZMod (p ^ k)] ZMod (p ^ k))
    (eLdual : Ldual ℓ ≃ₗ[ZMod (p ^ k)] ZMod (p ^ k))
    (hpair : ∀ a b, P.pairing ℓ a b = eL a * eLdual b)
    (hortho_away : ∀ (y : H) (v : ι), v ≠ ℓ → ∀ φ : X,
      P.pairing v (P.loc v y) (P.dualLoc v φ) = 0)
    {ψ : X} (hψ : ψ ≠ 0)
    (hinj : ∀ r : ZMod (p ^ k), P.dualLoc ℓ (r • ψ) = 0 → r • ψ = 0)
    {κ' : H} (hs_ne : eL (P.loc ℓ κ') ≠ 0) :
    let X_ℓ := LinearMap.ker (P.dualLoc ℓ)
    let r := modLength p k (LinearMap.range (P.dualLoc ℓ))
    let s_ℓ := eL (P.loc ℓ κ')
    modLength p k X = modLength p k X_ℓ + r ∧
      1 ≤ elemOrder p k ψ ∧ elemOrder p k ψ ≤ r ∧
      r ≤ multiplicity p s_ℓ.val ∧ divIndex p k κ' + (r : ℕ∞) ≤ divIndex p k s_ℓ := by
  intro X_ℓ r s_ℓ
  have : NeZero (p ^ k) := neZero_prime_pow p k
  have hadd : modLength p k X = modLength p k X_ℓ + r := modLength_eq_add_ker_range (P.dualLoc ℓ)
  have he1 : 1 ≤ elemOrder p k ψ := (one_le_elemOrder_iff ψ).mpr hψ
  have her : elemOrder p k ψ ≤ r := elemOrder_le_modLength_range_of_injOn_span (P.dualLoc ℓ) hinj
  let J : Submodule (ZMod (p ^ k)) (ZMod (p ^ k)) :=
    LinearMap.range (eLdual.toLinearMap.comp (P.dualLoc ℓ))
  have hJlen : modLength p k J = r := by
    have hJe : LinearMap.range (P.dualLoc ℓ) ≃ₗ[ZMod (p ^ k)] J :=
      (eLdual.submoduleMap (LinearMap.range (P.dualLoc ℓ))).trans
        (LinearEquiv.ofEq _ _ (LinearMap.range_comp _ _).symm)
    exact (modLength_congr hJe).symm
  have hmul0 : ∀ (y : H) (b : ZMod (p ^ k)), b ∈ J → eL (P.loc ℓ y) * b = 0 := by
    rintro y _ ⟨φ, rfl⟩
    have h0 := P.pairing_at_eq_zero_of_ortho_away (ℓ := ℓ) (κ := y) (φ := φ)
      (fun v hv ↦ hortho_away y v hv φ)
    simpa [hpair] using h0
  have hdvd_y : ∀ y : H, p ^ r ∣ (eL (P.loc ℓ y)).val := fun y ↦ by
    have h := (dvd_pow_of_mul_submodule_eq_zero (hmul0 y)).1; rwa [hJlen] at h
  have hs_ne' : s_ℓ ≠ 0 := hs_ne
  have hval_s : divIndex p k s_ℓ = (multiplicity p s_ℓ.val : ℕ∞) :=
    divIndex_zmod_eq_multiplicity hs_ne'
  have hs_val_ne : s_ℓ.val ≠ 0 :=
    fun h0 ↦ hs_ne' (by rw [← ZMod.natCast_zmod_val s_ℓ, h0, Nat.cast_zero])
  have hr_le_val : r ≤ multiplicity p s_ℓ.val :=
    (Nat.pow_dvd_iff_le_multiplicity (Fact.out : p.Prime).ne_one hs_val_ne).mp (hdvd_y κ')
  have hκ'_ne : κ' ≠ 0 := fun h0 ↦ hs_ne (by rw [h0, map_zero, map_zero])
  set d := (divIndex p k κ').toNat
  obtain ⟨hfin, y, hy⟩ := exists_pow_divIndex_smul (p := p) (k := k) hκ'_ne
  have hdrop : divIndex p k κ' + (r : ℕ∞) ≤ divIndex p k s_ℓ := by
    rw [← ENat.natCast_toNat hfin, ← Nat.cast_add, hval_s, Nat.cast_le]
    obtain ⟨q, hq⟩ := hdvd_y y
    have hs_eq : s_ℓ = ((p ^ (d + r) * q : ℕ) : ZMod (p ^ k)) := by
      have h1 : s_ℓ = (p ^ d : ℕ) • eL (P.loc ℓ y) := by
        change eL (P.loc ℓ κ') = _; rw [← hy, map_nsmul, map_nsmul]
      rw [h1, ← ZMod.natCast_zmod_val (eL (P.loc ℓ y)), hq, ← Nat.cast_smul_eq_nsmul (ZMod (p ^ k)),
        smul_eq_mul, ← Nat.cast_mul, ← mul_assoc, ← pow_add]
    have hlt_k : d + r < k := by_contra fun hge ↦ hs_ne' (by
      rw [hs_eq, show d + r = (d + r - k) + k by omega, pow_add, mul_assoc, mul_comm (p ^ k),
        ← mul_assoc, Nat.cast_mul, ZMod.natCast_self, mul_zero])
    have hdvd_s : p ^ (d + r) ∣ s_ℓ.val := by
      have hdiv := Nat.div_add_mod (p ^ (d + r) * q) (p ^ k)
      rw [show (p ^ (d + r) * q) % p ^ k = s_ℓ.val from by
        have hv := congrArg ZMod.val hs_eq; rw [ZMod.val_natCast] at hv; exact hv.symm] at hdiv
      exact (Nat.dvd_add_right ((pow_dvd_pow p hlt_k.le).mul_right _)).mp
        (hdiv.symm ▸ dvd_mul_right _ _)
    exact (Nat.pow_dvd_iff_le_multiplicity (Fact.out : p.Prime).ne_one hs_val_ne).mp hdvd_s
  exact ⟨hadd, he1, her, hr_le_val, hdrop⟩

/-- **Exact length-drop equality under exact Poitou–Tate duality**: if `κ'` generates the singular
localization (`range (eL ∘ loc ℓ) = span {s_ℓ}`) and `range (eLdual ∘ dualLoc ℓ)` equals the exact
annihilator `{b | ∀ c ∈ range (eL ∘ loc ℓ), c * b = 0}`, then the dual Selmer length drops by
exact equality `modLength p k X - modLength p k (ker (P.dualLoc ℓ)) = multiplicity p s_ℓ.val`. -/
theorem primeStep_descent_exact_eq [Fact p.Prime] [Finite X]
    (P : LocalGlobalReciprocity p k H X L Ldual) {ℓ : ι}
    (eL : L ℓ ≃ₗ[ZMod (p ^ k)] ZMod (p ^ k))
    (eLdual : Ldual ℓ ≃ₗ[ZMod (p ^ k)] ZMod (p ^ k))
    {κ' : H} (hs_ne : eL (P.loc ℓ κ') ≠ 0)
    (hgen : LinearMap.range (eL.toLinearMap.comp (P.loc ℓ)) = Ideal.span {eL (P.loc ℓ κ')})
    (hexact_ortho : ∀ b : ZMod (p ^ k),
      b ∈ LinearMap.range (eLdual.toLinearMap.comp (P.dualLoc ℓ)) ↔
        ∀ c ∈ LinearMap.range (eL.toLinearMap.comp (P.loc ℓ)), c * b = 0) :
    modLength p k X - modLength p k (LinearMap.ker (P.dualLoc ℓ)) =
      multiplicity p (eL (P.loc ℓ κ')).val := by
  have : NeZero (p ^ k) := neZero_prime_pow p k
  set s_ℓ := eL (P.loc ℓ κ')
  set v := multiplicity p s_ℓ.val
  let J : Submodule (ZMod (p ^ k)) (ZMod (p ^ k)) :=
    LinearMap.range (eLdual.toLinearMap.comp (P.dualLoc ℓ))
  have hadd := modLength_eq_add_ker_range (P.dualLoc ℓ)
  have hJlen : modLength p k J = modLength p k (LinearMap.range (P.dualLoc ℓ)) := by
    have hJe : LinearMap.range (P.dualLoc ℓ) ≃ₗ[ZMod (p ^ k)] J :=
      (eLdual.submoduleMap (LinearMap.range (P.dualLoc ℓ))).trans
        (LinearEquiv.ofEq _ _ (LinearMap.range_comp _ _).symm)
    exact (modLength_congr hJe).symm
  obtain ⟨hlt, u, hu, hs_eq⟩ := zmodPrimePow_eq_prime_pow_mul_unit hs_ne
  have hJ_eq : J = Ideal.span {(p : ZMod (p ^ k)) ^ (k - v)} := by
    ext b
    rw [hexact_ortho, hgen, Ideal.mem_span_singleton]
    constructor
    · intro hb
      have h0 : s_ℓ * b = 0 := hb s_ℓ (Ideal.subset_span rfl)
      obtain ⟨uinv, huinv⟩ := hu.exists_right_inv
      have hp0 : (p : ZMod (p ^ k)) ^ v * b = 0 := by
        have hmul := congrArg (uinv * ·) h0; simp only [mul_zero] at hmul
        calc (p : ZMod (p ^ k)) ^ v * b = (uinv * u) * ((p : ZMod (p ^ k)) ^ v * b) := by
              rw [mul_comm uinv u, huinv, one_mul]
          _ = uinv * (s_ℓ * b) := by rw [hs_eq]; ring
          _ = 0 := hmul
      have hdvd_mul : p ^ k ∣ p ^ v * b.val := (ZMod.natCast_eq_zero_iff _ _).mp
        (by rw [Nat.cast_mul, Nat.cast_pow, ZMod.natCast_zmod_val]; exact hp0)
      have hpk : p ^ k = p ^ v * p ^ (k - v) := by rw [← pow_add, Nat.add_sub_of_le hlt.le]
      obtain ⟨q, hq⟩ := (mul_dvd_mul_iff_left (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)).mp
        (show p ^ v * p ^ (k - v) ∣ p ^ v * b.val from hpk ▸ hdvd_mul)
      exact ⟨(q : ZMod (p ^ k)),
        by rw [← ZMod.natCast_zmod_val b, hq, Nat.cast_mul, Nat.cast_pow]⟩
    · rintro ⟨q, rfl⟩ c hc
      obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton.mp hc
      have hpow : (p : ZMod (p ^ k)) ^ v * (p : ZMod (p ^ k)) ^ (k - v) =
          (p : ZMod (p ^ k)) ^ k := by rw [← pow_add, Nat.add_sub_of_le hlt.le]
      calc s_ℓ * t * ((p : ZMod (p ^ k)) ^ (k - v) * q)
          = ((p : ZMod (p ^ k)) ^ v * (p : ZMod (p ^ k)) ^ (k - v)) * (u * t * q) := by
            rw [hs_eq]; ring
        _ = (p : ZMod (p ^ k)) ^ k * (u * t * q) := by rw [hpow]
        _ = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self, zero_mul]
  have hlenJ : modLength p k J = v := by
    rw [hJ_eq, modLength_ideal_span_prime_pow (Nat.sub_le k _)]; omega
  omega

end PoitouTatePrimeStep

/-! ### 3. Rubin's Inductive Selmer-Order Bounding and Annihilation Theorem -/

section RubinInductiveBound

/-- **Rubin's Inductive Selmer Length Bounding Theorem** (Rubin 2000 Ch. II Thm. 2.2.2 &
Ch. V §5.2; Mazur–Rubin 2004 Thm. 5.2.2):
for a finite `ZMod (p ^ k)`-module `X` (dual Selmer), conductor family `SelDual n ≤ X` with
`SelDual n₀ = ⊤`, global cohomology `ZMod (p ^ k)`-modules `H n` with Kolyvagin classes
`κ n : H n`, if at every conductor `n` with nontrivial `SelDual n`, maximal-order element
`ψ ∈ SelDual n`, and nonzero `κ n`, there exists an auxiliary-prime step `n'` with a finite-place
`LocalGlobalReciprocity` pairing orthogonal away from place `0`, strict dual Selmer
`SelDual n' = (ker (dualLoc 0)).map (SelDual n).subtype`, `dualLoc 0` injective on `span {ψ}`,
and finite-singular comparison `divIndex (loc 0 (κ n')) ≤ divIndex (κ n)` (with
`loc 0 (κ n') ≠ 0`), then whenever `κ n₀ ≠ 0`:
`Module.length (ZMod (p ^ k)) X ≤ divIndex p k (κ n₀)` and
`modLength p k X ≤ (divIndex p k (κ n₀)).toNat`. -/
theorem rubin_inductive_selmer_length_le {p k : ℕ} [Fact p.Prime] {Idx : Type*}
    {X : Type*} [AddCommGroup X] [Module (ZMod (p ^ k)) X] [Finite X]
    (SelDual : Idx → Submodule (ZMod (p ^ k)) X)
    (H : Idx → Type*) [∀ n, AddCommGroup (H n)] [∀ n, Module (ZMod (p ^ k)) (H n)]
    (κ : ∀ n, H n) (n₀ : Idx) (htop : SelDual n₀ = ⊤) (hκ₀ : κ n₀ ≠ 0)
    (hstep : ∀ (n : Idx), Nontrivial (SelDual n) → ∀ (ψ : SelDual n),
      ψ ≠ 0 → (∀ y : SelDual n, elemOrder p k y ≤ elemOrder p k ψ) → κ n ≠ 0 →
      ∃ (n' : Idx) (m : ℕ)
        (P : LocalGlobalReciprocity p k (H n') (SelDual n)
          (fun _ : Fin (m + 1) ↦ ZMod (p ^ k)) (fun _ : Fin (m + 1) ↦ ZMod (p ^ k))),
        (∀ a b, P.pairing 0 a b = a * b) ∧
        (∀ (y : H n') (v : Fin (m + 1)), v ≠ 0 → ∀ φ : SelDual n,
          P.pairing v (P.loc v y) (P.dualLoc v φ) = 0) ∧
        SelDual n' = (LinearMap.ker (P.dualLoc 0)).map (SelDual n).subtype ∧
        (∀ r : ZMod (p ^ k), P.dualLoc 0 (r • ψ) = 0 → r • ψ = 0) ∧
        P.loc 0 (κ n') ≠ 0 ∧
        divIndex p k (P.loc 0 (κ n')) ≤ divIndex p k (κ n)) :
    Module.length (ZMod (p ^ k)) X ≤ divIndex p k (κ n₀) ∧
      modLength p k X ≤ (divIndex p k (κ n₀)).toNat := by
  have hmain : ∀ L : ℕ, ∀ n : Idx, modLength p k (SelDual n) = L → κ n ≠ 0 →
      modLength p k (SelDual n) ≤ (divIndex p k (κ n)).toNat := by
    intro L; induction L using Nat.strong_induction_on with
    | ind L ih =>
      intro n hL hκn
      rcases Nat.eq_zero_or_pos L with rfl | hLpos
      · omega
      · have hnt : Nontrivial (SelDual n) := (modLength_pos_iff p k (SelDual n)).mp (hL ▸ hLpos)
        obtain ⟨ψ, hψ_ne, hψ_max⟩ := exists_max_elemOrder (p := p) (k := k) (M := SelDual n)
        obtain ⟨n', m, P, hpair, hortho, hker_eq, hinj, hs_ne, hfs⟩ :=
          hstep n hnt ψ hψ_ne hψ_max hκn
        obtain ⟨hadd, he1, her, _, hdrop⟩ := primeStep_descent_of_reciprocity P
          (LinearEquiv.refl _ _) (LinearEquiv.refl _ _) hpair hortho hψ_ne hinj hs_ne
        set r := modLength p k (LinearMap.range (P.dualLoc 0))
        have hker_len : modLength p k (SelDual n') = modLength p k (LinearMap.ker (P.dualLoc 0)) :=
          (modLength_congr (LinearEquiv.ofEq _ _ hker_eq)).trans (modLength_congr
            ((LinearEquiv.ofInjective
              (((SelDual n).subtype).comp (LinearMap.ker (P.dualLoc 0)).subtype)
              ((Submodule.subtype_injective _).comp (Submodule.subtype_injective _))).trans
              (LinearEquiv.ofEq _ _ (by ext x; simp [LinearMap.mem_range,
                Submodule.mem_map])))).symm
        have hκn'_ne : κ n' ≠ 0 := fun h0 ↦ hs_ne (by rw [h0, map_zero])
        have hIH := ih (modLength p k (SelDual n')) (by omega) n' rfl hκn'_ne
        have hdrop_nat : (divIndex p k (κ n')).toNat + r ≤ (divIndex p k (κ n)).toNat := by
          have hchain : divIndex p k (κ n') + (r : ℕ∞) ≤ divIndex p k (κ n) := hdrop.trans hfs
          rw [← ENat.natCast_toNat (exists_pow_divIndex_smul (p := p) (k := k) hκn'_ne).1,
            ← ENat.natCast_toNat (exists_pow_divIndex_smul (p := p) (k := k) hκn).1,
            ← Nat.cast_add] at hchain
          exact Nat.cast_le.mp hchain
        omega
  have hbound : modLength p k X ≤ (divIndex p k (κ n₀)).toNat := by
    have htop_eq : modLength p k (SelDual n₀) = modLength p k X := by
      rw [htop]; exact modLength_congr (Submodule.topEquiv (R := ZMod (p ^ k)) (M := X))
    exact htop_eq ▸ hmain (modLength p k (SelDual n₀)) n₀ rfl hκ₀
  refine ⟨?_, hbound⟩
  rw [← modLength_coe_eq p k X,
    ← ENat.natCast_toNat (exists_pow_divIndex_smul (p := p) (k := k) hκ₀).1]
  exact Nat.cast_le.mpr hbound

/-- **Rubin's Selmer Order Bound**: if `modLength p k X ≤ I`, then `Nat.card X ≤ p ^ I`. -/
theorem rubin_selmer_card_le_pow_divIndex {p k : ℕ} [Fact p.Prime] {X : Type*} [AddCommGroup X]
    [Module (ZMod (p ^ k)) X] [Finite X] {I : ℕ} (hlen : modLength p k X ≤ I) :
    Nat.card X ≤ p ^ I := by
  rw [card_eq_prime_pow_modLength (p := p) (k := k) X]
  exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos hlen

/-- **Rubin's Selmer Annihilation Theorem**: if `modLength p k X ≤ I`, then `p ^ I` kills `X`. -/
theorem rubin_selmer_annihilation {p k : ℕ} [Fact p.Prime] {X : Type*} [AddCommGroup X]
    [Module (ZMod (p ^ k)) X] [Finite X] {I : ℕ} (hlen : modLength p k X ≤ I) (φ : X) :
    (p ^ I : ℕ) • φ = 0 :=
  pow_smul_eq_zero_of_modLength_le hlen φ

/-- **Rank-`0` Finiteness / Vanishing Criterion**: if `modLength p k X ≤ 0` (in particular, when
`divIndex p k (κ n₀) = 0`), then `X = 0` (`Subsingleton X` and `Nat.card X = 1`). -/
theorem rubin_selmer_subsingleton_of_divIndex_zero {p k : ℕ} [Fact p.Prime] {X : Type*}
    [AddCommGroup X] [Module (ZMod (p ^ k)) X] [Finite X] (hlen : modLength p k X ≤ 0) :
    Subsingleton X ∧ Nat.card X = 1 :=
  let h0 := Nat.eq_zero_of_le_zero hlen
  ⟨(modLength_eq_zero_iff p k X).mp h0,
    by rw [card_eq_prime_pow_modLength (p := p) (k := k) X, h0, pow_zero]⟩

end RubinInductiveBound

/-! ### 4. Bridge to `KolyvaginDerivativeMap`: Mod-`p ^ k` Quotients & Generator Covariance -/

section EulerFamilyBridge

private theorem natCast_mod_smul_modSubmodule {R A : Type*} [CommRing R] [AddCommGroup A]
    [Module R A] (M n : ℕ) (q : A ⧸ modSubmodule R M A) :
    (n : R) • q = ((n % M : ℕ) : R) • q := by
  conv_lhs => rw [← Nat.div_add_mod n M]
  rw [Nat.cast_add, add_smul, Nat.cast_mul, mul_smul, natCast_smul_modSubmodule_eq_zero, zero_add]

/-- Canonical `ZMod M`-module structure on the quotient `A ⧸ modSubmodule R M A` from
`KolyvaginDerivativeMap`, defined by `z • q = (z.val : R) • q`. Exposed as an explicit `def`
(not a global `instance`) to avoid a non-defeq typeclass diamond with `Submodule.Quotient.module`
when `R` is already a `ZMod M`-algebra (such as `ZMod M` or `MonoidAlgebra (ZMod M) G`). -/
@[expose, instance_reducible] def moduleZModModSubmodule {R A : Type*} [CommRing R] [AddCommGroup A]
    [Module R A] (M : ℕ) [NeZero M] : Module (ZMod M) (A ⧸ modSubmodule R M A) where
  smul z q := (z.val : R) • q
  one_smul q := by
    change ((1 : ZMod M).val : R) • q = q
    rw [← Nat.cast_one (R := ZMod M), ZMod.val_natCast, ← natCast_mod_smul_modSubmodule,
      Nat.cast_one, one_smul]
  mul_smul z₁ z₂ q := by
    change (((z₁ * z₂).val : ℕ) : R) • q = (z₁.val : R) • (z₂.val : R) • q
    rw [ZMod.val_mul, ← natCast_mod_smul_modSubmodule, Nat.cast_mul, mul_smul]
  smul_zero z := smul_zero (z.val : R)
  smul_add z q₁ q₂ := smul_add (z.val : R) q₁ q₂
  add_smul z₁ z₂ q := by
    change (((z₁ + z₂).val : ℕ) : R) • q = (z₁.val : R) • q + (z₂.val : R) • q
    rw [ZMod.val_add, ← natCast_mod_smul_modSubmodule, Nat.cast_add, add_smul]
  zero_smul q := by change ((0 : ZMod M).val : R) • q = 0; simp

/-- Compatibility between `(n : ZMod M) • q` and `(n : R) • q` on `A ⧸ modSubmodule R M A` for any
`ZMod M`-module structure (in particular `moduleZModModSubmodule M` or `Submodule.Quotient.module`
when `R = ZMod M`). -/
theorem zmod_natCast_smul_modSubmodule {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    (M : ℕ) [Module (ZMod M) (A ⧸ modSubmodule R M A)] (n : ℕ) (q : A ⧸ modSubmodule R M A) :
    (n : ZMod M) • q = (n : R) • q := by
  rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]

/-- **Generator-change invariance of `divIndex` and `elemOrder` for Kolyvagin derivative classes**:
replacing each cyclic generator `σ_ℓ` of an `EulerNormFamily` by `σ_ℓ ^ (u ℓ)` with
`Nat.Coprime (u ℓ) (d ℓ)` and `p ^ k ∣ d ℓ` preserves both `divIndex` and `elemOrder` of the
mod-`p ^ k` Kolyvagin derivative class in `A ⧸ modSubmodule R (p ^ k) A`. -/
theorem EulerNormFamily.divIndex_derivClassMod_changeGen {ι R A : Type*} [DecidableEq ι]
    [CommRing R] [AddCommGroup A] [Module R A] {S T : Finset ι} {p k : ℕ} [Fact p.Prime]
    [Module (ZMod (p ^ k)) (A ⧸ modSubmodule R (p ^ k) A)]
    (E : EulerNormFamily S R A) (hTS : T ⊆ S) {u v : ι → ℕ}
    (hMd : ∀ ℓ ∈ T, p ^ k ∣ E.order ℓ) (hud : ∀ ℓ ∈ T, Nat.Coprime (u ℓ) (E.order ℓ))
    (huv : ∀ ℓ ∈ T, u ℓ * v ℓ ≡ 1 [MOD E.order ℓ]) :
    divIndex p k
        (Submodule.Quotient.mk
          (prodKolyvaginDeriv T E.order (fun ℓ ↦ E.gen ℓ ^ u ℓ) • E.classAt T) :
          A ⧸ modSubmodule R (p ^ k) A) =
      divIndex p k (E.derivClassMod (p ^ k) T) ∧
    elemOrder p k
        (Submodule.Quotient.mk
          (prodKolyvaginDeriv T E.order (fun ℓ ↦ E.gen ℓ ^ u ℓ) • E.classAt T) :
          A ⧸ modSubmodule R (p ^ k) A) =
      elemOrder p k (E.derivClassMod (p ^ k) T) := by
  have : NeZero (p ^ k) := neZero_prime_pow p k
  rw [E.derivClassMod_changeGen hTS hMd hud huv]
  have hprod_smul : (∏ ℓ ∈ T, (v ℓ : R)) • E.derivClassMod (p ^ k) T =
      ((∏ ℓ ∈ T, v ℓ : ℕ) : ZMod (p ^ k)) • E.derivClassMod (p ^ k) T := by
    rw [zmod_natCast_smul_modSubmodule, Nat.cast_prod]
  rw [hprod_smul]
  have hunit : IsUnit (((∏ ℓ ∈ T, v ℓ : ℕ) : ZMod (p ^ k))) := by
    rw [ZMod.isUnit_iff_coprime]
    refine Finset.prod_induction v (fun m ↦ Nat.Coprime m (p ^ k))
      (fun _ _ ha hb ↦ ha.mul_left hb) (Nat.coprime_one_left _) fun ℓ hℓ ↦ ?_
    have hmod : u ℓ * v ℓ ≡ 1 [MOD p ^ k] := (huv ℓ hℓ).of_dvd (hMd ℓ hℓ)
    refine Nat.coprime_of_dvd fun q hq hqv hqpk ↦ ?_
    have h1 : (q : ℤ) ∣ (u ℓ * v ℓ : ℤ) - 1 :=
      (Int.natCast_dvd_natCast.mpr hqpk).trans (Nat.ModEq.dvd hmod.symm)
    have h2 : (q : ℤ) ∣ (u ℓ * v ℓ : ℤ) := Int.natCast_dvd_natCast.mpr (hqv.mul_left _)
    exact hq.not_dvd_one (Int.natCast_dvd_natCast.mp (by simpa using dvd_sub h2 h1))
  exact divIndex_unit_smul hunit (E.derivClassMod (p ^ k) T)

/-- **End-to-End Euler-Family Selmer Annihilation Bridge**: combining an `EulerNormFamily` `E`
from `KolyvaginDerivativeMap` (whose base class `E.derivClassMod (p ^ k) ∅` is nonzero in
`A ⧸ modSubmodule R (p ^ k) A`) with the Poitou–Tate inductive descent steps yields simultaneous
length, order, and annihilation bounds on the dual Selmer group `X` in terms of
`I = (divIndex p k (E.derivClassMod (p ^ k) ∅)).toNat`. -/
theorem eulerNormFamily_selmer_annihilation {ι R A X : Type*} [DecidableEq ι] [CommRing R]
    [AddCommGroup A] [Module R A] {p k : ℕ} [Fact p.Prime]
    [Module (ZMod (p ^ k)) (A ⧸ modSubmodule R (p ^ k) A)]
    [AddCommGroup X] [Module (ZMod (p ^ k)) X] [Finite X]
    {S : Finset ι} (E : EulerNormFamily S R A)
    (SelDual : Finset ι → Submodule (ZMod (p ^ k)) X)
    (htop : SelDual ∅ = ⊤)
    (hbase : E.derivClassMod (p ^ k) ∅ ≠ 0)
    (hstep : ∀ (T : Finset ι), Nontrivial (SelDual T) → ∀ (ψ : SelDual T),
      ψ ≠ 0 → (∀ y : SelDual T, elemOrder p k y ≤ elemOrder p k ψ) →
      E.derivClassMod (p ^ k) T ≠ 0 →
      ∃ (T' : Finset ι) (m : ℕ)
        (P : LocalGlobalReciprocity p k (A ⧸ modSubmodule R (p ^ k) A) (SelDual T)
          (fun _ : Fin (m + 1) ↦ ZMod (p ^ k)) (fun _ : Fin (m + 1) ↦ ZMod (p ^ k))),
        (∀ a b, P.pairing 0 a b = a * b) ∧
        (∀ (y : A ⧸ modSubmodule R (p ^ k) A) (v : Fin (m + 1)), v ≠ 0 → ∀ φ : SelDual T,
          P.pairing v (P.loc v y) (P.dualLoc v φ) = 0) ∧
        SelDual T' = (LinearMap.ker (P.dualLoc 0)).map (SelDual T).subtype ∧
        (∀ r : ZMod (p ^ k), P.dualLoc 0 (r • ψ) = 0 → r • ψ = 0) ∧
        P.loc 0 (E.derivClassMod (p ^ k) T') ≠ 0 ∧
        divIndex p k (P.loc 0 (E.derivClassMod (p ^ k) T')) ≤
          divIndex p k (E.derivClassMod (p ^ k) T)) :
    let I := (divIndex p k (E.derivClassMod (p ^ k) ∅)).toNat
    modLength p k X ≤ I ∧ Nat.card X ≤ p ^ I ∧ ∀ φ : X, (p ^ I : ℕ) • φ = 0 := by
  have hlen := (rubin_inductive_selmer_length_le SelDual
    (fun _ ↦ A ⧸ modSubmodule R (p ^ k) A) (fun T ↦ E.derivClassMod (p ^ k) T) ∅ htop hbase
    hstep).2
  exact ⟨hlen, rubin_selmer_card_le_pow_divIndex hlen, rubin_selmer_annihilation hlen⟩

end EulerFamilyBridge

/-! ### 5. Closed `0`-Binder Concrete Realizations and Sharp Counterexamples -/

section ConcreteRealizationsAndCounterexamples

/-- Canonical linear embedding `(ZMod (p ^ k) ⧸ Ideal.span {p ^ e}) →ₗ ZMod (p ^ k)` given by
multiplication by `(p : ZMod (p ^ k)) ^ (k - e)` whenever `e ≤ k`. -/
@[expose] def cyclicQuotEmbed (p k e : ℕ) (hek : e ≤ k) :
    (ZMod (p ^ k) ⧸ Ideal.span {(p : ZMod (p ^ k)) ^ e}) →ₗ[ZMod (p ^ k)] ZMod (p ^ k) :=
  Submodule.liftQ (Ideal.span {(p : ZMod (p ^ k)) ^ e})
    (((p : ZMod (p ^ k)) ^ (k - e)) • LinearMap.id)
    (by
      intro x hx
      rw [LinearMap.mem_ker]
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hx
      simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
      calc (p : ZMod (p ^ k)) ^ (k - e) * ((p : ZMod (p ^ k)) ^ e * q)
          = (p : ZMod (p ^ k)) ^ k * q := by
            rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hek]
        _ = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self, zero_mul])

/-- `cyclicQuotEmbed p k e hek` is injective. -/
theorem cyclicQuotEmbed_injective {p k e : ℕ} [Fact p.Prime] (hek : e ≤ k) :
    Function.Injective (cyclicQuotEmbed p k e hek) := by
  have : NeZero (p ^ k) := neZero_prime_pow p k
  rw [injective_iff_map_eq_zero]; intro q hq
  induction q using Submodule.Quotient.induction_on with
  | _ x =>
    rw [Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton]
    have hdvd_mul : p ^ k ∣ p ^ (k - e) * x.val := (ZMod.natCast_eq_zero_iff _ _).mp
      (by rw [Nat.cast_mul, Nat.cast_pow, ZMod.natCast_zmod_val]; exact hq)
    have hpk : p ^ k = p ^ (k - e) * p ^ e := by rw [← pow_add, Nat.sub_add_cancel hek]
    obtain ⟨t, ht⟩ := (mul_dvd_mul_iff_left (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)).mp
      (show p ^ (k - e) * p ^ e ∣ p ^ (k - e) * x.val from hpk ▸ hdvd_mul)
    exact ⟨(t : ZMod (p ^ k)),
      by rw [← ZMod.natCast_zmod_val x, ht, Nat.cast_mul, Nat.cast_pow]⟩

/-- Every element in the range of `cyclicQuotEmbed p k e hek` is annihilated by `p ^ e`. -/
theorem pow_mul_cyclicQuotEmbed_eq_zero {p k e : ℕ} (hek : e ≤ k)
    (q : ZMod (p ^ k) ⧸ Ideal.span {(p : ZMod (p ^ k)) ^ e}) :
    (p : ZMod (p ^ k)) ^ e * cyclicQuotEmbed p k e hek q = 0 := by
  induction q using Submodule.Quotient.induction_on with
  | _ x =>
    change (p : ZMod (p ^ k)) ^ e * ((p : ZMod (p ^ k)) ^ (k - e) * x) = 0
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hek, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]

private def mkTwoPlaceReciprocity (p k : ℕ) {H X : Type*} [AddCommGroup H]
    [Module (ZMod (p ^ k)) H] [AddCommGroup X] [Module (ZMod (p ^ k)) X]
    (loc0 : H →ₗ[ZMod (p ^ k)] ZMod (p ^ k)) (dual0 : X →ₗ[ZMod (p ^ k)] ZMod (p ^ k))
    (hrec : ∀ y φ, loc0 y * dual0 φ = 0) :
    LocalGlobalReciprocity p k H X (fun _ : Fin 2 ↦ ZMod (p ^ k))
      (fun _ : Fin 2 ↦ ZMod (p ^ k)) where
  loc v := if v = 0 then loc0 else 0
  dualLoc v := if v = 0 then dual0 else 0
  pairing v := if v = 0 then LinearMap.mul (ZMod (p ^ k)) (ZMod (p ^ k)) else 0
  reciprocity κ φ := by rw [Fin.sum_univ_two]; simp [hrec κ φ]

private def mkQuotProjReciprocity (p k e : ℕ) (hek : e ≤ k) {X : Type*} [AddCommGroup X]
    [Module (ZMod (p ^ k)) X]
    (π : X →ₗ[ZMod (p ^ k)] (ZMod (p ^ k) ⧸ Ideal.span {(p : ZMod (p ^ k)) ^ e})) :
    LocalGlobalReciprocity p k (ZMod (p ^ k)) X (fun _ : Fin 2 ↦ ZMod (p ^ k))
      (fun _ : Fin 2 ↦ ZMod (p ^ k)) :=
  mkTwoPlaceReciprocity p k (((p : ZMod (p ^ k)) ^ e) • LinearMap.id)
    ((cyclicQuotEmbed p k e hek).comp π)
    (fun y φ ↦ by
      simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, LinearMap.comp_apply]
      rw [mul_assoc, mul_comm y, ← mul_assoc, pow_mul_cyclicQuotEmbed_eq_zero hek, zero_mul])

private theorem divIndex_prime_pow_zmod {p k m : ℕ} [Fact p.Prime] (hmk : m < k) :
    divIndex p k ((p ^ m : ℕ) : ZMod (p ^ k)) = (m : ℕ∞) := by
  have : NeZero (p ^ k) := neZero_prime_pow p k
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hval : ((p ^ m : ℕ) : ZMod (p ^ k)).val = p ^ m := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right hp1 hmk)]
  rw [divIndex_zmod_eq_multiplicity (fun h0 ↦ pow_ne_zero m (Fact.out : p.Prime).ne_zero
    (by have := congrArg ZMod.val h0; rwa [hval, ZMod.val_zero] at this)), hval,
    multiplicity_base_pow hp1]

private theorem modLength_ker_eq_zero_of_injective {p k : ℕ} {M N : Type*} [AddCommGroup M]
    [AddCommGroup N] [Module (ZMod (p ^ k)) M] [Module (ZMod (p ^ k)) N] [Finite M]
    (f : M →ₗ[ZMod (p ^ k)] N) (hf : Function.Injective f) :
    modLength p k (LinearMap.ker f) = 0 := by
  rw [modLength_eq_zero_iff, LinearMap.ker_eq_bot.mpr hf]; exact inferInstance

/-- **Concrete Realization 1 (Length `0`, `p = 3`, Rank-`0` Vanishing)**:
at `p = 3`, `k = 2` (`ZMod 9`), `κ₁ = 1` has `divIndex = 0`, forcing `X = 0` (`Subsingleton X`,
`modLength = 0`, `Nat.card X = 1`). -/
theorem selmer_length0_p3_rank0_vanishing :
    let X := ZMod (3 ^ 2) ⧸ Ideal.span {(3 : ZMod (3 ^ 2)) ^ 0}
    divIndex 3 2 (1 : ZMod (3 ^ 2)) = 0 ∧
      modLength 3 2 X = 0 ∧ Subsingleton X ∧ Nat.card X = 1 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  intro X
  have hlen : modLength 3 2 X = 0 :=
    modLength_zmodPrimePow_quot_pow (p := 3) (k := 2) (e := 0) (by decide)
  obtain ⟨hsub, hcard⟩ := rubin_selmer_subsingleton_of_divIndex_zero (p := 3) (k := 2) hlen.le
  exact ⟨by simpa using divIndex_prime_pow_zmod (p := 3) (k := 2) (m := 0) (by decide),
    hlen, hsub, hcard⟩

/-- **Concrete Realization 2 (Length `1`, `p = 3`, Cyclic 1-Step Descent)**:
at `p = 3`, `k = 3` (`ZMod 27`), for cyclic `X = ZMod 27 ⧸ (3)` of length `1` and `κ₁ = 3`
(`divIndex = 1`), verifies the `Fin 2`-place Poitou–Tate descent (`length: 1 → 0`), exact
valuation drop, `Nat.card X = 3`, and `3 • φ = 0`. -/
theorem selmer_length1_p3_cyclic_descent :
    let X := ZMod (3 ^ 3) ⧸ Ideal.span {(3 : ZMod (3 ^ 3)) ^ 1}
    divIndex 3 3 (3 : ZMod (3 ^ 3)) = 1 ∧
      modLength 3 3 X = 1 ∧ Nat.card X = 3 ∧ (∀ φ : X, (3 : ℕ) • φ = 0) ∧
      ∃ (P : LocalGlobalReciprocity 3 3 (ZMod (3 ^ 3)) X
          (fun _ : Fin 2 ↦ ZMod (3 ^ 3)) (fun _ : Fin 2 ↦ ZMod (3 ^ 3))),
        modLength 3 3 (LinearMap.ker (P.dualLoc 0)) = 0 ∧
        modLength 3 3 X - modLength 3 3 (LinearMap.ker (P.dualLoc 0)) =
          multiplicity 3 (P.loc 0 (1 : ZMod (3 ^ 3))).val := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  intro X
  have hind : divIndex 3 3 (3 : ZMod (3 ^ 3)) = 1 := by
    simpa using divIndex_prime_pow_zmod (p := 3) (k := 3) (m := 1) (by decide)
  have hlen : modLength 3 3 X = 1 :=
    modLength_zmodPrimePow_quot_pow (p := 3) (k := 3) (e := 1) (by decide)
  let P := mkQuotProjReciprocity 3 3 1 (by decide) (LinearMap.id : X →ₗ[ZMod (3 ^ 3)] X)
  have hker : modLength 3 3 (LinearMap.ker (P.dualLoc 0)) = 0 :=
    modLength_ker_eq_zero_of_injective (P.dualLoc 0)
      (by simpa [P, mkQuotProjReciprocity, mkTwoPlaceReciprocity] using
        cyclicQuotEmbed_injective (p := 3) (k := 3) (e := 1) (by decide))
  have hval : multiplicity 3 (P.loc 0 (1 : ZMod (3 ^ 3))).val = 1 := by
    rw [show P.loc 0 (1 : ZMod (3 ^ 3)) = (3 : ZMod (3 ^ 3)) by
        simp [P, mkQuotProjReciprocity, mkTwoPlaceReciprocity],
      show (3 : ZMod (3 ^ 3)).val = 3 by decide, Nat.multiplicity_self (by decide)]
  exact ⟨hind, hlen, by rw [card_eq_prime_pow_modLength (p := 3) (k := 3) X, hlen]; norm_num,
    fun φ ↦ by simpa using rubin_selmer_annihilation (p := 3) (k := 3) (I := 1) hlen.le φ,
    P, hker, by omega⟩

/-- **Concrete Realization 3 (Length `2`, `p = 5`, Non-Cyclic 2-Step Inductive Descent)**:
at `p = 5`, `k = 4` (`ZMod 625`), for non-cyclic `X = (ZMod 625 ⧸ (5)) × (ZMod 625 ⧸ (5))`
of length `2` and `κ₁ = 25` (`divIndex = 2`), executes `rubin_inductive_selmer_length_le`
(`length: 2 → 1 → 0`, `divIndex: 2 → 1 → 0`) and verifies sharp equality `modLength 5 4 X = 2`,
`Nat.card X = 25`, `25 • φ = 0`. -/
theorem selmer_length2_p5_noncyclic_descent :
    let Q := ZMod (5 ^ 4) ⧸ Ideal.span {(5 : ZMod (5 ^ 4)) ^ 1}
    let X := Q × Q
    divIndex 5 4 (25 : ZMod (5 ^ 4)) = 2 ∧
      modLength 5 4 X = 2 ∧ Nat.card X = 25 ∧ (∀ φ : X, (25 : ℕ) • φ = 0) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro Q X
  have hind : divIndex 5 4 (25 : ZMod (5 ^ 4)) = 2 := by
    simpa [show (5 ^ 2 : ℕ) = 25 by norm_num] using
      divIndex_prime_pow_zmod (p := 5) (k := 4) (m := 2) (by decide)
  have hemb_inj : Function.Injective (cyclicQuotEmbed 5 4 1 (by decide)) :=
    cyclicQuotEmbed_injective (by decide)
  have hpQ : ∀ q : Q, (5 : ZMod (5 ^ 4)) • q = 0 := fun q ↦ by
    induction q using Submodule.Quotient.induction_on with
    | _ a =>
      change (Submodule.Quotient.mk ((5 : ZMod (5 ^ 4)) * a) : Q) = 0
      rw [Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton]; exact ⟨a, by simp⟩
  have h5_of_kill : ∀ {q : Q} {r : ZMod (5 ^ 4)}, q ≠ 0 → r • q = 0 →
      (5 : ZMod (5 ^ 4)) ∣ r := fun {q r} hq hr ↦ by
    by_contra hnd
    have hu : IsUnit r := by_contra fun hnu ↦ hnd (Ideal.mem_span_singleton.mp
      (zmodPrimePow_mem_span_prime_of_not_isUnit (by decide) hnu))
    obtain ⟨rinv, hrinv⟩ := hu.exists_left_inv
    exact hq (by rw [← one_smul (ZMod (5 ^ 4)) q, ← hrinv, mul_smul, hr, smul_zero])
  have hker_map : ∀ {S : Submodule (ZMod (5 ^ 4)) X} (π : X →ₗ[ZMod (5 ^ 4)] Q),
      (LinearMap.ker ((mkQuotProjReciprocity 5 4 1 (by decide) (π.comp S.subtype)).dualLoc 0)).map
        S.subtype = S ⊓ LinearMap.ker π := fun {S} π ↦ by
    ext x
    simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype, Submodule.mem_inf,
      mkQuotProjReciprocity, mkTwoPlaceReciprocity, ↓reduceIte, LinearMap.comp_apply]
    exact ⟨fun ⟨⟨y, hy⟩, h0, hyx⟩ ↦ hyx ▸ ⟨hy, hemb_inj (by rw [map_zero]; exact h0)⟩,
      fun ⟨hxS, hxπ⟩ ↦ ⟨⟨x, hxS⟩, by rw [hxπ, map_zero], rfl⟩⟩
  let SelDual : Fin 4 → Submodule (ZMod (5 ^ 4)) X
    | ⟨0, _⟩ => ⊤ | ⟨1, _⟩ => LinearMap.ker (LinearMap.fst (ZMod (5 ^ 4)) Q Q)
    | ⟨2, _⟩ => LinearMap.ker (LinearMap.snd (ZMod (5 ^ 4)) Q Q) | ⟨3, _⟩ => ⊥
  let κ : Fin 4 → ZMod (5 ^ 4)
    | ⟨0, _⟩ => 25 | ⟨1, _⟩ => 5 | ⟨2, _⟩ => 5 | ⟨3, _⟩ => 1
  have hbound := (rubin_inductive_selmer_length_le (p := 5) (k := 4) SelDual
    (fun _ ↦ ZMod (5 ^ 4)) κ ⟨0, by decide⟩ rfl (by decide) ?_).2
  · have hlen : modLength 5 4 X = 2 := by
      rw [modLength_prod, show modLength 5 4 Q = 1 from
        modLength_zmodPrimePow_quot_pow (p := 5) (k := 4) (e := 1) (by decide)]
    have hcard : Nat.card X = 25 := by
      rw [card_eq_prime_pow_modLength (p := 5) (k := 4) X, hlen]; norm_num
    have hann : ∀ φ : X, (25 : ℕ) • φ = 0 := fun φ ↦ by
      have h2 : (divIndex 5 4 (25 : ZMod (5 ^ 4))).toNat = 2 := by rw [hind]; rfl
      simpa [h2] using rubin_selmer_annihilation (p := 5) (k := 4) (I := 2) (h2 ▸ hbound) φ
    exact ⟨hind, hlen, hcard, hann⟩
  · have hstepAux : ∀ (idx n' : Fin 4) (π : X →ₗ[ZMod (5 ^ 4)] Q) (ψ : SelDual idx),
        SelDual n' = SelDual idx ⊓ LinearMap.ker π →
        (∀ r : ZMod (5 ^ 4), r • π ψ.1 = 0 → r • ψ = 0) →
        (5 : ZMod (5 ^ 4)) ^ 1 * κ n' ≠ 0 → (5 : ZMod (5 ^ 4)) ^ 1 * κ n' = κ idx →
        ∃ (n'' : Fin 4) (m : ℕ)
          (P : LocalGlobalReciprocity 5 4 (ZMod (5 ^ 4)) (SelDual idx)
            (fun _ : Fin (m + 1) ↦ ZMod (5 ^ 4)) (fun _ : Fin (m + 1) ↦ ZMod (5 ^ 4))),
          (∀ a b, P.pairing 0 a b = a * b) ∧
          (∀ (y : ZMod (5 ^ 4)) (v : Fin (m + 1)), v ≠ 0 → ∀ φ : SelDual idx,
            P.pairing v (P.loc v y) (P.dualLoc v φ) = 0) ∧
          SelDual n'' = (LinearMap.ker (P.dualLoc 0)).map (SelDual idx).subtype ∧
          (∀ r : ZMod (5 ^ 4), P.dualLoc 0 (r • ψ) = 0 → r • ψ = 0) ∧
          P.loc 0 (κ n'') ≠ 0 ∧ divIndex 5 4 (P.loc 0 (κ n'')) ≤ divIndex 5 4 (κ idx) :=
      fun idx n' π ψ hk hi hne heq ↦
        ⟨n', 1, mkQuotProjReciprocity 5 4 1 (by decide) (π.comp (SelDual idx).subtype),
          fun _ _ ↦ by simp [mkQuotProjReciprocity, mkTwoPlaceReciprocity],
          fun _ v hv _ ↦ by simp [mkQuotProjReciprocity, mkTwoPlaceReciprocity, hv],
          by rw [hker_map]; exact hk,
          fun r hr ↦ hi r (hemb_inj (by
            rw [map_zero]; simpa [mkQuotProjReciprocity, mkTwoPlaceReciprocity] using hr)),
          hne, by
            change divIndex 5 4 ((5 : ZMod (5 ^ 4)) ^ 1 * κ n') ≤ divIndex 5 4 (κ idx)
            rw [heq]⟩
    rintro ⟨n, hn⟩ _ ψ hψ_ne _ _
    match n, hn with
    | 0, _ =>
      by_cases hψ1 : ψ.1.1 ≠ 0
      · refine hstepAux ⟨0, by decide⟩ ⟨1, by decide⟩ (LinearMap.fst (ZMod (5 ^ 4)) Q Q) ψ
          (top_inf_eq _).symm (fun r hr ↦ ?_) (by decide) (by decide)
        obtain ⟨t, rfl⟩ := h5_of_kill hψ1 hr
        exact Subtype.ext (Prod.ext hr (by change (5 * t) • ψ.1.2 = 0; rw [mul_comm, mul_smul,
          hpQ, smul_zero]))
      · refine hstepAux ⟨0, by decide⟩ ⟨2, by decide⟩ (LinearMap.snd (ZMod (5 ^ 4)) Q Q) ψ
          (top_inf_eq _).symm (fun r hr ↦ Subtype.ext (Prod.ext
            (by change r • ψ.1.1 = 0; rw [not_not.mp hψ1, smul_zero]) hr)) (by decide) (by decide)
    | 1, _ =>
      refine hstepAux ⟨1, by decide⟩ ⟨3, by decide⟩ (LinearMap.snd (ZMod (5 ^ 4)) Q Q) ψ
        (by ext ⟨a, b⟩; exact Prod.ext_iff) (fun r hr ↦ Subtype.ext (Prod.ext
          (by change r • ψ.1.1 = 0; have h1 : ψ.1.1 = 0 := ψ.2; rw [h1, smul_zero]) hr))
        (by decide) (by decide)
    | 2, _ =>
      refine hstepAux ⟨2, by decide⟩ ⟨3, by decide⟩ (LinearMap.fst (ZMod (5 ^ 4)) Q Q) ψ
        (by ext ⟨a, b⟩; exact Prod.ext_iff.trans and_comm) (fun r hr ↦ Subtype.ext (Prod.ext hr
          (by change r • ψ.1.2 = 0; have h2 : ψ.1.2 = 0 := ψ.2; rw [h2, smul_zero])))
        (by decide) (by decide)
    | 3, _ =>
      exfalso
      have hmem : ψ.1 ∈ (⊥ : Submodule (ZMod (5 ^ 4)) X) := ψ.2
      simp only [Submodule.mem_bot] at hmem; exact hψ_ne (Subtype.ext hmem)

/-- **Concrete Realization 4 (Length `3`, `p = 7`, Mixed Non-Cyclic Descent)**:
at `p = 7`, `k = 5`, for `X = (ZMod (7^5) ⧸ (7^2)) × (ZMod (7^5) ⧸ (7)) ≅ ℤ/49 × ℤ/7` of length
`3` and `κ₁ = 7^3` (`divIndex = 3`), verifies prime-step descent (`length: 3 → 1`, cutting
`e = 2`, `divIndex: 1 + 2 ≤ 3`), `Nat.card X = 343`, and `343 • φ = 0`. -/
theorem selmer_length3_p7_mixed_noncyclic_descent :
    let Q₂ := ZMod (7 ^ 5) ⧸ Ideal.span {(7 : ZMod (7 ^ 5)) ^ 2}
    let Q₁ := ZMod (7 ^ 5) ⧸ Ideal.span {(7 : ZMod (7 ^ 5)) ^ 1}
    let X := Q₂ × Q₁
    divIndex 7 5 ((7 ^ 3 : ℕ) : ZMod (7 ^ 5)) = 3 ∧
      modLength 7 5 X = 3 ∧ Nat.card X = 343 ∧ (∀ φ : X, (343 : ℕ) • φ = 0) ∧
      ∃ (P₁ : LocalGlobalReciprocity 7 5 (ZMod (7 ^ 5)) X
          (fun _ : Fin 2 ↦ ZMod (7 ^ 5)) (fun _ : Fin 2 ↦ ZMod (7 ^ 5))),
        modLength 7 5 (LinearMap.ker (P₁.dualLoc 0)) = 1 ∧
        divIndex 7 5 (7 : ZMod (7 ^ 5)) + (2 : ℕ∞) ≤
          divIndex 7 5 (P₁.loc 0 (7 : ZMod (7 ^ 5))) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  intro Q₂ Q₁ X
  have hind : divIndex 7 5 ((7 ^ 3 : ℕ) : ZMod (7 ^ 5)) = 3 :=
    divIndex_prime_pow_zmod (p := 7) (k := 5) (m := 3) (by decide)
  have hQ₂ : modLength 7 5 Q₂ = 2 :=
    modLength_zmodPrimePow_quot_pow (p := 7) (k := 5) (e := 2) (by decide)
  have hlen : modLength 7 5 X = 3 := by
    rw [modLength_prod, hQ₂, show modLength 7 5 Q₁ = 1 from
      modLength_zmodPrimePow_quot_pow (p := 7) (k := 5) (e := 1) (by decide)]
  let P₁ := mkQuotProjReciprocity 7 5 2 (by decide) (LinearMap.fst (ZMod (7 ^ 5)) Q₂ Q₁)
  have hker_eq : LinearMap.ker (P₁.dualLoc 0) =
      LinearMap.ker (LinearMap.fst (ZMod (7 ^ 5)) Q₂ Q₁) := by
    ext ⟨a, b⟩
    simp only [LinearMap.mem_ker, P₁, mkQuotProjReciprocity, mkTwoPlaceReciprocity, ↓reduceIte,
      LinearMap.comp_apply, LinearMap.fst_apply]
    exact LinearMap.map_eq_zero_iff _ (cyclicQuotEmbed_injective (p := 7) (k := 5) (e := 2)
      (by decide))
  have hker_len : modLength 7 5 (LinearMap.ker (P₁.dualLoc 0)) = 1 := by
    rw [hker_eq]
    have hadd := modLength_eq_add_of_exact
      (LinearMap.ker (LinearMap.fst (ZMod (7 ^ 5)) Q₂ Q₁)).subtype
      (LinearMap.fst (ZMod (7 ^ 5)) Q₂ Q₁) (Submodule.subtype_injective _) Prod.fst_surjective
      (LinearMap.exact_subtype_ker_map _)
    rw [hlen, hQ₂] at hadd; omega
  have hdrop : divIndex 7 5 (7 : ZMod (7 ^ 5)) + (2 : ℕ∞) ≤
      divIndex 7 5 (P₁.loc 0 (7 : ZMod (7 ^ 5))) := by
    rw [show P₁.loc 0 (7 : ZMod (7 ^ 5)) = ((7 ^ 3 : ℕ) : ZMod (7 ^ 5)) from by
        change (7 : ZMod (7 ^ 5)) ^ 2 * 7 = _; decide,
      hind, show divIndex 7 5 (7 : ZMod (7 ^ 5)) = 1 by
        simpa using divIndex_prime_pow_zmod (p := 7) (k := 5) (m := 1) (by decide)]; decide
  exact ⟨hind, hlen, by rw [card_eq_prime_pow_modLength (p := 7) (k := 5) X, hlen]; norm_num,
    fun φ ↦ by simpa [show (7 ^ 3 : ℕ) = 343 by norm_num] using
      rubin_selmer_annihilation (p := 7) (k := 5) (I := 3) hlen.le φ, P₁, hker_len, hdrop⟩

/-- **Concrete Realization 5 (End-to-End `EulerNormFamily` Selmer Annihilation and Generator-Change
Invariance)**: over `R = ℤ[ℤ/9ℤ]` at `p = 3`, `k = 2` (`p ^ k = 9`) and `X = ZMod 9 ⧸ (3)`, builds
an explicit `EulerNormFamily` on `S = {()}` (`order = 9`, `eulerFactor = 3`, `c(∅) = 3 N_9`,
`c({()}) = (σ - 1) + N_9`) and exercises both `EulerNormFamily.divIndex_derivClassMod_changeGen`
(`u = 2`, `v = 5`) and `eulerNormFamily_selmer_annihilation` via `moduleZModModSubmodule 9`. -/
theorem eulerNormFamily_p3_selmer_annihilation_and_changeGen :
    let G := Multiplicative (ZMod 9)
    let R := MonoidAlgebra ℤ G
    let X := ZMod (3 ^ 2) ⧸ Ideal.span {(3 : ZMod (3 ^ 2)) ^ 1}
    let _ : Module (ZMod (3 ^ 2)) (R ⧸ modSubmodule R (3 ^ 2) R) := moduleZModModSubmodule (3 ^ 2)
    ∃ E : EulerNormFamily (Finset.univ : Finset Unit) R R,
      E.order () = 9 ∧ E.eulerFactor () = 3 ∧
      divIndex 3 2 (E.derivClassMod (3 ^ 2) ∅) = 1 ∧
      divIndex 3 2 (E.derivClassMod (3 ^ 2) Finset.univ) = 0 ∧
      divIndex 3 2 (Submodule.Quotient.mk
        (prodKolyvaginDeriv Finset.univ E.order (fun ℓ ↦ E.gen ℓ ^ 2) •
          E.classAt Finset.univ) : R ⧸ modSubmodule R (3 ^ 2) R) = 0 ∧
      elemOrder 3 2 (Submodule.Quotient.mk
        (prodKolyvaginDeriv Finset.univ E.order (fun ℓ ↦ E.gen ℓ ^ 2) •
          E.classAt Finset.univ) : R ⧸ modSubmodule R (3 ^ 2) R) =
        elemOrder 3 2 (E.derivClassMod (3 ^ 2) Finset.univ) ∧
      modLength 3 2 X ≤ 1 ∧ Nat.card X ≤ 3 ∧ ∀ φ : X, (3 : ℕ) • φ = 0 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  intro G R X _
  let g : G := Multiplicative.ofAdd (1 : ZMod 9)
  let σ : R := MonoidAlgebra.single g 1
  let N : R := cyclicNormOp 9 σ
  have hg9 : g ^ 9 = 1 := cyclicGen_pow_eq_one 9
  have hσ9 : σ ^ 9 = 1 := by rw [show σ = MonoidAlgebra.single g 1 from rfl,
    MonoidAlgebra.single_pow, hg9, one_pow]; rfl
  let E : EulerNormFamily (Finset.univ : Finset Unit) R R :=
    { order := fun _ ↦ 9, gen := fun _ ↦ σ, eulerFactor := fun _ ↦ 3
      classAt := fun T ↦ if () ∈ T then (σ - 1) + N else (3 : R) * N
      gen_pow_eq_one := fun _ _ ↦ hσ9
      lower_fixed := fun T _ ℓ _ hℓ ↦ by
        cases ℓ; simp only [hℓ, ↓reduceIte, smul_eq_mul]
        rw [mul_left_comm, mul_cyclicNormOp_of_pow_eq_one hσ9]
      norm_compat := fun T _ ℓ hℓ ↦ by
        cases ℓ; have hne : () ∉ T.erase () := Finset.notMem_erase () T
        simp only [hℓ, hne, ↓reduceIte, smul_eq_mul]
        rw [mul_add, show N * (σ - 1) = 0 by rw [cyclicNormOp_mul_sub_one, hσ9, sub_self],
          zero_add, cyclicNormOp_mul_self_of_pow_eq_one hσ9]; ring }
  have hN1 : N.coeff (1 : G) = 1 := by
    change (groupRingNorm ℤ 9 g).coeff (1 : G) = 1
    rw [groupRingNorm_eq_sum_single, MonoidAlgebra.coeff_sum, Finset.sum_apply']
    simp_rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro i hi hi0
      refine ite_eq_right_iff.mpr fun h ↦ absurd ?_ hi0
      have hv := congrArg ZMod.val (show (i : ZMod 9) = 0 by
        simpa [g, nsmul_eq_mul, mul_one] using Multiplicative.ofAdd.injective h)
      rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp hi), ZMod.val_zero] at hv
    · intro h0; exact absurd (Finset.mem_range.mpr (by decide)) h0
  let c1Add : (R ⧸ modSubmodule R (3 ^ 2) R) →+ ZMod (3 ^ 2) :=
    QuotientAddGroup.lift (modSubmodule R (3 ^ 2) R).toAddSubgroup
      { toFun := fun a ↦ (a.coeff (1 : G) : ZMod (3 ^ 2)), map_zero' := by simp
        map_add' := fun a b ↦ by rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, Int.cast_add] }
      fun a ha ↦ by
        obtain ⟨y, rfl⟩ := mem_modSubmodule_iff.mp ha
        rw [show ((3 ^ 2 : ℕ) : R) • y = (9 : ℤ) • y by
          rw [smul_eq_mul, show ((3 ^ 2 : ℕ) : R) = ((9 : ℤ) : R) by norm_num, zsmul_eq_mul]]
        change (((9 : ℤ) • y).coeff (1 : G) : ZMod (3 ^ 2)) = 0
        rw [show ((9 : ℤ) • y).coeff (1 : G) = 9 * y.coeff (1 : G) from zsmul_eq_mul _ _,
          Int.cast_mul, show ((9 : ℤ) : ZMod (3 ^ 2)) = 0 by decide, zero_mul]
  let c1 : (R ⧸ modSubmodule R (3 ^ 2) R) →ₗ[ZMod (3 ^ 2)] ZMod (3 ^ 2) :=
    { toAddHom := c1Add.toAddHom, map_smul' := fun z q ↦ by
        simp only [RingHom.id_apply]
        rw [← ZMod.natCast_zmod_val z, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
        exact c1Add.map_nsmul z.val q }
  have hc1_empty : c1 (E.derivClassMod (3 ^ 2) ∅) = (3 : ZMod (3 ^ 2)) := by
    change ((E.derivClass ∅).coeff (1 : G) : ZMod (3 ^ 2)) = 3
    rw [E.derivClass_empty, show E.classAt ∅ = (3 : ℤ) • N by
      rw [show E.classAt ∅ = (3 : R) * N by simp [E],
        show (3 : R) = ((3 : ℤ) : R) by norm_num, ← zsmul_eq_mul],
      show ((3 : ℤ) • N).coeff (1 : G) = 3 * N.coeff (1 : G) from zsmul_eq_mul _ _, hN1]; decide
  have hbase : E.derivClassMod (3 ^ 2) ∅ ≠ 0 := fun h0 ↦
    (by decide : (3 : ZMod (3 ^ 2)) ≠ 0) (by rw [← hc1_empty, h0, map_zero])
  have hind_empty : divIndex 3 2 (E.derivClassMod (3 ^ 2) ∅) = 1 := le_antisymm
    ((divIndex_le_map c1 _).trans (by rw [hc1_empty]; simpa using
      (divIndex_prime_pow_zmod (p := 3) (k := 2) (m := 1) (by decide)).le))
    (le_divIndex_of_pow_smul (y := Submodule.Quotient.mk N) (by
      rw [pow_one, ← Nat.cast_smul_eq_nsmul R]
      change Submodule.Quotient.mk ((3 : R) * N) = Submodule.Quotient.mk (E.derivClass ∅)
      rw [E.derivClass_empty]; simp [E]))
  have huniv_eq : E.derivClassMod (3 ^ 2) Finset.univ = Submodule.Quotient.mk (-N) := by
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk (-N)
    rw [Submodule.Quotient.eq, mem_modSubmodule_iff]; refine ⟨1 + (4 : R) * N, ?_⟩
    have hD : E.derivClass Finset.univ = kolyvaginDerivOp 9 σ * ((σ - 1) + N) := by
      change prodKolyvaginDeriv (Finset.univ : Finset Unit) (fun _ ↦ 9) (fun _ ↦ σ) •
        (if () ∈ (Finset.univ : Finset Unit) then (σ - 1) + N else (3 : R) * N) = _
      rw [show (Finset.univ : Finset Unit) = {()} by decide, prodKolyvaginDeriv_singleton]; simp
    rw [hD, mul_add, kolyvaginDerivOp_mul_sub_one hσ9, kolyvaginDerivOp_mul_cyclicNormOp hσ9,
      smul_eq_mul]; norm_num; ring
  have hc1_univ : c1 (E.derivClassMod (3 ^ 2) Finset.univ) = (-1 : ZMod (3 ^ 2)) := by
    rw [huniv_eq]; change ((-N).coeff (1 : G) : ZMod (3 ^ 2)) = -1
    rw [MonoidAlgebra.coeff_neg, Finsupp.neg_apply, hN1]; decide
  have hind_univ : divIndex 3 2 (E.derivClassMod (3 ^ 2) Finset.univ) = 0 := le_antisymm
    ((divIndex_le_map c1 _).trans (by
      rw [hc1_univ, show (-1 : ZMod (3 ^ 2)) = (-1 : ZMod (3 ^ 2)) • (1 : ZMod (3 ^ 2)) by simp,
        (divIndex_unit_smul isUnit_one.neg (1 : ZMod (3 ^ 2))).1]
      simpa using (divIndex_prime_pow_zmod (p := 3) (k := 2) (m := 0) (by decide)).le)) zero_le
  obtain ⟨hchg_idx, hchg_ord⟩ := E.divIndex_derivClassMod_changeGen (p := 3) (k := 2)
    (T := Finset.univ) Finset.Subset.rfl (u := fun _ ↦ 2) (v := fun _ ↦ 5)
    (fun _ _ ↦ dvd_rfl) (fun _ _ ↦ by dsimp only [E]; decide) (fun _ _ ↦ by dsimp only [E]; decide)
  let SelDual : Finset Unit → Submodule (ZMod (3 ^ 2)) X := fun T ↦ if T = ∅ then ⊤ else ⊥
  have hann := eulerNormFamily_selmer_annihilation (p := 3) (k := 2) E SelDual (by simp [SelDual])
    hbase fun T hnt _ _ _ _ ↦ by
      have hT : T = ∅ := by_contra fun hne ↦ (not_subsingleton_iff_nontrivial.mpr hnt)
        (by rw [show SelDual T = ⊥ by simp [SelDual, hne]]; exact inferInstance)
      subst hT
      let dual0 := (cyclicQuotEmbed 3 2 1 (by decide)).comp (SelDual ∅).subtype
      have hdual_inj : Function.Injective dual0 :=
        (cyclicQuotEmbed_injective (p := 3) (k := 2) (e := 1) (by decide)).comp
          (Submodule.subtype_injective _)
      refine ⟨Finset.univ, 1, mkTwoPlaceReciprocity 3 2 ((3 : ZMod (3 ^ 2)) • c1) dual0
        (fun y φ ↦ by
          simp only [LinearMap.smul_apply, smul_eq_mul, dual0, LinearMap.comp_apply]
          rw [mul_assoc, mul_comm (c1 y), ← mul_assoc]
          simpa using congrArg (· * c1 y)
            (pow_mul_cyclicQuotEmbed_eq_zero (p := 3) (k := 2) (e := 1) (by decide) φ.1)),
        fun _ _ ↦ by simp [mkTwoPlaceReciprocity],
        fun _ v hv _ ↦ by simp [mkTwoPlaceReciprocity, hv],
        by rw [show SelDual Finset.univ = ⊥ by simp [SelDual],
             show LinearMap.ker ((mkTwoPlaceReciprocity 3 2 ((3 : ZMod (3 ^ 2)) • c1) dual0
               _).dualLoc 0) = ⊥ from LinearMap.ker_eq_bot.mpr hdual_inj, Submodule.map_bot],
        fun r hr ↦ hdual_inj (by rw [map_zero]; exact hr),
        by change (3 : ZMod (3 ^ 2)) * c1 (E.derivClassMod (3 ^ 2) Finset.univ) ≠ 0
           rw [hc1_univ]; decide,
        by change divIndex 3 2 ((3 : ZMod (3 ^ 2)) * c1 (E.derivClassMod (3 ^ 2) Finset.univ)) ≤
             divIndex 3 2 (E.derivClassMod (3 ^ 2) ∅)
           rw [hc1_univ, hind_empty,
             show (3 : ZMod (3 ^ 2)) * (-1) = (-1 : ZMod (3 ^ 2)) • (3 : ZMod (3 ^ 2)) by ring,
             (divIndex_unit_smul isUnit_one.neg (3 : ZMod (3 ^ 2))).1]
           simpa using (divIndex_prime_pow_zmod (p := 3) (k := 2) (m := 1) (by decide)).le⟩
  have hI1 : (divIndex 3 2 (E.derivClassMod (3 ^ 2) ∅)).toNat = 1 := by rw [hind_empty]; rfl
  simp only [hI1, pow_one] at hann
  exact ⟨E, rfl, rfl, hind_empty, hind_univ, hchg_idx.trans hind_univ, hchg_ord,
    hann.1, hann.2.1, hann.2.2⟩

/-- **Sharp Counterexample 1 (Vanishing Base Class `κ₁ = 0` Allows Unbounded Selmer)**:
for `p = 3, 5, 7` and every `L : ℕ`, `κ₁ = 0` has `divIndex = ⊤`, yet
`X = Fin L → (ZMod (p ^ 2) ⧸ (p))` has arbitrarily large length `L` and cardinality `p ^ L`. -/
theorem counterexample_vanishing_base_class_unbounded_selmer :
    (∀ L : ℕ, divIndex 3 2 (0 : ZMod (3 ^ 2)) = ⊤ ∧
      modLength 3 2 (Fin L → ZMod (3 ^ 2) ⧸ Ideal.span {(3 : ZMod (3 ^ 2)) ^ 1}) = L ∧
      Nat.card (Fin L → ZMod (3 ^ 2) ⧸ Ideal.span {(3 : ZMod (3 ^ 2)) ^ 1}) = 3 ^ L) ∧
    (∀ L : ℕ, divIndex 5 2 (0 : ZMod (5 ^ 2)) = ⊤ ∧
      modLength 5 2 (Fin L → ZMod (5 ^ 2) ⧸ Ideal.span {(5 : ZMod (5 ^ 2)) ^ 1}) = L) ∧
    (∀ L : ℕ, divIndex 7 2 (0 : ZMod (7 ^ 2)) = ⊤ ∧
      modLength 7 2 (Fin L → ZMod (7 ^ 2) ⧸ Ideal.span {(7 : ZMod (7 ^ 2)) ^ 1}) = L) := by
  have hlen : ∀ (p : ℕ) [Fact p.Prime] (L : ℕ),
      modLength p 2 (Fin L → ZMod (p ^ 2) ⧸ Ideal.span {(p : ZMod (p ^ 2)) ^ 1}) = L :=
    fun p _ L ↦ by rw [modLength_pi_fin,
      modLength_zmodPrimePow_quot_pow (p := p) (k := 2) (e := 1) (by decide), mul_one]
  refine ⟨fun L ↦ ?_, fun L ↦ ?_, fun L ↦ ?_⟩
  · have : Fact (Nat.Prime 3) := ⟨by decide⟩
    have hL : modLength 3 2 (Fin L → ZMod (3 ^ 2) ⧸ Ideal.span {(3 : ZMod (3 ^ 2)) ^ 1}) = L :=
      hlen 3 L
    exact ⟨divIndex_zero 3 2, hL,
      by rw [card_eq_prime_pow_modLength (p := 3) (k := 2), hL]⟩
  · have : Fact (Nat.Prime 5) := ⟨by decide⟩
    exact ⟨divIndex_zero 5 2, hlen 5 L⟩
  · have : Fact (Nat.Prime 7) := ⟨by decide⟩
    exact ⟨divIndex_zero 7 2, hlen 7 L⟩

/-- **Sharp Counterexample 2 (Failure of Global Reciprocity Breaks Length & Index Bounds)**:
at `p = 5`, `k = 3`, for `X = ZMod 125 ⧸ (25)` (length `2`), `κ' = 5` (`divIndex = 1`),
`loc_ℓ = id`, and injective `dualLoc_ℓ = cyclicQuotEmbed 5 3 2`, reciprocity fails (`25 ≠ 0`),
breaking both `modLength X ≤ divIndex κ'` (`2 > 1`) and `divIndex κ' + 2 ≤ divIndex (loc_ℓ κ')`. -/
theorem counterexample_reciprocity_failure_breaks_length_drop :
    let X := ZMod (5 ^ 3) ⧸ Ideal.span {(5 : ZMod (5 ^ 3)) ^ 2}
    let loc0 : ZMod (5 ^ 3) →ₗ[ZMod (5 ^ 3)] ZMod (5 ^ 3) := LinearMap.id
    let dual0 : X →ₗ[ZMod (5 ^ 3)] ZMod (5 ^ 3) := cyclicQuotEmbed 5 3 2 (by decide)
    loc0 (5 : ZMod (5 ^ 3)) * dual0 (Submodule.Quotient.mk 1) ≠ 0 ∧
      ¬ (modLength 5 3 X ≤ (divIndex 5 3 (5 : ZMod (5 ^ 3))).toNat) ∧
      ¬ (divIndex 5 3 (5 : ZMod (5 ^ 3)) + (modLength 5 3 (LinearMap.range dual0) : ℕ∞) ≤
        divIndex 5 3 (loc0 (5 : ZMod (5 ^ 3)))) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro X loc0 dual0
  have hind : divIndex 5 3 (5 : ZMod (5 ^ 3)) = 1 := by
    simpa using divIndex_prime_pow_zmod (p := 5) (k := 3) (m := 1) (by decide)
  have hlenX : modLength 5 3 X = 2 :=
    modLength_zmodPrimePow_quot_pow (p := 5) (k := 3) (e := 2) (by decide)
  have hlenR : modLength 5 3 (LinearMap.range dual0) = 2 := by
    have hker := modLength_ker_eq_zero_of_injective dual0
      (cyclicQuotEmbed_injective (p := 5) (k := 3) (e := 2) (by decide))
    have hadd := modLength_eq_add_ker_range dual0; omega
  exact ⟨by change (5 : ZMod (5 ^ 3)) * ((5 : ZMod (5 ^ 3)) ^ (3 - 2) * 1) ≠ 0; decide,
    by rw [hlenX, hind]; decide,
    by rw [show loc0 (5 : ZMod (5 ^ 3)) = 5 from rfl, hind, hlenR]; decide⟩

/-- **Sharp Counterexample 3 (Non-Injective Auxiliary Prime Localization Fails to Cut Maximal-Order
Element)**: at `p = 3`, `k = 3`, for `X = ZMod 27 ⧸ (9)` (length `2`, maximal order `e = 2`),
even under valid reciprocity (`loc_ℓ(y) = 3 * y`), non-injective `dualLoc_ℓ(x) = 9 * x` kills
`3 • 1 ≠ 0`, dropping length by only `1 < e = 2`. -/
theorem counterexample_noninjective_localization_fails_cut :
    let X := ZMod (3 ^ 3) ⧸ Ideal.span {(3 : ZMod (3 ^ 3)) ^ 2}
    let ψ : X := Submodule.Quotient.mk 1
    let dualBad : X →ₗ[ZMod (3 ^ 3)] ZMod (3 ^ 3) :=
      (3 : ZMod (3 ^ 3)) • cyclicQuotEmbed 3 3 2 (by decide)
    let loc0 : ZMod (3 ^ 3) →ₗ[ZMod (3 ^ 3)] ZMod (3 ^ 3) := (3 : ZMod (3 ^ 3)) • LinearMap.id
    elemOrder 3 3 ψ = 2 ∧ (∀ y φ, loc0 y * dualBad φ = 0) ∧
      dualBad ((3 : ZMod (3 ^ 3)) • ψ) = 0 ∧ (3 : ZMod (3 ^ 3)) • ψ ≠ 0 ∧
      modLength 3 3 X - modLength 3 3 (LinearMap.ker dualBad) < elemOrder 3 3 ψ := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  intro X ψ dualBad loc0
  have hlenX : modLength 3 3 X = 2 :=
    modLength_zmodPrimePow_quot_pow (p := 3) (k := 3) (e := 2) (by decide)
  have hspan_top : Submodule.span (ZMod (3 ^ 3)) ({ψ} : Set X) = ⊤ := eq_top_iff.mpr fun q _ ↦ by
    induction q using Submodule.Quotient.induction_on with
    | _ a =>
      rw [show (Submodule.Quotient.mk a : X) = a • ψ from by
        change Submodule.Quotient.mk a = Submodule.Quotient.mk (a * 1); rw [mul_one]]
      exact Submodule.smul_mem _ a (Submodule.subset_span rfl)
  have hord : elemOrder 3 3 ψ = 2 := by
    rw [elemOrder, hspan_top,
      modLength_congr (Submodule.topEquiv (R := ZMod (3 ^ 3)) (M := X)), hlenX]
  have hrec : ∀ y φ, loc0 y * dualBad φ = 0 := fun y φ ↦ by
    simp only [loc0, dualBad, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
    rw [show 3 * y * (3 * cyclicQuotEmbed 3 3 2 (by decide) φ) =
      y * ((3 : ZMod (3 ^ 3)) ^ 2 * cyclicQuotEmbed 3 3 2 (by decide) φ) by ring]
    have h0 := pow_mul_cyclicQuotEmbed_eq_zero (p := 3) (k := 3) (e := 2) (by decide) φ
    simp only [Nat.cast_ofNat] at h0; rw [h0, mul_zero]
  have hkill : dualBad ((3 : ZMod (3 ^ 3)) • ψ) = 0 := by
    change (3 : ZMod (3 ^ 3)) * ((3 : ZMod (3 ^ 3)) ^ (3 - 2) * (3 * 1)) = 0; decide
  have h3ψ_ne : (3 : ZMod (3 ^ 3)) • ψ ≠ 0 := fun h0 ↦
    (by decide : (3 : ZMod (3 ^ 3)) ^ (3 - 2) * (3 * 1) ≠ 0)
      (by have h := congrArg (cyclicQuotEmbed 3 3 2 (by decide)) h0
          rwa [map_zero] at h)
  have hker_pos : 1 ≤ modLength 3 3 (LinearMap.ker dualBad) := (modLength_pos_iff 3 3 _).mpr
    ⟨⟨(3 : ZMod (3 ^ 3)) • ψ, hkill⟩, 0, fun h ↦ h3ψ_ne (congrArg Subtype.val h)⟩
  exact ⟨hord, hrec, hkill, h3ψ_ne, by omega⟩

end ConcreteRealizationsAndCounterexamples

end PaperLib.NumberTheory.Iwasawa.RubinEulerSystem
