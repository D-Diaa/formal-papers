/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Length
public import PaperLib.NumberTheory.EulerSystems.Kato.ChebotarevPrimeSupply
public import PaperLib.NumberTheory.EulerSystems.Kato.SahInflationAlgebra
public import PaperLib.NumberTheory.Iwasawa.BrauerReciprocityLaw.GlobalBrauerReciprocity
public import PaperLib.NumberTheory.Iwasawa.KatoSelmer.KolyvaginDerivative
public import PaperLib.NumberTheory.Iwasawa.RubinEulerSystem.EulerSystemAnnihilation
public import PaperLib.NumberTheory.Selmer.Duality

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.DiscreteValuationRing.Basic

/-!
# Global Poitou–Tate Reciprocity Drop and Kolyvagin–Rubin Inductive Selmer Closure

Building on `ChebotarevPrimeSupply`, `BrauerReciprocityLaw`, `KatoSelmer.KolyvaginDerivative`,
`RubinEulerSystem.EulerSystemAnnihilation`, and `Selmer.Duality`, this module establishes the
complete DVR $\mathcal{O}$-length theory, global Poitou–Tate / Brauer reciprocity pairing drop,
strong-induction Selmer-order bounding and rational Bloch–Kato Selmer vanishing closure, and closed
`0`-binder ground realizations at $p = 3$ and $p = 5$ (V. A. Kolyvagin 1990; K. Rubin, *Euler
Systems*, 2000, Ch. II & Ch. V; K. Kato, *Astérisque* **295**, 2004, §§13–14; B. Mazur and
K. Rubin, *Kolyvagin Systems*, Mem. AMS **799**, 2004):

1. **DVR $\mathcal{O}$-length and divisibility index**:
   * Defines `dvrLen O M` and `dvrDivIndex ϖ x`, proves exact-sequence additivity, exact length
     $n$ of $O / (\varpi^n)$, `ϖ ^ dvrLen O M` annihilation, submodule classification and exact
     annihilator length `(dvrDivIndex ϖ a).toNat`, and bridges `(ℤ_[p] ⧸ (p ^ n)) ≃+* ZMod (p ^ n)`
     directly to `RubinEulerSystem.modLength`.
2. **Global Poitou–Tate / Brauer reciprocity pairing drop**:
   * Bridges `BrauerReciprocityLaw.SatisfiesBrauerSumZero` to
     `NumberTheory.SatisfiesGlobalReciprocity` and `RubinEulerSystem.LocalGlobalReciprocity`.
   * Proves both the general reciprocity pairing drop (`poitouTate_primeStep_length_drop`) and the
     exact local Tate duality drop `dvrLen O Sel^{(ℓ)} ≤ dvrLen O Sel - ord_ϖ(loc_ℓ(κ_ℓ))`
     (`poitouTate_exact_length_drop_le`, `rubin_exact_length_drop_le`).
3. **Strong-induction Selmer vanishing closure and rational Bloch–Kato triviality**:
   * Proves by strong induction on `dvrLen O` (`inductive_dvr_selmer_length_le_divIndex`) that a
     base Euler system class with explicit local non-vanishing forces finite dual Selmer length
     bounded by `dvrDivIndex ϖ (κ n₀)`, `ϖ ^ I`-annihilation, and vanishing at index `0`.
   * Lifts uniform `ϖ ^ I`-annihilation across all levels $n > I$ to rational Bloch–Kato Selmer
     triviality `NumberTheory.selmerModule loc_K F_BK = ⊥`, `Subsingleton`, and `finrank = 0`
     (`blochKatoSelmer_eq_bot_of_eulerSystem_nonvanishing`).
4. **Closed `0`-binder ground realizations at $p = 3$ and $p = 5$** (`ℓ = 19 ≡ 1 [MOD 3 ^ 2]`
   cyclic length-$1$ descent and `ℓ = 251 ≡ 1 [MOD 5 ^ 3]` non-cyclic 2-step length-$2$ descent
   through `blochKatoSelmer_eq_bot_of_eulerSystem_nonvanishing`) and a vanishing-base sharpness
   counterexample (`not_selmer_eq_bot_of_zero_baseClass`).

## References

* V. A. Kolyvagin, *Euler systems*, The Grothendieck Festschrift, Vol. II, Progr. Math. **87**,
  Birkhäuser (1990), 435–483.
* K. Rubin, *Euler Systems*, Annals of Mathematics Studies **147**, Princeton University Press
  (2000), Ch. II (§2.2, Thm. 2.2.2) and Ch. V (§5.2).
* K. Kato, *$p$-adic Hodge theory and values of zeta functions of modular forms*, Astérisque
  **295** (2004), 117–290, §§13–14.
* B. Mazur and K. Rubin, *Kolyvagin Systems*, Mem. Amer. Math. Soc. **168**, no. 799 (2004),
  Ch. 4–5.
-/

public section
noncomputable section

open IsLocalRing Matrix Matrix.GeneralLinearGroup
  PaperLib.NumberTheory.EulerSystems.Kato.ChebotarevPrimeSupply Polynomial Submodule
open scoped BigOperators MatrixGroups Pointwise TensorProduct

namespace PaperLib.NumberTheory.EulerSystems.Kato.KolyvaginInductiveDescent

/-! ### 1. DVR $\mathcal{O}$-Length and Divisibility Index Theory -/

section DVRLengthAndDivisibility

/-- Natural-number $\mathcal{O}$-length `dvrLen O M = (Module.length O M).toNat`. -/
@[expose] def dvrLen (O : Type*) [Ring O] (M : Type*) [AddCommGroup M] [Module O M] : ℕ :=
  (Module.length O M).toNat

/-- For any finite-length `O`-module `M`, `(dvrLen O M : ℕ∞) = Module.length O M`. -/
theorem dvrLen_coe_eq (O M : Type*) [Ring O] [AddCommGroup M] [Module O M]
    (hfl : IsFiniteLength O M) : (dvrLen O M : ℕ∞) = Module.length O M :=
  ENat.natCast_toNat (Module.length_ne_top_iff.mpr hfl)

/-- `dvrLen O M = 0 ↔ Subsingleton M` for finite-length `O`-modules. -/
theorem dvrLen_eq_zero_iff (O M : Type*) [Ring O] [AddCommGroup M] [Module O M]
    (hfl : IsFiniteLength O M) : dvrLen O M = 0 ↔ Subsingleton M := by
  rw [← Module.length_eq_zero_iff (R := O), ← dvrLen_coe_eq O M hfl, Nat.cast_eq_zero]

/-- `0 < dvrLen O M ↔ Nontrivial M` for finite-length `O`-modules. -/
theorem dvrLen_pos_iff (O M : Type*) [Ring O] [AddCommGroup M] [Module O M]
    (hfl : IsFiniteLength O M) : 0 < dvrLen O M ↔ Nontrivial M := by
  rw [Nat.pos_iff_ne_zero, ne_eq, dvrLen_eq_zero_iff O M hfl, not_subsingleton_iff_nontrivial]

/-- Linear equivalences preserve `dvrLen`. -/
theorem dvrLen_congr {O M N : Type*} [Ring O] [AddCommGroup M] [AddCommGroup N]
    [Module O M] [Module O N] (e : M ≃ₗ[O] N) : dvrLen O M = dvrLen O N := by
  simp only [dvrLen, e.length_eq]

private theorem isFiniteLength_of_injective {O M N : Type*} [Ring O] [AddCommGroup M]
    [AddCommGroup N] [Module O M] [Module O N] (hfl : IsFiniteLength O N)
    (f : M →ₗ[O] N) (hf : Function.Injective f) : IsFiniteLength O M :=
  Module.length_ne_top_iff.mp (ne_top_of_le_ne_top (Module.length_ne_top_iff.mpr hfl)
    (Module.length_le_of_injective f hf))

private theorem isFiniteLength_of_surjective {O M N : Type*} [Ring O] [AddCommGroup M]
    [AddCommGroup N] [Module O M] [Module O N] (hfl : IsFiniteLength O M)
    (f : M →ₗ[O] N) (hf : Function.Surjective f) : IsFiniteLength O N :=
  Module.length_ne_top_iff.mp (ne_top_of_le_ne_top (Module.length_ne_top_iff.mpr hfl)
    (Module.length_le_of_surjective f hf))

/-- Additivity of `dvrLen` along short exact sequences of finite-length `O`-modules. -/
theorem dvrLen_eq_add_of_exact {O N M P : Type*} [Ring O]
    [AddCommGroup N] [AddCommGroup M] [AddCommGroup P] [Module O N] [Module O M] [Module O P]
    (hflN : IsFiniteLength O N) (hflM : IsFiniteLength O M) (hflP : IsFiniteLength O P)
    (f : N →ₗ[O] M) (g : M →ₗ[O] P) (hf : Function.Injective f) (hg : Function.Surjective g)
    (hex : Function.Exact f g) : dvrLen O M = dvrLen O N + dvrLen O P := by
  have h := Module.length_eq_add_of_exact f g hf hg hex
  rw [← dvrLen_coe_eq O M hflM, ← dvrLen_coe_eq O N hflN, ← dvrLen_coe_eq O P hflP,
    ← Nat.cast_add] at h
  exact Nat.cast_injective h

/-- Kernel–range length additivity for finite-length `O`-modules. -/
theorem dvrLen_eq_add_ker_range {O M N : Type*} [Ring O] [AddCommGroup M] [AddCommGroup N]
    [Module O M] [Module O N] (hfl : IsFiniteLength O M) (f : M →ₗ[O] N) :
    dvrLen O M = dvrLen O (LinearMap.ker f) + dvrLen O (LinearMap.range f) :=
  dvrLen_eq_add_of_exact (isFiniteLength_of_injective hfl _ (Submodule.subtype_injective _)) hfl
    (isFiniteLength_of_surjective hfl f.rangeRestrict f.surjective_rangeRestrict)
    (LinearMap.ker f).subtype f.rangeRestrict (Submodule.subtype_injective _)
    f.surjective_rangeRestrict (LinearMap.exact_iff.mpr (by ext x; simp))

/-- Exact $\mathcal{O}$-length of the DVR quotient `O ⧸ Ideal.span {ϖ ^ n}` equals `n`. -/
theorem dvrLen_quotient_span_pow {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] {ϖ : O} (hϖ : Irreducible ϖ) (n : ℕ) :
    Module.length O (O ⧸ Ideal.span {ϖ ^ n}) = n ∧
      dvrLen O (O ⧸ Ideal.span {ϖ ^ n}) = n := by
  have hlen : Module.length O (O ⧸ Ideal.span {ϖ ^ n}) = n := by
    rw [show Ideal.span {ϖ ^ n} = maximalIdeal O ^ n by
      rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow]]
    exact IsDiscreteValuationRing.length_quotient_pow_maximalIdeal O n
  exact ⟨hlen, by rw [dvrLen, hlen, ENat.toNat_natCast]⟩

/-- Every finite-length `O`-module over a DVR `(O, ϖ)` is annihilated by `ϖ ^ dvrLen O M`. -/
theorem dvr_pow_length_smul_eq_zero {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] {ϖ : O} (hϖ : Irreducible ϖ) {M : Type*} [AddCommGroup M]
    [Module O M] (hfl : IsFiniteLength O M) (x : M) : (ϖ ^ dvrLen O M) • x = 0 := by
  suffices h : ∀ L : ℕ, ∀ (A : Type _) [AddCommGroup A] [Module O A], IsFiniteLength O A →
      dvrLen O A = L → ∀ a : A, (ϖ ^ L) • a = 0 from h (dvrLen O M) M hfl rfl x
  intro L
  induction L with
  | zero =>
    intro A _ _ hflA h0 a
    have : Subsingleton A := (dvrLen_eq_zero_iff O A hflA).mp h0
    exact Subsingleton.elim _ _
  | succ L ih =>
    intro A _ _ hflA hlen a
    obtain ⟨s, hs₁, hs₂⟩ := isFiniteLength_iff_exists_compositionSeries.mp hflA
    have hslen : s.length = L + 1 := by
      have h := Module.length_compositionSeries s hs₁ hs₂
      rw [← dvrLen_coe_eq O A hflA, hlen] at h
      exact Nat.cast_injective h
    let N : Submodule O A := s ⟨s.length - 1, by omega⟩
    have hcov : N ⋖ (⊤ : Submodule O A) := by
      have hstep := s.step ⟨s.length - 1, by omega⟩
      have hlast : s ⟨s.length - 1 + 1, by omega⟩ = ⊤ :=
        (congrArg s (Fin.ext (by dsimp; omega) : _ = Fin.last s.length)).trans hs₂
      change N ⋖ s ⟨s.length - 1 + 1, by omega⟩ at hstep; rwa [hlast] at hstep
    have hsimple : IsSimpleModule O (A ⧸ N) :=
      isSimpleModule_iff_isCoatom.mpr (covBy_top_iff.mp hcov)
    have hflN := isFiniteLength_of_injective hflA N.subtype (Submodule.subtype_injective N)
    have hflQ := isFiniteLength_of_surjective hflA N.mkQ (Submodule.mkQ_surjective N)
    have hqlen : dvrLen O (A ⧸ N) = 1 := Nat.cast_injective
      ((dvrLen_coe_eq O (A ⧸ N) hflQ).trans (Module.length_eq_one_iff.mpr hsimple))
    have hadd := dvrLen_eq_add_of_exact hflN hflA hflQ N.subtype N.mkQ
      (Submodule.subtype_injective N) (Submodule.mkQ_surjective N) (LinearMap.exact_subtype_mkQ N)
    obtain ⟨I, hImax, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp hsimple
    have hIeq : I = Ideal.span {ϖ} := by rw [IsLocalRing.eq_maximalIdeal hImax, hϖ.maximalIdeal_eq]
    have hϖq : ϖ • (Submodule.Quotient.mk a : A ⧸ N) = 0 := by
      apply e.injective; rw [map_smul, map_zero]
      obtain ⟨r, hr⟩ := I.mkQ_surjective (e (Submodule.Quotient.mk a))
      rw [← hr, ← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, hIeq, smul_eq_mul]
      exact Ideal.mul_mem_right r _ (Ideal.subset_span rfl)
    have hih := congrArg Subtype.val
      (ih N hflN (by omega) ⟨ϖ • a, (Submodule.Quotient.mk_eq_zero N).mp hϖq⟩)
    simpa [pow_succ, mul_smul] using hih

/-- **DVR $\varpi$-divisibility index** `dvrDivIndex ϖ x : ℕ∞`: supremum of `d : ℕ` with
`x ∈ ϖ ^ d • ⊤` (`⊤` when `x = 0`). -/
@[expose] def dvrDivIndex {O M : Type*} [CommRing O] [AddCommGroup M] [Module O M]
    (ϖ : O) (x : M) : ℕ∞ :=
  sSup {m : ℕ∞ | ∃ d : ℕ, m = (d : ℕ∞) ∧ ∃ y : M, (ϖ ^ d) • y = x}

/-- Vanishing classes have infinite divisibility index: `dvrDivIndex ϖ 0 = ⊤`. -/
@[simp]
theorem dvrDivIndex_zero {O M : Type*} [CommRing O] [AddCommGroup M] [Module O M] (ϖ : O) :
    dvrDivIndex ϖ (0 : M) = ⊤ :=
  ENat.eq_top_iff_forall_ge.mpr fun d ↦ le_sSup ⟨d, rfl, 0, smul_zero _⟩

/-- Divisibility lower bound: `(ϖ ^ d) • y = x → (d : ℕ∞) ≤ dvrDivIndex ϖ x`. -/
theorem le_dvrDivIndex_of_pow_smul {O M : Type*} [CommRing O] [AddCommGroup M] [Module O M]
    {ϖ : O} {d : ℕ} {x y : M} (h : (ϖ ^ d) • y = x) : (d : ℕ∞) ≤ dvrDivIndex ϖ x :=
  le_sSup ⟨d, rfl, y, h⟩

/-- Linear maps never decrease `dvrDivIndex`: `dvrDivIndex ϖ x ≤ dvrDivIndex ϖ (f x)`. -/
theorem dvrDivIndex_le_map {O M N : Type*} [CommRing O] [AddCommGroup M] [AddCommGroup N]
    [Module O M] [Module O N] {ϖ : O} (f : M →ₗ[O] N) (x : M) :
    dvrDivIndex ϖ x ≤ dvrDivIndex ϖ (f x) :=
  sSup_le fun _ ⟨d, h, y, hy⟩ ↦ h ▸ le_sSup ⟨d, rfl, f y, by rw [← map_smul, hy]⟩

/-- In a `ϖ ^ n`-torsion `O`-module, every `x ≠ 0` has `dvrDivIndex ϖ x < n` and admits `y` with
`(ϖ ^ (dvrDivIndex ϖ x).toNat) • y = x`. -/
theorem exists_pow_dvrDivIndex_smul {O M : Type*} [CommRing O] [AddCommGroup M] [Module O M]
    {ϖ : O} {n : ℕ} (htors : ∀ z : M, (ϖ ^ n) • z = 0) {x : M} (hx : x ≠ 0) :
    dvrDivIndex ϖ x < (n : ℕ∞) ∧ dvrDivIndex ϖ x ≠ ⊤ ∧
      ∃ y : M, (ϖ ^ (dvrDivIndex ϖ x).toNat) • y = x := by
  classical
  have hbd : ∀ d : ℕ, (∃ y : M, (ϖ ^ d) • y = x) → d < n := fun d ⟨y, hy⟩ ↦ by
    by_contra hge
    apply hx; rw [← hy, show d = (d - n) + n by omega, pow_add, mul_smul, htors y, smul_zero]
  let F : Finset ℕ := (Finset.range n).filter fun d ↦ ∃ y : M, (ϖ ^ d) • y = x
  have h0 : ∃ y : M, (ϖ ^ 0) • y = x := ⟨x, by simp⟩
  have hFne : F.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hbd 0 h0), h0⟩⟩
  let m := F.max' hFne
  have hm_mem := Finset.mem_filter.mp (Finset.max'_mem F hFne)
  have hm_eq : dvrDivIndex ϖ x = (m : ℕ∞) := le_antisymm
    (sSup_le fun _ ⟨d, h, hy⟩ ↦ h ▸ Nat.cast_le.mpr
      (Finset.le_max' F d (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hbd d hy), hy⟩)))
    (le_sSup ⟨m, rfl, hm_mem.2⟩)
  rw [hm_eq, ENat.toNat_natCast]
  exact ⟨Nat.cast_lt.mpr (Finset.mem_range.mp hm_mem.1), ENat.natCast_ne_top m, hm_mem.2⟩

/-- Every nonzero `a : O ⧸ Ideal.span {ϖ ^ n}` factors as `mk (u * ϖ ^ v)` with `u : Oˣ`,
`v < n`, and `dvrDivIndex ϖ a = v`. -/
theorem dvrQuot_eq_unit_mul_pow_and_divIndex {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] {ϖ : O} (hϖ : Irreducible ϖ) {n : ℕ}
    {a : O ⧸ Ideal.span {ϖ ^ n}} (ha : a ≠ 0) :
    ∃ (v : ℕ) (u : Oˣ), v < n ∧
      a = Ideal.Quotient.mk (Ideal.span {ϖ ^ n}) ((u : O) * ϖ ^ v) ∧
      dvrDivIndex ϖ a = (v : ℕ∞) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  have hx_ne : x ≠ 0 := fun h0 ↦ ha (by rw [h0, map_zero])
  obtain ⟨v, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx_ne hϖ
  have hv_lt : v < n := by
    by_contra hge
    apply ha; rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    refine ⟨(u : O) * ϖ ^ (v - n), ?_⟩
    calc (u : O) * ϖ ^ v = (u : O) * (ϖ ^ n * ϖ ^ (v - n)) := by
          rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_not_lt hge)]
      _ = ϖ ^ n * ((u : O) * ϖ ^ (v - n)) := by ring
  refine ⟨v, u, hv_lt, rfl, le_antisymm (sSup_le ?_) ?_⟩
  · rintro _ ⟨d, rfl, y, hy⟩
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hy)
    rw [Nat.cast_le]; by_contra hlt
    have hdiv : ϖ ^ (v + 1) ∣ (u : O) * ϖ ^ v := by
      rw [show (u : O) * ϖ ^ v = ϖ ^ d * z - ϖ ^ n * q by linear_combination -hq]
      exact dvd_sub (dvd_mul_of_dvd_left (pow_dvd_pow ϖ (by omega)) z)
        (dvd_mul_of_dvd_left (pow_dvd_pow ϖ (by omega)) q)
    obtain ⟨t, ht⟩ := hdiv
    have hmul : (u : O) = ϖ * t := mul_left_cancel₀ (pow_ne_zero v hϖ.ne_zero)
      (by calc ϖ ^ v * (u : O) = (u : O) * ϖ ^ v := mul_comm _ _
            _ = ϖ ^ v * (ϖ * t) := by rw [ht, pow_succ, mul_assoc])
    exact hϖ.not_isUnit (isUnit_of_dvd_unit ⟨t, hmul⟩ u.isUnit)
  · refine le_dvrDivIndex_of_pow_smul (y := Ideal.Quotient.mk (Ideal.span {ϖ ^ n}) (u : O)) ?_
    change Ideal.Quotient.mk (Ideal.span {ϖ ^ n}) (ϖ ^ v * (u : O)) = _; rw [mul_comm]

/-- Exact $\mathcal{O}$-length of `(ϖ ^ m) • ⊤` in `O ⧸ (ϖ ^ n)` is `n - m` for `m ≤ n`. -/
theorem dvrLen_pow_smul_top_quot {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] {ϖ : O} (hϖ : Irreducible ϖ) {m n : ℕ} (hmn : m ≤ n) :
    dvrLen O ↥((ϖ ^ m) • (⊤ : Submodule O (O ⧸ Ideal.span {ϖ ^ n}))) = n - m := by
  let R := O ⧸ Ideal.span {ϖ ^ n}
  let f : (O ⧸ Ideal.span {ϖ ^ (n - m)}) →ₗ[O] R :=
    PaperLib.NumberTheory.Iwasawa.KatoSelmer.kolyvaginScaleQuotMap ϖ (Nat.sub_le n m)
  have hf_inj := PaperLib.NumberTheory.Iwasawa.KatoSelmer.kolyvaginScaleQuotMap_injective
    hϖ.ne_zero (Nat.sub_le n m)
  have hrng : LinearMap.range f = (ϖ ^ m) • (⊤ : Submodule O R) := by
    ext q; rw [LinearMap.mem_range, Submodule.mem_smul_pointwise_iff_exists]
    constructor
    · rintro ⟨a, rfl⟩; obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
      refine ⟨Ideal.Quotient.mk (Ideal.span {ϖ ^ n}) x, trivial, ?_⟩
      change Ideal.Quotient.mk (Ideal.span {ϖ ^ n}) (ϖ ^ m * x) =
        Ideal.Quotient.mk (Ideal.span {ϖ ^ n}) (ϖ ^ (n - (n - m)) * x)
      rw [Nat.sub_sub_self hmn]
    · rintro ⟨y, -, rfl⟩; obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      refine ⟨Ideal.Quotient.mk (Ideal.span {ϖ ^ (n - m)}) x, ?_⟩
      change Ideal.Quotient.mk (Ideal.span {ϖ ^ n}) (ϖ ^ (n - (n - m)) * x) =
        Ideal.Quotient.mk (Ideal.span {ϖ ^ n}) (ϖ ^ m * x)
      rw [Nat.sub_sub_self hmn]
  rw [← dvrLen_congr ((LinearEquiv.ofInjective f hf_inj).trans (LinearEquiv.ofEq _ _ hrng))]
  exact (dvrLen_quotient_span_pow hϖ (n - m)).2

/-- Submodule classification and orthogonal-complement divisibility in `O ⧸ Ideal.span {ϖ ^ n}`:
every `O`-submodule `J ≤ O ⧸ (ϖ ^ n)` equals `(ϖ ^ (n - dvrLen O J)) • ⊤`, and any `a` killing `J`
belongs to `(ϖ ^ dvrLen O J) • ⊤`. -/
theorem dvrQuot_submodule_and_annihilator_length {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] {ϖ : O} (hϖ : Irreducible ϖ) {n : ℕ}
    (J : Submodule O (O ⧸ Ideal.span {ϖ ^ n})) :
    let R := O ⧸ Ideal.span {ϖ ^ n}
    J = (ϖ ^ (n - dvrLen O J)) • (⊤ : Submodule O R) ∧
      ∀ a : R, (∀ b ∈ J, a * b = 0) → a ∈ (ϖ ^ dvrLen O J) • (⊤ : Submodule O R) := by
  intro R
  let π : O →ₗ[O] R := (Ideal.Quotient.mkₐ O (Ideal.span {ϖ ^ n})).toLinearMap
  let I : Ideal O := J.comap π
  have hϖn_mem : ϖ ^ n ∈ I := by
    change Ideal.Quotient.mk (Ideal.span {ϖ ^ n}) (ϖ ^ n) ∈ J
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)]; exact J.zero_mem
  have hI_ne : I ≠ ⊥ := fun hbot ↦
    pow_ne_zero n hϖ.ne_zero ((Submodule.mem_bot O).mp (hbot ▸ hϖn_mem))
  obtain ⟨k, hk⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hI_ne hϖ
  have hkn : k ≤ n := by
    have hdvd : ϖ ^ k ∣ ϖ ^ n := Ideal.mem_span_singleton.mp (hk ▸ hϖn_mem)
    have hle := IsDiscreteValuationRing.addVal_le_iff_dvd.mpr hdvd
    rw [hϖ.addVal_pow k, hϖ.addVal_pow n, ENat.natCast_le_natCast] at hle; exact hle
  have hJ_eq : J = (ϖ ^ k) • (⊤ : Submodule O R) := by
    ext q; obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [Submodule.mem_smul_pointwise_iff_exists]
    constructor
    · intro hq
      have hqI : x ∈ I := hq
      rw [hk, Ideal.mem_span_singleton] at hqI
      obtain ⟨c, rfl⟩ := hqI
      exact ⟨Ideal.Quotient.mk (Ideal.span {ϖ ^ n}) c, trivial, rfl⟩
    · rintro ⟨y, -, hy⟩; obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [← hy]; change Ideal.Quotient.mk (Ideal.span {ϖ ^ n}) (ϖ ^ k * c) ∈ J
      exact (hk.symm ▸ Ideal.mem_span_singleton.mpr ⟨c, rfl⟩ : ϖ ^ k * c ∈ I)
  have hlen : dvrLen O J = n - k := by rw [hJ_eq, dvrLen_pow_smul_top_quot hϖ hkn]
  refine ⟨by rw [hlen, Nat.sub_sub_self hkn]; exact hJ_eq, fun a ha ↦ ?_⟩
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  have hgen : Ideal.Quotient.mk (Ideal.span {ϖ ^ n}) (ϖ ^ k) ∈ J :=
    (show ϖ ^ k ∈ I from hk.symm ▸ Ideal.mem_span_singleton_self _)
  have hprod := ha _ hgen
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton,
    show ϖ ^ n = ϖ ^ (n - k) * ϖ ^ k by rw [← pow_add, Nat.sub_add_cancel hkn]] at hprod
  obtain ⟨z, rfl⟩ := (mul_dvd_mul_iff_right (pow_ne_zero k hϖ.ne_zero)).mp hprod
  rw [hlen, Submodule.mem_smul_pointwise_iff_exists]
  exact ⟨Ideal.Quotient.mk (Ideal.span {ϖ ^ n}) z, trivial, rfl⟩

/-- Exact annihilator length in `O ⧸ Ideal.span {ϖ ^ n}`: for nonzero `a : O ⧸ (ϖ ^ n)`, the
annihilator `{b | a * b = 0}` has exact $\mathcal{O}$-length `(dvrDivIndex ϖ a).toNat`. -/
theorem dvrLen_annihilator_quot_eq_divIndex {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] {ϖ : O} (hϖ : Irreducible ϖ) {n : ℕ}
    {a : O ⧸ Ideal.span {ϖ ^ n}} (ha : a ≠ 0) :
    dvrLen O (LinearMap.ker (LinearMap.mulLeft O a)) = (dvrDivIndex ϖ a).toNat := by
  let R := O ⧸ Ideal.span {ϖ ^ n}
  obtain ⟨v, u, hv_lt, ha_eq, hv_idx⟩ := dvrQuot_eq_unit_mul_pow_and_divIndex hϖ ha
  have hsplit : ϖ ^ v * ϖ ^ (n - v) = ϖ ^ n := by rw [← pow_add, Nat.add_sub_of_le hv_lt.le]
  have hker : LinearMap.ker (LinearMap.mulLeft O a) = (ϖ ^ (n - v)) • (⊤ : Submodule O R) := by
    ext b; rw [LinearMap.mem_ker, LinearMap.mulLeft_apply, Submodule.mem_smul_pointwise_iff_exists]
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective b
    constructor
    · intro h0; rw [ha_eq] at h0
      obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp
        (show Ideal.Quotient.mk (Ideal.span {ϖ ^ n}) ((u : O) * ϖ ^ v * x) = 0 from h0))
      have hx : x = ϖ ^ (n - v) * (↑u⁻¹ * q) := mul_left_cancel₀ (pow_ne_zero v hϖ.ne_zero) <| by
        have h1 : (↑u⁻¹ : O) * ((u : O) * ϖ ^ v * x) = ϖ ^ v * x := by
          rw [← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul]
        rw [← h1, hq, ← hsplit]; ring
      exact ⟨Ideal.Quotient.mk (Ideal.span {ϖ ^ n}) (↑u⁻¹ * q), trivial, by rw [hx]; rfl⟩
    · rintro ⟨y, -, hy⟩; obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [← hy, ha_eq]
      change Ideal.Quotient.mk (Ideal.span {ϖ ^ n}) ((u : O) * ϖ ^ v * (ϖ ^ (n - v) * t)) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact ⟨(u : O) * t, by rw [← hsplit]; ring⟩
  rw [hker, dvrLen_pow_smul_top_quot hϖ (Nat.sub_le n v), hv_idx, ENat.toNat_natCast]; omega

/-- Canonical ring isomorphism `(ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ n}) ≃+* ZMod (p ^ n)`. -/
@[expose] def padicIntQuotEquivZMod (p n : ℕ) [Fact p.Prime] :
    (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ n}) ≃+* ZMod (p ^ n) :=
  (Ideal.quotEquivOfEq (PadicInt.ker_toZModPow n).symm).trans
    (RingHom.quotientKerEquivOfSurjective (ZMod.ringHom_surjective (PadicInt.toZModPow n)))

/-- Bridge between `dvrLen ℤ_[p]` and `RubinEulerSystem.modLength p n` on `ZMod (p ^ n)`-modules
viewed as `ℤ_[p]`-modules along `PadicInt.toZModPow n`. -/
theorem dvrLen_padicInt_eq_rubinModLength {p n : ℕ} [Fact p.Prime] (M : Type*) [AddCommGroup M]
    [Module (ZMod (p ^ n)) M] :
    let _ : Module ℤ_[p] M := Module.compHom M (PadicInt.toZModPow n)
    dvrLen ℤ_[p] M = PaperLib.NumberTheory.Iwasawa.RubinEulerSystem.modLength p n M := by
  let _ : Module ℤ_[p] M := Module.compHom M (PadicInt.toZModPow n)
  have hsurj : Function.Surjective (PadicInt.toZModPow n : ℤ_[p] →+* ZMod (p ^ n)) :=
    ZMod.ringHom_surjective _
  let hiso : Submodule (ZMod (p ^ n)) M ≃o Submodule ℤ_[p] M :=
    { toFun := fun N ↦ ⟨⟨⟨N, N.add_mem'⟩, N.zero_mem'⟩, fun a _ hx ↦
        N.smul_mem (PadicInt.toZModPow n a) hx⟩
      invFun := fun N ↦ ⟨⟨⟨N, N.add_mem'⟩, N.zero_mem'⟩, fun z _ hx ↦ by
        obtain ⟨a, rfl⟩ := hsurj z; exact N.smul_mem a hx⟩
      left_inv := fun _ ↦ by ext; rfl
      right_inv := fun _ ↦ by ext; rfl
      map_rel_iff' := Iff.rfl }
  have hlen : Module.length ℤ_[p] M = Module.length (ZMod (p ^ n)) M := by
    rw [Module.length_eq_height, Module.length_eq_height]
    simpa only [TopHomClass.map_top] using
      Order.height_orderIso hiso (⊤ : Submodule (ZMod (p ^ n)) M)
  exact congrArg ENat.toNat hlen

end DVRLengthAndDivisibility

/-! ### 2. Global Poitou–Tate / Brauer Reciprocity Pairing Drop -/

section PoitouTateAndBrauerPairingDrop

/-- **Bridge from `BrauerReciprocityLaw.SatisfiesBrauerSumZero` to
`NumberTheory.SatisfiesGlobalReciprocity`**: any cup product factoring through a global $H^2$
satisfying `BrauerReciprocityLaw.SatisfiesBrauerSumZero` satisfies
`NumberTheory.SatisfiesGlobalReciprocity`. -/
theorem brauerSumZero_to_globalReciprocity {R V Hglob H1 H2 : Type*} [CommRing R]
    [AddCommGroup Hglob] [Module R Hglob] [AddCommGroup H1] [Module R H1]
    [AddCommGroup H2] [Module R H2]
    {Hloc L1 L2 : V → Type*}
    [∀ v, AddCommGroup (Hloc v)] [∀ v, Module R (Hloc v)]
    [∀ v, AddCommGroup (L1 v)] [∀ v, Module R (L1 v)]
    [∀ v, AddCommGroup (L2 v)] [∀ v, Module R (L2 v)]
    (inv : ∀ v : V, Hloc v →ₗ[R] R) (res : ∀ v : V, Hglob →ₗ[R] Hloc v)
    (hBrauer : PaperLib.NumberTheory.Iwasawa.BrauerReciprocityLaw.SatisfiesBrauerSumZero inv res)
    (loc₁ : ∀ v : V, H1 →ₗ[R] L1 v) (loc₂ : ∀ v : V, H2 →ₗ[R] L2 v)
    (cupGlob : H1 →ₗ[R] H2 →ₗ[R] Hglob) (cupLoc : ∀ v : V, L1 v →ₗ[R] L2 v →ₗ[R] Hloc v)
    (hnat : ∀ (v : V) (x : H1) (y : H2), res v (cupGlob x y) = cupLoc v (loc₁ v x) (loc₂ v y)) :
    NumberTheory.SatisfiesGlobalReciprocity
      (fun v : V ↦ LinearMap.compr₂ (cupLoc v) (inv v)) loc₁ loc₂ := by
  intro x y
  have hfun : (fun v : V ↦ (LinearMap.compr₂ (cupLoc v) (inv v)) (loc₁ v x) (loc₂ v y)) =
      fun v : V ↦ inv v (res v (cupGlob x y)) :=
    funext fun v ↦ by change inv v (cupLoc v (loc₁ v x) (loc₂ v y)) = _; rw [hnat v x y]
  rw [hfun]; exact hBrauer (cupGlob x y)

/-- **Bridge from `NumberTheory.SatisfiesGlobalReciprocity` to
`RubinEulerSystem.LocalGlobalReciprocity`** over a finite place set `S : Finset V`. -/
@[expose] def globalReciprocityToRubinLocalGlobal {p k : ℕ} {V H X : Type*}
    [AddCommGroup H] [Module (ZMod (p ^ k)) H] [AddCommGroup X] [Module (ZMod (p ^ k)) X]
    {L Ldual : V → Type*}
    [∀ v, AddCommGroup (L v)] [∀ v, Module (ZMod (p ^ k)) (L v)]
    [∀ v, AddCommGroup (Ldual v)] [∀ v, Module (ZMod (p ^ k)) (Ldual v)]
    (B : ∀ v : V, L v →ₗ[ZMod (p ^ k)] Ldual v →ₗ[ZMod (p ^ k)] ZMod (p ^ k))
    (loc : ∀ v : V, H →ₗ[ZMod (p ^ k)] L v) (dualLoc : ∀ v : V, X →ₗ[ZMod (p ^ k)] Ldual v)
    (hrec : NumberTheory.SatisfiesGlobalReciprocity B loc dualLoc) (S : Finset V)
    (hsupp : ∀ (κ : H) (φ : X) (v : V), v ∉ S → B v (loc v κ) (dualLoc v φ) = 0) :
    PaperLib.NumberTheory.Iwasawa.RubinEulerSystem.LocalGlobalReciprocity p k
      (ι := S) H X (fun v ↦ L v.1) (fun v ↦ Ldual v.1) where
  loc v := loc v.1
  dualLoc v := dualLoc v.1
  pairing v := B v.1
  reciprocity κ φ := by
    have hs : Function.support (fun v : V ↦ B v (loc v κ) (dualLoc v φ)) ⊆ (S : Set V) :=
      fun v hv ↦ by by_contra hvS; exact hv (hsupp κ φ v hvS)
    have h0 := (hrec κ φ).2
    rw [finsum_eq_sum_of_support_subset _ hs] at h0
    rw [Finset.univ_eq_attach, Finset.sum_attach S (fun v ↦ B v (loc v κ) (dualLoc v φ))]
    exact h0

variable {O V Hglob HglobDual : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [AddCommGroup Hglob] [Module O Hglob] [AddCommGroup HglobDual] [Module O HglobDual]
  {Hloc HlocDual : V → Type*}
  [∀ v, AddCommGroup (Hloc v)] [∀ v, Module O (Hloc v)]
  [∀ v, AddCommGroup (HlocDual v)] [∀ v, Module O (HlocDual v)]

/-- Dual Selmer localization at a place `ℓ` composed with the finite-condition trivialization
`eFin : F^*_ℓ ≃ₗ[O] O ⧸ Ideal.span {ϖ ^ n}`. -/
@[expose] def dualSelmerLocAt {ϖ : O} {n : ℕ}
    (B : ∀ v : V, Hloc v →ₗ[O] HlocDual v →ₗ[O] (O ⧸ Ideal.span {ϖ ^ n}))
    (locDual : ∀ v : V, HglobDual →ₗ[O] HlocDual v)
    (F : NumberTheory.LinearSelmerStructure O Hloc) (ℓ : V)
    (eFin : ((NumberTheory.dualSelmerStructure B F).localCond ℓ) ≃ₗ[O] (O ⧸ Ideal.span {ϖ ^ n})) :
    NumberTheory.selmerModule locDual (NumberTheory.dualSelmerStructure B F) →ₗ[O]
      (O ⧸ Ideal.span {ϖ ^ n}) :=
  eFin.toLinearMap.comp
    ({ toFun := fun φ ↦ ⟨locDual ℓ φ.1, NumberTheory.mem_selmerModule_iff.mp φ.2 ℓ⟩
       map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
       map_smul' := fun r φ ↦ Subtype.ext ((locDual ℓ).map_smul r φ.1) } :
      NumberTheory.selmerModule locDual (NumberTheory.dualSelmerStructure B F) →ₗ[O]
        (NumberTheory.dualSelmerStructure B F).localCond ℓ)

omit [IsDomain O] [IsDiscreteValuationRing O] in
/-- Explicit formula for `dualSelmerLocAt` on a dual Selmer element. -/
@[simp]
theorem dualSelmerLocAt_apply {ϖ : O} {n : ℕ}
    (B : ∀ v : V, Hloc v →ₗ[O] HlocDual v →ₗ[O] (O ⧸ Ideal.span {ϖ ^ n}))
    (locDual : ∀ v : V, HglobDual →ₗ[O] HlocDual v)
    (F : NumberTheory.LinearSelmerStructure O Hloc) (ℓ : V)
    (eFin : ((NumberTheory.dualSelmerStructure B F).localCond ℓ) ≃ₗ[O] (O ⧸ Ideal.span {ϖ ^ n}))
    (φ : NumberTheory.selmerModule locDual (NumberTheory.dualSelmerStructure B F)) :
    dualSelmerLocAt B locDual F ℓ eFin φ =
      eFin ⟨locDual ℓ φ.1, NumberTheory.mem_selmerModule_iff.mp φ.2 ℓ⟩ := rfl

omit [IsDomain O] [IsDiscreteValuationRing O] in
private theorem selmer_strictify_ker_len {ϖ : O} {n : ℕ}
    (B : ∀ v : V, Hloc v →ₗ[O] HlocDual v →ₗ[O] (O ⧸ Ideal.span {ϖ ^ n}))
    (locDual : ∀ v : V, HglobDual →ₗ[O] HlocDual v)
    (F : NumberTheory.LinearSelmerStructure O Hloc) (ℓ : V)
    (eFin : ((NumberTheory.dualSelmerStructure B F).localCond ℓ) ≃ₗ[O] (O ⧸ Ideal.span {ϖ ^ n})) :
    let Fstar := NumberTheory.dualSelmerStructure B F
    dvrLen O (LinearMap.ker (dualSelmerLocAt B locDual F ℓ eFin)) =
      dvrLen O (NumberTheory.selmerModule locDual (Fstar.strictify {ℓ})) := by
  intro Fstar
  let Sel := NumberTheory.selmerModule locDual Fstar
  let locDual_ℓ := dualSelmerLocAt B locDual F ℓ eFin
  have hker_eq : (LinearMap.ker locDual_ℓ).map Sel.subtype =
      NumberTheory.selmerModule locDual (Fstar.strictify {ℓ}) := by
    ext x
    simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype,
      NumberTheory.mem_selmerModule_strictify_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨y, hy⟩, h0, rfl⟩
      refine ⟨hy, fun v hv ↦ ?_⟩; subst hv
      exact congrArg Subtype.val (eFin.injective (h0.trans (map_zero eFin).symm))
    · rintro ⟨hxSel, hx0⟩
      refine ⟨⟨x, hxSel⟩, ?_, rfl⟩
      rw [show locDual_ℓ ⟨x, hxSel⟩ =
        eFin ⟨locDual ℓ x, NumberTheory.mem_selmerModule_iff.mp hxSel ℓ⟩ from rfl]
      rw [show (⟨locDual ℓ x, NumberTheory.mem_selmerModule_iff.mp hxSel ℓ⟩ :
        Fstar.localCond ℓ) = 0 from Subtype.ext (hx0 ℓ rfl), map_zero]
  have hinj : Function.Injective (Sel.subtype.comp (LinearMap.ker locDual_ℓ).subtype) :=
    (Submodule.subtype_injective _).comp (Submodule.subtype_injective _)
  have hrng : LinearMap.range (Sel.subtype.comp (LinearMap.ker locDual_ℓ).subtype) =
      NumberTheory.selmerModule locDual (Fstar.strictify {ℓ}) := by
    rw [← hker_eq]; ext x
    simp only [LinearMap.mem_range, LinearMap.comp_apply, Submodule.coe_subtype,
      Submodule.mem_map, LinearMap.mem_ker]
    exact ⟨fun ⟨⟨⟨y, hy⟩, hy0⟩, hyx⟩ ↦ ⟨⟨y, hy⟩, hy0, hyx⟩,
      fun ⟨⟨y, hy⟩, hy0, hyx⟩ ↦ ⟨⟨⟨y, hy⟩, hy0⟩, hyx⟩⟩
  exact dvrLen_congr ((LinearEquiv.ofInjective _ hinj).trans (LinearEquiv.ofEq _ _ hrng))

/-- **Global Poitou–Tate Reciprocity Pairing Drop over a DVR `(O, ϖ)`**:
from `SatisfiesGlobalReciprocity B loc locDual` into `R_n = O ⧸ (ϖ ^ n)`, dual Selmer
`Sel = selmerModule locDual (dualSelmerStructure B F)`, `ℓ`-strictified `Sel^{(ℓ)}`, and a relaxed
Kolyvagin class `κ_ℓ : selmerModule loc (F.relax {ℓ})` with nonzero `s_ℓ = eSing (mk (loc ℓ κ_ℓ))`:
1. Single-prime pairing annihilation `s_ℓ * locDual_ℓ φ = 0`,
2. Exact length split `dvrLen O Sel = dvrLen O Sel^{(ℓ)} + r`,
3. Reciprocity valuation bound `r ≤ (dvrDivIndex ϖ s_ℓ).toNat` and index drop
   `dvrDivIndex ϖ κ_ℓ + r ≤ dvrDivIndex ϖ s_ℓ`,
4. Local detection drop `dvrLen O Sel^{(ℓ)} ≤ dvrLen O Sel - dvrLen O (span {ψ})` (strict `<` when
   `ψ ≠ 0`). -/
theorem poitouTate_primeStep_length_drop {ϖ : O} (hϖ : Irreducible ϖ) {n : ℕ}
    (B : ∀ v : V, Hloc v →ₗ[O] HlocDual v →ₗ[O] (O ⧸ Ideal.span {ϖ ^ n}))
    (loc : ∀ v : V, Hglob →ₗ[O] Hloc v) (locDual : ∀ v : V, HglobDual →ₗ[O] HlocDual v)
    (hrec : NumberTheory.SatisfiesGlobalReciprocity B loc locDual)
    (F : NumberTheory.LinearSelmerStructure O Hloc) (ℓ : V)
    (eSing : (Hloc ℓ ⧸ F.localCond ℓ) ≃ₗ[O] (O ⧸ Ideal.span {ϖ ^ n}))
    (eFin : ((NumberTheory.dualSelmerStructure B F).localCond ℓ) ≃ₗ[O] (O ⧸ Ideal.span {ϖ ^ n}))
    (hpair : ∀ (z : Hloc ℓ) (y : (NumberTheory.dualSelmerStructure B F).localCond ℓ),
      B ℓ z y.1 = eSing (Submodule.Quotient.mk z) * eFin y)
    (hfl : IsFiniteLength O
      (NumberTheory.selmerModule locDual (NumberTheory.dualSelmerStructure B F)))
    (htorsH : ∀ x : NumberTheory.selmerModule loc (F.relax {ℓ}), (ϖ ^ n) • x = 0)
    (κ_ℓ : NumberTheory.selmerModule loc (F.relax {ℓ}))
    (hs_ne : eSing (Submodule.Quotient.mk (loc ℓ κ_ℓ.1)) ≠ 0) :
    let Fstar := NumberTheory.dualSelmerStructure B F
    let Sel := NumberTheory.selmerModule locDual Fstar
    let Sel_ℓ := NumberTheory.selmerModule locDual (Fstar.strictify {ℓ})
    let locDual_ℓ := dualSelmerLocAt B locDual F ℓ eFin
    let r := dvrLen O (LinearMap.range locDual_ℓ)
    let s_ℓ := eSing (Submodule.Quotient.mk (loc ℓ κ_ℓ.1))
    (∀ φ : Sel, s_ℓ * locDual_ℓ φ = 0) ∧
      dvrLen O Sel = dvrLen O Sel_ℓ + r ∧
      r ≤ (dvrDivIndex ϖ s_ℓ).toNat ∧
      dvrDivIndex ϖ κ_ℓ + (r : ℕ∞) ≤ dvrDivIndex ϖ s_ℓ ∧
      (∀ (ψ : Sel), (∀ a : O, locDual_ℓ (a • ψ) = 0 → a • ψ = 0) →
        dvrLen O Sel_ℓ ≤ dvrLen O Sel - dvrLen O (Submodule.span O ({ψ} : Set Sel)) ∧
        (ψ ≠ 0 → dvrLen O Sel_ℓ < dvrLen O Sel)) := by
  intro Fstar Sel Sel_ℓ locDual_ℓ r s_ℓ
  have hflR : IsFiniteLength O (O ⧸ Ideal.span {ϖ ^ n}) := Module.length_ne_top_iff.mp
    (by rw [(dvrLen_quotient_span_pow hϖ n).1]; exact ENat.natCast_ne_top n)
  have hortho : ∀ (y : NumberTheory.selmerModule loc (F.relax {ℓ})) (φ : Sel),
      eSing (Submodule.Quotient.mk (loc ℓ y.1)) * locDual_ℓ φ = 0 := fun y φ ↦ by
    change eSing (Submodule.Quotient.mk (loc ℓ y.1)) *
      eFin ⟨locDual ℓ φ.1, NumberTheory.mem_selmerModule_iff.mp φ.2 ℓ⟩ = 0
    rw [← hpair (loc ℓ y.1) ⟨locDual ℓ φ.1, NumberTheory.mem_selmerModule_iff.mp φ.2 ℓ⟩]
    exact NumberTheory.localPairing_eq_zero_of_mem_relax_singleton hrec ℓ y.2 φ.2
  have hadd : dvrLen O Sel = dvrLen O Sel_ℓ + r := by
    rw [← selmer_strictify_ker_len B locDual F ℓ eFin]; exact dvrLen_eq_add_ker_range hfl locDual_ℓ
  have hdiv_all : ∀ y : NumberTheory.selmerModule loc (F.relax {ℓ}),
      eSing (Submodule.Quotient.mk (loc ℓ y.1)) ∈
        (ϖ ^ r) • (⊤ : Submodule O (O ⧸ Ideal.span {ϖ ^ n})) := fun y ↦
    (dvrQuot_submodule_and_annihilator_length hϖ (LinearMap.range locDual_ℓ)).2 _
      (by rintro _ ⟨φ, rfl⟩; exact hortho y φ)
  obtain ⟨_, _, _, _, hv_idx⟩ := dvrQuot_eq_unit_mul_pow_and_divIndex hϖ hs_ne
  have hr_le : r ≤ (dvrDivIndex ϖ s_ℓ).toNat := by
    have hdiv := hdiv_all κ_ℓ
    rw [Submodule.mem_smul_pointwise_iff_exists] at hdiv
    obtain ⟨w, -, hw⟩ := hdiv
    have hle := le_dvrDivIndex_of_pow_smul hw
    rw [hv_idx, ENat.toNat_natCast]; rw [hv_idx] at hle; exact Nat.cast_le.mp hle
  have hκ_ne : κ_ℓ ≠ 0 := fun h0 ↦ hs_ne
    (by rw [h0, ZeroMemClass.coe_zero, map_zero, Submodule.Quotient.mk_zero, map_zero])
  obtain ⟨_, hfin_κ, y, hy⟩ := exists_pow_dvrDivIndex_smul htorsH hκ_ne
  have hdrop : dvrDivIndex ϖ κ_ℓ + (r : ℕ∞) ≤ dvrDivIndex ϖ s_ℓ := by
    have hdiv := hdiv_all y
    rw [Submodule.mem_smul_pointwise_iff_exists] at hdiv
    obtain ⟨w, -, hw⟩ := hdiv
    rw [← ENat.natCast_toNat hfin_κ, ← Nat.cast_add]
    refine le_dvrDivIndex_of_pow_smul (y := w) ?_
    calc (ϖ ^ ((dvrDivIndex ϖ κ_ℓ).toNat + r)) • w
        = (ϖ ^ (dvrDivIndex ϖ κ_ℓ).toNat) • ((ϖ ^ r) • w) := by rw [pow_add, mul_smul]
      _ = (ϖ ^ (dvrDivIndex ϖ κ_ℓ).toNat) • eSing (Submodule.Quotient.mk (loc ℓ y.1)) := by rw [hw]
      _ = s_ℓ := by
        rw [← map_smul, ← Submodule.Quotient.mk_smul, ← map_smul]
        exact congrArg (fun t : NumberTheory.selmerModule loc (F.relax {ℓ}) ↦
          eSing (Submodule.Quotient.mk (loc ℓ t.1))) hy
  refine ⟨hortho κ_ℓ, hadd, hr_le, hdrop, fun ψ hinj ↦ ?_⟩
  have hfl_span := isFiniteLength_of_injective hfl
    (Submodule.span O ({ψ} : Set Sel)).subtype (Submodule.subtype_injective _)
  have hfl_rng := isFiniteLength_of_injective hflR
    (LinearMap.range locDual_ℓ).subtype (Submodule.subtype_injective _)
  have hspan_le : dvrLen O (Submodule.span O ({ψ} : Set Sel)) ≤ r := by
    have hf : Function.Injective (locDual_ℓ.rangeRestrict.comp
        (Submodule.span O ({ψ} : Set Sel)).subtype) := by
      rw [injective_iff_map_eq_zero]; rintro ⟨z, hz⟩ hz0
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hz
      exact Subtype.ext (hinj a (congrArg Subtype.val hz0))
    have hle := Module.length_le_of_injective _ hf
    rw [← dvrLen_coe_eq O _ hfl_span, ← dvrLen_coe_eq O _ hfl_rng] at hle; exact Nat.cast_le.mp hle
  refine ⟨by omega, fun hψ ↦ ?_⟩
  have hnt : Nontrivial (Submodule.span O ({ψ} : Set Sel)) :=
    ⟨⟨⟨ψ, Submodule.subset_span rfl⟩, 0, fun h ↦ hψ (congrArg Subtype.val h)⟩⟩
  have hpos := (dvrLen_pos_iff O _ hfl_span).mpr hnt
  omega

/-- **Exact Poitou–Tate / Local Tate Duality Length Drop**:
under exact local Tate orthogonality at `ℓ` (`range(locDual ℓ |_{Sel}) = {b | s_ℓ * b = 0}`),
`dvrLen O Sel^{(ℓ)} = dvrLen O Sel - ord_ϖ(s_ℓ)` and
`dvrLen O Sel^{(ℓ)} ≤ dvrLen O Sel - ord_ϖ(s_ℓ)` (strict `<` whenever `1 ≤ ord_ϖ(s_ℓ)`). -/
theorem poitouTate_exact_length_drop_le {ϖ : O} (hϖ : Irreducible ϖ) {n : ℕ}
    (B : ∀ v : V, Hloc v →ₗ[O] HlocDual v →ₗ[O] (O ⧸ Ideal.span {ϖ ^ n}))
    (loc : ∀ v : V, Hglob →ₗ[O] Hloc v) (locDual : ∀ v : V, HglobDual →ₗ[O] HlocDual v)
    (F : NumberTheory.LinearSelmerStructure O Hloc) (ℓ : V)
    (eSing : (Hloc ℓ ⧸ F.localCond ℓ) ≃ₗ[O] (O ⧸ Ideal.span {ϖ ^ n}))
    (eFin : ((NumberTheory.dualSelmerStructure B F).localCond ℓ) ≃ₗ[O] (O ⧸ Ideal.span {ϖ ^ n}))
    (hfl : IsFiniteLength O
      (NumberTheory.selmerModule locDual (NumberTheory.dualSelmerStructure B F)))
    {κ_ℓ : Hglob} (hs_ne : eSing (Submodule.Quotient.mk (loc ℓ κ_ℓ)) ≠ 0)
    (hexact : ∀ b : O ⧸ Ideal.span {ϖ ^ n},
      (∃ φ : NumberTheory.selmerModule locDual (NumberTheory.dualSelmerStructure B F),
        eFin ⟨locDual ℓ φ.1, NumberTheory.mem_selmerModule_iff.mp φ.2 ℓ⟩ = b) ↔
      eSing (Submodule.Quotient.mk (loc ℓ κ_ℓ)) * b = 0) :
    let Fstar := NumberTheory.dualSelmerStructure B F
    let Sel := NumberTheory.selmerModule locDual Fstar
    let Sel_ℓ := NumberTheory.selmerModule locDual (Fstar.strictify {ℓ})
    let s_ℓ := eSing (Submodule.Quotient.mk (loc ℓ κ_ℓ))
    dvrLen O Sel_ℓ = dvrLen O Sel - (dvrDivIndex ϖ s_ℓ).toNat ∧
      dvrLen O Sel_ℓ ≤ dvrLen O Sel - (dvrDivIndex ϖ s_ℓ).toNat ∧
      (1 ≤ (dvrDivIndex ϖ s_ℓ).toNat → dvrLen O Sel_ℓ < dvrLen O Sel) := by
  intro Fstar Sel Sel_ℓ s_ℓ
  let locDual_ℓ := dualSelmerLocAt B locDual F ℓ eFin
  have hrng_eq : LinearMap.range locDual_ℓ = LinearMap.ker (LinearMap.mulLeft O s_ℓ) :=
    Submodule.ext hexact
  have hadd := dvrLen_eq_add_ker_range hfl locDual_ℓ
  rw [selmer_strictify_ker_len B locDual F ℓ eFin, hrng_eq,
    dvrLen_annihilator_quot_eq_divIndex hϖ hs_ne] at hadd
  change dvrLen O Sel = dvrLen O Sel_ℓ + (dvrDivIndex ϖ s_ℓ).toNat at hadd
  exact ⟨by omega, by omega, fun h1 ↦ by omega⟩

/-- Direct bridge to `RubinEulerSystem.primeStep_descent_exact_eq` in `≤`-drop form over
`ZMod (p ^ k)`. -/
theorem rubin_exact_length_drop_le {p k : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι]
    {H X : Type*} {L Ldual : ι → Type*}
    [AddCommGroup H] [Module (ZMod (p ^ k)) H] [AddCommGroup X] [Module (ZMod (p ^ k)) X]
    [Finite X]
    [∀ v, AddCommGroup (L v)] [∀ v, Module (ZMod (p ^ k)) (L v)]
    [∀ v, AddCommGroup (Ldual v)] [∀ v, Module (ZMod (p ^ k)) (Ldual v)]
    (P : PaperLib.NumberTheory.Iwasawa.RubinEulerSystem.LocalGlobalReciprocity p k H X L Ldual)
    {ℓ : ι} (eL : L ℓ ≃ₗ[ZMod (p ^ k)] ZMod (p ^ k))
    (eLdual : Ldual ℓ ≃ₗ[ZMod (p ^ k)] ZMod (p ^ k))
    {κ' : H} (hs_ne : eL (P.loc ℓ κ') ≠ 0)
    (hgen : LinearMap.range (eL.toLinearMap.comp (P.loc ℓ)) = Ideal.span {eL (P.loc ℓ κ')})
    (hexact_ortho : ∀ b : ZMod (p ^ k),
      b ∈ LinearMap.range (eLdual.toLinearMap.comp (P.dualLoc ℓ)) ↔
        ∀ c ∈ LinearMap.range (eL.toLinearMap.comp (P.loc ℓ)), c * b = 0) :
    PaperLib.NumberTheory.Iwasawa.RubinEulerSystem.modLength p k (LinearMap.ker (P.dualLoc ℓ)) ≤
      PaperLib.NumberTheory.Iwasawa.RubinEulerSystem.modLength p k X -
        multiplicity p (eL (P.loc ℓ κ')).val := by
  have heq := PaperLib.NumberTheory.Iwasawa.RubinEulerSystem.primeStep_descent_exact_eq
    P eL eLdual hs_ne hgen hexact_ortho
  have hadd := PaperLib.NumberTheory.Iwasawa.RubinEulerSystem.modLength_eq_add_ker_range
    (P.dualLoc ℓ)
  omega

end PoitouTateAndBrauerPairingDrop

/-! ### 3. Strong-Induction Selmer Vanishing Closure and Rational Bloch–Kato Triviality -/

section InductiveSelmerClosure

/-- Every nontrivial finite-length `O`-module `M` annihilated by `ϖ ^ n` admits a nonzero element
`ψ : M` of maximal cyclic $\mathcal{O}$-length `dvrLen O (span {ψ})`. -/
theorem exists_max_dvr_elemLen {O M : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] {ϖ : O} (hϖ : Irreducible ϖ) {n : ℕ}
    [AddCommGroup M] [Module O M] (hfl : IsFiniteLength O M) [Nontrivial M]
    (htors : ∀ x : M, (ϖ ^ n) • x = 0) :
    ∃ ψ : M, ψ ≠ 0 ∧
      ∀ y : M, dvrLen O (Submodule.span O ({y} : Set M)) ≤
        dvrLen O (Submodule.span O ({ψ} : Set M)) := by
  classical
  have hfl_span : ∀ y : M, IsFiniteLength O (Submodule.span O ({y} : Set M)) := fun y ↦
    isFiniteLength_of_injective hfl _ (Submodule.subtype_injective _)
  have hbd : ∀ y : M, dvrLen O (Submodule.span O ({y} : Set M)) ≤ n := fun y ↦ by
    let f : (O ⧸ Ideal.span {ϖ ^ n}) →ₗ[O] Submodule.span O ({y} : Set M) :=
      Submodule.liftQ (Ideal.span {ϖ ^ n})
        { toFun := fun a ↦ ⟨a • y, Submodule.smul_mem _ a (Submodule.subset_span rfl)⟩
          map_add' := fun a b ↦ Subtype.ext (add_smul a b y)
          map_smul' := fun a b ↦ Subtype.ext (mul_smul a b y) }
        (fun a ha ↦ by
          obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp ha
          rw [LinearMap.mem_ker]; apply Subtype.ext
          change (ϖ ^ n * c) • y = 0; rw [mul_comm, mul_smul, htors y, smul_zero])
    have hf_surj : Function.Surjective f := fun ⟨_, hz⟩ ↦ by
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hz
      exact ⟨Ideal.Quotient.mk (Ideal.span {ϖ ^ n}) a, rfl⟩
    have hle := Module.length_le_of_surjective f hf_surj
    rw [(dvrLen_quotient_span_pow hϖ n).1, ← dvrLen_coe_eq O _ (hfl_span y)] at hle
    exact Nat.cast_le.mp hle
  let S : Finset ℕ := (Finset.range (n + 1)).filter fun k ↦
    ∃ y : M, dvrLen O (Submodule.span O ({y} : Set M)) = k
  obtain ⟨z₀, hz₀⟩ := exists_ne (0 : M)
  have hSne : S.Nonempty := ⟨dvrLen O (Submodule.span O ({z₀} : Set M)),
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hbd z₀)), z₀, rfl⟩⟩
  obtain ⟨ψ, hψ_len⟩ := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
  have hmax : ∀ y : M, dvrLen O (Submodule.span O ({y} : Set M)) ≤
      dvrLen O (Submodule.span O ({ψ} : Set M)) := fun y ↦ by
    rw [hψ_len]; exact Finset.le_max' S _ (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hbd y)), y, rfl⟩)
  have hnt0 : Nontrivial (Submodule.span O ({z₀} : Set M)) :=
    ⟨⟨⟨z₀, Submodule.subset_span rfl⟩, 0, fun h ↦ hz₀ (congrArg Subtype.val h)⟩⟩
  have hpos : 0 < dvrLen O (Submodule.span O ({ψ} : Set M)) :=
    lt_of_lt_of_le ((dvrLen_pos_iff O _ (hfl_span z₀)).mpr hnt0) (hmax z₀)
  refine ⟨ψ, fun h0 ↦ ?_, hmax⟩
  have hsub : Subsingleton (Submodule.span O ({ψ} : Set M)) := ⟨fun a b ↦ Subtype.ext <| by
    obtain ⟨_, hr⟩ := Submodule.mem_span_singleton.mp a.2
    obtain ⟨_, hs⟩ := Submodule.mem_span_singleton.mp b.2
    rw [← hr, ← hs, h0, smul_zero, smul_zero]⟩
  have := (dvrLen_eq_zero_iff O _ (hfl_span ψ)).mpr hsub
  omega

/-- **Inductive DVR Selmer-Order Bounding and Annihilation Theorem** (proved by strong induction
on `dvrLen O`): over any DVR `(O, ϖ)` and precision `n`, if a finite-length `ϖ ^ n`-torsion dual
Selmer module `X` admits Kolyvagin–Poitou–Tate descent steps with base Euler class `κ n₀`
detected by `baseLoc (κ n₀) ≠ 0`, then `Module.length O X ≤ dvrDivIndex ϖ (κ n₀)`,
`dvrLen O X ≤ (dvrDivIndex ϖ (κ n₀)).toNat ≤ (dvrDivIndex ϖ (baseLoc (κ n₀))).toNat`,
`ϖ ^ (dvrDivIndex ϖ (κ n₀)).toNat` annihilates `X`, and `dvrDivIndex ϖ (κ n₀) = 0` forces
`Subsingleton X`. -/
theorem inductive_dvr_selmer_length_le_divIndex {O Idx X : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] {ϖ : O} (hϖ : Irreducible ϖ) {n : ℕ}
    [AddCommGroup X] [Module O X] (hflX : IsFiniteLength O X)
    (htorsX : ∀ x : X, (ϖ ^ n) • x = 0)
    (SelDual : Idx → Submodule O X)
    (H : Idx → Type*) [∀ i, AddCommGroup (H i)] [∀ i, Module O (H i)]
    (htorsH : ∀ i (y : H i), (ϖ ^ n) • y = 0)
    (κ : ∀ i, H i) (n₀ : Idx) (htop : SelDual n₀ = ⊤)
    (baseLoc : H n₀ →ₗ[O] (O ⧸ Ideal.span {ϖ ^ n})) (hbase : baseLoc (κ n₀) ≠ 0)
    (hstep : ∀ (i : Idx), Nontrivial (SelDual i) → ∀ (ψ : SelDual i),
      ψ ≠ 0 →
      (∀ y : SelDual i, dvrLen O (Submodule.span O ({y} : Set (SelDual i))) ≤
        dvrLen O (Submodule.span O ({ψ} : Set (SelDual i)))) →
      κ i ≠ 0 →
      ∃ (i' : Idx) (locℓ : H i' →ₗ[O] (O ⧸ Ideal.span {ϖ ^ n}))
        (dualLocℓ : SelDual i →ₗ[O] (O ⧸ Ideal.span {ϖ ^ n})),
        (∀ (y : H i') (φ : SelDual i), locℓ y * dualLocℓ φ = 0) ∧
        SelDual i' = (LinearMap.ker dualLocℓ).map (SelDual i).subtype ∧
        (∀ a : O, dualLocℓ (a • ψ) = 0 → a • ψ = 0) ∧
        locℓ (κ i') ≠ 0 ∧
        dvrDivIndex ϖ (locℓ (κ i')) ≤ dvrDivIndex ϖ (κ i)) :
    Module.length O X ≤ dvrDivIndex ϖ (κ n₀) ∧
      dvrLen O X ≤ (dvrDivIndex ϖ (κ n₀)).toNat ∧
      (dvrDivIndex ϖ (κ n₀)).toNat ≤ (dvrDivIndex ϖ (baseLoc (κ n₀))).toNat ∧
      (∀ φ : X, (ϖ ^ (dvrDivIndex ϖ (κ n₀)).toNat) • φ = 0) ∧
      (dvrDivIndex ϖ (κ n₀) = 0 → Subsingleton X) := by
  have hflR : IsFiniteLength O (O ⧸ Ideal.span {ϖ ^ n}) := Module.length_ne_top_iff.mp
    (by rw [(dvrLen_quotient_span_pow hϖ n).1]; exact ENat.natCast_ne_top n)
  have hflSub : ∀ i : Idx, IsFiniteLength O (SelDual i) := fun i ↦
    isFiniteLength_of_injective hflX _ (Submodule.subtype_injective _)
  have hmain : ∀ L : ℕ, ∀ i : Idx, dvrLen O (SelDual i) = L → κ i ≠ 0 →
      dvrLen O (SelDual i) ≤ (dvrDivIndex ϖ (κ i)).toNat := by
    intro L
    induction L using Nat.strong_induction_on with
    | ind L ih =>
      intro i hL hκi
      rcases Nat.eq_zero_or_pos L with rfl | hLpos
      · omega
      · have hnt : Nontrivial (SelDual i) :=
          (dvrLen_pos_iff O (SelDual i) (hflSub i)).mp (hL ▸ hLpos)
        obtain ⟨ψ, hψ_ne, hψ_max⟩ :=
          exists_max_dvr_elemLen hϖ (hflSub i) (fun x : SelDual i ↦ Subtype.ext (htorsX x.1))
        obtain ⟨i', locℓ, dualLocℓ, hrec, hker_eq, hinj, hs_ne, hfs⟩ :=
          hstep i hnt ψ hψ_ne hψ_max hκi
        set r := dvrLen O (LinearMap.range dualLocℓ)
        have hadd := dvrLen_eq_add_ker_range (hflSub i) dualLocℓ
        have hker_len : dvrLen O (SelDual i') = dvrLen O (LinearMap.ker dualLocℓ) := by
          have hinj_sub :
              Function.Injective ((SelDual i).subtype.comp (LinearMap.ker dualLocℓ).subtype) :=
            (Submodule.subtype_injective _).comp (Submodule.subtype_injective _)
          have hrng : LinearMap.range ((SelDual i).subtype.comp (LinearMap.ker dualLocℓ).subtype) =
              SelDual i' := by rw [hker_eq]; ext x; simp [LinearMap.mem_range, Submodule.mem_map]
          exact (dvrLen_congr ((LinearEquiv.ofInjective _ hinj_sub).trans
            (LinearEquiv.ofEq _ _ hrng))).symm
        have hfl_span := isFiniteLength_of_injective (hflSub i)
          (Submodule.span O ({ψ} : Set (SelDual i))).subtype (Submodule.subtype_injective _)
        have hfl_rng := isFiniteLength_of_injective hflR
          (LinearMap.range dualLocℓ).subtype (Submodule.subtype_injective _)
        have hr_pos : 1 ≤ r := by
          have hf : Function.Injective (dualLocℓ.rangeRestrict.comp
              (Submodule.span O ({ψ} : Set (SelDual i))).subtype) := by
            rw [injective_iff_map_eq_zero]; rintro ⟨z, hz⟩ hz0
            obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hz
            exact Subtype.ext (hinj a (congrArg Subtype.val hz0))
          have hle := Module.length_le_of_injective _ hf
          rw [← dvrLen_coe_eq O _ hfl_span, ← dvrLen_coe_eq O _ hfl_rng] at hle
          have hntψ : Nontrivial (Submodule.span O ({ψ} : Set (SelDual i))) :=
            ⟨⟨⟨ψ, Submodule.subset_span rfl⟩, 0, fun h ↦ hψ_ne (congrArg Subtype.val h)⟩⟩
          exact Nat.succ_le_of_lt (lt_of_lt_of_le
            ((dvrLen_pos_iff O _ hfl_span).mpr hntψ) (Nat.cast_le.mp hle))
        have hκi'_ne : κ i' ≠ 0 := fun h0 ↦ hs_ne (by rw [h0, map_zero])
        obtain ⟨_, hfin_i', y, hy⟩ := exists_pow_dvrDivIndex_smul (htorsH i') hκi'_ne
        obtain ⟨_, hfin_i, _, _⟩ := exists_pow_dvrDivIndex_smul (htorsH i) hκi
        have hdiv := (dvrQuot_submodule_and_annihilator_length hϖ (LinearMap.range dualLocℓ)).2
          (locℓ y) (by rintro _ ⟨φ, rfl⟩; exact hrec y φ)
        rw [Submodule.mem_smul_pointwise_iff_exists] at hdiv
        obtain ⟨w, -, hw⟩ := hdiv
        have hdrop : dvrDivIndex ϖ (κ i') + (r : ℕ∞) ≤ dvrDivIndex ϖ (locℓ (κ i')) := by
          rw [← ENat.natCast_toNat hfin_i', ← Nat.cast_add]
          refine le_dvrDivIndex_of_pow_smul (y := w) ?_
          rw [pow_add, mul_smul, hw, ← map_smul, hy]
        have hdrop_nat : (dvrDivIndex ϖ (κ i')).toNat + r ≤ (dvrDivIndex ϖ (κ i)).toNat := by
          have hchain := hdrop.trans hfs
          rw [← ENat.natCast_toNat hfin_i', ← ENat.natCast_toNat hfin_i, ← Nat.cast_add] at hchain
          exact Nat.cast_le.mp hchain
        have hIH := ih (dvrLen O (SelDual i')) (by omega) i' rfl hκi'_ne
        omega
  have hκ₀ : κ n₀ ≠ 0 := fun h0 ↦ hbase (by rw [h0, map_zero])
  have hbound : dvrLen O X ≤ (dvrDivIndex ϖ (κ n₀)).toNat := by
    have htop_eq : dvrLen O (SelDual n₀) = dvrLen O X :=
      htop ▸ dvrLen_congr (Submodule.topEquiv (R := O) (M := X))
    exact htop_eq ▸ hmain (dvrLen O (SelDual n₀)) n₀ rfl hκ₀
  obtain ⟨_, hfin_κ₀, _, _⟩ := exists_pow_dvrDivIndex_smul (htorsH n₀) hκ₀
  obtain ⟨_, _, _, _, hv_idx⟩ := dvrQuot_eq_unit_mul_pow_and_divIndex hϖ hbase
  have hbase_le : (dvrDivIndex ϖ (κ n₀)).toNat ≤ (dvrDivIndex ϖ (baseLoc (κ n₀))).toNat := by
    have hmap := dvrDivIndex_le_map (ϖ := ϖ) baseLoc (κ n₀)
    rw [← ENat.natCast_toNat hfin_κ₀, hv_idx] at hmap
    rw [hv_idx, ENat.toNat_natCast]; exact Nat.cast_le.mp hmap
  refine ⟨?_, hbound, hbase_le, fun φ ↦ ?_, fun h0 ↦ ?_⟩
  · rw [← dvrLen_coe_eq O X hflX, ← ENat.natCast_toNat hfin_κ₀]; exact Nat.cast_le.mpr hbound
  · rw [show (dvrDivIndex ϖ (κ n₀)).toNat =
      ((dvrDivIndex ϖ (κ n₀)).toNat - dvrLen O X) + dvrLen O X by omega,
      pow_add, mul_smul, dvr_pow_length_smul_eq_zero hϖ hflX φ, smul_zero]
  · rw [h0, ENat.toNat_zero] at hbound
    exact (dvrLen_eq_zero_iff O X hflX).mp (Nat.eq_zero_of_le_zero hbound)

/-- **Uniform Torsion Annihilation implies Rational Tensor Vanishing**: if `ϖ ^ I` kills `X_dual`
and `algebraMap O K ϖ ≠ 0` in a field `K`, then `TensorProduct O K X_dual` is `Subsingleton`. -/
theorem uniform_torsion_tensor_subsingleton {O K X_dual : Type*} [CommRing O] [Field K]
    [Algebra O K] [AddCommGroup X_dual] [Module O X_dual] {ϖ : O}
    (hϖK : algebraMap O K ϖ ≠ 0) {I : ℕ} (hann : ∀ x : X_dual, (ϖ ^ I) • x = 0) :
    Subsingleton (TensorProduct O K X_dual) := by
  have hpowK : algebraMap O K (ϖ ^ I) ≠ 0 := by rw [map_pow]; exact pow_ne_zero I hϖK
  have hzero : ∀ z : TensorProduct O K X_dual, z = 0 := fun z ↦ by
    refine TensorProduct.inductionOn z (fun k x ↦ ?_) (fun u v hu hv ↦ by rw [hu, hv, add_zero])
    have h1 : k = (ϖ ^ I) • (k * (algebraMap O K (ϖ ^ I))⁻¹) := by
      rw [Algebra.smul_def, mul_left_comm, mul_inv_cancel₀ hpowK, mul_one]
    conv_lhs => rw [h1]
    rw [TensorProduct.smul_tmul, hann x, TensorProduct.tmul_zero]
  exact subsingleton_iff.mpr fun a b ↦ by rw [hzero a, hzero b]

/-- **Rational Bloch–Kato Selmer Submodule Triviality (`Sel_BK = ⊥`)**: uniform `ϖ ^ I`-annihilation
of separated finite-level dual quotients `X_n` and a rational control injection
`Module.Dual K Sel_BK ↪ K ⊗_O X_dual` force `Sel_BK = ⊥`, `Subsingleton Sel_BK`, and
`Module.finrank K Sel_BK = 0`. -/
theorem rational_selmer_submodule_eq_bot_of_uniform_torsion {O K X_dual H_glob : Type*}
    [CommRing O] [Field K] [Algebra O K] [AddCommGroup X_dual] [Module O X_dual]
    [AddCommGroup H_glob] [Module K H_glob] {ϖ : O} (hϖK : algebraMap O K ϖ ≠ 0) {I : ℕ}
    (X_lvl : ℕ → Type*) [∀ n, AddCommGroup (X_lvl n)] [∀ n, Module O (X_lvl n)]
    (π : ∀ n, X_dual →ₗ[O] X_lvl n)
    (hsep : ∀ x : X_dual, (∀ n, I < n → π n x = 0) → x = 0)
    (hann_lvl : ∀ n, I < n → ∀ y : X_lvl n, (ϖ ^ I) • y = 0)
    (Sel_BK : Submodule K H_glob)
    (controlDual : Module.Dual K Sel_BK →ₗ[K] TensorProduct O K X_dual)
    (hinj : Function.Injective controlDual) :
    Sel_BK = ⊥ ∧ Subsingleton Sel_BK ∧ Module.finrank K Sel_BK = 0 := by
  have hann : ∀ x : X_dual, (ϖ ^ I) • x = 0 := fun x ↦
    hsep ((ϖ ^ I) • x) fun n hn ↦ by rw [map_smul, hann_lvl n hn (π n x)]
  have _ : Subsingleton (TensorProduct O K X_dual) := uniform_torsion_tensor_subsingleton hϖK hann
  have _ : Subsingleton (Module.Dual K Sel_BK) := hinj.subsingleton
  have hsub : Subsingleton Sel_BK := subsingleton_iff.mpr fun x y ↦ by
    by_contra hne
    let b := Module.Basis.ofVectorSpace K Sel_BK
    have hrepr : b.repr (x - y) ≠ 0 := fun h0 ↦
      hne (sub_eq_zero.mp (b.repr.injective (by rw [h0, map_zero])))
    obtain ⟨i, hi⟩ : ∃ i, b.repr (x - y) i ≠ 0 := by
      by_contra! hall; exact hrepr (Finsupp.ext hall)
    exact hi (by change (b.coord i) (x - y) = 0; rw [Subsingleton.elim (b.coord i) 0]; rfl)
  have hbot : Sel_BK = ⊥ := by
    rw [Submodule.eq_bot_iff]
    exact fun x hx ↦ congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : Sel_BK) 0)
  exact ⟨hbot, hsub, Module.finrank_zero_of_subsingleton⟩

private theorem addVal_to_quot_divIndex {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] {ϖ : O} (hϖ : Irreducible ϖ) {a : O} (ha : a ≠ 0) {n : ℕ}
    (hn : (IsDiscreteValuationRing.addVal O a).toNat < n) :
    Ideal.Quotient.mk (Ideal.span {ϖ ^ n}) a ≠ 0 ∧
      (dvrDivIndex ϖ (Ideal.Quotient.mk (Ideal.span {ϖ ^ n}) a)).toNat =
        (IsDiscreteValuationRing.addVal O a).toNat := by
  obtain ⟨v, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hϖ
  have hval : (IsDiscreteValuationRing.addVal O ((u : O) * ϖ ^ v)).toNat = v := by
    rw [IsDiscreteValuationRing.addVal_mul, IsDiscreteValuationRing.addVal_eq_zero_of_unit u,
      zero_add, hϖ.addVal_pow, ENat.toNat_natCast]
  rw [hval] at hn ⊢
  have hne : Ideal.Quotient.mk (Ideal.span {ϖ ^ n}) ((u : O) * ϖ ^ v) ≠ 0 := by
    rw [ne_eq, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    rintro ⟨q, hq⟩
    have hdiv : ϖ ^ (n - v) ∣ (u : O) := ⟨q, mul_left_cancel₀ (pow_ne_zero v hϖ.ne_zero) <| by
      rw [mul_comm (ϖ ^ v), hq, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hn.le]⟩
    exact hϖ.not_isUnit (isUnit_of_dvd_unit ((dvd_pow_self ϖ (by omega)).trans hdiv) u.isUnit)
  obtain ⟨v', u', _, heq', hv'_idx⟩ := dvrQuot_eq_unit_mul_pow_and_divIndex hϖ hne
  refine ⟨hne, ?_⟩
  rw [hv'_idx, ENat.toNat_natCast]
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp heq')
  by_contra hne_v
  rcases lt_or_gt_of_ne hne_v with hlt | hgt
  · have hdiv : ϖ ^ (v' + 1) ∣ (u' : O) * ϖ ^ v' := by
      rw [show (u' : O) * ϖ ^ v' = (u : O) * ϖ ^ v - ϖ ^ n * q by linear_combination -hq]
      exact dvd_sub (dvd_mul_of_dvd_right (pow_dvd_pow ϖ (by omega)) _)
        (dvd_mul_of_dvd_left (pow_dvd_pow ϖ (by omega)) _)
    obtain ⟨t, ht⟩ := hdiv
    exact hϖ.not_isUnit (isUnit_of_dvd_unit ⟨t, mul_left_cancel₀ (pow_ne_zero v' hϖ.ne_zero) <| by
      rw [mul_comm (ϖ ^ v'), ht, pow_succ, mul_assoc]⟩ u'.isUnit)
  · have hdiv : ϖ ^ (v + 1) ∣ (u : O) * ϖ ^ v := by
      rw [show (u : O) * ϖ ^ v = (u' : O) * ϖ ^ v' + ϖ ^ n * q by linear_combination hq]
      exact dvd_add (dvd_mul_of_dvd_right (pow_dvd_pow ϖ (by omega)) _)
        (dvd_mul_of_dvd_left (pow_dvd_pow ϖ (by omega)) _)
    obtain ⟨t, ht⟩ := hdiv
    exact hϖ.not_isUnit (isUnit_of_dvd_unit ⟨t, mul_left_cancel₀ (pow_ne_zero v hϖ.ne_zero) <| by
      rw [mul_comm (ϖ ^ v), ht, pow_succ, mul_assoc]⟩ u.isUnit)

/-- **End-to-End Inductive Selmer Vanishing Closure (`NumberTheory.selmerModule loc_K F_BK = ⊥`)**:
a non-torsion integral base Euler class `κ_base` with explicit `O`-linear local non-vanishing
`baseEval κ_base ≠ 0` (`I = (addVal O (baseEval κ_base)).toNat`) and Kolyvagin–Poitou–Tate descent
at every level `n > I` forces uniform length `dvrLen O (X_lvl n) ≤ I`, uniform `ϖ ^ I`-annihilation,
and rational Bloch–Kato Selmer triviality `NumberTheory.selmerModule loc_K F_BK = ⊥`. -/
theorem blochKatoSelmer_eq_bot_of_eulerSystem_nonvanishing
    {O K H_int X_dual V H_glob : Type*} {Hloc_K : V → Type*}
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K]
    {ϖ : O} (hϖ : Irreducible ϖ) (hϖK : algebraMap O K ϖ ≠ 0)
    [AddCommGroup H_int] [Module O H_int] [AddCommGroup X_dual] [Module O X_dual]
    [AddCommGroup H_glob] [Module K H_glob] [∀ v, AddCommGroup (Hloc_K v)]
    [∀ v, Module K (Hloc_K v)]
    (κ_base : H_int) (baseEval : H_int →ₗ[O] O) (hbase_ne : baseEval κ_base ≠ 0)
    (Idx : ℕ → Type*) (X_lvl : ℕ → Type*)
    [∀ n, AddCommGroup (X_lvl n)] [∀ n, Module O (X_lvl n)]
    (hfl_lvl : ∀ n, (IsDiscreteValuationRing.addVal O (baseEval κ_base)).toNat < n →
      IsFiniteLength O (X_lvl n))
    (htorsX : ∀ n, (IsDiscreteValuationRing.addVal O (baseEval κ_base)).toNat < n →
      ∀ x : X_lvl n, (ϖ ^ n) • x = 0)
    (SelDual : ∀ n, Idx n → Submodule O (X_lvl n))
    (H_lvl : ∀ n, Idx n → Type*) [∀ n i, AddCommGroup (H_lvl n i)] [∀ n i, Module O (H_lvl n i)]
    (htorsH : ∀ n, (IsDiscreteValuationRing.addVal O (baseEval κ_base)).toNat < n →
      ∀ i (y : H_lvl n i), (ϖ ^ n) • y = 0)
    (κ : ∀ n i, H_lvl n i) (n₀ : ∀ n, Idx n) (htop : ∀ n, SelDual n (n₀ n) = ⊤)
    (baseLoc : ∀ n, H_lvl n (n₀ n) →ₗ[O] (O ⧸ Ideal.span {ϖ ^ n}))
    (hbase_compat : ∀ n, baseLoc n (κ n (n₀ n)) =
      Ideal.Quotient.mk (Ideal.span {ϖ ^ n}) (baseEval κ_base))
    (hstep : ∀ n, (IsDiscreteValuationRing.addVal O (baseEval κ_base)).toNat < n →
      ∀ (i : Idx n), Nontrivial (SelDual n i) → ∀ (ψ : SelDual n i),
        ψ ≠ 0 →
        (∀ y : SelDual n i, dvrLen O (Submodule.span O ({y} : Set (SelDual n i))) ≤
          dvrLen O (Submodule.span O ({ψ} : Set (SelDual n i)))) →
        κ n i ≠ 0 →
        ∃ (i' : Idx n) (locℓ : H_lvl n i' →ₗ[O] (O ⧸ Ideal.span {ϖ ^ n}))
          (dualLocℓ : SelDual n i →ₗ[O] (O ⧸ Ideal.span {ϖ ^ n})),
          (∀ (y : H_lvl n i') (φ : SelDual n i), locℓ y * dualLocℓ φ = 0) ∧
          SelDual n i' = (LinearMap.ker dualLocℓ).map (SelDual n i).subtype ∧
          (∀ a : O, dualLocℓ (a • ψ) = 0 → a • ψ = 0) ∧
          locℓ (κ n i') ≠ 0 ∧ dvrDivIndex ϖ (locℓ (κ n i')) ≤ dvrDivIndex ϖ (κ n i))
    (π : ∀ n, X_dual →ₗ[O] X_lvl n)
    (hsep : ∀ x : X_dual,
      (∀ n, (IsDiscreteValuationRing.addVal O (baseEval κ_base)).toNat < n → π n x = 0) → x = 0)
    (loc_K : ∀ v : V, H_glob →ₗ[K] Hloc_K v) (F_BK : NumberTheory.LinearSelmerStructure K Hloc_K)
    (controlDual : Module.Dual K (NumberTheory.selmerModule loc_K F_BK) →ₗ[K]
      TensorProduct O K X_dual)
    (hinj : Function.Injective controlDual) :
    let I := (IsDiscreteValuationRing.addVal O (baseEval κ_base)).toNat
    (∀ n, I < n → dvrLen O (X_lvl n) ≤ I ∧ ∀ y : X_lvl n, (ϖ ^ I) • y = 0) ∧
      NumberTheory.selmerModule loc_K F_BK = ⊥ ∧
      Subsingleton (NumberTheory.selmerModule loc_K F_BK) ∧
      Module.finrank K (NumberTheory.selmerModule loc_K F_BK) = 0 := by
  intro I
  have hlevel : ∀ n, I < n → dvrLen O (X_lvl n) ≤ I ∧ ∀ y : X_lvl n, (ϖ ^ I) • y = 0 :=
    fun n hn ↦ by
      obtain ⟨hbase_q, hidx_q⟩ := addVal_to_quot_divIndex hϖ hbase_ne hn
      have hbase_n : baseLoc n (κ n (n₀ n)) ≠ 0 := by rwa [hbase_compat n]
      obtain ⟨_, hlen_le, hbase_le, hann_n, _⟩ := inductive_dvr_selmer_length_le_divIndex hϖ
        (hfl_lvl n hn) (htorsX n hn) (SelDual n) (H_lvl n) (htorsH n hn) (κ n) (n₀ n) (htop n)
        (baseLoc n) hbase_n (hstep n hn)
      rw [hbase_compat n, hidx_q] at hbase_le
      refine ⟨hlen_le.trans hbase_le, fun y ↦ ?_⟩
      rw [show I = (I - (dvrDivIndex ϖ (κ n (n₀ n))).toNat) +
        (dvrDivIndex ϖ (κ n (n₀ n))).toNat by omega, pow_add, mul_smul, hann_n y, smul_zero]
  obtain ⟨hbot, hsub, hrank⟩ := rational_selmer_submodule_eq_bot_of_uniform_torsion hϖK X_lvl π
    hsep (fun n hn ↦ (hlevel n hn).2) (NumberTheory.selmerModule loc_K F_BK) controlDual hinj
  exact ⟨hlevel, hbot, hsub, hrank⟩

end InductiveSelmerClosure

/-! ### 4. Closed `0`-Binder Ground Realizations at `p = 3` and `p = 5` & Sharpness Obstruction -/

section GroundRealizationsAndSharpness

private theorem padicInt_prime_irreducible (p : ℕ) [Fact p.Prime] : Irreducible (p : ℤ_[p]) :=
  (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr
    (PadicInt.maximalIdeal_eq_span_p (p := p))

private theorem padicInt_algebraMap_prime_ne_zero (p : ℕ) [hp : Fact p.Prime] :
    algebraMap ℤ_[p] ℚ_[p] (p : ℤ_[p]) ≠ 0 := by
  rw [map_natCast]; exact Nat.cast_ne_zero.mpr hp.out.ne_zero

private theorem quot_prime_pow_one_killed {p : ℕ} [Fact p.Prime]
    (x : ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ 1}) : (p : ℤ_[p]) • x = 0 := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  change Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ 1}) ((p : ℤ_[p]) * a) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem, pow_one]
  exact Ideal.mul_mem_right a _ (Ideal.mem_span_singleton_self _)

private theorem quot_prime_pow_one_smul_zero_dvd {p : ℕ} [Fact p.Prime]
    {x : ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ 1}} {a : ℤ_[p]} (hx : x ≠ 0) (ha : a • x = 0) :
    (p : ℤ_[p]) ∣ a := by
  by_contra hnd
  have hu : IsUnit a := by
    by_contra hnu
    have hmem : a ∈ maximalIdeal ℤ_[p] := (IsLocalRing.mem_maximalIdeal a).mpr hnu
    rw [PadicInt.maximalIdeal_eq_span_p (p := p), Ideal.mem_span_singleton] at hmem
    exact hnd hmem
  obtain ⟨b, hb⟩ := hu.exists_left_inv
  exact hx (by rw [← one_smul ℤ_[p] x, ← hb, mul_smul, ha, smul_zero])

/-- **Closed `0`-Binder Ground Realization at `p = 3`** (`ℓ = 19 ≡ 1 [MOD 3 ^ 2]`):
verifies end-to-end complex conjugation eigenvalues `{+1, -1}`, Kolyvagin Frobenius congruence
`Tr = 1 + 19` and `det = 19`, exact Poitou–Tate pairing drop `1 → 0`, inductive length bound
`dvrLen ℤ_[3] X₃ ≤ 1`, uniform `3`-annihilation, and rational Bloch–Kato Selmer triviality
`NumberTheory.selmerModule loc_K F_BK = ⊥` over `ℚ_[3]` via
`blochKatoSelmer_eq_bot_of_eulerSystem_nonvanishing`. -/
theorem kolyvaginDescent_ground_p3 :
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    let R₂ := ℤ_[3] ⧸ Ideal.span {(3 : ℤ_[3]) ^ 2}
    let X₃ := ℤ_[3] ⧸ Ideal.span {(3 : ℤ_[3]) ^ 1}
    Nat.Prime 3 ∧ Nat.Prime 19 ∧ 19 ≡ 1 [MOD 3 ^ 2] ∧
      ((oddReflectionGL2 R₂ : GL (Fin 2) R₂) : Matrix (Fin 2) (Fin 2) R₂).trace = 0 ∧
      ((oddReflectionGL2 R₂ : GL (Fin 2) R₂) : Matrix (Fin 2) (Fin 2) R₂).charpoly =
        (Polynomial.X - 1) * (Polynomial.X + 1) ∧
      ((transvectionGL2 R₂ : GL (Fin 2) R₂) : Matrix (Fin 2) (Fin 2) R₂).trace = 1 + (19 : R₂) ∧
      ((transvectionGL2 R₂ : GL (Fin 2) R₂) : Matrix (Fin 2) (Fin 2) R₂).det = (19 : R₂) ∧
      dvrLen ℤ_[3] X₃ = 1 ∧ (∀ x : X₃, (3 : ℤ_[3]) ^ 1 • x = 0) ∧
      NumberTheory.selmerModule
        (fun _ : Unit ↦ (LinearMap.id : ℚ_[3] →ₗ[ℚ_[3]] ℚ_[3]))
        (NumberTheory.strictSelmerStructure (R := ℚ_[3]) (Hloc := fun _ : Unit ↦ ℚ_[3])) = ⊥ := by
  intro _ R₂ X₃
  have hϖ : Irreducible (3 : ℤ_[3]) := padicInt_prime_irreducible 3
  have h19_mod : 19 ≡ 1 [MOD 3 ^ 2] := by decide
  have h19_R₂ : (19 : R₂) = 1 :=
    natCast_eq_one_of_modeq_pow (Ideal.mem_span_singleton_self (3 : ℤ_[3])) h19_mod
  have hsq : (oddReflectionGL2 R₂) ^ 2 = 1 := by
    rw [pow_two (oddReflectionGL2 R₂), oddReflectionGL2_def R₂]; ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hflX : IsFiniteLength ℤ_[3] X₃ := Module.length_ne_top_iff.mp
    (by rw [(dvrLen_quotient_span_pow hϖ 1).1]; exact ENat.natCast_ne_top 1)
  have h3ne : (3 : ℤ_[3]) ≠ 0 := hϖ.ne_zero
  have hI1_val : (IsDiscreteValuationRing.addVal ℤ_[3] (3 : ℤ_[3])).toNat = 1 := by
    rw [IsDiscreteValuationRing.addVal_uniformizer hϖ]; rfl
  have hI1 : (IsDiscreteValuationRing.addVal ℤ_[3]
      ((LinearMap.id : ℤ_[3] →ₗ[ℤ_[3]] ℤ_[3]) (3 : ℤ_[3]))).toNat = 1 := hI1_val
  let loc_K : Unit → ℚ_[3] →ₗ[ℚ_[3]] ℚ_[3] := fun _ ↦ LinearMap.id
  let F_BK := NumberTheory.strictSelmerStructure (R := ℚ_[3]) (Hloc := fun _ : Unit ↦ ℚ_[3])
  let Sel_BK := NumberTheory.selmerModule loc_K F_BK
  have hsub_BK : Subsingleton Sel_BK := subsingleton_iff.mpr fun a b ↦ Subtype.ext <| by
    have ha : a.1 = 0 := NumberTheory.mem_selmerModule_iff.mp a.2 ()
    have hb : b.1 = 0 := NumberTheory.mem_selmerModule_iff.mp b.2 ()
    rw [ha, hb]
  let ctrl : Module.Dual ℚ_[3] Sel_BK →ₗ[ℚ_[3]] TensorProduct ℤ_[3] ℚ_[3] X₃ := 0
  have hctrl_inj : Function.Injective ctrl := fun f g _ ↦
    LinearMap.ext fun x ↦ by rw [Subsingleton.elim x 0, map_zero, map_zero]
  have hclosure := blochKatoSelmer_eq_bot_of_eulerSystem_nonvanishing hϖ
    (padicInt_algebraMap_prime_ne_zero 3) (3 : ℤ_[3]) (LinearMap.id : ℤ_[3] →ₗ[ℤ_[3]] ℤ_[3]) h3ne
    (fun _ ↦ Fin 2) (fun _ ↦ X₃) (fun _ _ ↦ hflX)
    (fun n hn x ↦ by
      rw [hI1] at hn
      rw [show (3 : ℤ_[3]) ^ n = (3 : ℤ_[3]) ^ (n - 1) * (3 : ℤ_[3]) by
          rw [← pow_succ, Nat.sub_add_cancel (by omega)],
        mul_smul, show (3 : ℤ_[3]) • x = 0 from quot_prime_pow_one_killed (p := 3) x, smul_zero])
    (fun _ i ↦ if i = 0 then ⊤ else ⊥)
    (fun n _ ↦ ℤ_[3] ⧸ Ideal.span {(3 : ℤ_[3]) ^ n})
    (fun n _ _ y ↦ by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
      change Ideal.Quotient.mk (Ideal.span {(3 : ℤ_[3]) ^ n}) ((3 : ℤ_[3]) ^ n * a) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.mul_mem_right a _ (Ideal.mem_span_singleton_self _)))
    (fun n i ↦ Ideal.Quotient.mk (Ideal.span {(3 : ℤ_[3]) ^ n}) (if i = 0 then 3 else 1))
    (fun _ ↦ 0) (fun _ ↦ rfl) (fun _ ↦ LinearMap.id) (fun _ ↦ rfl)
    (fun n hn i hnt ψ _ _ _ ↦ by
      rw [hI1] at hn
      have hi0 : i = 0 := by
        fin_cases i
        · rfl
        · dsimp only at hnt
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)] at hnt
          exact False.elim ((not_subsingleton_iff_nontrivial.mpr hnt) inferInstance)
      subst hi0
      let emb := PaperLib.NumberTheory.Iwasawa.KatoSelmer.kolyvaginScaleQuotMap
        (3 : ℤ_[3]) (show 1 ≤ n by omega)
      have hemb_inj := PaperLib.NumberTheory.Iwasawa.KatoSelmer.kolyvaginScaleQuotMap_injective
        hϖ.ne_zero (show 1 ≤ n by omega)
      refine ⟨1, (3 : ℤ_[3]) • LinearMap.id, emb.comp (⊤ : Submodule ℤ_[3] X₃).subtype, ?_, ?_,
        ?_, ?_, ?_⟩
      · intro y φ
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
        obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective φ.1
        dsimp only [LinearMap.comp_apply, Submodule.coe_subtype]
        rw [← hb]
        change Ideal.Quotient.mk (Ideal.span {(3 : ℤ_[3]) ^ n})
            (((3 : ℤ_[3]) * a) * ((3 : ℤ_[3]) ^ (n - 1) * b)) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
        exact ⟨a * b, by rw [show (3 : ℤ_[3]) * a * ((3 : ℤ_[3]) ^ (n - 1) * b) =
          (3 : ℤ_[3]) * (3 : ℤ_[3]) ^ (n - 1) * (a * b) by ring, ← pow_succ',
          Nat.sub_add_cancel (by omega)]⟩
      · ext x
        simp only [Submodule.mem_bot, Submodule.mem_map, LinearMap.mem_ker,
          LinearMap.comp_apply, Submodule.coe_subtype, ite_false, show (1 : Fin 2) ≠ 0 by decide]
        exact ⟨fun h0 ↦ ⟨⟨0, trivial⟩, by simp, h0.symm⟩,
          fun ⟨⟨y, _⟩, h0, hyx⟩ ↦ hyx ▸ hemb_inj (by rw [map_zero]; exact h0)⟩
      · intro a ha
        exact Subtype.ext (hemb_inj (by
          dsimp only [ZeroMemClass.coe_zero]; rw [map_zero]; exact ha))
      · change Ideal.Quotient.mk (Ideal.span {(3 : ℤ_[3]) ^ n}) ((3 : ℤ_[3]) * 1) ≠ 0
        rw [mul_one]; exact (addVal_to_quot_divIndex hϖ h3ne (hI1_val.symm ▸ hn)).1
      · change dvrDivIndex (3 : ℤ_[3])
            (Ideal.Quotient.mk (Ideal.span {(3 : ℤ_[3]) ^ n}) ((3 : ℤ_[3]) * 1)) ≤
          dvrDivIndex (3 : ℤ_[3]) (Ideal.Quotient.mk (Ideal.span {(3 : ℤ_[3]) ^ n}) 3)
        rw [mul_one])
    (fun _ ↦ LinearMap.id) (fun x hx ↦ hx 2 (by rw [hI1]; omega)) loc_K F_BK ctrl hctrl_inj
  obtain ⟨htr_tr, hdet_tr⟩ := transvectionGL2_trace_det R₂
  exact ⟨by decide, by decide, h19_mod,
    odd_involution_trace_eq_zero (MonoidHom.id _) hsq (det_oddReflectionGL2 R₂),
    odd_involution_charpoly (MonoidHom.id _) hsq (det_oddReflectionGL2 R₂),
    by rw [htr_tr, h19_R₂]; ring, by rw [hdet_tr, h19_R₂],
    (dvrLen_quotient_span_pow hϖ 1).2,
    fun x ↦ by have h := (hclosure.1 2 (by rw [hI1]; omega)).2 x; rwa [hI1] at h, hclosure.2.1⟩

private theorem prime_251 : Nat.Prime 251 := by
  rw [Nat.prime_def_lt']
  refine ⟨by omega, fun m hm2 hmlt ⟨k, hk⟩ ↦ ?_⟩
  have hk2 : 2 ≤ k := by rcases k with _ | _ | k <;> omega
  have hmin : min m k ≤ 15 := by
    by_contra h16
    have hmul : 16 * 16 ≤ m * k := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hdvd : min m k ∣ 251 := by
    rcases le_total m k with h | h
    · rw [min_eq_left h]; exact ⟨k, hk⟩
    · rw [min_eq_right h]; exact ⟨m, by rw [mul_comm]; exact hk⟩
  have hd_ge : 2 ≤ min m k := le_min hm2 hk2
  generalize min m k = d at hmin hdvd hd_ge
  have hcases : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨
      d = 9 ∨ d = 10 ∨ d = 11 ∨ d = 12 ∨ d = 13 ∨ d = 14 ∨ d = 15 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact absurd hdvd (by decide)

/-- **Closed `0`-Binder Ground Realization at `p = 5`** (`ℓ = 251 ≡ 1 [MOD 5 ^ 3]`):
verifies end-to-end on the **non-cyclic** length-`2` dual Selmer module
`X₅ = (ℤ_[5] ⧸ (5)) × (ℤ_[5] ⧸ (5))`:
complex conjugation `{+1, -1}` eigenvalues, Kolyvagin Frobenius congruence `Tr = 1 + 251` and
`det = 251`, genuine 2-step strong-induction execution (`2 → 1 → 0`) of
`blochKatoSelmer_eq_bot_of_eulerSystem_nonvanishing` with `κ_base = 5 ^ 2` (`I = 2`), exact length
`2 ≤ 2`, `25`-annihilation, and rational Bloch–Kato Selmer `= ⊥` over `ℚ_[5]`. -/
theorem kolyvaginDescent_ground_p5 :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let R₃ := ℤ_[5] ⧸ Ideal.span {(5 : ℤ_[5]) ^ 3}
    let Q₅ := ℤ_[5] ⧸ Ideal.span {(5 : ℤ_[5]) ^ 1}
    let X₅ := Q₅ × Q₅
    Nat.Prime 5 ∧ Nat.Prime 251 ∧ 251 ≡ 1 [MOD 5 ^ 3] ∧
      ((oddReflectionGL2 R₃ : GL (Fin 2) R₃) : Matrix (Fin 2) (Fin 2) R₃).trace = 0 ∧
      ((oddReflectionGL2 R₃ : GL (Fin 2) R₃) : Matrix (Fin 2) (Fin 2) R₃).charpoly =
        (Polynomial.X - 1) * (Polynomial.X + 1) ∧
      ((transvectionGL2 R₃ : GL (Fin 2) R₃) : Matrix (Fin 2) (Fin 2) R₃).trace = 1 + (251 : R₃) ∧
      ((transvectionGL2 R₃ : GL (Fin 2) R₃) : Matrix (Fin 2) (Fin 2) R₃).det = (251 : R₃) ∧
      dvrLen ℤ_[5] X₅ = 2 ∧ (∀ x : X₅, (5 : ℤ_[5]) ^ 2 • x = 0) ∧
      NumberTheory.selmerModule
        (fun _ : Unit ↦ (LinearMap.id : ℚ_[5] →ₗ[ℚ_[5]] ℚ_[5]))
        (NumberTheory.strictSelmerStructure (R := ℚ_[5]) (Hloc := fun _ : Unit ↦ ℚ_[5])) = ⊥ := by
  intro _ R₃ Q₅ X₅
  have hϖ : Irreducible (5 : ℤ_[5]) := padicInt_prime_irreducible 5
  have h251_mod : 251 ≡ 1 [MOD 5 ^ 3] := by decide
  have h251_R₃ : (251 : R₃) = 1 :=
    natCast_eq_one_of_modeq_pow (Ideal.mem_span_singleton_self (5 : ℤ_[5])) h251_mod
  have hsq : (oddReflectionGL2 R₃) ^ 2 = 1 := by
    rw [sq, oddReflectionGL2_def R₃]; ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hlenQ : Module.length ℤ_[5] Q₅ = 1 := (dvrLen_quotient_span_pow hϖ 1).1
  have hlenX : dvrLen ℤ_[5] X₅ = 2 := by rw [dvrLen, Module.length_prod, hlenQ]; rfl
  have hflX : IsFiniteLength ℤ_[5] X₅ :=
    Module.length_ne_top_iff.mp (by rw [Module.length_prod, hlenQ]; decide)
  have h52ne : (5 : ℤ_[5]) ^ 2 ≠ 0 := pow_ne_zero 2 hϖ.ne_zero
  have hI2 : (IsDiscreteValuationRing.addVal ℤ_[5]
      ((LinearMap.id : ℤ_[5] →ₗ[ℤ_[5]] ℤ_[5]) ((5 : ℤ_[5]) ^ 2))).toNat = 2 := by
    change (IsDiscreteValuationRing.addVal ℤ_[5] ((5 : ℤ_[5]) ^ 2)).toNat = 2
    rw [hϖ.addVal_pow 2, ENat.toNat_natCast]
  let loc_K : Unit → ℚ_[5] →ₗ[ℚ_[5]] ℚ_[5] := fun _ ↦ LinearMap.id
  let F_BK := NumberTheory.strictSelmerStructure (R := ℚ_[5]) (Hloc := fun _ : Unit ↦ ℚ_[5])
  let Sel_BK := NumberTheory.selmerModule loc_K F_BK
  have hsub_BK : Subsingleton Sel_BK := subsingleton_iff.mpr fun a b ↦ Subtype.ext <| by
    have ha : a.1 = 0 := NumberTheory.mem_selmerModule_iff.mp a.2 ()
    have hb : b.1 = 0 := NumberTheory.mem_selmerModule_iff.mp b.2 ()
    rw [ha, hb]
  let ctrl : Module.Dual ℚ_[5] Sel_BK →ₗ[ℚ_[5]] TensorProduct ℤ_[5] ℚ_[5] X₅ := 0
  have hctrl_inj : Function.Injective ctrl := fun f g _ ↦
    LinearMap.ext fun x ↦ by rw [Subsingleton.elim x 0, map_zero, map_zero]
  let SelDual : Fin 4 → Submodule ℤ_[5] X₅
    | ⟨0, _⟩ => ⊤
    | ⟨1, _⟩ => LinearMap.ker (LinearMap.fst ℤ_[5] Q₅ Q₅)
    | ⟨2, _⟩ => LinearMap.ker (LinearMap.snd ℤ_[5] Q₅ Q₅)
    | ⟨3, _⟩ => ⊥
  let expAt : Fin 4 → ℕ
    | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 1 | ⟨3, _⟩ => 0
  have hclosure := blochKatoSelmer_eq_bot_of_eulerSystem_nonvanishing hϖ
    (padicInt_algebraMap_prime_ne_zero 5) ((5 : ℤ_[5]) ^ 2)
    (LinearMap.id : ℤ_[5] →ₗ[ℤ_[5]] ℤ_[5]) h52ne
    (fun _ ↦ Fin 4) (fun _ ↦ X₅) (fun _ _ ↦ hflX)
    (fun n hn x ↦ by
      rw [hI2] at hn
      have hpow : (5 : ℤ_[5]) ^ n = (5 : ℤ_[5]) ^ (n - 1) * (5 : ℤ_[5]) := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      ext
      · change ((5 : ℤ_[5]) ^ n) • x.1 = 0
        rw [hpow, mul_smul, show (5 : ℤ_[5]) • x.1 = 0 from quot_prime_pow_one_killed (p := 5) x.1,
          smul_zero]
      · change ((5 : ℤ_[5]) ^ n) • x.2 = 0
        rw [hpow, mul_smul, show (5 : ℤ_[5]) • x.2 = 0 from quot_prime_pow_one_killed (p := 5) x.2,
          smul_zero])
    (fun _ ↦ SelDual) (fun n _ ↦ ℤ_[5] ⧸ Ideal.span {(5 : ℤ_[5]) ^ n})
    (fun n _ _ y ↦ by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
      change Ideal.Quotient.mk (Ideal.span {(5 : ℤ_[5]) ^ n}) ((5 : ℤ_[5]) ^ n * a) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.mul_mem_right a _ (Ideal.mem_span_singleton_self _)))
    (fun n i ↦ Ideal.Quotient.mk (Ideal.span {(5 : ℤ_[5]) ^ n}) ((5 : ℤ_[5]) ^ expAt i))
    (fun _ ↦ ⟨0, by decide⟩) (fun _ ↦ rfl) (fun _ ↦ LinearMap.id) (fun _ ↦ rfl)
    (fun n hn i hnt ψ hψ _ _ ↦ by
      rw [hI2] at hn
      let emb := PaperLib.NumberTheory.Iwasawa.KatoSelmer.kolyvaginScaleQuotMap
        (5 : ℤ_[5]) (show 1 ≤ n by omega)
      have hemb_inj := PaperLib.NumberTheory.Iwasawa.KatoSelmer.kolyvaginScaleQuotMap_injective
        hϖ.ne_zero (show 1 ≤ n by omega)
      have hrec_proj : ∀ (S : Submodule ℤ_[5] X₅) (pr : X₅ →ₗ[ℤ_[5]] Q₅)
          (y : ℤ_[5] ⧸ Ideal.span {(5 : ℤ_[5]) ^ n}) (φ : S),
          ((5 : ℤ_[5]) • y) * emb (pr φ.1) = 0 := fun S pr y φ ↦ by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
        obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (pr φ.1)
        rw [← hb]
        change Ideal.Quotient.mk (Ideal.span {(5 : ℤ_[5]) ^ n})
            (((5 : ℤ_[5]) * a) * ((5 : ℤ_[5]) ^ (n - 1) * b)) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
        exact ⟨a * b, by rw [show (5 : ℤ_[5]) * a * ((5 : ℤ_[5]) ^ (n - 1) * b) =
          (5 : ℤ_[5]) * (5 : ℤ_[5]) ^ (n - 1) * (a * b) by ring, ← pow_succ',
          Nat.sub_add_cancel (by omega)]⟩
      have hker_proj : ∀ (S : Submodule ℤ_[5] X₅) (pr : X₅ →ₗ[ℤ_[5]] Q₅),
          (LinearMap.ker ((emb.comp pr).comp S.subtype)).map S.subtype = S ⊓ LinearMap.ker pr := by
        intro S pr; ext x
        simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.comp_apply,
          Submodule.coe_subtype, Submodule.mem_inf]
        exact ⟨fun ⟨⟨y, hy⟩, h0, hyx⟩ ↦ hyx ▸ ⟨hy, hemb_inj (by rw [map_zero]; exact h0)⟩,
          fun ⟨hxS, hxpr⟩ ↦ ⟨⟨x, hxS⟩, by rw [hxpr, map_zero], rfl⟩⟩
      have hinj_proj : ∀ (S : Submodule ℤ_[5] X₅) (pr : X₅ →ₗ[ℤ_[5]] Q₅) (φ : S),
          pr φ.1 ≠ 0 → ∀ a : ℤ_[5], emb (pr (a • φ.1)) = 0 → a • φ = 0 := by
        intro S pr φ hne a ha
        obtain ⟨c, rfl⟩ := quot_prime_pow_one_smul_zero_dvd hne
          (by rw [← map_smul]; exact hemb_inj (by rw [map_zero]; exact ha))
        apply Subtype.ext; ext
        · change ((5 : ℤ_[5]) * c) • φ.1.1 = 0
          rw [mul_comm, mul_smul,
            show (5 : ℤ_[5]) • φ.1.1 = 0 from quot_prime_pow_one_killed (p := 5) φ.1.1, smul_zero]
        · change ((5 : ℤ_[5]) * c) • φ.1.2 = 0
          rw [mul_comm, mul_smul,
            show (5 : ℤ_[5]) • φ.1.2 = 0 from quot_prime_pow_one_killed (p := 5) φ.1.2, smul_zero]
      have hne_pow : ∀ e : ℕ, e < n →
          Ideal.Quotient.mk (Ideal.span {(5 : ℤ_[5]) ^ n}) ((5 : ℤ_[5]) ^ e) ≠ 0 := fun e he ↦
        (addVal_to_quot_divIndex hϖ (pow_ne_zero e hϖ.ne_zero)
          (by rwa [hϖ.addVal_pow e, ENat.toNat_natCast])).1
      fin_cases i
      · by_cases hfst : ψ.1.1 ≠ 0
        · refine ⟨⟨1, by decide⟩, (5 : ℤ_[5]) • LinearMap.id,
            (emb.comp (LinearMap.fst ℤ_[5] Q₅ Q₅)).comp (SelDual ⟨0, by decide⟩).subtype,
            hrec_proj _ _, by rw [hker_proj]; simp [SelDual], hinj_proj _ _ ψ hfst, ?_, ?_⟩
          · change Ideal.Quotient.mk (Ideal.span {(5 : ℤ_[5]) ^ n})
              ((5 : ℤ_[5]) * (5 : ℤ_[5]) ^ 1) ≠ 0
            rw [← pow_succ']; exact hne_pow 2 hn
          · change dvrDivIndex (5 : ℤ_[5])
                (Ideal.Quotient.mk (Ideal.span {(5 : ℤ_[5]) ^ n})
                  ((5 : ℤ_[5]) * (5 : ℤ_[5]) ^ 1)) ≤
              dvrDivIndex (5 : ℤ_[5])
                (Ideal.Quotient.mk (Ideal.span {(5 : ℤ_[5]) ^ n}) ((5 : ℤ_[5]) ^ 2))
            rw [← pow_succ']
        · push Not at hfst
          have hsnd : ψ.1.2 ≠ 0 := fun h0 ↦ hψ (Subtype.ext (Prod.ext hfst h0))
          refine ⟨⟨2, by decide⟩, (5 : ℤ_[5]) • LinearMap.id,
            (emb.comp (LinearMap.snd ℤ_[5] Q₅ Q₅)).comp (SelDual ⟨0, by decide⟩).subtype,
            hrec_proj _ _, by rw [hker_proj]; simp [SelDual], hinj_proj _ _ ψ hsnd, ?_, ?_⟩
          · change Ideal.Quotient.mk (Ideal.span {(5 : ℤ_[5]) ^ n})
              ((5 : ℤ_[5]) * (5 : ℤ_[5]) ^ 1) ≠ 0
            rw [← pow_succ']; exact hne_pow 2 hn
          · change dvrDivIndex (5 : ℤ_[5])
                (Ideal.Quotient.mk (Ideal.span {(5 : ℤ_[5]) ^ n})
                  ((5 : ℤ_[5]) * (5 : ℤ_[5]) ^ 1)) ≤
              dvrDivIndex (5 : ℤ_[5])
                (Ideal.Quotient.mk (Ideal.span {(5 : ℤ_[5]) ^ n}) ((5 : ℤ_[5]) ^ 2))
            rw [← pow_succ']
      · have hsnd : ψ.1.2 ≠ 0 := fun h0 ↦ hψ (Subtype.ext (Prod.ext ψ.2 h0))
        refine ⟨⟨3, by decide⟩, (5 : ℤ_[5]) • LinearMap.id,
          (emb.comp (LinearMap.snd ℤ_[5] Q₅ Q₅)).comp (SelDual ⟨1, by decide⟩).subtype,
          hrec_proj _ _, ?_, hinj_proj _ _ ψ hsnd, ?_, ?_⟩
        · rw [hker_proj]; ext ⟨a, b⟩
          change (a, b) = (0, 0) ↔ a = 0 ∧ b = 0
          exact ⟨fun h ↦ ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩,
            fun ⟨ha, hb⟩ ↦ Prod.ext ha hb⟩
        · change Ideal.Quotient.mk (Ideal.span {(5 : ℤ_[5]) ^ n})
            ((5 : ℤ_[5]) * (5 : ℤ_[5]) ^ 0) ≠ 0
          rw [pow_zero, mul_one, ← pow_one (5 : ℤ_[5])]; exact hne_pow 1 (by omega)
        · change dvrDivIndex (5 : ℤ_[5])
              (Ideal.Quotient.mk (Ideal.span {(5 : ℤ_[5]) ^ n})
                ((5 : ℤ_[5]) * (5 : ℤ_[5]) ^ 0)) ≤
            dvrDivIndex (5 : ℤ_[5])
              (Ideal.Quotient.mk (Ideal.span {(5 : ℤ_[5]) ^ n}) ((5 : ℤ_[5]) ^ 1))
          rw [pow_zero, mul_one, pow_one]
      · have hfst : ψ.1.1 ≠ 0 := fun h0 ↦ hψ (Subtype.ext (Prod.ext h0 ψ.2))
        refine ⟨⟨3, by decide⟩, (5 : ℤ_[5]) • LinearMap.id,
          (emb.comp (LinearMap.fst ℤ_[5] Q₅ Q₅)).comp (SelDual ⟨2, by decide⟩).subtype,
          hrec_proj _ _, ?_, hinj_proj _ _ ψ hfst, ?_, ?_⟩
        · rw [hker_proj]; ext ⟨a, b⟩
          change (a, b) = (0, 0) ↔ b = 0 ∧ a = 0
          exact ⟨fun h ↦ ⟨congrArg Prod.snd h, congrArg Prod.fst h⟩,
            fun ⟨hb, ha⟩ ↦ Prod.ext ha hb⟩
        · change Ideal.Quotient.mk (Ideal.span {(5 : ℤ_[5]) ^ n})
            ((5 : ℤ_[5]) * (5 : ℤ_[5]) ^ 0) ≠ 0
          rw [pow_zero, mul_one, ← pow_one (5 : ℤ_[5])]; exact hne_pow 1 (by omega)
        · change dvrDivIndex (5 : ℤ_[5])
              (Ideal.Quotient.mk (Ideal.span {(5 : ℤ_[5]) ^ n})
                ((5 : ℤ_[5]) * (5 : ℤ_[5]) ^ 0)) ≤
            dvrDivIndex (5 : ℤ_[5])
              (Ideal.Quotient.mk (Ideal.span {(5 : ℤ_[5]) ^ n}) ((5 : ℤ_[5]) ^ 1))
          rw [pow_zero, mul_one, pow_one]
      · exact False.elim ((not_subsingleton_iff_nontrivial.mpr hnt) inferInstance))
    (fun _ ↦ LinearMap.id) (fun x hx ↦ hx 3 (by rw [hI2]; omega)) loc_K F_BK ctrl hctrl_inj
  obtain ⟨htr_tr, hdet_tr⟩ := transvectionGL2_trace_det R₃
  exact ⟨Fact.out, prime_251, h251_mod,
    odd_involution_trace_eq_zero (MonoidHom.id _) hsq (det_oddReflectionGL2 R₃),
    odd_involution_charpoly (MonoidHom.id _) hsq (det_oddReflectionGL2 R₃),
    by rw [htr_tr, h251_R₃]; ring, by rw [hdet_tr, h251_R₃],
    hlenX, fun x ↦ by have h := (hclosure.1 3 (by rw [hI2]; omega)).2 x; rwa [hI2] at h,
    hclosure.2.1⟩

/-- **Sharpness Obstruction (Vanishing Base Class Allows Nontrivial Rational Selmer)**:
without a non-vanishing base Euler class, a rational Selmer module over `ℚ_[3]` can be `⊤ ≠ ⊥`. -/
theorem not_selmer_eq_bot_of_zero_baseClass :
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    let Sel_BK := NumberTheory.selmerModule
      (fun _ : Unit ↦ (LinearMap.id : ℚ_[3] →ₗ[ℚ_[3]] ℚ_[3]))
      (NumberTheory.canonicalSelmerStructure (R := ℚ_[3]) (Hloc := fun _ : Unit ↦ ℚ_[3]))
    Sel_BK ≠ ⊥ := by
  intro _ Sel_BK hbot
  have h1 : (1 : ℚ_[3]) ∈ Sel_BK := NumberTheory.mem_selmerModule_iff.mpr fun _ ↦ trivial
  rw [hbot, Submodule.mem_bot] at h1
  exact one_ne_zero h1

end GroundRealizationsAndSharpness

end PaperLib.NumberTheory.EulerSystems.Kato.KolyvaginInductiveDescent

end
