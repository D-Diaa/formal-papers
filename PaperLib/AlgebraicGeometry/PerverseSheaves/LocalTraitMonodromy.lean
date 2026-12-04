/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.PerverseSheaves.LocalTraitGeometry
public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import Mathlib.RingTheory.PowerSeries.Ideal
import TauCeti.RingTheory.Nilpotent.Log
import TauCeti.RingTheory.Polynomial.Eisenstein.Basic

/-!
# Tame Inertia Character, Specialization Map, and Local Monodromy Logarithm

Building on `LocalTraitGeometry` (the strictly Henselian formal trait $\bar{k}_0\llbracket T
\rrbracket$, Laurent field $\bar{k}_0\llparenthesis T \rrparenthesis$, local geometric generic
field $\Omega_{\mathrm{loc}}$, and canonical Frobenius lifts $\sigma$), this module constructs:

* compatible systems of $\ell^r$-th roots of unity `CompatEllRoots` in $\bar{k}_0$;
* the continuous tame $\ell$-adic inertia character `tameEllAdicChar` from
  $\mathrm{Gal}(\Omega_{\mathrm{loc}} / \bar{k}_0\llparenthesis T \rrparenthesis)$ into
  $\mathbb{Z}_\ell$, its Frobenius conjugation law $q \cdot t_\ell(\sigma \tau \sigma^{-1}) =
  t_\ell(\tau)$, and Eisenstein non-vanishing on every open subgroup `L.fixingSubgroup`;
* the local inertia representation `localInertiaPullback`, the canonical specialization linear map
  `specializationMapOfBijective`, the finite exponential `localEndExp` on endomorphisms,
  uniqueness of the monodromy logarithm `monodromyLog_unique`, and $N \circ \mathrm{sp} = 0$.

All results in this module are proved strictly under standard Lean axioms.

## Main definitions

* `PaperLib.AlgebraicGeometry.PerverseSheaves.CompatEllRoots`,
  `PaperLib.AlgebraicGeometry.PerverseSheaves.tameEllAdicChar`,
  `PaperLib.AlgebraicGeometry.PerverseSheaves.conjByLocalGeomLift`
* `PaperLib.AlgebraicGeometry.PerverseSheaves.localInertiaPullback`,
  `PaperLib.AlgebraicGeometry.PerverseSheaves.specializationMapOfBijective`,
  `PaperLib.AlgebraicGeometry.PerverseSheaves.localEndExp`,
  `PaperLib.AlgebraicGeometry.PerverseSheaves.IsMonodromyLogarithm`

## Main results

* `PaperLib.AlgebraicGeometry.PerverseSheaves.exists_compatEllRoots`,
  `PaperLib.AlgebraicGeometry.PerverseSheaves.CompatEllRoots.prime_ne_zero`,
  `PaperLib.AlgebraicGeometry.PerverseSheaves.tameEllAdicChar_spec`,
  `PaperLib.AlgebraicGeometry.PerverseSheaves.tameEllAdicChar_toZModPow_eq_iff`,
  `PaperLib.AlgebraicGeometry.PerverseSheaves.continuous_tameEllAdicChar`,
  `PaperLib.AlgebraicGeometry.PerverseSheaves.tameEllAdicChar_conj_lift`,
  `PaperLib.AlgebraicGeometry.PerverseSheaves.exists_mem_fixingSubgroup_tameEllAdicChar_ne_zero`
* `PaperLib.AlgebraicGeometry.PerverseSheaves.specializationMap_comp_pull_spec`,
  `PaperLib.AlgebraicGeometry.PerverseSheaves.localInertiaPullback_comp_specializationMap`,
  `PaperLib.AlgebraicGeometry.PerverseSheaves.monodromyLog_unique`,
  `PaperLib.AlgebraicGeometry.PerverseSheaves.monodromyLog_comp_specializationMap_eq_zero`,
  `PaperLib.AlgebraicGeometry.PerverseSheaves.IsMonodromyLogarithm.unique`,
  `PaperLib.AlgebraicGeometry.PerverseSheaves.IsMonodromyLogarithm.comm_frobenius`

## References

* P. Deligne, *La conjecture de Weil. II*, Publ. Math. IHÉS **52** (1980), §1.7–1.8.
* L. Illusie, *Autour du théorème de monodromie locale*, Astérisque **223** (1994), §4.
* J.-P. Serre and J. Tate, *Good reduction of abelian varieties*, Ann. Math. **88** (1968),
  Appendix.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open scoped Polynomial PowerSeries LaurentSeries IntermediateField

universe u

namespace PaperLib.AlgebraicGeometry.PerverseSheaves

/-! ### 1. Compatible $\ell$-Power Roots of Unity and the Tame $\ell$-Adic Character -/

section TameCharacter

/-- A compatible system $(\zeta_r)_{r \in \mathbb{N}}$ of $\ell^r$-th roots of unity in
$\bar{k}_0$ with $\zeta_0 = 1$, $\zeta_{r+1}^\ell = \zeta_r$, and $\zeta_1 \neq 1$. -/
@[ext]
structure CompatEllRoots (k₀ : Type u) [Field k₀] (ℓ : ℕ) : Type u where
  /-- The $\ell^r$-th root of unity at level `r`. -/
  root : ℕ → AlgebraicClosure k₀
  /-- Level `0` equals `1`. -/
  root_zero : root 0 = 1
  /-- Compatibility $\zeta_{r+1}^\ell = \zeta_r$. -/
  root_succ : ∀ r : ℕ, root (r + 1) ^ ℓ = root r
  /-- Non-triviality $\zeta_1 \neq 1$. -/
  root_one_ne : root 1 ≠ 1

private noncomputable def compatEllRootSeq {k₀ : Type u} [Field k₀] (ℓ : ℕ) [hp : Fact ℓ.Prime]
    (ζ₁ : AlgebraicClosure k₀) : ℕ → AlgebraicClosure k₀
  | 0 => 1
  | 1 => ζ₁
  | r + 2 =>
    (IsAlgClosed.exists_pow_nat_eq (compatEllRootSeq ℓ ζ₁ (r + 1)) hp.1.pos).choose

private lemma exists_mem_ne_of_nodup_two_le {α : Type*}
    {s : Multiset α} (hn : s.Nodup) (h2 : 2 ≤ s.card) (a : α) :
    ∃ b ∈ s, b ≠ a := by
  classical
  have hsub : ¬ s.toFinset ⊆ {a} := fun hsub ↦ by
    have hcard : s.toFinset.card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
    rw [Multiset.toFinset_card_of_nodup hn] at hcard; omega
  obtain ⟨b, hb_mem, hb_ne⟩ := Finset.not_subset.mp hsub
  exact ⟨b, Multiset.mem_toFinset.mp hb_mem, by simpa using hb_ne⟩

private lemma isPrimitiveRoot_pow_mod {M : Type*} [CommMonoid M] {ζ : M} {n : ℕ}
    (h : IsPrimitiveRoot ζ n) (m : ℕ) :
    ζ ^ (m % n) = ζ ^ m := by
  conv_rhs => rw [← Nat.div_add_mod m n, pow_add, pow_mul, h.pow_eq_one, one_pow, one_mul]

private lemma isPrimitiveRoot_pow_eq_pow_iff_modEq {M : Type*} [CommMonoid M] {ζ : M} {n : ℕ}
    (hn : 0 < n) (h : IsPrimitiveRoot ζ n) {i j : ℕ} :
    ζ ^ i = ζ ^ j ↔ i ≡ j [MOD n] := by
  rw [Nat.ModEq, ← isPrimitiveRoot_pow_mod h i, ← isPrimitiveRoot_pow_mod h j]
  exact ⟨fun H ↦ h.pow_inj (Nat.mod_lt i hn) (Nat.mod_lt j hn) H, fun H ↦ congrArg (ζ ^ ·) H⟩

/-- When `(ℓ : k₀) ≠ 0` and `ℓ` is prime, $\bar{k}_0$ admits a compatible system of $\ell^r$-th
roots of unity. -/
theorem exists_compatEllRoots (k₀ : Type u) [Field k₀] (ℓ : ℕ) [hp : Fact ℓ.Prime]
    (hℓ : (ℓ : k₀) ≠ 0) : Nonempty (CompatEllRoots k₀ ℓ) := by
  have hℓK : (ℓ : AlgebraicClosure k₀) ≠ 0 :=
    fun h ↦ hℓ ((algebraMap k₀ (AlgebraicClosure k₀)).injective (by simpa using h))
  let P : (AlgebraicClosure k₀)[X] := Polynomial.X ^ ℓ - 1
  have hsep : P.Separable :=
    Polynomial.separable_X_pow_sub_C (1 : AlgebraicClosure k₀) hℓK one_ne_zero
  have hcard : P.roots.card = ℓ := by
    rw [IsAlgClosed.card_roots_eq_natDegree]
    simpa [P] using Polynomial.natDegree_X_pow_sub_C (n := ℓ) (a := (1 : AlgebraicClosure k₀))
  have hnodup : P.roots.Nodup := Polynomial.nodup_roots hsep
  have h2 : 2 ≤ P.roots.card := hcard ▸ hp.1.two_le
  obtain ⟨ζ₁, hζ₁_mem, hζ₁_ne⟩ := exists_mem_ne_of_nodup_two_le hnodup h2 1
  have hζ₁_pow : ζ₁ ^ ℓ = 1 := by
    have hr := (Polynomial.mem_roots (Polynomial.X_pow_sub_C_ne_zero hp.1.pos
      (1 : AlgebraicClosure k₀))).mp hζ₁_mem
    simpa [P, Polynomial.IsRoot.def, sub_eq_zero] using hr
  refine ⟨⟨compatEllRootSeq ℓ ζ₁, rfl, fun r ↦ ?_, hζ₁_ne⟩⟩
  cases r with
  | zero => exact hζ₁_pow
  | succ r =>
    exact (IsAlgClosed.exists_pow_nat_eq (compatEllRootSeq ℓ ζ₁ (r + 1)) hp.1.pos).choose_spec

private lemma compatEllRoots_pow_sub {k₀ : Type u} [Field k₀] {ℓ : ℕ} (ζ : CompatEllRoots k₀ ℓ) :
    ∀ {r j : ℕ}, j ≤ r → ζ.root r ^ (ℓ ^ j) = ζ.root (r - j)
  | r, 0, _ => by simp
  | r + 1, j + 1, h => by
    rw [pow_succ', pow_mul, ζ.root_succ, compatEllRoots_pow_sub ζ (by omega : j ≤ r)]
    simp [Nat.succ_sub_succ]

/-- At level `r`, `ζ.root r` is an `ℓ ^ r`-th root of unity. -/
theorem CompatEllRoots.root_pow_eq_one {k₀ : Type u} [Field k₀] {ℓ : ℕ}
    (ζ : CompatEllRoots k₀ ℓ) (r : ℕ) : ζ.root r ^ (ℓ ^ r) = 1 := by
  rw [compatEllRoots_pow_sub ζ le_rfl, Nat.sub_self, ζ.root_zero]

/-- At level `r`, `ζ.root r` is a primitive `ℓ ^ r`-th root of unity. -/
theorem CompatEllRoots.isPrimitiveRoot {k₀ : Type u} [Field k₀] {ℓ : ℕ} [hp : Fact ℓ.Prime]
    (ζ : CompatEllRoots k₀ ℓ) (r : ℕ) : IsPrimitiveRoot (ζ.root r) (ℓ ^ r) := by
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨ζ.root_pow_eq_one r, fun k hk ↦ ?_⟩
  cases r with
  | zero => simp
  | succ r =>
    by_contra hndvd
    have hdvd_ord : orderOf (ζ.root (r + 1)) ∣ ℓ ^ (r + 1) :=
      orderOf_dvd_of_pow_eq_one (ζ.root_pow_eq_one (r + 1))
    obtain ⟨j, hj_le, hj_eq⟩ := (Nat.dvd_prime_pow hp.1).mp hdvd_ord
    rcases eq_or_lt_of_le hj_le with rfl | hj_lt
    · exact hndvd (hj_eq ▸ orderOf_dvd_of_pow_eq_one hk)
    · have hj_le_r : j ≤ r := Nat.lt_succ_iff.mp hj_lt
      have hpow_r : ζ.root (r + 1) ^ (ℓ ^ r) = 1 := by
        calc
          ζ.root (r + 1) ^ (ℓ ^ r)
              = ζ.root (r + 1) ^ (ℓ ^ (j + (r - j))) := by rw [Nat.add_sub_of_le hj_le_r]
          _ = (ζ.root (r + 1) ^ orderOf (ζ.root (r + 1))) ^ (ℓ ^ (r - j)) := by
              rw [pow_add, pow_mul, hj_eq]
          _ = 1 := by rw [pow_orderOf_eq_one, one_pow]
      rw [compatEllRoots_pow_sub ζ (Nat.le_succ r), show r + 1 - r = 1 by omega] at hpow_r
      exact ζ.root_one_ne hpow_r

/-- A compatible system of `ℓ`-power roots of unity in $\bar{k}_0$ forces `(ℓ : k₀) ≠ 0`. -/
theorem CompatEllRoots.prime_ne_zero {k₀ : Type u} [Field k₀] {ℓ : ℕ} [hp : Fact ℓ.Prime]
    (ζ : CompatEllRoots k₀ ℓ) : (ℓ : k₀) ≠ 0 := by
  intro hℓ0
  have hℓK : (ℓ : AlgebraicClosure k₀) = 0 := by
    rw [← map_natCast (algebraMap k₀ (AlgebraicClosure k₀)), hℓ0, map_zero]
  have hchar : CharP (AlgebraicClosure k₀) ℓ :=
    (CharP.charP_iff_prime_eq_zero hp.1).mpr hℓK
  have hsub : (ζ.root 1 - 1) ^ ℓ = 0 := by
    rw [sub_pow_char, ζ.root_succ 0, ζ.root_zero, one_pow, sub_self]
  exact ζ.root_one_ne (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub))

private noncomputable def algClosedToLocalGeomGeneric (k₀ : Type u) [Field k₀] :
    AlgebraicClosure k₀ →+* localGeomGenericField k₀ :=
  (algebraMap (localTraitField k₀) (localGeomGenericField k₀)).comp
    (HahnSeries.C : AlgebraicClosure k₀ →+* localTraitField k₀)

private lemma isPrimitiveRoot_compatEllRoots_in_geom {k₀ : Type u} [Field k₀] {ℓ : ℕ}
    [Fact ℓ.Prime] (ζ : CompatEllRoots k₀ ℓ) (r : ℕ) :
    IsPrimitiveRoot (algClosedToLocalGeomGeneric k₀ (ζ.root r)) (ℓ ^ r) :=
  (ζ.isPrimitiveRoot r).map_of_injective (algClosedToLocalGeomGeneric k₀).injective

private noncomputable def localUniformizerInGeom (k₀ : Type u) [Field k₀] :
    localGeomGenericField k₀ :=
  algebraMap (localTraitField k₀) (localGeomGenericField k₀) (HahnSeries.single 1 1)

private lemma localUniformizerInGeom_ne_zero (k₀ : Type u) [Field k₀] :
    localUniformizerInGeom k₀ ≠ 0 := by
  intro h
  have h1 : (HahnSeries.single (1 : ℤ) (1 : AlgebraicClosure k₀)) = 0 :=
    (algebraMap (localTraitField k₀) (localGeomGenericField k₀)).injective
      (by rw [map_zero]; exact h)
  have hc := congrArg (fun x : localTraitField k₀ ↦ x.coeff (1 : ℤ)) h1; simp at hc

private noncomputable def compatUniformizerRoot (k₀ : Type u) [Field k₀] (ℓ : ℕ)
    [hp : Fact ℓ.Prime] : ℕ → localGeomGenericField k₀
  | 0 => localUniformizerInGeom k₀
  | r + 1 => (IsAlgClosed.exists_pow_nat_eq (compatUniformizerRoot k₀ ℓ r) hp.1.pos).choose

private lemma compatUniformizerRoot_succ (k₀ : Type u) [Field k₀] (ℓ : ℕ) [hp : Fact ℓ.Prime]
    (r : ℕ) :
    compatUniformizerRoot k₀ ℓ (r + 1) ^ ℓ = compatUniformizerRoot k₀ ℓ r :=
  (IsAlgClosed.exists_pow_nat_eq (compatUniformizerRoot k₀ ℓ r) hp.1.pos).choose_spec

private lemma compatUniformizerRoot_pow (k₀ : Type u) [Field k₀] (ℓ : ℕ) [hp : Fact ℓ.Prime] :
    ∀ r : ℕ, compatUniformizerRoot k₀ ℓ r ^ (ℓ ^ r) = localUniformizerInGeom k₀
  | 0 => by simp [compatUniformizerRoot]
  | r + 1 => by
    rw [pow_succ', pow_mul, compatUniformizerRoot_succ, compatUniformizerRoot_pow k₀ ℓ r]

private lemma compatUniformizerRoot_ne_zero (k₀ : Type u) [Field k₀] (ℓ : ℕ) [Fact ℓ.Prime]
    (r : ℕ) : compatUniformizerRoot k₀ ℓ r ≠ 0 := by
  intro h
  have hpow := compatUniformizerRoot_pow k₀ ℓ r
  rw [h, zero_pow (pow_ne_zero r (Fact.out : ℓ.Prime).ne_zero)] at hpow
  exact localUniformizerInGeom_ne_zero k₀ hpow.symm

private lemma tame_exists_pow_of_root {k₀ : Type u} [Field k₀] {ℓ : ℕ} [Fact ℓ.Prime]
    (ζ : CompatEllRoots k₀ ℓ) (τ : localGeomGenericField k₀ ≃ₐ[localTraitField k₀]
      localGeomGenericField k₀)
    (r : ℕ) {v : localGeomGenericField k₀} (hv : v ^ (ℓ ^ r) = localUniformizerInGeom k₀) :
    ∃ j : ℕ, j < ℓ ^ r ∧
      τ v = algClosedToLocalGeomGeneric k₀ (ζ.root r) ^ j * v := by
  have hv0 : v ≠ 0 := fun h ↦ by
    rw [h, zero_pow (pow_ne_zero r (Fact.out : ℓ.Prime).ne_zero)] at hv
    exact localUniformizerInGeom_ne_zero k₀ hv.symm
  have hpow : (τ v / v) ^ (ℓ ^ r) = 1 := by
    rw [div_pow, ← map_pow, hv]
    have hfix : τ (localUniformizerInGeom k₀) = localUniformizerInGeom k₀ := τ.commutes _
    rw [hfix, div_self (by rw [← hv]; exact pow_ne_zero _ hv0)]
  obtain ⟨j, hj_lt, hj_eq⟩ := (isPrimitiveRoot_compatEllRoots_in_geom ζ r).eq_pow_of_pow_eq_one hpow
  refine ⟨j, hj_lt, ?_⟩
  rw [hj_eq, div_mul_cancel₀ _ hv0]

private noncomputable def tameExponentNat {k₀ : Type u} [Field k₀] {ℓ : ℕ} [Fact ℓ.Prime]
    (ζ : CompatEllRoots k₀ ℓ)
    (τ : localGeomGenericField k₀ ≃ₐ[localTraitField k₀] localGeomGenericField k₀) (r : ℕ) :
    ℕ :=
  (tame_exists_pow_of_root ζ τ r (compatUniformizerRoot_pow k₀ ℓ r)).choose

private lemma tameExponentNat_spec {k₀ : Type u} [Field k₀] {ℓ : ℕ} [Fact ℓ.Prime]
    (ζ : CompatEllRoots k₀ ℓ)
    (τ : localGeomGenericField k₀ ≃ₐ[localTraitField k₀] localGeomGenericField k₀) (r : ℕ) :
    τ (compatUniformizerRoot k₀ ℓ r) =
      algClosedToLocalGeomGeneric k₀ (ζ.root r) ^ tameExponentNat ζ τ r *
        compatUniformizerRoot k₀ ℓ r :=
  (tame_exists_pow_of_root ζ τ r (compatUniformizerRoot_pow k₀ ℓ r)).choose_spec.2

private lemma tameExponentNat_independent {k₀ : Type u} [Field k₀] {ℓ : ℕ} [Fact ℓ.Prime]
    (ζ : CompatEllRoots k₀ ℓ)
    (τ : localGeomGenericField k₀ ≃ₐ[localTraitField k₀] localGeomGenericField k₀) (r : ℕ)
    {v : localGeomGenericField k₀} (hv : v ^ (ℓ ^ r) = localUniformizerInGeom k₀) :
    τ v = algClosedToLocalGeomGeneric k₀ (ζ.root r) ^ tameExponentNat ζ τ r * v := by
  have hu0 := compatUniformizerRoot_ne_zero k₀ ℓ r
  have hdiv : (v / compatUniformizerRoot k₀ ℓ r) ^ (ℓ ^ r) = 1 := by
    rw [div_pow, hv, compatUniformizerRoot_pow,
      div_self (localUniformizerInGeom_ne_zero k₀)]
  obtain ⟨m, _, hm⟩ := (isPrimitiveRoot_compatEllRoots_in_geom ζ r).eq_pow_of_pow_eq_one hdiv
  have hv_eq : v =
      algClosedToLocalGeomGeneric k₀ (ζ.root r) ^ m * compatUniformizerRoot k₀ ℓ r := by
    rw [hm, div_mul_cancel₀ _ hu0]
  have hfix : τ (algClosedToLocalGeomGeneric k₀ (ζ.root r)) =
      algClosedToLocalGeomGeneric k₀ (ζ.root r) := τ.commutes _
  rw [hv_eq, map_mul, map_pow, hfix, tameExponentNat_spec ζ τ r]
  ring

private lemma tameExponentNat_compat {k₀ : Type u} [Field k₀] {ℓ : ℕ} [Fact ℓ.Prime]
    (ζ : CompatEllRoots k₀ ℓ)
    (τ : localGeomGenericField k₀ ≃ₐ[localTraitField k₀] localGeomGenericField k₀) (r : ℕ) :
    (ℓ : ℤ) ^ r ∣ (tameExponentNat ζ τ (r + 1) : ℤ) - (tameExponentNat ζ τ r : ℤ) := by
  have h1 := congrArg (· ^ ℓ) (tameExponentNat_spec ζ τ (r + 1))
  rw [← map_pow, mul_pow, compatUniformizerRoot_succ, ← pow_mul, mul_comm _ ℓ, pow_mul,
    ← map_pow (algClosedToLocalGeomGeneric k₀), ζ.root_succ, tameExponentNat_spec ζ τ r] at h1
  have hu0 := compatUniformizerRoot_ne_zero k₀ ℓ r
  have hpow_eq := mul_right_cancel₀ hu0 h1
  have hmod := (isPrimitiveRoot_pow_eq_pow_iff_modEq (pow_pos (Fact.out : ℓ.Prime).pos r)
    (isPrimitiveRoot_compatEllRoots_in_geom ζ r)).mp hpow_eq
  rw [Nat.modEq_iff_dvd] at hmod
  simpa using hmod

/-- The tame $\ell$-adic inertia character $t_\ell : \mathrm{Gal}(\Omega_{\mathrm{loc}} /
\bar{k}_0\llparenthesis T \rrparenthesis) \to \mathbb{Z}_\ell$, sending $\tau$ to the $\ell$-adic
limit of $j_r \pmod{\ell^r}$ where $\tau(T^{1/\ell^r}) = \zeta_r^{j_r} T^{1/\ell^r}$. -/
noncomputable def tameEllAdicChar (k₀ : Type u) [Field k₀] (ℓ : ℕ) [Fact ℓ.Prime]
    (ζ : CompatEllRoots k₀ ℓ)
    (τ : localGeomGenericField k₀ ≃ₐ[localTraitField k₀] localGeomGenericField k₀) : ℤ_[ℓ] :=
  PadicInt.ofIntSeq (fun r ↦ (tameExponentNat ζ τ r : ℤ))
    (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub _ ℓ (tameExponentNat_compat ζ τ))

private lemma tameEllAdicChar_toZModPow (k₀ : Type u) [Field k₀] (ℓ : ℕ) [Fact ℓ.Prime]
    (ζ : CompatEllRoots k₀ ℓ)
    (τ : localGeomGenericField k₀ ≃ₐ[localTraitField k₀] localGeomGenericField k₀) (r : ℕ) :
    (tameEllAdicChar k₀ ℓ ζ τ).toZModPow r = (tameExponentNat ζ τ r : ZMod (ℓ ^ r)) := by
  simpa [tameEllAdicChar] using
    PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub (fun r ↦ (tameExponentNat ζ τ r : ℤ)) ℓ
      (tameExponentNat_compat ζ τ) r

/-- Characterization of `tameEllAdicChar` on any `ℓ ^ r`-th root `v` of `T` in `Ω_loc`. -/
theorem tameEllAdicChar_spec {k₀ : Type u} [Field k₀] {ℓ : ℕ} [Fact ℓ.Prime]
    (ζ : CompatEllRoots k₀ ℓ)
    (τ : localGeomGenericField k₀ ≃ₐ[localTraitField k₀] localGeomGenericField k₀) (r : ℕ)
    {v : localGeomGenericField k₀}
    (hv : v ^ (ℓ ^ r) =
      algebraMap (localTraitField k₀) (localGeomGenericField k₀) (HahnSeries.single 1 1)) :
    τ v = algebraMap (localTraitField k₀) (localGeomGenericField k₀)
        (HahnSeries.C (ζ.root r)) ^ ((tameEllAdicChar k₀ ℓ ζ τ).toZModPow r).val * v := by
  change τ v = algClosedToLocalGeomGeneric k₀ (ζ.root r) ^
    ((tameEllAdicChar k₀ ℓ ζ τ).toZModPow r).val * v
  rw [tameEllAdicChar_toZModPow, ZMod.val_natCast,
    isPrimitiveRoot_pow_mod (isPrimitiveRoot_compatEllRoots_in_geom ζ r)]
  exact tameExponentNat_independent ζ τ r hv

/-- Congruence characterization `(tameEllAdicChar ... τ).toZModPow r = a` on any `ℓ ^ r`-th root
`v` of `T` in `Ω_loc`. -/
theorem tameEllAdicChar_toZModPow_eq_iff {k₀ : Type u} [Field k₀] {ℓ : ℕ} [Fact ℓ.Prime]
    (ζ : CompatEllRoots k₀ ℓ)
    (τ : localGeomGenericField k₀ ≃ₐ[localTraitField k₀] localGeomGenericField k₀) (r : ℕ)
    {v : localGeomGenericField k₀}
    (hv : v ^ (ℓ ^ r) =
      algebraMap (localTraitField k₀) (localGeomGenericField k₀) (HahnSeries.single 1 1))
    {a : ZMod (ℓ ^ r)} :
    (tameEllAdicChar k₀ ℓ ζ τ).toZModPow r = a ↔
      τ v = algebraMap (localTraitField k₀) (localGeomGenericField k₀)
          (HahnSeries.C (ζ.root r)) ^ a.val * v := by
  have hv0 : v ≠ 0 := fun h ↦ by
    rw [h, zero_pow (pow_ne_zero r (Fact.out : ℓ.Prime).ne_zero)] at hv
    exact localUniformizerInGeom_ne_zero k₀ hv.symm
  rw [tameEllAdicChar_spec ζ τ r hv]
  constructor
  · rintro rfl; rfl
  · intro h
    have hpow := mul_right_cancel₀ hv0 h
    have hmod := (isPrimitiveRoot_pow_eq_pow_iff_modEq (pow_pos (Fact.out : ℓ.Prime).pos r)
      (isPrimitiveRoot_compatEllRoots_in_geom ζ r)).mp hpow
    exact ZMod.val_injective (ℓ ^ r) <| by
      rw [Nat.ModEq, Nat.mod_eq_of_lt a.val_lt,
        Nat.mod_eq_of_lt ((tameEllAdicChar k₀ ℓ ζ τ).toZModPow r).val_lt] at hmod
      exact hmod

/-- The tame character sends the identity automorphism to `0`. -/
@[simp]
theorem tameEllAdicChar_one (k₀ : Type u) [Field k₀] (ℓ : ℕ) [Fact ℓ.Prime]
    (ζ : CompatEllRoots k₀ ℓ) :
    tameEllAdicChar k₀ ℓ ζ 1 = 0 := by
  rw [← PadicInt.ext_of_toZModPow]
  intro r
  rw [map_zero, tameEllAdicChar_toZModPow_eq_iff ζ 1 r (compatUniformizerRoot_pow k₀ ℓ r)]
  simp

/-- The tame character converts composition in `Gal(Ω_loc / k̄₀⸨T⸩)` into addition in `ℤ_[ℓ]`. -/
@[simp]
theorem tameEllAdicChar_mul (k₀ : Type u) [Field k₀] (ℓ : ℕ) [Fact ℓ.Prime]
    (ζ : CompatEllRoots k₀ ℓ)
    (τ₁ τ₂ : localGeomGenericField k₀ ≃ₐ[localTraitField k₀] localGeomGenericField k₀) :
    tameEllAdicChar k₀ ℓ ζ (τ₁ * τ₂) =
      tameEllAdicChar k₀ ℓ ζ τ₁ + tameEllAdicChar k₀ ℓ ζ τ₂ := by
  rw [← PadicInt.ext_of_toZModPow]
  intro r
  rw [map_add, tameEllAdicChar_toZModPow_eq_iff ζ (τ₁ * τ₂) r (compatUniformizerRoot_pow k₀ ℓ r)]
  change τ₁ (τ₂ (compatUniformizerRoot k₀ ℓ r)) =
    algClosedToLocalGeomGeneric k₀ (ζ.root r) ^
      (((tameEllAdicChar k₀ ℓ ζ τ₁).toZModPow r +
        (tameEllAdicChar k₀ ℓ ζ τ₂).toZModPow r).val) * compatUniformizerRoot k₀ ℓ r
  rw [tameEllAdicChar_spec ζ τ₂ r (compatUniformizerRoot_pow k₀ ℓ r), map_mul, map_pow]
  change τ₁ (algClosedToLocalGeomGeneric k₀ (ζ.root r)) ^ _ *
      τ₁ (compatUniformizerRoot k₀ ℓ r) = _
  have hτ₁_fix : τ₁ (algClosedToLocalGeomGeneric k₀ (ζ.root r)) =
      algClosedToLocalGeomGeneric k₀ (ζ.root r) := τ₁.commutes _
  rw [hτ₁_fix, tameEllAdicChar_spec ζ τ₁ r (compatUniformizerRoot_pow k₀ ℓ r)]
  have hmod : algClosedToLocalGeomGeneric k₀ (ζ.root r) ^
        (((tameEllAdicChar k₀ ℓ ζ τ₂).toZModPow r).val +
          ((tameEllAdicChar k₀ ℓ ζ τ₁).toZModPow r).val) =
      algClosedToLocalGeomGeneric k₀ (ζ.root r) ^
        (((tameEllAdicChar k₀ ℓ ζ τ₁).toZModPow r +
          (tameEllAdicChar k₀ ℓ ζ τ₂).toZModPow r).val) := by
    rw [ZMod.val_add, add_comm]
    exact (isPrimitiveRoot_pow_mod (isPrimitiveRoot_compatEllRoots_in_geom ζ r) _).symm
  calc
    algClosedToLocalGeomGeneric k₀ (ζ.root r) ^ ((tameEllAdicChar k₀ ℓ ζ τ₂).toZModPow r).val *
        (algClosedToLocalGeomGeneric k₀ (ζ.root r) ^
          ((tameEllAdicChar k₀ ℓ ζ τ₁).toZModPow r).val * compatUniformizerRoot k₀ ℓ r)
        = algClosedToLocalGeomGeneric k₀ (ζ.root r) ^
            (((tameEllAdicChar k₀ ℓ ζ τ₂).toZModPow r).val +
              ((tameEllAdicChar k₀ ℓ ζ τ₁).toZModPow r).val) *
            compatUniformizerRoot k₀ ℓ r := by rw [pow_add]; ring
    _ = _ := by rw [hmod]

/-- Continuity of `tameEllAdicChar` with respect to the Krull topology on
`Gal(Ω_loc / k̄₀⸨T⸩)` and the `ℓ`-adic metric on `ℤ_[ℓ]`. -/
@[fun_prop]
theorem continuous_tameEllAdicChar (k₀ : Type u) [Field k₀] (ℓ : ℕ) [hp : Fact ℓ.Prime]
    (ζ : CompatEllRoots k₀ ℓ) :
    Continuous (tameEllAdicChar k₀ ℓ ζ) := by
  rw [continuous_iff_continuousAt]
  intro τ₀
  rw [ContinuousAt, Metric.nhds_basis_ball.tendsto_right_iff]
  intro ε hε
  obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one hε
    (inv_lt_one_of_one_lt₀ (show (1 : ℝ) < (ℓ : ℝ) from by exact_mod_cast hp.1.one_lt))
  have hpow_lt : (ℓ : ℝ) ^ (-(r : ℤ)) < ε := by
    simpa [zpow_neg, zpow_natCast, inv_pow] using hr
  let F := localTraitField k₀
  let Ω := localGeomGenericField k₀
  let u : Ω := compatUniformizerRoot k₀ ℓ r
  let L : IntermediateField F Ω := F⟮u⟯
  have hu_int : IsIntegral F u := IsAlgebraic.isIntegral (Algebra.IsAlgebraic.isAlgebraic u)
  have : FiniteDimensional F L := IntermediateField.adjoin.finiteDimensional hu_int
  have hL_open : IsOpen (L.fixingSubgroup : Set (Ω ≃ₐ[F] Ω)) :=
    IntermediateField.fixingSubgroup_isOpen L
  let U : Set (Ω ≃ₐ[F] Ω) :=
    (fun τ : Ω ≃ₐ[F] Ω ↦ τ₀⁻¹ * τ) ⁻¹' (L.fixingSubgroup : Set (Ω ≃ₐ[F] Ω))
  have hU_open : IsOpen U := hL_open.preimage (continuous_const.mul continuous_id)
  have hτ₀U : τ₀ ∈ U := by
    change τ₀⁻¹ * τ₀ ∈ L.fixingSubgroup
    rw [inv_mul_cancel]
    exact L.fixingSubgroup.one_mem
  refine Filter.Eventually.mono (hU_open.mem_nhds hτ₀U) fun τ hτ ↦ Metric.mem_ball.mpr ?_
  have hδ_mem : τ₀⁻¹ * τ ∈ L.fixingSubgroup := hτ
  have hτ_eq : τ = τ₀ * (τ₀⁻¹ * τ) := by simp
  have hdiff : tameEllAdicChar k₀ ℓ ζ τ - tameEllAdicChar k₀ ℓ ζ τ₀ =
      tameEllAdicChar k₀ ℓ ζ (τ₀⁻¹ * τ) := by
    conv_lhs => rw [hτ_eq, tameEllAdicChar_mul]
    abel
  have hδu : (τ₀⁻¹ * τ) u = u :=
    (IntermediateField.mem_fixingSubgroup_iff L (τ₀⁻¹ * τ)).mp hδ_mem u
      (IntermediateField.mem_adjoin_simple_self F u)
  have hker : tameEllAdicChar k₀ ℓ ζ (τ₀⁻¹ * τ) ∈
      RingHom.ker (PadicInt.toZModPow (p := ℓ) r) := by
    rw [RingHom.mem_ker, tameEllAdicChar_toZModPow_eq_iff ζ (τ₀⁻¹ * τ) r
      (compatUniformizerRoot_pow k₀ ℓ r)]
    simpa using hδu
  have hnorm : ‖tameEllAdicChar k₀ ℓ ζ (τ₀⁻¹ * τ)‖ ≤ (ℓ : ℝ) ^ (-(r : ℤ)) :=
    (PadicInt.norm_le_pow_iff_mem_span_pow _ r).mpr
      (PadicInt.ker_toZModPow (p := ℓ) r ▸ hker)
  rw [dist_eq_norm, hdiff]
  exact hnorm.trans_lt hpow_lt

private lemma tameEllAdicChar_pow {k₀ : Type u} [Field k₀] {ℓ : ℕ} [Fact ℓ.Prime]
    (ζ : CompatEllRoots k₀ ℓ)
    (τ : localGeomGenericField k₀ ≃ₐ[localTraitField k₀] localGeomGenericField k₀) (m : ℕ) :
    tameEllAdicChar k₀ ℓ ζ (τ ^ m) = (m : ℤ_[ℓ]) * tameEllAdicChar k₀ ℓ ζ τ := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, tameEllAdicChar_mul, ih, Nat.cast_succ, add_mul, one_mul, add_comm]

/-- Conjugation of an inertia automorphism `τ` by a local geometric Frobenius lift `σ`. -/
noncomputable def conjByLocalGeomLift {k₀ : Type u} [Field k₀] [Finite k₀]
    (σ : localGeomGenericField k₀ ≃+* localGeomGenericField k₀)
    (hσ : IsLocalGeomFrobeniusLift k₀ σ)
    (τ : localGeomGenericField k₀ ≃ₐ[localTraitField k₀] localGeomGenericField k₀) :
    localGeomGenericField k₀ ≃ₐ[localTraitField k₀] localGeomGenericField k₀ where
  toRingEquiv := σ * τ.toRingEquiv * σ.symm
  commutes' x := by
    change σ (τ (σ.symm (algebraMap (localTraitField k₀) (localGeomGenericField k₀) x))) =
      algebraMap (localTraitField k₀) (localGeomGenericField k₀) x
    have hσ_symm : σ (algebraMap (localTraitField k₀) (localGeomGenericField k₀)
          ((localTraitFieldFrobeniusInv k₀).symm x)) =
        algebraMap (localTraitField k₀) (localGeomGenericField k₀) x := by
      have hx := RingHom.congr_fun hσ ((localTraitFieldFrobeniusInv k₀).symm x)
      change σ (algebraMap (localTraitField k₀) (localGeomGenericField k₀)
        ((localTraitFieldFrobeniusInv k₀).symm x)) =
        algebraMap (localTraitField k₀) (localGeomGenericField k₀)
          ((localTraitFieldFrobeniusInv k₀) ((localTraitFieldFrobeniusInv k₀).symm x)) at hx
      simpa [RingEquiv.apply_symm_apply] using hx
    have hinv : σ.symm (algebraMap (localTraitField k₀) (localGeomGenericField k₀) x) =
        algebraMap (localTraitField k₀) (localGeomGenericField k₀)
          ((localTraitFieldFrobeniusInv k₀).symm x) :=
      σ.injective (by rw [RingEquiv.apply_symm_apply, hσ_symm])
    rw [hinv, τ.commutes, hσ_symm]

/-- Pointwise evaluation of `conjByLocalGeomLift`:
`(conjByLocalGeomLift σ hσ τ) x = σ (τ (σ.symm x))`. -/
@[simp]
theorem conjByLocalGeomLift_apply {k₀ : Type u} [Field k₀] [Finite k₀]
    (σ : localGeomGenericField k₀ ≃+* localGeomGenericField k₀)
    (hσ : IsLocalGeomFrobeniusLift k₀ σ)
    (τ : localGeomGenericField k₀ ≃ₐ[localTraitField k₀] localGeomGenericField k₀)
    (x : localGeomGenericField k₀) :
    conjByLocalGeomLift σ hσ τ x = σ (τ (σ.symm x)) := by
  dsimp only [conjByLocalGeomLift]; rfl

/-- Frobenius conjugation law for the tame character:
$|k_0| \cdot t_\ell(\sigma \tau \sigma^{-1}) = t_\ell(\tau)$. -/
theorem tameEllAdicChar_conj_lift {k₀ : Type u} [Field k₀] [Finite k₀] {ℓ : ℕ} [Fact ℓ.Prime]
    (ζ : CompatEllRoots k₀ ℓ)
    (σ : localGeomGenericField k₀ ≃+* localGeomGenericField k₀)
    (hσ : IsLocalGeomFrobeniusLift k₀ σ)
    (τ : localGeomGenericField k₀ ≃ₐ[localTraitField k₀] localGeomGenericField k₀) :
    (Nat.card k₀ : ℤ_[ℓ]) * tameEllAdicChar k₀ ℓ ζ (conjByLocalGeomLift σ hσ τ) =
      tameEllAdicChar k₀ ℓ ζ τ := by
  rw [← PadicInt.ext_of_toZModPow]; intro r
  rw [← tameEllAdicChar_pow ζ (conjByLocalGeomLift σ hσ τ) (Nat.card k₀),
    tameEllAdicChar_toZModPow_eq_iff ζ _ r (compatUniformizerRoot_pow k₀ ℓ r)]
  change (conjByLocalGeomLift σ hσ τ ^ Nat.card k₀) (compatUniformizerRoot k₀ ℓ r) =
    algClosedToLocalGeomGeneric k₀ (ζ.root r) ^
      ((tameEllAdicChar k₀ ℓ ζ τ).toZModPow r).val * compatUniformizerRoot k₀ ℓ r
  have hσ_u : (σ.symm (compatUniformizerRoot k₀ ℓ r)) ^ (ℓ ^ r) = localUniformizerInGeom k₀ := by
    rw [← map_pow, compatUniformizerRoot_pow]; apply σ.injective; rw [RingEquiv.apply_symm_apply]
    have h1 := RingHom.congr_fun hσ (HahnSeries.single (1 : ℤ) (1 : AlgebraicClosure k₀))
    change σ (localUniformizerInGeom k₀) =
      algebraMap (localTraitField k₀) (localGeomGenericField k₀)
        (localTraitFieldFrobeniusInv k₀ (HahnSeries.single 1 1)) at h1
    rw [localTraitFieldFrobeniusInv_single_one] at h1
    exact h1.symm
  have hstep : (conjByLocalGeomLift σ hσ τ) (compatUniformizerRoot k₀ ℓ r) =
      σ (algClosedToLocalGeomGeneric k₀ (ζ.root r)) ^
          ((tameEllAdicChar k₀ ℓ ζ τ).toZModPow r).val *
        compatUniformizerRoot k₀ ℓ r := by
    rw [conjByLocalGeomLift_apply]
    rw [tameEllAdicChar_spec ζ τ r hσ_u, map_mul, map_pow, RingEquiv.apply_symm_apply]
    rfl
  let c : localGeomGenericField k₀ :=
    σ (algClosedToLocalGeomGeneric k₀ (ζ.root r)) ^
      ((tameEllAdicChar k₀ ℓ ζ τ).toZModPow r).val
  have hσζ : σ (algClosedToLocalGeomGeneric k₀ (ζ.root r)) =
      algClosedToLocalGeomGeneric k₀ (geomFrobeniusAlgClosedInv k₀ (ζ.root r)) := by
    have h1 := RingHom.congr_fun hσ (HahnSeries.C (ζ.root r))
    change σ (algClosedToLocalGeomGeneric k₀ (ζ.root r)) =
      algebraMap (localTraitField k₀) (localGeomGenericField k₀)
        (localTraitFieldFrobeniusInv k₀ (HahnSeries.C (ζ.root r))) at h1
    rw [localTraitFieldFrobeniusInv_C] at h1
    exact h1
  have hc_fix : (conjByLocalGeomLift σ hσ τ) c = c := by
    let c₀ : localTraitField k₀ :=
      HahnSeries.C (geomFrobeniusAlgClosedInv k₀ (ζ.root r)) ^
        ((tameEllAdicChar k₀ ℓ ζ τ).toZModPow r).val
    have hc_eq : algebraMap (localTraitField k₀) (localGeomGenericField k₀) c₀ = c := by
      dsimp only [c₀, c]; rw [map_pow, hσζ]; rfl
    rw [← hc_eq]; exact (conjByLocalGeomLift σ hσ τ).commutes c₀
  have hpow_m : ∀ m : ℕ, (conjByLocalGeomLift σ hσ τ ^ m) (compatUniformizerRoot k₀ ℓ r) =
      c ^ m * compatUniformizerRoot k₀ ℓ r := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, hc_fix, hstep]
      change c ^ m * (c * compatUniformizerRoot k₀ ℓ r) = c ^ (m + 1) * compatUniformizerRoot k₀ ℓ r
      rw [pow_succ']; ring
  rw [hpow_m (Nat.card k₀)]; congr 1
  dsimp only [c]; rw [← pow_mul, mul_comm, pow_mul]; congr 1
  rw [hσζ, ← map_pow, geomFrobeniusAlgClosedInv_pow_card]

private lemma irreducible_X_pow_sub_single {k₀ : Type u} [Field k₀] {ℓ : ℕ} [hp : Fact ℓ.Prime]
    (r : ℕ) :
    Irreducible (Polynomial.X ^ (ℓ ^ r) -
      Polynomial.C (HahnSeries.single (1 : ℤ) (1 : AlgebraicClosure k₀) :
        localTraitField k₀)) := by
  let P₀ : (localTraitRing k₀)[X] := Polynomial.X ^ (ℓ ^ r) - Polynomial.C PowerSeries.X
  let 𝓟 : Ideal (localTraitRing k₀) := Ideal.span {PowerSeries.X}
  have hnotmem : PowerSeries.X ∉ 𝓟 ^ 2 := by
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]; rintro ⟨q, hq⟩
    have h1 := congrArg (PowerSeries.coeff 1) hq
    simp [sq, mul_assoc, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ,
      PowerSeries.coeff_X] at h1
  have heis : P₀.IsEisensteinAt 𝓟 :=
    TauCeti.isEisensteinAt_X_pow_sub_C (Ideal.mem_span_singleton_self _) hnotmem
      (pow_pos hp.1.pos r)
  have hprime : 𝓟.IsPrime :=
    (Ideal.span_singleton_prime PowerSeries.X_ne_zero).mpr PowerSeries.prime_X
  have hmon : P₀.Monic := Polynomial.monic_X_pow_sub_C _ (pow_ne_zero r hp.1.ne_zero)
  have hdeg : 0 < P₀.natDegree := by rw [Polynomial.natDegree_X_pow_sub_C]; exact pow_pos hp.1.pos r
  have hirr : Irreducible (P₀.map (algebraMap (localTraitRing k₀) (localTraitField k₀))) :=
    (Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map hmon).mp
      (heis.irreducible hprime hmon.isPrimitive hdeg)
  simpa [P₀, LaurentSeries.coe_algebraMap] using hirr

private lemma exists_mem_fixingSubgroup_tame_ne_zero_step {k₀ : Type u} [Field k₀] {ℓ : ℕ}
    [hp : Fact ℓ.Prime] (ζ : CompatEllRoots k₀ ℓ)
    (L : IntermediateField (localTraitField k₀) (localGeomGenericField k₀))
    [FiniteDimensional (localTraitField k₀) L] :
    ∃ τ : L.fixingSubgroup, tameEllAdicChar k₀ ℓ ζ τ.1 ≠ 0 := by
  have hℓ : (ℓ : k₀) ≠ 0 := ζ.prime_ne_zero
  let F := localTraitField k₀; let Ω := localGeomGenericField k₀
  let r := Module.finrank F L + 1
  have hr_gt : Module.finrank F L < ℓ ^ r := by
    have h1 : r < 2 ^ r := Nat.lt_pow_self (by decide)
    have h2 : 2 ^ r ≤ ℓ ^ r := Nat.pow_le_pow_left hp.1.two_le r; omega
  let u := compatUniformizerRoot k₀ ℓ r
  let P : F[X] := Polynomial.X ^ (ℓ ^ r) - Polynomial.C (HahnSeries.single (1 : ℤ) 1)
  have hP_irr : Irreducible P := irreducible_X_pow_sub_single r
  have hP_mon : P.Monic := Polynomial.monic_X_pow_sub_C _ (pow_ne_zero r hp.1.ne_zero)
  have hP_root : Polynomial.aeval u P = 0 := by
    dsimp only [P, u]
    simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      compatUniformizerRoot_pow, localUniformizerInGeom]
    exact sub_self _
  have hmin : minpoly F u = P := (minpoly.eq_of_irreducible_of_monic hP_irr hP_root hP_mon).symm
  have hu_int : IsIntegral F u := IsAlgebraic.isIntegral (Algebra.IsAlgebraic.isAlgebraic u)
  have hu_not_mem : u ∉ L := by
    intro huL
    have hle : F⟮u⟯ ≤ L := IntermediateField.adjoin_le_iff.mpr (by simpa using huL)
    have hdim : Module.finrank F ↥F⟮u⟯ ≤ Module.finrank F ↥L := Submodule.finrank_mono
      (show F⟮u⟯.toSubalgebra.toSubmodule ≤ L.toSubalgebra.toSubmodule from hle)
    rw [IntermediateField.adjoin.finrank hu_int, hmin, Polynomial.natDegree_X_pow_sub_C] at hdim
    omega
  have hℓF : ((ℓ ^ r : ℕ) : F) ≠ 0 := by
    have hne : ((ℓ ^ r : ℕ) : AlgebraicClosure k₀) ≠ 0 := by
      push_cast; exact pow_ne_zero r fun h ↦
        hℓ ((algebraMap k₀ (AlgebraicClosure k₀)).injective (by simpa using h))
    intro h0; apply hne
    rw [← map_natCast (HahnSeries.C : AlgebraicClosure k₀ →+* F), ← map_zero (HahnSeries.C :
      AlgebraicClosure k₀ →+* F)] at h0
    exact HahnSeries.C_injective (Γ := ℤ) h0
  have hP_sep : P.Separable := Polynomial.separable_X_pow_sub_C
    (HahnSeries.single (1 : ℤ) (1 : AlgebraicClosure k₀) : F) hℓF fun h0 ↦ by
    have hc := congrArg (fun z : F ↦ z.coeff (1 : ℤ)) h0; simp at hc
  have hu_sep_L : IsSeparable L u :=
    IsSeparable.tower_top L (show (minpoly F u).Separable by rw [hmin]; exact hP_sep)
  let fL := minpoly L u
  have hu_int_L : IsIntegral L u := hu_int.tower_top
  have hfL_nodup : (fL.aroots Ω).Nodup := Polynomial.nodup_roots (Polynomial.Separable.map hu_sep_L)
  have hfL_card : (fL.aroots Ω).card = fL.natDegree :=
    IsAlgClosed.card_aroots_eq_natDegree_of_isUnit_leadingCoeff
      ((minpoly.monic hu_int_L).symm ▸ isUnit_one)
  have hfL_deg : 2 ≤ fL.natDegree := by
    by_contra! hlt
    have h1 : fL.natDegree = 1 :=
      le_antisymm (Nat.lt_succ_iff.mp hlt) (minpoly.natDegree_pos hu_int_L)
    have hbot : L⟮u⟯ = ⊥ := IntermediateField.finrank_eq_one_iff.mp
      ((IntermediateField.adjoin.finrank hu_int_L).trans h1)
    obtain ⟨⟨c, hc⟩, hcu⟩ := IntermediateField.mem_bot.mp
      (hbot ▸ IntermediateField.mem_adjoin_simple_self (↥L) u)
    exact hu_not_mem (hcu ▸ hc)
  obtain ⟨y, hy_mem, hy_ne⟩ := exists_mem_ne_of_nodup_two_le hfL_nodup (hfL_card ▸ hfL_deg) u
  have hy_root : Polynomial.aeval y fL = 0 := (Polynomial.mem_aroots.mp hy_mem).2
  let pb := IntermediateField.adjoin.powerBasis hu_int_L
  have hmin_gen : minpoly (↥L) (IntermediateField.AdjoinSimple.gen (↥L) u) = fL := by
    simpa [fL, IntermediateField.AdjoinSimple.algebraMap_gen] using (minpoly.algHom_eq
      (IntermediateField.val L⟮u⟯) Subtype.coe_injective
      (IntermediateField.AdjoinSimple.gen (↥L) u)).symm
  let φ : L⟮u⟯ →ₐ[L] Ω := pb.lift y (by simpa [pb, hmin_gen] using hy_root)
  have hφ_gen : φ (IntermediateField.AdjoinSimple.gen L u) = y := pb.lift_gen y _
  have : Algebra.IsAlgebraic (↥L⟮u⟯) Ω := Algebra.IsAlgebraic.tower_top (K := L) (A := Ω) (↥L⟮u⟯)
  obtain ⟨τ₀, hτ₀⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic (K := ↥L) (L := ↥L⟮u⟯)
    (M := Ω) (E := Ω) φ
  have hτ₀_u : τ₀ u = y := by
    have h1 := AlgHom.congr_fun hτ₀ (IntermediateField.AdjoinSimple.gen (↥L) u)
    change τ₀ u = φ (IntermediateField.AdjoinSimple.gen (↥L) u) at h1
    exact h1.trans hφ_gen
  let τL : Ω ≃ₐ[L] Ω := AlgEquiv.ofBijective τ₀ ((Algebra.IsAlgebraic.algHom_bijective₂ τ₀ τ₀).1)
  let τ : Ω ≃ₐ[F] Ω := τL.restrictScalars F
  have hτ_mem : τ ∈ L.fixingSubgroup := fun ⟨x, hx⟩ ↦ τL.commutes ⟨x, hx⟩
  refine ⟨⟨τ, hτ_mem⟩, fun h0 ↦ hy_ne ?_⟩
  have hr0 := congrArg (PadicInt.toZModPow r) h0
  rw [map_zero, tameEllAdicChar_toZModPow_eq_iff ζ τ r (compatUniformizerRoot_pow k₀ ℓ r)] at hr0
  simp only [ZMod.val_zero, pow_zero, one_mul] at hr0
  exact (show τ u = y from hτ₀_u).symm.trans hr0

/-- On any finite intermediate field `L` of `Ω_loc / k̄₀⸨T⸩`, there exists `τ ∈ L.fixingSubgroup`
with `tameEllAdicChar k₀ ℓ ζ τ ≠ 0`. -/
theorem exists_mem_fixingSubgroup_tameEllAdicChar_ne_zero {k₀ : Type u} [Field k₀] {ℓ : ℕ}
    [Fact ℓ.Prime] (ζ : CompatEllRoots k₀ ℓ)
    (L : IntermediateField (localTraitField k₀) (localGeomGenericField k₀))
    [FiniteDimensional (localTraitField k₀) L] :
    ∃ τ : L.fixingSubgroup, tameEllAdicChar k₀ ℓ ζ τ.1 ≠ 0 :=
  exists_mem_fixingSubgroup_tame_ne_zero_step ζ L

end TameCharacter

/-! ### 2. Local Inertia Pullback, Specialization, and Uniqueness of Monodromy Logarithm -/

section LocalInertiaAndSpecialization

/-- An inertia automorphism fixes `k₀[X]` inside `Ω_loc`. -/
theorem inertia_comp_localGeomGenericBaseRingHom {k₀ : Type u} [Field k₀]
    (τ : localGeomGenericField k₀ ≃ₐ[localTraitField k₀] localGeomGenericField k₀) :
    τ.toRingHom.comp (localGeomGenericBaseRingHom k₀) = localGeomGenericBaseRingHom k₀ :=
  RingHom.ext fun p ↦ by
    rw [RingHom.comp_apply, localGeomGenericBaseRingHom_apply]
    exact τ.commutes _

/-- Induced `AlgebraicClosure ℚ_[ℓ]`-linear automorphism on
$H^n(X_{\bar{\eta}_{\mathrm{loc}}}, \overline{\mathbb{Q}}_\ell)$ for an inertia element
`τ : Ω_loc ≃ₐ[k̄₀⸨T⸩] Ω_loc`. -/
noncomputable def localInertiaPullback {k₀ : Type u} [Field k₀] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k₀[X])) (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ)
    (τ : localGeomGenericField k₀ ≃ₐ[localTraitField k₀] localGeomGenericField k₀) :
    (localGeomGenericFiber f).EllAdicCohomologyAlgClosed ℓ n ≃ₗ[AlgebraicClosure ℚ_[ℓ]]
      (localGeomGenericFiber f).EllAdicCohomologyAlgClosed ℓ n :=
  Scheme.ellAdicCohomologyAlgClosedIsoOfIso
    (localGeomGenericAutoIso f τ.toRingEquiv (inertia_comp_localGeomGenericBaseRingHom τ)) ℓ n

/-- Underlying linear map of `localInertiaPullback`. -/
theorem localInertiaPullback_toLinearMap {k₀ : Type u} [Field k₀] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k₀[X])) (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ)
    (τ : localGeomGenericField k₀ ≃ₐ[localTraitField k₀] localGeomGenericField k₀) :
    (localInertiaPullback f ℓ n τ).toLinearMap =
      Scheme.Hom.ellAdicCohomologyAlgClosedPullback
        (localGeomGenericAutoIso f τ.toRingEquiv (inertia_comp_localGeomGenericBaseRingHom τ)).hom
        ℓ n := by
  exact Scheme.ellAdicCohomologyAlgClosedIsoOfIso_toLinearMap _ ℓ n

/-- `localInertiaPullback` sends `1` to `LinearEquiv.refl`. -/
@[simp]
theorem localInertiaPullback_one {k₀ : Type u} [Field k₀] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k₀[X])) (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) :
    (localInertiaPullback f ℓ n 1).toLinearMap = LinearMap.id := by
  rw [localInertiaPullback_toLinearMap]
  have h1 : (localGeomGenericAutoIso f (1 : localGeomGenericField k₀ ≃ₐ[localTraitField k₀]
      localGeomGenericField k₀).toRingEquiv
      (inertia_comp_localGeomGenericBaseRingHom 1)).hom = 𝟙 (localGeomGenericFiber f) :=
    localGeomGenericAutoIso_one f
  rw [h1, Scheme.Hom.ellAdicCohomologyAlgClosedPullback_id]

/-- `localInertiaPullback` respects group multiplication in `Gal(Ω_loc / k̄₀⸨T⸩)`. -/
@[simp]
theorem localInertiaPullback_mul {k₀ : Type u} [Field k₀] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k₀[X])) (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ)
    (τ₁ τ₂ : localGeomGenericField k₀ ≃ₐ[localTraitField k₀] localGeomGenericField k₀) :
    (localInertiaPullback f ℓ n (τ₁ * τ₂)).toLinearMap =
      (localInertiaPullback f ℓ n τ₁).toLinearMap.comp
        (localInertiaPullback f ℓ n τ₂).toLinearMap := by
  simp only [localInertiaPullback_toLinearMap]
  rw [← Scheme.Hom.ellAdicCohomologyAlgClosedPullback_comp]
  congr 1
  exact localGeomGenericAutoIso_mul f _

/-- Every inertia automorphism fixes the pullback from the formal trait family $X_{\mathrm{loc}}$.
-/
theorem localInertiaPullback_comp_localGeomGenericToLocalTrait {k₀ : Type u} [Field k₀]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k₀[X])) (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ)
    (τ : localGeomGenericField k₀ ≃ₐ[localTraitField k₀] localGeomGenericField k₀) :
    (localInertiaPullback f ℓ n τ).toLinearMap.comp
        ((localGeomGenericToLocalTrait f).ellAdicCohomologyAlgClosedPullback ℓ n) =
      (localGeomGenericToLocalTrait f).ellAdicCohomologyAlgClosedPullback ℓ n := by
  have hgeom : (localGeomGenericAutoIso f τ.toRingEquiv
        (inertia_comp_localGeomGenericBaseRingHom τ)).hom ≫ localGeomGenericToLocalTrait f =
      localGeomGenericToLocalTrait f :=
    localGeomGenericAutoIso_comp_localGeomGenericToLocalTrait f τ.toRingEquiv
      (RingHom.ext fun x ↦ τ.commutes x) (inertia_comp_localGeomGenericBaseRingHom τ)
  rw [localInertiaPullback_toLinearMap, ← Scheme.Hom.ellAdicCohomologyAlgClosedPullback_comp,
    hgeom]

/-- Intertwining between geometric Frobenius pullback and conjugated inertia pullback:
$\Phi \circ \rho(\tau) = \rho(\sigma \tau \sigma^{-1}) \circ \Phi$. -/
theorem localInertiaPullback_conj_lift {k₀ : Type u} [Field k₀] [Finite k₀]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k₀[X]))
    (σ : localGeomGenericField k₀ ≃+* localGeomGenericField k₀)
    (hσ : IsLocalGeomFrobeniusLift k₀ σ) (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ)
    (τ : localGeomGenericField k₀ ≃ₐ[localTraitField k₀] localGeomGenericField k₀) :
    (localGeomGenericFrobeniusPullback f σ hσ ℓ n).toLinearMap.comp
        (localInertiaPullback f ℓ n τ).toLinearMap =
      (localInertiaPullback f ℓ n (conjByLocalGeomLift σ hσ τ)).toLinearMap.comp
        (localGeomGenericFrobeniusPullback f σ hσ ℓ n).toLinearMap := by
  have hring : σ * τ.toRingEquiv = (conjByLocalGeomLift σ hσ τ).toRingEquiv * σ := by
    ext x; simp [conjByLocalGeomLift_apply]
  have hcongr : ∀ {γ₁ γ₂ : localGeomGenericField k₀ ≃+* localGeomGenericField k₀}
      {h₁ : γ₁.toRingHom.comp (localGeomGenericBaseRingHom k₀) = localGeomGenericBaseRingHom k₀}
      {h₂ : γ₂.toRingHom.comp (localGeomGenericBaseRingHom k₀) = localGeomGenericBaseRingHom k₀},
      γ₁ = γ₂ → (localGeomGenericAutoIso f γ₁ h₁).hom = (localGeomGenericAutoIso f γ₂ h₂).hom := by
    rintro γ₁ _ h₁ h₂ rfl; rfl
  have hmul : (localGeomGenericAutoIso f σ (isLocalGeomFrobeniusLift_comp_base hσ)).hom ≫
        (localGeomGenericAutoIso f τ.toRingEquiv
          (inertia_comp_localGeomGenericBaseRingHom τ)).hom =
      (localGeomGenericAutoIso f (conjByLocalGeomLift σ hσ τ).toRingEquiv
          (inertia_comp_localGeomGenericBaseRingHom _)).hom ≫
        (localGeomGenericAutoIso f σ (isLocalGeomFrobeniusLift_comp_base hσ)).hom := by
    have h₁₂ : (σ * τ.toRingEquiv).toRingHom.comp (localGeomGenericBaseRingHom k₀) =
        localGeomGenericBaseRingHom k₀ := RingHom.ext fun p ↦ by
      change σ (τ (localGeomGenericBaseRingHom k₀ p)) = localGeomGenericBaseRingHom k₀ p
      have hτp := RingHom.congr_fun (inertia_comp_localGeomGenericBaseRingHom τ) p
      have hσp := RingHom.congr_fun (isLocalGeomFrobeniusLift_comp_base hσ) p
      change τ (localGeomGenericBaseRingHom k₀ p) = localGeomGenericBaseRingHom k₀ p at hτp
      change σ (localGeomGenericBaseRingHom k₀ p) = localGeomGenericBaseRingHom k₀ p at hσp
      rw [hτp, hσp]
    rw [← localGeomGenericAutoIso_mul f h₁₂, ← localGeomGenericAutoIso_mul f (hring ▸ h₁₂)]
    exact hcongr hring
  simp only [localGeomGenericFrobeniusPullback_toLinearMap, localInertiaPullback_toLinearMap]
  rw [← Scheme.Hom.ellAdicCohomologyAlgClosedPullback_comp,
    ← Scheme.Hom.ellAdicCohomologyAlgClosedPullback_comp, hmul]

/-- Canonical specialization linear map
$\mathrm{sp} = (j^h)^* \circ ((i^h)^*)^{-1} : H^n(X_{0, \bar{k}_0}, \overline{\mathbb{Q}}_\ell)
\to H^n(X_{\bar{\eta}_{\mathrm{loc}}}, \overline{\mathbb{Q}}_\ell)$ when $(i^h)^*$ is
bijective (by proper base change). -/
noncomputable def specializationMapOfBijective {k₀ : Type u} [Field k₀] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k₀[X])) (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ)
    (hbi : Function.Bijective
      ((localSpecialToLocalTraitMap f).ellAdicCohomologyAlgClosedPullback ℓ n)) :
    (geometricBaseChange (Limits.pullback.snd f (Spec.map (CommRingCat.ofHom
        (Polynomial.evalRingHom 0))))).EllAdicCohomologyAlgClosed ℓ n →ₗ[AlgebraicClosure ℚ_[ℓ]]
      (localGeomGenericFiber f).EllAdicCohomologyAlgClosed ℓ n :=
  ((localGeomGenericToLocalTrait f).ellAdicCohomologyAlgClosedPullback ℓ n).comp
    (LinearEquiv.ofBijective _ hbi).symm.toLinearMap

/-- Compatibility $\mathrm{sp} \circ (i^h)^* = (j^h)^*$ characterizing
`specializationMapOfBijective`. -/
theorem specializationMap_comp_localSpecialToLocalTraitMap {k₀ : Type u} [Field k₀]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k₀[X])) (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ)
    (hbi : Function.Bijective
      ((localSpecialToLocalTraitMap f).ellAdicCohomologyAlgClosedPullback ℓ n)) :
    (specializationMapOfBijective f ℓ n hbi).comp
        ((localSpecialToLocalTraitMap f).ellAdicCohomologyAlgClosedPullback ℓ n) =
      (localGeomGenericToLocalTrait f).ellAdicCohomologyAlgClosedPullback ℓ n := by
  rw [specializationMapOfBijective, LinearMap.comp_assoc]
  ext x; simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [LinearEquiv.ofBijective_symm_apply_apply]

/-- Bijectivity of `specializationMapOfBijective` when pullback along $j^h$ is bijective. -/
theorem bijective_specializationMapOfBijective {k₀ : Type u} [Field k₀] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k₀[X])) (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ)
    (hbi : Function.Bijective
      ((localSpecialToLocalTraitMap f).ellAdicCohomologyAlgClosedPullback ℓ n))
    (hjh : Function.Bijective
      ((localGeomGenericToLocalTrait f).ellAdicCohomologyAlgClosedPullback ℓ n)) :
    Function.Bijective (specializationMapOfBijective f ℓ n hbi) :=
  hjh.comp (LinearEquiv.ofBijective _ hbi).symm.bijective

/-- Total-space compatibility $\mathrm{sp} \circ i_{0,\bar{k}_0}^* =
p_{\bar{\eta}_{\mathrm{loc}}}^*$ proved under standard Lean axioms. -/
theorem specializationMap_comp_pull_spec {k₀ : Type u} [Field k₀] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k₀[X])) (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ)
    (hbi : Function.Bijective
      ((localSpecialToLocalTraitMap f).ellAdicCohomologyAlgClosedPullback ℓ n)) :
    (specializationMapOfBijective f ℓ n hbi).comp
        ((geometricBaseChangeMap (Limits.pullback.fst f
          (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom 0)))) (by
            have h0 : Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom 0)) ≫
                Spec.map (CommRingCat.ofHom Polynomial.C) = 𝟙 (Spec (.of k₀)) := by
              rw [← Spec.map_comp, ← Spec.map_id]
              congr 1; apply CommRingCat.hom_ext; ext x; simp
            rw [← Category.assoc, Limits.pullback.condition, Category.assoc, h0, Category.comp_id])
          ).ellAdicCohomologyAlgClosedPullback ℓ n) =
      (localGeomGenericToGeomTotal f).ellAdicCohomologyAlgClosedPullback ℓ n := by
  rw [← localSpecialToLocalTraitMap_comp_localTraitToGeomTotal f,
    ← localGeomGenericToLocalTrait_comp_localTraitToGeomTotal f,
    Scheme.Hom.ellAdicCohomologyAlgClosedPullback_comp,
    Scheme.Hom.ellAdicCohomologyAlgClosedPullback_comp, specializationMapOfBijective,
    LinearMap.comp_assoc]
  ext x; simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [LinearEquiv.ofBijective_symm_apply_apply]

/-- Specialization lands in inertia invariants: $\rho(\tau) \circ \mathrm{sp} = \mathrm{sp}$. -/
theorem localInertiaPullback_comp_specializationMap {k₀ : Type u} [Field k₀] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k₀[X])) (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ)
    (hbi : Function.Bijective
      ((localSpecialToLocalTraitMap f).ellAdicCohomologyAlgClosedPullback ℓ n))
    (τ : localGeomGenericField k₀ ≃ₐ[localTraitField k₀] localGeomGenericField k₀) :
    (localInertiaPullback f ℓ n τ).toLinearMap.comp
        (specializationMapOfBijective f ℓ n hbi) =
      specializationMapOfBijective f ℓ n hbi := by
  rw [specializationMapOfBijective, ← LinearMap.comp_assoc,
    localInertiaPullback_comp_localGeomGenericToLocalTrait]

/-- Finite exponential $\exp(A)$ on `Module.End E V` for a characteristic-$0$ field `E`. -/
noncomputable def localEndExp {E V : Type*} [Field E] [CharZero E]
    [AddCommGroup V] [Module E V] (A : Module.End E V) : Module.End E V :=
  let _ : Algebra ℚ (Module.End E V) := Algebra.compHom (Module.End E V) (algebraMap ℚ E)
  IsNilpotent.exp A

/-- Exponential of the zero endomorphism is the identity. -/
@[simp]
theorem localEndExp_zero {E V : Type*} [Field E] [CharZero E]
    [AddCommGroup V] [Module E V] :
    localEndExp (0 : Module.End E V) = LinearMap.id := by
  let _ : Algebra ℚ (Module.End E V) := Algebra.compHom (Module.End E V) (algebraMap ℚ E)
  exact IsNilpotent.exp_zero

/-- Truncated polynomial expansion of `localEndExp A` when `A ^ m = 0`. -/
theorem localEndExp_of_pow_eq_zero {E V : Type*} [Field E] [CharZero E]
    [AddCommGroup V] [Module E V] {A : Module.End E V} {m : ℕ} (hA : A ^ m = 0) :
    localEndExp A = ∑ j ∈ Finset.range m, ((Nat.factorial j : ℚ)⁻¹ : E) • A ^ j := by
  let _ : Algebra ℚ (Module.End E V) := Algebra.compHom (Module.End E V) (algebraMap ℚ E)
  change IsNilpotent.exp A = _
  rw [IsNilpotent.exp_eq_sum hA]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change (algebraMap ℚ E (Nat.factorial j : ℚ)⁻¹) • A ^ j =
    ((Nat.factorial j : ℚ)⁻¹ : E) • A ^ j
  simp [Rat.cast_natCast]

/-- For square-zero endomorphisms `A ^ 2 = 0`, `localEndExp A = LinearMap.id + A`. -/
theorem localEndExp_of_sq_eq_zero {E V : Type*} [Field E] [CharZero E]
    [AddCommGroup V] [Module E V] {A : Module.End E V} (hA : A ^ 2 = 0) :
    localEndExp A = LinearMap.id + A := by
  rw [localEndExp_of_pow_eq_zero hA, Finset.sum_range_succ, Finset.sum_range_one]
  simp [Module.End.one_eq_id]

/-- Exponential law `localEndExp (A + B) = (localEndExp A).comp (localEndExp B)` for commuting
nilpotent endomorphisms. -/
theorem localEndExp_add_of_commute {E V : Type*} [Field E] [CharZero E]
    [AddCommGroup V] [Module E V] {A B : Module.End E V}
    (hAB : Commute A B) (hA : IsNilpotent A) (hB : IsNilpotent B) :
    localEndExp (A + B) = (localEndExp A).comp (localEndExp B) := by
  let _ : Algebra ℚ (Module.End E V) := Algebra.compHom (Module.End E V) (algebraMap ℚ E)
  exact IsNilpotent.exp_add_of_commute hAB hA hB

private noncomputable def localEndLog {E V : Type*} [Field E] [CharZero E]
    [AddCommGroup V] [Module E V] (U : Module.End E V) : Module.End E V :=
  let _ : Algebra ℚ (Module.End E V) := Algebra.compHom (Module.End E V) (algebraMap ℚ E)
  IsNilpotent.log U

private lemma localEndLog_exp {E V : Type*} [Field E] [CharZero E]
    [AddCommGroup V] [Module E V] {A : Module.End E V} (hA : IsNilpotent A) :
    localEndLog (localEndExp A) = A := by
  let _ : Algebra ℚ (Module.End E V) := Algebra.compHom (Module.End E V) (algebraMap ℚ E)
  exact IsNilpotent.log_exp hA

private lemma algebraMap_padicInt_algClosed_injective (ℓ : ℕ) [Fact ℓ.Prime] :
    Function.Injective (algebraMap ℤ_[ℓ] (AlgebraicClosure ℚ_[ℓ])) := by
  rw [IsScalarTower.algebraMap_eq ℤ_[ℓ] ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ]), RingHom.coe_comp]
  exact (RingHom.injective (algebraMap ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ]))).comp
    (IsFractionRing.injective ℤ_[ℓ] ℚ_[ℓ])

/-- **Uniqueness of the Monodromy Logarithm** (under standard Lean axioms): any two nilpotent
operators $N_1, N_2$ satisfying $\rho(\tau) = \exp(t_\ell(\tau) N_i)$ on open subgroups
`L₁.fixingSubgroup` and `L₂.fixingSubgroup` must be equal. -/
theorem monodromyLog_unique {k₀ : Type u} [Field k₀] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k₀[X])) (ℓ : ℕ) [Fact ℓ.Prime]
    (ζ : CompatEllRoots k₀ ℓ) (n : ℕ)
    {N₁ N₂ : Module.End (AlgebraicClosure ℚ_[ℓ])
      ((localGeomGenericFiber f).EllAdicCohomologyAlgClosed ℓ n)}
    (hN₁ : IsNilpotent N₁) (hN₂ : IsNilpotent N₂)
    (h₁ : ∃ L₁ : IntermediateField (localTraitField k₀) (localGeomGenericField k₀),
      FiniteDimensional (localTraitField k₀) L₁ ∧
      ∀ τ : L₁.fixingSubgroup,
        (localInertiaPullback f ℓ n τ.1).toLinearMap =
          localEndExp (algebraMap ℤ_[ℓ] (AlgebraicClosure ℚ_[ℓ])
            (tameEllAdicChar k₀ ℓ ζ τ.1) • N₁))
    (h₂ : ∃ L₂ : IntermediateField (localTraitField k₀) (localGeomGenericField k₀),
      FiniteDimensional (localTraitField k₀) L₂ ∧
      ∀ τ : L₂.fixingSubgroup,
        (localInertiaPullback f ℓ n τ.1).toLinearMap =
          localEndExp (algebraMap ℤ_[ℓ] (AlgebraicClosure ℚ_[ℓ])
            (tameEllAdicChar k₀ ℓ ζ τ.1) • N₂)) :
    N₁ = N₂ := by
  obtain ⟨L₁, hfin₁, hρ₁⟩ := h₁; obtain ⟨L₂, hfin₂, hρ₂⟩ := h₂
  let L := L₁ ⊔ L₂
  have : FiniteDimensional (localTraitField k₀) L := IntermediateField.finiteDimensional_sup L₁ L₂
  obtain ⟨τ, hτ_ne⟩ := exists_mem_fixingSubgroup_tameEllAdicChar_ne_zero ζ L
  have hτ₁ : τ.1 ∈ L₁.fixingSubgroup := (IntermediateField.fixingSubgroup_le le_sup_left) τ.2
  have hτ₂ : τ.1 ∈ L₂.fixingSubgroup := (IntermediateField.fixingSubgroup_le le_sup_right) τ.2
  let t := algebraMap ℤ_[ℓ] (AlgebraicClosure ℚ_[ℓ]) (tameEllAdicChar k₀ ℓ ζ τ.1)
  have ht_ne : t ≠ 0 := fun h0 ↦ hτ_ne <|
    algebraMap_padicInt_algClosed_injective ℓ (by simpa [t] using h0)
  have heq : localEndExp (t • N₁) = localEndExp (t • N₂) :=
    (hρ₁ ⟨τ.1, hτ₁⟩).symm.trans (hρ₂ ⟨τ.1, hτ₂⟩)
  have hlog := congrArg localEndLog heq
  rw [localEndLog_exp (hN₁.smul t), localEndLog_exp (hN₂.smul t)] at hlog
  simpa [smul_smul, inv_mul_cancel₀ ht_ne] using congrArg (t⁻¹ • ·) hlog

/-- Vanishing $N \circ \mathrm{sp} = 0$ proved under standard Lean axioms from
$\rho(\tau) = \exp(t_\ell(\tau) N)$ and $\rho(\tau) \circ \mathrm{sp} = \mathrm{sp}$. -/
theorem monodromyLog_comp_specializationMap_eq_zero {k₀ : Type u} [Field k₀] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k₀[X])) (ℓ : ℕ) [Fact ℓ.Prime]
    (ζ : CompatEllRoots k₀ ℓ) (n : ℕ)
    (hbi : Function.Bijective
      ((localSpecialToLocalTraitMap f).ellAdicCohomologyAlgClosedPullback ℓ n))
    {N : Module.End (AlgebraicClosure ℚ_[ℓ])
      ((localGeomGenericFiber f).EllAdicCohomologyAlgClosed ℓ n)}
    (hN : IsNilpotent N)
    (hρ : ∃ L : IntermediateField (localTraitField k₀) (localGeomGenericField k₀),
      FiniteDimensional (localTraitField k₀) L ∧
      ∀ τ : L.fixingSubgroup,
        (localInertiaPullback f ℓ n τ.1).toLinearMap =
          localEndExp (algebraMap ℤ_[ℓ] (AlgebraicClosure ℚ_[ℓ])
            (tameEllAdicChar k₀ ℓ ζ τ.1) • N)) :
    N.comp (specializationMapOfBijective f ℓ n hbi) = 0 := by
  obtain ⟨L, hfin, hL⟩ := hρ
  obtain ⟨τ, hτ_ne⟩ := exists_mem_fixingSubgroup_tameEllAdicChar_ne_zero ζ L
  let t := algebraMap ℤ_[ℓ] (AlgebraicClosure ℚ_[ℓ]) (tameEllAdicChar k₀ ℓ ζ τ.1)
  have ht_ne : t ≠ 0 := fun h0 ↦ hτ_ne <|
    algebraMap_padicInt_algClosed_injective ℓ (by simpa [t] using h0)
  let sp := specializationMapOfBijective f ℓ n hbi
  have hsp_fix : localEndExp (t • N) ∘ₗ sp = sp := by
    rw [← hL τ]; exact localInertiaPullback_comp_specializationMap f ℓ n hbi τ.1
  let E := AlgebraicClosure ℚ_[ℓ]
  let _ : Algebra ℚ (Module.End E ((localGeomGenericFiber f).EllAdicCohomologyAlgClosed ℓ n)) :=
    Algebra.compHom _ (algebraMap ℚ E)
  let A := localEndExp (t • N)
  have hA_fix : (A - 1) ∘ₗ sp = 0 := by
    change A ∘ₗ sp - LinearMap.id ∘ₗ sp = 0; rw [LinearMap.id_comp, hsp_fix, sub_self]
  have hpow_fix : ∀ j : ℕ, 1 ≤ j → ((A - 1) ^ j) ∘ₗ sp = 0 := fun j hj ↦ by
    cases j with | zero => omega | succ j =>
      rw [pow_succ, Module.End.mul_eq_comp, LinearMap.comp_assoc, hA_fix, LinearMap.comp_zero]
  have hlogA : localEndLog (localEndExp (t • N)) ∘ₗ sp = 0 := by
    change IsNilpotent.log A ∘ₗ sp = 0; rw [IsNilpotent.log_def]; ext x
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    cases j with
    | zero => simp
    | succ j =>
      have hj := LinearMap.congr_fun (hpow_fix (j + 1) (Nat.succ_pos j)) x
      simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hj
      rw [Algebra.smul_def, mul_apply_eq_comp, hj, map_zero]
  rw [localEndLog_exp (hN.smul t)] at hlogA
  simpa [LinearMap.smul_comp, smul_smul, inv_mul_cancel₀ ht_ne] using congrArg (t⁻¹ • ·) hlogA

/-- Predicate characterizing the unique nilpotent tame monodromy logarithm `N` on
$H^n(X_{\bar{\eta}_{\mathrm{loc}}}, \overline{\mathbb{Q}}_\ell)$ via
$\rho(\tau) = \exp(t_\ell(\tau) N)$ on an open subgroup `L.fixingSubgroup`. -/
structure IsMonodromyLogarithm {k₀ : Type u} [Field k₀] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k₀[X])) (ℓ : ℕ) [Fact ℓ.Prime]
    (ζ : CompatEllRoots k₀ ℓ) (n : ℕ)
    (N : Module.End (AlgebraicClosure ℚ_[ℓ])
      ((localGeomGenericFiber f).EllAdicCohomologyAlgClosed ℓ n)) : Prop where
  /-- `N` is nilpotent. -/
  isNilpotent : IsNilpotent N
  /-- There exists a finite extension `L / k̄₀⸨T⸩` such that
  `localInertiaPullback f ℓ n τ = localEndExp (t_ℓ(τ) • N)` for all `τ ∈ L.fixingSubgroup`. -/
  exists_open_exp :
    ∃ L : IntermediateField (localTraitField k₀) (localGeomGenericField k₀),
      FiniteDimensional (localTraitField k₀) L ∧
      ∀ τ : L.fixingSubgroup,
        (localInertiaPullback f ℓ n τ.1).toLinearMap =
          localEndExp (algebraMap ℤ_[ℓ] (AlgebraicClosure ℚ_[ℓ])
            (tameEllAdicChar k₀ ℓ ζ τ.1) • N)

/-- Equivalence characterization of `IsMonodromyLogarithm`. -/
theorem isMonodromyLogarithm_iff {k₀ : Type u} [Field k₀] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k₀[X])) (ℓ : ℕ) [Fact ℓ.Prime]
    (ζ : CompatEllRoots k₀ ℓ) (n : ℕ)
    (N : Module.End (AlgebraicClosure ℚ_[ℓ])
      ((localGeomGenericFiber f).EllAdicCohomologyAlgClosed ℓ n)) :
    IsMonodromyLogarithm f ℓ ζ n N ↔
      IsNilpotent N ∧
      ∃ L : IntermediateField (localTraitField k₀) (localGeomGenericField k₀),
        FiniteDimensional (localTraitField k₀) L ∧
        ∀ τ : L.fixingSubgroup, (localInertiaPullback f ℓ n τ.1).toLinearMap =
          localEndExp (algebraMap ℤ_[ℓ] (AlgebraicClosure ℚ_[ℓ])
            (tameEllAdicChar k₀ ℓ ζ τ.1) • N) :=
  ⟨fun h ↦ ⟨h.isNilpotent, h.exists_open_exp⟩, fun ⟨hn, he⟩ ↦ ⟨hn, he⟩⟩

/-- **Uniqueness of `IsMonodromyLogarithm`**: at most one nilpotent endomorphism satisfies
`IsMonodromyLogarithm f ℓ ζ n`. -/
theorem IsMonodromyLogarithm.unique {k₀ : Type u} [Field k₀] {X : Scheme.{u}}
    {f : X ⟶ Spec (.of k₀[X])} {ℓ : ℕ} [Fact ℓ.Prime]
    {ζ : CompatEllRoots k₀ ℓ} {n : ℕ}
    {N₁ N₂ : Module.End (AlgebraicClosure ℚ_[ℓ])
      ((localGeomGenericFiber f).EllAdicCohomologyAlgClosed ℓ n)}
    (h₁ : IsMonodromyLogarithm f ℓ ζ n N₁)
    (h₂ : IsMonodromyLogarithm f ℓ ζ n N₂) : N₁ = N₂ :=
  monodromyLog_unique f ℓ ζ n h₁.isNilpotent h₂.isNilpotent
    h₁.exists_open_exp h₂.exists_open_exp

/-- Any `N` satisfying `IsMonodromyLogarithm` annihilates the image of
`specializationMapOfBijective`. -/
theorem IsMonodromyLogarithm.comp_specializationMap_eq_zero {k₀ : Type u} [Field k₀]
    {X : Scheme.{u}} {f : X ⟶ Spec (.of k₀[X])} {ℓ : ℕ} [Fact ℓ.Prime]
    {ζ : CompatEllRoots k₀ ℓ} {n : ℕ}
    (hbi : Function.Bijective
      ((localSpecialToLocalTraitMap f).ellAdicCohomologyAlgClosedPullback ℓ n))
    {N : Module.End (AlgebraicClosure ℚ_[ℓ])
      ((localGeomGenericFiber f).EllAdicCohomologyAlgClosed ℓ n)}
    (hN : IsMonodromyLogarithm f ℓ ζ n N) :
    N.comp (specializationMapOfBijective f ℓ n hbi) = 0 :=
  monodromyLog_comp_specializationMap_eq_zero f ℓ ζ n hbi hN.isNilpotent hN.exists_open_exp

/-- `0` satisfies `IsMonodromyLogarithm` if and only if local inertia acts trivially on an open
subgroup `L.fixingSubgroup`. -/
theorem isMonodromyLogarithm_zero_iff {k₀ : Type u} [Field k₀] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k₀[X])) (ℓ : ℕ) [Fact ℓ.Prime]
    (ζ : CompatEllRoots k₀ ℓ) (n : ℕ) :
    IsMonodromyLogarithm f ℓ ζ n 0 ↔
      ∃ L : IntermediateField (localTraitField k₀) (localGeomGenericField k₀),
        FiniteDimensional (localTraitField k₀) L ∧
        ∀ τ : L.fixingSubgroup, (localInertiaPullback f ℓ n τ.1).toLinearMap = LinearMap.id := by
  simp only [isMonodromyLogarithm_iff, IsNilpotent.zero, true_and, smul_zero, localEndExp_zero]

private noncomputable def twistedIntermediateField {k₀ : Type u} [Field k₀] [Finite k₀]
    (σ : localGeomGenericField k₀ ≃+* localGeomGenericField k₀)
    (hσ : IsLocalGeomFrobeniusLift k₀ σ)
    (L : IntermediateField (localTraitField k₀) (localGeomGenericField k₀)) :
    IntermediateField (localTraitField k₀) (localGeomGenericField k₀) where
  carrier := {x | σ x ∈ (L : Set (localGeomGenericField k₀))}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' hx hy := by change σ (_ + _) ∈ L; rw [map_add]; exact L.add_mem hx hy
  mul_mem' hx hy := by change σ (_ * _) ∈ L; rw [map_mul]; exact L.mul_mem hx hy
  inv_mem' _ hx := by change σ _⁻¹ ∈ L; rw [map_inv₀]; exact L.inv_mem hx
  algebraMap_mem' a := by
    change σ (algebraMap (localTraitField k₀) (localGeomGenericField k₀) a) ∈ L
    rw [show σ (algebraMap (localTraitField k₀) (localGeomGenericField k₀) a) =
      algebraMap (localTraitField k₀) (localGeomGenericField k₀)
        (localTraitFieldFrobeniusInv k₀ a) from RingHom.congr_fun hσ a]
    exact L.algebraMap_mem _

private lemma finiteDimensional_twistedIntermediateField {k₀ : Type u} [Field k₀] [Finite k₀]
    (σ : localGeomGenericField k₀ ≃+* localGeomGenericField k₀)
    (hσ : IsLocalGeomFrobeniusLift k₀ σ)
    (L : IntermediateField (localTraitField k₀) (localGeomGenericField k₀))
    [FiniteDimensional (localTraitField k₀) L] :
    FiniteDimensional (localTraitField k₀) (twistedIntermediateField σ hσ L) := by
  let F := localTraitField k₀; let Ω := localGeomGenericField k₀
  have hσ_symm : ∀ a : F, σ.symm (algebraMap F Ω a) =
      algebraMap F Ω ((localTraitFieldFrobeniusInv k₀).symm a) := fun a ↦ by
    apply σ.injective; rw [RingEquiv.apply_symm_apply]
    have ha := RingHom.congr_fun hσ ((localTraitFieldFrobeniusInv k₀).symm a)
    change σ (algebraMap F Ω ((localTraitFieldFrobeniusInv k₀).symm a)) =
      algebraMap F Ω ((localTraitFieldFrobeniusInv k₀) ((localTraitFieldFrobeniusInv k₀).symm a))
      at ha
    rw [RingEquiv.apply_symm_apply] at ha; exact ha.symm
  let b := Module.finBasis F L
  let gens : Fin (Module.finrank F L) → twistedIntermediateField σ hσ L := fun i ↦
    ⟨σ.symm (b i).1,
      by change σ (σ.symm (b i).1) ∈ L; rw [RingEquiv.apply_symm_apply]; exact (b i).2⟩
  refine Module.Finite.of_surjective (Fintype.linearCombination F gens) fun y ↦ ?_
  have hy_val : σ y.1 = ∑ i, algebraMap F Ω (b.repr ⟨σ y.1, y.2⟩ i) * (b i).1 := by
    simpa [Algebra.smul_def] using congrArg Subtype.val (b.sum_repr ⟨σ y.1, y.2⟩).symm
  have hy_symm := congrArg σ.symm hy_val
  rw [RingEquiv.symm_apply_apply, map_sum] at hy_symm
  refine ⟨fun i ↦ (localTraitFieldFrobeniusInv k₀).symm (b.repr ⟨σ y.1, y.2⟩ i), ?_⟩
  ext; rw [Fintype.linearCombination_apply]; dsimp only [Ω] at hy_symm hσ_symm
  refine Eq.trans ?_ hy_symm.symm; simp [gens, Algebra.smul_def, map_mul, hσ_symm]

private noncomputable def conjEndAlgHom {E V : Type*} [Field E] [AddCommGroup V] [Module E V]
    (e : V ≃ₗ[E] V) : Module.End E V →ₐ[E] Module.End E V where
  toFun f := e.toLinearMap.comp (f.comp e.symm.toLinearMap)
  map_one' := by ext x; simp
  map_mul' _ _ := by ext x; simp
  map_zero' := by ext x; simp
  map_add' _ _ := by ext x; simp
  commutes' c := by ext x; simp [Algebra.algebraMap_eq_smul_one]

private lemma conj_localEndExp {E V : Type*} [Field E] [CharZero E] [AddCommGroup V]
    [Module E V] (e : V ≃ₗ[E] V) {A : Module.End E V} (hA : IsNilpotent A) :
    conjEndAlgHom e (localEndExp A) = localEndExp (conjEndAlgHom e A) := by
  let _ : Algebra ℚ (Module.End E V) := Algebra.compHom (Module.End E V) (algebraMap ℚ E)
  let ψ : Module.End E V →ₐ[ℚ] Module.End E V :=
    { toRingHom := (conjEndAlgHom e).toRingHom
      commutes' q := (conjEndAlgHom e).commutes (algebraMap ℚ E q) }
  obtain ⟨m, hm⟩ := hA; change ψ (IsNilpotent.exp A) = IsNilpotent.exp (ψ A)
  have hpow_m : ψ A ^ m = 0 := by rw [← map_pow, hm, map_zero]
  rw [IsNilpotent.exp_eq_sum hm, IsNilpotent.exp_eq_sum hpow_m, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, map_pow]

/-- **Tame Frobenius Conjugation Law for the Unique Monodromy Logarithm** (proved under standard
Lean axioms): `N ∘ Φ_σ = |k₀| • (Φ_σ ∘ N)`. -/
theorem IsMonodromyLogarithm.comm_frobenius {k₀ : Type u} [Field k₀] [Finite k₀] {X : Scheme.{u}}
    {f : X ⟶ Spec (.of k₀[X])} {ℓ : ℕ} [Fact ℓ.Prime]
    {ζ : CompatEllRoots k₀ ℓ} {n : ℕ}
    {N : Module.End (AlgebraicClosure ℚ_[ℓ])
      ((localGeomGenericFiber f).EllAdicCohomologyAlgClosed ℓ n)}
    (hN : IsMonodromyLogarithm f ℓ ζ n N)
    (σ : localGeomGenericField k₀ ≃+* localGeomGenericField k₀)
    (hσ : IsLocalGeomFrobeniusLift k₀ σ) :
    N.comp (localGeomGenericFrobeniusPullback f σ hσ ℓ n).toLinearMap =
      (Nat.card k₀ : AlgebraicClosure ℚ_[ℓ]) •
        ((localGeomGenericFrobeniusPullback f σ hσ ℓ n).toLinearMap.comp N) := by
  obtain ⟨L, hfin, hL⟩ := hN.exists_open_exp
  have : FiniteDimensional (localTraitField k₀) L := hfin
  let Lσ := twistedIntermediateField σ hσ L
  have : FiniteDimensional (localTraitField k₀) Lσ :=
    finiteDimensional_twistedIntermediateField σ hσ L
  let Lsup := L ⊔ Lσ
  have : FiniteDimensional (localTraitField k₀) Lsup := IntermediateField.finiteDimensional_sup L Lσ
  obtain ⟨τ, hτ_ne⟩ := exists_mem_fixingSubgroup_tameEllAdicChar_ne_zero ζ Lsup
  have hτL : τ.1 ∈ L.fixingSubgroup := (IntermediateField.fixingSubgroup_le le_sup_left) τ.2
  have hτLσ : τ.1 ∈ Lσ.fixingSubgroup := (IntermediateField.fixingSubgroup_le le_sup_right) τ.2
  have hconjL : conjByLocalGeomLift σ hσ τ.1 ∈ L.fixingSubgroup := fun ⟨y, hy⟩ ↦ by
    have hfix := (IntermediateField.mem_fixingSubgroup_iff Lσ τ.1).mp hτLσ (σ.symm y)
      (by change σ (σ.symm y) ∈ L; rw [RingEquiv.apply_symm_apply]; exact hy)
    change σ (τ.1 (σ.symm y)) = y; rw [hfix, RingEquiv.apply_symm_apply]
  let Φ := localGeomGenericFrobeniusPullback f σ hσ ℓ n
  let t₁ := algebraMap ℤ_[ℓ] (AlgebraicClosure ℚ_[ℓ]) (tameEllAdicChar k₀ ℓ ζ τ.1)
  let t₂ := algebraMap ℤ_[ℓ] (AlgebraicClosure ℚ_[ℓ])
    (tameEllAdicChar k₀ ℓ ζ (conjByLocalGeomLift σ hσ τ.1))
  have ht₁_ne : t₁ ≠ 0 :=
    fun h0 ↦ hτ_ne <| algebraMap_padicInt_algClosed_injective ℓ (by simpa [t₁] using h0)
  have hqt : t₁ = (Nat.card k₀ : AlgebraicClosure ℚ_[ℓ]) * t₂ := by
    have hqm := congrArg (algebraMap ℤ_[ℓ] (AlgebraicClosure ℚ_[ℓ]))
      (tameEllAdicChar_conj_lift ζ σ hσ τ.1)
    simpa [t₁, t₂, map_mul, map_natCast] using hqm.symm
  have ht₂_ne : t₂ ≠ 0 := fun h0 ↦ ht₁_ne (by rw [h0, mul_zero] at hqt; exact hqt)
  let N' := conjEndAlgHom Φ N
  have hN'_nil : IsNilpotent N' := hN.isNilpotent.map (conjEndAlgHom Φ)
  have hconj_eq : conjEndAlgHom Φ (localInertiaPullback f ℓ n τ.1).toLinearMap =
      (localInertiaPullback f ℓ n (conjByLocalGeomLift σ hσ τ.1)).toLinearMap := by
    change Φ.toLinearMap.comp ((localInertiaPullback f ℓ n τ.1).toLinearMap.comp
      Φ.symm.toLinearMap) = _
    rw [← LinearMap.comp_assoc, localInertiaPullback_conj_lift f σ hσ ℓ n τ.1,
      LinearMap.comp_assoc]
    ext x
    change (localInertiaPullback f ℓ n (conjByLocalGeomLift σ hσ τ.1)) (Φ (Φ.symm x)) = _
    rw [Φ.apply_symm_apply]; rfl
  have hexp_eq : localEndExp (t₁ • N') = localEndExp (t₂ • N) := by
    rw [← map_smul (conjEndAlgHom Φ) t₁ N, ← conj_localEndExp Φ (hN.isNilpotent.smul t₁),
      ← hL ⟨τ.1, hτL⟩, hconj_eq, hL ⟨conjByLocalGeomLift σ hσ τ.1, hconjL⟩]
  have hlog := congrArg localEndLog hexp_eq
  rw [localEndLog_exp (hN'_nil.smul t₁), localEndLog_exp (hN.isNilpotent.smul t₂), hqt, mul_smul]
    at hlog
  have hqN' : (Nat.card k₀ : AlgebraicClosure ℚ_[ℓ]) • N' = N := by
    have hs := congrArg (t₂⁻¹ • ·) hlog
    rw [smul_smul, smul_smul, mul_right_comm t₂⁻¹ (Nat.card k₀ : AlgebraicClosure ℚ_[ℓ]) t₂,
      inv_mul_cancel₀ ht₂_ne, one_mul, inv_smul_smul₀ ht₂_ne] at hs; exact hs
  have hcomp := congrArg (·.comp Φ.toLinearMap) hqN'
  have hN'Φ : N'.comp Φ.toLinearMap = Φ.toLinearMap.comp N := by ext x; simp [N', conjEndAlgHom]
  rw [LinearMap.smul_comp, hN'Φ] at hcomp; exact hcomp.symm

end LocalInertiaAndSpecialization

end PaperLib.AlgebraicGeometry.PerverseSheaves
