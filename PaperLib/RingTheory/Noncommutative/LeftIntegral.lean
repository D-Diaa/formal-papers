/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.RingTheory.Noetherian.Defs

import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Left Integrality over Noncommutative Rings

This module develops left integrality over possibly noncommutative rings and subrings
(following Goodearl–Warfield 2004, McConnell–Robson 2001, Lam 2001, and Paran–Vo,
*J. Algebra* 641 (2024), Lemmas 2.2–2.3):

1. **Definition and transport**: `Ring.IsLeftIntegral` defines left integrality of `x : S` over
   a ring homomorphism `f : R →+* S` via a monic left-coefficient polynomial relation
   `x ^ m + ∑ i : Fin m, f (c i) * x ^ (i : ℕ) = 0` (`0 < m`), accompanied by characterization
   lemmas and functoriality under precomposition, ring homomorphisms, and ring equivalences.
2. **Noetherian finiteness**: `Ring.exists_leftIntegral_of_finite` and
   `Subring.isLeftIntegral_of_finite` deduce left integrality of every element when the base ring
   is left Noetherian and the ambient ring is finitely generated as a left module.
3. **Inverse membership**: `Subring.inv_mem_of_isLeftIntegral` and
   `Subring.inv_mem_of_isLeftIntegral_div` show that if a unit `u` lies in a subring `R` and
   `u⁻¹` is left integral over `R`, then `u⁻¹ ∈ R`.
4. **Subring finite-module transitivity**: `Subring.moduleFinite_trans_of_span` and
   `Subring.moduleFinite_of_le` transfer left `Module.Finite` across comparable subrings `R ≤ S`
   of an ambient ring `T`.
5. **Non-vacuity and sharpness**: concrete positive witnesses in `Matrix (Fin 2) (Fin 2) ℤ`,
   `Matrix (Fin 2) (Fin 2) ℚ`, and `Subring.closure {(1 / 2 : ℚ)}`, together with the negative
   witness `¬ Ring.IsLeftIntegral (Int.castRingHom ℚ) (1 / 2 : ℚ)`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `Ring.IsLeftIntegral`: monic left-coefficient integrality relation over a ring homomorphism.

## Main results

- `Ring.isLeftIntegral_def`, `Ring.isLeftIntegral_iff`, `Ring.isLeftIntegral_iff_eq_sum`:
  unfolding and linear-combination characterizations of `Ring.IsLeftIntegral`.
- `Ring.IsLeftIntegral.comp_left`, `Ring.IsLeftIntegral.map`, `Ring.IsLeftIntegral.of_map`,
  `Ring.isLeftIntegral_map_iff`, `Ring.IsLeftIntegral.of_ringEquiv`,
  `Ring.isLeftIntegral_zero`, `Ring.isLeftIntegral_one`, `Ring.isLeftIntegral_apply`:
  functoriality and basic elements.
- `Ring.exists_leftIntegral_of_finite`, `Subring.isLeftIntegral_of_finite`:
  left integrality from left Noetherianity and finite left-module generation.
- `Subring.inv_mem_of_isLeftIntegral`, `Subring.inv_mem_of_isLeftIntegral_div`:
  closure of subrings under left-integral inverses.
- `Subring.moduleFinite_trans_of_span`, `Subring.moduleFinite_of_le`:
  transitivity and upward transfer of left `Module.Finite` along subring inclusions.
- `Ring.not_isLeftIntegral_intCast_half`, `Subring.not_isLeftIntegral_bot_half`,
  `Ring.isLeftIntegral_matrix_int`, `Subring.isLeftIntegral_scalar_matrix_int`,
  `Subring.inv_mem_shear_matrix`, `Subring.inv_mem_rat_closure_half`,
  `Subring.moduleFinite_scalar_matrix_int`, `Subring.moduleFinite_diagonal_matrix_int`:
  concrete noncommutative and rational witnesses.

## Implementation notes

`Ring.IsLeftIntegral` is stated directly in terms of finite sums over `Fin m` rather than
noncommutative polynomial rings, keeping the definition lightweight and avoiding unnecessary
commutativity assumptions on the coefficient ring.

## References

* K. R. Goodearl and R. B. Warfield, Jr., *An Introduction to Noncommutative Noetherian Rings*,
  2nd ed., London Mathematical Society Student Texts 61, Cambridge University Press, 2004
  (`doi:10.1017/cbo9780511841699`, `ISBN 0-521-54537-4`).
* T. Y. Lam, *A First Course in Noncommutative Rings*, 2nd ed., Graduate Texts in Mathematics
  189, Springer-Verlag, New York, 2001 (`doi:10.1007/978-1-4419-8616-0`).
* J. C. McConnell and J. C. Robson, *Noncommutative Noetherian Rings*, Graduate Studies in
  Mathematics 30, American Mathematical Society, 2001 (`doi:10.1090/gsm/030`).
* E. Paran and T. N. Vo, *J. Algebra* 641 (2024), Lemmas 2.2–2.3.
-/

public section

namespace Ring

section Definition

/-- An element `x : S` is **left integral** over `f : R →+* S` if it satisfies a monic
left-coefficient relation `x ^ m + ∑ i : Fin m, f (c i) * x ^ (i : ℕ) = 0` for some positive
degree `m : ℕ` and coefficients `c : Fin m → R`. -/
def IsLeftIntegral {R S : Type*} [Semiring R] [Ring S] (f : R →+* S) (x : S) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∃ c : Fin m → R, x ^ m + ∑ i : Fin m, f (c i) * x ^ (i : ℕ) = 0

/-- Definitional equality for `Ring.IsLeftIntegral`. -/
theorem isLeftIntegral_def {R S : Type*} [Semiring R] [Ring S] (f : R →+* S) (x : S) :
    IsLeftIntegral f x =
      (∃ m : ℕ, 0 < m ∧ ∃ c : Fin m → R, x ^ m + ∑ i : Fin m, f (c i) * x ^ (i : ℕ) = 0) :=
  (rfl)

/-- Equivalence characterization for `Ring.IsLeftIntegral`. -/
theorem isLeftIntegral_iff {R S : Type*} [Semiring R] [Ring S] {f : R →+* S} {x : S} :
    IsLeftIntegral f x ↔
      ∃ m : ℕ, 0 < m ∧ ∃ c : Fin m → R, x ^ m + ∑ i : Fin m, f (c i) * x ^ (i : ℕ) = 0 :=
  Iff.rfl

/-- Over a ring `R`, `x : S` is left integral over `f : R →+* S` if and only if some positive
power `x ^ m` is a left `R`-linear combination of lower powers `x ^ i` (`i < m`). -/
theorem isLeftIntegral_iff_eq_sum {R S : Type*} [Ring R] [Ring S] {f : R →+* S} {x : S} :
    IsLeftIntegral f x ↔
      ∃ m : ℕ, 0 < m ∧ ∃ c : Fin m → R, x ^ m = ∑ i : Fin m, f (c i) * x ^ (i : ℕ) := by
  constructor <;> rintro ⟨m, hm, c, hc⟩ <;> refine ⟨m, hm, fun i ↦ -c i, ?_⟩ <;>
    simp only [map_neg, neg_mul, Finset.sum_neg_distrib]
  · exact eq_neg_of_add_eq_zero_left hc
  · rw [hc, add_neg_cancel]

end Definition

section Transport

/-- Left integrality passes upward along precomposition on the domain of `f`. -/
theorem IsLeftIntegral.comp_left {R' R S : Type*} [Semiring R'] [Semiring R] [Ring S]
    {g : R' →+* R} {f : R →+* S} {x : S} (h : IsLeftIntegral (f.comp g) x) :
    IsLeftIntegral f x := by
  rcases h with ⟨m, hm, c, hc⟩
  exact ⟨m, hm, fun i ↦ g (c i), hc⟩

/-- Left integrality pushes forward along any ring homomorphism `g : S →+* T`. -/
theorem IsLeftIntegral.map {R S T : Type*} [Semiring R] [Ring S] [Ring T]
    {f : R →+* S} {x : S} (g : S →+* T) (h : IsLeftIntegral f x) :
    IsLeftIntegral (g.comp f) (g x) := by
  rcases h with ⟨m, hm, c, hc⟩
  refine ⟨m, hm, c, ?_⟩
  have hmap := congrArg g hc
  simpa only [map_add, map_zero, map_pow, map_sum, map_mul, RingHom.comp_apply] using hmap

/-- Left integrality reflects along an injective ring homomorphism `g : S →+* T`. -/
theorem IsLeftIntegral.of_map {R S T : Type*} [Semiring R] [Ring S] [Ring T]
    {f : R →+* S} {x : S} {g : S →+* T} (hg : Function.Injective g)
    (h : IsLeftIntegral (g.comp f) (g x)) : IsLeftIntegral f x := by
  rcases h with ⟨m, hm, c, hc⟩
  refine ⟨m, hm, c, hg ?_⟩
  simpa only [map_add, map_zero, map_pow, map_sum, map_mul, RingHom.comp_apply] using hc

/-- Left integrality is preserved and reflected by injective ring homomorphisms on the
codomain. -/
theorem isLeftIntegral_map_iff {R S T : Type*} [Semiring R] [Ring S] [Ring T]
    {f : R →+* S} {x : S} {g : S →+* T} (hg : Function.Injective g) :
    IsLeftIntegral (g.comp f) (g x) ↔ IsLeftIntegral f x :=
  ⟨IsLeftIntegral.of_map hg, IsLeftIntegral.map g⟩

/-- Left integrality is invariant under precomposing `f` with a ring equivalence
`e : R' ≃+* R`. -/
theorem IsLeftIntegral.of_ringEquiv {R' R S : Type*} [Semiring R'] [Semiring R] [Ring S]
    (e : R' ≃+* R) {f : R →+* S} {x : S} :
    IsLeftIntegral (f.comp e.toRingHom) x ↔ IsLeftIntegral f x := by
  constructor
  · exact IsLeftIntegral.comp_left
  · rintro ⟨m, hm, c, hc⟩
    refine ⟨m, hm, fun i ↦ e.symm (c i), ?_⟩
    simpa only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      RingEquiv.apply_symm_apply] using hc

/-- Zero is left integral over every ring homomorphism `f : R →+* S`. -/
theorem isLeftIntegral_zero {R S : Type*} [Semiring R] [Ring S] (f : R →+* S) :
    IsLeftIntegral f 0 := by
  refine ⟨1, Nat.one_pos, fun _ ↦ 0, ?_⟩
  simp

/-- One is left integral over every ring homomorphism `f : R →+* S` from a ring `R`. -/
theorem isLeftIntegral_one {R S : Type*} [Ring R] [Ring S] (f : R →+* S) :
    IsLeftIntegral f 1 := by
  refine ⟨1, Nat.one_pos, fun _ ↦ -1, ?_⟩
  simp

/-- Every element in the image of `f : R →+* S` is left integral over `f` when `R` is a ring. -/
theorem isLeftIntegral_apply {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (r : R) :
    IsLeftIntegral f (f r) := by
  refine ⟨1, Nat.one_pos, fun _ ↦ -r, ?_⟩
  simp

end Transport

section Noetherian

/-- If `R` is a left Noetherian ring and `S` is a left-finite `R`-module whose scalar action
agrees with left multiplication via `f : R →+* S`, then every element `x : S` is left integral
over `f`. -/
theorem exists_leftIntegral_of_finite {R S : Type*} [Ring R] [Ring S] [IsNoetherianRing R]
    [Module R S] [Module.Finite R S] (f : R →+* S) (hsmul : ∀ (r : R) (s : S), r • s = f r * s)
    (x : S) : IsLeftIntegral f x := by
  let M : ℕ →o Submodule R S :=
    { toFun := fun n ↦ Submodule.span R (Set.range fun i : Fin (n + 1) ↦ x ^ (i : ℕ))
      monotone' := fun m n hmn ↦ Submodule.span_mono <| by
        rintro _ ⟨i, rfl⟩
        exact ⟨⟨i, Nat.lt_of_lt_of_le i.isLt (Nat.add_le_add_right hmn 1)⟩, rfl⟩ }
  obtain ⟨N, hN⟩ := monotone_stabilizes_iff_noetherian.mpr
    (isNoetherian_of_isNoetherianRing_of_finite R S) M
  have hMN : M N = M (N + 1) := hN (N + 1) (Nat.le_succ N)
  have hxmem : x ^ (N + 1) ∈ M N := by
    rw [hMN]
    exact Submodule.subset_span ⟨Fin.last (N + 1), rfl⟩
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hxmem
  refine isLeftIntegral_iff_eq_sum.mpr ⟨N + 1, Nat.succ_pos N, r, ?_⟩
  calc
    x ^ (N + 1) = ∑ i : Fin (N + 1), r i • x ^ (i : ℕ) := hr.symm
    _ = ∑ i : Fin (N + 1), f (r i) * x ^ (i : ℕ) :=
      Finset.sum_congr rfl fun i _ ↦ hsmul (r i) (x ^ (i : ℕ))

end Noetherian

end Ring

namespace Subring

section LeftIntegral

/-- Every element of `S` is left integral over a subring `R : Subring S` whenever `R` is left
Noetherian and `S` is finitely generated as a left `R`-module. -/
theorem isLeftIntegral_of_finite {S : Type*} [Ring S] (R : Subring S) [IsNoetherianRing R]
    [Module.Finite R S] (x : S) : Ring.IsLeftIntegral R.subtype x :=
  Ring.exists_leftIntegral_of_finite R.subtype (fun _ _ ↦ rfl) x

/-- If a unit `u : Sˣ` lies in a subring `R : Subring S` and its inverse `(u⁻¹ : Sˣ)` is left
integral over `R`, then `(u⁻¹ : Sˣ)` also lies in `R`. -/
theorem inv_mem_of_isLeftIntegral {S : Type*} [Ring S] {R : Subring S} {u : Sˣ}
    (hu : (u : S) ∈ R) (hint : Ring.IsLeftIntegral R.subtype ((u⁻¹ : Sˣ) : S)) :
    ((u⁻¹ : Sˣ) : S) ∈ R := by
  rcases hint with ⟨m, hm, c, hc⟩
  have huinv : ∀ k : ℕ, ((u⁻¹ : Sˣ) : S) ^ k * (u : S) ^ k = 1 := fun k ↦ by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul,
      inv_pow, inv_mul_cancel, Units.val_one]
  have hmul :
      (((u⁻¹ : Sˣ) : S) ^ m + ∑ i : Fin m, R.subtype (c i) * ((u⁻¹ : Sˣ) : S) ^ (i : ℕ)) *
        (u : S) ^ (m - 1) = 0 := by
    rw [hc, zero_mul]
  rw [add_mul, Finset.sum_mul] at hmul
  have hlead : ((u⁻¹ : Sˣ) : S) ^ m * (u : S) ^ (m - 1) = ((u⁻¹ : Sˣ) : S) := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    subst hk
    rw [Nat.succ_sub_one, pow_succ', mul_assoc, huinv, mul_one]
  have htail :
      ∑ i : Fin m, (R.subtype (c i) * ((u⁻¹ : Sˣ) : S) ^ (i : ℕ)) * (u : S) ^ (m - 1) =
        ∑ i : Fin m, (c i : S) * (u : S) ^ (m - 1 - (i : ℕ)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : (i : ℕ) ≤ m - 1 := Nat.le_pred_of_lt i.isLt
    have hpow : (u : S) ^ (m - 1) = (u : S) ^ (i : ℕ) * (u : S) ^ (m - 1 - (i : ℕ)) := by
      rw [← pow_add, Nat.add_sub_cancel' hi]
    rw [mul_assoc, hpow, ← mul_assoc (((u⁻¹ : Sˣ) : S) ^ (i : ℕ)), huinv, one_mul,
      Subring.subtype_apply]
  rw [hlead, htail] at hmul
  have hmem : (∑ i : Fin m, (c i : S) * (u : S) ^ (m - 1 - (i : ℕ))) ∈ R :=
    R.sum_mem fun i _ ↦ R.mul_mem (c i).2 (R.pow_mem hu _)
  have heq : ((u⁻¹ : Sˣ) : S) = -∑ i : Fin m, (c i : S) * (u : S) ^ (m - 1 - (i : ℕ)) :=
    eq_neg_of_add_eq_zero_left hmul
  rw [heq]
  exact R.neg_mem hmem

/-- In a division ring `D`, if a nonzero element `a ∈ R` has `a⁻¹` left integral over `R`, then
`a⁻¹ ∈ R`. -/
theorem inv_mem_of_isLeftIntegral_div {D : Type*} [DivisionRing D] {R : Subring D} {a : D}
    (ha0 : a ≠ 0) (ha : a ∈ R) (hint : Ring.IsLeftIntegral R.subtype a⁻¹) : a⁻¹ ∈ R := by
  have h := inv_mem_of_isLeftIntegral (u := Units.mk0 a ha0) ha
    (by simpa [Units.val_inv_eq_inv_val] using hint)
  simpa [Units.val_inv_eq_inv_val] using h

end LeftIntegral

section ModuleFinite

/-- If `R ≤ S` are subrings of `T` such that `S` is spanned on the left over `R` by a finite
subset `A ⊆ S`, and `T` is finitely generated as a left `S`-module, then `T` is finitely generated
as a left `R`-module. -/
theorem moduleFinite_trans_of_span {T : Type*} [Ring T] {R S : Subring T} (hRS : R ≤ S)
    (A : Finset T) (hA_mem : ∀ a ∈ A, a ∈ S)
    (hA_span : ∀ s ∈ S, ∃ c : A → R, s = ∑ a : A, (c a : T) * (a : T))
    [Module.Finite S T] : Module.Finite R T := by
  obtain ⟨n, b, hb⟩ := Module.Finite.exists_fin (R := S) (M := T)
  let g : A × Fin n → T := fun p ↦ (p.1 : T) * b p.2
  refine Module.finite_def.mpr ?_
  refine Submodule.fg_iff_exists_finite_generating_family.mpr ⟨A × Fin n, inferInstance, g, ?_⟩
  rw [eq_top_iff]
  intro t _
  have htS : t ∈ Submodule.span S (Set.range b) := by
    rw [hb]
    trivial
  obtain ⟨s, hs⟩ := (Submodule.mem_span_range_iff_exists_fun S).mp htS
  choose c hc using fun j : Fin n ↦ hA_span (s j : T) (s j).2
  have hs_eq : ∀ j : Fin n, s j =
      ∑ a : A, (⟨(c j a : T), hRS (c j a).2⟩ : S) * ⟨(a : T), hA_mem a.1 a.2⟩ := by
    intro j
    apply S.subtype_injective
    rw [S.subtype_apply, map_sum]
    simp only [map_mul, Subring.subtype_apply]
    exact hc j
  refine (Submodule.mem_span_range_iff_exists_fun R).mpr ⟨fun p : A × Fin n ↦ c p.2 p.1, ?_⟩
  calc
    ∑ p : A × Fin n, c p.2 p.1 • g p
        = ∑ p : A × Fin n, ((c p.2 p.1 : R) : T) * ((p.1 : T) * b p.2) := rfl
    _ = ∑ j : Fin n, ∑ a : A,
          ((⟨(c j a : T), hRS (c j a).2⟩ : S) * ⟨(a : T), hA_mem a.1 a.2⟩) • b j := by
      rw [Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [Subring.smul_def, Subring.coe_mul, smul_eq_mul, mul_assoc]
    _ = ∑ j : Fin n,
          (∑ a : A, (⟨(c j a : T), hRS (c j a).2⟩ : S) * ⟨(a : T), hA_mem a.1 a.2⟩) • b j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_smul]
    _ = ∑ j : Fin n, s j • b j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← hs_eq j]
    _ = t := hs

/-- If `R ≤ S` are subrings of `T` and `T` is finitely generated as a left `R`-module, then `T` is
finitely generated as a left `S`-module. -/
theorem moduleFinite_of_le {T : Type*} [Ring T] {R S : Subring T} (hRS : R ≤ S)
    [Module.Finite R T] : Module.Finite S T := by
  obtain ⟨n, b, hb⟩ := Module.Finite.exists_fin (R := R) (M := T)
  refine Module.finite_def.mpr ?_
  refine Submodule.fg_iff_exists_fin_generating_family.mpr ⟨n, b, ?_⟩
  rw [eq_top_iff]
  intro t _
  have htR : t ∈ Submodule.span R (Set.range b) := by
    rw [hb]
    trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp htR
  refine (Submodule.mem_span_range_iff_exists_fun S).mpr ⟨fun i ↦ ⟨c i, hRS (c i).2⟩, ?_⟩
  simpa [Subring.smul_def] using hc

end ModuleFinite

end Subring

section Witnesses

private theorem two_pow_mul_half_pow (m : ℕ) : (2 : ℚ) ^ m * (1 / 2 : ℚ) ^ m = 1 := by
  rw [← mul_pow]
  norm_num

/-- Negative non-vacuity witness: `1 / 2 : ℚ` is not left integral over `ℤ` via
`Int.castRingHom ℚ`. -/
theorem Ring.not_isLeftIntegral_intCast_half :
    ¬ Ring.IsLeftIntegral (Int.castRingHom ℚ) (1 / 2 : ℚ) := by
  rintro ⟨m, _hm, c, hc⟩
  have hmul :
      (2 : ℚ) ^ m * ((1 / 2 : ℚ) ^ m + ∑ i : Fin m, Int.castRingHom ℚ (c i) *
        (1 / 2 : ℚ) ^ (i : ℕ)) = 0 := by
    rw [hc, mul_zero]
  rw [mul_add, Finset.mul_sum, two_pow_mul_half_pow] at hmul
  have hsum :
      ∑ i : Fin m, (2 : ℚ) ^ m * (Int.castRingHom ℚ (c i) * (1 / 2 : ℚ) ^ (i : ℕ)) =
        ((2 : ℤ) : ℚ) * ∑ i : Fin m, ((c i : ℤ) * (2 : ℤ) ^ (m - 1 - (i : ℕ)) : ℚ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : (2 : ℚ) ^ m = ((2 : ℚ) * (2 : ℚ) ^ (m - 1 - (i : ℕ))) * (2 : ℚ) ^ (i : ℕ) := by
      rw [mul_assoc, ← pow_add, ← pow_succ',
        show m - 1 - (i : ℕ) + (i : ℕ) + 1 = m by omega]
    rw [hi, mul_assoc ((2 : ℚ) * _), mul_comm ((Int.castRingHom ℚ) (c i)),
      ← mul_assoc ((2 : ℚ) ^ (i : ℕ)), two_pow_mul_half_pow, one_mul]
    simp only [Int.coe_castRingHom, Int.cast_two]
    ring
  rw [hsum] at hmul
  have hint :
      ((1 + 2 * ∑ i : Fin m, c i * (2 : ℤ) ^ (m - 1 - (i : ℕ)) : ℤ) : ℚ) = 0 := by
    push_cast
    exact hmul
  have hint0 : (1 + 2 * ∑ i : Fin m, c i * (2 : ℤ) ^ (m - 1 - (i : ℕ)) : ℤ) = 0 :=
    Int.cast_eq_zero.mp hint
  omega

/-- Negative non-vacuity witness for `Subring`: `1 / 2 : ℚ` is not left integral over the prime
subring `⊥ : Subring ℚ`. -/
theorem Subring.not_isLeftIntegral_bot_half :
    ¬ Ring.IsLeftIntegral (⊥ : Subring ℚ).subtype (1 / 2 : ℚ) := by
  intro h
  rcases h with ⟨m, hm, c, hc⟩
  choose n hn using fun i ↦ Subring.mem_bot.mp (c i).2
  refine Ring.not_isLeftIntegral_intCast_half ⟨m, hm, n, ?_⟩
  simpa only [Int.coe_castRingHom, Subring.subtype_apply, ← hn] using hc

/-- Positive noncommutative witness: every `2 × 2` integer matrix is left integral over the scalar
matrix homomorphism `Matrix.scalar (Fin 2) : ℤ →+* Matrix (Fin 2) (Fin 2) ℤ`. -/
theorem Ring.isLeftIntegral_matrix_int (A : Matrix (Fin 2) (Fin 2) ℤ) :
    Ring.IsLeftIntegral (Matrix.scalar (Fin 2)) A := by
  have hnoeth : IsNoetherianRing ℤ := PrincipalIdealRing.isNoetherianRing
  have hfin : Module.Finite ℤ (Matrix (Fin 2) (Fin 2) ℤ) :=
    Module.Finite.equiv (Matrix.ofLinearEquiv ℤ)
  exact @Ring.exists_leftIntegral_of_finite ℤ (Matrix (Fin 2) (Fin 2) ℤ) _ _ hnoeth _ hfin
    (Matrix.scalar (Fin 2))
    (fun r M ↦ by rw [Matrix.scalar_apply, ← Matrix.smul_eq_diagonal_mul]) A

private noncomputable def shearMatrixQ : Matrix (Fin 2) (Fin 2) ℚ :=
  Matrix.of fun i j : Fin 2 ↦ if i = j ∨ (i = 0 ∧ j = 1) then 1 else 0

private noncomputable def shearInvMatrixQ : Matrix (Fin 2) (Fin 2) ℚ :=
  Matrix.of fun i j : Fin 2 ↦ if i = j then 1 else if i = 0 ∧ j = 1 then -1 else 0

private noncomputable def shearUnitQ : (Matrix (Fin 2) (Fin 2) ℚ)ˣ where
  val := shearMatrixQ
  inv := shearInvMatrixQ
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [shearMatrixQ, shearInvMatrixQ, Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [shearMatrixQ, shearInvMatrixQ, Matrix.mul_apply, Fin.sum_univ_two]

/-- Positive noncommutative witness for `Subring.inv_mem_of_isLeftIntegral`: there exists a unit
`u : (Matrix (Fin 2) (Fin 2) ℚ)ˣ` equal to the integer shear matrix `I + E₀₁` whose inverse is
left integral over `(⊥ : Subring ℚ).matrix` (`M₂(ℤ)`) and hence belongs to
`(⊥ : Subring ℚ).matrix`. -/
theorem Subring.inv_mem_shear_matrix :
    ∃ u : (Matrix (Fin 2) (Fin 2) ℚ)ˣ,
      (u : Matrix (Fin 2) (Fin 2) ℚ) =
        Matrix.of (fun i j : Fin 2 ↦ if i = j ∨ (i = 0 ∧ j = 1) then (1 : ℚ) else 0) ∧
      (u : Matrix (Fin 2) (Fin 2) ℚ) ∈ (⊥ : Subring ℚ).matrix ∧
      ((u⁻¹ : (Matrix (Fin 2) (Fin 2) ℚ)ˣ) : Matrix (Fin 2) (Fin 2) ℚ) ∈
        (⊥ : Subring ℚ).matrix := by
  have hu : (shearUnitQ : Matrix (Fin 2) (Fin 2) ℚ) ∈ (⊥ : Subring ℚ).matrix := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [shearUnitQ, shearMatrixQ]
  have hint :
      Ring.IsLeftIntegral (⊥ : Subring ℚ).matrix.subtype
        ((shearUnitQ⁻¹ : (Matrix (Fin 2) (Fin 2) ℚ)ˣ) : Matrix (Fin 2) (Fin 2) ℚ) := by
    refine ⟨2, by norm_num, ![1, ⟨Matrix.diagonal (fun _ ↦ (-2 : ℚ)), ?_⟩], ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> simp
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [shearUnitQ, shearInvMatrixQ, Fin.sum_univ_two, pow_two, Matrix.mul_apply] <;>
        norm_num
  exact ⟨shearUnitQ, rfl, hu, Subring.inv_mem_of_isLeftIntegral hu hint⟩

private noncomputable def basisMatZ (i₀ j₀ : Fin 2) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j : Fin 2 ↦ if i = i₀ ∧ j = j₀ then 1 else 0

/-- Positive noncommutative witness for `Subring.moduleFinite_trans_of_span`: the matrix ring
`M₂(ℤ)` is finitely generated as a left module over its subring of scalar matrices. -/
theorem Subring.moduleFinite_scalar_matrix_int :
    Module.Finite (Matrix.scalar (Fin 2) : ℤ →+* Matrix (Fin 2) (Fin 2) ℤ).range
      (Matrix (Fin 2) (Fin 2) ℤ) := by
  let R : Subring (Matrix (Fin 2) (Fin 2) ℤ) := (Matrix.scalar (Fin 2)).range
  let S : Subring (Matrix (Fin 2) (Fin 2) ℤ) := (Matrix.diagonalRingHom (Fin 2) ℤ).range
  have hRS : R ≤ S := by
    rintro _ ⟨r, rfl⟩
    exact ⟨fun _ ↦ r, rfl⟩
  let A : Finset (Matrix (Fin 2) (Fin 2) ℤ) := {basisMatZ 0 0, basisMatZ 1 1}
  have hA_mem : ∀ a ∈ A, a ∈ S := by
    intro a ha
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · refine ⟨![1, 0], ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [basisMatZ]
    · refine ⟨![0, 1], ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [basisMatZ]
  have hA_span : ∀ s ∈ S, ∃ c : A → R, s = ∑ a : A, (c a : Matrix (Fin 2) (Fin 2) ℤ) * a := by
    rintro _ ⟨d, rfl⟩
    let cFun : A → R := fun a ↦
      if a.1 = basisMatZ 0 0 then ⟨Matrix.scalar (Fin 2) (d 0), ⟨d 0, rfl⟩⟩
      else ⟨Matrix.scalar (Fin 2) (d 1), ⟨d 1, rfl⟩⟩
    refine ⟨cFun, ?_⟩
    have hne : basisMatZ 0 0 ≠ basisMatZ 1 1 := by
      intro h
      have h0 := congrFun (congrFun h 0) 0
      simp [basisMatZ] at h0
    have hsum :
        (∑ a : A, (cFun a : Matrix (Fin 2) (Fin 2) ℤ) * (a : Matrix (Fin 2) (Fin 2) ℤ)) =
          Matrix.scalar (Fin 2) (d 0) * basisMatZ 0 0 +
            Matrix.scalar (Fin 2) (d 1) * basisMatZ 1 1 := by
      rw [Finset.univ_eq_attach]
      have h1 :
          ∑ a ∈ A.attach,
              (cFun a : Matrix (Fin 2) (Fin 2) ℤ) * (a : Matrix (Fin 2) (Fin 2) ℤ) =
            ∑ a ∈ A,
              (if a = basisMatZ 0 0 then Matrix.scalar (Fin 2) (d 0)
               else Matrix.scalar (Fin 2) (d 1)) * a := by
        rw [← Finset.sum_attach A (fun a ↦
          (if a = basisMatZ 0 0 then Matrix.scalar (Fin 2) (d 0)
           else Matrix.scalar (Fin 2) (d 1)) * a)]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        by_cases ha0 : (a : Matrix (Fin 2) (Fin 2) ℤ) = basisMatZ 0 0 <;> simp [cFun, ha0]
      rw [h1, Finset.sum_insert (by simp [hne]), Finset.sum_singleton]
      simp [hne.symm]
    rw [hsum, Matrix.scalar_apply, Matrix.scalar_apply, Matrix.diagonalRingHom_apply]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [basisMatZ, Matrix.mul_apply]
  have hST : Module.Finite S (Matrix (Fin 2) (Fin 2) ℤ) := by
    let swapMat : Matrix (Fin 2) (Fin 2) ℤ := basisMatZ 0 1 + basisMatZ 1 0
    let B : Fin 2 → Matrix (Fin 2) (Fin 2) ℤ := ![1, swapMat]
    refine Module.finite_def.mpr ?_
    refine Submodule.fg_iff_exists_fin_generating_family.mpr ⟨2, B, ?_⟩
    rw [eq_top_iff]
    intro M _
    refine (Submodule.mem_span_range_iff_exists_fun S).mpr
      ⟨![⟨Matrix.diagonal ![M 0 0, M 1 1], ⟨![M 0 0, M 1 1], rfl⟩⟩,
         ⟨Matrix.diagonal ![M 0 1, M 1 0], ⟨![M 0 1, M 1 0], rfl⟩⟩], ?_⟩
    rw [Fin.sum_univ_two]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B, swapMat, basisMatZ, Subring.smul_def, Matrix.mul_apply]
  exact Subring.moduleFinite_trans_of_span hRS A hA_mem hA_span

/-- Positive noncommutative witness for `Subring.moduleFinite_of_le`: `M₂(ℤ)` is finitely
generated as a left module over its subring of diagonal matrices. -/
theorem Subring.moduleFinite_diagonal_matrix_int :
    Module.Finite (Matrix.diagonalRingHom (Fin 2) ℤ).range (Matrix (Fin 2) (Fin 2) ℤ) := by
  have hRS : (Matrix.scalar (Fin 2) : ℤ →+* Matrix (Fin 2) (Fin 2) ℤ).range ≤
      (Matrix.diagonalRingHom (Fin 2) ℤ).range := by
    rintro _ ⟨r, rfl⟩
    exact ⟨fun _ ↦ r, rfl⟩
  have := Subring.moduleFinite_scalar_matrix_int
  exact Subring.moduleFinite_of_le hRS

/-- Positive noncommutative witness for `Subring.isLeftIntegral_of_finite`: every `2 × 2` integer
matrix is left integral over the scalar subring `(Matrix.scalar (Fin 2)).range`. -/
theorem Subring.isLeftIntegral_scalar_matrix_int (A : Matrix (Fin 2) (Fin 2) ℤ) :
    Ring.IsLeftIntegral (Matrix.scalar (Fin 2) : ℤ →+* Matrix (Fin 2) (Fin 2) ℤ).range.subtype
      A := by
  have : IsNoetherianRing ℤ := PrincipalIdealRing.isNoetherianRing
  have : Module.Finite (Matrix.scalar (Fin 2) : ℤ →+* Matrix (Fin 2) (Fin 2) ℤ).range
      (Matrix (Fin 2) (Fin 2) ℤ) := Subring.moduleFinite_scalar_matrix_int
  exact Subring.isLeftIntegral_of_finite _ A

/-- Positive witness for `Subring.inv_mem_of_isLeftIntegral_div`: in `ℚ`, `2` lies in
`Subring.closure {(1 / 2 : ℚ)}` and its inverse `(2 : ℚ)⁻¹` is left integral over that subring,
hence belongs to it. -/
theorem Subring.inv_mem_rat_closure_half :
    (2 : ℚ)⁻¹ ∈ Subring.closure {(1 / 2 : ℚ)} := by
  have h2 : (2 : ℚ) ∈ Subring.closure {(1 / 2 : ℚ)} := by
    simpa only [one_add_one_eq_two] using
      (Subring.closure {(1 / 2 : ℚ)}).add_mem (Subring.one_mem _) (Subring.one_mem _)
  have hhalf : (2 : ℚ)⁻¹ ∈ Subring.closure {(1 / 2 : ℚ)} := by
    rw [inv_eq_one_div]
    exact Subring.subset_closure rfl
  have hint : Ring.IsLeftIntegral (Subring.closure {(1 / 2 : ℚ)}).subtype (2 : ℚ)⁻¹ :=
    Ring.isLeftIntegral_apply (Subring.closure {(1 / 2 : ℚ)}).subtype ⟨(2 : ℚ)⁻¹, hhalf⟩
  exact Subring.inv_mem_of_isLeftIntegral_div two_ne_zero h2 hint

end Witnesses
