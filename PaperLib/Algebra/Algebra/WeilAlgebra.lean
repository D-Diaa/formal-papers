/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Nilpotent.Lemmas

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Commutative Weil Algebras

This module formalizes commutative Weil algebras over commutative semirings, the uniqueness of
the nilpotent complementary ideal over a field as the nilradical, the canonical augmentation
homomorphism `Algebra.WeilAlgebra.aug`, and standard witnesses and counterexamples.

## Main declarations

* `Algebra.WeilAlgebra`: finitely generated `R`-algebras admitting a nilpotent ideal
  complementary to the scalar subalgebra `LinearMap.range (Algebra.linearMap R V)`.
* `Algebra.WeilAlgebra.ideal_eq_nilradical`, `Algebra.WeilAlgebra.isNilpotent_nilradical`,
  `Algebra.WeilAlgebra.isCompl_range_nilradical`: uniqueness of the nilpotent complement over a
  field and identification with `nilradical V`.
* `Algebra.WeilAlgebra.augLinear`, `Algebra.WeilAlgebra.aug`, `Algebra.WeilAlgebra.ker_aug`:
  canonical scalar projection and `k`-algebra augmentation with kernel `nilradical V`.
* `Algebra.instWeilAlgebraDualNumber`, `Algebra.instWeilAlgebraPolynomialQuot`,
  `Algebra.not_weilAlgebra_prod`: dual-number and truncated-polynomial witnesses together with
  failure for `k × k`.
-/

public section

namespace Algebra

section WeilAlgebra

universe u v

/-- A commutative `R`-Weil algebra is a finitely generated `R`-algebra `V` admitting a nilpotent
ideal `I` complementary to the scalar subalgebra `LinearMap.range (Algebra.linearMap R V)`. -/
class WeilAlgebra (R : Type u) (V : Type v) [CommSemiring R] [CommSemiring V]
    [Algebra R V] : Prop where
  /-- As an `R`-module, `V` is finitely generated. -/
  finite : Module.Finite R V
  /-- There exists a nilpotent ideal complementary to the image of the scalar map `R → V`. -/
  exists_isNilpotent_isCompl :
    ∃ I : Ideal V, IsNilpotent I ∧
      IsCompl (LinearMap.range (Algebra.linearMap R V)) (I.restrictScalars R)

namespace WeilAlgebra

/-- Every `R`-Weil algebra `V` is finitely generated as an `R`-module. -/
theorem finite_module (R : Type u) (V : Type v) [CommSemiring R] [CommSemiring V]
    [Algebra R V] [WeilAlgebra R V] : Module.Finite R V := WeilAlgebra.finite

/-- Every `R`-Weil algebra `V` admits a nilpotent ideal complementary to the scalar subalgebra. -/
theorem exists_decomposition (R : Type u) (V : Type v) [CommSemiring R] [CommSemiring V]
    [Algebra R V] [WeilAlgebra R V] :
    ∃ I : Ideal V, IsNilpotent I ∧
      IsCompl (LinearMap.range (Algebra.linearMap R V)) (I.restrictScalars R) :=
  WeilAlgebra.exists_isNilpotent_isCompl

/-- Over a field `k`, any nilpotent ideal `I` complementary to the scalars in `V` equals
`nilradical V`. -/
theorem ideal_eq_nilradical {k : Type u} {V : Type v} [Field k] [CommRing V] [Algebra k V]
    [Nontrivial V] {I : Ideal V} (hI : IsNilpotent I)
    (hc : IsCompl (LinearMap.range (Algebra.linearMap k V)) (I.restrictScalars k)) :
    I = nilradical V := by
  obtain ⟨n, hn⟩ := hI
  have hnil : ∀ z ∈ I, IsNilpotent z := fun z hz ↦ ⟨n, Ideal.mem_bot.mp <| by
    have hm : z ^ n ∈ I ^ n := Ideal.pow_mem_pow hz n; rwa [hn, Ideal.zero_eq_bot] at hm⟩
  refine le_antisymm hnil fun x hx ↦ ?_
  have hxtop : x ∈ LinearMap.range (Algebra.linearMap k V) ⊔ I.restrictScalars k := by
    rw [hc.codisjoint.eq_top]; exact Submodule.mem_top
  rcases Submodule.mem_sup.mp hxtop with ⟨_, ⟨r, rfl⟩, z, hz, hyz⟩
  have hrx : IsNilpotent (algebraMap k V r) := by
    change algebraMap k V r + z = x at hyz
    rw [eq_sub_of_add_eq hyz]; exact (Commute.all x z).isNilpotent_sub hx (hnil z hz)
  have hr0 : r = 0 := isNilpotent_iff_eq_zero.mp
    ((IsNilpotent.map_iff (RingHom.injective (algebraMap k V))).mp hrx)
  rwa [← (show algebraMap k V r + z = x from hyz), hr0, map_zero, zero_add]

/-- The nilradical of a nontrivial Weil algebra over a field is nilpotent. -/
theorem isNilpotent_nilradical (k : Type u) (V : Type v) [Field k] [CommRing V] [Algebra k V]
    [Nontrivial V] [WeilAlgebra k V] : IsNilpotent (nilradical V) := by
  obtain ⟨I, hI, hc⟩ := WeilAlgebra.exists_decomposition k V; rwa [← ideal_eq_nilradical hI hc]

/-- In a nontrivial Weil algebra over a field `k`, `nilradical V` is complementary to the
scalar subalgebra. -/
theorem isCompl_range_nilradical (k : Type u) (V : Type v) [Field k] [CommRing V] [Algebra k V]
    [Nontrivial V] [WeilAlgebra k V] :
    IsCompl (LinearMap.range (Algebra.linearMap k V)) ((nilradical V).restrictScalars k) := by
  obtain ⟨I, hI, hc⟩ := WeilAlgebra.exists_decomposition k V; rwa [← ideal_eq_nilradical hI hc]

/-- Canonical `k`-linear projection `V →ₗ[k] k` onto the scalar component. -/
noncomputable def augLinear (k : Type u) (V : Type v) [Field k] [CommRing V] [Algebra k V]
    [Nontrivial V] [WeilAlgebra k V] : V →ₗ[k] k :=
  LinearMap.linearProjOfIsCompl ((nilradical V).restrictScalars k) (Algebra.linearMap k V)
    (RingHom.injective (algebraMap k V)) (isCompl_range_nilradical k V)

/-- Definitional unfolding of `augLinear`. -/
theorem augLinear_def (k : Type u) (V : Type v) [Field k] [CommRing V] [Algebra k V]
    [Nontrivial V] [WeilAlgebra k V] :
    augLinear k V = LinearMap.linearProjOfIsCompl ((nilradical V).restrictScalars k)
      (Algebra.linearMap k V) (RingHom.injective (algebraMap k V))
      (isCompl_range_nilradical k V) := by rfl

/-- Applying `augLinear` to a scalar `algebraMap k V r` recovers `r`. -/
@[simp] theorem augLinear_algebraMap {k : Type u} {V : Type v} [Field k] [CommRing V]
    [Algebra k V] [Nontrivial V] [WeilAlgebra k V] (r : k) :
    augLinear k V (algebraMap k V r) = r :=
  LinearMap.linearProjOfIsCompl_apply_left _ _ _ _ r

/-- Elements of `nilradical V` lie in the kernel of `augLinear`. -/
@[simp] theorem augLinear_of_mem_nilradical {k : Type u} {V : Type v} [Field k] [CommRing V]
    [Algebra k V] [Nontrivial V] [WeilAlgebra k V] {x : V} (hx : x ∈ nilradical V) :
    augLinear k V x = 0 :=
  LinearMap.linearProjOfIsCompl_apply_right' _ _ _ _ x hx

private lemma exists_scalar_add_nilradical {k : Type u} {V : Type v} [Field k] [CommRing V]
    [Algebra k V] [Nontrivial V] [WeilAlgebra k V] (v : V) :
    ∃ r : k, ∃ n ∈ nilradical V, v = algebraMap k V r + n := by
  have hv : v ∈ LinearMap.range (Algebra.linearMap k V) ⊔ (nilradical V).restrictScalars k := by
    rw [(isCompl_range_nilradical (k := k) (V := V)).codisjoint.eq_top]; exact Submodule.mem_top
  rcases Submodule.mem_sup.mp hv with ⟨_, ⟨r, rfl⟩, n, hn, hsum⟩; exact ⟨r, n, hn, hsum.symm⟩

/-- Canonical `k`-algebra augmentation `V →ₐ[k] k` of a nontrivial Weil algebra over `k`. -/
noncomputable def aug (k : Type u) (V : Type v) [Field k] [CommRing V] [Algebra k V]
    [Nontrivial V] [WeilAlgebra k V] : V →ₐ[k] k :=
  AlgHom.ofLinearMap (augLinear k V)
    (by simpa only [← map_one (algebraMap k V)] using augLinear_algebraMap (V := V) (1 : k))
    fun x y ↦ by
      obtain ⟨rx, nx, hnx, rfl⟩ := exists_scalar_add_nilradical (k := k) x
      obtain ⟨ry, ny, hny, rfl⟩ := exists_scalar_add_nilradical (k := k) y
      have hnil : algebraMap k V rx * ny + nx * algebraMap k V ry + nx * ny ∈ nilradical V :=
        Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_left _ _ hny)
          (Ideal.mul_mem_right _ _ hnx)) (Ideal.mul_mem_right _ _ hnx)
      have hmul : (algebraMap k V rx + nx) * (algebraMap k V ry + ny) = algebraMap k V (rx * ry) +
          (algebraMap k V rx * ny + nx * algebraMap k V ry + nx * ny) := by rw [map_mul]; ring
      rw [hmul, map_add, augLinear_algebraMap, augLinear_of_mem_nilradical hnil, add_zero]
      simp [augLinear_of_mem_nilradical hnx, augLinear_of_mem_nilradical hny]

/-- The underlying `k`-linear map of `aug k V` is `augLinear k V`. -/
theorem aug_def (k : Type u) (V : Type v) [Field k] [CommRing V] [Algebra k V]
    [Nontrivial V] [WeilAlgebra k V] : (aug k V : V →ₗ[k] k) = augLinear k V := by ext x; rfl

/-- Pointwise evaluation of `aug k V` agrees with `augLinear k V`. -/
theorem aug_apply {k : Type u} {V : Type v} [Field k] [CommRing V] [Algebra k V]
    [Nontrivial V] [WeilAlgebra k V] (x : V) : aug k V x = augLinear k V x := by rfl

/-- Applying `aug` to a scalar `algebraMap k V r` recovers `r`. -/
theorem aug_algebraMap {k : Type u} {V : Type v} [Field k] [CommRing V] [Algebra k V]
    [Nontrivial V] [WeilAlgebra k V] (r : k) : aug k V (algebraMap k V r) = r :=
  augLinear_algebraMap r

/-- Elements of `nilradical V` lie in the kernel of `aug`. -/
@[simp] theorem aug_of_mem_nilradical {k : Type u} {V : Type v} [Field k] [CommRing V]
    [Algebra k V] [Nontrivial V] [WeilAlgebra k V] {x : V} (hx : x ∈ nilradical V) :
    aug k V x = 0 := augLinear_of_mem_nilradical hx

/-- The ring-homomorphism kernel of `aug k V` equals `nilradical V`. -/
theorem ker_aug {k : Type u} {V : Type v} [Field k] [CommRing V] [Algebra k V]
    [Nontrivial V] [WeilAlgebra k V] : RingHom.ker (aug k V).toRingHom = nilradical V := by
  ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ aug_of_mem_nilradical hx⟩
  obtain ⟨r, n, hn, rfl⟩ := exists_scalar_add_nilradical (k := k) x
  have hr : r = 0 := by
    change aug k V (algebraMap k V r + n) = 0 at hx
    rwa [map_add, aug_algebraMap, aug_of_mem_nilradical hn, add_zero] at hx
  rwa [hr, map_zero, zero_add]

end WeilAlgebra

/-- Dual numbers over any commutative semiring `R` form an `R`-Weil algebra. -/
instance instWeilAlgebraDualNumber (R : Type u) [CommSemiring R] :
    WeilAlgebra R (DualNumber R) where
  finite := by
    classical
    refine ⟨⟨{(1 : DualNumber R), DualNumber.eps}, top_unique fun x _ ↦ ?_⟩⟩
    have hx : x = x.fst • (1 : DualNumber R) + x.snd • DualNumber.eps := by
      ext <;> simp [TrivSqZeroExt.fst_smul, TrivSqZeroExt.snd_smul]
    rw [hx]; exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  exists_isNilpotent_isCompl := by
    refine ⟨TrivSqZeroExt.kerIdeal R R, ⟨2, TrivSqZeroExt.kerIdeal_sq R R⟩, IsCompl.of_eq ?_ ?_⟩
    · rw [eq_bot_iff]; rintro x ⟨⟨r, rfl⟩, hxker⟩
      have hfst : r = 0 := by simpa [TrivSqZeroExt.kerIdeal, RingHom.mem_ker] using hxker
      rw [hfst, map_zero]; exact Submodule.zero_mem _
    · refine top_unique fun x _ ↦ ?_
      have hx : x = Algebra.linearMap R (DualNumber R) x.fst + TrivSqZeroExt.inr x.snd := by
        ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl]
      rw [hx]; exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨x.fst, rfl⟩)
        (Submodule.mem_sup_right ((TrivSqZeroExt.mem_kerIdeal_iff_inr R R _).mpr rfl))

/-- Truncated polynomial rings `R[X] / (X ^ n)` over a commutative ring form an `R`-Weil
algebra. -/
instance instWeilAlgebraPolynomialQuot (R : Type u) [CommRing R] (n : ℕ) :
    WeilAlgebra R (Polynomial R ⧸ Ideal.span {(Polynomial.X ^ n : Polynomial R)}) where
  finite := by
    classical
    let J : Ideal (Polynomial R) := Ideal.span {(Polynomial.X ^ n : Polynomial R)}
    let q : Polynomial R →+* Polynomial R ⧸ J := Ideal.Quotient.mk J
    refine ⟨⟨(Finset.range n).image (fun i ↦ q (Polynomial.X ^ i)), top_unique fun x _ ↦ ?_⟩⟩
    induction x using Quotient.inductionOn' with | _ p =>
    cases n with
    | zero =>
      have hp0 : q p = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (by simp [J, Submodule.mem_top])
      change q p ∈ _; rw [hp0]; exact Submodule.zero_mem _
    | succ m =>
      by_cases hone : (Polynomial.X ^ (m + 1) : Polynomial R) = 1
      · have hp0 : q p = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (by simp [J, hone, Submodule.mem_top])
        change q p ∈ _; rw [hp0]; exact Submodule.zero_mem _
      · let r : Polynomial R := p %ₘ (Polynomial.X ^ (m + 1))
        have hq : q p = q r := by
          symm; rw [Ideal.Quotient.eq]
          have hdiv := Polynomial.modByMonic_add_div p (Polynomial.X ^ (m + 1))
          have hsub : r - p = -(Polynomial.X ^ (m + 1) * (p /ₘ (Polynomial.X ^ (m + 1)))) := by
            dsimp only [r]; conv_lhs => rhs; rw [← hdiv]
            ring
          rw [hsub]; exact Submodule.neg_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl))
        have hdeg : r.natDegree < m + 1 := lt_of_lt_of_le
          (Polynomial.natDegree_modByMonic_lt p (Polynomial.monic_X_pow (m + 1)) hone)
          (Polynomial.natDegree_X_pow_le (m + 1))
        change q p ∈ _; rw [hq, Polynomial.as_sum_range_C_mul_X_pow' r hdeg, map_sum]
        refine Submodule.sum_mem _ fun i hi ↦ ?_
        have hC : q (Polynomial.C (r.coeff i)) = algebraMap R (Polynomial R ⧸ J) (r.coeff i) :=
          rfl
        rw [map_mul, hC, ← Algebra.smul_def]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_image_of_mem _ hi))
  exists_isNilpotent_isCompl := by
    let J : Ideal (Polynomial R) := Ideal.span {(Polynomial.X ^ n : Polynomial R)}
    let I : Ideal (Polynomial R ⧸ J) := Ideal.span {Ideal.Quotient.mk J Polynomial.X}
    refine ⟨I, ⟨n, ?_⟩, IsCompl.of_eq ?_ ?_⟩
    · rw [Ideal.span_singleton_pow, Ideal.zero_eq_bot, eq_bot_iff]; rintro x hx
      rcases Ideal.mem_span_singleton.mp hx with ⟨y, rfl⟩; rw [Submodule.mem_bot]
      have h0 : Ideal.Quotient.mk J Polynomial.X ^ n = 0 := by
        rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span rfl
      rw [h0, zero_mul]
    · rw [eq_bot_iff]; rintro x ⟨⟨r, rfl⟩, hxI⟩
      cases n with
      | zero =>
        have h1 : (1 : Polynomial R ⧸ J) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (by simp [J, Submodule.mem_top])
        rw [Submodule.mem_bot, ← mul_one (Algebra.linearMap R _ r), h1, mul_zero]
      | succ m =>
        rcases Ideal.mem_span_singleton.mp hxI with ⟨y, hy⟩
        induction y using Quotient.inductionOn' with | _ g =>
        change Ideal.Quotient.mk J (Polynomial.C r) =
          Ideal.Quotient.mk J Polynomial.X * Ideal.Quotient.mk J g at hy
        rw [← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton] at hy
        rcases hy with ⟨h, hh⟩; have heval := congrArg (Polynomial.eval 0) hh
        simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
          zero_mul, sub_zero, Polynomial.eval_pow, zero_pow (Nat.succ_ne_zero m)] at heval
        change Algebra.linearMap R (Polynomial R ⧸ J) r ∈ (⊥ : Submodule R _)
        rw [heval, map_zero]; exact Submodule.zero_mem _
    · refine top_unique fun x _ ↦ ?_
      induction x using Quotient.inductionOn' with | _ p =>
      let q : Polynomial R := (p - Polynomial.C (p.coeff 0)) /ₘ Polynomial.X
      have hdiv := Polynomial.modByMonic_add_div (p - Polynomial.C (p.coeff 0)) Polynomial.X
      rw [Polynomial.modByMonic_X, Polynomial.eval_sub, Polynomial.eval_C,
        ← Polynomial.coeff_zero_eq_eval_zero, sub_self, map_zero, zero_add] at hdiv
      have hq : Ideal.Quotient.mk J p = Algebra.linearMap R (Polynomial R ⧸ J) (p.coeff 0) +
          Ideal.Quotient.mk J Polynomial.X * Ideal.Quotient.mk J q := by
        change _ = Ideal.Quotient.mk J (Polynomial.C (p.coeff 0)) + _
        rw [← map_mul, ← map_add, ← eq_add_of_sub_eq' hdiv.symm]
      change Ideal.Quotient.mk J p ∈ _; rw [hq]
      exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨p.coeff 0, rfl⟩)
        (Submodule.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)))

/-- The split semisimple algebra `k × k` over a field `k` is not a `k`-Weil algebra. -/
theorem not_weilAlgebra_prod (k : Type u) [Field k] : ¬ WeilAlgebra k (k × k) := by
  intro h; obtain ⟨I, ⟨n, hn⟩, hc⟩ := h.exists_isNilpotent_isCompl
  have hIbot : I = ⊥ := eq_bot_iff.mpr fun x hx ↦ IsReduced.eq_zero x ⟨n, Ideal.mem_bot.mp <| by
    have hm : x ^ n ∈ I ^ n := Ideal.pow_mem_pow hx n; rwa [hn, Ideal.zero_eq_bot] at hm⟩
  rw [hIbot, Submodule.restrictScalars_bot] at hc
  have hmem : ((1 : k), (0 : k)) ∈ LinearMap.range (Algebra.linearMap k (k × k)) := by
    have htop : LinearMap.range (Algebra.linearMap k (k × k)) = ⊤ := by
      simpa using hc.codisjoint.eq_top
    rw [htop]
    exact Submodule.mem_top
  rcases hmem with ⟨r, hr⟩
  exact one_ne_zero ((congrArg Prod.fst hr).symm.trans (congrArg Prod.snd hr))

end WeilAlgebra

end Algebra
