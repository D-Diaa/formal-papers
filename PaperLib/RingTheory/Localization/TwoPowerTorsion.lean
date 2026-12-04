/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.Localization.InvertibleInt
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Torsion
public import TauCeti.Algebra.Module.Torsion.PrimaryComponent

import Mathlib.Tactic.TFAE
import TauCeti.GroupTheory.Torsion

/-!
# $p$-Power Torsion Groups, Cofibre Exact Sequences, and $\mathbb{Z}/2\mathbb{Z}$ Parity

This module bridges Mathlib's `IsAddPGroup` and `AddCommGroup.primaryComponent` and TauCeti's
`TauCeti.pPowerTorsion` to submonoid torsion (`Module.IsTorsion'`, `Submodule.torsion'`), proves
unconditional $n^2$-torsion of cofibres in `Function.Exact` sequences between
multiplication-by-$n$ endomorphisms together with $4$-torsion and $2$-power torsion specializations
at $n = 2$, derives vanishing and canonical additive equivalences upon inverting $n$ or localizing
away from $n$, and establishes $\mathbb{Z}/2\mathbb{Z}$ residue-class invariance under odd
multipliers and `Nat.divMaxPow`.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.AddCommGroup.addEquivOfSubsingletonExact`,
  `PaperLib.AddCommGroup.addEquivOfIsAddPGroupExact`,
  `PaperLib.AddCommGroup.addEquivOfExactZsmul`: canonical additive equivalences $H_1 \simeq_+ H_2$
  induced by exact sequences $K \to H_1 \to H_2 \to C$ with `Subsingleton` flanking groups, in
  particular when $K$ and $C$ are $n$-power torsion with $n$ acting invertibly (such as
  multiplication-by-$n$ cofibres).
* `PaperLib.IsLocalization.Away.addEquivOfIsAddPGroupExact`,
  `PaperLib.IsLocalization.Away.addEquivOfExactZsmul`: specializations over a localization $R$ of
  $\mathbb{Z}$ away from $n \in \mathbb{N}$ (in particular $\mathbb{Z}[1/2]$ at $n = 2$).

## Main results

* `PaperLib.Submodule.pPowerTorsion_nat_eq_torsion'`,
  `PaperLib.IsAddPGroup.iff_isTorsion'_powers`,
  `PaperLib.IsAddPGroup.iff_isTorsion'_int_powers`,
  `PaperLib.AddCommGroup.isAddPGroup_tfae`: identification of `TauCeti.pPowerTorsion` over
  $\mathbb{N}$ with `Submodule.torsion'` and the five-way `List.TFAE` equivalence between
  `IsAddPGroup`, `AddCommGroup.primaryComponent`, and `Module.IsTorsion'`.
* `PaperLib.AddCommGroup.isAddPGroup_primaryComponent`,
  `PaperLib.Submodule.isAddPGroup_pPowerTorsion`, `PaperLib.IsAddPGroup.to_submodule`,
  `PaperLib.IsAddPGroup.prod`, `PaperLib.isAddPGroup_congr`: permanence of `IsAddPGroup` under
  primary components, submodules, binary products, and additive equivalences.
* `PaperLib.AddCommGroup.zsmul_mem_range_of_exact`,
  `PaperLib.AddCommGroup.sq_zsmul_eq_zero_of_exact_zsmul`,
  `PaperLib.AddCommGroup.four_zsmul_eq_zero_of_exact_two_zsmul`,
  `PaperLib.AddCommGroup.isAddPGroup_of_exact_zsmul`,
  `PaperLib.AddCommGroup.isAddPGroup_two_of_exact_two_zsmul`: unconditional $n^2$-torsion and
  $4$-torsion of cofibres in exact sequences between scalar multiplications.
* `PaperLib.IsAddPGroup.eq_zero_of_isInvertibleInt`,
  `PaperLib.IsAddPGroup.subsingleton_of_isInvertibleInt`,
  `PaperLib.IsLocalization.Away.subsingleton_of_isAddPGroup`: vanishing of $n$-power torsion
  groups when $n$ acts invertibly or over a localization of $\mathbb{Z}$ away from $n$.
* `PaperLib.ZMod.intCast_mul_eq_self_of_odd`, `PaperLib.ZMod.intCast_two_mul_eq_self_iff`,
  `PaperLib.ZMod.intCast_divMaxPow_two_mul_eq_self`,
  `PaperLib.ZMod.intCast_natCast_mul_eq_self_of_even_imp_even`: parity and
  $\mathbb{Z}/2\mathbb{Z}$ residue-class invariance under odd multipliers and `Nat.divMaxPow`.

## References

* [M. F. Atiyah and I. G. Macdonald, *Introduction to Commutative Algebra*][atiyah-macdonald]
  (1969), Addison-Wesley Publishing Co, Ch. 3, MR242802.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Springer New York, NY, Ch. I, Sections 2--8; Ch.
  III, Sections 1--4, doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.
* [C. A. Weibel, *The K-book: an introduction to algebraic K-theory*][Weibel2013] (2013), Graduate
  Studies in Mathematics 145, Ch. II, Sections 2 & 8, ISBN 978-0-8218-9132-2.
-/

public section

open AddCommGroup (IsInvertibleInt isInvertibleInt_natCast_iff_bijective_nsmul)
open AddCommGroup.IsInvertibleInt (of_isLocalizationAway)

namespace PaperLib

section PrimaryComponentAndPGroup

/-- Additive monoid homomorphisms preserve membership in `AddCommMonoid.primaryComponent`. -/
theorem AddCommMonoid.mem_primaryComponent_map {T₁ T₂ F : Type*} [AddCommMonoid T₁]
    [AddCommMonoid T₂] [FunLike F T₁ T₂] [AddMonoidHomClass F T₁ T₂] {p : ℕ} {x : T₁}
    (hx : x ∈ AddCommMonoid.primaryComponent T₁ p) (f : F) :
    f x ∈ AddCommMonoid.primaryComponent T₂ p := by
  rcases AddCommMonoid.mem_primaryComponent.mp hx with ⟨m, hm⟩
  exact AddCommMonoid.mem_primaryComponent.mpr ⟨m, by rw [← map_nsmul, hm, map_zero]⟩

/-- Integer-scalar characterization of membership in `AddCommGroup.primaryComponent T p`. -/
theorem AddCommGroup.mem_primaryComponent_iff_zsmul {T : Type*} [AddCommGroup T] {p : ℕ}
    {x : T} :
    x ∈ AddCommGroup.primaryComponent T p ↔ ∃ m : ℕ, ((p : ℤ) ^ m) • x = 0 := by
  rw [AddCommGroup.mem_primaryComponent]
  exact exists_congr fun m ↦ by rw [← Nat.cast_pow, natCast_zsmul]

/-- Additive monoid homomorphisms preserve membership in `AddCommGroup.primaryComponent`. -/
theorem AddCommGroup.mem_primaryComponent_map {T₁ T₂ F : Type*} [AddCommGroup T₁]
    [AddCommGroup T₂] [FunLike F T₁ T₂] [AddMonoidHomClass F T₁ T₂] {p : ℕ} {x : T₁}
    (hx : x ∈ AddCommGroup.primaryComponent T₁ p) (f : F) :
    f x ∈ AddCommGroup.primaryComponent T₂ p := by
  rcases AddCommGroup.mem_primaryComponent.mp hx with ⟨m, hm⟩
  exact AddCommGroup.mem_primaryComponent.mpr ⟨m, by rw [← map_nsmul, hm, map_zero]⟩

/-- Over $\mathbb{N}$, `TauCeti.pPowerTorsion` coincides with Mathlib's `Submodule.torsion'` for
the multiplicative submonoid of powers of $p$. -/
theorem Submodule.pPowerTorsion_nat_eq_torsion' (p : ℕ) (T : Type*) [AddCommMonoid T] :
    TauCeti.pPowerTorsion p ℕ T = Submodule.torsion' ℕ T (Submonoid.powers p) := by
  ext x
  simp [TauCeti.mem_pPowerTorsion_iff, Submodule.mem_torsion'_iff, Submonoid.mem_powers_iff]

/-- An additive commutative group $T$ satisfies `IsAddPGroup p T` if and only if $T$ is torsion
for $\{p^m \mid m \in \mathbb{N}\} \subseteq \mathbb{N}$ (`Module.IsTorsion'`). -/
theorem IsAddPGroup.iff_isTorsion'_powers {p : ℕ} {T : Type*} [AddCommGroup T] :
    IsAddPGroup p T ↔ Module.IsTorsion' T (Submonoid.powers p) :=
  (Submodule.isTorsion'_powers_iff p).symm

/-- An additive commutative group $T$ satisfies `IsAddPGroup p T` if and only if $T$ is torsion
for $\{(p : \mathbb{Z})^m \mid m \in \mathbb{N}\} \subseteq \mathbb{Z}$ (`Module.IsTorsion'`). -/
theorem IsAddPGroup.iff_isTorsion'_int_powers {p : ℕ} {T : Type*} [AddCommGroup T] :
    IsAddPGroup p T ↔ Module.IsTorsion' T (Submonoid.powers (p : ℤ)) := by
  rw [Submodule.isTorsion'_powers_iff, isAddPGroup_iff_pow_nsmul_eq_zero]
  exact forall_congr' fun x ↦ exists_congr fun m ↦ by rw [← Nat.cast_pow, natCast_zsmul]

/-- For any additive commutative group $T$ and $p \in \mathbb{N}$, the following five conditions
are equivalent:
1. $T$ satisfies `IsAddPGroup p T`;
2. every element $x \in T$ belongs to `AddCommGroup.primaryComponent T p`;
3. `AddCommGroup.primaryComponent T p` equals $\top$;
4. $T$ is torsion for $\{p^m \mid m \in \mathbb{N}\} \subseteq \mathbb{N}$ (`Module.IsTorsion'`);
5. $T$ is torsion for $\{(p : \mathbb{Z})^m \mid m \in \mathbb{N}\} \subseteq \mathbb{Z}$
   (`Module.IsTorsion'`). -/
theorem AddCommGroup.isAddPGroup_tfae (p : ℕ) (T : Type*) [AddCommGroup T] :
    [IsAddPGroup p T, ∀ x : T, x ∈ AddCommGroup.primaryComponent T p,
      AddCommGroup.primaryComponent T p = ⊤,
      Module.IsTorsion' T (Submonoid.powers p),
      Module.IsTorsion' T (Submonoid.powers (p : ℤ))].TFAE := by
  tfae_have 1 ↔ 2 := Iff.rfl
  tfae_have 1 ↔ 3 := TauCeti.isAddPGroup_iff_primaryComponent_eq_top
  tfae_have 1 ↔ 4 := IsAddPGroup.iff_isTorsion'_powers
  tfae_have 1 ↔ 5 := IsAddPGroup.iff_isTorsion'_int_powers
  tfae_finish

/-- The primary component `AddCommGroup.primaryComponent T p` of any additive commutative group $T$
satisfies `IsAddPGroup p`. -/
theorem AddCommGroup.isAddPGroup_primaryComponent (p : ℕ) (T : Type*) [AddCommGroup T] :
    IsAddPGroup p (AddCommGroup.primaryComponent T p) := by
  rintro ⟨x, m, hm⟩
  exact ⟨m, Subtype.ext hm⟩

/-- The $p$-power torsion submodule `TauCeti.pPowerTorsion p R T` of any $R$-module $T$ over a
ring $R$ satisfies `IsAddPGroup p`. -/
theorem Submodule.isAddPGroup_pPowerTorsion (p : ℕ) (R T : Type*) [Ring R] [AddCommGroup T]
    [Module R T] : IsAddPGroup p (TauCeti.pPowerTorsion p R T) := by
  rintro ⟨x, hx⟩
  rcases TauCeti.mem_pPowerTorsion_iff.mp hx with ⟨m, hm⟩
  exact ⟨m, Subtype.ext hm⟩

/-- Every $R$-submodule of an `IsAddPGroup p` module over a ring $R$ satisfies `IsAddPGroup p`. -/
theorem IsAddPGroup.to_submodule {p : ℕ} {R T : Type*} [Ring R] [AddCommGroup T] [Module R T]
    (hT : IsAddPGroup p T) (N : Submodule R T) : IsAddPGroup p N := by
  rintro ⟨x, _⟩
  rcases hT x with ⟨m, hm⟩
  exact ⟨m, Subtype.ext hm⟩

/-- The binary direct product of two `IsAddPGroup p` additive groups satisfies `IsAddPGroup p`. -/
theorem IsAddPGroup.prod {p : ℕ} {T₁ T₂ : Type*} [AddGroup T₁] [AddGroup T₂]
    (h₁ : IsAddPGroup p T₁) (h₂ : IsAddPGroup p T₂) : IsAddPGroup p (T₁ × T₂) := by
  rintro ⟨x₁, x₂⟩
  rcases h₁ x₁ with ⟨m₁, hm₁⟩
  rcases h₂ x₂ with ⟨m₂, hm₂⟩
  have h1 : p ^ (m₁ + m₂) • x₁ = 0 := by rw [Nat.add_comm, pow_add, mul_smul, hm₁, smul_zero]
  have h2 : p ^ (m₁ + m₂) • x₂ = 0 := by rw [pow_add, mul_smul, hm₂, smul_zero]
  exact ⟨m₁ + m₂, Prod.ext h1 h2⟩

/-- Satisfying `IsAddPGroup p` is invariant under additive group isomorphisms $T_1 \simeq_+ T_2$. -/
theorem isAddPGroup_congr {p : ℕ} {T₁ T₂ : Type*} [AddGroup T₁] [AddGroup T₂]
    (e : T₁ ≃+ T₂) : IsAddPGroup p T₁ ↔ IsAddPGroup p T₂ :=
  ⟨fun h ↦ h.of_equiv e, fun h ↦ h.of_equiv e.symm⟩

/-- Any additive group $C$ annihilated uniformly by $p^m$ for a fixed $m \in \mathbb{N}$ satisfies
`IsAddPGroup p C`. -/
theorem isAddPGroup_of_pow_nsmul_eq_zero {p m : ℕ} {C : Type*} [AddGroup C]
    (h : ∀ c : C, (p ^ m) • c = 0) : IsAddPGroup p C :=
  fun c ↦ ⟨m, h c⟩

/-- Any additive group $C$ annihilated uniformly by $(p : \mathbb{Z})^m$ for a fixed
$m \in \mathbb{N}$ satisfies `IsAddPGroup p C`. -/
theorem isAddPGroup_of_pow_zsmul_eq_zero {p m : ℕ} {C : Type*} [AddGroup C]
    (h : ∀ c : C, ((p : ℤ) ^ m) • c = 0) : IsAddPGroup p C :=
  isAddPGroup_of_pow_nsmul_eq_zero fun c ↦ by rw [← natCast_zsmul, Nat.cast_pow]; exact h c

/-- Any additive group $C$ annihilated by $(4 : \mathbb{N})$ satisfies `IsAddPGroup 2 C`. -/
theorem isAddPGroup_two_of_four_nsmul_eq_zero {C : Type*} [AddGroup C]
    (h : ∀ c : C, (4 : ℕ) • c = 0) : IsAddPGroup 2 C :=
  isAddPGroup_of_pow_nsmul_eq_zero (p := 2) (m := 2) h

/-- Any additive group $C$ annihilated by $(4 : \mathbb{Z})$ satisfies `IsAddPGroup 2 C`. -/
theorem isAddPGroup_two_of_four_zsmul_eq_zero {C : Type*} [AddGroup C]
    (h : ∀ c : C, (4 : ℤ) • c = 0) : IsAddPGroup 2 C :=
  isAddPGroup_of_pow_zsmul_eq_zero (p := 2) (m := 2) h

-- Positive and negative non-vacuity witnesses on `ZMod 2` and `ℤ`.
example : (1 : ZMod 2) ∈ AddCommGroup.primaryComponent (ZMod 2) 2 :=
  ⟨1, by decide⟩

example : (1 : ℤ) ∉ AddCommGroup.primaryComponent ℤ 2 := by
  rintro ⟨m, hm⟩
  rw [nsmul_eq_mul, mul_one] at hm
  have hpos : (0 : ℤ) < (2 ^ m : ℕ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by positivity))
  omega

example : IsAddPGroup 2 (ZMod 2) :=
  ZModModule.isAddPGroup 2 (ZMod 2)

example : ¬ IsAddPGroup 2 ℤ := by
  intro h
  rcases h 1 with ⟨m, hm⟩
  rw [nsmul_eq_mul, mul_one] at hm
  have hpos : (0 : ℤ) < (2 ^ m : ℕ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by positivity))
  omega

end PrimaryComponentAndPGroup

section GeneralCofibre

variable {H₁ C H₂ : Type*} [AddCommGroup H₁] [AddCommGroup C] [AddCommGroup H₂]
  {j : H₁ →+ C} {δ : C →+ H₂}

/-- Given additive group homomorphisms $H_1 \xrightarrow{j} C \xrightarrow{\delta} H_2$ that are
exact at $C$ (`Function.Exact`) and an integer $n \in \mathbb{Z}$ with $n \bullet \delta(c) = 0$
for all $c \in C$, every element $c \in C$ satisfies $n \bullet c \in \mathrm{im}(j)$. -/
theorem AddCommGroup.zsmul_mem_range_of_exact (hexact : Function.Exact j δ)
    {n : ℤ} (hδ : ∀ c : C, n • δ c = 0) (c : C) : n • c ∈ j.range :=
  (hexact (n • c)).mp (by rw [map_zsmul]; exact hδ c)

/-- Given additive group homomorphisms $H_1 \xrightarrow{j} C \xrightarrow{\delta} H_2$ that are
exact at $C$ (`Function.Exact`) and a natural number $n \in \mathbb{N}$ with
$n \bullet \delta(c) = 0$ for all $c \in C$, every element $c \in C$ satisfies
$n \bullet c \in \mathrm{im}(j)$. -/
theorem AddCommGroup.nsmul_mem_range_of_exact (hexact : Function.Exact j δ)
    {n : ℕ} (hδ : ∀ c : C, n • δ c = 0) (c : C) : n • c ∈ j.range := by
  rw [← natCast_zsmul]
  exact AddCommGroup.zsmul_mem_range_of_exact hexact (fun x ↦ by rw [natCast_zsmul]; exact hδ x) c

/-- Given additive group homomorphisms $H_1 \xrightarrow{j} C \xrightarrow{\delta} H_2$ and an
integer $n \in \mathbb{Z}$ such that $H_1 \xrightarrow{\cdot n} H_1 \xrightarrow{j} C$ is exact at
$H_1$, $H_1 \xrightarrow{j} C \xrightarrow{\delta} H_2$ is exact at $C$, and
$n \bullet \delta(c) = 0$ for all $c \in C$, every element $c \in C$ satisfies
$(n^2 : \mathbb{Z}) \bullet c = 0$. -/
theorem AddCommGroup.sq_zsmul_eq_zero_of_exact_zsmul_of_map_eq_zero {n : ℤ}
    (hexact₁ : Function.Exact (n • ·) j) (hexact₂ : Function.Exact j δ)
    (hδ : ∀ c : C, n • δ c = 0) (c : C) : (n ^ 2) • c = 0 := by
  rcases AddCommGroup.zsmul_mem_range_of_exact hexact₂ hδ c with ⟨x, hx⟩
  rw [sq, mul_smul, ← hx, ← map_zsmul]
  exact (hexact₁ (n • x)).mpr ⟨x, rfl⟩

/-- In an exact sequence $H_1 \xrightarrow{\cdot n} H_1 \xrightarrow{j} C \xrightarrow{\delta} H_2
\xrightarrow{\cdot n} H_2$ of additive commutative groups (`Function.Exact`) for $n \in \mathbb{Z}$,
every element $c \in C$ satisfies $(n^2 : \mathbb{Z}) \bullet c = 0$. -/
theorem AddCommGroup.sq_zsmul_eq_zero_of_exact_zsmul {n : ℤ}
    (hexact₁ : Function.Exact (n • ·) j) (hexact₂ : Function.Exact j δ)
    (hexact₃ : Function.Exact δ (n • ·)) (c : C) : (n ^ 2) • c = 0 :=
  AddCommGroup.sq_zsmul_eq_zero_of_exact_zsmul_of_map_eq_zero hexact₁ hexact₂
    (fun x ↦ (hexact₃ (δ x)).mpr ⟨x, rfl⟩) c

/-- Given additive group homomorphisms $H_1 \xrightarrow{j} C \xrightarrow{\delta} H_2$ and a
natural number $n \in \mathbb{N}$ such that $H_1 \xrightarrow{\cdot n} H_1 \xrightarrow{j} C$ is
exact at $H_1$, $H_1 \xrightarrow{j} C \xrightarrow{\delta} H_2$ is exact at $C$, and
$n \bullet \delta(c) = 0$ for all $c \in C$, every element $c \in C$ satisfies
$(n^2 : \mathbb{N}) \bullet c = 0$. -/
theorem AddCommGroup.sq_nsmul_eq_zero_of_exact_nsmul_of_map_eq_zero {n : ℕ}
    (hexact₁ : Function.Exact (n • ·) j) (hexact₂ : Function.Exact j δ)
    (hδ : ∀ c : C, n • δ c = 0) (c : C) : (n ^ 2) • c = 0 := by
  have hexact₁' : Function.Exact ((n : ℤ) • ·) j := by simpa only [natCast_zsmul] using hexact₁
  have hδ' : ∀ x : C, (n : ℤ) • δ x = 0 := fun x ↦ by rw [natCast_zsmul]; exact hδ x
  have h := AddCommGroup.sq_zsmul_eq_zero_of_exact_zsmul_of_map_eq_zero hexact₁' hexact₂ hδ' c
  rwa [← Nat.cast_pow, natCast_zsmul] at h

/-- In an exact sequence $H_1 \xrightarrow{\cdot n} H_1 \xrightarrow{j} C \xrightarrow{\delta} H_2
\xrightarrow{\cdot n} H_2$ of additive commutative groups (`Function.Exact`) for $n \in \mathbb{N}$,
every element $c \in C$ satisfies $(n^2 : \mathbb{N}) \bullet c = 0$. -/
theorem AddCommGroup.sq_nsmul_eq_zero_of_exact_nsmul {n : ℕ}
    (hexact₁ : Function.Exact (n • ·) j) (hexact₂ : Function.Exact j δ)
    (hexact₃ : Function.Exact δ (n • ·)) (c : C) : (n ^ 2) • c = 0 :=
  AddCommGroup.sq_nsmul_eq_zero_of_exact_nsmul_of_map_eq_zero hexact₁ hexact₂
    (fun x ↦ (hexact₃ (δ x)).mpr ⟨x, rfl⟩) c

/-- Given $n \in \mathbb{N}$ and exact $H_1 \xrightarrow{\cdot n} H_1 \xrightarrow{j} C
\xrightarrow{\delta} H_2$ with $(n : \mathbb{Z}) \bullet \delta(c) = 0$ for all $c \in C$,
the group $C$ satisfies `IsAddPGroup n C`. -/
theorem AddCommGroup.isAddPGroup_of_exact_zsmul_of_map_eq_zero {n : ℕ}
    (hexact₁ : Function.Exact ((n : ℤ) • ·) j) (hexact₂ : Function.Exact j δ)
    (hδ : ∀ c : C, (n : ℤ) • δ c = 0) : IsAddPGroup n C :=
  isAddPGroup_of_pow_zsmul_eq_zero
    (AddCommGroup.sq_zsmul_eq_zero_of_exact_zsmul_of_map_eq_zero hexact₁ hexact₂ hδ)

/-- In an exact sequence $H_1 \xrightarrow{\cdot n} H_1 \xrightarrow{j} C \xrightarrow{\delta} H_2
\xrightarrow{\cdot n} H_2$ for $n \in \mathbb{N}$, the group $C$ satisfies `IsAddPGroup n C`. -/
theorem AddCommGroup.isAddPGroup_of_exact_zsmul {n : ℕ}
    (hexact₁ : Function.Exact ((n : ℤ) • ·) j) (hexact₂ : Function.Exact j δ)
    (hexact₃ : Function.Exact δ ((n : ℤ) • ·)) : IsAddPGroup n C :=
  isAddPGroup_of_pow_zsmul_eq_zero
    (AddCommGroup.sq_zsmul_eq_zero_of_exact_zsmul hexact₁ hexact₂ hexact₃)

/-- Given $n \in \mathbb{N}$ and exact $H_1 \xrightarrow{\cdot n} H_1 \xrightarrow{j} C
\xrightarrow{\delta} H_2$ with $n \bullet \delta(c) = 0$ for all $c \in C$, the group $C$
satisfies `IsAddPGroup n C`. -/
theorem AddCommGroup.isAddPGroup_of_exact_nsmul_of_map_eq_zero {n : ℕ}
    (hexact₁ : Function.Exact (n • ·) j) (hexact₂ : Function.Exact j δ)
    (hδ : ∀ c : C, n • δ c = 0) : IsAddPGroup n C :=
  isAddPGroup_of_pow_nsmul_eq_zero
    (AddCommGroup.sq_nsmul_eq_zero_of_exact_nsmul_of_map_eq_zero hexact₁ hexact₂ hδ)

/-- In an exact sequence $H_1 \xrightarrow{\cdot n} H_1 \xrightarrow{j} C \xrightarrow{\delta} H_2
\xrightarrow{\cdot n} H_2$ for $n \in \mathbb{N}$ in $\mathbb{N}$-scalar notation, the group $C$
satisfies `IsAddPGroup n C`. -/
theorem AddCommGroup.isAddPGroup_of_exact_nsmul {n : ℕ}
    (hexact₁ : Function.Exact (n • ·) j) (hexact₂ : Function.Exact j δ)
    (hexact₃ : Function.Exact δ (n • ·)) : IsAddPGroup n C :=
  isAddPGroup_of_pow_nsmul_eq_zero
    (AddCommGroup.sq_nsmul_eq_zero_of_exact_nsmul hexact₁ hexact₂ hexact₃)

/-- Given additive group homomorphisms $H_1 \xrightarrow{j} C \xrightarrow{\delta} H_2$ that are
exact at $C$ (`Function.Exact`) with $(2 : \mathbb{Z}) \bullet \delta(c) = 0$ for all $c \in C$,
every $c \in C$ satisfies $(2 : \mathbb{Z}) \bullet c \in \mathrm{im}(j)$. -/
theorem AddCommGroup.two_zsmul_mem_range_of_exact (hexact : Function.Exact j δ)
    (hδ : ∀ c : C, (2 : ℤ) • δ c = 0) (c : C) : (2 : ℤ) • c ∈ j.range :=
  AddCommGroup.zsmul_mem_range_of_exact hexact hδ c

/-- Given additive group homomorphisms $H_1 \xrightarrow{j} C \xrightarrow{\delta} H_2$ such that
$H_1 \xrightarrow{\cdot 2} H_1 \xrightarrow{j} C$ is exact at $H_1$, $H_1 \xrightarrow{j} C
\xrightarrow{\delta} H_2$ is exact at $C$, and $(2 : \mathbb{Z}) \bullet \delta(c) = 0$ for all
$c \in C$, every element $c \in C$ satisfies $(4 : \mathbb{Z}) \bullet c = 0$. -/
theorem AddCommGroup.four_zsmul_eq_zero_of_exact_two_zsmul_of_map_eq_zero
    (hexact₁ : Function.Exact ((2 : ℤ) • ·) j) (hexact₂ : Function.Exact j δ)
    (hδ : ∀ c : C, (2 : ℤ) • δ c = 0) (c : C) : (4 : ℤ) • c = 0 := by
  simpa only [show (4 : ℤ) = (2 : ℤ) ^ 2 by decide] using
    AddCommGroup.sq_zsmul_eq_zero_of_exact_zsmul_of_map_eq_zero hexact₁ hexact₂ hδ c

/-- Given additive group homomorphisms $H_1 \xrightarrow{j} C \xrightarrow{\delta} H_2$ such that
$H_1 \xrightarrow{\cdot 2} H_1 \xrightarrow{j} C$ is exact at $H_1$, $H_1 \xrightarrow{j} C
\xrightarrow{\delta} H_2$ is exact at $C$, and $(2 : \mathbb{Z}) \bullet \delta(c) = 0$ for all
$c \in C$, every element $c \in C$ satisfies $(4 : \mathbb{N}) \bullet c = 0$. -/
theorem AddCommGroup.four_nsmul_eq_zero_of_exact_two_zsmul_of_map_eq_zero
    (hexact₁ : Function.Exact ((2 : ℤ) • ·) j) (hexact₂ : Function.Exact j δ)
    (hδ : ∀ c : C, (2 : ℤ) • δ c = 0) (c : C) : (4 : ℕ) • c = 0 := by
  rw [← natCast_zsmul]
  exact AddCommGroup.four_zsmul_eq_zero_of_exact_two_zsmul_of_map_eq_zero hexact₁ hexact₂ hδ c

/-- Given additive group homomorphisms $H_1 \xrightarrow{j} C \xrightarrow{\delta} H_2$ such that
$H_1 \xrightarrow{\cdot 2} H_1 \xrightarrow{j} C$ is exact at $H_1$, $H_1 \xrightarrow{j} C
\xrightarrow{\delta} H_2$ is exact at $C$, and $(2 : \mathbb{Z}) \bullet \delta(c) = 0$ for all
$c \in C$, the group $C$ satisfies `IsAddPGroup 2 C`. -/
theorem AddCommGroup.isAddPGroup_two_of_exact_two_zsmul_of_map_eq_zero
    (hexact₁ : Function.Exact ((2 : ℤ) • ·) j) (hexact₂ : Function.Exact j δ)
    (hδ : ∀ c : C, (2 : ℤ) • δ c = 0) : IsAddPGroup 2 C :=
  AddCommGroup.isAddPGroup_of_exact_zsmul_of_map_eq_zero (n := 2) hexact₁ hexact₂ hδ

/-- In an exact sequence $H_1 \xrightarrow{\cdot 2} H_1 \xrightarrow{j} C \xrightarrow{\delta} H_2
\xrightarrow{\cdot 2} H_2$ of additive commutative groups (`Function.Exact`), every element
$c \in C$ satisfies $(4 : \mathbb{Z}) \bullet c = 0$. -/
theorem AddCommGroup.four_zsmul_eq_zero_of_exact_two_zsmul
    (hexact₁ : Function.Exact ((2 : ℤ) • ·) j) (hexact₂ : Function.Exact j δ)
    (hexact₃ : Function.Exact δ ((2 : ℤ) • ·)) (c : C) : (4 : ℤ) • c = 0 := by
  simpa only [show (4 : ℤ) = (2 : ℤ) ^ 2 by decide] using
    AddCommGroup.sq_zsmul_eq_zero_of_exact_zsmul hexact₁ hexact₂ hexact₃ c

/-- In an exact sequence $H_1 \xrightarrow{\cdot 2} H_1 \xrightarrow{j} C \xrightarrow{\delta} H_2
\xrightarrow{\cdot 2} H_2$ of additive commutative groups (`Function.Exact`), every element
$c \in C$ satisfies $(4 : \mathbb{N}) \bullet c = 0$. -/
theorem AddCommGroup.four_nsmul_eq_zero_of_exact_two_zsmul
    (hexact₁ : Function.Exact ((2 : ℤ) • ·) j) (hexact₂ : Function.Exact j δ)
    (hexact₃ : Function.Exact δ ((2 : ℤ) • ·)) (c : C) : (4 : ℕ) • c = 0 := by
  rw [← natCast_zsmul]
  exact AddCommGroup.four_zsmul_eq_zero_of_exact_two_zsmul hexact₁ hexact₂ hexact₃ c

/-- Any additive commutative group $C$ fitting into an exact sequence
$H_1 \xrightarrow{\cdot 2} H_1 \xrightarrow{j} C \xrightarrow{\delta} H_2 \xrightarrow{\cdot 2} H_2$
between multiplication-by-$2$ maps (`Function.Exact`) satisfies `IsAddPGroup 2 C`. -/
theorem AddCommGroup.isAddPGroup_two_of_exact_two_zsmul
    (hexact₁ : Function.Exact ((2 : ℤ) • ·) j) (hexact₂ : Function.Exact j δ)
    (hexact₃ : Function.Exact δ ((2 : ℤ) • ·)) : IsAddPGroup 2 C :=
  AddCommGroup.isAddPGroup_of_exact_zsmul (n := 2) hexact₁ hexact₂ hexact₃

end GeneralCofibre

section InvertibleVanishing

/-- If $T$ satisfies `IsAddPGroup n T` and $(n : \mathbb{Z})$ acts invertibly on $T$
(`AddCommGroup.IsInvertibleInt`), then every element $x \in T$ is zero. -/
theorem IsAddPGroup.eq_zero_of_isInvertibleInt {n : ℕ} {T : Type*} [AddCommGroup T]
    (htors : IsAddPGroup n T) (hinv : IsInvertibleInt T (n : ℤ)) (x : T) : x = 0 := by
  rcases htors x with ⟨m, hm⟩
  have hpow : IsInvertibleInt T ((n ^ m : ℕ) : ℤ) := by
    rw [Nat.cast_pow]
    exact hinv.pow m
  exact (isInvertibleInt_natCast_iff_bijective_nsmul.mp hpow).injective (by simpa using hm)

/-- Every additive commutative group $T$ satisfying `IsAddPGroup n T` on which $(n : \mathbb{Z})$
acts invertibly (`AddCommGroup.IsInvertibleInt`) is a `Subsingleton`. -/
theorem IsAddPGroup.subsingleton_of_isInvertibleInt {n : ℕ} {T : Type*} [AddCommGroup T]
    (htors : IsAddPGroup n T) (hinv : IsInvertibleInt T (n : ℤ)) : Subsingleton T :=
  ⟨fun x y ↦ by
    rw [IsAddPGroup.eq_zero_of_isInvertibleInt htors hinv x,
      IsAddPGroup.eq_zero_of_isInvertibleInt htors hinv y]⟩

end InvertibleVanishing

section ExactAddEquiv

variable {K H₁ H₂ C : Type*} [AddCommGroup K] [AddCommGroup H₁] [AddCommGroup H₂] [AddCommGroup C]
  {i : K →+ H₁} {q : H₂ →+ C}

/-- Given an exact sequence $K \xrightarrow{i} H_1 \xrightarrow{f} H_2 \xrightarrow{q} C$ of
additive commutative groups (`Function.Exact`) in which $K$ and $C$ satisfy `IsAddPGroup n` and
$(n : \mathbb{Z})$ acts invertibly on $K$ and $C$, $f$ is bijective. -/
theorem AddCommGroup.bijective_of_isAddPGroup_exact {n : ℕ} (f : H₁ →+ H₂)
    (hexact₁ : Function.Exact i f) (hexact₂ : Function.Exact f q)
    (hK_tors : IsAddPGroup n K) (hK_inv : IsInvertibleInt K (n : ℤ))
    (hC_tors : IsAddPGroup n C) (hC_inv : IsInvertibleInt C (n : ℤ)) :
    Function.Bijective f :=
  ⟨(AddMonoidHom.ker_eq_bot_iff f).mp (by
    ext x
    rw [AddMonoidHom.mem_ker, hexact₁ x, AddSubgroup.mem_bot]
    exact ⟨fun ⟨k, hk⟩ ↦ by
      rw [← hk, IsAddPGroup.eq_zero_of_isInvertibleInt hK_tors hK_inv k, map_zero],
      fun hx ↦ hx ▸ ⟨0, map_zero i⟩⟩),
   fun y ↦ (hexact₂ y).mp (IsAddPGroup.eq_zero_of_isInvertibleInt hC_tors hC_inv (q y))⟩

/-- Given an exact sequence $K \xrightarrow{i} H_1 \xrightarrow{f} H_2 \xrightarrow{q} C$ of
additive commutative groups (`Function.Exact`) in which $K$ and $C$ satisfy `IsAddPGroup n` and
$(n : \mathbb{Z})$ acts invertibly on $K$ and $C$, $f$ induces a canonical additive isomorphism
$H_1 \simeq_+ H_2$. -/
noncomputable def AddCommGroup.addEquivOfIsAddPGroupExact {n : ℕ} (f : H₁ →+ H₂)
    (hexact₁ : Function.Exact i f) (hexact₂ : Function.Exact f q)
    (hK_tors : IsAddPGroup n K) (hK_inv : IsInvertibleInt K (n : ℤ))
    (hC_tors : IsAddPGroup n C) (hC_inv : IsInvertibleInt C (n : ℤ)) : H₁ ≃+ H₂ :=
  AddEquiv.ofBijective f
    (AddCommGroup.bijective_of_isAddPGroup_exact f hexact₁ hexact₂ hK_tors hK_inv hC_tors hC_inv)

/-- Applying `PaperLib.AddCommGroup.addEquivOfIsAddPGroupExact` to $x \in H_1$ evaluates $f(x)$. -/
@[simp, grind =]
theorem AddCommGroup.addEquivOfIsAddPGroupExact_apply {n : ℕ} (f : H₁ →+ H₂)
    (hexact₁ : Function.Exact i f) (hexact₂ : Function.Exact f q)
    (hK_tors : IsAddPGroup n K) (hK_inv : IsInvertibleInt K (n : ℤ))
    (hC_tors : IsAddPGroup n C) (hC_inv : IsInvertibleInt C (n : ℤ)) (x : H₁) :
    AddCommGroup.addEquivOfIsAddPGroupExact f hexact₁ hexact₂ hK_tors hK_inv hC_tors hC_inv x =
      f x :=
  (rfl)

/-- Applying the inverse of `PaperLib.AddCommGroup.addEquivOfIsAddPGroupExact` to $f(x)$ recovers
$x$. -/
@[simp, grind =]
theorem AddCommGroup.addEquivOfIsAddPGroupExact_symm_apply {n : ℕ} (f : H₁ →+ H₂)
    (hexact₁ : Function.Exact i f) (hexact₂ : Function.Exact f q)
    (hK_tors : IsAddPGroup n K) (hK_inv : IsInvertibleInt K (n : ℤ))
    (hC_tors : IsAddPGroup n C) (hC_inv : IsInvertibleInt C (n : ℤ)) (x : H₁) :
    (AddCommGroup.addEquivOfIsAddPGroupExact f hexact₁ hexact₂
      hK_tors hK_inv hC_tors hC_inv).symm (f x) = x :=
  (AddCommGroup.addEquivOfIsAddPGroupExact f hexact₁ hexact₂
    hK_tors hK_inv hC_tors hC_inv).symm_apply_apply x

/-- Applying $f$ to the inverse of `PaperLib.AddCommGroup.addEquivOfIsAddPGroupExact` at
$y \in H_2$ recovers $y$. -/
@[simp, grind =]
theorem AddCommGroup.apply_addEquivOfIsAddPGroupExact_symm {n : ℕ} (f : H₁ →+ H₂)
    (hexact₁ : Function.Exact i f) (hexact₂ : Function.Exact f q)
    (hK_tors : IsAddPGroup n K) (hK_inv : IsInvertibleInt K (n : ℤ))
    (hC_tors : IsAddPGroup n C) (hC_inv : IsInvertibleInt C (n : ℤ)) (y : H₂) :
    f ((AddCommGroup.addEquivOfIsAddPGroupExact f hexact₁ hexact₂
      hK_tors hK_inv hC_tors hC_inv).symm y) = y :=
  (AddCommGroup.addEquivOfIsAddPGroupExact f hexact₁ hexact₂
    hK_tors hK_inv hC_tors hC_inv).apply_symm_apply y

end ExactAddEquiv

section ExactZsmulAddEquiv

variable {A₁ A₂ B₁ B₂ K H₁ H₂ C : Type*}
  [AddCommGroup A₁] [AddCommGroup A₂] [AddCommGroup B₁] [AddCommGroup B₂]
  [AddCommGroup K] [AddCommGroup H₁] [AddCommGroup H₂] [AddCommGroup C]
  {i : K →+ H₁} {q : H₂ →+ C} {jK : A₁ →+ K} {δK : K →+ A₂} {jC : B₁ →+ C} {δC : C →+ B₂}

/-- Given an exact sequence $K \xrightarrow{i} H_1 \xrightarrow{f} H_2 \xrightarrow{q} C$ whose
flanking groups $K$ and $C$ fit into exact sequences between multiplication-by-$n$ maps
(`Function.Exact`) for $n \in \mathbb{N}$, if $(n : \mathbb{Z})$ acts invertibly on $K$ and $C$,
then $f$ induces a canonical additive isomorphism $H_1 \simeq_+ H_2$. -/
noncomputable def AddCommGroup.addEquivOfExactZsmul {n : ℕ} (f : H₁ →+ H₂)
    (hexact₁ : Function.Exact i f) (hexact₂ : Function.Exact f q)
    (hexK₁ : Function.Exact ((n : ℤ) • ·) jK) (hexK₂ : Function.Exact jK δK)
    (hexK₃ : Function.Exact δK ((n : ℤ) • ·))
    (hexC₁ : Function.Exact ((n : ℤ) • ·) jC) (hexC₂ : Function.Exact jC δC)
    (hexC₃ : Function.Exact δC ((n : ℤ) • ·))
    (hK_inv : IsInvertibleInt K (n : ℤ)) (hC_inv : IsInvertibleInt C (n : ℤ)) : H₁ ≃+ H₂ :=
  AddCommGroup.addEquivOfIsAddPGroupExact f hexact₁ hexact₂
    (AddCommGroup.isAddPGroup_of_exact_zsmul hexK₁ hexK₂ hexK₃) hK_inv
    (AddCommGroup.isAddPGroup_of_exact_zsmul hexC₁ hexC₂ hexC₃) hC_inv

/-- Applying `PaperLib.AddCommGroup.addEquivOfExactZsmul` to $x \in H_1$ evaluates $f(x)$. -/
@[simp, grind =]
theorem AddCommGroup.addEquivOfExactZsmul_apply {n : ℕ} (f : H₁ →+ H₂)
    (hexact₁ : Function.Exact i f) (hexact₂ : Function.Exact f q)
    (hexK₁ : Function.Exact ((n : ℤ) • ·) jK) (hexK₂ : Function.Exact jK δK)
    (hexK₃ : Function.Exact δK ((n : ℤ) • ·))
    (hexC₁ : Function.Exact ((n : ℤ) • ·) jC) (hexC₂ : Function.Exact jC δC)
    (hexC₃ : Function.Exact δC ((n : ℤ) • ·))
    (hK_inv : IsInvertibleInt K (n : ℤ)) (hC_inv : IsInvertibleInt C (n : ℤ)) (x : H₁) :
    AddCommGroup.addEquivOfExactZsmul f hexact₁ hexact₂
      hexK₁ hexK₂ hexK₃ hexC₁ hexC₂ hexC₃ hK_inv hC_inv x = f x :=
  (rfl)

/-- Applying the inverse of `PaperLib.AddCommGroup.addEquivOfExactZsmul` to $f(x)$ recovers $x$.
-/
@[simp, grind =]
theorem AddCommGroup.addEquivOfExactZsmul_symm_apply {n : ℕ} (f : H₁ →+ H₂)
    (hexact₁ : Function.Exact i f) (hexact₂ : Function.Exact f q)
    (hexK₁ : Function.Exact ((n : ℤ) • ·) jK) (hexK₂ : Function.Exact jK δK)
    (hexK₃ : Function.Exact δK ((n : ℤ) • ·))
    (hexC₁ : Function.Exact ((n : ℤ) • ·) jC) (hexC₂ : Function.Exact jC δC)
    (hexC₃ : Function.Exact δC ((n : ℤ) • ·))
    (hK_inv : IsInvertibleInt K (n : ℤ)) (hC_inv : IsInvertibleInt C (n : ℤ)) (x : H₁) :
    (AddCommGroup.addEquivOfExactZsmul f hexact₁ hexact₂
      hexK₁ hexK₂ hexK₃ hexC₁ hexC₂ hexC₃ hK_inv hC_inv).symm (f x) = x :=
  (AddCommGroup.addEquivOfExactZsmul f hexact₁ hexact₂
    hexK₁ hexK₂ hexK₃ hexC₁ hexC₂ hexC₃ hK_inv hC_inv).symm_apply_apply x

/-- Applying $f$ to the inverse of `PaperLib.AddCommGroup.addEquivOfExactZsmul` at $y \in H_2$
recovers $y$. -/
@[simp, grind =]
theorem AddCommGroup.apply_addEquivOfExactZsmul_symm {n : ℕ} (f : H₁ →+ H₂)
    (hexact₁ : Function.Exact i f) (hexact₂ : Function.Exact f q)
    (hexK₁ : Function.Exact ((n : ℤ) • ·) jK) (hexK₂ : Function.Exact jK δK)
    (hexK₃ : Function.Exact δK ((n : ℤ) • ·))
    (hexC₁ : Function.Exact ((n : ℤ) • ·) jC) (hexC₂ : Function.Exact jC δC)
    (hexC₃ : Function.Exact δC ((n : ℤ) • ·))
    (hK_inv : IsInvertibleInt K (n : ℤ)) (hC_inv : IsInvertibleInt C (n : ℤ)) (y : H₂) :
    f ((AddCommGroup.addEquivOfExactZsmul f hexact₁ hexact₂
      hexK₁ hexK₂ hexK₃ hexC₁ hexC₂ hexC₃ hK_inv hC_inv).symm y) = y :=
  (AddCommGroup.addEquivOfExactZsmul f hexact₁ hexact₂
    hexK₁ hexK₂ hexK₃ hexC₁ hexC₂ hexC₃ hK_inv hC_inv).apply_symm_apply y

end ExactZsmulAddEquiv

section LocalizationAway

/-- Any $n$-power torsion group $T$ (`IsAddPGroup n T`) carrying a module structure over a
localization $R$ of $\mathbb{Z}$ away from $(n : \mathbb{Z})$ is a `Subsingleton`. -/
theorem IsLocalization.Away.subsingleton_of_isAddPGroup {n : ℕ} {T : Type*} [AddCommGroup T]
    (R : Type*) [CommRing R] [Algebra ℤ R] [IsLocalization.Away (n : ℤ) R] [Module R T]
    (htors : IsAddPGroup n T) : Subsingleton T :=
  IsAddPGroup.subsingleton_of_isInvertibleInt htors (of_isLocalizationAway R (n : ℤ))

section AwayExactAddEquiv

variable {K H₁ H₂ C : Type*} [AddCommGroup K] [AddCommGroup H₁] [AddCommGroup H₂] [AddCommGroup C]
  {i : K →+ H₁} {q : H₂ →+ C}
  {n : ℕ} (R : Type*) [CommRing R] [Algebra ℤ R] [IsLocalization.Away (n : ℤ) R]
  [Module R K] [Module R C]

/-- Given an exact sequence $K \xrightarrow{i} H_1 \xrightarrow{f} H_2 \xrightarrow{q} C$ of
additive commutative groups (`Function.Exact`) in which $K$ and $C$ are $n$-power torsion modules
over a localization $R$ of $\mathbb{Z}$ away from $(n : \mathbb{Z})$, $f$ induces a canonical
additive isomorphism $H_1 \simeq_+ H_2$. -/
noncomputable def IsLocalization.Away.addEquivOfIsAddPGroupExact
    (f : H₁ →+ H₂) (hexact₁ : Function.Exact i f) (hexact₂ : Function.Exact f q)
    (hK : IsAddPGroup n K) (hC : IsAddPGroup n C) : H₁ ≃+ H₂ :=
  AddCommGroup.addEquivOfIsAddPGroupExact f hexact₁ hexact₂
    hK (of_isLocalizationAway R (n : ℤ))
    hC (of_isLocalizationAway R (n : ℤ))

/-- Over a localization $R$ of $\mathbb{Z}$ away from $n$, applying
`PaperLib.IsLocalization.Away.addEquivOfIsAddPGroupExact` to $x \in H_1$ evaluates $f(x)$. -/
@[simp, grind =]
theorem IsLocalization.Away.addEquivOfIsAddPGroupExact_apply
    (f : H₁ →+ H₂) (hexact₁ : Function.Exact i f) (hexact₂ : Function.Exact f q)
    (hK : IsAddPGroup n K) (hC : IsAddPGroup n C) (x : H₁) :
    IsLocalization.Away.addEquivOfIsAddPGroupExact R f hexact₁ hexact₂ hK hC x = f x :=
  (rfl)

/-- Over a localization $R$ of $\mathbb{Z}$ away from $n$, applying the inverse of
`PaperLib.IsLocalization.Away.addEquivOfIsAddPGroupExact` to $f(x)$ recovers $x$. -/
@[simp, grind =]
theorem IsLocalization.Away.addEquivOfIsAddPGroupExact_symm_apply
    (f : H₁ →+ H₂) (hexact₁ : Function.Exact i f) (hexact₂ : Function.Exact f q)
    (hK : IsAddPGroup n K) (hC : IsAddPGroup n C) (x : H₁) :
    (IsLocalization.Away.addEquivOfIsAddPGroupExact R f hexact₁ hexact₂ hK hC).symm (f x) = x :=
  (IsLocalization.Away.addEquivOfIsAddPGroupExact R f hexact₁ hexact₂ hK hC).symm_apply_apply x

/-- Over a localization $R$ of $\mathbb{Z}$ away from $n$, applying $f$ to the inverse of
`PaperLib.IsLocalization.Away.addEquivOfIsAddPGroupExact` at $y \in H_2$ recovers $y$. -/
@[simp, grind =]
theorem IsLocalization.Away.apply_addEquivOfIsAddPGroupExact_symm
    (f : H₁ →+ H₂) (hexact₁ : Function.Exact i f) (hexact₂ : Function.Exact f q)
    (hK : IsAddPGroup n K) (hC : IsAddPGroup n C) (y : H₂) :
    f ((IsLocalization.Away.addEquivOfIsAddPGroupExact R f hexact₁ hexact₂ hK hC).symm y) = y :=
  (IsLocalization.Away.addEquivOfIsAddPGroupExact R f hexact₁ hexact₂ hK hC).apply_symm_apply y

end AwayExactAddEquiv

section AwayExactZsmulAddEquiv

variable {A₁ A₂ B₁ B₂ K H₁ H₂ C : Type*}
  [AddCommGroup A₁] [AddCommGroup A₂] [AddCommGroup B₁] [AddCommGroup B₂]
  [AddCommGroup K] [AddCommGroup H₁] [AddCommGroup H₂] [AddCommGroup C]
  {i : K →+ H₁} {q : H₂ →+ C} {jK : A₁ →+ K} {δK : K →+ A₂} {jC : B₁ →+ C} {δC : C →+ B₂}
  {n : ℕ} (R : Type*) [CommRing R] [Algebra ℤ R] [IsLocalization.Away (n : ℤ) R]
  [Module R K] [Module R C]

/-- Given an exact sequence $K \xrightarrow{i} H_1 \xrightarrow{f} H_2 \xrightarrow{q} C$ whose
flanking groups $K$ and $C$ are modules over a localization $R$ of $\mathbb{Z}$ away from $n$ and
fit into exact sequences between multiplication-by-$n$ maps (`Function.Exact`), $f$ induces a
canonical additive isomorphism $H_1 \simeq_+ H_2$. -/
noncomputable def IsLocalization.Away.addEquivOfExactZsmul
    (f : H₁ →+ H₂) (hexact₁ : Function.Exact i f) (hexact₂ : Function.Exact f q)
    (hexK₁ : Function.Exact ((n : ℤ) • ·) jK) (hexK₂ : Function.Exact jK δK)
    (hexK₃ : Function.Exact δK ((n : ℤ) • ·))
    (hexC₁ : Function.Exact ((n : ℤ) • ·) jC) (hexC₂ : Function.Exact jC δC)
    (hexC₃ : Function.Exact δC ((n : ℤ) • ·)) : H₁ ≃+ H₂ :=
  IsLocalization.Away.addEquivOfIsAddPGroupExact R f hexact₁ hexact₂
    (AddCommGroup.isAddPGroup_of_exact_zsmul hexK₁ hexK₂ hexK₃)
    (AddCommGroup.isAddPGroup_of_exact_zsmul hexC₁ hexC₂ hexC₃)

/-- Over a localization $R$ of $\mathbb{Z}$ away from $n$ with flanking groups sitting between
multiplication-by-$n$ maps, applying `PaperLib.IsLocalization.Away.addEquivOfExactZsmul` to
$x \in H_1$ evaluates $f(x)$. -/
@[simp, grind =]
theorem IsLocalization.Away.addEquivOfExactZsmul_apply
    (f : H₁ →+ H₂) (hexact₁ : Function.Exact i f) (hexact₂ : Function.Exact f q)
    (hexK₁ : Function.Exact ((n : ℤ) • ·) jK) (hexK₂ : Function.Exact jK δK)
    (hexK₃ : Function.Exact δK ((n : ℤ) • ·))
    (hexC₁ : Function.Exact ((n : ℤ) • ·) jC) (hexC₂ : Function.Exact jC δC)
    (hexC₃ : Function.Exact δC ((n : ℤ) • ·)) (x : H₁) :
    IsLocalization.Away.addEquivOfExactZsmul R f hexact₁ hexact₂
      hexK₁ hexK₂ hexK₃ hexC₁ hexC₂ hexC₃ x = f x :=
  (rfl)

/-- Over a localization $R$ of $\mathbb{Z}$ away from $n$ with flanking groups sitting between
multiplication-by-$n$ maps, applying the inverse of
`PaperLib.IsLocalization.Away.addEquivOfExactZsmul` to $f(x)$ recovers $x$. -/
@[simp, grind =]
theorem IsLocalization.Away.addEquivOfExactZsmul_symm_apply
    (f : H₁ →+ H₂) (hexact₁ : Function.Exact i f) (hexact₂ : Function.Exact f q)
    (hexK₁ : Function.Exact ((n : ℤ) • ·) jK) (hexK₂ : Function.Exact jK δK)
    (hexK₃ : Function.Exact δK ((n : ℤ) • ·))
    (hexC₁ : Function.Exact ((n : ℤ) • ·) jC) (hexC₂ : Function.Exact jC δC)
    (hexC₃ : Function.Exact δC ((n : ℤ) • ·)) (x : H₁) :
    (IsLocalization.Away.addEquivOfExactZsmul R f hexact₁ hexact₂
      hexK₁ hexK₂ hexK₃ hexC₁ hexC₂ hexC₃).symm (f x) = x :=
  (IsLocalization.Away.addEquivOfExactZsmul R f hexact₁ hexact₂
    hexK₁ hexK₂ hexK₃ hexC₁ hexC₂ hexC₃).symm_apply_apply x

/-- Over a localization $R$ of $\mathbb{Z}$ away from $n$ with flanking groups sitting between
multiplication-by-$n$ maps, applying $f$ to the inverse of
`PaperLib.IsLocalization.Away.addEquivOfExactZsmul` at $y \in H_2$ recovers $y$. -/
@[simp, grind =]
theorem IsLocalization.Away.apply_addEquivOfExactZsmul_symm
    (f : H₁ →+ H₂) (hexact₁ : Function.Exact i f) (hexact₂ : Function.Exact f q)
    (hexK₁ : Function.Exact ((n : ℤ) • ·) jK) (hexK₂ : Function.Exact jK δK)
    (hexK₃ : Function.Exact δK ((n : ℤ) • ·))
    (hexC₁ : Function.Exact ((n : ℤ) • ·) jC) (hexC₂ : Function.Exact jC δC)
    (hexC₃ : Function.Exact δC ((n : ℤ) • ·)) (y : H₂) :
    f ((IsLocalization.Away.addEquivOfExactZsmul R f hexact₁ hexact₂
      hexK₁ hexK₂ hexK₃ hexC₁ hexC₂ hexC₃).symm y) = y :=
  (IsLocalization.Away.addEquivOfExactZsmul R f hexact₁ hexact₂
    hexK₁ hexK₂ hexK₃ hexC₁ hexC₂ hexC₃).apply_symm_apply y

end AwayExactZsmulAddEquiv

end LocalizationAway

section ZModParity

/-- Multiplying an integer $\chi \in \mathbb{Z}$ by an odd integer $q \in \mathbb{Z}$ leaves its
residue class in $\mathbb{Z}/2\mathbb{Z}$ unchanged. -/
theorem ZMod.intCast_mul_eq_self_of_odd {q : ℤ} (χ : ℤ) (hq : Odd q) :
    ((q * χ : ℤ) : ZMod 2) = (χ : ZMod 2) := by
  rw [Int.cast_mul, _root_.ZMod.intCast_eq_one_iff_odd.mpr hq, one_mul]

/-- Multiplying $\chi \in \mathbb{Z}$ by $2$ preserves its residue class in
$\mathbb{Z}/2\mathbb{Z}$ if and only if $\chi$ is even. -/
theorem ZMod.intCast_two_mul_eq_self_iff (χ : ℤ) :
    ((2 * χ : ℤ) : ZMod 2) = (χ : ZMod 2) ↔ Even χ := by
  have h2 : ((2 * χ : ℤ) : ZMod 2) = 0 := by
    push_cast
    have hzero : (2 : ZMod 2) = 0 := rfl
    rw [hzero, zero_mul]
  rw [h2, eq_comm, _root_.ZMod.intCast_eq_zero_iff_even]

/-- For every odd integer $\chi \in \mathbb{Z}$, multiplying by $2$ does not preserve its
residue class in $\mathbb{Z}/2\mathbb{Z}$. -/
theorem ZMod.intCast_two_mul_ne_self_of_odd {χ : ℤ} (hχ : Odd χ) :
    ((2 * χ : ℤ) : ZMod 2) ≠ (χ : ZMod 2) := by
  rw [Ne, ZMod.intCast_two_mul_eq_self_iff, Int.not_even_iff_odd]
  exact hχ

/-- For every positive natural number $a > 0$ and integer $\chi \in \mathbb{Z}$, multiplying $\chi$
by the odd part `a.divMaxPow 2` ($a / 2^{v_2(a)}$) leaves its residue class in
$\mathbb{Z}/2\mathbb{Z}$ unchanged. -/
theorem ZMod.intCast_divMaxPow_two_mul_eq_self {a : ℕ} (ha : 0 < a) (χ : ℤ) :
    ((((a.divMaxPow 2 : ℕ) : ℤ) * χ : ℤ) : ZMod 2) = (χ : ZMod 2) :=
  ZMod.intCast_mul_eq_self_of_odd χ (Int.odd_natCast_divMaxPow_two ha)

/-- For any natural number $a \in \mathbb{N}$ and integer $\chi \in \mathbb{Z}$ such that $a$ even
implies $\chi$ even, multiplying $\chi$ by $a$ preserves its residue class in
$\mathbb{Z}/2\mathbb{Z}$. -/
theorem ZMod.intCast_natCast_mul_eq_self_of_even_imp_even {a : ℕ} {χ : ℤ}
    (hparity : Even a → Even χ) :
    (((a : ℤ) * χ : ℤ) : ZMod 2) = (χ : ZMod 2) := by
  by_cases heven : Even a
  · rw [Int.cast_mul, Int.cast_natCast, _root_.ZMod.natCast_eq_zero_iff_even.mpr heven, zero_mul,
      _root_.ZMod.intCast_eq_zero_iff_even.mpr (hparity heven)]
  · exact ZMod.intCast_mul_eq_self_of_odd χ
      ((Int.odd_natCast a).mpr (Nat.not_even_iff_odd.mp heven))

end ZModParity

end PaperLib
