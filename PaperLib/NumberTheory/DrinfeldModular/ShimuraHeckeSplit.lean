/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.DrinfeldModular.ShimuraHecke

import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Split-Lattice Type 1 / Type 2 Hecke Decomposition

Combinatorial boundary decomposition of Hecke superlattices `T_{𝔭, i}(Λ)` for a split rank-`r`
lattice `Λ = A • ω₁ ⊕ Λ'` (`ω₁ ∉ K • Λ'`) over a PID `A` with finite residue field `A / (π)`.

## Main declarations

* `DrinfeldModular.ambientKSpan`, `DrinfeldModular.splitRestriction_bounds`,
  `DrinfeldModular.heckeSplitRestriction`.
* `DrinfeldModular.heckeSuperlattices_split_dichotomy`: every `Λ̃ ∈ T_{𝔭, i}(Λ)` restricts via
  `Λ̃' := Λ̃ ∩ (K • Λ')` to either Type 1 (`Λ̃' ∈ T_{𝔭, i}^{(r-1)}(Λ')`, `Λ̃ = A • ω₁ ⊔ Λ̃'`) or
  Type 2 (`Λ̃' ∈ T_{𝔭, i-1}^{(r-1)}(Λ')`, `Λ̃ = A • (π⁻¹ ω₁ + v) ⊔ Λ̃'`).
* `DrinfeldModular.heckeSplitType1_mem`, `DrinfeldModular.heckeSplitType2_mem`,
  `DrinfeldModular.heckeSplitType2Equiv`, `DrinfeldModular.heckeSplitType2EquivLift`,
  `DrinfeldModular.card_heckeSplitType2_fiber`: exact bijection of each Type 2 fiber with
  `(π⁻¹ Λ') / Λ̃'` (cardinality `P^{r - i}`).
* `DrinfeldModular.heckeDivisorOp_split_pushforward`: divisor pushforward identity
  `proj_* (T_{𝔭, i}^{(r)} [Λ]) = T_{𝔭, i}^{(r-1)} [Λ'] + P^{r-i} T_{𝔭, i-1}^{(r-1)} [Λ']`.
-/

namespace DrinfeldModular

open scoped Pointwise

/-- The `K`-linear span of a lattice `Λ' ≤ V` inside `V`. -/
@[expose]
public noncomputable def ambientKSpan {A : Type*} [CommRing A] (K : Type*) [Field K]
    {V : Type*} [AddCommGroup V] [Module A V] [Module K V]
    (Λ' : Submodule A V) : Submodule K V :=
  Submodule.span K (Λ' : Set V)

section SplitLattice

variable {A K V : Type*} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A]
  [Field K] [Algebra A K] [IsFractionRing A K]
  [AddCommGroup V] [Module A V] [Module K V] [IsScalarTower A K V]

omit [IsDomain A] [IsPrincipalIdealRing A] in
public lemma mem_ambientKSpan_of_invSmul {π : A} (hπ : π ≠ 0) {Λ' : Submodule A V} {x : V}
    (hx : x ∈ invSmulLattice K π Λ') : x ∈ ambientKSpan K Λ' := by
  have h1 := (ambientKSpan K Λ').smul_mem (algebraMap A K π)⁻¹
    (Submodule.subset_span ((mem_invSmulLattice_iff (K := K) hπ).mp hx))
  rwa [← algebraMap_smul K π, smul_smul,
    inv_mul_cancel₀ (algebraMap_ne_zero_of_ne_zero (K := K) hπ), one_smul] at h1

omit [IsDomain A] [IsPrincipalIdealRing A] in
private lemma eq_zero_of_smul_mem_ambientKSpan {ω₁ : V} {Λ' : Submodule A V}
    (hdisj : ω₁ ∉ ambientKSpan K Λ') {a : A} (ha : a • ω₁ ∈ ambientKSpan K Λ') : a = 0 := by
  by_contra hne
  have hω := (ambientKSpan K Λ').smul_mem (algebraMap A K a)⁻¹ ha
  rw [← algebraMap_smul K a, smul_smul,
    inv_mul_cancel₀ (algebraMap_ne_zero_of_ne_zero (K := K) hne), one_smul] at hω
  exact hdisj hω

omit [IsDomain A] [IsPrincipalIdealRing A] in
public theorem splitRestriction_bounds {π : A} (hπ : π ≠ 0) {ω₁ : V} {Λ' Λtilde : Submodule A V}
    (hdisj : ω₁ ∉ ambientKSpan K Λ') (hle₁ : (A ∙ ω₁) ⊔ Λ' ≤ Λtilde)
    (hle₂ : Λtilde ≤ invSmulLattice K π ((A ∙ ω₁) ⊔ Λ')) :
    Λ' ≤ Λtilde ⊓ (ambientKSpan K Λ').restrictScalars A ∧
      Λtilde ⊓ (ambientKSpan K Λ').restrictScalars A ≤ invSmulLattice K π Λ' := by
  refine ⟨le_inf (le_sup_right.trans hle₁) fun _ hx ↦ Submodule.subset_span hx,
    fun x ⟨hxT, hxK⟩ ↦ ?_⟩
  rw [mem_invSmulLattice_iff (K := K) hπ]
  obtain ⟨_, hu, z, hz, hyz⟩ :=
    Submodule.mem_sup.mp ((mem_invSmulLattice_iff (K := K) hπ).mp (hle₂ hxT))
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu
  have ha0 : a = 0 := eq_zero_of_smul_mem_ambientKSpan hdisj <| by
    have hπxK : π • x ∈ ambientKSpan K Λ' := by
      rw [← algebraMap_smul K π]; exact (ambientKSpan K Λ').smul_mem _ hxK
    have hsub := sub_mem hπxK (Submodule.subset_span hz)
    rwa [← hyz, add_sub_cancel_right] at hsub
  subst ha0; simpa [← hyz] using hz

/-- The rank-`(r - 1)` boundary restriction `Λ̃' := Λ̃ ∩ (K • Λ')` of `Λ̃ ∈ T_{𝔭, i}(A ω₁ ⊕ Λ')`. -/
@[expose]
public noncomputable def heckeSplitRestriction {r : ℕ} {π : A} (hπ : Irreducible π)
    {ω₁ : V} {Λ' : RankLattice A V (r - 1)} (hdisj : ω₁ ∉ ambientKSpan K Λ'.1)
    {Λtilde : Submodule A V} (hle₁ : (A ∙ ω₁) ⊔ Λ'.1 ≤ Λtilde)
    (hle₂ : Λtilde ≤ invSmulLattice K π ((A ∙ ω₁) ⊔ Λ'.1)) :
    RankLattice A V (r - 1) :=
  let hb := splitRestriction_bounds (K := K) hπ.ne_zero hdisj hle₁ hle₂
  ⟨Λtilde ⊓ (ambientKSpan K Λ'.1).restrictScalars A,
    isRankLattice_of_le_invSmulLattice (K := K) hπ.ne_zero Λ'.2 hb.1 hb.2⟩

/-- The underlying `A`-submodule of `heckeSplitRestriction` is `Λ̃ ∩ (K • Λ')`. -/
@[simp]
public theorem heckeSplitRestriction_val {r : ℕ} {π : A} (hπ : Irreducible π)
    {ω₁ : V} {Λ' : RankLattice A V (r - 1)} (hdisj : ω₁ ∉ ambientKSpan K Λ'.1)
    {Λtilde : Submodule A V} (hle₁ : (A ∙ ω₁) ⊔ Λ'.1 ≤ Λtilde)
    (hle₂ : Λtilde ≤ invSmulLattice K π ((A ∙ ω₁) ⊔ Λ'.1)) :
    (heckeSplitRestriction (K := K) hπ hdisj hle₁ hle₂).1 =
      Λtilde ⊓ (ambientKSpan K Λ'.1).restrictScalars A := rfl

omit [IsDomain A] [IsPrincipalIdealRing A] in
private lemma split_invSmul_decomp {π : A} (hπ : π ≠ 0) {ω₁ : V} {Λ' : Submodule A V}
    (hdisj : ω₁ ∉ ambientKSpan K Λ') :
    (∀ x ∈ invSmulLattice K π ((A ∙ ω₁) ⊔ Λ'),
      ∃ a : A, x - a • ((algebraMap A K π)⁻¹ • ω₁) ∈ invSmulLattice K π Λ') ∧
    (∀ (a : A) (y : V), y ∈ invSmulLattice K π Λ' →
      a • ((algebraMap A K π)⁻¹ • ω₁) + y ∈ (A ∙ ω₁) ⊔ Λ' → π ∣ a ∧ y ∈ Λ') := by
  have hπK := algebraMap_ne_zero_of_ne_zero (K := K) hπ
  refine ⟨fun x hx ↦ ?_, fun a y hy hmem ↦ ?_⟩
  · obtain ⟨_, hu, z, hz, huz⟩ := Submodule.mem_sup.mp ((mem_invSmulLattice_iff (K := K) hπ).mp hx)
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu
    exact ⟨a, (mem_invSmulLattice_iff (K := K) hπ).mpr <| (show π • (x - a •
      ((algebraMap A K π)⁻¹ • ω₁)) = z by
        rw [smul_sub, ← huz, smul_comm π a, ← algebraMap_smul K π, smul_smul,
          mul_inv_cancel₀ hπK, one_smul, add_sub_cancel_left]) ▸ hz⟩
  · obtain ⟨_, hu, z, hz, huz⟩ := Submodule.mem_sup.mp hmem
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
    have hπy := (mem_invSmulLattice_iff (K := K) hπ).mp hy
    have hEq : (a - π * c) • ω₁ = π • (z - y) := by
      have h1 := congrArg (π • ·) huz.symm
      rw [smul_add, smul_add, smul_comm π a, ← algebraMap_smul K π, smul_smul,
        mul_inv_cancel₀ hπK, one_smul, smul_smul] at h1
      rw [sub_smul, smul_sub, ← sub_eq_zero]
      have h2 : a • ω₁ + π • y - (π * c) • ω₁ - π • z = 0 := by rw [h1]; abel
      calc a • ω₁ - (π * c) • ω₁ - (π • z - π • y)
          = a • ω₁ + π • y - (π * c) • ω₁ - π • z := by abel
        _ = 0 := h2
    have hrhs : π • (z - y) ∈ ambientKSpan K Λ' := by
      rw [smul_sub]; exact sub_mem (Submodule.subset_span (Λ'.smul_mem π hz))
        (Submodule.subset_span hπy)
    have ha_eq : a = π * c :=
      sub_eq_zero.mp (eq_zero_of_smul_mem_ambientKSpan hdisj (hEq.symm ▸ hrhs))
    refine ⟨⟨c, ha_eq⟩, ?_⟩
    rw [ha_eq, sub_self, zero_smul] at hEq
    have hzy : z - y = 0 := by
      have h1 : (algebraMap A K π)⁻¹ • (π • (z - y)) = 0 := by rw [← hEq, smul_zero]
      rwa [← algebraMap_smul K π, smul_smul, inv_mul_cancel₀ hπK, one_smul] at h1
    exact (sub_eq_zero.mp hzy).symm ▸ hz

omit [IsDomain A] in
private lemma exists_split_coord_map {r : ℕ} {π : A} (hπ : Irreducible π)
    {ω₁ : V} {Λ : RankLattice A V r} {Λ' : RankLattice A V (r - 1)}
    (hsplit : Λ.1 = (A ∙ ω₁) ⊔ Λ'.1) (hdisj : ω₁ ∉ ambientKSpan K Λ'.1) :
    let _ : (Ideal.span {π}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hπ
    let _ : Field (A ⧸ Ideal.span {π}) := Ideal.Quotient.field (Ideal.span {π})
    let _ := latticeQuotientModule (K := K) hπ.ne_zero Λ.1
    ∃ (coordA : invSmulLattice K π Λ.1 → A)
      (coordQ : ((invSmulLattice K π Λ.1) ⧸ Λ.1.comap (invSmulLattice K π Λ.1).subtype) →ₗ[
        A ⧸ Ideal.span {π}] (A ⧸ Ideal.span {π})),
      (∀ x, x.1 - coordA x • ((algebraMap A K π)⁻¹ • ω₁) ∈ invSmulLattice K π Λ'.1) ∧
      (∀ x a, x.1 - a • ((algebraMap A K π)⁻¹ • ω₁) ∈ invSmulLattice K π Λ'.1 → a = coordA x) ∧
      (∀ x, coordQ ((Λ.1.comap (invSmulLattice K π Λ.1).subtype).mkQ x) =
        Ideal.Quotient.mk (Ideal.span {π}) (coordA x)) := by
  intro _ _ _
  have hπK := algebraMap_ne_zero_of_ne_zero (K := K) hπ.ne_zero
  obtain ⟨hdecomp, huniq⟩ := split_invSmul_decomp (K := K) hπ.ne_zero hdisj
  choose coordA hcoordA using fun x : invSmulLattice K π Λ.1 ↦ hdecomp x.1 (hsplit ▸ x.2)
  have hcoord_eq : ∀ (x : invSmulLattice K π Λ.1) (a : A),
      x.1 - a • ((algebraMap A K π)⁻¹ • ω₁) ∈ invSmulLattice K π Λ'.1 → a = coordA x := by
    intro x a ha
    have hdiff : (coordA x - a) • ((algebraMap A K π)⁻¹ • ω₁) ∈ invSmulLattice K π Λ'.1 :=
      (show (x.1 - a • ((algebraMap A K π)⁻¹ • ω₁)) -
          (x.1 - coordA x • ((algebraMap A K π)⁻¹ • ω₁)) =
          (coordA x - a) • ((algebraMap A K π)⁻¹ • ω₁) by rw [sub_smul]; abel) ▸
        sub_mem ha (hcoordA x)
    have hπd : (coordA x - a) • ω₁ ∈ Λ'.1 := by
      have h1 := (mem_invSmulLattice_iff (K := K) hπ.ne_zero).mp hdiff
      rwa [smul_comm, ← algebraMap_smul K π, smul_smul, mul_inv_cancel₀ hπK, one_smul] at h1
    exact (sub_eq_zero.mp (eq_zero_of_smul_mem_ambientKSpan hdisj (Submodule.subset_span hπd))).symm
  let coordAdd : (invSmulLattice K π Λ.1) →+ (A ⧸ Ideal.span {π}) :=
    { toFun := fun x ↦ Ideal.Quotient.mk (Ideal.span {π}) (coordA x)
      map_zero' := by rw [← hcoord_eq 0 0 (by simp), map_zero]
      map_add' := fun x y ↦ by
        rw [← map_add, ← hcoord_eq (x + y) (coordA x + coordA y) (by
          have heq : (x + y : invSmulLattice K π Λ.1).1 -
              (coordA x + coordA y) • ((algebraMap A K π)⁻¹ • ω₁) =
              (x.1 - coordA x • ((algebraMap A K π)⁻¹ • ω₁)) +
                (y.1 - coordA y • ((algebraMap A K π)⁻¹ • ω₁)) := by
            change (x.1 + y.1) - _ = _; rw [add_smul]; abel
          exact heq ▸ add_mem (hcoordA x) (hcoordA y))] }
  let gCoord := QuotientAddGroup.lift (Λ.1.comap (invSmulLattice K π Λ.1).subtype).toAddSubgroup
    coordAdd fun x hxΛ ↦ by
      change Ideal.Quotient.mk (Ideal.span {π}) (coordA x) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      have hsum : coordA x • ((algebraMap A K π)⁻¹ • ω₁) +
          (x.1 - coordA x • ((algebraMap A K π)⁻¹ • ω₁)) = x.1 := by abel
      exact (huniq (coordA x) _ (hcoordA x) (hsplit ▸ hsum.symm ▸ hxΛ)).1
  let coordQ : ((invSmulLattice K π Λ.1) ⧸ Λ.1.comap (invSmulLattice K π Λ.1).subtype) →ₗ[
      A ⧸ Ideal.span {π}] (A ⧸ Ideal.span {π}) :=
    { toFun := gCoord, map_add' := gCoord.map_add
      map_smul' := fun c u ↦ by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ u
        let qMap := (Λ.1.comap (invSmulLattice K π Λ.1).subtype).mkQ
        change gCoord (Ideal.Quotient.mk (Ideal.span {π}) a • qMap x) =
          Ideal.Quotient.mk (Ideal.span {π}) a * gCoord (qMap x)
        rw [Module.IsTorsionBy.mk_smul (isTorsionBy_latticeQuotient (K := K) hπ.ne_zero Λ.1) a,
          ← map_smul qMap]
        change Ideal.Quotient.mk _ (coordA (a • x)) = Ideal.Quotient.mk _ a * Ideal.Quotient.mk _ _
        rw [← map_mul, ← hcoord_eq (a • x) (a * coordA x) (by
          have heq : (a • x : invSmulLattice K π Λ.1).1 -
              (a * coordA x) • ((algebraMap A K π)⁻¹ • ω₁) =
              a • (x.1 - coordA x • ((algebraMap A K π)⁻¹ • ω₁)) := by
            change a • x.1 - _ = _; rw [mul_smul, smul_sub]
          exact heq ▸ (invSmulLattice K π Λ'.1).smul_mem a (hcoordA x))] }
  exact ⟨coordA, coordQ, hcoordA, hcoord_eq, fun _ ↦ rfl⟩

/-- **Type 1 / Type 2 dichotomy**:
for `Λ = A • ω₁ ⊕ Λ'` (`ω₁ ∉ K • Λ'`), `1 ≤ i`, and `Λ̃ ∈ T_{𝔭, i}(Λ)`, its restriction
`Λ̃' = Λ̃ ∩ (K • Λ')` satisfies EITHER Type 1 (`Λ̃' ∈ T_{𝔭, i}(Λ')` and `Λ̃ = A • ω₁ ⊔ Λ̃'`) OR
Type 2 (`Λ̃' ∈ T_{𝔭, i-1}(Λ')` and `∃ v ∈ π⁻¹ Λ', Λ̃ = A • (π⁻¹ ω₁ + v) ⊔ Λ̃'`). -/
public theorem heckeSuperlattices_split_dichotomy {r : ℕ} {π : A} (hπ : Irreducible π)
    [Finite (A ⧸ Ideal.span {π})] {i : ℕ} (hi : 1 ≤ i)
    {ω₁ : V} {Λ : RankLattice A V r} {Λ' : RankLattice A V (r - 1)}
    (hsplit : Λ.1 = (A ∙ ω₁) ⊔ Λ'.1) (hdisj : ω₁ ∉ ambientKSpan K Λ'.1)
    {Λtilde : RankLattice A V r} (hT : Λtilde ∈ heckeSuperlattices K π hπ i Λ) :
    let h := (mem_heckeSuperlattices_iff (K := K) hπ).mp hT
    let Λtilde' := heckeSplitRestriction (K := K) hπ hdisj (hsplit ▸ h.1) (hsplit ▸ h.2.1)
    (Λtilde' ∈ heckeSuperlattices K π hπ i Λ' ∧ Λtilde.1 = (A ∙ ω₁) ⊔ Λtilde'.1) ∨
    (Λtilde' ∈ heckeSuperlattices K π hπ (i - 1) Λ' ∧
      ∃ v ∈ invSmulLattice K π Λ'.1,
        Λtilde.1 = (A ∙ ((algebraMap A K π)⁻¹ • ω₁ + v)) ⊔ Λtilde'.1) := by
  intro h Λtilde'
  let _ : (Ideal.span {π}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hπ
  let _ : Field (A ⧸ Ideal.span {π}) := Ideal.Quotient.field (Ideal.span {π})
  let _ := latticeQuotientModule (K := K) hπ.ne_zero Λ.1
  let _ := latticeQuotientModule (K := K) hπ.ne_zero Λ'.1
  have hπK := algebraMap_ne_zero_of_ne_zero (K := K) hπ.ne_zero
  obtain ⟨_, huniq⟩ := split_invSmul_decomp (K := K) hπ.ne_zero hdisj
  obtain ⟨coordA, coordQ, hcoordA, hcoord_eq, hcoordQ⟩ :=
    exists_split_coord_map (K := K) hπ hsplit hdisj
  set qMap := (Λ.1.comap (invSmulLattice K π Λ.1).subtype).mkQ
  set qMap' := (Λ'.1.comap (invSmulLattice K π Λ'.1).subtype).mkQ
  let fW := coordQ.domRestrict (superlatticeSubspace (K := K) hπ.ne_zero Λ.1 Λtilde.1)
  have hle' : Λ'.1 ≤ Λ.1 := hsplit ▸ le_sup_right
  have hleInv' := invSmulLattice_mono (K := K) hπ.ne_zero hle'
  let embQ := latticeQuotientMap (K := K) hπ.ne_zero hle'
  have hemb_inj : Function.Injective embQ := fun u₁ u₂ hEq ↦ by
    obtain ⟨x₁, rfl⟩ := Submodule.Quotient.mk_surjective _ u₁
    obtain ⟨x₂, rfl⟩ := Submodule.Quotient.mk_surjective _ u₂
    rw [Submodule.Quotient.eq]
    have hmemΛ : x₁.1 - x₂.1 ∈ Λ.1 :=
      (Submodule.Quotient.mk_eq_zero (Λ.1.comap (invSmulLattice K π Λ.1).subtype)).mp <| by
        change qMap (⟨x₁.1, hleInv' x₁.2⟩ - ⟨x₂.1, hleInv' x₂.2⟩) = 0
        rw [map_sub, sub_eq_zero]; exact hEq
    exact (huniq 0 (x₁.1 - x₂.1) (sub_mem x₁.2 x₂.2) (by simp [← hsplit, hmemΛ])).2
  let ψ : superlatticeSubspace (K := K) hπ.ne_zero Λ'.1 Λtilde'.1 →ₗ[A ⧸ Ideal.span {π}]
      LinearMap.ker fW :=
    { toFun := fun u ↦ ⟨⟨embQ u.1, by
          rcases u with ⟨_, ⟨x, hx, rfl⟩⟩; exact ⟨⟨x.1, hleInv' x.2⟩, hx.1, rfl⟩⟩, by
        rcases u with ⟨_, ⟨x, _, rfl⟩⟩
        change coordQ (qMap ⟨x.1, hleInv' x.2⟩) = 0
        rw [hcoordQ, ← hcoord_eq ⟨x.1, hleInv' x.2⟩ 0 (by simp [x.2]), map_zero]⟩
      map_add' := fun u v ↦ Subtype.ext <| Subtype.ext (map_add embQ u.1 v.1)
      map_smul' := fun c u ↦ Subtype.ext <| Subtype.ext (map_smul embQ c u.1) }
  have hψ_bij : Function.Bijective ψ := ⟨fun _ _ h ↦ Subtype.ext (hemb_inj (congrArg (·.1.1) h)), by
    rintro ⟨⟨_, ⟨⟨x, hxInv⟩, hxT, rfl⟩⟩, hker0⟩
    have hker0' : Ideal.Quotient.mk (Ideal.span {π}) (coordA ⟨x, hxInv⟩) = 0 := by
      rw [← hcoordQ]; exact hker0
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hker0')
    have hyInv' : x - c • ω₁ ∈ invSmulLattice K π Λ'.1 := by
      have h1 := hcoordA ⟨x, hxInv⟩
      rwa [hc, mul_smul, smul_comm π c, ← algebraMap_smul K π, smul_smul,
        mul_inv_cancel₀ hπK, one_smul] at h1
    have hcω : c • ω₁ ∈ Λ.1 :=
      hsplit ▸ Submodule.mem_sup_left (Submodule.mem_span_singleton.mpr ⟨c, rfl⟩)
    refine ⟨⟨qMap' ⟨x - c • ω₁, hyInv'⟩,
        ⟨⟨x - c • ω₁, hyInv'⟩, ⟨sub_mem hxT (h.1 hcω),
          mem_ambientKSpan_of_invSmul (K := K) hπ.ne_zero hyInv'⟩, rfl⟩⟩,
      Subtype.ext <| Subtype.ext ?_⟩
    change qMap ⟨x - c • ω₁, hleInv' hyInv'⟩ = qMap ⟨x, hxInv⟩
    have h0 : qMap (⟨x, hxInv⟩ - ⟨x - c • ω₁, hleInv' hyInv'⟩) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr (by change x - (x - c • ω₁) ∈ Λ.1; rwa [sub_sub_cancel])
    rw [map_sub, sub_eq_zero] at h0; exact h0.symm⟩
  have : FiniteDimensional (A ⧸ Ideal.span {π})
      ((invSmulLattice K π Λ.1) ⧸ Λ.1.comap (invSmulLattice K π Λ.1).subtype) :=
    Module.Finite.equiv (latticeQuotientEquivPi (K := K) hπ.ne_zero Λ.2).symm
  have hrn := LinearMap.finrank_range_add_finrank_ker fW
  rw [(LinearEquiv.ofBijective ψ hψ_bij).finrank_eq.symm, h.2.2] at hrn
  have hrange_le : Module.finrank (A ⧸ Ideal.span {π}) (LinearMap.range fW) ≤ 1 := by
    have := Submodule.finrank_le (LinearMap.range fW); rwa [Module.finrank_self] at this
  have hbounds := splitRestriction_bounds (K := K) hπ.ne_zero hdisj (hsplit ▸ h.1) (hsplit ▸ h.2.1)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hrange_le with hdim0 | hdim1
  · left
    have hdimW' : Module.finrank (A ⧸ Ideal.span {π})
        (superlatticeSubspace (K := K) hπ.ne_zero Λ'.1 Λtilde'.1) = i := by omega
    refine ⟨(mem_heckeSuperlattices_iff (K := K) hπ).mpr ⟨hbounds.1, hbounds.2, hdimW'⟩,
      le_antisymm ?_ (sup_le (le_sup_left.trans (hsplit ▸ h.1)) inf_le_left)⟩
    intro x hxT; have hxInv := h.2.1 hxT
    have h0 : Ideal.Quotient.mk (Ideal.span {π}) (coordA ⟨x, hxInv⟩) = 0 := by
      rw [← hcoordQ]
      have hmem : fW ⟨qMap ⟨x, hxInv⟩, ⟨⟨x, hxInv⟩, hxT, rfl⟩⟩ ∈ LinearMap.range fW :=
        LinearMap.mem_range_self fW _
      rw [Submodule.finrank_eq_zero.mp hdim0, Submodule.mem_bot] at hmem
      exact hmem
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
    have hyInv' : x - c • ω₁ ∈ invSmulLattice K π Λ'.1 := by
      have h1 := hcoordA ⟨x, hxInv⟩
      rwa [hc, mul_smul, smul_comm π c, ← algebraMap_smul K π, smul_smul,
        mul_inv_cancel₀ hπK, one_smul] at h1
    have hcω : c • ω₁ ∈ Λ.1 :=
      hsplit ▸ Submodule.mem_sup_left (Submodule.mem_span_singleton.mpr ⟨c, rfl⟩)
    exact Submodule.mem_sup.mpr ⟨c • ω₁, Submodule.mem_span_singleton.mpr ⟨c, rfl⟩, x - c • ω₁,
      ⟨sub_mem hxT (h.1 hcω), mem_ambientKSpan_of_invSmul (K := K) hπ.ne_zero hyInv'⟩, by abel⟩
  · right
    have hdimW' : Module.finrank (A ⧸ Ideal.span {π})
        (superlatticeSubspace (K := K) hπ.ne_zero Λ'.1 Λtilde'.1) = i - 1 := by omega
    refine ⟨(mem_heckeSuperlattices_iff (K := K) hπ).mpr ⟨hbounds.1, hbounds.2, hdimW'⟩, ?_⟩
    have htop : LinearMap.range fW = ⊤ :=
      Submodule.eq_top_of_finrank_eq (hdim1.trans (Module.finrank_self _).symm)
    obtain ⟨⟨_, ⟨⟨x₀, hx₀Inv⟩, hx₀T, rfl⟩⟩, hx₀Eq⟩ :=
      (htop ▸ trivial : (1 : A ⧸ Ideal.span {π}) ∈ LinearMap.range fW)
    have hx₀Eq' : Ideal.Quotient.mk (Ideal.span {π}) (coordA ⟨x₀, hx₀Inv⟩) = 1 := by
      rw [← hcoordQ]; exact hx₀Eq
    obtain ⟨c₀, hc₀⟩ := Ideal.mem_span_singleton.mp <| Ideal.Quotient.eq_zero_iff_mem.mp <|
      show Ideal.Quotient.mk (Ideal.span {π}) (coordA ⟨x₀, hx₀Inv⟩ - 1) = 0 by
        rw [map_sub, hx₀Eq', map_one, sub_self]
    have hcoord_eq0 : coordA ⟨x₀, hx₀Inv⟩ = 1 + π * c₀ := by
      have := congrArg (· + 1) hc₀; simpa [add_comm] using this
    set v := x₀ - c₀ • ω₁ - (algebraMap A K π)⁻¹ • ω₁
    have hvInv' : v ∈ invSmulLattice K π Λ'.1 := by
      have h1 := hcoordA ⟨x₀, hx₀Inv⟩
      rw [hcoord_eq0, add_smul, one_smul, mul_smul, smul_comm π c₀, ← algebraMap_smul K π,
        smul_smul, mul_inv_cancel₀ hπK, one_smul] at h1
      exact (show x₀ - ((algebraMap A K π)⁻¹ • ω₁ + c₀ • ω₁) = v by simp only [v]; abel) ▸ h1
    have hgenT : (algebraMap A K π)⁻¹ • ω₁ + v ∈ Λtilde.1 := by
      rw [show (algebraMap A K π)⁻¹ • ω₁ + v = x₀ - c₀ • ω₁ by simp only [v]; abel]
      exact sub_mem hx₀T (h.1 (hsplit ▸ Submodule.mem_sup_left
        (Submodule.mem_span_singleton.mpr ⟨c₀, rfl⟩)))
    refine ⟨v, hvInv', le_antisymm ?_
      (sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hgenT) inf_le_left)⟩
    intro x hxT; have hxInv := h.2.1 hxT
    set a := coordA ⟨x, hxInv⟩; set w := x - a • ((algebraMap A K π)⁻¹ • ω₁ + v)
    have hwInv' : w ∈ invSmulLattice K π Λ'.1 := by
      rw [show w = (x - a • ((algebraMap A K π)⁻¹ • ω₁)) - a • v by simp only [w, smul_add]; abel]
      exact sub_mem (hcoordA ⟨x, hxInv⟩) ((invSmulLattice K π Λ'.1).smul_mem a hvInv')
    exact Submodule.mem_sup.mpr ⟨a • ((algebraMap A K π)⁻¹ • ω₁ + v),
      Submodule.mem_span_singleton.mpr ⟨a, rfl⟩, w,
      ⟨sub_mem hxT (Λtilde.1.smul_mem a hgenT),
        mem_ambientKSpan_of_invSmul (K := K) hπ.ne_zero hwInv'⟩, by simp only [w]; abel⟩

/-- **Type 1 fiber existence & intersection**: for `Λ̃' ∈ T_{𝔭, i}^{(r-1)}(Λ')`,
`Λ̃ = A • ω₁ ⊔ Λ̃'` lies in `T_{𝔭, i}(Λ)` with `Λ̃ ∩ (K • Λ') = Λ̃'`. -/
public theorem heckeSplitType1_mem {r : ℕ} {π : A} (hπ : Irreducible π)
    [Finite (A ⧸ Ideal.span {π})] {i : ℕ}
    {ω₁ : V} {Λ : RankLattice A V r} {Λ' : RankLattice A V (r - 1)}
    (hsplit : Λ.1 = (A ∙ ω₁) ⊔ Λ'.1) (hdisj : ω₁ ∉ ambientKSpan K Λ'.1)
    {Λtilde' : RankLattice A V (r - 1)} (hT' : Λtilde' ∈ heckeSuperlattices K π hπ i Λ') :
    let Λsub : Submodule A V := (A ∙ ω₁) ⊔ Λtilde'.1
    IsHeckeSuperlattice K π hπ i Λ.1 Λsub ∧
      Λsub ⊓ (ambientKSpan K Λ'.1).restrictScalars A = Λtilde'.1 := by
  intro Λsub
  have h' := (mem_heckeSuperlattices_iff (K := K) hπ).mp hT'
  have hle₁ : Λ.1 ≤ Λsub := hsplit ▸ sup_le_sup_left h'.1 _
  have hle₂ : Λsub ≤ invSmulLattice K π Λ.1 := by
    rw [hsplit]
    exact sup_le (le_sup_left.trans (le_invSmulLattice (K := K) hπ.ne_zero _))
      (h'.2.1.trans (invSmulLattice_mono (K := K) hπ.ne_zero le_sup_right))
  have hinter : Λsub ⊓ (ambientKSpan K Λ'.1).restrictScalars A = Λtilde'.1 := by
    refine le_antisymm ?_ (le_inf le_sup_right fun x hx ↦
      mem_ambientKSpan_of_invSmul (K := K) hπ.ne_zero (h'.2.1 hx))
    intro x ⟨hxSup, hxK⟩
    obtain ⟨_, hu, y, hy, rfl⟩ := Submodule.mem_sup.mp hxSup
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu
    have ha0 : a = 0 := eq_zero_of_smul_mem_ambientKSpan hdisj <| by
      have := sub_mem hxK (mem_ambientKSpan_of_invSmul (K := K) hπ.ne_zero (h'.2.1 hy))
      rwa [add_sub_cancel_right] at this
    subst ha0; simpa using hy
  let _ : (Ideal.span {π}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hπ
  let _ : Field (A ⧸ Ideal.span {π}) := Ideal.Quotient.field (Ideal.span {π})
  let _ := latticeQuotientModule (K := K) hπ.ne_zero Λ.1
  let _ := latticeQuotientModule (K := K) hπ.ne_zero Λ'.1
  have hle' : Λ'.1 ≤ Λ.1 := hsplit ▸ le_sup_right
  have hleInv' := invSmulLattice_mono (K := K) hπ.ne_zero hle'
  set qMap := (Λ.1.comap (invSmulLattice K π Λ.1).subtype).mkQ
  set qMap' := (Λ'.1.comap (invSmulLattice K π Λ'.1).subtype).mkQ
  let embQ := latticeQuotientMap (K := K) hπ.ne_zero hle'
  let φ : superlatticeSubspace (K := K) hπ.ne_zero Λ'.1 Λtilde'.1 →ₗ[A ⧸ Ideal.span {π}]
      superlatticeSubspace (K := K) hπ.ne_zero Λ.1 Λsub :=
    { toFun := fun u ↦ ⟨embQ u.1, by
        rcases u with ⟨_, ⟨x, hx, rfl⟩⟩
        exact ⟨⟨x.1, hleInv' x.2⟩, Submodule.mem_sup_right hx, rfl⟩⟩
      map_add' := fun u v ↦ Subtype.ext (map_add embQ u.1 v.1)
      map_smul' := fun c u ↦ Subtype.ext (map_smul embQ c u.1) }
  have hbij : Function.Bijective φ := by
    constructor
    · rintro ⟨_, ⟨x₁, _, rfl⟩⟩ ⟨_, ⟨x₂, _, rfl⟩⟩ hEq
      apply Subtype.ext
      have hmemΛ : x₁.1 - x₂.1 ∈ Λ.1 :=
        (Submodule.Quotient.mk_eq_zero (Λ.1.comap (invSmulLattice K π Λ.1).subtype)).mp <| by
          change qMap (⟨x₁.1, hleInv' x₁.2⟩ - ⟨x₂.1, hleInv' x₂.2⟩) = 0
          rw [map_sub, sub_eq_zero]; exact congrArg Subtype.val hEq
      obtain ⟨_, hu, z, hz, huz⟩ := Submodule.mem_sup.mp (hsplit ▸ hmemΛ)
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu
      have ha0 : a = 0 := eq_zero_of_smul_mem_ambientKSpan hdisj <| by
        have := sub_mem (mem_ambientKSpan_of_invSmul (K := K) hπ.ne_zero (sub_mem x₁.2 x₂.2))
          (Submodule.subset_span hz)
        rwa [← huz, add_sub_cancel_right] at this
      subst ha0
      have h0' : qMap' (x₁ - x₂) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr (by simpa [← huz] using hz)
      rw [map_sub, sub_eq_zero] at h0'; exact h0'
    · rintro ⟨_, ⟨⟨x, hxInv⟩, hxSup, rfl⟩⟩
      obtain ⟨u, hu, y, hy, rfl⟩ := Submodule.mem_sup.mp hxSup
      refine ⟨⟨qMap' ⟨y, h'.2.1 hy⟩, ⟨⟨y, h'.2.1 hy⟩, hy, rfl⟩⟩, Subtype.ext ?_⟩
      change qMap ⟨y, hleInv' (h'.2.1 hy)⟩ = qMap ⟨u + y, hxInv⟩
      have h0 : qMap (⟨u + y, hxInv⟩ - ⟨y, hleInv' (h'.2.1 hy)⟩) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr <| by
          change (u + y) - y ∈ Λ.1; rw [add_sub_cancel_right]
          exact hsplit ▸ Submodule.mem_sup_left hu
      rw [map_sub, sub_eq_zero] at h0; exact h0.symm
  exact ⟨⟨hle₁, hle₂, (LinearEquiv.ofBijective φ hbij).finrank_eq.symm.trans h'.2.2⟩, hinter⟩

/-- **Type 2 fiber existence & intersection**: for `Λ̃' ∈ T_{𝔭, i-1}^{(r-1)}(Λ')` (`1 ≤ i`) and
`v ∈ π⁻¹ • Λ'`, `Λ_v := A • (π⁻¹ • ω₁ + v) ⊔ Λ̃'` lies in `T_{𝔭, i}(Λ)` with intersection `Λ̃'`. -/
public theorem heckeSplitType2_mem {r : ℕ} {π : A} (hπ : Irreducible π)
    [Finite (A ⧸ Ideal.span {π})] {i : ℕ} (hi : 1 ≤ i)
    {ω₁ : V} {Λ : RankLattice A V r} {Λ' : RankLattice A V (r - 1)}
    (hsplit : Λ.1 = (A ∙ ω₁) ⊔ Λ'.1) (hdisj : ω₁ ∉ ambientKSpan K Λ'.1)
    {Λtilde' : RankLattice A V (r - 1)} (hT' : Λtilde' ∈ heckeSuperlattices K π hπ (i - 1) Λ')
    (v : invSmulLattice K π Λ'.1) :
    let Λsub : Submodule A V := (A ∙ ((algebraMap A K π)⁻¹ • ω₁ + v.1)) ⊔ Λtilde'.1
    IsHeckeSuperlattice K π hπ i Λ.1 Λsub ∧
      Λsub ⊓ (ambientKSpan K Λ'.1).restrictScalars A = Λtilde'.1 := by
  intro Λsub
  have h' := (mem_heckeSuperlattices_iff (K := K) hπ).mp hT'
  have hπK := algebraMap_ne_zero_of_ne_zero (K := K) hπ.ne_zero
  have hgen_mem : (algebraMap A K π)⁻¹ • ω₁ + v.1 ∈ Λsub :=
    Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
  have hle₁ : Λ.1 ≤ Λsub := by
    rw [hsplit]; refine sup_le ?_ (h'.1.trans le_sup_right)
    rw [Submodule.span_singleton_le_iff_mem]
    have heq : ω₁ = π • ((algebraMap A K π)⁻¹ • ω₁ + v.1) - π • v.1 := by
      rw [smul_add, ← algebraMap_smul K π, smul_smul, mul_inv_cancel₀ hπK, one_smul,
        add_sub_cancel_right]
    exact heq ▸ sub_mem (Λsub.smul_mem π hgen_mem)
      (Submodule.mem_sup_right (h'.1 ((mem_invSmulLattice_iff (K := K) hπ.ne_zero).mp v.2)))
  have hle₂ : Λsub ≤ invSmulLattice K π Λ.1 := by
    refine sup_le ?_
      (h'.2.1.trans (invSmulLattice_mono (K := K) hπ.ne_zero (hsplit ▸ le_sup_right)))
    rw [Submodule.span_singleton_le_iff_mem, mem_invSmulLattice_iff (K := K) hπ.ne_zero,
      smul_add, ← algebraMap_smul K π, smul_smul, mul_inv_cancel₀ hπK, one_smul, hsplit]
    exact add_mem (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
      (Submodule.mem_sup_right ((mem_invSmulLattice_iff (K := K) hπ.ne_zero).mp v.2))
  have hinter : Λsub ⊓ (ambientKSpan K Λ'.1).restrictScalars A = Λtilde'.1 := by
    refine le_antisymm ?_ (le_inf le_sup_right fun x hx ↦
      mem_ambientKSpan_of_invSmul (K := K) hπ.ne_zero (h'.2.1 hx))
    intro x ⟨hxSup, hxK⟩
    obtain ⟨_, hu, y, hy, rfl⟩ := Submodule.mem_sup.mp hxSup
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu
    have ha0 : a = 0 := eq_zero_of_smul_mem_ambientKSpan hdisj <| by
      have hvK := mem_ambientKSpan_of_invSmul (K := K) hπ.ne_zero v.2
      have hyK := mem_ambientKSpan_of_invSmul (K := K) hπ.ne_zero (h'.2.1 hy)
      have hterm : a • ((algebraMap A K π)⁻¹ • ω₁) ∈ ambientKSpan K Λ'.1 := by
        have h1 := sub_mem (sub_mem hxK hyK) ((ambientKSpan K Λ'.1).smul_mem (algebraMap A K a) hvK)
        rwa [smul_add, add_sub_cancel_right, algebraMap_smul, add_sub_cancel_right] at h1
      have h2 := (ambientKSpan K Λ'.1).smul_mem (algebraMap A K π) hterm
      rwa [algebraMap_smul, smul_comm π a, ← algebraMap_smul K π, smul_smul,
        mul_inv_cancel₀ hπK, one_smul] at h2
    subst ha0; simpa using hy
  let _ : (Ideal.span {π}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hπ
  let _ : Field (A ⧸ Ideal.span {π}) := Ideal.Quotient.field (Ideal.span {π})
  let _ := latticeQuotientModule (K := K) hπ.ne_zero Λ.1
  have hT1 := heckeSplitType1_mem (K := K) hπ hsplit hdisj hT'
  let Λ₁ : Submodule A V := (A ∙ ω₁) ⊔ Λtilde'.1
  have hΛ₁_le : Λ₁ ≤ Λsub := sup_le (le_sup_left.trans (hsplit ▸ hle₁)) le_sup_right
  have hU₁_le : superlatticeSubspace (K := K) hπ.ne_zero Λ.1 Λ₁ ≤
      superlatticeSubspace (K := K) hπ.ne_zero Λ.1 Λsub := by
    rintro _ ⟨x, hx, rfl⟩; exact ⟨x, hΛ₁_le hx, rfl⟩
  let qMap := (Λ.1.comap (invSmulLattice K π Λ.1).subtype).mkQ
  let g0 := qMap ⟨(algebraMap A K π)⁻¹ • ω₁ + v.1, hle₂ hgen_mem⟩
  have hspan_eq : superlatticeSubspace (K := K) hπ.ne_zero Λ.1 Λsub =
      superlatticeSubspace (K := K) hπ.ne_zero Λ.1 Λ₁ ⊔ ((A ⧸ Ideal.span {π}) ∙ g0) := by
    refine le_antisymm ?_ (sup_le hU₁_le ((Submodule.span_singleton_le_iff_mem _ _).mpr
      ⟨⟨_, hle₂ hgen_mem⟩, hgen_mem, rfl⟩))
    rintro _ ⟨⟨x, hxInv⟩, hxSup, rfl⟩
    obtain ⟨_, hu, y, hy, rfl⟩ := Submodule.mem_sup.mp hxSup
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu
    have hyInv : y ∈ invSmulLattice K π Λ.1 := hle₂ (Submodule.mem_sup_right hy)
    have hqadd : qMap ⟨a • ((algebraMap A K π)⁻¹ • ω₁ + v.1) + y, hxInv⟩ =
        qMap ⟨y, hyInv⟩ + Ideal.Quotient.mk (Ideal.span {π}) a • g0 := by
      rw [Module.IsTorsionBy.mk_smul (isTorsionBy_latticeQuotient (K := K) hπ.ne_zero Λ.1) a,
        ← map_smul qMap, ← map_add qMap]
      congr 1; exact Subtype.ext (by change _ = y + a • _; abel_nf)
    rw [hqadd]
    exact Submodule.add_mem_sup ⟨⟨y, hyInv⟩, Submodule.mem_sup_right hy, rfl⟩
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  have hg0_notMem : g0 ∉ superlatticeSubspace (K := K) hπ.ne_zero Λ.1 Λ₁ := fun hmem ↦ by
    have hmem₁ := (mem_superlatticeSubspace_mk_iff (K := K) hπ.ne_zero hT1.1.1 _).mp hmem
    obtain ⟨_, hu, y, hy, heq⟩ := Submodule.mem_sup.mp hmem₁
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
    have h1 : (1 - π * c) • ω₁ = π • (y - v.1) := by
      have hmul := congrArg (π • ·) heq
      rw [smul_add, smul_add, smul_smul] at hmul
      have hπinv : π • ((algebraMap A K π)⁻¹ • ω₁) = ω₁ := by
        rw [← algebraMap_smul K π, smul_smul, mul_inv_cancel₀ hπK, one_smul]
      rw [hπinv] at hmul; rw [sub_smul, one_smul, smul_sub, ← sub_eq_zero]
      have h2 : ω₁ + π • v.1 - (π * c) • ω₁ - π • y = 0 := by rw [← hmul]; abel
      calc ω₁ - (π * c) • ω₁ - (π • y - π • v.1)
          = ω₁ + π • v.1 - (π * c) • ω₁ - π • y := by abel
        _ = 0 := h2
    have h0 : 1 - π * c = 0 := eq_zero_of_smul_mem_ambientKSpan hdisj <| h1.symm ▸ by
      rw [smul_sub]
      exact sub_mem (Submodule.subset_span ((mem_invSmulLattice_iff (K := K) hπ.ne_zero).mp
        (h'.2.1 hy))) (Submodule.subset_span ((mem_invSmulLattice_iff (K := K) hπ.ne_zero).mp v.2))
    exact hπ.not_isUnit (isUnit_iff_exists_inv.mpr ⟨c, (sub_eq_zero.mp h0).symm⟩)
  have : FiniteDimensional (A ⧸ Ideal.span {π})
      ((invSmulLattice K π Λ.1) ⧸ Λ.1.comap (invSmulLattice K π Λ.1).subtype) :=
    Module.Finite.equiv (latticeQuotientEquivPi (K := K) hπ.ne_zero Λ.2).symm
  have hdisj_sp : Disjoint (superlatticeSubspace (K := K) hπ.ne_zero Λ.1 Λ₁)
      ((A ⧸ Ideal.span {π}) ∙ g0) :=
    Submodule.disjoint_span_singleton.mpr fun h ↦ absurd h hg0_notMem
  have hdim_sup : Module.finrank (A ⧸ Ideal.span {π})
      (superlatticeSubspace (K := K) hπ.ne_zero Λ.1 Λsub) = i := by
    rw [hspan_eq]
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq
      (superlatticeSubspace (K := K) hπ.ne_zero Λ.1 Λ₁) ((A ⧸ Ideal.span {π}) ∙ g0)
    have hinf0 : Module.finrank (A ⧸ Ideal.span {π})
        ((superlatticeSubspace (K := K) hπ.ne_zero Λ.1 Λ₁ ⊓ ((A ⧸ Ideal.span {π}) ∙ g0) :
          Submodule (A ⧸ Ideal.span {π}) _)) = 0 := by rw [disjoint_iff.mp hdisj_sp]; simp
    have h1 : Module.finrank (A ⧸ Ideal.span {π})
        (superlatticeSubspace (K := K) hπ.ne_zero Λ.1 Λ₁) = i - 1 := hT1.1.2.2
    have h2 : Module.finrank (A ⧸ Ideal.span {π}) ((A ⧸ Ideal.span {π}) ∙ g0) = 1 :=
      finrank_span_singleton (fun h0 ↦ hg0_notMem (h0 ▸ zero_mem _))
    omega
  exact ⟨⟨hle₁, hle₂, hdim_sup⟩, hinter⟩

/-- **Type 2 fiber bijection**:
for `Λ̃' ∈ T_{𝔭, i-1}^{(r-1)}(Λ')` (`1 ≤ i`), the Type 2 superlattices `Λ̃ ∈ T_{𝔭, i}(Λ)`
with `Λ̃ ∩ (K • Λ') = Λ̃'` are in canonical bijection with `(π⁻¹ • Λ') / Λ̃'`. -/
public noncomputable def heckeSplitType2Equiv {r : ℕ} {π : A} (hπ : Irreducible π)
    [Finite (A ⧸ Ideal.span {π})] {i : ℕ} (hi : 1 ≤ i)
    {ω₁ : V} {Λ : RankLattice A V r} {Λ' : RankLattice A V (r - 1)}
    (hsplit : Λ.1 = (A ∙ ω₁) ⊔ Λ'.1) (hdisj : ω₁ ∉ ambientKSpan K Λ'.1)
    {Λtilde' : RankLattice A V (r - 1)} (hT' : Λtilde' ∈ heckeSuperlattices K π hπ (i - 1) Λ') :
    {Λtilde : RankLattice A V r // Λtilde ∈ heckeSuperlattices K π hπ i Λ ∧
      Λtilde.1 ⊓ (ambientKSpan K Λ'.1).restrictScalars A = Λtilde'.1} ≃
    ((invSmulLattice K π Λ'.1) ⧸ Λtilde'.1.comap (invSmulLattice K π Λ'.1).subtype) := by
  have h' := (mem_heckeSuperlattices_iff (K := K) hπ).mp hT'
  have hmk := fun v ↦ heckeSplitType2_mem (K := K) hπ hi hsplit hdisj hT' v
  have hv_le : ∀ v₁ v₂ : invSmulLattice K π Λ'.1, v₁.1 - v₂.1 ∈ Λtilde'.1 →
      (A ∙ ((algebraMap A K π)⁻¹ • ω₁ + v₁.1)) ⊔ Λtilde'.1 ≤
        (A ∙ ((algebraMap A K π)⁻¹ • ω₁ + v₂.1)) ⊔ Λtilde'.1 := fun v₁ v₂ hdiff ↦
    sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr <|
      (show ((algebraMap A K π)⁻¹ • ω₁ + v₂.1) + (v₁.1 - v₂.1) =
          (algebraMap A K π)⁻¹ • ω₁ + v₁.1 by abel) ▸
        add_mem (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
          (Submodule.mem_sup_right hdiff)) le_sup_right
  have hv_eq : ∀ v₁ v₂ : invSmulLattice K π Λ'.1,
      ((A ∙ ((algebraMap A K π)⁻¹ • ω₁ + v₁.1)) ⊔ Λtilde'.1 =
        (A ∙ ((algebraMap A K π)⁻¹ • ω₁ + v₂.1)) ⊔ Λtilde'.1) ↔ v₁.1 - v₂.1 ∈ Λtilde'.1 :=
    fun v₁ v₂ ↦ ⟨fun hEq ↦ (hmk v₂).2 ▸ ⟨(show ((algebraMap A K π)⁻¹ • ω₁ + v₁.1) -
        ((algebraMap A K π)⁻¹ • ω₁ + v₂.1) = v₁.1 - v₂.1 by abel) ▸ sub_mem
          (hEq ▸ Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
          (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)),
      mem_ambientKSpan_of_invSmul (K := K) hπ.ne_zero (sub_mem v₁.2 v₂.2)⟩,
      fun hdiff ↦ le_antisymm (hv_le v₁ v₂ hdiff)
        (hv_le v₂ v₁ (by simpa [neg_sub] using Λtilde'.1.neg_mem hdiff))⟩
  let toFiber : ((invSmulLattice K π Λ'.1) ⧸ Λtilde'.1.comap (invSmulLattice K π Λ'.1).subtype) →
      {Λtilde : RankLattice A V r // Λtilde ∈ heckeSuperlattices K π hπ i Λ ∧
        Λtilde.1 ⊓ (ambientKSpan K Λ'.1).restrictScalars A = Λtilde'.1} :=
    Quotient.lift (fun v : invSmulLattice K π Λ'.1 ↦
      ⟨⟨(A ∙ ((algebraMap A K π)⁻¹ • ω₁ + v.1)) ⊔ Λtilde'.1,
          isRankLattice_of_le_invSmulLattice (K := K) hπ.ne_zero Λ.2 (hmk v).1.1 (hmk v).1.2.1⟩,
        (mem_heckeSuperlattices_iff (K := K) hπ).mpr (hmk v).1, (hmk v).2⟩)
      fun v₁ v₂ hrel ↦ Subtype.ext <| Subtype.ext <| (hv_eq v₁ v₂).mpr <| neg_mem_iff.mp <| by
        have h1 : -v₁ + v₂ ∈ Λtilde'.1.comap (invSmulLattice K π Λ'.1).subtype :=
          (QuotientAddGroup.leftRel_apply).mp hrel
        simpa [sub_eq_add_neg, add_comm] using h1
  refine (Equiv.ofBijective toFiber ⟨fun q₁ q₂ hEq ↦ ?_, fun ⟨Λtilde, hT, hInt⟩ ↦ ?_⟩).symm
  · obtain ⟨v₁, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
    obtain ⟨v₂, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
    exact (Submodule.Quotient.eq _).mpr ((hv_eq v₁ v₂).mp (congrArg (fun z ↦ z.1.1) hEq))
  · have hdich := heckeSuperlattices_split_dichotomy (K := K) hπ hi hsplit hdisj hT
    dsimp only at hdich
    rcases hdich with ⟨hT1, _⟩ | ⟨_, v, hvInv', hEq⟩
    · exfalso
      have hEq' : heckeSplitRestriction (K := K) hπ hdisj
          (hsplit ▸ ((mem_heckeSuperlattices_iff (K := K) hπ).mp hT).1)
          (hsplit ▸ ((mem_heckeSuperlattices_iff (K := K) hπ).mp hT).2.1) = Λtilde' :=
        Subtype.ext hInt
      rw [hEq', mem_heckeSuperlattices_iff] at hT1
      have := h'.2.2.symm.trans hT1.2.2; omega
    · refine ⟨Submodule.Quotient.mk ⟨v, hvInv'⟩, Subtype.ext <| Subtype.ext ?_⟩
      change (A ∙ ((algebraMap A K π)⁻¹ • ω₁ + v)) ⊔ Λtilde'.1 = Λtilde.1
      rw [← hInt]; exact hEq.symm

@[simp] public theorem heckeSplitType2Equiv_symm_mk {r : ℕ} {π : A} (hπ : Irreducible π)
    [Finite (A ⧸ Ideal.span {π})] {i : ℕ} (hi : 1 ≤ i)
    {ω₁ : V} {Λ : RankLattice A V r} {Λ' : RankLattice A V (r - 1)}
    (hsplit : Λ.1 = (A ∙ ω₁) ⊔ Λ'.1) (hdisj : ω₁ ∉ ambientKSpan K Λ'.1)
    {Λtilde' : RankLattice A V (r - 1)} (hT' : Λtilde' ∈ heckeSuperlattices K π hπ (i - 1) Λ')
    (v : invSmulLattice K π Λ'.1) :
    (((heckeSplitType2Equiv (K := K) hπ hi hsplit hdisj hT').symm
      (Submodule.Quotient.mk v)).1 : Submodule A V) =
      (A ∙ ((algebraMap A K π)⁻¹ • ω₁ + v.1)) ⊔ Λtilde'.1 := by
  unfold heckeSplitType2Equiv
  rfl

/-- **Type 2 representative-set bijection**: for any subset `V_rep ⊆ π⁻¹ • Λ'` mapping bijectively
onto `(π⁻¹ • Λ') / Λ̃'` (e.g. a lift of a `k_𝔭`-complement of `Λ̃' / Λ'` in `(π⁻¹ • Λ') / Λ'`), the
Type 2 superlattices over `Λ̃'` are in bijection with `V_rep` via `v ↦ A • (π⁻¹ ω₁ + v) ⊔ Λ̃'`. -/
@[expose]
public noncomputable def heckeSplitType2EquivLift {r : ℕ} {π : A} (hπ : Irreducible π)
    [Finite (A ⧸ Ideal.span {π})] {i : ℕ} (hi : 1 ≤ i)
    {ω₁ : V} {Λ : RankLattice A V r} {Λ' : RankLattice A V (r - 1)}
    (hsplit : Λ.1 = (A ∙ ω₁) ⊔ Λ'.1) (hdisj : ω₁ ∉ ambientKSpan K Λ'.1)
    {Λtilde' : RankLattice A V (r - 1)} (hT' : Λtilde' ∈ heckeSuperlattices K π hπ (i - 1) Λ')
    (V_rep : Set (invSmulLattice K π Λ'.1))
    (hbij : Function.Bijective (fun v : V_rep ↦
      (Λtilde'.1.comap (invSmulLattice K π Λ'.1).subtype).mkQ v.1)) :
    V_rep ≃ {Λtilde : RankLattice A V r // Λtilde ∈ heckeSuperlattices K π hπ i Λ ∧
      Λtilde.1 ⊓ (ambientKSpan K Λ'.1).restrictScalars A = Λtilde'.1} :=
  (Equiv.ofBijective _ hbij).trans (heckeSplitType2Equiv (K := K) hπ hi hsplit hdisj hT').symm

@[simp] public theorem heckeSplitType2EquivLift_apply {r : ℕ} {π : A} (hπ : Irreducible π)
    [Finite (A ⧸ Ideal.span {π})] {i : ℕ} (hi : 1 ≤ i)
    {ω₁ : V} {Λ : RankLattice A V r} {Λ' : RankLattice A V (r - 1)}
    (hsplit : Λ.1 = (A ∙ ω₁) ⊔ Λ'.1) (hdisj : ω₁ ∉ ambientKSpan K Λ'.1)
    {Λtilde' : RankLattice A V (r - 1)} (hT' : Λtilde' ∈ heckeSuperlattices K π hπ (i - 1) Λ')
    (V_rep : Set (invSmulLattice K π Λ'.1))
    (hbij : Function.Bijective (fun v : V_rep ↦
      (Λtilde'.1.comap (invSmulLattice K π Λ'.1).subtype).mkQ v.1)) (v : V_rep) :
    ((heckeSplitType2EquivLift (K := K) hπ hi hsplit hdisj hT' V_rep hbij v).1 : Submodule A V) =
      (A ∙ ((algebraMap A K π)⁻¹ • ω₁ + v.1.1)) ⊔ Λtilde'.1 :=
  heckeSplitType2Equiv_symm_mk (K := K) hπ hi hsplit hdisj hT' v.1

/-- Cardinality of the Type 2 fiber equals `P ^ (r - i)` whenever `1 ≤ i ≤ r`. -/
public theorem card_heckeSplitType2_fiber {r : ℕ} {π : A} (hπ : Irreducible π)
    [Finite (A ⧸ Ideal.span {π})] {i : ℕ} (hi : 1 ≤ i) (hir : i ≤ r)
    {ω₁ : V} {Λ : RankLattice A V r} {Λ' : RankLattice A V (r - 1)}
    (hsplit : Λ.1 = (A ∙ ω₁) ⊔ Λ'.1) (hdisj : ω₁ ∉ ambientKSpan K Λ'.1)
    {Λtilde' : RankLattice A V (r - 1)} (hT' : Λtilde' ∈ heckeSuperlattices K π hπ (i - 1) Λ') :
    Nat.card {Λtilde : RankLattice A V r // Λtilde ∈ heckeSuperlattices K π hπ i Λ ∧
      Λtilde.1 ⊓ (ambientKSpan K Λ'.1).restrictScalars A = Λtilde'.1} =
      Nat.card (A ⧸ Ideal.span {π}) ^ (r - i) := by
  have h' := (mem_heckeSuperlattices_iff (K := K) hπ).mp hT'
  rw [Nat.card_congr (heckeSplitType2Equiv (K := K) hπ hi hsplit hdisj hT')]
  let _ : (Ideal.span {π}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hπ
  let _ : Field (A ⧸ Ideal.span {π}) := Ideal.Quotient.field (Ideal.span {π})
  let _ := latticeQuotientModule (K := K) hπ.ne_zero Λ'.1
  have : FiniteDimensional (A ⧸ Ideal.span {π})
      ((invSmulLattice K π Λ'.1) ⧸ Λ'.1.comap (invSmulLattice K π Λ'.1).subtype) :=
    Module.Finite.equiv (latticeQuotientEquivPi (K := K) hπ.ne_zero Λ'.2).symm
  let W' := superlatticeSubspace (K := K) hπ.ne_zero Λ'.1 Λtilde'.1
  have e3 : (((invSmulLattice K π Λ'.1) ⧸ Λ'.1.comap (invSmulLattice K π Λ'.1).subtype) ⧸ W') ≃+
      ((invSmulLattice K π Λ'.1) ⧸ Λtilde'.1.comap (invSmulLattice K π Λ'.1).subtype) :=
    (QuotientAddGroup.quotientAddEquivOfEq (by ext _; exact Iff.rfl)).trans
      (Submodule.quotientQuotientEquivQuotient
        (Λ'.1.comap (invSmulLattice K π Λ'.1).subtype)
        (Λtilde'.1.comap (invSmulLattice K π Λ'.1).subtype) (Submodule.comap_mono h'.1)).toAddEquiv
  rw [← Nat.card_congr e3.toEquiv, Module.natCard_eq_pow_finrank (K := A ⧸ Ideal.span {π})]; congr 1
  have hrk := Submodule.finrank_quotient_add_finrank W'
  rw [finrank_latticeQuotient (K := K) hπ Λ'.2, h'.2.2] at hrk; omega

/-- **Boundary divisor pushforward identity**:
pushforward of `T_{𝔭, i}^{(r)}([Λ])` along `Λ̃ ↦ Λ̃ ∩ (K • Λ')` equals
`T_{𝔭, i}^{(r-1)}([Λ']) + P^{r - i} • T_{𝔭, i-1}^{(r-1)}([Λ'])`. -/
public theorem heckeDivisorOp_split_pushforward {r : ℕ} {π : A} (hπ : Irreducible π)
    [Finite (A ⧸ Ideal.span {π})] {i : ℕ} (hi : 1 ≤ i) (hir : i < r)
    {ω₁ : V} {Λ : RankLattice A V r} {Λ' : RankLattice A V (r - 1)}
    (hsplit : Λ.1 = (A ∙ ω₁) ⊔ Λ'.1) (hdisj : ω₁ ∉ ambientKSpan K Λ'.1)
    (proj : RankLattice A V r → RankLattice A V (r - 1))
    (hproj : ∀ Λtilde ∈ heckeSuperlattices K π hπ i Λ,
      (proj Λtilde).1 = Λtilde.1 ⊓ (ambientKSpan K Λ'.1).restrictScalars A) :
    Finsupp.lmapDomain ℤ ℤ proj (heckeDivisorOp K π hπ i (Finsupp.single Λ 1)) =
      heckeDivisorOp K π hπ i (Finsupp.single Λ' 1) +
        (Nat.card (A ⧸ Ideal.span {π}) ^ (r - i) : ℤ) •
          heckeDivisorOp K π hπ (i - 1) (Finsupp.single Λ' 1) := by
  classical
  ext M'
  rw [heckeDivisorOp_single, map_sum, Finsupp.add_apply, Finsupp.smul_apply,
    heckeDivisorOp_single, heckeDivisorOp_single, Finsupp.finsetSum_apply,
    Finsupp.finsetSum_apply, Finsupp.finsetSum_apply]
  simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Finsupp.single_apply, smul_eq_mul]
  have hlhs : (∑ Λtilde ∈ heckeSuperlattices K π hπ i Λ, if proj Λtilde = M' then (1 : ℤ) else 0) =
      (((heckeSuperlattices K π hπ i Λ).filter (fun Λtilde ↦ proj Λtilde = M')).card : ℤ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
  rw [hlhs, Finset.sum_ite_eq', Finset.sum_ite_eq']
  have hnot_both : ¬ (M' ∈ heckeSuperlattices K π hπ i Λ' ∧
      M' ∈ heckeSuperlattices K π hπ (i - 1) Λ') := fun ⟨h1, h2⟩ ↦ by
    rw [mem_heckeSuperlattices_iff] at h1 h2; have := h1.2.2.symm.trans h2.2.2; omega
  by_cases h1 : M' ∈ heckeSuperlattices K π hπ i Λ'
  · have h2 : M' ∉ heckeSuperlattices K π hπ (i - 1) Λ' := fun h ↦ hnot_both ⟨h1, h⟩
    simp only [h1, h2, ↓reduceIte, mul_zero, add_zero]
    have hT1 := heckeSplitType1_mem (K := K) hπ hsplit hdisj h1
    let Λ₀ : RankLattice A V r := ⟨(A ∙ ω₁) ⊔ M'.1,
      isRankLattice_of_le_invSmulLattice (K := K) hπ.ne_zero Λ.2 hT1.1.1 hT1.1.2.1⟩
    have hfilt : (heckeSuperlattices K π hπ i Λ).filter (fun Λtilde ↦ proj Λtilde = M') = {Λ₀} := by
      ext Λtilde; rw [Finset.mem_filter, Finset.mem_singleton]
      refine ⟨fun ⟨hT, hpM⟩ ↦ ?_, fun hEq ↦ hEq ▸ ?_⟩
      · have hInt : Λtilde.1 ⊓ (ambientKSpan K Λ'.1).restrictScalars A = M'.1 := by
          rw [← hproj Λtilde hT, hpM]
        have hdich := heckeSuperlattices_split_dichotomy (K := K) hπ hi hsplit hdisj hT
        dsimp only at hdich
        rcases hdich with ⟨_, hEq⟩ | ⟨hT2, _⟩
        · exact Subtype.ext (hEq.trans (congrArg ((A ∙ ω₁) ⊔ ·) hInt))
        · exact absurd ((Subtype.ext hInt : heckeSplitRestriction (K := K) hπ hdisj
            (hsplit ▸ ((mem_heckeSuperlattices_iff (K := K) hπ).mp hT).1)
            (hsplit ▸ ((mem_heckeSuperlattices_iff (K := K) hπ).mp hT).2.1) = M') ▸ hT2) h2
      · have hmem₀ : Λ₀ ∈ heckeSuperlattices K π hπ i Λ :=
          (mem_heckeSuperlattices_iff (K := K) hπ).mpr hT1.1
        exact ⟨hmem₀, Subtype.ext ((hproj Λ₀ hmem₀).trans hT1.2)⟩
    rw [hfilt, Finset.card_singleton, Nat.cast_one]
  · by_cases h2 : M' ∈ heckeSuperlattices K π hπ (i - 1) Λ'
    · simp only [h1, h2, ↓reduceIte, zero_add, mul_one]
      have e : {Λtilde : RankLattice A V r //
            Λtilde ∈ (heckeSuperlattices K π hπ i Λ).filter (fun Λtilde ↦ proj Λtilde = M')} ≃
          {Λtilde : RankLattice A V r // Λtilde ∈ heckeSuperlattices K π hπ i Λ ∧
            Λtilde.1 ⊓ (ambientKSpan K Λ'.1).restrictScalars A = M'.1} :=
        Equiv.subtypeEquivRight fun Λtilde ↦ by
          rw [Finset.mem_filter]
          exact ⟨fun ⟨hT, hp⟩ ↦ ⟨hT, (hproj Λtilde hT).symm.trans (congrArg Subtype.val hp)⟩,
            fun ⟨hT, hInt⟩ ↦ ⟨hT, Subtype.ext ((hproj Λtilde hT).trans hInt)⟩⟩
      have hcard : ((heckeSuperlattices K π hπ i Λ).filter (fun Λtilde ↦ proj Λtilde = M')).card =
          Nat.card (A ⧸ Ideal.span {π}) ^ (r - i) := by
        rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, Nat.card_congr e,
          card_heckeSplitType2_fiber (K := K) hπ hi (le_of_lt hir) hsplit hdisj h2]
      rw [hcard, Nat.cast_pow]
    · simp only [h1, h2, ↓reduceIte, mul_zero, add_zero]
      have hemp : (heckeSuperlattices K π hπ i Λ).filter (fun Λtilde ↦ proj Λtilde = M') = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun Λtilde hT hp ↦ by
          have hInt : Λtilde.1 ⊓ (ambientKSpan K Λ'.1).restrictScalars A = M'.1 := by
            rw [← hproj Λtilde hT, hp]
          have hdich := heckeSuperlattices_split_dichotomy (K := K) hπ hi hsplit hdisj hT
          dsimp only at hdich
          have hEq' : heckeSplitRestriction (K := K) hπ hdisj
              (hsplit ▸ ((mem_heckeSuperlattices_iff (K := K) hπ).mp hT).1)
              (hsplit ▸ ((mem_heckeSuperlattices_iff (K := K) hπ).mp hT).2.1) = M' :=
            Subtype.ext hInt
          rcases hdich with ⟨hT1, _⟩ | ⟨hT2, _⟩
          · exact h1 (hEq' ▸ hT1)
          · exact h2 (hEq' ▸ hT2)
      rw [hemp, Finset.card_empty, Nat.cast_zero]

end SplitLattice

end DrinfeldModular
