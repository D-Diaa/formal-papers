/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.Padic.GeneralLinearSatakeHecke.CartanIwasawaCosets
public import PaperLib.AlgebraicGeometry.BlasiusRogawskiEichlerShimura.SphericalMinusculeHecke
public import PaperLib.NumberTheory.Langlands.SatakeIsomorphismGLn.SphericalHeckeIwahori
public import Mathlib.Basic.Complex.Basic
public import Mathlib.NumberTheory.Padics.LocalField
public import TauCeti.NumberTheory.LocalField.Padic

import TauCeti.RingTheory.DiscreteValuationRing.Sphere
import TauCeti.RingTheory.Valuation.ValuationRing

/-!
# Iwasawa Double-Coset Fiber Counts and Minuscule Hecke Operators for `GL_n(F)`

Over a nonarchimedean local field `F` with ring of integers `𝒪[F]`, uniformizer `π`, and
residue field cardinality `q = Nat.card 𝓀[F]`, this module computes unipotent Iwasawa-fiber
cardinalities in Cartan double cosets `K₀ π^λ K₀`, connects them to the combinatorial Satake
coefficient formula, and supplies dominant-coweight and double-coset wrappers around
`SphericalMinusculeHecke`:

* **Row-monotone unipotent coset counts**: `rowMonotoneUnipotentSet`,
  `mem_rowMonotoneUnipotentSet_iff`, `mul_mem_rowMonotoneUnipotentSet_of_mem_integral`,
  `mem_rowMonotoneUnipotentSet_coset_iff_out`, `card_upperUnitriangular_quot_rowMonotone`, and
  `card_upperUnitriangular_quot_subset_rowMonotone` counting cosets
  in `N(F) / N(𝒪[F])` lying in `rowMonotoneUnipotentSet π m` as `q^{∑_{i<j} m(i, j)}`.
* **Cartan-Iwasawa membership and leading fiber**:
  `cartanDiag_mul_upperUnitriangular_mem_doubleCoset_iff` (`π^λ u ∈ K₀ π^λ K₀` iff
  `π^{λ_i - λ_j} u_{ij} ∈ 𝒪[F]`), `satakeTransform_single_coeff_eq`, and
  `card_iwasawa_fiber_cartanDoubleCoset_self` (`q^{⟨2ρ, λ⟩}`), reusing
  `NumberTheory.HyperbolaSatakeProth.exists_cartanDiag_mul_upperUnitriangular_rep`.
* **Minuscule dominant coweights and double cosets**: `minusculeDominantCoweight`,
  `minusculeDominantCoweight_val`, `minusculeDominantCoweight_apply`,
  `sum_minusculeDominantCoweight`, `twoRhoPairing_minusculeDominantCoweight` (`k(n - k)`),
  `minusculeDoubleCoset`, `minusculeHeckeElem_eq_single_minusculeDoubleCoset`, and
  `card_iwasawa_fiber_minuscule` built on `Matrix.GeneralLinearGroup.minusculeCoweight`,
  `minusculeDiag`, and `minusculeHeckeElem`.
* **Non-degenerate sanity check**: verified privately over `ℚ_[2]`.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## References

* I. Satake, *Theory of spherical functions on reductive algebraic groups over $p$-adic fields*,
  Publ. Math. IHÉS 18 (1963), 5–69.
* B. Gross, *On the Satake isomorphism*, Galois Representations in Arithmetic Algebraic Geometry,
  LMS Lecture Notes 254 (1998), 223–237.
-/

public section

open Matrix ValuativeRel IsNonarchimedeanLocalField
open Matrix.GeneralLinearGroup
open scoped Pointwise HeckeCosetModule

namespace PaperLib.RepresentationTheory.Padic.GeneralLinearSatakeHecke

/-! ### 1. Row-Monotone Unipotent Coset Counts and Leading Iwasawa Fiber -/

section UnipotentCosetCountsAlgebraic

variable {F : Type*} [Field F] [ValuativeRel F]

/-- Upper-unitriangular matrices `u ∈ N(F)` whose `(i, j)`-entry (`i < j`) lies in
`π^{-m i j} 𝒪[F]`. -/
def rowMonotoneUnipotentSet {n : ℕ} (π : Fˣ) (m : Fin n → Fin n → ℕ) :
    Set (TauCeti.upperUnitriangularGroup (Fin n) F) :=
  {u | ∀ i j : Fin n, i < j →
    (π : F) ^ (m i j) * ((u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j ∈ 𝒪[F]}

/-- Definitional unfolding of `rowMonotoneUnipotentSet`. -/
theorem rowMonotoneUnipotentSet_def {n : ℕ} (π : Fˣ) (m : Fin n → Fin n → ℕ) :
    rowMonotoneUnipotentSet π m =
      {u : TauCeti.upperUnitriangularGroup (Fin n) F | ∀ i j : Fin n, i < j →
        (π : F) ^ (m i j) * ((u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j ∈ 𝒪[F]} := by
  dsimp only [rowMonotoneUnipotentSet]

/-- Membership characterization for `rowMonotoneUnipotentSet`. -/
@[grind =]
theorem mem_rowMonotoneUnipotentSet_iff {n : ℕ} (π : Fˣ) (m : Fin n → Fin n → ℕ)
    (u : TauCeti.upperUnitriangularGroup (Fin n) F) :
    u ∈ rowMonotoneUnipotentSet π m ↔
      ∀ i j : Fin n, i < j →
        (π : F) ^ (m i j) * ((u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j ∈ 𝒪[F] := by
  rw [rowMonotoneUnipotentSet_def]; rfl

end UnipotentCosetCountsAlgebraic

section UnipotentCosetCounts

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Right multiplication by `N(𝒪[F])` preserves `rowMonotoneUnipotentSet π m` when `m` is
row-monotone. -/
theorem mul_mem_rowMonotoneUnipotentSet_of_mem_integral {n : ℕ} {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) {m : Fin n → Fin n → ℕ}
    (hm_mono : ∀ i l j : Fin n, i < l → l < j → m i l ≤ m i j)
    {u k : TauCeti.upperUnitriangularGroup (Fin n) F}
    (hu : u ∈ rowMonotoneUnipotentSet π m)
    (hk : k ∈ integralUpperUnitriangularSubgroup F n) :
    u * k ∈ rowMonotoneUnipotentSet π m := by
  rw [mem_integralUpperUnitriangularSubgroup_iff] at hk
  rw [mem_rowMonotoneUnipotentSet_iff] at hu ⊢
  have hπ_int : (π : F) ∈ 𝒪[F] := by
    rw [TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg,
      (TauCeti.isUniformizer_def π).mp hπ, toAdd_ofAdd]; omega
  intro i j hij
  rw [Subgroup.coe_mul, Units.val_mul, Matrix.mul_apply, Finset.mul_sum]
  refine sum_mem fun l _ ↦ ?_
  rcases lt_trichotomy l i with hli | rfl | hil
  · rw [(TauCeti.UpperUnitriangularGroup.isUpperTriangular u) hli, zero_mul, mul_zero]
    exact zero_mem _
  · rw [TauCeti.UpperUnitriangularGroup.apply_diag u l, one_mul]
    exact mul_mem ((𝒪[F]).pow_mem hπ_int _) (hk.1 l j)
  · rcases lt_trichotomy l j with hlj | rfl | hjl
    · have hu_il := hu i l hil
      have hk_lj := hk.1 l j
      have hpow : (π : F) ^ m i j = (π : F) ^ (m i j - m i l) * (π : F) ^ m i l := by
        rw [← pow_add, Nat.sub_add_cancel (hm_mono i l j hil hlj)]
      rw [hpow, mul_assoc ((π : F) ^ (m i j - m i l)),
        ← mul_assoc ((π : F) ^ m i l) (((u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i l)]
      exact mul_mem ((𝒪[F]).pow_mem hπ_int _) (mul_mem hu_il hk_lj)
    · rw [TauCeti.UpperUnitriangularGroup.apply_diag k l, mul_one]
      exact hu i l hij
    · rw [(TauCeti.UpperUnitriangularGroup.isUpperTriangular k) hjl, mul_zero, mul_zero]
      exact zero_mem _

private noncomputable def rowMonotoneRepMat {n : ℕ} (π : Fˣ) (m : Fin n → Fin n → ℕ)
    (r : ∀ i j : Fin n, i < j → 𝒪[F] ⧸ (𝓂[F] ^ (m i j) : Ideal 𝒪[F])) :
    Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i j ↦
    if h : i < j then ((Quotient.out (r i j h) : 𝒪[F]) : F) / (π : F) ^ (m i j)
    else if i = j then 1 else 0

private lemma isUpperUnitriangular_rowMonotoneRepMat {n : ℕ} (π : Fˣ) (m : Fin n → Fin n → ℕ)
    (r : ∀ i j : Fin n, i < j → 𝒪[F] ⧸ (𝓂[F] ^ (m i j) : Ideal 𝒪[F])) :
    (rowMonotoneRepMat π m r).IsUpperUnitriangular := by
  rw [Matrix.isUpperUnitriangular_def]
  refine ⟨fun i j (hji : j < i) ↦ ?_, fun i ↦ ?_⟩
  · simp [rowMonotoneRepMat, not_lt.mpr hji.le, hji.ne']
  · simp [rowMonotoneRepMat]

private noncomputable def rowMonotoneRep {n : ℕ} (π : Fˣ) (m : Fin n → Fin n → ℕ)
    (r : ∀ i j : Fin n, i < j → 𝒪[F] ⧸ (𝓂[F] ^ (m i j) : Ideal 𝒪[F])) :
    TauCeti.upperUnitriangularGroup (Fin n) F :=
  ⟨(isUpperUnitriangular_rowMonotoneRepMat π m r).toGL,
    TauCeti.UpperUnitriangularGroup.toGL_mem_upperUnitriangularGroup _⟩

private lemma coe_rowMonotoneRep_lt {n : ℕ} (π : Fˣ) (m : Fin n → Fin n → ℕ)
    (r : ∀ i j : Fin n, i < j → 𝒪[F] ⧸ (𝓂[F] ^ (m i j) : Ideal 𝒪[F])) {i j : Fin n}
    (hij : i < j) :
    ((rowMonotoneRep π m r : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j =
      ((Quotient.out (r i j hij) : 𝒪[F]) : F) / (π : F) ^ (m i j) := by
  rw [rowMonotoneRep, Matrix.IsUpperUnitriangular.coe_toGL]
  simp [rowMonotoneRepMat, hij]

private lemma rowMonotoneRep_mem {n : ℕ} (π : Fˣ) (m : Fin n → Fin n → ℕ)
    (r : ∀ i j : Fin n, i < j → 𝒪[F] ⧸ (𝓂[F] ^ (m i j) : Ideal 𝒪[F])) :
    rowMonotoneRep π m r ∈ rowMonotoneUnipotentSet π m := by
  rw [mem_rowMonotoneUnipotentSet_iff]
  intro i j hij
  rw [coe_rowMonotoneRep_lt π m r hij, mul_div_cancel₀ _ (pow_ne_zero _ π.ne_zero)]
  exact Subtype.prop _

private lemma rowMonotoneRep_eq_of_leftRel {n : ℕ} {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (m : Fin n → Fin n → ℕ)
    {r₁ r₂ : ∀ i j : Fin n, i < j → 𝒪[F] ⧸ (𝓂[F] ^ (m i j) : Ideal 𝒪[F])}
    (heq : QuotientGroup.mk (s := integralUpperUnitriangularSubgroup F n) (rowMonotoneRep π m r₁) =
      QuotientGroup.mk (s := integralUpperUnitriangularSubgroup F n) (rowMonotoneRep π m r₂)) :
    r₁ = r₂ := by
  rw [QuotientGroup.eq] at heq
  set k : TauCeti.upperUnitriangularGroup (Fin n) F :=
    (rowMonotoneRep π m r₁)⁻¹ * rowMonotoneRep π m r₂
  have hk_int : k ∈ integralUpperUnitriangularSubgroup F n := heq
  have hr_eq : rowMonotoneRep π m r₂ = rowMonotoneRep π m r₁ * k := by dsimp [k]; group
  obtain ⟨ϖ, hϖ_irr, hϖ_eq⟩ := (TauCeti.isUniformizer_iff_exists_irreducible (K := F) π).mp hπ
  have hpi_pow_mem_ideal (d : ℕ) (x : F) (hx : x ∈ 𝒪[F]) :
      (⟨(π : F) ^ d * x, (𝒪[F]).mul_mem ((𝒪[F]).pow_mem (hϖ_eq ▸ ϖ.2) d) hx⟩ : 𝒪[F]) ∈
        𝓂[F] ^ d := by
    have him : ((ϖ ^ d * ⟨x, hx⟩ : 𝒪[F]) : F) ∈ ((↑) : 𝒪[F] → F) '' ↑(𝓂[F] ^ d) := by
      rw [hϖ_irr.image_maximalIdeal_pow_eq_smul d]; exact ⟨x, hx, by simp [smul_eq_mul]⟩
    obtain ⟨y, hy, hy_eq⟩ := him
    have hin : (ϖ ^ d * ⟨x, hx⟩ : 𝒪[F]) ∈ 𝓂[F] ^ d := (Subtype.ext hy_eq) ▸ hy
    convert hin using 1; ext; simp [hϖ_eq]
  have hstrong : ∀ d : ℕ, ∀ i j : Fin n, (hij : i < j) → j.1 - i.1 ≤ d →
      r₁ i j hij = r₂ i j hij ∧
      ((k : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j = 0 := by
    intro d
    induction d with
    | zero => intro i j hij hle; exfalso; have := Fin.lt_def.mp hij; omega
    | succ d ih =>
      intro i j hij hle
      have hmul_ij : ((rowMonotoneRep π m r₂ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j =
          ((rowMonotoneRep π m r₁ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j +
          ((k : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j := by
        rw [hr_eq, Subgroup.coe_mul, Units.val_mul, Matrix.mul_apply]
        have hsum : (∑ l : Fin n,
            ((rowMonotoneRep π m r₁ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i l *
            ((k : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) l j) =
            ((rowMonotoneRep π m r₁ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j +
            ((k : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.ne', Finset.mem_univ j⟩),
            Finset.sum_eq_zero (fun l hl ↦ by
              have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
              have hli : l ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
              rcases lt_or_gt_of_ne hli with hlt | hgt
              · rw [(TauCeti.UpperUnitriangularGroup.isUpperTriangular (rowMonotoneRep π m r₁))
                  hlt, zero_mul]
              · rcases lt_or_gt_of_ne hlj with hlj_lt | hlj_gt
                · have hli_lt : i.1 < l.1 := Fin.lt_def.mp hgt
                  have hlj_lt' : j.1 - l.1 ≤ d := by omega
                  have hih := (ih l j hlj_lt hlj_lt').2
                  rw [hih, mul_zero]
                · rw [(TauCeti.UpperUnitriangularGroup.isUpperTriangular k) hlj_gt, mul_zero]),
            add_zero, TauCeti.UpperUnitriangularGroup.apply_diag (rowMonotoneRep π m r₁) i,
            TauCeti.UpperUnitriangularGroup.apply_diag k j, one_mul, mul_one, add_comm]
        exact hsum
      have hdiff : ((Quotient.out (r₂ i j hij) : 𝒪[F]) : F) -
          ((Quotient.out (r₁ i j hij) : 𝒪[F]) : F) =
          (π : F) ^ (m i j) * ((k : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j := by
        have hm1 : (π : F) ^ (m i j) *
            ((rowMonotoneRep π m r₂ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j =
            (π : F) ^ (m i j) *
              (((rowMonotoneRep π m r₁ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j +
                ((k : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j) :=
          congrArg ((π : F) ^ (m i j) * ·) hmul_ij
        rw [coe_rowMonotoneRep_lt π m r₁ hij, coe_rowMonotoneRep_lt π m r₂ hij, mul_add,
          mul_div_cancel₀ _ (pow_ne_zero _ π.ne_zero),
          mul_div_cancel₀ _ (pow_ne_zero _ π.ne_zero)] at hm1
        exact eq_sub_of_add_eq' hm1.symm |>.symm
      have hk_int' : ∀ i j : Fin n,
          ((k : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j ∈ 𝒪[F] :=
        ((mem_integralUpperUnitriangularSubgroup_iff k).mp hk_int).1
      have hmem_id : Quotient.out (r₂ i j hij) - Quotient.out (r₁ i j hij) ∈
          (𝓂[F] ^ (m i j) : Ideal 𝒪[F]) := by
        have hpi := hpi_pow_mem_ideal (m i j) _ (hk_int' i j)
        convert hpi using 1; ext; exact hdiff
      have hr12 : r₁ i j hij = r₂ i j hij := by
        rw [← Quotient.out_eq (r₁ i j hij), ← Quotient.out_eq (r₂ i j hij)]
        exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem (Quotient.out (r₁ i j hij))
          (Quotient.out (r₂ i j hij))).mpr (by simpa using neg_mem hmem_id)
      refine ⟨hr12, ?_⟩
      have hdiff0 : (π : F) ^ (m i j) *
          ((k : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j = 0 := by
        rw [← hdiff, hr12, sub_self]
      exact (mul_eq_zero.mp hdiff0).resolve_left (pow_ne_zero _ π.ne_zero)
  funext i j hij
  exact (hstrong (j.1 - i.1) i j hij le_rfl).1

private noncomputable def buildRowMonotoneEntry {n : ℕ} (π : Fˣ) (m : Fin n → Fin n → ℕ)
    (u : TauCeti.upperUnitriangularGroup (Fin n) F) : ℕ → Fin n → Fin n → F
  | 0, _, _ => 0
  | d + 1, i, j => by
    classical
    exact
      let corr : F := ∑ l : Fin n,
        if i < l ∧ l < j then
          ((u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i l * buildRowMonotoneEntry π m u d l j
        else 0
      let x : F := (π : F) ^ (m i j) *
        (((u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j + corr)
      if i < j ∧ j.1 - i.1 ≤ d + 1 then
        if hx : x ∈ 𝒪[F] then
          (((Quotient.out (Ideal.Quotient.mk (𝓂[F] ^ (m i j)) ⟨x, hx⟩) : 𝒪[F]) : F) - x) /
            (π : F) ^ (m i j)
        else 0
      else 0

private lemma buildRowMonotoneEntry_succ {n : ℕ} (π : Fˣ) (m : Fin n → Fin n → ℕ)
    (u : TauCeti.upperUnitriangularGroup (Fin n) F) (d : ℕ) (i j : Fin n) :
    buildRowMonotoneEntry π m u (d + 1) i j =
      by
        classical
        exact
          let corr : F := ∑ l : Fin n,
            if i < l ∧ l < j then
              ((u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i l *
                buildRowMonotoneEntry π m u d l j
            else 0
          let x : F := (π : F) ^ (m i j) *
            (((u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j + corr)
          if i < j ∧ j.1 - i.1 ≤ d + 1 then
            if hx : x ∈ 𝒪[F] then
              (((Quotient.out (Ideal.Quotient.mk (𝓂[F] ^ (m i j)) ⟨x, hx⟩) : 𝒪[F]) : F) - x) /
                (π : F) ^ (m i j)
            else 0
          else 0 := rfl

private lemma exists_rowMonotoneRep_eq_leftCoset {n : ℕ} {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) {m : Fin n → Fin n → ℕ}
    (hm_mono : ∀ i l j : Fin n, i < l → l < j → m i l ≤ m i j)
    {u : TauCeti.upperUnitriangularGroup (Fin n) F}
    (hu : u ∈ rowMonotoneUnipotentSet π m) :
    ∃ r : ∀ i j : Fin n, i < j → 𝒪[F] ⧸ (𝓂[F] ^ (m i j) : Ideal 𝒪[F]),
      QuotientGroup.mk (s := integralUpperUnitriangularSubgroup F n) u =
        QuotientGroup.mk (s := integralUpperUnitriangularSubgroup F n)
          (rowMonotoneRep π m r) := by
  classical
  rw [mem_rowMonotoneUnipotentSet_iff] at hu
  obtain ⟨ϖ, hϖ_irr, hϖ_eq⟩ := (TauCeti.isUniformizer_iff_exists_irreducible (K := F) π).mp hπ
  have hπ_int : (π : F) ∈ 𝒪[F] := by
    rw [TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg,
      (TauCeti.isUniformizer_def π).mp hπ, toAdd_ofAdd]; omega
  let buildEntry := buildRowMonotoneEntry π m u
  have hbuild_indep : ∀ (d₁ d₂ : ℕ) (i j : Fin n), j.1 - i.1 ≤ d₁ → j.1 - i.1 ≤ d₂ →
      buildEntry d₁ i j = buildEntry d₂ i j := by
    intro d₁
    induction d₁ with
    | zero =>
      intro d₂ i j h1 _
      cases d₂ with
      | zero => rfl
      | succ d₂' =>
        rw [show buildEntry 0 i j = 0 from rfl,
          show buildEntry (d₂' + 1) i j = _ from buildRowMonotoneEntry_succ π m u d₂' i j,
          ite_eq_right_iff.mpr fun h ↦ by have := Fin.lt_def.mp h.1; omega]
    | succ d₁ ih =>
      intro d₂ i j h1 h2
      cases d₂ with
      | zero =>
        rw [show buildEntry 0 i j = 0 from rfl,
          show buildEntry (d₁ + 1) i j = _ from buildRowMonotoneEntry_succ π m u d₁ i j,
          ite_eq_right_iff.mpr fun h ↦ by have := Fin.lt_def.mp h.1; omega]
      | succ d₂' =>
        by_cases hij : i < j
        · have hcorr : (∑ l : Fin n, if i < l ∧ l < j then
              ((u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i l * buildEntry d₁ l j else 0) =
              (∑ l : Fin n, if i < l ∧ l < j then
              ((u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i l * buildEntry d₂' l j else 0) :=
            Finset.sum_congr rfl fun l _ ↦ by
              split_ifs with hl
              · have hli := Fin.lt_def.mp hl.1
                rw [ih d₂' l j (by omega) (by omega)]
              · rfl
          rw [show buildEntry (d₁ + 1) i j = _ from buildRowMonotoneEntry_succ π m u d₁ i j,
            show buildEntry (d₂' + 1) i j = _ from buildRowMonotoneEntry_succ π m u d₂' i j,
            ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨hij, h1⟩ hn),
            ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨hij, h2⟩ hn)]
          exact congrArg (fun corr : F ↦
            let x : F := (π : F) ^ (m i j) *
              (((u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j + corr)
            if hx : x ∈ 𝒪[F] then
              (((Quotient.out (Ideal.Quotient.mk (𝓂[F] ^ (m i j)) ⟨x, hx⟩) : 𝒪[F]) : F) - x) /
                (π : F) ^ (m i j)
            else 0) (by simpa only [buildEntry] using hcorr)
        · rw [show buildEntry (d₁ + 1) i j = _ from buildRowMonotoneEntry_succ π m u d₁ i j,
            show buildEntry (d₂' + 1) i j = _ from buildRowMonotoneEntry_succ π m u d₂' i j,
            ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hij),
            ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hij)]
  have hbuild_prop : ∀ d : ℕ, ∀ i j : Fin n,
      (hij : i < j) → j.1 - i.1 ≤ d →
      ∃ hx : (π : F) ^ (m i j) *
          (((u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j + ∑ l : Fin n,
            if i < l ∧ l < j then
              ((u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i l * buildEntry d l j else 0) ∈
          𝒪[F],
        buildEntry (d + 1) i j ∈ 𝒪[F] ∧
        ((π : F) ^ (m i j) *
          (((u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j +
            (∑ l : Fin n, if i < l ∧ l < j then
              ((u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i l *
                buildEntry (d + 1) l j else 0) +
            buildEntry (d + 1) i j)) =
          ((Quotient.out (Ideal.Quotient.mk (𝓂[F] ^ (m i j))
            ⟨_, hx⟩) : 𝒪[F]) : F) := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro i j hij hle
      by_cases h0 : d = 0
      · subst h0; exfalso; have := Fin.lt_def.mp hij; omega
      obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
      have hcorr_mem : (π : F) ^ (m i j) * (∑ l : Fin n, if i < l ∧ l < j then
          ((u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i l *
            buildEntry (d' + 1) l j else 0) ∈ 𝒪[F] := by
        rw [Finset.mul_sum]
        refine sum_mem fun l _ ↦ ?_
        split_ifs with hl
        · have hl_le : j.1 - l.1 ≤ d' := by have := Fin.lt_def.mp hl.1; omega
          obtain ⟨_, hbl, _⟩ := ih d' (Nat.lt_succ_self d') l j hl.2 hl_le
          have hpow : (π : F) ^ m i j = (π : F) ^ (m i j - m i l) * (π : F) ^ m i l := by
            rw [← pow_add, Nat.sub_add_cancel (hm_mono i l j hl.1 hl.2)]
          have hu_il : (π : F) ^ m i l *
              ((u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i l ∈ 𝒪[F] := hu i l hl.1
          rw [hpow, mul_assoc ((π : F) ^ (m i j - m i l)),
            ← mul_assoc ((π : F) ^ m i l) (((u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i l)]
          exact mul_mem ((𝒪[F]).pow_mem hπ_int _) (mul_mem hu_il hbl)
        · rw [mul_zero]; exact zero_mem _
      have hx : (π : F) ^ (m i j) *
          (((u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j + ∑ l : Fin n,
            if i < l ∧ l < j then
              ((u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i l *
                buildEntry (d' + 1) l j else 0) ∈ 𝒪[F] := by
        rw [mul_add]; exact add_mem (hu i j hij) hcorr_mem
      have hx_eq_indep : (∑ l : Fin n, if i < l ∧ l < j then
          ((u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i l *
            buildEntry (d' + 1 + 1) l j else 0) =
          ∑ l : Fin n, if i < l ∧ l < j then
            ((u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i l *
              buildEntry (d' + 1) l j else 0 :=
        Finset.sum_congr rfl fun l _ ↦ by
          split_ifs with hl
          · have := Fin.lt_def.mp hl.1
            rw [hbuild_indep (d' + 1 + 1) (d' + 1) l j (by omega) (by omega)]
          · rfl
      have h_ideal : Quotient.out (Ideal.Quotient.mk (𝓂[F] ^ (m i j)) ⟨_, hx⟩) - ⟨_, hx⟩ ∈
          (𝓂[F] ^ (m i j) : Ideal 𝒪[F]) :=
        (Ideal.Quotient.mk_eq_mk_iff_sub_mem
          (Quotient.out (Ideal.Quotient.mk (𝓂[F] ^ (m i j)) ⟨_, hx⟩)) ⟨_, hx⟩).mp
          (Quotient.out_eq _)
      obtain ⟨c, hc, hc_eq⟩ := (hϖ_irr.image_maximalIdeal_pow_eq_smul (m i j)).subset
        ⟨_, h_ideal, rfl⟩
      have hval_c : ((Quotient.out (Ideal.Quotient.mk (𝓂[F] ^ (m i j)) ⟨_, hx⟩) : 𝒪[F]) : F) -
          ((π : F) ^ (m i j) *
            (((u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j + ∑ l : Fin n,
              if i < l ∧ l < j then
                ((u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i l *
                  buildEntry (d' + 1) l j else 0)) =
          (π : F) ^ (m i j) * c := by
        simpa [smul_eq_mul, hϖ_eq] using hc_eq.symm
      have hbe : buildEntry (d' + 1 + 1) i j = c := by
        have hstep1 : buildEntry (d' + 1 + 1) i j =
            if hx' : (π : F) ^ (m i j) *
                (((u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j + ∑ l : Fin n,
                  if i < l ∧ l < j then
                    ((u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i l *
                      buildEntry (d' + 1) l j else 0) ∈ 𝒪[F] then
              (((Quotient.out (Ideal.Quotient.mk (𝓂[F] ^ (m i j)) ⟨_, hx'⟩) : 𝒪[F]) : F) -
                ((π : F) ^ (m i j) *
                  (((u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j + ∑ l : Fin n,
                    if i < l ∧ l < j then
                      ((u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i l *
                        buildEntry (d' + 1) l j else 0))) /
                (π : F) ^ (m i j)
            else 0 := by
          rw [show buildEntry (d' + 1 + 1) i j = _ from
              buildRowMonotoneEntry_succ π m u (d' + 1) i j,
            ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨hij, Nat.le_succ_of_le hle⟩ hn)]
        rw [hstep1]
        split_ifs
        rw [hval_c, mul_div_cancel_left₀ _ (pow_ne_zero _ π.ne_zero)]
      refine ⟨hx, hbe ▸ hc, ?_⟩
      change (π : F) ^ (m i j) *
          (((u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j +
            (∑ l : Fin n, if i < l ∧ l < j then
              ((u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i l *
                buildEntry (d' + 1 + 1) l j else 0) +
            buildEntry (d' + 1 + 1) i j) =
        ((Quotient.out (Ideal.Quotient.mk (𝓂[F] ^ (m i j)) ⟨_, hx⟩) : 𝒪[F]) : F)
      have hgoal : (π : F) ^ (m i j) *
          (((u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j +
            (∑ l : Fin n, if i < l ∧ l < j then
              ((u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i l *
                buildEntry (d' + 1 + 1) l j else 0) +
            buildEntry (d' + 1 + 1) i j) =
          (π : F) ^ (m i j) *
            (((u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j +
              ∑ l : Fin n, if i < l ∧ l < j then
                ((u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i l *
                  buildEntry (d' + 1) l j else 0) +
            (π : F) ^ (m i j) * c := by
        rw [hx_eq_indep, hbe]; ring
      rw [hgoal]; exact (sub_eq_iff_eq_add'.mp hval_c).symm
  let k_mat : Matrix (Fin n) (Fin n) F := Matrix.of fun i j ↦
    if i < j then buildEntry (n + 1) i j else if i = j then 1 else 0
  have hk_uni : k_mat.IsUpperUnitriangular := by
    rw [Matrix.isUpperUnitriangular_def]
    refine ⟨fun i j (hji : j < i) ↦ by simp [k_mat, not_lt.mpr hji.le, hji.ne'],
      fun i ↦ by simp [k_mat]⟩
  let k : TauCeti.upperUnitriangularGroup (Fin n) F :=
    ⟨hk_uni.toGL, TauCeti.UpperUnitriangularGroup.toGL_mem_upperUnitriangularGroup hk_uni⟩
  have hk_int : k ∈ integralUpperUnitriangularSubgroup F n := by
    rw [mem_integralUpperUnitriangularSubgroup_iff_entries]
    intro i j hij
    rw [Matrix.IsUpperUnitriangular.coe_toGL]
    simp only [k_mat, Matrix.of_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hij h)]
    have hle : j.1 - i.1 ≤ n := by omega
    exact (hbuild_prop n i j hij hle).2.1
  let r : ∀ i j : Fin n, i < j → 𝒪[F] ⧸ (𝓂[F] ^ (m i j) : Ideal 𝒪[F]) := fun i j hij ↦
    Ideal.Quotient.mk (𝓂[F] ^ (m i j))
      ⟨_, (hbuild_prop n i j hij (by omega)).1⟩
  have huk : u * k = rowMonotoneRep π m r := by
    apply TauCeti.UpperUnitriangularGroup.ext; intro i j hij
    rw [Subgroup.coe_mul, Units.val_mul, Matrix.mul_apply, coe_rowMonotoneRep_lt π m r hij]
    have hsum : (∑ l : Fin n,
        ((u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i l *
        ((k : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) l j) =
        ((u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j +
        (∑ l : Fin n, if i < l ∧ l < j then
          ((u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i l *
            buildEntry (n + 1) l j else 0) +
        buildEntry (n + 1) i j := by
      have hk_entry (a b : Fin n) :
          ((k : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) a b =
            if a < b then buildEntry (n + 1) a b else if a = b then 1 else 0 := by
        rw [Matrix.IsUpperUnitriangular.coe_toGL]; rfl
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.ne', Finset.mem_univ j⟩)]
      have hmid : (∑ l ∈ (Finset.univ.erase i).erase j,
          ((u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i l *
            ((k : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) l j) =
          ∑ l : Fin n, if i < l ∧ l < j then
            ((u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i l *
              buildEntry (n + 1) l j else 0 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.ne', Finset.mem_univ j⟩),
          ite_eq_right_iff.mpr (fun h : i < j ∧ j < j ↦ False.elim ((lt_irrefl j) h.2)),
          ite_eq_right_iff.mpr (fun h : i < i ∧ i < j ↦ False.elim ((lt_irrefl i) h.1)),
          zero_add, zero_add]
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
        have hli : l ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
        rcases lt_or_gt_of_ne hli with hlt | hgt
        · rw [(TauCeti.UpperUnitriangularGroup.isUpperTriangular u) hlt, zero_mul,
            ite_eq_right_iff.mpr (fun h : i < l ∧ l < j ↦ False.elim (hlt.not_gt h.1))]
        · rcases lt_or_gt_of_ne hlj with hlj_lt | hlj_gt
          · rw [hk_entry l j, ite_eq_left_iff.mpr (fun h ↦ absurd hlj_lt h),
              ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hgt, hlj_lt⟩ h)]
          · rw [(TauCeti.UpperUnitriangularGroup.isUpperTriangular k) hlj_gt, mul_zero,
              ite_eq_right_iff.mpr (fun h : i < l ∧ l < j ↦ False.elim (hlj_gt.not_gt h.2))]
      rw [hmid, TauCeti.UpperUnitriangularGroup.apply_diag u i, one_mul,
        TauCeti.UpperUnitriangularGroup.apply_diag k j, mul_one, hk_entry i j,
        ite_eq_left_iff.mpr (fun h ↦ absurd hij h)]
      ring
    rw [hsum]
    have hp := (hbuild_prop n i j hij (by omega)).2.2
    rw [eq_div_iff (pow_ne_zero _ π.ne_zero), mul_comm]; exact hp
  refine ⟨r, QuotientGroup.eq.mpr ?_⟩
  have hinv : u⁻¹ * rowMonotoneRep π m r = k := by rw [← huk]; group
  exact hinv ▸ hk_int

/-- **Exact coset count for row-monotone unipotent families**: if `m : Fin n → Fin n → ℕ`
satisfies `m i l ≤ m i j` whenever `i < l < j`, then the number of left cosets
`q ∈ N(F) / N(𝒪[F])` lying in `rowMonotoneUnipotentSet π m` equals
`(Nat.card 𝓀[F]) ^ (∑ i, ∑ j > i, m i j)`. -/
theorem card_upperUnitriangular_quot_rowMonotone {n : ℕ} {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (m : Fin n → Fin n → ℕ)
    (hm_mono : ∀ i l j : Fin n, i < l → l < j → m i l ≤ m i j) :
    {q : TauCeti.upperUnitriangularGroup (Fin n) F ⧸
        integralUpperUnitriangularSubgroup F n |
      q.out ∈ rowMonotoneUnipotentSet π m}.ncard =
      Nat.card 𝓀[F] ^ (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), m i j) := by
  classical
  let Q := ∀ p : {p : Fin n × Fin n // p.1 < p.2},
    𝒪[F] ⧸ (𝓂[F] ^ (m p.1.1 p.1.2) : Ideal 𝒪[F])
  let S := {q : TauCeti.upperUnitriangularGroup (Fin n) F ⧸
      integralUpperUnitriangularSubgroup F n |
    q.out ∈ rowMonotoneUnipotentSet π m}
  have hmem_well : ∀ q : TauCeti.upperUnitriangularGroup (Fin n) F ⧸
      integralUpperUnitriangularSubgroup F n,
      q ∈ S ↔ ∃ u ∈ rowMonotoneUnipotentSet π m, QuotientGroup.mk u = q := by
    intro q; refine ⟨fun hq ↦ ⟨q.out, hq, QuotientGroup.out_eq' q⟩, ?_⟩
    rintro ⟨u, hu, rfl⟩
    have hdiff : u⁻¹ * (QuotientGroup.mk (s := integralUpperUnitriangularSubgroup F n) u).out ∈
        integralUpperUnitriangularSubgroup F n :=
      QuotientGroup.eq.mp (QuotientGroup.out_eq' _).symm
    have hprod : u * (u⁻¹ *
        (QuotientGroup.mk (s := integralUpperUnitriangularSubgroup F n) u).out) =
        (QuotientGroup.mk (s := integralUpperUnitriangularSubgroup F n) u).out := by group
    change (QuotientGroup.mk (s := integralUpperUnitriangularSubgroup F n) u).out ∈
      rowMonotoneUnipotentSet π m
    rw [← hprod]
    exact mul_mem_rowMonotoneUnipotentSet_of_mem_integral hπ hm_mono hu hdiff
  let φ : Q → TauCeti.upperUnitriangularGroup (Fin n) F ⧸
      integralUpperUnitriangularSubgroup F n :=
    fun r ↦ QuotientGroup.mk (rowMonotoneRep π m fun i j hij ↦ r ⟨(i, j), hij⟩)
  have hBij : Set.BijOn φ Set.univ S := by
    refine ⟨fun r _ ↦ (hmem_well _).mpr ⟨_, rowMonotoneRep_mem π m _, rfl⟩,
      fun r₁ _ r₂ _ hr ↦ ?_, fun q hq ↦ ?_⟩
    · have hfn := rowMonotoneRep_eq_of_leftRel hπ m hr
      ext ⟨⟨i, j⟩, hij⟩
      exact congrFun (congrFun (congrFun hfn i) j) hij
    · obtain ⟨u, hu, rfl⟩ := (hmem_well q).mp hq
      obtain ⟨r, hr⟩ := exists_rowMonotoneRep_eq_leftCoset hπ hm_mono hu
      refine ⟨fun p ↦ r p.1.1 p.1.2 p.2, trivial, hr.symm⟩
  rw [← hBij.ncard_eq, Set.ncard_univ, Nat.card_pi]
  have hcard_p (p : {p : Fin n × Fin n // p.1 < p.2}) :
      Nat.card (𝒪[F] ⧸ (𝓂[F] ^ (m p.1.1 p.1.2) : Ideal 𝒪[F])) =
        Nat.card 𝓀[F] ^ (m p.1.1 p.1.2) := by
    have him := TauCeti.ncard_image_quotient_mk_maximalIdeal_pow (A := 𝒪[F])
      (Nat.zero_le (m p.1.1 p.1.2))
    rw [pow_zero, Ideal.one_eq_top, Submodule.top_coe, Set.image_univ,
      Ideal.Quotient.mk_surjective.range_eq, Set.ncard_univ, Nat.sub_zero] at him
    exact him
  simp_rw [hcard_p]
  rw [Finset.prod_pow_eq_pow_sum]
  congr 1
  have hbij_idx : (∑ p : {p : Fin n × Fin n // p.1 < p.2}, m p.1.1 p.1.2) =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), m i j := by
    rw [← Finset.sum_subtype (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2))
      (fun p ↦ by simp) (fun p ↦ m p.1 p.2), Finset.sum_filter, Fintype.sum_prod_type]
    simp_rw [Finset.sum_filter]
  exact hbij_idx

/-- A left coset `q ∈ N(F) / N(𝒪[F])` is wholly contained in `rowMonotoneUnipotentSet π m`
if and only if its representative `q.out` belongs to `rowMonotoneUnipotentSet π m`. -/
theorem mem_rowMonotoneUnipotentSet_coset_iff_out {n : ℕ} {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) {m : Fin n → Fin n → ℕ}
    (hm_mono : ∀ i l j : Fin n, i < l → l < j → m i l ≤ m i j)
    (q : TauCeti.upperUnitriangularGroup (Fin n) F ⧸
      integralUpperUnitriangularSubgroup F n) :
    (∀ u : TauCeti.upperUnitriangularGroup (Fin n) F,
      QuotientGroup.mk u = q → u ∈ rowMonotoneUnipotentSet π m) ↔
      q.out ∈ rowMonotoneUnipotentSet π m := by
  refine ⟨fun h ↦ h q.out (QuotientGroup.out_eq' q), fun hq u hu ↦ ?_⟩
  have hdiff : q.out⁻¹ * u ∈ integralUpperUnitriangularSubgroup F n :=
    QuotientGroup.eq.mp ((QuotientGroup.out_eq' q).trans hu.symm)
  have hprod : q.out * (q.out⁻¹ * u) = u := by group
  rw [← hprod]
  exact mul_mem_rowMonotoneUnipotentSet_of_mem_integral hπ hm_mono hq hdiff

/-- **Exact coset-inclusion count for row-monotone unipotent families**: the number of left
cosets `q ∈ N(F) / N(𝒪[F])` whose entire coset lies in `rowMonotoneUnipotentSet π m` equals
`(Nat.card 𝓀[F]) ^ (∑ i, ∑ j > i, m i j)`. -/
theorem card_upperUnitriangular_quot_subset_rowMonotone {n : ℕ} {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (m : Fin n → Fin n → ℕ)
    (hm_mono : ∀ i l j : Fin n, i < l → l < j → m i l ≤ m i j) :
    {q : TauCeti.upperUnitriangularGroup (Fin n) F ⧸
        integralUpperUnitriangularSubgroup F n |
      ∀ u : TauCeti.upperUnitriangularGroup (Fin n) F,
        QuotientGroup.mk u = q → u ∈ rowMonotoneUnipotentSet π m}.ncard =
      Nat.card 𝓀[F] ^ (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), m i j) := by
  simp_rw [mem_rowMonotoneUnipotentSet_coset_iff_out hπ hm_mono]
  exact card_upperUnitriangular_quot_rowMonotone hπ m hm_mono

/-- **Cartan-Iwasawa membership for `π^λ u`**: for a dominant coweight `λ` and
`u ∈ N(F)`, `π^λ u ∈ K₀ π^λ K₀` if and only if `π^λ u π^{-λ} ∈ K₀`, i.e.
`(π : F)^{λ_i - λ_j} u_{ij} ∈ 𝒪[F]` for all `i < j`. -/
theorem cartanDiag_mul_upperUnitriangular_mem_doubleCoset_iff {n : ℕ} {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (lam : HeckeCosetModule.DominantCoweight n)
    (u : TauCeti.upperUnitriangularGroup (Fin n) F) :
    (cartanDiag π lam.val : GL (Fin n) F) * (u : GL (Fin n) F) ∈ cartanDoubleCosetSet π lam ↔
      ∀ i j : Fin n, i < j →
        (π : F) ^ (Multiplicative.toAdd lam.val i - Multiplicative.toAdd lam.val j) *
          ((u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j ∈ 𝒪[F] := by
  refine ⟨fun hmem i j hij ↦ ?_, fun hu ↦ ?_⟩
  · cases n with
    | zero => exact i.elim0
    | succ m' =>
      let m : ℕ := Finset.univ.sup fun r : Fin (m' + 1) ↦ (-Multiplicative.toAdd lam.val r).toNat
      have hm (r : Fin (m' + 1)) : 0 ≤ Multiplicative.toAdd lam.val r + (m : ℤ) := by
        have := Finset.le_sup (f := fun r : Fin (m' + 1) ↦ (-Multiplicative.toAdd lam.val r).toNat)
          (Finset.mem_univ r)
        omega
      obtain ⟨M, hM_map, hpref⟩ := addVal_minor_bound_of_mem_cartanDoubleCoset hπ hmem hm
      obtain ⟨ϖ, hϖ_irr, hϖ_eq⟩ :=
        (TauCeti.isUniformizer_iff_exists_irreducible (K := F) π).mp hπ
      let k : ℕ := m' + 1 - j.1
      have hk_le : k ≤ m' + 1 := Nat.sub_le _ _
      have hk_pos : 0 < k := Nat.sub_pos_of_lt j.isLt
      let eR : Fin k → Fin (m' + 1) := fun t ↦
        if ht : t.1 = 0 then i else ⟨j.1 + t.1, by omega⟩
      let eC : Fin k → Fin (m' + 1) := fun t ↦ ⟨j.1 + t.1, by omega⟩
      have hle_min := (hpref k hk_le).2 eR eC
      let gmat : Matrix (Fin (m' + 1)) (Fin (m' + 1)) F :=
        (((cartanDiag π lam.val : GL (Fin (m' + 1)) F) * (u : GL (Fin (m' + 1)) F) :
          GL (Fin (m' + 1)) F) : Matrix (Fin (m' + 1)) (Fin (m' + 1)) F)
      have hgmat_tri : gmat.IsUpperTriangular := by
        have htri :
            (cartanDiag π lam.val : Matrix (Fin (m' + 1)) (Fin (m' + 1)) F).IsUpperTriangular :=
          fun a b hab ↦ by
            rw [coe_cartanDiag]
            exact Matrix.diagonal_apply_ne _ (ne_of_lt hab).symm
        exact htri.mul (TauCeti.UpperUnitriangularGroup.isUpperTriangular u)
      have hgmat_diag (a : Fin (m' + 1)) :
          gmat a a = (π : F) ^ Multiplicative.toAdd lam.val a := by
        change ((cartanDiag π lam.val : Matrix (Fin (m' + 1)) (Fin (m' + 1)) F) *
          ((u : GL (Fin (m' + 1)) F) : Matrix (Fin (m' + 1)) (Fin (m' + 1)) F)) a a = _
        rw [coe_cartanDiag, Matrix.diagonal_mul, TauCeti.UpperUnitriangularGroup.apply_diag u a,
          mul_one]
      have hgmat_ij :
          gmat i j = (π : F) ^ Multiplicative.toAdd lam.val i *
            ((u : GL (Fin (m' + 1)) F) : Matrix (Fin (m' + 1)) (Fin (m' + 1)) F) i j := by
        change ((cartanDiag π lam.val : Matrix (Fin (m' + 1)) (Fin (m' + 1)) F) *
          ((u : GL (Fin (m' + 1)) F) : Matrix (Fin (m' + 1)) (Fin (m' + 1)) F)) i j = _
        rw [coe_cartanDiag, Matrix.diagonal_mul]
      have hsub_tri : ((M.submatrix eR eC).map (algebraMap 𝒪[F] F)).IsUpperTriangular := by
        intro s t (hts : t < s)
        have hs0 : s.1 ≠ 0 := by have := Fin.lt_def.mp hts; omega
        have heRs : eR s = ⟨j.1 + s.1, by omega⟩ := by
          dsimp only [eR]; split_ifs with h <;> [exact absurd h hs0; rfl]
        have hlt_orig : eC t < eR s := by
          rw [heRs, Fin.lt_def]; have := Fin.lt_def.mp hts; dsimp [eC]; omega
        change (algebraMap 𝒪[F] F) (M (eR s) (eC t)) = 0
        have hm_st := congrFun (congrFun hM_map (eR s)) (eC t)
        rw [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at hm_st
        change (algebraMap 𝒪[F] F) (M (eR s) (eC t)) = (π : F) ^ m * gmat (eR s) (eC t) at hm_st
        rw [hm_st]
        have hgmat_0 : gmat (eR s) (eC t) = 0 := hgmat_tri hlt_orig
        rw [hgmat_0, mul_zero]
      have hsub_tri_O : (M.submatrix eR eC).IsUpperTriangular := fun s t hts ↦
        FaithfulSMul.algebraMap_injective 𝒪[F] F (by simpa using hsub_tri hts)
      have hdet_O : (algebraMap 𝒪[F] F) (M.submatrix eR eC).det =
          (algebraMap 𝒪[F] F) (M i j) *
            ∏ t ∈ Finset.univ.filter (fun t : Fin k ↦ 0 < t.1),
              (algebraMap 𝒪[F] F) (M (eC t) (eC t)) := by
        rw [Matrix.det_of_isUpperTriangular hsub_tri_O, map_prod]
        have h0_mem : (⟨0, hk_pos⟩ : Fin k) ∈ Finset.univ := Finset.mem_univ _
        rw [← Finset.mul_prod_erase _ _ h0_mem]
        have h00 : (algebraMap 𝒪[F] F) (M.submatrix eR eC ⟨0, hk_pos⟩ ⟨0, hk_pos⟩) =
            (algebraMap 𝒪[F] F) (M i j) := by
          simp [eR, eC]
        rw [h00]; congr 1
        refine Finset.prod_congr (Finset.ext fun t ↦ ?_) fun t ht ↦ ?_
        · simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, true_and,
            Nat.pos_iff_ne_zero]
          exact ⟨fun ht h0 ↦ ht (Fin.ext h0), fun ht0 h ↦ ht0 (congrArg Fin.val h)⟩
        · have ht0 : t.1 ≠ 0 := (Finset.mem_filter.mp ht).2.ne'
          have heRt : eR t = eC t := by
            dsimp only [eR, eC]; split_ifs with h <;> [exact absurd h ht0; rfl]
          change (algebraMap 𝒪[F] F) (M (eR t) (eC t)) = _
          rw [heRt]
      by_cases hMij0 : (M i j : F) = 0
      · have hg0 : gmat i j = 0 := by
          have hm_ij := congrFun (congrFun hM_map i) j
          rw [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at hm_ij
          change ((M i j : 𝒪[F]) : F) = _ at hm_ij
          rw [hMij0] at hm_ij
          exact (mul_eq_zero.mp hm_ij.symm).resolve_left (pow_ne_zero _ π.ne_zero)
        rw [hgmat_ij] at hg0
        have hu0 : ((u : GL (Fin (m' + 1)) F) : Matrix (Fin (m' + 1)) (Fin (m' + 1)) F) i j = 0 :=
          (mul_eq_zero.mp hg0).resolve_left (zpow_ne_zero _ π.ne_zero)
        rw [hu0, mul_zero]; exact zero_mem _
      · have hMij_u : (M i j : F) ≠ 0 := hMij0
        let xij : Fˣ := Units.mk0 (M i j : F) hMij_u
        have hadd_Mij : _root_.IsDiscreteValuationRing.addVal 𝒪[F] (M i j) =
            ((Multiplicative.toAdd (TauCeti.normalizedValuation F xij)).toNat : ℕ∞) :=
          addVal_eq_toNat_normalizedValuation hπ hϖ_irr hϖ_eq (M i j) xij rfl
        have hadd_diag (t : Fin k) :
            _root_.IsDiscreteValuationRing.addVal 𝒪[F] (M (eC t) (eC t)) =
              ((Multiplicative.toAdd lam.val (eC t) + m).toNat : ℕ∞) := by
          have hm_tt := congrFun (congrFun hM_map (eC t)) (eC t)
          rw [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at hm_tt
          change (algebraMap 𝒪[F] F) (M (eC t) (eC t)) = (π : F) ^ m * gmat (eC t) (eC t) at hm_tt
          rw [hgmat_diag] at hm_tt
          have hval_tt := addVal_eq_toNat_normalizedValuation hπ hϖ_irr hϖ_eq (M (eC t) (eC t))
            (π ^ (Multiplicative.toAdd lam.val (eC t) + m)) (by
              change (algebraMap 𝒪[F] F) (M (eC t) (eC t)) = _
              rw [hm_tt, Units.val_zpow_eq_zpow_val, ← zpow_natCast, ← zpow_add₀ π.ne_zero]
              congr 1; omega)
          rwa [map_zpow, toAdd_zpow, (TauCeti.isUniformizer_def π).mp hπ, toAdd_ofAdd,
            smul_eq_mul, _root_.mul_one] at hval_tt
        have hadd_det : _root_.IsDiscreteValuationRing.addVal 𝒪[F] (M.submatrix eR eC).det =
            _root_.IsDiscreteValuationRing.addVal 𝒪[F] (M i j) +
            ∑ t ∈ Finset.univ.filter (fun t : Fin k ↦ 0 < t.1),
              _root_.IsDiscreteValuationRing.addVal 𝒪[F] (M (eC t) (eC t)) := by
          have hO : (M.submatrix eR eC).det =
              M i j * ∏ t ∈ Finset.univ.filter (fun t : Fin k ↦ 0 < t.1), M (eC t) (eC t) :=
            FaithfulSMul.algebraMap_injective 𝒪[F] F (by simpa [map_mul, map_prod] using hdet_O)
          rw [hO, (_root_.IsDiscreteValuationRing.addVal 𝒪[F]).map_mul]
          congr 1
          induction (Finset.univ.filter fun t : Fin k ↦ 0 < t.1) using Finset.cons_induction with
          | empty => simp
          | cons a s ha ihs =>
            rw [Finset.prod_cons, Finset.sum_cons,
              (_root_.IsDiscreteValuationRing.addVal 𝒪[F]).map_mul, ihs]
        rw [hadd_det, hadd_Mij] at hle_min
        simp_rw [hadd_diag] at hle_min
        have hsum_rhs : (∑ t : Fin k, ((Multiplicative.toAdd lam.val
            (Fin.rev (Fin.castLE hk_le t)) + m).toNat : ℕ)) =
            (Multiplicative.toAdd lam.val j + m).toNat +
            ∑ t ∈ Finset.univ.filter (fun t : Fin k ↦ 0 < t.1),
              (Multiplicative.toAdd lam.val (eC t) + m).toNat := by
          let φ : Fin k ≃ Fin k :=
            { toFun t := ⟨k - 1 - t.1, by omega⟩
              invFun t := ⟨k - 1 - t.1, by omega⟩
              left_inv t := by ext; simp; omega
              right_inv t := by ext; simp; omega }
          have hφ_sum : (∑ t : Fin k, (Multiplicative.toAdd lam.val
              (Fin.rev (Fin.castLE hk_le t)) + m).toNat) =
              ∑ t : Fin k, (Multiplicative.toAdd lam.val (eC t) + m).toNat := by
            refine Fintype.sum_equiv φ _ _ fun t ↦ ?_
            congr 1
            have hidx : Fin.rev (Fin.castLE hk_le t) = eC (φ t) := by
              ext; simp only [φ, Equiv.coe_fn_mk, Fin.val_rev, Fin.val_castLE, eC]
              dsimp [k]; omega
            rw [hidx]
          rw [hφ_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hk_pos⟩ : Fin k))]
          have hfilt : (Finset.univ : Finset (Fin k)).erase ⟨0, hk_pos⟩ =
              Finset.univ.filter (fun t : Fin k ↦ 0 < t.1) := by
            ext t
            simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, true_and,
              Nat.pos_iff_ne_zero]
            exact ⟨fun ht h0 ↦ ht (Fin.ext h0), fun ht0 h ↦ ht0 (congrArg Fin.val h)⟩
          rw [hfilt]; rfl
        rw [← Nat.cast_sum, ← Nat.cast_sum, ← Nat.cast_add, Nat.cast_le] at hle_min
        rw [hsum_rhs] at hle_min
        have hval_ge : (Multiplicative.toAdd lam.val j + m).toNat ≤
            (Multiplicative.toAdd (TauCeti.normalizedValuation F xij)).toNat := by omega
        have hxij_nn : 0 ≤ Multiplicative.toAdd (TauCeti.normalizedValuation F xij) := by
          rw [← TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg]; exact (M i j).2
        have hMij_val_ge : Multiplicative.toAdd lam.val j + (m : ℤ) ≤
            Multiplicative.toAdd (TauCeti.normalizedValuation F xij) := by
          have hj_nn := hm j; omega
        have hm_ij := congrFun (congrFun hM_map i) j
        rw [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at hm_ij
        change (algebraMap 𝒪[F] F) (M i j) = (π : F) ^ m * gmat i j at hm_ij
        rw [hgmat_ij] at hm_ij
        have hprod_eq : (π : F) ^ (Multiplicative.toAdd lam.val i -
            Multiplicative.toAdd lam.val j) *
            ((u : GL (Fin (m' + 1)) F) : Matrix (Fin (m' + 1)) (Fin (m' + 1)) F) i j =
            (xij : F) * ((π : F) ^ (-(Multiplicative.toAdd lam.val j + (m : ℤ)))) := by
          change (π : F) ^ _ * _ = (algebraMap 𝒪[F] F) (M i j) * _
          rw [hm_ij, ← zpow_natCast,
            mul_comm ((π : F) ^ Multiplicative.toAdd lam.val i)
              (((u : GL (Fin (m' + 1)) F) : Matrix (Fin (m' + 1)) (Fin (m' + 1)) F) i j),
            ← mul_assoc ((π : F) ^ (m : ℤ)),
            mul_comm ((π : F) ^ (m : ℤ))
              (((u : GL (Fin (m' + 1)) F) : Matrix (Fin (m' + 1)) (Fin (m' + 1)) F) i j),
            mul_assoc (((u : GL (Fin (m' + 1)) F) : Matrix (Fin (m' + 1)) (Fin (m' + 1)) F) i j),
            mul_assoc (((u : GL (Fin (m' + 1)) F) : Matrix (Fin (m' + 1)) (Fin (m' + 1)) F) i j),
            mul_comm (((u : GL (Fin (m' + 1)) F) : Matrix (Fin (m' + 1)) (Fin (m' + 1)) F) i j),
            ← zpow_add₀ π.ne_zero, ← zpow_add₀ π.ne_zero]
          congr 2; ring
        rw [hprod_eq, show (xij : F) * (π : F) ^ (-(Multiplicative.toAdd lam.val j + (m : ℤ))) =
            ((xij * π ^ (-(Multiplicative.toAdd lam.val j + (m : ℤ))) : Fˣ) : F) from by
            simp [Units.val_zpow_eq_zpow_val],
          TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg, map_mul, map_zpow, toAdd_mul,
          toAdd_zpow, (TauCeti.isUniformizer_def π).mp hπ, toAdd_ofAdd, smul_eq_mul, _root_.mul_one]
        omega
  · let k_mat : Matrix (Fin n) (Fin n) F := Matrix.of fun i j ↦
      if i < j then (π : F) ^ (Multiplicative.toAdd lam.val i - Multiplicative.toAdd lam.val j) *
        ((u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j
      else if i = j then 1 else 0
    have hk_uni : k_mat.IsUpperUnitriangular := by
      rw [Matrix.isUpperUnitriangular_def]
      refine ⟨fun i j (hji : j < i) ↦ by simp [k_mat, not_lt.mpr hji.le, hji.ne'],
        fun i ↦ by simp [k_mat]⟩
    let k : TauCeti.upperUnitriangularGroup (Fin n) F :=
      ⟨hk_uni.toGL, TauCeti.UpperUnitriangularGroup.toGL_mem_upperUnitriangularGroup hk_uni⟩
    have hk_int : (k : GL (Fin n) F) ∈ integralSubgroup (Fin n) 𝒪[F] := by
      rw [← mem_integralUpperUnitriangularSubgroup_iff]
      refine (mem_integralUpperUnitriangularSubgroup_iff_entries k).mpr fun i j hij ↦ ?_
      rw [Matrix.IsUpperUnitriangular.coe_toGL]
      simp only [k_mat, Matrix.of_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hij h)]
      exact hu i j hij
    have hmul_eq : (cartanDiag π lam.val : GL (Fin n) F) * (u : GL (Fin n) F) =
        (k : GL (Fin n) F) * (cartanDiag π lam.val : GL (Fin n) F) := by
      apply Units.ext; ext i j
      simp only [Units.val_mul, coe_cartanDiag, Matrix.diagonal_mul, Matrix.mul_diagonal]
      rw [Matrix.IsUpperUnitriangular.coe_toGL]
      rcases lt_trichotomy i j with hij | rfl | hji
      · simp only [k_mat, Matrix.of_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hij h)]
        rw [mul_assoc ((π : F) ^ (Multiplicative.toAdd lam.val i - Multiplicative.toAdd lam.val j)),
          mul_comm (((u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j)
            ((π : F) ^ Multiplicative.toAdd lam.val j),
          ← mul_assoc ((π : F) ^ (Multiplicative.toAdd lam.val i - Multiplicative.toAdd lam.val j)),
          ← zpow_add₀ π.ne_zero, sub_add_cancel]
      · simp [k_mat]
      · simp [k_mat, not_lt.mpr hji.le, hji.ne',
          (TauCeti.UpperUnitriangularGroup.isUpperTriangular u) hji]
    exact (mem_cartanDoubleCosetSet_iff π lam _).mpr
      ⟨(k : GL (Fin n) F), hk_int, 1, (integralSubgroup (Fin n) 𝒪[F]).one_mem,
        by rw [hmul_eq, mul_one]⟩

/-- Coefficient formula for `satakeTransform` applied to a single double-coset basis element. -/
theorem satakeTransform_single_coeff_eq {n : ℕ}
    (g : (⊤ : Submonoid (GL (Fin n) F))) (μ : Multiplicative (Fin n → ℤ)) :
    (HeckeCosetModule.satakeTransform (exists_iwasawa_upper F n)
        (integralSubgroup_le_ker_coweightHom (F := F) n) (modularHalfChar F n)
        (HeckeCosetModule.single ℂ (HeckeCoset.mk (integralSubgroup (Fin n) 𝒪[F])
          (integralSubgroup (Fin n) 𝒪[F]) g) 1)).coeff μ =
      ((Finset.filter (fun z ↦ HeckeCosetModule.iwasawaWeight (exists_iwasawa_upper F n)
        (coweightHom F n) z = μ)
        (HeckeCoset.smulOrbit (integralSubgroup (Fin n) 𝒪[F]) g 1)).card : ℂ) *
        (modularHalfChar F n μ : ℂ) := by
  classical
  rw [HeckeCosetModule.satakeTransform_single_smulOrbit, one_smul, MonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply]
  simp_rw [MonoidAlgebra.coeff_single, Finsupp.single_apply, ← Finset.sum_filter]
  have hsum : (∑ z ∈ Finset.filter (fun z ↦ HeckeCosetModule.iwasawaWeight
      (exists_iwasawa_upper F n) (coweightHom F n) z = μ)
      (HeckeCoset.smulOrbit (integralSubgroup (Fin n) 𝒪[F]) g 1),
      (modularHalfChar F n (HeckeCosetModule.iwasawaWeight
        (exists_iwasawa_upper F n) (coweightHom F n) z) : ℂ)) =
      ∑ _z ∈ Finset.filter (fun z ↦ HeckeCosetModule.iwasawaWeight
        (exists_iwasawa_upper F n) (coweightHom F n) z = μ)
        (HeckeCoset.smulOrbit (integralSubgroup (Fin n) 𝒪[F]) g 1),
        (modularHalfChar F n μ : ℂ) :=
    Finset.sum_congr rfl fun z hz ↦ by rw [(Finset.mem_filter.mp hz).2]
  rw [hsum, Finset.sum_const, nsmul_eq_mul]

/-- **Exact leading-fiber cardinality**: for any dominant coweight `lam`, the number of left
cosets in `K₀ π^lam K₀ / K₀` of Iwasawa weight `lam` equals `q^{⟨2ρ, lam⟩}`. -/
theorem card_iwasawa_fiber_cartanDoubleCoset_self {n : ℕ} {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (lam : HeckeCosetModule.DominantCoweight n) :
    ((HeckeCoset.smulOrbit (integralSubgroup (Fin n) 𝒪[F])
        ⟨cartanDiag π lam.val, Submonoid.mem_top _⟩ 1).filter fun z ↦
      HeckeCosetModule.iwasawaWeight (exists_iwasawa_upper F n) (coweightHom F n) z =
        lam.val).card =
      Nat.card 𝓀[F] ^ (twoRhoPairing lam.val).toNat := by
  classical
  let K₀ := integralSubgroup (Fin n) 𝒪[F]
  let U := TauCeti.upperUnitriangularGroup (Fin n) F
  let U₀ := integralUpperUnitriangularSubgroup F n
  let m : Fin n → Fin n → ℕ := fun i j ↦
    (Multiplicative.toAdd lam.val i - Multiplicative.toAdd lam.val j).toNat
  have hm_mono : ∀ i l j : Fin n, i < l → l < j → m i l ≤ m i j := fun i l j _ hlj ↦ by
    have := lam.antitone hlj.le; dsimp [m]; omega
  let S := (HeckeCoset.smulOrbit K₀ ⟨cartanDiag π lam.val, Submonoid.mem_top _⟩ 1).filter fun z ↦
    HeckeCosetModule.iwasawaWeight (exists_iwasawa_upper F n) (coweightHom F n) z = lam.val
  let T : Set (U ⧸ U₀) := {q | q.out ∈ rowMonotoneUnipotentSet π m}
  let ψ : U ⧸ U₀ → HeckeCoset (⊤ : Submonoid (GL (Fin n) F)) ⊥ K₀ :=
    Quotient.lift (fun u : U ↦ HeckeCoset.mk ⊥ K₀
      ⟨(cartanDiag π lam.val : GL (Fin n) F) * (u : GL (Fin n) F), Submonoid.mem_top _⟩)
      fun u₁ u₂ hu ↦ by
        change (QuotientGroup.leftRel U₀) u₁ u₂ at hu
        rw [QuotientGroup.leftRel_apply, mem_integralUpperUnitriangularSubgroup_iff] at hu
        rw [HeckeCoset.mk_bot_eq_mk_bot]
        exact (show ((cartanDiag π lam.val : GL (Fin n) F) * u₁)⁻¹ *
          ((cartanDiag π lam.val : GL (Fin n) F) * u₂) = (u₁ : GL (Fin n) F)⁻¹ * u₂ by group) ▸
          hu
  have hψ_wt (u : U) : HeckeCosetModule.iwasawaWeight (exists_iwasawa_upper F n)
      (coweightHom F n) (ψ (QuotientGroup.mk u)) = lam.val := by
    let d_tri : TauCeti.upperTriangularGroup (Fin n) F :=
      TauCeti.UpperTriangularGroup.diagonalHom fun i ↦ π ^ (Multiplicative.toAdd lam.val i)
    let u_tri : TauCeti.upperTriangularGroup (Fin n) F :=
      ⟨u, TauCeti.UpperTriangularGroup.upperUnitriangularGroup_le_upperTriangularGroup u.2⟩
    have hmul_b : (cartanDiag π lam.val : GL (Fin n) F) * (u : GL (Fin n) F) =
        (d_tri * u_tri : _) := by
      change (cartanDiag π lam.val : GL (Fin n) F) * (u : GL (Fin n) F) =
        (d_tri : GL (Fin n) F) * (u : GL (Fin n) F)
      congr 1; exact (coe_diagonalHom_coweight π lam.val).symm
    refine (HeckeCosetModule.iwasawaWeight_mk_of_eq_mul (exists_iwasawa_upper F n)
      (integralSubgroup_le_ker_coweightHom (F := F) n) (d_tri * u_tri).2 K₀.one_mem
      (by rw [mul_one, hmul_b])).trans ?_
    rw [map_mul]; apply Multiplicative.toAdd.injective; ext i
    rw [toAdd_mul, Pi.add_apply, coweightHom_apply u_tri i,
      TauCeti.UpperTriangularGroup.diag_eq_one_iff.mpr u.2, Pi.one_apply, map_one, toAdd_one,
      add_zero, coweightHom_apply, TauCeti.UpperTriangularGroup.diag_diagonalHom, map_zpow,
      toAdd_zpow, (TauCeti.isUniformizer_def π).mp hπ, toAdd_ofAdd, smul_eq_mul, _root_.mul_one]
  have hBij : Set.BijOn ψ T (S : Set _) := by
    refine ⟨fun q hq ↦ ?_, fun q₁ _ q₂ _ hq ↦ ?_, fun z hz ↦ ?_⟩
    · rw [Finset.mem_coe, Finset.mem_filter]
      induction q using Quotient.inductionOn' with
      | h u =>
        have hdiff : u⁻¹ * (QuotientGroup.mk (s := U₀) u).out ∈ U₀ :=
          QuotientGroup.eq.mp (QuotientGroup.out_eq' _).symm
        have hprod : (QuotientGroup.mk (s := U₀) u).out *
            ((QuotientGroup.mk (s := U₀) u).out⁻¹ * u) = u := by group
        have hu_mem : u ∈ rowMonotoneUnipotentSet π m := by
          rw [← hprod]
          exact mul_mem_rowMonotoneUnipotentSet_of_mem_integral hπ hm_mono hq
            (U₀.inv_mem hdiff)
        refine ⟨?_, hψ_wt u⟩
        change HeckeCoset.mk ⊥ K₀ ⟨(cartanDiag π lam.val : GL (Fin n) F) * u,
          Submonoid.mem_top _⟩ ∈ _
        rw [HeckeCoset.mk_bot_mem_smulOrbit_iff, Submonoid.coe_one, inv_one, one_mul]
        change ((cartanDiag π lam.val : GL (Fin n) F) * (u : GL (Fin n) F)) ∈
          DoubleCoset.doubleCoset (cartanDiag π lam.val : GL (Fin n) F) K₀ K₀
        rw [← cartanDoubleCosetSet_def,
          cartanDiag_mul_upperUnitriangular_mem_doubleCoset_iff hπ lam u]
        intro i j hij
        have hm_eq : ((m i j : ℕ) : ℤ) =
            Multiplicative.toAdd lam.val i - Multiplicative.toAdd lam.val j :=
          Int.toNat_of_nonneg (sub_nonneg.mpr (lam.antitone hij.le))
        rw [← hm_eq, zpow_natCast]
        exact (mem_rowMonotoneUnipotentSet_iff π m u).mp hu_mem i j hij
    · induction q₁ using Quotient.inductionOn' with
      | h u₁ =>
        induction q₂ using Quotient.inductionOn' with
        | h u₂ =>
          change HeckeCoset.mk ⊥ K₀ _ = HeckeCoset.mk ⊥ K₀ _ at hq
          rw [HeckeCoset.mk_bot_eq_mk_bot] at hq
          apply QuotientGroup.eq.mpr
          rw [mem_integralUpperUnitriangularSubgroup_iff, Subgroup.coe_mul, Subgroup.coe_inv]
          exact (show (u₁ : GL (Fin n) F)⁻¹ * u₂ =
            ((cartanDiag π lam.val : GL (Fin n) F) * u₁)⁻¹ *
              ((cartanDiag π lam.val : GL (Fin n) F) * u₂) by group) ▸ hq
    · obtain ⟨hz1, hz2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hz)
      rw [← HeckeCoset.mk_rep z, HeckeCoset.mk_bot_mem_smulOrbit_iff, Submonoid.coe_one,
        inv_one, one_mul] at hz1
      obtain ⟨u, hu_eq⟩ :=
        (NumberTheory.HyperbolaSatakeProth.exists_cartanDiag_mul_upperUnitriangular_rep hπ z _).mp
          rfl
      rw [hz2] at hu_eq
      have hu_mem_D : (cartanDiag π lam.val : GL (Fin n) F) * (u : GL (Fin n) F) ∈
          cartanDoubleCosetSet π lam := by
        have hk : (z.rep : GL (Fin n) F)⁻¹ *
            ((cartanDiag π lam.val : GL (Fin n) F) * u) ∈ K₀ :=
          HeckeCoset.mk_bot_eq_mk_bot.mp ((HeckeCoset.mk_rep z).trans hu_eq)
        obtain ⟨k₁, hk₁, k₂, hk₂, hzrep⟩ := DoubleCoset.mem_doubleCoset.mp hz1
        refine (mem_cartanDoubleCosetSet_iff π lam _).mpr ⟨k₁, hk₁, k₂ * _, K₀.mul_mem hk₂ hk, ?_⟩
        rw [← mul_assoc, ← hzrep]; group
      have hu_rm : u ∈ rowMonotoneUnipotentSet π m := by
        rw [mem_rowMonotoneUnipotentSet_iff]
        intro i j hij
        have hm_eq : ((m i j : ℕ) : ℤ) =
            Multiplicative.toAdd lam.val i - Multiplicative.toAdd lam.val j :=
          Int.toNat_of_nonneg (sub_nonneg.mpr (lam.antitone hij.le))
        rw [← zpow_natCast, hm_eq]
        exact (cartanDiag_mul_upperUnitriangular_mem_doubleCoset_iff hπ lam u).mp hu_mem_D i j hij
      refine ⟨QuotientGroup.mk u, ?_, hu_eq.symm⟩
      have hdiff : u⁻¹ * (QuotientGroup.mk (s := U₀) u).out ∈ U₀ :=
        QuotientGroup.eq.mp (QuotientGroup.out_eq' _).symm
      have hprod : u * (u⁻¹ * (QuotientGroup.mk (s := U₀) u).out) =
          (QuotientGroup.mk (s := U₀) u).out := by group
      change (QuotientGroup.mk (s := U₀) u).out ∈ rowMonotoneUnipotentSet π m
      rw [← hprod]
      exact mul_mem_rowMonotoneUnipotentSet_of_mem_integral hπ hm_mono hu_rm hdiff
  rw [← Set.ncard_coe_finset, ← hBij.ncard_eq,
    card_upperUnitriangular_quot_rowMonotone hπ m hm_mono]
  congr 1
  have hsum_eq :
      ((∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), m i j : ℕ) : ℤ) =
        twoRhoPairing lam.val := by
    rw [twoRhoPairing_eq_sum_lt]; push_cast
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    exact Int.toNat_of_nonneg (sub_nonneg.mpr (lam.antitone (Finset.mem_filter.mp hj).2.le))
  omega

end UnipotentCosetCounts

/-! ### 2. Minuscule Coweights, Double Cosets, and Hecke Operators -/

section MinusculeCoweights

/-- Dominant coweight wrapper around `Matrix.GeneralLinearGroup.minusculeCoweight n k`
(`(1, ..., 1, 0, ..., 0)` with `k` ones and `n - k` zeros). -/
def minusculeDominantCoweight (n k : ℕ) : HeckeCosetModule.DominantCoweight n where
  val := Matrix.GeneralLinearGroup.minusculeCoweight n k
  antitone := fun i j hij ↦ by
    simp only [toAdd_minusculeCoweight_apply]
    split_ifs with h₁ h₂ h₂
    · exact le_rfl
    · exfalso; exact h₂ (lt_of_le_of_lt (Fin.le_def.mp hij) h₁)
    · exact (zero_le_one : (0 : ℤ) ≤ 1)
    · exact le_rfl

/-- Underlying coweight of `minusculeDominantCoweight` equals
`Matrix.GeneralLinearGroup.minusculeCoweight`. -/
@[simp]
theorem minusculeDominantCoweight_val (n k : ℕ) :
    (minusculeDominantCoweight n k).val = Matrix.GeneralLinearGroup.minusculeCoweight n k := by
  dsimp only [minusculeDominantCoweight]

/-- Entry formula for `minusculeDominantCoweight`. -/
@[grind =]
theorem minusculeDominantCoweight_apply (n k : ℕ) (i : Fin n) :
    Multiplicative.toAdd (minusculeDominantCoweight n k).val i =
      if (i : ℕ) < k then (1 : ℤ) else 0 := by
  rw [minusculeDominantCoweight_val, toAdd_minusculeCoweight_apply]

/-- When `k = 0`, the underlying coweight of `minusculeDominantCoweight n 0` is `1`. -/
theorem minusculeDominantCoweight_zero_val (n : ℕ) :
    (minusculeDominantCoweight n 0).val = 1 := by
  rw [minusculeDominantCoweight_val, minusculeCoweight_zero]

/-- Total coordinate sum of `minusculeDominantCoweight n k` is `k` when `k ≤ n`. -/
theorem sum_minusculeDominantCoweight {n k : ℕ} (hk : k ≤ n) :
    ∑ i : Fin n, Multiplicative.toAdd (minusculeDominantCoweight n k).val i = (k : ℤ) := by
  simp only [minusculeDominantCoweight_apply]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  have hbij : (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < k).card = k := by
    rw [show (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < k) =
        (Finset.range k).attach.image fun x ↦ ⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) hk⟩
      from Finset.ext fun i ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists, Finset.mem_range]
        exact ⟨fun hi ↦ ⟨i.1, hi, Fin.ext rfl⟩, fun ⟨a, ha, ha_eq⟩ ↦ ha_eq ▸ ha⟩,
      Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (congrArg Fin.val h)),
      Finset.card_attach, Finset.card_range]
  exact hbij

/-- Exact `2ρ`-pairing on `minusculeDominantCoweight n k`: `⟨2ρ, ω_k⟩ = k(n - k)` for `k ≤ n`. -/
theorem twoRhoPairing_minusculeDominantCoweight {n k : ℕ} (hk : k ≤ n) :
    twoRhoPairing (minusculeDominantCoweight n k).val = (k * (n - k) : ℤ) := by
  rw [twoRhoPairing_eq_sum_lt]
  have hsub (i : Fin n) :
      (∑ j ∈ Finset.univ.filter (i < ·),
        (Multiplicative.toAdd (minusculeDominantCoweight n k).val i -
          Multiplicative.toAdd (minusculeDominantCoweight n k).val j)) =
      if (i : ℕ) < k then ((n - k : ℕ) : ℤ) else 0 := by
    split_ifs with hik
    · have hfilt : (Finset.univ.filter (i < ·)).filter (fun j : Fin n ↦ ¬ (j : ℕ) < k) =
          Finset.univ.filter fun j : Fin n ↦ k ≤ (j : ℕ) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨Fin.lt_def.mpr (lt_of_lt_of_le hik h), h⟩⟩
      have hterm (j : Fin n) :
          Multiplicative.toAdd (minusculeDominantCoweight n k).val i -
            Multiplicative.toAdd (minusculeDominantCoweight n k).val j =
          if (j : ℕ) < k then 0 else 1 := by
        simp only [minusculeDominantCoweight_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hik h)]
        split_ifs <;> norm_num
      simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const,
        nsmul_eq_mul, mul_one, hfilt]
      congr 1
      have hcard : (Finset.univ.filter fun j : Fin n ↦ k ≤ (j : ℕ)).card = n - k := by
        rw [show (Finset.univ.filter fun j : Fin n ↦ k ≤ (j : ℕ)) =
            (Finset.range (n - k)).attach.image fun x ↦ ⟨k + x.1, by
              have := Finset.mem_range.mp x.2; omega⟩ from Finset.ext fun j ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists, Finset.mem_range]
          refine ⟨fun hj ↦ ⟨j.1 - k, by omega, Fin.ext (by dsimp; omega)⟩, fun h ↦ ?_⟩
          rcases h with ⟨a, _, ha_eq⟩
          have hval : k + a = j.1 := congrArg Fin.val ha_eq
          omega,
          Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (by
            have := congrArg Fin.val h; dsimp at this; omega)),
          Finset.card_attach, Finset.card_range]
      exact hcard
    · refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hij := Fin.lt_def.mp (Finset.mem_filter.mp hj).2
      have hjk : ¬ (j : ℕ) < k := by omega
      simp [hik, hjk]
  simp_rw [hsub, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < k).card = k := by
    rw [show (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < k) =
        (Finset.range k).attach.image fun x ↦ ⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) hk⟩
      from Finset.ext fun i ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists, Finset.mem_range]
        exact ⟨fun hi ↦ ⟨i.1, hi, Fin.ext rfl⟩, fun ⟨a, ha, ha_eq⟩ ↦ ha_eq ▸ ha⟩,
      Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (congrArg Fin.val h)),
      Finset.card_attach, Finset.card_range]
  rw [hcard, Int.ofNat_sub hk]

end MinusculeCoweights

section MinusculeAlgebraic

variable {F : Type*} [Field F] [ValuativeRel F]

/-- The minuscule double coset `K₀ diag(π 1_k, 1_{n-k}) K₀` in `HeckeCoset`, built on
`Matrix.GeneralLinearGroup.minusculeDiag`. -/
noncomputable def minusculeDoubleCoset {n : ℕ} (π : Fˣ) (k : ℕ) :
    HeckeCoset (⊤ : Submonoid (GL (Fin n) F))
      (integralSubgroup (Fin n) 𝒪[F]) (integralSubgroup (Fin n) 𝒪[F]) :=
  HeckeCoset.mk (integralSubgroup (Fin n) 𝒪[F]) (integralSubgroup (Fin n) 𝒪[F])
    ⟨minusculeDiag π k, Submonoid.mem_top _⟩

/-- Definitional unfolding of `minusculeDoubleCoset` via `cartanDiag` and
`minusculeDominantCoweight`. -/
theorem minusculeDoubleCoset_def {n : ℕ} (π : Fˣ) (k : ℕ) :
    minusculeDoubleCoset (F := F) (n := n) π k =
      HeckeCoset.mk (integralSubgroup (Fin n) 𝒪[F]) (integralSubgroup (Fin n) 𝒪[F])
        ⟨cartanDiag π (minusculeDominantCoweight n k).val, Submonoid.mem_top _⟩ := by
  dsimp only [minusculeDoubleCoset]
  rw [minusculeDiag_def, minusculeDominantCoweight_val]

/-- When `k = 0`, `minusculeDoubleCoset π 0 = 1`. -/
@[simp]
theorem minusculeDoubleCoset_zero {n : ℕ} (π : Fˣ) :
    minusculeDoubleCoset (F := F) (n := n) π 0 = 1 := by
  rw [minusculeDoubleCoset_def, minusculeDominantCoweight_zero_val, cartanDiag_one]; rfl

/-- For `k ≤ n`, `Matrix.GeneralLinearGroup.minusculeHeckeElem F R π k` equals
`HeckeCosetModule.single R (minusculeDoubleCoset π k) 1`. -/
theorem minusculeHeckeElem_eq_single_minusculeDoubleCoset (n : ℕ) (R : Type*) [CommSemiring R]
    (π : Fˣ)
    [IsHeckeTriple (⊤ : Submonoid (GL (Fin n) F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F))] {k : ℕ} (hk : k ≤ n) :
    minusculeHeckeElem F R (n := n) π k =
      HeckeCosetModule.single R (minusculeDoubleCoset π k) 1 := by
  rw [minusculeHeckeElem_of_le F R π hk, minusculeDoubleCoset_def, minusculeDiag_def,
    minusculeDominantCoweight_val]

end MinusculeAlgebraic

section MinusculeFiber

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Exact leading Iwasawa-fiber cardinality for the `k`-th minuscule double coset:
the number of left cosets in `K₀ diag(π 1_k, 1_{n-k}) K₀ / K₀` of weight `ω_k` is
`q^{k(n - k)}`. -/
theorem card_iwasawa_fiber_minuscule {n k : ℕ} {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (hk : k ≤ n) :
    ((HeckeCoset.smulOrbit (integralSubgroup (Fin n) 𝒪[F])
        ⟨cartanDiag π (minusculeDominantCoweight n k).val, Submonoid.mem_top _⟩ 1).filter fun z ↦
      HeckeCosetModule.iwasawaWeight (exists_iwasawa_upper F n) (coweightHom F n) z =
        (minusculeDominantCoweight n k).val).card =
      Nat.card 𝓀[F] ^ (k * (n - k)) := by
  rw [card_iwasawa_fiber_cartanDoubleCoset_self hπ (minusculeDominantCoweight n k),
    twoRhoPairing_minusculeDominantCoweight hk]
  congr 1; rw [← Int.ofNat_sub hk, ← Int.natCast_mul, Int.toNat_natCast]

end MinusculeFiber

/-! ### 3. Non-Degenerate Witness over `ℚ_[2]` -/

section IwasawaFiberWitness

/-- Concrete non-vacuity witness over `ℚ_[2]` verifying minuscule coordinate sum and `2ρ`-pairing,
row-monotone unipotent coset membership and count, Cartan-Iwasawa membership versus
non-membership, the `GL_2(ℚ_[2])` leading Iwasawa fiber count `2`, and nontriviality of
`minusculeDoubleCoset` and `minusculeHeckeElem`. -/
private theorem exists_iwasawa_fiber_minuscule_witness :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let π₂ : ℚ_[2]ˣ := Units.mk0 (2 : ℚ_[2]) (by norm_num)
    let ω₁ := minusculeDominantCoweight 2 1
    let uHalf : TauCeti.upperUnitriangularGroup (Fin 2) ℚ_[2] :=
      upperTransvectionUnit Fin.zero_lt_one (1 / 2 : ℚ_[2])
    let uQuarter : TauCeti.upperUnitriangularGroup (Fin 2) ℚ_[2] :=
      upperTransvectionUnit Fin.zero_lt_one (1 / 4 : ℚ_[2])
    (∑ i : Fin 2, Multiplicative.toAdd ω₁.val i = 1) ∧
      twoRhoPairing ω₁.val = 1 ∧
      uHalf ∈ rowMonotoneUnipotentSet π₂ (fun _ _ ↦ 1) ∧
      {q : TauCeti.upperUnitriangularGroup (Fin 2) ℚ_[2] ⧸
          integralUpperUnitriangularSubgroup ℚ_[2] 2 |
        q.out ∈ rowMonotoneUnipotentSet π₂ (fun _ _ ↦ 1)}.ncard = 2 ∧
      (cartanDiag π₂ ω₁.val : GL (Fin 2) ℚ_[2]) * (uHalf : GL (Fin 2) ℚ_[2]) ∈
        cartanDoubleCosetSet π₂ ω₁ ∧
      (cartanDiag π₂ ω₁.val : GL (Fin 2) ℚ_[2]) * (uQuarter : GL (Fin 2) ℚ_[2]) ∉
        cartanDoubleCosetSet π₂ ω₁ ∧
      ((HeckeCoset.smulOrbit (integralSubgroup (Fin 2) 𝒪[ℚ_[2]])
          ⟨cartanDiag π₂ ω₁.val, Submonoid.mem_top _⟩ 1).filter fun z ↦
        HeckeCosetModule.iwasawaWeight (exists_iwasawa_upper ℚ_[2] 2)
          (coweightHom ℚ_[2] 2) z = ω₁.val).card = 2 ∧
      minusculeDoubleCoset (F := ℚ_[2]) (n := 2) π₂ 1 ≠ 1 ∧
      minusculeHeckeElem ℚ_[2] ℂ (n := 2) π₂ 1 ≠ 1 := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let π₂ : ℚ_[2]ˣ := Units.mk0 (2 : ℚ_[2]) (by norm_num)
  have hπ₂ : TauCeti.IsUniformizer (K := ℚ_[2]) π₂ := TauCeti.Padic.isUniformizer_natCast_self 2
  let ω₁ := minusculeDominantCoweight 2 1
  let uHalf : TauCeti.upperUnitriangularGroup (Fin 2) ℚ_[2] :=
    upperTransvectionUnit Fin.zero_lt_one (1 / 2 : ℚ_[2])
  let uQuarter : TauCeti.upperUnitriangularGroup (Fin 2) ℚ_[2] :=
    upperTransvectionUnit Fin.zero_lt_one (1 / 4 : ℚ_[2])
  have hsum : ∑ i : Fin 2, Multiplicative.toAdd ω₁.val i = 1 :=
    sum_minusculeDominantCoweight (by decide)
  have hpair : twoRhoPairing ω₁.val = 1 := by
    simpa [ω₁] using twoRhoPairing_minusculeDominantCoweight (n := 2) (k := 1) (by decide)
  have hrm : uHalf ∈ rowMonotoneUnipotentSet π₂ (fun _ _ ↦ 1) := by
    rw [mem_rowMonotoneUnipotentSet_iff]
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [uHalf, π₂, Matrix.transvection]
  have hncard : {q : TauCeti.upperUnitriangularGroup (Fin 2) ℚ_[2] ⧸
        integralUpperUnitriangularSubgroup ℚ_[2] 2 |
      q.out ∈ rowMonotoneUnipotentSet π₂ (fun _ _ ↦ 1)}.ncard = 2 := by
    rw [card_upperUnitriangular_quot_rowMonotone hπ₂ _ (fun _ _ _ _ _ ↦ le_rfl),
      _root_.Padic.natCard_residueField]
    have hf0 : Finset.univ.filter ((0 : Fin 2) < ·) = {1} := by decide
    have hf1 : Finset.univ.filter ((1 : Fin 2) < ·) = ∅ := by decide
    rw [Fin.sum_univ_two, hf0, hf1]
    simp
  have hmem : (cartanDiag π₂ ω₁.val : GL (Fin 2) ℚ_[2]) * (uHalf : GL (Fin 2) ℚ_[2]) ∈
      cartanDoubleCosetSet π₂ ω₁ := by
    rw [cartanDiag_mul_upperUnitriangular_mem_doubleCoset_iff hπ₂ ω₁ uHalf]
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [uHalf, ω₁, π₂, Matrix.transvection]
  have hnot : (cartanDiag π₂ ω₁.val : GL (Fin 2) ℚ_[2]) * (uQuarter : GL (Fin 2) ℚ_[2]) ∉
      cartanDoubleCosetSet π₂ ω₁ := by
    rw [cartanDiag_mul_upperUnitriangular_mem_doubleCoset_iff hπ₂ ω₁ uQuarter]
    intro h
    have h01 := h 0 1 Fin.zero_lt_one
    simp only [ω₁, minusculeDominantCoweight_apply, Fin.val_zero, Fin.val_one, Nat.zero_lt_one,
      ↓reduceIte, lt_self_iff_false, sub_zero, zpow_one, uQuarter, coe_upperTransvectionUnit,
      Matrix.transvection, Matrix.add_apply, Matrix.one_apply_ne Fin.zero_lt_one.ne,
      Matrix.single_apply_same, zero_add] at h01
    have hinv : (π₂ : ℚ_[2]) * (1 / 4 : ℚ_[2]) = ((π₂⁻¹ : ℚ_[2]ˣ) : ℚ_[2]) := by
      simp [π₂]; norm_num
    rw [hinv, TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg, map_inv, toAdd_inv,
      (TauCeti.isUniformizer_def π₂).mp hπ₂, toAdd_ofAdd] at h01
    omega
  have hfib : ((HeckeCoset.smulOrbit (integralSubgroup (Fin 2) 𝒪[ℚ_[2]])
        ⟨cartanDiag π₂ ω₁.val, Submonoid.mem_top _⟩ 1).filter fun z ↦
      HeckeCosetModule.iwasawaWeight (exists_iwasawa_upper ℚ_[2] 2)
        (coweightHom ℚ_[2] 2) z = ω₁.val).card = 2 := by
    rw [card_iwasawa_fiber_minuscule hπ₂ (by decide), _root_.Padic.natCard_residueField]
    norm_num
  have hdc_ne : minusculeDoubleCoset (F := ℚ_[2]) (n := 2) π₂ 1 ≠ 1 := by
    intro h
    rw [← minusculeDoubleCoset_zero (F := ℚ_[2]) (n := 2) π₂, minusculeDoubleCoset_def,
      minusculeDoubleCoset_def, HeckeCoset.eq_iff, cartan_eq_iff hπ₂] at h
    have h0 := congrFun (congrArg Multiplicative.toAdd
      (congrArg HeckeCosetModule.DominantCoweight.val h)) 0
    simp at h0
  have hhecke_ne : minusculeHeckeElem ℚ_[2] ℂ (n := 2) π₂ 1 ≠ 1 := by
    intro h
    rw [minusculeHeckeElem_eq_single_minusculeDoubleCoset 2 ℂ π₂ (by decide),
      ← minusculeHeckeElem_zero ℚ_[2] ℂ (n := 2) π₂,
      minusculeHeckeElem_eq_single_minusculeDoubleCoset 2 ℂ π₂ (by decide),
      minusculeDoubleCoset_zero] at h
    have hval := congrArg (fun x ↦ x 1) h
    classical
    rw [HeckeCosetModule.single_apply, HeckeCosetModule.single_apply,
      ite_eq_right_iff.mpr (fun heq ↦ absurd heq hdc_ne),
      ite_eq_left_iff.mpr (fun hne ↦ absurd rfl hne)] at hval
    exact zero_ne_one hval
  exact ⟨hsum, hpair, hrm, hncard, hmem, hnot, hfib, hdc_ne, hhecke_ne⟩

end IwasawaFiberWitness

end PaperLib.RepresentationTheory.Padic.GeneralLinearSatakeHecke
