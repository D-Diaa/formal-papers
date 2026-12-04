/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Topology.CWComplex.Classical.Basic
public import TauCeti.AlgebraicTopology.Singular.Fibration.Comparison

import Mathlib.GroupTheory.Coset.Card
import TauCeti.AlgebraicTopology.Singular.Contractible
import TauCeti.AlgebraicTopology.Singular.Empty
import TauCeti.AlgebraicTopology.Singular.Fibration.ArbitraryBase
import TauCeti.AlgebraicTopology.Singular.Fibration.CellFiber
import TauCeti.AlgebraicTopology.Singular.Fibration.Skeleton
import TauCeti.AlgebraicTopology.Singular.Homotopy.WeakHomotopyEquivalence

/-!
# Quantitative Serre Fibration Comparison Bounds in Integral Singular Homology

Following J.-P. Serre (*Ann. of Math.* (2) **58** (1953), 258–294, Ch. I–III) and D. Arlettaz
(*Comment. Math. Helv.* **67** (1992), 137–149), this module develops under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) quantitative five-lemma propagation and integral
singular homology comparison bounds for Serre fibrations on `TopCat.{0}`:

1. **Quantitative Five-Lemma Exponent and Cardinality Propagation**:
   `nsmul_ker_eq_zero_of_five_lemma`, `nsmul_coker_eq_zero_of_five_lemma`,
   `nsmul_coker_eq_zero_of_subsingleton_target`, `finite_and_card_ker_le_of_exact_five`,
   `finite_and_card_coker_le_of_bijective_and_subsingleton`, and
   `finite_and_card_coker_le_of_subsingleton_target`.
2. **Quantitative Serre Fibration Comparison (Universal Exponents)**:
   For any Serre fibration `p : E ⟶ B` in `TopCat.{0}` with path-connected fibres whose integral
   homology `H_q(F_b; ℤ)` is annihilated by `e q` for `1 ≤ q ≤ r`,
   `serreFibration_ker_and_coker_nsmul_eq_zero` proves that `∏ q ∈ Finset.Icc 1 r, e q` kills
   `ker(p_* : H_r(E; ℤ) → H_r(B; ℤ))` and `∏ q ∈ Finset.Icc 1 (r - 1), e q` kills `coker(p_*)`,
   with no simple-connectivity or CW assumption on the base `B`.
3. **Contractible Total-Space Fiber-to-Base Bound**:
   `nsmul_singularHomology_base_eq_zero_of_contractibleSpace` specializes the cokernel bound when
   `E` is contractible, showing that `∏ q ∈ Finset.Icc 1 (r - 1), e q` annihilates `H_r(B; ℤ)`.
4. **Finite-Type CW Cardinality Comparison**:
   `serreFibration_cw_ker_and_coker_finite_card_le` bounds `|ker(p_*)|` by
   `∏ q ∈ Finset.Icc 1 r, T q ^ |cell_{r - q}(B)|` and `|coker(p_*)|` by
   `∏ q ∈ Finset.Icc 1 (r - 1), T q ^ |cell_{r - 1 - q}(B)|` over any Hausdorff CW base with
   finitely many cells in each degree `≤ r`.
-/

public noncomputable section

open CategoryTheory Limits AlgebraicTopology Topology Set
open Topology.RelCWComplex Topology.CWComplex
open scoped BigOperators

namespace PaperLib.Algebra.KTheory.PostnikovHurewicz.SerreFibrationBounds

/-! ### 1. Quantitative Five Lemma and Exact Exponent/Cardinality Propagation -/

/-- Quantitative kernel five lemma: in a commutative diagram of additive group homomorphisms with
exact rows, if `c₁` kills `coker(α₁)`, `k₂` kills `ker(α₂)`, and `k₄` kills `ker(α₄)`, then
`k₂ * c₁ * k₄` annihilates `ker(α₃)` (`\label{thm:ph-sfb-five-exp}`). -/
theorem nsmul_ker_eq_zero_of_five_lemma
    {A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ : Type*}
    [AddCommGroup A₁] [AddCommGroup A₂] [AddCommGroup A₃] [AddCommGroup A₄]
    [AddCommGroup B₁] [AddCommGroup B₂] [AddCommGroup B₃] [AddCommGroup B₄]
    (f₁ : A₁ →+ A₂) (f₂ : A₂ →+ A₃) (f₃ : A₃ →+ A₄)
    (g₁ : B₁ →+ B₂) (g₂ : B₂ →+ B₃) (g₃ : B₃ →+ B₄)
    (α₁ : A₁ →+ B₁) (α₂ : A₂ →+ B₂) (α₃ : A₃ →+ B₃) (α₄ : A₄ →+ B₄)
    (h12 : ∀ a₁ : A₁, f₂ (f₁ a₁) = 0)
    (hexA₃ : ∀ a₃ : A₃, f₃ a₃ = 0 → ∃ a₂ : A₂, f₂ a₂ = a₃)
    (hexB₂ : ∀ b₂ : B₂, g₂ b₂ = 0 → ∃ b₁ : B₁, g₁ b₁ = b₂)
    (hcomm₁ : ∀ a₁ : A₁, α₂ (f₁ a₁) = g₁ (α₁ a₁))
    (hcomm₂ : ∀ a₂ : A₂, α₃ (f₂ a₂) = g₂ (α₂ a₂))
    (hcomm₃ : ∀ a₃ : A₃, α₄ (f₃ a₃) = g₃ (α₃ a₃))
    {c₁ k₂ k₄ : ℕ}
    (hc₁ : ∀ b₁ : B₁, ∃ a₁ : A₁, α₁ a₁ = c₁ • b₁)
    (hk₂ : ∀ a₂ : A₂, α₂ a₂ = 0 → k₂ • a₂ = 0)
    (hk₄ : ∀ a₄ : A₄, α₄ a₄ = 0 → k₄ • a₄ = 0)
    {x : A₃} (hx : α₃ x = 0) :
    (k₂ * c₁ * k₄) • x = 0 := by
  have hfx : f₃ (k₄ • x) = 0 := by
    rw [map_nsmul]
    apply hk₄ (f₃ x)
    rw [hcomm₃, hx, map_zero]
  obtain ⟨y, hy⟩ := hexA₃ (k₄ • x) hfx
  have hgy : g₂ (α₂ y) = 0 := by
    rw [← hcomm₂, hy, map_nsmul, hx, smul_zero]
  obtain ⟨b₁, hb₁⟩ := hexB₂ (α₂ y) hgy
  obtain ⟨a₁, ha₁⟩ := hc₁ b₁
  have hker2 : α₂ (c₁ • y - f₁ a₁) = 0 := by
    rw [map_sub, map_nsmul, hcomm₁, ha₁, map_nsmul, hb₁, sub_self]
  have hk2y : k₂ • (c₁ • y - f₁ a₁) = 0 := hk₂ _ hker2
  rw [smul_sub, sub_eq_zero] at hk2y
  have hcalc : (k₂ * c₁ * k₄) • x = f₂ (k₂ • (c₁ • y)) := by
    rw [mul_nsmul', mul_nsmul', ← hy, map_nsmul, map_nsmul]
  rw [hcalc, hk2y, ← map_nsmul, h12]

/-- Quantitative cokernel five lemma: in a commutative diagram of additive group homomorphisms with
exact rows, if `c₂` kills `coker(α₂)`, `c₄` kills `coker(α₄)`, and `k₅` kills `ker(α₅)`, then
`c₂ * k₅ * c₄` annihilates `coker(α₃)` (`\label{thm:ph-sfb-five-exp}`). -/
theorem nsmul_coker_eq_zero_of_five_lemma
    {A₂ A₃ A₄ A₅ B₂ B₃ B₄ B₅ : Type*}
    [AddCommGroup A₂] [AddCommGroup A₃] [AddCommGroup A₄] [AddCommGroup A₅]
    [AddCommGroup B₂] [AddCommGroup B₃] [AddCommGroup B₄] [AddCommGroup B₅]
    (f₂ : A₂ →+ A₃) (f₃ : A₃ →+ A₄) (f₄ : A₄ →+ A₅)
    (g₂ : B₂ →+ B₃) (g₃ : B₃ →+ B₄) (g₄ : B₄ →+ B₅)
    (α₂ : A₂ →+ B₂) (α₃ : A₃ →+ B₃) (α₄ : A₄ →+ B₄) (α₅ : A₅ →+ B₅)
    (hg34 : ∀ b₃ : B₃, g₄ (g₃ b₃) = 0)
    (hexA₄ : ∀ a₄ : A₄, f₄ a₄ = 0 → ∃ a₃ : A₃, f₃ a₃ = a₄)
    (hexB₃ : ∀ b₃ : B₃, g₃ b₃ = 0 → ∃ b₂ : B₂, g₂ b₂ = b₃)
    (hcomm₂ : ∀ a₂ : A₂, α₃ (f₂ a₂) = g₂ (α₂ a₂))
    (hcomm₃ : ∀ a₃ : A₃, α₄ (f₃ a₃) = g₃ (α₃ a₃))
    (hcomm₄ : ∀ a₄ : A₄, α₅ (f₄ a₄) = g₄ (α₄ a₄))
    {c₂ c₄ k₅ : ℕ}
    (hc₂ : ∀ b₂ : B₂, ∃ a₂ : A₂, α₂ a₂ = c₂ • b₂)
    (hc₄ : ∀ b₄ : B₄, ∃ a₄ : A₄, α₄ a₄ = c₄ • b₄)
    (hk₅ : ∀ a₅ : A₅, α₅ a₅ = 0 → k₅ • a₅ = 0)
    (b₃ : B₃) :
    ∃ a₃ : A₃, α₃ a₃ = (c₂ * k₅ * c₄) • b₃ := by
  obtain ⟨a₄, ha₄⟩ := hc₄ (g₃ b₃)
  have hf4 : f₄ (k₅ • a₄) = 0 := by
    rw [map_nsmul]
    apply hk₅ (f₄ a₄)
    rw [hcomm₄, ha₄, map_nsmul, hg34, smul_zero]
  obtain ⟨a₃, ha₃⟩ := hexA₄ (k₅ • a₄) hf4
  have hg3 : g₃ ((k₅ * c₄) • b₃ - α₃ a₃) = 0 := by
    rw [map_sub, map_nsmul, ← hcomm₃, ha₃, map_nsmul, ha₄, mul_nsmul', sub_self]
  obtain ⟨b₂, hb₂⟩ := hexB₃ _ hg3
  obtain ⟨a₂, ha₂⟩ := hc₂ b₂
  refine ⟨c₂ • a₃ + f₂ a₂, ?_⟩
  rw [map_add, map_nsmul, hcomm₂, ha₂, map_nsmul, hb₂, smul_sub, ← mul_nsmul', add_sub_cancel,
    mul_assoc]

/-- Sharp cokernel propagation when the right target `B₄` is trivial: if `c₂` kills `coker(α₂)`,
then `c₂` already kills `coker(α₃)` (`\label{thm:ph-sfb-five-exp}`). -/
theorem nsmul_coker_eq_zero_of_subsingleton_target
    {A₂ A₃ B₂ B₃ B₄ : Type*}
    [AddCommGroup A₂] [AddCommGroup A₃] [AddCommGroup B₂] [AddCommGroup B₃] [AddCommGroup B₄]
    [Subsingleton B₄]
    (f₂ : A₂ →+ A₃) (g₂ : B₂ →+ B₃) (g₃ : B₃ →+ B₄)
    (α₂ : A₂ →+ B₂) (α₃ : A₃ →+ B₃)
    (hexB₃ : ∀ b₃ : B₃, g₃ b₃ = 0 → ∃ b₂ : B₂, g₂ b₂ = b₃)
    (hcomm₂ : ∀ a₂ : A₂, α₃ (f₂ a₂) = g₂ (α₂ a₂))
    {c₂ : ℕ} (hc₂ : ∀ b₂ : B₂, ∃ a₂ : A₂, α₂ a₂ = c₂ • b₂)
    (b₃ : B₃) :
    ∃ a₃ : A₃, α₃ a₃ = c₂ • b₃ := by
  obtain ⟨b₂, hb₂⟩ := hexB₃ b₃ (Subsingleton.elim _ _)
  obtain ⟨a₂, ha₂⟩ := hc₂ b₂
  refine ⟨f₂ a₂, ?_⟩
  rw [hcomm₂, ha₂, map_nsmul, hb₂]

/-- Exact kernel cardinality bound in a five-lemma diagram when `α₁` is surjective:
`ker(α₂) → ker(α₃) → ker(α₄)` is exact at `ker(α₃)`, so
`Nat.card α₃.ker ≤ Nat.card α₂.ker * Nat.card α₄.ker` (`\label{thm:ph-sfb-five-card}`). -/
theorem finite_and_card_ker_le_of_exact_five
    {A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ : Type*}
    [AddCommGroup A₁] [AddCommGroup A₂] [AddCommGroup A₃] [AddCommGroup A₄]
    [AddCommGroup B₁] [AddCommGroup B₂] [AddCommGroup B₃] [AddCommGroup B₄]
    (f₁ : A₁ →+ A₂) (f₂ : A₂ →+ A₃) (f₃ : A₃ →+ A₄)
    (g₁ : B₁ →+ B₂) (g₂ : B₂ →+ B₃) (g₃ : B₃ →+ B₄)
    (α₁ : A₁ →+ B₁) (α₂ : A₂ →+ B₂) (α₃ : A₃ →+ B₃) (α₄ : A₄ →+ B₄)
    (h12 : ∀ a₁ : A₁, f₂ (f₁ a₁) = 0)
    (h23 : ∀ a₂ : A₂, f₃ (f₂ a₂) = 0)
    (hexA₃ : ∀ a₃ : A₃, f₃ a₃ = 0 → ∃ a₂ : A₂, f₂ a₂ = a₃)
    (hexB₂ : ∀ b₂ : B₂, g₂ b₂ = 0 → ∃ b₁ : B₁, g₁ b₁ = b₂)
    (hcomm₁ : ∀ a₁ : A₁, α₂ (f₁ a₁) = g₁ (α₁ a₁))
    (hcomm₂ : ∀ a₂ : A₂, α₃ (f₂ a₂) = g₂ (α₂ a₂))
    (hcomm₃ : ∀ a₃ : A₃, α₄ (f₃ a₃) = g₃ (α₃ a₃))
    (hsurj₁ : Function.Surjective α₁)
    (hFin₂ : Finite α₂.ker) (hFin₄ : Finite α₄.ker) :
    Finite α₃.ker ∧ Nat.card α₃.ker ≤ Nat.card α₂.ker * Nat.card α₄.ker := by
  have _ : Finite α₂.ker := hFin₂
  have _ : Finite α₄.ker := hFin₄
  let φ : α₃.ker →+ α₄.ker :=
    { toFun := fun x ↦ ⟨f₃ x.1, by
        rw [AddMonoidHom.mem_ker, hcomm₃, AddMonoidHom.mem_ker.mp x.2, map_zero]⟩
      map_zero' := Subtype.ext (map_zero f₃)
      map_add' := fun x y ↦ Subtype.ext (map_add f₃ x.1 y.1) }
  let ψ : α₂.ker →+ φ.ker :=
    { toFun := fun y ↦ ⟨⟨f₂ y.1, by
        rw [AddMonoidHom.mem_ker, hcomm₂, AddMonoidHom.mem_ker.mp y.2, map_zero]⟩,
        Subtype.ext (h23 y.1)⟩
      map_zero' := Subtype.ext (Subtype.ext (map_zero f₂))
      map_add' := fun x y ↦ Subtype.ext (Subtype.ext (map_add f₂ x.1 y.1)) }
  have hψ_surj : Function.Surjective ψ := by
    rintro ⟨⟨a₃, ha₃⟩, hφa₃⟩
    have hf3 : f₃ a₃ = 0 := congrArg Subtype.val (AddMonoidHom.mem_ker.mp hφa₃)
    obtain ⟨a₂, ha₂⟩ := hexA₃ a₃ hf3
    have hg2 : g₂ (α₂ a₂) = 0 := by
      rw [← hcomm₂, ha₂]
      exact AddMonoidHom.mem_ker.mp ha₃
    obtain ⟨b₁, hb₁⟩ := hexB₂ (α₂ a₂) hg2
    obtain ⟨a₁, ha₁⟩ := hsurj₁ b₁
    refine ⟨⟨a₂ - f₁ a₁, ?_⟩, Subtype.ext (Subtype.ext ?_)⟩
    · rw [AddMonoidHom.mem_ker, map_sub, hcomm₁, ha₁, hb₁, sub_self]
    · change f₂ (a₂ - f₁ a₁) = a₃
      rw [map_sub, ha₂, h12, sub_zero]
  have _ : Finite φ.ker := Finite.of_surjective ψ hψ_surj
  have hCardKer : Nat.card φ.ker ≤ Nat.card α₂.ker :=
    Nat.card_le_card_of_surjective ψ hψ_surj
  have _ : Finite φ.range := Subtype.finite
  have hCardRng : Nat.card φ.range ≤ Nat.card α₄.ker :=
    Nat.card_le_card_of_injective φ.range.subtype φ.range.subtype_injective
  let eQuot : (α₃.ker ⧸ φ.ker) ≃+ φ.range := QuotientAddGroup.quotientKerEquivRange φ
  have _ : Finite (α₃.ker ⧸ φ.ker) := Finite.of_equiv φ.range eQuot.toEquiv.symm
  let eProd : α₃.ker ≃ (α₃.ker ⧸ φ.ker) × φ.ker :=
    AddSubgroup.addGroupEquivQuotientProdAddSubgroup
  refine ⟨Finite.of_equiv _ eProd.symm, ?_⟩
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup φ.ker,
    Nat.card_congr eQuot.toEquiv, mul_comm]
  exact Nat.mul_le_mul hCardKer hCardRng

/-- Exact cokernel cardinality bound when `B₂` is trivial and `α₄` is bijective: the connecting
homomorphism embeds `B₃ ⧸ α₃.range` injectively into `α₅.ker`, giving
`Nat.card (B₃ ⧸ α₃.range) ≤ Nat.card α₅.ker` (`\label{thm:ph-sfb-five-card}`). -/
theorem finite_and_card_coker_le_of_bijective_and_subsingleton
    {A₃ A₄ A₅ B₂ B₃ B₄ B₅ : Type*}
    [AddCommGroup A₃] [AddCommGroup A₄] [AddCommGroup A₅]
    [AddCommGroup B₂] [AddCommGroup B₃] [AddCommGroup B₄] [AddCommGroup B₅]
    [Subsingleton B₂]
    (f₃ : A₃ →+ A₄) (f₄ : A₄ →+ A₅)
    (g₂ : B₂ →+ B₃) (g₃ : B₃ →+ B₄) (g₄ : B₄ →+ B₅)
    (α₃ : A₃ →+ B₃) (α₄ : A₄ →+ B₄) (α₅ : A₅ →+ B₅)
    (hf34 : ∀ a₃ : A₃, f₄ (f₃ a₃) = 0)
    (hg34 : ∀ b₃ : B₃, g₄ (g₃ b₃) = 0)
    (hexA₄ : ∀ a₄ : A₄, f₄ a₄ = 0 → ∃ a₃ : A₃, f₃ a₃ = a₄)
    (hexB₃ : ∀ b₃ : B₃, g₃ b₃ = 0 → ∃ b₂ : B₂, g₂ b₂ = b₃)
    (hcomm₃ : ∀ a₃ : A₃, α₄ (f₃ a₃) = g₃ (α₃ a₃))
    (hcomm₄ : ∀ a₄ : A₄, α₅ (f₄ a₄) = g₄ (α₄ a₄))
    (hbij₄ : Function.Bijective α₄)
    (hFin₅ : Finite α₅.ker) :
    Finite (B₃ ⧸ α₃.range) ∧ Nat.card (B₃ ⧸ α₃.range) ≤ Nat.card α₅.ker := by
  have _ : Finite α₅.ker := hFin₅
  let e₄ : A₄ ≃+ B₄ := AddEquiv.ofBijective α₄ hbij₄
  let δ : B₃ →+ α₅.ker :=
    { toFun := fun b₃ ↦ ⟨f₄ (e₄.symm (g₃ b₃)), by
        rw [AddMonoidHom.mem_ker, hcomm₄]
        have he : α₄ (e₄.symm (g₃ b₃)) = g₃ b₃ := e₄.apply_symm_apply (g₃ b₃)
        rw [he, hg34]⟩
      map_zero' := Subtype.ext (by simp)
      map_add' := fun x y ↦ Subtype.ext (by simp) }
  have hker_eq : δ.ker = α₃.range := by
    ext b₃
    rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]
    constructor
    · intro hδ
      have hf4 : f₄ (e₄.symm (g₃ b₃)) = 0 := congrArg Subtype.val hδ
      obtain ⟨a₃, ha₃⟩ := hexA₄ _ hf4
      have hg3 : g₃ (b₃ - α₃ a₃) = 0 := by
        rw [map_sub, ← hcomm₃, ha₃]
        have he : α₄ (e₄.symm (g₃ b₃)) = g₃ b₃ := e₄.apply_symm_apply (g₃ b₃)
        rw [he, sub_self]
      obtain ⟨b₂, hb₂⟩ := hexB₃ _ hg3
      have hb2_zero : b₂ = 0 := Subsingleton.elim b₂ 0
      rw [hb2_zero, map_zero] at hb₂
      exact ⟨a₃, (sub_eq_zero.mp hb₂.symm).symm⟩
    · rintro ⟨a₃, rfl⟩
      apply Subtype.ext
      change f₄ (e₄.symm (g₃ (α₃ a₃))) = 0
      have he : e₄.symm (g₃ (α₃ a₃)) = f₃ a₃ := by
        apply e₄.injective
        rw [e₄.apply_symm_apply]
        exact (hcomm₃ a₃).symm
      rw [he, hf34]
  let desc : (B₃ ⧸ α₃.range) →+ α₅.ker := QuotientAddGroup.lift α₃.range δ hker_eq.ge
  have hdesc_inj : Function.Injective desc := by
    rw [← AddMonoidHom.ker_eq_bot_iff]
    ext q
    obtain ⟨b₃, rfl⟩ := QuotientAddGroup.mk'_surjective α₃.range q
    rw [AddMonoidHom.mem_ker, AddSubgroup.mem_bot]
    change δ b₃ = 0 ↔ QuotientAddGroup.mk' α₃.range b₃ = 0
    rw [← AddMonoidHom.mem_ker, hker_eq, QuotientAddGroup.mk'_apply,
      QuotientAddGroup.eq_zero_iff]
  exact ⟨Finite.of_injective desc hdesc_inj, Nat.card_le_card_of_injective desc hdesc_inj⟩

/-- Exact cokernel cardinality bound when `B₄` is trivial: `B₂ ⧸ α₂.range` surjects onto
`B₃ ⧸ α₃.range`, giving `Nat.card (B₃ ⧸ α₃.range) ≤ Nat.card (B₂ ⧸ α₂.range)`
(`\label{thm:ph-sfb-five-card}`). -/
theorem finite_and_card_coker_le_of_subsingleton_target
    {A₂ A₃ B₂ B₃ B₄ : Type*}
    [AddCommGroup A₂] [AddCommGroup A₃] [AddCommGroup B₂] [AddCommGroup B₃] [AddCommGroup B₄]
    [Subsingleton B₄]
    (f₂ : A₂ →+ A₃) (g₂ : B₂ →+ B₃) (g₃ : B₃ →+ B₄)
    (α₂ : A₂ →+ B₂) (α₃ : A₃ →+ B₃)
    (hexB₃ : ∀ b₃ : B₃, g₃ b₃ = 0 → ∃ b₂ : B₂, g₂ b₂ = b₃)
    (hcomm₂ : ∀ a₂ : A₂, α₃ (f₂ a₂) = g₂ (α₂ a₂))
    (hFin₂ : Finite (B₂ ⧸ α₂.range)) :
    Finite (B₃ ⧸ α₃.range) ∧ Nat.card (B₃ ⧸ α₃.range) ≤ Nat.card (B₂ ⧸ α₂.range) := by
  have _ : Finite (B₂ ⧸ α₂.range) := hFin₂
  let toQ : B₂ →+ (B₃ ⧸ α₃.range) := (QuotientAddGroup.mk' α₃.range).comp g₂
  have hker : α₂.range ≤ toQ.ker := by
    rintro _ ⟨a₂, rfl⟩
    rw [AddMonoidHom.mem_ker]
    change QuotientAddGroup.mk' α₃.range (g₂ (α₂ a₂)) = 0
    rw [← hcomm₂, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
    exact ⟨f₂ a₂, rfl⟩
  let desc : (B₂ ⧸ α₂.range) →+ (B₃ ⧸ α₃.range) := QuotientAddGroup.lift α₂.range toQ hker
  have hsurj : Function.Surjective desc := by
    intro q
    obtain ⟨b₃, rfl⟩ := QuotientAddGroup.mk'_surjective α₃.range q
    obtain ⟨b₂, hb₂⟩ := hexB₃ b₃ (Subsingleton.elim _ _)
    refine ⟨QuotientAddGroup.mk' α₂.range b₂, ?_⟩
    change QuotientAddGroup.mk' α₃.range (g₂ b₂) = QuotientAddGroup.mk' α₃.range b₃
    rw [hb₂]
  exact ⟨Finite.of_surjective desc hsurj, Nat.card_le_card_of_surjective desc hsurj⟩

/-! ### 2. Quantitative Serre Fibration Comparison on `TopCat.{0}` -/

private theorem subsingleton_of_isZero_modCat {M : ModuleCat.{0} ℤ} (hM : IsZero M) :
    Subsingleton M := by
  refine ⟨fun x y ↦ ?_⟩
  have h0 : (𝟙 M : M ⟶ M) = 0 := hM.eq_of_src _ _
  exact (by simpa using congrArg (fun φ : M ⟶ M ↦ φ.hom x) h0 : x = 0).trans
    (by simpa using congrArg (fun φ : M ⟶ M ↦ φ.hom y) h0 : y = 0).symm

private theorem modCat_comp_apply {M N P : ModuleCat.{0} ℤ} {f : M ⟶ N} {g : N ⟶ P}
    {h : M ⟶ P} (heq : f ≫ g = h) (x : M) : g.hom (f.hom x) = h.hom x := by
  simpa [ModuleCat.hom_comp] using congrArg (fun φ : M ⟶ P ↦ φ.hom x) heq

private theorem modCat_comp_zero_apply {M N P : ModuleCat.{0} ℤ} {f : M ⟶ N} {g : N ⟶ P}
    (heq : f ≫ g = 0) (x : M) : g.hom (f.hom x) = 0 := by
  simpa using modCat_comp_apply heq x

private theorem modCat_square_apply {M₁ M₂ N₁ N₂ : ModuleCat.{0} ℤ}
    {f : M₁ ⟶ M₂} {g : M₂ ⟶ N₂} {h : M₁ ⟶ N₁} {k : N₁ ⟶ N₂}
    (heq : f ≫ g = h ≫ k) (x : M₁) : g.hom (f.hom x) = k.hom (h.hom x) := by
  simpa [ModuleCat.hom_comp] using congrArg (fun φ : M₁ ⟶ N₂ ↦ φ.hom x) heq

private def intModuleHom {A B : ModuleCat.{0} ℤ} (f : (A : Type) →+ (B : Type)) : A ⟶ B :=
  ModuleCat.ofHom
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun r x ↦ by
        have hA : A.isModule = AddCommGroup.toIntModule A := Subsingleton.elim _ _
        have hB : B.isModule = AddCommGroup.toIntModule B := Subsingleton.elim _ _
        change f (@HSMul.hSMul ℤ A A (@instHSMul ℤ A A.isModule.toSMul) r x) =
          @HSMul.hSMul ℤ B B (@instHSMul ℤ B B.isModule.toSMul) r (f x)
        rw [hA, hB]
        exact map_zsmul f r x }

private def modCatSigmaEquivPi {J : Type} [Fintype J] [DecidableEq J]
    (M : J → ModuleCat.{0} ℤ) :
    (∐ M : ModuleCat.{0} ℤ) ≅ ModuleCat.of ℤ (∀ j : J, M j) :=
  let legAdd (j : J) : (M j : Type) →+ (∀ i : J, M i) :=
    { toFun := fun x ↦ Pi.single (M := fun k ↦ (M k : Type)) j x
      map_zero' := Pi.single_zero (M := fun k ↦ (M k : Type)) j
      map_add' := fun x y ↦ Pi.single_add (f := fun k ↦ (M k : Type)) j x y }
  let leg : ∀ j : J, M j ⟶ ModuleCat.of ℤ (∀ i : J, M i) :=
    fun j ↦ intModuleHom (A := M j) (B := ModuleCat.of ℤ (∀ i : J, M i)) (legAdd j)
  let fwd : (∐ M : ModuleCat.{0} ℤ) ⟶ ModuleCat.of ℤ (∀ j : J, M j) := Limits.Sigma.desc leg
  let bwdAdd : (∀ j : J, M j) →+ (∐ M : ModuleCat.{0} ℤ) :=
    { toFun := fun v ↦ ∑ j : J, (Limits.Sigma.ι M j).hom (v j)
      map_zero' := by simp
      map_add' := fun u v ↦ by simp only [Pi.add_apply, map_add, Finset.sum_add_distrib] }
  let bwd : ModuleCat.of ℤ (∀ j : J, M j) ⟶ (∐ M : ModuleCat.{0} ℤ) :=
    intModuleHom (A := ModuleCat.of ℤ (∀ j : J, M j)) (B := (∐ M : ModuleCat.{0} ℤ)) bwdAdd
  { hom := fwd
    inv := bwd
    hom_inv_id := by
      apply Limits.Sigma.hom_ext
      intro j
      rw [Category.comp_id, ← Category.assoc, Limits.Sigma.ι_comp_desc]
      apply ModuleCat.hom_ext
      ext x
      rw [ModuleCat.hom_comp, LinearMap.comp_apply]
      change ∑ i : J, (Limits.Sigma.ι M i).hom (Pi.single (M := fun k ↦ (M k : Type)) j x i) =
        (Limits.Sigma.ι M j).hom x
      rw [Finset.sum_eq_single j]
      · rw [Pi.single_eq_same]
      · intro i _ hij
        rw [Pi.single_eq_of_ne hij, map_zero]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    inv_hom_id := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro v
      funext i
      rw [ModuleCat.hom_comp, LinearMap.comp_apply]
      change fwd.hom (∑ j : J, (Limits.Sigma.ι M j).hom (v j)) i = v i
      rw [map_sum, Finset.sum_apply, Finset.sum_eq_single i]
      · have hι := modCat_comp_apply (Limits.Sigma.ι_comp_desc leg i) (v i)
        rw [hι]
        exact Pi.single_eq_same (M := fun k ↦ (M k : Type)) i (v i)
      · intro j _ hji
        have hι := modCat_comp_apply (Limits.Sigma.ι_comp_desc leg j) (v j)
        rw [hι]
        exact Pi.single_eq_of_ne (M := fun k ↦ (M k : Type)) (Ne.symm hji) (v j)
      · intro hi
        exact absurd (Finset.mem_univ i) hi }

private theorem nsmul_sigma_eq_zero {J : Type} (M : J → ModuleCat.{0} ℤ) {e : ℕ}
    (hM : ∀ (j : J) (x : M j), e • x = 0) (x : (∐ M : ModuleCat.{0} ℤ)) :
    e • x = 0 := by
  have hid : e • 𝟙 (∐ M) = 0 := by
    apply Limits.Sigma.hom_ext
    intro j
    rw [Preadditive.comp_nsmul, Category.comp_id, comp_zero]
    apply ModuleCat.hom_ext
    ext y
    change e • (Limits.Sigma.ι M j).hom y = 0
    rw [← map_nsmul, hM j y, map_zero]
  have hx := congrArg (fun φ : (∐ M : ModuleCat.{0} ℤ) ⟶ ∐ M ↦ φ.hom x) hid
  simpa using hx

private theorem finite_and_card_sigma_le {J : Type} [Finite J] (M : J → ModuleCat.{0} ℤ)
    {T : ℕ} (hFin : ∀ j : J, Finite (M j)) (hCard : ∀ j : J, Nat.card (M j) ≤ T) :
    Finite (∐ M : ModuleCat.{0} ℤ) ∧
      Nat.card (∐ M : ModuleCat.{0} ℤ) ≤ T ^ Nat.card J := by
  classical
  have _ : Fintype J := Fintype.ofFinite J
  have _ : ∀ j : J, Finite (M j) := hFin
  let e := (modCatSigmaEquivPi M).toLinearEquiv.toEquiv
  have _ : Finite (∀ j : J, M j) := Pi.finite
  refine ⟨Finite.of_equiv _ e.symm, ?_⟩
  rw [Nat.card_congr e, Nat.card_pi, Nat.card_eq_fintype_card]
  calc ∏ j : J, Nat.card (M j)
      ≤ ∏ _j : J, T := Finset.prod_le_prod fun j _ ↦ hCard j
    _ = T ^ Fintype.card J := by rw [Finset.prod_const, Finset.card_univ]

private theorem isZero_preimageSkeletonPair_of_lt {E B : TopCat.{0}} {p : E ⟶ B} [T2Space B]
    {C : Set B} [CWComplex C] (hp : TauCeti.TopCat.serreFibrations p) {m r : ℕ} (hr : r < m) :
    IsZero ((TauCeti.TopCat.preimageSkeletonPair p C m).singularHomology (ModuleCat.of ℤ ℤ) r) := by
  rw [IsZero.iff_id_eq_zero]
  exact (TauCeti.TopCat.isColimitCofanSingularHomologyPreimageSkeletonPair C hp ℤ m r).hom_ext
    fun ⟨j⟩ ↦ (TauCeti.TopCat.isZero_singularHomology_preimage_sphere (ModuleCat.of ℤ ℤ)
      (TauCeti.TopCat.mem_serreFibrations_pullbackFst hp (TauCeti.TopCat.cellULiftMap C m j))
      (by simpa using hr)).eq_of_src _ _

private theorem isZero_preimageSkeletonPair_id_of_ne {B : TopCat.{0}} [T2Space B]
    {C : Set B} [CWComplex C] {m r : ℕ} (hne : r ≠ m) :
    IsZero ((TauCeti.TopCat.preimageSkeletonPair (𝟙 B) C m).singularHomology
      (ModuleCat.of ℤ ℤ) r) := by
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact isZero_preimageSkeletonPair_of_lt (MorphismProperty.id_mem _ B) hlt
  · obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hgt.le
    have hq0 : q ≠ 0 := by omega
    refine IsZero.of_iso ?_ (TauCeti.TopCat.preimageSkeletonPairSingularHomologyIsoSigma C
      (MorphismProperty.id_mem _ B) ℤ m q)
    rw [IsZero.iff_id_eq_zero]
    apply Limits.Sigma.hom_ext
    intro j
    rw [Category.comp_id, comp_zero]
    have _ : Unique ((𝟙 B) ⁻¹' {map m j 0} : Set B) :=
      ⟨⟨⟨map m j 0, rfl⟩⟩, fun x ↦ Subtype.ext x.2⟩
    exact (TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace (ModuleCat.of ℤ ℤ)
      (TopCat.of ((𝟙 B) ⁻¹' {map m j 0} : Set B)) hq0).eq_of_src _ _

private theorem isIso_preimagePairMap_diag {E B : TopCat.{0}} {p : E ⟶ B} [T2Space B]
    {C : Set B} [CWComplex C] (hp : TauCeti.TopCat.serreFibrations p)
    (hconn : ∀ b : B, PathConnectedSpace (p.fiber b)) (m : ℕ) :
    IsIso (TopPair.singularHomologyMap
      (TopCat.Hom.preimagePairMap p (Category.comp_id p)
        (TauCeti.skeletonLT_subset_skeletonLT_succ C m))
      (ModuleCat.of ℤ ℤ) m) := by
  let sq : CommSq p p (𝟙 B) (𝟙 B) := ⟨rfl⟩
  have hnat := TauCeti.TopCat.preimageSkeletonPairSingularHomologyIsoSigma_hom_naturality (C := C)
    hp ℤ (MorphismProperty.id_mem _ B) (Category.comp_id p) m 0
    (fun j ↦ sq.fiberMap (map m j 0)) (fun j x ↦ sq.fiberMap_apply_coe _ x)
  have hfibIso : ∀ j : cell C m,
      IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ)).map
        (sq.fiberMap (map m j 0))) := by
    intro j
    have _ : PathConnectedSpace (p.fiber (map m j 0)) := hconn (map m j 0)
    have _ : Unique (TopCat.Hom.fiber (𝟙 B) ((𝟙 B) (map m j 0))) :=
      ⟨⟨⟨map m j 0, rfl⟩⟩, fun x ↦ Subtype.ext x.2⟩
    exact IsIso.of_isIso_fac_right
      (TauCeti.singularHomologyMap_singularHomology₀ε (ModuleCat.of ℤ ℤ)
        (sq.fiberMap (map m j 0)))
  have hsumIso : IsIso (Limits.Sigma.map fun j : cell C m ↦
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ)).map
        (sq.fiberMap (map m j 0))) := by
    have _ := hfibIso
    infer_instance
  have hcompIso : IsIso (TopPair.singularHomologyMap
      (TopCat.Hom.preimagePairMap p (Category.comp_id p)
        (TauCeti.skeletonLT_subset_skeletonLT_succ C m))
      (ModuleCat.of ℤ ℤ) (0 + m) ≫
      (TauCeti.TopCat.preimageSkeletonPairSingularHomologyIsoSigma C
        (MorphismProperty.id_mem _ B) ℤ m 0).hom) := by
    rw [hnat]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance hsumIso
  have hmIso : IsIso (TopPair.singularHomologyMap
      (TopCat.Hom.preimagePairMap p (Category.comp_id p)
        (TauCeti.skeletonLT_subset_skeletonLT_succ C m))
      (ModuleCat.of ℤ ℤ) (0 + m)) :=
    IsIso.of_isIso_comp_right _
      (TauCeti.TopCat.preimageSkeletonPairSingularHomologyIsoSigma C
        (MorphismProperty.id_mem _ B) ℤ m 0).hom
  have h0m : 0 + m = m := zero_add m
  rwa [h0m] at hmIso

private theorem nsmul_preimageSkeletonPair_eq_zero {E B : TopCat.{0}} {p : E ⟶ B} [T2Space B]
    {C : Set B} [CWComplex C] (hp : TauCeti.TopCat.serreFibrations p)
    {m q : ℕ} {e : ℕ}
    (hfib : ∀ (b : B) (x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj
      (ModuleCat.of ℤ ℤ)).obj (p.fiber b)), e • x = 0)
    (x : ((TauCeti.TopCat.preimageSkeletonPair p C m).singularHomology
      (ModuleCat.of ℤ ℤ) (q + m) : ModuleCat.{0} ℤ)) :
    e • x = 0 := by
  let iso := TauCeti.TopCat.preimageSkeletonPairSingularHomologyIsoSigma C hp ℤ m q
  apply iso.toLinearEquiv.injective
  rw [map_nsmul, map_zero]
  exact nsmul_sigma_eq_zero _ (fun j y ↦ hfib (map m j 0) y) (iso.toLinearEquiv x)

private theorem isEmpty_preimage_skeletonLT_zero_local {X B : TopCat.{0}} [T2Space B]
    (C : Set B) [CWComplex C] (q : X ⟶ B) :
    IsEmpty (q ⁻¹' (skeletonLT C ((0 : ℕ) : ℕ∞) : Set B)) := by
  have hD : (skeletonLT C ((0 : ℕ) : ℕ∞) : Set B) = ∅ := CWComplex.skeletonLT_zero_eq_empty
  rw [hD, preimage_empty]
  infer_instance

private theorem isIso_singularHomologyπ_of_isEmpty_local (P : TopPair.{0}) [IsEmpty P.snd]
    (r : ℕ) : IsIso (P.singularHomologyπ (ModuleCat.of ℤ ℤ) r) :=
  inferInstance

private theorem isZero_id_preimage_skeletonLT_of_lt {B : TopCat.{0}} [T2Space B]
    {C : Set B} [CWComplex C] :
    ∀ {m r : ℕ}, m < r →
      IsZero ((TopCat.toSSet.obj
        (TopCat.of ((𝟙 B) ⁻¹' (skeletonLT C ((m + 1 : ℕ) : ℕ∞) : Set B)))).homology
          (ModuleCat.of ℤ ℤ) r)
  | 0, r, hr => by
    let P := TopPair.ofInclusion (X := B)
      (preimage_mono (f := 𝟙 B) (TauCeti.skeletonLT_subset_skeletonLT_succ C 0))
    have hIsoπ : IsIso (P.singularHomologyπ (ModuleCat.of ℤ ℤ) r) :=
      @isIso_singularHomologyπ_of_isEmpty_local P (isEmpty_preimage_skeletonLT_zero_local C (𝟙 B)) r
    have hz : IsZero (P.singularHomology (ModuleCat.of ℤ ℤ) r) :=
      isZero_preimageSkeletonPair_id_of_ne (m := 0) (r := r) (by omega)
    exact hz.of_iso (@asIso _ _ _ _ (P.singularHomologyπ (ModuleCat.of ℤ ℤ) r) hIsoπ)
  | m + 1, r, hr => by
    let P := TopPair.ofInclusion (X := B)
      (preimage_mono (f := 𝟙 B) (TauCeti.skeletonLT_subset_skeletonLT_succ C (m + 1)))
    have hprev : IsZero ((TopCat.toSSet.obj P.snd).homology (ModuleCat.of ℤ ℤ) r) :=
      isZero_id_preimage_skeletonLT_of_lt (m := m) (r := r) (by omega)
    have hrel : IsZero (P.singularHomology (ModuleCat.of ℤ ℤ) r) :=
      isZero_preimageSkeletonPair_id_of_ne (m := m + 1) (r := r) (by omega)
    have hex := P.singularHomology_exact_space (ModuleCat.of ℤ ℤ) r
    have hsubRel := subsingleton_of_isZero_modCat hrel
    have hsubPrev := subsingleton_of_isZero_modCat hprev
    rw [IsZero.iff_id_eq_zero]
    apply ModuleCat.hom_ext
    ext z
    change z = 0
    obtain ⟨w, hw⟩ :=
      (ShortComplex.moduleCat_exact_iff _).mp hex z (@Subsingleton.elim _ hsubRel _ _)
    have hw0 : w = 0 := @Subsingleton.elim _ hsubPrev w 0
    rw [← hw, hw0, map_zero]
    rfl

private theorem exists_cw_skeleton_homology_square
    {E B : TopCat.{0}} {p : E ⟶ B} [T2Space B] [CWComplex (univ : Set B)]
    (hp : TauCeti.TopCat.serreFibrations p) (r : ℕ) :
    let H := (singularHomologyFunctor (ModuleCat.{0} ℤ) r).obj (ModuleCat.of ℤ ℤ)
    let pSkel := p.preimageMap (Category.comp_id p)
      (skeletonLT (univ : Set B) ((r + 1 + 1 : ℕ) : ℕ∞) : Set B)
    ∃ (eE : ((TopCat.toSSet.obj
        (TopCat.of (p ⁻¹' (skeletonLT (univ : Set B) ((r + 1 + 1 : ℕ) : ℕ∞) : Set B)))).homology
          (ModuleCat.of ℤ ℤ) r : ModuleCat.{0} ℤ) ≃ₗ[ℤ] H.obj E)
      (eB : ((TopCat.toSSet.obj
        (TopCat.of ((𝟙 B) ⁻¹' (skeletonLT (univ : Set B) ((r + 1 + 1 : ℕ) : ℕ∞) : Set B)))).homology
          (ModuleCat.of ℤ ℤ) r : ModuleCat.{0} ℤ) ≃ₗ[ℤ] H.obj B),
      ∀ z, (H.map p).hom (eE z) =
        eB ((SSet.homologyMap (TopCat.toSSet.map pSkel) (ModuleCat.of ℤ ℤ) r).hom z) := by
  intro H pSkel
  have hST := CWComplex.skeletonLT_mono (C := (univ : Set B)) (le_top : ((r + 1 : ℕ) : ℕ∞) + 1 ≤ ⊤)
  let PE := TopPair.ofInclusion (X := E) (preimage_mono (f := p) hST)
  let PB := TopPair.ofInclusion (X := B) (preimage_mono (f := 𝟙 B) hST)
  let fPair : PE ⟶ PB := TopCat.Hom.preimagePairMap p (Category.comp_id p) hST
  have hIsoPE : IsIso (SSet.homologyMap (TopCat.toSSet.map PE.map) (ModuleCat.of ℤ ℤ) r) :=
    PE.isIso_homologyMap_map_of_isZero (ModuleCat.of ℤ ℤ)
      (TauCeti.TopCat.isZero_singularHomology_preimage_skeletonLT hp ℤ le_top (by omega))
      (TauCeti.TopCat.isZero_singularHomology_preimage_skeletonLT hp ℤ le_top (by omega))
  have hIsoPB : IsIso (SSet.homologyMap (TopCat.toSSet.map PB.map) (ModuleCat.of ℤ ℤ) r) :=
    PB.isIso_homologyMap_map_of_isZero (ModuleCat.of ℤ ℤ)
      (TauCeti.TopCat.isZero_singularHomology_preimage_skeletonLT
        (MorphismProperty.id_mem _ B) ℤ le_top (by omega))
      (TauCeti.TopCat.isZero_singularHomology_preimage_skeletonLT
        (MorphismProperty.id_mem _ B) ℤ le_top (by omega))
  have htop_pre : ∀ (X : TopCat.{0}) (q : X ⟶ B),
      (q ⁻¹' (skeletonLT (univ : Set B) ⊤ : Set B)) = (univ : Set X) := fun X q ↦ by
    rw [CWComplex.skeletonLT_top, preimage_univ]
  let ιE : PE.fst ≅ E :=
    TopCat.isoOfHomeo ((Homeomorph.setCongr (htop_pre E p)).trans (Homeomorph.Set.univ E))
  let ιB : PB.fst ≅ B :=
    TopCat.isoOfHomeo ((Homeomorph.setCongr (htop_pre B (𝟙 B))).trans (Homeomorph.Set.univ B))
  have hcomm_univ : TopPair.Hom.fst fPair ≫ ιB.hom = ιE.hom ≫ p := by
    ext x
    change ((TopPair.Hom.fst fPair) x).1 = p.hom x.1
    rw [TopCat.Hom.preimagePairMap_fst]
    exact TopCat.Hom.coe_preimageMap_apply p (Category.comp_id p) _ x
  have hcast : (((r + 1 : ℕ) : ℕ∞) + 1) = ((r + 1 + 1 : ℕ) : ℕ∞) := by norm_cast
  let eCastE : TopCat.of (p ⁻¹' (skeletonLT (univ : Set B) ((r + 1 + 1 : ℕ) : ℕ∞) : Set B)) ≅
      PE.snd := TopCat.isoOfHomeo (Homeomorph.setCongr (by rw [hcast]))
  let eCastB : TopCat.of ((𝟙 B) ⁻¹' (skeletonLT (univ : Set B) ((r + 1 + 1 : ℕ) : ℕ∞) : Set B)) ≅
      PB.snd := TopCat.isoOfHomeo (Homeomorph.setCongr (by rw [hcast]))
  have hcast_sq : eCastE.hom ≫ TopPair.Hom.snd fPair = pSkel ≫ eCastB.hom := by
    ext x
    apply Subtype.ext
    change ((TopPair.Hom.snd fPair) (eCastE.hom x)).1 = (pSkel x).1
    rw [TopCat.Hom.preimagePairMap_snd]
    exact (TopCat.Hom.coe_preimageMap_apply p (Category.comp_id p) _ (eCastE.hom x)).trans
      (TopCat.Hom.coe_preimageMap_apply p (Category.comp_id p) _ x).symm
  have hIsoHPE : IsIso (H.map PE.map) :=
    (TauCeti.singularHomologyFunctor_obj_map (ModuleCat.of ℤ ℤ) r PE.map).symm ▸ hIsoPE
  have hIsoHPB : IsIso (H.map PB.map) :=
    (TauCeti.singularHomologyFunctor_obj_map (ModuleCat.of ℤ ℤ) r PB.map).symm ▸ hIsoPB
  let isoE : H.obj (TopCat.of (p ⁻¹' (skeletonLT (univ : Set B) ((r + 1 + 1 : ℕ) : ℕ∞) : Set B))) ≅
      H.obj E :=
    H.mapIso eCastE ≪≫ @asIso _ _ _ _ (H.map PE.map) hIsoHPE ≪≫ H.mapIso ιE
  let isoB : H.obj (TopCat.of ((𝟙 B) ⁻¹'
      (skeletonLT (univ : Set B) ((r + 1 + 1 : ℕ) : ℕ∞) : Set B))) ≅ H.obj B :=
    H.mapIso eCastB ≪≫ @asIso _ _ _ _ (H.map PB.map) hIsoHPB ≪≫ H.mapIso ιB
  refine ⟨isoE.toLinearEquiv, isoB.toLinearEquiv, fun z ↦ ?_⟩
  have hmap : isoE.hom ≫ H.map p = H.map pSkel ≫ isoB.hom := by
    change (H.map eCastE.hom ≫ H.map PE.map ≫ H.map ιE.hom) ≫ H.map p =
      H.map pSkel ≫ (H.map eCastB.hom ≫ H.map PB.map ≫ H.map ιB.hom)
    simp only [Category.assoc, ← H.map_comp]
    congr 1
    rw [← hcomm_univ, ← Category.assoc PE.map, (TopPair.Hom.w fPair).symm, Category.assoc,
      ← Category.assoc eCastE.hom, hcast_sq, Category.assoc]
  exact (TauCeti.singularHomologyFunctor_obj_map (ModuleCat.of ℤ ℤ) r pSkel) ▸
    modCat_square_apply hmap z

private theorem prod_Icc_zero_if_one_le (f : ℕ → ℕ) (n : ℕ) :
    (∏ q ∈ Finset.Icc 0 n, if 1 ≤ q then f q else 1) = ∏ q ∈ Finset.Icc 1 n, f q := by
  have hI : Finset.Icc 0 n = insert 0 (Finset.Icc 1 n) := by
    ext q
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hI, Finset.prod_insert (by simp)]
  have h0 : ¬ (1 ≤ (0 : ℕ)) := by omega
  simp only [h0, ↓reduceIte, one_mul]
  refine Finset.prod_congr rfl fun q hq ↦ ?_
  have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
  simp only [hq1, ↓reduceIte]

private theorem topPair_homologyMap_comm₂ {P P' : TopPair.{0}} (fPair : P ⟶ P') (r : ℕ)
    (a₂ : ((TopCat.toSSet.obj P.snd).homology (ModuleCat.of ℤ ℤ) r : ModuleCat.{0} ℤ)) :
    (SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.fst fPair)) (ModuleCat.of ℤ ℤ) r).hom
      ((SSet.homologyMap (TopCat.toSSet.map P.map) (ModuleCat.of ℤ ℤ) r).hom a₂) =
      (SSet.homologyMap (TopCat.toSSet.map P'.map) (ModuleCat.of ℤ ℤ) r).hom
        ((SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.snd fPair)) (ModuleCat.of ℤ ℤ) r).hom
          a₂) := by
  have hw : SSet.homologyMap (TopCat.toSSet.map P.map) (ModuleCat.of ℤ ℤ) r ≫
      SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.fst fPair)) (ModuleCat.of ℤ ℤ) r =
      SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.snd fPair)) (ModuleCat.of ℤ ℤ) r ≫
      SSet.homologyMap (TopCat.toSSet.map P'.map) (ModuleCat.of ℤ ℤ) r := by
    rw [← SSet.homologyMap_comp, ← SSet.homologyMap_comp, ← Functor.map_comp, ← Functor.map_comp,
      TopPair.Hom.w]
  exact modCat_square_apply hw a₂

private theorem prod_Icc_sub_succ_eq_of_ge (f : ℕ → ℕ) {r m : ℕ} (hge : r ≤ m + 1) :
    (∏ q ∈ Finset.Icc (r - (m + 1)) r, if 1 ≤ q then f q else 1) =
      (∏ q ∈ Finset.Icc (r - m) r, if 1 ≤ q then f q else 1) := by
  by_cases hmr : m < r
  · obtain rfl : r = m + 1 := by omega
    rw [Nat.sub_self, show m + 1 - m = 1 by omega, prod_Icc_zero_if_one_le]
    exact Finset.prod_congr rfl fun q hq ↦ by
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
      simp only [hq1, ↓reduceIte]
  · rw [show r - (m + 1) = 0 by omega, show r - m = 0 by omega]

private theorem ite_lt_succ_eq_of_ne (v : ℕ) {r m : ℕ} (hrm : r ≠ m + 1) :
    (if m + 1 < r then 1 else v) = (if m < r then 1 else v) := by
  by_cases h : m + 1 < r
  · simp only [h, show m < r by omega, ↓reduceIte]
  · simp only [h, show ¬ m < r by omega, ↓reduceIte]

private theorem finset_Icc_sub_succ {r m : ℕ} (hlt : m + 1 < r) :
    Finset.Icc (r - (m + 1)) r = insert (r - (m + 1)) (Finset.Icc (r - m) r) ∧
      r - (m + 1) ∉ Finset.Icc (r - m) r := by
  refine ⟨Finset.ext fun q ↦ ?_, by
    simp only [Finset.mem_Icc]
    omega⟩
  simp only [Finset.mem_Icc, Finset.mem_insert]
  omega

private theorem isIso_preimagePair_fst_zero {E B : TopCat.{0}} {p : E ⟶ B} [T2Space B]
    {C : Set B} [CWComplex C] (hp : TauCeti.TopCat.serreFibrations p)
    (hconn : ∀ b : B, PathConnectedSpace (p.fiber b)) :
    let fPair := TopCat.Hom.preimagePairMap p (Category.comp_id p)
      (TauCeti.skeletonLT_subset_skeletonLT_succ C 0)
    IsIso (SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.fst fPair)) (ModuleCat.of ℤ ℤ) 0) := by
  intro fPair
  let P := TopPair.ofInclusion (X := E)
    (preimage_mono (f := p) (TauCeti.skeletonLT_subset_skeletonLT_succ C 0))
  let P' := TopPair.ofInclusion (X := B)
    (preimage_mono (f := 𝟙 B) (TauCeti.skeletonLT_subset_skeletonLT_succ C 0))
  have hIsoπP : IsIso (P.singularHomologyπ (ModuleCat.of ℤ ℤ) 0) :=
    @isIso_singularHomologyπ_of_isEmpty_local P (isEmpty_preimage_skeletonLT_zero_local C p) 0
  have hIsoπP' : IsIso (P'.singularHomologyπ (ModuleCat.of ℤ ℤ) 0) :=
    @isIso_singularHomologyπ_of_isEmpty_local P' (isEmpty_preimage_skeletonLT_zero_local C (𝟙 B)) 0
  have hIso0 : IsIso (TopPair.singularHomologyMap fPair (ModuleCat.of ℤ ℤ) 0) :=
    isIso_preimagePairMap_diag hp hconn 0
  have hIsoComp : IsIso (SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.fst fPair))
      (ModuleCat.of ℤ ℤ) 0 ≫ P'.singularHomologyπ (ModuleCat.of ℤ ℤ) 0) := by
    rw [TopPair.singularHomologyπ_naturality (f := fPair) (R := ModuleCat.of ℤ ℤ) 0]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ hIsoπP hIso0
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ hIsoπP' hIsoComp

private theorem preimageMap_skeletonLT_pair_surj_top
    {E B : TopCat.{0}} {p : E ⟶ B} [T2Space B] {C : Set B} [CWComplex C]
    (hp : TauCeti.TopCat.serreFibrations p)
    (hconn : ∀ b : B, PathConnectedSpace (p.fiber b)) (m r : ℕ) :
    let fPair := TopCat.Hom.preimagePairMap p (Category.comp_id p)
      (TauCeti.skeletonLT_subset_skeletonLT_succ C (m + 1))
    Function.Surjective
      (TopPair.singularHomologyMap fPair (ModuleCat.of ℤ ℤ) (r + 1)).hom.toAddMonoidHom := by
  intro fPair b₁
  by_cases hrm : r + 1 = m + 1
  · have _ : IsIso (TopPair.singularHomologyMap fPair (ModuleCat.of ℤ ℤ) (r + 1)) := by
      rw [hrm]
      exact isIso_preimagePairMap_diag hp hconn (m + 1)
    let iso := asIso (TopPair.singularHomologyMap fPair (ModuleCat.of ℤ ℤ) (r + 1))
    exact ⟨iso.inv.hom b₁, modCat_comp_apply iso.inv_hom_id b₁⟩
  · have hsub := subsingleton_of_isZero_modCat
      (isZero_preimageSkeletonPair_id_of_ne (B := B) (C := C) hrm)
    exact ⟨0, (map_zero _).trans (@Subsingleton.elim _ hsub 0 b₁)⟩

private theorem topPair_δ_comp_zero (P : TopPair.{0}) (r : ℕ) (a : _) :
    (SSet.homologyMap (TopCat.toSSet.map P.map) (ModuleCat.of ℤ ℤ) r).hom.toAddMonoidHom
      ((P.singularHomologyδ (ModuleCat.of ℤ ℤ) (r + 1) r rfl).hom.toAddMonoidHom a) = 0 :=
  modCat_comp_zero_apply (P.singularHomologyδ_comp (ModuleCat.of ℤ ℤ) (r + 1) r rfl) a

private theorem topPair_π_comp_δ_zero (P : TopPair.{0}) (m : ℕ) (a : _) :
    (P.singularHomologyδ (ModuleCat.of ℤ ℤ) (m + 1) m rfl).hom.toAddMonoidHom
      ((P.singularHomologyπ (ModuleCat.of ℤ ℤ) (m + 1)).hom.toAddMonoidHom a) = 0 :=
  modCat_comp_zero_apply
    (P.singularHomologyπ_comp_singularHomologyδ (ModuleCat.of ℤ ℤ) (m + 1) m rfl) a

private theorem topPair_exact_space (P : TopPair.{0}) (r : ℕ) {a : _}
    (ha : (P.singularHomologyπ (ModuleCat.of ℤ ℤ) r).hom.toAddMonoidHom a = 0) :
    ∃ a', (SSet.homologyMap (TopCat.toSSet.map P.map) (ModuleCat.of ℤ ℤ) r).hom.toAddMonoidHom a' =
      a :=
  (ShortComplex.moduleCat_exact_iff _).mp (P.singularHomology_exact_space (ModuleCat.of ℤ ℤ) r) a ha

private theorem topPair_exact_subspace (P : TopPair.{0}) (r : ℕ) {b : _}
    (hb : (SSet.homologyMap (TopCat.toSSet.map P.map) (ModuleCat.of ℤ ℤ) r).hom.toAddMonoidHom b =
      0) :
    ∃ b', (P.singularHomologyδ (ModuleCat.of ℤ ℤ) (r + 1) r rfl).hom.toAddMonoidHom b' = b :=
  (ShortComplex.moduleCat_exact_iff _).mp
    (P.singularHomology_exact_subspace (ModuleCat.of ℤ ℤ) (r + 1) r rfl) b hb

private theorem topPair_exact_relative (P : TopPair.{0}) (m : ℕ) {a : _}
    (ha : (P.singularHomologyδ (ModuleCat.of ℤ ℤ) (m + 1) m rfl).hom.toAddMonoidHom a = 0) :
    ∃ a', (P.singularHomologyπ (ModuleCat.of ℤ ℤ) (m + 1)).hom.toAddMonoidHom a' = a :=
  (ShortComplex.moduleCat_exact_iff _).mp
    (P.singularHomology_exact_relative (ModuleCat.of ℤ ℤ) (m + 1) m rfl) a ha

private theorem topPair_δ_comm {P P' : TopPair.{0}} (f : P ⟶ P') (r : ℕ) (a : _) :
    (SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.snd f))
        (ModuleCat.of ℤ ℤ) r).hom.toAddMonoidHom
      ((P.singularHomologyδ (ModuleCat.of ℤ ℤ) (r + 1) r rfl).hom.toAddMonoidHom a) =
      (P'.singularHomologyδ (ModuleCat.of ℤ ℤ) (r + 1) r rfl).hom.toAddMonoidHom
        ((TopPair.singularHomologyMap f (ModuleCat.of ℤ ℤ) (r + 1)).hom.toAddMonoidHom a) :=
  modCat_square_apply (TopPair.singularHomologyδ_naturality (R := ModuleCat.of ℤ ℤ) f (r + 1) r rfl)
    a

private theorem topPair_π_comm {P P' : TopPair.{0}} (f : P ⟶ P') (r : ℕ) (a : _) :
    (TopPair.singularHomologyMap f (ModuleCat.of ℤ ℤ) r).hom.toAddMonoidHom
      ((P.singularHomologyπ (ModuleCat.of ℤ ℤ) r).hom.toAddMonoidHom a) =
      (P'.singularHomologyπ (ModuleCat.of ℤ ℤ) r).hom.toAddMonoidHom
        ((SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.fst f))
          (ModuleCat.of ℤ ℤ) r).hom.toAddMonoidHom a) :=
  (modCat_square_apply (TopPair.singularHomologyπ_naturality (f := f) (R := ModuleCat.of ℤ ℤ) r)
    a).symm

private theorem preimageMap_skeletonLT_ker_and_coker_nsmul
    {E B : TopCat.{0}} {p : E ⟶ B} [T2Space B] {C : Set B} [CWComplex C]
    (hp : TauCeti.TopCat.serreFibrations p)
    (hconn : ∀ b : B, PathConnectedSpace (p.fiber b))
    (e : ℕ → ℕ) (k : ℕ)
    (hfib : ∀ (b : B) (q : ℕ), 1 ≤ q → q ≤ k →
      ∀ x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).obj
        (p.fiber b), e q • x = 0) :
    ∀ (m r : ℕ), r ≤ k →
      (∀ x : ((TopCat.toSSet.obj
          (TopCat.of (p ⁻¹' (skeletonLT C ((m + 1 : ℕ) : ℕ∞) : Set B)))).homology
            (ModuleCat.of ℤ ℤ) r : ModuleCat.{0} ℤ),
        (SSet.homologyMap (TopCat.toSSet.map
          (p.preimageMap (Category.comp_id p)
            (skeletonLT C ((m + 1 : ℕ) : ℕ∞) : Set B))) (ModuleCat.of ℤ ℤ) r).hom x = 0 →
        (∏ q ∈ Finset.Icc (r - m) r, if 1 ≤ q then e q else 1) • x = 0) ∧
      (∀ y : ((TopCat.toSSet.obj
          (TopCat.of ((𝟙 B) ⁻¹' (skeletonLT C ((m + 1 : ℕ) : ℕ∞) : Set B)))).homology
            (ModuleCat.of ℤ ℤ) r : ModuleCat.{0} ℤ),
        ∃ x : ((TopCat.toSSet.obj
          (TopCat.of (p ⁻¹' (skeletonLT C ((m + 1 : ℕ) : ℕ∞) : Set B)))).homology
            (ModuleCat.of ℤ ℤ) r : ModuleCat.{0} ℤ),
        (SSet.homologyMap (TopCat.toSSet.map
          (p.preimageMap (Category.comp_id p)
            (skeletonLT C ((m + 1 : ℕ) : ℕ∞) : Set B))) (ModuleCat.of ℤ ℤ) r).hom x =
          (if m < r then 1 else ∏ q ∈ Finset.Icc 1 (r - 1), e q) • y) := by
  intro m
  induction m with
  | zero =>
    intro r hr
    let P := TopPair.ofInclusion (X := E)
      (preimage_mono (f := p) (TauCeti.skeletonLT_subset_skeletonLT_succ C 0))
    let P' := TopPair.ofInclusion (X := B)
      (preimage_mono (f := 𝟙 B) (TauCeti.skeletonLT_subset_skeletonLT_succ C 0))
    let fPair : P ⟶ P' := TopCat.Hom.preimagePairMap p (Category.comp_id p)
      (TauCeti.skeletonLT_subset_skeletonLT_succ C 0)
    rcases eq_or_ne r 0 with rfl | hr0
    · have hIsoFst := isIso_preimagePair_fst_zero (C := C) hp hconn
      let e0 := (@asIso _ _ _ _ (SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.fst fPair))
        (ModuleCat.of ℤ ℤ) 0) hIsoFst).toLinearEquiv
      have hfst : TopPair.Hom.fst fPair = p.preimageMap (Category.comp_id p)
          (skeletonLT C ((1 : ℕ) : ℕ∞) : Set B) :=
        TopCat.Hom.preimagePairMap_fst p (Category.comp_id p)
          (TauCeti.skeletonLT_subset_skeletonLT_succ C 0)
      rw [← hfst]
      exact ⟨fun x hx ↦ by
          have hx0 : x = 0 := e0.injective (by
            change (SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.fst fPair))
              (ModuleCat.of ℤ ℤ) 0).hom x = e0 0
            rw [map_zero]
            exact hx)
          simp [hx0],
        fun y ↦ ⟨e0.symm y, (e0.apply_symm_apply y).trans (one_smul ℕ y).symm⟩⟩
    · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
      have hIsoπP : IsIso (P.singularHomologyπ (ModuleCat.of ℤ ℤ) r) :=
        @isIso_singularHomologyπ_of_isEmpty_local P (isEmpty_preimage_skeletonLT_zero_local C p) r
      have hB0 := subsingleton_of_isZero_modCat (isZero_id_preimage_skeletonLT_of_lt (C := C) hr1)
      refine ⟨fun x _ ↦ ?_, fun y ↦ ⟨0, by rw [@Subsingleton.elim _ hB0 y 0, map_zero, smul_zero]⟩⟩
      have hprod : (∏ q ∈ Finset.Icc (r - 0) r, if 1 ≤ q then e q else 1) = e r := by simp [hr1]
      rw [hprod]
      let πE := (@asIso _ _ _ _ (P.singularHomologyπ (ModuleCat.of ℤ ℤ) r) hIsoπP).toLinearEquiv
      have hπ : πE (e r • x) = e r • πE x := map_nsmul πE (e r) x
      have h0 : e r • πE x = 0 :=
        nsmul_preimageSkeletonPair_eq_zero hp (m := 0) (q := r)
          (fun b z ↦ hfib b r hr1 hr z) (πE x)
      exact πE.injective (hπ.trans (h0.trans (map_zero πE).symm))
  | succ m ih =>
    intro r hr
    let P := TopPair.ofInclusion (X := E)
      (preimage_mono (f := p) (TauCeti.skeletonLT_subset_skeletonLT_succ C (m + 1)))
    let P' := TopPair.ofInclusion (X := B)
      (preimage_mono (f := 𝟙 B) (TauCeti.skeletonLT_subset_skeletonLT_succ C (m + 1)))
    let fPair : P ⟶ P' := TopCat.Hom.preimagePairMap p (Category.comp_id p)
      (TauCeti.skeletonLT_subset_skeletonLT_succ C (m + 1))
    let f₁ := (P.singularHomologyδ (ModuleCat.of ℤ ℤ) (r + 1) r rfl).hom.toAddMonoidHom
    let f₂ := (SSet.homologyMap (TopCat.toSSet.map P.map) (ModuleCat.of ℤ ℤ) r).hom.toAddMonoidHom
    let f₃ := (P.singularHomologyπ (ModuleCat.of ℤ ℤ) r).hom.toAddMonoidHom
    let g₁ := (P'.singularHomologyδ (ModuleCat.of ℤ ℤ) (r + 1) r rfl).hom.toAddMonoidHom
    let g₂ := (SSet.homologyMap (TopCat.toSSet.map P'.map) (ModuleCat.of ℤ ℤ) r).hom.toAddMonoidHom
    let g₃ := (P'.singularHomologyπ (ModuleCat.of ℤ ℤ) r).hom.toAddMonoidHom
    let α₁ := (TopPair.singularHomologyMap fPair (ModuleCat.of ℤ ℤ) (r + 1)).hom.toAddMonoidHom
    let α₂ := (SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.snd fPair))
      (ModuleCat.of ℤ ℤ) r).hom.toAddMonoidHom
    let α₃ := (SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.fst fPair))
      (ModuleCat.of ℤ ℤ) r).hom.toAddMonoidHom
    let α₄ := (TopPair.singularHomologyMap fPair (ModuleCat.of ℤ ℤ) r).hom.toAddMonoidHom
    have hc₁ : ∀ b₁, ∃ a₁, α₁ a₁ = (1 : ℕ) • b₁ := fun b₁ ↦
      (one_smul ℕ b₁).symm ▸ preimageMap_skeletonLT_pair_surj_top hp hconn m r b₁
    have hfst := TopCat.Hom.preimagePairMap_fst p (Category.comp_id p)
      (TauCeti.skeletonLT_subset_skeletonLT_succ C (m + 1))
    have hsnd := TopCat.Hom.preimagePairMap_snd p (Category.comp_id p)
      (TauCeti.skeletonLT_subset_skeletonLT_succ C (m + 1))
    obtain ⟨hk₂', hc₂'⟩ := ih r hr
    have hk₂ : ∀ a₂, α₂ a₂ = 0 →
        (∏ q ∈ Finset.Icc (r - m) r, if 1 ≤ q then e q else 1) • a₂ = 0 := fun a₂ ha₂ ↦ by
      dsimp only [α₂] at ha₂
      rw [hsnd] at ha₂
      exact hk₂' a₂ ha₂
    have hc₂ : ∀ b₂, ∃ a₂, α₂ a₂ =
        (if m < r then 1 else ∏ q ∈ Finset.Icc 1 (r - 1), e q) • b₂ := fun b₂ ↦ by
      dsimp only [α₂]
      rw [hsnd]
      exact hc₂' b₂
    rw [← hfst]
    constructor
    · intro x hx
      rcases lt_or_ge (m + 1) r with hlt | hge
      · have hq_eq : (r - (m + 1)) + (m + 1) = r := Nat.sub_add_cancel hlt.le
        have hq1 : 1 ≤ r - (m + 1) := by omega
        have hk₄ : ∀ a₄, α₄ a₄ = 0 → e (r - (m + 1)) • a₄ = 0 := fun a₄ _ ↦ by
          have hzero := nsmul_preimageSkeletonPair_eq_zero hp (C := C) (m := m + 1)
            (q := r - (m + 1)) (e := e (r - (m + 1)))
            (fun b z ↦ hfib b (r - (m + 1)) hq1 (by omega) z)
          rw [hq_eq] at hzero
          exact hzero a₄
        have hfive := nsmul_ker_eq_zero_of_five_lemma f₁ f₂ f₃ g₁ g₂ g₃ α₁ α₂ α₃ α₄
          (topPair_δ_comp_zero P r) (fun _ h ↦ topPair_exact_space P r h)
          (fun _ h ↦ topPair_exact_subspace P' r h) (topPair_δ_comm fPair r)
          (topPair_homologyMap_comm₂ fPair r) (topPair_π_comm fPair r) hc₁ hk₂ hk₄ hx
        obtain ⟨hIcc, hnotmem⟩ := finset_Icc_sub_succ hlt
        rw [hIcc, Finset.prod_insert hnotmem]
        simp only [hq1, ↓reduceIte]
        rw [mul_comm]
        rw [mul_one] at hfive
        exact hfive
      · have hk₄ : ∀ a₄, α₄ a₄ = 0 → (1 : ℕ) • a₄ = 0 := fun a₄ ha₄ ↦ by
          rw [one_smul]
          rcases eq_or_lt_of_le hge with heq | hgt
          · have hIso : IsIso (TopPair.singularHomologyMap fPair (ModuleCat.of ℤ ℤ) r) := by
              subst heq
              exact isIso_preimagePairMap_diag hp hconn (m + 1)
            have _ := hIso
            exact (asIso (TopPair.singularHomologyMap fPair
              (ModuleCat.of ℤ ℤ) r)).toLinearEquiv.injective (by simpa [α₄] using ha₄)
          · have hsub :=
              subsingleton_of_isZero_modCat (isZero_preimageSkeletonPair_of_lt (C := C) hp hgt)
            exact @Subsingleton.elim _ hsub a₄ 0
        have hfive := nsmul_ker_eq_zero_of_five_lemma f₁ f₂ f₃ g₁ g₂ g₃ α₁ α₂ α₃ α₄
          (topPair_δ_comp_zero P r) (fun _ h ↦ topPair_exact_space P r h)
          (fun _ h ↦ topPair_exact_subspace P' r h) (topPair_δ_comm fPair r)
          (topPair_homologyMap_comm₂ fPair r) (topPair_π_comm fPair r) hc₁ hk₂ hk₄ hx
        rw [prod_Icc_sub_succ_eq_of_ge e hge]
        rw [mul_one, mul_one] at hfive
        exact hfive
    · intro y
      by_cases hrm : r = m + 1
      · subst hrm
        have hc₂'' : ∀ b₂, ∃ a₂, α₂ a₂ = (1 : ℕ) • b₂ := fun b₂ ↦ by
          have h := hc₂ b₂
          have hltm : m < m + 1 := Nat.lt_succ_self m
          simp only [hltm, ↓reduceIte] at h
          exact h
        have hIso4 := isIso_preimagePairMap_diag (C := C) hp hconn (m + 1)
        let iso₄ := @asIso _ _ _ _ (TopPair.singularHomologyMap fPair
          (ModuleCat.of ℤ ℤ) (m + 1)) hIso4
        have hc₄ : ∀ b₄, ∃ a₄, α₄ a₄ = (1 : ℕ) • b₄ := fun b₄ ↦ by
          rw [one_smul]
          exact ⟨iso₄.inv.hom b₄, modCat_comp_apply iso₄.inv_hom_id b₄⟩
        let f₄ := (P.singularHomologyδ (ModuleCat.of ℤ ℤ) (m + 1) m rfl).hom.toAddMonoidHom
        let g₄ := (P'.singularHomologyδ (ModuleCat.of ℤ ℤ) (m + 1) m rfl).hom.toAddMonoidHom
        let α₅ := (SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.snd fPair))
          (ModuleCat.of ℤ ℤ) m).hom.toAddMonoidHom
        have hk₅ : ∀ a₅, α₅ a₅ = 0 → (∏ q ∈ Finset.Icc 1 m, e q) • a₅ = 0 := fun a₅ ha₅ ↦ by
          dsimp only [α₅] at ha₅
          rw [hsnd] at ha₅
          have h := (ih m (by omega)).1 a₅ ha₅
          rwa [Nat.sub_self, prod_Icc_zero_if_one_le] at h
        have hfive := nsmul_coker_eq_zero_of_five_lemma f₂ f₃ f₄ g₂ g₃ g₄ α₂ α₃ α₄ α₅
          (topPair_π_comp_δ_zero P' m) (fun _ h ↦ topPair_exact_relative P m h)
          (fun _ h ↦ topPair_exact_space P' (m + 1) h) (topPair_homologyMap_comm₂ fPair (m + 1))
          (topPair_π_comm fPair (m + 1)) (topPair_δ_comm fPair m) hc₂'' hc₄ hk₅ y
        have hnl : ¬ (m + 1 < m + 1) := lt_irrefl (m + 1)
        simp only [hnl, ↓reduceIte, Nat.add_sub_cancel]
        rw [one_mul, mul_one] at hfive
        exact hfive
      · have hsub₄ :=
          subsingleton_of_isZero_modCat (isZero_preimageSkeletonPair_id_of_ne (B := B) (C := C) hrm)
        have hfive := @nsmul_coker_eq_zero_of_subsingleton_target _ _ _ _ _ _ _ _ _ _ hsub₄
          f₂ g₂ g₃ α₂ α₃ (fun _ h ↦ topPair_exact_space P' r h)
          (topPair_homologyMap_comm₂ fPair r) _ hc₂ y
        rwa [ite_lt_succ_eq_of_ne _ hrm]

private theorem serreFibration_cw_ker_and_coker_nsmul
    {E B : TopCat.{0}} {p : E ⟶ B} [T2Space B] [CWComplex (univ : Set B)]
    (hp : TauCeti.TopCat.serreFibrations p)
    (hconn : ∀ b : B, PathConnectedSpace (p.fiber b))
    (e : ℕ → ℕ) (r : ℕ)
    (hfib : ∀ (b : B) (q : ℕ), 1 ≤ q → q ≤ r →
      ∀ x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).obj
        (p.fiber b), e q • x = 0) :
    (∀ x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) r).obj (ModuleCat.of ℤ ℤ)).obj E,
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) r).obj (ModuleCat.of ℤ ℤ)).map p).hom x = 0 →
      (∏ q ∈ Finset.Icc 1 r, e q) • x = 0) ∧
    (∀ y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) r).obj (ModuleCat.of ℤ ℤ)).obj B,
      ∃ x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) r).obj (ModuleCat.of ℤ ℤ)).obj E,
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) r).obj (ModuleCat.of ℤ ℤ)).map p).hom x =
        (∏ q ∈ Finset.Icc 1 (r - 1), e q) • y) := by
  obtain ⟨eE, eB, hsq⟩ := exists_cw_skeleton_homology_square hp r
  obtain ⟨hskel1, hskel2⟩ :=
    preimageMap_skeletonLT_ker_and_coker_nsmul (C := (univ : Set B)) hp hconn e r hfib
      (r + 1) r le_rfl
  rw [show r - (r + 1) = 0 by omega, prod_Icc_zero_if_one_le] at hskel1
  have hnotlt : ¬ (r + 1 < r) := by omega
  simp only [hnotlt, ↓reduceIte] at hskel2
  constructor
  · intro x hx
    let z := eE.symm x
    have hxz : eE z = x := eE.apply_symm_apply x
    have hz0 : (SSet.homologyMap (TopCat.toSSet.map
        (p.preimageMap (Category.comp_id p)
          (skeletonLT (univ : Set B) ((r + 1 + 1 : ℕ) : ℕ∞) : Set B)))
        (ModuleCat.of ℤ ℤ) r).hom z = 0 := by
      apply eB.injective
      rw [← hsq z, hxz, hx, map_zero]
    rw [← hxz, ← map_nsmul, hskel1 z hz0, map_zero]
  · intro y
    obtain ⟨z, hz⟩ := hskel2 (eB.symm y)
    refine ⟨eE z, ?_⟩
    rw [hsq z, hz, map_nsmul, eB.apply_symm_apply]

/-- **Quantitative Serre Fibration Comparison Theorem**: for any Serre fibration `p : E ⟶ B` in
`TopCat.{0}` with path-connected fibres whose integral homology `H_q(p⁻¹(b); ℤ)` (`1 ≤ q ≤ r`) is
annihilated by `e q`, the induced map `p_* : H_r(E; ℤ) → H_r(B; ℤ)` satisfies:
1. `(∏ q ∈ Finset.Icc 1 r, e q)` annihilates `ker(p_*)`;
2. `(∏ q ∈ Finset.Icc 1 (r - 1), e q)` annihilates `coker(p_*)`
   (`\label{thm:ph-sfb-serre-comp}`). -/
theorem serreFibration_ker_and_coker_nsmul_eq_zero
    {E B : TopCat.{0}} {p : E ⟶ B}
    (hp : TauCeti.TopCat.serreFibrations p)
    (hconn : ∀ b : B, PathConnectedSpace (p.fiber b))
    (e : ℕ → ℕ) (r : ℕ)
    (hfib : ∀ (b : B) (q : ℕ), 1 ≤ q → q ≤ r →
      ∀ x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).obj
        (p.fiber b), e q • x = 0) :
    (∀ x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) r).obj (ModuleCat.of ℤ ℤ)).obj E,
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) r).obj (ModuleCat.of ℤ ℤ)).map p).hom x = 0 →
      (∏ q ∈ Finset.Icc 1 r, e q) • x = 0) ∧
    (∀ y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) r).obj (ModuleCat.of ℤ ℤ)).obj B,
      ∃ x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) r).obj (ModuleCat.of ℤ ℤ)).obj E,
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) r).obj (ModuleCat.of ℤ ℤ)).map p).hom x =
        (∏ q ∈ Finset.Icc 1 (r - 1), e q) • y) := by
  let g := TauCeti.sigmaCWApproximationMap B
  have hg : g.hom.IsWeakHomotopyEquivalence :=
    TauCeti.isWeakHomotopyEquivalence_sigmaCWApproximationMap B
  let p' := TopCat.pullbackFst g p
  have hp' : TauCeti.TopCat.serreFibrations p' :=
    TauCeti.TopCat.mem_serreFibrations_pullbackFst hp g
  have hconn' : ∀ b, PathConnectedSpace (p'.fiber b) := fun b ↦ by
    have _ : PathConnectedSpace (p.fiber (g b)) := hconn (g b)
    let fIso := p.fiberPullbackFstIso g b
    have hsurj : Function.Surjective fIso.inv := (TopCat.homeoOfIso fIso).symm.surjective
    exact hsurj.pathConnectedSpace fIso.inv.hom.continuous
  have hfib' : ∀ (b : TauCeti.sigmaCWApproximation B) (q : ℕ), 1 ≤ q → q ≤ r →
      ∀ x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).obj
        (p'.fiber b), e q • x = 0 := by
    intro b q hq1 hqr x
    let Hq := (singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)
    let iso := Hq.mapIso (p.fiberPullbackFstIso g b)
    apply iso.toLinearEquiv.injective
    rw [map_nsmul, map_zero]
    exact hfib (g b) q hq1 hqr (iso.toLinearEquiv x)
  have hcw := serreFibration_cw_ker_and_coker_nsmul hp' hconn' e r hfib'
  let H := (singularHomologyFunctor (ModuleCat.{0} ℤ) r).obj (ModuleCat.of ℤ ℤ)
  have _ : IsIso (H.map (TopCat.pullbackSnd g p)) :=
    (TauCeti.TopCat.isWeakHomotopyEquivalence_pullbackSnd hp hg).isIso_singularHomologyMap
      (ModuleCat.of ℤ ℤ) r
  have _ : IsIso (H.map g) := hg.isIso_singularHomologyMap (ModuleCat.of ℤ ℤ) r
  let eE := (asIso (H.map (TopCat.pullbackSnd g p))).toLinearEquiv
  let eB := (asIso (H.map g)).toLinearEquiv
  have hsq : ∀ z, (H.map p).hom (eE z) = eB ((H.map p').hom z) := by
    intro z
    have hw : TopCat.pullbackSnd g p ≫ p = p' ≫ g := by
      ext x
      exact x.2.symm
    have hm : H.map (TopCat.pullbackSnd g p) ≫ H.map p = H.map p' ≫ H.map g := by
      rw [← H.map_comp, ← H.map_comp, hw]
    exact modCat_square_apply hm z
  constructor
  · intro x hx
    let z := eE.symm x
    have hxz : eE z = x := eE.apply_symm_apply x
    have hz0 : (H.map p').hom z = 0 := by
      apply eB.injective
      rw [← hsq z, hxz, hx, map_zero]
    rw [← hxz, ← map_nsmul, hcw.1 z hz0, map_zero]
  · intro y
    obtain ⟨z, hz⟩ := hcw.2 (eB.symm y)
    refine ⟨eE z, ?_⟩
    rw [hsq z, hz, map_nsmul, eB.apply_symm_apply]

/-- **Contractible Total Space Exponent Theorem** (Path-Loop Fibration Specialization):
if `p : E ⟶ B` is a Serre fibration with contractible total space and path-connected fibres whose
integral homology `H_q(p⁻¹(b); ℤ)` (`1 ≤ q ≤ r - 1`) is annihilated by `e q`, then for `1 ≤ r`,
`∏ q ∈ Finset.Icc 1 (r - 1), e q` annihilates `H_r(B; ℤ)` (`\label{thm:ph-sfb-contractible}`). -/
theorem nsmul_singularHomology_base_eq_zero_of_contractibleSpace
    {E B : TopCat.{0}} {p : E ⟶ B} [ContractibleSpace E]
    (hp : TauCeti.TopCat.serreFibrations p)
    (hconn : ∀ b : B, PathConnectedSpace (p.fiber b))
    (e : ℕ → ℕ) {r : ℕ} (hr : 1 ≤ r)
    (hfib : ∀ (b : B) (q : ℕ), 1 ≤ q → q ≤ r - 1 →
      ∀ x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).obj
        (p.fiber b), e q • x = 0)
    (y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) r).obj (ModuleCat.of ℤ ℤ)).obj B) :
    (∏ q ∈ Finset.Icc 1 (r - 1), e q) • y = 0 := by
  let e' : ℕ → ℕ := fun q ↦ if q ≤ r - 1 then e q else 0
  have hfib' : ∀ (b : B) (q : ℕ), 1 ≤ q → q ≤ r →
      ∀ x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).obj
        (p.fiber b), e' q • x = 0 := by
    intro b q hq1 _ x
    by_cases hq : q ≤ r - 1
    · simp only [e', hq, ↓reduceIte]
      exact hfib b q hq1 hq x
    · simp [e', hq]
  obtain ⟨x, hx⟩ := (serreFibration_ker_and_coker_nsmul_eq_zero hp hconn e' r hfib').2 y
  have hr0 : r ≠ 0 := by omega
  have hE0 := subsingleton_of_isZero_modCat
    (TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace (ModuleCat.of ℤ ℤ) E hr0)
  rw [@Subsingleton.elim _ hE0 x 0, map_zero] at hx
  have hprod : (∏ q ∈ Finset.Icc 1 (r - 1), e' q) = ∏ q ∈ Finset.Icc 1 (r - 1), e q :=
    Finset.prod_congr rfl fun q hq ↦ by
      have hqle : q ≤ r - 1 := (Finset.mem_Icc.mp hq).2
      simp only [e', hqle, ↓reduceIte]
  rw [hprod] at hx
  exact hx.symm

/-! ### 3. Finite-Type CW Base Quantitative Cardinality Comparison -/

private theorem preimageMap_skeletonLT_cw_finite_card
    {E B : TopCat.{0}} {p : E ⟶ B} [T2Space B] {C : Set B} [CWComplex C]
    (hp : TauCeti.TopCat.serreFibrations p)
    (hconn : ∀ b : B, PathConnectedSpace (p.fiber b))
    (k : ℕ) (hcellFin : ∀ m ≤ k, Finite (cell C m))
    (T : ℕ → ℕ)
    (hfibFin : ∀ (b : B) (q : ℕ), 1 ≤ q → q ≤ k →
      Finite (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj
        (ModuleCat.of ℤ ℤ)).obj (p.fiber b)) ∧
      Nat.card (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj
        (ModuleCat.of ℤ ℤ)).obj (p.fiber b)) ≤ T q) :
    ∀ (m r : ℕ), r ≤ k →
      (Finite (SSet.homologyMap (TopCat.toSSet.map
          (p.preimageMap (Category.comp_id p)
            (skeletonLT C ((m + 1 : ℕ) : ℕ∞) : Set B)))
          (ModuleCat.of ℤ ℤ) r).hom.toAddMonoidHom.ker ∧
        Nat.card (SSet.homologyMap (TopCat.toSSet.map
          (p.preimageMap (Category.comp_id p)
            (skeletonLT C ((m + 1 : ℕ) : ℕ∞) : Set B)))
          (ModuleCat.of ℤ ℤ) r).hom.toAddMonoidHom.ker ≤
          ∏ q ∈ Finset.Icc (r - m) r,
            if 1 ≤ q then (T q) ^ Nat.card (cell C (r - q)) else 1) ∧
      (Finite ((↥((TopCat.toSSet.obj
          (TopCat.of ((𝟙 B) ⁻¹' (skeletonLT C ((m + 1 : ℕ) : ℕ∞) : Set B)))).homology
            (ModuleCat.of ℤ ℤ) r)) ⧸
          (SSet.homologyMap (TopCat.toSSet.map
            (p.preimageMap (Category.comp_id p)
              (skeletonLT C ((m + 1 : ℕ) : ℕ∞) : Set B)))
            (ModuleCat.of ℤ ℤ) r).hom.toAddMonoidHom.range) ∧
        Nat.card ((↥((TopCat.toSSet.obj
          (TopCat.of ((𝟙 B) ⁻¹' (skeletonLT C ((m + 1 : ℕ) : ℕ∞) : Set B)))).homology
            (ModuleCat.of ℤ ℤ) r)) ⧸
          (SSet.homologyMap (TopCat.toSSet.map
            (p.preimageMap (Category.comp_id p)
              (skeletonLT C ((m + 1 : ℕ) : ℕ∞) : Set B)))
            (ModuleCat.of ℤ ℤ) r).hom.toAddMonoidHom.range) ≤
          if m < r then 1
          else ∏ q ∈ Finset.Icc 1 (r - 1), (T q) ^ Nat.card (cell C (r - 1 - q))) := by
  intro m
  induction m with
  | zero =>
    intro r hr
    let P := TopPair.ofInclusion (X := E)
      (preimage_mono (f := p) (TauCeti.skeletonLT_subset_skeletonLT_succ C 0))
    let P' := TopPair.ofInclusion (X := B)
      (preimage_mono (f := 𝟙 B) (TauCeti.skeletonLT_subset_skeletonLT_succ C 0))
    let fPair : P ⟶ P' := TopCat.Hom.preimagePairMap p (Category.comp_id p)
      (TauCeti.skeletonLT_subset_skeletonLT_succ C 0)
    have hfst := TopCat.Hom.preimagePairMap_fst p (Category.comp_id p)
      (TauCeti.skeletonLT_subset_skeletonLT_succ C 0)
    rw [← hfst]
    rcases eq_or_ne r 0 with rfl | hr0
    · let e0 := (@asIso _ _ _ _ (SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.fst fPair))
        (ModuleCat.of ℤ ℤ) 0) (isIso_preimagePair_fst_zero (C := C) hp hconn)).toLinearEquiv
      let φ0 := (SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.fst fPair))
        (ModuleCat.of ℤ ℤ) 0).hom.toAddMonoidHom
      have hsubK : Subsingleton φ0.ker :=
        ⟨fun a b ↦ Subtype.ext (e0.injective ((a.2 : e0 a.1 = 0).trans (b.2 : e0 b.1 = 0).symm))⟩
      have hsubQ : Subsingleton ((↥((TopCat.toSSet.obj P'.fst).homology
            (ModuleCat.of ℤ ℤ) 0 : ModuleCat.{0} ℤ)) ⧸ φ0.range) :=
        ⟨fun a b ↦ by
          obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective φ0.range a
          obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective φ0.range b
          have hx : x ∈ φ0.range := ⟨e0.symm x, e0.apply_symm_apply x⟩
          have hy : y ∈ φ0.range := ⟨e0.symm y, e0.apply_symm_apply y⟩
          exact ((QuotientAddGroup.eq_zero_iff x).mpr hx).trans
            ((QuotientAddGroup.eq_zero_iff y).mpr hy).symm⟩
      exact ⟨⟨@Finite.of_subsingleton _ hsubK, by
          change Nat.card φ0.ker ≤ _
          rw [Nat.card_eq_one_iff_unique.mpr ⟨hsubK, ⟨0⟩⟩]
          simp⟩,
        ⟨@Finite.of_subsingleton _ hsubQ, by
          change Nat.card ((↥((TopCat.toSSet.obj P'.fst).homology
            (ModuleCat.of ℤ ℤ) 0 : ModuleCat.{0} ℤ)) ⧸ φ0.range) ≤ _
          rw [Nat.card_eq_one_iff_unique.mpr ⟨hsubQ, ⟨0⟩⟩]
          simp⟩⟩
    · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
      have hIsoπP : IsIso (P.singularHomologyπ (ModuleCat.of ℤ ℤ) r) :=
        @isIso_singularHomologyπ_of_isEmpty_local P (isEmpty_preimage_skeletonLT_zero_local C p) r
      have _ : Finite (cell C 0) := hcellFin 0 (Nat.zero_le k)
      have hB0 := subsingleton_of_isZero_modCat (isZero_id_preimage_skeletonLT_of_lt (C := C) hr1)
      let isoRel := TauCeti.TopCat.preimageSkeletonPairSingularHomologyIsoSigma C hp ℤ 0 r
      obtain ⟨hFinSig, hCardSig⟩ := finite_and_card_sigma_le _
        (fun j : cell C 0 ↦ (hfibFin (map (C := C) 0 j 0) r hr1 hr).1)
        (fun j : cell C 0 ↦ (hfibFin (map (C := C) 0 j 0) r hr1 hr).2)
      let eAll : ((TopCat.toSSet.obj P.fst).homology (ModuleCat.of ℤ ℤ) r : ModuleCat.{0} ℤ) ≃ₗ[ℤ]
          (∐ fun j : cell C 0 ↦ ((singularHomologyFunctor (ModuleCat.{0} ℤ) r).obj
            (ModuleCat.of ℤ ℤ)).obj (p.fiber (map (C := C) 0 j 0)) : ModuleCat.{0} ℤ) :=
        ((@asIso _ _ _ _ (P.singularHomologyπ (ModuleCat.of ℤ ℤ) r) hIsoπP) ≪≫ isoRel).toLinearEquiv
      have hFinE : Finite ((TopCat.toSSet.obj P.fst).homology
          (ModuleCat.of ℤ ℤ) r : ModuleCat.{0} ℤ) :=
        @Finite.of_equiv _ _ hFinSig eAll.toEquiv.symm
      have hCardE : Nat.card ((TopCat.toSSet.obj P.fst).homology
          (ModuleCat.of ℤ ℤ) r : ModuleCat.{0} ℤ) ≤ (T r) ^ Nat.card (cell C 0) := by
        rw [Nat.card_congr eAll.toEquiv]
        exact hCardSig
      let φr := (SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.fst fPair))
        (ModuleCat.of ℤ ℤ) r).hom.toAddMonoidHom
      have hsubQ : Subsingleton ((↥((TopCat.toSSet.obj P'.fst).homology
            (ModuleCat.of ℤ ℤ) r : ModuleCat.{0} ℤ)) ⧸ φr.range) :=
        ⟨fun a b ↦ by
          obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective φr.range a
          obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective φr.range b
          exact congrArg _ (@Subsingleton.elim _ hB0 x y)⟩
      have hcardQ1 : Nat.card ((↥((TopCat.toSSet.obj P'.fst).homology
            (ModuleCat.of ℤ ℤ) r : ModuleCat.{0} ℤ)) ⧸ φr.range) = 1 :=
        Nat.card_eq_one_iff_unique.mpr ⟨hsubQ, ⟨0⟩⟩
      have hprod : (∏ q ∈ Finset.Icc (r - 0) r,
          if 1 ≤ q then (T q) ^ Nat.card (cell C (r - q)) else 1) =
          (T r) ^ Nat.card (cell C 0) := by simp [hr1]
      have hCardK : Nat.card φr.ker ≤ (T r) ^ Nat.card (cell C 0) :=
        (@Nat.card_le_card_of_injective _ _ hFinE _ φr.ker.subtype_injective).trans hCardE
      exact ⟨⟨@Subtype.finite _ hFinE _, hprod.symm ▸ hCardK⟩,
        ⟨@Finite.of_subsingleton _ hsubQ, by
          change Nat.card ((↥((TopCat.toSSet.obj P'.fst).homology
            (ModuleCat.of ℤ ℤ) r : ModuleCat.{0} ℤ)) ⧸ φr.range) ≤ _
          rw [hcardQ1]
          have h0r : 0 < r := hr1
          simp only [h0r, ↓reduceIte]
          exact le_rfl⟩⟩
  | succ m ih =>
    intro r hr
    let P := TopPair.ofInclusion (X := E)
      (preimage_mono (f := p) (TauCeti.skeletonLT_subset_skeletonLT_succ C (m + 1)))
    let P' := TopPair.ofInclusion (X := B)
      (preimage_mono (f := 𝟙 B) (TauCeti.skeletonLT_subset_skeletonLT_succ C (m + 1)))
    let fPair : P ⟶ P' := TopCat.Hom.preimagePairMap p (Category.comp_id p)
      (TauCeti.skeletonLT_subset_skeletonLT_succ C (m + 1))
    let f₁ := (P.singularHomologyδ (ModuleCat.of ℤ ℤ) (r + 1) r rfl).hom.toAddMonoidHom
    let f₂ := (SSet.homologyMap (TopCat.toSSet.map P.map) (ModuleCat.of ℤ ℤ) r).hom.toAddMonoidHom
    let f₃ := (P.singularHomologyπ (ModuleCat.of ℤ ℤ) r).hom.toAddMonoidHom
    let g₁ := (P'.singularHomologyδ (ModuleCat.of ℤ ℤ) (r + 1) r rfl).hom.toAddMonoidHom
    let g₂ := (SSet.homologyMap (TopCat.toSSet.map P'.map) (ModuleCat.of ℤ ℤ) r).hom.toAddMonoidHom
    let g₃ := (P'.singularHomologyπ (ModuleCat.of ℤ ℤ) r).hom.toAddMonoidHom
    let α₁ := (TopPair.singularHomologyMap fPair (ModuleCat.of ℤ ℤ) (r + 1)).hom.toAddMonoidHom
    let α₂ := (SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.snd fPair))
      (ModuleCat.of ℤ ℤ) r).hom.toAddMonoidHom
    let α₃ := (SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.fst fPair))
      (ModuleCat.of ℤ ℤ) r).hom.toAddMonoidHom
    let α₄ := (TopPair.singularHomologyMap fPair (ModuleCat.of ℤ ℤ) r).hom.toAddMonoidHom
    have h23 : ∀ a₂, f₃ (f₂ a₂) = 0 := fun a₂ ↦
      modCat_comp_zero_apply (P.homologyMap_comp_singularHomologyπ (ModuleCat.of ℤ ℤ) r) a₂
    have hsurj₁ : Function.Surjective α₁ := preimageMap_skeletonLT_pair_surj_top hp hconn m r
    have hfst := TopCat.Hom.preimagePairMap_fst p (Category.comp_id p)
      (TauCeti.skeletonLT_subset_skeletonLT_succ C (m + 1))
    have hsnd := TopCat.Hom.preimagePairMap_snd p (Category.comp_id p)
      (TauCeti.skeletonLT_subset_skeletonLT_succ C (m + 1))
    obtain ⟨⟨hFin₂', hCard₂'⟩, ⟨hFinCok₂', hCardCok₂'⟩⟩ := ih r hr
    have hFin₂ : Finite α₂.ker := by
      dsimp only [α₂]
      rw [hsnd]
      exact hFin₂'
    have hCard₂ : Nat.card α₂.ker ≤
        ∏ q ∈ Finset.Icc (r - m) r, if 1 ≤ q then (T q) ^ Nat.card (cell C (r - q)) else 1 := by
      dsimp only [α₂]
      rw [hsnd]
      exact hCard₂'
    have hFinCok₂ : Finite ((↥((TopCat.toSSet.obj P'.snd).homology
        (ModuleCat.of ℤ ℤ) r : ModuleCat.{0} ℤ)) ⧸ α₂.range) := by
      dsimp only [α₂]
      rw [hsnd]
      exact hFinCok₂'
    have hCardCok₂ : Nat.card ((↥((TopCat.toSSet.obj P'.snd).homology
        (ModuleCat.of ℤ ℤ) r : ModuleCat.{0} ℤ)) ⧸ α₂.range) ≤ if m < r then 1
        else ∏ q ∈ Finset.Icc 1 (r - 1), (T q) ^ Nat.card (cell C (r - 1 - q)) := by
      dsimp only [α₂]
      rw [hsnd]
      exact hCardCok₂'
    rw [← hfst]
    constructor
    · rcases lt_or_ge (m + 1) r with hlt | hge
      · have hq1 : 1 ≤ r - (m + 1) := by omega
        have hq_eq : (r - (m + 1)) + (m + 1) = r := Nat.sub_add_cancel hlt.le
        have _ : Finite (cell C (m + 1)) := hcellFin (m + 1) (by omega)
        obtain ⟨hFinSig, hCardSig⟩ := finite_and_card_sigma_le _
          (fun j : cell C (m + 1) ↦ (hfibFin (map (m + 1) j 0) (r - (m + 1)) hq1 (by omega)).1)
          (fun j : cell C (m + 1) ↦ (hfibFin (map (m + 1) j 0) (r - (m + 1)) hq1 (by omega)).2)
        let isoRel := TauCeti.TopCat.preimageSkeletonPairSingularHomologyIsoSigma C hp ℤ
          (m + 1) (r - (m + 1))
        have hFinRel : Finite (P.singularHomology (ModuleCat.of ℤ ℤ) r : ModuleCat.{0} ℤ) := by
          have _ := hFinSig
          rw [← hq_eq]
          exact Finite.of_equiv _ isoRel.toLinearEquiv.toEquiv.symm
        have hCardRel' : Nat.card (P.singularHomology (ModuleCat.of ℤ ℤ)
            ((r - (m + 1)) + (m + 1)) : ModuleCat.{0} ℤ) ≤
            (T (r - (m + 1))) ^ Nat.card (cell C (m + 1)) := by
          rw [Nat.card_congr isoRel.toLinearEquiv.toEquiv]
          exact hCardSig
        have hCardRel : Nat.card (P.singularHomology (ModuleCat.of ℤ ℤ) r : ModuleCat.{0} ℤ) ≤
            (T (r - (m + 1))) ^ Nat.card (cell C (m + 1)) := by
          rwa [hq_eq] at hCardRel'
        have hFinKer4 : Finite α₄.ker := @Subtype.finite _ hFinRel _
        obtain ⟨hFin₃, hCard₃⟩ := finite_and_card_ker_le_of_exact_five f₁ f₂ f₃ g₁ g₂ g₃
          α₁ α₂ α₃ α₄ (topPair_δ_comp_zero P r) h23 (fun _ h ↦ topPair_exact_space P r h)
          (fun _ h ↦ topPair_exact_subspace P' r h) (topPair_δ_comm fPair r)
          (topPair_homologyMap_comm₂ fPair r) (topPair_π_comm fPair r) hsurj₁ hFin₂ hFinKer4
        refine ⟨hFin₃, hCard₃.trans ?_⟩
        obtain ⟨hIcc, hnotmem⟩ := finset_Icc_sub_succ hlt
        rw [hIcc, Finset.prod_insert hnotmem]
        simp only [hq1, ↓reduceIte]
        rw [show r - (r - (m + 1)) = m + 1 by omega]
        have hCardKer4 : Nat.card α₄.ker ≤ (T (r - (m + 1))) ^ Nat.card (cell C (m + 1)) :=
          (@Nat.card_le_card_of_injective _ _ hFinRel _ α₄.ker.subtype_injective).trans hCardRel
        exact (Nat.mul_comm _ _).le.trans (Nat.mul_le_mul hCardKer4 hCard₂)
      · have hsub₄ : Subsingleton α₄.ker := ⟨fun a b ↦ Subtype.ext (by
          rcases eq_or_lt_of_le hge with heq | hgt
          · have hIso : IsIso (TopPair.singularHomologyMap fPair (ModuleCat.of ℤ ℤ) r) := by
              subst heq
              exact isIso_preimagePairMap_diag hp hconn (m + 1)
            have _ := hIso
            let e4 := (asIso (TopPair.singularHomologyMap fPair
              (ModuleCat.of ℤ ℤ) r)).toLinearEquiv
            exact e4.injective ((a.2 : e4 a.1 = 0).trans (b.2 : e4 b.1 = 0).symm)
          · have hsub :=
              subsingleton_of_isZero_modCat (isZero_preimageSkeletonPair_of_lt (C := C) hp hgt)
            exact @Subsingleton.elim _ hsub a.1 b.1)⟩
        obtain ⟨hFin₃, hCard₃⟩ := finite_and_card_ker_le_of_exact_five f₁ f₂ f₃ g₁ g₂ g₃
          α₁ α₂ α₃ α₄ (topPair_δ_comp_zero P r) h23 (fun _ h ↦ topPair_exact_space P r h)
          (fun _ h ↦ topPair_exact_subspace P' r h) (topPair_δ_comm fPair r)
          (topPair_homologyMap_comm₂ fPair r) (topPair_π_comm fPair r) hsurj₁ hFin₂
          Finite.of_subsingleton
        refine ⟨hFin₃, hCard₃.trans ?_⟩
        rw [Nat.card_eq_one_iff_unique.mpr ⟨hsub₄, ⟨0⟩⟩, mul_one,
          prod_Icc_sub_succ_eq_of_ge (fun q ↦ (T q) ^ Nat.card (cell C (r - q))) hge]
        exact hCard₂
    · by_cases hrm : r = m + 1
      · subst hrm
        have hsubB₂ := subsingleton_of_isZero_modCat
          (isZero_id_preimage_skeletonLT_of_lt (C := C) (m := m) (r := m + 1) (by omega))
        have hIso4 := isIso_preimagePairMap_diag (C := C) hp hconn (m + 1)
        have hbij₄ : Function.Bijective α₄ :=
          (@asIso _ _ _ _ (TopPair.singularHomologyMap fPair
            (ModuleCat.of ℤ ℤ) (m + 1)) hIso4).toLinearEquiv.bijective
        let f₄ := (P.singularHomologyδ (ModuleCat.of ℤ ℤ) (m + 1) m rfl).hom.toAddMonoidHom
        let g₄ := (P'.singularHomologyδ (ModuleCat.of ℤ ℤ) (m + 1) m rfl).hom.toAddMonoidHom
        let α₅ := (SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.snd fPair))
          (ModuleCat.of ℤ ℤ) m).hom.toAddMonoidHom
        obtain ⟨⟨hFin₅', hCard₅'⟩, _⟩ := ih m (by omega)
        have hFin₅ : Finite α₅.ker := by
          dsimp only [α₅]
          rw [hsnd]
          exact hFin₅'
        have hCard₅ : Nat.card α₅.ker ≤
            ∏ q ∈ Finset.Icc (m - m) m,
              if 1 ≤ q then (T q) ^ Nat.card (cell C (m - q)) else 1 := by
          dsimp only [α₅]
          rw [hsnd]
          exact hCard₅'
        obtain ⟨hFinCok, hCardCok⟩ :=
          @finite_and_card_coker_le_of_bijective_and_subsingleton _ _ _ _ _ _ _ _ _ _ _ _ _ _
            hsubB₂ f₃ f₄ g₂ g₃ g₄ α₃ α₄ α₅ (topPair_π_comp_δ_zero P m)
            (topPair_π_comp_δ_zero P' m) (fun _ h ↦ topPair_exact_relative P m h)
            (fun _ h ↦ topPair_exact_space P' (m + 1) h) (topPair_π_comm fPair (m + 1))
            (topPair_δ_comm fPair m) hbij₄ hFin₅
        refine ⟨hFinCok, hCardCok.trans ?_⟩
        rw [Nat.sub_self, prod_Icc_zero_if_one_le] at hCard₅
        have hnl : ¬ (m + 1 < m + 1) := lt_irrefl (m + 1)
        simp only [hnl, ↓reduceIte, Nat.add_sub_cancel]
        exact hCard₅
      · have hsub₄ :=
          subsingleton_of_isZero_modCat (isZero_preimageSkeletonPair_id_of_ne (B := B) (C := C) hrm)
        obtain ⟨hFinCok, hCardCok⟩ :=
          @finite_and_card_coker_le_of_subsingleton_target _ _ _ _ _ _ _ _ _ _ hsub₄
            f₂ g₂ g₃ α₂ α₃ (fun _ h ↦ topPair_exact_space P' r h)
            (topPair_homologyMap_comm₂ fPair r) hFinCok₂
        exact ⟨hFinCok, hCardCok.trans ((ite_lt_succ_eq_of_ne _ hrm) ▸ hCardCok₂)⟩

/-- **Finite-Type CW Base Quantitative Cardinality Comparison Theorem**: for a Serre fibration
`p : E ⟶ B` over a CW complex `B` with finitely many `m`-cells (`m ≤ r`), if every fibre is
path-connected with finite `H_q(p⁻¹(b); ℤ)` of cardinality `≤ T q` for `1 ≤ q ≤ r`, then both
`ker(p_*)` and `coker(p_*)` on `H_r(-; ℤ)` are finite with explicit cardinality bounds in terms of
the cell counts `Nat.card (cell univ m)` and `T q` (`\label{thm:ph-sfb-cw-card}`). -/
theorem serreFibration_cw_ker_and_coker_finite_card_le
    {E B : TopCat.{0}} {p : E ⟶ B} [T2Space B] [CWComplex (univ : Set B)]
    (hp : TauCeti.TopCat.serreFibrations p)
    (hconn : ∀ b : B, PathConnectedSpace (p.fiber b))
    (r : ℕ) (hcellFin : ∀ m ≤ r, Finite (cell (univ : Set B) m))
    (T : ℕ → ℕ)
    (hfibFin : ∀ (b : B) (q : ℕ), 1 ≤ q → q ≤ r →
      Finite (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj
        (ModuleCat.of ℤ ℤ)).obj (p.fiber b)) ∧
      Nat.card (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj
        (ModuleCat.of ℤ ℤ)).obj (p.fiber b)) ≤ T q) :
    (Finite (((singularHomologyFunctor (ModuleCat.{0} ℤ) r).obj (ModuleCat.of ℤ ℤ)).map
        p).hom.toAddMonoidHom.ker ∧
      Nat.card (((singularHomologyFunctor (ModuleCat.{0} ℤ) r).obj (ModuleCat.of ℤ ℤ)).map
        p).hom.toAddMonoidHom.ker ≤
        ∏ q ∈ Finset.Icc 1 r, (T q) ^ Nat.card (cell (univ : Set B) (r - q))) ∧
    (Finite ((↥(((singularHomologyFunctor (ModuleCat.{0} ℤ) r).obj (ModuleCat.of ℤ ℤ)).obj B)) ⧸
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) r).obj (ModuleCat.of ℤ ℤ)).map
          p).hom.toAddMonoidHom.range) ∧
      Nat.card ((↥(((singularHomologyFunctor (ModuleCat.{0} ℤ) r).obj
          (ModuleCat.of ℤ ℤ)).obj B)) ⧸
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) r).obj (ModuleCat.of ℤ ℤ)).map
          p).hom.toAddMonoidHom.range) ≤
        ∏ q ∈ Finset.Icc 1 (r - 1), (T q) ^ Nat.card (cell (univ : Set B) (r - 1 - q))) := by
  let H := (singularHomologyFunctor (ModuleCat.{0} ℤ) r).obj (ModuleCat.of ℤ ℤ)
  obtain ⟨eE, eB, hsq⟩ := exists_cw_skeleton_homology_square hp r
  obtain ⟨⟨hFinK, hCardK⟩, ⟨hFinC, hCardC⟩⟩ :=
    preimageMap_skeletonLT_cw_finite_card (C := (univ : Set B)) hp hconn r hcellFin T hfibFin
      (r + 1) r le_rfl
  rw [show r - (r + 1) = 0 by omega, prod_Icc_zero_if_one_le] at hCardK
  have hnotlt : ¬ (r + 1 < r) := by omega
  simp only [hnotlt, ↓reduceIte] at hCardC
  let pSkel := p.preimageMap (Category.comp_id p)
    (skeletonLT (univ : Set B) ((r + 1 + 1 : ℕ) : ℕ∞) : Set B)
  let g₁ := (SSet.homologyMap (TopCat.toSSet.map pSkel) (ModuleCat.of ℤ ℤ) r).hom.toAddMonoidHom
  let g₂ := (H.map p).hom.toAddMonoidHom
  let eKer : g₁.ker ≃ g₂.ker :=
    { toFun := fun z ↦ ⟨eE z.1, by
        change (H.map p).hom (eE z.1) = 0
        rw [hsq z.1]
        have hz : g₁ z.1 = 0 := z.2
        change eB (g₁ z.1) = 0
        rw [hz, map_zero]⟩
      invFun := fun x ↦ ⟨eE.symm x.1, by
        change g₁ (eE.symm x.1) = 0
        apply eB.injective
        change eB ((SSet.homologyMap (TopCat.toSSet.map pSkel)
          (ModuleCat.of ℤ ℤ) r).hom (eE.symm x.1)) = eB 0
        rw [← hsq, eE.apply_symm_apply, map_zero]
        exact x.2⟩
      left_inv := fun z ↦ Subtype.ext (eE.symm_apply_apply z.1)
      right_inv := fun x ↦ Subtype.ext (eE.apply_symm_apply x.1) }
  let toQ : ↥((TopCat.toSSet.obj
      (TopCat.of ((𝟙 B) ⁻¹' (skeletonLT (univ : Set B) ((r + 1 + 1 : ℕ) : ℕ∞) : Set B)))).homology
        (ModuleCat.of ℤ ℤ) r) →+ (↥(H.obj B) ⧸ g₂.range) :=
    (QuotientAddGroup.mk' g₂.range).comp eB.toAddEquiv.toAddMonoidHom
  have hkerToQ : g₁.range ≤ toQ.ker := by
    rintro _ ⟨z, rfl⟩
    rw [AddMonoidHom.mem_ker]
    change QuotientAddGroup.mk' g₂.range (eB ((SSet.homologyMap (TopCat.toSSet.map pSkel)
      (ModuleCat.of ℤ ℤ) r).hom z)) = 0
    rw [← hsq z, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
    exact ⟨eE z, rfl⟩
  let descQ := QuotientAddGroup.lift g₁.range toQ hkerToQ
  have hdescQ_surj : Function.Surjective descQ := fun q ↦ by
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective g₂.range q
    exact ⟨QuotientAddGroup.mk' g₁.range (eB.symm y), by
      change QuotientAddGroup.mk' g₂.range (eB (eB.symm y)) = _
      rw [eB.apply_symm_apply]⟩
  have _ : Finite g₁.ker := hFinK
  have _ : Finite (_ ⧸ g₁.range) := hFinC
  exact ⟨⟨Finite.of_equiv _ eKer, (Nat.card_congr eKer).symm ▸ hCardK⟩,
    ⟨Finite.of_surjective descQ hdescQ_surj,
      (Nat.card_le_card_of_surjective descQ hdescQ_surj).trans hCardC⟩⟩

end PaperLib.Algebra.KTheory.PostnikovHurewicz.SerreFibrationBounds
