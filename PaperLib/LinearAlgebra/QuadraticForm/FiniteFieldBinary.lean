module

public import PaperLib.LinearAlgebra.QuadraticForm.FiniteFieldRank
public import Mathlib.InformationTheory.Hamming

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Binary Quadratic Forms and Fiber Convolution over Finite Fields

Characteristic-free classification and exact counting of binary quadratic forms on `Fin 2 → F`
over any finite field `F`, together with the signed even-corank predicate `IsEvenSignedForm` and
its fiber-cardinality convolution identity under orthogonal direct sums.

## Main declarations

- `QuadraticForm.IsEvenSignedForm`, `QuadraticForm.isEvenSignedForm_def`,
  `QuadraticForm.isEvenSignedForm_iff`: signed even-corank predicate specifying radical corank
  `2 * j` (`1 ≤ j`) and uniform fiber cardinalities with sign `τ ∈ {1, -1}`.
- `QuadraticForm.hammingNorm_add_natCard_zero`: complement identity relating
  `hammingNorm (Q : (Fin m → F) → F)` and `Nat.card {x : Fin m → F // Q x = 0}`.
- `QuadraticForm.natCard_fiber_prod_even`: fiber-cardinality convolution formula for an
  orthogonal product `Q₁.prod P` when `Q₁` is a signed even-corank form.
- `QuadraticForm.binaryForm`, `QuadraticForm.binaryForm_def`, `QuadraticForm.binaryForm_apply`:
  the explicit binary quadratic form `a * x₀^2 + b * x₀ * x₁ + d * x₁^2` on `Fin 2 → F`.
- `QuadraticForm.quadRank_binaryForm_deg`, `QuadraticForm.natCard_zero_binaryForm_deg`,
  `QuadraticForm.isEvenSignedForm_hyperbolic`, `QuadraticForm.isEvenSignedForm_binaryForm_split`,
  `QuadraticForm.isEvenSignedForm_binaryForm_anisotropic`, `QuadraticForm.binaryForm_trichotomy`:
  classification of degenerate, hyperbolic split, and anisotropic binary quadratic forms over any
  finite field `F`.
- `QuadraticForm.card_binaryForm_classes`: exact counts (`q`, `q * (q - 1) / 2`,
  `q * (q - 1) / 2`) of degenerate, split, and anisotropic binary forms with fixed nonzero
  leading coefficient `a ≠ 0`.
-/

public section

open Finset

namespace QuadraticForm

/-! ### 1. Signed Even-Corank Forms and Fiber Convolution -/

section SignedFormsAndConvolution

/-- Signed even-corank quadratic form on `Fin m → F`: `1 ≤ j`, `τ ∈ {1, -1}`,
`quadRank Q = 2 * j`, zero-fiber count `q ^ (m - 1) + τ * (q - 1) * q ^ (m - j - 1)`, and
uniform nonzero-fiber count `q ^ (m - 1) - τ * q ^ (m - j - 1)` for every `a ≠ 0`. -/
def IsEvenSignedForm {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (τ : ℤ) (j : ℕ) (Q : QuadraticForm F (Fin m → F)) : Prop :=
  1 ≤ j ∧ (τ = 1 ∨ τ = -1) ∧ quadRank Q = 2 * j ∧
    (Nat.card {x : Fin m → F // Q x = 0} : ℤ) =
      (Fintype.card F : ℤ) ^ (m - 1) +
        τ * ((Fintype.card F : ℤ) - 1) * (Fintype.card F : ℤ) ^ (m - j - 1) ∧
    ∀ a : F, a ≠ 0 →
      (Nat.card {x : Fin m → F // Q x = a} : ℤ) =
        (Fintype.card F : ℤ) ^ (m - 1) - τ * (Fintype.card F : ℤ) ^ (m - j - 1)

/-- Definitional expansion of `QuadraticForm.IsEvenSignedForm`. -/
theorem isEvenSignedForm_def {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (τ : ℤ) (j : ℕ) (Q : QuadraticForm F (Fin m → F)) :
    IsEvenSignedForm τ j Q =
      (1 ≤ j ∧ (τ = 1 ∨ τ = -1) ∧ quadRank Q = 2 * j ∧
        (Nat.card {x : Fin m → F // Q x = 0} : ℤ) =
          (Fintype.card F : ℤ) ^ (m - 1) +
            τ * ((Fintype.card F : ℤ) - 1) * (Fintype.card F : ℤ) ^ (m - j - 1) ∧
        ∀ a : F, a ≠ 0 →
          (Nat.card {x : Fin m → F // Q x = a} : ℤ) =
            (Fintype.card F : ℤ) ^ (m - 1) - τ * (Fintype.card F : ℤ) ^ (m - j - 1)) := by
  rfl

/-- Unfolding equivalence for `QuadraticForm.IsEvenSignedForm`. -/
theorem isEvenSignedForm_iff {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (τ : ℤ) (j : ℕ) (Q : QuadraticForm F (Fin m → F)) :
    IsEvenSignedForm τ j Q ↔
      1 ≤ j ∧ (τ = 1 ∨ τ = -1) ∧ quadRank Q = 2 * j ∧
        (Nat.card {x : Fin m → F // Q x = 0} : ℤ) =
          (Fintype.card F : ℤ) ^ (m - 1) +
            τ * ((Fintype.card F : ℤ) - 1) * (Fintype.card F : ℤ) ^ (m - j - 1) ∧
        ∀ a : F, a ≠ 0 →
          (Nat.card {x : Fin m → F // Q x = a} : ℤ) =
            (Fintype.card F : ℤ) ^ (m - 1) - τ * (Fintype.card F : ℤ) ^ (m - j - 1) := by
  rfl

/-- The Hamming weight of `Q : QuadraticForm F (Fin m → F)` plus the cardinality of its zero
locus equals `Fintype.card F ^ m`. -/
theorem hammingNorm_add_natCard_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (Q : QuadraticForm F (Fin m → F)) :
    hammingNorm (Q : (Fin m → F) → F) + Nat.card {x : Fin m → F // Q x = 0} =
      Fintype.card F ^ m := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  change #{x : Fin m → F | ¬ Q x = 0} + #{x : Fin m → F | Q x = 0} = _
  rw [add_comm, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin]

/-- Fiber-cardinality convolution formula for an orthogonal direct sum `Q₁.prod P`, where `Q₁`
has uniform signed even-corank fibers of parameters `(ℓ, τ)` with `1 ≤ ℓ`. -/
theorem natCard_fiber_prod_even {F U V : Type*} [Field F] [Fintype F]
    [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {Q₁ : QuadraticForm F U} (P : QuadraticForm F V) {ℓ : ℕ} {τ : ℤ}
    (hz : (Nat.card {u : U // Q₁ u = 0} : ℤ) =
      (Fintype.card F : ℤ) ^ (2 * ℓ - 1) +
        τ * ((Fintype.card F : ℤ) - 1) * (Fintype.card F : ℤ) ^ (ℓ - 1))
    (hnz : ∀ b : F, b ≠ 0 → (Nat.card {u : U // Q₁ u = b} : ℤ) =
      (Fintype.card F : ℤ) ^ (2 * ℓ - 1) - τ * (Fintype.card F : ℤ) ^ (ℓ - 1))
    (hℓ : 1 ≤ ℓ) (c : F) :
    (Nat.card {p : U × V // (Q₁.prod P) p = c} : ℤ) =
      ((Fintype.card F : ℤ) ^ (2 * ℓ - 1) - τ * (Fintype.card F : ℤ) ^ (ℓ - 1)) *
        (Fintype.card F : ℤ) ^ Module.finrank F V +
      τ * (Fintype.card F : ℤ) ^ ℓ * (Nat.card {v : V // P v = c} : ℤ) := by
  classical
  let _ : Finite U := Finite.of_equiv _ (Module.finBasis F U).equivFun.symm.toEquiv
  let _ : Finite V := Finite.of_equiv _ (Module.finBasis F V).equivFun.symm.toEquiv
  let _ : Fintype U := Fintype.ofFinite U
  let _ : Fintype V := Fintype.ofFinite V
  let q : ℤ := Fintype.card F
  have hQ₁ : ∀ b : F, (Nat.card {u : U // Q₁ u = b} : ℤ) =
      (q ^ (2 * ℓ - 1) - τ * q ^ (ℓ - 1)) + if b = 0 then τ * q ^ ℓ else 0 := fun b ↦ by
    split_ifs with hb
    · subst hb; rw [hz]
      have hpow : q * q ^ (ℓ - 1) = q ^ ℓ := by rw [← pow_succ', Nat.sub_add_cancel hℓ]
      dsimp only [q] at hpow ⊢; linear_combination τ * hpow
    · dsimp only [q]; rw [hnz b hb, add_zero]
  have hpart : Nat.card {p : U × V // (Q₁.prod P) p = c} =
      ∑ y : F, Nat.card {u : U // Q₁ u = c - y} * Nat.card {v : V // P v = y} := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hbi : #(Finset.univ.filter fun p : U × V ↦ (Q₁.prod P) p = c) =
        ∑ y : F, #(Finset.univ.filter fun p : U × V ↦ P p.2 = y ∧ Q₁ p.1 = c - y) := by
      rw [← Finset.card_biUnion (fun y₁ _ y₂ _ hne ↦ Finset.disjoint_left.mpr fun p h1 h2 ↦
        hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1))]
      congr 1; ext ⟨u, v⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, QuadraticMap.prod_apply,
        Finset.mem_biUnion]
      exact ⟨fun h ↦ ⟨P v, rfl, eq_sub_of_add_eq h⟩,
        fun ⟨y, hy, hu⟩ ↦ by subst hy; exact eq_sub_iff_add_eq.mp hu⟩
    rw [hbi]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← Finset.card_product]
    congr 1; ext ⟨u, v⟩; simp [and_comm]
  have hsumV : (∑ y : F, (Nat.card {v : V // P v = y} : ℤ)) = q ^ Module.finrank F V := by
    dsimp only [q]; norm_cast
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [← Finset.card_biUnion (fun y₁ _ y₂ _ hne ↦ Finset.disjoint_left.mpr fun v h1 h2 ↦
      hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
    have hcov : (Finset.univ.biUnion fun y : F ↦ Finset.univ.filter fun v : V ↦ P v = y) =
        Finset.univ := by
      ext v; simp
    rw [hcov, Finset.card_univ, ← Nat.card_eq_fintype_card, natCard_eq_card_pow_finrank F V]
  rw [hpart, Nat.cast_sum]
  simp only [Nat.cast_mul, hQ₁, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hsumV]
  dsimp only [q]; congr 1
  simp only [ite_mul, zero_mul, sub_eq_zero]
  rw [Finset.sum_eq_single c]
  · simp
  · intro y _ hne; split_ifs with hy
    · exact absurd hy.symm hne
    · rfl
  · exact fun hm ↦ absurd (Finset.mem_univ _) hm

end SignedFormsAndConvolution

/-! ### 2. Binary Quadratic Forms over Finite Fields -/

section BinaryForms

/-- The binary quadratic form `x ↦ a * x 0 ^ 2 + b * x 0 * x 1 + d * x 1 ^ 2` on `Fin 2 → F`. -/
def binaryForm {F : Type*} [CommRing F] (a b d : F) : QuadraticForm F (Fin 2 → F) :=
  a • QuadraticMap.proj 0 0 + b • QuadraticMap.proj 0 1 + d • QuadraticMap.proj 1 1

/-- Definitional formula for `QuadraticForm.binaryForm`. -/
theorem binaryForm_def {F : Type*} [CommRing F] (a b d : F) :
    binaryForm a b d =
      a • QuadraticMap.proj 0 0 + b • QuadraticMap.proj 0 1 + d • QuadraticMap.proj 1 1 := by
  rfl

/-- Pointwise evaluation of `QuadraticForm.binaryForm`. -/
@[simp, grind =]
theorem binaryForm_apply {F : Type*} [CommRing F] (a b d : F) (x : Fin 2 → F) :
    binaryForm a b d x = a * x 0 ^ 2 + b * x 0 * x 1 + d * x 1 ^ 2 := by
  simp only [binaryForm, add_apply, smul_apply, QuadraticMap.proj_apply, smul_eq_mul, sq]; ring

/-- A binary quadratic form `a * (x₀ + α * x₁)^2` with `a ≠ 0` has radical corank `1`. -/
theorem quadRank_binaryForm_deg {F : Type*} [Field F] {a : F} (ha : a ≠ 0) (α : F) :
    quadRank (binaryForm a (2 * a * α) (a * α ^ 2)) = 1 := by
  let φ : (Fin 2 → F) ≃ₗ[F] (F × F) :=
    { toFun := fun x ↦ (x 1, x 0 + α * x 1)
      map_add' := fun _ _ ↦ Prod.ext (by simp) (by simp; ring)
      map_smul' := fun _ _ ↦ Prod.ext (by simp) (by simp; ring)
      invFun := fun p ↦ ![p.2 - α * p.1, p.1]
      left_inv := fun x ↦ by ext i; fin_cases i <;> simp
      right_inv := fun ⟨_, _⟩ ↦ by ext <;> simp }
  let P0 : QuadraticForm F (F × F) := (0 : QuadraticForm F F).prod (a • QuadraticMap.sq)
  let e : (binaryForm a (2 * a * α) (a * α ^ 2)).IsometryEquiv P0 :=
    { toLinearEquiv := φ
      map_app' := fun x ↦ by
        change 0 + a * ((x 0 + α * x 1) * (x 0 + α * x 1)) =
          binaryForm a (2 * a * α) (a * α ^ 2) x
        rw [binaryForm_apply]; ring }
  rw [quadRank_eq_of_isometryEquiv e, quadRank_zero_prod, quadRank_smul_sq ha]

/-- A binary quadratic form `a * (x₀ + α * x₁)^2` with `a ≠ 0` has `Fintype.card F` zeros. -/
theorem natCard_zero_binaryForm_deg {F : Type*} [Field F] [Fintype F] {a : F}
    (ha : a ≠ 0) (α : F) :
    Nat.card {x : Fin 2 → F // binaryForm a (2 * a * α) (a * α ^ 2) x = 0} = Fintype.card F := by
  let φ : (Fin 2 → F) ≃ₗ[F] (F × F) :=
    { toFun := fun x ↦ (x 1, x 0 + α * x 1)
      map_add' := fun _ _ ↦ Prod.ext (by simp) (by simp; ring)
      map_smul' := fun _ _ ↦ Prod.ext (by simp) (by simp; ring)
      invFun := fun p ↦ ![p.2 - α * p.1, p.1]
      left_inv := fun x ↦ by ext i; fin_cases i <;> simp
      right_inv := fun ⟨_, _⟩ ↦ by ext <;> simp }
  let P0 : QuadraticForm F (F × F) := (0 : QuadraticForm F F).prod (a • QuadraticMap.sq)
  let e : (binaryForm a (2 * a * α) (a * α ^ 2)).IsometryEquiv P0 :=
    { toLinearEquiv := φ
      map_app' := fun x ↦ by
        change 0 + a * ((x 0 + α * x 1) * (x 0 + α * x 1)) =
          binaryForm a (2 * a * α) (a * α ^ 2) x
        rw [binaryForm_apply]; ring }
  rw [natCard_fiber_congr e 0, natCard_fiber_zero_prod F, Module.finrank_self, pow_one,
    natCard_zero_smul_sq ha, mul_one]

/-- The standard hyperbolic plane form `x₀ * x₁` on `Fin 2 → F` satisfies `IsEvenSignedForm 1 1`.
-/
theorem isEvenSignedForm_hyperbolic {F : Type*} [Field F] [Fintype F] :
    IsEvenSignedForm 1 1 (QuadraticMap.proj (R := F) (0 : Fin 2) 1) := by
  classical
  let H : QuadraticForm F (Fin 2 → F) := QuadraticMap.proj 0 1
  have hrad : H.radical = ⊥ := by
    ext x; simp only [Submodule.mem_bot]
    refine ⟨fun hx ↦ ?_, fun h0 ↦ by subst h0; exact zero_mem _⟩
    obtain ⟨hx0, hpol⟩ := QuadraticMap.mem_radical_iff'.mp hx
    have h01 := hpol ![0, 1]; have h10 := hpol ![1, 0]
    simp only [H, QuadraticMap.proj_apply, Pi.add_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one, mul_zero, add_zero] at hx0 h01 h10
    ext i; fin_cases i <;> dsimp <;> [linear_combination h01 - hx0; linear_combination h10 - hx0]
  have hrank : quadRank H = 2 := by
    have hsum := finrank_radical_add_quadRank H
    rw [hrad, finrank_bot, Module.finrank_fin_fun] at hsum; omega
  have hzero : Nat.card {x : Fin 2 → F // H x = 0} = 2 * Fintype.card F - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hs0 : #(Finset.univ.filter fun x : Fin 2 → F ↦ H x = 0 ∧ x 0 = 0) =
        Fintype.card F := by
      refine Finset.card_bij (fun x _ ↦ x 1) (fun _ _ ↦ Finset.mem_univ _)
        (fun x₁ h₁ x₂ h₂ h ↦ by
          ext i; fin_cases i
          · exact (Finset.mem_filter.mp h₁).2.2.trans (Finset.mem_filter.mp h₂).2.2.symm
          · exact h)
        (fun y _ ↦ ⟨![0, y], Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [H]⟩, rfl⟩)
    have hs1 : #(Finset.univ.filter fun x : Fin 2 → F ↦ H x = 0 ∧ ¬ x 0 = 0) =
        Fintype.card F - 1 := by
      have her : #(Finset.univ.erase (0 : F)) = Fintype.card F - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      rw [← her]
      refine Finset.card_bij (fun x _ ↦ x 0)
        (fun x hx ↦ Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hx).2.2, Finset.mem_univ _⟩)
        (fun x₁ h₁ x₂ h₂ h ↦ by
          obtain ⟨p₁, np₁⟩ := (Finset.mem_filter.mp h₁).2
          obtain ⟨p₂, np₂⟩ := (Finset.mem_filter.mp h₂).2
          ext i; fin_cases i
          · exact h
          · exact ((mul_eq_zero.mp p₁).resolve_left np₁).trans
              ((mul_eq_zero.mp p₂).resolve_left np₂).symm)
        (fun y hy ↦ ⟨![y, 0], Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by simp [H], (Finset.mem_erase.mp hy).1⟩, rfl⟩)
    rw [← Finset.card_filter_add_card_filter_not (fun x : Fin 2 → F ↦ x 0 = 0)]
    simp only [Finset.filter_filter]
    rw [hs0, hs1]; have := Fintype.card_pos (α := F); omega
  have hnz : ∀ c' : F, c' ≠ 0 → Nat.card {x : Fin 2 → F // H x = c'} = Fintype.card F - 1 := by
    intro c' hc'
    let e : {x : Fin 2 → F // H x = c'} ≃ Fˣ :=
      { toFun := fun ⟨x, hx⟩ ↦
          Units.mk0 (x 0) (fun h0 ↦ hc' (by simpa [H, h0] using hx.symm))
        invFun := fun u ↦ ⟨![(u : F), c' * (u : F)⁻¹], by
          change (u : F) * (c' * (u : F)⁻¹) = c'
          rw [mul_left_comm, mul_inv_cancel₀ u.ne_zero, mul_one]⟩
        left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext <| by
          have hx0 : x 0 ≠ 0 := fun h0 ↦ hc' (by simpa [H, h0] using hx.symm)
          have hx1 : c' * (x 0)⁻¹ = x 1 := by
            have hxx : x 0 * x 1 = c' := hx
            rw [← hxx, mul_comm (x 0), mul_assoc, mul_inv_cancel₀ hx0, mul_one]
          ext i; fin_cases i <;> simp [hx1]
        right_inv := fun _ ↦ Units.ext rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_units]
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  refine ⟨le_rfl, Or.inl rfl, hrank, ?_, fun c' hc' ↦ ?_⟩
  · rw [hzero]; simp only [Nat.reduceSub, pow_one, pow_zero]; omega
  · rw [hnz c' hc']; simp only [Nat.reduceSub, pow_one, pow_zero]; omega

/-- A split binary quadratic form `a * (x₀ + α * x₁) * (x₀ + β * x₁)` with `a ≠ 0` and `α ≠ β`
satisfies `IsEvenSignedForm 1 1`. -/
theorem isEvenSignedForm_binaryForm_split {F : Type*} [Field F] [Fintype F] {a α β : F}
    (ha : a ≠ 0) (hab : α ≠ β) :
    IsEvenSignedForm 1 1 (binaryForm a (a * (α + β)) (a * (α * β))) := by
  have hba : β - α ≠ 0 := sub_ne_zero.mpr hab.symm
  let φ : (Fin 2 → F) ≃ₗ[F] (Fin 2 → F) :=
    { toFun := fun x ↦ ![a * (x 0 + α * x 1), x 0 + β * x 1]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring
      invFun := fun y ↦
        ![(β * a⁻¹ * y 0 - α * y 1) * (β - α)⁻¹, (y 1 - a⁻¹ * y 0) * (β - α)⁻¹]
      left_inv := fun _ ↦ by ext i; fin_cases i <;> simp <;> field_simp <;> ring
      right_inv := fun _ ↦ by ext i; fin_cases i <;> simp <;> field_simp <;> ring }
  let e : (binaryForm a (a * (α + β)) (a * (α * β))).IsometryEquiv
      (QuadraticMap.proj (R := F) (0 : Fin 2) 1) :=
    { toLinearEquiv := φ
      map_app' := fun x ↦ by
        change a * (x 0 + α * x 1) * (x 0 + β * x 1) = binaryForm a (a * (α + β)) (a * (α * β)) x
        rw [binaryForm_apply]; ring }
  obtain ⟨h1, h2, h3, h4, h5⟩ := isEvenSignedForm_hyperbolic (F := F)
  exact ⟨h1, h2, (quadRank_eq_of_isometryEquiv e).trans h3, by rwa [natCard_fiber_congr e 0],
    fun c' hc' ↦ by rw [natCard_fiber_congr e c']; exact h5 c' hc'⟩

/-- An anisotropic binary quadratic form `a * x₀^2 + b * x₀ * x₁ + d * x₁^2` (`a ≠ 0` and
`r^2 + (b/a) r + (d/a) ≠ 0` for all `r : F`) satisfies `IsEvenSignedForm (-1) 1`. -/
theorem isEvenSignedForm_binaryForm_anisotropic {F : Type*} [Field F] [Fintype F]
    {a b d : F} (ha : a ≠ 0) (hnoroot : ∀ r : F, r ^ 2 + b * a⁻¹ * r + d * a⁻¹ ≠ 0) :
    IsEvenSignedForm (-1) 1 (binaryForm a b d) := by
  classical
  let q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  let B := b * a⁻¹
  let D := d * a⁻¹
  let P := binaryForm a b d
  let N : (Fin 2 → F) → F := fun x ↦ x 0 ^ 2 + B * x 0 * x 1 + D * x 1 ^ 2
  have hPN : ∀ x, P x = a * N x := fun x ↦ by
    dsimp [P, N, B, D]; rw [binaryForm_apply]; field_simp
  have hanis : ∀ x : Fin 2 → F, N x = 0 ↔ x = 0 := fun x ↦ by
    refine ⟨fun hx ↦ ?_, fun hx ↦ by subst hx; simp [N]⟩
    by_cases hx1 : x 1 = 0
    · have hx0 : x 0 = 0 := sq_eq_zero_iff.mp
        (by dsimp only [N] at hx; rw [hx1] at hx; ring_nf at hx; exact hx)
      ext i; fin_cases i <;> [exact hx0; exact hx1]
    · have hr : (x 0 * (x 1)⁻¹) ^ 2 + B * (x 0 * (x 1)⁻¹) + D = 0 := by
        dsimp only [N] at hx; field_simp [hx1]; linear_combination hx
      exact absurd hr (hnoroot _)
  have hrad : P.radical = ⊥ := by
    ext x; simp only [Submodule.mem_bot]
    exact ⟨fun hx ↦ (hanis x).mp ((mul_eq_zero.mp
      (hPN x ▸ (QuadraticMap.mem_radical_iff'.mp hx).1)).resolve_left ha),
      fun h0 ↦ by subst h0; exact zero_mem _⟩
  have hrank : quadRank P = 2 := by
    have hsum := finrank_radical_add_quadRank P
    rw [hrad, finrank_bot, Module.finrank_fin_fun] at hsum; omega
  have hzero : Nat.card {x : Fin 2 → F // P x = 0} = 1 := by
    have : Unique {x : Fin 2 → F // P x = 0} :=
      { default := ⟨0, QuadraticMap.map_zero P⟩
        uniq := fun ⟨x, hx⟩ ↦ Subtype.ext
          ((hanis x).mp ((mul_eq_zero.mp (hPN x ▸ hx)).resolve_left ha)) }
    exact Nat.card_unique
  let mulK : (Fin 2 → F) → (Fin 2 → F) → (Fin 2 → F) := fun x y ↦
    ![x 0 * y 0 - D * x 1 * y 1, x 0 * y 1 + x 1 * y 0 + B * x 1 * y 1]
  have hN_mul : ∀ x y, N (mulK x y) = N x * N y := fun x y ↦ by
    dsimp only [N, mulK]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]; ring
  let invK : (Fin 2 → F) → (Fin 2 → F) := fun u ↦
    ![(N u)⁻¹ * (u 0 + B * u 1), -(N u)⁻¹ * u 1]
  have hmul_inv_left : ∀ {u} (_hu : N u ≠ 0) (y), mulK (invK u) (mulK u y) = y := by
    intro u hu y
    ext i; fin_cases i
    · change ((N u)⁻¹ * (u 0 + B * u 1)) * (u 0 * y 0 - D * u 1 * y 1) -
          D * (-(N u)⁻¹ * u 1) * (u 0 * y 1 + u 1 * y 0 + B * u 1 * y 1) = y 0
      field_simp [hu]; dsimp only [N]; ring
    · change ((N u)⁻¹ * (u 0 + B * u 1)) * (u 0 * y 1 + u 1 * y 0 + B * u 1 * y 1) +
          (-(N u)⁻¹ * u 1) * (u 0 * y 0 - D * u 1 * y 1) +
          B * (-(N u)⁻¹ * u 1) * (u 0 * y 1 + u 1 * y 0 + B * u 1 * y 1) = y 1
      field_simp [hu]; dsimp only [N]; ring
  have hmul_inv_right : ∀ {u} (_hu : N u ≠ 0) (x), mulK u (mulK (invK u) x) = x := by
    intro u hu x
    ext i; fin_cases i
    · change u 0 * (((N u)⁻¹ * (u 0 + B * u 1)) * x 0 - D * (-(N u)⁻¹ * u 1) * x 1) -
          D * u 1 * (((N u)⁻¹ * (u 0 + B * u 1)) * x 1 + (-(N u)⁻¹ * u 1) * x 0 +
            B * (-(N u)⁻¹ * u 1) * x 1) = x 0
      field_simp [hu]; dsimp only [N]; ring
    · change u 0 * (((N u)⁻¹ * (u 0 + B * u 1)) * x 1 + (-(N u)⁻¹ * u 1) * x 0 +
            B * (-(N u)⁻¹ * u 1) * x 1) +
          u 1 * (((N u)⁻¹ * (u 0 + B * u 1)) * x 0 - D * (-(N u)⁻¹ * u 1) * x 1) +
          B * u 1 * (((N u)⁻¹ * (u 0 + B * u 1)) * x 1 + (-(N u)⁻¹ * u 1) * x 0 +
            B * (-(N u)⁻¹ * u 1) * x 1) = x 1
      field_simp [hu]; dsimp only [N]; ring
  have hN_inv : ∀ {u} (_hu : N u ≠ 0), N (invK u) = (N u)⁻¹ := fun {u} hu ↦ by
    have h1 : N u * N (invK u) = 1 := by
      have hm : mulK u (invK u) = ![1, 0] := by simpa [mulK] using hmul_inv_right hu ![1, 0]
      rw [← hN_mul, hm]; simp [N]
    exact mul_left_cancel₀ hu (h1.trans (mul_inv_cancel₀ hu).symm)
  have hker_le : #(Finset.univ.filter fun y : Fin 2 → F ↦ N y = 1) ≤ q + 1 := by
    let p₀ : Fin 2 → F := ![1, 0]
    let S' : Finset (Fin 2 → F) :=
      Finset.univ.filter fun y : Fin 2 → F ↦ N y = 1 ∧ y ≠ p₀
    let param : (Fin 2 → F) → Option F :=
      fun y ↦ if y 1 = 0 then none else some ((y 0 - 1) * (y 1)⁻¹)
    have hsl : ∀ y, N y = 1 → y 1 ≠ 0 →
        (((y 0 - 1) * (y 1)⁻¹) ^ 2 + B * ((y 0 - 1) * (y 1)⁻¹) + D) * y 1 =
          -(2 * ((y 0 - 1) * (y 1)⁻¹) + B) := fun y hy hy1 ↦ by
      set s := (y 0 - 1) * (y 1)⁻¹
      have hy0 : y 0 = 1 + s * y 1 := by
        dsimp [s]; rw [inv_mul_cancel_right₀ hy1, add_sub_cancel]
      have hsub : y 1 * ((s ^ 2 + B * s + D) * y 1 + (2 * s + B)) = 0 := by
        have hNy : (1 + s * y 1) ^ 2 + B * (1 + s * y 1) * y 1 + D * y 1 ^ 2 = 1 := hy0 ▸ hy
        linear_combination hNy
      exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hsub).resolve_left hy1)
    have hinj : Set.InjOn param S' := by
      intro y₁ h₁ y₂ h₂ hp
      obtain ⟨hy₁, hne₁⟩ := (Finset.mem_filter.mp h₁).2
      obtain ⟨hy₂, hne₂⟩ := (Finset.mem_filter.mp h₂).2
      by_cases hz₁ : y₁ 1 = 0 <;> by_cases hz₂ : y₂ 1 = 0
      · have h0 : ∀ y : Fin 2 → F, N y = 1 → y ≠ p₀ → y 1 = 0 → y 0 = -1 :=
            fun y hy hne hz ↦ by
          have hp0 : (y 0 - 1) * (y 0 + 1) = 0 := by
            dsimp [N] at hy; rw [hz] at hy; linear_combination hy
          refine eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hp0).resolve_left fun h1 ↦ hne ?_)
          ext i; fin_cases i <;> simp [p₀, sub_eq_zero.mp h1, hz]
        ext i; fin_cases i <;> [exact (h0 y₁ hy₁ hne₁ hz₁).trans (h0 y₂ hy₂ hne₂ hz₂).symm;
          exact hz₁.trans hz₂.symm]
      · simp [param, hz₁, hz₂] at hp
      · simp [param, hz₁, hz₂] at hp
      · have hs : (y₁ 0 - 1) * (y₁ 1)⁻¹ = (y₂ 0 - 1) * (y₂ 1)⁻¹ := by
          simpa [param, hz₁, hz₂] using hp
        have eq1 := hsl y₁ hy₁ hz₁; have eq2 := hsl y₂ hy₂ hz₂; rw [hs] at eq1
        have hy1_eq : y₁ 1 = y₂ 1 := mul_left_cancel₀ (hnoroot _) (eq1.trans eq2.symm)
        have hy0_eq : y₁ 0 = y₂ 0 := by
          rw [show y₁ 0 = 1 + (y₁ 0 - 1) * (y₁ 1)⁻¹ * y₁ 1 by
                rw [inv_mul_cancel_right₀ hz₁, add_sub_cancel],
            show y₂ 0 = 1 + (y₂ 0 - 1) * (y₂ 1)⁻¹ * y₂ 1 by
                rw [inv_mul_cancel_right₀ hz₂, add_sub_cancel], hs, hy1_eq]
        ext i; fin_cases i <;> [exact hy0_eq; exact hy1_eq]
    let bad : Option F := if (2 : F) = 0 then none else some (-B * 2⁻¹)
    have himg : S'.image param ⊆ Finset.univ.erase bad := fun o ho ↦ by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ho
      obtain ⟨hNy, hne⟩ := (Finset.mem_filter.mp hy).2
      refine Finset.mem_erase.mpr ⟨fun hbad ↦ ?_, Finset.mem_univ _⟩
      by_cases h2 : (2 : F) = 0 <;> by_cases hz : y 1 = 0
      · have hsq : (y 0 - 1) ^ 2 = 0 := by
          dsimp [N] at hNy; rw [hz] at hNy; linear_combination hNy - (y 0 - 1) * h2
        have hy0 := sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsq)
        exact hne (by ext i; fin_cases i <;> simp [p₀, hy0, hz])
      · simp [param, bad, h2, hz] at hbad
      · simp [param, bad, h2, hz] at hbad
      · have hs : (y 0 - 1) * (y 1)⁻¹ = -B * 2⁻¹ := by simpa [param, bad, h2, hz] using hbad
        have h2s : 2 * ((y 0 - 1) * (y 1)⁻¹) + B = 0 := by rw [hs]; field_simp [h2]; ring
        have heq := hsl y hNy hz; rw [h2s, neg_zero] at heq
        exact hz ((mul_eq_zero.mp heq).resolve_left (hnoroot _))
    have hS'_le : #S' ≤ q := by
      rw [← Finset.card_image_of_injOn hinj]
      refine (Finset.card_le_card himg).trans ?_
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_option]
      omega
    have hcov : (Finset.univ.filter fun y : Fin 2 → F ↦ N y = 1) ⊆ insert p₀ S' := fun y hy ↦ by
      by_cases h : y = p₀
      · exact h ▸ Finset.mem_insert_self p₀ S'
      · exact Finset.mem_insert_of_mem
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2, h⟩)
    exact (Finset.card_le_card hcov).trans ((Finset.card_insert_le _ _).trans (by omega))
  have hfib_le : ∀ v : Fˣ, #(Finset.univ.filter fun x : Fin 2 → F ↦ N x = (v : F)) ≤ q + 1 :=
      fun v ↦ by
    by_cases hne : (Finset.univ.filter fun x : Fin 2 → F ↦ N x = (v : F)).Nonempty
    · obtain ⟨u, hu⟩ := hne
      have huv : N u = (v : F) := (Finset.mem_filter.mp hu).2
      have hu0 : N u ≠ 0 := huv ▸ v.ne_zero
      have hbij : #(Finset.univ.filter fun x : Fin 2 → F ↦ N x = (v : F)) =
          #(Finset.univ.filter fun y : Fin 2 → F ↦ N y = 1) := by
        refine Finset.card_bij (fun x _ ↦ mulK (invK u) x)
          (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [hN_mul, hN_inv hu0, (Finset.mem_filter.mp hx).2, ← huv, inv_mul_cancel₀ hu0]⟩)
          (fun x₁ _ x₂ _ h ↦ by
            simpa [hmul_inv_right hu0] using congrArg (mulK u) h)
          (fun y hy ↦ ⟨mulK u y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [hN_mul, huv, (Finset.mem_filter.mp hy).2, mul_one]⟩, hmul_inv_left hu0 y⟩)
      rw [hbij]; exact hker_le
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; omega
  have hfib_eq : ∀ v : Fˣ, #(Finset.univ.filter fun x : Fin 2 → F ↦ N x = (v : F)) = q + 1 := by
    have hsum : ∑ v : Fˣ, #(Finset.univ.filter fun x : Fin 2 → F ↦ N x = (v : F)) =
        (q - 1) * (q + 1) := by
      rw [← Finset.card_biUnion (fun v₁ _ v₂ _ hne ↦ Finset.disjoint_left.mpr fun x h1 h2 ↦
        hne (Units.ext ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)))]
      have hcov : (Finset.univ.biUnion fun v : Fˣ ↦
          Finset.univ.filter fun x : Fin 2 → F ↦ N x = (v : F)) = Finset.univ.erase 0 := by
        ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter,
          Finset.mem_erase, and_true, ne_eq]
        exact ⟨fun ⟨v, hv⟩ ↦ fun h0 ↦ v.ne_zero (hv ▸ (hanis x).mpr h0),
          fun hx0 ↦ ⟨Units.mk0 (N x) (mt (hanis x).mp hx0), rfl⟩⟩
      rw [hcov, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fun, Fintype.card_fin]
      change q ^ 2 - 1 = (q - 1) * (q + 1)
      rw [mul_comm, ← Nat.sq_sub_sq, one_pow]
    have hcard_u : #(Finset.univ : Finset Fˣ) = q - 1 := by
      rw [Finset.card_univ, Fintype.card_units]
    rw [← hcard_u, ← smul_eq_mul] at hsum
    intro v; by_contra hne
    have hlt := Finset.sum_lt_sum (fun w _ ↦ hfib_le w)
      ⟨v, Finset.mem_univ v, lt_of_le_of_ne (hfib_le v) hne⟩
    rw [Finset.sum_const] at hlt; exact hlt.ne hsum
  have hnz : ∀ c' : F, c' ≠ 0 → Nat.card {x : Fin 2 → F // P x = c'} = q + 1 := fun c' hc' ↦ by
    let vc : Fˣ := Units.mk0 (a⁻¹ * c') (mul_ne_zero (inv_ne_zero ha) hc')
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← hfib_eq vc]
    refine Finset.card_bij (fun x _ ↦ x) (fun x hx ↦ ?_) (fun _ _ _ _ h ↦ h)
      (fun x hx ↦ ⟨x, ?_, rfl⟩)
    · rw [Finset.mem_filter] at hx ⊢
      exact ⟨Finset.mem_univ _, by
        change N x = a⁻¹ * c'; rw [← hx.2, hPN, inv_mul_cancel_left₀ ha]⟩
    · rw [Finset.mem_filter] at hx ⊢
      have hN : N x = a⁻¹ * c' := hx.2
      exact ⟨Finset.mem_univ _, by rw [hPN, hN, mul_inv_cancel_left₀ ha]⟩
  refine ⟨le_rfl, Or.inr rfl, hrank, ?_, fun c' hc' ↦ ?_⟩
  · rw [hzero]; change (1 : ℤ) = (q : ℤ) ^ 1 + -1 * ((q : ℤ) - 1) * (q : ℤ) ^ 0; ring
  · rw [hnz c' hc']; push_cast; ring

/-- Every binary quadratic form `binaryForm a b d` (`a ≠ 0`) over a finite field `F` is either
degenerate of rank `1` with `|F|` zeros, hyperbolic split (`IsEvenSignedForm 1 1`), or
anisotropic (`IsEvenSignedForm (-1) 1`). -/
theorem binaryForm_trichotomy {F : Type*} [Field F] [Fintype F] {a : F} (ha : a ≠ 0) (b d : F) :
    (quadRank (binaryForm a b d) = 1 ∧
        Nat.card {x : Fin 2 → F // binaryForm a b d x = 0} = Fintype.card F) ∨
      IsEvenSignedForm 1 1 (binaryForm a b d) ∨
      IsEvenSignedForm (-1) 1 (binaryForm a b d) := by
  by_cases hroot : ∃ r : F, r ^ 2 + b * a⁻¹ * r + d * a⁻¹ = 0
  · obtain ⟨r, hr⟩ := hroot
    let α := -r
    let β := b * a⁻¹ - α
    have hb : b = a * (α + β) := by dsimp [α, β]; field_simp; ring
    have hd : d = a * (α * β) := by
      rw [show α * β = d * a⁻¹ by dsimp [α, β]; linear_combination -hr]; field_simp
    by_cases hab : α = β
    · left
      rw [hab] at hb hd
      rw [show b = 2 * a * β by rw [hb]; ring, show d = a * β ^ 2 by rw [hd]; ring]
      exact ⟨quadRank_binaryForm_deg ha β, natCard_zero_binaryForm_deg ha β⟩
    · right; left
      rw [hb, hd]
      exact isEvenSignedForm_binaryForm_split ha hab
  · right; right
    push Not at hroot
    exact isEvenSignedForm_binaryForm_anisotropic ha hroot

/-- Exact class cardinalities for `(b, d) ∈ F × F` parameterizing `binaryForm a b d` with fixed
nonzero `a ≠ 0`: `q` degenerate rank-1 forms, `q * (q - 1) / 2` split hyperbolic forms (`τ = 1`),
and `q * (q - 1) / 2` anisotropic forms (`τ = -1`). -/
theorem card_binaryForm_classes {F : Type*} [Field F] [Fintype F] {a : F} (ha : a ≠ 0) :
    Nat.card {bd : F × F // quadRank (binaryForm a bd.1 bd.2) = 1 ∧
        Nat.card {x : Fin 2 → F // binaryForm a bd.1 bd.2 x = 0} = Fintype.card F} =
      Fintype.card F ∧
      Nat.card {bd : F × F // IsEvenSignedForm 1 1 (binaryForm a bd.1 bd.2)} =
        Fintype.card F * (Fintype.card F - 1) / 2 ∧
      Nat.card {bd : F × F // IsEvenSignedForm (-1) 1 (binaryForm a bd.1 bd.2)} =
        Fintype.card F * (Fintype.card F - 1) / 2 := by
  classical
  let q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  let degSet : Finset (F × F) := Finset.univ.image fun α : F ↦ (2 * a * α, a * α ^ 2)
  let splitMap : Finset F → F × F := fun s ↦ (a * ∑ r ∈ s, r, a * ∏ r ∈ s, r)
  let splitSet : Finset (F × F) := ((Finset.univ : Finset F).powersetCard 2).image splitMap
  let anisSet : Finset (F × F) := Finset.univ \ (degSet ∪ splitSet)
  have hdeg_inj : Function.Injective (fun α : F ↦ (2 * a * α, a * α ^ 2)) := fun α₁ α₂ h ↦ by
    by_cases h2 : (2 : F) = 0
    · have hsq : α₁ ^ 2 = α₂ ^ 2 := mul_left_cancel₀ ha (Prod.ext_iff.mp h).2
      exact sub_eq_zero.mp <| eq_zero_of_pow_eq_zero (n := 2)
        (by linear_combination hsq + (α₂ - α₁) * α₂ * h2)
    · exact mul_left_cancel₀ (mul_ne_zero h2 ha) (Prod.ext_iff.mp h).1
  have hdeg_card : #degSet = q := by
    rw [Finset.card_image_of_injective _ hdeg_inj, Finset.card_univ]
  have hsplit_inj : Set.InjOn splitMap ((Finset.univ : Finset F).powersetCard 2) := by
    intro s₁ hs₁ s₂ hs₂ heq
    rw [Finset.mem_coe, Finset.mem_powersetCard] at hs₁ hs₂
    obtain ⟨α₁, β₁, hne₁, rfl⟩ := Finset.card_eq_two.mp hs₁.2
    obtain ⟨α₂, β₂, hne₂, rfl⟩ := Finset.card_eq_two.mp hs₂.2
    have hsum : α₁ + β₁ = α₂ + β₂ := by
      simpa [Finset.sum_pair hne₁, Finset.sum_pair hne₂] using
        mul_left_cancel₀ ha (Prod.ext_iff.mp heq).1
    have hprod : α₁ * β₁ = α₂ * β₂ := by
      simpa [Finset.prod_pair hne₁, Finset.prod_pair hne₂] using
        mul_left_cancel₀ ha (Prod.ext_iff.mp heq).2
    refine Finset.eq_of_subset_of_card_le (fun r hr ↦ ?_) (by rw [hs₁.2, hs₂.2])
    have hr0 : (r - α₁) * (r - β₁) = 0 := by
      rcases Finset.mem_insert.mp hr with rfl | hr' <;>
        [simp; (rw [Finset.mem_singleton.mp hr']; simp)]
    rcases mul_eq_zero.mp (show (r - α₂) * (r - β₂) = 0 by
        linear_combination hr0 + r * hsum - hprod) with h1 | h2
    · rw [sub_eq_zero.mp h1]; exact Finset.mem_insert_self _ _
    · rw [sub_eq_zero.mp h2]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hsplit_card : #splitSet = q * (q - 1) / 2 := by
    rw [Finset.card_image_of_injOn hsplit_inj, Finset.card_powersetCard, Finset.card_univ,
      Nat.choose_two_right]
  have hdeg_p : ∀ bd ∈ degSet, quadRank (binaryForm a bd.1 bd.2) = 1 ∧
      Nat.card {x : Fin 2 → F // binaryForm a bd.1 bd.2 x = 0} = Fintype.card F := fun bd h ↦ by
    obtain ⟨α, _, rfl⟩ := Finset.mem_image.mp h
    exact ⟨quadRank_binaryForm_deg ha α, natCard_zero_binaryForm_deg ha α⟩
  have hsplit_p : ∀ bd ∈ splitSet, IsEvenSignedForm 1 1 (binaryForm a bd.1 bd.2) :=
    fun bd h ↦ by
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨α, β, hab, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hs).2
      simpa [splitMap, Finset.sum_pair hab, Finset.prod_pair hab] using
        isEvenSignedForm_binaryForm_split ha hab
  have hanis_p : ∀ bd ∈ anisSet, IsEvenSignedForm (-1) 1 (binaryForm a bd.1 bd.2) :=
    fun ⟨b, d⟩ hbd ↦ isEvenSignedForm_binaryForm_anisotropic ha fun r hr ↦
      (Finset.mem_sdiff.mp hbd).2 <| by
        let α := -r; let β := b * a⁻¹ - α
        have hb : b = a * (α + β) := by dsimp [α, β]; field_simp; ring
        have hd : d = a * (α * β) := by
          rw [show α * β = d * a⁻¹ by dsimp [α, β]; linear_combination -hr]; field_simp
        by_cases hab : α = β
        · rw [hab] at hb hd
          exact Finset.mem_union_left _ (Finset.mem_image.mpr
            ⟨β, Finset.mem_univ _, Prod.ext (by rw [hb]; ring) (by rw [hd]; ring)⟩)
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨{α, β},
            Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hab⟩,
            by simp [splitMap, Finset.sum_pair hab, Finset.prod_pair hab, hb, hd]⟩)
  have hdisj : Disjoint degSet splitSet := Finset.disjoint_left.mpr fun bd h1 h2 ↦ by
    have := (hdeg_p bd h1).1; have := (hsplit_p bd h2).2.2.1; omega
  have hanis_card : #anisSet = q * (q - 1) / 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_union_of_disjoint hdisj,
      Finset.card_univ, Fintype.card_prod, hdeg_card, hsplit_card]
    obtain ⟨k, hk⟩ := Nat.even_mul_pred_self q
    have hk2 : q * (q - 1) = 2 * k := by omega
    have hq2 : q * q = q + 2 * k := by
      obtain ⟨m, hm⟩ : ∃ m, q = m + 1 := ⟨q - 1, (Nat.sub_add_cancel (by omega)).symm⟩
      rw [hm, Nat.add_sub_cancel] at hk2; rw [hm]; nlinarith
    rw [hk2, hq2]; omega
  have heq1 : (Finset.univ.filter fun bd : F × F ↦ quadRank (binaryForm a bd.1 bd.2) = 1 ∧
      Nat.card {x : Fin 2 → F // binaryForm a bd.1 bd.2 x = 0} = Fintype.card F) = degSet := by
    ext bd; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun h ↦ ?_, hdeg_p bd⟩
    by_contra hnot
    by_cases hs : bd ∈ splitSet
    · have := (hsplit_p bd hs).2.2.1; omega
    · have ha' : bd ∈ anisSet := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
        fun hu ↦ (Finset.mem_union.mp hu).elim hnot hs⟩
      have := (hanis_p bd ha').2.2.1; omega
  have heq2 : (Finset.univ.filter fun bd : F × F ↦
      IsEvenSignedForm 1 1 (binaryForm a bd.1 bd.2)) = splitSet := by
    ext bd; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun h ↦ ?_, hsplit_p bd⟩
    by_contra hnot
    by_cases hd : bd ∈ degSet
    · have := (hdeg_p bd hd).1; have := h.2.2.1; omega
    · have ha' : bd ∈ anisSet := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
        fun hu ↦ (Finset.mem_union.mp hu).elim hd hnot⟩
      have z1 := h.2.2.2.1; have z2 := (hanis_p bd ha').2.2.2.1
      rw [z1] at z2; simp only [Nat.reduceSub, pow_one, pow_zero] at z2
      dsimp only [q] at hq; omega
  have heq3 : (Finset.univ.filter fun bd : F × F ↦
      IsEvenSignedForm (-1) 1 (binaryForm a bd.1 bd.2)) = anisSet := by
    ext bd; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun h ↦ ?_, hanis_p bd⟩
    by_contra hnot
    have hu : bd ∈ degSet ∪ splitSet := by
      by_contra hnu; exact hnot (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnu⟩)
    rcases Finset.mem_union.mp hu with hd | hs
    · have := (hdeg_p bd hd).1; have := h.2.2.1; omega
    · have z1 := h.2.2.2.1; have z2 := (hsplit_p bd hs).2.2.2.1
      rw [z1] at z2; simp only [Nat.reduceSub, pow_one, pow_zero] at z2
      dsimp only [q] at hq; omega
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.card_eq_fintype_card, Fintype.card_subtype, heq1]; exact hdeg_card
  · rw [Nat.card_eq_fintype_card, Fintype.card_subtype, heq2]; exact hsplit_card
  · rw [Nat.card_eq_fintype_card, Fintype.card_subtype, heq3]; exact hanis_card

end BinaryForms

end QuadraticForm
