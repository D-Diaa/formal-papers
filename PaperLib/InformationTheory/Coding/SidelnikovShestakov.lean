module

public import PaperLib.InformationTheory.Coding.SchurProductExtra

/-!
# The Sidelnikov–Shestakov Theorem for Generalized Reed–Solomon Codes

This module formalizes the characterization of identical Generalized Reed–Solomon (GRS) codes via
Möbius transformations of their evaluation points and canonical rescalings of their column
multipliers (the Sidelnikov–Shestakov theorem):

1. **Möbius equivalence of evaluation maps (`CodingTheory.IsMobiusEquivalent`)**: two
   evaluation families `α, α' : ι → F` are Möbius equivalent if there exist `a, b, c, d : F` with
   `a * d - b * c ≠ 0` such that `c * α i + d ≠ 0` and
   `α' i = (a * α i + b) / (c * α i + d)` for all `i : ι`. We prove reflexivity, symmetry,
   transitivity, preservation of injectivity, and 3-point Möbius rigidity
   (`mobius_proportional_of_finset`, `mobius_proportional_of_three_eq`, `mobius_eq_of_finset`,
   `mobius_eq_of_three_eq`).
2. **Möbius invariance of GRS codes (`CodingTheory.grsCode_mobius_eq`)**: for `1 ≤ m`,
   simultaneously transforming `α` by a Möbius map `(a, b, c, d)` and `v` by
   `v'_i = lam * v_i * (c * α_i + d) ^ (m - 1)` leaves `grsCode α v m` invariant.
3. **Multiplier uniqueness (`CodingTheory.grsCode_eq_grsCode_same_eval`)**: when `α` is
   injective, `1 ≤ m`, and `m + 1 ≤ Fintype.card ι`, equality `grsCode α v' m = grsCode α v m`
   forces `v' i = lam * v i` for a global unit `lam : Fˣ`.
4. **Sidelnikov–Shestakov theorem (`CodingTheory.mobius_of_eq_grsCode`,
   `CodingTheory.eq_grsCode_iff_mobius`, `CodingTheory.isMobiusEquivalent_of_eq_grsCode`)**: over
   any field `F` and finite coordinate type `ι`, for injective `α, α' : ι → F` with `2 ≤ m` and
   `m + 2 ≤ Fintype.card ι`, `grsCode α' v' m = grsCode α v m` holds if and only if `α'` and
   `v'` arise from `α` and `v` via a global Möbius transformation and power-multiplier rescaling.
5. **Concrete examples over `ZMod 7` and `ZMod 5`**: a `[5, 3]` nontrivial non-affine Möbius
   GRS equality over `ZMod 7` via `x ↦ 1 / (x + 1)`, together with sharpness counterexamples over
   `ZMod 5` showing that neither `m + 2 ≤ Fintype.card ι` (at `[4, 3]` where `m + 1 = n`) nor
   `2 ≤ m` (at `[5, 1]` where `m = 1`) can be relaxed.

## Main declarations

* `CodingTheory.IsMobiusEquivalent`, `CodingTheory.isMobiusEquivalent_def`,
  `CodingTheory.IsMobiusEquivalent.refl`, `CodingTheory.IsMobiusEquivalent.symm`,
  `CodingTheory.IsMobiusEquivalent.trans`, `CodingTheory.IsMobiusEquivalent.injective`,
  `CodingTheory.IsMobiusEquivalent.injective_iff`.
* `CodingTheory.mobius_proportional_of_finset`, `CodingTheory.mobius_proportional_of_three_eq`,
  `CodingTheory.mobius_eq_of_finset`, `CodingTheory.mobius_eq_of_three_eq`.
* `CodingTheory.grsCode_mobius_eq`, `CodingTheory.grsCode_eq_grsCode_same_eval`.
* `CodingTheory.mobius_of_eq_grsCode`, `CodingTheory.eq_grsCode_iff_mobius`,
  `CodingTheory.isMobiusEquivalent_of_eq_grsCode`.
* `CodingTheory.isMobiusEquivalent_zmod_seven`, `CodingTheory.not_affine_zmod_seven`,
  `CodingTheory.grsCode_mobius_zmod_seven`, `CodingTheory.finrank_reedSolomonCode_zmod_seven`,
  `CodingTheory.sharpness_card_add_one_zmod_five`, `CodingTheory.sharpness_dim_one_zmod_five`.
-/

public section

noncomputable section

open Polynomial

namespace CodingTheory

open TauCeti

/-! ### Möbius equivalence of evaluation maps and 3-point rigidity -/

section MobiusEquiv

variable {F ι : Type*} [Field F]

/-- Two evaluation maps `α, α' : ι → F` are **Möbius equivalent** if there exist `a, b, c, d : F`
with `a * d - b * c ≠ 0` such that `c * α i + d ≠ 0` and
`α' i = (a * α i + b) / (c * α i + d)` for every `i : ι`. -/
def IsMobiusEquivalent (α α' : ι → F) : Prop :=
  ∃ a b c d : F, a * d - b * c ≠ 0 ∧
    ∀ i : ι, c * α i + d ≠ 0 ∧ α' i = (a * α i + b) / (c * α i + d)

/-- Defining existential characterization of `IsMobiusEquivalent`. -/
theorem isMobiusEquivalent_def (α α' : ι → F) :
    IsMobiusEquivalent α α' ↔
      ∃ a b c d : F, a * d - b * c ≠ 0 ∧
        ∀ i : ι, c * α i + d ≠ 0 ∧ α' i = (a * α i + b) / (c * α i + d) :=
  Iff.rfl

/-- Möbius equivalence of evaluation maps is reflexive. -/
@[simp]
theorem IsMobiusEquivalent.refl (α : ι → F) : IsMobiusEquivalent α α :=
  ⟨1, 0, 0, 1, by simp, fun i ↦ ⟨by simp, by simp⟩⟩

private theorem mobius_inv_den_eq {a b c d x y : F}
    (hden : c * x + d ≠ 0) (hy : y = (a * x + b) / (c * x + d)) :
    (-c) * y + a = (a * d - b * c) / (c * x + d) := by
  refine eq_div_of_mul_eq hden ?_
  rw [hy]
  have h1 : (a * x + b) / (c * x + d) * (c * x + d) = a * x + b := div_mul_cancel₀ _ hden
  calc
    ((-c) * ((a * x + b) / (c * x + d)) + a) * (c * x + d)
      = (-c) * ((a * x + b) / (c * x + d) * (c * x + d)) + a * (c * x + d) := by ring
    _ = (-c) * (a * x + b) + a * (c * x + d) := by rw [h1]
    _ = a * d - b * c := by ring

private theorem mobius_inv_val {a b c d x y : F}
    (hdet : a * d - b * c ≠ 0) (hden : c * x + d ≠ 0) (hy : y = (a * x + b) / (c * x + d)) :
    (-c) * y + a ≠ 0 ∧ x = (d * y + -b) / ((-c) * y + a) := by
  have heq := mobius_inv_den_eq hden hy
  have hden' : (-c) * y + a ≠ 0 := heq ▸ div_ne_zero hdet hden
  refine ⟨hden', eq_div_of_mul_eq hden' (mul_right_cancel₀ hden ?_)⟩
  have h1 : y * (c * x + d) = a * x + b := hy ▸ div_mul_cancel₀ _ hden
  calc
    x * ((-c) * y + a) * (c * x + d)
      = x * ((-c) * (y * (c * x + d)) + a * (c * x + d)) := by ring
    _ = x * ((-c) * (a * x + b) + a * (c * x + d)) := by rw [h1]
    _ = d * (a * x + b) + (-b) * (c * x + d) := by ring
    _ = d * (y * (c * x + d)) + (-b) * (c * x + d) := by rw [h1]
    _ = (d * y + -b) * (c * x + d) := by ring

/-- Möbius equivalence of evaluation maps is symmetric. -/
theorem IsMobiusEquivalent.symm {α α' : ι → F} (h : IsMobiusEquivalent α α') :
    IsMobiusEquivalent α' α := by
  obtain ⟨a, b, c, d, hdet, hmap⟩ := h
  exact ⟨d, -b, -c, a, by convert hdet using 1; ring,
    fun i ↦ mobius_inv_val hdet (hmap i).1 (hmap i).2⟩

/-- Möbius equivalence of evaluation maps is transitive. -/
theorem IsMobiusEquivalent.trans {α β γ : ι → F}
    (h₁ : IsMobiusEquivalent α β) (h₂ : IsMobiusEquivalent β γ) :
    IsMobiusEquivalent α γ := by
  obtain ⟨a₁, b₁, c₁, d₁, hdet₁, hm₁⟩ := h₁
  obtain ⟨a₂, b₂, c₂, d₂, hdet₂, hm₂⟩ := h₂
  refine ⟨a₂ * a₁ + b₂ * c₁, a₂ * b₁ + b₂ * d₁, c₂ * a₁ + d₂ * c₁, c₂ * b₁ + d₂ * d₁, ?_,
    fun i ↦ ?_⟩
  · have hdet : (a₂ * a₁ + b₂ * c₁) * (c₂ * b₁ + d₂ * d₁) -
        (a₂ * b₁ + b₂ * d₁) * (c₂ * a₁ + d₂ * c₁) =
        (a₂ * d₂ - b₂ * c₂) * (a₁ * d₁ - b₁ * c₁) := by ring
    exact hdet ▸ mul_ne_zero hdet₂ hdet₁
  · obtain ⟨hden₁, hval₁⟩ := hm₁ i
    obtain ⟨hden₂, hval₂⟩ := hm₂ i
    have h1 : β i * (c₁ * α i + d₁) = a₁ * α i + b₁ := hval₁ ▸ div_mul_cancel₀ _ hden₁
    have hden_eq : (c₂ * a₁ + d₂ * c₁) * α i + (c₂ * b₁ + d₂ * d₁) =
        (c₂ * β i + d₂) * (c₁ * α i + d₁) := by
      calc
        (c₂ * a₁ + d₂ * c₁) * α i + (c₂ * b₁ + d₂ * d₁)
          = c₂ * (a₁ * α i + b₁) + d₂ * (c₁ * α i + d₁) := by ring
        _ = (c₂ * β i + d₂) * (c₁ * α i + d₁) := by rw [← h1]; ring
    have hnum_eq : (a₂ * a₁ + b₂ * c₁) * α i + (a₂ * b₁ + b₂ * d₁) =
        (a₂ * β i + b₂) * (c₁ * α i + d₁) := by
      calc
        (a₂ * a₁ + b₂ * c₁) * α i + (a₂ * b₁ + b₂ * d₁)
          = a₂ * (a₁ * α i + b₁) + b₂ * (c₁ * α i + d₁) := by ring
        _ = (a₂ * β i + b₂) * (c₁ * α i + d₁) := by rw [← h1]; ring
    have hden : (c₂ * a₁ + d₂ * c₁) * α i + (c₂ * b₁ + d₂ * d₁) ≠ 0 :=
      hden_eq ▸ mul_ne_zero hden₂ hden₁
    exact ⟨hden, by rw [hnum_eq, hden_eq, mul_div_mul_right _ _ hden₁, ← hval₂]⟩

/-- Möbius equivalence preserves injectivity of evaluation maps. -/
theorem IsMobiusEquivalent.injective {α α' : ι → F}
    (h : IsMobiusEquivalent α α') (hα : Function.Injective α) :
    Function.Injective α' := by
  obtain ⟨a, b, c, d, _, hmap⟩ := h.symm
  intro i j hij
  exact hα (by rw [(hmap i).2, (hmap j).2, hij])

/-- Two Möbius-equivalent evaluation maps are simultaneously injective or non-injective. -/
theorem IsMobiusEquivalent.injective_iff {α α' : ι → F}
    (h : IsMobiusEquivalent α α') :
    Function.Injective α ↔ Function.Injective α' :=
  ⟨h.injective, h.symm.injective⟩

/-- **3-point Möbius rigidity (proportionality on a finset)**: if two nonsingular Möbius maps
agree on at least `3` elements of `F`, their parameter vectors `(a, b, c, d)` are proportional by
a nonzero scalar `μ : Fˣ`. -/
theorem mobius_proportional_of_finset {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : F}
    (hdet₁ : a₁ * d₁ - b₁ * c₁ ≠ 0) (hdet₂ : a₂ * d₂ - b₂ * c₂ ≠ 0)
    {s : Finset F} (hs : 3 ≤ s.card)
    (heq : ∀ x ∈ s, c₁ * x + d₁ ≠ 0 ∧ c₂ * x + d₂ ≠ 0 ∧
      (a₁ * x + b₁) / (c₁ * x + d₁) = (a₂ * x + b₂) / (c₂ * x + d₂)) :
    ∃ μ : Fˣ, a₂ = (μ : F) * a₁ ∧ b₂ = (μ : F) * b₁ ∧
      c₂ = (μ : F) * c₁ ∧ d₂ = (μ : F) * d₁ := by
  let A : F := d₁ * a₂ - b₁ * c₂
  let B : F := d₁ * b₂ - b₁ * d₂
  let C : F := a₁ * c₂ - c₁ * a₂
  let D : F := a₁ * d₂ - c₁ * b₂
  let P : F[X] := Polynomial.C C * Polynomial.X ^ 2 +
    Polynomial.C (D - A) * Polynomial.X + Polynomial.C (-B)
  have hP_eval : ∀ x : F,
      P.eval x = (a₁ * x + b₁) * (c₂ * x + d₂) - (a₂ * x + b₂) * (c₁ * x + d₁) := by
    intro x
    simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    dsimp [A, B, C, D]; ring
  have hP_deg : P.degree < (s.card : WithBot ℕ) := by
    have h2 : (Polynomial.C C * Polynomial.X ^ 2).degree ≤ ((2 : ℕ) : WithBot ℕ) :=
      (Polynomial.degree_mul_le _ _).trans ((add_le_add Polynomial.degree_C_le
        (by rw [Polynomial.degree_X_pow])).trans_eq (zero_add _))
    have h1 : (Polynomial.C (D - A) * Polynomial.X).degree ≤ ((2 : ℕ) : WithBot ℕ) :=
      (Polynomial.degree_mul_le _ _).trans ((add_le_add Polynomial.degree_C_le
        Polynomial.degree_X_le).trans (by simp))
    have h0 : (Polynomial.C (-B)).degree ≤ ((2 : ℕ) : WithBot ℕ) :=
      Polynomial.degree_C_le.trans (by simp)
    exact ((Polynomial.degree_add_le _ _).trans (max_le ((Polynomial.degree_add_le _ _).trans
      (max_le h2 h1)) h0)).trans_lt (Nat.cast_lt.mpr (by omega))
  have hP_roots : ∀ x ∈ s, P.eval (id x) = 0 := fun x hx ↦ by
    obtain ⟨hd₁, hd₂, hxy⟩ := heq x hx
    rw [id_eq, hP_eval, sub_eq_zero]
    exact (div_eq_div_iff hd₁ hd₂).mp hxy
  have hP0 : P = 0 := Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero s
    Function.injective_id.injOn hP_deg hP_roots
  have hC : C = 0 := by
    simpa [P, Polynomial.coeff_X_pow, Polynomial.coeff_X] using
      congrArg (fun p : F[X] ↦ p.coeff 2) hP0
  have hDA : D = A := sub_eq_zero.mp (by
    simpa [P, Polynomial.coeff_X_pow, Polynomial.coeff_X] using
      congrArg (fun p : F[X] ↦ p.coeff 1) hP0)
  have hB : B = 0 := neg_eq_zero.mp (by
    simpa [P, Polynomial.coeff_X_pow, Polynomial.coeff_X] using
      congrArg (fun p : F[X] ↦ p.coeff 0) hP0)
  have hdet_prod : A * D - B * C = (a₁ * d₁ - b₁ * c₁) * (a₂ * d₂ - b₂ * c₂) := by
    dsimp [A, B, C, D]; ring
  have hAA : A * A ≠ 0 := by
    have hne : A * D - B * C ≠ 0 := hdet_prod.symm ▸ mul_ne_zero hdet₁ hdet₂
    simpa [hDA, hB, hC] using hne
  refine ⟨Units.mk0 (A / (a₁ * d₁ - b₁ * c₁))
    (div_ne_zero (left_ne_zero_of_mul hAA) hdet₁), ?_, ?_, ?_, ?_⟩
  · simp only [Units.val_mk0, div_mul_eq_mul_div, eq_div_iff hdet₁]
    have hrel : a₁ * A + b₁ * C = (a₁ * d₁ - b₁ * c₁) * a₂ := by dsimp [A, C]; ring
    rw [hC, mul_zero, add_zero] at hrel; rw [mul_comm A a₁, hrel, mul_comm]
  · simp only [Units.val_mk0, div_mul_eq_mul_div, eq_div_iff hdet₁]
    have hrel : a₁ * B + b₁ * D = (a₁ * d₁ - b₁ * c₁) * b₂ := by dsimp [B, D]; ring
    rw [hB, hDA, mul_zero, zero_add] at hrel; rw [mul_comm A b₁, hrel, mul_comm]
  · simp only [Units.val_mk0, div_mul_eq_mul_div, eq_div_iff hdet₁]
    have hrel : c₁ * A + d₁ * C = (a₁ * d₁ - b₁ * c₁) * c₂ := by dsimp [A, C]; ring
    rw [hC, mul_zero, add_zero] at hrel; rw [mul_comm A c₁, hrel, mul_comm]
  · simp only [Units.val_mk0, div_mul_eq_mul_div, eq_div_iff hdet₁]
    have hrel : c₁ * B + d₁ * D = (a₁ * d₁ - b₁ * c₁) * d₂ := by dsimp [B, D]; ring
    rw [hB, hDA, mul_zero, zero_add] at hrel; rw [mul_comm A d₁, hrel, mul_comm]

/-- **3-point Möbius rigidity (proportionality on three distinct elements)**: if two nonsingular
Möbius maps agree on three distinct field elements `x₁, x₂, x₃ : F`, their parameter vectors
`(a, b, c, d)` are proportional by a nonzero scalar `μ : Fˣ`. -/
theorem mobius_proportional_of_three_eq {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : F}
    (hdet₁ : a₁ * d₁ - b₁ * c₁ ≠ 0) (hdet₂ : a₂ * d₂ - b₂ * c₂ ≠ 0)
    {x₁ x₂ x₃ : F} (h₁₂ : x₁ ≠ x₂) (h₁₃ : x₁ ≠ x₃) (h₂₃ : x₂ ≠ x₃)
    (heq : ∀ x, (x = x₁ ∨ x = x₂ ∨ x = x₃) →
      c₁ * x + d₁ ≠ 0 ∧ c₂ * x + d₂ ≠ 0 ∧
        (a₁ * x + b₁) / (c₁ * x + d₁) = (a₂ * x + b₂) / (c₂ * x + d₂)) :
    ∃ μ : Fˣ, a₂ = (μ : F) * a₁ ∧ b₂ = (μ : F) * b₁ ∧
      c₂ = (μ : F) * c₁ ∧ d₂ = (μ : F) * d₁ := by
  classical
  let s : Finset F := {x₁, x₂, x₃}
  have hs : 3 ≤ s.card := by
    have hx₂ : x₂ ∉ ({x₃} : Finset F) := by simp [h₂₃]
    have hx₁ : x₁ ∉ ({x₂, x₃} : Finset F) := by simp [h₁₂, h₁₃]
    dsimp [s]
    rw [Finset.card_insert_of_notMem hx₁, Finset.card_insert_of_notMem hx₂,
      Finset.card_singleton]
  refine mobius_proportional_of_finset hdet₁ hdet₂ hs fun x hx ↦ heq x ?_
  simpa [s] using hx

private theorem mobius_eq_of_proportional {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : F} {μ : Fˣ}
    (ha : a₂ = (μ : F) * a₁) (hb : b₂ = (μ : F) * b₁)
    (hc : c₂ = (μ : F) * c₁) (hd : d₂ = (μ : F) * d₁) (x : F) :
    (c₁ * x + d₁ ≠ 0 ↔ c₂ * x + d₂ ≠ 0) ∧
      (c₁ * x + d₁ ≠ 0 →
        (a₁ * x + b₁) / (c₁ * x + d₁) = (a₂ * x + b₂) / (c₂ * x + d₂)) := by
  have hden : c₂ * x + d₂ = (μ : F) * (c₁ * x + d₁) := by rw [hc, hd]; ring
  have hnum : a₂ * x + b₂ = (μ : F) * (a₁ * x + b₁) := by rw [ha, hb]; ring
  refine ⟨by rw [hden]; simp [Units.ne_zero], fun _ ↦ ?_⟩
  rw [hnum, hden, mul_div_mul_left _ _ μ.ne_zero]

/-- **3-point Möbius rigidity (global agreement on a finset)**: two nonsingular Möbius maps that
agree on at least `3` points have the same domain of definition and agree at every `x : F` where
their denominators do not vanish. -/
theorem mobius_eq_of_finset {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : F}
    (hdet₁ : a₁ * d₁ - b₁ * c₁ ≠ 0) (hdet₂ : a₂ * d₂ - b₂ * c₂ ≠ 0)
    {s : Finset F} (hs : 3 ≤ s.card)
    (heq : ∀ x ∈ s, c₁ * x + d₁ ≠ 0 ∧ c₂ * x + d₂ ≠ 0 ∧
      (a₁ * x + b₁) / (c₁ * x + d₁) = (a₂ * x + b₂) / (c₂ * x + d₂))
    (x : F) :
    (c₁ * x + d₁ ≠ 0 ↔ c₂ * x + d₂ ≠ 0) ∧
      (c₁ * x + d₁ ≠ 0 →
        (a₁ * x + b₁) / (c₁ * x + d₁) = (a₂ * x + b₂) / (c₂ * x + d₂)) := by
  obtain ⟨μ, ha, hb, hc, hd⟩ := mobius_proportional_of_finset hdet₁ hdet₂ hs heq
  exact mobius_eq_of_proportional ha hb hc hd x

/-- **3-point Möbius rigidity (global agreement from three distinct points)**: two nonsingular
Möbius maps agreeing on three distinct elements `x₁, x₂, x₃ : F` have the same domain of
definition and agree everywhere their denominators are nonzero. -/
theorem mobius_eq_of_three_eq {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : F}
    (hdet₁ : a₁ * d₁ - b₁ * c₁ ≠ 0) (hdet₂ : a₂ * d₂ - b₂ * c₂ ≠ 0)
    {x₁ x₂ x₃ : F} (h₁₂ : x₁ ≠ x₂) (h₁₃ : x₁ ≠ x₃) (h₂₃ : x₂ ≠ x₃)
    (heq : ∀ x, (x = x₁ ∨ x = x₂ ∨ x = x₃) →
      c₁ * x + d₁ ≠ 0 ∧ c₂ * x + d₂ ≠ 0 ∧
        (a₁ * x + b₁) / (c₁ * x + d₁) = (a₂ * x + b₂) / (c₂ * x + d₂))
    (x : F) :
    (c₁ * x + d₁ ≠ 0 ↔ c₂ * x + d₂ ≠ 0) ∧
      (c₁ * x + d₁ ≠ 0 →
        (a₁ * x + b₁) / (c₁ * x + d₁) = (a₂ * x + b₂) / (c₂ * x + d₂)) := by
  obtain ⟨μ, ha, hb, hc, hd⟩ := mobius_proportional_of_three_eq hdet₁ hdet₂ h₁₂ h₁₃ h₂₃ heq
  exact mobius_eq_of_proportional ha hb hc hd x

end MobiusEquiv

/-! ### Möbius invariance and multiplier uniqueness for GRS codes -/

section InvarianceAndUniqueness

variable {F ι : Type*} [Field F]

private theorem degree_linear_le_one (u v : F) :
    (Polynomial.C u * Polynomial.X + Polynomial.C v).degree ≤ (1 : WithBot ℕ) := by
  refine (Polynomial.degree_add_le _ _).trans (max_le ?_ ?_)
  · refine (Polynomial.degree_mul_le _ _).trans ?_
    exact (add_le_add Polynomial.degree_C_le Polynomial.degree_X_le).trans_eq (zero_add _)
  · exact Polynomial.degree_C_le.trans (WithBot.coe_le_coe.mpr (Nat.zero_le 1))

private theorem grsCode_mobius_le {α α' : ι → F} {v v' : ι → Fˣ} {m : ℕ} (hm : 1 ≤ m)
    {a b c d : F} (lam : Fˣ) (hden : ∀ i : ι, c * α i + d ≠ 0)
    (hα : ∀ i : ι, α' i = (a * α i + b) / (c * α i + d))
    (hv : ∀ i : ι, (v' i : F) = (lam : F) * (v i : F) * (c * α i + d) ^ (m - 1)) :
    grsCode α' v' m ≤ grsCode α v m := by
  intro x hx
  obtain ⟨g, hg, hgx⟩ := mem_grsCode.mp hx
  rw [mem_grsCode]
  let L₁ : F[X] := Polynomial.C a * Polynomial.X + Polynomial.C b
  let L₂ : F[X] := Polynomial.C c * Polynomial.X + Polynomial.C d
  let Φ : F[X] := (lam : F) • ∑ r ∈ Finset.range m,
    Polynomial.C (g.coeff r) * L₁ ^ r * L₂ ^ (m - 1 - r)
  have hΦ_mem : Φ ∈ Polynomial.degreeLT F m := by
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun r hr ↦ ?_)
    rw [Finset.mem_range] at hr
    rw [Polynomial.mem_degreeLT]
    have hL₁ : (L₁ ^ r).degree ≤ (r : WithBot ℕ) := by
      refine (Polynomial.degree_pow_le L₁ r).trans ?_
      have h1 : r • (L₁.degree) ≤ r • (1 : WithBot ℕ) :=
        nsmul_le_nsmul_right (degree_linear_le_one a b) r
      simpa [WithBot.coe_nsmul] using h1
    have hL₂ : (L₂ ^ (m - 1 - r)).degree ≤ ((m - 1 - r : ℕ) : WithBot ℕ) := by
      refine (Polynomial.degree_pow_le L₂ (m - 1 - r)).trans ?_
      have h1 : (m - 1 - r) • (L₂.degree) ≤ (m - 1 - r) • (1 : WithBot ℕ) :=
        nsmul_le_nsmul_right (degree_linear_le_one c d) (m - 1 - r)
      simpa [WithBot.coe_nsmul] using h1
    have hterm : (Polynomial.C (g.coeff r) * L₁ ^ r * L₂ ^ (m - 1 - r)).degree ≤
        ((m - 1 : ℕ) : WithBot ℕ) := by
      refine (Polynomial.degree_mul_le _ _).trans ?_
      refine (add_le_add ((Polynomial.degree_mul_le _ _).trans
        (add_le_add Polynomial.degree_C_le hL₁)) hL₂).trans_eq ?_
      rw [zero_add, ← Nat.cast_add, Nat.add_sub_cancel' (by omega)]
    exact hterm.trans_lt (Nat.cast_lt.mpr (by omega))
  refine ⟨Φ, hΦ_mem, fun i ↦ ?_⟩
  rw [← hgx i, hv i]
  have hg_nat : g.natDegree < m := by
    by_cases hg0 : g = 0
    · rw [hg0, Polynomial.natDegree_zero]
      exact hm
    · exact (Polynomial.natDegree_lt_iff_degree_lt hg0).mpr (Polynomial.mem_degreeLT.mp hg)
  have hevΦ : Φ.eval (α i) = (lam : F) * ∑ r ∈ Finset.range m,
      g.coeff r * (a * α i + b) ^ r * (c * α i + d) ^ (m - 1 - r) := by
    dsimp [Φ, L₁, L₂]
    rw [Polynomial.eval_smul, smul_eq_mul, ← Polynomial.coe_evalRingHom, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp
  have hterm_eval : ∀ r ∈ Finset.range m,
      g.coeff r * (a * α i + b) ^ r * (c * α i + d) ^ (m - 1 - r) =
        (g.coeff r * α' i ^ r) * (c * α i + d) ^ (m - 1) := by
    intro r hr
    rw [Finset.mem_range] at hr
    have hnum : a * α i + b = α' i * (c * α i + d) := by
      rw [hα i, div_mul_cancel₀ _ (hden i)]
    rw [hnum, mul_pow]
    have hpow : (c * α i + d) ^ r * (c * α i + d) ^ (m - 1 - r) =
        (c * α i + d) ^ (m - 1) := by
      rw [← pow_add]
      congr 1
      omega
    calc
      g.coeff r * (α' i ^ r * (c * α i + d) ^ r) * (c * α i + d) ^ (m - 1 - r)
        = (g.coeff r * α' i ^ r) * ((c * α i + d) ^ r * (c * α i + d) ^ (m - 1 - r)) := by
            ring
      _ = (g.coeff r * α' i ^ r) * (c * α i + d) ^ (m - 1) := by rw [hpow]
  have hsum : ∑ r ∈ Finset.range m,
      g.coeff r * (a * α i + b) ^ r * (c * α i + d) ^ (m - 1 - r) =
        g.eval (α' i) * (c * α i + d) ^ (m - 1) := by
    rw [Finset.sum_congr rfl hterm_eval, ← Finset.sum_mul,
      ← Polynomial.eval_eq_sum_range' hg_nat]
  rw [hevΦ, hsum]
  ring

/-- **Möbius invariance of Generalized Reed–Solomon codes**: for `1 ≤ m`, applying a nonsingular
Möbius transformation `α' i = (a * α i + b) / (c * α i + d)` together with column multiplier
rescaling `(v' i : F) = (lam : F) * (v i : F) * (c * α i + d) ^ (m - 1)` leaves the GRS code
unchanged: `grsCode α' v' m = grsCode α v m`. -/
theorem grsCode_mobius_eq {α α' : ι → F} {v v' : ι → Fˣ} {m : ℕ} (hm : 1 ≤ m)
    {a b c d : F} (hdet : a * d - b * c ≠ 0) (lam : Fˣ)
    (hden : ∀ i : ι, c * α i + d ≠ 0)
    (hα : ∀ i : ι, α' i = (a * α i + b) / (c * α i + d))
    (hv : ∀ i : ι, (v' i : F) = (lam : F) * (v i : F) * (c * α i + d) ^ (m - 1)) :
    grsCode α' v' m = grsCode α v m := by
  refine le_antisymm (grsCode_mobius_le hm lam hden hα hv) ?_
  have hinv := fun i ↦ mobius_inv_val hdet (hden i) (hα i)
  let Δ : Fˣ := Units.mk0 (a * d - b * c) hdet
  let lam' : Fˣ := lam⁻¹ * (Δ⁻¹) ^ (m - 1)
  have hv' : ∀ i : ι, (v i : F) = (lam' : F) * (v' i : F) * ((-c) * α' i + a) ^ (m - 1) := by
    intro i
    rw [hv i, mobius_inv_den_eq (hden i) (hα i), div_pow]
    have hΔ : (↑(Δ⁻¹) : F) * (a * d - b * c) = 1 := Units.inv_mul Δ
    have hpow_Δ : (↑(Δ⁻¹) : F) ^ (m - 1) * (a * d - b * c) ^ (m - 1) = 1 := by
      rw [← mul_pow, hΔ, one_pow]
    have hpow_den : (c * α i + d) ^ (m - 1) ≠ 0 := pow_ne_zero _ (hden i)
    simp only [lam', Units.val_mul, Units.val_pow_eq_pow_val]
    calc
      (v i : F) = (((lam⁻¹ : Fˣ) : F) * (lam : F)) *
          ((↑(Δ⁻¹) : F) ^ (m - 1) * (a * d - b * c) ^ (m - 1)) * (v i : F) := by
        rw [Units.inv_mul lam, hpow_Δ, one_mul, one_mul]
      _ = ((lam⁻¹ : Fˣ) : F) * (↑(Δ⁻¹) : F) ^ (m - 1) *
            ((lam : F) * (v i : F) * (c * α i + d) ^ (m - 1)) *
            ((a * d - b * c) ^ (m - 1) / (c * α i + d) ^ (m - 1)) := by
          field_simp [hpow_den]
  exact grsCode_mobius_le hm lam' (fun i ↦ (hinv i).1) (fun i ↦ (hinv i).2) hv'

/-- **Multiplier uniqueness for equal GRS codes with the same evaluation map**: if `α : ι → F` is
injective, `1 ≤ m`, `m + 1 ≤ Fintype.card ι`, and `grsCode α v' m = grsCode α v m`, then `v'`
differs from `v` by a single global unit `lam : Fˣ`. -/
theorem grsCode_eq_grsCode_same_eval [Fintype ι] {α : ι → F} (hα : Function.Injective α)
    {v v' : ι → Fˣ} {m : ℕ} (hm : 1 ≤ m) (hmn : m + 1 ≤ Fintype.card ι)
    (heq : grsCode α v' m = grsCode α v m) :
    ∃ lam : Fˣ, ∀ i : ι, v' i = lam * v i := by
  have hv'_mem : (fun i ↦ (v' i : F)) ∈ grsCode α v m := by
    rw [← heq, mem_grsCode]
    refine ⟨1, ?_, fun i ↦ by simp⟩
    rw [Polynomial.mem_degreeLT, Polynomial.degree_one]
    exact Nat.cast_pos.mpr hm
  obtain ⟨g, hg_deg, hg_eval⟩ := mem_grsCode.mp hv'_mem
  have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨i₀⟩ := hne
  have hg0 : g ≠ 0 := by
    intro hg_zero
    have h0 := hg_eval i₀
    simp only [hg_zero, Polynomial.eval_zero, mul_zero] at h0
    exact (v' i₀).ne_zero h0.symm
  have hgd_lt : g.natDegree < m :=
    (Polynomial.natDegree_lt_iff_degree_lt hg0).mpr (Polynomial.mem_degreeLT.mp hg_deg)
  have hgd0 : g.natDegree = 0 := by
    by_contra hpos
    have hgd1 : 1 ≤ g.natDegree := Nat.one_le_iff_ne_zero.mpr hpos
    let r : ℕ := m - g.natDegree
    have hr_lt : r < m := by omega
    let f : F[X] := Polynomial.X ^ r
    have hf_deg : f ∈ Polynomial.degreeLT F m := by
      rw [Polynomial.mem_degreeLT, Polynomial.degree_X_pow]
      exact Nat.cast_lt.mpr hr_lt
    have hfv'_mem : (fun i ↦ (v' i : F) * f.eval (α i)) ∈ grsCode α v m := by
      rw [← heq, mem_grsCode]
      exact ⟨f, hf_deg, fun _ ↦ rfl⟩
    obtain ⟨q, hq_deg, hq_eval⟩ := mem_grsCode.mp hfv'_mem
    have hdiff_eval : ∀ i ∈ (Finset.univ : Finset ι), (q - f * g).eval (α i) = 0 := by
      intro i _
      rw [Polynomial.eval_sub, Polynomial.eval_mul, sub_eq_zero]
      have h1 : (v i : F) * q.eval (α i) = (v' i : F) * f.eval (α i) := hq_eval i
      have h2 : (v i : F) * (f.eval (α i) * g.eval (α i)) =
          (v' i : F) * f.eval (α i) := by
        rw [← hg_eval i]
        ring
      exact mul_left_cancel₀ (v i).ne_zero (h1.trans h2.symm)
    have hfg_ne : f * g ≠ 0 := mul_ne_zero (pow_ne_zero r Polynomial.X_ne_zero) hg0
    have hfg_nat : (f * g).natDegree = m := by
      rw [Polynomial.natDegree_mul (pow_ne_zero r Polynomial.X_ne_zero) hg0,
        Polynomial.natDegree_X_pow]
      omega
    have hdiff_deg : (q - f * g).degree < ↑(Finset.univ : Finset ι).card := by
      rw [Finset.card_univ]
      refine (Polynomial.degree_sub_le _ _).trans_lt (max_lt ?_ ?_)
      · exact (Polynomial.mem_degreeLT.mp hq_deg).trans_le (Nat.cast_le.mpr (by omega))
      · rw [Polynomial.degree_eq_natDegree hfg_ne, hfg_nat]
        exact Nat.cast_lt.mpr (by omega)
    have hq_eq : q = f * g := sub_eq_zero.mp
      (Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero Finset.univ hα.injOn
        hdiff_deg hdiff_eval)
    have hq_nat : q.natDegree < m :=
      (Polynomial.natDegree_lt_iff_degree_lt (hq_eq ▸ hfg_ne)).mpr
        (Polynomial.mem_degreeLT.mp hq_deg)
    rw [hq_eq, hfg_nat] at hq_nat
    exact Nat.lt_irrefl m hq_nat
  obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hgd0
  have hc0 : c ≠ 0 := by
    intro h0
    apply hg0
    rw [← hc, h0, map_zero]
  refine ⟨Units.mk0 c hc0, fun i ↦ Units.ext ?_⟩
  have hev := hg_eval i
  rw [← hc, Polynomial.eval_C] at hev
  simpa [Units.val_mk0, mul_comm] using hev.symm

end InvarianceAndUniqueness

/-! ### The Sidelnikov–Shestakov characterization theorem -/

section SidelnikovShestakovTheorem

variable {F ι : Type*} [Field F]

private theorem mobius_of_grsCode_two_le [Fintype ι] {β β' : ι → F}
    (hβ : Function.Injective β) (w w' : ι → Fˣ) (hcard : 2 ≤ Fintype.card ι)
    (hle : grsCode β w 2 ≤ grsCode β' w' 2) :
    ∃ a b c d : F, a * d - b * c ≠ 0 ∧
      ∀ j : ι, c * β j + d ≠ 0 ∧ β' j = (a * β j + b) / (c * β j + d) := by
  have h1_mem : (1 : F[X]) ∈ Polynomial.degreeLT F 2 := by
    rw [Polynomial.mem_degreeLT, Polynomial.degree_one]; exact Nat.cast_pos.mpr (by omega)
  have hX_mem : (Polynomial.X : F[X]) ∈ Polynomial.degreeLT F 2 := by
    rw [Polynomial.mem_degreeLT, Polynomial.degree_X]; exact WithBot.coe_lt_coe.mpr (by omega)
  obtain ⟨p₀, hp₀_deg, hp₀_eval⟩ :=
    mem_grsCode.mp (hle (x := fun j ↦ (w j : F)) (mem_grsCode.mpr ⟨1, h1_mem, fun j ↦ by simp⟩))
  obtain ⟨p₁, hp₁_deg, hp₁_eval⟩ :=
    mem_grsCode.mp (hle (x := fun j ↦ (w j : F) * β j)
      (mem_grsCode.mpr ⟨Polynomial.X, hX_mem, fun j ↦ by simp⟩))
  have hdeg2 : ∀ p : F[X], p ∈ Polynomial.degreeLT F 2 →
      ∀ x : F, p.eval x = p.coeff 1 * x + p.coeff 0 := by
    intro p hp x
    have hnat : p.natDegree < 2 := by
      by_cases h0 : p = 0
      · simp [h0]
      · exact (Polynomial.natDegree_lt_iff_degree_lt h0).mpr (Polynomial.mem_degreeLT.mp hp)
    simpa [Finset.sum_range_succ, mul_comm, add_comm] using
      congrArg (Polynomial.eval x) (Polynomial.as_sum_range' p 2 hnat)
  let c₀ : F := p₀.coeff 1; let d₀ : F := p₀.coeff 0
  let a₀ : F := p₁.coeff 1; let b₀ : F := p₁.coeff 0
  have heq0 : ∀ j : ι, (w' j : F) * (c₀ * β' j + d₀) = (w j : F) := fun j ↦ by
    simpa [hdeg2 p₀ hp₀_deg] using hp₀_eval j
  have heq1 : ∀ j : ι, (w' j : F) * (a₀ * β' j + b₀) = (w j : F) * β j := fun j ↦ by
    simpa [hdeg2 p₁ hp₁_deg] using hp₁_eval j
  obtain ⟨j₁, j₂, hj₁₂⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card ι)
  have hden₀_j₁ : c₀ * β' j₁ + d₀ ≠ 0 := fun h0 ↦ by
    have h := heq0 j₁; rw [h0, mul_zero] at h; exact (w j₁).ne_zero h.symm
  have hdet0 : a₀ * d₀ - b₀ * c₀ ≠ 0 := by
    intro hdet
    have hprop : ∃ r : F, ∀ j : ι, a₀ * β' j + b₀ = r * (c₀ * β' j + d₀) := by
      by_cases hc : c₀ = 0
      · have hd : d₀ ≠ 0 := fun hd ↦ by simp [hc, hd] at hden₀_j₁
        have ha : a₀ = 0 := by
          rw [hc, mul_zero, sub_zero] at hdet; exact (mul_eq_zero.mp hdet).resolve_right hd
        exact ⟨b₀ / d₀, fun j ↦ by rw [hc, ha]; simp [div_mul_cancel₀ _ hd]⟩
      · refine ⟨a₀ / c₀, fun j ↦ ?_⟩
        have hb : b₀ = (a₀ / c₀) * d₀ := by
          have : b₀ * c₀ = a₀ * d₀ := (sub_eq_zero.mp hdet).symm
          rw [← mul_div_cancel_right₀ b₀ hc, this, div_mul_eq_mul_div]
        calc
          a₀ * β' j + b₀ = ((a₀ / c₀) * c₀) * β' j + (a₀ / c₀) * d₀ := by
            rw [div_mul_cancel₀ _ hc, hb]
          _ = (a₀ / c₀) * (c₀ * β' j + d₀) := by ring
    obtain ⟨r, hr⟩ := hprop
    have hβ_const : ∀ j : ι, β j = r := fun j ↦ by
      have h1 := heq1 j; rw [hr j] at h1
      have h2 : (w' j : F) * (r * (c₀ * β' j + d₀)) = (w j : F) * r := by
        calc
          (w' j : F) * (r * (c₀ * β' j + d₀)) = r * ((w' j : F) * (c₀ * β' j + d₀)) := by
            ring
          _ = (w j : F) * r := by rw [heq0 j, mul_comm]
      exact mul_left_cancel₀ (w j).ne_zero (h1.symm.trans h2)
    exact hj₁₂ (hβ ((hβ_const j₁).trans (hβ_const j₂).symm))
  refine ⟨d₀, -b₀, -c₀, a₀, by convert hdet0 using 1; ring, fun j ↦ ?_⟩
  have hrel : ((-c₀) * β j + a₀) * β' j = d₀ * β j + -b₀ := by
    have hw : (w' j : F) * ((c₀ * β' j + d₀) * β j) = (w' j : F) * (a₀ * β' j + b₀) := by
      calc
        (w' j : F) * ((c₀ * β' j + d₀) * β j) = ((w' j : F) * (c₀ * β' j + d₀)) * β j := by
          ring
        _ = (w' j : F) * (a₀ * β' j + b₀) := by rw [heq0 j, ← heq1 j]
    have hcross := mul_left_cancel₀ (w' j).ne_zero hw
    calc
      ((-c₀) * β j + a₀) * β' j = (a₀ * β' j + b₀) - c₀ * β' j * β j - b₀ := by ring
      _ = (c₀ * β' j + d₀) * β j - c₀ * β' j * β j - b₀ := by rw [← hcross]
      _ = d₀ * β j + -b₀ := by ring
  have hden : (-c₀) * β j + a₀ ≠ 0 := by
    intro h0
    have hnum0 : d₀ * β j + -b₀ = 0 := by rw [← hrel, h0, zero_mul]
    have ha_eq : a₀ = c₀ * β j := by
      calc a₀ = ((-c₀) * β j + a₀) + c₀ * β j := by ring
        _ = c₀ * β j := by rw [h0, zero_add]
    have hb_eq : b₀ = d₀ * β j := by
      calc b₀ = d₀ * β j - (d₀ * β j + -b₀) := by ring
        _ = d₀ * β j := by rw [hnum0, sub_zero]
    apply hdet0; rw [ha_eq, hb_eq]; ring
  exact ⟨hden, eq_div_of_mul_eq hden (mul_comm _ _ |>.trans hrel)⟩

private theorem mobius_of_eq_grsCode_compl [Fintype ι] {α α' : ι → F}
    (hα : Function.Injective α) (hα' : Function.Injective α')
    (v v' : ι → Fˣ) {m : ℕ} (hm2 : 2 ≤ m) (hmn : m + 2 ≤ Fintype.card ι)
    (heq : grsCode α' v' m = grsCode α v m)
    (K : Finset ι) (hK : K.card = m - 2) :
    ∃ a b c d : F, a * d - b * c ≠ 0 ∧
      ∀ i : ι, i ∉ K → c * α i + d ≠ 0 ∧ α' i = (a * α i + b) / (c * α i + d) := by
  classical
  have hshort := congrArg (fun C : LinearCode F ι ↦ shorten C {x | x ∉ K}) heq
  rw [shorten_grsCode hα' v' K m, shorten_grsCode hα v K m, show m - K.card = 2 by omega]
    at hshort
  have hcard : 2 ≤ Fintype.card ({x | x ∉ K} : Set ι) := by
    have hc : Fintype.card ({x | x ∉ K} : Set ι) = Fintype.card ι - K.card := by
      convert Fintype.card_compl_set (K : Set ι)
      exact (Fintype.card_coe K).symm
    omega
  obtain ⟨a, b, c, d, hdet, hmap⟩ := mobius_of_grsCode_two_le
    (fun j₁ j₂ h ↦ Subtype.ext (hα h)) (shortenGRSMultiplier hα v K)
    (shortenGRSMultiplier hα' v' K) hcard hshort.ge
  exact ⟨a, b, c, d, hdet, fun i hi ↦ hmap ⟨i, hi⟩⟩

/-- **Sidelnikov–Shestakov theorem (forward direction)**: over any field `F` and finite `ι`,
if two GRS codes `grsCode α' v' m` and `grsCode α v m` of dimension `2 ≤ m` and length
`m + 2 ≤ Fintype.card ι` (with `α, α'` injective) are equal, then `α'` is obtained from `α` by
a global nonsingular Möbius transformation `(a, b, c, d)` and `v'` is obtained from `v` by the
power-multiplier rescaling `(v' i : F) = (lam : F) * (v i : F) * (c * α i + d) ^ (m - 1)`. -/
theorem mobius_of_eq_grsCode [Fintype ι] {α α' : ι → F}
    (hα : Function.Injective α) (hα' : Function.Injective α')
    {v v' : ι → Fˣ} {m : ℕ} (hm2 : 2 ≤ m) (hmn : m + 2 ≤ Fintype.card ι)
    (heq : grsCode α' v' m = grsCode α v m) :
    ∃ (a b c d : F) (lam : Fˣ), a * d - b * c ≠ 0 ∧
      ∀ i : ι, c * α i + d ≠ 0 ∧
        α' i = (a * α i + b) / (c * α i + d) ∧
        (v' i : F) = (lam : F) * (v i : F) * (c * α i + d) ^ (m - 1) := by
  classical
  have hmob : ∃ a b c d : F, a * d - b * c ≠ 0 ∧
      ∀ i : ι, c * α i + d ≠ 0 ∧ α' i = (a * α i + b) / (c * α i + d) := by
    by_cases hm2' : m = 2
    · obtain ⟨a, b, c, d, hdet, hmap⟩ :=
        mobius_of_eq_grsCode_compl hα hα' v v' hm2 hmn heq ∅ (by simp [hm2'])
      exact ⟨a, b, c, d, hdet, fun i ↦ hmap i (Finset.notMem_empty i)⟩
    · obtain ⟨K, _, hK⟩ := Finset.exists_subset_card_eq
        (s := (Finset.univ : Finset ι)) (by rw [Finset.card_univ]; omega : m - 2 ≤ _)
      obtain ⟨a, b, c, d, hdet, hmap⟩ :=
        mobius_of_eq_grsCode_compl hα hα' v v' hm2 hmn heq K hK
      have hKc_card : 4 ≤ (Finset.univ \ K).card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ K),
          Finset.card_univ, hK]
        omega
      obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ \ K).card)
      have hi₀_notK : i₀ ∉ K := (Finset.mem_sdiff.mp hi₀).2
      refine ⟨a, b, c, d, hdet, fun k ↦ ?_⟩
      by_cases hk : k ∈ K
      · let K' : Finset ι := insert i₀ (K.erase k)
        have hk_notK' : k ∉ K' := by
          simp only [K', Finset.mem_insert, Finset.mem_erase, not_or, not_and]
          exact ⟨fun hki ↦ hi₀_notK (hki ▸ hk), fun hk0 _ ↦ hk0 rfl⟩
        have hK' : K'.card = m - 2 := by
          dsimp [K']
          rw [Finset.card_insert_of_notMem (fun h ↦ hi₀_notK (Finset.mem_of_mem_erase h)),
            Finset.card_erase_of_mem hk, hK]
          omega
        obtain ⟨a₁, b₁, c₁, d₁, hdet₁, hmap₁⟩ :=
          mobius_of_eq_grsCode_compl hα hα' v v' hm2 hmn heq K' hK'
        let S : Finset ι := (Finset.univ \ K).erase i₀
        have hS_img_card : 3 ≤ (S.image α).card := by
          rw [Finset.card_image_of_injective S hα]
          dsimp [S]; rw [Finset.card_erase_of_mem hi₀]; omega
        have hS_agree : ∀ x ∈ S.image α,
            c * x + d ≠ 0 ∧ c₁ * x + d₁ ≠ 0 ∧
              (a * x + b) / (c * x + d) = (a₁ * x + b₁) / (c₁ * x + d₁) := by
          intro x hx
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
          have hjK : j ∉ K := (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hj)).2
          have hjK' : j ∉ K' := by
            simp only [K', Finset.mem_insert, Finset.mem_erase, not_or, not_and]
            exact ⟨Finset.ne_of_mem_erase hj, fun _ hjk ↦ hjK hjk⟩
          exact ⟨(hmap j hjK).1, (hmap₁ j hjK').1, (hmap j hjK).2.symm.trans (hmap₁ j hjK').2⟩
        have hrig := mobius_eq_of_finset hdet hdet₁ hS_img_card hS_agree (α k)
        obtain ⟨hd₁k, hv₁k⟩ := hmap₁ k hk_notK'
        have hdk : c * α k + d ≠ 0 := hrig.1.mpr hd₁k
        exact ⟨hdk, hv₁k.trans (hrig.2 hdk).symm⟩
      · exact hmap k hk
  obtain ⟨a, b, c, d, hdet, hmap⟩ := hmob
  let w : ι → Fˣ := fun i ↦ v' i * (Units.mk0 (c * α i + d) (hmap i).1)⁻¹ ^ (m - 1)
  have hvw : ∀ i : ι, (v' i : F) = ((1 : Fˣ) : F) * (w i : F) * (c * α i + d) ^ (m - 1) := by
    intro i
    have hmul : (↑(Units.mk0 (c * α i + d) (hmap i).1)⁻¹ : F) * (c * α i + d) = 1 :=
      Units.inv_mul (Units.mk0 (c * α i + d) (hmap i).1)
    simp only [w, Units.val_one, one_mul, Units.val_mul, Units.val_pow_eq_pow_val]
    calc
      (v' i : F) = (v' i : F) * ((↑(Units.mk0 (c * α i + d) (hmap i).1)⁻¹ : F) *
          (c * α i + d)) ^ (m - 1) := by rw [hmul, one_pow, mul_one]
      _ = (v' i : F) * (↑(Units.mk0 (c * α i + d) (hmap i).1)⁻¹ : F) ^ (m - 1) *
            (c * α i + d) ^ (m - 1) := by rw [mul_pow, mul_assoc]
  have hw_eq : grsCode α w m = grsCode α v m := by
    rw [← grsCode_mobius_eq (by omega) hdet 1 (fun i ↦ (hmap i).1) (fun i ↦ (hmap i).2) hvw,
      heq]
  obtain ⟨lam, hlam⟩ :=
    grsCode_eq_grsCode_same_eval hα (by omega : 1 ≤ m) (by omega : m + 1 ≤ Fintype.card ι) hw_eq
  refine ⟨a, b, c, d, lam, hdet, fun i ↦ ⟨(hmap i).1, (hmap i).2, ?_⟩⟩
  rw [hvw i, Units.val_one, one_mul, hlam i, Units.val_mul]

/-- **Sidelnikov–Shestakov theorem (`↔` characterization)**: over any field `F` and finite `ι`,
for injective evaluation maps `α, α' : ι → F`, column multipliers `v, v' : ι → Fˣ`, `2 ≤ m`,
and `m + 2 ≤ Fintype.card ι`, `grsCode α' v' m = grsCode α v m` if and only if `α'` and `v'`
arise from `α` and `v` via a global nonsingular Möbius transformation and power-multiplier
rescaling. -/
theorem eq_grsCode_iff_mobius [Fintype ι] {α α' : ι → F}
    (hα : Function.Injective α) (hα' : Function.Injective α')
    (v v' : ι → Fˣ) {m : ℕ} (hm2 : 2 ≤ m) (hmn : m + 2 ≤ Fintype.card ι) :
    grsCode α' v' m = grsCode α v m ↔
      ∃ (a b c d : F) (lam : Fˣ), a * d - b * c ≠ 0 ∧
        ∀ i : ι, c * α i + d ≠ 0 ∧
          α' i = (a * α i + b) / (c * α i + d) ∧
          (v' i : F) = (lam : F) * (v i : F) * (c * α i + d) ^ (m - 1) := by
  constructor
  · intro heq
    exact mobius_of_eq_grsCode hα hα' hm2 hmn heq
  · rintro ⟨a, b, c, d, lam, hdet, hall⟩
    exact grsCode_mobius_eq (by omega) hdet lam (fun i ↦ (hall i).1)
      (fun i ↦ (hall i).2.1) (fun i ↦ (hall i).2.2)

/-- **Möbius equivalence corollary of Sidelnikov–Shestakov**: if `grsCode α' v' m = grsCode α v m`
with `α, α'` injective, `2 ≤ m`, and `m + 2 ≤ Fintype.card ι`, then `IsMobiusEquivalent α α'`. -/
theorem isMobiusEquivalent_of_eq_grsCode [Fintype ι] {α α' : ι → F}
    (hα : Function.Injective α) (hα' : Function.Injective α')
    {v v' : ι → Fˣ} {m : ℕ} (hm2 : 2 ≤ m) (hmn : m + 2 ≤ Fintype.card ι)
    (heq : grsCode α' v' m = grsCode α v m) :
    IsMobiusEquivalent α α' := by
  obtain ⟨a, b, c, d, _, hdet, hall⟩ := mobius_of_eq_grsCode hα hα' hm2 hmn heq
  exact ⟨a, b, c, d, hdet, fun i ↦ ⟨(hall i).1, (hall i).2.1⟩⟩

end SidelnikovShestakovTheorem

/-! ### Concrete examples and sharpness counterexamples over `ZMod 7` and `ZMod 5` -/

section ConcreteExamples

local instance instFactPrimeFiveSidelnikov : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

local instance instFactPrimeSevenSidelnikov : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Over `ZMod 7`, the evaluation maps `![0, 1, 2, 3, 4]` and `![1, 4, 5, 2, 3]` are Möbius
equivalent via the inversion-shift `x ↦ 1 / (x + 1)`. -/
theorem isMobiusEquivalent_zmod_seven :
    IsMobiusEquivalent (![0, 1, 2, 3, 4] : Fin 5 → ZMod 7) ![1, 4, 5, 2, 3] := by
  refine ⟨0, 1, 1, 1, by decide, fun i ↦ ?_⟩
  have hden : (1 : ZMod 7) * (![0, 1, 2, 3, 4] : Fin 5 → ZMod 7) i + 1 ≠ 0 := by
    fin_cases i <;> decide
  refine ⟨hden, eq_div_of_mul_eq hden ?_⟩
  fin_cases i <;> decide

/-- The Möbius equivalence in `isMobiusEquivalent_zmod_seven` is genuinely non-affine: no affine
map `x ↦ a * x + b` sends `![0, 1, 2, 3, 4]` to `![1, 4, 5, 2, 3]` over `ZMod 7`. -/
theorem not_affine_zmod_seven :
    ¬ ∃ a b : ZMod 7, ∀ i : Fin 5,
      (![1, 4, 5, 2, 3] : Fin 5 → ZMod 7) i = a * (![0, 1, 2, 3, 4] : Fin 5 → ZMod 7) i + b := by
  rintro ⟨a, b, hab⟩
  have h0 := hab 0
  have h1 := hab 1
  have h2 := hab 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
  have hb : b = 1 := by
    calc
      b = a * 0 + b := by ring
      _ = 1 := h0.symm
  have ha : a = 3 := by
    rw [hb, mul_one] at h1
    calc
      a = (a + 1) - 1 := by ring
      _ = 4 - 1 := by rw [← h1]
      _ = 3 := by decide
  subst ha hb
  revert h2
  decide

/-- For `[5, 3]` GRS codes over `ZMod 7`, transforming `reedSolomonCode ![0, 1, 2, 3, 4] 3` via
`x ↦ 1 / (x + 1)` and rescaling multipliers by `(x + 1) ^ 2` (`![1, 4, 2, 2, 4]`) preserves the
`[5, 3]` code. -/
theorem grsCode_mobius_zmod_seven :
    ∃ v' : Fin 5 → (ZMod 7)ˣ,
      (∀ i : Fin 5, (v' i : ZMod 7) = (![1, 4, 2, 2, 4] : Fin 5 → ZMod 7) i) ∧
        grsCode (![1, 4, 5, 2, 3] : Fin 5 → ZMod 7) v' 3 =
          reedSolomonCode (![0, 1, 2, 3, 4] : Fin 5 → ZMod 7) 3 := by
  let v' : Fin 5 → (ZMod 7)ˣ := fun i ↦
    Units.mk0 ((![1, 4, 2, 2, 4] : Fin 5 → ZMod 7) i) (by fin_cases i <;> decide)
  refine ⟨v', fun i ↦ rfl, ?_⟩
  rw [reedSolomonCode_def]
  refine grsCode_mobius_eq (by omega) (a := 0) (b := 1) (c := 1) (d := 1) (by decide) 1
    (fun i ↦ by fin_cases i <;> decide)
    (fun i ↦ eq_div_of_mul_eq (by fin_cases i <;> decide) (by fin_cases i <;> decide))
    fun i ↦ ?_
  fin_cases i <;> decide

/-- The `[5, 3]` Reed–Solomon code over `ZMod 7` with evaluation points `![0, 1, 2, 3, 4]` has
dimension `3`. -/
theorem finrank_reedSolomonCode_zmod_seven :
    Module.finrank (ZMod 7) (reedSolomonCode (![0, 1, 2, 3, 4] : Fin 5 → ZMod 7) 3) = 3 := by
  refine finrank_reedSolomonCode (fun i j hij ↦ ?_) (by simp)
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)

private theorem grsCode_one_eq_of_eval {F ι : Type*} [Field F]
    (α α' : ι → F) (u : ι → Fˣ) :
    grsCode α u 1 = grsCode α' u 1 := by
  have hmem : ∀ (β : ι → F) (x : ι → F),
      x ∈ grsCode β u 1 ↔ ∃ c : F, ∀ i, (u i : F) * c = x i := by
    intro β x
    rw [mem_grsCode]
    constructor
    · rintro ⟨f, hf, hfx⟩
      have hnat : f.natDegree = 0 := by
        by_cases h0 : f = 0
        · simp [h0]
        · have hlt := (Polynomial.natDegree_lt_iff_degree_lt h0).mpr
            (Polynomial.mem_degreeLT.mp hf)
          omega
      obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hnat
      exact ⟨c, fun i ↦ by simpa [← hc] using hfx i⟩
    · rintro ⟨c, hcx⟩
      exact ⟨Polynomial.C c, Polynomial.mem_degreeLT.mpr
        (Polynomial.degree_C_le.trans_lt (WithBot.coe_lt_coe.mpr Nat.zero_lt_one)),
        fun i ↦ by simpa using hcx i⟩
  ext x
  rw [hmem α x, hmem α' x]

private theorem not_isMobiusEquivalent_of_fixes_three {F ι : Type*} [Field F]
    {α α' : ι → F} (i₀ i₁ i₂ i₃ : ι)
    (h01 : α i₀ ≠ α i₁) (h02 : α i₀ ≠ α i₂) (h12 : α i₁ ≠ α i₂)
    (heq₀ : α' i₀ = α i₀) (heq₁ : α' i₁ = α i₁) (heq₂ : α' i₂ = α i₂)
    (hne₃ : α' i₃ ≠ α i₃) :
    ¬ IsMobiusEquivalent α α' := by
  rintro ⟨a, b, c, d, hdet, hmap⟩
  have hrig := mobius_eq_of_three_eq hdet (a₂ := 1) (b₂ := 0) (c₂ := 0) (d₂ := 1)
    (by simp) h01 h02 h12 ?_ (α i₃)
  · have heq3 := hrig.2 (hmap i₃).1
    rw [← (hmap i₃).2] at heq3
    simp only [one_mul, add_zero, zero_mul, zero_add, div_one] at heq3
    exact hne₃ heq3
  · rintro x (rfl | rfl | rfl)
    · exact ⟨(hmap i₀).1, by simp, by rw [← (hmap i₀).2, heq₀]; simp⟩
    · exact ⟨(hmap i₁).1, by simp, by rw [← (hmap i₁).2, heq₁]; simp⟩
    · exact ⟨(hmap i₂).1, by simp, by rw [← (hmap i₂).2, heq₂]; simp⟩

/-- Sharpness counterexample for `m + 2 ≤ Fintype.card ι`: for `[4, 3]` GRS codes over `ZMod 5`
(where `m + 1 = 4 = Fintype.card (Fin 4)`), there exist injective evaluation maps
`α = ![0, 1, 2, 3]` and `α' = ![0, 1, 2, 4]` and multipliers `v, v'` yielding the same GRS code
`grsCode α' v' 3 = grsCode α v 3` even though `¬ IsMobiusEquivalent α α'`. -/
theorem sharpness_card_add_one_zmod_five :
    ∃ (α α' : Fin 4 → ZMod 5) (v v' : Fin 4 → (ZMod 5)ˣ),
      Function.Injective α ∧ Function.Injective α' ∧
        grsCode α' v' 3 = grsCode α v 3 ∧ ¬ IsMobiusEquivalent α α' := by
  let α : Fin 4 → ZMod 5 := ![0, 1, 2, 3]
  let α' : Fin 4 → ZMod 5 := ![0, 1, 2, 4]
  have hα : Function.Injective α := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)
  have hα' : Function.Injective α' := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)
  let v : Fin 4 → (ZMod 5)ˣ := 1
  let v' : Fin 4 → (ZMod 5)ˣ := fun i ↦ grsNodalUnit hα' i * (grsNodalUnit hα i)⁻¹
  refine ⟨α, α', v, v', hα, hα', ?_, ?_⟩
  · apply Submodule.euclideanDual_injective
    rw [euclideanDual_grsCode hα' v' (by decide), euclideanDual_grsCode hα v (by decide)]
    have hmult : grsDualMultiplier hα' v' = grsDualMultiplier hα v := by
      ext i; simp [grsDualMultiplier_def, v', v, mul_assoc]
    rw [hmult, show Fintype.card (Fin 4) - 3 = 1 by simp]
    exact grsCode_one_eq_of_eval α' α (grsDualMultiplier hα v)
  · exact not_isMobiusEquivalent_of_fixes_three (0 : Fin 4) 1 2 3
      (by decide) (by decide) (by decide) rfl rfl rfl (by decide)

/-- Sharpness counterexample for `2 ≤ m`: for `[5, 1]` GRS codes over `ZMod 5` (where `m = 1` and
`m + 2 = 3 ≤ 5`), `α = ![0, 1, 2, 3, 4]` and `α' = ![0, 1, 2, 4, 3]` are both injective and yield
`grsCode α' 1 1 = grsCode α 1 1`, yet `¬ IsMobiusEquivalent α α'`. -/
theorem sharpness_dim_one_zmod_five :
    ∃ (α α' : Fin 5 → ZMod 5),
      Function.Injective α ∧ Function.Injective α' ∧
        grsCode α' 1 1 = grsCode α 1 1 ∧ ¬ IsMobiusEquivalent α α' := by
  let α : Fin 5 → ZMod 5 := ![0, 1, 2, 3, 4]
  let α' : Fin 5 → ZMod 5 := ![0, 1, 2, 4, 3]
  have hα : Function.Injective α := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)
  have hα' : Function.Injective α' := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)
  exact ⟨α, α', hα, hα', grsCode_one_eq_of_eval α' α 1,
    not_isMobiusEquivalent_of_fixes_three (0 : Fin 5) 1 2 3
      (by decide) (by decide) (by decide) rfl rfl rfl (by decide)⟩

end ConcreteExamples

end CodingTheory
