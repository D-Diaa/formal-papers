module

public import PaperLib.Logic.Substructural.BunchedLogic.Bunch
public import Mathlib.Algebra.Group.Defs

/-!
# Bunch Decomposition and the Quotient Commutative Monoid of Bunches

This module extends `PaperLib.Logic.Substructural.BunchedLogic.Bunch` with inductive context
decomposition, two-hole context comparison, injective leaf-map decomposition, leaf decomposition
across coherent equivalence, and the quotient commutative monoid of bunches modulo coherent
equivalence, all over universe-polymorphic carriers `α : Type u`, `β : Type v`, `γ : Type w` under
standard Lean axioms:

1. **Inductive bunch decomposition (`BunchDecomp`)**: the inductive relation `BunchDecomp Δ C Θ`
   witnessing `C.fill Θ = Δ`, its equivalence with `BunchContext.fill`, and atomic/unit
   decomposition characterizations for `Bunch.leaf`, `Bunch.mulUnit`, and `Bunch.addUnit`.
2. **Two-hole context comparison (`bunchDecomp_ctx`, `bunchDecomp_ctx_fill`)**: given an overlap
   `C'.fill (.leaf a) = C.fill Δ`, either `leaf a` occurs inside `Δ` (so `C' = C.comp C₀`), or
   `leaf a` and `Δ` occupy disjoint positions witnessed by parameterized two-hole contexts `C₀, C₁`.
3. **Injective leaf-map decomposition**: injectivity of `BunchContext.map`, leaf-image extraction
   `exists_image_of_fill_map`, and structural context lifting `bunch_decomp_map_injective` for
   `Δ.map f = C.fill (.leaf (f a))` along an injective map `f : α → β`.
4. **Leaf decomposition across coherent equivalence (`BunchEquiv.decomp_leaf`)**: transporting a
   leaf decomposition `C₁.fill (.leaf a) = Δ₁` across `BunchEquiv Δ₁ Δ₂` to a context `C₂` with
   `C₂.fill (.leaf a) = Δ₂` and `∀ Γ, BunchEquiv (C₁.fill Γ) (C₂.fill Γ)`.
5. **Quotient commutative monoid (`BunchQuot`)**: the quotient `Quotient (BunchEquiv.instSetoid α)`
   equipped with its multiplicative `CommMonoid` structure (`1 = mk .mulUnit`, `mul` from
   `Bunch.mul`), its commutative-monoid additive operations (`BunchQuot.addUnit`, `BunchQuot.add`),
   non-triviality (`addUnit_ne_one`), and functorial relabelling `BunchQuot.map`.

## Main declarations

- `PaperLib.BunchedLogic.BunchDecomp`, `PaperLib.BunchedLogic.BunchDecomp.fill_eq`,
  `PaperLib.BunchedLogic.BunchDecomp.of_fill`, `PaperLib.BunchedLogic.BunchDecomp.of_fill_eq`,
  `PaperLib.BunchedLogic.bunchDecomp_iff`, `PaperLib.BunchedLogic.fill_eq_iff_bunchDecomp`.
- `PaperLib.BunchedLogic.fill_is_leaf`, `PaperLib.BunchedLogic.fill_eq_leaf_iff`,
  `PaperLib.BunchedLogic.bunchDecomp_leaf_iff`, `PaperLib.BunchedLogic.fill_is_mulUnit`,
  `PaperLib.BunchedLogic.fill_eq_mulUnit_iff`, `PaperLib.BunchedLogic.bunchDecomp_mulUnit_iff`,
  `PaperLib.BunchedLogic.fill_is_addUnit`, `PaperLib.BunchedLogic.fill_eq_addUnit_iff`,
  `PaperLib.BunchedLogic.bunchDecomp_addUnit_iff`.
- `PaperLib.BunchedLogic.bunchDecomp_ctx`, `PaperLib.BunchedLogic.bunchDecomp_ctx_fill`.
- `PaperLib.BunchedLogic.BunchContext.map_injective`,
  `PaperLib.BunchedLogic.exists_image_of_fill_map`,
  `PaperLib.BunchedLogic.bunch_decomp_map_injective`.
- `PaperLib.BunchedLogic.BunchEquiv.decomp_leaf`.
- `PaperLib.BunchedLogic.BunchQuot`, `PaperLib.BunchedLogic.BunchQuot.mk`,
  `PaperLib.BunchedLogic.BunchQuot.mk_eq_mk_iff`, `PaperLib.BunchedLogic.BunchQuot.ind`,
  `PaperLib.BunchedLogic.BunchQuot.ind₂`, `PaperLib.BunchedLogic.BunchQuot.ind₃`,
  `PaperLib.BunchedLogic.BunchQuot.exists_rep`, `PaperLib.BunchedLogic.instCommMonoidBunchQuot`,
  `PaperLib.BunchedLogic.BunchQuot.mk_mulUnit`, `PaperLib.BunchedLogic.BunchQuot.mk_mul`,
  `PaperLib.BunchedLogic.BunchQuot.addUnit`, `PaperLib.BunchedLogic.BunchQuot.add`,
  `PaperLib.BunchedLogic.BunchQuot.add_comm`, `PaperLib.BunchedLogic.BunchQuot.add_assoc`,
  `PaperLib.BunchedLogic.BunchQuot.addUnit_add`, `PaperLib.BunchedLogic.BunchQuot.add_addUnit`,
  `PaperLib.BunchedLogic.BunchQuot.addUnit_ne_one`, `PaperLib.BunchedLogic.BunchQuot.map`.

## References

- O'Hearn and Pym, *The Logic of Bunched Implications*, Bull. Symb. Log. 5(2):215–244, 1999.
- Pym, *The Semantics and Proof Theory of the Logic of Bunched Implications*, Applied Logic Series
  26, Springer, 2002.
- Frumin, *Semantic Cut Elimination for the Logic of Bunched Implications, Formalized in Coq*,
  Proc. CPP 2022, ACM, pp. 291–306, 2022.
-/

public section

universe u v w

namespace PaperLib.BunchedLogic

/-! ### 1. Inductive Bunch Decomposition -/

/-- Inductive bunch decomposition judgment `BunchDecomp Δ C Θ`, witnessing that the bunch `Δ`
decomposes into the one-hole contextual bunch `C` filled with the sub-bunch `Θ`. -/
inductive BunchDecomp {α : Type u} : Bunch α → BunchContext α → Bunch α → Prop where
  /-- Every bunch decomposes via the trivial hole context into itself. -/
  | hole (Δ : Bunch α) : BunchDecomp Δ .hole Δ
  /-- Decomposing the left branch of an additive node `Γ ; Δ`. -/
  | addLeft {Γ : Bunch α} (Δ : Bunch α) {C : BunchContext α} {Θ : Bunch α} :
      BunchDecomp Γ C Θ → BunchDecomp (.add Γ Δ) (.addLeft C Δ) Θ
  /-- Decomposing the right branch of an additive node `Γ ; Δ`. -/
  | addRight (Γ : Bunch α) {Δ : Bunch α} {C : BunchContext α} {Θ : Bunch α} :
      BunchDecomp Δ C Θ → BunchDecomp (.add Γ Δ) (.addRight Γ C) Θ
  /-- Decomposing the left branch of a multiplicative node `Γ , Δ`. -/
  | mulLeft {Γ : Bunch α} (Δ : Bunch α) {C : BunchContext α} {Θ : Bunch α} :
      BunchDecomp Γ C Θ → BunchDecomp (.mul Γ Δ) (.mulLeft C Δ) Θ
  /-- Decomposing the right branch of a multiplicative node `Γ , Δ`. -/
  | mulRight (Γ : Bunch α) {Δ : Bunch α} {C : BunchContext α} {Θ : Bunch α} :
      BunchDecomp Δ C Θ → BunchDecomp (.mul Γ Δ) (.mulRight Γ C) Θ

section Decomposition

variable {α : Type u}

/-- Soundness of inductive bunch decomposition: if `BunchDecomp Δ C Θ`, then `C.fill Θ = Δ`. -/
theorem BunchDecomp.fill_eq {Δ : Bunch α} {C : BunchContext α} {Θ : Bunch α}
    (h : BunchDecomp Δ C Θ) : C.fill Θ = Δ := by
  induction h <;> simp_all

/-- Completeness of inductive bunch decomposition: `BunchDecomp (C.fill Θ) C Θ` always holds. -/
theorem BunchDecomp.of_fill (C : BunchContext α) (Θ : Bunch α) :
    BunchDecomp (C.fill Θ) C Θ := by
  induction C with
  | hole => exact .hole Θ
  | addLeft C Δ ih => exact .addLeft Δ ih
  | addRight Γ C ih => exact .addRight Γ ih
  | mulLeft C Δ ih => exact .mulLeft Δ ih
  | mulRight Γ C ih => exact .mulRight Γ ih

/-- If `C.fill Θ = Δ`, then `BunchDecomp Δ C Θ`. -/
theorem BunchDecomp.of_fill_eq {Δ : Bunch α} {C : BunchContext α} {Θ : Bunch α}
    (h : C.fill Θ = Δ) : BunchDecomp Δ C Θ :=
  h ▸ BunchDecomp.of_fill C Θ

/-- Equivalence between inductive bunch decomposition `BunchDecomp Δ C Θ` and `C.fill Θ = Δ`. -/
theorem bunchDecomp_iff {Δ : Bunch α} {C : BunchContext α} {Θ : Bunch α} :
    BunchDecomp Δ C Θ ↔ C.fill Θ = Δ :=
  ⟨BunchDecomp.fill_eq, BunchDecomp.of_fill_eq⟩

/-- Equivalence between `C.fill Θ = Δ` and inductive bunch decomposition `BunchDecomp Δ C Θ`. -/
theorem fill_eq_iff_bunchDecomp {Δ : Bunch α} {C : BunchContext α} {Θ : Bunch α} :
    C.fill Θ = Δ ↔ BunchDecomp Δ C Θ :=
  bunchDecomp_iff.symm

/-- If filling a contextual bunch `C` with `Δ` yields an atomic leaf `Bunch.leaf a`, then `C` is
the empty hole context and `Δ = Bunch.leaf a`. -/
theorem fill_is_leaf {C : BunchContext α} {Δ : Bunch α} {a : α}
    (h : C.fill Δ = .leaf a) : C = .hole ∧ Δ = .leaf a := by
  cases C <;> simp_all

/-- Characterization of when filling a contextual bunch `C` with `Δ` yields `Bunch.leaf a`. -/
@[simp, grind =] theorem fill_eq_leaf_iff {C : BunchContext α} {Δ : Bunch α} {a : α} :
    C.fill Δ = .leaf a ↔ C = .hole ∧ Δ = .leaf a :=
  ⟨fill_is_leaf, by rintro ⟨rfl, rfl⟩; rfl⟩

/-- Characterization of inductive decomposition of an atomic leaf `Bunch.leaf a`. -/
@[simp, grind =] theorem bunchDecomp_leaf_iff {C : BunchContext α} {Δ : Bunch α} {a : α} :
    BunchDecomp (.leaf a) C Δ ↔ C = .hole ∧ Δ = .leaf a := by
  rw [bunchDecomp_iff, fill_eq_leaf_iff]

/-- If filling a contextual bunch `C` with `Δ` yields `Bunch.mulUnit`, then `C` is the empty hole
context and `Δ = Bunch.mulUnit`. -/
theorem fill_is_mulUnit {C : BunchContext α} {Δ : Bunch α}
    (h : C.fill Δ = .mulUnit) : C = .hole ∧ Δ = .mulUnit := by
  cases C <;> simp_all

/-- Characterization of when filling a contextual bunch `C` with `Δ` yields `Bunch.mulUnit`. -/
@[simp, grind =] theorem fill_eq_mulUnit_iff {C : BunchContext α} {Δ : Bunch α} :
    C.fill Δ = .mulUnit ↔ C = .hole ∧ Δ = .mulUnit :=
  ⟨fill_is_mulUnit, by rintro ⟨rfl, rfl⟩; rfl⟩

/-- Characterization of inductive decomposition of `Bunch.mulUnit`. -/
@[simp, grind =] theorem bunchDecomp_mulUnit_iff {C : BunchContext α} {Δ : Bunch α} :
    BunchDecomp .mulUnit C Δ ↔ C = .hole ∧ Δ = .mulUnit := by
  rw [bunchDecomp_iff, fill_eq_mulUnit_iff]

/-- If filling a contextual bunch `C` with `Δ` yields `Bunch.addUnit`, then `C` is the empty hole
context and `Δ = Bunch.addUnit`. -/
theorem fill_is_addUnit {C : BunchContext α} {Δ : Bunch α}
    (h : C.fill Δ = .addUnit) : C = .hole ∧ Δ = .addUnit := by
  cases C <;> simp_all

/-- Characterization of when filling a contextual bunch `C` with `Δ` yields `Bunch.addUnit`. -/
@[simp, grind =] theorem fill_eq_addUnit_iff {C : BunchContext α} {Δ : Bunch α} :
    C.fill Δ = .addUnit ↔ C = .hole ∧ Δ = .addUnit :=
  ⟨fill_is_addUnit, by rintro ⟨rfl, rfl⟩; rfl⟩

/-- Characterization of inductive decomposition of `Bunch.addUnit`. -/
@[simp, grind =] theorem bunchDecomp_addUnit_iff {C : BunchContext α} {Δ : Bunch α} :
    BunchDecomp .addUnit C Δ ↔ C = .hole ∧ Δ = .addUnit := by
  rw [bunchDecomp_iff, fill_eq_addUnit_iff]

/-! ### 2. Two-Hole Context Comparison -/

/-- Two-hole context comparison theorem for bunch decompositions: if `C.fill Δ` decomposes via `C'`
around an atomic leaf `Bunch.leaf a`, then either `leaf a` lies inside `Δ` (so `C' = C.comp C₀`
for a decomposition `BunchDecomp Δ C₀ (.leaf a)`), or `leaf a` and `Δ` occupy disjoint positions
in the outer context `C` (witnessed by parameterized contexts `C₀` and `C₁`). -/
theorem bunchDecomp_ctx {C C' : BunchContext α} {Δ : Bunch α} {a : α}
    (h : BunchDecomp (C.fill Δ) C' (.leaf a)) :
    (∃ C₀ : BunchContext α, BunchDecomp Δ C₀ (.leaf a) ∧ C' = C.comp C₀) ∨
    (∃ C₀ C₁ : Bunch α → BunchContext α,
      (∀ Λ, BunchDecomp (C.fill Λ) (C₀ Λ) (.leaf a)) ∧
      (∀ Λ, BunchDecomp (C'.fill Λ) (C₁ Λ) Δ) ∧
      (∀ Λ Λ', (C₀ Λ).fill Λ' = (C₁ Λ').fill Λ)) := by
  induction C generalizing C' with
  | hole => exact Or.inl ⟨C', h, rfl⟩
  | addLeft C_sub Δ₂ ih =>
    cases C' with
    | hole | mulLeft _ _ | mulRight _ _ => cases h
    | addLeft C'_sub _ =>
      cases h with
      | addLeft _ h_sub =>
        rcases ih h_sub with ⟨C₀, h₀, rfl⟩ | ⟨C₀, C₁, hC₀, hC₁, hcomm⟩
        · exact Or.inl ⟨C₀, h₀, rfl⟩
        · exact Or.inr ⟨fun Λ ↦ .addLeft (C₀ Λ) Δ₂, fun Λ ↦ .addLeft (C₁ Λ) Δ₂,
            fun Λ ↦ .addLeft Δ₂ (hC₀ Λ), fun Λ ↦ .addLeft Δ₂ (hC₁ Λ),
            fun Λ Λ' ↦ by simp [hcomm Λ Λ']⟩
    | addRight _ C'_sub =>
      cases h with
      | addRight _ h_sub =>
        exact Or.inr ⟨fun Λ ↦ .addRight (C_sub.fill Λ) C'_sub,
          fun Λ ↦ .addLeft C_sub (C'_sub.fill Λ),
          fun Λ ↦ .addRight (C_sub.fill Λ) h_sub,
          fun Λ ↦ .addLeft (C'_sub.fill Λ) (BunchDecomp.of_fill C_sub Δ),
          fun _ _ ↦ rfl⟩
  | addRight Γ₁ C_sub ih =>
    cases C' with
    | hole | mulLeft _ _ | mulRight _ _ => cases h
    | addLeft C'_sub _ =>
      cases h with
      | addLeft _ h_sub =>
        exact Or.inr ⟨fun Λ ↦ .addLeft C'_sub (C_sub.fill Λ),
          fun Λ ↦ .addRight (C'_sub.fill Λ) C_sub,
          fun Λ ↦ .addLeft (C_sub.fill Λ) h_sub,
          fun Λ ↦ .addRight (C'_sub.fill Λ) (BunchDecomp.of_fill C_sub Δ),
          fun _ _ ↦ rfl⟩
    | addRight _ C'_sub =>
      cases h with
      | addRight _ h_sub =>
        rcases ih h_sub with ⟨C₀, h₀, rfl⟩ | ⟨C₀, C₁, hC₀, hC₁, hcomm⟩
        · exact Or.inl ⟨C₀, h₀, rfl⟩
        · exact Or.inr ⟨fun Λ ↦ .addRight Γ₁ (C₀ Λ), fun Λ ↦ .addRight Γ₁ (C₁ Λ),
            fun Λ ↦ .addRight Γ₁ (hC₀ Λ), fun Λ ↦ .addRight Γ₁ (hC₁ Λ),
            fun Λ Λ' ↦ by simp [hcomm Λ Λ']⟩
  | mulLeft C_sub Δ₂ ih =>
    cases C' with
    | hole | addLeft _ _ | addRight _ _ => cases h
    | mulLeft C'_sub _ =>
      cases h with
      | mulLeft _ h_sub =>
        rcases ih h_sub with ⟨C₀, h₀, rfl⟩ | ⟨C₀, C₁, hC₀, hC₁, hcomm⟩
        · exact Or.inl ⟨C₀, h₀, rfl⟩
        · exact Or.inr ⟨fun Λ ↦ .mulLeft (C₀ Λ) Δ₂, fun Λ ↦ .mulLeft (C₁ Λ) Δ₂,
            fun Λ ↦ .mulLeft Δ₂ (hC₀ Λ), fun Λ ↦ .mulLeft Δ₂ (hC₁ Λ),
            fun Λ Λ' ↦ by simp [hcomm Λ Λ']⟩
    | mulRight _ C'_sub =>
      cases h with
      | mulRight _ h_sub =>
        exact Or.inr ⟨fun Λ ↦ .mulRight (C_sub.fill Λ) C'_sub,
          fun Λ ↦ .mulLeft C_sub (C'_sub.fill Λ),
          fun Λ ↦ .mulRight (C_sub.fill Λ) h_sub,
          fun Λ ↦ .mulLeft (C'_sub.fill Λ) (BunchDecomp.of_fill C_sub Δ),
          fun _ _ ↦ rfl⟩
  | mulRight Γ₁ C_sub ih =>
    cases C' with
    | hole | addLeft _ _ | addRight _ _ => cases h
    | mulLeft C'_sub _ =>
      cases h with
      | mulLeft _ h_sub =>
        exact Or.inr ⟨fun Λ ↦ .mulLeft C'_sub (C_sub.fill Λ),
          fun Λ ↦ .mulRight (C'_sub.fill Λ) C_sub,
          fun Λ ↦ .mulLeft (C_sub.fill Λ) h_sub,
          fun Λ ↦ .mulRight (C'_sub.fill Λ) (BunchDecomp.of_fill C_sub Δ),
          fun _ _ ↦ rfl⟩
    | mulRight _ C'_sub =>
      cases h with
      | mulRight _ h_sub =>
        rcases ih h_sub with ⟨C₀, h₀, rfl⟩ | ⟨C₀, C₁, hC₀, hC₁, hcomm⟩
        · exact Or.inl ⟨C₀, h₀, rfl⟩
        · exact Or.inr ⟨fun Λ ↦ .mulRight Γ₁ (C₀ Λ), fun Λ ↦ .mulRight Γ₁ (C₁ Λ),
            fun Λ ↦ .mulRight Γ₁ (hC₀ Λ), fun Λ ↦ .mulRight Γ₁ (hC₁ Λ),
            fun Λ Λ' ↦ by simp [hcomm Λ Λ']⟩

/-- Fill-equation formulation of `bunchDecomp_ctx`: if `C'.fill (.leaf a) = C.fill Δ`, then either
`leaf a` lies inside `Δ` or `leaf a` and `Δ` occupy disjoint positions in a two-hole context. -/
theorem bunchDecomp_ctx_fill {C C' : BunchContext α} {Δ : Bunch α} {a : α}
    (h : C'.fill (.leaf a) = C.fill Δ) :
    (∃ C₀ : BunchContext α, C₀.fill (.leaf a) = Δ ∧ C' = C.comp C₀) ∨
    (∃ C₀ C₁ : Bunch α → BunchContext α,
      (∀ Λ, (C₀ Λ).fill (.leaf a) = C.fill Λ) ∧
      (∀ Λ, (C₁ Λ).fill Δ = C'.fill Λ) ∧
      (∀ Λ Λ', (C₀ Λ).fill Λ' = (C₁ Λ').fill Λ)) := by
  rcases bunchDecomp_ctx (BunchDecomp.of_fill_eq h) with
    ⟨C₀, h₀, hcomp⟩ | ⟨C₀, C₁, hC₀, hC₁, hcomm⟩
  · exact Or.inl ⟨C₀, h₀.fill_eq, hcomp⟩
  · exact Or.inr ⟨C₀, C₁, fun Λ ↦ (hC₀ Λ).fill_eq, fun Λ ↦ (hC₁ Λ).fill_eq, hcomm⟩

end Decomposition

/-! ### 3. Injective Leaf-Map Decomposition -/

section MapDecomposition

variable {α : Type u} {β : Type v}

/-- Injectivity of `BunchContext.map f` whenever `f : α → β` is injective. -/
theorem BunchContext.map_injective {f : α → β} (hf : Function.Injective f) :
    Function.Injective (BunchContext.map f) := by
  intro C₁ C₂ h
  induction C₁ generalizing C₂ with
  | hole =>
    cases C₂ <;> simp_all
  | addLeft C Δ ih =>
    cases C₂ with
    | addLeft C' Δ' =>
      simp only [BunchContext.map_addLeft, BunchContext.addLeft.injEq] at h
      exact congrArg₂ BunchContext.addLeft (ih h.1) (Bunch.map_injective hf h.2)
    | _ => simp at h
  | addRight Γ C ih =>
    cases C₂ with
    | addRight Γ' C' =>
      simp only [BunchContext.map_addRight, BunchContext.addRight.injEq] at h
      exact congrArg₂ BunchContext.addRight (Bunch.map_injective hf h.1) (ih h.2)
    | _ => simp at h
  | mulLeft C Δ ih =>
    cases C₂ with
    | mulLeft C' Δ' =>
      simp only [BunchContext.map_mulLeft, BunchContext.mulLeft.injEq] at h
      exact congrArg₂ BunchContext.mulLeft (ih h.1) (Bunch.map_injective hf h.2)
    | _ => simp at h
  | mulRight Γ C ih =>
    cases C₂ with
    | mulRight Γ' C' =>
      simp only [BunchContext.map_mulRight, BunchContext.mulRight.injEq] at h
      exact congrArg₂ BunchContext.mulRight (Bunch.map_injective hf h.1) (ih h.2)
    | _ => simp at h

/-- Any leaf `b : β` occurring inside a mapped bunch `Δ.map f` lies in the image of `f`. -/
theorem exists_image_of_fill_map {f : α → β} {Δ : Bunch α} {C : BunchContext β} {b : β}
    (h : Δ.map f = C.fill (.leaf b)) : ∃ a : α, b = f a := by
  induction C generalizing Δ with
  | hole =>
    cases Δ with
    | leaf a => exact ⟨a, (Bunch.leaf.inj h).symm⟩
    | _ => cases h
  | addLeft _ _ ih =>
    cases Δ with
    | add _ _ => exact ih (Bunch.add.inj h).1
    | _ => cases h
  | addRight _ _ ih =>
    cases Δ with
    | add _ _ => exact ih (Bunch.add.inj h).2
    | _ => cases h
  | mulLeft _ _ ih =>
    cases Δ with
    | mul _ _ => exact ih (Bunch.mul.inj h).1
    | _ => cases h
  | mulRight _ _ ih =>
    cases Δ with
    | mul _ _ => exact ih (Bunch.mul.inj h).2
    | _ => cases h

/-- Context decomposition across an injective leaf map `f : α → β`: if
`Δ.map f = C.fill (.leaf (f a))`, then there exists a contextual bunch `C' : BunchContext α`
such that `Δ = C'.fill (.leaf a)`, `C = C'.map f`, and `(C'.fill Γ).map f = C.fill (Γ.map f)`
for every bunch `Γ`. -/
theorem bunch_decomp_map_injective {f : α → β} (hf : Function.Injective f) {Δ : Bunch α}
    {C : BunchContext β} {a : α} (h : Δ.map f = C.fill (.leaf (f a))) :
    ∃ C' : BunchContext α, Δ = C'.fill (.leaf a) ∧ C = C'.map f ∧
      ∀ Γ : Bunch α, (C'.fill Γ).map f = C.fill (Γ.map f) := by
  induction C generalizing Δ with
  | hole =>
    cases Δ with
    | leaf a' =>
      have ha : a' = a := hf (Bunch.leaf.inj h)
      subst ha
      exact ⟨.hole, rfl, rfl, fun _ ↦ rfl⟩
    | _ => cases h
  | addLeft _ _ ih =>
    cases Δ with
    | add _ Δ₂' =>
      rcases Bunch.add.inj h with ⟨h₁, rfl⟩
      rcases ih h₁ with ⟨C', hΔ, rfl, _⟩
      exact ⟨.addLeft C' Δ₂', by simp [hΔ], rfl, fun _ ↦ by simp⟩
    | _ => cases h
  | addRight _ _ ih =>
    cases Δ with
    | add Δ₁' _ =>
      rcases Bunch.add.inj h with ⟨rfl, h₂⟩
      rcases ih h₂ with ⟨C', hΔ, rfl, _⟩
      exact ⟨.addRight Δ₁' C', by simp [hΔ], rfl, fun _ ↦ by simp⟩
    | _ => cases h
  | mulLeft _ _ ih =>
    cases Δ with
    | mul _ Δ₂' =>
      rcases Bunch.mul.inj h with ⟨h₁, rfl⟩
      rcases ih h₁ with ⟨C', hΔ, rfl, _⟩
      exact ⟨.mulLeft C' Δ₂', by simp [hΔ], rfl, fun _ ↦ by simp⟩
    | _ => cases h
  | mulRight _ _ ih =>
    cases Δ with
    | mul Δ₁' _ =>
      rcases Bunch.mul.inj h with ⟨rfl, h₂⟩
      rcases ih h₂ with ⟨C', hΔ, rfl, _⟩
      exact ⟨.mulRight Δ₁' C', by simp [hΔ], rfl, fun _ ↦ by simp⟩
    | _ => cases h

end MapDecomposition

/-! ### 4. Leaf Decomposition Across Coherent Equivalence -/

section EquivDecomposition

variable {α : Type u}

private theorem decomp_leaf_add_comm {Δ₁ Δ₂ : Bunch α} {a : α} {C₁ : BunchContext α}
    (h : C₁.fill (.leaf a) = .add Δ₁ Δ₂) :
    ∃ C₂ : BunchContext α, C₂.fill (.leaf a) = .add Δ₂ Δ₁ ∧
      ∀ Γ : Bunch α, BunchEquiv (C₁.fill Γ) (C₂.fill Γ) := by
  match C₁, Δ₁, Δ₂, h with
  | .addLeft C' Δ₂, _, _, rfl =>
    exact ⟨.addRight Δ₂ C', rfl, fun Γ ↦ .add_comm (C'.fill Γ) Δ₂⟩
  | .addRight Δ₁ C', _, _, rfl =>
    exact ⟨.addLeft C' Δ₁, rfl, fun Γ ↦ .add_comm Δ₁ (C'.fill Γ)⟩

private theorem decomp_leaf_mul_comm {Δ₁ Δ₂ : Bunch α} {a : α} {C₁ : BunchContext α}
    (h : C₁.fill (.leaf a) = .mul Δ₁ Δ₂) :
    ∃ C₂ : BunchContext α, C₂.fill (.leaf a) = .mul Δ₂ Δ₁ ∧
      ∀ Γ : Bunch α, BunchEquiv (C₁.fill Γ) (C₂.fill Γ) := by
  match C₁, Δ₁, Δ₂, h with
  | .mulLeft C' Δ₂, _, _, rfl =>
    exact ⟨.mulRight Δ₂ C', rfl, fun Γ ↦ .mul_comm (C'.fill Γ) Δ₂⟩
  | .mulRight Δ₁ C', _, _, rfl =>
    exact ⟨.mulLeft C' Δ₁, rfl, fun Γ ↦ .mul_comm Δ₁ (C'.fill Γ)⟩

private theorem decomp_leaf_add_assoc_fwd {Δ₁ Δ₂ Δ₃ : Bunch α} {a : α} {C₁ : BunchContext α}
    (h : C₁.fill (.leaf a) = .add (.add Δ₁ Δ₂) Δ₃) :
    ∃ C₂ : BunchContext α, C₂.fill (.leaf a) = .add Δ₁ (.add Δ₂ Δ₃) ∧
      ∀ Γ : Bunch α, BunchEquiv (C₁.fill Γ) (C₂.fill Γ) := by
  match C₁, Δ₁, Δ₂, Δ₃, h with
  | .addLeft (.addLeft C' Δ₂) Δ₃, _, _, _, rfl =>
    exact ⟨.addLeft C' (.add Δ₂ Δ₃), rfl, fun Γ ↦ .add_assoc (C'.fill Γ) Δ₂ Δ₃⟩
  | .addLeft (.addRight Δ₁ C') Δ₃, _, _, _, rfl =>
    exact ⟨.addRight Δ₁ (.addLeft C' Δ₃), rfl, fun Γ ↦ .add_assoc Δ₁ (C'.fill Γ) Δ₃⟩
  | .addRight _ C', Δ₁, Δ₂, _, rfl =>
    exact ⟨.addRight Δ₁ (.addRight Δ₂ C'), rfl, fun Γ ↦ .add_assoc Δ₁ Δ₂ (C'.fill Γ)⟩

private theorem decomp_leaf_add_assoc_bwd {Δ₁ Δ₂ Δ₃ : Bunch α} {a : α} {C₂ : BunchContext α}
    (h : C₂.fill (.leaf a) = .add Δ₁ (.add Δ₂ Δ₃)) :
    ∃ C₁ : BunchContext α, C₁.fill (.leaf a) = .add (.add Δ₁ Δ₂) Δ₃ ∧
      ∀ Γ : Bunch α, BunchEquiv (C₂.fill Γ) (C₁.fill Γ) := by
  match C₂, Δ₁, Δ₂, Δ₃, h with
  | .addLeft C' _, _, Δ₂, Δ₃, rfl =>
    exact ⟨.addLeft (.addLeft C' Δ₂) Δ₃, rfl, fun Γ ↦ .symm (.add_assoc (C'.fill Γ) Δ₂ Δ₃)⟩
  | .addRight Δ₁ (.addLeft C' Δ₃), _, _, _, rfl =>
    exact ⟨.addLeft (.addRight Δ₁ C') Δ₃, rfl, fun Γ ↦ .symm (.add_assoc Δ₁ (C'.fill Γ) Δ₃)⟩
  | .addRight Δ₁ (.addRight Δ₂ C'), _, _, _, rfl =>
    exact ⟨.addRight (.add Δ₁ Δ₂) C', rfl, fun Γ ↦ .symm (.add_assoc Δ₁ Δ₂ (C'.fill Γ))⟩

private theorem decomp_leaf_mul_assoc_fwd {Δ₁ Δ₂ Δ₃ : Bunch α} {a : α} {C₁ : BunchContext α}
    (h : C₁.fill (.leaf a) = .mul (.mul Δ₁ Δ₂) Δ₃) :
    ∃ C₂ : BunchContext α, C₂.fill (.leaf a) = .mul Δ₁ (.mul Δ₂ Δ₃) ∧
      ∀ Γ : Bunch α, BunchEquiv (C₁.fill Γ) (C₂.fill Γ) := by
  match C₁, Δ₁, Δ₂, Δ₃, h with
  | .mulLeft (.mulLeft C' Δ₂) Δ₃, _, _, _, rfl =>
    exact ⟨.mulLeft C' (.mul Δ₂ Δ₃), rfl, fun Γ ↦ .mul_assoc (C'.fill Γ) Δ₂ Δ₃⟩
  | .mulLeft (.mulRight Δ₁ C') Δ₃, _, _, _, rfl =>
    exact ⟨.mulRight Δ₁ (.mulLeft C' Δ₃), rfl, fun Γ ↦ .mul_assoc Δ₁ (C'.fill Γ) Δ₃⟩
  | .mulRight _ C', Δ₁, Δ₂, _, rfl =>
    exact ⟨.mulRight Δ₁ (.mulRight Δ₂ C'), rfl, fun Γ ↦ .mul_assoc Δ₁ Δ₂ (C'.fill Γ)⟩

private theorem decomp_leaf_mul_assoc_bwd {Δ₁ Δ₂ Δ₃ : Bunch α} {a : α} {C₂ : BunchContext α}
    (h : C₂.fill (.leaf a) = .mul Δ₁ (.mul Δ₂ Δ₃)) :
    ∃ C₁ : BunchContext α, C₁.fill (.leaf a) = .mul (.mul Δ₁ Δ₂) Δ₃ ∧
      ∀ Γ : Bunch α, BunchEquiv (C₂.fill Γ) (C₁.fill Γ) := by
  match C₂, Δ₁, Δ₂, Δ₃, h with
  | .mulLeft C' _, _, Δ₂, Δ₃, rfl =>
    exact ⟨.mulLeft (.mulLeft C' Δ₂) Δ₃, rfl, fun Γ ↦ .symm (.mul_assoc (C'.fill Γ) Δ₂ Δ₃)⟩
  | .mulRight Δ₁ (.mulLeft C' Δ₃), _, _, _, rfl =>
    exact ⟨.mulLeft (.mulRight Δ₁ C') Δ₃, rfl, fun Γ ↦ .symm (.mul_assoc Δ₁ (C'.fill Γ) Δ₃)⟩
  | .mulRight Δ₁ (.mulRight Δ₂ C'), _, _, _, rfl =>
    exact ⟨.mulRight (.mul Δ₁ Δ₂) C', rfl, fun Γ ↦ .symm (.mul_assoc Δ₁ Δ₂ (C'.fill Γ))⟩

private theorem decomp_leaf_add_congr {Γ Γ' Δ Δ' : Bunch α} {a : α}
    (h₁ : BunchEquiv Γ Γ') (h₂ : BunchEquiv Δ Δ')
    (ih₁ : ∀ C₁ : BunchContext α, C₁.fill (.leaf a) = Γ →
      ∃ C₂ : BunchContext α,
        C₂.fill (.leaf a) = Γ' ∧ ∀ Θ : Bunch α, BunchEquiv (C₁.fill Θ) (C₂.fill Θ))
    (ih₂ : ∀ C₁ : BunchContext α, C₁.fill (.leaf a) = Δ →
      ∃ C₂ : BunchContext α,
        C₂.fill (.leaf a) = Δ' ∧ ∀ Θ : Bunch α, BunchEquiv (C₁.fill Θ) (C₂.fill Θ))
    (C₁ : BunchContext α) (hC₁ : C₁.fill (.leaf a) = .add Γ Δ) :
    ∃ C₂ : BunchContext α, C₂.fill (.leaf a) = .add Γ' Δ' ∧
      ∀ Θ : Bunch α, BunchEquiv (C₁.fill Θ) (C₂.fill Θ) := by
  cases C₁ with
  | addLeft C' _ =>
    rcases Bunch.add.inj hC₁ with ⟨hL, rfl⟩
    rcases ih₁ C' hL with ⟨C'', hC'', hEq⟩
    exact ⟨.addLeft C'' Δ', by simp [hC''], fun Θ ↦ (hEq Θ).add_congr h₂⟩
  | addRight _ C' =>
    rcases Bunch.add.inj hC₁ with ⟨rfl, hR⟩
    rcases ih₂ C' hR with ⟨C'', hC'', hEq⟩
    exact ⟨.addRight Γ' C'', by simp [hC''], fun Θ ↦ h₁.add_congr (hEq Θ)⟩
  | _ => cases hC₁

private theorem decomp_leaf_mul_congr {Γ Γ' Δ Δ' : Bunch α} {a : α}
    (h₁ : BunchEquiv Γ Γ') (h₂ : BunchEquiv Δ Δ')
    (ih₁ : ∀ C₁ : BunchContext α, C₁.fill (.leaf a) = Γ →
      ∃ C₂ : BunchContext α,
        C₂.fill (.leaf a) = Γ' ∧ ∀ Θ : Bunch α, BunchEquiv (C₁.fill Θ) (C₂.fill Θ))
    (ih₂ : ∀ C₁ : BunchContext α, C₁.fill (.leaf a) = Δ →
      ∃ C₂ : BunchContext α,
        C₂.fill (.leaf a) = Δ' ∧ ∀ Θ : Bunch α, BunchEquiv (C₁.fill Θ) (C₂.fill Θ))
    (C₁ : BunchContext α) (hC₁ : C₁.fill (.leaf a) = .mul Γ Δ) :
    ∃ C₂ : BunchContext α, C₂.fill (.leaf a) = .mul Γ' Δ' ∧
      ∀ Θ : Bunch α, BunchEquiv (C₁.fill Θ) (C₂.fill Θ) := by
  cases C₁ with
  | mulLeft C' _ =>
    rcases Bunch.mul.inj hC₁ with ⟨hL, rfl⟩
    rcases ih₁ C' hL with ⟨C'', hC'', hEq⟩
    exact ⟨.mulLeft C'' Δ', by simp [hC''], fun Θ ↦ (hEq Θ).mul_congr h₂⟩
  | mulRight _ C' =>
    rcases Bunch.mul.inj hC₁ with ⟨rfl, hR⟩
    rcases ih₂ C' hR with ⟨C'', hC'', hEq⟩
    exact ⟨.mulRight Γ' C'', by simp [hC''], fun Θ ↦ h₁.mul_congr (hEq Θ)⟩
  | _ => cases hC₁

private theorem decomp_leaf_both {Δ₁ Δ₂ : Bunch α} {a : α} (h : BunchEquiv Δ₁ Δ₂) :
    (∀ C₁ : BunchContext α, C₁.fill (.leaf a) = Δ₁ →
      ∃ C₂ : BunchContext α,
        C₂.fill (.leaf a) = Δ₂ ∧ ∀ Γ : Bunch α, BunchEquiv (C₁.fill Γ) (C₂.fill Γ)) ∧
    (∀ C₂ : BunchContext α, C₂.fill (.leaf a) = Δ₂ →
      ∃ C₁ : BunchContext α,
        C₁.fill (.leaf a) = Δ₁ ∧ ∀ Γ : Bunch α, BunchEquiv (C₂.fill Γ) (C₁.fill Γ)) := by
  induction h with
  | refl =>
    exact ⟨fun C₁ hC₁ ↦ ⟨C₁, hC₁, fun Γ ↦ .refl (C₁.fill Γ)⟩,
      fun C₂ hC₂ ↦ ⟨C₂, hC₂, fun Γ ↦ .refl (C₂.fill Γ)⟩⟩
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih₁ ih₂ =>
    refine ⟨fun C₁ hC₁ ↦ ?_, fun C₃ hC₃ ↦ ?_⟩
    · rcases ih₁.1 C₁ hC₁ with ⟨C', hC', hEq₁⟩
      rcases ih₂.1 C' hC' with ⟨C₂, hC₂, hEq₂⟩
      exact ⟨C₂, hC₂, fun Γ ↦ (hEq₁ Γ).trans (hEq₂ Γ)⟩
    · rcases ih₂.2 C₃ hC₃ with ⟨C', hC', hEq₂⟩
      rcases ih₁.2 C' hC' with ⟨C₁, hC₁, hEq₁⟩
      exact ⟨C₁, hC₁, fun Γ ↦ (hEq₂ Γ).trans (hEq₁ Γ)⟩
  | add_comm => exact ⟨fun _ ↦ decomp_leaf_add_comm, fun _ ↦ decomp_leaf_add_comm⟩
  | add_assoc => exact ⟨fun _ ↦ decomp_leaf_add_assoc_fwd, fun _ ↦ decomp_leaf_add_assoc_bwd⟩
  | add_unit_left Δ =>
    refine ⟨fun C₁ hC₁ ↦ ?_, fun C₂ hC₂ ↦
      ⟨.addRight .addUnit C₂, by simp [hC₂], fun Γ ↦ (BunchEquiv.add_unit_left (C₂.fill Γ)).symm⟩⟩
    cases C₁ with
    | addLeft C' _ => cases (fill_is_addUnit (Bunch.add.inj hC₁).1).2
    | addRight _ C' =>
      rcases Bunch.add.inj hC₁ with ⟨rfl, rfl⟩
      exact ⟨C', rfl, fun Γ ↦ .add_unit_left (C'.fill Γ)⟩
    | _ => cases hC₁
  | mul_comm => exact ⟨fun _ ↦ decomp_leaf_mul_comm, fun _ ↦ decomp_leaf_mul_comm⟩
  | mul_assoc => exact ⟨fun _ ↦ decomp_leaf_mul_assoc_fwd, fun _ ↦ decomp_leaf_mul_assoc_bwd⟩
  | mul_unit_left Δ =>
    refine ⟨fun C₁ hC₁ ↦ ?_, fun C₂ hC₂ ↦
      ⟨.mulRight .mulUnit C₂, by simp [hC₂], fun Γ ↦ (BunchEquiv.mul_unit_left (C₂.fill Γ)).symm⟩⟩
    cases C₁ with
    | mulLeft C' _ => cases (fill_is_mulUnit (Bunch.mul.inj hC₁).1).2
    | mulRight _ C' =>
      rcases Bunch.mul.inj hC₁ with ⟨rfl, rfl⟩
      exact ⟨C', rfl, fun Γ ↦ .mul_unit_left (C'.fill Γ)⟩
    | _ => cases hC₁
  | add_congr h₁ h₂ ih₁ ih₂ =>
    exact ⟨decomp_leaf_add_congr h₁ h₂ ih₁.1 ih₂.1,
      decomp_leaf_add_congr h₁.symm h₂.symm ih₁.2 ih₂.2⟩
  | mul_congr h₁ h₂ ih₁ ih₂ =>
    exact ⟨decomp_leaf_mul_congr h₁ h₂ ih₁.1 ih₂.1,
      decomp_leaf_mul_congr h₁.symm h₂.symm ih₁.2 ih₂.2⟩

/-- Leaf decomposition across coherent equivalence `BunchEquiv`: if `BunchEquiv Δ₁ Δ₂` and
`C₁.fill (.leaf a) = Δ₁`, then there exists a contextual bunch `C₂` such that
`C₂.fill (.leaf a) = Δ₂` and `BunchEquiv (C₁.fill Γ) (C₂.fill Γ)` for every bunch `Γ`. -/
theorem BunchEquiv.decomp_leaf {Δ₁ Δ₂ : Bunch α} {C₁ : BunchContext α} {a : α}
    (h : BunchEquiv Δ₁ Δ₂) (hC₁ : C₁.fill (.leaf a) = Δ₁) :
    ∃ C₂ : BunchContext α, C₂.fill (.leaf a) = Δ₂ ∧
      ∀ Γ : Bunch α, BunchEquiv (C₁.fill Γ) (C₂.fill Γ) :=
  (decomp_leaf_both h).1 C₁ hC₁

end EquivDecomposition

/-! ### 5. Quotient Commutative Monoid of Bunches -/

/-- The quotient type of bunches over `α` modulo coherent equivalence `BunchEquiv`. -/
@[expose] def BunchQuot (α : Type u) : Type u :=
  Quotient (BunchEquiv.instSetoid α)

/-- Definitional expansion of `BunchQuot`. -/
theorem bunchQuot_def (α : Type u) :
    BunchQuot α = Quotient (BunchEquiv.instSetoid α) := rfl

namespace BunchQuot

section Basic

variable {α : Type u} {β : Type v} {γ : Type w}

/-- Canonical quotient projection mapping a bunch `Δ : Bunch α` into `BunchQuot α`. -/
def mk (Δ : Bunch α) : BunchQuot α :=
  Quotient.mk (BunchEquiv.instSetoid α) Δ

/-- Definitional expansion of `BunchQuot.mk`. -/
theorem mk_def : @mk α = Quotient.mk (BunchEquiv.instSetoid α) := by rfl

/-- Two quotient bunches are equal if and only if their representatives are related by
`BunchEquiv`. -/
@[simp, grind =] theorem mk_eq_mk_iff {Δ₁ Δ₂ : Bunch α} :
    mk Δ₁ = mk Δ₂ ↔ BunchEquiv Δ₁ Δ₂ :=
  ⟨fun h ↦ Quotient.exact h, fun h ↦ Quotient.sound h⟩

/-- Induction principle for `BunchQuot α` via representative bunches. -/
@[induction_eliminator]
theorem ind {motive : BunchQuot α → Prop} (h : ∀ Δ : Bunch α, motive (mk Δ))
    (q : BunchQuot α) : motive q :=
  Quotient.ind h q

/-- Binary induction principle for `BunchQuot α` via representative bunches. -/
theorem ind₂ {motive : BunchQuot α → BunchQuot α → Prop}
    (h : ∀ Δ₁ Δ₂ : Bunch α, motive (mk Δ₁) (mk Δ₂)) (q₁ q₂ : BunchQuot α) :
    motive q₁ q₂ :=
  Quotient.ind₂ h q₁ q₂

/-- Ternary induction principle for `BunchQuot α` via representative bunches. -/
theorem ind₃ {motive : BunchQuot α → BunchQuot α → BunchQuot α → Prop}
    (h : ∀ Δ₁ Δ₂ Δ₃ : Bunch α, motive (mk Δ₁) (mk Δ₂) (mk Δ₃))
    (q₁ q₂ q₃ : BunchQuot α) : motive q₁ q₂ q₃ :=
  Quotient.inductionOn₃ q₁ q₂ q₃ h

/-- Every element of `BunchQuot α` admits a representative bunch in `Bunch α`. -/
theorem exists_rep (q : BunchQuot α) : ∃ Δ : Bunch α, mk Δ = q :=
  Quotient.exists_rep q

/-- Canonical inhabited instance on `BunchQuot α`, given by `BunchQuot.mk .mulUnit`. -/
instance instInhabitedBunchQuot (α : Type u) : Inhabited (BunchQuot α) :=
  ⟨mk .mulUnit⟩

end Basic

end BunchQuot

/-- Commutative monoid structure on `BunchQuot α` with multiplicative unit `BunchQuot.mk .mulUnit`
and multiplication induced by `Bunch.mul`. -/
instance instCommMonoidBunchQuot (α : Type u) : CommMonoid (BunchQuot α) where
  one := BunchQuot.mk .mulUnit
  mul := Quotient.lift₂
    (fun Δ₁ Δ₂ ↦ BunchQuot.mk (.mul Δ₁ Δ₂))
    (fun _ _ _ _ h₁ h₂ ↦ BunchQuot.mk_eq_mk_iff.mpr (BunchEquiv.mul_congr h₁ h₂))
  mul_assoc a b c := by
    induction a with | _ Δ₁ =>
    induction b with | _ Δ₂ =>
    induction c with | _ Δ₃ =>
    exact Quotient.sound (BunchEquiv.mul_assoc Δ₁ Δ₂ Δ₃)
  one_mul a := by
    induction a with | _ Δ =>
    exact Quotient.sound (BunchEquiv.mul_unit_left Δ)
  mul_one a := by
    induction a with | _ Δ =>
    exact Quotient.sound (BunchEquiv.mul_unit_right Δ)
  mul_comm a b := by
    induction a with | _ Δ₁ =>
    induction b with | _ Δ₂ =>
    exact Quotient.sound (BunchEquiv.mul_comm Δ₁ Δ₂)

namespace BunchQuot

section Operations

variable {α : Type u} {β : Type v} {γ : Type w}

/-- The multiplicative unit of `BunchQuot α` is the equivalence class of `Bunch.mulUnit`. -/
@[simp, grind =] theorem mk_mulUnit :
    mk (.mulUnit : Bunch α) = (1 : BunchQuot α) := by rfl

/-- Multiplication in `BunchQuot α` is induced by `Bunch.mul`. -/
@[simp, grind =] theorem mk_mul (Δ₁ Δ₂ : Bunch α) :
    mk (.mul Δ₁ Δ₂) = mk Δ₁ * mk Δ₂ := by rfl

/-- The additive unit of `BunchQuot α`, given by the equivalence class of `Bunch.addUnit`. -/
def addUnit : BunchQuot α :=
  mk .addUnit

/-- Definitional expansion of `BunchQuot.addUnit`. -/
theorem addUnit_def : (addUnit : BunchQuot α) = mk .addUnit := by rfl

/-- The equivalence class of `Bunch.addUnit` equals `BunchQuot.addUnit`. -/
@[simp, grind =] theorem mk_addUnit :
    mk (.addUnit : Bunch α) = addUnit := by rfl

/-- Additive combination on `BunchQuot α`, induced by `Bunch.add`. -/
def add : BunchQuot α → BunchQuot α → BunchQuot α :=
  Quotient.lift₂
    (fun Δ₁ Δ₂ ↦ mk (.add Δ₁ Δ₂))
    (fun _ _ _ _ h₁ h₂ ↦ mk_eq_mk_iff.mpr (BunchEquiv.add_congr h₁ h₂))

/-- Definitional expansion of `BunchQuot.add`. -/
theorem add_def :
    (@add α) = Quotient.lift₂
      (fun Δ₁ Δ₂ ↦ mk (.add Δ₁ Δ₂))
      (fun _ _ _ _ h₁ h₂ ↦ mk_eq_mk_iff.mpr (BunchEquiv.add_congr h₁ h₂)) := by rfl

/-- Additive combination in `BunchQuot α` is induced by `Bunch.add`. -/
@[simp, grind =] theorem mk_add (Δ₁ Δ₂ : Bunch α) :
    mk (.add Δ₁ Δ₂) = (mk Δ₁).add (mk Δ₂) := by rfl

/-- Commutativity of `BunchQuot.add`. -/
theorem add_comm (q₁ q₂ : BunchQuot α) : q₁.add q₂ = q₂.add q₁ := by
  induction q₁ with | _ Δ₁ =>
  induction q₂ with | _ Δ₂ =>
  exact mk_eq_mk_iff.mpr (BunchEquiv.add_comm Δ₁ Δ₂)

/-- Associativity of `BunchQuot.add`. -/
theorem add_assoc (q₁ q₂ q₃ : BunchQuot α) :
    (q₁.add q₂).add q₃ = q₁.add (q₂.add q₃) := by
  induction q₁ with | _ Δ₁ =>
  induction q₂ with | _ Δ₂ =>
  induction q₃ with | _ Δ₃ =>
  exact mk_eq_mk_iff.mpr (BunchEquiv.add_assoc Δ₁ Δ₂ Δ₃)

/-- Left identity law for `BunchQuot.add` with `BunchQuot.addUnit`. -/
@[simp, grind =] theorem addUnit_add (q : BunchQuot α) : addUnit.add q = q := by
  induction q with | _ Δ =>
  exact mk_eq_mk_iff.mpr (BunchEquiv.add_unit_left Δ)

/-- Right identity law for `BunchQuot.add` with `BunchQuot.addUnit`. -/
@[simp, grind =] theorem add_addUnit (q : BunchQuot α) : q.add addUnit = q := by
  induction q with | _ Δ =>
  exact mk_eq_mk_iff.mpr (BunchEquiv.add_unit_right Δ)

/-- The additive unit and multiplicative unit of `BunchQuot α` are distinct. -/
theorem addUnit_ne_one : (addUnit : BunchQuot α) ≠ 1 := by
  intro h
  have heq : BunchEquiv (.addUnit : Bunch α) .mulUnit := mk_eq_mk_iff.mp h
  have hmul : (Bunch.addUnit : Bunch α).hasMulUnit ↔ (Bunch.mulUnit : Bunch α).hasMulUnit :=
    BunchEquiv.hasMulUnit_iff heq
  simp at hmul

/-- `BunchQuot α` has at least two distinct elements (`addUnit` and `1`). -/
instance instNontrivialBunchQuot (α : Type u) : Nontrivial (BunchQuot α) :=
  ⟨⟨addUnit, 1, addUnit_ne_one⟩⟩

/-- Functorial action of `f : α → β` on `BunchQuot α`, lifted from `Bunch.map f`. -/
def map (f : α → β) : BunchQuot α → BunchQuot β :=
  Quotient.lift
    (fun Δ ↦ mk (Δ.map f))
    (fun _ _ h ↦ mk_eq_mk_iff.mpr (BunchEquiv.map h))

/-- Definitional expansion of `BunchQuot.map`. -/
theorem map_def (f : α → β) :
    map f = Quotient.lift
      (fun Δ ↦ mk (Δ.map f))
      (fun _ _ h ↦ mk_eq_mk_iff.mpr (BunchEquiv.map h)) := by rfl

/-- Action of `BunchQuot.map f` on quotient classes. -/
@[simp, grind =] theorem map_mk (f : α → β) (Δ : Bunch α) :
    (mk Δ).map f = mk (Δ.map f) := by rfl

/-- `BunchQuot.map f` preserves the multiplicative unit `1`. -/
@[simp, grind =] theorem map_one (f : α → β) :
    (1 : BunchQuot α).map f = 1 := by rfl

/-- `BunchQuot.map f` preserves multiplication. -/
@[simp, grind =] theorem map_mul (f : α → β) (q₁ q₂ : BunchQuot α) :
    (q₁ * q₂).map f = q₁.map f * q₂.map f := by
  induction q₁ with | _ Δ₁ =>
  induction q₂ with | _ Δ₂ =>
  simp only [← mk_mul, map_mk, Bunch.map_mul]

/-- `BunchQuot.map f` preserves the additive unit `BunchQuot.addUnit`. -/
@[simp, grind =] theorem map_addUnit (f : α → β) :
    (addUnit : BunchQuot α).map f = addUnit := by rfl

/-- `BunchQuot.map f` preserves additive combination `BunchQuot.add`. -/
@[simp, grind =] theorem map_add (f : α → β) (q₁ q₂ : BunchQuot α) :
    (q₁.add q₂).map f = (q₁.map f).add (q₂.map f) := by
  induction q₁ with | _ Δ₁ =>
  induction q₂ with | _ Δ₂ =>
  simp only [← mk_add, map_mk, Bunch.map_add]

/-- Mapping the identity function `id` fixes every element of `BunchQuot α`. -/
@[simp] theorem map_id (q : BunchQuot α) : q.map id = q := by
  induction q with | _ Δ =>
  simp only [map_mk, Bunch.map_id]

/-- Composition of `BunchQuot.map` along `g ∘ f`. -/
theorem map_comp (g : β → γ) (f : α → β) (q : BunchQuot α) :
    q.map (g ∘ f) = (q.map f).map g := by
  induction q with | _ Δ =>
  simp only [map_mk, Bunch.map_comp]

/-- Reassociated composition law `(q.map f).map g = q.map (g ∘ f)` for `simp`. -/
@[simp] theorem map_map (g : β → γ) (f : α → β) (q : BunchQuot α) :
    (q.map f).map g = q.map (g ∘ f) :=
  (map_comp g f q).symm

end Operations

end BunchQuot

end PaperLib.BunchedLogic
