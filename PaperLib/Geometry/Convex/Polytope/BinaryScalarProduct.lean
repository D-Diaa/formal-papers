/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.DotProduct

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.StdBasis

/-!
# Binary Scalar Product Pairs and Low-Dimensional Bounds

This module introduces finite binary scalar product pairs in real inner product spaces and Euclidean
coordinate spaces (`Convex.IsInnerBinaryScalarProductPair` and `Convex.IsBinaryScalarProductPair`),
and establishes unconditionally under standard Lean axioms:

1. **Hypercube cardinality upper bound** (`card_le_two_pow`): if `A` spans a `d`-dimensional
   coordinate or real inner product space, then `B.card ≤ 2 ^ d`.
2. **Base cases for Kupavskii–Weltge and Kupavskii–Tsarev (`d ≤ 2`)**: for `Module.finrank ℝ E ≤ 2`,
   every spanning binary scalar product pair satisfies
   `A.card * B.card ≤ (Module.finrank ℝ E + 1) * 2 ^ Module.finrank ℝ E`, and the stability regime
   `finrank + 2 ≤ A.card, B.card` is empty.
3. **Extremal and hypothesis-sharpness witnesses**: the `d = 1` Kupavskii–Weltge extremal pair
   `2 * 2 = 4`, the `d = 3` Kupavskii–Tsarev extremal pair `5 * 6 = 30 = 3 * 2 ^ 3 + 2 * 3`, a
   `d = 3` spanning pair of sizes `(4, 8)` showing that `d + 2 ≤ A.card` is sharp for `3 * 2 ^ 3 +
   2 * 3 = 30`, and a `d = 2` non-spanning counterexample with product `20 > 12`.

## Main declarations

- `Convex.IsBinaryScalarProductPair`, `Convex.isBinaryScalarProductPair_def`,
  `Convex.isBinaryScalarProductPair_iff`, `Convex.IsBinaryScalarProductPair.card_le_two_pow`.
- `Convex.IsInnerBinaryScalarProductPair`, `Convex.isInnerBinaryScalarProductPair_def`,
  `Convex.isInnerBinaryScalarProductPair_iff`,
  `Convex.isInnerBinaryScalarProductPair_euclideanSpace_iff`,
  `Convex.IsInnerBinaryScalarProductPair.card_le_two_pow`.
- `Convex.kupavskiiWeltge_of_finrank_le_two`, `Convex.kupavskiiTsarev_of_finrank_le_two`.
- `Convex.exists_kupavskiiWeltge_tight_fin_one`, `Convex.exists_kupavskiiTsarev_tight_fin_three`,
  `Convex.exists_kupavskiiTsarev_sharpness_smallCard_fin_three`,
  `Convex.exists_binaryScalarProduct_sharpness_not_span_fin_two`.
-/

public section

open scoped RealInnerProductSpace

namespace Convex

/-! ### 1. Binary scalar product pairs in coordinate and inner product spaces -/

section CoordinateDotProduct

/-- Sets `A, B ⊆ ι → R` form a **binary scalar product pair** if `a ⬝ᵥ b ∈ {0, 1}` for all
`a ∈ A` and `b ∈ B`. -/
def IsBinaryScalarProductPair {ι R : Type*} [Fintype ι] [Mul R] [AddCommMonoid R]
    [Zero R] [One R] (A B : Set (ι → R)) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, a ⬝ᵥ b = 0 ∨ a ⬝ᵥ b = 1

/-- Definitional expansion of `Convex.IsBinaryScalarProductPair`. -/
theorem isBinaryScalarProductPair_def {ι R : Type*} [Fintype ι] [Mul R] [AddCommMonoid R]
    [Zero R] [One R] (A B : Set (ι → R)) :
    IsBinaryScalarProductPair A B = ∀ a ∈ A, ∀ b ∈ B, a ⬝ᵥ b = 0 ∨ a ⬝ᵥ b = 1 := by
  rfl

/-- Elementwise characterization of `Convex.IsBinaryScalarProductPair`. -/
@[simp, grind =]
theorem isBinaryScalarProductPair_iff {ι R : Type*} [Fintype ι] [Mul R] [AddCommMonoid R]
    [Zero R] [One R] {A B : Set (ι → R)} :
    IsBinaryScalarProductPair A B ↔ ∀ a ∈ A, ∀ b ∈ B, a ⬝ᵥ b = 0 ∨ a ⬝ᵥ b = 1 :=
  Iff.rfl

/-- Symmetry of binary scalar product pairs under commutative multiplication. -/
theorem IsBinaryScalarProductPair.symm {ι R : Type*} [Fintype ι] [CommMagma R] [AddCommMonoid R]
    [Zero R] [One R] {A B : Set (ι → R)} (h : IsBinaryScalarProductPair A B) :
    IsBinaryScalarProductPair B A :=
  fun b hb a ha ↦ by simpa [dotProduct_comm] using h a ha b hb

/-- Antitonicity of `Convex.IsBinaryScalarProductPair` under subset inclusion. -/
theorem IsBinaryScalarProductPair.mono {ι R : Type*} [Fintype ι] [Mul R] [AddCommMonoid R]
    [Zero R] [One R] {A₁ A₂ B₁ B₂ : Set (ι → R)}
    (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) (h : IsBinaryScalarProductPair A₂ B₂) :
    IsBinaryScalarProductPair A₁ B₁ :=
  fun a ha b hb ↦ h a (hA ha) b (hB hb)

/-- Adjoining `0` to the left set preserves `Convex.IsBinaryScalarProductPair`. -/
theorem IsBinaryScalarProductPair.insert_zero_left {ι R : Type*} [Fintype ι]
    [NonUnitalNonAssocSemiring R] [One R] {A B : Set (ι → R)}
    (h : IsBinaryScalarProductPair A B) :
    IsBinaryScalarProductPair (insert (0 : ι → R) A) B := by
  intro a ha b hb
  rcases Set.mem_insert_iff.mp ha with rfl | haA
  · exact Or.inl (zero_dotProduct b)
  · exact h a haA b hb

/-- Adjoining `0` to the right set preserves `Convex.IsBinaryScalarProductPair`. -/
theorem IsBinaryScalarProductPair.insert_zero_right {ι R : Type*} [Fintype ι]
    [NonUnitalNonAssocSemiring R] [One R] {A B : Set (ι → R)}
    (h : IsBinaryScalarProductPair A B) :
    IsBinaryScalarProductPair A (insert (0 : ι → R) B) := by
  intro a ha b hb
  rcases Set.mem_insert_iff.mp hb with rfl | hbB
  · exact Or.inl (dotProduct_zero a)
  · exact h a ha b hbB

end CoordinateDotProduct

section InnerProductPair

/-- Sets `A, B ⊆ E` in an inner product space form a **binary scalar product pair** if
`inner 𝕜 a b ∈ {0, 1}` for all `a ∈ A` and `b ∈ B`. -/
def IsInnerBinaryScalarProductPair (𝕜 : Type*) {E : Type*} [Zero 𝕜] [One 𝕜] [Inner 𝕜 E]
    (A B : Set E) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, inner 𝕜 a b = 0 ∨ inner 𝕜 a b = 1

/-- Definitional expansion of `Convex.IsInnerBinaryScalarProductPair`. -/
theorem isInnerBinaryScalarProductPair_def (𝕜 : Type*) {E : Type*} [Zero 𝕜] [One 𝕜] [Inner 𝕜 E]
    (A B : Set E) :
    IsInnerBinaryScalarProductPair 𝕜 A B = ∀ a ∈ A, ∀ b ∈ B, inner 𝕜 a b = 0 ∨ inner 𝕜 a b = 1 := by
  rfl

/-- Elementwise characterization of `Convex.IsInnerBinaryScalarProductPair`. -/
@[simp, grind =]
theorem isInnerBinaryScalarProductPair_iff (𝕜 : Type*) {E : Type*} [Zero 𝕜] [One 𝕜] [Inner 𝕜 E]
    {A B : Set E} :
    IsInnerBinaryScalarProductPair 𝕜 A B ↔ ∀ a ∈ A, ∀ b ∈ B, inner 𝕜 a b = 0 ∨ inner 𝕜 a b = 1 :=
  Iff.rfl

/-- Symmetry of real inner binary scalar product pairs. -/
theorem IsInnerBinaryScalarProductPair.symm {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {A B : Set E} (h : IsInnerBinaryScalarProductPair ℝ A B) :
    IsInnerBinaryScalarProductPair ℝ B A :=
  fun b hb a ha ↦ by simpa [real_inner_comm] using h a ha b hb

/-- Antitonicity of `Convex.IsInnerBinaryScalarProductPair` under subset inclusion. -/
theorem IsInnerBinaryScalarProductPair.mono (𝕜 : Type*) {E : Type*} [Zero 𝕜] [One 𝕜] [Inner 𝕜 E]
    {A₁ A₂ B₁ B₂ : Set E} (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂)
    (h : IsInnerBinaryScalarProductPair 𝕜 A₂ B₂) :
    IsInnerBinaryScalarProductPair 𝕜 A₁ B₁ :=
  fun a ha b hb ↦ h a (hA ha) b (hB hb)

/-- Adjoining `0` to the left set preserves `Convex.IsInnerBinaryScalarProductPair`. -/
theorem IsInnerBinaryScalarProductPair.insert_zero_left {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {A B : Set E} (h : IsInnerBinaryScalarProductPair ℝ A B) :
    IsInnerBinaryScalarProductPair ℝ (insert (0 : E) A) B := by
  intro a ha b hb
  rcases Set.mem_insert_iff.mp ha with rfl | haA
  · exact Or.inl (inner_zero_left b)
  · exact h a haA b hb

/-- Adjoining `0` to the right set preserves `Convex.IsInnerBinaryScalarProductPair`. -/
theorem IsInnerBinaryScalarProductPair.insert_zero_right {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {A B : Set E} (h : IsInnerBinaryScalarProductPair ℝ A B) :
    IsInnerBinaryScalarProductPair ℝ A (insert (0 : E) B) := by
  intro a ha b hb
  rcases Set.mem_insert_iff.mp hb with rfl | hbB
  · exact Or.inl (inner_zero_right a)
  · exact h a ha b hbB

/-- Linear isometries preserve real inner binary scalar product pairs. -/
theorem IsInnerBinaryScalarProductPair.map_linearIsometry {E F : Type*}
    [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    [SeminormedAddCommGroup F] [InnerProductSpace ℝ F]
    (T : E →ₗᵢ[ℝ] F) {A B : Set E} (h : IsInnerBinaryScalarProductPair ℝ A B) :
    IsInnerBinaryScalarProductPair ℝ (T '' A) (T '' B) := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  simpa [T.inner_map_map] using h a ha b hb

/-- Linear isometric equivalences preserve and reflect real inner binary scalar product pairs. -/
theorem isInnerBinaryScalarProductPair_map_linearIsometryEquiv {E F : Type*}
    [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    [SeminormedAddCommGroup F] [InnerProductSpace ℝ F]
    (T : E ≃ₗᵢ[ℝ] F) (A B : Set E) :
    IsInnerBinaryScalarProductPair ℝ (T '' A) (T '' B) ↔
      IsInnerBinaryScalarProductPair ℝ A B := by
  refine ⟨fun h a ha b hb ↦ ?_, fun h ↦ h.map_linearIsometry T.toLinearIsometry⟩
  simpa [T.inner_map_map] using h (T a) ⟨a, ha, rfl⟩ (T b) ⟨b, hb, rfl⟩

/-- On `EuclideanSpace ℝ ι`, the inner-product binary scalar product condition coincides with the
dot-product condition on `ι → ℝ` under `WithLp.equiv 2 (ι → ℝ)`. -/
theorem isInnerBinaryScalarProductPair_euclideanSpace_iff {ι : Type*} [Fintype ι]
    (A B : Set (EuclideanSpace ℝ ι)) :
    IsInnerBinaryScalarProductPair ℝ A B ↔
      IsBinaryScalarProductPair (WithLp.equiv 2 (ι → ℝ) '' A) (WithLp.equiv 2 (ι → ℝ) '' B) := by
  refine ⟨?_, ?_⟩
  · rintro h _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    have hdot : (WithLp.equiv 2 (ι → ℝ) a) ⬝ᵥ (WithLp.equiv 2 (ι → ℝ) b) = ⟪a, b⟫ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      rfl
    rw [hdot]
    exact h a ha b hb
  · intro h a ha b hb
    have hdot : ⟪a, b⟫ = (WithLp.equiv 2 (ι → ℝ) a) ⬝ᵥ (WithLp.equiv 2 (ι → ℝ) b) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      rfl
    rw [hdot]
    exact h _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩

end InnerProductPair

/-! ### 2. Hypercube cardinality bound from spanning sets -/

section CardTwoPow

/-- If `A` spans a real inner product space `E` and `(A, B)` is a binary scalar product pair, then
`B.card ≤ 2 ^ Module.finrank ℝ E`. -/
theorem IsInnerBinaryScalarProductPair.card_le_two_pow {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {A B : Finset E}
    (hspan : Submodule.span ℝ (A : Set E) = ⊤)
    (hpair : IsInnerBinaryScalarProductPair ℝ (A : Set E) (B : Set E)) :
    B.card ≤ 2 ^ Module.finrank ℝ E := by
  classical
  obtain ⟨κ, a, ha_inj, hspan_a, hli⟩ := exists_linearIndependent' ℝ (fun x : A ↦ (x : E))
  have : Finite κ := Finite.of_injective a ha_inj
  have : Fintype κ := Fintype.ofFinite κ
  have hspan_top : Submodule.span ℝ (Set.range fun k : κ ↦ (a k : E)) = ⊤ := by
    have h1 : Set.range (fun k : κ ↦ (a k : E)) = Set.range ((fun x : A ↦ (x : E)) ∘ a) := rfl
    have h2 : Set.range (fun x : A ↦ (x : E)) = (A : Set E) := Subtype.range_coe
    rw [h1, hspan_a, h2, hspan]
  have hcard_κ : Fintype.card κ = Module.finrank ℝ E := by
    rw [linearIndependent_iff_card_eq_finrank_span.mp hli, Set.finrank]
    change Module.finrank ℝ (Submodule.span ℝ (Set.range fun k : κ ↦ (a k : E))) = _
    rw [hspan_top, finrank_top]
  let encode : B → (κ → Bool) := fun b k ↦ decide (⟪(a k : E), (b : E)⟫ = 1)
  have hencode_inj : Function.Injective encode := by
    intro b₁ b₂ heq
    apply Subtype.ext
    have hdiff_basis : ∀ k : κ, ⟪(a k : E), (b₁ : E) - (b₂ : E)⟫ = 0 := fun k ↦ by
      have hk := congrFun heq k
      dsimp only [encode] at hk
      rw [inner_sub_right, sub_eq_zero]
      rcases hpair (a k : E) (a k).2 (b₁ : E) b₁.2 with h1 | h1 <;>
        rcases hpair (a k : E) (a k).2 (b₂ : E) b₂.2 with h2 | h2
      · exact h1.trans h2.symm
      · simp [h1, h2, zero_ne_one] at hk
      · simp [h1, h2] at hk
      · exact h1.trans h2.symm
    have hdiff_all : ∀ x : E, ⟪x, (b₁ : E) - (b₂ : E)⟫ = 0 := fun x ↦ by
      have hx : x ∈ Submodule.span ℝ (Set.range fun k : κ ↦ (a k : E)) := hspan_top ▸ trivial
      induction hx using Submodule.span_induction with
      | mem y hy => obtain ⟨k, rfl⟩ := hy; exact hdiff_basis k
      | zero => exact inner_zero_left _
      | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
      | smul c x _ hx => rw [real_inner_smul_left, hx, mul_zero]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp (hdiff_all ((b₁ : E) - (b₂ : E))))
  calc B.card
      = Fintype.card B := (Fintype.card_coe B).symm
    _ ≤ Fintype.card (κ → Bool) := Fintype.card_le_of_injective encode hencode_inj
    _ = 2 ^ Fintype.card κ := by simp [Fintype.card_bool]
    _ = 2 ^ Module.finrank ℝ E := by rw [hcard_κ]

/-- Coordinate `dotProduct` version of `IsInnerBinaryScalarProductPair.card_le_two_pow`:
if `A : Finset (ι → ℝ)` spans `ι → ℝ` and `(A, B)` is a binary scalar product pair, then
`B.card ≤ 2 ^ Fintype.card ι`. -/
theorem IsBinaryScalarProductPair.card_le_two_pow {ι : Type*} [Fintype ι]
    {A B : Finset (ι → ℝ)} (hspan : Submodule.span ℝ (A : Set (ι → ℝ)) = ⊤)
    (hpair : IsBinaryScalarProductPair (A : Set (ι → ℝ)) (B : Set (ι → ℝ))) :
    B.card ≤ 2 ^ Fintype.card ι := by
  classical
  let f : (ι → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ ι := (EuclideanSpace.equiv ι ℝ).symm.toLinearEquiv
  let A' : Finset (EuclideanSpace ℝ ι) := A.image f
  let B' : Finset (EuclideanSpace ℝ ι) := B.image f
  have hpair' : IsInnerBinaryScalarProductPair ℝ (A' : Set (EuclideanSpace ℝ ι))
      (B' : Set (EuclideanSpace ℝ ι)) := by
    rw [isInnerBinaryScalarProductPair_euclideanSpace_iff]
    rintro _ ⟨a', ha', rfl⟩ _ ⟨b', hb', rfl⟩
    rcases Finset.mem_image.mp ha' with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hb' with ⟨y, hy, rfl⟩
    exact hpair x hx y hy
  have hspan' : Submodule.span ℝ (A' : Set (EuclideanSpace ℝ ι)) = ⊤ := by
    rw [Finset.coe_image]
    change Submodule.span ℝ ((f : (ι → ℝ) →ₗ[ℝ] EuclideanSpace ℝ ι) '' (A : Set (ι → ℝ))) = ⊤
    rw [← Submodule.map_span, hspan, Submodule.map_top, LinearEquiv.range]
  have hle := hpair'.card_le_two_pow hspan'
  rw [Finset.card_image_of_injective _ f.injective, finrank_euclideanSpace] at hle
  exact hle

end CardTwoPow

/-! ### 3. Unconditional low-dimensional cases (`finrank ≤ 2`) -/

section LowDimension

private lemma card_le_three_of_finrank_two_card_four {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E = 2)
    {A B : Finset E} (hspanA : Submodule.span ℝ (A : Set E) = ⊤)
    (hpair : IsInnerBinaryScalarProductPair ℝ (A : Set E) (B : Set E)) (hB4 : B.card = 4) :
    A.card ≤ 3 := by
  classical
  obtain ⟨κ, a, ha_inj, hspan_a, hli⟩ := exists_linearIndependent' ℝ (fun x : A ↦ (x : E))
  have : Finite κ := Finite.of_injective a ha_inj
  have : Fintype κ := Fintype.ofFinite κ
  have hspan_top : Submodule.span ℝ (Set.range fun k : κ ↦ (a k : E)) = ⊤ := by
    have h1 : Set.range (fun k : κ ↦ (a k : E)) = Set.range ((fun x : A ↦ (x : E)) ∘ a) := rfl
    have h2 : Set.range (fun x : A ↦ (x : E)) = (A : Set E) := Subtype.range_coe
    rw [h1, hspan_a, h2, hspanA]
  have hcard_κ : Fintype.card κ = 2 := by
    rw [linearIndependent_iff_card_eq_finrank_span.mp hli, Set.finrank]
    change Module.finrank ℝ (Submodule.span ℝ (Set.range fun k : κ ↦ (a k : E))) = 2
    rw [hspan_top, finrank_top, hdim]
  let eqk : Fin 2 ≃ κ := (Fintype.equivFinOfCardEq hcard_κ).symm
  let u₀ : E := (a (eqk 0) : E)
  let u₁ : E := (a (eqk 1) : E)
  let encode : B → Bool × Bool := fun b ↦
    (decide (⟪u₀, (b : E)⟫ = 1), decide (⟪u₁, (b : E)⟫ = 1))
  have henc_inj : Function.Injective encode := by
    intro b₁ b₂ heq
    apply Subtype.ext
    have hb0 : ⟪u₀, (b₁ : E) - (b₂ : E)⟫ = 0 := by
      have hk := congrArg Prod.fst heq
      dsimp only [encode] at hk
      rw [inner_sub_right, sub_eq_zero]
      rcases hpair u₀ (a (eqk 0)).2 (b₁ : E) b₁.2 with h1 | h1 <;>
        rcases hpair u₀ (a (eqk 0)).2 (b₂ : E) b₂.2 with h2 | h2
      · exact h1.trans h2.symm
      · simp [h1, h2, zero_ne_one] at hk
      · simp [h1, h2] at hk
      · exact h1.trans h2.symm
    have hb1 : ⟪u₁, (b₁ : E) - (b₂ : E)⟫ = 0 := by
      have hk := congrArg Prod.snd heq
      dsimp only [encode] at hk
      rw [inner_sub_right, sub_eq_zero]
      rcases hpair u₁ (a (eqk 1)).2 (b₁ : E) b₁.2 with h1 | h1 <;>
        rcases hpair u₁ (a (eqk 1)).2 (b₂ : E) b₂.2 with h2 | h2
      · exact h1.trans h2.symm
      · simp [h1, h2, zero_ne_one] at hk
      · simp [h1, h2] at hk
      · exact h1.trans h2.symm
    have hfin2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
    have hbasis_zero : ∀ k : κ, ⟪(a k : E), (b₁ : E) - (b₂ : E)⟫ = 0 := fun k ↦ by
      have hk : k = eqk (eqk.symm k) := (eqk.apply_symm_apply k).symm
      rw [hk]
      rcases hfin2 (eqk.symm k) with h0 | h1
      · simpa [u₀, h0] using hb0
      · simpa [u₁, h1] using hb1
    have hall : ∀ x : E, ⟪x, (b₁ : E) - (b₂ : E)⟫ = 0 := fun x ↦ by
      have hx : x ∈ Submodule.span ℝ (Set.range fun k : κ ↦ (a k : E)) := hspan_top ▸ trivial
      induction hx using Submodule.span_induction with
      | mem y hy => obtain ⟨k, rfl⟩ := hy; exact hbasis_zero k
      | zero => exact inner_zero_left _
      | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
      | smul c x _ hx => rw [real_inner_smul_left, hx, mul_zero]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp (hall ((b₁ : E) - (b₂ : E))))
  have henc_bij : Function.Bijective encode :=
    (Fintype.bijective_iff_injective_and_card encode).mpr
      ⟨henc_inj, by rw [Fintype.card_coe, hB4]; decide⟩
  obtain ⟨b₁₀, hb₁₀⟩ := henc_bij.2 (true, false)
  obtain ⟨b₀₁, hb₀₁⟩ := henc_bij.2 (false, true)
  obtain ⟨b₁₁, hb₁₁⟩ := henc_bij.2 (true, true)
  have hsum : (b₁₁ : E) = (b₁₀ : E) + (b₀₁ : E) := by
    have hfin2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
    have hv : ∀ k : κ, ⟪(a k : E), (b₁₁ : E) - ((b₁₀ : E) + (b₀₁ : E))⟫ = 0 := fun k ↦ by
      have hk : k = eqk (eqk.symm k) := (eqk.apply_symm_apply k).symm
      rw [hk, inner_sub_right, inner_add_right]
      rcases hfin2 (eqk.symm k) with h0 | h1
      · have p10 : ⟪u₀, (b₁₀ : E)⟫ = 1 := by
          simpa [encode, decide_eq_true_eq] using congrArg Prod.fst hb₁₀
        have p01 : ⟪u₀, (b₀₁ : E)⟫ = 0 := by
          have := congrArg Prod.fst hb₀₁
          simp only [encode, decide_eq_false_iff_not] at this
          exact (hpair u₀ (a (eqk 0)).2 (b₀₁ : E) b₀₁.2).resolve_right this
        have p11 : ⟪u₀, (b₁₁ : E)⟫ = 1 := by
          simpa [encode, decide_eq_true_eq] using congrArg Prod.fst hb₁₁
        rw [h0]
        change ⟪u₀, (b₁₁ : E)⟫ - (⟪u₀, (b₁₀ : E)⟫ + ⟪u₀, (b₀₁ : E)⟫) = 0
        linarith
      · have p10 : ⟪u₁, (b₁₀ : E)⟫ = 0 := by
          have := congrArg Prod.snd hb₁₀
          simp only [encode, decide_eq_false_iff_not] at this
          exact (hpair u₁ (a (eqk 1)).2 (b₁₀ : E) b₁₀.2).resolve_right this
        have p01 : ⟪u₁, (b₀₁ : E)⟫ = 1 := by
          simpa [encode, decide_eq_true_eq] using congrArg Prod.snd hb₀₁
        have p11 : ⟪u₁, (b₁₁ : E)⟫ = 1 := by
          simpa [encode, decide_eq_true_eq] using congrArg Prod.snd hb₁₁
        rw [h1]
        change ⟪u₁, (b₁₁ : E)⟫ - (⟪u₁, (b₁₀ : E)⟫ + ⟪u₁, (b₀₁ : E)⟫) = 0
        linarith
    have hall : ∀ x : E, ⟪x, (b₁₁ : E) - ((b₁₀ : E) + (b₀₁ : E))⟫ = 0 := fun x ↦ by
      have hx : x ∈ Submodule.span ℝ (Set.range fun k : κ ↦ (a k : E)) := hspan_top ▸ trivial
      induction hx using Submodule.span_induction with
      | mem y hy => obtain ⟨k, rfl⟩ := hy; exact hv k
      | zero => exact inner_zero_left _
      | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
      | smul c x _ hx => rw [real_inner_smul_left, hx, mul_zero]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp (hall _))
  have hb₁₀_u₀ : ⟪u₀, (b₁₀ : E)⟫ = 1 := by
    simpa [encode, decide_eq_true_eq] using congrArg Prod.fst hb₁₀
  have hb₁₀_u₁ : ⟪u₁, (b₁₀ : E)⟫ = 0 := by
    have := congrArg Prod.snd hb₁₀
    simp only [encode, decide_eq_false_iff_not] at this
    exact (hpair u₁ (a (eqk 1)).2 (b₁₀ : E) b₁₀.2).resolve_right this
  have hb₀₁_u₀ : ⟪u₀, (b₀₁ : E)⟫ = 0 := by
    have := congrArg Prod.fst hb₀₁
    simp only [encode, decide_eq_false_iff_not] at this
    exact (hpair u₀ (a (eqk 0)).2 (b₀₁ : E) b₀₁.2).resolve_right this
  have hb₀₁_u₁ : ⟪u₁, (b₀₁ : E)⟫ = 1 := by
    simpa [encode, decide_eq_true_eq] using congrArg Prod.snd hb₀₁
  let v : Fin 2 → E := ![((b₁₀ : E)), ((b₀₁ : E))]
  have hv_li : LinearIndependent ℝ v := Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
    have h0 := congrArg (fun x ↦ ⟪u₀, x⟫) hc
    have h1 := congrArg (fun x ↦ ⟪u₁, x⟫) hc
    simp only [Fin.sum_univ_two, inner_add_right, real_inner_smul_right, inner_zero_right, v,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    rw [hb₁₀_u₀, hb₀₁_u₀] at h0
    rw [hb₁₀_u₁, hb₀₁_u₁] at h1
    fin_cases i
    · dsimp; linarith
    · dsimp; linarith
  have hspan_v : Submodule.span ℝ (Set.range v) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [finrank_span_eq_card hv_li, Fintype.card_fin, hdim]
  let encA : A → Fin 3 := fun x ↦
    if ⟪(x : E), (b₁₀ : E)⟫ = 1 then 1 else if ⟪(x : E), (b₀₁ : E)⟫ = 1 then 2 else 0
  have hencA_inj : Function.Injective encA := by
    intro a₁ a₂ heq
    apply Subtype.ext
    have hnot_both : ∀ x ∈ A, ¬ (⟪x, (b₁₀ : E)⟫ = 1 ∧ ⟪x, (b₀₁ : E)⟫ = 1) := by
      intro x hx ⟨h1, h2⟩
      have h11 : ⟪x, (b₁₁ : E)⟫ = 2 := by rw [hsum, inner_add_right, h1, h2]; norm_num
      rcases hpair x hx (b₁₁ : E) b₁₁.2 with h0 | h1' <;> linarith
    have heq0 : ⟪(a₁ : E) - (a₂ : E), (b₁₀ : E)⟫ = 0 := by
      rw [inner_sub_left, sub_eq_zero]
      by_cases h1 : ⟪(a₁ : E), (b₁₀ : E)⟫ = 1 <;> by_cases h2 : ⟪(a₂ : E), (b₁₀ : E)⟫ = 1
      · exact h1.trans h2.symm
      · simp only [encA, h1, h2, ↓reduceIte] at heq
        split_ifs at heq <;> simp at heq
      · simp only [encA, h1, h2, ↓reduceIte] at heq
        split_ifs at heq <;> simp at heq
      · exact ((hpair _ a₁.2 _ b₁₀.2).resolve_right h1).trans
          ((hpair _ a₂.2 _ b₁₀.2).resolve_right h2).symm
    have heq1 : ⟪(a₁ : E) - (a₂ : E), (b₀₁ : E)⟫ = 0 := by
      rw [inner_sub_left, sub_eq_zero]
      by_cases h1 : ⟪(a₁ : E), (b₀₁ : E)⟫ = 1 <;> by_cases h2 : ⟪(a₂ : E), (b₀₁ : E)⟫ = 1
      · exact h1.trans h2.symm
      · have hn1 : ⟪(a₁ : E), (b₁₀ : E)⟫ ≠ 1 := fun h ↦ hnot_both _ a₁.2 ⟨h, h1⟩
        simp only [encA, h1, h2, hn1, ↓reduceIte] at heq
        split_ifs at heq <;> simp at heq
      · have hn2 : ⟪(a₂ : E), (b₁₀ : E)⟫ ≠ 1 := fun h ↦ hnot_both _ a₂.2 ⟨h, h2⟩
        simp only [encA, h1, h2, hn2, ↓reduceIte] at heq
        split_ifs at heq <;> simp at heq
      · exact ((hpair _ a₁.2 _ b₀₁.2).resolve_right h1).trans
          ((hpair _ a₂.2 _ b₀₁.2).resolve_right h2).symm
    have hall : ∀ y : E, ⟪(a₁ : E) - (a₂ : E), y⟫ = 0 := fun y ↦ by
      have hy : y ∈ Submodule.span ℝ (Set.range v) := hspan_v ▸ trivial
      induction hy using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨k, rfl⟩ := hz
        fin_cases k
        · exact heq0
        · exact heq1
      | zero => exact inner_zero_right _
      | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
      | smul c x _ hx => rw [real_inner_smul_right, hx, mul_zero]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp (hall _))
  simpa using Fintype.card_le_of_injective encA hencA_inj

/-- **Unconditional low-dimensional Kupavskii–Weltge bound (`finrank ≤ 2`)**: if `E` is a real inner
product space with `Module.finrank ℝ E ≤ 2` and `A, B : Finset E` each span `E` and form a binary
scalar product pair, then `A.card * B.card ≤ (Module.finrank ℝ E + 1) * 2 ^ Module.finrank ℝ E`. -/
theorem kupavskiiWeltge_of_finrank_le_two {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E ≤ 2) {A B : Finset E}
    (hspanA : Submodule.span ℝ (A : Set E) = ⊤)
    (hspanB : Submodule.span ℝ (B : Set E) = ⊤)
    (hpair : IsInnerBinaryScalarProductPair ℝ (A : Set E) (B : Set E)) :
    A.card * B.card ≤ (Module.finrank ℝ E + 1) * 2 ^ Module.finrank ℝ E := by
  have hA_le := hpair.symm.card_le_two_pow hspanB
  have hB_le := hpair.card_le_two_pow hspanA
  interval_cases hd : Module.finrank ℝ E
  · have hA1 : A.card ≤ 1 := by simpa using hA_le
    have hB1 : B.card ≤ 1 := by simpa using hB_le
    nlinarith
  · have hA2 : A.card ≤ 2 := by simpa using hA_le
    have hB2 : B.card ≤ 2 := by simpa using hB_le
    nlinarith
  · have hA4 : A.card ≤ 4 := by simpa using hA_le
    have hB4 : B.card ≤ 4 := by simpa using hB_le
    rcases Nat.eq_or_lt_of_le hB4 with hB_eq | hB_lt
    · have hA3 := card_le_three_of_finrank_two_card_four hd hspanA hpair hB_eq
      nlinarith
    · rcases Nat.eq_or_lt_of_le hA4 with hA_eq | hA_lt
      · have hB3 := card_le_three_of_finrank_two_card_four hd hspanB hpair.symm hA_eq
        nlinarith
      · nlinarith

/-- **Unconditional low-dimensional Kupavskii–Tsarev stability threshold (`finrank ≤ 2`)**: no
spanning binary scalar product pair in dimension `≤ 2` satisfies `finrank + 2 ≤ A.card, B.card`. -/
theorem kupavskiiTsarev_of_finrank_le_two {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E ≤ 2) {A B : Finset E}
    (hspanA : Submodule.span ℝ (A : Set E) = ⊤)
    (hspanB : Submodule.span ℝ (B : Set E) = ⊤)
    (hpair : IsInnerBinaryScalarProductPair ℝ (A : Set E) (B : Set E))
    (hA : Module.finrank ℝ E + 2 ≤ A.card) (hB : Module.finrank ℝ E + 2 ≤ B.card) : False := by
  have hkw := kupavskiiWeltge_of_finrank_le_two hdim hspanA hspanB hpair
  interval_cases hd : Module.finrank ℝ E <;> nlinarith

end LowDimension

/-! ### 4. Extremal and hypothesis-sharpness witnesses (unconditional) -/

section Witnesses

/-- Extremal `d = 1` witness: `A = B = {![0], ![1]}` spans `Fin 1 → ℝ`, forms a binary scalar
product pair, and attains `A.card * B.card = 4 = (1 + 1) * 2 ^ 1`. -/
theorem exists_kupavskiiWeltge_tight_fin_one :
    ∃ A B : Finset (Fin 1 → ℝ),
      Submodule.span ℝ (A : Set (Fin 1 → ℝ)) = ⊤ ∧
      Submodule.span ℝ (B : Set (Fin 1 → ℝ)) = ⊤ ∧
      IsBinaryScalarProductPair (A : Set (Fin 1 → ℝ)) (B : Set (Fin 1 → ℝ)) ∧
      A.card * B.card = (1 + 1) * 2 ^ 1 := by
  let v₀ : Fin 1 → ℝ := ![0]
  let v₁ : Fin 1 → ℝ := ![1]
  have hv_ne : v₀ ≠ v₁ := fun h ↦ zero_ne_one (congrFun h 0)
  let A : Finset (Fin 1 → ℝ) := {v₀, v₁}
  have hspan : Submodule.span ℝ (A : Set (Fin 1 → ℝ)) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x = x 0 • v₁ := by ext i; fin_cases i; simp [v₁]
    rw [hx]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp [A]))
  have hpair : IsBinaryScalarProductPair (A : Set (Fin 1 → ℝ)) (A : Set (Fin 1 → ℝ)) := by
    intro a ha b hb
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, A] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      simp [v₀, v₁, dotProduct]
  refine ⟨A, A, hspan, hspan, hpair, ?_⟩
  rw [Finset.card_pair hv_ne]
  norm_num

/-- Extremal `d = 3` Kupavskii–Tsarev witness: `A` of size `5 = 3 + 2` and `B` of size `6` span
`Fin 3 → ℝ`, form a binary scalar product pair, and attain `5 * 6 = 30 = 3 * 2 ^ 3 + 2 * 3`. -/
theorem exists_kupavskiiTsarev_tight_fin_three :
    ∃ A B : Finset (Fin 3 → ℝ),
      Submodule.span ℝ (A : Set (Fin 3 → ℝ)) = ⊤ ∧
      Submodule.span ℝ (B : Set (Fin 3 → ℝ)) = ⊤ ∧
      IsBinaryScalarProductPair (A : Set (Fin 3 → ℝ)) (B : Set (Fin 3 → ℝ)) ∧
      3 + 2 ≤ A.card ∧ 3 + 2 ≤ B.card ∧ A.card * B.card = 3 * 2 ^ 3 + 2 * 3 := by
  let a₀ : Fin 3 → ℝ := ![0, 0, 0]
  let a₁ : Fin 3 → ℝ := ![1, 0, 0]
  let a₂ : Fin 3 → ℝ := ![0, 1, 0]
  let a₃ : Fin 3 → ℝ := ![0, 0, 1]
  let a₄ : Fin 3 → ℝ := ![1, 1, -1]
  let b₀ : Fin 3 → ℝ := ![0, 0, 0]
  let b₁ : Fin 3 → ℝ := ![1, 0, 0]
  let b₂ : Fin 3 → ℝ := ![0, 1, 0]
  let b₃ : Fin 3 → ℝ := ![1, 0, 1]
  let b₄ : Fin 3 → ℝ := ![0, 1, 1]
  let b₅ : Fin 3 → ℝ := ![1, 1, 1]
  let A : Finset (Fin 3 → ℝ) := {a₀, a₁, a₂, a₃, a₄}
  let B : Finset (Fin 3 → ℝ) := {b₀, b₁, b₂, b₃, b₄, b₅}
  have hspanA : Submodule.span ℝ (A : Set (Fin 3 → ℝ)) = ⊤ := by
    rw [eq_top_iff]; intro x _
    have hx : x = x 0 • a₁ + x 1 • a₂ + x 2 • a₃ := by
      ext i; fin_cases i <;> simp [a₁, a₂, a₃]
    rw [hx]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [A])))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [A]))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [A])))
  have hspanB : Submodule.span ℝ (B : Set (Fin 3 → ℝ)) = ⊤ := by
    rw [eq_top_iff]; intro x _
    have hx : x = (x 0 - x 2) • b₁ + (x 1 - x 2) • b₂ + x 2 • b₅ := by
      ext i; fin_cases i <;> simp [b₁, b₂, b₅]
    rw [hx]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [B])))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [B]))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [B])))
  have hpair : IsBinaryScalarProductPair (A : Set (Fin 3 → ℝ)) (B : Set (Fin 3 → ℝ)) := by
    intro a ha b hb
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, A, B] at ha hb
    rcases ha with rfl | rfl | rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [a₀, a₁, a₂, a₃, a₄, b₀, b₁, b₂, b₃, b₄, b₅, dotProduct, Fin.sum_univ_three]
  have hcardA : A.card = 5 := by
    have ha01 : a₀ ≠ a₁ := fun h ↦ zero_ne_one (congrFun h 0)
    have ha02 : a₀ ≠ a₂ := fun h ↦ zero_ne_one (congrFun h 1)
    have ha03 : a₀ ≠ a₃ := fun h ↦ zero_ne_one (congrFun h 2)
    have ha04 : a₀ ≠ a₄ := fun h ↦ zero_ne_one (congrFun h 0)
    have ha12 : a₁ ≠ a₂ := fun h ↦ one_ne_zero (congrFun h 0)
    have ha13 : a₁ ≠ a₃ := fun h ↦ one_ne_zero (congrFun h 0)
    have ha14 : a₁ ≠ a₄ := fun h ↦ zero_ne_one (congrFun h 1)
    have ha23 : a₂ ≠ a₃ := fun h ↦ one_ne_zero (congrFun h 1)
    have ha24 : a₂ ≠ a₄ := fun h ↦ zero_ne_one (congrFun h 0)
    have ha34 : a₃ ≠ a₄ := fun h ↦ zero_ne_one (congrFun h 0)
    simp [A, ha01, ha02, ha03, ha04, ha12, ha13, ha14, ha23, ha24, ha34]
  have hcardB : B.card = 6 := by
    have hb01 : b₀ ≠ b₁ := fun h ↦ zero_ne_one (congrFun h 0)
    have hb02 : b₀ ≠ b₂ := fun h ↦ zero_ne_one (congrFun h 1)
    have hb03 : b₀ ≠ b₃ := fun h ↦ zero_ne_one (congrFun h 0)
    have hb04 : b₀ ≠ b₄ := fun h ↦ zero_ne_one (congrFun h 1)
    have hb05 : b₀ ≠ b₅ := fun h ↦ zero_ne_one (congrFun h 0)
    have hb12 : b₁ ≠ b₂ := fun h ↦ one_ne_zero (congrFun h 0)
    have hb13 : b₁ ≠ b₃ := fun h ↦ zero_ne_one (congrFun h 2)
    have hb14 : b₁ ≠ b₄ := fun h ↦ one_ne_zero (congrFun h 0)
    have hb15 : b₁ ≠ b₅ := fun h ↦ zero_ne_one (congrFun h 1)
    have hb23 : b₂ ≠ b₃ := fun h ↦ one_ne_zero (congrFun h 1)
    have hb24 : b₂ ≠ b₄ := fun h ↦ zero_ne_one (congrFun h 2)
    have hb25 : b₂ ≠ b₅ := fun h ↦ zero_ne_one (congrFun h 0)
    have hb34 : b₃ ≠ b₄ := fun h ↦ one_ne_zero (congrFun h 0)
    have hb35 : b₃ ≠ b₅ := fun h ↦ zero_ne_one (congrFun h 1)
    have hb45 : b₄ ≠ b₅ := fun h ↦ zero_ne_one (congrFun h 0)
    simp [B, hb01, hb02, hb03, hb04, hb05, hb12, hb13, hb14, hb15,
      hb23, hb24, hb25, hb34, hb35, hb45]
  exact ⟨A, B, hspanA, hspanB, hpair, by omega, by omega, by simp [hcardA, hcardB]⟩

/-- Sharpness of `d + 2 ≤ A.card` in Kupavskii–Tsarev (`d = 3`): dropping `3 + 2 ≤ A.card`
allows `A = {0, e₀, e₁, e₂}` (`card = 4`) and `B = {0, 1}³` (`card = 8`), both spanning `Fin 3 → ℝ`
and forming a binary scalar product pair, with `A.card * B.card = 32 > 30 = 3 * 2 ^ 3 + 2 * 3`. -/
theorem exists_kupavskiiTsarev_sharpness_smallCard_fin_three :
    ∃ A B : Finset (Fin 3 → ℝ),
      Submodule.span ℝ (A : Set (Fin 3 → ℝ)) = ⊤ ∧
      Submodule.span ℝ (B : Set (Fin 3 → ℝ)) = ⊤ ∧
      IsBinaryScalarProductPair (A : Set (Fin 3 → ℝ)) (B : Set (Fin 3 → ℝ)) ∧
      3 + 2 ≤ B.card ∧ 3 * 2 ^ 3 + 2 * 3 < A.card * B.card := by
  let a₀ : Fin 3 → ℝ := ![0, 0, 0]
  let a₁ : Fin 3 → ℝ := ![1, 0, 0]
  let a₂ : Fin 3 → ℝ := ![0, 1, 0]
  let a₃ : Fin 3 → ℝ := ![0, 0, 1]
  let A : Finset (Fin 3 → ℝ) := {a₀, a₁, a₂, a₃}
  let toVec : (Fin 3 → Fin 2) → (Fin 3 → ℝ) := fun x i ↦ if x i = 0 then 0 else 1
  have htoVec_inj : Function.Injective toVec := fun x y hxy ↦ by
    ext i
    have hi : toVec x i = toVec y i := congrFun hxy i
    by_cases hx : x i = 0 <;> by_cases hy : y i = 0
    · rw [hx, hy]
    · simp [toVec, hx, hy] at hi
    · simp [toVec, hx, hy] at hi
    · have h1 : (x i).1 < 2 := (x i).2
      have h2 : (y i).1 < 2 := (y i).2
      have h1' : (x i).1 ≠ 0 := Fin.val_ne_of_ne hx
      have h2' : (y i).1 ≠ 0 := Fin.val_ne_of_ne hy
      omega
  let B : Finset (Fin 3 → ℝ) := Finset.univ.image toVec
  have hspanA : Submodule.span ℝ (A : Set (Fin 3 → ℝ)) = ⊤ := by
    rw [eq_top_iff]; intro x _
    have hx : x = x 0 • a₁ + x 1 • a₂ + x 2 • a₃ := by
      ext i; fin_cases i <;> simp [a₁, a₂, a₃]
    rw [hx]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [A])))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [A]))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [A])))
  have ha₁_B : a₁ ∈ B := Finset.mem_image.mpr ⟨![1, 0, 0], Finset.mem_univ _, by
    ext i; fin_cases i <;> simp [a₁, toVec]⟩
  have ha₂_B : a₂ ∈ B := Finset.mem_image.mpr ⟨![0, 1, 0], Finset.mem_univ _, by
    ext i; fin_cases i <;> simp [a₂, toVec]⟩
  have ha₃_B : a₃ ∈ B := Finset.mem_image.mpr ⟨![0, 0, 1], Finset.mem_univ _, by
    ext i; fin_cases i <;> simp [a₃, toVec]⟩
  have hspanB : Submodule.span ℝ (B : Set (Fin 3 → ℝ)) = ⊤ := by
    rw [eq_top_iff]; intro x _
    have hx : x = x 0 • a₁ + x 1 • a₂ + x 2 • a₃ := by
      ext i; fin_cases i <;> simp [a₁, a₂, a₃]
    rw [hx]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ha₁_B))
      (Submodule.smul_mem _ _ (Submodule.subset_span ha₂_B)))
      (Submodule.smul_mem _ _ (Submodule.subset_span ha₃_B))
  have hpair : IsBinaryScalarProductPair (A : Set (Fin 3 → ℝ)) (B : Set (Fin 3 → ℝ)) := by
    intro a ha b hb
    rcases Finset.mem_image.mp hb with ⟨y, _, rfl⟩
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, A] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · left; simp [a₀, dotProduct, Fin.sum_univ_three]
    · simp only [a₁, dotProduct, Fin.sum_univ_three, toVec, Matrix.cons_val_zero,
        Matrix.cons_val_one, one_mul, zero_mul, add_zero]
      by_cases h : y 0 = 0 <;> simp [h]
    · simp only [a₂, dotProduct, Fin.sum_univ_three, toVec, Matrix.cons_val_zero,
        Matrix.cons_val_one, one_mul, zero_mul, zero_add]
      by_cases h : y 1 = 0 <;> simp [h]
    · simp only [a₃, dotProduct, Fin.sum_univ_three, toVec, Matrix.cons_val_zero,
        Matrix.cons_val_one, zero_mul, zero_add]
      by_cases h : y 2 = 0 <;> simp [h]
  have hcardA : A.card = 4 := by
    have ha01 : a₀ ≠ a₁ := fun h ↦ zero_ne_one (congrFun h 0)
    have ha02 : a₀ ≠ a₂ := fun h ↦ zero_ne_one (congrFun h 1)
    have ha03 : a₀ ≠ a₃ := fun h ↦ zero_ne_one (congrFun h 2)
    have ha12 : a₁ ≠ a₂ := fun h ↦ one_ne_zero (congrFun h 0)
    have ha13 : a₁ ≠ a₃ := fun h ↦ one_ne_zero (congrFun h 0)
    have ha23 : a₂ ≠ a₃ := fun h ↦ one_ne_zero (congrFun h 1)
    simp [A, ha01, ha02, ha03, ha12, ha13, ha23]
  have hcardB : B.card = 8 := by
    rw [Finset.card_image_of_injective _ htoVec_inj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
    norm_num
  exact ⟨A, B, hspanA, hspanB, hpair, by omega, by rw [hcardA, hcardB]; decide⟩

/-- Sharpness of the spanning hypothesis on `Fin 2 → ℝ`: dropping `Submodule.span ℝ B = ⊤`
allows `A.card * B.card = 21 > (2 + 1) * 2 ^ 2 = 12`. -/
theorem exists_binaryScalarProduct_sharpness_not_span_fin_two :
    ∃ A B : Finset (Fin 2 → ℝ),
      Submodule.span ℝ (A : Set (Fin 2 → ℝ)) = ⊤ ∧
      IsBinaryScalarProductPair (A : Set (Fin 2 → ℝ)) (B : Set (Fin 2 → ℝ)) ∧
      (2 + 1) * 2 ^ 2 < A.card * B.card := by
  let f : Fin 20 → (Fin 2 → ℝ) := fun k ↦ ![((k : ℕ) : ℝ), 0]
  have hf_inj : Function.Injective f := fun k₁ k₂ h ↦ by
    have h0 : ((k₁ : ℕ) : ℝ) = ((k₂ : ℕ) : ℝ) := congrFun h 0
    exact Fin.ext (Nat.cast_injective h0)
  let e₂ : Fin 2 → ℝ := ![0, 1]
  have he₂_notMem : e₂ ∉ Finset.univ.image f := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro k hk
    exact one_ne_zero (congrFun hk.symm 1)
  let A : Finset (Fin 2 → ℝ) := insert e₂ (Finset.univ.image f)
  let B : Finset (Fin 2 → ℝ) := {e₂}
  have hspanA : Submodule.span ℝ (A : Set (Fin 2 → ℝ)) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have h1 : f 1 ∈ A := Finset.mem_insert_of_mem (Finset.mem_image_of_mem f (Finset.mem_univ 1))
    have h2 : e₂ ∈ A := Finset.mem_insert_self _ _
    have hx : x = x 0 • f 1 + x 1 • e₂ := by
      ext i; fin_cases i <;> simp [f, e₂]
    rw [hx]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span h1))
      (Submodule.smul_mem _ _ (Submodule.subset_span h2))
  have hpair : IsBinaryScalarProductPair (A : Set (Fin 2 → ℝ)) (B : Set (Fin 2 → ℝ)) := by
    intro a ha b hb
    simp only [Finset.coe_singleton, Set.mem_singleton_iff, B] at hb
    subst hb
    simp only [Finset.coe_insert, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.mem_insert_iff, Set.mem_range, A] at ha
    rcases ha with rfl | ⟨k, rfl⟩
    · right; simp [e₂, dotProduct]
    · left; simp [f, e₂, dotProduct]
  have hcardA : A.card = 21 := by
    rw [Finset.card_insert_of_notMem he₂_notMem, Finset.card_image_of_injective _ hf_inj,
      Finset.card_univ, Fintype.card_fin]
  have hcardB : B.card = 1 := Finset.card_singleton e₂
  exact ⟨A, B, hspanA, hpair, by rw [hcardA, hcardB]; decide⟩

end Witnesses

end Convex
