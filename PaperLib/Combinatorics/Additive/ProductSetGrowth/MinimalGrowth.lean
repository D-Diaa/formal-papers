module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Minimal-Growth Subsets and Uniform Plünnecke–Petridis Bounds

This module develops reusable additive- and multiplicative-combinatorial infrastructure for finite
subsets of groups that minimize the right-expansion ratio `|Z * B| / |Z|`, together with uniform
triple-product and abelian Plünnecke–Ruzsa consequences over `ℝ`, proved under standard Lean
axioms:

1. **Minimal-growth predicates**: division-free cross-multiplied formulations of minimal right
   multiplication growth on `X` (`PaperLib.Finset.IsMinimalMulGrowth`) and across all subsets of
   an ambient finite set `A` (`PaperLib.Finset.IsSubsetMinimalMulGrowth`), equivalence with the
   real ratio inequality `|X * B| / |X| ≤ |Z * B| / |Z|` on nonempty subsets, and existence of
   nonempty minimal-growth subsets (`PaperLib.Finset.exists_nonempty_isSubsetMinimalMulGrowth`).
2. **Real-parameter Plünnecke–Petridis triple-product bounds**: deduction of
   `|C * X * B| ≤ (|C * X| * |X * B|) / |X|` and Petridis's uniform middle-set bound
   `∃ X ⊆ A, X.Nonempty ∧ ∀ C, |C * X * B| ≤ α * |C * X|`, together with exact Cartesian-product
   sharpness in `G₁ × G₂ × G₃`.
3. **Uniform abelian Plünnecke–Ruzsa inequalities over `ℝ`**: simultaneous bounds
   `|X * B ^ h| ≤ α ^ h * |X|` for a single nonempty `X ⊆ A` across all `h : ℕ`, iterated
   self-power bounds `|A ^ h| ≤ α ^ h * |A|`, and Ruzsa quotient-power bounds
   `|B ^ k / B ^ l| ≤ α ^ (k + l) * |A|`.

## Main definitions

* `PaperLib.Finset.IsMinimalMulGrowth`, `PaperLib.Finset.IsMinimalAddGrowth`: minimal right
  product/sumset growth within `X`.
* `PaperLib.Finset.IsSubsetMinimalMulGrowth`, `PaperLib.Finset.IsSubsetMinimalAddGrowth`: subsets
  `S ⊆ A` minimizing `|Z * B| / |Z|` across subsets `Z ⊆ A`.
* `PaperLib.Finset.cartesianLeftMulEmbed`, `PaperLib.Finset.cartesianMidMulEmbed`,
  `PaperLib.Finset.cartesianRightMulEmbed` (and additive counterparts): canonical embeddings of
  `C`, `X`, and `B` into the direct product `G₁ × G₂ × G₃`.

## Main results

* `PaperLib.Finset.isMinimalMulGrowth_def`, `PaperLib.Finset.isMinimalMulGrowth_iff`,
  `PaperLib.Finset.isMinimalMulGrowth_empty`, `PaperLib.Finset.isMinimalMulGrowth_iff_div_le_div`,
  `PaperLib.Finset.isSubsetMinimalMulGrowth_def`, `PaperLib.Finset.isSubsetMinimalMulGrowth_iff`,
  `PaperLib.Finset.isSubsetMinimalMulGrowth_empty_left`,
  `PaperLib.Finset.isSubsetMinimalMulGrowth_iff_div_le_div`,
  `PaperLib.Finset.exists_nonempty_isSubsetMinimalMulGrowth`: API lemmas, ratio characterizations
  over `ℝ`, and existence of nonempty minimal-growth subsets.
* `PaperLib.Finset.IsMinimalMulGrowth.card_mul_mul_mul_le`,
  `PaperLib.Finset.IsMinimalMulGrowth.card_mul_mul_le_div`,
  `PaperLib.Finset.IsMinimalMulGrowth.card_mul_mul_le_of_le`,
  `PaperLib.Finset.IsSubsetMinimalMulGrowth.card_mul_le_of_le`,
  `PaperLib.Finset.IsSubsetMinimalMulGrowth.card_mul_mul_le_of_le`,
  `PaperLib.Finset.exists_nonempty_forall_card_mul_mul_le`: uniform Plünnecke–Petridis
  triple-product bounds.
* `PaperLib.Finset.cartesianLeftMulEmbed_def`, `PaperLib.Finset.card_cartesianLeftMulEmbed`,
  `PaperLib.Finset.cartesianMidMulEmbed_def`, `PaperLib.Finset.card_cartesianMidMulEmbed`,
  `PaperLib.Finset.cartesianRightMulEmbed_def`, `PaperLib.Finset.card_cartesianRightMulEmbed`,
  `PaperLib.Finset.isMinimalMulGrowth_cartesianMidMulEmbed`,
  `PaperLib.Finset.card_triple_mul_cartesian_eq`: exact sharpness of the triple-product
  inequality in direct products `G₁ × G₂ × G₃`.
* `PaperLib.Finset.IsMinimalMulGrowth.card_mul_pow_le_of_le`,
  `PaperLib.Finset.exists_nonempty_forall_card_mul_pow_le`,
  `PaperLib.Finset.card_pow_le_of_card_mul_self_le`,
  `PaperLib.Finset.card_pow_div_pow_le_of_card_mul_le`: uniform abelian Plünnecke–Ruzsa
  inequalities over `ℝ`.

## References

* T. Tao and V. H. Vu, *Additive Combinatorics*, Cambridge University Press, 2006,
  doi:10.1017/cbo9780511755149.
* M. B. Nathanson, *Additive Number Theory*, Springer, 1996,
  doi:10.1007/978-1-4757-3845-2.
* G. Petridis, *New proofs of Plünnecke-type estimates for product sets in groups*,
  Combinatorica, 2012.
* T. Tao, *Product set estimates for non-commutative groups*, Combinatorica, 2008,
  doi:10.1007/s00493-008-2271-7.
-/

public section

open Finset
open scoped Pointwise

namespace PaperLib

namespace Finset

/-! ### 1. Minimal-Growth Predicates and Existence of Minimizers -/

section MinimalGrowthMul

variable {G : Type*} [Mul G] [DecidableEq G]

/-- A finite set `X` has *minimal right multiplicative growth* with respect to `B` if no subset
`Z ⊆ X` has strictly smaller expansion ratio `|Z * B| / |Z|`, expressed without division as
`#(X * B) * #Z ≤ #(Z * B) * #X` for every `Z ⊆ X`. -/
@[expose, to_additive
  /-- A finite set `X` has *minimal right additive growth* with respect to `B` if no subset
  `Z ⊆ X` has strictly smaller expansion ratio `|Z + B| / |Z|`, expressed without division as
  `#(X + B) * #Z ≤ #(Z + B) * #X` for every `Z ⊆ X`. -/]
def IsMinimalMulGrowth (X B : Finset G) : Prop :=
  ∀ ⦃Z : Finset G⦄, Z ⊆ X → #(X * B) * #Z ≤ #(Z * B) * #X

@[to_additive]
theorem isMinimalMulGrowth_def (X B : Finset G) :
    IsMinimalMulGrowth X B = (∀ ⦃Z : Finset G⦄, Z ⊆ X → #(X * B) * #Z ≤ #(Z * B) * #X) :=
  rfl

@[to_additive, grind =]
theorem isMinimalMulGrowth_iff {X B : Finset G} :
    IsMinimalMulGrowth X B ↔ ∀ ⦃Z : Finset G⦄, Z ⊆ X → #(X * B) * #Z ≤ #(Z * B) * #X :=
  Iff.rfl

/-- The empty set trivially has minimal right multiplicative growth with respect to any `B`. -/
@[to_additive, simp]
theorem isMinimalMulGrowth_empty (B : Finset G) : IsMinimalMulGrowth (∅ : Finset G) B := by
  intro Z hZ
  have hZe : Z = ∅ := subset_empty.mp hZ
  subst hZe
  exact le_rfl

/-- A finite set `S` is a *minimal-growth subset* of `A` with respect to `B` if `S ⊆ A` and
`#(S * B) * #Z ≤ #(Z * B) * #S` for every subset `Z ⊆ A`. -/
@[expose, to_additive
  /-- A finite set `S` is a *minimal-growth subset* of `A` with respect to `B` if `S ⊆ A` and
  `#(S + B) * #Z ≤ #(Z + B) * #S` for every subset `Z ⊆ A`. -/]
def IsSubsetMinimalMulGrowth (S A B : Finset G) : Prop :=
  S ⊆ A ∧ ∀ ⦃Z : Finset G⦄, Z ⊆ A → #(S * B) * #Z ≤ #(Z * B) * #S

@[to_additive]
theorem isSubsetMinimalMulGrowth_def (S A B : Finset G) :
    IsSubsetMinimalMulGrowth S A B =
      (S ⊆ A ∧ ∀ ⦃Z : Finset G⦄, Z ⊆ A → #(S * B) * #Z ≤ #(Z * B) * #S) :=
  rfl

@[to_additive, grind =]
theorem isSubsetMinimalMulGrowth_iff {S A B : Finset G} :
    IsSubsetMinimalMulGrowth S A B ↔
      S ⊆ A ∧ ∀ ⦃Z : Finset G⦄, Z ⊆ A → #(S * B) * #Z ≤ #(Z * B) * #S :=
  Iff.rfl

/-- The empty set trivially satisfies the cross-multiplied subset-minimal growth condition. -/
@[to_additive, simp]
theorem isSubsetMinimalMulGrowth_empty_left (A B : Finset G) :
    IsSubsetMinimalMulGrowth (∅ : Finset G) A B :=
  ⟨empty_subset A, fun _ _ ↦ by simp⟩

/-- Every subset-minimal growth set `S` of `A` is contained in `A`. -/
@[to_additive]
theorem IsSubsetMinimalMulGrowth.subset {S A B : Finset G}
    (h : IsSubsetMinimalMulGrowth S A B) : S ⊆ A :=
  h.1

/-- Every subset-minimal growth set `S` of `A` has minimal right growth on itself. -/
@[to_additive]
theorem IsSubsetMinimalMulGrowth.isMinimalMulGrowth {S A B : Finset G}
    (h : IsSubsetMinimalMulGrowth S A B) : IsMinimalMulGrowth S B :=
  fun _ hZS ↦ h.2 (hZS.trans h.1)

/-- In particular, `#(S * B) * #A ≤ #(A * B) * #S` for any subset-minimal `S` of `A`. -/
@[to_additive IsSubsetMinimalAddGrowth.card_add_mul_le]
theorem IsSubsetMinimalMulGrowth.card_mul_mul_le {S A B : Finset G}
    (h : IsSubsetMinimalMulGrowth S A B) : #(S * B) * #A ≤ #(A * B) * #S :=
  h.2 Subset.rfl

/-- Ratio characterization of `IsMinimalMulGrowth` on nonempty sets over `ℝ`. -/
@[to_additive isMinimalAddGrowth_iff_div_le_div]
theorem isMinimalMulGrowth_iff_div_le_div {X B : Finset G} (hX : X.Nonempty) :
    IsMinimalMulGrowth X B ↔
      ∀ ⦃Z : Finset G⦄, Z ⊆ X → Z.Nonempty →
        (#(X * B) : ℝ) / (#X : ℝ) ≤ (#(Z * B) : ℝ) / (#Z : ℝ) := by
  have hX_pos : (0 : ℝ) < #X := Nat.cast_pos.mpr hX.card_pos
  constructor
  · intro h Z hZX hZ
    have hZ_pos : (0 : ℝ) < #Z := Nat.cast_pos.mpr hZ.card_pos
    rw [div_le_div_iff₀ hX_pos hZ_pos]
    exact_mod_cast h hZX
  · intro h Z hZX
    obtain rfl | hZ := Z.eq_empty_or_nonempty
    · simp
    · have hZ_pos : (0 : ℝ) < #Z := Nat.cast_pos.mpr hZ.card_pos
      have hreal := (div_le_div_iff₀ hX_pos hZ_pos).mp (h hZX hZ)
      exact_mod_cast hreal

/-- Ratio characterization of `IsSubsetMinimalMulGrowth` on nonempty subsets `S` over `ℝ`. -/
@[to_additive isSubsetMinimalAddGrowth_iff_div_le_div]
theorem isSubsetMinimalMulGrowth_iff_div_le_div {S A B : Finset G} (hS : S.Nonempty) :
    IsSubsetMinimalMulGrowth S A B ↔
      S ⊆ A ∧ ∀ ⦃Z : Finset G⦄, Z ⊆ A → Z.Nonempty →
        (#(S * B) : ℝ) / (#S : ℝ) ≤ (#(Z * B) : ℝ) / (#Z : ℝ) := by
  have hS_pos : (0 : ℝ) < #S := Nat.cast_pos.mpr hS.card_pos
  constructor
  · rintro ⟨hSA, hmin⟩
    refine ⟨hSA, fun Z hZA hZ ↦ ?_⟩
    have hZ_pos : (0 : ℝ) < #Z := Nat.cast_pos.mpr hZ.card_pos
    rw [div_le_div_iff₀ hS_pos hZ_pos]
    exact_mod_cast hmin hZA
  · rintro ⟨hSA, hratio⟩
    refine ⟨hSA, fun Z hZA ↦ ?_⟩
    obtain rfl | hZ := Z.eq_empty_or_nonempty
    · simp
    · have hZ_pos : (0 : ℝ) < #Z := Nat.cast_pos.mpr hZ.card_pos
      have hreal := (div_le_div_iff₀ hS_pos hZ_pos).mp (hratio hZA hZ)
      exact_mod_cast hreal

/-- Every nonempty finite set `A` contains a nonempty subset `S ⊆ A` minimizing the expansion
ratio `|Z * B| / |Z|` over all nonempty subsets `Z ⊆ A`. -/
@[to_additive
  /-- Every nonempty finite set `A` contains a nonempty subset `S ⊆ A` minimizing the expansion
  ratio `|Z + B| / |Z|` over all nonempty subsets `Z ⊆ A`. -/]
theorem exists_nonempty_isSubsetMinimalMulGrowth {A : Finset G} (hA : A.Nonempty) (B : Finset G) :
    ∃ S : Finset G, S.Nonempty ∧ IsSubsetMinimalMulGrowth S A B := by
  classical
  let P : Finset (Finset G) := A.powerset.filter Finset.Nonempty
  have hA_mem : A ∈ P := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, hA⟩
  let r : Finset G → ℝ := fun Z ↦ (#(Z * B) : ℝ) / (#Z : ℝ)
  have himg_ne : (P.image r).Nonempty := ⟨r A, mem_image_of_mem r hA_mem⟩
  obtain ⟨S, hS_mem, hrS⟩ := mem_image.mp (min'_mem (P.image r) himg_ne)
  obtain ⟨hSA_pow, hS_ne⟩ := mem_filter.mp hS_mem
  have hSA : S ⊆ A := mem_powerset.mp hSA_pow
  refine ⟨S, hS_ne, (isSubsetMinimalMulGrowth_iff_div_le_div hS_ne).mpr ⟨hSA, ?_⟩⟩
  intro Z hZA hZ_ne
  have hZ_mem : Z ∈ P := mem_filter.mpr ⟨mem_powerset.mpr hZA, hZ_ne⟩
  change r S ≤ r Z
  rw [hrS]
  exact min'_le (P.image r) (r Z) (mem_image_of_mem r hZ_mem)

/-- Any subset-minimal `S` of `A` inherits the ambient expansion bound `#(S * B) ≤ α * #S` from
`#(A * B) ≤ α * #A`. -/
@[to_additive]
theorem IsSubsetMinimalMulGrowth.card_mul_le_of_le {S A B : Finset G} {α : ℝ}
    (hS : IsSubsetMinimalMulGrowth S A B) (hAB : (#(A * B) : ℝ) ≤ α * (#A : ℝ)) :
    (#(S * B) : ℝ) ≤ α * (#S : ℝ) := by
  obtain rfl | hS_ne := S.eq_empty_or_nonempty
  · simp
  · have hA_ne : A.Nonempty := hS_ne.mono hS.1
    have hA_pos : (0 : ℝ) < #A := Nat.cast_pos.mpr hA_ne.card_pos
    have hnat : (#(S * B) : ℝ) * (#A : ℝ) ≤ (#(A * B) : ℝ) * (#S : ℝ) := by
      exact_mod_cast hS.card_mul_mul_le
    have hmul : (#(S * B) : ℝ) * (#A : ℝ) ≤ (α * (#S : ℝ)) * (#A : ℝ) := by
      calc
        (#(S * B) : ℝ) * (#A : ℝ) ≤ (#(A * B) : ℝ) * (#S : ℝ) := hnat
        _ ≤ (α * (#A : ℝ)) * (#S : ℝ) :=
            mul_le_mul_of_nonneg_right hAB (Nat.cast_nonneg _)
        _ = (α * (#S : ℝ)) * (#A : ℝ) := by ring
    exact le_of_mul_le_mul_right hmul hA_pos

end MinimalGrowthMul

/-! ### 2. Real-Parameter Plünnecke–Petridis Triple-Product Bounds -/

section TripleProductGroup

variable {G : Type*} [Group G] [DecidableEq G]

/-- Cross-multiplied Plünnecke–Petridis inequality for any `IsMinimalMulGrowth` set `X`. -/
@[to_additive IsMinimalAddGrowth.card_add_add_mul_le]
theorem IsMinimalMulGrowth.card_mul_mul_mul_le {X B : Finset G}
    (hX : IsMinimalMulGrowth X B) (C : Finset G) :
    #(C * X * B) * #X ≤ #(X * B) * #(C * X) :=
  pluennecke_petridis_inequality_mul C fun _ hZX ↦ hX hZX

/-- Ratio form of Petridis's triple-product proposition on a nonempty minimal-growth set `X`:
`|C * X * B| ≤ (|C * X| * |X * B|) / |X|` for every finite set `C`. -/
@[to_additive IsMinimalAddGrowth.card_add_add_le_div
  /-- Ratio form of Petridis's triple-sum proposition on a nonempty minimal-growth set `X`:
  `|C + X + B| ≤ (|C + X| * |X + B|) / |X|` for every finite set `C`. -/]
theorem IsMinimalMulGrowth.card_mul_mul_le_div {X B : Finset G}
    (hX : IsMinimalMulGrowth X B) (hX_ne : X.Nonempty) (C : Finset G) :
    (#(C * X * B) : ℝ) ≤ (#(C * X) : ℝ) * (#(X * B) : ℝ) / (#X : ℝ) := by
  have hX_pos : (0 : ℝ) < #X := Nat.cast_pos.mpr hX_ne.card_pos
  rw [le_div_iff₀ hX_pos, mul_comm (#(C * X) : ℝ)]
  exact_mod_cast hX.card_mul_mul_mul_le C

/-- Real-parameter Plünnecke–Petridis bound: if `X` has minimal right growth with respect to `B`
and `#(X * B) ≤ α * #X`, then `#(C * X * B) ≤ α * #(C * X)` for all finite `C`. -/
@[to_additive]
theorem IsMinimalMulGrowth.card_mul_mul_le_of_le {X B : Finset G} {α : ℝ}
    (hX : IsMinimalMulGrowth X B) (hXB : (#(X * B) : ℝ) ≤ α * (#X : ℝ)) (C : Finset G) :
    (#(C * X * B) : ℝ) ≤ α * (#(C * X) : ℝ) := by
  obtain rfl | hX_ne := X.eq_empty_or_nonempty
  · simp
  · have hX_pos : (0 : ℝ) < #X := Nat.cast_pos.mpr hX_ne.card_pos
    have hnat : (#(C * X * B) : ℝ) * (#X : ℝ) ≤ (#(X * B) : ℝ) * (#(C * X) : ℝ) := by
      exact_mod_cast hX.card_mul_mul_mul_le C
    have hmul : (#(C * X * B) : ℝ) * (#X : ℝ) ≤ (α * (#(C * X) : ℝ)) * (#X : ℝ) := by
      calc
        (#(C * X * B) : ℝ) * (#X : ℝ) ≤ (#(X * B) : ℝ) * (#(C * X) : ℝ) := hnat
        _ ≤ (α * (#X : ℝ)) * (#(C * X) : ℝ) :=
            mul_le_mul_of_nonneg_right hXB (Nat.cast_nonneg _)
        _ = (α * (#(C * X) : ℝ)) * (#X : ℝ) := by ring
    exact le_of_mul_le_mul_right hmul hX_pos

/-- Any subset-minimal `S` of `A` satisfies `#(C * S * B) ≤ α * #(C * S)` for all finite `C`
whenever `#(A * B) ≤ α * #A`. -/
@[to_additive]
theorem IsSubsetMinimalMulGrowth.card_mul_mul_le_of_le {S A B : Finset G} {α : ℝ}
    (hS : IsSubsetMinimalMulGrowth S A B) (hAB : (#(A * B) : ℝ) ≤ α * (#A : ℝ)) (C : Finset G) :
    (#(C * S * B) : ℝ) ≤ α * (#(C * S) : ℝ) :=
  hS.isMinimalMulGrowth.card_mul_mul_le_of_le (hS.card_mul_le_of_le hAB) C

/-- **Petridis's uniform middle-product theorem**: if `A` is nonempty and `#(A * B) ≤ α * #A`, then
there exists a nonempty subset `X ⊆ A` such that `#(C * X * B) ≤ α * #(C * X)` holds simultaneously
for all finite subsets `C ⊆ G`. -/
@[to_additive
  /-- **Petridis's uniform middle-sum theorem**: if `A` is nonempty and `#(A + B) ≤ α * #A`, then
  there exists a nonempty subset `X ⊆ A` such that `#(C + X + B) ≤ α * #(C + X)` holds
  simultaneously for all finite subsets `C ⊆ G`. -/]
theorem exists_nonempty_forall_card_mul_mul_le {A B : Finset G} {α : ℝ}
    (hA : A.Nonempty) (hAB : (#(A * B) : ℝ) ≤ α * (#A : ℝ)) :
    ∃ X ⊆ A, X.Nonempty ∧ ∀ C : Finset G, (#(C * X * B) : ℝ) ≤ α * (#(C * X) : ℝ) := by
  obtain ⟨X, hX_ne, hX_min⟩ := exists_nonempty_isSubsetMinimalMulGrowth hA B
  exact ⟨X, hX_min.subset, hX_ne, hX_min.card_mul_mul_le_of_le hAB⟩

end TripleProductGroup

/-! ### 3. Cartesian-Product Sharpness of the Triple-Product Bound -/

section CartesianEmbeds

variable {G₁ G₂ G₃ : Type*}

/-- Canonical embedding of a finite subset of `G₁` into `G₁ × G₂ × G₃` as `C × {1} × {1}`. -/
@[expose, to_additive
  /-- Canonical embedding of a finite subset of `G₁` into `G₁ × G₂ × G₃` as `C × {0} × {0}`. -/]
def cartesianLeftMulEmbed [One G₂] [One G₃] (C : Finset G₁) : Finset (G₁ × G₂ × G₃) :=
  C.map ⟨fun c ↦ (c, 1, 1), fun _ _ h ↦ (Prod.mk.inj h).1⟩

@[to_additive]
theorem cartesianLeftMulEmbed_def [One G₂] [One G₃] (C : Finset G₁) :
    (cartesianLeftMulEmbed C : Finset (G₁ × G₂ × G₃)) =
      C.map ⟨fun c ↦ (c, 1, 1), fun _ _ h ↦ (Prod.mk.inj h).1⟩ :=
  rfl

@[to_additive, simp]
theorem card_cartesianLeftMulEmbed [One G₂] [One G₃] (C : Finset G₁) :
    #(cartesianLeftMulEmbed C : Finset (G₁ × G₂ × G₃)) = #C :=
  card_map _

/-- Canonical embedding of a finite subset of `G₂` into `G₁ × G₂ × G₃` as `{1} × X × {1}`. -/
@[expose, to_additive
  /-- Canonical embedding of a finite subset of `G₂` into `G₁ × G₂ × G₃` as `{0} × X × {0}`. -/]
def cartesianMidMulEmbed [One G₁] [One G₃] (X : Finset G₂) : Finset (G₁ × G₂ × G₃) :=
  X.map ⟨fun x ↦ (1, x, 1), fun _ _ h ↦ (Prod.mk.inj (Prod.mk.inj h).2).1⟩

@[to_additive]
theorem cartesianMidMulEmbed_def [One G₁] [One G₃] (X : Finset G₂) :
    (cartesianMidMulEmbed X : Finset (G₁ × G₂ × G₃)) =
      X.map ⟨fun x ↦ (1, x, 1), fun _ _ h ↦ (Prod.mk.inj (Prod.mk.inj h).2).1⟩ :=
  rfl

@[to_additive, simp]
theorem card_cartesianMidMulEmbed [One G₁] [One G₃] (X : Finset G₂) :
    #(cartesianMidMulEmbed X : Finset (G₁ × G₂ × G₃)) = #X :=
  card_map _

/-- Canonical embedding of a finite subset of `G₃` into `G₁ × G₂ × G₃` as `{1} × {1} × B`. -/
@[expose, to_additive
  /-- Canonical embedding of a finite subset of `G₃` into `G₁ × G₂ × G₃` as `{0} × {0} × B`. -/]
def cartesianRightMulEmbed [One G₁] [One G₂] (B : Finset G₃) : Finset (G₁ × G₂ × G₃) :=
  B.map ⟨fun b ↦ (1, 1, b), fun _ _ h ↦ (Prod.mk.inj (Prod.mk.inj h).2).2⟩

@[to_additive]
theorem cartesianRightMulEmbed_def [One G₁] [One G₂] (B : Finset G₃) :
    (cartesianRightMulEmbed B : Finset (G₁ × G₂ × G₃)) =
      B.map ⟨fun b ↦ (1, 1, b), fun _ _ h ↦ (Prod.mk.inj (Prod.mk.inj h).2).2⟩ :=
  rfl

@[to_additive, simp]
theorem card_cartesianRightMulEmbed [One G₁] [One G₂] (B : Finset G₃) :
    #(cartesianRightMulEmbed B : Finset (G₁ × G₂ × G₃)) = #B :=
  card_map _

@[to_additive]
private lemma mem_cartesianLeftMulEmbed_iff [One G₂] [One G₃] {C : Finset G₁}
    {p : G₁ × G₂ × G₃} :
    p ∈ (cartesianLeftMulEmbed C : Finset (G₁ × G₂ × G₃)) ↔
      ∃ c ∈ C, (c, (1 : G₂), (1 : G₃)) = p :=
  mem_map

@[to_additive]
private lemma mem_cartesianMidMulEmbed_iff [One G₁] [One G₃] {X : Finset G₂}
    {p : G₁ × G₂ × G₃} :
    p ∈ (cartesianMidMulEmbed X : Finset (G₁ × G₂ × G₃)) ↔
      ∃ x ∈ X, ((1 : G₁), x, (1 : G₃)) = p :=
  mem_map

@[to_additive]
private lemma mem_cartesianRightMulEmbed_iff [One G₁] [One G₂] {B : Finset G₃}
    {p : G₁ × G₂ × G₃} :
    p ∈ (cartesianRightMulEmbed B : Finset (G₁ × G₂ × G₃)) ↔
      ∃ b ∈ B, ((1 : G₁), (1 : G₂), b) = p :=
  mem_map

end CartesianEmbeds

section CartesianSharpness

variable {G₁ G₂ G₃ : Type*} [Group G₁] [Group G₂] [Group G₃]
  [DecidableEq G₁] [DecidableEq G₂] [DecidableEq G₃]

@[to_additive]
private lemma card_subset_mul_cartesianRightMulEmbed {X : Finset G₂} {Z : Finset (G₁ × G₂ × G₃)}
    (hZ : Z ⊆ (cartesianMidMulEmbed X : Finset (G₁ × G₂ × G₃))) (B : Finset G₃) :
    #(Z * (cartesianRightMulEmbed B : Finset (G₁ × G₂ × G₃))) = #Z * #B := by
  rw [← card_product Z B]
  refine (card_bij (fun (p : (G₁ × G₂ × G₃) × G₃) _ ↦ p.1 * (1, 1, p.2))
    (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun w hw ↦ ?_)).symm
  · obtain ⟨hp₁, hp₂⟩ := mem_product.mp hp
    exact mul_mem_mul hp₁ (mem_cartesianRightMulEmbed_iff.mpr ⟨p.2, hp₂, rfl⟩)
  · obtain ⟨hp₁, _⟩ := mem_product.mp hp₁
    obtain ⟨hq₁, _⟩ := mem_product.mp hp₂
    obtain ⟨x₁, _, hx₁⟩ := mem_cartesianMidMulEmbed_iff.mp (hZ hp₁)
    obtain ⟨x₂, _, hx₂⟩ := mem_cartesianMidMulEmbed_iff.mp (hZ hq₁)
    rw [← hx₁, ← hx₂] at heq
    have heq' : ((1 : G₁), x₁, p₁.2) = ((1 : G₁), x₂, p₂.2) := by
      simpa using heq
    have h23 : (x₁, p₁.2) = (x₂, p₂.2) := (Prod.mk.inj heq').2
    have hx_eq : x₁ = x₂ := (Prod.mk.inj h23).1
    have hb_eq : p₁.2 = p₂.2 := (Prod.mk.inj h23).2
    refine Prod.ext ?_ hb_eq
    rw [← hx₁, ← hx₂, hx_eq]
  · obtain ⟨u, hu, v, hv, rfl⟩ := mem_mul.mp hw
    obtain ⟨b, hb, rfl⟩ := mem_cartesianRightMulEmbed_iff.mp hv
    exact ⟨(u, b), mem_product.mpr ⟨hu, hb⟩, rfl⟩

/-- Any embedded middle factor `{1} × X × {1}` in `G₁ × G₂ × G₃` has minimal right growth with
respect to `{1} × {1} × B` (every subset expands by the exact factor `#B`). -/
@[to_additive]
theorem isMinimalMulGrowth_cartesianMidMulEmbed (X : Finset G₂) (B : Finset G₃) :
    IsMinimalMulGrowth (cartesianMidMulEmbed X : Finset (G₁ × G₂ × G₃))
      (cartesianRightMulEmbed B : Finset (G₁ × G₂ × G₃)) := by
  intro Z hZ
  rw [card_subset_mul_cartesianRightMulEmbed Subset.rfl B,
    card_subset_mul_cartesianRightMulEmbed hZ B, card_cartesianMidMulEmbed]
  ring_nf
  exact le_rfl

/-- **Cartesian-product sharpness of Petridis's triple-product inequality**: for embedded subsets
`C' = C × {1} × {1}`, `X' = {1} × X × {1}`, and `B' = {1} × {1} × B` in `G₁ × G₂ × G₃`,
`X'` satisfies `IsMinimalMulGrowth X' B'` and achieves exact equality
`#(C' * X' * B') * #X' = #(C' * X') * #(X' * B') = #C * #X ^ 2 * #B`. -/
@[to_additive
  /-- **Cartesian-product sharpness of Petridis's triple-sum inequality**: for embedded subsets
  `C' = C × {0} × {0}`, `X' = {0} × X × {0}`, and `B' = {0} × {0} × B` in `G₁ × G₂ × G₃`,
  `X'` satisfies `IsMinimalAddGrowth X' B'` and achieves exact equality
  `#(C' + X' + B') * #X' = #(C' + X') * #(X' + B') = #C * #X ^ 2 * #B`. -/]
theorem card_triple_mul_cartesian_eq (C : Finset G₁) (X : Finset G₂) (B : Finset G₃) :
    let C' : Finset (G₁ × G₂ × G₃) := cartesianLeftMulEmbed C
    let X' : Finset (G₁ × G₂ × G₃) := cartesianMidMulEmbed X
    let B' : Finset (G₁ × G₂ × G₃) := cartesianRightMulEmbed B
    #(C' * X' * B') * #X' = #(C' * X') * #(X' * B') ∧
      #(C' * X' * B') = #C * #X * #B := by
  dsimp only
  have hXB : #((cartesianMidMulEmbed X : Finset (G₁ × G₂ × G₃)) * cartesianRightMulEmbed B) =
      #X * #B := by
    rw [card_subset_mul_cartesianRightMulEmbed Subset.rfl B, card_cartesianMidMulEmbed]
  have hCX : #((cartesianLeftMulEmbed C : Finset (G₁ × G₂ × G₃)) * cartesianMidMulEmbed X) =
      #C * #X := by
    rw [← card_product C X]
    refine (card_bij (fun (p : G₁ × G₂) _ ↦ (p.1, p.2, (1 : G₃))) (fun p hp ↦ ?_)
      (fun p₁ _ p₂ _ heq ↦ ?_) (fun w hw ↦ ?_)).symm
    · obtain ⟨hc, hx⟩ := mem_product.mp hp
      have hmul : ((p.1, (1 : G₂), (1 : G₃)) * (1, p.2, 1)) = (p.1, p.2, 1) := by simp
      rw [← hmul]
      exact mul_mem_mul (mem_cartesianLeftMulEmbed_iff.mpr ⟨p.1, hc, rfl⟩)
        (mem_cartesianMidMulEmbed_iff.mpr ⟨p.2, hx, rfl⟩)
    · simp only [Prod.mk.injEq] at heq
      ext
      · exact heq.1
      · exact heq.2.1
    · obtain ⟨u, hu, v, hv, rfl⟩ := mem_mul.mp hw
      obtain ⟨c, hc, rfl⟩ := mem_cartesianLeftMulEmbed_iff.mp hu
      obtain ⟨x, hx, rfl⟩ := mem_cartesianMidMulEmbed_iff.mp hv
      exact ⟨(c, x), mem_product.mpr ⟨hc, hx⟩, by simp⟩
  have hCXB : #((cartesianLeftMulEmbed C : Finset (G₁ × G₂ × G₃)) *
      cartesianMidMulEmbed X * cartesianRightMulEmbed B) = #C * #X * #B := by
    have hprod : #C * #X * #B = #((C ×ˢ X) ×ˢ B) := by
      rw [card_product, card_product]
    rw [hprod]
    refine (card_bij (fun (p : (G₁ × G₂) × G₃) _ ↦ (p.1.1, p.1.2, p.2)) (fun p hp ↦ ?_)
      (fun p₁ _ p₂ _ heq ↦ ?_) (fun w hw ↦ ?_)).symm
    · obtain ⟨hcx, hb⟩ := mem_product.mp hp
      obtain ⟨hc, hx⟩ := mem_product.mp hcx
      have hmul : ((p.1.1, (1 : G₂), (1 : G₃)) * (1, p.1.2, 1) * (1, 1, p.2)) =
          (p.1.1, p.1.2, p.2) := by simp
      rw [← hmul]
      exact mul_mem_mul (mul_mem_mul (mem_cartesianLeftMulEmbed_iff.mpr ⟨p.1.1, hc, rfl⟩)
        (mem_cartesianMidMulEmbed_iff.mpr ⟨p.1.2, hx, rfl⟩))
        (mem_cartesianRightMulEmbed_iff.mpr ⟨p.2, hb, rfl⟩)
    · simp only [Prod.mk.injEq] at heq
      ext
      · exact heq.1
      · exact heq.2.1
      · exact heq.2.2
    · obtain ⟨uv, huv, w₃, hw₃, rfl⟩ := mem_mul.mp hw
      obtain ⟨u, hu, v, hv, rfl⟩ := mem_mul.mp huv
      obtain ⟨c, hc, rfl⟩ := mem_cartesianLeftMulEmbed_iff.mp hu
      obtain ⟨x, hx, rfl⟩ := mem_cartesianMidMulEmbed_iff.mp hv
      obtain ⟨b, hb, rfl⟩ := mem_cartesianRightMulEmbed_iff.mp hw₃
      exact ⟨((c, x), b), mem_product.mpr ⟨mem_product.mpr ⟨hc, hx⟩, hb⟩, by simp⟩
  rw [hCXB, hCX, hXB, card_cartesianMidMulEmbed]
  exact ⟨by ring, rfl⟩

end CartesianSharpness

/-! ### 4. Uniform Abelian Plünnecke–Ruzsa Inequalities over `ℝ` -/

section AbelianPluennecke

variable {G : Type*} [CommGroup G] [DecidableEq G]

/-- In a commutative group, any `IsMinimalMulGrowth X B` set with `#(X * B) ≤ α * #X` satisfies
`#(X * B ^ h) ≤ α ^ h * #X` for every `h : ℕ`. -/
@[to_additive
  /-- In an additive commutative group, any `IsMinimalAddGrowth X B` set with `#(X + B) ≤ α * #X`
  satisfies `#(X + h • B) ≤ α ^ h * #X` for every `h : ℕ`. -/]
theorem IsMinimalMulGrowth.card_mul_pow_le_of_le {X B : Finset G} {α : ℝ}
    (hX : IsMinimalMulGrowth X B) (hXB : (#(X * B) : ℝ) ≤ α * (#X : ℝ)) (h : ℕ) :
    (#(X * B ^ h) : ℝ) ≤ α ^ h * (#X : ℝ) := by
  obtain rfl | hX_ne := X.eq_empty_or_nonempty
  · simp
  · have hX_pos : (0 : ℝ) < #X := Nat.cast_pos.mpr hX_ne.card_pos
    have hα_nonneg : 0 ≤ α := by
      have h0 : (0 : ℝ) ≤ α * (#X : ℝ) := le_trans (Nat.cast_nonneg _) hXB
      exact nonneg_of_mul_nonneg_left h0 hX_pos
    induction h with
    | zero => simp
    | succ n ih =>
      have hcomm : X * B ^ (n + 1) = B ^ n * X * B := by
        rw [pow_succ, ← mul_assoc, mul_comm X (B ^ n)]
      rw [hcomm, pow_succ']
      calc
        (#(B ^ n * X * B) : ℝ) ≤ α * (#(B ^ n * X) : ℝ) :=
            hX.card_mul_mul_le_of_le hXB (B ^ n)
        _ = α * (#(X * B ^ n) : ℝ) := by rw [mul_comm (B ^ n) X]
        _ ≤ α * (α ^ n * (#X : ℝ)) := mul_le_mul_of_nonneg_left ih hα_nonneg
        _ = α * α ^ n * (#X : ℝ) := by ring

/-- **Uniform Plünnecke inequality over `ℝ`**: in a commutative group, if `A` is nonempty and
`#(A * B) ≤ α * #A`, then there exists a single nonempty `X ⊆ A` such that
`#(X * B ^ h) ≤ α ^ h * #X` holds simultaneously for all `h : ℕ`. -/
@[to_additive
  /-- **Uniform Plünnecke sumset inequality over `ℝ`**: in an additive commutative group, if `A`
  is nonempty and `#(A + B) ≤ α * #A`, then there exists a single nonempty `X ⊆ A` such that
  `#(X + h • B) ≤ α ^ h * #X` holds simultaneously for all `h : ℕ`. -/]
theorem exists_nonempty_forall_card_mul_pow_le {A B : Finset G} {α : ℝ}
    (hA : A.Nonempty) (hAB : (#(A * B) : ℝ) ≤ α * (#A : ℝ)) :
    ∃ X ⊆ A, X.Nonempty ∧ ∀ h : ℕ, (#(X * B ^ h) : ℝ) ≤ α ^ h * (#X : ℝ) := by
  obtain ⟨X, hX_ne, hX_min⟩ := exists_nonempty_isSubsetMinimalMulGrowth hA B
  exact ⟨X, hX_min.subset, hX_ne,
    hX_min.isMinimalMulGrowth.card_mul_pow_le_of_le (hX_min.card_mul_le_of_le hAB)⟩

/-- **Plünnecke self-power corollary**: in a commutative group, if `A` is nonempty and
`#(A * A) ≤ α * #A`, then `#(A ^ h) ≤ α ^ h * #A` for all `h : ℕ`. -/
@[to_additive
  /-- **Plünnecke self-sumset corollary**: in an additive commutative group, if `A` is nonempty and
  `#(A + A) ≤ α * #A`, then `#(h • A) ≤ α ^ h * #A` for all `h : ℕ`. -/]
theorem card_pow_le_of_card_mul_self_le {A : Finset G} {α : ℝ}
    (hA : A.Nonempty) (hAA : (#(A * A) : ℝ) ≤ α * (#A : ℝ)) (h : ℕ) :
    (#(A ^ h) : ℝ) ≤ α ^ h * (#A : ℝ) := by
  obtain ⟨X, hXA, ⟨x, hxX⟩, hpow⟩ := exists_nonempty_forall_card_mul_pow_le hA hAA
  have hA_pos : (0 : ℝ) < #A := Nat.cast_pos.mpr hA.card_pos
  have hα_nonneg : 0 ≤ α :=
    nonneg_of_mul_nonneg_left (le_trans (Nat.cast_nonneg _) hAA) hA_pos
  have hsub : {x} * A ^ h ⊆ X * A ^ h := mul_subset_mul (singleton_subset_iff.mpr hxX) Subset.rfl
  have hcard_eq : #({x} * A ^ h) = #(A ^ h) := by
    refine (card_bij (fun a _ ↦ x * a) (fun a ha ↦ mul_mem_mul (mem_singleton_self x) ha)
      (fun _ _ _ _ h ↦ mul_left_cancel h) ?_).symm
    intro w hw
    obtain ⟨u, hu, a, ha, rfl⟩ := mem_mul.mp hw
    rw [mem_singleton.mp hu]
    exact ⟨a, ha, rfl⟩
  calc
    (#(A ^ h) : ℝ) = (#({x} * A ^ h) : ℝ) := by rw [hcard_eq]
    _ ≤ (#(X * A ^ h) : ℝ) := Nat.cast_le.mpr (card_le_card hsub)
    _ ≤ α ^ h * (#X : ℝ) := hpow h
    _ ≤ α ^ h * (#A : ℝ) :=
        mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hXA)) (pow_nonneg hα_nonneg h)

/-- Helper for Ruzsa's quotient-power inequality when `1 ≤ k + l`. -/
@[to_additive]
private lemma card_pow_div_pow_le_of_pos {A B : Finset G} {α : ℝ}
    (hA : A.Nonempty) (hAB : (#(A * B) : ℝ) ≤ α * (#A : ℝ)) {k l : ℕ} (hkl : 1 ≤ k + l) :
    (#(B ^ k / B ^ l) : ℝ) ≤ α ^ (k + l) * (#A : ℝ) := by
  have hA_pos : (0 : ℝ) < #A := Nat.cast_pos.mpr hA.card_pos
  have hα_nonneg : 0 ≤ α :=
    nonneg_of_mul_nonneg_left (le_trans (Nat.cast_nonneg _) hAB) hA_pos
  obtain rfl | _hB := B.eq_empty_or_nonempty
  · have hemp : ((∅ : Finset G) ^ k / (∅ : Finset G) ^ l) = ∅ := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · have hl : l ≠ 0 := by omega
        rw [empty_pow hl, div_empty]
      · rw [empty_pow hk.ne', empty_div]
    rw [hemp, card_empty, Nat.cast_zero]
    exact mul_nonneg (pow_nonneg hα_nonneg (k + l)) (Nat.cast_nonneg _)
  · obtain ⟨X, hXA, hX_ne, hpow⟩ := exists_nonempty_forall_card_mul_pow_le hA hAB
    have hX_pos : (0 : ℝ) < #X := Nat.cast_pos.mpr hX_ne.card_pos
    have htri_nat : #(B ^ k / B ^ l) * #X ≤ #(B ^ k * X) * #(B ^ l * X) :=
      ruzsa_triangle_inequality_div_mul_mul (B ^ k) X (B ^ l)
    have htri : (#(B ^ k / B ^ l) : ℝ) * (#X : ℝ) ≤
        (#(X * B ^ k) : ℝ) * (#(X * B ^ l) : ℝ) := by
      rw [mul_comm X (B ^ k), mul_comm X (B ^ l)]
      exact_mod_cast htri_nat
    have hmul : (#(B ^ k / B ^ l) : ℝ) * (#X : ℝ) ≤
        (α ^ (k + l) * (#A : ℝ)) * (#X : ℝ) := by
      calc
        (#(B ^ k / B ^ l) : ℝ) * (#X : ℝ) ≤ (#(X * B ^ k) : ℝ) * (#(X * B ^ l) : ℝ) := htri
        _ ≤ (α ^ k * (#X : ℝ)) * (α ^ l * (#X : ℝ)) :=
            mul_le_mul (hpow k) (hpow l) (Nat.cast_nonneg _)
              (mul_nonneg (pow_nonneg hα_nonneg k) (Nat.cast_nonneg _))
        _ = α ^ (k + l) * (#X : ℝ) * (#X : ℝ) := by rw [pow_add]; ring
        _ ≤ α ^ (k + l) * (#A : ℝ) * (#X : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hXA))
                (pow_nonneg hα_nonneg (k + l)))
              (Nat.cast_nonneg _)
    exact le_of_mul_le_mul_right hmul hX_pos

/-- **Ruzsa's quotient-power inequality over `ℝ`**: in a commutative group, if `A` is nonempty and
`#(A * B) ≤ α * #A`, then `#(B ^ k / B ^ l) ≤ α ^ (k + l) * #A` for all `k l : ℕ`. -/
@[to_additive
  /-- **Ruzsa's sum-difference inequality over `ℝ`**: in an additive commutative group, if `A` is
  nonempty and `#(A + B) ≤ α * #A`, then `#(k • B - l • B) ≤ α ^ (k + l) * #A` for all
  `k l : ℕ`. -/]
theorem card_pow_div_pow_le_of_card_mul_le {A B : Finset G} {α : ℝ}
    (hA : A.Nonempty) (hAB : (#(A * B) : ℝ) ≤ α * (#A : ℝ)) (k l : ℕ) :
    (#(B ^ k / B ^ l) : ℝ) ≤ α ^ (k + l) * (#A : ℝ) := by
  rcases Nat.eq_zero_or_pos (k + l) with hzero | hpos
  · have hk : k = 0 := by omega
    have hl : l = 0 := by omega
    subst hk hl
    have h1 : #(1 / 1 : Finset G) = 1 := by simp
    simp only [Nat.add_zero, pow_zero, one_mul, pow_zero B, h1, Nat.cast_one]
    exact_mod_cast hA.card_pos
  · exact card_pow_div_pow_le_of_pos hA hAB hpos

end AbelianPluennecke

end Finset

end PaperLib
