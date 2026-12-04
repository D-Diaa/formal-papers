module

public import PaperLib.ModelTheory.Arithmetic.PeanoTheory
public import Mathlib.ModelTheory.Ultraproducts
public import Mathlib.Order.Filter.Ultrafilter.Basic

import Mathlib.ModelTheory.Skolem

/-!
# Nonstandard Models of Arithmetic, Ultrapowers, and Henkin's Order-Type Theorem

This module develops true arithmetic `FirstOrder.Arithmetic.trueArithmetic`
($\mathrm{Th}_{\mathcal{L}_{\mathrm{arith}}}(\mathbb{N})$) and sound first-order arithmetic theories
over `FirstOrder.Language.arithmetic` (`(0, 1, +, *, ≤)`), constructs proper elementary end
extensions of `ℕ` via ultrapowers over nonprincipal ultrafilters extending `Filter.cofinite` (such
as `Filter.hyperfilter ℕ`), applies downward and upward Löwenheim–Skolem to establish the existence
of countable and arbitrary infinite-cardinality nonstandard models of `trueArithmetic` and
`peanoTheory` (refuting $\aleph_0$-categoricity for `peanoTheory`, `trueArithmetic`, and every sound
arithmetic theory), and proves Henkin's `ℕ ⊕ₗ (ℚ ×ₗ ℤ)` order-type theorem for countable nonstandard
models of `paMinusTheory` + `paritySentence`, `peanoTheory`, and `trueArithmetic`.

## Main declarations

- `FirstOrder.Arithmetic.trueArithmetic`, `FirstOrder.Arithmetic.mem_trueArithmetic_iff`,
  `FirstOrder.Arithmetic.trueArithmetic_isComplete`, `Nat.models_trueArithmetic`,
  `FirstOrder.Arithmetic.paMinusTheory_subset_trueArithmetic`,
  `FirstOrder.Arithmetic.peanoTheory_subset_trueArithmetic`,
  `FirstOrder.Arithmetic.instModelsPeanoOfModelsTrueArithmetic`,
  `FirstOrder.Arithmetic.paritySentence_mem_trueArithmetic`,
  `FirstOrder.Arithmetic.subset_trueArithmetic_of_nat_models`,
  `FirstOrder.Arithmetic.models_of_models_trueArithmetic`,
  `FirstOrder.Arithmetic.elementarilyEquivalent_nat_iff_models_trueArithmetic`: true arithmetic
  $\mathrm{Th}_{\mathcal{L}_{\mathrm{arith}}}(\mathbb{N})$, completeness, containment of
  `paMinusTheory`, `peanoTheory`, `paritySentence`, and arbitrary sound theories `[ℕ ⊨ T]`, and the
  elementary equivalence characterization `ℕ ≅[Language.arithmetic] M ↔ M ⊨ trueArithmetic`.
- `FirstOrder.Arithmetic.ultrapowerElementaryEmbedding`, `FirstOrder.Arithmetic.ultrapowerDiag`,
  `FirstOrder.Arithmetic.ultrapowerElementaryEmbedding_toEmbedding_eq_standardEmbedding`,
  `FirstOrder.Arithmetic.standardEmbedding_lt_ultrapowerDiag_of_le_cofinite`,
  `FirstOrder.Arithmetic.ultrapowerDiag_notMem_range_standardEmbedding_of_le_cofinite`,
  `FirstOrder.Arithmetic.isProperEndExtension_ultrapowerElementaryEmbedding_of_le_cofinite`,
  `FirstOrder.Arithmetic.isProperEndExtension_hyperfilter_nat`: canonical diagonal elementary
  embedding into `(u : Filter ℕ).Product (fun _ ↦ ℕ)`, agreement with `standardEmbedding`, the
  diagonal nonstandard witness `[id]_u`, strict dominance over standard numerals when
  `(u : Filter ℕ) ≤ Filter.cofinite`, and proper elementary end extension (including the
  `Filter.hyperfilter ℕ` specialization).
- `FirstOrder.Arithmetic.infinite_of_models_paMinus`,
  `FirstOrder.Arithmetic.isEmpty_equiv_nat_of_not_surjective_standardEmbedding`,
  `FirstOrder.Arithmetic.not_wellFoundedLT_of_not_surjective_standardEmbedding`,
  `FirstOrder.Arithmetic.exists_countable_nonstandard_model_trueArithmetic`,
  `FirstOrder.Arithmetic.not_aleph0_categorical_of_nat_models`,
  `FirstOrder.Arithmetic.not_aleph0_categorical_peanoTheory`,
  `FirstOrder.Arithmetic.not_aleph0_categorical_trueArithmetic`,
  `FirstOrder.Arithmetic.not_aleph0_categorical_paMinusTheory`: infinitude, non-isomorphism with
  `ℕ`, ill-foundedness of `<` on nonstandard models, countable nonstandard elementary models of
  `trueArithmetic` and `peanoTheory`, and failure of $\aleph_0$-categoricity for `peanoTheory`,
  `trueArithmetic`, and every sound arithmetic theory.
- `FirstOrder.Arithmetic.not_surjective_standardEmbedding_of_aleph0_lt_card`,
  `FirstOrder.Arithmetic.exists_nonstandard_model_trueArithmetic_card_eq`,
  `FirstOrder.Arithmetic.exists_nonstandard_model_peanoTheory_card_eq`,
  `FirstOrder.Arithmetic.exists_nonstandard_model_of_nat_models_card_eq`: automatic nonstandardness
  of uncountable models of `paMinusTheory` and existence of nonstandard models of `trueArithmetic`
  and `peanoTheory` in every infinite cardinality `κ ≥ ℵ₀` across all universes.
- `FirstOrder.Arithmetic.henkin_orderIso_of_compatible_paMinus_and_parity`,
  `FirstOrder.Arithmetic.henkin_orderIso_of_models_paMinus_and_parity`,
  `FirstOrder.Arithmetic.henkin_orderIso_of_compatible_peanoTheory`,
  `FirstOrder.Arithmetic.henkin_orderIso_of_models_peanoTheory`,
  `FirstOrder.Arithmetic.henkin_orderIso_of_models_trueArithmetic`: Henkin's countable order-type
  theorem `Nonempty (M ≃o ℕ ⊕ₗ (ℚ ×ₗ ℤ))` for compatible and abstract countable nonstandard models
  of `paMinusTheory` + `paritySentence`, `peanoTheory`, and `trueArithmetic` (re-exporting
  `FirstOrder.Arithmetic.hasParityDivision_of_models_paritySentence` from `PeanoTheory`).
-/

@[expose] public section

namespace FirstOrder.Arithmetic

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Filter Cardinal

/-! ### 1. True Arithmetic `trueArithmetic` and Sound Arithmetic Theories -/

/-- *True arithmetic* $\mathrm{Th}_{\mathcal{L}_{\mathrm{arith}}}(\mathbb{N})$: the complete
first-order theory of the standard natural numbers `(ℕ, 0, 1, +, *, ≤)` in `Language.arithmetic`. -/
def trueArithmetic : Language.arithmetic.Theory :=
  Language.completeTheory Language.arithmetic ℕ

/-- Definitional equation unfolding `trueArithmetic`. -/
theorem trueArithmetic_def :
    trueArithmetic = Language.completeTheory Language.arithmetic ℕ := rfl

/-- Membership characterization for `trueArithmetic`: a sentence belongs to `trueArithmetic` iff
it holds in `ℕ`. -/
@[simp, grind =] theorem mem_trueArithmetic_iff {σ : Language.arithmetic.Sentence} :
    σ ∈ trueArithmetic ↔ ℕ ⊨ σ := Iff.rfl

/-- True arithmetic `trueArithmetic` is a complete satisfiable `Language.arithmetic`-theory. -/
theorem trueArithmetic_isComplete : trueArithmetic.IsComplete :=
  completeTheory.isComplete Language.arithmetic ℕ

/-- True arithmetic `trueArithmetic` is maximal among consistent `Language.arithmetic`-theories. -/
theorem trueArithmetic_isMaximal : trueArithmetic.IsMaximal :=
  completeTheory.isMaximal Language.arithmetic ℕ

end FirstOrder.Arithmetic

namespace Nat

/-- The standard natural numbers `ℕ` model `FirstOrder.Arithmetic.trueArithmetic`. -/
instance models_trueArithmetic : ℕ ⊨ FirstOrder.Arithmetic.trueArithmetic :=
  FirstOrder.Arithmetic.trueArithmetic_def ▸
    (inferInstance : ℕ ⊨ FirstOrder.Language.completeTheory FirstOrder.Language.arithmetic ℕ)

end Nat

namespace FirstOrder.Arithmetic

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Filter Cardinal

/-- Every first-order `Language.arithmetic`-theory `T` satisfied by `ℕ` (a *sound* arithmetic
theory) is contained in `trueArithmetic`. -/
theorem subset_trueArithmetic_of_nat_models (T : Language.arithmetic.Theory) [ℕ ⊨ T] :
    T ⊆ trueArithmetic := by
  rw [trueArithmetic_def]; exact Theory.completeTheory.subset

/-- Robinson's base theory `paMinusTheory` ($\mathsf{PA}^-$) is a subtheory of `trueArithmetic`. -/
theorem paMinusTheory_subset_trueArithmetic : paMinusTheory ⊆ trueArithmetic :=
  subset_trueArithmetic_of_nat_models paMinusTheory

/-- The parity division sentence `paritySentence` belongs to `trueArithmetic`. -/
theorem paritySentence_mem_trueArithmetic : paritySentence ∈ trueArithmetic :=
  mem_trueArithmetic_iff.mpr not_entails_paritySentence_paMinusTheory.1.2

/-- Every model `M ⊨ trueArithmetic` models any sound arithmetic theory `T` (`[ℕ ⊨ T]`). -/
theorem models_of_models_trueArithmetic {M : Type*} [Language.arithmetic.Structure M]
    [hM : M ⊨ trueArithmetic] (T : Language.arithmetic.Theory) [ℕ ⊨ T] : M ⊨ T :=
  hM.mono (subset_trueArithmetic_of_nat_models T)

/-- First-order Peano arithmetic `peanoTheory` ($\mathsf{PA}$) is a subtheory of
`trueArithmetic`. -/
theorem peanoTheory_subset_trueArithmetic : peanoTheory ⊆ trueArithmetic :=
  subset_trueArithmetic_of_nat_models peanoTheory

/-- Every model of `trueArithmetic` canonically models `peanoTheory` (and hence `paMinusTheory`). -/
instance instModelsPeanoOfModelsTrueArithmetic (M : Type*) [Language.arithmetic.Structure M]
    [M ⊨ trueArithmetic] : M ⊨ peanoTheory :=
  models_of_models_trueArithmetic peanoTheory

/-- Every model of `trueArithmetic` satisfies `paritySentence`. -/
theorem realize_paritySentence_of_models_trueArithmetic (M : Type*)
    [Language.arithmetic.Structure M] [M ⊨ trueArithmetic] : M ⊨ paritySentence :=
  Theory.realize_sentence_of_mem trueArithmetic paritySentence_mem_trueArithmetic

/-- In any model `M ⊨ trueArithmetic`, sentence realization agrees with truth in `ℕ`. -/
theorem realize_sentence_iff_nat_of_models_trueArithmetic (M : Type*)
    [Language.arithmetic.Structure M] [hM : M ⊨ trueArithmetic]
    (σ : Language.arithmetic.Sentence) : M ⊨ σ ↔ ℕ ⊨ σ := by
  have : M ⊨ Language.completeTheory Language.arithmetic ℕ := trueArithmetic_def ▸ hM
  exact realize_iff_of_model_completeTheory ℕ M σ

/-- An `Language.arithmetic`-structure `M` is elementarily equivalent to `ℕ` if and only if `M`
models `trueArithmetic`. -/
theorem elementarilyEquivalent_nat_iff_models_trueArithmetic {M : Type*}
    [Language.arithmetic.Structure M] :
    (ℕ ≅[Language.arithmetic] M) ↔ M ⊨ trueArithmetic :=
  ⟨fun h ↦ by rw [trueArithmetic_def]; exact h.theory_model,
   fun hM ↦ elementarilyEquivalent_iff.mpr fun σ ↦
     (@realize_sentence_iff_nat_of_models_trueArithmetic M _ hM σ).symm⟩

/-! ### 2. Ultrapower Proper Elementary End Extension -/

/-- Canonical diagonal elementary embedding `ℕ ↪ₑ[Language.arithmetic] (u : Filter ℕ).Product
(fun _ ↦ ℕ)` sending `m : ℕ` to the equivalence class of the constant sequence `fun _ ↦ m`, via
Łoś's theorem. -/
def ultrapowerElementaryEmbedding (u : Ultrafilter ℕ) :
    ℕ ↪ₑ[Language.arithmetic] (u : Filter ℕ).Product (fun _ : ℕ ↦ ℕ) where
  toFun m := (fun _ : ℕ ↦ m : (u : Filter ℕ).Product (fun _ : ℕ ↦ ℕ))
  map_formula' _ φ x :=
    (Ultraproduct.realize_formula_cast (u := u) (M := fun _ : ℕ ↦ ℕ) φ
      (fun i _ ↦ x i)).trans eventually_const

/-- Pointwise evaluation of `ultrapowerElementaryEmbedding u` at `n : ℕ` is the class of the
constant sequence `fun _ ↦ n`. -/
@[simp, grind =] theorem ultrapowerElementaryEmbedding_apply (u : Ultrafilter ℕ) (n : ℕ) :
    ultrapowerElementaryEmbedding u n =
      (fun _ : ℕ ↦ n : (u : Filter ℕ).Product (fun _ : ℕ ↦ ℕ)) := rfl

/-- For every ultrafilter `u : Ultrafilter ℕ`, the ultrapower `(u : Filter ℕ).Product (fun _ ↦ ℕ)`
is elementarily equivalent to `ℕ` over `Language.arithmetic`. -/
theorem elementarilyEquivalent_nat_ultrapower (u : Ultrafilter ℕ) :
    ℕ ≅[Language.arithmetic] (u : Filter ℕ).Product (fun _ : ℕ ↦ ℕ) :=
  (ultrapowerElementaryEmbedding u).elementarilyEquivalent

/-- For every ultrafilter `u : Ultrafilter ℕ`, the ultrapower `(u : Filter ℕ).Product (fun _ ↦ ℕ)`
models `trueArithmetic` (and hence `paMinusTheory` and every sound arithmetic theory). -/
instance instModelsTrueArithmeticUltrapower (u : Ultrafilter ℕ) :
    (u : Filter ℕ).Product (fun _ : ℕ ↦ ℕ) ⊨ trueArithmetic :=
  ((ultrapowerElementaryEmbedding u).theory_model_iff trueArithmetic).mp inferInstance

/-- The diagonal nonstandard candidate `[id]_u` in the ultrapower
`(u : Filter ℕ).Product (fun _ ↦ ℕ)`, represented by the identity sequence `id : ℕ → ℕ`. -/
def ultrapowerDiag (u : Ultrafilter ℕ) : (u : Filter ℕ).Product (fun _ : ℕ ↦ ℕ) :=
  ((id : ℕ → ℕ) : (u : Filter ℕ).Product (fun _ : ℕ ↦ ℕ))

/-- Definitional equation unfolding `ultrapowerDiag u`. -/
theorem ultrapowerDiag_def (u : Ultrafilter ℕ) :
    ultrapowerDiag u = ((id : ℕ → ℕ) : (u : Filter ℕ).Product (fun _ : ℕ ↦ ℕ)) := rfl

private lemma eq_standardEmbedding_comp {M N : Type*}
    [Language.arithmetic.Structure M] [Language.arithmetic.Structure N]
    [M ⊨ paMinusTheory] [N ⊨ paMinusTheory]
    (f : M ↪[Language.arithmetic] N) (n : ℕ) :
    f (standardEmbedding M n) = standardEmbedding N n := by
  let _ := commSemiringOfPaMinus N
  let _ := linearOrderOfPaMinus N
  let _ := compatibleArithmeticOfPaMinus N
  let _ := isStrictOrderedRingOfPaMinus N
  exact (eq_standardEmbeddingOfDiscrete_of_homClass (M := N)
    (f.comp (standardEmbedding M)) n).trans
    (eq_standardEmbeddingOfDiscrete_of_homClass (M := N) (standardEmbedding N) n).symm

/-- The underlying `Language.arithmetic`-embedding of `ultrapowerElementaryEmbedding u` coincides
identically with `standardEmbedding ((u : Filter ℕ).Product (fun _ ↦ ℕ))`. -/
theorem ultrapowerElementaryEmbedding_toEmbedding_eq_standardEmbedding (u : Ultrafilter ℕ) :
    (ultrapowerElementaryEmbedding u).toEmbedding =
      standardEmbedding ((u : Filter ℕ).Product (fun _ : ℕ ↦ ℕ)) := by
  ext n
  simpa only [standardEmbedding_apply, Nat.cast_id] using
    eq_standardEmbedding_comp (ultrapowerElementaryEmbedding u).toEmbedding n

/-- Pointwise evaluation of `ultrapowerElementaryEmbedding u` agrees with `standardEmbedding`. -/
theorem ultrapowerElementaryEmbedding_eq_standardEmbedding_apply (u : Ultrafilter ℕ) (n : ℕ) :
    ultrapowerElementaryEmbedding u n =
      standardEmbedding ((u : Filter ℕ).Product (fun _ : ℕ ↦ ℕ)) n := by
  rw [← ElementaryEmbedding.coe_toEmbedding,
    ultrapowerElementaryEmbedding_toEmbedding_eq_standardEmbedding]

/-- In the ultrapower `(u : Filter ℕ).Product (fun _ ↦ ℕ)`, the order relation `leSymb` holds
between `[f]_u` and `[g]_u` if and only if `f i ≤ g i` holds `u`-almost everywhere. -/
theorem ultrapower_relMap_leSymb_iff (u : Ultrafilter ℕ) (f g : ℕ → ℕ) :
    RelMap (leSymb : Language.arithmetic.Relations 2)
      ![(f : (u : Filter ℕ).Product (fun _ : ℕ ↦ ℕ)),
        (g : (u : Filter ℕ).Product (fun _ : ℕ ↦ ℕ))] ↔
      ∀ᶠ i in (u : Filter ℕ), f i ≤ g i := by
  have h := Ultraproduct.realize_formula_cast (u := u) (M := fun _ : ℕ ↦ ℕ)
    ((leSymb : Language.arithmetic.Relations 2).formula₂ (.var 0) (.var 1)) ![f, g]
  simpa only [Formula.realize_rel₂, Term.realize_var, Matrix.cons_val_zero, Matrix.cons_val_one,
    relMap_leSymb] using h

/-- For every ultrafilter `u : Ultrafilter ℕ`, `ultrapowerElementaryEmbedding u` is an elementary
end extension of `ℕ` (with `LE` induced via `leOfStructure`). -/
theorem isEndExtension_ultrapowerElementaryEmbedding (u : Ultrafilter ℕ) :
    @ElementaryEmbedding.IsEndExtension _ ℕ
      ((u : Filter ℕ).Product (fun _ : ℕ ↦ ℕ)) _ _
      (leOfStructure ((u : Filter ℕ).Product (fun _ : ℕ ↦ ℕ)))
      (ultrapowerElementaryEmbedding u) := by
  let P := (u : Filter ℕ).Product (fun _ : ℕ ↦ ℕ)
  let _ := leOfStructure P
  rw [ElementaryEmbedding.isEndExtension_def,
    ultrapowerElementaryEmbedding_toEmbedding_eq_standardEmbedding u]
  exact isEndExtension_standardEmbedding_of_structure P

/-- Whenever `(u : Filter ℕ) ≤ Filter.cofinite`, the diagonal element `ultrapowerDiag u` strictly
dominates every standard numeral `standardEmbedding _ n` in `linearOrderOfPaMinus`. -/
theorem standardEmbedding_lt_ultrapowerDiag_of_le_cofinite {u : Ultrafilter ℕ}
    (hu : (u : Filter ℕ) ≤ cofinite) (n : ℕ) :
    let _ := linearOrderOfPaMinus ((u : Filter ℕ).Product (fun _ : ℕ ↦ ℕ))
    standardEmbedding ((u : Filter ℕ).Product (fun _ : ℕ ↦ ℕ)) n < ultrapowerDiag u := by
  dsimp only
  let P := (u : Filter ℕ).Product (fun _ : ℕ ↦ ℕ)
  let _ := linearOrderOfPaMinus P
  let _ := commSemiringOfPaMinus P
  let _ := compatibleArithmeticOfPaMinus P
  have hle_iff : ∀ a b : P, a ≤ b ↔
      RelMap (leSymb : Language.arithmetic.Relations 2) ![a, b] := fun a b ↦ by simp
  have hlt_iff : ∀ a b : P, a < b ↔
      RelMap (leSymb : Language.arithmetic.Relations 2) ![a, b] ∧
        ¬ RelMap (leSymb : Language.arithmetic.Relations 2) ![b, a] := fun a b ↦ by
    rw [lt_iff_le_not_ge, hle_iff, hle_iff]
  rw [hlt_iff]
  have hcast : standardEmbedding P n = (fun _ : ℕ ↦ n : P) :=
    (ultrapowerElementaryEmbedding_eq_standardEmbedding_apply u n).symm
  have h1 : RelMap (leSymb : Language.arithmetic.Relations 2)
      ![standardEmbedding P n, ultrapowerDiag u] ↔ ∀ᶠ i in (u : Filter ℕ), n ≤ i := by
    rw [hcast, ultrapowerDiag_def]; exact ultrapower_relMap_leSymb_iff u (fun _ ↦ n) id
  have h2 : RelMap (leSymb : Language.arithmetic.Relations 2)
      ![ultrapowerDiag u, standardEmbedding P n] ↔ ∀ᶠ i in (u : Filter ℕ), i ≤ n := by
    rw [hcast, ultrapowerDiag_def]; exact ultrapower_relMap_leSymb_iff u id (fun _ ↦ n)
  rw [h1, h2]
  have hgt : ∀ᶠ i in (u : Filter ℕ), n < i := by
    refine hu ?_; rw [Nat.cofinite_eq_atTop]; exact eventually_gt_atTop n
  refine ⟨hgt.mono fun _ hi ↦ hi.le, fun hge ↦ ?_⟩
  obtain ⟨i, hi₁, hi₂⟩ := (hge.and hgt).exists
  exact hi₂.not_ge hi₁

/-- Whenever `(u : Filter ℕ) ≤ Filter.cofinite`, the diagonal element `ultrapowerDiag u` lies
outside `Set.range (standardEmbedding _)`. -/
theorem ultrapowerDiag_notMem_range_standardEmbedding_of_le_cofinite {u : Ultrafilter ℕ}
    (hu : (u : Filter ℕ) ≤ cofinite) :
    ultrapowerDiag u ∉
      Set.range (standardEmbedding ((u : Filter ℕ).Product (fun _ : ℕ ↦ ℕ))) := by
  let _ := linearOrderOfPaMinus ((u : Filter ℕ).Product (fun _ : ℕ ↦ ℕ))
  rintro ⟨n, hn⟩
  exact (standardEmbedding_lt_ultrapowerDiag_of_le_cofinite hu n).ne hn

/-- Whenever `(u : Filter ℕ) ≤ Filter.cofinite`, the canonical diagonal elementary embedding
`ultrapowerElementaryEmbedding u` is a proper elementary end extension of `ℕ`. -/
theorem isProperEndExtension_ultrapowerElementaryEmbedding_of_le_cofinite {u : Ultrafilter ℕ}
    (hu : (u : Filter ℕ) ≤ cofinite) :
    @ElementaryEmbedding.IsProperEndExtension _ ℕ
      ((u : Filter ℕ).Product (fun _ : ℕ ↦ ℕ)) _ _
      (leOfStructure ((u : Filter ℕ).Product (fun _ : ℕ ↦ ℕ)))
      (ultrapowerElementaryEmbedding u) := by
  let P := (u : Filter ℕ).Product (fun _ : ℕ ↦ ℕ)
  let _ := leOfStructure P
  rw [ElementaryEmbedding.isProperEndExtension_def,
    ultrapowerElementaryEmbedding_toEmbedding_eq_standardEmbedding u,
    Embedding.isProperEndExtension_iff]
  refine ⟨isEndExtension_standardEmbedding_of_structure P, fun hsurj ↦ ?_⟩
  obtain ⟨n, hn⟩ := hsurj (ultrapowerDiag u)
  exact ultrapowerDiag_notMem_range_standardEmbedding_of_le_cofinite hu ⟨n, hn⟩

/-- Over `Filter.hyperfilter ℕ`, the canonical diagonal elementary embedding
`ultrapowerElementaryEmbedding (hyperfilter ℕ)` is a proper elementary end extension of `ℕ`. -/
theorem isProperEndExtension_hyperfilter_nat :
    @ElementaryEmbedding.IsProperEndExtension _ ℕ
      ((hyperfilter ℕ : Filter ℕ).Product (fun _ : ℕ ↦ ℕ)) _ _
      (leOfStructure ((hyperfilter ℕ : Filter ℕ).Product (fun _ : ℕ ↦ ℕ)))
      (ultrapowerElementaryEmbedding (hyperfilter ℕ)) :=
  isProperEndExtension_ultrapowerElementaryEmbedding_of_le_cofinite hyperfilter_le_cofinite

/-- Contrast on principal ultrafilters: for `(pure n : Ultrafilter ℕ)`, `ultrapowerDiag (pure n)`
equals `standardEmbedding _ n` and hence belongs to `Set.range (standardEmbedding _)`. -/
theorem not_ultrapowerDiag_notMem_range_pure (n : ℕ) :
    ultrapowerDiag (pure n : Ultrafilter ℕ) ∈
      Set.range
        (standardEmbedding (((pure n : Ultrafilter ℕ) : Filter ℕ).Product (fun _ ↦ ℕ))) := by
  refine ⟨n, ?_⟩
  rw [← ultrapowerElementaryEmbedding_eq_standardEmbedding_apply,
    ultrapowerElementaryEmbedding_apply, ultrapowerDiag_def]
  exact Quotient.sound' (by change ∀ᶠ i in (pure n : Filter ℕ), n = i; simp)

/-! ### 3. Countable Nonstandard Elementary Models and Failure of $\aleph_0$-Categoricity -/

/-- Every model `M ⊨ paMinusTheory` is infinite, witnessed by injectivity of `standardEmbedding`. -/
theorem infinite_of_models_paMinus (M : Type*) [Language.arithmetic.Structure M]
    [M ⊨ paMinusTheory] : Infinite M :=
  Infinite.of_injective (standardEmbedding M) (standardEmbedding M).injective

/-- If `M ⊨ paMinusTheory` is nonstandard (`¬ Function.Surjective (standardEmbedding M)`), then `M`
is not `Language.arithmetic`-isomorphic to `ℕ`. -/
theorem isEmpty_equiv_nat_of_not_surjective_standardEmbedding {M : Type*}
    [Language.arithmetic.Structure M] [M ⊨ paMinusTheory]
    (hns : ¬ Function.Surjective (standardEmbedding M)) :
    IsEmpty (ℕ ≃[Language.arithmetic] M) :=
  not_nonempty_iff.mp fun h ↦ hns ((nonempty_equiv_nat_iff_surjective_standardEmbedding M).mp h)

private lemma not_surjective_natCast_of_not_surjective_standardEmbedding {M : Type*}
    [AddMonoidWithOne M] [Mul M] [LE M] [CompatibleArithmetic M] [M ⊨ paMinusTheory]
    (hns : ¬ Function.Surjective (standardEmbedding M)) :
    ¬ Function.Surjective (Nat.cast : ℕ → M) := by
  intro hsurj; apply hns; intro x
  obtain ⟨n, rfl⟩ := hsurj x
  exact ⟨n, standardEmbedding_apply n⟩

/-- In any nonstandard model `M ⊨ paMinusTheory`, the induced strict linear order from
`linearOrderOfPaMinus M` is not well-founded, witnessed by the strictly descending predecessor
orbit `m ↦ a ⊖ m` of any nonstandard element `a`. -/
theorem not_wellFoundedLT_of_not_surjective_standardEmbedding {M : Type*}
    [Language.arithmetic.Structure M] [M ⊨ paMinusTheory]
    (hns : ¬ Function.Surjective (standardEmbedding M)) :
    ¬ @WellFoundedLT M (linearOrderOfPaMinus M).toLT := by
  let _ := commSemiringOfPaMinus M
  let _ := linearOrderOfPaMinus M
  let _ := compatibleArithmeticOfPaMinus M
  let _ := isStrictOrderedRingOfPaMinus M
  let _ := canonicallyOrderedAddOfPaMinus M
  let _ := succAddOrderOfPaMinus M
  obtain ⟨a⟩ := nonstandardElem_nonempty_iff.mpr
    (not_surjective_natCast_of_not_surjective_standardEmbedding hns)
  let f : ℕ → M := fun m ↦ (galaxyOrderIsoInt a (-(m : ℤ)) : M)
  have hf : StrictAnti f := by
    refine strictAnti_nat_of_succ_lt fun m ↦ ?_
    change (galaxyOrderIsoInt a (-((m + 1 : ℕ) : ℤ)) : M) < (galaxyOrderIsoInt a (-(m : ℤ)) : M)
    exact (galaxyOrderIsoInt a).strictMono (by omega : -((m + 1 : ℕ) : ℤ) < -(m : ℤ))
  intro hwf
  exact not_strictAnti_of_wellFoundedLT f hf

/-- **Existence of a Countable Nonstandard Elementary Model of True Arithmetic**: there exists a
countable infinite `Language.arithmetic`-structure `M : Type` that is elementarily equivalent to
`ℕ` (`ℕ ≅[Language.arithmetic] M`, hence `M ⊨ trueArithmetic` and `M ⊨ T` for every sound theory
`[ℕ ⊨ T]`), is nonstandard (`¬ Function.Surjective (standardEmbedding M)` and
`IsEmpty (ℕ ≃[Language.arithmetic] M)`), and has an ill-founded strict order `<`. -/
theorem exists_countable_nonstandard_model_trueArithmetic :
    ∃ (M : Type) (_ : Language.arithmetic.Structure M) (_ : M ⊨ trueArithmetic),
      Countable M ∧ Infinite M ∧ (ℕ ≅[Language.arithmetic] M) ∧
        ¬ Function.Surjective (standardEmbedding M) ∧ IsEmpty (ℕ ≃[Language.arithmetic] M) ∧
        ¬ @WellFoundedLT M (linearOrderOfPaMinus M).toLT := by
  let u := hyperfilter ℕ
  let P := (u : Filter ℕ).Product (fun _ : ℕ ↦ ℕ)
  have _ : Infinite P := infinite_of_models_paMinus P
  obtain ⟨S, hS, hcard⟩ := exists_elementarySubstructure_card_eq Language.arithmetic
    {ultrapowerDiag u} (ℵ₀ : Cardinal.{0}) le_rfl (by simp)
    (by simp [card_arithmetic]) (by simp)
  have hcnt : Countable S := by
    rw [← Cardinal.mk_le_aleph0_iff]; simpa using hcard.le
  have hS_true : S ⊨ trueArithmetic := inferInstance
  have hS_inf : Infinite S := infinite_of_models_paMinus S
  have hS_ee : ℕ ≅[Language.arithmetic] S :=
    elementarilyEquivalent_nat_iff_models_trueArithmetic.mpr hS_true
  have hns : ¬ Function.Surjective (standardEmbedding S) := by
    intro hsurj
    let c : S := ⟨ultrapowerDiag u, hS (Set.mem_singleton _)⟩
    obtain ⟨n, hn⟩ := hsurj c
    have hc : standardEmbedding P n = ultrapowerDiag u := by
      rw [← eq_standardEmbedding_comp S.subtype.toEmbedding n, hn]; rfl
    let _ := linearOrderOfPaMinus P
    exact (standardEmbedding_lt_ultrapowerDiag_of_le_cofinite hyperfilter_le_cofinite n).ne hc
  exact ⟨S, inferInstance, hS_true, hcnt, hS_inf, hS_ee, hns,
    isEmpty_equiv_nat_of_not_surjective_standardEmbedding hns,
    not_wellFoundedLT_of_not_surjective_standardEmbedding hns⟩

/-- **Failure of $\aleph_0$-Categoricity for Sound Arithmetic Theories**: no first-order
`Language.arithmetic`-theory `T` modelled by `ℕ` is `ℵ₀`-categorical (in any universe `w`). -/
theorem not_aleph0_categorical_of_nat_models.{w} (T : Language.arithmetic.Theory) [ℕ ⊨ T] :
    ¬ (Cardinal.aleph0 : Cardinal.{w}).Categorical T := by
  intro hcat
  obtain ⟨M, _, _, hcnt, hinf, _, _, hempty, _⟩ :=
    exists_countable_nonstandard_model_trueArithmetic
  have hMT : M ⊨ T := models_of_models_trueArithmetic (M := M) T
  let f_nat : ℕ ≃ ULift.{w, 0} ℕ := _root_.Equiv.ulift.{w, 0}.symm
  let f_M : M ≃ ULift.{w, 0} M := _root_.Equiv.ulift.{w, 0}.symm
  let N_nat : Theory.ModelType.{0, 0, w} T := (Theory.ModelType.of T ℕ).equivInduced f_nat
  let N_M : Theory.ModelType.{0, 0, w} T := (Theory.ModelType.of T M).equivInduced f_M
  have hcard_nat : #N_nat = (ℵ₀ : Cardinal.{w}) := by
    change #(ULift.{w, 0} ℕ) = ℵ₀
    rw [Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0]
  have hcard_M : #N_M = (ℵ₀ : Cardinal.{w}) := by
    change #(ULift.{w, 0} M) = ℵ₀
    rw [Cardinal.mk_uLift, le_antisymm Cardinal.mk_le_aleph0 (Cardinal.aleph0_le_mk M),
      Cardinal.lift_aleph0]
  obtain ⟨e⟩ := hcat N_nat N_M hcard_nat hcard_M
  let e_nat : ℕ ≃[Language.arithmetic] N_nat := f_nat.inducedStructureEquiv
  let e_M : M ≃[Language.arithmetic] N_M := f_M.inducedStructureEquiv
  exact hempty.false (e_M.symm.comp (e.comp e_nat))

/-- First-order Peano arithmetic `peanoTheory` is not `ℵ₀`-categorical. -/
theorem not_aleph0_categorical_peanoTheory.{w} :
    ¬ (Cardinal.aleph0 : Cardinal.{w}).Categorical peanoTheory :=
  not_aleph0_categorical_of_nat_models peanoTheory

/-- True arithmetic `trueArithmetic` is not `ℵ₀`-categorical. -/
theorem not_aleph0_categorical_trueArithmetic.{w} :
    ¬ (Cardinal.aleph0 : Cardinal.{w}).Categorical trueArithmetic :=
  not_aleph0_categorical_of_nat_models trueArithmetic

/-- Robinson's base theory `paMinusTheory` is not `ℵ₀`-categorical. -/
theorem not_aleph0_categorical_paMinusTheory.{w} :
    ¬ (Cardinal.aleph0 : Cardinal.{w}).Categorical paMinusTheory :=
  not_aleph0_categorical_of_nat_models paMinusTheory

/-! ### 4. Nonstandard Models in Every Infinite Cardinality -/

/-- Every uncountable model `M ⊨ paMinusTheory` (`ℵ₀ < #M`) is automatically nonstandard
(`¬ Function.Surjective (standardEmbedding M)`). -/
theorem not_surjective_standardEmbedding_of_aleph0_lt_card {M : Type*}
    [Language.arithmetic.Structure M] [M ⊨ paMinusTheory]
    (hcard : Cardinal.aleph0 < #M) :
    ¬ Function.Surjective (standardEmbedding M) := by
  intro hsurj
  have _ : Countable M := Function.Surjective.countable hsurj
  exact not_lt_of_ge Cardinal.mk_le_aleph0 hcard

/-- **Nonstandard Models of True Arithmetic in Every Infinite Cardinality**: for every universe `w`
and every cardinal `κ : Cardinal.{w}` with `ℵ₀ ≤ κ`, there exists a nonstandard model `M : Type w`
of `trueArithmetic` (`M ⊨ trueArithmetic` and `¬ Function.Surjective (standardEmbedding M)`) of
cardinality `#M = κ`. -/
theorem exists_nonstandard_model_trueArithmetic_card_eq.{w} (κ : Cardinal.{w})
    (hκ : Cardinal.aleph0 ≤ κ) :
    ∃ (M : Type w) (_ : Language.arithmetic.Structure M) (_ : M ⊨ trueArithmetic),
      #M = κ ∧ ¬ Function.Surjective (standardEmbedding M) := by
  rcases eq_or_lt_of_le hκ with rfl | hlt
  · obtain ⟨M₀, _, _, hcnt, hinf, _, hns₀, _, _⟩ :=
      exists_countable_nonstandard_model_trueArithmetic
    let e : M₀ ≃ ULift.{w, 0} M₀ := _root_.Equiv.ulift.{w, 0}.symm
    let _ : Language.arithmetic.Structure (ULift.{w, 0} M₀) := e.inducedStructure
    let iso : M₀ ≃[Language.arithmetic] ULift.{w, 0} M₀ := e.inducedStructureEquiv
    have htrue : ULift.{w, 0} M₀ ⊨ trueArithmetic :=
      iso.toElementaryEmbedding.elementarilyEquivalent.theory_model
    have hcard : #(ULift.{w, 0} M₀) = ℵ₀ := by
      rw [Cardinal.mk_uLift, le_antisymm Cardinal.mk_le_aleph0 (Cardinal.aleph0_le_mk M₀),
        Cardinal.lift_aleph0]
    have hns : ¬ Function.Surjective (standardEmbedding (ULift.{w, 0} M₀)) := by
      intro hsurj; apply hns₀; intro x
      obtain ⟨n, hn⟩ := hsurj (ULift.up x)
      refine ⟨n, ?_⟩
      rw [← eq_standardEmbedding_comp iso.symm.toEmbedding n, hn]; rfl
    exact ⟨ULift.{w, 0} M₀, inferInstance, htrue, hcard, hns⟩
  · have hcard_le :
        Cardinal.lift.{w} Language.arithmetic.card ≤ Cardinal.lift.{0} κ := by
      rw [card_arithmetic, Cardinal.lift_ofNat]
      exact (Cardinal.natCast_lt_aleph0 (n := 5)).le.trans (Cardinal.aleph0_le_lift.mpr hκ)
    obtain ⟨N, hN_ee, hN_card⟩ :=
      exists_elementarilyEquivalent_card_eq Language.arithmetic ℕ κ hκ hcard_le
    have htrue : (N : Type w) ⊨ trueArithmetic :=
      elementarilyEquivalent_nat_iff_models_trueArithmetic.mp hN_ee
    have hns : ¬ Function.Surjective (standardEmbedding (N : Type w)) :=
      not_surjective_standardEmbedding_of_aleph0_lt_card (hN_card ▸ hlt)
    exact ⟨N, inferInstance, htrue, hN_card, hns⟩

/-- **Nonstandard Models of Peano Arithmetic in Every Infinite Cardinality**: for every universe `w`
and every cardinal `κ : Cardinal.{w}` with `ℵ₀ ≤ κ`, there exists a nonstandard model `M : Type w`
of `trueArithmetic` and `peanoTheory` (`M ⊨ trueArithmetic`, `M ⊨ peanoTheory`, and
`¬ Function.Surjective (standardEmbedding M)`) of cardinality `#M = κ`. -/
theorem exists_nonstandard_model_peanoTheory_card_eq.{w} (κ : Cardinal.{w})
    (hκ : Cardinal.aleph0 ≤ κ) :
    ∃ (M : Type w) (_ : Language.arithmetic.Structure M) (_ : M ⊨ peanoTheory),
      M ⊨ trueArithmetic ∧ #M = κ ∧ ¬ Function.Surjective (standardEmbedding M) := by
  obtain ⟨M, instS, htrue, hcard, hns⟩ := exists_nonstandard_model_trueArithmetic_card_eq κ hκ
  exact ⟨M, instS, inferInstance, htrue, hcard, hns⟩

/-- For every sound arithmetic theory `T` (`[ℕ ⊨ T]`) and every cardinal
`κ : Cardinal.{w}` with `ℵ₀ ≤ κ`, there exists a model `M : Type w` of `trueArithmetic` (hence
`M ⊨ T` and `M ⊨ paMinusTheory`) of cardinality `#M = κ` that is nonstandard. -/
theorem exists_nonstandard_model_of_nat_models_card_eq.{w} (T : Language.arithmetic.Theory)
    [ℕ ⊨ T] (κ : Cardinal.{w}) (hκ : Cardinal.aleph0 ≤ κ) :
    ∃ (M : Type w) (_ : Language.arithmetic.Structure M) (_ : M ⊨ trueArithmetic),
      M ⊨ T ∧ #M = κ ∧ ¬ Function.Surjective (standardEmbedding M) := by
  obtain ⟨M, instS, htrue, hcard, hns⟩ := exists_nonstandard_model_trueArithmetic_card_eq κ hκ
  exact ⟨M, instS, htrue, models_of_models_trueArithmetic (M := M) T, hcard, hns⟩

/-! ### 5. Henkin's Countable Order-Type Theorem for Models of Parity & Sound Extensions -/

/-- **Henkin's Countable Order-Type Theorem (Compatible Carrier Form)**: every countable nonstandard
compatible linearly ordered commutative semiring `M` modelling `paMinusTheory` and `paritySentence`
is order-isomorphic to `ℕ ⊕ₗ (ℚ ×ₗ ℤ)`. -/
theorem henkin_orderIso_of_compatible_paMinus_and_parity {M : Type*}
    [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M] [Countable M]
    [hM : M ⊨ paMinusTheory] (hpar : M ⊨ paritySentence)
    (hns : ¬ Function.Surjective (standardEmbedding M)) :
    Nonempty (M ≃o ℕ ⊕ₗ (ℚ ×ₗ ℤ)) := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp hM
  have _ : HasParityDivision M := hasParityDivision_of_models_paritySentence hpar
  have hns_elem : Nonempty (NonstandardElem M) :=
    nonstandardElem_nonempty_iff.mpr
      (not_surjective_natCast_of_not_surjective_standardEmbedding hns)
  exact henkin_orderIso hns_elem

/-- **Henkin's Countable Order-Type Theorem (Abstract Model Form)**: every countable nonstandard
`Language.arithmetic`-structure `M ⊨ paMinusTheory` satisfying `M ⊨ paritySentence` (in particular,
every countable nonstandard model of Peano arithmetic) has induced linear order isomorphic to
`ℕ ⊕ₗ (ℚ ×ₗ ℤ)`. -/
theorem henkin_orderIso_of_models_paMinus_and_parity {M : Type*}
    [Language.arithmetic.Structure M] [Countable M] [M ⊨ paMinusTheory]
    (hpar : M ⊨ paritySentence) (hns : ¬ Function.Surjective (standardEmbedding M)) :
    let _ := linearOrderOfPaMinus M
    Nonempty (M ≃o ℕ ⊕ₗ (ℚ ×ₗ ℤ)) := by
  let _ := commSemiringOfPaMinus M
  let _ := linearOrderOfPaMinus M
  let _ := compatibleArithmeticOfPaMinus M
  exact henkin_orderIso_of_compatible_paMinus_and_parity hpar hns

/-- **Henkin's Countable Order-Type Theorem for Peano Arithmetic (Compatible Carrier Form)**:
every countable nonstandard compatible linearly ordered commutative semiring `M ⊨ peanoTheory`
is order-isomorphic to `ℕ ⊕ₗ (ℚ ×ₗ ℤ)`. -/
theorem henkin_orderIso_of_compatible_peanoTheory {M : Type*}
    [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M] [Countable M]
    [M ⊨ peanoTheory] (hns : ¬ Function.Surjective (standardEmbedding M)) :
    Nonempty (M ≃o ℕ ⊕ₗ (ℚ ×ₗ ℤ)) :=
  henkin_orderIso_of_compatible_paMinus_and_parity
    (realize_paritySentence_of_models_peanoTheory M) hns

/-- **Henkin's Countable Order-Type Theorem for Peano Arithmetic**: every countable nonstandard
model `M ⊨ peanoTheory` has induced linear order isomorphic to `ℕ ⊕ₗ (ℚ ×ₗ ℤ)`. -/
theorem henkin_orderIso_of_models_peanoTheory {M : Type*}
    [Language.arithmetic.Structure M] [Countable M] [M ⊨ peanoTheory]
    (hns : ¬ Function.Surjective (standardEmbedding M)) :
    let _ := linearOrderOfPaMinus M
    Nonempty (M ≃o ℕ ⊕ₗ (ℚ ×ₗ ℤ)) :=
  henkin_orderIso_of_models_paMinus_and_parity
    (realize_paritySentence_of_models_peanoTheory M) hns

/-- **Henkin's Countable Order-Type Theorem for True Arithmetic**: every countable nonstandard model
`M ⊨ trueArithmetic` has induced linear order isomorphic to `ℕ ⊕ₗ (ℚ ×ₗ ℤ)`. -/
theorem henkin_orderIso_of_models_trueArithmetic {M : Type*}
    [Language.arithmetic.Structure M] [Countable M] [M ⊨ trueArithmetic]
    (hns : ¬ Function.Surjective (standardEmbedding M)) :
    let _ := linearOrderOfPaMinus M
    Nonempty (M ≃o ℕ ⊕ₗ (ℚ ×ₗ ℤ)) :=
  henkin_orderIso_of_models_paMinus_and_parity
    (realize_paritySentence_of_models_trueArithmetic M) hns

/-! ### 6. Nontrivial Positive and Negative Witnesses -/

/-- `ℕ` is a nontrivial `Language.arithmetic`-structure modelling `trueArithmetic`. -/
theorem exists_nontrivial_models_trueArithmetic :
    Nontrivial ℕ ∧ (ℕ ⊨ trueArithmetic) :=
  ⟨inferInstance, inferInstance⟩

/-- Kaye's polynomial semiring `NonnegIntPoly` is a nontrivial model of `paMinusTheory` that does
not model `trueArithmetic` (since `paritySentence ∈ trueArithmetic` fails in `NonnegIntPoly`). -/
theorem exists_nontrivial_not_models_trueArithmetic :
    Nontrivial NonnegIntPoly ∧ (NonnegIntPoly ⊨ paMinusTheory) ∧
      ¬ (NonnegIntPoly ⊨ trueArithmetic) :=
  ⟨inferInstance, inferInstance, fun h ↦
    NonnegIntPoly.not_realize_paritySentence_nonnegIntPoly
      (@realize_paritySentence_of_models_trueArithmetic NonnegIntPoly _ h)⟩

end FirstOrder.Arithmetic
