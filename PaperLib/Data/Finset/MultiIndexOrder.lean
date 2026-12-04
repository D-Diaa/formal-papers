module

public import PaperLib.Data.Fin.ColexRanking
public import PaperLib.Data.Finset.MultiIndex
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.PiLex

import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Nat.Choose.Sum

/-!
# Multi-Index Multinomial Identities, Lexicographic and Graded-Lexicographic Orders

This module develops bounded-degree multi-index combinatorics, lexicographic (`lexLt`) and
graded-lexicographic (`grlexLt`) orderings, and canonical order-preserving bijections on
`MultiIndex.degreeLeFinset d p`:

- `MultiIndex.degreeEqFinset`, `MultiIndex.degreeLeFinset_eq_biUnion`,
  `MultiIndex.card_degreeLeFinset`, `MultiIndex.factorial_dvd_degree_factorial`,
  `MultiIndex.sum_pow_eq_sum_multiIndex`, `MultiIndex.sum_pow_div_factorial_eq_sum`,
  `MultiIndex.sum_inv_factorial_degreeEq`, `MultiIndex.sum_inv_factorial_degreeLe_le_exp`,
  `MultiIndex.sum_monomial_div_factorial_degreeLe_le_exp`: exact-degree multi-index finite sets,
  multinomial identities, and exponential factorial bounds.
- `MultiIndex.lexLt`, `MultiIndex.grlexLt`, `MultiIndex.equivLexDegreeLe`, `MultiIndex.lexIndexOf`,
  `MultiIndex.equivGrlexDegreeLe`, `MultiIndex.grlexIndexOf`, `MultiIndex.choose_add_le_choose_add`,
  `MultiIndex.equivGrlexDegreeLe_degree_le_iff`, `MultiIndex.equivGrlexDegreeLe_castLE`: strict
  lexicographic and graded-lexicographic orders on `MultiIndex d` and canonical prefix-compatible
  enumerations of `MultiIndex.degreeLeFinset d p`.
-/

public section

namespace MultiIndex

open Finset
open scoped BigOperators

section BoundedDegreeMultinomial

/-- The finite set of $d$-dimensional multi-indices of exact total degree $\ell$. -/
def degreeEqFinset (d ℓ : ℕ) : Finset (MultiIndex d) :=
  (Fintype.piFinset fun _ : Fin d ↦ range (ℓ + 1)).filter fun α : MultiIndex d ↦ α.degree = ℓ

/-- Defining filter formula for `MultiIndex.degreeEqFinset`. -/
theorem degreeEqFinset_def (d ℓ : ℕ) :
    degreeEqFinset d ℓ =
      (Fintype.piFinset fun _ : Fin d ↦ range (ℓ + 1)).filter
        fun α : MultiIndex d ↦ α.degree = ℓ := by
  rfl

/-- Membership characterization for `MultiIndex.degreeEqFinset`: $\alpha$ belongs to
`MultiIndex.degreeEqFinset d ℓ` if and only if $|\alpha| = \ell$. -/
@[simp, grind =]
theorem mem_degreeEqFinset_iff {d ℓ : ℕ} {α : MultiIndex d} :
    α ∈ degreeEqFinset d ℓ ↔ α.degree = ℓ := by
  rw [degreeEqFinset_def, mem_filter, Fintype.mem_piFinset]
  refine ⟨And.right, fun h ↦ ⟨fun i ↦ ?_, h⟩⟩
  exact mem_range.mpr (Nat.lt_succ_of_le ((apply_le_degree α i).trans h.le))

/-- At degree $0$, `MultiIndex.degreeEqFinset d 0` is the singleton `{0}`. -/
@[simp, grind =]
theorem degreeEqFinset_zero (d : ℕ) : degreeEqFinset d 0 = {(0 : MultiIndex d)} := by
  ext α
  simp [degree_eq_zero_iff]

/-- At degree $0$, `MultiIndex.degreeEqFinset d 0` has cardinality $1$. -/
@[grind =]
theorem card_degreeEqFinset_zero (d : ℕ) : (degreeEqFinset d 0).card = 1 := by
  simp

/-- Every multi-index of exact degree $\ell \le p$ belongs to `MultiIndex.degreeLeFinset d p`. -/
theorem degreeEqFinset_subset_degreeLeFinset {d ℓ p : ℕ} (h : ℓ ≤ p) :
    degreeEqFinset d ℓ ⊆ degreeLeFinset d p := by
  intro α hα
  exact mem_degreeLeFinset_iff.mpr ((mem_degreeEqFinset_iff.mp hα).le.trans h)

/-- Disjointness of `MultiIndex.degreeEqFinset d` across distinct degrees. -/
theorem pairwiseDisjoint_degreeEqFinset (d : ℕ) :
    Set.PairwiseDisjoint (Set.univ : Set ℕ) (degreeEqFinset d) := by
  intro ℓ₁ _ ℓ₂ _ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro α h1 h2
  exact hne ((mem_degreeEqFinset_iff.mp h1).symm.trans (mem_degreeEqFinset_iff.mp h2))

/-- Decomposition of `MultiIndex.degreeLeFinset d p` as the disjoint union of
`MultiIndex.degreeEqFinset d ℓ` over $0 \le \ell \le p$. -/
theorem degreeLeFinset_eq_biUnion (d p : ℕ) :
    degreeLeFinset d p = (range (p + 1)).biUnion (degreeEqFinset d) := by
  ext α
  simp only [mem_degreeLeFinset_iff, mem_biUnion, mem_range, mem_degreeEqFinset_iff]
  exact ⟨fun h ↦ ⟨α.degree, Nat.lt_succ_of_le h, rfl⟩,
    fun ⟨_, hℓ, hdeg⟩ ↦ hdeg ▸ Nat.lt_succ_iff.mp hℓ⟩

/-- Stars-and-bars cardinality of `MultiIndex.degreeLeFinset d p` written as $\binom{d + p}{p}$. -/
theorem card_degreeLeFinset (d p : ℕ) :
    (degreeLeFinset d p).card = Nat.choose (d + p) p := by
  rw [card_degreeLeFinset_eq_choose, add_comm p d, Nat.choose_symm_add]

/-- The multi-index factorial $\alpha!$ always divides $|\alpha|!$. -/
theorem factorial_dvd_degree_factorial {d : ℕ} (α : MultiIndex d) :
    α.factorial ∣ α.degree.factorial := by
  simpa only [factorial_def, degree_def] using Nat.prod_factorial_dvd_factorial_sum univ α

private lemma piAntidiag_univ_eq_degreeEqFinset (d ℓ : ℕ) :
    piAntidiag (univ : Finset (Fin d)) ℓ = degreeEqFinset d ℓ := by
  ext α
  simp [mem_piAntidiag, degree_def]

/-- **Multinomial theorem** in multi-index form over any commutative semiring `R`. -/
theorem sum_pow_eq_sum_multiIndex {d : ℕ} {R : Type*} [CommSemiring R]
    (x : Fin d → R) (ℓ : ℕ) :
    (∑ i : Fin d, x i) ^ ℓ =
      ∑ α ∈ degreeEqFinset d ℓ, ((ℓ.factorial / α.factorial : ℕ) : R) * monomial x α := by
  rw [sum_pow_eq_sum_piAntidiag univ x ℓ, piAntidiag_univ_eq_degreeEqFinset]
  refine sum_congr rfl fun α hα ↦ ?_
  have hdeg : ∑ i : Fin d, α i = ℓ := by
    simpa [degree_def] using mem_degreeEqFinset_iff.mp hα
  simp [Nat.multinomial, factorial_def, monomial_def, hdeg]

/-- **Multinomial identity divided by $\ell!$** over any field of characteristic zero. -/
theorem sum_pow_div_factorial_eq_sum {d : ℕ} {R : Type*} [Field R] [CharZero R]
    (x : Fin d → R) (ℓ : ℕ) :
    (∑ i : Fin d, x i) ^ ℓ / (ℓ.factorial : R) =
      ∑ α ∈ degreeEqFinset d ℓ, monomial x α / (α.factorial : R) := by
  rw [sum_pow_eq_sum_multiIndex, sum_div]
  refine sum_congr rfl fun α hα ↦ ?_
  have hdeg : α.degree = ℓ := mem_degreeEqFinset_iff.mp hα
  have hdvd : α.factorial ∣ ℓ.factorial := hdeg ▸ factorial_dvd_degree_factorial α
  have hℓ : (ℓ.factorial : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ℓ)
  have hαf : (α.factorial : R) ≠ 0 := Nat.cast_ne_zero.mpr (factorial_pos α).ne'
  rw [Nat.cast_div hdvd hαf]
  field_simp

/-- Sum of inverse multi-index factorials over exact degree $\ell$ equals $d^\ell / \ell!$. -/
theorem sum_inv_factorial_degreeEq (d ℓ : ℕ) :
    ∑ α ∈ degreeEqFinset d ℓ, (α.factorial : ℝ)⁻¹ = (d : ℝ) ^ ℓ / (ℓ.factorial : ℝ) := by
  have h := sum_pow_div_factorial_eq_sum (R := ℝ) (fun _ : Fin d ↦ (1 : ℝ)) ℓ
  simpa [monomial_def] using h.symm

/-- Sum of inverse multi-index factorials over `MultiIndex.degreeLeFinset d p` is at most
$\exp(d)$. -/
theorem sum_inv_factorial_degreeLe_le_exp (d p : ℕ) :
    ∑ α ∈ degreeLeFinset d p, (α.factorial : ℝ)⁻¹ ≤ Real.exp d := by
  rw [degreeLeFinset_eq_biUnion, sum_biUnion (fun ℓ₁ _ ℓ₂ _ hne ↦
    pairwiseDisjoint_degreeEqFinset d trivial trivial hne)]
  simp_rw [sum_inv_factorial_degreeEq]
  exact Real.sum_le_exp_of_nonneg (Nat.cast_nonneg d) (p + 1)

/-- Nonnegative-coordinate exponential bound for monomials over `MultiIndex.degreeLeFinset d p`. -/
theorem sum_monomial_div_factorial_degreeLe_le_exp {d : ℕ} (p : ℕ)
    {x : Fin d → ℝ} (hx : ∀ i, 0 ≤ x i) :
    ∑ α ∈ degreeLeFinset d p, monomial x α / (α.factorial : ℝ) ≤
      Real.exp (∑ i : Fin d, x i) := by
  rw [degreeLeFinset_eq_biUnion, sum_biUnion (fun ℓ₁ _ ℓ₂ _ hne ↦
    pairwiseDisjoint_degreeEqFinset d trivial trivial hne)]
  simp_rw [← sum_pow_div_factorial_eq_sum]
  exact Real.sum_le_exp_of_nonneg (sum_nonneg fun i _ ↦ hx i) (p + 1)

end BoundedDegreeMultinomial

section LexAndGrlex

/-- Strict lexicographic order on `MultiIndex d`: $\alpha <_{\mathrm{lex}} \beta$ iff at the
smallest coordinate $i$ where $\alpha_i \ne \beta_i$, we have $\alpha_i < \beta_i$. -/
def lexLt {d : ℕ} (α β : MultiIndex d) : Prop :=
  ∃ i : Fin d, (∀ j : Fin d, j < i → α j = β j) ∧ α i < β i

/-- Definitional characterization of `MultiIndex.lexLt`. -/
theorem lexLt_def {d : ℕ} (α β : MultiIndex d) :
    lexLt α β ↔ ∃ i : Fin d, (∀ j : Fin d, j < i → α j = β j) ∧ α i < β i := by
  rfl

/-- Characterization of `MultiIndex.lexLt` via `Mathlib`'s `Lex (MultiIndex d)`. -/
theorem lexLt_iff_toLex_lt {d : ℕ} {α β : MultiIndex d} :
    lexLt α β ↔ toLex α < toLex β := by
  rfl

instance instDecidableRelLexLt {d : ℕ} : DecidableRel (lexLt (d := d)) :=
  fun α β ↦ decidable_of_iff
    (∃ i : Fin d, (∀ j : Fin d, j < i → α j = β j) ∧ α i < β i) (lexLt_def α β).symm

/-- `MultiIndex.lexLt` is irreflexive. -/
@[simp]
theorem lexLt_irrefl {d : ℕ} (α : MultiIndex d) : ¬ lexLt α α :=
  (lexLt_iff_toLex_lt.not.mpr (lt_irrefl (toLex α)))

/-- `MultiIndex.lexLt` is asymmetric. -/
theorem lexLt_asymm {d : ℕ} {α β : MultiIndex d} : lexLt α β → ¬ lexLt β α := by
  simp_rw [lexLt_iff_toLex_lt]
  exact lt_asymm

/-- `MultiIndex.lexLt` is transitive. -/
theorem lexLt_trans {d : ℕ} {α β γ : MultiIndex d} :
    lexLt α β → lexLt β γ → lexLt α γ := by
  simp_rw [lexLt_iff_toLex_lt]
  exact lt_trans

/-- `MultiIndex.lexLt` is trichotomous. -/
theorem lexLt_trichotomous {d : ℕ} (α β : MultiIndex d) :
    lexLt α β ∨ α = β ∨ lexLt β α := by
  rcases lt_trichotomy (toLex α) (toLex β) with h | h | h
  · exact Or.inl (lexLt_iff_toLex_lt.mpr h)
  · exact Or.inr (Or.inl (toLex.injective h))
  · exact Or.inr (Or.inr (lexLt_iff_toLex_lt.mpr h))

/-- Every nonzero multi-index strictly succeeds $0$ in `MultiIndex.lexLt`. -/
theorem lexLt_zero_of_ne_zero {d : ℕ} {α : MultiIndex d} (h : α ≠ 0) : lexLt 0 α := by
  rw [lexLt_iff_toLex_lt]
  exact lt_of_le_of_ne (Pi.toLex_monotone fun _ ↦ Nat.zero_le _)
    fun heq ↦ h (toLex.injective heq).symm

/-- Strict graded-lexicographic order on `MultiIndex d`: compare total degree first, breaking
ties by `MultiIndex.lexLt`. -/
def grlexLt {d : ℕ} (α β : MultiIndex d) : Prop :=
  α.degree < β.degree ∨ (α.degree = β.degree ∧ lexLt α β)

/-- Definitional characterization of `MultiIndex.grlexLt`. -/
theorem grlexLt_def {d : ℕ} (α β : MultiIndex d) :
    grlexLt α β ↔ α.degree < β.degree ∨ (α.degree = β.degree ∧ lexLt α β) := by
  rfl

instance instDecidableRelGrlexLt {d : ℕ} : DecidableRel (grlexLt (d := d)) :=
  fun α β ↦ decidable_of_iff
    (α.degree < β.degree ∨ (α.degree = β.degree ∧ lexLt α β)) (grlexLt_def α β).symm

/-- `MultiIndex.grlexLt` is irreflexive. -/
@[simp]
theorem grlexLt_irrefl {d : ℕ} (α : MultiIndex d) : ¬ grlexLt α α := by
  rintro (h | ⟨_, h⟩)
  · exact lt_irrefl _ h
  · exact lexLt_irrefl α h

/-- `MultiIndex.grlexLt` is asymmetric. -/
theorem grlexLt_asymm {d : ℕ} {α β : MultiIndex d} : grlexLt α β → ¬ grlexLt β α := by
  rintro (h | ⟨hd, h⟩) (h' | ⟨hd', h'⟩)
  · exact lt_asymm h h'
  · omega
  · omega
  · exact lexLt_asymm h h'

/-- `MultiIndex.grlexLt` is transitive. -/
theorem grlexLt_trans {d : ℕ} {α β γ : MultiIndex d} :
    grlexLt α β → grlexLt β γ → grlexLt α γ := by
  rintro (h1 | ⟨hd1, h1⟩) (h2 | ⟨hd2, h2⟩)
  · exact Or.inl (h1.trans h2)
  · exact Or.inl (hd2 ▸ h1)
  · exact Or.inl (hd1.symm ▸ h2)
  · exact Or.inr ⟨hd1.trans hd2, lexLt_trans h1 h2⟩

/-- `MultiIndex.grlexLt` is trichotomous. -/
theorem grlexLt_trichotomous {d : ℕ} (α β : MultiIndex d) :
    grlexLt α β ∨ α = β ∨ grlexLt β α := by
  rcases lt_trichotomy α.degree β.degree with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases lexLt_trichotomous α β with hl | hl | hl
    · exact Or.inl (Or.inr ⟨h, hl⟩)
    · exact Or.inr (Or.inl hl)
    · exact Or.inr (Or.inr (Or.inr ⟨h.symm, hl⟩))
  · exact Or.inr (Or.inr (Or.inl h))

/-- Every nonzero multi-index strictly succeeds $0$ in `MultiIndex.grlexLt`. -/
theorem grlexLt_zero_of_ne_zero {d : ℕ} {α : MultiIndex d} (h : α ≠ 0) : grlexLt 0 α := by
  left
  rw [degree_zero, Nat.pos_iff_ne_zero]
  exact fun hd ↦ h (degree_eq_zero_iff.mp hd)

private theorem card_map_toLex_degreeLe (d p : ℕ) :
    ((degreeLeFinset d p).map (toLex : MultiIndex d ≃ Lex (MultiIndex d)).toEmbedding).card =
      Nat.choose (d + p) p := by
  rw [card_map, card_degreeLeFinset]

/-- Canonical lexicographically ordered bijection
`Fin (Nat.choose (d + p) p) ≃ {α : MultiIndex d // α.degree ≤ p}`. -/
noncomputable def equivLexDegreeLe (d p : ℕ) :
    Fin (Nat.choose (d + p) p) ≃ {α : MultiIndex d // α.degree ≤ p} :=
  ((degreeLeFinset d p).map (toLex : MultiIndex d ≃ Lex (MultiIndex d)).toEmbedding |>.orderIsoOfFin
    (card_map_toLex_degreeLe d p)).toEquiv.trans
    ((toLex : MultiIndex d ≃ Lex (MultiIndex d)).symm.subtypeEquiv (fun x ↦ by
      simp [mem_degreeLeFinset_iff]))

/-- Defining formula for `MultiIndex.equivLexDegreeLe`. -/
theorem equivLexDegreeLe_def (d p : ℕ) :
    equivLexDegreeLe d p =
      ((degreeLeFinset d p).map
          (toLex : MultiIndex d ≃ Lex (MultiIndex d)).toEmbedding |>.orderIsoOfFin
        (by rw [card_map, card_degreeLeFinset])).toEquiv.trans
        ((toLex : MultiIndex d ≃ Lex (MultiIndex d)).symm.subtypeEquiv (fun x ↦ by
          simp [mem_degreeLeFinset_iff])) := by
  rfl

/-- Strict monotonicity of `MultiIndex.equivLexDegreeLe` with respect to `MultiIndex.lexLt`. -/
theorem equivLexDegreeLe_strictMono {d p : ℕ} {i j : Fin (Nat.choose (d + p) p)} (hij : i < j) :
    lexLt (equivLexDegreeLe d p i).1 (equivLexDegreeLe d p j).1 := by
  rw [equivLexDegreeLe_def, lexLt_iff_toLex_lt]
  exact ((degreeLeFinset d p).map
    (toLex : MultiIndex d ≃ Lex (MultiIndex d)).toEmbedding |>.orderIsoOfFin
    (card_map_toLex_degreeLe d p)).strictMono hij

/-- Index `0` in `MultiIndex.equivLexDegreeLe d p` maps to the zero multi-index. -/
@[simp, grind =]
theorem equivLexDegreeLe_zero (d p : ℕ) :
    (equivLexDegreeLe d p ⟨0, Nat.choose_pos (Nat.le_add_left p d)⟩).1 = 0 := by
  let s := (degreeLeFinset d p).map (toLex : MultiIndex d ≃ Lex (MultiIndex d)).toEmbedding
  have hz : 0 < Nat.choose (d + p) p := Nat.choose_pos (Nat.le_add_left p d)
  have hmem : toLex (0 : MultiIndex d) ∈ s := by simp [s, mem_degreeLeFinset_iff]
  have hmin : s.min' ⟨toLex 0, hmem⟩ = toLex 0 :=
    le_antisymm (Finset.min'_le s _ hmem)
      (Finset.le_min' s _ _ fun _ _ ↦ Pi.toLex_monotone fun _ ↦ Nat.zero_le _)
  have h0 : s.orderEmbOfFin (card_map_toLex_degreeLe d p) ⟨0, hz⟩ = toLex 0 := by
    rw [orderEmbOfFin_zero (card_map_toLex_degreeLe d p) hz]; exact hmin
  change ofLex (s.orderEmbOfFin (card_map_toLex_degreeLe d p) ⟨0, hz⟩) = 0
  rw [h0]; rfl

/-- Inverse lexicographic index of a bounded-degree multi-index. -/
noncomputable def lexIndexOf {d p : ℕ} (α : MultiIndex d) (hα : α.degree ≤ p) :
    Fin (Nat.choose (d + p) p) :=
  (equivLexDegreeLe d p).symm ⟨α, hα⟩

/-- Defining formula for `MultiIndex.lexIndexOf`. -/
theorem lexIndexOf_def {d p : ℕ} (α : MultiIndex d) (hα : α.degree ≤ p) :
    lexIndexOf α hα = (equivLexDegreeLe d p).symm ⟨α, hα⟩ := by
  rfl

/-- Left-inverse identity for `MultiIndex.lexIndexOf`. -/
@[simp, grind =]
theorem equivLexDegreeLe_lexIndexOf {d p : ℕ} (α : MultiIndex d) (hα : α.degree ≤ p) :
    equivLexDegreeLe d p (lexIndexOf α hα) = ⟨α, hα⟩ := by
  rw [lexIndexOf_def]; exact (equivLexDegreeLe d p).apply_symm_apply ⟨α, hα⟩

/-- Right-inverse identity for `MultiIndex.lexIndexOf`. -/
@[simp, grind =]
theorem lexIndexOf_equivLexDegreeLe {d p : ℕ} (i : Fin (Nat.choose (d + p) p)) :
    lexIndexOf (equivLexDegreeLe d p i).1 (equivLexDegreeLe d p i).2 = i := by
  rw [lexIndexOf_def]; exact (equivLexDegreeLe d p).symm_apply_apply i

/-- The lexicographic index of the zero multi-index is $0$. -/
@[simp, grind =]
theorem equivLexDegreeLe_symm_zero (d p : ℕ) :
    (equivLexDegreeLe d p).symm ⟨(0 : MultiIndex d), by simp⟩ =
      ⟨0, Nat.choose_pos (Nat.le_add_left p d)⟩ := by
  apply (equivLexDegreeLe d p).injective
  rw [(equivLexDegreeLe d p).apply_symm_apply]
  ext : 1
  exact (equivLexDegreeLe_zero d p).symm

private def grlexKey {d : ℕ} (α : MultiIndex d) : ℕ ×ₗ Lex (MultiIndex d) :=
  toLex (α.degree, toLex α)

private lemma grlexKey_injective {d : ℕ} : Function.Injective (grlexKey (d := d)) :=
  fun _ _ h ↦ toLex.injective (congrArg Prod.snd (toLex.injective h))

private lemma grlexKey_lt_iff {d : ℕ} {α β : MultiIndex d} :
    grlexKey α < grlexKey β ↔ grlexLt α β := by
  rw [grlexKey, grlexKey, Prod.Lex.lt_iff, grlexLt_def, lexLt_iff_toLex_lt]; rfl

private def grlexEmbed (d : ℕ) : MultiIndex d ↪ ℕ ×ₗ Lex (MultiIndex d) :=
  ⟨grlexKey, grlexKey_injective⟩

private lemma card_map_grlexEmbed_degreeLe (d m : ℕ) :
    ((degreeLeFinset d m).map (grlexEmbed d)).card = Nat.choose (d + m) m := by
  rw [card_map, card_degreeLeFinset]

/-- Canonical graded-lexicographically ordered bijection
`Fin (Nat.choose (d + m) m) ≃ {α : MultiIndex d // α.degree ≤ m}`. -/
noncomputable def equivGrlexDegreeLe (d m : ℕ) :
    Fin (Nat.choose (d + m) m) ≃ {α : MultiIndex d // α.degree ≤ m} :=
  ((degreeLeFinset d m).map (grlexEmbed d) |>.orderIsoOfFin
    (card_map_grlexEmbed_degreeLe d m)).toEquiv.trans
    { toFun := fun x ↦
        ⟨ofLex (ofLex x.1).2, by
          rcases mem_map.mp x.2 with ⟨α, hα, hxa⟩
          have h2 : ofLex (ofLex x.1).2 = α := by rw [← hxa]; rfl
          exact h2 ▸ mem_degreeLeFinset_iff.mp hα⟩
      invFun := fun α ↦ ⟨grlexEmbed d α.1, mem_map.mpr ⟨α.1, mem_degreeLeFinset_iff.mpr α.2, rfl⟩⟩
      left_inv := by rintro ⟨x, hx⟩; ext : 1; rcases mem_map.mp hx with ⟨α, _, rfl⟩; rfl
      right_inv := by rintro ⟨α, _⟩; rfl }

/-- Defining formula for `MultiIndex.equivGrlexDegreeLe`. -/
theorem equivGrlexDegreeLe_def (d m : ℕ) (i : Fin (Nat.choose (d + m) m)) :
    (equivGrlexDegreeLe d m i).1 =
      ofLex (ofLex (((degreeLeFinset d m).map
        ⟨fun α : MultiIndex d ↦ toLex (α.degree, toLex α),
          fun _ _ h ↦ toLex.injective (congrArg Prod.snd (toLex.injective h))⟩).orderEmbOfFin
        (by rw [card_map, card_degreeLeFinset]) i)).2 := by
  rfl

private lemma grlexKey_equivGrlexDegreeLe {d m : ℕ} (i : Fin (Nat.choose (d + m) m)) :
    grlexKey (equivGrlexDegreeLe d m i).1 =
      ((degreeLeFinset d m).map (grlexEmbed d)).orderEmbOfFin
        (card_map_grlexEmbed_degreeLe d m) i := by
  have hx := (((degreeLeFinset d m).map (grlexEmbed d)).orderIsoOfFin
    (card_map_grlexEmbed_degreeLe d m) i).2
  rcases mem_map.mp hx with ⟨α, _, hα⟩
  have h1 : (equivGrlexDegreeLe d m i).1 = α := by
    change ofLex (ofLex (((degreeLeFinset d m).map (grlexEmbed d)).orderEmbOfFin
      (card_map_grlexEmbed_degreeLe d m) i)).2 = α
    rw [← coe_orderIsoOfFin_apply, ← hα]; rfl
  exact h1 ▸ hα

/-- Strict monotonicity of `MultiIndex.equivGrlexDegreeLe` with respect to
`MultiIndex.grlexLt`. -/
theorem equivGrlexDegreeLe_strictMono {d m : ℕ} {i j : Fin (Nat.choose (d + m) m)}
    (hij : i < j) :
    grlexLt (equivGrlexDegreeLe d m i).1 (equivGrlexDegreeLe d m j).1 := by
  rw [← grlexKey_lt_iff, grlexKey_equivGrlexDegreeLe, grlexKey_equivGrlexDegreeLe]
  exact ((degreeLeFinset d m).map (grlexEmbed d)).orderEmbOfFin
    (card_map_grlexEmbed_degreeLe d m) |>.strictMono hij

/-- Index `0` in `MultiIndex.equivGrlexDegreeLe d m` maps to the zero multi-index. -/
@[simp, grind =]
theorem equivGrlexDegreeLe_zero (d m : ℕ) :
    (equivGrlexDegreeLe d m ⟨0, Nat.choose_pos (Nat.le_add_left m d)⟩).1 = 0 := by
  apply grlexKey_injective
  rw [grlexKey_equivGrlexDegreeLe, orderEmbOfFin_zero]
  let s := (degreeLeFinset d m).map (grlexEmbed d)
  have hmem : grlexKey (0 : MultiIndex d) ∈ s :=
    mem_map.mpr ⟨0, zero_mem_degreeLeFinset d m, rfl⟩
  refine le_antisymm (Finset.min'_le s _ hmem) (Finset.le_min' s _ _ fun x hx ↦ ?_)
  rcases mem_map.mp hx with ⟨α, _, rfl⟩
  by_cases hα : α = 0
  · subst hα; rfl
  · exact (grlexKey_lt_iff.mpr (grlexLt_zero_of_ne_zero hα)).le

/-- Inverse graded-lexicographic index of a bounded-degree multi-index. -/
noncomputable def grlexIndexOf {d m : ℕ} (α : MultiIndex d) (hα : α.degree ≤ m) :
    Fin (Nat.choose (d + m) m) :=
  (equivGrlexDegreeLe d m).symm ⟨α, hα⟩

/-- Defining formula for `MultiIndex.grlexIndexOf`. -/
theorem grlexIndexOf_def {d m : ℕ} (α : MultiIndex d) (hα : α.degree ≤ m) :
    grlexIndexOf α hα = (equivGrlexDegreeLe d m).symm ⟨α, hα⟩ := by
  rfl

/-- Left-inverse identity for `MultiIndex.grlexIndexOf`. -/
@[simp, grind =]
theorem equivGrlexDegreeLe_grlexIndexOf {d m : ℕ} (α : MultiIndex d) (hα : α.degree ≤ m) :
    equivGrlexDegreeLe d m (grlexIndexOf α hα) = ⟨α, hα⟩ := by
  rw [grlexIndexOf_def]; exact (equivGrlexDegreeLe d m).apply_symm_apply ⟨α, hα⟩

/-- Right-inverse identity for `MultiIndex.grlexIndexOf`. -/
@[simp, grind =]
theorem grlexIndexOf_equivGrlexDegreeLe {d m : ℕ} (i : Fin (Nat.choose (d + m) m)) :
    grlexIndexOf (equivGrlexDegreeLe d m i).1 (equivGrlexDegreeLe d m i).2 = i := by
  rw [grlexIndexOf_def]; exact (equivGrlexDegreeLe d m).symm_apply_apply i

/-- The graded-lexicographic index of the zero multi-index is $0$. -/
@[simp, grind =]
theorem equivGrlexDegreeLe_symm_zero (d m : ℕ) :
    (equivGrlexDegreeLe d m).symm ⟨(0 : MultiIndex d), by simp⟩ =
      ⟨0, Nat.choose_pos (Nat.le_add_left m d)⟩ := by
  apply (equivGrlexDegreeLe d m).injective
  rw [(equivGrlexDegreeLe d m).apply_symm_apply]
  ext : 1
  exact (equivGrlexDegreeLe_zero d m).symm

/-- Cardinality monotonicity for bounded-degree multi-index simplices: if $m_1 \le m_2$, then
$\binom{d + m_1}{m_1} \le \binom{d + m_2}{m_2}$. -/
theorem choose_add_le_choose_add {d m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    Nat.choose (d + m₁) m₁ ≤ Nat.choose (d + m₂) m₂ := by
  rw [← card_degreeLeFinset d m₁, ← card_degreeLeFinset d m₂]
  exact card_le_card fun α hα ↦
    mem_degreeLeFinset_iff.mpr ((mem_degreeLeFinset_iff.mp hα).trans hm)

/-- Prefix characterization of `MultiIndex.equivGrlexDegreeLe`: for $p \le m$, the $i$-th
multi-index in `MultiIndex.equivGrlexDegreeLe d m` has degree at most $p$ if and only if
$(i : \mathbb{N}) < \binom{d + p}{p}$. -/
theorem equivGrlexDegreeLe_degree_le_iff {d p m : ℕ} (hp : p ≤ m)
    (i : Fin (Nat.choose (d + m) m)) :
    (equivGrlexDegreeLe d m i).1.degree ≤ p ↔ (i : ℕ) < Nat.choose (d + p) p := by
  let I : Finset (Fin (Nat.choose (d + m) m)) :=
    univ.filter fun j ↦ (equivGrlexDegreeLe d m j).1.degree ≤ p
  let J : Finset (Fin (Nat.choose (d + m) m)) :=
    univ.filter fun j ↦ (j : ℕ) < Nat.choose (d + p) p
  have hIcard : I.card = Nat.choose (d + p) p := by
    rw [← card_degreeLeFinset d p]
    refine card_bij (fun j _ ↦ (equivGrlexDegreeLe d m j).1)
      (fun j hj ↦ mem_degreeLeFinset_iff.mpr (mem_filter.mp hj).2)
      (fun j₁ _ j₂ _ heq ↦ (equivGrlexDegreeLe d m).injective (Subtype.ext heq)) ?_
    intro α hα
    have hαp : α.degree ≤ p := mem_degreeLeFinset_iff.mp hα
    exact ⟨grlexIndexOf α (hαp.trans hp), mem_filter.mpr ⟨mem_univ _, by simpa using hαp⟩,
      by simp⟩
  have hkn : Nat.choose (d + p) p ≤ Nat.choose (d + m) m := choose_add_le_choose_add hp
  have hJcard : J.card = Nat.choose (d + p) p := by
    have heq : J = (univ : Finset (Fin (Nat.choose (d + p) p))).map
        ⟨Fin.castLE hkn, Fin.castLE_injective hkn⟩ := by
      ext j
      simp only [J, mem_filter, mem_univ, true_and, mem_map, Function.Embedding.coeFn_mk]
      exact ⟨fun hj ↦ ⟨⟨j, hj⟩, rfl⟩, fun ⟨l, hl⟩ ↦ hl ▸ l.isLt⟩
    rw [heq, card_map, card_fin]
  have hsub : I ⊆ J := by
    intro j hj
    have hdown : insert j (Iio j) ⊆ I := by
      intro l hl
      simp only [I, mem_filter, mem_univ, true_and]
      rcases mem_insert.mp hl with rfl | hlt
      · exact (mem_filter.mp hj).2
      · rcases equivGrlexDegreeLe_strictMono (mem_Iio.mp hlt) with hlt_deg | ⟨heq_deg, _⟩
        · exact hlt_deg.le.trans (mem_filter.mp hj).2
        · exact heq_deg ▸ (mem_filter.mp hj).2
    have hcard := card_le_card hdown
    rw [card_insert_of_notMem (by simp), Fin.card_Iio, hIcard] at hcard
    exact mem_filter.mpr ⟨mem_univ _, by omega⟩
  have hIJ : I = J := eq_of_subset_of_card_le hsub (by rw [hIcard, hJcard])
  simpa [I, J] using Finset.ext_iff.mp hIJ i

/-- Prefix consistency of `MultiIndex.equivGrlexDegreeLe`: for $m_1 \le m_2$ and any
$j < \binom{d + m_1}{m_1}$, the $j$-th multi-index in `equivGrlexDegreeLe d m₁` coincides with
the $j$-th multi-index in `equivGrlexDegreeLe d m₂`. -/
theorem equivGrlexDegreeLe_castLE {d m₁ m₂ : ℕ} (hm : m₁ ≤ m₂)
    (j : Fin (Nat.choose (d + m₁) m₁)) :
    (equivGrlexDegreeLe d m₁ j).1 =
      (equivGrlexDegreeLe d m₂ (Fin.castLE (choose_add_le_choose_add hm) j)).1 := by
  let s₁ := (degreeLeFinset d m₁).map (grlexEmbed d)
  let f : Fin (Nat.choose (d + m₁) m₁) → ℕ ×ₗ Lex (MultiIndex d) := fun i ↦
    grlexKey (equivGrlexDegreeLe d m₂ (Fin.castLE (choose_add_le_choose_add hm) i)).1
  have hf_mem : ∀ i, f i ∈ s₁ := fun i ↦
    mem_map.mpr ⟨_, mem_degreeLeFinset_iff.mpr ((equivGrlexDegreeLe_degree_le_iff hm _).mpr i.isLt),
      rfl⟩
  have hf_strict : StrictMono f := fun _ _ hab ↦
    grlexKey_lt_iff.mpr (equivGrlexDegreeLe_strictMono hab)
  have heq := orderEmbOfFin_unique (card_map_grlexEmbed_degreeLe d m₁) hf_mem hf_strict
  apply grlexKey_injective
  rw [grlexKey_equivGrlexDegreeLe]
  exact (congrFun heq j).symm

end LexAndGrlex

end MultiIndex
