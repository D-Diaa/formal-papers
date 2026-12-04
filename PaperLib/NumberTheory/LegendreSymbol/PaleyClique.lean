module

public import PaperLib.Combinatorics.Ramsey.DiagonalBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# Paley Graphs, Monochromatic Square-Difference Sets, and Ramsey Logarithmic Bounds

This module develops the Paley graph on finite fields of cardinality congruent to $1 \pmod{4}$,
monochromatic square-difference subsets over arbitrary fields, and Erdős–Szekeres logarithmic lower
bounds for cliques and independent sets in Paley graphs, together with Dirichlet's infinitude of
primes congruent to $1 \pmod{8}$:

1. **Paley graphs**: `FiniteField.paleyGraph` for finite fields `F` with `Fintype.card F % 4 = 1`,
   adjacency characterizations via squares and `quadraticChar`, complement adjacency, and
   ring-isomorphism functoriality `FiniteField.paleyGraphIso`.
2. **Monochromatic square-difference subsets**: `FiniteField.IsMonochromaticSquareDiffSet`,
   subset closure, ring-isomorphism invariance, equivalence with cliques or independent sets of the
   Paley graph, and the finite-field pairwise difference-product square property
   `FiniteField.IsMonochromaticSquareDiffSet.isSquare_mul_sub`.
3. **Erdős–Szekeres logarithmic Ramsey lower bounds**: existence of monochromatic
   square-difference subsets of size `k` whenever `SimpleGraph.cliqueRamsey k k ≤ Fintype.card F`
   or `4 ^ (k - 1) ≤ Fintype.card F`, the canonical witness `FiniteField.paleyMonochromaticSet`,
   and the unconditional bounds `Nat.log 4 (Fintype.card F) + 1 ≤ #A` and
   `Real.log (Fintype.card F : ℝ) / (2 * Real.log 2) ≤ (#A : ℝ)`.
4. **Infinitely many primes `p ≡ 1 (mod 8)`**: `Nat.exists_prime_gt_and_mod_eight_eq_one`,
   `Nat.frequently_prime_mod_eight_eq_one`, and `Nat.frequently_atTop_prime_and_mod_eight_eq_one`.
5. **Concrete `[Nontrivial]` witnesses**: positive clique and independent-set witnesses `{0, 1}`
   and `{0, 2}` and negative witness `{0, 1, 2}` on `ZMod 5`.

## Main declarations

- `FiniteField.ringChar_ne_two_of_card_mod_four_eq_one`: finite fields with `|F| ≡ 1 (mod 4)` have
  characteristic different from `2`.
- `FiniteField.paleyGraph`, `FiniteField.paleyGraph_def`, `FiniteField.paleyGraph_adj_iff`,
  `FiniteField.paleyGraph_adj_iff_quadraticChar_eq_one`, `FiniteField.paleyGraph_compl_adj_iff`,
  `FiniteField.paleyGraph_compl_adj_iff_quadraticChar_eq_neg_one`, `FiniteField.paleyGraphIso`:
  Paley graph on finite fields with `|F| ≡ 1 (mod 4)` and its API.
- `FiniteField.IsMonochromaticSquareDiffSet`, `FiniteField.isMonochromaticSquareDiffSet_def`,
  `FiniteField.isMonochromaticSquareDiffSet_iff`, `FiniteField.isMonochromaticSquareDiffSet_empty`,
  `FiniteField.isMonochromaticSquareDiffSet_singleton`,
  `FiniteField.IsMonochromaticSquareDiffSet.subset`,
  `FiniteField.isMonochromaticSquareDiffSet_map_ringEquiv`,
  `FiniteField.isMonochromaticSquareDiffSet_iff_isClique_or_isIndepSet_paleyGraph`,
  `FiniteField.IsMonochromaticSquareDiffSet.of_isClique_paleyGraph`,
  `FiniteField.IsMonochromaticSquareDiffSet.of_isIndepSet_paleyGraph`,
  `FiniteField.IsMonochromaticSquareDiffSet.isSquare_mul_sub`,
  `FiniteField.IsMonochromaticSquareDiffSet.quadraticChar_mul_sub_eq_one`:
  monochromatic square-difference subsets and pairwise difference-product squares.
- `FiniteField.exists_isMonochromaticSquareDiffSet_of_cliqueRamsey_le`,
  `FiniteField.exists_isMonochromaticSquareDiffSet_of_four_pow_le`,
  `FiniteField.paleyMonochromaticSet`, `FiniteField.paleyMonochromaticSet_spec`,
  `FiniteField.isMonochromaticSquareDiffSet_paleyMonochromaticSet`,
  `FiniteField.card_paleyMonochromaticSet`,
  `FiniteField.natLog_four_add_one_le_card_paleyMonochromaticSet`,
  `FiniteField.log_div_two_mul_log_two_lt_card_paleyMonochromaticSet`,
  `FiniteField.log_div_two_mul_log_two_le_card_paleyMonochromaticSet`,
  `FiniteField.exists_isMonochromaticSquareDiffSet_card_ge_log`:
  Ramsey existence and logarithmic lower bounds for monochromatic square-difference subsets.
- `Nat.exists_prime_gt_and_mod_eight_eq_one`, `Nat.frequently_prime_mod_eight_eq_one`,
  `Nat.frequently_atTop_prime_and_mod_eight_eq_one`: Dirichlet infinitude of primes `p ≡ 1 (mod 8)`.
- `FiniteField.isClique_paleyGraph_zmod_five_pair`,
  `FiniteField.isMonochromaticSquareDiffSet_zmod_five_pair`,
  `FiniteField.isIndepSet_paleyGraph_zmod_five_pair`,
  `FiniteField.isMonochromaticSquareDiffSet_zmod_five_nonSquare_pair`,
  `FiniteField.not_isMonochromaticSquareDiffSet_zmod_five_triple`,
  `FiniteField.exists_nontrivial_isMonochromaticSquareDiffSet_separation`:
  concrete `[Nontrivial]` separation witnesses on `ZMod 5`.
-/

@[expose] public section

open scoped Finset

/-! ### 1. Paley Graphs over Finite Fields with `|F| ≡ 1 (mod 4)` -/

namespace FiniteField

section PaleyGraph

variable {F : Type*} [Field F] [Fintype F]

/-- Every finite field whose cardinality is congruent to `1` modulo `4` has characteristic
different from `2`. -/
theorem ringChar_ne_two_of_card_mod_four_eq_one (hF : Fintype.card F % 4 = 1) :
    ringChar F ≠ 2 := by
  intro h2
  have heven : Fintype.card F % 2 = 0 := FiniteField.even_card_of_char_two h2
  omega

variable (F) in
/-- The **Paley graph** on a finite field `F` with `Fintype.card F % 4 = 1`: distinct elements
`a ≠ b` are adjacent if and only if `a - b` is a square in `F`. Symmetry holds because `-1` is a
square in `F` whenever `|F| ≡ 1 (mod 4)`. -/
def paleyGraph (hF : Fintype.card F % 4 = 1) : SimpleGraph F where
  Adj a b := a ≠ b ∧ IsSquare (a - b)
  symm := ⟨fun a b hab ↦ by
    refine ⟨hab.1.symm, ?_⟩
    have hneg : IsSquare (-1 : F) := FiniteField.isSquare_neg_one_iff.mpr (by omega)
    simpa only [neg_one_mul, neg_sub] using hneg.mul hab.2⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional equality for the adjacency relation of `FiniteField.paleyGraph`. -/
lemma paleyGraph_def (hF : Fintype.card F % 4 = 1) :
    (paleyGraph F hF).Adj = fun a b ↦ a ≠ b ∧ IsSquare (a - b) := rfl

/-- Adjacency characterization in `FiniteField.paleyGraph`. -/
@[simp, grind =]
lemma paleyGraph_adj_iff (hF : Fintype.card F % 4 = 1) {a b : F} :
    (paleyGraph F hF).Adj a b ↔ a ≠ b ∧ IsSquare (a - b) := Iff.rfl

/-- Adjacency in `FiniteField.paleyGraph` characterized by `quadraticChar F (a - b) = 1`. -/
theorem paleyGraph_adj_iff_quadraticChar_eq_one [DecidableEq F]
    (hF : Fintype.card F % 4 = 1) {a b : F} :
    (paleyGraph F hF).Adj a b ↔ quadraticChar F (a - b) = 1 := by
  rw [paleyGraph_adj_iff]
  by_cases hab : a = b
  · subst hab; simp
  · simp only [hab, ne_eq, not_false_eq_true, true_and]
    exact (quadraticChar_one_iff_isSquare (sub_ne_zero.mpr hab)).symm

/-- Adjacency in the complement of `FiniteField.paleyGraph`: distinct vertices whose difference
is a non-square in `F`. -/
theorem paleyGraph_compl_adj_iff (hF : Fintype.card F % 4 = 1) {a b : F} :
    (paleyGraph F hF)ᶜ.Adj a b ↔ a ≠ b ∧ ¬ IsSquare (a - b) := by
  rw [SimpleGraph.compl_adj, paleyGraph_adj_iff]
  tauto

/-- Adjacency in the complement of `FiniteField.paleyGraph` characterized by
`quadraticChar F (a - b) = -1`. -/
theorem paleyGraph_compl_adj_iff_quadraticChar_eq_neg_one [DecidableEq F]
    (hF : Fintype.card F % 4 = 1) {a b : F} :
    (paleyGraph F hF)ᶜ.Adj a b ↔ quadraticChar F (a - b) = -1 := by
  rw [paleyGraph_compl_adj_iff]
  by_cases hab : a = b
  · subst hab; simp
  · simp only [hab, ne_eq, not_false_eq_true, true_and]
    exact quadraticChar_neg_one_iff_not_isSquare.symm

/-- A ring isomorphism `e : F ≃+* F'` between finite fields with `|F| ≡ 1 (mod 4)` induces a graph
isomorphism between their Paley graphs. -/
def paleyGraphIso {F' : Type*} [Field F'] [Fintype F'] (e : F ≃+* F')
    (hF : Fintype.card F % 4 = 1) (hF' : Fintype.card F' % 4 = 1) :
    paleyGraph F hF ≃g paleyGraph F' hF' where
  toEquiv := e.toEquiv
  map_rel_iff' {a b} := by
    change (paleyGraph F' hF').Adj (e a) (e b) ↔ (paleyGraph F hF).Adj a b
    rw [paleyGraph_adj_iff, paleyGraph_adj_iff, ne_eq, ne_eq, e.injective.eq_iff, ← map_sub]
    refine and_congr_right fun _ ↦
      ⟨fun ⟨r, hr⟩ ↦ ⟨e.symm r, e.injective ?_⟩, fun ⟨r, hr⟩ ↦ ⟨e r, ?_⟩⟩
    · simpa only [map_mul, RingEquiv.apply_symm_apply] using hr
    · rw [← map_mul, hr]

@[simp]
lemma paleyGraphIso_apply {F' : Type*} [Field F'] [Fintype F'] (e : F ≃+* F')
    (hF : Fintype.card F % 4 = 1) (hF' : Fintype.card F' % 4 = 1) (a : F) :
    paleyGraphIso e hF hF' a = e a := rfl

@[simp]
lemma paleyGraphIso_symm_apply {F' : Type*} [Field F'] [Fintype F'] (e : F ≃+* F')
    (hF : Fintype.card F % 4 = 1) (hF' : Fintype.card F' % 4 = 1) (a : F') :
    (paleyGraphIso e hF hF').symm a = e.symm a := rfl

end PaleyGraph

/-! ### 2. Monochromatic Square-Difference Subsets -/

section MonochromaticSquareDiffSet

variable {F : Type*} [Field F]

/-- A finite subset `A` of a field `F` is a **monochromatic square-difference set** if either all
differences `a - b` of distinct elements `a, b ∈ A` are squares in `F`, or none of them are squares
in `F`. -/
def IsMonochromaticSquareDiffSet (A : Finset F) : Prop :=
  (∀ ⦃a⦄, a ∈ A → ∀ ⦃b⦄, b ∈ A → a ≠ b → IsSquare (a - b)) ∨
    (∀ ⦃a⦄, a ∈ A → ∀ ⦃b⦄, b ∈ A → a ≠ b → ¬ IsSquare (a - b))

/-- Definitional unfolding of `FiniteField.IsMonochromaticSquareDiffSet`. -/
lemma isMonochromaticSquareDiffSet_def (A : Finset F) :
    IsMonochromaticSquareDiffSet A =
      ((∀ ⦃a⦄, a ∈ A → ∀ ⦃b⦄, b ∈ A → a ≠ b → IsSquare (a - b)) ∨
        (∀ ⦃a⦄, a ∈ A → ∀ ⦃b⦄, b ∈ A → a ≠ b → ¬ IsSquare (a - b))) := rfl

/-- Characterization of `FiniteField.IsMonochromaticSquareDiffSet`. -/
@[simp, grind =]
lemma isMonochromaticSquareDiffSet_iff {A : Finset F} :
    IsMonochromaticSquareDiffSet A ↔
      (∀ ⦃a⦄, a ∈ A → ∀ ⦃b⦄, b ∈ A → a ≠ b → IsSquare (a - b)) ∨
        (∀ ⦃a⦄, a ∈ A → ∀ ⦃b⦄, b ∈ A → a ≠ b → ¬ IsSquare (a - b)) := Iff.rfl

/-- The empty subset of any field is a monochromatic square-difference set. -/
theorem isMonochromaticSquareDiffSet_empty :
    IsMonochromaticSquareDiffSet (∅ : Finset F) :=
  Or.inl fun _ ha ↦ (Finset.notMem_empty _ ha).elim

/-- Every singleton subset of a field is a monochromatic square-difference set. -/
theorem isMonochromaticSquareDiffSet_singleton (a : F) :
    IsMonochromaticSquareDiffSet ({a} : Finset F) :=
  Or.inl fun _ hx _ hy hxy ↦
    (hxy ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm)).elim

/-- Every subset of a monochromatic square-difference set is again a monochromatic
square-difference set. -/
theorem IsMonochromaticSquareDiffSet.subset {A B : Finset F}
    (hA : IsMonochromaticSquareDiffSet A) (hBA : B ⊆ A) :
    IsMonochromaticSquareDiffSet B :=
  hA.imp (fun h _ ha _ hb hab ↦ h (hBA ha) (hBA hb) hab)
    (fun h _ ha _ hb hab ↦ h (hBA ha) (hBA hb) hab)

/-- Invariance of `FiniteField.IsMonochromaticSquareDiffSet` under ring isomorphisms. -/
theorem isMonochromaticSquareDiffSet_map_ringEquiv {F' : Type*} [Field F'] (e : F ≃+* F')
    (A : Finset F) :
    IsMonochromaticSquareDiffSet (A.map e.toEquiv.toEmbedding) ↔
      IsMonochromaticSquareDiffSet A := by
  have hsq : ∀ x : F, IsSquare (e x) ↔ IsSquare x := fun x ↦
    ⟨fun ⟨r, hr⟩ ↦ ⟨e.symm r, e.injective
      (by simpa only [map_mul, RingEquiv.apply_symm_apply] using hr)⟩,
     fun ⟨r, hr⟩ ↦ ⟨e r, by rw [← map_mul, hr]⟩⟩
  simp only [isMonochromaticSquareDiffSet_iff, Finset.mem_map, RingEquiv.toEquiv_eq_coe,
    Equiv.toEmbedding_apply, EquivLike.coe_coe]
  refine or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · intro h a ha b hb hab
    exact (hsq (a - b)).mp (by
      rw [map_sub]; exact h ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ (e.injective.ne hab))
  · rintro h _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    rw [← map_sub, hsq]
    exact h ha hb fun hEq ↦ hab (congrArg e hEq)
  · intro h a ha b hb hab hsub
    exact h ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ (e.injective.ne hab) (by rw [← map_sub, hsq]; exact hsub)
  · rintro h _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab hsub
    rw [← map_sub, hsq] at hsub
    exact h ha hb (fun hEq ↦ hab (congrArg e hEq)) hsub

/-- Over a finite field `F` with `Fintype.card F % 4 = 1`, a finite subset `A` is a monochromatic
square-difference set if and only if it is either a clique or an independent set in
`FiniteField.paleyGraph F hF`. -/
theorem isMonochromaticSquareDiffSet_iff_isClique_or_isIndepSet_paleyGraph [Fintype F]
    (hF : Fintype.card F % 4 = 1) (A : Finset F) :
    IsMonochromaticSquareDiffSet A ↔
      (paleyGraph F hF).IsClique (A : Set F) ∨ (paleyGraph F hF).IsIndepSet (A : Set F) := by
  rw [isMonochromaticSquareDiffSet_iff, SimpleGraph.isClique_iff, SimpleGraph.isIndepSet_iff]
  refine or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · intro h a ha b hb hab
    exact (paleyGraph_adj_iff hF).mpr ⟨hab, h (Finset.mem_coe.mp ha) (Finset.mem_coe.mp hb) hab⟩
  · intro h a ha b hb hab
    exact ((paleyGraph_adj_iff hF).mp (h (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb) hab)).2
  · intro h a ha b hb hab hadj
    exact h (Finset.mem_coe.mp ha) (Finset.mem_coe.mp hb) hab ((paleyGraph_adj_iff hF).mp hadj).2
  · intro h a ha b hb hab hsq
    exact h (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb) hab
      ((paleyGraph_adj_iff hF).mpr ⟨hab, hsq⟩)

/-- Every clique of `FiniteField.paleyGraph F hF` is a monochromatic square-difference set. -/
theorem IsMonochromaticSquareDiffSet.of_isClique_paleyGraph [Fintype F]
    {hF : Fintype.card F % 4 = 1} {A : Finset F}
    (hA : (paleyGraph F hF).IsClique (A : Set F)) :
    IsMonochromaticSquareDiffSet A :=
  (isMonochromaticSquareDiffSet_iff_isClique_or_isIndepSet_paleyGraph hF A).mpr (Or.inl hA)

/-- Every independent set of `FiniteField.paleyGraph F hF` is a monochromatic square-difference
set. -/
theorem IsMonochromaticSquareDiffSet.of_isIndepSet_paleyGraph [Fintype F]
    {hF : Fintype.card F % 4 = 1} {A : Finset F}
    (hA : (paleyGraph F hF).IsIndepSet (A : Set F)) :
    IsMonochromaticSquareDiffSet A :=
  (isMonochromaticSquareDiffSet_iff_isClique_or_isIndepSet_paleyGraph hF A).mpr (Or.inr hA)

/-- Over any finite field `F`, if `A` is a monochromatic square-difference set and `u, v, w ∈ A`
satisfy `u ≠ v` and `u ≠ w`, then `(u - v) * (u - w)` is a nonzero square in `F`. -/
theorem IsMonochromaticSquareDiffSet.isSquare_mul_sub [Finite F]
    {A : Finset F} (hA : IsMonochromaticSquareDiffSet A)
    {u v w : F} (hu : u ∈ A) (hv : v ∈ A) (hw : w ∈ A) (huv : u ≠ v) (huw : u ≠ w) :
    IsSquare ((u - v) * (u - w)) ∧ (u - v) * (u - w) ≠ 0 := by
  classical
  have : Fintype F := Fintype.ofFinite F
  have hne : (u - v) * (u - w) ≠ 0 := mul_ne_zero (sub_ne_zero.mpr huv) (sub_ne_zero.mpr huw)
  refine ⟨?_, hne⟩
  rcases hA with hsq | hnsq
  · exact (hsq hu hv huv).mul (hsq hu hw huw)
  · rw [← quadraticChar_one_iff_isSquare hne, map_mul,
      quadraticChar_neg_one_iff_not_isSquare.mpr (hnsq hu hv huv),
      quadraticChar_neg_one_iff_not_isSquare.mpr (hnsq hu hw huw)]
    norm_num

/-- Quadratic-character form of `IsMonochromaticSquareDiffSet.isSquare_mul_sub`: for any
`u, v, w ∈ A` with `u ≠ v` and `u ≠ w`, `quadraticChar F ((u - v) * (u - w)) = 1`. -/
theorem IsMonochromaticSquareDiffSet.quadraticChar_mul_sub_eq_one [Fintype F] [DecidableEq F]
    {A : Finset F} (hA : IsMonochromaticSquareDiffSet A)
    {u v w : F} (hu : u ∈ A) (hv : v ∈ A) (hw : w ∈ A) (huv : u ≠ v) (huw : u ≠ w) :
    quadraticChar F ((u - v) * (u - w)) = 1 := by
  obtain ⟨hsq, hne⟩ := hA.isSquare_mul_sub hu hv hw huv huw
  exact (quadraticChar_one_iff_isSquare hne).mpr hsq

end MonochromaticSquareDiffSet

/-! ### 3. Erdős–Szekeres Logarithmic Ramsey Lower Bounds on Paley Graphs -/

section PaleyRamseyBounds

variable {F : Type*} [Field F] [Fintype F]

private lemma choose_two_mul_le_four_pow (m : ℕ) : (2 * m).choose m ≤ 4 ^ m := by
  calc (2 * m).choose m
      ≤ ∑ i ∈ Finset.range (2 * m + 1), (2 * m).choose i :=
        Finset.single_le_sum (f := fun i ↦ (2 * m).choose i)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
    _ = 2 ^ (2 * m) := Nat.sum_range_choose (2 * m)
    _ = (2 ^ 2) ^ m := by rw [pow_mul]
    _ = 4 ^ m := by norm_num

/-- **Ramsey threshold for monochromatic square-difference sets.** If `F` is a finite field with
`Fintype.card F % 4 = 1` and `SimpleGraph.cliqueRamsey k k ≤ Fintype.card F`, then `F` contains a
monochromatic square-difference subset of cardinality `k`. -/
theorem exists_isMonochromaticSquareDiffSet_of_cliqueRamsey_le
    (hF : Fintype.card F % 4 = 1) {k : ℕ}
    (hR : SimpleGraph.cliqueRamsey k k ≤ Fintype.card F) :
    ∃ A : Finset F, IsMonochromaticSquareDiffSet A ∧ #A = k := by
  classical
  let e : Fin (Fintype.card F) ≃ F := (Fintype.equivFin F).symm
  let hcopy : SimpleGraph.Copy (⊤ : SimpleGraph (Fin (Fintype.card F))) (⊤ : SimpleGraph F) :=
    ⟨⟨e.toEmbedding, by simp⟩, e.injective⟩
  let C : SimpleGraph.TopEdgeLabeling (Fin (Fintype.card F)) (Fin 2) :=
    SimpleGraph.EdgeLabeling.pullback (paleyGraph F hF).toTopEdgeLabeling hcopy.toHom
  rcases SimpleGraph.isEdgeRamsey₂_iff.mp (SimpleGraph.cliqueRamsey_le_iff.mp hR) C with h0 | h1
  · have hsub : SimpleGraph.IsContained (⊤ : SimpleGraph (Fin k)) (paleyGraph F hF)ᶜ := by
      have hpb := SimpleGraph.Copy.isContained_labelGraph_pullback hcopy
        (paleyGraph F hF).toTopEdgeLabeling 0
      rw [SimpleGraph.toTopEdgeLabeling_labelGraph_compl] at hpb
      exact h0.trans hpb
    obtain ⟨f⟩ := hsub
    have hf : Function.Injective (⇑f) := f.injective
    refine ⟨Finset.univ.image f, ?_, ?_⟩
    · refine IsMonochromaticSquareDiffSet.of_isIndepSet_paleyGraph (hF := hF) ?_
      rw [SimpleGraph.isIndepSet_iff]
      intro a ha b hb hab
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
      have hij : i ≠ j := fun h ↦ hab (congrArg f h)
      exact ((SimpleGraph.compl_adj _ _ _).mp (f.toHom.map_adj hij)).2
    · rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
  · have hsub : SimpleGraph.IsContained (⊤ : SimpleGraph (Fin k)) (paleyGraph F hF) := by
      have hpb := SimpleGraph.Copy.isContained_labelGraph_pullback hcopy
        (paleyGraph F hF).toTopEdgeLabeling 1
      rw [SimpleGraph.toTopEdgeLabeling_labelGraph] at hpb
      exact h1.trans hpb
    obtain ⟨f⟩ := hsub
    have hf : Function.Injective (⇑f) := f.injective
    refine ⟨Finset.univ.image f, ?_, ?_⟩
    · refine IsMonochromaticSquareDiffSet.of_isClique_paleyGraph (hF := hF) ?_
      rw [SimpleGraph.isClique_iff]
      intro a ha b hb hab
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
      have hij : i ≠ j := fun h ↦ hab (congrArg f h)
      exact f.toHom.map_adj hij
    · rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]

/-- **Erdős–Szekeres exponential threshold for Paley graphs.** For every finite field `F` with
`Fintype.card F % 4 = 1` and every `1 ≤ k` with `4 ^ (k - 1) ≤ Fintype.card F`, there exists a
monochromatic square-difference subset `A : Finset F` with `#A = k`. -/
theorem exists_isMonochromaticSquareDiffSet_of_four_pow_le
    (hF : Fintype.card F % 4 = 1) {k : ℕ} (hk : 1 ≤ k) (hle : 4 ^ (k - 1) ≤ Fintype.card F) :
    ∃ A : Finset F, IsMonochromaticSquareDiffSet A ∧ #A = k := by
  refine exists_isMonochromaticSquareDiffSet_of_cliqueRamsey_le hF ?_
  calc SimpleGraph.cliqueRamsey k k
      ≤ (k + k - 2).choose (k - 1) := SimpleGraph.cliqueRamsey_le_choose hk hk
    _ = (2 * (k - 1)).choose (k - 1) := by congr 1; omega
    _ ≤ 4 ^ (k - 1) := choose_two_mul_le_four_pow (k - 1)
    _ ≤ Fintype.card F := hle

variable (F) in
/-- Canonical monochromatic square-difference subset of cardinality `Nat.log 4 (Fintype.card F) + 1`
in a finite field `F` with `Fintype.card F % 4 = 1`. -/
noncomputable def paleyMonochromaticSet (hF : Fintype.card F % 4 = 1) : Finset F :=
  Classical.choose <| exists_isMonochromaticSquareDiffSet_of_four_pow_le (F := F) hF
    (k := Nat.log 4 (Fintype.card F) + 1) (Nat.le_add_left 1 _) (by
      simpa only [Nat.add_sub_cancel] using Nat.pow_log_le_self 4 (Fintype.card_ne_zero (α := F)))

/-- Specification of `FiniteField.paleyMonochromaticSet`: it is a monochromatic square-difference
subset of cardinality `Nat.log 4 (Fintype.card F) + 1`. -/
theorem paleyMonochromaticSet_spec (hF : Fintype.card F % 4 = 1) :
    IsMonochromaticSquareDiffSet (paleyMonochromaticSet F hF) ∧
      #(paleyMonochromaticSet F hF) = Nat.log 4 (Fintype.card F) + 1 :=
  Classical.choose_spec <| exists_isMonochromaticSquareDiffSet_of_four_pow_le (F := F) hF
    (k := Nat.log 4 (Fintype.card F) + 1) (Nat.le_add_left 1 _) (by
      simpa only [Nat.add_sub_cancel] using Nat.pow_log_le_self 4 (Fintype.card_ne_zero (α := F)))

/-- `FiniteField.paleyMonochromaticSet` is a monochromatic square-difference subset of `F`. -/
theorem isMonochromaticSquareDiffSet_paleyMonochromaticSet (hF : Fintype.card F % 4 = 1) :
    IsMonochromaticSquareDiffSet (paleyMonochromaticSet F hF) :=
  (paleyMonochromaticSet_spec hF).1

/-- Exact cardinality of `FiniteField.paleyMonochromaticSet`. -/
theorem card_paleyMonochromaticSet (hF : Fintype.card F % 4 = 1) :
    #(paleyMonochromaticSet F hF) = Nat.log 4 (Fintype.card F) + 1 :=
  (paleyMonochromaticSet_spec hF).2

/-- Base-4 integer logarithmic lower bound on the cardinality of
`FiniteField.paleyMonochromaticSet`. -/
theorem natLog_four_add_one_le_card_paleyMonochromaticSet (hF : Fintype.card F % 4 = 1) :
    Nat.log 4 (Fintype.card F) + 1 ≤ #(paleyMonochromaticSet F hF) :=
  (card_paleyMonochromaticSet hF).ge

/-- Strict real-valued logarithmic lower bound
`Real.log (Fintype.card F) / (2 * Real.log 2) < #(paleyMonochromaticSet F hF)`. -/
theorem log_div_two_mul_log_two_lt_card_paleyMonochromaticSet (hF : Fintype.card F % 4 = 1) :
    Real.log (Fintype.card F : ℝ) / (2 * Real.log 2) < (#(paleyMonochromaticSet F hF) : ℝ) := by
  have hlt_nat : Fintype.card F < 4 ^ (Nat.log 4 (Fintype.card F) + 1) :=
    Nat.lt_pow_succ_log_self (by decide : 1 < 4) (Fintype.card F)
  have hlt_real : (Fintype.card F : ℝ) < (4 : ℝ) ^ (Nat.log 4 (Fintype.card F) + 1) := by
    exact_mod_cast hlt_nat
  have hpos_card : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hlog_lt : Real.log (Fintype.card F : ℝ) <
      Real.log ((4 : ℝ) ^ (Nat.log 4 (Fintype.card F) + 1)) :=
    Real.log_lt_log hpos_card hlt_real
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have hpos_den : (0 : ℝ) < 2 * Real.log 2 := by
    positivity [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  rw [Real.log_pow, hlog4, ← div_lt_iff₀ hpos_den] at hlog_lt
  rw [card_paleyMonochromaticSet hF]
  exact_mod_cast hlog_lt

/-- Real-valued logarithmic lower bound
`Real.log (Fintype.card F) / (2 * Real.log 2) ≤ #(paleyMonochromaticSet F hF)`. -/
theorem log_div_two_mul_log_two_le_card_paleyMonochromaticSet (hF : Fintype.card F % 4 = 1) :
    Real.log (Fintype.card F : ℝ) / (2 * Real.log 2) ≤ (#(paleyMonochromaticSet F hF) : ℝ) :=
  (log_div_two_mul_log_two_lt_card_paleyMonochromaticSet hF).le

/-- **Logarithmic Ramsey lower bound for Paley graphs.** Every finite field `F` with
`Fintype.card F % 4 = 1` admits a monochromatic square-difference subset `A : Finset F` with
`Nat.log 4 (Fintype.card F) + 1 ≤ #A` and
`Real.log (Fintype.card F : ℝ) / (2 * Real.log 2) ≤ (#A : ℝ)`. -/
theorem exists_isMonochromaticSquareDiffSet_card_ge_log (hF : Fintype.card F % 4 = 1) :
    ∃ A : Finset F, IsMonochromaticSquareDiffSet A ∧
      Nat.log 4 (Fintype.card F) + 1 ≤ #A ∧
      Real.log (Fintype.card F : ℝ) / (2 * Real.log 2) ≤ (#A : ℝ) :=
  ⟨paleyMonochromaticSet F hF, isMonochromaticSquareDiffSet_paleyMonochromaticSet hF,
    natLog_four_add_one_le_card_paleyMonochromaticSet hF,
    log_div_two_mul_log_two_le_card_paleyMonochromaticSet hF⟩

end PaleyRamseyBounds

end FiniteField

/-! ### 4. Infinitely Many Primes Congruent to `1` Modulo `8` -/

namespace Nat

/-- **Dirichlet's theorem modulo `8`.** For every `N : ℕ`, there exists a prime `p > N` satisfying
`p % 8 = 1`. -/
theorem exists_prime_gt_and_mod_eight_eq_one (N : ℕ) :
    ∃ p, N < p ∧ p.Prime ∧ p % 8 = 1 := by
  obtain ⟨p, hNp, hp, hmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq N (by decide : (8 : ℕ) ≠ 0) (by decide : Nat.Coprime 1 8)
  exact ⟨p, hNp, hp, by simpa [Nat.ModEq] using hmod⟩

/-- Along the `Filter.cofinite` filter on prime numbers `{p : ℕ // p.Prime}`, infinitely many
primes satisfy `(p : ℕ) % 8 = 1`. -/
theorem frequently_prime_mod_eight_eq_one :
    ∃ᶠ p : {p : ℕ // p.Prime} in Filter.cofinite, (p : ℕ) % 8 = 1 := by
  rw [Filter.frequently_cofinite_iff_infinite]
  intro hfin
  let S : Finset ℕ := hfin.toFinset.image Subtype.val
  obtain ⟨p, hNp, hp, hmod⟩ := exists_prime_gt_and_mod_eight_eq_one (S.sup id)
  have hmem : (⟨p, hp⟩ : {p : ℕ // p.Prime}) ∈ hfin.toFinset := by
    simpa only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using hmod
  have hle : p ≤ S.sup id := Finset.le_sup (f := id) (Finset.mem_image_of_mem Subtype.val hmem)
  omega

/-- Along `Filter.atTop` on `ℕ`, there are arbitrarily large primes `p` with `p % 8 = 1`. -/
theorem frequently_atTop_prime_and_mod_eight_eq_one :
    ∃ᶠ p : ℕ in Filter.atTop, p.Prime ∧ p % 8 = 1 := by
  rw [Filter.frequently_atTop]
  intro N
  obtain ⟨p, hNp, hp, hmod⟩ := exists_prime_gt_and_mod_eight_eq_one N
  exact ⟨p, hNp.le, hp, hmod⟩

end Nat

/-! ### 5. Concrete `[Nontrivial]` Witnesses on `ZMod 5` -/

namespace FiniteField

section Witnesses

private lemma not_isSquare_two_zmod_five : ¬ IsSquare (2 : ZMod 5) := by
  rintro ⟨r, hr⟩
  fin_cases r <;> revert hr <;> decide

private lemma not_isSquare_three_zmod_five : ¬ IsSquare (3 : ZMod 5) := by
  rintro ⟨r, hr⟩
  fin_cases r <;> revert hr <;> decide

/-- Positive clique witness on `ZMod 5`: `{0, 1}` is a clique of `paleyGraph (ZMod 5)`. -/
theorem isClique_paleyGraph_zmod_five_pair :
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    (paleyGraph (ZMod 5) (by simp : Fintype.card (ZMod 5) % 4 = 1)).IsClique
      (({0, 1} : Finset (ZMod 5)) : Set (ZMod 5)) := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  rw [SimpleGraph.isClique_iff]
  intro a ha b hb hab
  rw [paleyGraph_adj_iff]
  refine ⟨hab, ?_⟩
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact (hab rfl).elim
  · exact ⟨2, rfl⟩
  · exact ⟨1, rfl⟩
  · exact (hab rfl).elim

/-- Positive witness on `ZMod 5`: `{0, 1}` is a monochromatic square-difference set (all
differences of distinct elements are squares). -/
theorem isMonochromaticSquareDiffSet_zmod_five_pair :
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    IsMonochromaticSquareDiffSet ({0, 1} : Finset (ZMod 5)) := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  exact IsMonochromaticSquareDiffSet.of_isClique_paleyGraph isClique_paleyGraph_zmod_five_pair

/-- Positive independent-set witness on `ZMod 5`: `{0, 2}` is an independent set of
`paleyGraph (ZMod 5)`. -/
theorem isIndepSet_paleyGraph_zmod_five_pair :
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    (paleyGraph (ZMod 5) (by simp : Fintype.card (ZMod 5) % 4 = 1)).IsIndepSet
      (({0, 2} : Finset (ZMod 5)) : Set (ZMod 5)) := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  rw [SimpleGraph.isIndepSet_iff]
  intro a ha b hb hab hadj
  have hsq : IsSquare (a - b) := ((paleyGraph_adj_iff _).mp hadj).2
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact hab rfl
  · exact not_isSquare_three_zmod_five (by rwa [show (0 : ZMod 5) - 2 = 3 by rfl] at hsq)
  · exact not_isSquare_two_zmod_five (by rwa [sub_zero] at hsq)
  · exact hab rfl

/-- Positive non-square branch witness on `ZMod 5`: `{0, 2}` is a monochromatic square-difference
set whose distinct differences are all non-squares. -/
theorem isMonochromaticSquareDiffSet_zmod_five_nonSquare_pair :
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    IsMonochromaticSquareDiffSet ({0, 2} : Finset (ZMod 5)) := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  exact IsMonochromaticSquareDiffSet.of_isIndepSet_paleyGraph isIndepSet_paleyGraph_zmod_five_pair

/-- Negative witness on `ZMod 5`: `{0, 1, 2}` is not a monochromatic square-difference set, since
`1 - 0 = 1` is a square while `2 - 0 = 2` is not a square in `ZMod 5`. -/
theorem not_isMonochromaticSquareDiffSet_zmod_five_triple :
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    ¬ IsMonochromaticSquareDiffSet ({0, 1, 2} : Finset (ZMod 5)) := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  dsimp only
  rw [isMonochromaticSquareDiffSet_iff]
  rintro (hsq | hnsq)
  · have h2 : IsSquare ((2 : ZMod 5) - 0) :=
      hsq (by simp) (by simp) (fun h ↦ by cases h)
    exact not_isSquare_two_zmod_five (by rwa [sub_zero] at h2)
  · have h1 : ¬ IsSquare ((1 : ZMod 5) - 0) :=
      hnsq (by simp) (by simp) one_ne_zero
    exact h1 ⟨1, rfl⟩

/-- Non-vacuity and non-tautology separation on the nontrivial field `ZMod 5`: there exist both a
monochromatic square-difference subset and a non-monochromatic subset of `ZMod 5`. -/
theorem exists_nontrivial_isMonochromaticSquareDiffSet_separation :
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    ∃ A B : Finset (ZMod 5),
      IsMonochromaticSquareDiffSet A ∧ ¬ IsMonochromaticSquareDiffSet B := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  exact ⟨{0, 1}, {0, 1, 2}, isMonochromaticSquareDiffSet_zmod_five_pair,
    not_isMonochromaticSquareDiffSet_zmod_five_triple⟩

end Witnesses

end FiniteField
