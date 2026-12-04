module

public import PaperLib.ModelTheory.Algebra.EquationalGeometry.AlgebraicSet
public import PaperLib.ModelTheory.UniversalAlgebra.Product
public import Mathlib.Data.Set.Card
public import Mathlib.ModelTheory.Order

import Mathlib.Basic.Finite.Sigma
import TauCeti.ModelTheory.Order

/-!
# Equationally Noetherian Structures and Kotov's Criterion

Equational Noetherianity of first-order `L`-structures `M`, Kotov witness sequences, equivalence of
finite-variable formulations with the descending chain condition on algebraic sets and Kotov's
sequence criterion, infinite-subsystem subsequence extraction, permanence under `L`-embeddings,
language reducts, isomorphisms, and binary/finite direct products, finiteness of term-equality
indices in signatures without positive-arity functions, unconditional Noetherianity criteria for
finite carriers, unary signatures, and finite relational-plus-constants signatures, and sharpness
witnesses on `ℕ` proved under standard Lean axioms.

## Main definitions

- `PaperLib.FirstOrder.Language.IsEquationallyNoetherian`: equational Noetherianity of an
  `L`-structure `M` (every atomic formula system in `Fin n` variables admits a finite equivalent
  subsystem).
- `PaperLib.FirstOrder.Language.IsKotovSeq`: Kotov witness sequence `(a, s)` over `M`, where each
  valuation `a i` refutes `s i` and satisfies `s j` for all `j < i`.

## Main results

- `PaperLib.FirstOrder.Language.isEquationallyNoetherian_iff_pos`,
  `PaperLib.FirstOrder.Language.IsEquationallyNoetherian.exists_finite`,
  `PaperLib.FirstOrder.Language.isEquationallyNoetherian_iff_finite`: equivalence of equational
  Noetherianity across all arities `n : ℕ`, positive arities `0 < n`, and finite variable types
  in arbitrary universes.
- `PaperLib.FirstOrder.Language.IsKotovSeq.injective_points`,
  `PaperLib.FirstOrder.Language.IsKotovSeq.injective_formulas`,
  `PaperLib.FirstOrder.Language.IsKotovSeq.infinite_range_formulas`,
  `PaperLib.FirstOrder.Language.IsKotovSeq.nonempty_var`,
  `PaperLib.FirstOrder.Language.IsKotovSeq.infinite_carrier`,
  `PaperLib.FirstOrder.Language.IsKotovSeq.comp_strictMono`,
  `PaperLib.FirstOrder.Language.IsKotovSeq.not_exists_finite_algebraicSet_eq`,
  `PaperLib.FirstOrder.Language.exists_isKotovSeq_of_not_exists_finite_algebraicSet_eq`,
  `PaperLib.FirstOrder.Language.IsKotovSeq.exists_strictMono_of_infinite_subset`: structural
  properties, extraction, and infinite-subsystem stability of Kotov witness sequences.
- `PaperLib.FirstOrder.Language.not_isEquationallyNoetherian_iff_exists_isKotovSeq`,
  `PaperLib.FirstOrder.Language.not_isEquationallyNoetherian_iff_exists_pos_isKotovSeq`,
  `PaperLib.FirstOrder.Language.isEquationallyNoetherian_iff_wellFoundedLT`: Kotov's sequence
  criterion and descending chain condition characterization of equational Noetherianity.
- `PaperLib.FirstOrder.Language.isEquationallyNoetherian_of_finite`,
  `PaperLib.FirstOrder.Language.LHom.isEquationallyNoetherian_of_isExpansionOn`,
  `PaperLib.FirstOrder.Language.LEquiv.isEquationallyNoetherian_iff`,
  `PaperLib.FirstOrder.Language.Embedding.isEquationallyNoetherian`,
  `PaperLib.FirstOrder.Language.Equiv.isEquationallyNoetherian_iff`,
  `PaperLib.FirstOrder.Language.IsEquationallyNoetherian.prod`,
  `PaperLib.FirstOrder.Language.IsEquationallyNoetherian.pi`: finiteness criterion and permanence
  under language reducts, embeddings, isomorphisms, and binary/finite direct products.
- `PaperLib.FirstOrder.Language.IsKotovSeq.finite_setOf_bdEqual`,
  `PaperLib.FirstOrder.Language.IsKotovSeq.ncard_setOf_bdEqual_le`,
  `PaperLib.FirstOrder.Language.isEquationallyNoetherian_of_arity_le_one`,
  `PaperLib.FirstOrder.Language.isEquationallyNoetherian_of_finite_relations_constants`:
  term-equality index bound and unconditional Noetherianity criteria for unary signatures and finite
  relational-plus-constants signatures.
- `PaperLib.FirstOrder.Language.empty_withConstants_isEquationallyNoetherian`,
  `PaperLib.FirstOrder.Language.empty_withConstants_nat_isEquationallyNoetherian`,
  `PaperLib.FirstOrder.Language.order_isEquationallyNoetherian`,
  `PaperLib.FirstOrder.Language.not_order_withConstants_isEquationallyNoetherian_of_infinite`,
  `PaperLib.FirstOrder.Language.not_order_withConstants_nat_isEquationallyNoetherian`: positive and
  negative sharpness witnesses on infinite carriers and `ℕ`.

## References

- Gilbert Baumslag, Alexei Myasnikov, and Vladimir Remeslennikov, *Algebraic Geometry over Groups
  I. Algebraic Sets and Ideal Theory*, J. Algebra **219** (1999), no. 1, 16–79,
  `doi:10.1006/jabr.1999.7881`.
- E. Yu. Daniyarova, A. G. Myasnikov, and V. N. Remeslennikov, *Algebraic geometry over algebraic
  structures III: Equationally Noetherian property and compactness*, Southeast Asian Bull. Math.
  (2010), `doi:10.48550/arxiv.1002.4243`, `Zbl 1240.08002`.
- Matvei V. Kotov, *Equationally Noetherian Algebras and Chain Conditions*, preprint (2013),
  `arXiv:1308.3451`.
- Ivan Buchinskiy, Matvei Kotov, and Alexander Treier, *On equationally Noetherian predicate
  structures*, Groups Complex. Cryptol. **16** (2024), no. 1,
  `doi:10.46298/jgcc.2024.16.1.13872`.
- Wilfrid Hodges, *Model Theory*, Encyclopedia of Mathematics and its Applications, vol. 42,
  Cambridge University Press, 1993, `ISBN 978-0-521-30442-9`, `doi:10.1017/cbo9780511551574`.
- David Marker, *Model Theory: An Introduction*, Graduate Texts in Mathematics, vol. 217,
  Springer-Verlag, New York, 2002, `ISBN 0-387-98760-6`, `doi:10.1007/b98860`,
  `Zbl 1003.03034`.
-/

public section

universe u v u₁ v₁ u₂ v₂ w w' u'

open FirstOrder FirstOrder.Language

namespace PaperLib.FirstOrder.Language

/-! ### Equationally Noetherian Structures (`IsEquationallyNoetherian`) -/

section EquationalNoetherian

variable (L : Language.{u, v}) (M : Type w) [L.Structure M]

/-- An `L`-structure `M` is equationally Noetherian if for every arity `n : ℕ` and every set `S` of
atomic `L`-formulas in `Fin n` free variables, there exists a finite subset `S₀ ⊆ S` cutting out
the same algebraic set in `Fin n → M` as `S`. -/
def IsEquationallyNoetherian : Prop :=
  ∀ (n : ℕ) (S : Set (L.Formula (Fin n))), (∀ φ ∈ S, φ.IsAtomic) →
    ∃ S₀ ⊆ S, S₀.Finite ∧ algebraicSet L M S₀ = algebraicSet L M S

/-- Definitional unfolding of `PaperLib.FirstOrder.Language.IsEquationallyNoetherian`. -/
theorem isEquationallyNoetherian_def :
    IsEquationallyNoetherian L M =
      (∀ (n : ℕ) (S : Set (L.Formula (Fin n))), (∀ φ ∈ S, φ.IsAtomic) →
        ∃ S₀ ⊆ S, S₀.Finite ∧ algebraicSet L M S₀ = algebraicSet L M S) :=
  by rfl

variable {L M}

/-- Characterization of `PaperLib.FirstOrder.Language.IsEquationallyNoetherian`. -/
theorem isEquationallyNoetherian_iff :
    IsEquationallyNoetherian L M ↔
      ∀ (n : ℕ) (S : Set (L.Formula (Fin n))), (∀ φ ∈ S, φ.IsAtomic) →
        ∃ S₀ ⊆ S, S₀.Finite ∧ algebraicSet L M S₀ = algebraicSet L M S :=
  Iff.rfl

/-- Equational Noetherianity over all `n : ℕ` is equivalent to the condition restricted to positive
arities `0 < n`, since `Fin 0 → M` is a subsingleton space. -/
theorem isEquationallyNoetherian_iff_pos :
    IsEquationallyNoetherian L M ↔
      ∀ (n : ℕ), 0 < n → ∀ (S : Set (L.Formula (Fin n))), (∀ φ ∈ S, φ.IsAtomic) →
        ∃ S₀ ⊆ S, S₀.Finite ∧ algebraicSet L M S₀ = algebraicSet L M S := by
  refine ⟨fun h n _ S hS ↦ h n S hS, fun h n S hS ↦ ?_⟩
  cases n with
  | zero =>
    obtain ⟨S₀, hsub, hss, heq⟩ := exists_subsingleton_algebraicSet_eq_of_isEmpty (M := M) S
    exact ⟨S₀, hsub, hss.finite, heq⟩
  | succ m => exact h (m + 1) (Nat.succ_pos m) S hS

/-- An equationally Noetherian `L`-structure reduces every atomic system over an arbitrary finite
variable type `[Finite α]` (in any universe `Type u'`) to a finite equivalent subsystem. -/
theorem IsEquationallyNoetherian.exists_finite {α : Type u'} [Finite α]
    (hM : IsEquationallyNoetherian L M) {S : Set (L.Formula α)} (hS : ∀ φ ∈ S, φ.IsAtomic) :
    ∃ S₀ ⊆ S, S₀.Finite ∧ algebraicSet L M S₀ = algebraicSet L M S := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin α
  refine exists_finite_algebraicSet_eq_of_map (Formula.relabel e) (· ∘ e.symm) ?_ ?_
  · intro v φ _
    rw [Formula.realize_relabel]
    have hve : (v ∘ e.symm) ∘ e = v := funext fun x ↦ congrArg v (e.symm_apply_apply x)
    rw [hve]
  · refine hM n (Formula.relabel e '' S) ?_
    rintro _ ⟨φ, hφ, rfl⟩
    exact Formula.isAtomic_relabel (hS φ hφ) e

/-- Equational Noetherianity is equivalent to finite-subsystem reduction over all finite variable
types `α : Type u'` in any fixed universe `u'`. -/
theorem isEquationallyNoetherian_iff_finite :
    IsEquationallyNoetherian L M ↔
      ∀ (α : Type u') [Finite α] (S : Set (L.Formula α)), (∀ φ ∈ S, φ.IsAtomic) →
        ∃ S₀ ⊆ S, S₀.Finite ∧ algebraicSet L M S₀ = algebraicSet L M S := by
  refine ⟨fun hM α _ S hS ↦ hM.exists_finite hS, fun h n S hS ↦ ?_⟩
  let e : Fin n ≃ ULift.{u'} (Fin n) := _root_.Equiv.ulift.symm
  refine exists_finite_algebraicSet_eq_of_map (Formula.relabel e) (· ∘ e.symm) ?_ ?_
  · intro v φ _
    rw [Formula.realize_relabel]
    have hve : (v ∘ e.symm) ∘ e = v := funext fun x ↦ congrArg v (e.symm_apply_apply x)
    rw [hve]
  · refine h (ULift.{u'} (Fin n)) (Formula.relabel e '' S) ?_
    rintro _ ⟨φ, hφ, rfl⟩
    exact Formula.isAtomic_relabel (hS φ hφ) e

end EquationalNoetherian

/-! ### Kotov Witness Sequences and Characterizations of Equational Noetherianity -/

section Kotov

variable (L : Language.{u, v}) (M : Type w) [L.Structure M]

/-- A sequence of valuations `a : ℕ → α → M` and formulas `s : ℕ → L.Formula α` forms a Kotov
witness sequence over `M` if each `a i` refutes `s i` and satisfies `s j` for every `j < i`. -/
def IsKotovSeq {α : Type u'} (a : ℕ → α → M) (s : ℕ → L.Formula α) : Prop :=
  (∀ i, ¬ (s i).Realize (a i)) ∧ ∀ ⦃j i : ℕ⦄, j < i → (s j).Realize (a i)

/-- Definitional unfolding of `PaperLib.FirstOrder.Language.IsKotovSeq`. -/
theorem isKotovSeq_def {α : Type u'} (a : ℕ → α → M) (s : ℕ → L.Formula α) :
    IsKotovSeq L M a s =
      ((∀ i, ¬ (s i).Realize (a i)) ∧ ∀ ⦃j i : ℕ⦄, j < i → (s j).Realize (a i)) :=
  by rfl

variable {L M} {α : Type u'}

/-- Characterization of `PaperLib.FirstOrder.Language.IsKotovSeq`. -/
@[grind =]
theorem isKotovSeq_iff {a : ℕ → α → M} {s : ℕ → L.Formula α} :
    IsKotovSeq L M a s ↔
      (∀ i, ¬ (s i).Realize (a i)) ∧ ∀ ⦃j i : ℕ⦄, j < i → (s j).Realize (a i) :=
  Iff.rfl

/-- Diagonal refutation property `¬ (s i).Realize (a i)` of a Kotov witness sequence. -/
theorem IsKotovSeq.not_realize_self {a : ℕ → α → M} {s : ℕ → L.Formula α}
    (h : IsKotovSeq L M a s) (i : ℕ) : ¬ (s i).Realize (a i) :=
  h.1 i

/-- Sub-diagonal satisfaction `(s j).Realize (a i)` for `j < i` in a Kotov witness sequence. -/
theorem IsKotovSeq.realize_of_lt {a : ℕ → α → M} {s : ℕ → L.Formula α}
    (h : IsKotovSeq L M a s) {j i : ℕ} (hji : j < i) : (s j).Realize (a i) :=
  h.2 hji

/-- The valuation sequence `a` of any Kotov witness sequence is injective. -/
theorem IsKotovSeq.injective_points {a : ℕ → α → M} {s : ℕ → L.Formula α}
    (h : IsKotovSeq L M a s) : Function.Injective a := by
  intro i j hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact False.elim (h.1 i (hij ▸ h.2 hlt))
  · rfl
  · exact False.elim (h.1 j (hij.symm ▸ h.2 hgt))

/-- The formula sequence `s` of any Kotov witness sequence is injective. -/
theorem IsKotovSeq.injective_formulas {a : ℕ → α → M} {s : ℕ → L.Formula α}
    (h : IsKotovSeq L M a s) : Function.Injective s := by
  intro i j hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact False.elim (h.1 j (hij ▸ h.2 hlt))
  · rfl
  · exact False.elim (h.1 i (hij.symm ▸ h.2 hgt))

/-- The formula range `Set.range s` of any Kotov witness sequence is infinite. -/
theorem IsKotovSeq.infinite_range_formulas {a : ℕ → α → M} {s : ℕ → L.Formula α}
    (h : IsKotovSeq L M a s) : (Set.range s).Infinite :=
  Set.infinite_range_of_injective h.injective_formulas

/-- Any Kotov witness sequence forces the variable index type `α` to be nonempty. -/
theorem IsKotovSeq.nonempty_var {a : ℕ → α → M} {s : ℕ → L.Formula α}
    (h : IsKotovSeq L M a s) : Nonempty α := by
  by_contra hα
  rw [not_nonempty_iff] at hα
  exact absurd (h.injective_points (Subsingleton.elim (a 0) (a 1))) (by decide)

/-- Any Kotov witness sequence over a finite variable type `[Finite α]` forces the carrier `M` to
be infinite. -/
theorem IsKotovSeq.infinite_carrier [Finite α] {a : ℕ → α → M} {s : ℕ → L.Formula α}
    (h : IsKotovSeq L M a s) : Infinite M := by
  by_contra hM
  rw [not_infinite_iff_finite] at hM
  have hinf : Infinite (α → M) := Infinite.of_injective a h.injective_points
  exact not_finite (α → M)

/-- Passing to any strictly increasing index map `σ : ℕ → ℕ` preserves Kotov witness sequences. -/
theorem IsKotovSeq.comp_strictMono {a : ℕ → α → M} {s : ℕ → L.Formula α}
    (h : IsKotovSeq L M a s) {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    IsKotovSeq L M (a ∘ σ) (s ∘ σ) :=
  ⟨fun i ↦ h.1 (σ i), fun _ _ hji ↦ h.2 (hσ hji)⟩

/-- No Kotov witness sequence admits a finite equivalent subsystem of `Set.range s` over `M`. -/
theorem IsKotovSeq.not_exists_finite_algebraicSet_eq {a : ℕ → α → M} {s : ℕ → L.Formula α}
    (h : IsKotovSeq L M a s) :
    ¬ ∃ S₀ ⊆ Set.range s, S₀.Finite ∧
      algebraicSet L M S₀ = algebraicSet L M (Set.range s) := by
  rintro ⟨S₀, hS₀_sub, hS₀_fin, hS₀_eq⟩
  have hI_fin : (s ⁻¹' S₀).Finite := hS₀_fin.preimage h.injective_formulas.injOn
  obtain ⟨B, hB⟩ := hI_fin.bddAbove
  let m : ℕ := B + 1
  have ham : a m ∈ algebraicSet L M S₀ := by
    rw [mem_algebraicSet_iff]
    intro φ hφ
    obtain ⟨j, rfl⟩ := hS₀_sub hφ
    have hjB : j ≤ B := hB hφ
    exact h.2 (Nat.lt_succ_of_le hjB)
  rw [hS₀_eq, mem_algebraicSet_iff] at ham
  exact h.1 m (ham (s m) ⟨m, rfl⟩)

/-- Every formula system `S` admitting no finite equivalent subsystem over `M` contains a Kotov
witness sequence whose formula range likewise admits no finite equivalent subsystem. -/
theorem exists_isKotovSeq_of_not_exists_finite_algebraicSet_eq {S : Set (L.Formula α)}
    (hS : ¬ ∃ S₀ ⊆ S, S₀.Finite ∧ algebraicSet L M S₀ = algebraicSet L M S) :
    ∃ (a : ℕ → α → M) (s : ℕ → L.Formula α),
      (∀ i, s i ∈ S) ∧ IsKotovSeq L M a s ∧
        ¬ ∃ S₀ ⊆ Set.range s, S₀.Finite ∧
          algebraicSet L M S₀ = algebraicSet L M (Set.range s) := by
  have hstep : ∀ l : List S,
      ∃ (v : α → M) (φ : S), (∀ ψ ∈ l, ψ.1.Realize v) ∧ ¬ φ.1.Realize v := by
    intro l
    let T : Set (L.Formula α) := Subtype.val '' {ψ : S | ψ ∈ l}
    have hT_sub : T ⊆ S := by rintro _ ⟨ψ, _, rfl⟩; exact ψ.2
    have hT_fin : T.Finite := l.finite_toSet.image Subtype.val
    have hne : algebraicSet L M T ≠ algebraicSet L M S := fun heq ↦ hS ⟨T, hT_sub, hT_fin, heq⟩
    have hnot : ¬ (algebraicSet L M T ⊆ algebraicSet L M S) := fun hsub ↦
      hne (Set.Subset.antisymm hsub (algebraicSet_antitone hT_sub))
    rw [Set.not_subset] at hnot
    obtain ⟨v, hvT, hvS⟩ := hnot
    rw [mem_algebraicSet_iff] at hvS
    push Not at hvS
    obtain ⟨φ, hφS, hφ⟩ := hvS
    exact ⟨v, ⟨φ, hφS⟩, fun ψ hψ ↦ (mem_algebraicSet_iff.mp hvT) ψ.1 ⟨ψ, hψ, rfl⟩, hφ⟩
  choose nextV nextF hsat hrefute using hstep
  let prefs : ℕ → List S := fun n ↦ Nat.rec [] (fun _ l ↦ l ++ [nextF l]) n
  have hmem_prefs : ∀ {j i : ℕ}, j < i → nextF (prefs j) ∈ prefs i := by
    intro j i hji
    induction i with
    | zero => exact absurd hji (Nat.not_lt_zero j)
    | succ k ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hji with hlt | rfl
      · exact List.mem_append_left _ (ih hlt)
      · exact List.mem_append_right _ (List.mem_singleton_self _)
  let a : ℕ → α → M := fun i ↦ nextV (prefs i)
  let s : ℕ → L.Formula α := fun i ↦ (nextF (prefs i)).1
  have hK : IsKotovSeq L M a s :=
    ⟨fun i ↦ hrefute (prefs i), fun _ _ hji ↦ hsat (prefs _) _ (hmem_prefs hji)⟩
  exact ⟨a, s, fun i ↦ (nextF (prefs i)).2, hK, hK.not_exists_finite_algebraicSet_eq⟩

/-- Every infinite subset `S'' ⊆ Set.range s` of a Kotov witness sequence `(a, s)` is enumerated by
some strictly increasing `σ : ℕ → ℕ` such that `(a ∘ σ, s ∘ σ)` is a Kotov witness sequence and
`S''` admits no finite equivalent subsystem over `M`. -/
theorem IsKotovSeq.exists_strictMono_of_infinite_subset {a : ℕ → α → M} {s : ℕ → L.Formula α}
    (h : IsKotovSeq L M a s) {S'' : Set (L.Formula α)}
    (hsub : S'' ⊆ Set.range s) (hinf : S''.Infinite) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ Set.range (s ∘ σ) = S'' ∧
      IsKotovSeq L M (a ∘ σ) (s ∘ σ) ∧
      ¬ ∃ S₀ ⊆ S'', S₀.Finite ∧ algebraicSet L M S₀ = algebraicSet L M S'' := by
  classical
  let I : Set ℕ := s ⁻¹' S''
  have hsI : s '' I = S'' := by
    rw [Set.image_preimage_eq_inter_range, Set.inter_eq_self_of_subset_left hsub]
  have hI_inf : I.Infinite := fun hfin ↦ hinf (hsI ▸ hfin.image s)
  let _ : Infinite I := hI_inf.to_subtype
  have hσ : StrictMono (Nat.orderEmbeddingOfSet I) := (Nat.orderEmbeddingOfSet I).strictMono
  have hrange : Set.range (s ∘ Nat.orderEmbeddingOfSet I) = S'' := by
    rw [Set.range_comp, Nat.orderEmbeddingOfSet_range, hsI]
  have hK' : IsKotovSeq L M (a ∘ Nat.orderEmbeddingOfSet I) (s ∘ Nat.orderEmbeddingOfSet I) :=
    h.comp_strictMono hσ
  refine ⟨Nat.orderEmbeddingOfSet I, hσ, hrange, hK', ?_⟩
  have hno := hK'.not_exists_finite_algebraicSet_eq
  rwa [hrange] at hno

/-- Kotov's Criterion: `M` fails to be equationally Noetherian if and only if there exists an
atomic Kotov witness sequence over `M` in `Fin n` variables for some `n : ℕ`. -/
theorem not_isEquationallyNoetherian_iff_exists_isKotovSeq :
    ¬ IsEquationallyNoetherian L M ↔
      ∃ (n : ℕ) (a : ℕ → Fin n → M) (s : ℕ → L.Formula (Fin n)),
        (∀ i, (s i).IsAtomic) ∧ IsKotovSeq L M a s := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · simp only [isEquationallyNoetherian_iff, not_forall] at h
    obtain ⟨n, S, hS_atom, hS_no⟩ := h
    obtain ⟨a, s, hsS, hK, _⟩ := exists_isKotovSeq_of_not_exists_finite_algebraicSet_eq hS_no
    exact ⟨n, a, s, fun i ↦ hS_atom (s i) (hsS i), hK⟩
  · rintro ⟨n, a, s, hatom, hK⟩ hM
    exact hK.not_exists_finite_algebraicSet_eq
      (hM n (Set.range s) (by rintro _ ⟨i, rfl⟩; exact hatom i))

/-- Positive-arity Kotov Criterion: `M` fails to be equationally Noetherian if and only if there
exists an atomic Kotov witness sequence over `M` in `Fin n` variables with `0 < n`. -/
theorem not_isEquationallyNoetherian_iff_exists_pos_isKotovSeq :
    ¬ IsEquationallyNoetherian L M ↔
      ∃ (n : ℕ) (a : ℕ → Fin n → M) (s : ℕ → L.Formula (Fin n)),
        0 < n ∧ (∀ i, (s i).IsAtomic) ∧ IsKotovSeq L M a s := by
  rw [not_isEquationallyNoetherian_iff_exists_isKotovSeq]
  refine ⟨?_, fun ⟨n, a, s, _, hatom, hK⟩ ↦ ⟨n, a, s, hatom, hK⟩⟩
  rintro ⟨n, a, s, hatom, hK⟩
  obtain ⟨x⟩ := hK.nonempty_var
  exact ⟨n, a, s, x.pos, hatom, hK⟩

/-- Descending Chain Condition characterization: `M` is equationally Noetherian if and only if for
every `n : ℕ`, the poset of algebraic sets in `Fin n → M` is well-founded under `<`. -/
theorem isEquationallyNoetherian_iff_wellFoundedLT :
    IsEquationallyNoetherian L M ↔
      ∀ n : ℕ, WellFoundedLT {Y : Set (Fin n → M) // IsAlgebraicSet L M Y} := by
  refine ⟨fun hM n ↦ ?_, fun hwf ↦ ?_⟩
  · rw [WellFoundedLT, RelEmbedding.wellFounded_iff_isEmpty]
    refine ⟨fun f ↦ ?_⟩
    have hanti : Antitone (fun k : ℕ ↦ (f k).1) := by
      intro j k hjk
      rcases eq_or_lt_of_le hjk with rfl | hlt
      · exact Set.Subset.rfl
      · exact le_of_lt (f.map_rel_iff.mpr hlt)
    have hex : ∀ k : ℕ, ∃ S : Set (L.Formula (Fin n)),
        (∀ φ ∈ S, φ.IsAtomic) ∧ algebraicSet L M S = (f k).1 :=
      fun k ↦ isAlgebraicSet_iff.mp (f k).2
    choose S hS_atom hS_eq using hex
    obtain ⟨S₀, hS₀_sub, hS₀_fin, hS₀_eq⟩ := hM n (⋃ k, S k) (by
      rintro φ hφ
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hφ
      exact hS_atom k φ hk)
    have hidx : ∀ ψ : S₀, ∃ k : ℕ, ψ.1 ∈ S k :=
      fun ψ ↦ Set.mem_iUnion.mp (hS₀_sub ψ.2)
    choose idx hidx_mem using hidx
    let _ : Finite S₀ := hS₀_fin.to_subtype
    have hrange_fin : (Set.range idx).Finite := Set.toFinite (Set.range idx)
    obtain ⟨N, hN⟩ := hrange_fin.bddAbove
    have hle : f N ≤ f (N + 1) := by
      intro v hv
      have hv₀ : v ∈ algebraicSet L M S₀ := by
        rw [mem_algebraicSet_iff]
        intro φ hφ
        have hkN : idx ⟨φ, hφ⟩ ≤ N := hN ⟨⟨φ, hφ⟩, rfl⟩
        have hvk : v ∈ algebraicSet L M (S (idx ⟨φ, hφ⟩)) := by
          rw [hS_eq]
          exact hanti hkN hv
        exact (mem_algebraicSet_iff.mp hvk) φ (hidx_mem ⟨φ, hφ⟩)
      rw [hS₀_eq, algebraicSet_iUnion, Set.mem_iInter] at hv₀
      have hv_next := hv₀ (N + 1)
      rwa [hS_eq] at hv_next
    exact not_le_of_gt (f.map_rel_iff.mpr (Nat.lt_succ_self N)) hle
  · by_contra hnot
    obtain ⟨n, a, s, hatom, hK⟩ := not_isEquationallyNoetherian_iff_exists_isKotovSeq.mp hnot
    let _ := hwf n
    let Y : ℕ → {Y : Set (Fin n → M) // IsAlgebraicSet L M Y} := fun k ↦
      ⟨algebraicSet L M (s '' {j : ℕ | j < k}),
        IsAlgebraicSet.of_isAtomic (by rintro _ ⟨j, _, rfl⟩; exact hatom j)⟩
    have hstrict : StrictAnti Y := strictAnti_nat_of_succ_lt fun k ↦ by
      refine lt_of_le_not_ge ?_ ?_
      · exact algebraicSet_antitone (Set.image_mono fun j hj ↦ Nat.lt_succ_of_lt hj)
      · intro hsub
        have hak : a k ∈ (Y k).1 := by
          rw [mem_algebraicSet_iff]
          rintro _ ⟨j, hj, rfl⟩
          exact hK.realize_of_lt hj
        exact hK.not_realize_self k
          ((mem_algebraicSet_iff.mp (hsub hak)) (s k) ⟨k, Nat.lt_succ_self k, rfl⟩)
    exact not_strictAnti_of_wellFoundedLT Y hstrict

end Kotov

/-! ### Permanence Properties and Finite Direct Products -/

section PermanenceAndProducts

/-- Every `L`-structure on a finite carrier `[Finite M]` is equationally Noetherian. -/
theorem isEquationallyNoetherian_of_finite {L : Language.{u, v}} {M : Type w} [L.Structure M]
    [Finite M] : IsEquationallyNoetherian L M := by
  by_contra h
  obtain ⟨_, _, _, _, hK⟩ := not_isEquationallyNoetherian_iff_exists_isKotovSeq.mp h
  have _ : Infinite M := hK.infinite_carrier
  exact not_finite M

/-- Equational Noetherianity descends along language reducts (`ϕ.IsExpansionOn M`). -/
theorem LHom.isEquationallyNoetherian_of_isExpansionOn
    {L : Language.{u₁, v₁}} {L' : Language.{u₂, v₂}} {M : Type w}
    [Language.Structure L M] [Language.Structure L' M] (ϕ : L →ᴸ L') [ϕ.IsExpansionOn M]
    (hM : IsEquationallyNoetherian L' M) : IsEquationallyNoetherian L M := by
  intro n S hS
  refine exists_finite_algebraicSet_eq_of_map ϕ.onFormula id
    (fun v φ _ ↦ ϕ.realize_onFormula φ (v := v)) ?_
  refine hM n (ϕ.onFormula '' S) ?_
  rintro _ ⟨φ, hφ, rfl⟩
  exact LHom.isAtomic_onFormula (hS φ hφ) ϕ

/-- Language equivalences preserve and reflect equational Noetherianity on compatible structures. -/
theorem LEquiv.isEquationallyNoetherian_iff
    {L : Language.{u₁, v₁}} {L' : Language.{u₂, v₂}} {M : Type w}
    [Language.Structure L M] [Language.Structure L' M] (ϕ : L ≃ᴸ L')
    [LHom.IsExpansionOn ϕ.toLHom M] [LHom.IsExpansionOn ϕ.symm.toLHom M] :
    IsEquationallyNoetherian L M ↔ IsEquationallyNoetherian L' M :=
  ⟨LHom.isEquationallyNoetherian_of_isExpansionOn ϕ.symm.toLHom,
    LHom.isEquationallyNoetherian_of_isExpansionOn ϕ.toLHom⟩

/-- Equational Noetherianity pulls back along `L`-embeddings `f : N ↪[L] M`. -/
theorem Embedding.isEquationallyNoetherian {L : Language.{u, v}} {N : Type w} {M : Type w'}
    [L.Structure N] [L.Structure M] (f : N ↪[L] M) (hM : IsEquationallyNoetherian L M) :
    IsEquationallyNoetherian L N := by
  intro n S hS
  refine exists_finite_algebraicSet_eq_of_map id (f ∘ ·)
    (fun v φ hφ ↦ Formula.IsAtomic.realize_embedding (hS φ hφ) f) ?_
  rw [Set.image_id]
  exact hM n S hS

/-- `L`-isomorphisms preserve and reflect equational Noetherianity. -/
theorem Equiv.isEquationallyNoetherian_iff {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (e : M ≃[L] N) :
    IsEquationallyNoetherian L M ↔ IsEquationallyNoetherian L N :=
  ⟨Embedding.isEquationallyNoetherian e.symm.toEmbedding,
    Embedding.isEquationallyNoetherian e.toEmbedding⟩

/-- Binary direct products of equationally Noetherian `L`-structures are equationally Noetherian. -/
theorem IsEquationallyNoetherian.prod {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (hM : IsEquationallyNoetherian L M)
    (hN : IsEquationallyNoetherian L N) : IsEquationallyNoetherian L (M × N) := by
  intro n S hS
  obtain ⟨S₁, hS₁_sub, hS₁_fin, hS₁_eq⟩ := hM n S hS
  obtain ⟨S₂, hS₂_sub, hS₂_fin, hS₂_eq⟩ := hN n S hS
  have hrealize : ∀ {φ : L.Formula (Fin n)}, φ.IsAtomic → ∀ v : Fin n → M × N,
      φ.Realize v ↔ φ.Realize (Prod.fst ∘ v) ∧ φ.Realize (Prod.snd ∘ v) := by
    intro φ hφ v
    have h := BoundedFormula.IsAtomic.realize_prod hφ v default
    rwa [Subsingleton.elim (Prod.fst ∘ (default : Fin 0 → M × N)) default,
      Subsingleton.elim (Prod.snd ∘ (default : Fin 0 → M × N)) default] at h
  refine ⟨S₁ ∪ S₂, Set.union_subset hS₁_sub hS₂_sub, hS₁_fin.union hS₂_fin,
    Set.Subset.antisymm (fun v hv ↦ mem_algebraicSet_iff.mpr fun φ hφ ↦ ?_)
      (algebraicSet_antitone (Set.union_subset hS₁_sub hS₂_sub))⟩
  have hv₁ : Prod.fst ∘ v ∈ algebraicSet L M S₁ :=
    mem_algebraicSet_iff.mpr fun ψ hψ ↦
      ((hrealize (hS ψ (hS₁_sub hψ)) v).mp ((mem_algebraicSet_iff.mp hv) ψ (Or.inl hψ))).1
  have hv₂ : Prod.snd ∘ v ∈ algebraicSet L N S₂ :=
    mem_algebraicSet_iff.mpr fun ψ hψ ↦
      ((hrealize (hS ψ (hS₂_sub hψ)) v).mp ((mem_algebraicSet_iff.mp hv) ψ (Or.inr hψ))).2
  rw [hS₁_eq, mem_algebraicSet_iff] at hv₁
  rw [hS₂_eq, mem_algebraicSet_iff] at hv₂
  exact (hrealize (hS φ hφ) v).mpr ⟨hv₁ φ hφ, hv₂ φ hφ⟩

/-- Finite indexed direct products of equationally Noetherian `L`-structures are equationally
Noetherian. -/
theorem IsEquationallyNoetherian.pi {L : Language.{u, v}} {ι : Type*} [Finite ι]
    {Mᵢ : ι → Type w} [∀ i, L.Structure (Mᵢ i)]
    (hM : ∀ i : ι, IsEquationallyNoetherian L (Mᵢ i)) :
    IsEquationallyNoetherian L (∀ i, Mᵢ i) := by
  intro n S hS
  choose T hT_sub hT_fin hT_eq using fun i ↦ hM i n S hS
  have hrealize : ∀ {φ : L.Formula (Fin n)}, φ.IsAtomic → ∀ v : Fin n → ∀ i, Mᵢ i,
      φ.Realize v ↔ ∀ i, φ.Realize (fun a ↦ v a i) := by
    intro φ hφ v
    have h := BoundedFormula.IsAtomic.realize_pi hφ v default
    refine h.trans (forall_congr' fun i ↦ ?_)
    rw [Subsingleton.elim (fun k : Fin 0 ↦ (default : Fin 0 → ∀ j, Mᵢ j) k i) default]
    rfl
  refine ⟨⋃ i, T i, Set.iUnion_subset hT_sub, Set.finite_iUnion hT_fin,
    Set.Subset.antisymm (fun v hv ↦ mem_algebraicSet_iff.mpr fun φ hφ ↦ ?_)
      (algebraicSet_antitone (Set.iUnion_subset hT_sub))⟩
  refine (hrealize (hS φ hφ) v).mpr fun i ↦ ?_
  have hvi : (fun a ↦ v a i) ∈ algebraicSet L (Mᵢ i) (T i) :=
    mem_algebraicSet_iff.mpr fun ψ hψ ↦
      (hrealize (hS ψ (hT_sub i hψ)) v).mp
        ((mem_algebraicSet_iff.mp hv) ψ (Set.mem_iUnion.mpr ⟨i, hψ⟩)) i
  rw [hT_eq i, mem_algebraicSet_iff] at hvi
  exact hvi φ hφ

end PermanenceAndProducts

/-! ### Equality Kotov Bound and Unary / Finite-Symbol Criteria -/

section FinitenessCriteria

/-- Adjoining constants `γ` to a relational language `L` adds no positive-arity function symbols. -/
scoped instance instIsEmptyFunctionsSuccWithConstants {L : Language.{u, v}} [L.IsRelational]
    (γ : Type w') (n : ℕ) : IsEmpty (L[[γ]].Functions (n + 1)) :=
  ⟨fun
    | Sum.inl f => isEmptyElim f
    | Sum.inr c => isEmptyElim c⟩

/-- Adjoining constants `γ` to an algebraic language `L` adds no relation symbols. -/
scoped instance instIsEmptyRelationsWithConstants {L : Language.{u, v}} [L.IsAlgebraic]
    (γ : Type w') (n : ℕ) : IsEmpty (L[[γ]].Relations n) :=
  ⟨fun
    | Sum.inl r => isEmptyElim r
    | Sum.inr r => r.elim⟩

private lemma term_eq_var_or_const {L : Language.{u, v}} [∀ n, IsEmpty (L.Functions (n + 1))]
    {α : Type u'} (t : L.Term (α ⊕ Fin 0)) :
    (∃ x : α, t = Term.var (Sum.inl x)) ∨ ∃ c : L.Functions 0, t = Term.func c Fin.elim0 := by
  cases t with
  | var s =>
    rcases s with x | k
    · exact Or.inl ⟨x, rfl⟩
    · exact Fin.elim0 k
  | func f ts =>
    rename_i l
    cases l with
    | zero => exact Or.inr ⟨f, congrArg (Term.func f) (Subsingleton.elim ts Fin.elim0)⟩
    | succ m => exact isEmptyElim f

private lemma IsKotovSeq.exists_injective_setOf_bdEqual {L : Language.{u, v}}
    [∀ n, IsEmpty (L.Functions (n + 1))] {M : Type w} [L.Structure M]
    {α : Type u'} {a : ℕ → α → M} {s : ℕ → L.Formula α}
    (hK : IsKotovSeq L M a s) :
    ∃ encode : {i : ℕ | ∃ t₁ t₂ : L.Term (α ⊕ Fin 0), s i = t₁.bdEqual t₂} → (α × α) ⊕ α,
      Function.Injective encode := by
  let E : Set ℕ := {i : ℕ | ∃ t₁ t₂ : L.Term (α ⊕ Fin 0), s i = t₁.bdEqual t₂}
  have hex : ∀ idx : E, ∃ code : (α × α) ⊕ α,
      match code with
      | Sum.inl p => ∀ v : α → M, (s idx.1).Realize v ↔ v p.1 = v p.2
      | Sum.inr x => ∃ m : M, ∀ v : α → M, (s idx.1).Realize v ↔ v x = m := by
    intro idx
    obtain ⟨t₁, t₂, hs⟩ := idx.2
    rcases term_eq_var_or_const t₁ with ⟨x₁, rfl⟩ | ⟨c₁, rfl⟩ <;>
      rcases term_eq_var_or_const t₂ with ⟨x₂, rfl⟩ | ⟨c₂, rfl⟩
    · refine ⟨Sum.inl (x₁, x₂), fun v ↦ ?_⟩
      simp [hs, Formula.Realize]
    · refine ⟨Sum.inr x₁, Structure.funMap c₂ Fin.elim0, fun v ↦ ?_⟩
      rw [hs]
      simp only [Formula.Realize, BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inl,
        Term.realize_func]
      rw [Subsingleton.elim (fun i : Fin 0 ↦ (Fin.elim0 i : L.Term (α ⊕ Fin 0)).realize
        (Sum.elim v default)) Fin.elim0]
    · refine ⟨Sum.inr x₂, Structure.funMap c₁ Fin.elim0, fun v ↦ ?_⟩
      rw [hs]
      simp only [Formula.Realize, BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inl,
        Term.realize_func]
      rw [Subsingleton.elim (fun i : Fin 0 ↦ (Fin.elim0 i : L.Term (α ⊕ Fin 0)).realize
        (Sum.elim v default)) Fin.elim0]
      exact eq_comm
    · exfalso
      have h_indep : ∀ v : α → M,
          (s idx.1).Realize v ↔ Structure.funMap c₁ (Fin.elim0 : Fin 0 → M) =
            Structure.funMap c₂ Fin.elim0 := by
        intro v
        rw [hs]
        simp only [Formula.Realize, BoundedFormula.realize_bdEqual, Term.realize_func]
        rw [Subsingleton.elim (fun i : Fin 0 ↦ (Fin.elim0 i : L.Term (α ⊕ Fin 0)).realize
          (Sum.elim v default)) Fin.elim0]
      exact (h_indep (a idx.1)).not.mp (hK.not_realize_self idx.1)
        ((h_indep (a (idx.1 + 1))).mp (hK.realize_of_lt (Nat.lt_succ_self idx.1)))
  choose encode hencode using hex
  have hlt_ne : ∀ {u w : E}, u.1 < w.1 → encode u ≠ encode w := by
    intro u w huw heq
    have hu := hencode u
    have hw := hencode w
    rw [heq] at hu
    rcases hc : encode w with ⟨x, y⟩ | x
    · rw [hc] at hu hw
      exact hK.not_realize_self w.1 ((hw (a w.1)).mpr ((hu (a w.1)).mp (hK.realize_of_lt huw)))
    · rw [hc] at hu hw
      obtain ⟨m₁, hm₁⟩ := hu
      obtain ⟨m₂, hm₂⟩ := hw
      have h₁ : a (w.1 + 1) x = m₁ :=
        (hm₁ (a (w.1 + 1))).mp (hK.realize_of_lt (Nat.lt_succ_of_lt huw))
      have h₂ : a (w.1 + 1) x = m₂ :=
        (hm₂ (a (w.1 + 1))).mp (hK.realize_of_lt (Nat.lt_succ_self w.1))
      have hm_eq : m₁ = m₂ := h₁.symm.trans h₂
      exact hK.not_realize_self w.1
        ((hm₂ (a w.1)).mpr (((hm₁ (a w.1)).mp (hK.realize_of_lt huw)).trans hm_eq))
  refine ⟨encode, fun u w heq ↦ ?_⟩
  rcases lt_trichotomy u.1 w.1 with hlt | heq_val | hgt
  · exact False.elim (hlt_ne hlt heq)
  · exact Subtype.ext heq_val
  · exact False.elim (hlt_ne hgt heq.symm)

/-- Over any language with no positive-arity function symbols (allowing arbitrarily many constants)
and any finite variable type `[Finite α]`, every Kotov witness sequence `(a, s)` contains only
finitely many term-equality formulas `t₁.bdEqual t₂`. -/
theorem IsKotovSeq.finite_setOf_bdEqual {L : Language.{u, v}}
    [∀ n, IsEmpty (L.Functions (n + 1))] {M : Type w} [L.Structure M]
    {α : Type u'} [Finite α] {a : ℕ → α → M} {s : ℕ → L.Formula α}
    (hK : IsKotovSeq L M a s) :
    {i : ℕ | ∃ t₁ t₂ : L.Term (α ⊕ Fin 0), s i = t₁.bdEqual t₂}.Finite := by
  obtain ⟨encode, hinj⟩ := hK.exists_injective_setOf_bdEqual
  let _ : Finite {i : ℕ | ∃ t₁ t₂ : L.Term (α ⊕ Fin 0), s i = t₁.bdEqual t₂} :=
    Finite.of_injective encode hinj
  exact Set.toFinite _

/-- Over any language with no positive-arity function symbols (allowing arbitrarily many constants)
and any finite variable type `[Finite α]`, the set of indices `i : ℕ` in any Kotov witness sequence
`(a, s)` at which `s i` is a term equality `t₁.bdEqual t₂` has cardinality at most
`Nat.card α ^ 2 + Nat.card α`. -/
theorem IsKotovSeq.ncard_setOf_bdEqual_le {L : Language.{u, v}}
    [∀ n, IsEmpty (L.Functions (n + 1))] {M : Type w} [L.Structure M]
    {α : Type u'} [Finite α] {a : ℕ → α → M} {s : ℕ → L.Formula α}
    (hK : IsKotovSeq L M a s) :
    {i : ℕ | ∃ t₁ t₂ : L.Term (α ⊕ Fin 0), s i = t₁.bdEqual t₂}.ncard ≤
      Nat.card α ^ 2 + Nat.card α := by
  obtain ⟨encode, hinj⟩ := hK.exists_injective_setOf_bdEqual
  calc {i : ℕ | ∃ t₁ t₂ : L.Term (α ⊕ Fin 0), s i = t₁.bdEqual t₂}.ncard
      = Nat.card {i : ℕ // ∃ t₁ t₂ : L.Term (α ⊕ Fin 0), s i = t₁.bdEqual t₂} :=
        Set.ncard_ofPred _
    _ ≤ Nat.card ((α × α) ⊕ α) := Nat.card_le_card_of_injective encode hinj
    _ = Nat.card α ^ 2 + Nat.card α := by rw [Nat.card_sum, Nat.card_prod, sq]

/-- Every structure in a language with no positive-arity function symbols, no relation symbols of
arity `≥ 2`, and only finitely many unary relation symbols (allowing arbitrarily many constants and
`0`-ary relations) is equationally Noetherian. -/
theorem isEquationallyNoetherian_of_arity_le_one {L : Language.{u, v}}
    [∀ n, IsEmpty (L.Functions (n + 1))] [∀ n, IsEmpty (L.Relations (n + 2))]
    [Finite (L.Relations 1)] (M : Type w) [L.Structure M] :
    IsEquationallyNoetherian L M := by
  by_contra hnot
  obtain ⟨n, a, s, hatom, hK⟩ := not_isEquationallyNoetherian_iff_exists_isKotovSeq.mp hnot
  let E : Set ℕ := {i : ℕ | ∃ t₁ t₂ : L.Term (Fin n ⊕ Fin 0), s i = t₁.bdEqual t₂}
  let Rset : Set ℕ :=
    {i : ℕ | ∃ (l : ℕ) (R : L.Relations l) (ts : Fin l → L.Term (Fin n ⊕ Fin 0)),
      s i = R.boundedFormula ts}
  have huniv : E ∪ Rset = Set.univ := by
    ext i
    simp only [Set.mem_union, Set.mem_univ, iff_true]
    have hi := hatom i
    generalize hs : s i = φ at hi
    cases hi with
    | equal t₁ t₂ => exact Or.inl ⟨t₁, t₂, hs⟩
    | rel R ts => exact Or.inr ⟨_, R, ts, hs⟩
  have hex : ∀ idx : Rset, ∃ p : L.Relations 1 × Fin n,
      ∀ v : Fin n → M, (s idx.1).Realize v ↔ Structure.RelMap p.1 ![v p.2] := by
    intro idx
    obtain ⟨l, R, ts, hs⟩ := idx.2
    match l with
    | 0 =>
      exfalso
      have h_indep : ∀ v : Fin n → M,
          (s idx.1).Realize v ↔ Structure.RelMap R (Fin.elim0 : Fin 0 → M) := by
        intro v
        rw [hs]
        simp only [Formula.Realize, BoundedFormula.realize_rel]
        rw [Subsingleton.elim (fun k : Fin 0 ↦ (ts k).realize (Sum.elim v default)) Fin.elim0]
      exact (h_indep (a idx.1)).not.mp (hK.not_realize_self idx.1)
        ((h_indep (a (idx.1 + 1))).mp (hK.realize_of_lt (Nat.lt_succ_self idx.1)))
    | 1 =>
      rcases term_eq_var_or_const (ts 0) with ⟨x, hx⟩ | ⟨c, hc⟩
      · refine ⟨(R, x), fun v ↦ ?_⟩
        rw [hs]
        simp only [Formula.Realize, BoundedFormula.realize_rel]
        have harg : (fun k : Fin 1 ↦ (ts k).realize (Sum.elim v default)) = ![v x] := by
          ext k
          rw [Fin.eq_zero k, hx]
          simp
        rw [harg]
      · exfalso
        have h_indep : ∀ v : Fin n → M,
            (s idx.1).Realize v ↔
              Structure.RelMap R ![Structure.funMap c (Fin.elim0 : Fin 0 → M)] := by
          intro v
          rw [hs]
          simp only [Formula.Realize, BoundedFormula.realize_rel]
          have harg : (fun k : Fin 1 ↦ (ts k).realize (Sum.elim v (default : Fin 0 → M))) =
              ![Structure.funMap c (Fin.elim0 : Fin 0 → M)] := by
            ext k
            rw [Fin.eq_zero k, hc]
            simp only [Term.realize_func, Matrix.cons_val_zero]
            exact congrArg (Structure.funMap c) (Subsingleton.elim _ _)
          rw [harg]
        exact (h_indep (a idx.1)).not.mp (hK.not_realize_self idx.1)
          ((h_indep (a (idx.1 + 1))).mp (hK.realize_of_lt (Nat.lt_succ_self idx.1)))
    | m + 2 => exact isEmptyElim R
  choose enc henc using hex
  have hlt_ne : ∀ {u w : Rset}, u.1 < w.1 → enc u ≠ enc w := by
    intro u w huw heq
    have hu := (henc u (a w.1)).mp (hK.realize_of_lt huw)
    rw [heq] at hu
    exact hK.not_realize_self w.1 ((henc w (a w.1)).mpr hu)
  have hinj : Function.Injective enc := by
    intro u w heq
    rcases lt_trichotomy u.1 w.1 with hlt | heq_val | hgt
    · exact False.elim (hlt_ne hlt heq)
    · exact Subtype.ext heq_val
    · exact False.elim (hlt_ne hgt heq.symm)
  let _ : Finite Rset := Finite.of_injective enc hinj
  have hfin : (Set.univ : Set ℕ).Finite := by
    rw [← huniv]
    exact hK.finite_setOf_bdEqual.union (Set.toFinite Rset)
  exact Set.infinite_univ hfin

/-- Every structure in a language with no positive-arity function symbols, finitely many constants,
and finitely many relation symbols across all arities is equationally Noetherian. -/
theorem isEquationallyNoetherian_of_finite_relations_constants {L : Language.{u, v}}
    [∀ n, IsEmpty (L.Functions (n + 1))] [Finite L.Constants] [Finite (Σ n, L.Relations n)]
    (M : Type w) [L.Structure M] :
    IsEquationallyNoetherian L M := by
  intro n S hS
  let β := Fin n ⊕ Fin 0
  let fTerm : β ⊕ L.Constants → L.Term β := fun
    | Sum.inl b => Term.var b
    | Sum.inr c => Term.func (l := 0) c Fin.elim0
  have hfTerm : Function.Surjective fTerm := by
    intro t
    rcases term_eq_var_or_const t with ⟨x, rfl⟩ | ⟨c, rfl⟩
    · exact ⟨Sum.inl (Sum.inl x), rfl⟩
    · exact ⟨Sum.inr c, rfl⟩
  let _ : Finite (L.Term β) := Finite.of_surjective fTerm hfTerm
  let Dom := (L.Term β × L.Term β) ⊕ (Σ p : (Σ l, L.Relations l), (Fin p.1 → L.Term β))
  let fAtom : Dom → L.Formula (Fin n) := fun
    | Sum.inl (t₁, t₂) => t₁.bdEqual t₂
    | Sum.inr ⟨⟨_, R⟩, ts⟩ => R.boundedFormula ts
  have hsub : S ⊆ Set.range fAtom := by
    intro φ hφ
    cases hS φ hφ with
    | equal t₁ t₂ => exact ⟨Sum.inl (t₁, t₂), rfl⟩
    | rel R ts => exact ⟨Sum.inr ⟨⟨_, R⟩, ts⟩, rfl⟩
  exact ⟨S, Set.Subset.rfl, (Set.toFinite (Set.range fAtom)).subset hsub, rfl⟩

end FinitenessCriteria

/-! ### Positive and Negative Sharpness Witnesses under Standard Lean Axioms -/

section Witnesses

/-- Over `Language.empty[[γ]]` (arbitrary constants adjoined to the empty language), every structure
is equationally Noetherian regardless of carrier or constant-set cardinality. -/
theorem empty_withConstants_isEquationallyNoetherian (M : Type w) [Language.empty.Structure M]
    (γ : Type w') [(constantsOn γ).Structure M] :
    IsEquationallyNoetherian Language.empty[[γ]] M := by
  have := instIsEmptyFunctionsSuccWithConstants (L := Language.empty) γ
  have := instIsEmptyRelationsWithConstants (L := Language.empty) γ
  exact isEquationallyNoetherian_of_arity_le_one M

/-- Positive infinite-carrier witness: `ℕ` naming all its elements in `Language.empty[[ℕ]]` is
equationally Noetherian despite having both an infinite carrier and infinitely many constants. -/
theorem empty_withConstants_nat_isEquationallyNoetherian :
    let _ : Language.empty.Structure ℕ := Language.emptyStructure
    IsEquationallyNoetherian Language.empty[[ℕ]] ℕ := by
  let _ : Language.empty.Structure ℕ := Language.emptyStructure
  exact empty_withConstants_isEquationallyNoetherian ℕ ℕ

/-- Positive binary-relation witness: every structure in `Language.order` (without added constants)
is equationally Noetherian regardless of carrier cardinality. -/
theorem order_isEquationallyNoetherian (M : Type w) [Language.order.Structure M] :
    IsEquationallyNoetherian Language.order M := by
  have _ : Finite (Σ n, Language.order.Relations n) := by
    let g : Unit → Σ n, Language.order.Relations n := fun _ ↦ ⟨2, leSymb⟩
    refine Finite.of_surjective g ?_
    rintro ⟨n, R⟩
    cases R
    exact ⟨(), rfl⟩
  exact isEquationallyNoetherian_of_finite_relations_constants M

/-- Negative sharpness witness: no infinite linear order `M` equipped with an `OrderedStructure` in
`Language.order` remains equationally Noetherian upon adjoining constants for `M`
(`Language.order[[M]]`). -/
theorem not_order_withConstants_isEquationallyNoetherian_of_infinite
    (M : Type w) [LinearOrder M] [Infinite M]
    [Language.order.Structure M] [Language.order.OrderedStructure M] :
    ¬ IsEquationallyNoetherian Language.order[[M]] M := by
  rw [not_isEquationallyNoetherian_iff_exists_isKotovSeq]
  let leRel : Language.order[[M]].Relations 2 :=
    (Language.order.lhomWithConstants M).onRelation leSymb
  obtain ⟨f, hf | hf⟩ := Infinite.exists_strictMono_or_strictAnti M
  · let a : ℕ → Fin 1 → M := fun i _ ↦ f i
    let s : ℕ → Language.order[[M]].Formula (Fin 1) := fun j ↦
      leRel.boundedFormula
        ![Constants.term (Language.order.con (f (j + 1))), Term.var (Sum.inl 0)]
    have hrealize : ∀ j k : ℕ, (s j).Realize (a k) ↔ f (j + 1) ≤ f k := by
      intro j k
      have hrel := (Language.order.lhomWithConstants M).map_onRelation leSymb ![f (j + 1), f k]
      simp only [s, a, leRel, Formula.Realize, BoundedFormula.realize_rel]
      have hts : (fun idx : Fin 2 ↦
          (![Constants.term (Language.order.con (f (j + 1))),
            Term.var (Sum.inl (0 : Fin 1))] idx).realize
            (Sum.elim (fun _ : Fin 1 ↦ f k) (default : Fin 0 → M))) = ![f (j + 1), f k] := by
        ext idx
        match idx with
        | ⟨0, _⟩ => rfl
        | ⟨1, _⟩ => simp
      rw [hts, hrel, relMap_leSymb]
      rfl
    refine ⟨1, a, s, fun _ ↦ BoundedFormula.IsAtomic.rel _ _, ⟨fun i ↦ ?_, fun _ _ hji ↦ ?_⟩⟩
    · rw [hrealize]
      exact not_le_of_gt (hf (Nat.lt_succ_self i))
    · rw [hrealize]
      exact hf.monotone (Nat.succ_le_of_lt hji)
  · let a : ℕ → Fin 1 → M := fun i _ ↦ f i
    let s : ℕ → Language.order[[M]].Formula (Fin 1) := fun j ↦
      leRel.boundedFormula
        ![Term.var (Sum.inl 0), Constants.term (Language.order.con (f (j + 1)))]
    have hrealize : ∀ j k : ℕ, (s j).Realize (a k) ↔ f k ≤ f (j + 1) := by
      intro j k
      have hrel := (Language.order.lhomWithConstants M).map_onRelation leSymb ![f k, f (j + 1)]
      simp only [s, a, leRel, Formula.Realize, BoundedFormula.realize_rel]
      have hts : (fun idx : Fin 2 ↦
          (![Term.var (Sum.inl (0 : Fin 1)),
            Constants.term (Language.order.con (f (j + 1)))] idx).realize
            (Sum.elim (fun _ : Fin 1 ↦ f k) (default : Fin 0 → M))) = ![f k, f (j + 1)] := by
        ext idx
        match idx with
        | ⟨0, _⟩ => simp
        | ⟨1, _⟩ => rfl
      rw [hts, hrel, relMap_leSymb]
      rfl
    refine ⟨1, a, s, fun _ ↦ BoundedFormula.IsAtomic.rel _ _, ⟨fun i ↦ ?_, fun _ _ hji ↦ ?_⟩⟩
    · rw [hrealize]
      exact not_le_of_gt (hf (Nat.lt_succ_self i))
    · rw [hrealize]
      exact hf.antitone (Nat.succ_le_of_lt hji)

/-- Concrete negative sharpness witness under standard Lean axioms on `ℕ` equipped with
`orderStructure ℕ`: `¬ IsEquationallyNoetherian Language.order[[ℕ]] ℕ`. -/
theorem not_order_withConstants_nat_isEquationallyNoetherian :
    let _ : Language.order.Structure ℕ := orderStructure ℕ
    ¬ IsEquationallyNoetherian Language.order[[ℕ]] ℕ := by
  let _ : Language.order.Structure ℕ := orderStructure ℕ
  exact not_order_withConstants_isEquationallyNoetherian_of_infinite ℕ

end Witnesses

end PaperLib.FirstOrder.Language
