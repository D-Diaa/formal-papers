module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Schreier Sets, Successive Families, Bird's Fibonacci Identity, and Regular Variants

This module develops the order-theoretic, structural, and enumerative foundations of the Schreier
family $\mathcal{S} = \{F \subseteq \mathbb{N} : F \neq \emptyset,\; |F| \le \min F\}$, successive
finite sets of natural numbers, maximal Schreier sets, Bird's Fibonacci slice theorem, weighted
$(p, q)$-Schreier families $\mathcal{S}_{p, q}$, and the second Schreier family $\mathcal{S}_2$.
All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

All public declarations live in `namespace PaperLib.Finset`.

## Main definitions

- `PaperLib.Finset.IsSuccessivePair`, `PaperLib.Finset.IsSuccessiveFamily`: elementwise strict
  precedence $E < F$ and ordered successive tuples $E_1 < \dots < E_m$ of finite subsets of
  $\mathbb{N}$.
- `PaperLib.Finset.IsSchreier`, `PaperLib.Finset.IsMaxSchreier`,
  `PaperLib.Finset.maxSchreierMinMaxFinset`: Schreier sets, maximal Schreier sets, and
  prescribed-endpoint slices $\mathcal{M}(a, n)$.
- `PaperLib.Finset.schreierBelow`, `PaperLib.Finset.schreierMaxFinset`,
  `PaperLib.Finset.schreierMaxNotMemPredEquiv`, `PaperLib.Finset.schreierMaxMemPredEquiv`:
  bounded and maximum-element Schreier slices and Bird's splitting bijections.
- `PaperLib.Finset.IsWeightedSchreier`, `PaperLib.Finset.IsSchreierConv`,
  `PaperLib.Finset.schreierConvMaxFinset`: weighted $(p, q)$-Schreier sets and the second Schreier
  family $\mathcal{S}_2$.

## Main results

- `PaperLib.Finset.isSuccessivePair_iff_max'_lt_min'`,
  `PaperLib.Finset.isSuccessiveFamily_iff_succ`,
  `PaperLib.Finset.IsSuccessiveFamily.pairwise_disjoint`,
  `PaperLib.Finset.card_biUnion_of_isSuccessiveFamily`: order characterizations, disjointness, and
  cardinality additivity for successive finite sets.
- `PaperLib.Finset.IsSchreier.subset`, `PaperLib.Finset.IsSchreier.image_of_injOn_of_le`,
  `PaperLib.Finset.IsMaxSchreier.not_isMaxSchreier_of_ssubset`,
  `PaperLib.Finset.IsMaxSchreier.not_isSchreier_union_of_isSuccessivePair`,
  `PaperLib.Finset.card_maxSchreierMinMaxFinset`: hereditary and spreading regularity, maximal
  Schreier rigidity, and the binomial count $\binom{n - 1 - a}{a - 2}$.
- `PaperLib.Finset.card_schreierMaxFinset`, `PaperLib.Finset.card_schreierBelow`: Bird's Fibonacci
  slice theorem $|\mathcal{S}^n| = F_n$ and $|\mathcal{S}_{\le n}| = F_{n+2} - 1$.
- `PaperLib.Finset.IsWeightedSchreier.subset`,
  `PaperLib.Finset.IsWeightedSchreier.image_of_injOn_of_le`,
  `PaperLib.Finset.IsSchreier.isSchreierConv`, `PaperLib.Finset.isSchreierConv_two_three_four`,
  `PaperLib.Finset.not_isSchreier_two_three_four`: regularity of $\mathcal{S}_{p, q}$ and strict
  inclusion $\mathcal{S} \subsetneq \mathcal{S}_2$.

## References

- J. Schreier (1930), *Ein Gegenbeispiel zur Theorie der schwachen Konvergenz*, Studia Mathematica
  **2**, 58–62, `doi:10.4064/sm-2-1-58-62`.
- S. A. Argyros, S. Mercourakis, and A. Tsarpalias (1998), *Convex unconditionality and summability
  of weakly null sequences*, Israel Journal of Mathematics **107**, 157–193,
  `doi:10.1007/bf02764008`.
- S. A. Argyros and A. Tolias (2004), *Methods in the theory of hereditarily indecomposable Banach
  spaces*, Memoirs of the American Mathematical Society **170** (806), `doi:10.1090/memo/0806`.
- S. A. Argyros and S. Todorcevic (2005), *Ramsey Methods in Analysis*, Birkhäuser,
  `doi:10.1007/3-7643-7360-1`.
- R. P. Stanley (1997), *Enumerative Combinatorics*, Vol. 1, Cambridge University Press,
  `doi:10.1017/cbo9780511805967`.

## Tags

combinatorics, set families, Schreier family, Fibonacci numbers, successive sets
-/

public section

open _root_.Finset
open scoped Function

namespace PaperLib.Finset

/-! ### 1. Successive finite sets and successive tuples -/

section Successive

/-- Two finite subsets `E, F : Finset ℕ` form a successive pair (`E < F`) if every element of `E`
is strictly less than every element of `F`. -/
@[expose]
def IsSuccessivePair (E F : Finset ℕ) : Prop :=
  ∀ x ∈ E, ∀ y ∈ F, x < y

/-- Computable decidability of `PaperLib.Finset.IsSuccessivePair`. -/
instance instDecidableIsSuccessivePair (E F : Finset ℕ) : Decidable (IsSuccessivePair E F) := by
  unfold IsSuccessivePair; infer_instance

/-- Definitional unfolding of `PaperLib.Finset.IsSuccessivePair`. -/
theorem isSuccessivePair_def {E F : Finset ℕ} :
    IsSuccessivePair E F ↔ ∀ x ∈ E, ∀ y ∈ F, x < y := Iff.rfl

/-- The empty set precedes every finite set of natural numbers. -/
@[simp, grind ←]
theorem isSuccessivePair_empty_left (F : Finset ℕ) : IsSuccessivePair ∅ F :=
  fun _ hx ↦ False.elim (notMem_empty _ hx)

/-- Every finite set of natural numbers precedes the empty set. -/
@[simp, grind ←]
theorem isSuccessivePair_empty_right (E : Finset ℕ) : IsSuccessivePair E ∅ :=
  fun _ _ _ hy ↦ False.elim (notMem_empty _ hy)

/-- Singleton-left characterization of `PaperLib.Finset.IsSuccessivePair`. -/
@[simp, grind =]
theorem isSuccessivePair_singleton_left {a : ℕ} {F : Finset ℕ} :
    IsSuccessivePair {a} F ↔ ∀ y ∈ F, a < y := by simp [IsSuccessivePair]

/-- Singleton-right characterization of `PaperLib.Finset.IsSuccessivePair`. -/
@[simp, grind =]
theorem isSuccessivePair_singleton_right {E : Finset ℕ} {b : ℕ} :
    IsSuccessivePair E {b} ↔ ∀ x ∈ E, x < b := by simp [IsSuccessivePair]

/-- Union-left splitting of `PaperLib.Finset.IsSuccessivePair`. -/
@[simp, grind =]
theorem isSuccessivePair_union_left {E₁ E₂ F : Finset ℕ} :
    IsSuccessivePair (E₁ ∪ E₂) F ↔ IsSuccessivePair E₁ F ∧ IsSuccessivePair E₂ F :=
  ⟨fun h ↦ ⟨fun x hx y hy ↦ h x (mem_union_left _ hx) y hy,
    fun x hx y hy ↦ h x (mem_union_right _ hx) y hy⟩,
    fun ⟨h₁, h₂⟩ x hx y hy ↦ (mem_union.mp hx).elim (fun h ↦ h₁ x h y hy) (fun h ↦ h₂ x h y hy)⟩

/-- Union-right splitting of `PaperLib.Finset.IsSuccessivePair`. -/
@[simp, grind =]
theorem isSuccessivePair_union_right {E F₁ F₂ : Finset ℕ} :
    IsSuccessivePair E (F₁ ∪ F₂) ↔ IsSuccessivePair E F₁ ∧ IsSuccessivePair E F₂ :=
  ⟨fun h ↦ ⟨fun x hx y hy ↦ h x hx y (mem_union_left _ hy),
    fun x hx y hy ↦ h x hx y (mem_union_right _ hy)⟩,
    fun ⟨h₁, h₂⟩ x hx y hy ↦ (mem_union.mp hy).elim (fun h ↦ h₁ x hx y h) (fun h ↦ h₂ x hx y h)⟩

/-- For non-empty finite sets `E, F : Finset ℕ`, `IsSuccessivePair E F` holds if and only if
`E.max' hE < F.min' hF`. -/
theorem isSuccessivePair_iff_max'_lt_min' {E F : Finset ℕ} (hE : E.Nonempty) (hF : F.Nonempty) :
    IsSuccessivePair E F ↔ E.max' hE < F.min' hF :=
  ⟨fun h ↦ h _ (max'_mem E hE) _ (min'_mem F hF),
    fun hlt x hx y hy ↦ (le_max' E x hx).trans_lt (hlt.trans_le (min'_le F y hy))⟩

/-- Successive finite sets are disjoint. -/
theorem IsSuccessivePair.disjoint {E F : Finset ℕ} (h : IsSuccessivePair E F) : Disjoint E F :=
  disjoint_left.mpr fun x hxE hxF ↦ lt_irrefl x (h x hxE x hxF)

/-- Guarded transitivity of `IsSuccessivePair` across a non-empty intermediate set `F`. -/
theorem IsSuccessivePair.trans_of_nonempty {E F G : Finset ℕ} (hEF : IsSuccessivePair E F)
    (hF : F.Nonempty) (hFG : IsSuccessivePair F G) : IsSuccessivePair E G :=
  let ⟨z, hz⟩ := hF
  fun x hx y hy ↦ (hEF x hx z hz).trans (hFG z hz y hy)

/-- Downward subset monotonicity of `IsSuccessivePair` in the left argument. -/
theorem IsSuccessivePair.mono_left {E' E F : Finset ℕ} (h : IsSuccessivePair E F) (hsub : E' ⊆ E) :
    IsSuccessivePair E' F :=
  fun x hx y hy ↦ h x (hsub hx) y hy

/-- Downward subset monotonicity of `IsSuccessivePair` in the right argument. -/
theorem IsSuccessivePair.mono_right {E F' F : Finset ℕ} (h : IsSuccessivePair E F) (hsub : F' ⊆ F) :
    IsSuccessivePair E F' :=
  fun x hx y hy ↦ h x hx y (hsub hy)

/-- An `m`-tuple `E : Fin m → Finset ℕ` is a successive family (`E 0 < E 1 < ⋯ < E (m - 1)`) if
`IsSuccessivePair (E i) (E j)` holds whenever `i < j`. -/
@[expose]
def IsSuccessiveFamily (m : ℕ) (E : Fin m → Finset ℕ) : Prop :=
  ∀ ⦃i j : Fin m⦄, i < j → IsSuccessivePair (E i) (E j)

/-- Computable decidability of `PaperLib.Finset.IsSuccessiveFamily`. -/
instance instDecidableIsSuccessiveFamily (m : ℕ) (E : Fin m → Finset ℕ) :
    Decidable (IsSuccessiveFamily m E) := by
  unfold IsSuccessiveFamily; infer_instance

/-- Definitional equality for `PaperLib.Finset.IsSuccessiveFamily`. -/
theorem isSuccessiveFamily_def {m : ℕ} {E : Fin m → Finset ℕ} :
    IsSuccessiveFamily m E = ∀ ⦃i j : Fin m⦄, i < j → IsSuccessivePair (E i) (E j) := rfl

/-- Equivalence characterization of `PaperLib.Finset.IsSuccessiveFamily`. -/
@[grind =]
theorem isSuccessiveFamily_iff {m : ℕ} {E : Fin m → Finset ℕ} :
    IsSuccessiveFamily m E ↔ ∀ ⦃i j : Fin m⦄, i < j → IsSuccessivePair (E i) (E j) := Iff.rfl

/-- When every block `E i` is non-empty, `IsSuccessiveFamily m E` holds if and only if consecutive
blocks `E i` and `E ⟨i + 1, h⟩` form successive pairs. -/
theorem isSuccessiveFamily_iff_succ {m : ℕ} {E : Fin m → Finset ℕ} (hne : ∀ i, (E i).Nonempty) :
    IsSuccessiveFamily m E ↔
      ∀ (i : Fin m) (h : (i : ℕ) + 1 < m), IsSuccessivePair (E i) (E ⟨(i : ℕ) + 1, h⟩) := by
  refine ⟨fun hfam i h ↦ hfam (Nat.lt_succ_self (i : ℕ)), fun hsucc i j hij ↦ ?_⟩
  have hlt : (i : ℕ) < (j : ℕ) := hij
  obtain ⟨d, hd⟩ : ∃ d : ℕ, (j : ℕ) = (i : ℕ) + d + 1 := ⟨(j : ℕ) - (i : ℕ) - 1, by omega⟩
  have step : ∀ k : ℕ, ∀ hlt_k : (i : ℕ) + k + 1 < m,
      IsSuccessivePair (E i) (E ⟨(i : ℕ) + k + 1, hlt_k⟩) := by
    intro k
    induction k with
    | zero => intro hlt_0; simpa using hsucc i hlt_0
    | succ k ih =>
      intro hlt_k
      let mid : Fin m := ⟨(i : ℕ) + k + 1, by omega⟩
      exact (ih mid.isLt).trans_of_nonempty (hne mid) (hsucc mid hlt_k)
  have hj_eq : j = ⟨(i : ℕ) + d + 1, hd ▸ j.isLt⟩ := Fin.ext hd
  rw [hj_eq]
  exact step d (hd ▸ j.isLt)

/-- Any successive family `E : Fin m → Finset ℕ` is pairwise disjoint. -/
theorem IsSuccessiveFamily.pairwise_disjoint {m : ℕ} {E : Fin m → Finset ℕ}
    (h : IsSuccessiveFamily m E) : Pairwise (Disjoint on E) := fun i j hij ↦ by
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact (h hlt).disjoint
  · exact absurd rfl hij
  · exact (h hgt).disjoint.symm

/-- Cardinality of a `biUnion` over any index subset `s : Finset (Fin m)` for a successive family
equals the sum of block cardinalities. -/
theorem card_biUnion_of_isSuccessiveFamily {m : ℕ} {E : Fin m → Finset ℕ}
    (h : IsSuccessiveFamily m E) (s : Finset (Fin m)) :
    (s.biUnion E).card = ∑ i ∈ s, (E i).card :=
  card_biUnion (h.pairwise_disjoint.set_pairwise ↑s)

end Successive

/-! ### 2. Schreier sets, maximal Schreier sets, and endpoint enumeration -/

section Schreier

/-- A finite subset `F : Finset ℕ` is a Schreier set (`F ∈ 𝒮`) if it is non-empty and its
cardinality is at most its minimum element (`F.card ≤ F.min' hF`). -/
@[expose]
def IsSchreier (F : Finset ℕ) : Prop :=
  ∃ hF : F.Nonempty, F.card ≤ F.min' hF

/-- Computable decidability of `PaperLib.Finset.IsSchreier`. -/
instance instDecidablePredIsSchreier : DecidablePred IsSchreier := fun F ↦
  if hF : F.Nonempty then
    decidable_of_iff (F.card ≤ F.min' hF) ⟨fun h ↦ ⟨hF, h⟩, fun ⟨_, h⟩ ↦ h⟩
  else
    isFalse fun ⟨h, _⟩ ↦ hF h

/-- Definitional unfolding of `PaperLib.Finset.IsSchreier`. -/
theorem isSchreier_def {F : Finset ℕ} :
    IsSchreier F ↔ ∃ hF : F.Nonempty, F.card ≤ F.min' hF := Iff.rfl

/-- For a non-empty `F : Finset ℕ`, `IsSchreier F` holds iff `F.card ≤ F.min' hF`. -/
theorem isSchreier_iff_card_le_min' {F : Finset ℕ} (hF : F.Nonempty) :
    IsSchreier F ↔ F.card ≤ F.min' hF :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hF, h⟩⟩

/-- `F` is a Schreier set if and only if `F` is non-empty and `F.card ≤ x` for every `x ∈ F`. -/
theorem isSchreier_iff_forall {F : Finset ℕ} :
    IsSchreier F ↔ F.Nonempty ∧ ∀ x ∈ F, F.card ≤ x :=
  ⟨fun ⟨hF, hle⟩ ↦ ⟨hF, (le_min'_iff F hF).mp hle⟩,
    fun ⟨hF, hall⟩ ↦ ⟨hF, (le_min'_iff F hF).mpr hall⟩⟩

/-- Every Schreier set is non-empty. -/
theorem IsSchreier.nonempty {F : Finset ℕ} (hF : IsSchreier F) : F.Nonempty := hF.1

/-- Cardinality bound `F.card ≤ F.min' hF.nonempty` for a Schreier set `F`. -/
theorem IsSchreier.card_le_min' {F : Finset ℕ} (hF : IsSchreier F) :
    F.card ≤ F.min' hF.nonempty := hF.2

/-- Every element `x` of a Schreier set `F` satisfies `F.card ≤ x`. -/
theorem IsSchreier.card_le_of_mem {F : Finset ℕ} (hF : IsSchreier F) {x : ℕ} (hx : x ∈ F) :
    F.card ≤ x := (isSchreier_iff_forall.mp hF).2 x hx

/-- Every element of a Schreier set is at least `1`. -/
theorem IsSchreier.one_le_of_mem {F : Finset ℕ} (hF : IsSchreier F) {x : ℕ} (hx : x ∈ F) :
    1 ≤ x := (Nat.succ_le_of_lt hF.nonempty.card_pos).trans (hF.card_le_of_mem hx)

/-- Every element of a Schreier set is strictly positive. -/
theorem IsSchreier.pos_of_mem {F : Finset ℕ} (hF : IsSchreier F) {x : ℕ} (hx : x ∈ F) :
    0 < x := hF.one_le_of_mem hx

/-- The empty finset is not a Schreier set. -/
@[simp]
theorem not_isSchreier_empty : ¬ IsSchreier (∅ : Finset ℕ) :=
  fun h ↦ not_nonempty_empty h.nonempty

/-- Zero never belongs to a Schreier set. -/
theorem IsSchreier.zero_notMem {F : Finset ℕ} (hF : IsSchreier F) : 0 ∉ F :=
  fun h0 ↦ Nat.not_lt_zero 0 (hF.pos_of_mem h0)

/-- A singleton `{n}` is a Schreier set if and only if `1 ≤ n`. -/
@[simp, grind =]
theorem isSchreier_singleton_iff {n : ℕ} : IsSchreier ({n} : Finset ℕ) ↔ 1 ≤ n := by
  simp [isSchreier_iff_forall]

/-- Hereditary property of the Schreier family: any non-empty subset of a Schreier set is a
Schreier set. -/
theorem IsSchreier.subset {E F : Finset ℕ} (hF : IsSchreier F) (hEF : E ⊆ F) (hE : E.Nonempty) :
    IsSchreier E :=
  isSchreier_iff_forall.mpr ⟨hE, fun _ hx ↦ (card_le_card hEF).trans (hF.card_le_of_mem (hEF hx))⟩

/-- Spreading property of the Schreier family: if `f : ℕ → ℕ` is injective on `F` and satisfies
`x ≤ f x` for all `x ∈ F`, then `F.image f` is a Schreier set whenever `F` is. -/
theorem IsSchreier.image_of_injOn_of_le {F : Finset ℕ} (hF : IsSchreier F) {f : ℕ → ℕ}
    (hinj : Set.InjOn f F) (hle : ∀ x ∈ F, x ≤ f x) : IsSchreier (F.image f) := by
  refine isSchreier_iff_forall.mpr ⟨hF.nonempty.image f, fun y hy ↦ ?_⟩
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
  rw [card_image_of_injOn hinj]
  exact (hF.card_le_of_mem hx).trans (hle x hx)

/-- A finite subset `F : Finset ℕ` is a maximal Schreier set if it is non-empty and its
cardinality equals its minimum element (`F.card = F.min' hF`). -/
@[expose]
def IsMaxSchreier (F : Finset ℕ) : Prop :=
  ∃ hF : F.Nonempty, F.card = F.min' hF

/-- Computable decidability of `PaperLib.Finset.IsMaxSchreier`. -/
instance instDecidablePredIsMaxSchreier : DecidablePred IsMaxSchreier := fun F ↦
  if hF : F.Nonempty then
    decidable_of_iff (F.card = F.min' hF) ⟨fun h ↦ ⟨hF, h⟩, fun ⟨_, h⟩ ↦ h⟩
  else
    isFalse fun ⟨h, _⟩ ↦ hF h

/-- Definitional unfolding of `PaperLib.Finset.IsMaxSchreier`. -/
theorem isMaxSchreier_def {F : Finset ℕ} :
    IsMaxSchreier F ↔ ∃ hF : F.Nonempty, F.card = F.min' hF := Iff.rfl

/-- For a non-empty `F : Finset ℕ`, `IsMaxSchreier F` holds iff `F.card = F.min' hF`. -/
theorem isMaxSchreier_iff_card_eq_min' {F : Finset ℕ} (hF : F.Nonempty) :
    IsMaxSchreier F ↔ F.card = F.min' hF :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hF, h⟩⟩

/-- Every maximal Schreier set is non-empty. -/
theorem IsMaxSchreier.nonempty {F : Finset ℕ} (hF : IsMaxSchreier F) : F.Nonempty := hF.1

/-- Equality `F.card = F.min' hF.nonempty` for a maximal Schreier set `F`. -/
theorem IsMaxSchreier.card_eq_min' {F : Finset ℕ} (hF : IsMaxSchreier F) :
    F.card = F.min' hF.nonempty := hF.2

/-- Every maximal Schreier set is a Schreier set. -/
theorem IsMaxSchreier.isSchreier {F : Finset ℕ} (hF : IsMaxSchreier F) : IsSchreier F :=
  ⟨hF.nonempty, hF.card_eq_min'.le⟩

/-- The empty finset is not a maximal Schreier set. -/
@[simp]
theorem not_isMaxSchreier_empty : ¬ IsMaxSchreier (∅ : Finset ℕ) :=
  fun h ↦ not_nonempty_empty h.nonempty

/-- A singleton `{n}` is a maximal Schreier set if and only if `n = 1`. -/
@[simp, grind =]
theorem isMaxSchreier_singleton_iff {n : ℕ} : IsMaxSchreier ({n} : Finset ℕ) ↔ n = 1 := by
  rw [isMaxSchreier_iff_card_eq_min' (singleton_nonempty n), card_singleton, min'_singleton,
    eq_comm]

/-- No proper subset of a maximal Schreier set is a maximal Schreier set. -/
theorem IsMaxSchreier.not_isMaxSchreier_of_ssubset {E F : Finset ℕ} (hF : IsMaxSchreier F)
    (hEF : E ⊂ F) : ¬ IsMaxSchreier E := fun hE ↦ by
  have hcard : E.card < F.card := card_lt_card hEF
  have hmin : F.min' hF.nonempty ≤ E.min' hE.nonempty :=
    min'_le F _ (hEF.subset (min'_mem E hE.nonempty))
  have hFc := hF.card_eq_min'
  have hEc := hE.card_eq_min'
  omega

/-- Right-inextendibility of a maximal Schreier set: adjoining any non-empty set `G` with `F < G`
destroys the Schreier property. -/
theorem IsMaxSchreier.not_isSchreier_union_of_isSuccessivePair {F G : Finset ℕ}
    (hF : IsMaxSchreier F) (hFG : IsSuccessivePair F G) (hG : G.Nonempty) :
    ¬ IsSchreier (F ∪ G) := fun hu ↦ by
  have hle : (F ∪ G).card ≤ F.min' hF.nonempty :=
    hu.card_le_of_mem (mem_union_left G (min'_mem F hF.nonempty))
  have hcard : (F ∪ G).card = F.card + G.card := card_union_of_disjoint hFG.disjoint
  have hpos : 0 < G.card := hG.card_pos
  have heq : F.card = F.min' hF.nonempty := hF.card_eq_min'
  omega

/-- The finset of maximal Schreier sets `F` with minimum element `a` and maximum element `n`. -/
def maxSchreierMinMaxFinset (a n : ℕ) : Finset (Finset ℕ) :=
  (Icc a n).powerset.filter fun F ↦
    IsMaxSchreier F ∧ ∃ hF : F.Nonempty, F.min' hF = a ∧ F.max' hF = n

/-- Definitional unfolding of `PaperLib.Finset.maxSchreierMinMaxFinset`. -/
theorem maxSchreierMinMaxFinset_def (a n : ℕ) :
    maxSchreierMinMaxFinset a n =
      (Icc a n).powerset.filter fun F ↦
        IsMaxSchreier F ∧ ∃ hF : F.Nonempty, F.min' hF = a ∧ F.max' hF = n := by
  rw [maxSchreierMinMaxFinset]

/-- Membership characterization for `PaperLib.Finset.maxSchreierMinMaxFinset`. -/
@[grind =]
theorem mem_maxSchreierMinMaxFinset_iff {a n : ℕ} {F : Finset ℕ} :
    F ∈ maxSchreierMinMaxFinset a n ↔
      IsMaxSchreier F ∧ ∃ hF : F.Nonempty, F.min' hF = a ∧ F.max' hF = n := by
  rw [maxSchreierMinMaxFinset, mem_filter, mem_powerset]
  exact ⟨fun h ↦ h.2, fun ⟨hM, hF, hmin, hmax⟩ ↦
    ⟨fun x hx ↦ mem_Icc.mpr ⟨hmin ▸ min'_le F x hx, hmax ▸ le_max' F x hx⟩, hM, hF, hmin, hmax⟩⟩

/-- At `a = 1, n = 1`, the unique maximal Schreier set with minimum `1` and maximum `1` is `{1}`. -/
theorem maxSchreierMinMaxFinset_one_one : maxSchreierMinMaxFinset 1 1 = {{1}} := by decide

/-- When `a = 1` and `n ≠ 1`, no maximal Schreier set has minimum `1` and maximum `n`. -/
theorem maxSchreierMinMaxFinset_one_of_ne_one {n : ℕ} (hn : n ≠ 1) :
    maxSchreierMinMaxFinset 1 n = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun F hF ↦ ?_
  obtain ⟨hM, hne, hmin, hmax⟩ := mem_maxSchreierMinMaxFinset_iff.mp hF
  obtain ⟨x, rfl⟩ := card_eq_one.mp (hM.card_eq_min'.trans hmin)
  simp only [min'_singleton, max'_singleton] at hmin hmax
  exact hn (hmax.symm.trans hmin)

/-- For `2 ≤ a` and `a < n`, the number of maximal Schreier sets with minimum `a` and maximum `n`
equals `(n - 1 - a).choose (a - 2)`. -/
theorem card_maxSchreierMinMaxFinset {a n : ℕ} (ha : 2 ≤ a) (han : a < n) :
    (maxSchreierMinMaxFinset a n).card = (n - 1 - a).choose (a - 2) := by
  let φ : Finset ℕ → Finset ℕ := fun S ↦ insert a (insert n S)
  have hφ_eq : maxSchreierMinMaxFinset a n = ((Ioo a n).powersetCard (a - 2)).image φ := by
    ext F; simp only [mem_maxSchreierMinMaxFinset_iff, mem_image, mem_powersetCard]
    constructor
    · rintro ⟨hM, hne, hmin, hmax⟩
      have haF : a ∈ F := hmin ▸ min'_mem F hne
      have hn_er : n ∈ F.erase a := mem_erase.mpr ⟨han.ne', hmax ▸ max'_mem F hne⟩
      refine ⟨(F.erase a).erase n, ⟨fun x hx ↦ ?_, ?_⟩, ?_⟩
      · obtain ⟨hx_n, hx_er⟩ := mem_erase.mp hx
        obtain ⟨hx_a, hxF⟩ := mem_erase.mp hx_er
        exact mem_Ioo.mpr ⟨lt_of_le_of_ne (hmin ▸ min'_le F x hxF) hx_a.symm,
          lt_of_le_of_ne (hmax ▸ le_max' F x hxF) hx_n⟩
      · rw [card_erase_of_mem hn_er, card_erase_of_mem haF, hM.card_eq_min'.trans hmin]; omega
      · dsimp only [φ]; rw [insert_erase hn_er, insert_erase haF]
    · rintro ⟨S, ⟨hS_sub, hS_card⟩, rfl⟩
      have haS : a ∉ S := fun h ↦ lt_irrefl a (mem_Ioo.mp (hS_sub h)).1
      have hnS : n ∉ S := fun h ↦ lt_irrefl n (mem_Ioo.mp (hS_sub h)).2
      have ha_ins : a ∉ insert n S := by rw [mem_insert, not_or]; exact ⟨han.ne, haS⟩
      have hne : (φ S).Nonempty := insert_nonempty a (insert n S)
      have hcard_φ : (φ S).card = a := by
        dsimp only [φ]; rw [card_insert_of_notMem ha_ins, card_insert_of_notMem hnS, hS_card]; omega
      have hmin_φ : (φ S).min' hne = a :=
        le_antisymm (min'_le _ a (mem_insert_self a _)) <| le_min' _ _ _ fun x hx ↦
          (mem_insert.mp hx).elim (fun h ↦ h.ge) fun hx' ↦
            (mem_insert.mp hx').elim (fun h ↦ h ▸ han.le) fun hxS ↦ (mem_Ioo.mp (hS_sub hxS)).1.le
      have hmax_φ : (φ S).max' hne = n :=
        le_antisymm (max'_le _ _ _ fun x hx ↦
          (mem_insert.mp hx).elim (fun h ↦ h ▸ han.le) fun hx' ↦
            (mem_insert.mp hx').elim (fun h ↦ h.le) fun hxS ↦ (mem_Ioo.mp (hS_sub hxS)).2.le)
          (le_max' _ n (mem_insert_of_mem (mem_insert_self n S)))
      exact ⟨⟨hne, hcard_φ.trans hmin_φ.symm⟩, hne, hmin_φ, hmax_φ⟩
  have hinj : Set.InjOn φ ((Ioo a n).powersetCard (a - 2)) := fun S₁ hS₁ S₂ hS₂ heq ↦ by
    have hsub₁ : S₁ ⊆ Ioo a n := (mem_powersetCard.mp (mem_coe.mp hS₁)).1
    have hsub₂ : S₂ ⊆ Ioo a n := (mem_powersetCard.mp (mem_coe.mp hS₂)).1
    have her : ∀ S : Finset ℕ, S ⊆ Ioo a n → ((φ S).erase a).erase n = S := fun S hsub ↦ by
      have haS : a ∉ insert n S := by
        rw [mem_insert, not_or]; exact ⟨han.ne, fun h ↦ lt_irrefl a (mem_Ioo.mp (hsub h)).1⟩
      dsimp only [φ]
      rw [erase_insert haS, erase_insert (fun h ↦ lt_irrefl n (mem_Ioo.mp (hsub h)).2)]
    rw [← her S₁ hsub₁, ← her S₂ hsub₂, heq]
  rw [hφ_eq, card_image_of_injOn hinj, card_powersetCard, Nat.card_Ioo]
  exact congrArg (Nat.choose · (a - 2)) (Nat.sub_right_comm n a 1)

end Schreier

/-! ### 3. Bounded and maximum-element Schreier slices and Bird's Fibonacci theorem -/

section SlicesAndFibonacci

/-- The bounded Schreier family `𝒮_{≤ n}` of all Schreier subsets contained in `Icc 1 n`. -/
def schreierBelow (n : ℕ) : Finset (Finset ℕ) :=
  (Icc 1 n).powerset.filter IsSchreier

/-- Definitional unfolding of `PaperLib.Finset.schreierBelow`. -/
theorem schreierBelow_def (n : ℕ) :
    schreierBelow n = (Icc 1 n).powerset.filter IsSchreier := by rw [schreierBelow]

/-- Membership characterization for `PaperLib.Finset.schreierBelow`. -/
@[grind =]
theorem mem_schreierBelow_iff {n : ℕ} {F : Finset ℕ} :
    F ∈ schreierBelow n ↔ IsSchreier F ∧ ∀ x ∈ F, x ≤ n := by
  rw [schreierBelow, mem_filter, mem_powerset]
  exact ⟨fun ⟨hsub, hS⟩ ↦ ⟨hS, fun x hx ↦ (mem_Icc.mp (hsub hx)).2⟩,
    fun ⟨hS, hle⟩ ↦ ⟨fun x hx ↦ mem_Icc.mpr ⟨hS.one_le_of_mem hx, hle x hx⟩, hS⟩⟩

/-- The maximum-element Schreier slice `𝒮^n` of all Schreier sets `F` with maximum element `n`. -/
def schreierMaxFinset (n : ℕ) : Finset (Finset ℕ) :=
  (Icc 1 n).powerset.filter fun F ↦ IsSchreier F ∧ ∃ hF : F.Nonempty, F.max' hF = n

/-- Definitional unfolding of `PaperLib.Finset.schreierMaxFinset`. -/
theorem schreierMaxFinset_def (n : ℕ) :
    schreierMaxFinset n =
      (Icc 1 n).powerset.filter fun F ↦ IsSchreier F ∧ ∃ hF : F.Nonempty, F.max' hF = n := by
  rw [schreierMaxFinset]

/-- Membership characterization for `PaperLib.Finset.schreierMaxFinset`. -/
@[grind =]
theorem mem_schreierMaxFinset_iff {n : ℕ} {F : Finset ℕ} :
    F ∈ schreierMaxFinset n ↔ IsSchreier F ∧ ∃ hF : F.Nonempty, F.max' hF = n := by
  rw [schreierMaxFinset, mem_filter, mem_powerset]
  exact ⟨fun h ↦ h.2, fun ⟨hS, hF, hmax⟩ ↦ ⟨fun x hx ↦ mem_Icc.mpr
    ⟨hS.one_le_of_mem hx, hmax ▸ le_max' F x hx⟩, hS, hF, hmax⟩⟩

/-- At `n = 0`, no Schreier set has maximum element `0`. -/
@[simp]
theorem schreierMaxFinset_zero : schreierMaxFinset 0 = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun F hF ↦ ?_
  obtain ⟨hS, hne, hmax⟩ := mem_schreierMaxFinset_iff.mp hF
  exact hS.zero_notMem (hmax ▸ max'_mem F hne)

/-- At `n = 1`, the unique Schreier set with maximum element `1` is `{1}`. -/
theorem schreierMaxFinset_one : schreierMaxFinset 1 = {{1}} := by decide

/-- At `n = 2`, the unique Schreier set with maximum element `2` is `{2}`. -/
theorem schreierMaxFinset_two : schreierMaxFinset 2 = {{2}} := by decide

/-- For `3 ≤ n` and `F ∈ 𝒮^n` with `n - 1 ∉ F`, replacing `n` by `n - 1` lands in `𝒮^{n - 1}`. -/
theorem insert_pred_erase_mem_schreierMaxFinset {n : ℕ} (hn : 3 ≤ n) {F : Finset ℕ}
    (hF : F ∈ schreierMaxFinset n) (hnot : n - 1 ∉ F) :
    insert (n - 1) (F.erase n) ∈ schreierMaxFinset (n - 1) := by
  obtain ⟨hS, hne, hmax⟩ := mem_schreierMaxFinset_iff.mp hF
  have hn_mem : n ∈ F := hmax ▸ max'_mem F hne
  have hnot_er : n - 1 ∉ F.erase n := fun h ↦ hnot (mem_of_mem_erase h)
  let G := insert (n - 1) (F.erase n)
  have hG_ne : G.Nonempty := insert_nonempty (n - 1) (F.erase n)
  have hG_card : G.card = F.card := by
    rw [card_insert_of_notMem hnot_er, card_erase_of_mem hn_mem]
    exact Nat.sub_add_cancel hne.card_pos
  have hG_S : IsSchreier G := by
    refine isSchreier_iff_forall.mpr ⟨hG_ne, fun x hx ↦ ?_⟩
    rw [hG_card]
    rcases mem_insert.mp hx with hxn | hx_er
    · rw [hxn]
      by_cases her : (F.erase n).Nonempty
      · obtain ⟨y, hy⟩ := her
        obtain ⟨hy_ne, hyF⟩ := mem_erase.mp hy
        have hy_max : y ≤ n := hmax ▸ le_max' F y hyF
        exact (hS.card_le_of_mem hyF).trans (by omega)
      · rw [not_nonempty_iff_eq_empty, erase_eq_empty_iff] at her
        rcases her with rfl | rfl
        · exact absurd rfl hne.ne_empty
        · rw [card_singleton]; omega
    · exact hS.card_le_of_mem (mem_of_mem_erase hx_er)
  have hG_max : G.max' hG_ne = n - 1 := by
    refine le_antisymm (max'_le G hG_ne _ fun x hx ↦ ?_) (le_max' G (n - 1) (mem_insert_self _ _))
    rcases mem_insert.mp hx with hxn | hx_er
    · omega
    · obtain ⟨hx_ne, hxF⟩ := mem_erase.mp hx_er
      have hx_le : x ≤ n := hmax ▸ le_max' F x hxF; omega
  exact mem_schreierMaxFinset_iff.mpr ⟨hG_S, hG_ne, hG_max⟩

/-- For `3 ≤ n` and `G ∈ 𝒮^{n - 1}`, replacing `n - 1` by `n` yields a member of `𝒮^n` avoiding
`n - 1`. -/
theorem insert_succ_erase_mem_schreierMaxFinset {n : ℕ} (hn : 3 ≤ n) {G : Finset ℕ}
    (hG : G ∈ schreierMaxFinset (n - 1)) :
    insert n (G.erase (n - 1)) ∈ schreierMaxFinset n ∧ n - 1 ∉ insert n (G.erase (n - 1)) := by
  obtain ⟨hS, hne, hmax⟩ := mem_schreierMaxFinset_iff.mp hG
  have hpred_mem : n - 1 ∈ G := hmax ▸ max'_mem G hne
  have hn_notMem_G : n ∉ G := fun hmem ↦ by
    have hle : n ≤ n - 1 := hmax ▸ le_max' G n hmem; omega
  let f : ℕ → ℕ := fun y ↦ if y = n - 1 then n else y
  have hf_eq : G.image f = insert n (G.erase (n - 1)) := by
    ext x; simp only [mem_image, mem_insert, mem_erase, f]
    exact ⟨fun ⟨y, hy, h⟩ ↦ by by_cases hy_eq : y = n - 1 <;> simp [← h, hy_eq, hy],
      fun h ↦ h.elim (fun hxn ↦ ⟨n - 1, hpred_mem, by simp [hxn]⟩)
        (fun ⟨hne_x, hxG⟩ ↦ ⟨x, hxG, by simp [hne_x]⟩)⟩
  have hinj : Set.InjOn f G := fun x hx y hy hxy ↦ by
    dsimp only [f] at hxy
    split_ifs at hxy with hx_eq hy_eq hy_eq
    · exact hx_eq.trans hy_eq.symm
    · exact absurd (hxy ▸ mem_coe.mp hy) hn_notMem_G
    · exact absurd (hxy.symm ▸ mem_coe.mp hx) hn_notMem_G
    · exact hxy
  have hF_S : IsSchreier (insert n (G.erase (n - 1))) :=
    hf_eq ▸ hS.image_of_injOn_of_le hinj fun y _ ↦ by dsimp only [f]; split_ifs <;> omega
  have hF_ne : (insert n (G.erase (n - 1))).Nonempty := insert_nonempty n _
  have hF_max : (insert n (G.erase (n - 1))).max' hF_ne = n := by
    refine le_antisymm (max'_le _ hF_ne _ fun x hx ↦ ?_) (le_max' _ n (mem_insert_self _ _))
    rcases mem_insert.mp hx with hxn | hx_er
    · omega
    · have hle : x ≤ n - 1 := hmax ▸ le_max' G x (mem_of_mem_erase hx_er); omega
  have hnot_pred : n - 1 ∉ insert n (G.erase (n - 1)) := by
    rw [mem_insert, mem_erase, not_or]; exact ⟨by omega, fun h ↦ h.1 rfl⟩
  exact ⟨mem_schreierMaxFinset_iff.mpr ⟨hF_S, hF_ne, hF_max⟩, hnot_pred⟩

/-- Explicit bijection for `3 ≤ n` between `{F ∈ 𝒮^n : n - 1 ∉ F}` and `𝒮^{n - 1}`, sending `F`
to `insert (n - 1) (F.erase n)` and having inverse `G ↦ insert n (G.erase (n - 1))`. -/
def schreierMaxNotMemPredEquiv {n : ℕ} (hn : 3 ≤ n) :
    {F // F ∈ schreierMaxFinset n ∧ n - 1 ∉ F} ≃ schreierMaxFinset (n - 1) where
  toFun F := ⟨insert (n - 1) (F.1.erase n),
    insert_pred_erase_mem_schreierMaxFinset hn F.2.1 F.2.2⟩
  invFun G := ⟨insert n (G.1.erase (n - 1)),
    insert_succ_erase_mem_schreierMaxFinset hn G.2⟩
  left_inv := fun ⟨F, hF_mem, hnot⟩ ↦ by
    apply Subtype.ext; dsimp only
    obtain ⟨_, hne, hmax⟩ := mem_schreierMaxFinset_iff.mp hF_mem
    rw [erase_insert (fun h ↦ hnot (mem_of_mem_erase h)), insert_erase (hmax ▸ max'_mem F hne)]
  right_inv := fun ⟨G, hG_mem⟩ ↦ by
    apply Subtype.ext; dsimp only
    obtain ⟨_, hne, hmax⟩ := mem_schreierMaxFinset_iff.mp hG_mem
    have hn_not : n ∉ G.erase (n - 1) := fun h ↦ by
      have hle : n ≤ n - 1 := hmax ▸ le_max' G n (mem_of_mem_erase h); omega
    rw [erase_insert hn_not, insert_erase (hmax ▸ max'_mem G hne)]

/-- Forward evaluation of `PaperLib.Finset.schreierMaxNotMemPredEquiv`. -/
@[simp, grind =]
theorem coe_schreierMaxNotMemPredEquiv_apply {n : ℕ} (hn : 3 ≤ n)
    (F : {F // F ∈ schreierMaxFinset n ∧ n - 1 ∉ F}) :
    ((schreierMaxNotMemPredEquiv hn F : schreierMaxFinset (n - 1)) : Finset ℕ) =
      insert (n - 1) (F.1.erase n) := by
  rw [schreierMaxNotMemPredEquiv]; rfl

/-- Inverse evaluation of `PaperLib.Finset.schreierMaxNotMemPredEquiv`. -/
@[simp, grind =]
theorem coe_schreierMaxNotMemPredEquiv_symm_apply {n : ℕ} (hn : 3 ≤ n)
    (G : schreierMaxFinset (n - 1)) :
    (((schreierMaxNotMemPredEquiv hn).symm G : {F // F ∈ schreierMaxFinset n ∧ n - 1 ∉ F}) :
      Finset ℕ) = insert n (G.1.erase (n - 1)) := by
  rw [schreierMaxNotMemPredEquiv]; rfl

/-- For `3 ≤ n` and `F ∈ 𝒮^n` with `n - 1 ∈ F`, erasing `n` and shifting remaining elements down by
`1` lands in `𝒮^{n - 2}`. -/
theorem image_pred_erase_mem_schreierMaxFinset {n : ℕ} (hn : 3 ≤ n) {F : Finset ℕ}
    (hF : F ∈ schreierMaxFinset n) (hmem : n - 1 ∈ F) :
    (F.erase n).image (· - 1) ∈ schreierMaxFinset (n - 2) := by
  obtain ⟨hS, hne, hmax⟩ := mem_schreierMaxFinset_iff.mp hF
  have hn_mem : n ∈ F := hmax ▸ max'_mem F hne
  have hpair_sub : ({n - 1, n} : Finset ℕ) ⊆ F := fun x hx ↦ by
    rcases mem_insert.mp hx with rfl | hx'
    · exact hmem
    · rw [mem_singleton.mp hx']; exact hn_mem
  have hcard_two : 2 ≤ F.card := (card_pair (show n - 1 ≠ n by omega)) ▸ card_le_card hpair_sub
  have htwo_le : ∀ x ∈ F, 2 ≤ x := fun x hx ↦ hcard_two.trans (hS.card_le_of_mem hx)
  have hpred_er : n - 1 ∈ F.erase n := mem_erase.mpr ⟨by omega, hmem⟩
  let G := (F.erase n).image (· - 1)
  have hG_ne : G.Nonempty := ⟨n - 2, mem_image.mpr ⟨n - 1, hpred_er, by omega⟩⟩
  have hinj : Set.InjOn (· - 1) (F.erase n) := fun x hx y hy hxy ↦ by
    dsimp only at hxy
    have hx2 := htwo_le x (mem_of_mem_erase (mem_coe.mp hx))
    have hy2 := htwo_le y (mem_of_mem_erase (mem_coe.mp hy)); omega
  have hG_card : G.card = F.card - 1 := by
    rw [card_image_of_injOn hinj, card_erase_of_mem hn_mem]
  have hG_S : IsSchreier G := isSchreier_iff_forall.mpr ⟨hG_ne, fun y hy ↦ by
    obtain ⟨x, hx_er, rfl⟩ := mem_image.mp hy
    have hle := hS.card_le_of_mem (mem_of_mem_erase hx_er); omega⟩
  have hG_max : G.max' hG_ne = n - 2 := by
    refine le_antisymm (max'_le G hG_ne _ fun y hy ↦ ?_)
      (le_max' G (n - 2) (mem_image.mpr ⟨n - 1, hpred_er, by omega⟩))
    obtain ⟨x, hx_er, rfl⟩ := mem_image.mp hy
    obtain ⟨hx_ne, hxF⟩ := mem_erase.mp hx_er
    have hx_le : x ≤ n := hmax ▸ le_max' F x hxF; omega
  exact mem_schreierMaxFinset_iff.mpr ⟨hG_S, hG_ne, hG_max⟩

/-- For `3 ≤ n` and `G ∈ 𝒮^{n - 2}`, shifting elements up by `1` and adjoining `n` yields a member
of `𝒮^n` containing `n - 1`. -/
theorem insert_image_succ_mem_schreierMaxFinset {n : ℕ} (hn : 3 ≤ n) {G : Finset ℕ}
    (hG : G ∈ schreierMaxFinset (n - 2)) :
    insert n (G.image (· + 1)) ∈ schreierMaxFinset n ∧ n - 1 ∈ insert n (G.image (· + 1)) := by
  obtain ⟨hS, hne, hmax⟩ := mem_schreierMaxFinset_iff.mp hG
  have hn2_mem : n - 2 ∈ G := hmax ▸ max'_mem G hne
  let F := insert n (G.image (· + 1))
  have hF_ne : F.Nonempty := insert_nonempty n _
  have hn_not : n ∉ G.image (· + 1) := fun h ↦ by
    obtain ⟨y, hy, hy_eq⟩ := mem_image.mp h
    have hy_le : y ≤ n - 2 := hmax ▸ le_max' G y hy; omega
  have hF_card : F.card = G.card + 1 := by
    rw [card_insert_of_notMem hn_not, card_image_of_injOn fun _ _ _ _ h ↦ Nat.succ.inj h]
  have hF_S : IsSchreier F := isSchreier_iff_forall.mpr ⟨hF_ne, fun x hx ↦ by
    rw [hF_card]
    rcases mem_insert.mp hx with hxn | hx_im
    · have hle : G.card ≤ n - 2 := hS.card_le_of_mem hn2_mem; omega
    · obtain ⟨y, hy, rfl⟩ := mem_image.mp hx_im
      exact Nat.succ_le_succ (hS.card_le_of_mem hy)⟩
  have hF_max : F.max' hF_ne = n := by
    refine le_antisymm (max'_le F hF_ne _ fun x hx ↦ ?_) (le_max' F n (mem_insert_self _ _))
    rcases mem_insert.mp hx with hxn | hx_im
    · omega
    · obtain ⟨y, hy, rfl⟩ := mem_image.mp hx_im
      have hy_le : y ≤ n - 2 := hmax ▸ le_max' G y hy; omega
  exact ⟨mem_schreierMaxFinset_iff.mpr ⟨hF_S, hF_ne, hF_max⟩,
    mem_insert_of_mem (mem_image.mpr ⟨n - 2, hn2_mem, by omega⟩)⟩

/-- Explicit bijection for `3 ≤ n` between `{F ∈ 𝒮^n : n - 1 ∈ F}` and `𝒮^{n - 2}`, erasing `n`
and shifting remaining elements down by `1`. -/
def schreierMaxMemPredEquiv {n : ℕ} (hn : 3 ≤ n) :
    {F // F ∈ schreierMaxFinset n ∧ n - 1 ∈ F} ≃ schreierMaxFinset (n - 2) where
  toFun F := ⟨(F.1.erase n).image (· - 1),
    image_pred_erase_mem_schreierMaxFinset hn F.2.1 F.2.2⟩
  invFun G := ⟨insert n (G.1.image (· + 1)),
    insert_image_succ_mem_schreierMaxFinset hn G.2⟩
  left_inv := fun ⟨F, hF_mem, _⟩ ↦ by
    apply Subtype.ext; dsimp only
    obtain ⟨hS, hne, hmax⟩ := mem_schreierMaxFinset_iff.mp hF_mem
    have himg : ((F.erase n).image (· - 1)).image (· + 1) = F.erase n := by
      ext x; simp only [mem_image, mem_erase]
      exact ⟨fun ⟨_, ⟨x', ⟨hx'_ne, hx'F⟩, rfl⟩, hxy⟩ ↦
        (show x' = x from by have := hS.one_le_of_mem hx'F; omega) ▸ ⟨hx'_ne, hx'F⟩,
        fun ⟨hx_ne, hxF⟩ ↦ ⟨x - 1, ⟨x, ⟨hx_ne, hxF⟩, rfl⟩, by have := hS.one_le_of_mem hxF; omega⟩⟩
    rw [himg, insert_erase (hmax ▸ max'_mem F hne)]
  right_inv G := by
    apply Subtype.ext; dsimp only
    obtain ⟨_, _, hmax⟩ := mem_schreierMaxFinset_iff.mp G.2
    have hn_not : n ∉ G.1.image (· + 1) := fun h ↦ by
      obtain ⟨y, hy, hy_eq⟩ := mem_image.mp h
      have hy_le : y ≤ n - 2 := hmax ▸ le_max' G.1 y hy; omega
    rw [erase_insert hn_not]; ext y; simp only [mem_image]
    exact ⟨fun ⟨_, ⟨y', hy', rfl⟩, h⟩ ↦ (show y' = y by omega) ▸ hy',
      fun hy ↦ ⟨y + 1, ⟨y, hy, rfl⟩, rfl⟩⟩

/-- Forward evaluation of `PaperLib.Finset.schreierMaxMemPredEquiv`. -/
@[simp, grind =]
theorem coe_schreierMaxMemPredEquiv_apply {n : ℕ} (hn : 3 ≤ n)
    (F : {F // F ∈ schreierMaxFinset n ∧ n - 1 ∈ F}) :
    ((schreierMaxMemPredEquiv hn F : schreierMaxFinset (n - 2)) : Finset ℕ) =
      (F.1.erase n).image (· - 1) := by
  rw [schreierMaxMemPredEquiv]; rfl

/-- Inverse evaluation of `PaperLib.Finset.schreierMaxMemPredEquiv`. -/
@[simp, grind =]
theorem coe_schreierMaxMemPredEquiv_symm_apply {n : ℕ} (hn : 3 ≤ n)
    (G : schreierMaxFinset (n - 2)) :
    (((schreierMaxMemPredEquiv hn).symm G : {F // F ∈ schreierMaxFinset n ∧ n - 1 ∈ F}) :
      Finset ℕ) = insert n (G.1.image (· + 1)) := by
  rw [schreierMaxMemPredEquiv]; rfl

/-- Fibonacci recurrence for the cardinalities of `schreierMaxFinset` when `3 ≤ n`. -/
theorem card_schreierMaxFinset_eq_add {n : ℕ} (hn : 3 ≤ n) :
    (schreierMaxFinset n).card =
      (schreierMaxFinset (n - 1)).card + (schreierMaxFinset (n - 2)).card := by
  have hsplit := card_filter_add_card_filter_not (s := schreierMaxFinset n) (fun F ↦ n - 1 ∈ F)
  have hcard1 : ((schreierMaxFinset n).filter fun F ↦ n - 1 ∉ F).card =
      (schreierMaxFinset (n - 1)).card := by
    rw [← Fintype.card_coe, ← Fintype.card_coe (schreierMaxFinset (n - 1))]
    exact Fintype.card_congr
      ((Equiv.subtypeEquivRight fun _ ↦ mem_filter).trans (schreierMaxNotMemPredEquiv hn))
  have hcard2 : ((schreierMaxFinset n).filter fun F ↦ n - 1 ∈ F).card =
      (schreierMaxFinset (n - 2)).card := by
    rw [← Fintype.card_coe, ← Fintype.card_coe (schreierMaxFinset (n - 2))]
    exact Fintype.card_congr
      ((Equiv.subtypeEquivRight fun _ ↦ mem_filter).trans (schreierMaxMemPredEquiv hn))
  omega

/-- **Bird's Fibonacci Theorem**: for every `n : ℕ`, the number of Schreier sets with maximum
element `n` equals the `n`-th Fibonacci number `Nat.fib n`. -/
@[simp]
theorem card_schreierMaxFinset (n : ℕ) : (schreierMaxFinset n).card = Nat.fib n := by
  induction n using Nat.strongRecOn with
  | ind m ih =>
    match m with
    | 0 => simp
    | 1 => simp [schreierMaxFinset_one]
    | 2 => simp [schreierMaxFinset_two]
    | k + 3 =>
      rw [card_schreierMaxFinset_eq_add (by omega), show k + 3 - 1 = k + 2 from rfl,
        show k + 3 - 2 = k + 1 from rfl, ih (k + 2) (by omega), ih (k + 1) (by omega)]
      have hfib : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := @Nat.fib_add_two (k + 1)
      omega

/-- Decomposition of the bounded Schreier family `schreierBelow n` into maximum-element slices. -/
theorem schreierBelow_eq_biUnion_schreierMaxFinset (n : ℕ) :
    schreierBelow n = (Icc 1 n).biUnion schreierMaxFinset := by
  ext F; simp only [mem_schreierBelow_iff, mem_biUnion, mem_Icc, mem_schreierMaxFinset_iff]
  exact ⟨fun ⟨hS, hle⟩ ↦ ⟨F.max' hS.nonempty,
    ⟨hS.one_le_of_mem (max'_mem F hS.nonempty), hle _ (max'_mem F hS.nonempty)⟩,
    hS, hS.nonempty, rfl⟩,
    fun ⟨_, ⟨_, hkn⟩, hS, _, rfl⟩ ↦ ⟨hS, fun x hx ↦ (le_max' F x hx).trans hkn⟩⟩

/-- Cumulative Fibonacci formula: the number of Schreier subsets of `{1, ..., n}` equals
`Nat.fib (n + 2) - 1`. -/
theorem card_schreierBelow (n : ℕ) : (schreierBelow n).card = Nat.fib (n + 2) - 1 := by
  rw [schreierBelow_eq_biUnion_schreierMaxFinset, card_biUnion]
  · simp only [card_schreierMaxFinset]
    induction n with
    | zero => simp
    | succ m ih =>
      have hIcc : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      rw [hIcc, sum_insert (by simp), ih]
      have hpos : 1 ≤ Nat.fib (m + 2) := by simpa using Nat.fib_mono (show 1 ≤ m + 2 by omega)
      have hfib : Nat.fib (m + 1 + 2) = Nat.fib (m + 1) + Nat.fib (m + 2) := Nat.fib_add_two
      omega
  · exact fun _ _ _ _ hij ↦ disjoint_left.mpr fun F hFi hFj ↦ hij <|
      (mem_schreierMaxFinset_iff.mp hFi).2.2.symm.trans (mem_schreierMaxFinset_iff.mp hFj).2.2

end SlicesAndFibonacci

/-! ### 4. Weighted `(p, q)`-Schreier families and the second Schreier family `𝒮_2` -/

section WeightedAndConvolution

/-- A finite subset `F : Finset ℕ` is a weighted `(p, q)`-Schreier set (`F ∈ 𝒮_{p, q}`) if `F` is
non-empty and `p * F.card ≤ q * F.min' hF`. -/
@[expose]
def IsWeightedSchreier (p q : ℕ) (F : Finset ℕ) : Prop :=
  ∃ hF : F.Nonempty, p * F.card ≤ q * F.min' hF

/-- Computable decidability of `PaperLib.Finset.IsWeightedSchreier`. -/
instance instDecidablePredIsWeightedSchreier (p q : ℕ) :
    DecidablePred (IsWeightedSchreier p q) := fun F ↦
  if hF : F.Nonempty then
    decidable_of_iff (p * F.card ≤ q * F.min' hF) ⟨fun h ↦ ⟨hF, h⟩, fun ⟨_, h⟩ ↦ h⟩
  else
    isFalse fun ⟨h, _⟩ ↦ hF h

/-- Definitional unfolding of `PaperLib.Finset.IsWeightedSchreier`. -/
theorem isWeightedSchreier_def {p q : ℕ} {F : Finset ℕ} :
    IsWeightedSchreier p q F ↔ ∃ hF : F.Nonempty, p * F.card ≤ q * F.min' hF := Iff.rfl

/-- For a non-empty `F : Finset ℕ`, `IsWeightedSchreier p q F` holds iff
`p * F.card ≤ q * F.min' hF`. -/
theorem isWeightedSchreier_iff_mul_card_le_mul_min' {p q : ℕ} {F : Finset ℕ} (hF : F.Nonempty) :
    IsWeightedSchreier p q F ↔ p * F.card ≤ q * F.min' hF :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hF, h⟩⟩

/-- At `p = 1, q = 1`, `IsWeightedSchreier 1 1 F` coincides with `IsSchreier F`. -/
@[simp, grind =]
theorem isWeightedSchreier_one_one_iff {F : Finset ℕ} :
    IsWeightedSchreier 1 1 F ↔ IsSchreier F := by simp [IsWeightedSchreier, IsSchreier]

/-- The empty finset is never a weighted `(p, q)`-Schreier set. -/
@[simp]
theorem not_isWeightedSchreier_empty (p q : ℕ) : ¬ IsWeightedSchreier p q ∅ :=
  fun ⟨h, _⟩ ↦ not_nonempty_empty h

/-- A singleton `{n}` is a weighted `(p, q)`-Schreier set iff `p ≤ q * n`. -/
@[simp, grind =]
theorem isWeightedSchreier_singleton_iff {p q n : ℕ} :
    IsWeightedSchreier p q {n} ↔ p ≤ q * n := by
  rw [isWeightedSchreier_iff_mul_card_le_mul_min' (singleton_nonempty n), card_singleton,
    min'_singleton, mul_one]

/-- Every weighted `(p, q)`-Schreier set is non-empty. -/
theorem IsWeightedSchreier.nonempty {p q : ℕ} {F : Finset ℕ} (hF : IsWeightedSchreier p q F) :
    F.Nonempty := hF.1

/-- Weighted cardinality inequality `p * F.card ≤ q * F.min' hF.nonempty`. -/
theorem IsWeightedSchreier.mul_card_le_mul_min' {p q : ℕ} {F : Finset ℕ}
    (hF : IsWeightedSchreier p q F) : p * F.card ≤ q * F.min' hF.nonempty := hF.2

/-- Hereditary property of `𝒮_{p, q}`: non-empty subsets of weighted `(p, q)`-Schreier sets are
weighted `(p, q)`-Schreier sets. -/
theorem IsWeightedSchreier.subset {p q : ℕ} {E F : Finset ℕ} (hF : IsWeightedSchreier p q F)
    (hEF : E ⊆ F) (hE : E.Nonempty) : IsWeightedSchreier p q E :=
  ⟨hE, (Nat.mul_le_mul_left p (card_le_card hEF)).trans
    (hF.mul_card_le_mul_min'.trans
      (Nat.mul_le_mul_left q (min'_le F _ (hEF (min'_mem E hE)))))⟩

/-- Spreading property of `𝒮_{p, q}`: upward-shifting injections on `F` preserve
`IsWeightedSchreier p q`. -/
theorem IsWeightedSchreier.image_of_injOn_of_le {p q : ℕ} {F : Finset ℕ}
    (hF : IsWeightedSchreier p q F) {f : ℕ → ℕ} (hinj : Set.InjOn f F)
    (hle : ∀ x ∈ F, x ≤ f x) : IsWeightedSchreier p q (F.image f) := by
  have hne : (F.image f).Nonempty := hF.nonempty.image f
  refine ⟨hne, ?_⟩
  rw [card_image_of_injOn hinj]
  have hmin : F.min' hF.nonempty ≤ (F.image f).min' hne := by
    refine le_min' _ _ _ fun y hy ↦ ?_
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact (min'_le F x hx).trans (hle x hx)
  exact hF.mul_card_le_mul_min'.trans (Nat.mul_le_mul_left q hmin)

/-- When `1 ≤ p`, every element of a weighted `(p, q)`-Schreier set is at least `1`. -/
theorem IsWeightedSchreier.one_le_of_mem {p q : ℕ} {F : Finset ℕ}
    (hF : IsWeightedSchreier p q F) (hp : 1 ≤ p) {x : ℕ} (hx : x ∈ F) : 1 ≤ x := by
  have hpos_rhs : 0 < q * F.min' hF.nonempty :=
    (Nat.mul_pos hp hF.nonempty.card_pos).trans_le hF.mul_card_le_mul_min'
  have hmin_pos : 1 ≤ F.min' hF.nonempty := by
    by_contra hlt
    have hzero : F.min' hF.nonempty = 0 := by omega
    rw [hzero, mul_zero] at hpos_rhs
    omega
  exact hmin_pos.trans (min'_le F x hx)

/-- When `1 ≤ p`, every element of a weighted `(p, q)`-Schreier set is strictly positive. -/
theorem IsWeightedSchreier.pos_of_mem {p q : ℕ} {F : Finset ℕ}
    (hF : IsWeightedSchreier p q F) (hp : 1 ≤ p) {x : ℕ} (hx : x ∈ F) : 0 < x :=
  hF.one_le_of_mem hp hx

/-- When `1 ≤ p`, `0` never belongs to a weighted `(p, q)`-Schreier set. -/
theorem IsWeightedSchreier.zero_notMem {p q : ℕ} {F : Finset ℕ}
    (hF : IsWeightedSchreier p q F) (hp : 1 ≤ p) : 0 ∉ F :=
  fun h0 ↦ Nat.not_lt_zero 0 (hF.pos_of_mem hp h0)

/-- When `1 ≤ p` and `1 ≤ q`, the singleton `{p}` is a positive weighted `(p, q)`-Schreier set. -/
theorem isWeightedSchreier_singleton_self {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    IsWeightedSchreier p q {p} ∧ ∀ x ∈ ({p} : Finset ℕ), 1 ≤ x :=
  ⟨isWeightedSchreier_singleton_iff.mpr (by simpa using Nat.mul_le_mul_right p hq),
    fun _ hx ↦ (mem_singleton.mp hx) ▸ hp⟩

/-- A finite subset `F : Finset ℕ` belongs to the second Schreier family `𝒮_2` (the convolution of
`𝒮` with itself) if `F` is a pairwise disjoint union `⋃ᵢ E i` of Schreier sets whose minimum-set
`{min (E i) : i}` is itself a Schreier set. -/
def IsSchreierConv (F : Finset ℕ) : Prop :=
  ∃ (l : ℕ) (E : Fin l → Finset ℕ) (hS : ∀ i, IsSchreier (E i)),
    Pairwise (Disjoint on E) ∧
    Finset.univ.biUnion E = F ∧
    IsSchreier (Finset.univ.image fun i ↦ (E i).min' (hS i).nonempty)

/-- Definitional unfolding of `PaperLib.Finset.IsSchreierConv`. -/
theorem isSchreierConv_def {F : Finset ℕ} :
    IsSchreierConv F ↔
      ∃ (l : ℕ) (E : Fin l → Finset ℕ) (hS : ∀ i, IsSchreier (E i)),
        Pairwise (Disjoint on E) ∧
        Finset.univ.biUnion E = F ∧
        IsSchreier (Finset.univ.image fun i ↦ (E i).min' (hS i).nonempty) := Iff.rfl

/-- Every set in the second Schreier family `𝒮_2` is non-empty. -/
theorem IsSchreierConv.nonempty {F : Finset ℕ} (hF : IsSchreierConv F) : F.Nonempty := by
  obtain ⟨l, E, hS, _, rfl, hminS⟩ := hF
  obtain ⟨_, hm⟩ := hminS.nonempty
  obtain ⟨i, hi, _⟩ := mem_image.mp hm
  obtain ⟨x, hx⟩ := (hS i).nonempty
  exact ⟨x, mem_biUnion.mpr ⟨i, hi, hx⟩⟩

/-- Every element of a set in `𝒮_2` is at least `1`. -/
theorem IsSchreierConv.one_le_of_mem {F : Finset ℕ} (hF : IsSchreierConv F) {x : ℕ}
    (hx : x ∈ F) : 1 ≤ x := by
  obtain ⟨_, E, hS, _, rfl, _⟩ := hF
  obtain ⟨i, _, hxi⟩ := mem_biUnion.mp hx
  exact (hS i).one_le_of_mem hxi

/-- Every element of a set in `𝒮_2` is strictly positive. -/
theorem IsSchreierConv.pos_of_mem {F : Finset ℕ} (hF : IsSchreierConv F) {x : ℕ}
    (hx : x ∈ F) : 0 < x := hF.one_le_of_mem hx

/-- The empty finset does not belong to `𝒮_2`. -/
@[simp]
theorem not_isSchreierConv_empty : ¬ IsSchreierConv (∅ : Finset ℕ) :=
  fun h ↦ not_nonempty_empty h.nonempty

/-- Inclusion `𝒮 ⊆ 𝒮_2`: every Schreier set belongs to the second Schreier family. -/
theorem IsSchreier.isSchreierConv {F : Finset ℕ} (hF : IsSchreier F) : IsSchreierConv F := by
  refine ⟨1, fun _ ↦ F, fun _ ↦ hF, fun i j hij ↦ absurd (Subsingleton.elim i j) hij,
    by ext; simp, ?_⟩
  rw [show (univ.image fun _ : Fin 1 ↦ F.min' hF.nonempty) = {F.min' hF.nonempty} by ext; simp]
  exact isSchreier_singleton_iff.mpr (hF.one_le_of_mem (min'_mem F hF.nonempty))

/-- The maximum-element slice `𝒮_2^n` of all sets `F ∈ 𝒮_2` with maximum element `n`. -/
noncomputable def schreierConvMaxFinset (n : ℕ) : Finset (Finset ℕ) :=
  @filter (Finset ℕ) (fun F ↦ IsSchreierConv F ∧ ∃ hF : F.Nonempty, F.max' hF = n)
    (Classical.decPred _) (Icc 1 n).powerset

/-- Definitional unfolding of `PaperLib.Finset.schreierConvMaxFinset`. -/
theorem schreierConvMaxFinset_def (n : ℕ) :
    schreierConvMaxFinset n =
      @filter (Finset ℕ) (fun F ↦ IsSchreierConv F ∧ ∃ hF : F.Nonempty, F.max' hF = n)
        (Classical.decPred _) (Icc 1 n).powerset := by rw [schreierConvMaxFinset]

/-- Membership characterization for `PaperLib.Finset.schreierConvMaxFinset`. -/
@[grind =]
theorem mem_schreierConvMaxFinset_iff {n : ℕ} {F : Finset ℕ} :
    F ∈ schreierConvMaxFinset n ↔ IsSchreierConv F ∧ ∃ hF : F.Nonempty, F.max' hF = n := by
  rw [schreierConvMaxFinset, @mem_filter, mem_powerset]
  exact ⟨fun h ↦ h.2, fun ⟨hC, hF, hmax⟩ ↦ ⟨fun x hx ↦ mem_Icc.mpr
    ⟨hC.one_le_of_mem hx, hmax ▸ le_max' F x hx⟩, hC, hF, hmax⟩⟩

/-- At `n = 0`, no member of `𝒮_2` has maximum element `0`. -/
@[simp]
theorem schreierConvMaxFinset_zero : schreierConvMaxFinset 0 = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun F hF ↦ by
    obtain ⟨hC, hne, hmax⟩ := mem_schreierConvMaxFinset_iff.mp hF
    exact Nat.not_lt_zero 0 (hC.pos_of_mem (hmax ▸ max'_mem F hne))

/-- Positive witness `{2, 3, 4} ∈ 𝒮_2` via the disjoint Schreier partition `{2} ⊔ {3, 4}` with
minimum-set `{2, 3} ∈ 𝒮`. -/
theorem isSchreierConv_two_three_four : IsSchreierConv ({2, 3, 4} : Finset ℕ) := by
  let E : Fin 2 → Finset ℕ := fun i ↦ if i = 0 then {2} else {3, 4}
  have hS : ∀ i : Fin 2, IsSchreier (E i) := by decide
  refine ⟨2, E, hS, by change ∀ ⦃i j : Fin 2⦄, i ≠ j → Disjoint (E i) (E j); decide, by decide, ?_⟩
  have h0 : (E 0).min' (hS 0).nonempty = 2 := by simp [E]
  have h1 : (E 1).min' (hS 1).nonempty = 3 :=
    le_antisymm (min'_le _ 3 (by simp [E])) (le_min' _ _ _ (by simp [E]))
  have himg : (univ.image fun i : Fin 2 ↦ (E i).min' (hS i).nonempty) = {2, 3} := by
    ext x; simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton]
    refine ⟨?_, fun h ↦ h.elim (fun hx ↦ ⟨0, hx ▸ h0⟩) fun hx ↦ ⟨1, hx ▸ h1⟩⟩
    rintro ⟨⟨_ | _ | i, hi⟩, rfl⟩
    · exact Or.inl h0
    · exact Or.inr h1
    · omega
  rw [himg]; decide

/-- Negative witness `{2, 3, 4} ∉ 𝒮`, proving that the inclusion `𝒮 ⊂ 𝒮_2` is strict. -/
theorem not_isSchreier_two_three_four : ¬ IsSchreier ({2, 3, 4} : Finset ℕ) := by decide

end WeightedAndConvolution

end PaperLib.Finset
