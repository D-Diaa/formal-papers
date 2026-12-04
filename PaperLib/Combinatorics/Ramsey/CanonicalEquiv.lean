module

public import PaperLib.Combinatorics.Ramsey.CanonicalOrder

/-!
# Canonical Equivalence Relations and Erdős–Rado Numbers

Foundational definitions and invariance properties for canonical equivalence relations on uniform
families `{e : Finset V // e.card = k}`: index-subset equivalence relations
`PaperLib.Combinatorics.Ramsey.canonicalSetoid`, the Erdős–Rado canonical equivalence predicate
`PaperLib.Combinatorics.Ramsey.IsCanonicalEquivOn`, order-isomorphism invariance
`PaperLib.Combinatorics.Ramsey.IsOrderIsoInvariantOn`, the Erdős–Rado canonization predicate
`PaperLib.Combinatorics.Ramsey.IsErdosRadoCanonical`, Erdős–Rado canonical Ramsey numbers
`PaperLib.Combinatorics.Ramsey.erdosRadoNumber`, and a counterexample showing
`¬ PaperLib.Combinatorics.Ramsey.IsErdosRadoCanonical 2 (Fin 3) 3`.

All results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.Combinatorics.Ramsey.canonicalSetoid`: the index-subset equivalence relation on
  `{e : Finset V // e.card = k}` determined by agreement at all coordinates `i ∈ I`.
- `PaperLib.Combinatorics.Ramsey.IsCanonicalEquivOn`: Erdős–Rado canonicity of an equivalence
  relation on `X : Finset V` (agreement on `X` with `canonicalSetoid k I` for some
  `I : Finset (Fin k)`).
- `PaperLib.Combinatorics.Ramsey.IsOrderIsoInvariantOn`: order-isomorphism invariance of an
  equivalence relation on `X : Finset V`.
- `PaperLib.Combinatorics.Ramsey.IsErdosRadoCanonical`,
  `PaperLib.Combinatorics.Ramsey.erdosRadoNumber`: the Erdős–Rado canonization arrow predicate
  and Erdős–Rado canonical Ramsey numbers `\mathrm{ER}^{(k)}(n)`.

## Main results

- `PaperLib.Combinatorics.Ramsey.IsCanonicalEquivOn.isOrderIsoInvariantOn`: every canonical
  equivalence relation on `X` is order-isomorphism invariant on `X`.
- `PaperLib.Combinatorics.Ramsey.isCanonicalEquivOn_map_iff`,
  `PaperLib.Combinatorics.Ramsey.isOrderIsoInvariantOn_map_iff`: order-embedding transport for
  canonicity and order-isomorphism invariance.
- `PaperLib.Combinatorics.Ramsey.IsErdosRadoCanonical.of_orderEmbedding`,
  `PaperLib.Combinatorics.Ramsey.IsErdosRadoCanonical.mono_target`,
  `PaperLib.Combinatorics.Ramsey.not_isErdosRadoCanonical_fin_three`: monotonicity properties of
  `IsErdosRadoCanonical` and non-canonizability of `Fin 3` at `(k, n) = (2, 3)`.

## References

- P. Erdős and R. Rado, *A Combinatorial Theorem*, J. London Math. Soc. **25** (1950), 249–255,
  DOI `10.1112/jlms/s1-25.4.249`.
- H. Lefmann and V. Rödl, *On Erdős–Rado numbers*, Combinatorica **15** (1995), 85–104,
  DOI `10.1007/bf01294461`.
- R. L. Graham, B. L. Rothschild, and J. H. Spencer, *Ramsey Theory*, 2nd ed., John Wiley &
  Sons, 1990.
-/

public section

namespace PaperLib.Combinatorics.Ramsey

open Finset

section MapOrderIsoHelpers

private noncomputable def mapSubsetOrderIso {V V' : Type*} [LinearOrder V] [LinearOrder V']
    (g : V' ↪o V) (A' : Finset V') : A' ≃o (A'.map g.toEmbedding) where
  toEquiv := Equiv.ofBijective
    (fun x ↦ ⟨g x.1, mem_map.mpr ⟨x.1, x.2, rfl⟩⟩)
    ⟨fun _ _ h ↦ Subtype.ext (g.injective (congrArg Subtype.val h)),
     fun ⟨_, hy⟩ ↦ by
       obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
       exact ⟨⟨x, hx⟩, rfl⟩⟩
  map_rel_iff' := g.le_iff_le

private lemma mapSubsetOrderIso_apply {V V' : Type*} [LinearOrder V] [LinearOrder V']
    (g : V' ↪o V) (A' : Finset V') (x : A') :
    (mapSubsetOrderIso g A' x).1 = g x.1 := rfl

private lemma orderIsoImage_mapSubsetOrderIso_conj {V V' : Type*} [LinearOrder V] [LinearOrder V']
    (g : V' ↪o V) {A' B' e' : Finset V'} (f' : A' ≃o B') (he' : e' ⊆ A') :
    orderIsoImage ((mapSubsetOrderIso g A').symm.trans (f'.trans (mapSubsetOrderIso g B')))
        (map_subset_map.mpr he') =
      (orderIsoImage f' he').map g.toEmbedding := by
  ext y
  rw [mem_orderIsoImage_exists_iff, mem_map]
  constructor
  · rintro ⟨x, hx, hxy⟩
    obtain ⟨x', hx', rfl⟩ := mem_map.mp hx
    refine ⟨(f' ⟨x', he' hx'⟩).1, ?_, ?_⟩
    · rw [mem_orderIsoImage_exists_iff]
      exact ⟨x', hx', rfl⟩
    · have hsub : (⟨g.toEmbedding x', map_subset_map.mpr he' hx⟩ : ↥(A'.map g.toEmbedding)) =
          mapSubsetOrderIso g A' ⟨x', he' hx'⟩ := Subtype.ext rfl
      rw [← hxy, OrderIso.trans_apply, OrderIso.trans_apply, hsub, OrderIso.symm_apply_apply]
      rfl
  · rintro ⟨w, hw, rfl⟩
    rw [mem_orderIsoImage_exists_iff] at hw
    obtain ⟨x', hx', hfx'⟩ := hw
    refine ⟨g x', mem_map.mpr ⟨x', hx', rfl⟩, ?_⟩
    have hsub : (⟨g x', map_subset_map.mpr he' (mem_map.mpr ⟨x', hx', rfl⟩)⟩ :
        ↥(A'.map g.toEmbedding)) = mapSubsetOrderIso g A' ⟨x', he' hx'⟩ := Subtype.ext rfl
    rw [OrderIso.trans_apply, OrderIso.trans_apply, hsub, OrderIso.symm_apply_apply,
      mapSubsetOrderIso_apply, hfx']
    rfl

private lemma exists_preimage_subset_map {V V' : Type*} [LinearOrder V] [LinearOrder V']
    (g : V' ↪o V) {X' : Finset V'} {A : Finset V} (hAX : A ⊆ X'.map g.toEmbedding) :
    ∃ A' : Finset V', A' ⊆ X' ∧ A'.map g.toEmbedding = A := by
  classical
  refine ⟨X'.filter (fun x ↦ g x ∈ A), filter_subset _ _, ?_⟩
  ext y
  simp only [mem_map, mem_filter, RelEmbedding.coe_toEmbedding]
  constructor
  · rintro ⟨x, ⟨_, hgx⟩, rfl⟩
    exact hgx
  · intro hy
    obtain ⟨x, hxX, rfl⟩ := mem_map.mp (hAX hy)
    exact ⟨x, ⟨hxX, hy⟩, rfl⟩

private lemma canonicalRelOn_map_iff {V V' : Type*} [LinearOrder V] [LinearOrder V'] {k : ℕ}
    (R : {e : Finset V // e.card = k} → {e : Finset V // e.card = k} → Prop)
    (R' : {e : Finset V' // e.card = k} → {e : Finset V' // e.card = k} → Prop)
    (g : V' ↪o V)
    (hR : ∀ e₁ e₂, R' e₁ e₂ ↔
      R ⟨e₁.1.map g.toEmbedding, (card_map _).trans e₁.2⟩
        ⟨e₂.1.map g.toEmbedding, (card_map _).trans e₂.2⟩)
    {X' : Finset V'} :
    (∀ ⦃A B : Finset V⦄, A ⊆ X'.map g.toEmbedding → B ⊆ X'.map g.toEmbedding →
      A.card = B.card → ∀ (f : A ≃o B), ∀ ⦃e₁ e₂ : Finset V⦄ (he₁ : e₁.card = k)
        (he₂ : e₂.card = k) (he₁A : e₁ ⊆ A) (he₂A : e₂ ⊆ A),
        R ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ↔
          R ⟨orderIsoImage f he₁A, (card_orderIsoImage f he₁A).trans he₁⟩
            ⟨orderIsoImage f he₂A, (card_orderIsoImage f he₂A).trans he₂⟩) ↔
      (∀ ⦃A' B' : Finset V'⦄, A' ⊆ X' → B' ⊆ X' → A'.card = B'.card → ∀ (f' : A' ≃o B'),
        ∀ ⦃e₁' e₂' : Finset V'⦄ (he₁' : e₁'.card = k) (he₂' : e₂'.card = k)
          (he₁A' : e₁' ⊆ A') (he₂A' : e₂' ⊆ A'),
          R' ⟨e₁', he₁'⟩ ⟨e₂', he₂'⟩ ↔
            R' ⟨orderIsoImage f' he₁A', (card_orderIsoImage f' he₁A').trans he₁'⟩
              ⟨orderIsoImage f' he₂A', (card_orderIsoImage f' he₂A').trans he₂'⟩) := by
  constructor
  · intro h A' B' hAX' hBX' hAB' f' e₁' e₂' he₁' he₂' he₁A' he₂A'
    let f : ↥(A'.map g.toEmbedding) ≃o ↥(B'.map g.toEmbedding) :=
      (mapSubsetOrderIso g A').symm.trans (f'.trans (mapSubsetOrderIso g B'))
    have hcard : (A'.map g.toEmbedding).card = (B'.map g.toEmbedding).card := by
      simp [hAB']
    have he₁_sub : e₁'.map g.toEmbedding ⊆ A'.map g.toEmbedding := map_subset_map.mpr he₁A'
    have he₂_sub : e₂'.map g.toEmbedding ⊆ A'.map g.toEmbedding := map_subset_map.mpr he₂A'
    have himg₁ := orderIsoImage_mapSubsetOrderIso_conj g f' he₁A'
    have himg₂ := orderIsoImage_mapSubsetOrderIso_conj g f' he₂A'
    have hcan := h (map_subset_map.mpr hAX') (map_subset_map.mpr hBX') hcard f
      ((card_map _).trans he₁') ((card_map _).trans he₂') he₁_sub he₂_sub
    rw [hR ⟨e₁', he₁'⟩ ⟨e₂', he₂'⟩,
      hR ⟨orderIsoImage f' he₁A', (card_orderIsoImage f' he₁A').trans he₁'⟩
        ⟨orderIsoImage f' he₂A', (card_orderIsoImage f' he₂A').trans he₂'⟩]
    have hs₁ : (⟨orderIsoImage f he₁_sub, (card_orderIsoImage f he₁_sub).trans
        ((card_map _).trans he₁')⟩ : {e : Finset V // e.card = k}) =
        ⟨(orderIsoImage f' he₁A').map g.toEmbedding,
          (card_map _).trans ((card_orderIsoImage f' he₁A').trans he₁')⟩ :=
      Subtype.ext himg₁
    have hs₂ : (⟨orderIsoImage f he₂_sub, (card_orderIsoImage f he₂_sub).trans
        ((card_map _).trans he₂')⟩ : {e : Finset V // e.card = k}) =
        ⟨(orderIsoImage f' he₂A').map g.toEmbedding,
          (card_map _).trans ((card_orderIsoImage f' he₂A').trans he₂')⟩ :=
      Subtype.ext himg₂
    simpa [hs₁, hs₂] using hcan
  · intro h A B hAX hBX hAB f e₁ e₂ he₁ he₂ he₁A he₂A
    obtain ⟨A', hA'X, rfl⟩ := exists_preimage_subset_map g hAX
    obtain ⟨B', hB'X, rfl⟩ := exists_preimage_subset_map g hBX
    obtain ⟨e₁', he₁'A, rfl⟩ := exists_preimage_subset_map g he₁A
    obtain ⟨e₂', he₂'A, rfl⟩ := exists_preimage_subset_map g he₂A
    have hAB' : A'.card = B'.card := by simpa using hAB
    have he₁' : e₁'.card = k := by simpa using he₁
    have he₂' : e₂'.card = k := by simpa using he₂
    let f' : A' ≃o B' := (mapSubsetOrderIso g A').trans (f.trans (mapSubsetOrderIso g B').symm)
    have hf_eq : (mapSubsetOrderIso g A').symm.trans (f'.trans (mapSubsetOrderIso g B')) = f :=
      orderIso_unique _ _
    have hcan' := h hA'X hB'X hAB' f' he₁' he₂' he₁'A he₂'A
    rw [hR ⟨e₁', he₁'⟩ ⟨e₂', he₂'⟩,
      hR ⟨orderIsoImage f' he₁'A, (card_orderIsoImage f' he₁'A).trans he₁'⟩
        ⟨orderIsoImage f' he₂'A, (card_orderIsoImage f' he₂'A).trans he₂'⟩] at hcan'
    have himg₁ : (orderIsoImage f' he₁'A).map g.toEmbedding = orderIsoImage f he₁A := by
      rw [← orderIsoImage_mapSubsetOrderIso_conj g f' he₁'A]
      congr 1
    have himg₂ : (orderIsoImage f' he₂'A).map g.toEmbedding = orderIsoImage f he₂A := by
      rw [← orderIsoImage_mapSubsetOrderIso_conj g f' he₂'A]
      congr 1
    have hs₁ : (⟨(orderIsoImage f' he₁'A).map g.toEmbedding,
        (card_map _).trans ((card_orderIsoImage f' he₁'A).trans he₁')⟩ :
        {e : Finset V // e.card = k}) =
        ⟨orderIsoImage f he₁A, (card_orderIsoImage f he₁A).trans he₁⟩ :=
      Subtype.ext himg₁
    have hs₂ : (⟨(orderIsoImage f' he₂'A).map g.toEmbedding,
        (card_map _).trans ((card_orderIsoImage f' he₂'A).trans he₂')⟩ :
        {e : Finset V // e.card = k}) =
        ⟨orderIsoImage f he₂A, (card_orderIsoImage f he₂A).trans he₂⟩ :=
      Subtype.ext himg₂
    simpa [hs₁, hs₂] using hcan'

private lemma orderEmbOfFin_map_apply {V V' : Type*} [LinearOrder V] [LinearOrder V'] {k : ℕ}
    (g : V' ↪o V) (e : {e : Finset V' // e.card = k}) (i : Fin k) :
    (e.1.map g.toEmbedding).orderEmbOfFin ((card_map _).trans e.2) i =
      g (e.1.orderEmbOfFin e.2 i) := by
  let f : Fin k → V := fun j ↦ g (e.1.orderEmbOfFin e.2 j)
  have hf_mem : ∀ j : Fin k, f j ∈ e.1.map g.toEmbedding :=
    fun j ↦ mem_map.mpr ⟨e.1.orderEmbOfFin e.2 j, e.1.orderEmbOfFin_mem e.2 j, rfl⟩
  have hf_mono : StrictMono f := g.strictMono.comp (e.1.orderEmbOfFin e.2).strictMono
  exact (congrFun (orderEmbOfFin_unique ((card_map _).trans e.2) hf_mem hf_mono) i).symm

end MapOrderIsoHelpers

/-! ### Canonical Equivalence Relations and Erdős–Rado Numbers -/

section CanonicalEquivAndErdosRado

/-- The canonical equivalence relation `canonicalSetoid k I` on `{e : Finset V // e.card = k}`
associated with an index subset `I : Finset (Fin k)`: two `k`-sets are equivalent if and only if
their elements at all positions `i ∈ I` (in increasing order) coincide. -/
def canonicalSetoid {V : Type*} [LinearOrder V] (k : ℕ) (I : Finset (Fin k)) :
    Setoid {e : Finset V // e.card = k} where
  r e₁ e₂ := ∀ i ∈ I, e₁.1.orderEmbOfFin e₁.2 i = e₂.1.orderEmbOfFin e₂.2 i
  iseqv :=
    ⟨fun _ _ _ ↦ rfl,
     fun h i hi ↦ (h i hi).symm,
     fun h₁₂ h₂₃ i hi ↦ (h₁₂ i hi).trans (h₂₃ i hi)⟩

/-- Characterization of the relation of `canonicalSetoid`. -/
theorem canonicalSetoid_r_iff {V : Type*} [LinearOrder V] {k : ℕ} {I : Finset (Fin k)}
    {e₁ e₂ : {e : Finset V // e.card = k}} :
    (canonicalSetoid k I).r e₁ e₂ ↔
      ∀ i ∈ I, e₁.1.orderEmbOfFin e₁.2 i = e₂.1.orderEmbOfFin e₂.2 i := by rfl

private lemma canonicalSetoid_map_r_iff {V V' : Type*} [LinearOrder V] [LinearOrder V'] {k : ℕ}
    (g : V' ↪o V) (I : Finset (Fin k)) (e₁ e₂ : {e : Finset V' // e.card = k}) :
    (canonicalSetoid k I).r
        ⟨e₁.1.map g.toEmbedding, (card_map _).trans e₁.2⟩
        ⟨e₂.1.map g.toEmbedding, (card_map _).trans e₂.2⟩ ↔
      (canonicalSetoid k I).r e₁ e₂ := by
  simp only [canonicalSetoid_r_iff, orderEmbOfFin_map_apply]
  exact forall₂_congr fun _ _ ↦ g.injective.eq_iff

/-- An equivalence relation `S` on `{e : Finset V // e.card = k}` is *Erdős–Rado canonical on
`X : Finset V`* if there exists an index subset `I : Finset (Fin k)` such that `S` agrees with
`canonicalSetoid k I` on all `k`-element subsets of `X`. -/
def IsCanonicalEquivOn {V : Type*} [LinearOrder V] (k : ℕ)
    (S : Setoid {e : Finset V // e.card = k}) (X : Finset V) : Prop :=
  ∃ I : Finset (Fin k),
    ∀ ⦃e₁ e₂ : Finset V⦄ (he₁ : e₁.card = k) (he₂ : e₂.card = k),
      e₁ ⊆ X → e₂ ⊆ X →
        (S.r ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ↔ (canonicalSetoid k I).r ⟨e₁, he₁⟩ ⟨e₂, he₂⟩)

/-- Characterization of `IsCanonicalEquivOn`. -/
theorem isCanonicalEquivOn_iff {V : Type*} [LinearOrder V] {k : ℕ}
    {S : Setoid {e : Finset V // e.card = k}} {X : Finset V} :
    IsCanonicalEquivOn k S X ↔
      ∃ I : Finset (Fin k),
        ∀ ⦃e₁ e₂ : Finset V⦄ (he₁ : e₁.card = k) (he₂ : e₂.card = k),
          e₁ ⊆ X → e₂ ⊆ X →
            (S.r ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ↔ (canonicalSetoid k I).r ⟨e₁, he₁⟩ ⟨e₂, he₂⟩) := by
  rfl

/-- Downward subset closure of `IsCanonicalEquivOn`. -/
theorem IsCanonicalEquivOn.subset {V : Type*} [LinearOrder V] {k : ℕ}
    {S : Setoid {e : Finset V // e.card = k}} {X Y : Finset V}
    (hX : IsCanonicalEquivOn k S X) (hYX : Y ⊆ X) :
    IsCanonicalEquivOn k S Y := by
  obtain ⟨I, hI⟩ := hX
  exact ⟨I, fun _ _ he₁ he₂ he₁Y he₂Y ↦ hI he₁ he₂ (he₁Y.trans hYX) (he₂Y.trans hYX)⟩

/-- Any equivalence relation is vacuously canonical on a subset `X` of cardinality at most `k`. -/
theorem isCanonicalEquivOn_of_card_le {V : Type*} [LinearOrder V] {k : ℕ}
    (S : Setoid {e : Finset V // e.card = k}) {X : Finset V} (hXk : X.card ≤ k) :
    IsCanonicalEquivOn k S X := by
  refine ⟨∅, fun e₁ e₂ he₁ he₂ he₁X he₂X ↦ ?_⟩
  have heq₁ : e₁ = X := eq_of_subset_of_card_le he₁X (he₁.symm ▸ hXk)
  have heq₂ : e₂ = X := eq_of_subset_of_card_le he₂X (he₂.symm ▸ hXk)
  subst heq₁ heq₂
  exact iff_of_true (S.refl _) ((canonicalSetoid k ∅).refl _)

/-- Every index-subset equivalence relation `canonicalSetoid k I` is canonical on every finite
subset `X : Finset V`. -/
@[simp]
theorem isCanonicalEquivOn_canonicalSetoid {V : Type*} [LinearOrder V] (k : ℕ)
    (I : Finset (Fin k)) (X : Finset V) :
    IsCanonicalEquivOn k (canonicalSetoid k I) X :=
  ⟨I, fun _ _ _ _ _ _ ↦ Iff.rfl⟩

/-- Transport equivalence for `IsCanonicalEquivOn` along an order embedding `g : V' ↪o V` when
`S'` pulls back `S` via `Finset.map g.toEmbedding`. -/
theorem isCanonicalEquivOn_map_iff {V V' : Type*} [LinearOrder V] [LinearOrder V'] {k : ℕ}
    {S : Setoid {e : Finset V // e.card = k}}
    {S' : Setoid {e : Finset V' // e.card = k}} (g : V' ↪o V)
    (hS : ∀ e₁ e₂, S'.r e₁ e₂ ↔
      S.r ⟨e₁.1.map g.toEmbedding, (card_map _).trans e₁.2⟩
        ⟨e₂.1.map g.toEmbedding, (card_map _).trans e₂.2⟩)
    {X' : Finset V'} :
    IsCanonicalEquivOn k S (X'.map g.toEmbedding) ↔ IsCanonicalEquivOn k S' X' := by
  constructor
  · rintro ⟨I, hI⟩
    refine ⟨I, fun e₁' e₂' he₁' he₂' he₁X' he₂X' ↦ ?_⟩
    rw [hS ⟨e₁', he₁'⟩ ⟨e₂', he₂'⟩,
      hI ((card_map _).trans he₁') ((card_map _).trans he₂')
        (map_subset_map.mpr he₁X') (map_subset_map.mpr he₂X'),
      canonicalSetoid_map_r_iff g I ⟨e₁', he₁'⟩ ⟨e₂', he₂'⟩]
  · rintro ⟨I, hI⟩
    refine ⟨I, fun e₁ e₂ he₁ he₂ he₁X he₂X ↦ ?_⟩
    obtain ⟨e₁', he₁'X, rfl⟩ := exists_preimage_subset_map g he₁X
    obtain ⟨e₂', he₂'X, rfl⟩ := exists_preimage_subset_map g he₂X
    have he₁' : e₁'.card = k := by simpa using he₁
    have he₂' : e₂'.card = k := by simpa using he₂
    have hs₁ : (⟨e₁'.map g.toEmbedding, he₁⟩ : {e : Finset V // e.card = k}) =
        ⟨e₁'.map g.toEmbedding, (card_map _).trans he₁'⟩ := rfl
    have hs₂ : (⟨e₂'.map g.toEmbedding, he₂⟩ : {e : Finset V // e.card = k}) =
        ⟨e₂'.map g.toEmbedding, (card_map _).trans he₂'⟩ := rfl
    rw [hs₁, hs₂, ← hS ⟨e₁', he₁'⟩ ⟨e₂', he₂'⟩, hI he₁' he₂' he₁'X he₂'X,
      ← canonicalSetoid_map_r_iff g I ⟨e₁', he₁'⟩ ⟨e₂', he₂'⟩]

/-- Pulling back a canonical equivalence relation along an order embedding `g : V' ↪o V`. -/
theorem IsCanonicalEquivOn.of_orderEmbedding {V V' : Type*} [LinearOrder V] [LinearOrder V']
    {k : ℕ} {S : Setoid {e : Finset V // e.card = k}} {X : Finset V'}
    (g : V' ↪o V) (hX : IsCanonicalEquivOn k S (X.map g.toEmbedding)) :
    IsCanonicalEquivOn k
      (S.comap (fun e : {e : Finset V' // e.card = k} ↦
        ⟨e.1.map g.toEmbedding, (card_map _).trans e.2⟩))
      X :=
  (isCanonicalEquivOn_map_iff g (fun _ _ ↦ Iff.rfl)).mp hX

/-- An equivalence relation `S` on `{e : Finset V // e.card = k}` is *order-isomorphism
invariant on `X : Finset V`* if for all equal-size subsets `A, B ⊆ X`, every order isomorphism
`f : A ≃o B` preserves `S`-equivalence between `k`-element subsets of `A` and their
`orderIsoImage`s in `B`. -/
def IsOrderIsoInvariantOn {V : Type*} [LinearOrder V] (k : ℕ)
    (S : Setoid {e : Finset V // e.card = k}) (X : Finset V) : Prop :=
  ∀ ⦃A B : Finset V⦄, A ⊆ X → B ⊆ X → A.card = B.card → ∀ (f : A ≃o B),
    ∀ ⦃e₁ e₂ : Finset V⦄ (he₁ : e₁.card = k) (he₂ : e₂.card = k)
      (he₁A : e₁ ⊆ A) (he₂A : e₂ ⊆ A),
      S.r ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ↔
        S.r ⟨orderIsoImage f he₁A, (card_orderIsoImage f he₁A).trans he₁⟩
          ⟨orderIsoImage f he₂A, (card_orderIsoImage f he₂A).trans he₂⟩

/-- Characterization of `IsOrderIsoInvariantOn`. -/
theorem isOrderIsoInvariantOn_iff {V : Type*} [LinearOrder V] {k : ℕ}
    {S : Setoid {e : Finset V // e.card = k}} {X : Finset V} :
    IsOrderIsoInvariantOn k S X ↔
      ∀ ⦃A B : Finset V⦄, A ⊆ X → B ⊆ X → A.card = B.card → ∀ (f : A ≃o B),
        ∀ ⦃e₁ e₂ : Finset V⦄ (he₁ : e₁.card = k) (he₂ : e₂.card = k)
          (he₁A : e₁ ⊆ A) (he₂A : e₂ ⊆ A),
          S.r ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ↔
            S.r ⟨orderIsoImage f he₁A, (card_orderIsoImage f he₁A).trans he₁⟩
              ⟨orderIsoImage f he₂A, (card_orderIsoImage f he₂A).trans he₂⟩ := by rfl

/-- Downward subset closure of `IsOrderIsoInvariantOn`. -/
theorem IsOrderIsoInvariantOn.subset {V : Type*} [LinearOrder V] {k : ℕ}
    {S : Setoid {e : Finset V // e.card = k}} {X Y : Finset V}
    (hX : IsOrderIsoInvariantOn k S X) (hYX : Y ⊆ X) :
    IsOrderIsoInvariantOn k S Y :=
  fun _ _ hAY hBY hAB f _ _ he₁ he₂ he₁A he₂A ↦
    hX (hAY.trans hYX) (hBY.trans hYX) hAB f he₁ he₂ he₁A he₂A

/-- Every index-subset equivalence relation `canonicalSetoid k I` is order-isomorphism invariant on
every finite subset `X : Finset V`. -/
@[simp]
theorem isOrderIsoInvariantOn_canonicalSetoid {V : Type*} [LinearOrder V] (k : ℕ)
    (I : Finset (Fin k)) (X : Finset V) :
    IsOrderIsoInvariantOn k (canonicalSetoid k I) X := by
  intro A B _ _ _ f e₁ e₂ he₁ he₂ he₁A he₂A
  simp only [canonicalSetoid_r_iff]
  refine forall₂_congr fun i _ ↦ ?_
  rw [orderIsoImage_orderEmbOfFin f he₁A he₁ i,
    orderIsoImage_orderEmbOfFin f he₂A he₂ i]
  constructor
  · intro h
    have hsub :
        (⟨e₁.orderEmbOfFin he₁ i, he₁A (e₁.orderEmbOfFin_mem he₁ i)⟩ : A) =
          ⟨e₂.orderEmbOfFin he₂ i, he₂A (e₂.orderEmbOfFin_mem he₂ i)⟩ :=
      Subtype.ext h
    exact congrArg Subtype.val (congrArg f hsub)
  · intro h
    exact congrArg Subtype.val (f.injective (Subtype.ext h))

/-- Every canonical equivalence relation on `X` is order-isomorphism invariant on `X`. -/
theorem IsCanonicalEquivOn.isOrderIsoInvariantOn {V : Type*} [LinearOrder V] {k : ℕ}
    {S : Setoid {e : Finset V // e.card = k}} {X : Finset V}
    (hX : IsCanonicalEquivOn k S X) :
    IsOrderIsoInvariantOn k S X := by
  obtain ⟨I, hI⟩ := hX
  intro A B hAX hBX hAB f e₁ e₂ he₁ he₂ he₁A he₂A
  have himg₁ : orderIsoImage f he₁A ⊆ X := (orderIsoImage_subset f he₁A).trans hBX
  have himg₂ : orderIsoImage f he₂A ⊆ X := (orderIsoImage_subset f he₂A).trans hBX
  rw [hI he₁ he₂ (he₁A.trans hAX) (he₂A.trans hAX),
    hI ((card_orderIsoImage f he₁A).trans he₁) ((card_orderIsoImage f he₂A).trans he₂)
      himg₁ himg₂]
  exact isOrderIsoInvariantOn_canonicalSetoid k I X hAX hBX hAB f he₁ he₂ he₁A he₂A

/-- Order-isomorphism invariance on `X` is equivalent to invariance under the single canonical
order isomorphism `canonicalOrderIsoOfCardEq A B hAB` for each pair `A, B ⊆ X` of equal size. -/
theorem isOrderIsoInvariantOn_iff_canonicalOrderIso {V : Type*} [LinearOrder V] {k : ℕ}
    {S : Setoid {e : Finset V // e.card = k}} {X : Finset V} :
    IsOrderIsoInvariantOn k S X ↔
      ∀ ⦃A B : Finset V⦄, A ⊆ X → B ⊆ X → ∀ (hAB : A.card = B.card),
        ∀ ⦃e₁ e₂ : Finset V⦄ (he₁ : e₁.card = k) (he₂ : e₂.card = k)
          (he₁A : e₁ ⊆ A) (he₂A : e₂ ⊆ A),
          S.r ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ↔
            S.r
              ⟨orderIsoImage (canonicalOrderIsoOfCardEq A B hAB) he₁A,
                (card_orderIsoImage _ he₁A).trans he₁⟩
              ⟨orderIsoImage (canonicalOrderIsoOfCardEq A B hAB) he₂A,
                (card_orderIsoImage _ he₂A).trans he₂⟩ := by
  refine ⟨fun hX A B hAX hBX hAB _ _ he₁ he₂ he₁A he₂A ↦
    hX hAX hBX hAB (canonicalOrderIsoOfCardEq A B hAB) he₁ he₂ he₁A he₂A,
    fun h A B hAX hBX hAB f e₁ e₂ he₁ he₂ he₁A he₂A ↦ ?_⟩
  have hf : f = canonicalOrderIsoOfCardEq A B hAB :=
    orderIso_eq_canonicalOrderIsoOfCardEq hAB f
  subst hf
  exact h hAX hBX hAB he₁ he₂ he₁A he₂A

/-- Transport equivalence for `IsOrderIsoInvariantOn` along an order embedding `g : V' ↪o V`
when `S'` pulls back `S` via `Finset.map g.toEmbedding`. -/
theorem isOrderIsoInvariantOn_map_iff {V V' : Type*} [LinearOrder V] [LinearOrder V'] {k : ℕ}
    {S : Setoid {e : Finset V // e.card = k}}
    {S' : Setoid {e : Finset V' // e.card = k}} (g : V' ↪o V)
    (hS : ∀ e₁ e₂, S'.r e₁ e₂ ↔
      S.r ⟨e₁.1.map g.toEmbedding, (card_map _).trans e₁.2⟩
        ⟨e₂.1.map g.toEmbedding, (card_map _).trans e₂.2⟩)
    {X' : Finset V'} :
    IsOrderIsoInvariantOn k S (X'.map g.toEmbedding) ↔ IsOrderIsoInvariantOn k S' X' := by
  simpa only [isOrderIsoInvariantOn_iff] using canonicalRelOn_map_iff S.r S'.r g hS

/-- Pulling back an order-isomorphism invariant equivalence relation along an order embedding
`g : V' ↪o V`. -/
theorem IsOrderIsoInvariantOn.of_orderEmbedding {V V' : Type*} [LinearOrder V] [LinearOrder V']
    {k : ℕ} {S : Setoid {e : Finset V // e.card = k}} {X : Finset V'}
    (g : V' ↪o V) (hX : IsOrderIsoInvariantOn k S (X.map g.toEmbedding)) :
    IsOrderIsoInvariantOn k
      (S.comap (fun e : {e : Finset V' // e.card = k} ↦
        ⟨e.1.map g.toEmbedding, (card_map _).trans e.2⟩))
      X :=
  (isOrderIsoInvariantOn_map_iff g (fun _ _ ↦ Iff.rfl)).mp hX

/-- The Erdős–Rado canonical-equivalence Ramsey predicate: `V` arrows `n` in arity `k` for
canonical equivalence relations if every equivalence relation on `{e : Finset V // e.card = k}`
admits an `n`-element subset `X : Finset V` on which it is canonical. -/
def IsErdosRadoCanonical (k : ℕ) (V : Type*) [LinearOrder V] (n : ℕ) : Prop :=
  ∀ S : Setoid {e : Finset V // e.card = k},
    ∃ X : Finset V, X.card = n ∧ IsCanonicalEquivOn k S X

/-- Characterization of `IsErdosRadoCanonical`. -/
theorem isErdosRadoCanonical_iff {k : ℕ} {V : Type*} [LinearOrder V] {n : ℕ} :
    IsErdosRadoCanonical k V n ↔
      ∀ S : Setoid {e : Finset V // e.card = k},
        ∃ X : Finset V, X.card = n ∧ IsCanonicalEquivOn k S X := by rfl

/-- The Erdős–Rado canonical Ramsey number `\mathrm{ER}^{(k)}(n)`: the least `N : ℕ` such that
every equivalence relation on the `k`-element subsets of `Fin N` admits an `n`-element subset on
which it is canonical (defaulting to `0` if the set were empty). -/
@[expose]
noncomputable def erdosRadoNumber (k n : ℕ) : ℕ :=
  sInf {N : ℕ | IsErdosRadoCanonical k (Fin N) n}

/-- Upward transfer of `IsErdosRadoCanonical` along an order embedding `f : V' ↪o V`. -/
theorem IsErdosRadoCanonical.of_orderEmbedding {k n : ℕ} {V V' : Type*}
    [LinearOrder V] [LinearOrder V'] (f : V' ↪o V) (h : IsErdosRadoCanonical k V' n) :
    IsErdosRadoCanonical k V n := by
  intro S
  let S' : Setoid {e : Finset V' // e.card = k} :=
    S.comap (fun e : {e : Finset V' // e.card = k} ↦
      ⟨e.1.map f.toEmbedding, (card_map _).trans e.2⟩)
  obtain ⟨X', hXcard, hXcan⟩ := h S'
  exact ⟨X'.map f.toEmbedding, (card_map _).trans hXcard,
    (isCanonicalEquivOn_map_iff f (fun _ _ ↦ Iff.rfl)).mpr hXcan⟩

/-- Monotonicity of `IsErdosRadoCanonical` in the target subset size `n' ≤ n`. -/
theorem IsErdosRadoCanonical.mono_target {k : ℕ} {V : Type*} [LinearOrder V] {n n' : ℕ}
    (h : IsErdosRadoCanonical k V n) (hn : n' ≤ n) : IsErdosRadoCanonical k V n' := by
  intro S
  obtain ⟨X, hXcard, hXcan⟩ := h S
  obtain ⟨Y, hYX, hYcard⟩ := exists_subset_card_eq (hn.trans_eq hXcard.symm)
  exact ⟨Y, hYcard, hXcan.subset hYX⟩

private lemma fin3_orderEmbOfFin_01 (h : ({0, 1} : Finset (Fin 3)).card = 2) (i : Fin 2) :
    ({0, 1} : Finset (Fin 3)).orderEmbOfFin h i = i.castSucc := by
  let f : Fin 2 → Fin 3 := Fin.castSucc
  have hf_mem : ∀ j : Fin 2, f j ∈ ({0, 1} : Finset (Fin 3)) := by
    intro j
    fin_cases j <;> decide
  have hf_mono : StrictMono f := Fin.strictMono_castSucc
  exact (congrFun (orderEmbOfFin_unique h hf_mem hf_mono) i).symm

private lemma fin3_orderEmbOfFin_12 (h : ({1, 2} : Finset (Fin 3)).card = 2) (i : Fin 2) :
    ({1, 2} : Finset (Fin 3)).orderEmbOfFin h i = i.succ := by
  let f : Fin 2 → Fin 3 := Fin.succ
  have hf_mem : ∀ j : Fin 2, f j ∈ ({1, 2} : Finset (Fin 3)) := by
    intro j
    fin_cases j <;> decide
  have hf_mono : StrictMono f := Fin.strictMono_succ
  exact (congrFun (orderEmbOfFin_unique h hf_mem hf_mono) i).symm

/-- `Fin 3` is not Erdős–Rado canonical for `k = 2` and target size `n = 3`. -/
theorem not_isErdosRadoCanonical_fin_three : ¬ IsErdosRadoCanonical 2 (Fin 3) 3 := by
  intro h
  let S : Setoid {e : Finset (Fin 3) // e.card = 2} :=
    Setoid.ker (fun e : {e : Finset (Fin 3) // e.card = 2} ↦ decide (e.1 = {0, 2}))
  obtain ⟨X, hXcard, I, hI⟩ := h S
  have hXuniv : X = Finset.univ := eq_univ_of_card X (by simpa using hXcard)
  subst hXuniv
  have h01 : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
  have h12 : ({1, 2} : Finset (Fin 3)).card = 2 := by decide
  have h02 : ({0, 2} : Finset (Fin 3)).card = 2 := by decide
  have hS01_12 : S.r ⟨{0, 1}, h01⟩ ⟨{1, 2}, h12⟩ := rfl
  have hcan01_12 : (canonicalSetoid 2 I).r ⟨{0, 1}, h01⟩ ⟨{1, 2}, h12⟩ :=
    (hI h01 h12 (subset_univ _) (subset_univ _)).mp hS01_12
  have hIempty : ∀ i : Fin 2, i ∉ I := by
    intro i hi
    have heq := hcan01_12 i hi
    rw [fin3_orderEmbOfFin_01 h01 i, fin3_orderEmbOfFin_12 h12 i] at heq
    fin_cases i <;> simp_all
  have hcan01_02 : (canonicalSetoid 2 I).r ⟨{0, 1}, h01⟩ ⟨{0, 2}, h02⟩ :=
    fun i hi ↦ absurd hi (hIempty i)
  have hS01_02 : S.r ⟨{0, 1}, h01⟩ ⟨{0, 2}, h02⟩ :=
    (hI h01 h02 (subset_univ _) (subset_univ _)).mpr hcan01_02
  have hfalse : decide (({0, 1} : Finset (Fin 3)) = {0, 2}) =
      decide (({0, 2} : Finset (Fin 3)) = {0, 2}) := hS01_02
  exact absurd hfalse (by decide)

end CanonicalEquivAndErdosRado

end PaperLib.Combinatorics.Ramsey
