module

public import Mathlib.GroupTheory.Perm.Fin

/-!
# Canonical Edge-Orderings and Leeb Numbers

Foundational definitions, order-isomorphism transport, signed-permutation canonical edge-orderings,
the Leeb canonization predicate, Leeb numbers, and nontrivial concrete separation witnesses on
`Fin 4`.

## Main declarations

- `Finset.canonicalOrderIsoOfCardEq`, `Finset.orderIso_eq_canonicalOrderIsoOfCardEq`,
  `Finset.orderIso_unique`, `Finset.orderIsoImage`, `Finset.mem_orderIsoImage_iff`,
  `Finset.card_orderIsoImage`, `Finset.orderIsoImage_orderEmbOfFin`: unique order isomorphisms
  between equal-size finite subsets of linear orders and induced transport of `Finset` subsets.
- `Finset.IsCanonicalOrderOn`, `Finset.IsLeebCanonical`, `Finset.leebNumber`: canonical
  edge-orderings on `X : Finset V`, the Leeb canonization arrow predicate, and the Leeb numbers
  `L^{(k)}(n)`.
- `Finset.signedKey`, `Finset.canonicalOrder`,
  `Finset.canonicalOrder_lt_iff_of_orderEmbedding_int`, `Finset.isCanonicalOrderOn_canonicalOrder`,
  `Finset.exists_nontrivial_isCanonicalOrderOn`: signed-permutation canonical edge-orderings on
  `{e : Finset V // e.card = k}` and nontrivial witnesses on `Fin 4`.
-/

public section

namespace Finset

/-! ### 1. Canonical Subset Order-Isomorphisms and `orderIsoImage` -/

section CanonicalOrderIso

variable {V W U : Type*} [LinearOrder V] [LinearOrder W] [LinearOrder U]

/-- The canonical order isomorphism `A ≃o B` between two finite subsets of linear orders of equal
cardinality, defined via `Finset.orderIsoOfFin`. -/
def canonicalOrderIsoOfCardEq (A : Finset V) (B : Finset W) (hAB : A.card = B.card) : A ≃o B :=
  (A.orderIsoOfFin rfl).symm.trans (B.orderIsoOfFin hAB.symm)

/-- Definitional equality for `Finset.canonicalOrderIsoOfCardEq`. -/
lemma canonicalOrderIsoOfCardEq_def (A : Finset V) (B : Finset W) (hAB : A.card = B.card) :
    canonicalOrderIsoOfCardEq A B hAB =
      (A.orderIsoOfFin rfl).symm.trans (B.orderIsoOfFin hAB.symm) := by rfl

/-- Any order isomorphism `f : A ≃o B` sends the `i`-th element of `A` in increasing order to the
`i`-th element of `B` in increasing order. -/
theorem orderIso_apply_orderIsoOfFin {A : Finset V} {B : Finset W} (f : A ≃o B)
    {k : ℕ} (hA : A.card = k) (hB : B.card = k) (i : Fin k) :
    (f (A.orderIsoOfFin hA i) : W) = B.orderEmbOfFin hB i := by
  let emb : Fin k ↪o W :=
    ((A.orderIsoOfFin hA).trans f).toOrderEmbedding.trans (OrderEmbedding.subtype _)
  have hmem : ∀ j : Fin k, emb j ∈ B := fun j ↦ (f (A.orderIsoOfFin hA j)).2
  have heq : emb = B.orderEmbOfFin hB := B.orderEmbOfFin_unique' hB hmem
  exact DFunLike.congr_fun heq i

/-- Every order isomorphism `f : A ≃o B` between equal-size finite subsets of linear orders
coincides with `Finset.canonicalOrderIsoOfCardEq A B hAB`. -/
theorem orderIso_eq_canonicalOrderIsoOfCardEq {A : Finset V} {B : Finset W}
    (hAB : A.card = B.card) (f : A ≃o B) :
    f = canonicalOrderIsoOfCardEq A B hAB := by
  ext a
  let i : Fin A.card := (A.orderIsoOfFin rfl).symm a
  have ha : A.orderIsoOfFin rfl i = a := (A.orderIsoOfFin rfl).apply_symm_apply a
  rw [← ha, canonicalOrderIsoOfCardEq_def, OrderIso.trans_apply, OrderIso.symm_apply_apply,
    coe_orderIsoOfFin_apply]
  exact orderIso_apply_orderIsoOfFin f rfl hAB.symm i

/-- Any two order isomorphisms between the same two finite subsets of linear orders are equal. -/
theorem orderIso_unique {A : Finset V} {B : Finset W} (f g : A ≃o B) : f = g := by
  have hAB : A.card = B.card := by
    simpa [Fintype.card_coe] using Fintype.card_congr f.toEquiv
  exact (orderIso_eq_canonicalOrderIsoOfCardEq hAB f).trans
    (orderIso_eq_canonicalOrderIsoOfCardEq hAB g).symm

/-- The canonical order isomorphism from `A` to `A` is `OrderIso.refl A`. -/
@[simp]
theorem canonicalOrderIsoOfCardEq_self (A : Finset V) :
    canonicalOrderIsoOfCardEq A A rfl = OrderIso.refl A :=
  (orderIso_eq_canonicalOrderIsoOfCardEq rfl (OrderIso.refl A)).symm

/-- Inverting `Finset.canonicalOrderIsoOfCardEq A B hAB` yields
`Finset.canonicalOrderIsoOfCardEq B A hAB.symm`. -/
@[simp]
theorem canonicalOrderIsoOfCardEq_symm (A : Finset V) (B : Finset W) (hAB : A.card = B.card) :
    (canonicalOrderIsoOfCardEq A B hAB).symm = canonicalOrderIsoOfCardEq B A hAB.symm :=
  (orderIso_eq_canonicalOrderIsoOfCardEq hAB.symm _).symm

/-- Composing two canonical order isomorphisms yields the canonical order isomorphism. -/
@[simp]
theorem canonicalOrderIsoOfCardEq_trans (A : Finset V) (B : Finset W) (C : Finset U)
    (hAB : A.card = B.card) (hBC : B.card = C.card) :
    (canonicalOrderIsoOfCardEq A B hAB).trans (canonicalOrderIsoOfCardEq B C hBC) =
      canonicalOrderIsoOfCardEq A C (hAB.trans hBC) :=
  orderIso_eq_canonicalOrderIsoOfCardEq (hAB.trans hBC) _

/-- The image of a subset `e ⊆ A` under an order isomorphism `f : A ≃o B`, formed by mapping
`e.attach` through the injective embedding `x ↦ (f ⟨x.1, he x.2⟩).1`. -/
def orderIsoImage {A : Finset V} {B : Finset W} (f : A ≃o B) {e : Finset V} (he : e ⊆ A) :
    Finset W :=
  e.attach.map
    ⟨fun x : {y // y ∈ e} ↦ (f ⟨x.1, he x.2⟩).1, fun _ _ hxy ↦
      Subtype.ext (congrArg (Subtype.val : A → V) (f.injective (Subtype.ext hxy)))⟩

/-- Definitional unfolding of `Finset.orderIsoImage`. -/
lemma orderIsoImage_def {A : Finset V} {B : Finset W} (f : A ≃o B) {e : Finset V} (he : e ⊆ A) :
    orderIsoImage f he =
      e.attach.map
        ⟨fun x : {y // y ∈ e} ↦ (f ⟨x.1, he x.2⟩).1, fun _ _ hxy ↦
          Subtype.ext (congrArg (Subtype.val : A → V) (f.injective (Subtype.ext hxy)))⟩ := by rfl

/-- Membership characterization for `Finset.orderIsoImage`: `y` lies in `orderIsoImage f he` if
and only if `y ∈ B` and `f.symm ⟨y, hy⟩` lies in `e`. -/
@[simp, grind =]
theorem mem_orderIsoImage_iff {A : Finset V} {B : Finset W} (f : A ≃o B)
    {e : Finset V} (he : e ⊆ A) {y : W} :
    y ∈ orderIsoImage f he ↔ ∃ hy : y ∈ B, (f.symm ⟨y, hy⟩).1 ∈ e := by
  simp only [orderIsoImage_def, mem_map, mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨x, hx, hxy⟩
    have hy : y ∈ B := hxy ▸ (f ⟨x, he hx⟩).2
    refine ⟨hy, ?_⟩
    have hfx : f ⟨x, he hx⟩ = ⟨y, hy⟩ := Subtype.ext hxy
    have hsymm : (f.symm ⟨y, hy⟩).1 = x := by
      simpa using congrArg Subtype.val (congrArg f.symm hfx.symm)
    rwa [hsymm]
  · rintro ⟨hy, hmem⟩
    refine ⟨(f.symm ⟨y, hy⟩).1, hmem, ?_⟩
    change (f ⟨(f.symm ⟨y, hy⟩).1, he hmem⟩).1 = y
    have hcoe : (⟨(f.symm ⟨y, hy⟩).1, he hmem⟩ : A) = f.symm ⟨y, hy⟩ := Subtype.eta _ _
    rw [hcoe, f.apply_symm_apply]

/-- Existential membership characterization for `Finset.orderIsoImage`. -/
theorem mem_orderIsoImage_exists_iff {A : Finset V} {B : Finset W} (f : A ≃o B)
    {e : Finset V} (he : e ⊆ A) {y : W} :
    y ∈ orderIsoImage f he ↔ ∃ x, ∃ hx : x ∈ e, (f ⟨x, he hx⟩).1 = y := by
  simp only [orderIsoImage_def, mem_map, mem_attach, true_and, Subtype.exists]
  rfl

/-- `Finset.orderIsoImage` preserves cardinality. -/
@[simp, grind =]
theorem card_orderIsoImage {A : Finset V} {B : Finset W} (f : A ≃o B)
    {e : Finset V} (he : e ⊆ A) :
    (orderIsoImage f he).card = e.card := by
  simp [orderIsoImage_def]

/-- `Finset.orderIsoImage f he` is a subset of the codomain `B`. -/
theorem orderIsoImage_subset {A : Finset V} {B : Finset W} (f : A ≃o B)
    {e : Finset V} (he : e ⊆ A) :
    orderIsoImage f he ⊆ B := by
  intro y hy
  exact ((mem_orderIsoImage_iff f he).mp hy).1

/-- Transporting along the identity order isomorphism `OrderIso.refl A` leaves `e ⊆ A` unchanged. -/
@[simp]
theorem orderIsoImage_refl {A : Finset V} {e : Finset V} (he : e ⊆ A) :
    orderIsoImage (OrderIso.refl A) he = e := by
  ext x
  simp only [mem_orderIsoImage_iff, OrderIso.symm_refl, OrderIso.refl_apply]
  exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨he hx, hx⟩⟩

/-- `Finset.orderIsoImage` is functorial with respect to composition of order isomorphisms. -/
theorem orderIsoImage_trans {A : Finset V} {B : Finset W} {C : Finset U}
    (f : A ≃o B) (g : B ≃o C) {e : Finset V} (he : e ⊆ A) :
    orderIsoImage (f.trans g) he = orderIsoImage g (orderIsoImage_subset f he) := by
  ext z
  simp only [mem_orderIsoImage_iff, OrderIso.symm_trans_apply]
  constructor
  · rintro ⟨hz, hmem⟩
    exact ⟨hz, (g.symm ⟨z, hz⟩).2, hmem⟩
  · rintro ⟨hz, _, hmem⟩
    exact ⟨hz, hmem⟩

/-- Applying `orderIsoImage f.symm` after `orderIsoImage f` recovers `e`. -/
@[simp]
theorem orderIsoImage_symm_orderIsoImage {A : Finset V} {B : Finset W} (f : A ≃o B)
    {e : Finset V} (he : e ⊆ A) :
    orderIsoImage f.symm (orderIsoImage_subset f he) = e := by
  rw [← orderIsoImage_trans, OrderIso.self_trans_symm, orderIsoImage_refl]

/-- Applying `orderIsoImage f` after `orderIsoImage f.symm` recovers `e`. -/
@[simp]
theorem orderIsoImage_orderIsoImage_symm {A : Finset V} {B : Finset W} (f : A ≃o B)
    {e : Finset W} (he : e ⊆ B) :
    orderIsoImage f (orderIsoImage_subset f.symm he) = e := by
  rw [← orderIsoImage_trans, OrderIso.symm_trans_self, orderIsoImage_refl]

/-- `Finset.orderIsoImage` commutes with `Finset.orderEmbOfFin` on the elements of `e`. -/
theorem orderIsoImage_orderEmbOfFin {A : Finset V} {B : Finset W} (f : A ≃o B)
    {e : Finset V} (he : e ⊆ A) {k : ℕ} (hk : e.card = k)
    {hk' : (orderIsoImage f he).card = k} (i : Fin k) :
    (orderIsoImage f he).orderEmbOfFin hk' i =
      (f ⟨e.orderEmbOfFin hk i, he (e.orderEmbOfFin_mem hk i)⟩).1 := by
  let g : Fin k → W := fun j ↦ (f ⟨e.orderEmbOfFin hk j, he (e.orderEmbOfFin_mem hk j)⟩).1
  have hg_mem : ∀ j : Fin k, g j ∈ orderIsoImage f he := by
    intro j
    rw [mem_orderIsoImage_exists_iff]
    exact ⟨e.orderEmbOfFin hk j, e.orderEmbOfFin_mem hk j, rfl⟩
  have hg_mono : StrictMono g := by
    intro j₁ j₂ hj
    have hsub :
        (⟨e.orderEmbOfFin hk j₁, he (e.orderEmbOfFin_mem hk j₁)⟩ : A) <
          ⟨e.orderEmbOfFin hk j₂, he (e.orderEmbOfFin_mem hk j₂)⟩ :=
      (e.orderEmbOfFin hk).strictMono hj
    exact f.strictMono hsub
  exact (congrFun (orderEmbOfFin_unique hk' hg_mem hg_mono) i).symm

end CanonicalOrderIso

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

end MapOrderIsoHelpers

/-! ### 2. Canonical Edge-Orderings and Leeb Numbers -/

section CanonicalOrderAndLeeb

/-- A linear order `ord` on `{e : Finset V // e.card = k}` is *canonical on `X : Finset V`* if
for all equal-size subsets `A, B ⊆ X`, every order isomorphism `f : A ≃o B` induces an
order-preserving correspondence between `k`-element subsets of `A` and their `orderIsoImage`s in
`B`. -/
def IsCanonicalOrderOn {V : Type*} [LinearOrder V] (k : ℕ)
    (ord : LinearOrder {e : Finset V // e.card = k}) (X : Finset V) : Prop :=
  ∀ ⦃A B : Finset V⦄, A ⊆ X → B ⊆ X → A.card = B.card → ∀ (f : A ≃o B),
    ∀ ⦃e₁ e₂ : Finset V⦄ (he₁ : e₁.card = k) (he₂ : e₂.card = k)
      (he₁A : e₁ ⊆ A) (he₂A : e₂ ⊆ A),
      ord.lt ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ↔
        ord.lt ⟨orderIsoImage f he₁A, (card_orderIsoImage f he₁A).trans he₁⟩
          ⟨orderIsoImage f he₂A, (card_orderIsoImage f he₂A).trans he₂⟩

/-- Definitional equality for `Finset.IsCanonicalOrderOn`. -/
lemma isCanonicalOrderOn_def {V : Type*} [LinearOrder V] (k : ℕ)
    (ord : LinearOrder {e : Finset V // e.card = k}) (X : Finset V) :
    IsCanonicalOrderOn k ord X =
      (∀ ⦃A B : Finset V⦄, A ⊆ X → B ⊆ X → A.card = B.card → ∀ (f : A ≃o B),
        ∀ ⦃e₁ e₂ : Finset V⦄ (he₁ : e₁.card = k) (he₂ : e₂.card = k)
          (he₁A : e₁ ⊆ A) (he₂A : e₂ ⊆ A),
          ord.lt ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ↔
            ord.lt ⟨orderIsoImage f he₁A, (card_orderIsoImage f he₁A).trans he₁⟩
              ⟨orderIsoImage f he₂A, (card_orderIsoImage f he₂A).trans he₂⟩) := by rfl

/-- Characterization of `Finset.IsCanonicalOrderOn`. -/
@[simp, grind =]
theorem isCanonicalOrderOn_iff {V : Type*} [LinearOrder V] {k : ℕ}
    {ord : LinearOrder {e : Finset V // e.card = k}} {X : Finset V} :
    IsCanonicalOrderOn k ord X ↔
      ∀ ⦃A B : Finset V⦄, A ⊆ X → B ⊆ X → A.card = B.card → ∀ (f : A ≃o B),
        ∀ ⦃e₁ e₂ : Finset V⦄ (he₁ : e₁.card = k) (he₂ : e₂.card = k)
          (he₁A : e₁ ⊆ A) (he₂A : e₂ ⊆ A),
          ord.lt ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ↔
            ord.lt ⟨orderIsoImage f he₁A, (card_orderIsoImage f he₁A).trans he₁⟩
              ⟨orderIsoImage f he₂A, (card_orderIsoImage f he₂A).trans he₂⟩ := by rfl

/-- Downward subset closure of `Finset.IsCanonicalOrderOn`. -/
theorem IsCanonicalOrderOn.subset {V : Type*} [LinearOrder V] {k : ℕ}
    {ord : LinearOrder {e : Finset V // e.card = k}} {X Y : Finset V}
    (hX : IsCanonicalOrderOn k ord X) (hYX : Y ⊆ X) :
    IsCanonicalOrderOn k ord Y :=
  fun _ _ hAY hBY hAB f _ _ he₁ he₂ he₁A he₂A ↦
    hX (hAY.trans hYX) (hBY.trans hYX) hAB f he₁ he₂ he₁A he₂A

/-- Any edge-ordering is vacuously canonical on a subset `X` of cardinality at most `k`. -/
theorem isCanonicalOrderOn_of_card_le {V : Type*} [LinearOrder V] {k : ℕ}
    (ord : LinearOrder {e : Finset V // e.card = k}) {X : Finset V} (hXk : X.card ≤ k) :
    IsCanonicalOrderOn k ord X := by
  intro A B hAX _ _ _ e₁ e₂ he₁ he₂ he₁A he₂A
  have hA : A.card ≤ k := (card_le_card hAX).trans hXk
  have heq₁ : e₁ = A := eq_of_subset_of_card_le he₁A (he₁.symm ▸ hA)
  have heq₂ : e₂ = A := eq_of_subset_of_card_le he₂A (he₂.symm ▸ hA)
  subst heq₁ heq₂
  exact iff_of_false (@lt_irrefl _ ord.toPreorder _) (@lt_irrefl _ ord.toPreorder _)

/-- Any edge-ordering is canonical on `∅`. -/
theorem isCanonicalOrderOn_empty {V : Type*} [LinearOrder V] {k : ℕ}
    (ord : LinearOrder {e : Finset V // e.card = k}) :
    IsCanonicalOrderOn k ord ∅ :=
  isCanonicalOrderOn_of_card_le ord (by simp)

/-- Canonicity on `X` is equivalent to invariance under the single canonical order isomorphism
`Finset.canonicalOrderIsoOfCardEq A B hAB` for each pair `A, B ⊆ X` of equal size. -/
theorem isCanonicalOrderOn_iff_canonicalOrderIso {V : Type*} [LinearOrder V] {k : ℕ}
    {ord : LinearOrder {e : Finset V // e.card = k}} {X : Finset V} :
    IsCanonicalOrderOn k ord X ↔
      ∀ ⦃A B : Finset V⦄, A ⊆ X → B ⊆ X → ∀ (hAB : A.card = B.card),
        ∀ ⦃e₁ e₂ : Finset V⦄ (he₁ : e₁.card = k) (he₂ : e₂.card = k)
          (he₁A : e₁ ⊆ A) (he₂A : e₂ ⊆ A),
          ord.lt ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ↔
            ord.lt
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

/-- A canonical ordering also preserves non-strict `≤` comparisons under every subset order
isomorphism `f : A ≃o B`. -/
theorem IsCanonicalOrderOn.le_iff {V : Type*} [LinearOrder V] {k : ℕ}
    {ord : LinearOrder {e : Finset V // e.card = k}} {X : Finset V}
    (hX : IsCanonicalOrderOn k ord X) {A B : Finset V} (hAX : A ⊆ X) (hBX : B ⊆ X)
    (hAB : A.card = B.card) (f : A ≃o B) {e₁ e₂ : Finset V}
    (he₁ : e₁.card = k) (he₂ : e₂.card = k) (he₁A : e₁ ⊆ A) (he₂A : e₂ ⊆ A) :
    ord.le ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ↔
      ord.le ⟨orderIsoImage f he₁A, (card_orderIsoImage f he₁A).trans he₁⟩
        ⟨orderIsoImage f he₂A, (card_orderIsoImage f he₂A).trans he₂⟩ := by
  rw [@le_iff_lt_or_eq _ ord.toPartialOrder, @le_iff_lt_or_eq _ ord.toPartialOrder,
    hX hAX hBX hAB f he₁ he₂ he₁A he₂A]
  refine or_congr_right ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · cases h
    rfl
  · have hval : orderIsoImage f he₁A = orderIsoImage f he₂A := congrArg Subtype.val h
    have heq : e₁ = e₂ := by
      have h1 := orderIsoImage_symm_orderIsoImage f he₁A
      have h2 := orderIsoImage_symm_orderIsoImage f he₂A
      have hsymm : orderIsoImage f.symm (orderIsoImage_subset f he₁A) =
          orderIsoImage f.symm (orderIsoImage_subset f he₂A) := by
        congr 1
      rwa [h1, h2] at hsymm
    exact Subtype.ext heq

/-- Reversing a linear order `ord` on `{e : Finset V // e.card = k}` preserves canonicity on
every subset `X : Finset V`. -/
theorem isCanonicalOrderOn_dual_iff {V : Type*} [LinearOrder V] {k : ℕ}
    {ord : LinearOrder {e : Finset V // e.card = k}} {X : Finset V} :
    IsCanonicalOrderOn k
        (@LinearOrder.lift' _ _ (@OrderDual.instLinearOrder _ ord)
          OrderDual.toDual OrderDual.toDual.injective) X ↔
      IsCanonicalOrderOn k ord X := by
  constructor
  · intro h A B hAX hBX hAB f e₁ e₂ he₁ he₂ he₁A he₂A
    exact h hAX hBX hAB f he₂ he₁ he₂A he₁A
  · intro h A B hAX hBX hAB f e₁ e₂ he₁ he₂ he₁A he₂A
    exact h hAX hBX hAB f he₂ he₁ he₂A he₁A

/-- Transport equivalence for `Finset.IsCanonicalOrderOn` along an order embedding
`g : V' ↪o V` when `ord'` pulls back `ord` via `Finset.map g.toEmbedding`. -/
theorem isCanonicalOrderOn_map_iff {V V' : Type*} [LinearOrder V] [LinearOrder V'] {k : ℕ}
    {ord : LinearOrder {e : Finset V // e.card = k}}
    {ord' : LinearOrder {e : Finset V' // e.card = k}} (g : V' ↪o V)
    (hord : ∀ e₁ e₂, ord'.lt e₁ e₂ ↔
      ord.lt ⟨e₁.1.map g.toEmbedding, (card_map _).trans e₁.2⟩
        ⟨e₂.1.map g.toEmbedding, (card_map _).trans e₂.2⟩)
    {X' : Finset V'} :
    IsCanonicalOrderOn k ord (X'.map g.toEmbedding) ↔ IsCanonicalOrderOn k ord' X' := by
  simpa only [isCanonicalOrderOn_iff] using canonicalRelOn_map_iff ord.lt ord'.lt g hord

/-- Pulling back a canonical edge-ordering along an order embedding `g : V' ↪o V`. -/
theorem IsCanonicalOrderOn.of_orderEmbedding {V V' : Type*} [LinearOrder V] [LinearOrder V']
    {k : ℕ} {ord : LinearOrder {e : Finset V // e.card = k}} {X : Finset V'}
    (g : V' ↪o V) (hX : IsCanonicalOrderOn k ord (X.map g.toEmbedding)) :
    IsCanonicalOrderOn k
      (@LinearOrder.lift' _ _ ord
        (fun e : {e : Finset V' // e.card = k} ↦
          ⟨e.1.map g.toEmbedding, (card_map _).trans e.2⟩)
        (fun _ _ h ↦ Subtype.ext ((map_injective g.toEmbedding) (congrArg Subtype.val h))))
      X :=
  (isCanonicalOrderOn_map_iff g (fun _ _ ↦ Iff.rfl)).mp hX

/-- The Leeb canonical-ordering Ramsey predicate: `V` arrows `n` in arity `k` for canonical
edge-orderings if every linear order on `{e : Finset V // e.card = k}` admits an `n`-element
subset `X : Finset V` on which the ordering is canonical. -/
def IsLeebCanonical (k : ℕ) (V : Type*) [LinearOrder V] (n : ℕ) : Prop :=
  ∀ ord : LinearOrder {e : Finset V // e.card = k},
    ∃ X : Finset V, X.card = n ∧ IsCanonicalOrderOn k ord X

/-- Definitional equality for `Finset.IsLeebCanonical`. -/
lemma isLeebCanonical_def (k : ℕ) (V : Type*) [LinearOrder V] (n : ℕ) :
    IsLeebCanonical k V n =
      (∀ ord : LinearOrder {e : Finset V // e.card = k},
        ∃ X : Finset V, X.card = n ∧ IsCanonicalOrderOn k ord X) := by rfl

/-- Characterization of `Finset.IsLeebCanonical`. -/
@[simp, grind =]
theorem isLeebCanonical_iff {k : ℕ} {V : Type*} [LinearOrder V] {n : ℕ} :
    IsLeebCanonical k V n ↔
      ∀ ord : LinearOrder {e : Finset V // e.card = k},
        ∃ X : Finset V, X.card = n ∧ IsCanonicalOrderOn k ord X := by rfl

/-- The Leeb number `L^{(k)}(n)`: the least `N : ℕ` such that every linear order on the
`k`-element subsets of `Fin N` admits a canonical `n`-element subset (defaulting to `0` if the
set were empty). -/
noncomputable def leebNumber (k n : ℕ) : ℕ :=
  sInf {N : ℕ | IsLeebCanonical k (Fin N) n}

/-- Definitional equality for `Finset.leebNumber`. -/
lemma leebNumber_def (k n : ℕ) :
    leebNumber k n = sInf {N : ℕ | IsLeebCanonical k (Fin N) n} := by rfl

/-- Any witnessing `N` for `Finset.IsLeebCanonical k (Fin N) n` bounds `leebNumber k n` above. -/
theorem leebNumber_le_of_isLeebCanonical {k n N : ℕ} (h : IsLeebCanonical k (Fin N) n) :
    leebNumber k n ≤ N :=
  Nat.sInf_le h

/-- Upward transfer of `Finset.IsLeebCanonical` along an order embedding `f : V' ↪o V`. -/
theorem IsLeebCanonical.of_orderEmbedding {k n : ℕ} {V V' : Type*}
    [LinearOrder V] [LinearOrder V'] (f : V' ↪o V) (h : IsLeebCanonical k V' n) :
    IsLeebCanonical k V n := by
  intro ord
  let ord' : LinearOrder {e : Finset V' // e.card = k} :=
    @LinearOrder.lift' _ _ ord
      (fun e : {e : Finset V' // e.card = k} ↦
        ⟨e.1.map f.toEmbedding, (card_map _).trans e.2⟩)
      (fun _ _ h ↦ Subtype.ext ((map_injective f.toEmbedding) (congrArg Subtype.val h)))
  obtain ⟨X', hXcard, hXcan⟩ := h ord'
  exact ⟨X'.map f.toEmbedding, (card_map _).trans hXcard,
    (isCanonicalOrderOn_map_iff f (fun _ _ ↦ Iff.rfl)).mpr hXcan⟩

/-- Monotonicity of `Finset.IsLeebCanonical` in the target subset size `n' ≤ n`. -/
theorem IsLeebCanonical.mono_target {k : ℕ} {V : Type*} [LinearOrder V] {n n' : ℕ}
    (h : IsLeebCanonical k V n) (hn : n' ≤ n) : IsLeebCanonical k V n' := by
  intro ord
  obtain ⟨X, hXcard, hXcan⟩ := h ord
  obtain ⟨Y, hYX, hYcard⟩ := exists_subset_card_eq (hn.trans_eq hXcard.symm)
  exact ⟨Y, hYcard, hXcan.subset hYX⟩

end CanonicalOrderAndLeeb

/-! ### 3. Signed-Permutation Associated Canonical Orderings -/

section SignedPermutationCanonical

/-- The lexicographic key on `Lex (Fin k → V ⊕ₗ Vᵒᵈ)` associated with a sign vector
`ε : Fin k → ℤˣ` and a permutation `σ : Equiv.Perm (Fin k)`. Coordinates with `ε (σ i) = 1`
map into the left summand with the original order, while those with `ε (σ i) = -1` map into the
right summand with the dual order. -/
def signedKey {V : Type*} [LinearOrder V] (k : ℕ) (ε : Fin k → ℤˣ)
    (σ : Equiv.Perm (Fin k)) (e : {e : Finset V // e.card = k}) :
    Lex (Fin k → V ⊕ₗ Vᵒᵈ) :=
  toLex fun i ↦
    if ε (σ i) = 1 then
      toLex (Sum.inl (e.1.orderEmbOfFin e.2 (σ i)))
    else
      toLex (Sum.inr (OrderDual.toDual (e.1.orderEmbOfFin e.2 (σ i))))

/-- Definitional equality for `Finset.signedKey`. -/
lemma signedKey_def {V : Type*} [LinearOrder V] (k : ℕ) (ε : Fin k → ℤˣ)
    (σ : Equiv.Perm (Fin k)) (e : {e : Finset V // e.card = k}) :
    signedKey k ε σ e = toLex fun i ↦
      if ε (σ i) = 1 then
        toLex (Sum.inl (e.1.orderEmbOfFin e.2 (σ i)))
      else
        toLex (Sum.inr (OrderDual.toDual (e.1.orderEmbOfFin e.2 (σ i)))) := by rfl

/-- Evaluation of `Finset.signedKey` at coordinate `i : Fin k`. -/
@[simp, grind =]
theorem signedKey_apply {V : Type*} [LinearOrder V] {k : ℕ} {ε : Fin k → ℤˣ}
    {σ : Equiv.Perm (Fin k)} {e : {e : Finset V // e.card = k}} (i : Fin k) :
    signedKey k ε σ e i =
      if ε (σ i) = 1 then
        toLex (Sum.inl (e.1.orderEmbOfFin e.2 (σ i)))
      else
        toLex (Sum.inr (OrderDual.toDual (e.1.orderEmbOfFin e.2 (σ i)))) := by rfl

/-- `Finset.signedKey k ε σ` is injective on `{e : Finset V // e.card = k}`. -/
theorem injective_signedKey {V : Type*} [LinearOrder V] (k : ℕ) (ε : Fin k → ℤˣ)
    (σ : Equiv.Perm (Fin k)) : Function.Injective (signedKey (V := V) k ε σ) := by
  intro e₁ e₂ h
  have hcoord : ∀ j : Fin k, e₁.1.orderEmbOfFin e₁.2 j = e₂.1.orderEmbOfFin e₂.2 j := by
    intro j
    have hi : signedKey k ε σ e₁ (σ.symm j) = signedKey k ε σ e₂ (σ.symm j) := by
      rw [h]
    simp only [signedKey_apply, Equiv.apply_symm_apply] at hi
    split_ifs at hi with hε
    · simpa [toLex_inj] using hi
    · simpa using hi
  apply Subtype.ext
  rw [← image_orderEmbOfFin_univ e₁.1 e₁.2, ← image_orderEmbOfFin_univ e₂.1 e₂.2]
  congr 1
  exact funext hcoord

/-- The canonical linear order on `{e : Finset V // e.card = k}` associated with `(ε, σ)`. -/
@[instance_reducible]
noncomputable def canonicalOrder {V : Type*} [LinearOrder V] (k : ℕ) (ε : Fin k → ℤˣ)
    (σ : Equiv.Perm (Fin k)) : LinearOrder {e : Finset V // e.card = k} :=
  LinearOrder.lift' (signedKey k ε σ) (injective_signedKey k ε σ)

/-- Definitional equality for `Finset.canonicalOrder`. -/
lemma canonicalOrder_def {V : Type*} [LinearOrder V] (k : ℕ) (ε : Fin k → ℤˣ)
    (σ : Equiv.Perm (Fin k)) :
    canonicalOrder (V := V) k ε σ =
      LinearOrder.lift' (signedKey k ε σ) (injective_signedKey k ε σ) := by rfl

/-- Strict-order characterization of `Finset.canonicalOrder`. -/
@[simp]
theorem canonicalOrder_lt_iff {V : Type*} [LinearOrder V] {k : ℕ} {ε : Fin k → ℤˣ}
    {σ : Equiv.Perm (Fin k)} {e₁ e₂ : {e : Finset V // e.card = k}} :
    (canonicalOrder k ε σ).lt e₁ e₂ ↔ signedKey k ε σ e₁ < signedKey k ε σ e₂ := by rfl

/-- Non-strict order characterization of `Finset.canonicalOrder`. -/
@[simp]
theorem canonicalOrder_le_iff {V : Type*} [LinearOrder V] {k : ℕ} {ε : Fin k → ℤˣ}
    {σ : Equiv.Perm (Fin k)} {e₁ e₂ : {e : Finset V // e.card = k}} :
    (canonicalOrder k ε σ).le e₁ e₂ ↔ signedKey k ε σ e₁ ≤ signedKey k ε σ e₂ := by rfl

private lemma signedKey_coord_eq_iff {V : Type*} [LinearOrder V] {k : ℕ}
    {ε : Fin k → ℤˣ} {σ : Equiv.Perm (Fin k)} {e₁ e₂ : {e : Finset V // e.card = k}}
    (j : Fin k) :
    signedKey k ε σ e₁ j = signedKey k ε σ e₂ j ↔
      e₁.1.orderEmbOfFin e₁.2 (σ j) = e₂.1.orderEmbOfFin e₂.2 (σ j) := by
  simp only [signedKey_apply]
  split_ifs <;> simp

/-- Along any order embedding `f : V ↪o ℤ`, `Finset.canonicalOrder k ε σ` agrees with the
lexicographic order on the signed `ℤ`-tuples
`fun i ↦ (ε (σ i) : ℤ) * f (e.1.orderEmbOfFin e.2 (σ i))`. -/
theorem canonicalOrder_lt_iff_of_orderEmbedding_int {V : Type*} [LinearOrder V]
    (f : V ↪o ℤ) {k : ℕ} {ε : Fin k → ℤˣ} {σ : Equiv.Perm (Fin k)}
    {e₁ e₂ : {e : Finset V // e.card = k}} :
    (canonicalOrder k ε σ).lt e₁ e₂ ↔
      toLex (fun i ↦ (ε (σ i) : ℤ) * f (e₁.1.orderEmbOfFin e₁.2 (σ i))) <
        toLex (fun i ↦ (ε (σ i) : ℤ) * f (e₂.1.orderEmbOfFin e₂.2 (σ i))) := by
  rw [canonicalOrder_lt_iff]
  change (∃ i, (∀ j < i, signedKey k ε σ e₁ j = signedKey k ε σ e₂ j) ∧
      signedKey k ε σ e₁ i < signedKey k ε σ e₂ i) ↔
    ∃ i, (∀ j < i,
      (ε (σ j) : ℤ) * f (e₁.1.orderEmbOfFin e₁.2 (σ j)) =
        (ε (σ j) : ℤ) * f (e₂.1.orderEmbOfFin e₂.2 (σ j))) ∧
      (ε (σ i) : ℤ) * f (e₁.1.orderEmbOfFin e₁.2 (σ i)) <
        (ε (σ i) : ℤ) * f (e₂.1.orderEmbOfFin e₂.2 (σ i))
  refine exists_congr fun i ↦ and_congr ?_ ?_
  · refine forall₂_congr fun j _ ↦ ?_
    rw [signedKey_coord_eq_iff]
    constructor
    · intro h
      rw [h]
    · intro h
      rcases Int.units_eq_one_or (ε (σ j)) with h1 | h1 <;> simpa [h1] using h
  · simp only [signedKey_apply]
    rcases Int.units_eq_one_or (ε (σ i)) with h1 | h1
    · simp only [h1, Units.val_one, one_mul, ↓reduceIte, Sum.Lex.inl_lt_inl_iff, f.lt_iff_lt]
    · have hne : (-1 : ℤˣ) ≠ 1 := by decide
      rw [h1]
      simp only [hne, ↓reduceIte, Units.val_neg, Units.val_one, neg_mul, one_mul,
        Sum.Lex.inr_lt_inr_iff, OrderDual.toDual_lt_toDual, neg_lt_neg_iff, f.lt_iff_lt]

/-- Every signed-permutation ordering `Finset.canonicalOrder k ε σ` is canonical on every finite
subset `X : Finset V`. -/
theorem isCanonicalOrderOn_canonicalOrder {V : Type*} [LinearOrder V] (k : ℕ)
    (ε : Fin k → ℤˣ) (σ : Equiv.Perm (Fin k)) (X : Finset V) :
    IsCanonicalOrderOn k (canonicalOrder k ε σ) X := by
  intro A B _ _ _ f e₁ e₂ he₁ he₂ he₁A he₂A
  simp only [canonicalOrder_lt_iff]
  change (∃ i, (∀ j < i, signedKey k ε σ ⟨e₁, he₁⟩ j = signedKey k ε σ ⟨e₂, he₂⟩ j) ∧
      signedKey k ε σ ⟨e₁, he₁⟩ i < signedKey k ε σ ⟨e₂, he₂⟩ i) ↔
    ∃ i, (∀ j < i,
      signedKey k ε σ ⟨orderIsoImage f he₁A, (card_orderIsoImage f he₁A).trans he₁⟩ j =
        signedKey k ε σ ⟨orderIsoImage f he₂A, (card_orderIsoImage f he₂A).trans he₂⟩ j) ∧
      signedKey k ε σ ⟨orderIsoImage f he₁A, (card_orderIsoImage f he₁A).trans he₁⟩ i <
        signedKey k ε σ ⟨orderIsoImage f he₂A, (card_orderIsoImage f he₂A).trans he₂⟩ i
  refine exists_congr fun i ↦ and_congr ?_ ?_
  · refine forall₂_congr fun j _ ↦ ?_
    rw [signedKey_coord_eq_iff, signedKey_coord_eq_iff,
      orderIsoImage_orderEmbOfFin f he₁A he₁ (σ j),
      orderIsoImage_orderEmbOfFin f he₂A he₂ (σ j)]
    constructor
    · intro h
      have hsub :
          (⟨e₁.orderEmbOfFin he₁ (σ j), he₁A (e₁.orderEmbOfFin_mem he₁ (σ j))⟩ : A) =
            ⟨e₂.orderEmbOfFin he₂ (σ j), he₂A (e₂.orderEmbOfFin_mem he₂ (σ j))⟩ :=
        Subtype.ext h
      exact congrArg Subtype.val (congrArg f hsub)
    · intro h
      exact congrArg Subtype.val (f.injective (Subtype.ext h))
  · simp only [signedKey_apply,
      orderIsoImage_orderEmbOfFin f he₁A he₁ (σ i),
      orderIsoImage_orderEmbOfFin f he₂A he₂ (σ i)]
    split_ifs
    · simp only [Sum.Lex.inl_lt_inl_iff]
      exact (f.lt_iff_lt
        (x := ⟨e₁.orderEmbOfFin he₁ (σ i), he₁A (e₁.orderEmbOfFin_mem he₁ (σ i))⟩)
        (y := ⟨e₂.orderEmbOfFin he₂ (σ i), he₂A (e₂.orderEmbOfFin_mem he₂ (σ i))⟩)).symm
    · simp only [Sum.Lex.inr_lt_inr_iff, OrderDual.toDual_lt_toDual]
      exact (f.lt_iff_lt
        (x := ⟨e₂.orderEmbOfFin he₂ (σ i), he₂A (e₂.orderEmbOfFin_mem he₂ (σ i))⟩)
        (y := ⟨e₁.orderEmbOfFin he₁ (σ i), he₁A (e₁.orderEmbOfFin_mem he₁ (σ i))⟩)).symm

private def witnessPairList : List (Finset (Fin 4)) :=
  [{0, 1}, {0, 2}, {1, 3}, {1, 2}, {0, 3}, {2, 3}]

private lemma mem_witnessPairList (e : {e : Finset (Fin 4) // e.card = 2}) :
    e.1 ∈ witnessPairList := by
  obtain ⟨a, b, hab, he⟩ := card_eq_two.mp e.2
  rw [he]
  fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | exact (by decide)

private def witnessOrderRank (e : {e : Finset (Fin 4) // e.card = 2}) : ℕ :=
  witnessPairList.idxOf e.1

private lemma injective_witnessOrderRank : Function.Injective witnessOrderRank := by
  intro e₁ e₂ h
  have h₁ : witnessPairList[witnessOrderRank e₁]'(List.idxOf_lt_length_iff.mpr
      (mem_witnessPairList e₁)) = e₁.1 :=
    List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (mem_witnessPairList e₁))
  have h₂ : witnessPairList[witnessOrderRank e₂]'(List.idxOf_lt_length_iff.mpr
      (mem_witnessPairList e₂)) = e₂.1 :=
    List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (mem_witnessPairList e₂))
  apply Subtype.ext
  rw [← h₁, ← h₂]
  congr 1

private def witnessShiftOrderIso :
    ({0, 1, 2} : Finset (Fin 4)) ≃o ({1, 2, 3} : Finset (Fin 4)) where
  toFun x := ⟨x.1 + 1, by
    have hx := x.2
    fin_cases x <;> simp_all⟩
  invFun y := ⟨y.1 - 1, by
    have hy := y.2
    fin_cases y <;> simp_all⟩
  left_inv x := by
    apply Subtype.ext
    have hx := x.2
    fin_cases x <;> simp_all
  right_inv y := by
    apply Subtype.ext
    have hy := y.2
    fin_cases y <;> simp_all
  map_rel_iff' {x y} := by
    have hx := x.2
    have hy := y.2
    fin_cases x <;> fin_cases y <;> simp_all

private lemma orderIsoImage_witnessShift_01 :
    orderIsoImage witnessShiftOrderIso (by decide : ({0, 1} : Finset (Fin 4)) ⊆ {0, 1, 2}) =
      ({1, 2} : Finset (Fin 4)) := by
  ext y
  rw [mem_orderIsoImage_exists_iff]
  fin_cases y <;> decide

private lemma orderIsoImage_witnessShift_02 :
    orderIsoImage witnessShiftOrderIso (by decide : ({0, 2} : Finset (Fin 4)) ⊆ {0, 1, 2}) =
      ({1, 3} : Finset (Fin 4)) := by
  ext y
  rw [mem_orderIsoImage_exists_iff]
  fin_cases y <;> decide

/-- Positive and negative witnesses for `Finset.IsCanonicalOrderOn` on the nontrivial type `Fin 4`
at arity `k = 2`. -/
theorem exists_nontrivial_isCanonicalOrderOn :
    Nontrivial (Fin 4) ∧
      (∃ ord : LinearOrder {e : Finset (Fin 4) // e.card = 2},
        IsCanonicalOrderOn 2 ord Finset.univ) ∧
      (∃ ord : LinearOrder {e : Finset (Fin 4) // e.card = 2},
        ¬ IsCanonicalOrderOn 2 ord Finset.univ) := by
  refine ⟨inferInstance, ⟨canonicalOrder 2 (fun _ ↦ 1) 1,
    isCanonicalOrderOn_canonicalOrder 2 (fun _ ↦ 1) 1 Finset.univ⟩, ?_⟩
  let ord : LinearOrder {e : Finset (Fin 4) // e.card = 2} :=
    LinearOrder.lift' witnessOrderRank injective_witnessOrderRank
  refine ⟨ord, fun hcan ↦ ?_⟩
  have he₁ : ({0, 1} : Finset (Fin 4)).card = 2 := by decide
  have he₂ : ({0, 2} : Finset (Fin 4)).card = 2 := by decide
  have he₁A : ({0, 1} : Finset (Fin 4)) ⊆ {0, 1, 2} := by decide
  have he₂A : ({0, 2} : Finset (Fin 4)) ⊆ {0, 1, 2} := by decide
  have hiff := hcan (subset_univ ({0, 1, 2} : Finset (Fin 4)))
    (subset_univ ({1, 2, 3} : Finset (Fin 4))) (by decide) witnessShiftOrderIso
    he₁ he₂ he₁A he₂A
  have hlt1 : ord.lt ⟨{0, 1}, he₁⟩ ⟨{0, 2}, he₂⟩ := by
    change witnessOrderRank ⟨{0, 1}, by decide⟩ < witnessOrderRank ⟨{0, 2}, by decide⟩
    decide
  have hlt2 : ord.lt
      ⟨orderIsoImage witnessShiftOrderIso he₁A,
        (card_orderIsoImage witnessShiftOrderIso he₁A).trans he₁⟩
      ⟨orderIsoImage witnessShiftOrderIso he₂A,
        (card_orderIsoImage witnessShiftOrderIso he₂A).trans he₂⟩ :=
    hiff.mp hlt1
  have hlt2' : witnessOrderRank ⟨{1, 2}, by decide⟩ <
      witnessOrderRank ⟨{1, 3}, by decide⟩ := by
    have h1 : (⟨orderIsoImage witnessShiftOrderIso he₁A,
        (card_orderIsoImage witnessShiftOrderIso he₁A).trans he₁⟩ :
        {e : Finset (Fin 4) // e.card = 2}) = ⟨{1, 2}, by decide⟩ :=
      Subtype.ext orderIsoImage_witnessShift_01
    have h2 : (⟨orderIsoImage witnessShiftOrderIso he₂A,
        (card_orderIsoImage witnessShiftOrderIso he₂A).trans he₂⟩ :
        {e : Finset (Fin 4) // e.card = 2}) = ⟨{1, 3}, by decide⟩ :=
      Subtype.ext orderIsoImage_witnessShift_02
    change witnessOrderRank _ < witnessOrderRank _ at hlt2
    rwa [h1, h2] at hlt2
  exact absurd hlt2' (by decide)

end SignedPermutationCanonical

end Finset
