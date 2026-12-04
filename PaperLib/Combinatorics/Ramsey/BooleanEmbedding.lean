module

public import PaperLib.Combinatorics.Ramsey.PosetRamsey
public import PaperLib.Order.Heyting.PosetComb

/-!
# Boolean Embedding Dimension, Good Cubes, and Chain-vs-Boolean Dichotomies

Poset Ramsey and Boolean-lattice embedding results in `namespace Order`:

1. **Boolean 2-dimension (`Order.booleanDim`)**: Least dimension `N` such that `P` embeds into
   `Finset (Fin N)`, finiteness for finite partial orders via `Order.principalIdealEmbedding` and
   `Order.finsetOrderIsoOfEquiv`, threshold characterizations, cardinality upper bound, embedding
   monotonicity, `OrderIso` invariance, subsingleton evaluation, and exact dimension `k` of
   `Fin (k + 1)`.
2. **Axenovich–Walzer Embedding Lemma (`Order.IsGoodBooleanEmbedding`,
   `Order.exists_good_booleanEmbedding_of_orderEmbedding`)**: Every induced copy of `Finset (Fin n)`
   inside `Finset Z` admits a grounding `n`-set `X ⊆ Z` and a reindexed embedding `φ'` with the
   same image satisfying `φ' S ∩ X = S.map Subtype.val`.
3. **Grósz–Methuku–Tompkins / Axenovich–Winter Chain-vs-Boolean Dichotomy (`Order.IsYChain`,
   `Order.exists_mono_boolCube_or_yChain`, `Order.exists_mono_boolCube_or_yChain_Icc`,
   `Order.exists_mono_boolCube_or_chain`)**: Any 2-coloring of a Boolean lattice (or Boolean
   interval `Set.Icc A B`) over disjoint ground sets `X` and `Y` yields either a `c`-monochromatic
   cube of dimension `X.card` or a `!c`-monochromatic `Y`-chain of length `Y.card + 1`.
4. **Axenovich–Walzer Multi-Layer Embedding (`Order.exists_coloredPoset_or_mono_boolCube`)**:
   Every 2-coloring of `Finset (Fin (posetDepth P * n + booleanDim P))` contains either a properly
   colored induced copy of `(P, cP)` or a monochromatic `Finset (Fin n)` in color `!(cP x)`.
5. **Nontrivial positive and negative witnesses**: Exact dimensions
   `booleanDim (DiamondPoset 2) = 2` and `booleanDim (Fin 4) = 3`, nontrivial positive and
   negative witnesses for `IsGoodBooleanEmbedding`, branch and sharpness witnesses for
   `exists_mono_boolCube_or_chain` (showing failure at dimension `n + k - 1`), and a concrete
   witness for `exists_coloredPoset_or_mono_boolCube` on `DiamondPoset 2`.

## Main declarations

- `Order.booleanDim`, `Order.booleanDim_def`, `Order.exists_hasPosetPattern_finset_fin`,
  `Order.hasPosetPattern_booleanDim`, `Order.booleanDim_le_iff`, `Order.le_booleanDim_iff`,
  `Order.lt_booleanDim_of_not_hasPosetPattern`, `Order.booleanDim_le_card`,
  `Order.booleanDim_le_of_orderEmbedding`, `OrderIso.booleanDim_eq`,
  `Order.booleanDim_of_subsingleton`, `Order.booleanDim_fin_succ`.
- `Order.IsGoodBooleanEmbedding`, `Order.isGoodBooleanEmbedding_def`,
  `Order.isGoodBooleanEmbedding_iff`, `Order.IsGoodBooleanEmbedding.mem_iff`,
  `Order.exists_good_booleanEmbedding_of_orderEmbedding`.
- `Order.IsYChain`, `Order.isYChain_def`, `Order.isYChain_iff`, `Order.IsYChain.subset_union`,
  `Order.IsYChain.inter_right`, `Order.IsYChain.strictMono`, `Order.IsYChain.toOrderEmbedding`,
  `Order.IsYChain.toOrderEmbedding_apply`, `Order.exists_good_mono_boolCube_or_yChain`,
  `Order.exists_mono_boolCube_or_yChain`, `Order.exists_mono_boolCube_or_yChain_Icc`,
  `Order.exists_mono_boolCube_or_chain`.
- `Order.exists_coloredPoset_or_mono_boolCube`.
- `Order.booleanDim_diamondPoset_two`, `Order.booleanDim_fin_four`,
  `Order.isGoodBooleanEmbedding_nontrivial_witness`,
  `Order.not_isGoodBooleanEmbedding_swap_witness`,
  `Order.exists_mono_boolCube_or_chain_witness_cube`,
  `Order.exists_mono_boolCube_or_chain_witness_chain`,
  `Order.not_exists_mono_boolCube_or_chain_pred`,
  `Order.not_exists_mono_boolCube_or_chain_two_one`,
  `Order.exists_coloredPoset_or_mono_boolCube_diamondPoset_two_witness`.
-/

@[expose] public section

namespace Order

private def finCastOrderIso {a b : ℕ} (h : a = b) : Fin a ≃o Fin b where
  toFun := Fin.cast h
  invFun := Fin.cast h.symm
  left_inv _ := by ext; simp
  right_inv _ := by ext; simp
  map_rel_iff' := Iff.rfl

private def finPrefixChainEmbedding (k : ℕ) : Fin (k + 1) ↪o Finset (Fin k) :=
  OrderEmbedding.ofStrictMono
    (fun i : Fin (k + 1) ↦ Finset.univ.filter fun j : Fin k ↦ j.val < i.val)
    fun i₁ i₂ hij ↦ Finset.ssubset_iff_subset_ne.mpr ⟨fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hj.trans hij, fun heq ↦ by
      have hj₀ : (⟨i₁.val, by omega⟩ : Fin k) ∈
          Finset.univ.filter (fun j : Fin k ↦ j.val < i₂.val) := by simp [hij]
      have heq' : (Finset.univ.filter fun j : Fin k ↦ j.val < i₁.val) =
          Finset.univ.filter fun j : Fin k ↦ j.val < i₂.val := heq
      rw [← heq'] at hj₀; simp at hj₀⟩

private lemma strictMono_val_le_card {Z : Type*} {m : ℕ} {g : Fin m → Finset Z}
    (hg : StrictMono g) (i : Fin m) : i.val ≤ (g i).card := by
  rcases i with ⟨k, hk⟩
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hlt : g ⟨k, Nat.lt_of_succ_lt hk⟩ < g ⟨k + 1, hk⟩ :=
      hg (show (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin m) < ⟨k + 1, hk⟩ from Nat.lt_succ_self k)
    have hcard := Finset.card_lt_card hlt
    have hk_le := ih (Nat.lt_of_succ_lt hk)
    dsimp at hk_le ⊢; omega

/-! ### 1. Boolean 2-Dimension -/

section BooleanDim

/-- The Boolean 2-dimension of a relational type `P`: the least natural number `N` such that
`Finset (Fin N)` contains an induced copy of `P` (defaulting to `0` if no such `N` exists). -/
noncomputable def booleanDim (P : Type*) [LE P] : ℕ :=
  sInf {N : ℕ | HasPosetPattern P (Finset (Fin N))}

/-- Definitional equality for `Order.booleanDim`. -/
lemma booleanDim_def (P : Type*) [LE P] :
    booleanDim P = sInf {N : ℕ | HasPosetPattern P (Finset (Fin N))} := rfl

/-- Every finite partial order embeds as an induced subposet of `Finset (Fin N)` for some `N`. -/
theorem exists_hasPosetPattern_finset_fin (P : Type*) [PartialOrder P] [Finite P] :
    ∃ N : ℕ, HasPosetPattern P (Finset (Fin N)) := by
  cases nonempty_fintype P
  exact ⟨Fintype.card P, hasPosetPattern_iff_nonempty_orderEmbedding.mpr
    ⟨(principalIdealEmbedding P).trans
      (finsetOrderIsoOfEquiv (Fintype.equivFin P)).toOrderEmbedding⟩⟩

/-- Attainment: every finite partial order embeds into `Finset (Fin (booleanDim P))`. -/
theorem hasPosetPattern_booleanDim (P : Type*) [PartialOrder P] [Finite P] :
    HasPosetPattern P (Finset (Fin (booleanDim P))) :=
  let ⟨N, hN⟩ := exists_hasPosetPattern_finset_fin P
  Nat.sInf_mem (s := {n : ℕ | HasPosetPattern P (Finset (Fin n))}) ⟨N, hN⟩

/-- Threshold characterization of `Order.booleanDim` for finite partial orders. -/
theorem booleanDim_le_iff {P : Type*} [PartialOrder P] [Finite P] {n : ℕ} :
    booleanDim P ≤ n ↔ HasPosetPattern P (Finset (Fin n)) :=
  ⟨fun h ↦ (hasPosetPattern_booleanDim P).of_orderEmbedding (finsetFinCastLE h),
    fun h ↦ Nat.sInf_le h⟩

/-- Lower-bound threshold characterization of `Order.booleanDim` for finite partial orders. -/
theorem le_booleanDim_iff {P : Type*} [PartialOrder P] [Finite P] {n : ℕ} :
    n ≤ booleanDim P ↔ ∀ m < n, ¬ HasPosetPattern P (Finset (Fin m)) :=
  ⟨fun h _ hm hpat ↦ (Nat.not_lt_of_ge h) (lt_of_le_of_lt (booleanDim_le_iff.mpr hpat) hm),
    fun h ↦ by_contra fun hlt ↦
      h (booleanDim P) (Nat.lt_of_not_ge hlt) (hasPosetPattern_booleanDim P)⟩

/-- Any dimension `n` avoiding `P` lies strictly below `booleanDim P`. -/
theorem lt_booleanDim_of_not_hasPosetPattern {P : Type*} [PartialOrder P] [Finite P] {n : ℕ}
    (h : ¬ HasPosetPattern P (Finset (Fin n))) : n < booleanDim P :=
  lt_of_not_ge fun hle ↦ h (booleanDim_le_iff.mp hle)

/-- The Boolean 2-dimension of a finite partial order is at most its cardinality. -/
theorem booleanDim_le_card (P : Type*) [PartialOrder P] [Fintype P] :
    booleanDim P ≤ Fintype.card P :=
  Nat.sInf_le (hasPosetPattern_iff_nonempty_orderEmbedding.mpr
    ⟨(principalIdealEmbedding P).trans
      (finsetOrderIsoOfEquiv (Fintype.equivFin P)).toOrderEmbedding⟩)

/-- Monotonicity of `Order.booleanDim` under order embeddings into a finite partial order. -/
theorem booleanDim_le_of_orderEmbedding {P Q : Type*} [LE P] [PartialOrder Q] [Finite Q]
    (f : P ↪o Q) : booleanDim P ≤ booleanDim Q :=
  Nat.sInf_le
    ((hasPosetPattern_iff_nonempty_orderEmbedding.mpr ⟨f⟩).trans (hasPosetPattern_booleanDim Q))

/-- Invariance of `Order.booleanDim` under order isomorphism. -/
theorem _root_.OrderIso.booleanDim_eq {P Q : Type*} [LE P] [LE Q] (e : P ≃o Q) :
    booleanDim P = booleanDim Q := by
  simp only [booleanDim_def]; congr 1; ext N; exact e.hasPosetPattern_left_iff

/-- Every subsingleton preorder has Boolean 2-dimension `0`. -/
theorem booleanDim_of_subsingleton (P : Type*) [Preorder P] [Subsingleton P] :
    booleanDim P = 0 := by
  refine Nat.eq_zero_of_le_zero (Nat.sInf_le (hasPosetPattern_iff_nonempty_orderEmbedding.mpr ?_))
  exact ⟨⟨⟨fun _ ↦ ∅, fun _ _ _ ↦ Subsingleton.elim _ _⟩,
    fun {x y} ↦ iff_of_true (Finset.Subset.refl _) (Subsingleton.elim x y ▸ le_rfl)⟩⟩

/-- Exact Boolean 2-dimension of the `(k + 1)`-element linear chain: `booleanDim (Fin (k + 1)) = k`.
-/
theorem booleanDim_fin_succ (k : ℕ) : booleanDim (Fin (k + 1)) = k := by
  refine le_antisymm
    (booleanDim_le_iff.mpr
      (hasPosetPattern_iff_nonempty_orderEmbedding.mpr ⟨finPrefixChainEmbedding k⟩))
    (le_booleanDim_iff.mpr fun m hm hpat ↦ ?_)
  obtain ⟨f⟩ := hasPosetPattern_iff_nonempty_orderEmbedding.mp hpat
  have hle := strictMono_val_le_card f.strictMono (Fin.last k)
  have hcard : (f (Fin.last k)).card ≤ m := by
    simpa using Finset.card_le_univ (f (Fin.last k))
  simp only [Fin.val_last] at hle; omega

end BooleanDim

/-! ### 2. Axenovich–Walzer Embedding Lemma -/

section GoodBooleanEmbedding

/-- An order embedding `φ : Finset ↥X ↪o Finset Z` is a good Boolean embedding grounded on `X` if
`φ S ∩ X = S.map Subtype.val` for every `S : Finset ↥X`. -/
def IsGoodBooleanEmbedding {Z : Type*} [DecidableEq Z] (X : Finset Z)
    (φ : Finset ↥X ↪o Finset Z) : Prop :=
  ∀ S : Finset ↥X, φ S ∩ X = S.map ⟨Subtype.val, Subtype.val_injective⟩

/-- Definitional equality for `Order.IsGoodBooleanEmbedding`. -/
lemma isGoodBooleanEmbedding_def {Z : Type*} [DecidableEq Z] (X : Finset Z)
    (φ : Finset ↥X ↪o Finset Z) :
    IsGoodBooleanEmbedding X φ =
      (∀ S : Finset ↥X, φ S ∩ X = S.map ⟨Subtype.val, Subtype.val_injective⟩) := rfl

@[simp, grind =]
lemma isGoodBooleanEmbedding_iff {Z : Type*} [DecidableEq Z] {X : Finset Z}
    {φ : Finset ↥X ↪o Finset Z} :
    IsGoodBooleanEmbedding X φ ↔
      ∀ S : Finset ↥X, φ S ∩ X = S.map ⟨Subtype.val, Subtype.val_injective⟩ := Iff.rfl

/-- Element membership characterization for a good Boolean embedding grounded on `X`. -/
theorem IsGoodBooleanEmbedding.mem_iff {Z : Type*} [DecidableEq Z] {X : Finset Z}
    {φ : Finset ↥X ↪o Finset Z} (hφ : IsGoodBooleanEmbedding X φ)
    (S : Finset ↥X) (x : ↥X) : (x : Z) ∈ φ S ↔ x ∈ S := by
  have hinter := congrArg (fun A : Finset Z ↦ (x : Z) ∈ A) (hφ S)
  simpa [x.2] using hinter

/-- Axenovich–Walzer embedding lemma: every order embedding `φ : Finset (Fin n) ↪o Finset Z` can
be reindexed on a grounding set `X : Finset Z` of size `n` to yield a good Boolean embedding `φ'`
with `Set.range φ' = Set.range φ`. -/
theorem exists_good_booleanEmbedding_of_orderEmbedding {Z : Type*} [DecidableEq Z] {n : ℕ}
    (φ : Finset (Fin n) ↪o Finset Z) :
    ∃ (X : Finset Z) (φ' : Finset ↥X ↪o Finset Z),
      X.card = n ∧ IsGoodBooleanEmbedding X φ' ∧ Set.range φ' = Set.range φ := by
  classical
  have hwitness : ∀ i : Fin n, ∃ x : Z, x ∈ φ {i} ∧ x ∉ φ (Finset.univ.erase i) := fun i ↦ by
    have hnot : ¬ ({i} : Finset (Fin n)) ⊆ Finset.univ.erase i := fun h ↦ by
      simpa using h (Finset.mem_singleton_self i)
    exact Finset.not_subset.mp fun h ↦ hnot (φ.le_iff_le.mp h)
  let f : Fin n → Z := fun i ↦ (hwitness i).choose
  have hf_mem : ∀ i : Fin n, f i ∈ φ {i} := fun i ↦ (hwitness i).choose_spec.1
  have hf_notMem : ∀ i : Fin n, f i ∉ φ (Finset.univ.erase i) :=
    fun i ↦ (hwitness i).choose_spec.2
  have hf_inj : Function.Injective f := fun i j hij ↦ by
    by_contra hne
    have hsub : ({i} : Finset (Fin n)) ⊆ Finset.univ.erase j :=
      Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i⟩)
    exact hf_notMem j (hij ▸ φ.monotone hsub (hf_mem i))
  let X : Finset Z := Finset.univ.image f
  have hX_card : X.card = n := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  let e : Fin n ≃ ↥X := Equiv.ofBijective
    (fun i ↦ ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩)
    ⟨fun _ _ h ↦ hf_inj (congrArg Subtype.val h), fun ⟨z, hz⟩ ↦ by
      obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hz; exact ⟨i, Subtype.ext hi⟩⟩
  let φ' : Finset ↥X ↪o Finset Z := (finsetOrderIsoOfEquiv e.symm).toOrderEmbedding.trans φ
  refine ⟨X, φ', hX_card, ?_, ?_⟩
  · intro S
    let T : Finset (Fin n) := (finsetOrderIsoOfEquiv e.symm) S
    change φ T ∩ X = S.map ⟨Subtype.val, Subtype.val_injective⟩
    ext z; constructor
    · intro hz
      obtain ⟨hzT, hzX⟩ := Finset.mem_inter.mp hz
      let x : ↥X := ⟨z, hzX⟩; let i : Fin n := e.symm x
      have hfi : f i = z := congrArg Subtype.val (e.apply_symm_apply x)
      have hiT : i ∈ T := by
        by_contra hi_not
        exact hf_notMem i (hfi ▸ φ.monotone (fun u hu ↦
          Finset.mem_erase.mpr ⟨fun (h : u = i) ↦ hi_not (h ▸ hu), Finset.mem_univ u⟩) hzT)
      dsimp only [T] at hiT; rw [finsetOrderIsoOfEquiv_apply] at hiT
      obtain ⟨y, hyS, hyi⟩ := Finset.mem_map.mp hiT
      exact Finset.mem_map.mpr ⟨x, e.symm.injective hyi ▸ hyS, rfl⟩
    · intro hz
      obtain ⟨x, hxS, rfl⟩ := Finset.mem_map.mp hz
      refine Finset.mem_inter.mpr ⟨?_, x.2⟩
      have hfi : f (e.symm x) = x.1 := congrArg Subtype.val (e.apply_symm_apply x)
      have hiT : ({e.symm x} : Finset (Fin n)) ⊆ T := by
        rw [Finset.singleton_subset_iff]; dsimp only [T]; rw [finsetOrderIsoOfEquiv_apply]
        exact Finset.mem_map.mpr ⟨x, hxS, rfl⟩
      change x.1 ∈ φ T; rw [← hfi]; exact φ.monotone hiT (hf_mem (e.symm x))
  · ext A
    simp only [φ', Set.mem_range, RelEmbedding.coe_trans, Function.comp_apply,
      OrderIso.coe_toOrderEmbedding]
    refine ⟨fun ⟨S, hS⟩ ↦ ⟨(finsetOrderIsoOfEquiv e.symm) S, hS⟩, fun ⟨T, hT⟩ ↦ ?_⟩
    refine ⟨(finsetOrderIsoOfEquiv e) T, hT ▸ congrArg φ ?_⟩
    ext u; simp [finsetOrderIsoOfEquiv_apply]

end GoodBooleanEmbedding

/-! ### 3. Grósz–Methuku–Tompkins / Axenovich–Winter Chain-vs-Boolean Dichotomy -/

section YChainAndDichotomy

/-- A `Y`-chain of length `k + 1` over `(X, Y, τ)` is a sequence `C : Fin (k + 1) → Finset Z`
of the form `C i = S i ∪ {τ j | j < i}` for a monotone sequence `S : Fin (k + 1) → Finset Z` of
subsets of `X`. -/
def IsYChain {Z : Type*} [DecidableEq Z] {k : ℕ} (X Y : Finset Z) (τ : Fin k ≃ ↥Y)
    (C : Fin (k + 1) → Finset Z) : Prop :=
  ∃ S : Fin (k + 1) → Finset Z, Monotone S ∧ (∀ i, S i ⊆ X) ∧
    ∀ i, C i = S i ∪ ((Finset.univ.filter fun j : Fin k ↦ j.val < i.val).map
      (τ.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩))

/-- Definitional equality for `Order.IsYChain`. -/
lemma isYChain_def {Z : Type*} [DecidableEq Z] {k : ℕ} (X Y : Finset Z) (τ : Fin k ≃ ↥Y)
    (C : Fin (k + 1) → Finset Z) :
    IsYChain X Y τ C =
      (∃ S : Fin (k + 1) → Finset Z, Monotone S ∧ (∀ i, S i ⊆ X) ∧
        ∀ i, C i = S i ∪ ((Finset.univ.filter fun j : Fin k ↦ j.val < i.val).map
          (τ.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩))) := rfl

@[simp, grind =]
lemma isYChain_iff {Z : Type*} [DecidableEq Z] {k : ℕ} {X Y : Finset Z} {τ : Fin k ≃ ↥Y}
    {C : Fin (k + 1) → Finset Z} :
    IsYChain X Y τ C ↔
      ∃ S : Fin (k + 1) → Finset Z, Monotone S ∧ (∀ i, S i ⊆ X) ∧
        ∀ i, C i = S i ∪ ((Finset.univ.filter fun j : Fin k ↦ j.val < i.val).map
          (τ.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩)) := Iff.rfl

private lemma yPref_subset_right {Z : Type*} {k : ℕ} {Y : Finset Z} (τ : Fin k ≃ ↥Y)
    (i : Fin (k + 1)) :
    (Finset.univ.filter fun j : Fin k ↦ j.val < i.val).map
      (τ.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩) ⊆ Y := by
  intro z hz
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.trans_apply, Function.Embedding.coeFn_mk] at hz
  obtain ⟨j, -, rfl⟩ := hz; exact (τ j).2

/-- Every term of a `Y`-chain is contained in `X ∪ Y`. -/
theorem IsYChain.subset_union {Z : Type*} [DecidableEq Z] {k : ℕ} {X Y : Finset Z}
    {τ : Fin k ≃ ↥Y} {C : Fin (k + 1) → Finset Z} (hC : IsYChain X Y τ C)
    (i : Fin (k + 1)) : C i ⊆ X ∪ Y := by
  obtain ⟨S, -, hSX, hCS⟩ := hC; rw [hCS i]
  exact Finset.union_subset ((hSX i).trans Finset.subset_union_left)
    ((yPref_subset_right τ i).trans Finset.subset_union_right)

/-- When `X` and `Y` are disjoint, intersecting `C i` with `Y` recovers the `i`-th `Y`-prefix. -/
theorem IsYChain.inter_right {Z : Type*} [DecidableEq Z] {k : ℕ} {X Y : Finset Z}
    {τ : Fin k ≃ ↥Y} {C : Fin (k + 1) → Finset Z} (hXY : Disjoint X Y)
    (hC : IsYChain X Y τ C) (i : Fin (k + 1)) :
    C i ∩ Y = (Finset.univ.filter fun j : Fin k ↦ j.val < i.val).map
      (τ.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩) := by
  obtain ⟨S, -, hSX, hCS⟩ := hC
  rw [hCS i, Finset.union_inter_distrib_right,
    Finset.disjoint_iff_inter_eq_empty.mp (hXY.mono_left (hSX i)), Finset.empty_union,
    Finset.inter_eq_left.mpr (yPref_subset_right τ i)]

/-- When `X` and `Y` are disjoint, every `Y`-chain is strictly monotone. -/
theorem IsYChain.strictMono {Z : Type*} [DecidableEq Z] {k : ℕ} {X Y : Finset Z}
    {τ : Fin k ≃ ↥Y} {C : Fin (k + 1) → Finset Z} (hXY : Disjoint X Y)
    (hC : IsYChain X Y τ C) : StrictMono C := by
  obtain ⟨S, hS_mono, hSX, hCS⟩ := hC
  intro i₁ i₂ hij
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, fun heq ↦ ?_⟩
  · rw [hCS i₁, hCS i₂]
    refine Finset.union_subset_union (hS_mono hij.le) (Finset.map_subset_map.mpr fun j hj ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj.trans hij
  · let j₀ : Fin k := ⟨i₁.val, by omega⟩
    have hy2 : (τ j₀).1 ∈ C i₂ := by
      rw [hCS i₂]; refine Finset.mem_union_right _ (Finset.mem_map.mpr ⟨j₀, ?_, rfl⟩)
      simp [j₀, Fin.lt_def.mp hij]
    have hy1 : (τ j₀).1 ∈ C i₁ := heq ▸ hy2
    rw [hCS i₁] at hy1
    rcases Finset.mem_union.mp hy1 with hyS | hyY
    · exact Finset.disjoint_left.mp hXY (hSX i₁ hyS) (τ j₀).2
    · simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.trans_apply, Function.Embedding.coeFn_mk] at hyY
      obtain ⟨j, hj_lt, hj_eq⟩ := hyY
      have hj0 : j = j₀ := τ.injective (Subtype.ext hj_eq)
      subst hj0; exact lt_irrefl _ hj_lt

/-- Order embedding `Fin (k + 1) ↪o Finset Z` associated to a `Y`-chain when `X` and `Y` are
disjoint. -/
def IsYChain.toOrderEmbedding {Z : Type*} [DecidableEq Z] {k : ℕ} {X Y : Finset Z}
    {τ : Fin k ≃ ↥Y} {C : Fin (k + 1) → Finset Z} (hXY : Disjoint X Y)
    (hC : IsYChain X Y τ C) : Fin (k + 1) ↪o Finset Z :=
  OrderEmbedding.ofStrictMono C (hC.strictMono hXY)

@[simp, grind =]
lemma IsYChain.toOrderEmbedding_apply {Z : Type*} [DecidableEq Z] {k : ℕ} {X Y : Finset Z}
    {τ : Fin k ≃ ↥Y} {C : Fin (k + 1) → Finset Z} (hXY : Disjoint X Y)
    (hC : IsYChain X Y τ C) (i : Fin (k + 1)) :
    hC.toOrderEmbedding hXY i = C i := rfl

private lemma yChainEraseEquiv_lt {Z : Type*} [DecidableEq Z] {k : ℕ} {Y : Finset Z}
    (τ : Fin (k + 1) ≃ ↥Y) (z : ↥(Y.erase (τ (Fin.last k)).1)) :
    (τ.symm ⟨z.1, Finset.mem_of_mem_erase z.2⟩).val < k := by
  by_contra hge
  have hm_lt := (τ.symm ⟨z.1, Finset.mem_of_mem_erase z.2⟩).isLt
  have hlast : τ.symm ⟨z.1, Finset.mem_of_mem_erase z.2⟩ = Fin.last k :=
    Fin.ext (by simp only [Fin.val_last]; omega)
  have hsub := congrArg Subtype.val (τ.apply_symm_apply ⟨z.1, Finset.mem_of_mem_erase z.2⟩)
  rw [hlast] at hsub
  exact (Finset.mem_erase.mp z.2).1 hsub.symm

private def yChainEraseEquiv {Z : Type*} [DecidableEq Z] {k : ℕ} {Y : Finset Z}
    (τ : Fin (k + 1) ≃ ↥Y) : Fin k ≃ ↥(Y.erase (τ (Fin.last k)).1) :=
  { toFun := fun j ↦ ⟨(τ j.castSucc).1, Finset.mem_erase.mpr ⟨fun heq ↦ by
      have hval := congrArg Fin.val (τ.injective (Subtype.ext heq))
      simp only [Fin.val_castSucc, Fin.val_last] at hval; omega, (τ j.castSucc).2⟩⟩
    invFun := fun z ↦ ⟨(τ.symm ⟨z.1, Finset.mem_of_mem_erase z.2⟩).val, yChainEraseEquiv_lt τ z⟩
    left_inv := fun j ↦ by ext; change (τ.symm (τ j.castSucc)).val = j.val; simp
    right_inv := fun z ↦ by
      apply Subtype.ext
      have hcast : Fin.castSucc ⟨(τ.symm ⟨z.1, Finset.mem_of_mem_erase z.2⟩).val,
          yChainEraseEquiv_lt τ z⟩ = τ.symm ⟨z.1, Finset.mem_of_mem_erase z.2⟩ := by ext; rfl
      change (τ (Fin.castSucc _)).1 = z.1; rw [hcast]
      exact congrArg Subtype.val (τ.apply_symm_apply ⟨z.1, Finset.mem_of_mem_erase z.2⟩) }

private lemma yChainLiftCube {Z : Type*} [DecidableEq Z] {X Y Y' : Finset Z}
    (hXY : Disjoint X Y) (hY' : Y' ⊆ Y) (χ : Finset Z → Bool) (c : Bool)
    (f : Finset ↥X ↪o Finset Z) (hf_sub : ∀ S, f S ⊆ X ∪ Y')
    (hf_good : IsGoodBooleanEmbedding X f)
    (hf_col : ∀ S, χ (f S) = !c →
      ∀ T : Finset Z, T ⊆ X → f S ∩ X ⊆ T → χ (T ∪ Y) ≠ !c) :
    ∃ g : Finset ↥X ↪o Finset Z,
      (∀ S, g S ⊆ X ∪ Y) ∧ IsGoodBooleanEmbedding X g ∧ ∀ S, χ (g S) = c := by
  let U : Finset ↥X → Prop := fun S ↦ ∃ S' : Finset ↥X, S' ⊆ S ∧ χ (f S') = !c
  let decU : DecidablePred U := Classical.decPred U
  let gFun : Finset ↥X → Finset Z := fun S ↦
    @ite _ (U S) (decU S) (S.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ Y) (f S)
  have hg_inter : ∀ S, gFun S ∩ X = S.map ⟨Subtype.val, Subtype.val_injective⟩ := fun S ↦ by
    dsimp only [gFun]; split_ifs with hU
    · rw [Finset.union_inter_distrib_right,
        Finset.disjoint_iff_inter_eq_empty.mp hXY.symm, Finset.union_empty]
      refine Finset.inter_eq_left.mpr fun z hz ↦ ?_
      obtain ⟨x, -, rfl⟩ := Finset.mem_map.mp hz; exact x.2
    · exact hf_good S
  have hg_iff : ∀ S₁ S₂, gFun S₁ ⊆ gFun S₂ ↔ S₁ ⊆ S₂ := fun S₁ S₂ ↦ by
    constructor
    · intro hsub
      have hinter := Finset.inter_subset_inter hsub (le_refl X)
      rw [hg_inter S₁, hg_inter S₂] at hinter
      exact Finset.map_subset_map.mp hinter
    · intro hsub; dsimp only [gFun]; split_ifs with hU1 hU2 hU2
      · exact Finset.union_subset_union (Finset.map_subset_map.mpr hsub) le_rfl
      · exfalso; exact hU2 (let ⟨S', hS', hcol⟩ := hU1; ⟨S', hS'.trans hsub, hcol⟩)
      · intro z hz
        rcases Finset.mem_union.mp (hf_sub S₁ hz) with hzX | hzY'
        · have hz_inter : z ∈ f S₁ ∩ X := Finset.mem_inter.mpr ⟨hz, hzX⟩
          rw [hf_good S₁] at hz_inter
          exact Finset.mem_union_left _ (Finset.map_subset_map.mpr hsub hz_inter)
        · exact Finset.mem_union_right _ (hY' hzY')
      · exact f.monotone hsub
  refine ⟨⟨⟨gFun, fun _ _ heq ↦ le_antisymm ((hg_iff _ _).mp heq.le) ((hg_iff _ _).mp heq.ge)⟩,
    fun {_ _} ↦ hg_iff _ _⟩, fun S ↦ ?_, hg_inter, fun S ↦ ?_⟩
  · change gFun S ⊆ X ∪ Y; dsimp only [gFun]; split_ifs
    · refine Finset.union_subset (fun z hz ↦ ?_) Finset.subset_union_right
      obtain ⟨x, -, rfl⟩ := Finset.mem_map.mp hz; exact Finset.mem_union_left _ x.2
    · exact (hf_sub S).trans (Finset.union_subset_union le_rfl hY')
  · change χ (gFun S) = c; dsimp only [gFun]; split_ifs with hU
    · obtain ⟨S', hS'S, hcol'⟩ := hU
      have hT_sub : S.map ⟨Subtype.val, Subtype.val_injective⟩ ⊆ X := fun z hz ↦ by
        obtain ⟨x, -, rfl⟩ := Finset.mem_map.mp hz; exact x.2
      have hinter_sub : f S' ∩ X ⊆ S.map ⟨Subtype.val, Subtype.val_injective⟩ := by
        rw [hf_good S']; exact Finset.map_subset_map.mpr hS'S
      have hne_c := hf_col S' hcol' (S.map ⟨Subtype.val, Subtype.val_injective⟩) hT_sub hinter_sub
      cases hval : χ (S.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ Y) <;> cases c <;> simp_all
    · have hne_c : χ (f S) ≠ !c := fun hEq ↦ hU ⟨S, le_rfl, hEq⟩
      cases hval : χ (f S) <;> cases c <;> simp_all

private lemma yChainExtend {Z : Type*} [DecidableEq Z] {k : ℕ} {X Y : Finset Z}
    (hXY : Disjoint X Y) (τ : Fin (k + 1) ≃ ↥Y) (χ : Finset Z → Bool) (c : Bool)
    (C' : Fin (k + 1) → Finset Z)
    (hC' : IsYChain X (Y.erase (τ (Fin.last k)).1) (yChainEraseEquiv τ) C')
    (hC'_col : ∀ i, χ (C' i) = !c)
    (hC'_ext : ∃ T : Finset Z, T ⊆ X ∧ C' (Fin.last k) ∩ X ⊆ T ∧ χ (T ∪ Y) = !c) :
    ∃ C : Fin (k + 2) → Finset Z, IsYChain X Y τ C ∧ ∀ i, χ (C i) = !c := by
  obtain ⟨S', hS'_mono, hS'X, hC'S⟩ := hC'
  obtain ⟨T, hTX, hlast_sub, hT_col⟩ := hC'_ext
  have hXY' : Disjoint X (Y.erase (τ (Fin.last k)).1) := hXY.mono_right (Finset.erase_subset _ _)
  have hC'_last_inter : C' (Fin.last k) ∩ X = S' (Fin.last k) := by
    rw [hC'S (Fin.last k), Finset.union_inter_distrib_right,
      Finset.inter_eq_left.mpr (hS'X (Fin.last k)),
      Finset.disjoint_iff_inter_eq_empty.mp
        (hXY'.symm.mono_left (yPref_subset_right (yChainEraseEquiv τ) (Fin.last k))),
      Finset.union_empty]
  rw [hC'_last_inter] at hlast_sub
  let S : Fin (k + 2) → Finset Z := fun i ↦ if hi : i.val < k + 1 then S' ⟨i.val, hi⟩ else T
  have hS_mono : Monotone S := fun i j hij ↦ by
    dsimp only [S]; split_ifs with hi hj hj
    · exact hS'_mono hij
    · exact (hS'_mono (show (⟨i.val, hi⟩ : Fin (k + 1)) ≤ Fin.last k by
        simp only [Fin.le_def, Fin.val_last]; omega)).trans hlast_sub
    · exfalso; have : i.val ≤ j.val := hij; omega
    · exact le_rfl
  have hSX : ∀ i, S i ⊆ X := fun i ↦ by dsimp only [S]; split_ifs; exacts [hS'X _, hTX]
  let C : Fin (k + 2) → Finset Z := fun i ↦
    S i ∪ ((Finset.univ.filter fun j : Fin (k + 1) ↦ j.val < i.val).map
      (τ.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩))
  refine ⟨C, ⟨S, hS_mono, hSX, fun _ ↦ rfl⟩, fun i ↦ ?_⟩
  by_cases hi : i.val < k + 1
  · have hCi : C i = C' ⟨i.val, hi⟩ := by
      dsimp only [C, S]; split_ifs; rw [hC'S ⟨i.val, hi⟩]; congr 1; ext z
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.trans_apply, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨j, hj, rfl⟩
        have hij_lt : j.val < i.val := hj
        have hjk : j.val < k := by omega
        exact ⟨⟨j.val, hjk⟩, hj, congrArg (fun u ↦ (τ u).1) (by ext; rfl :
          (⟨j.val, hjk⟩ : Fin k).castSucc = j)⟩
      · rintro ⟨j, hj, rfl⟩; exact ⟨j.castSucc, hj, rfl⟩
    rw [hCi]; exact hC'_col ⟨i.val, hi⟩
  · have hi_val : i.val = k + 1 := by have := i.isLt; omega
    have hY_eq : (Finset.univ.filter fun j : Fin (k + 1) ↦ j.val < i.val).map
        (τ.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩) = Y := by
      ext z
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.trans_apply, Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨j, _, hj⟩ ↦ hj ▸ (τ j).2, fun hz ↦ ⟨τ.symm ⟨z, hz⟩,
        (τ.symm ⟨z, hz⟩).isLt.trans_eq hi_val.symm,
        congrArg Subtype.val (τ.apply_symm_apply ⟨z, hz⟩)⟩⟩
    have hCi : C i = T ∪ Y := by dsimp only [C, S]; split_ifs; rw [hY_eq]
    rw [hCi]; exact hT_col

private theorem exists_good_mono_boolCube_or_yChain_aux {Z : Type*} [DecidableEq Z] :
    ∀ (k : ℕ) {X Y : Finset Z}, Disjoint X Y → ∀ (τ : Fin k ≃ ↥Y)
      (χ : Finset Z → Bool) (c : Bool),
      (∃ f : Finset ↥X ↪o Finset Z,
        (∀ S, f S ⊆ X ∪ Y) ∧ IsGoodBooleanEmbedding X f ∧ ∀ S, χ (f S) = c) ∨
      (∃ C : Fin (k + 1) → Finset Z, IsYChain X Y τ C ∧ ∀ i, χ (C i) = !c)
  | 0, X, _, _, _, χ, c => by
    by_cases hAll : ∀ S : Finset ↥X, χ (S.map ⟨Subtype.val, Subtype.val_injective⟩) = c
    · left
      let emb : Finset ↥X ↪o Finset Z :=
        ⟨⟨fun S ↦ S.map ⟨Subtype.val, Subtype.val_injective⟩,
          Finset.map_injective ⟨Subtype.val, Subtype.val_injective⟩⟩,
          fun {_ _} ↦ Finset.map_subset_map⟩
      refine ⟨emb, fun S ↦ ?_, fun S ↦ ?_, hAll⟩
      · refine Finset.Subset.trans (fun z hz ↦ ?_) Finset.subset_union_left
        obtain ⟨x, -, rfl⟩ := Finset.mem_map.mp hz; exact x.2
      · refine Finset.inter_eq_left.mpr fun z hz ↦ ?_
        obtain ⟨x, -, rfl⟩ := Finset.mem_map.mp hz; exact x.2
    · right; push Not at hAll; obtain ⟨S₀, hS₀⟩ := hAll
      have hcol : χ (S₀.map ⟨Subtype.val, Subtype.val_injective⟩) = !c := by
        cases hc : χ (S₀.map ⟨Subtype.val, Subtype.val_injective⟩) <;> cases c <;> simp_all
      let S : Fin 1 → Finset Z := fun _ ↦ S₀.map ⟨Subtype.val, Subtype.val_injective⟩
      have hSX : ∀ i, S i ⊆ X := fun _ z hz ↦ by
        obtain ⟨x, -, rfl⟩ := Finset.mem_map.mp hz; exact x.2
      refine ⟨S, ⟨S, fun _ _ _ ↦ le_rfl, hSX, fun i ↦ ?_⟩, fun _ ↦ hcol⟩
      have hemp : (Finset.univ.filter fun j : Fin 0 ↦ j.val < i.val) = ∅ := by
        ext j; exact j.elim0
      rw [hemp, Finset.map_empty, Finset.union_empty]
  | k + 1, X, Y, hXY, τ, χ, c => by
    let Y' : Finset Z := Y.erase (τ (Fin.last k)).1
    have hXY' : Disjoint X Y' := hXY.mono_right (Finset.erase_subset _ _)
    let τ' := yChainEraseEquiv τ
    let Pbad : Finset Z → Prop := fun A ↦
      χ A = !c ∧ ∃ T : Finset Z, T ⊆ X ∧ A ∩ X ⊆ T ∧ χ (T ∪ Y) = !c
    let decP : DecidablePred Pbad := Classical.decPred Pbad
    let χ' : Finset Z → Bool := fun A ↦ @ite _ (Pbad A) (decP A) (!c) c
    have hχ'_not : ∀ A, χ' A = !c ↔ Pbad A := fun A ↦ by
      dsimp only [χ']; split_ifs with h
      · exact iff_of_true rfl h
      · exact iff_of_false (by cases c <;> decide) h
    rcases exists_good_mono_boolCube_or_yChain_aux k hXY' τ' χ' c with
      ⟨f, hf_sub, hf_good, hf_col⟩ | ⟨C', hC', hC'_col⟩
    · left
      refine yChainLiftCube hXY (Finset.erase_subset _ Y) χ c f hf_sub hf_good ?_
      intro S hcol' T hTX hinter hEq
      have hnot_eq : χ' (f S) ≠ !c := by rw [hf_col S]; cases c <;> decide
      exact hnot_eq ((hχ'_not (f S)).mpr ⟨hcol', T, hTX, hinter, hEq⟩)
    · right
      exact yChainExtend hXY τ χ c C' hC' (fun i ↦ ((hχ'_not _).mp (hC'_col i)).1)
        ((hχ'_not _).mp (hC'_col (Fin.last k))).2

/-- Good Boolean-embedding strengthening of the Grósz–Methuku–Tompkins / Axenovich–Winter
chain-vs-Boolean dichotomy. -/
theorem exists_good_mono_boolCube_or_yChain {Z : Type*} [DecidableEq Z] {X Y : Finset Z}
    (hXY : Disjoint X Y) (τ : Fin Y.card ≃ ↥Y) (χ : Finset Z → Bool) (c : Bool) :
    (∃ f : Finset ↥X ↪o Finset Z,
      (∀ S, f S ⊆ X ∪ Y) ∧ IsGoodBooleanEmbedding X f ∧ ∀ S, χ (f S) = c) ∨
    (∃ C : Fin Y.card.succ → Finset Z, IsYChain X Y τ C ∧ ∀ i, χ (C i) = !c) :=
  exists_good_mono_boolCube_or_yChain_aux Y.card hXY τ χ c

/-- Grósz–Methuku–Tompkins / Axenovich–Winter chain-vs-Boolean dichotomy: given disjoint
`X Y : Finset Z` with an ordering `τ : Fin Y.card ≃ ↥Y` and a 2-coloring `χ : Finset Z → Bool`,
either there is a `c`-monochromatic Boolean cube of dimension `X.card` inside `X ∪ Y`, or there
is a `!c`-monochromatic `Y`-chain of length `Y.card + 1`. -/
theorem exists_mono_boolCube_or_yChain {Z : Type*} [DecidableEq Z] {X Y : Finset Z}
    (hXY : Disjoint X Y) (τ : Fin Y.card ≃ ↥Y) (χ : Finset Z → Bool) (c : Bool) :
    (∃ f : Finset (Fin X.card) ↪o Finset Z, (∀ s, f s ⊆ X ∪ Y) ∧ ∀ s, χ (f s) = c) ∨
    (∃ C : Fin Y.card.succ → Finset Z, IsYChain X Y τ C ∧ ∀ i, χ (C i) = !c) := by
  rcases exists_good_mono_boolCube_or_yChain hXY τ χ c with
    ⟨f, hf_sub, -, hf_col⟩ | ⟨C, hC, hC_col⟩
  · left
    let e := (finsetOrderIsoOfEquiv X.equivFin.symm).toOrderEmbedding
    exact ⟨e.trans f, fun s ↦ hf_sub (e s), fun s ↦ hf_col (e s)⟩
  · right; exact ⟨C, hC, hC_col⟩

/-- Boolean interval version of `Order.exists_mono_boolCube_or_yChain` inside `Set.Icc A B` for
disjoint subsets `X, Y` with `X ∪ Y ⊆ B \ A`. -/
theorem exists_mono_boolCube_or_yChain_Icc {Z : Type*} [DecidableEq Z]
    {A B X Y : Finset Z} (hAB : A ⊆ B) (hXY : Disjoint X Y) (hsub : X ∪ Y ⊆ B \ A)
    (τ : Fin Y.card ≃ ↥Y) (χ : Finset Z → Bool) (c : Bool) :
    (∃ f : Finset (Fin X.card) ↪o Finset Z,
      (∀ s, f s ∈ Set.Icc A B) ∧ ∀ s, χ (f s) = c) ∨
    (∃ C : Fin Y.card.succ → Finset Z,
      IsYChain X Y τ C ∧ (∀ i, A ∪ C i ∈ Set.Icc A B) ∧
        StrictMono (fun i ↦ A ∪ C i) ∧ ∀ i, χ (A ∪ C i) = !c) := by
  rcases exists_mono_boolCube_or_yChain hXY τ (fun S ↦ χ (A ∪ S)) c with
    ⟨f, hf_sub, hf_col⟩ | ⟨C, hC, hC_col⟩
  · left
    refine ⟨OrderEmbedding.ofMapLEIff (fun s ↦ A ∪ f s) (fun s₁ s₂ ↦ ?_), fun s ↦ ?_, hf_col⟩
    · refine ⟨fun h ↦ f.le_iff_le.mp fun z hz ↦ ?_,
        fun hs ↦ Finset.union_subset_union le_rfl (f.monotone hs)⟩
      have hzA : z ∉ A := (Finset.mem_sdiff.mp (hsub (hf_sub s₁ hz))).2
      exact (Finset.mem_union.mp (h (Finset.mem_union_right A hz))).resolve_left hzA
    · exact ⟨Finset.subset_union_left,
        Finset.union_subset hAB fun z hz ↦ (Finset.mem_sdiff.mp (hsub (hf_sub s hz))).1⟩
  · right
    refine ⟨C, hC, fun i ↦ ⟨Finset.subset_union_left,
      Finset.union_subset hAB fun z hz ↦ (Finset.mem_sdiff.mp (hsub (hC.subset_union i hz))).1⟩,
      fun i₁ i₂ hij ↦ ?_, hC_col⟩
    have hss : C i₁ ⊂ C i₂ := hC.strictMono hXY hij
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.union_subset_union le_rfl hss.subset,
      fun heq ↦ ?_⟩
    obtain ⟨z, hz2, hz1⟩ := Finset.not_subset.mp hss.not_ge
    have hzA : z ∉ A := (Finset.mem_sdiff.mp (hsub (hC.subset_union i₂ hz2))).2
    have hz_in : z ∈ A ∪ C i₁ := by
      dsimp only at heq; rw [heq]; exact Finset.mem_union_right A hz2
    exact (Finset.mem_union.mp hz_in).elim hzA hz1

/-- Every 2-coloring `χ : Finset (Fin (n + k)) → Bool` yields either a `c`-monochromatic
induced copy of `Finset (Fin n)` or a `!c`-monochromatic induced chain `Fin (k + 1)`. -/
theorem exists_mono_boolCube_or_chain (n k : ℕ) (χ : Finset (Fin (n + k)) → Bool) (c : Bool) :
    HasMonoPosetCopy (Finset (Fin n)) χ c ∨ HasMonoPosetCopy (Fin (k + 1)) χ (!c) := by
  let embX : Fin n ↪ Fin (n + k) :=
    ⟨fun i ↦ ⟨i.val, by omega⟩, fun _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin (n + k) → ℕ) h)⟩
  let embY : Fin k ↪ Fin (n + k) :=
    ⟨fun j ↦ ⟨n + j.val, by omega⟩, fun _ _ h ↦ by
      have hval := congrArg (Fin.val : Fin (n + k) → ℕ) h; dsimp at hval; exact Fin.ext (by omega)⟩
  let X : Finset (Fin (n + k)) := Finset.univ.map embX
  let Y : Finset (Fin (n + k)) := Finset.univ.map embY
  have hXY : Disjoint X Y := by
    rw [Finset.disjoint_left]; intro z hzX hzY
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hzX
    obtain ⟨j, -, hj⟩ := Finset.mem_map.mp hzY
    have hi := i.isLt; have hval : n + j.val = i.val := congrArg Fin.val hj; omega
  have hX_card : X.card = n := by simp [X]
  have hY_card : Y.card = k := by simp [Y]
  rcases exists_mono_boolCube_or_yChain hXY Y.equivFin.symm χ c with
    ⟨f, -, hf_col⟩ | ⟨C, hC, hC_col⟩
  · left
    let e := (finsetOrderIsoOfEquiv (finCastOrderIso hX_card.symm).toEquiv).toOrderEmbedding
    exact ⟨e.trans f, fun s ↦ hf_col (e s)⟩
  · right
    let e := (finCastOrderIso (congrArg Nat.succ hY_card.symm)).toOrderEmbedding
    exact ⟨e.trans (hC.toOrderEmbedding hXY), fun i ↦ hC_col (e i)⟩

end YChainAndDichotomy

/-! ### 4. Axenovich–Walzer Multi-Layer Embedding -/

section MultiLayerEmbedding

/-- Axenovich–Walzer multi-layer embedding: for any finite partial order `P` equipped with a
2-coloring `cP : P → Bool` and any `n : ℕ`, every 2-coloring of
`Finset (Fin (posetDepth P * n + booleanDim P))` contains either a color-preserving induced copy of
`(P, cP)` or a monochromatic copy of `Finset (Fin n)` in color `!(cP x)` for some `x : P`. -/
theorem exists_coloredPoset_or_mono_boolCube {P : Type*} [PartialOrder P] [Fintype P]
    (cP : P → Bool) (n : ℕ)
    (χ : Finset (Fin (posetDepth P * n + booleanDim P)) → Bool) :
    (∃ f : P ↪o Finset (Fin (posetDepth P * n + booleanDim P)), ∀ x, χ (f x) = cP x) ∨
      (∃ x : P, HasMonoPosetCopy (Finset (Fin n)) χ (!(cP x))) := by
  by_cases hCube : ∃ x : P, HasMonoPosetCopy (Finset (Fin n)) χ (!(cP x))
  · exact Or.inr hCube
  · left; push Not at hCube
    let d := posetDepth P; let m := booleanDim P; let N := d * n + m
    obtain ⟨φ₀⟩ := hasPosetPattern_iff_nonempty_orderEmbedding.mp (hasPosetPattern_booleanDim P)
    let baseEmb : Fin m ↪ Fin N :=
      ⟨fun j ↦ ⟨d * n + j.val, by omega⟩, fun _ _ h ↦ by
        have hval := congrArg (Fin.val : Fin N → ℕ) h; dsimp at hval; exact Fin.ext (by omega)⟩
    let φ : P ↪o Finset (Fin N) := φ₀.trans
      ⟨⟨fun s ↦ s.map baseEmb, Finset.map_injective baseEmb⟩, fun {_ _} ↦ Finset.map_subset_map⟩
    let B : Finset (Fin N) := Finset.univ.map baseEmb
    have hφ_sub : ∀ x : P, φ x ⊆ B := fun x i hi ↦ by
      change i ∈ (φ₀ x).map baseEmb at hi
      obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hi
      exact Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩
    let blockEmb (t : ℕ) (ht : 1 ≤ t ∧ t ≤ d) : Fin n ↪ Fin N :=
      ⟨fun j ↦ ⟨(t - 1) * n + j.val, by
        have h1 : t * n ≤ d * n := Nat.mul_le_mul_right n ht.2
        have h2 : (t - 1) * n + n = t * n := by rw [← Nat.add_one_mul, Nat.sub_add_cancel ht.1]
        have hj := j.isLt; omega⟩,
       fun _ _ h ↦ by
         have hval := congrArg (Fin.val : Fin N → ℕ) h; dsimp at hval; exact Fin.ext (by omega)⟩
    let M (t : ℕ) : Finset (Fin N) :=
      if ht : 1 ≤ t ∧ t ≤ d then Finset.univ.map (blockEmb t ht) else ∅
    have hM_card : ∀ {t : ℕ}, 1 ≤ t → t ≤ d → (M t).card = n := fun ht1 ht2 ↦ by
      simp [M, ht1, ht2]
    have hM_lt : ∀ {t : ℕ} {i : Fin N}, i ∈ M t → (t - 1) * n ≤ i.val ∧ i.val < t * n := by
      intro t i hi; by_cases ht : 1 ≤ t ∧ t ≤ d
      · simp only [M, ht, ↓reduceDIte, Finset.mem_map, Finset.mem_univ, true_and] at hi
        obtain ⟨j, rfl⟩ := hi
        have h2 : (t - 1) * n + n = t * n := by rw [← Nat.add_one_mul, Nat.sub_add_cancel ht.1]
        have hj := j.isLt
        have hval : (blockEmb t ht j).val = (t - 1) * n + j.val := rfl
        exact ⟨hval ▸ Nat.le_add_right _ _, by omega⟩
      · simp [M, ht] at hi
    have hM_lt_dn : ∀ {t : ℕ} {i : Fin N}, 1 ≤ t → t ≤ d → i ∈ M t → i.val < d * n :=
      fun _ ht2 hi ↦ lt_of_lt_of_le (hM_lt hi).2 (Nat.mul_le_mul_right n ht2)
    have hM_disj : ∀ {t u : ℕ}, t ≠ u → Disjoint (M t) (M u) := fun {t u} hne ↦ by
      rw [Finset.disjoint_left]; intro i hit hiu
      have ht := hM_lt hit; have hu := hM_lt hiu
      rcases lt_or_gt_of_ne hne with htu | hut
      · have hle : t ≤ u - 1 := Nat.le_pred_of_lt htu
        have hmul : t * n ≤ (u - 1) * n := Nat.mul_le_mul_right n hle
        omega
      · have hle : u ≤ t - 1 := Nat.le_pred_of_lt hut
        have hmul : u * n ≤ (t - 1) * n := Nat.mul_le_mul_right n hle
        omega
    have hB_ge : ∀ {i : Fin N}, i ∈ B → d * n ≤ i.val := fun hi ↦ by
      simp only [B, Finset.mem_map, Finset.mem_univ, true_and] at hi
      obtain ⟨j, rfl⟩ := hi; exact Nat.le_add_right _ _
    let tail (t : ℕ) : Finset (Fin N) := ((Finset.range (d + 1)).filter fun u ↦ t < u).biUnion M
    let base (x : P) : Finset (Fin N) := φ x ∪ tail (posetPointDepth x)
    have hA_exists : ∀ x : P, ∃ A : Finset (Fin N),
        A ⊆ M (posetPointDepth x) ∧ χ (base x ∪ A) = cP x := fun x ↦ by
      by_contra hnone; push Not at hnone
      let tx := posetPointDepth x
      have htx1 : 1 ≤ tx := one_le_posetPointDepth x
      have htx2 : tx ≤ d := posetPointDepth_le_posetDepth x
      have hdisj_BM : Disjoint (base x) (M tx) := by
        rw [Finset.disjoint_left]; intro i hiB hiM
        have hi_lt : i.val < d * n := hM_lt_dn htx1 htx2 hiM
        rcases Finset.mem_union.mp hiB with hiφ | hiTail
        · have hi_ge := hB_ge (hφ_sub x hiφ); omega
        · simp only [tail, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range] at hiTail
          obtain ⟨u, hu, hiu⟩ := hiTail
          exact Finset.disjoint_left.mp (hM_disj (Nat.ne_of_gt hu.2)) hiu hiM
      have hsub : base x ⊆ base x ∪ M tx := Finset.subset_union_left
      have hcard_diff : (base x ∪ M tx).card - (base x).card = n := by
        rw [Finset.card_union_of_disjoint hdisj_BM, Nat.add_sub_cancel_left]
        exact hM_card htx1 htx2
      let isoIcc := (booleanIccOrderIsoFin hsub).symm
      let embCast :=
        (finsetOrderIsoOfEquiv (finCastOrderIso hcard_diff.symm).toEquiv).toOrderEmbedding
      let g : Finset (Fin n) ↪o Finset (Fin N) :=
        (embCast.trans isoIcc.toOrderEmbedding).trans
          ⟨⟨Subtype.val, Subtype.val_injective⟩, Iff.rfl⟩
      refine hCube x ⟨g, fun s ↦ ?_⟩
      have hg_mem : g s ∈ Set.Icc (base x) (base x ∪ M tx) := (isoIcc (embCast s)).2
      have hA_sub : g s \ base x ⊆ M tx := fun z hz ↦ by
        obtain ⟨hz1, hz2⟩ := Finset.mem_sdiff.mp hz
        exact (Finset.mem_union.mp (hg_mem.2 hz1)).resolve_left hz2
      have hcol_ne := hnone (g s \ base x) hA_sub
      rw [Finset.union_sdiff_of_subset hg_mem.1] at hcol_ne
      cases hval : χ (g s) <;> cases hc : cP x <;> simp_all
    let A : P → Finset (Fin N) := fun x ↦ (hA_exists x).choose
    have hA_sub : ∀ x : P, A x ⊆ M (posetPointDepth x) := fun x ↦ (hA_exists x).choose_spec.1
    have hA_col : ∀ x : P, χ (base x ∪ A x) = cP x := fun x ↦ (hA_exists x).choose_spec.2
    let fFun : P → Finset (Fin N) := fun x ↦ base x ∪ A x
    refine ⟨OrderEmbedding.ofMapLEIff fFun fun x y ↦ ?_, hA_col⟩
    constructor
    · intro hsub
      refine φ.le_iff_le.mp fun i hi ↦ ?_
      have hi_f : i ∈ fFun y := hsub (Finset.mem_union_left _ (Finset.mem_union_left _ hi))
      have hi_B : d * n ≤ i.val := hB_ge (hφ_sub x hi)
      rcases Finset.mem_union.mp hi_f with hiBase | hiA
      · rcases Finset.mem_union.mp hiBase with hiφ | hiTail
        · exact hiφ
        · exfalso
          simp only [tail, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range] at hiTail
          obtain ⟨u, hu, hiu⟩ := hiTail
          have hlt := hM_lt_dn (Nat.one_le_of_lt hu.2) (Nat.lt_succ_iff.mp hu.1) hiu; omega
      · exfalso
        have hlt := hM_lt_dn (one_le_posetPointDepth y) (posetPointDepth_le_posetDepth y)
          (hA_sub y hiA)
        omega
    · intro hxy
      rcases eq_or_ne x y with rfl | hne
      · exact le_rfl
      · have hdepth : posetPointDepth y < posetPointDepth x :=
          Nat.lt_of_succ_le (posetPointDepth_strict_anti (lt_of_le_of_ne hxy hne))
        have htail_sub : tail (posetPointDepth x) ⊆ tail (posetPointDepth y) := fun i hi ↦ by
          simp only [tail, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range] at hi ⊢
          obtain ⟨u, hu, hiu⟩ := hi; exact ⟨u, ⟨hu.1, hdepth.trans hu.2⟩, hiu⟩
        have hMx_sub : M (posetPointDepth x) ⊆ tail (posetPointDepth y) := fun i hi ↦ by
          simp only [tail, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range]
          exact ⟨posetPointDepth x, ⟨Nat.lt_succ_of_le (posetPointDepth_le_posetDepth x),
            hdepth⟩, hi⟩
        refine Finset.union_subset (Finset.union_subset
          ((φ.monotone hxy).trans (Finset.subset_union_left.trans Finset.subset_union_left))
          (htail_sub.trans (Finset.subset_union_right.trans Finset.subset_union_left)))
          ((hA_sub x).trans (hMx_sub.trans
            (Finset.subset_union_right.trans Finset.subset_union_left)))

end MultiLayerEmbedding

/-! ### 5. Nontrivial Positive and Negative Witnesses -/

section Witnesses

/-- Exact Boolean 2-dimension of `DiamondPoset 2`: `booleanDim (DiamondPoset 2) = 2`. -/
theorem booleanDim_diamondPoset_two : booleanDim (DiamondPoset 2) = 2 := by
  refine le_antisymm
    (booleanDim_le_iff.mpr (hasPosetPattern_iff_nonempty_orderEmbedding.mpr
      ⟨DiamondPoset.orderIsoFinsetFinTwo.toOrderEmbedding⟩))
    (le_booleanDim_iff.mpr fun m hm hpat ↦ ?_)
  obtain ⟨f⟩ := hasPosetPattern_iff_nonempty_orderEmbedding.mp hpat
  have hcard := Fintype.card_le_of_injective f f.injective
  simp only [DiamondPoset.card, Fintype.card_finset, Fintype.card_fin] at hcard
  have hm_cases : m = 0 ∨ m = 1 := by omega
  rcases hm_cases with rfl | rfl <;> omega

/-- Exact Boolean 2-dimension of the 4-element chain `Fin 4`: `booleanDim (Fin 4) = 3`. -/
theorem booleanDim_fin_four : booleanDim (Fin 4) = 3 := booleanDim_fin_succ 3

/-- Concrete nontrivial positive witness for `Order.IsGoodBooleanEmbedding` on `Z = Fin 3` and
`X = {0, 1}`, using the extra coordinate `2 ∉ X`. -/
theorem isGoodBooleanEmbedding_nontrivial_witness :
    ∃ (X : Finset (Fin 3)) (φ : Finset ↥X ↪o Finset (Fin 3)),
      X.card = 2 ∧ IsGoodBooleanEmbedding X φ ∧ ∃ S : Finset ↥X, ¬ φ S ⊆ X := by
  classical
  let X : Finset (Fin 3) := {0, 1}
  let x1 : ↥X := ⟨1, by decide⟩
  let φFun : Finset ↥X → Finset (Fin 3) := fun S ↦
    S.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ if x1 ∈ S then {2} else ∅
  have hφ_good : ∀ S : Finset ↥X, φFun S ∩ X = S.map ⟨Subtype.val, Subtype.val_injective⟩ := by
    intro S; ext z
    simp only [φFun, Finset.mem_inter, Finset.mem_union, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨⟨u, huS, rfl⟩ | hz2, hzX⟩
      · exact ⟨u, huS, rfl⟩
      · split_ifs at hz2 with hx1
        · rw [Finset.mem_singleton.mp hz2] at hzX; exact absurd hzX (by decide)
        · exact absurd hz2 (Finset.notMem_empty z)
    · rintro ⟨u, huS, rfl⟩; exact ⟨Or.inl ⟨u, huS, rfl⟩, u.2⟩
  let φ : Finset ↥X ↪o Finset (Fin 3) := OrderEmbedding.ofMapLEIff φFun fun S₁ S₂ ↦ by
    constructor
    · intro hsub
      have hinter := Finset.inter_subset_inter hsub (le_refl X)
      rw [hφ_good S₁, hφ_good S₂] at hinter; exact Finset.map_subset_map.mp hinter
    · intro hsub
      refine Finset.union_subset_union (Finset.map_subset_map.mpr hsub) ?_
      split_ifs with h1 h2 h2
      exacts [le_rfl, absurd (hsub h1) h2, Finset.empty_subset _, le_rfl]
  refine ⟨X, φ, by decide, hφ_good, {x1}, fun hsub ↦ ?_⟩
  have h2mem : (2 : Fin 3) ∈ φ {x1} := by change (2 : Fin 3) ∈ φFun {x1}; simp [φFun]
  exact absurd (hsub h2mem) (by decide)

/-- Concrete negative witness showing an order embedding `Finset ↥X ↪o Finset (Fin 2)` need not
satisfy `Order.IsGoodBooleanEmbedding` (even when `X = {0, 1}` and `φ` is an order isomorphism).
-/
theorem not_isGoodBooleanEmbedding_swap_witness :
    ∃ (X : Finset (Fin 2)) (φ : Finset ↥X ↪o Finset (Fin 2)),
      X.card = 2 ∧ ¬ IsGoodBooleanEmbedding X φ := by
  let X : Finset (Fin 2) := {0, 1}
  let swap : Finset ↥X ≃o Finset (Fin 2) :=
    finsetOrderIsoOfEquiv
      { toFun := fun x ↦ if x.1 = 0 then 1 else 0
        invFun := fun y ↦ ⟨if y = 0 then 1 else 0, by
          by_cases hy : y = 0
          · simp [hy, X]
          · have hy1 : y = 1 := by omega
            simp [hy1, X]⟩
        left_inv := fun ⟨x, hx⟩ ↦ by
          apply Subtype.ext
          by_cases hx0 : x = 0
          · simp [hx0]
          · have hx1 : x = 1 := by omega
            simp [hx1]
        right_inv := fun y ↦ by
          by_cases hy0 : y = 0
          · simp [hy0]
          · have hy1 : y = 1 := by omega
            simp [hy1] }
  refine ⟨X, swap.toOrderEmbedding, by decide, fun hgood ↦ ?_⟩
  let x0 : ↥X := ⟨0, by decide⟩
  have hmem : Finset.map ⟨Subtype.val, Subtype.val_injective⟩ {x0} =
      swap.toOrderEmbedding {x0} ∩ X := (hgood {x0}).symm
  have h0in : (0 : Fin 2) ∈ swap.toOrderEmbedding {x0} ∩ X := by rw [← hmem]; simp [x0]
  have h0_swap : (0 : Fin 2) ∈ swap {x0} := (Finset.mem_inter.mp h0in).1
  dsimp only [swap] at h0_swap; rw [finsetOrderIsoOfEquiv_apply] at h0_swap
  simp [x0] at h0_swap

/-- Concrete positive witness for the first branch of `Order.exists_mono_boolCube_or_chain`:
under `χ(A) = decide (A.card ≠ 3)` on `Finset (Fin 3)`, `Finset (Fin 2)` appears in color `true`.
-/
theorem exists_mono_boolCube_or_chain_witness_cube :
    HasMonoPosetCopy (Finset (Fin 2))
      (fun A : Finset (Fin 3) ↦ decide (A.card ≠ 3)) true ∧
    ¬ HasMonoPosetCopy (Fin 2)
      (fun A : Finset (Fin 3) ↦ decide (A.card ≠ 3)) false := by
  constructor
  · refine ⟨finsetFinCastLE (by decide : 2 ≤ 3), fun s ↦ ?_⟩
    rw [decide_eq_true_iff]
    have hcard : (finsetFinCastLE (by decide : 2 ≤ 3) s).card ≤ 2 := by
      rw [finsetFinCastLE_apply, Finset.card_map]; simpa using Finset.card_le_univ s
    omega
  · rintro ⟨g, hg⟩
    have h0 : (g 0).card = 3 := by simpa using hg 0
    have h1 : (g 1).card = 3 := by simpa using hg 1
    have hlt := Finset.card_lt_card (g.lt_iff_lt.mpr (by decide : (0 : Fin 2) < 1))
    omega

/-- Concrete positive witness for the second branch of `Order.exists_mono_boolCube_or_chain`:
under `χ(A) = decide (A.card ≤ 1)` on `Finset (Fin 3)`, a `false`-chain `Fin 2` appears while no
`true`-colored `Finset (Fin 2)` exists. -/
theorem exists_mono_boolCube_or_chain_witness_chain :
    ¬ HasMonoPosetCopy (Finset (Fin 2))
      (fun A : Finset (Fin 3) ↦ decide (A.card ≤ 1)) true ∧
    HasMonoPosetCopy (Fin 2)
      (fun A : Finset (Fin 3) ↦ decide (A.card ≤ 1)) false := by
  constructor
  · rintro ⟨f, hf⟩
    have hc1 := Finset.card_lt_card (f.lt_iff_lt.mpr (by decide : (∅ : Finset (Fin 2)) < {0}))
    have hc2 := Finset.card_lt_card (f.lt_iff_lt.mpr (by decide : ({0} : Finset (Fin 2)) < {0, 1}))
    have h02 : (f {0, 1}).card ≤ 1 := by simpa using hf {0, 1}
    omega
  · let gFun : Fin 2 → Finset (Fin 3) := fun i ↦ if i = 0 then {0, 1} else {0, 1, 2}
    refine ⟨OrderEmbedding.ofStrictMono gFun fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · by_cases hi0 : i = 0 <;> by_cases hj0 : j = 0
      · subst hi0 hj0; exact absurd hij (lt_irrefl _)
      · have hj1 : j = 1 := by omega
        subst hi0 hj1; change ({0, 1} : Finset (Fin 3)) ⊂ {0, 1, 2}; decide
      · have hi1 : i = 1 := by omega
        subst hi1 hj0; exact absurd hij (by decide)
      · have hi1 : i = 1 := by omega
        have hj1 : j = 1 := by omega
        subst hi1 hj1; exact absurd hij (lt_irrefl _)
    · by_cases hi0 : i = 0
      · subst hi0; decide
      · have hi1 : i = 1 := by omega
        subst hi1; decide

/-- Sharpness of `Order.exists_mono_boolCube_or_chain`: whenever `0 < n + k`, reducing the ambient
dimension by `1` to `n + k - 1` fails to force either a `true`-monochromatic `Finset (Fin n)` or a
`false`-monochromatic chain `Fin (k + 1)`. -/
theorem not_exists_mono_boolCube_or_chain_pred {n k : ℕ} (hnk : 0 < n + k) :
    ∃ χ : Finset (Fin (n + k - 1)) → Bool,
      ¬ HasMonoPosetCopy (Finset (Fin n)) χ true ∧
      ¬ HasMonoPosetCopy (Fin (k + 1)) χ false := by
  let χ : Finset (Fin (n + k - 1)) → Bool := fun A ↦ decide (k ≤ A.card)
  refine ⟨χ, ?_, ?_⟩
  · rintro ⟨f, hf⟩
    let c := finPrefixChainEmbedding n
    have hcomp : StrictMono (f ∘ c) := f.strictMono.comp c.strictMono
    have hstep : ∀ i : Fin (n + 1), (f (c 0)).card + i.val ≤ (f (c i)).card := by
      intro i; rcases i with ⟨m, hm⟩
      induction m with
      | zero => simp
      | succ m ih =>
        have hlt := Finset.card_lt_card
          (hcomp (show (⟨m, Nat.lt_of_succ_lt hm⟩ : Fin (n + 1)) < ⟨m + 1, hm⟩ from
            Nat.lt_succ_self m))
        dsimp only [Function.comp_apply] at hlt
        have hm_le := ih (Nat.lt_of_succ_lt hm); dsimp at hm_le ⊢; omega
    have hk_le : k ≤ (f (c 0)).card := by simpa [χ] using hf (c 0)
    have hlast := hstep (Fin.last n)
    have htop : (f (c (Fin.last n))).card ≤ n + k - 1 := by
      simpa using Finset.card_le_univ (f (c (Fin.last n)))
    simp only [Fin.val_last] at hlast; omega
  · rintro ⟨g, hg⟩
    have hlast_le := strictMono_val_le_card g.strictMono (Fin.last k)
    have hcol : (g (Fin.last k)).card < k := by simpa [χ] using hg (Fin.last k)
    simp only [Fin.val_last] at hlast_le; omega

/-- Concrete numerical failure witness of `Order.exists_mono_boolCube_or_chain` when `n + k` is
reduced by `1` at `(n, k) = (2, 1)`. -/
theorem not_exists_mono_boolCube_or_chain_two_one :
    ∃ χ : Finset (Fin 2) → Bool,
      ¬ HasMonoPosetCopy (Finset (Fin 2)) χ true ∧
      ¬ HasMonoPosetCopy (Fin 2) χ false :=
  not_exists_mono_boolCube_or_chain_pred (n := 2) (k := 1) (by decide)

/-- Concrete positive witness for `Order.exists_coloredPoset_or_mono_boolCube` on the nontrivial
2-colored diamond `DiamondPoset 2` under cardinality-parity coloring. -/
theorem exists_coloredPoset_or_mono_boolCube_diamondPoset_two_witness :
    ∃ f : DiamondPoset 2 ↪o Finset (Fin (posetDepth (DiamondPoset 2) * 1 +
        booleanDim (DiamondPoset 2))),
      ∀ x, decide ((f x).card % 2 = 1) =
        match x with | .bot => false | .mid _ => true | .top => false := by
  have hd : 2 ≤ posetDepth (DiamondPoset 2) * 1 + booleanDim (DiamondPoset 2) := by
    rw [booleanDim_diamondPoset_two]; omega
  refine ⟨DiamondPoset.orderIsoFinsetFinTwo.toOrderEmbedding.trans (finsetFinCastLE hd), ?_⟩
  intro x
  simp only [RelEmbedding.coe_trans, Function.comp_apply, OrderIso.coe_toOrderEmbedding,
    finsetFinCastLE_apply, Finset.card_map]
  cases x with
  | bot => simp
  | mid i =>
    by_cases hi0 : i = 0
    · subst hi0; simp
    · have hi1 : i = 1 := by omega
      subst hi1; simp
  | top => simp

end Witnesses

end Order
