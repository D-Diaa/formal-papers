module

public import PaperLib.Combinatorics.CentralSet.OrderedWord
public import PaperLib.Combinatorics.CentralSet.StoneCech

/-!
# Prefix-Closed Coloring Trees and Beiglboeck's Tree Lemma

Develops prefix-closed trees `Set.IsPrefixClosedTree` on `List S`, successor sets
`Set.Tree.succSet`, Beiglboeck's inductive large sets `Combinatorics.beiglboeckB`, the base
covering lemma `Combinatorics.exists_mem_beiglboeckB_empty`, and the multiplicative and additive
Beiglboeck coloring tree lemmas (`Combinatorics.exists_tree_beiglboeck`,
`Combinatorics.exists_addTree_beiglboeck`) in Lean with standard Lean axioms.

## Main declarations

- `Set.IsPrefixClosedTree`, `Set.isPrefixClosedTree_def`, `Set.isPrefixClosedTree_iff`,
  `Set.Tree.succSet`, `Set.Tree.succSet_def`, `Set.Tree.mem_succSet_iff`: prefix-closed trees
  on finite sequences and their one-step extension sets.
- `Combinatorics.beiglboeckB`, `Combinatorics.beiglboeckB_def`, `Combinatorics.beiglboeckB_zero`,
  `Combinatorics.beiglboeckB_succ`: Beiglboeck's inductive large subsets associated with a
  nonprincipal ultrafilter and finite hypergraph covering.
- `Combinatorics.exists_mem_beiglboeckB_empty`, `Combinatorics.exists_tree_beiglboeck`,
  `Combinatorics.exists_addTree_beiglboeck`: Beiglboeck's base covering lemma and multiplicative
  and additive semigroup coloring tree lemmas.
-/

@[expose] public section

namespace Set

/-- Prefix-closed tree predicate on `List S`: `[] ∈ T` and `T` is closed under list prefixes. -/
def IsPrefixClosedTree {S : Type*} (T : Set (List S)) : Prop :=
  [] ∈ T ∧ ∀ ⦃u v : List S⦄, u <+: v → v ∈ T → u ∈ T

/-- Definitional unfolding of `Set.IsPrefixClosedTree`. -/
theorem isPrefixClosedTree_def {S : Type*} (T : Set (List S)) :
    IsPrefixClosedTree T = ([] ∈ T ∧ ∀ ⦃u v : List S⦄, u <+: v → v ∈ T → u ∈ T) := rfl

/-- Unfolding equivalence for `Set.IsPrefixClosedTree`. -/
@[simp, grind =] theorem isPrefixClosedTree_iff {S : Type*} {T : Set (List S)} :
    IsPrefixClosedTree T ↔ [] ∈ T ∧ ∀ ⦃u v : List S⦄, u <+: v → v ∈ T → u ∈ T := Iff.rfl

/-- The *successor set* `{s : S | w ++ [s] ∈ T}` of extensions of `w` inside `T`. -/
def Tree.succSet {S : Type*} (T : Set (List S)) (w : List S) : Set S := {s : S | w ++ [s] ∈ T}

/-- Definitional unfolding of `Set.Tree.succSet`. -/
theorem Tree.succSet_def {S : Type*} (T : Set (List S)) (w : List S) :
    Tree.succSet T w = {s : S | w ++ [s] ∈ T} := rfl

/-- Membership characterization for `Set.Tree.succSet`. -/
@[simp, grind =] theorem Tree.mem_succSet_iff {S : Type*} {T : Set (List S)} {w : List S}
    {s : S} : s ∈ Tree.succSet T w ↔ w ++ [s] ∈ T := Iff.rfl

end Set

namespace Combinatorics

section Beiglboeck

/-- Beiglboeck's inductive large sets $B_d(E, i)$ associated with an ultrafilter `e` and family
`A : Fin r → Set (Finset S)`. -/
def beiglboeckB {S : Type*} [DecidableEq S] {r : ℕ} (e : Ultrafilter S)
    (A : Fin r → Set (Finset S)) : ℕ → Finset S → Fin r → Set S
  | 0, E, i => {y : S | y ∉ E ∧ insert y E ∈ A i}
  | d + 1, E, i => {y : S | y ∉ E ∧ beiglboeckB e A d (insert y E) i ∈ e}

/-- Definitional unfolding of `Combinatorics.beiglboeckB`. -/
theorem beiglboeckB_def {S : Type*} [DecidableEq S] {r : ℕ} (e : Ultrafilter S)
    (A : Fin r → Set (Finset S)) (d : ℕ) (E : Finset S) (i : Fin r) :
    beiglboeckB e A d E i = match d with
      | 0 => {y : S | y ∉ E ∧ insert y E ∈ A i}
      | d' + 1 => {y : S | y ∉ E ∧ beiglboeckB e A d' (insert y E) i ∈ e} := by cases d <;> rfl

/-- Base equation ($d = 0$) for `Combinatorics.beiglboeckB`. -/
@[simp, grind =] theorem beiglboeckB_zero {S : Type*} [DecidableEq S] {r : ℕ} (e : Ultrafilter S)
    (A : Fin r → Set (Finset S)) (E : Finset S) (i : Fin r) :
    beiglboeckB e A 0 E i = {y : S | y ∉ E ∧ insert y E ∈ A i} := rfl

/-- Recursive step equation ($d + 1$) for `Combinatorics.beiglboeckB`. -/
@[simp, grind =] theorem beiglboeckB_succ {S : Type*} [DecidableEq S] {r : ℕ} (e : Ultrafilter S)
    (A : Fin r → Set (Finset S)) (d : ℕ) (E : Finset S) (i : Fin r) :
    beiglboeckB e A (d + 1) E i = {y : S | y ∉ E ∧ beiglboeckB e A d (insert y E) i ∈ e} := rfl

private lemma iUnion_beiglboeckB_eq_compl {S : Type*} [DecidableEq S] {k r : ℕ}
    (e : Ultrafilter S) (he : e ∈ Ultrafilter.remainderSet S)
    (A : Fin r → Set (Finset S)) (hcov : ∀ E : Finset S, E.card = k → ∃ i : Fin r, E ∈ A i) :
    ∀ d : ℕ, ∀ E : Finset S, E.card + (d + 1) = k →
      (⋃ i : Fin r, beiglboeckB e A d E i) = (E : Set S)ᶜ
  | 0, E, hcard => by
    ext y; simp only [Set.mem_iUnion, beiglboeckB_zero, Set.mem_ofPred_eq, Set.mem_compl_iff,
      Finset.mem_coe]
    refine ⟨fun ⟨_, hyE, _⟩ ↦ hyE, fun hyE ↦ ?_⟩
    obtain ⟨i, hi⟩ := hcov (insert y E) (by rw [Finset.card_insert_of_notMem hyE]; exact hcard)
    exact ⟨i, hyE, hi⟩
  | d + 1, E, hcard => by
    ext y; simp only [Set.mem_iUnion, beiglboeckB_succ, Set.mem_ofPred_eq, Set.mem_compl_iff,
      Finset.mem_coe]
    refine ⟨fun ⟨_, hyE, _⟩ ↦ hyE, fun hyE ↦ ?_⟩
    have hU := iUnion_beiglboeckB_eq_compl e he A hcov d (insert y E)
      (by rw [Finset.card_insert_of_notMem hyE]; omega)
    have hbi : (⋃ i ∈ (Finset.univ : Finset (Fin r)), beiglboeckB e A d (insert y E) i) ∈ e := by
      simpa [hU] using Ultrafilter.compl_mem_iff_notMem.mpr
        (Ultrafilter.mem_remainderSet_iff_not_mem_of_finite.mp he _ (insert y E).finite_toSet)
    obtain ⟨i, _, hi⟩ := (Ultrafilter.finite_biUnion_mem_iff Finset.univ.finite_toSet).mp hbi
    exact ⟨i, hyE, hi⟩

/-- **Beiglboeck's base covering lemma**: for any nonprincipal ultrafilter `e ∈ β S*` and any
$r$-covering of $k$-element finsets of `S` ($k \ge 1$), some color `i` satisfies
`beiglboeckB e A (k - 1) ∅ i ∈ e`. -/
theorem exists_mem_beiglboeckB_empty {S : Type*} [DecidableEq S] {k r : ℕ} (hk : 1 ≤ k)
    (e : Ultrafilter S) (he : e ∈ Ultrafilter.remainderSet S) (A : Fin r → Set (Finset S))
    (hcov : ∀ E : Finset S, E.card = k → ∃ i : Fin r, E ∈ A i) :
    ∃ i : Fin r, beiglboeckB e A (k - 1) ∅ i ∈ e := by
  have hU := iUnion_beiglboeckB_eq_compl e he A hcov (k - 1) ∅ (by simp; omega)
  have hbi : (⋃ i ∈ (Finset.univ : Finset (Fin r)), beiglboeckB e A (k - 1) ∅ i) ∈ e := by
    have : (⋃ i : Fin r, beiglboeckB e A (k - 1) ∅ i) = Set.univ := by simpa using hU
    simpa [Set.iUnion_coe_set] using (this.symm ▸ Filter.univ_mem : _ ∈ e)
  obtain ⟨i, _, hi⟩ := (Ultrafilter.finite_biUnion_mem_iff Finset.univ.finite_toSet).mp hbi
  exact ⟨i, hi⟩

private def BeiglboeckGoodSet {S : Type*} [DecidableEq S] {r : ℕ} (e : Ultrafilter S)
    (A : Fin r → Set (Finset S)) (k : ℕ) (c : Fin r) (l : ℕ) (E : Finset S) : Prop :=
  match k - l with | 0 => E ∈ A c | d + 1 => beiglboeckB e A d E c ∈ e

private lemma beiglboeckGoodSet_insert {S : Type*} [DecidableEq S] {r : ℕ} (e : Ultrafilter S)
    (A : Fin r → Set (Finset S)) (k : ℕ) (c : Fin r) {m : ℕ} {E : Finset S}
    {y : S} (hy : y ∈ beiglboeckB e A (k - m - 1) E c) :
    y ∉ E ∧ BeiglboeckGoodSet e A k c (m + 1) (insert y E) := by
  rcases hkm : k - (m + 1) with _ | d <;> dsimp only [BeiglboeckGoodSet] <;> rw [hkm]
  · rw [show k - m - 1 = 0 by omega, beiglboeckB_zero] at hy; exact hy
  · rw [show k - m - 1 = d + 1 by omega, beiglboeckB_succ] at hy; exact hy

private abbrev finCastLEOrderEmb {m n : ℕ} (h : m ≤ n) : Fin m ↪o Fin n :=
  ⟨Fin.castLEEmb h, fun {_ _} ↦ Iff.rfl⟩

private def IsGoodBeiglboeckList {S : Type*} [DecidableEq S] [Semigroup S] {r : ℕ}
    (e : Ultrafilter S) (A : Fin r → Set (Finset S)) (k : ℕ) (c : Fin r) (w : List S) : Prop :=
  ∀ (l : ℕ), l ≤ k → ∀ (α : Fin l → Finset (Fin w.length)) (hα : ∀ j, (α j).Nonempty),
    (∀ ⦃i j : Fin l⦄, i < j → (α i).BlockLt (α j)) →
    let p : Fin l → S :=
      fun j ↦ Semigroup.orderedProd (fun idx : Fin w.length ↦ w[idx.1]) (α j) (hα j)
    Function.Injective p ∧ BeiglboeckGoodSet e A k c l (Finset.univ.image p) ∧
    ∀ (m : ℕ) (hm : l = m + 1),
      let E' : Finset S := Finset.univ.image (fun j : Fin m ↦ p (j.castSucc.cast hm.symm))
      p ((Fin.last m).cast hm.symm) ∈ Ultrafilter.betaStar e (beiglboeckB e A (k - m - 1) E' c)

private lemma orderedProd_list_prefix {S : Type*} [Semigroup S] {u v : List S} (huv : u <+: v)
    (H : Finset (Fin u.length)) (hH : H.Nonempty) :
    Semigroup.orderedProd (fun idx : Fin u.length ↦ u[idx.1]) H hH = Semigroup.orderedProd
      (fun idx : Fin v.length ↦ v[idx.1]) (H.map (finCastLEOrderEmb huv.length_le).toEmbedding)
      hH.map := by
  rw [Semigroup.orderedProd_map (fun idx : Fin v.length ↦ v[idx.1]) H hH
    (finCastLEOrderEmb huv.length_le) hH.map]
  exact Semigroup.orderedProd_congr rfl fun idx _ ↦ huv.getElem idx.2

private lemma cast_blockWord_eq {S : Type*} [DecidableEq S] [Semigroup S] {l m : ℕ}
    (hm : l = m + 1) {w : List S} (α : Fin l → Finset (Fin w.length)) (hα : ∀ j, (α j).Nonempty)
    (p : Fin l → S) (hp : p = fun j ↦ Semigroup.orderedProd
      (fun idx : Fin w.length ↦ w[idx.1]) (α j) (hα j)) : Finset.univ.image p = insert
        (p ((Fin.last m).cast hm.symm))
        (Finset.univ.image (fun j : Fin m ↦ p (j.castSucc.cast hm.symm))) := by
  subst hm hp; ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
  exact ⟨fun ⟨j, hj⟩ ↦ (Fin.eq_castSucc_or_eq_last j).elim (fun ⟨j₀, hj₀⟩ ↦ Or.inr ⟨j₀, hj₀ ▸ hj⟩)
    (fun hj₀ ↦ Or.inl (hj₀ ▸ hj.symm)),
    fun h ↦ h.elim (fun hx ↦ ⟨Fin.last m, hx.symm⟩) (fun ⟨j₀, hj₀⟩ ↦ ⟨j₀.castSucc, hj₀⟩)⟩

private def downFinset {m n : ℕ} (hmn : m ≤ n) (B : Finset (Fin n)) : Finset (Fin m) :=
  Finset.univ.filter fun idx ↦ finCastLEOrderEmb hmn idx ∈ B

private lemma downFinset_map {m n : ℕ} (hmn : m ≤ n) (B : Finset (Fin n))
    (hlt : ∀ a ∈ B, a.1 < m) : (downFinset hmn B).map (finCastLEOrderEmb hmn).toEmbedding = B := by
  ext a; simp only [downFinset, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    finCastLEOrderEmb, Fin.coe_castLEEmb]
  refine ⟨fun ⟨idx, hidx, hia⟩ ↦ hia ▸ hidx, fun ha ↦ ⟨⟨a.1, hlt a ha⟩, ?_, Fin.ext rfl⟩⟩
  change Fin.castLE hmn ⟨a.1, hlt a ha⟩ ∈ B
  rwa [show Fin.castLE hmn ⟨a.1, hlt a ha⟩ = a from Fin.ext rfl]

private lemma goodList_transfer {S : Type*} [DecidableEq S] [Semigroup S] {r k l : ℕ}
    {e : Ultrafilter S} {A : Fin r → Set (Finset S)} {c : Fin r} {w₁ w₂ : List S}
    {α₁ : Fin l → Finset (Fin w₁.length)} {hα₁ : ∀ j, (α₁ j).Nonempty}
    {α₂ : Fin l → Finset (Fin w₂.length)} {hα₂ : ∀ j, (α₂ j).Nonempty}
    (hsingle : ∀ j, Semigroup.orderedProd (fun idx : Fin w₁.length ↦ w₁[idx.1]) (α₁ j) (hα₁ j) =
      Semigroup.orderedProd (fun idx : Fin w₂.length ↦ w₂[idx.1]) (α₂ j) (hα₂ j))
    (hgood : let p₂ : Fin l → S :=
        fun j ↦ Semigroup.orderedProd (fun idx : Fin w₂.length ↦ w₂[idx.1]) (α₂ j) (hα₂ j)
      Function.Injective p₂ ∧ BeiglboeckGoodSet e A k c l (Finset.univ.image p₂) ∧
      ∀ (m : ℕ) (hm : l = m + 1), p₂ ((Fin.last m).cast hm.symm) ∈ Ultrafilter.betaStar e
        (beiglboeckB e A (k - m - 1) (Finset.univ.image fun j : Fin m ↦
          p₂ (j.castSucc.cast hm.symm)) c)) :
    let p₁ : Fin l → S :=
      fun j ↦ Semigroup.orderedProd (fun idx : Fin w₁.length ↦ w₁[idx.1]) (α₁ j) (hα₁ j)
    Function.Injective p₁ ∧ BeiglboeckGoodSet e A k c l (Finset.univ.image p₁) ∧
    ∀ (m : ℕ) (hm : l = m + 1), p₁ ((Fin.last m).cast hm.symm) ∈ Ultrafilter.betaStar e
      (beiglboeckB e A (k - m - 1) (Finset.univ.image fun j : Fin m ↦
        p₁ (j.castSucc.cast hm.symm)) c) := by
  obtain ⟨hinj, hg, htail⟩ := hgood
  refine ⟨fun i j hij ↦ hinj (by simpa only [← hsingle] using hij),
    (by convert hg using 2; ext x; simp [hsingle]), fun m hm ↦ ?_⟩
  have hE' : (Finset.univ.image fun j : Fin m ↦ Semigroup.orderedProd
      (fun idx : Fin w₁.length ↦ w₁[idx.1]) (α₁ (j.castSucc.cast hm.symm)) (hα₁ _)) =
      Finset.univ.image fun j : Fin m ↦ Semigroup.orderedProd
        (fun idx : Fin w₂.length ↦ w₂[idx.1]) (α₂ (j.castSucc.cast hm.symm)) (hα₂ _) := by
    ext x; simp [hsingle]
  have htm := htail m hm; dsimp only at htm ⊢; rw [hsingle, hE']; exact htm

/-- **Beiglboeck's coloring tree lemma (multiplicative semigroup form)**: given idempotent
`e ∈ β S*` and a finite covering of `k`-subsets of `S` (`1 ≤ k`), there exist a color `c` and a
prefix-closed tree `T` whose successor sets belong to `e` such that every ordered $k$-block
product sequence in any branch `w ∈ T` yields `k` distinct elements whose set lies in `A c`. -/
theorem exists_tree_beiglboeck {S : Type*} [DecidableEq S] [Semigroup S] {k r : ℕ} (hk : 1 ≤ k)
    (e : Ultrafilter S) (he_rem : e ∈ Ultrafilter.remainderSet S)
    (he_idem : let _ := Ultrafilter.semigroup (M := S); e * e = e)
    (A : Fin r → Set (Finset S)) (hcov : ∀ E : Finset S, E.card = k → ∃ i : Fin r, E ∈ A i) :
    ∃ (c : Fin r) (T : Set (List S)),
      T.IsPrefixClosedTree ∧ (∀ w ∈ T, Set.Tree.succSet T w ∈ e) ∧
      ∀ w ∈ T, ∀ (α : Fin k → Finset (Fin w.length)) (hα : ∀ j, (α j).Nonempty),
        (∀ ⦃i j : Fin k⦄, i < j → (α i).BlockLt (α j)) →
        let p : Fin k → S :=
          fun j ↦ Semigroup.orderedProd (fun idx : Fin w.length ↦ w[idx.1]) (α j) (hα j)
        Function.Injective p ∧ (Finset.univ.image p).card = k ∧ Finset.univ.image p ∈ A c := by
  classical
  let _ := Ultrafilter.semigroup (M := S)
  obtain ⟨c, hc⟩ := exists_mem_beiglboeckB_empty hk e he_rem A hcov
  let T : Set (List S) := {w : List S | IsGoodBeiglboeckList e A k c w}
  have hnil : [] ∈ T := fun l _ α hα _ ↦ by
    rcases Nat.eq_zero_or_pos l with rfl | hl_pos
    · refine ⟨fun i ↦ Fin.elim0 i, ?_, fun m hm ↦ absurd hm (by omega)⟩
      dsimp only [BeiglboeckGoodSet]; rw [show k - 0 = (k - 1) + 1 by omega]; simpa using hc
    · exact absurd ((hα ⟨0, hl_pos⟩).choose.2) (Nat.not_lt_zero _)
  have hpref : ∀ ⦃u v : List S⦄, u <+: v → v ∈ T → u ∈ T := fun u v huv hv l hl α hα hα_lt ↦ by
    let emb := finCastLEOrderEmb huv.length_le
    let α' : Fin l → Finset (Fin v.length) := fun j ↦ (α j).map emb.toEmbedding
    exact goodList_transfer (fun j ↦ orderedProd_list_prefix huv (α j) (hα j))
      (hv l hl α' (fun j ↦ (hα j).map) fun i j hij a ha b hb ↦ by
        obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_map.mp ha; obtain ⟨b₀, hb₀, rfl⟩ := Finset.mem_map.mp hb
        exact emb.strictMono (hα_lt hij a₀ ha₀ b₀ hb₀))
  have hsucc : ∀ w ∈ T, Set.Tree.succSet T w ∈ e := fun w hw ↦ by
    let prefixCodes := Finset.univ.filter
      (fun q : Σ m : Fin k, (Fin m.1 → Finset (Fin w.length)) ↦
        (∀ j, (q.2 j).Nonempty) ∧ ∀ ⦃i j : Fin q.1.1⦄, i < j → (q.2 i).BlockLt (q.2 j))
    let fullCodes := Finset.univ.filter
      (fun q : Σ m : Fin k, (Fin (m.1 + 1) → Finset (Fin w.length)) ↦
        (∀ j, (q.2 j).Nonempty) ∧ ∀ ⦃i j : Fin (q.1.1 + 1)⦄, i < j → (q.2 i).BlockLt (q.2 j))
    let S_prefix : Set S := ⋂ q ∈ prefixCodes,
      if hq : (∀ j, (q.2 j).Nonempty) ∧ ∀ ⦃i j : Fin q.1.1⦄, i < j → (q.2 i).BlockLt (q.2 j) then
        Ultrafilter.betaStar e (beiglboeckB e A (k - q.1.1 - 1) (Finset.univ.image
          fun j : Fin q.1.1 ↦ Semigroup.orderedProd (fun idx : Fin w.length ↦ w[idx.1])
            (q.2 j) (hq.1 j)) c) else Set.univ
    let S_full : Set S := ⋂ q ∈ fullCodes,
      if hq : (∀ j, (q.2 j).Nonempty) ∧
          ∀ ⦃i j : Fin (q.1.1 + 1)⦄, i < j → (q.2 i).BlockLt (q.2 j) then
        let E' : Finset S := Finset.univ.image fun j : Fin q.1.1 ↦ Semigroup.orderedProd
          (fun idx : Fin w.length ↦ w[idx.1]) (q.2 j.castSucc) (hq.1 j.castSucc)
        Set.leftPreimageSet (Semigroup.orderedProd (fun idx : Fin w.length ↦ w[idx.1])
          (q.2 (Fin.last q.1.1)) (hq.1 (Fin.last q.1.1)))
          (Ultrafilter.betaStar e (beiglboeckB e A (k - q.1.1 - 1) E' c)) else Set.univ
    have hS₁ : S_prefix ∈ e := (Filter.biInter_finset_mem prefixCodes).mpr fun q hq_mem ↦ by
      have hq := (Finset.mem_filter.mp hq_mem).2; rw [dite_eq_left hq]
      have hgood := (hw q.1.1 (Nat.le_of_lt q.1.2) q.2 hq.1 hq.2).2.1
      dsimp only [BeiglboeckGoodSet] at hgood
      rw [show k - q.1.1 = (k - q.1.1 - 1) + 1 by omega] at hgood
      exact Ultrafilter.betaStar_mem_of_isIdempotentElem he_idem hgood
    have hS₂ : S_full ∈ e := (Filter.biInter_finset_mem fullCodes).mpr fun q hq_mem ↦ by
      have hq := (Finset.mem_filter.mp hq_mem).2; rw [dite_eq_left hq]
      exact Ultrafilter.leftPreimageSet_betaStar_mem he_idem
        ((hw (q.1.1 + 1) q.1.2 q.2 hq.1 hq.2).2.2 q.1.1 rfl)
    refine Filter.mem_of_superset (Filter.inter_mem hS₁ hS₂) fun s ⟨hs₁, hs₂⟩ ↦ ?_
    rw [Set.Tree.mem_succSet_iff]; intro l hl β hβ hβ_lt
    rcases Nat.eq_zero_or_pos l with rfl | hl_pos
    · refine ⟨fun i ↦ Fin.elim0 i, ?_, fun m hm ↦ absurd hm (by omega)⟩
      dsimp only [BeiglboeckGoodSet]; rw [show k - 0 = (k - 1) + 1 by omega]; simpa using hc
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, l = m + 1 := ⟨l - 1, by omega⟩
      subst hm; have hm_lt : m < k := hl; have hw_le : w.length ≤ (w ++ [s]).length := by simp
      let emb := finCastLEOrderEmb hw_le; let lastIdx : Fin (w ++ [s]).length := ⟨w.length, by simp⟩
      have hβ_lt_w : ∀ j : Fin m, ∀ a ∈ β j.castSucc, a.1 < w.length := fun j a ha ↦ by
        obtain ⟨b, hb⟩ := hβ (Fin.last m)
        have hb_le : b.1 ≤ w.length := by
          have := b.2; simp only [List.length_append, List.length_singleton] at this; omega
        exact lt_of_lt_of_le (hβ_lt (Fin.castSucc_lt_last j) a ha b hb) hb_le
      let α_pref : Fin m → Finset (Fin w.length) := fun j ↦ downFinset hw_le (β j.castSucc)
      have hdown_pref : ∀ j : Fin m, (α_pref j).map emb.toEmbedding = β j.castSucc :=
        fun j ↦ downFinset_map hw_le (β j.castSucc) (hβ_lt_w j)
      have hα_pref : ∀ j, (α_pref j).Nonempty := fun j ↦ by
        obtain ⟨a, ha⟩ := hβ j.castSucc; rw [← hdown_pref j] at ha
        obtain ⟨idx, hidx, _⟩ := Finset.mem_map.mp ha; exact ⟨idx, hidx⟩
      have hα_pref_lt : ∀ ⦃i j : Fin m⦄, i < j → (α_pref i).BlockLt (α_pref j) :=
        fun i j hij a ha b hb ↦ hβ_lt (Fin.castSucc_lt_castSucc_iff.mpr hij) (emb a)
          (hdown_pref i ▸ Finset.mem_map_of_mem _ ha) (emb b)
          (hdown_pref j ▸ Finset.mem_map_of_mem _ hb)
      have hs₁_q := Set.mem_iInter₂.mp hs₁ (⟨⟨m, hm_lt⟩, α_pref⟩ :
        Σ m' : Fin k, (Fin m'.1 → Finset (Fin w.length)))
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα_pref, hα_pref_lt⟩)
      dsimp only at hs₁_q; rw [dite_eq_left ⟨hα_pref, hα_pref_lt⟩] at hs₁_q
      let p : Fin (m + 1) → S := fun j ↦
        Semigroup.orderedProd (fun idx : Fin (w ++ [s]).length ↦ (w ++ [s])[idx.1]) (β j) (hβ j)
      have hp_pref_eq : (fun j : Fin m ↦ p j.castSucc) = fun j : Fin m ↦
          Semigroup.orderedProd (fun idx : Fin w.length ↦ w[idx.1]) (α_pref j) (hα_pref j) := by
        ext j; rw [orderedProd_list_prefix (List.prefix_append w [s]) (α_pref j) (hα_pref j)]
        exact Semigroup.orderedProd_congr (hdown_pref j).symm (fun _ _ ↦ rfl)
      have hpref_inj : Function.Injective (fun j : Fin m ↦ p j.castSucc) :=
        hp_pref_eq ▸ (hw m (Nat.le_of_lt hm_lt) α_pref hα_pref hα_pref_lt).1
      let E' : Finset S := Finset.univ.image fun j : Fin m ↦
        Semigroup.orderedProd (fun idx : Fin w.length ↦ w[idx.1]) (α_pref j) (hα_pref j)
      have hE'_eq : Finset.univ.image (fun j : Fin m ↦ p j.castSucc) = E' := by
        ext x; simp [E', hp_pref_eq]
      have hfinish : p (Fin.last m) ∈ Ultrafilter.betaStar e (beiglboeckB e A (k - m - 1) E' c) →
          Function.Injective p ∧ BeiglboeckGoodSet e A k c (m + 1) (Finset.univ.image p) ∧
          ∀ (m' : ℕ) (hm' : m + 1 = m' + 1), p ((Fin.last m').cast hm'.symm) ∈
            Ultrafilter.betaStar e (beiglboeckB e A (k - m' - 1)
              (Finset.univ.image fun j : Fin m' ↦ p (j.castSucc.cast hm'.symm)) c) :=
        fun hbeta ↦ by
          have hnotmem :=
            beiglboeckGoodSet_insert e A k c (Ultrafilter.betaStar_subset _ _ hbeta)
          have hinj : Function.Injective p := fun i j hij ↦ by
            rcases Fin.eq_castSucc_or_eq_last i with ⟨i₀, rfl⟩ | rfl <;>
              rcases Fin.eq_castSucc_or_eq_last j with ⟨j₀, rfl⟩ | rfl
            · exact congrArg Fin.castSucc (hpref_inj hij)
            · exact absurd (hij ▸ hE'_eq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i₀)) hnotmem.1
            · exact absurd (hij.symm ▸ hE'_eq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j₀))
                hnotmem.1
            · rfl
          refine ⟨hinj, (hE'_eq ▸ cast_blockWord_eq rfl β hβ p rfl) ▸ hnotmem.2, fun m' hm' ↦ ?_⟩
          obtain rfl : m = m' := by omega
          simpa [hE'_eq] using hbeta
      by_cases hlast_in : lastIdx ∈ β (Fin.last m)
      · let K_last : Finset (Fin w.length) := downFinset hw_le (β (Fin.last m))
        have hK_map : K_last.map emb.toEmbedding = (β (Fin.last m)).erase lastIdx := by
          rw [show K_last = downFinset hw_le ((β (Fin.last m)).erase lastIdx) by
            ext idx; simp only [K_last, downFinset, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_erase]; exact ⟨fun h ↦ ⟨Fin.ne_of_lt idx.2, h⟩, fun h ↦ h.2⟩]
          refine downFinset_map hw_le _ fun a ha ↦ ?_
          have hne : a.1 ≠ w.length := fun h ↦ Finset.ne_of_mem_erase ha (Fin.ext h)
          have := a.2; simp only [List.length_append, List.length_singleton] at this; omega
        rcases K_last.eq_empty_or_nonempty with hK_empty | hK_ne
        · have he0 : (β (Fin.last m)).erase lastIdx = ∅ := by
            rw [← hK_map, hK_empty, Finset.map_empty]
          have hB_eq : β (Fin.last m) = {lastIdx} := Finset.eq_singleton_iff_unique_mem.mpr
            ⟨hlast_in, fun x hx ↦ by_contra fun hne ↦
              Finset.notMem_empty x (he0 ▸ Finset.mem_erase.mpr ⟨hne, hx⟩)⟩
          have hp_last : p (Fin.last m) = s := by
            dsimp only [p]; rw [Semigroup.orderedProd_congr
              (hH₂ := Finset.singleton_nonempty lastIdx) hB_eq (fun _ _ ↦ rfl),
              Semigroup.orderedProd_singleton]; simp [lastIdx]
          exact hfinish (hp_last ▸ hs₁_q)
        · let α_full : Fin (m + 1) → Finset (Fin w.length) := Fin.snoc α_pref K_last
          have hsnoc_last : α_full (Fin.last m) = K_last := Fin.snoc_last _ _
          have hsnoc_cast : ∀ j : Fin m, α_full j.castSucc = α_pref j :=
            fun j ↦ Fin.snoc_castSucc _ _ j
          have hα_full : ∀ j, (α_full j).Nonempty :=
            Fin.lastCases (hsnoc_last ▸ hK_ne) (fun j ↦ hsnoc_cast j ▸ hα_pref j)
          have hα_full_lt : ∀ ⦃i j : Fin (m + 1)⦄, i < j → (α_full i).BlockLt (α_full j) := by
            intro i j hij a ha b hb; rcases Fin.eq_castSucc_or_eq_last j with ⟨j₀, rfl⟩ | rfl
            · rcases Fin.eq_castSucc_or_eq_last i with ⟨i₀, rfl⟩ | rfl
              · rw [hsnoc_cast] at ha hb
                exact hα_pref_lt (Fin.castSucc_lt_castSucc_iff.mp hij) a ha b hb
              · exact absurd hij (not_lt_of_ge (Fin.le_last j₀.castSucc))
            · rcases Fin.eq_castSucc_or_eq_last i with ⟨i₀, rfl⟩ | rfl
              · rw [hsnoc_cast] at ha; rw [hsnoc_last] at hb
                exact hβ_lt (Fin.castSucc_lt_last i₀) (emb a)
                  (hdown_pref i₀ ▸ Finset.mem_map_of_mem _ ha) (emb b)
                  (Finset.mem_of_mem_erase (hK_map ▸ Finset.mem_map_of_mem _ hb))
              · exact absurd hij (lt_irrefl _)
          have hs₂_q := Set.mem_iInter₂.mp hs₂ (⟨⟨m, hm_lt⟩, α_full⟩ :
            Σ m' : Fin k, (Fin (m'.1 + 1) → Finset (Fin w.length)))
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα_full, hα_full_lt⟩)
          dsimp only at hs₂_q; rw [dite_eq_left ⟨hα_full, hα_full_lt⟩] at hs₂_q
          have hU_ne : (K_last.map emb.toEmbedding ∪ {lastIdx}).Nonempty :=
            (Finset.singleton_nonempty _).mono Finset.subset_union_right
          have hB_lt : (K_last.map emb.toEmbedding).BlockLt {lastIdx} := fun _ ha _ hb ↦ by
            rw [Finset.mem_singleton.mp hb]; obtain ⟨idx, _, rfl⟩ := Finset.mem_map.mp ha
            exact idx.2
          have hp_last : p (Fin.last m) = Semigroup.orderedProd (fun idx : Fin w.length ↦ w[idx.1])
              (α_full (Fin.last m)) (hα_full (Fin.last m)) * s := by
            dsimp only [p]
            rw [Semigroup.orderedProd_congr (hH₁ := hβ (Fin.last m)) (hH₂ := hU_ne)
                (by rw [hK_map, Finset.union_singleton, Finset.insert_erase hlast_in] :
                  β (Fin.last m) = K_last.map emb.toEmbedding ∪ {lastIdx}) (fun _ _ ↦ rfl),
              Semigroup.orderedProd_union_of_blockLt _ hK_ne.map (Finset.singleton_nonempty _) hU_ne
                hB_lt, ← orderedProd_list_prefix (List.prefix_append w [s]) K_last hK_ne,
              Semigroup.orderedProd_singleton, show (w ++ [s])[lastIdx.1] = s by simp [lastIdx]]
            exact congrArg (· * s) (Semigroup.orderedProd_congr hsnoc_last.symm (fun _ _ ↦ rfl))
          have hE'_match : Finset.univ.image (fun j : Fin m ↦ Semigroup.orderedProd
              (fun idx : Fin w.length ↦ w[idx.1]) (α_full j.castSucc)
                (hα_full j.castSucc)) = E' := by
            ext u; simp only [Finset.mem_image, Finset.mem_univ, true_and, E']
            exact ⟨fun ⟨j, hj⟩ ↦ ⟨j, hj ▸ Semigroup.orderedProd_congr (hsnoc_cast j).symm
              (fun _ _ ↦ rfl)⟩, fun ⟨j, hj⟩ ↦ ⟨j, hj ▸ Semigroup.orderedProd_congr
              (hsnoc_cast j) (fun _ _ ↦ rfl)⟩⟩
          rw [hE'_match] at hs₂_q; exact hfinish (hp_last ▸ Set.mem_leftPreimageSet_iff.mp hs₂_q)
      · have hβ_lt_all : ∀ j : Fin (m + 1), ∀ a ∈ β j, a.1 < w.length := fun j a ha ↦ by
          rcases Fin.eq_castSucc_or_eq_last j with ⟨j₀, rfl⟩ | rfl
          · exact hβ_lt_w j₀ a ha
          · have hne : a.1 ≠ w.length := fun h ↦ hlast_in ((Fin.ext h : a = lastIdx) ▸ ha)
            have := a.2; simp only [List.length_append, List.length_singleton] at this; omega
        let α_all : Fin (m + 1) → Finset (Fin w.length) := fun j ↦ downFinset hw_le (β j)
        have hdown_all : ∀ j, (α_all j).map emb.toEmbedding = β j :=
          fun j ↦ downFinset_map hw_le (β j) (hβ_lt_all j)
        have hα_all : ∀ j, (α_all j).Nonempty := fun j ↦ by
          obtain ⟨a, ha⟩ := hβ j; rw [← hdown_all j] at ha
          obtain ⟨idx, hidx, _⟩ := Finset.mem_map.mp ha; exact ⟨idx, hidx⟩
        have hα_all_lt : ∀ ⦃i j : Fin (m + 1)⦄, i < j → (α_all i).BlockLt (α_all j) :=
          fun i j hij a ha b hb ↦ hβ_lt hij (emb a) (hdown_all i ▸ Finset.mem_map_of_mem _ ha)
            (emb b) (hdown_all j ▸ Finset.mem_map_of_mem _ hb)
        have hsingle : ∀ j : Fin (m + 1), Semigroup.orderedProd
            (fun idx : Fin (w ++ [s]).length ↦ (w ++ [s])[idx.1]) (β j) (hβ j) =
            Semigroup.orderedProd (fun idx : Fin w.length ↦ w[idx.1]) (α_all j) (hα_all j) :=
          fun j ↦ (Semigroup.orderedProd_congr (hdown_all j).symm (fun _ _ ↦ rfl)).trans
            (orderedProd_list_prefix (List.prefix_append w [s]) (α_all j) (hα_all j)).symm
        exact goodList_transfer hsingle (hw (m + 1) hl α_all hα_all hα_all_lt)
  refine ⟨c, T, ⟨hnil, hpref⟩, hsucc, fun w hw α hα hα_lt ↦ ?_⟩
  obtain ⟨hinj, hgood, _⟩ := hw k le_rfl α hα hα_lt
  dsimp only [BeiglboeckGoodSet] at hgood; rw [Nat.sub_self] at hgood
  exact ⟨hinj, by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin],
    hgood⟩

/-- **Beiglboeck's coloring tree lemma (additive semigroup form)**: for any additively idempotent
`e ∈ β S*` and $r$-covering of $k$-subsets of `[AddSemigroup S]` (`1 ≤ k`), there exist a color `c`
and a prefix-closed tree `T` whose successor sets lie in `e` such that every ordered $k$-block sum
sequence in any branch `w ∈ T` yields `k` distinct elements whose set lies in `A c`. -/
theorem exists_addTree_beiglboeck {S : Type*} [DecidableEq S] [AddSemigroup S] {k r : ℕ}
    (hk : 1 ≤ k) (e : Ultrafilter S) (he_rem : e ∈ Ultrafilter.remainderSet S)
    (he_idem : let _ := Ultrafilter.addSemigroup (M := S); e + e = e)
    (A : Fin r → Set (Finset S)) (hcov : ∀ E : Finset S, E.card = k → ∃ i : Fin r, E ∈ A i) :
    ∃ (c : Fin r) (T : Set (List S)),
      T.IsPrefixClosedTree ∧ (∀ w ∈ T, Set.Tree.succSet T w ∈ e) ∧
      ∀ w ∈ T, ∀ (α : Fin k → Finset (Fin w.length)) (hα : ∀ j, (α j).Nonempty),
        (∀ ⦃i j : Fin k⦄, i < j → (α i).BlockLt (α j)) →
        let p : Fin k → S :=
          fun j ↦ AddSemigroup.orderedAddProd (fun idx : Fin w.length ↦ w[idx.1]) (α j) (hα j)
        Function.Injective p ∧ (Finset.univ.image p).card = k ∧ Finset.univ.image p ∈ A c := by
  let _ : DecidableEq (Multiplicative S) := fun a b ↦
    decidable_of_iff (a.toAdd = b.toAdd) Multiplicative.toAdd.injective.eq_iff
  let eM : Ultrafilter (Multiplicative S) := Ultrafilter.multiplicativeHomeomorph S e
  have heM_rem : eM ∈ Ultrafilter.remainderSet (Multiplicative S) := by
    rw [Ultrafilter.mem_remainderSet_iff]; intro y hy
    exact Ultrafilter.mem_remainderSet_iff.mp he_rem y.toAdd ((Ultrafilter.multiplicativeHomeomorph
      S).injective (by simpa [eM, Ultrafilter.multiplicativeHomeomorph_pure] using hy))
  have heM_idem : let _ := Ultrafilter.semigroup (M := Multiplicative S); eM * eM = eM := by
    dsimp only [eM]; rw [← Ultrafilter.multiplicativeHomeomorph_map_add, he_idem]
  let A_M : Fin r → Set (Finset (Multiplicative S)) :=
    fun i ↦ {E : Finset (Multiplicative S) | E.image Multiplicative.toAdd ∈ A i}
  obtain ⟨c, T_M, ⟨hM_nil, hM_pref⟩, hM_succ, hM_blk⟩ := exists_tree_beiglboeck hk eM heM_rem
    heM_idem A_M fun E hE ↦ hcov (E.image Multiplicative.toAdd)
      (by rw [Finset.card_image_of_injective _ Multiplicative.toAdd.injective, hE])
  let T : Set (List S) := {w : List S | w.map Multiplicative.ofAdd ∈ T_M}
  refine ⟨c, T, ⟨by simpa [T] using hM_nil, fun u v huv hv ↦ hM_pref (huv.map _) hv⟩,
    fun w hw ↦ ?_, fun w hw α hα hα_lt ↦ ?_⟩
  · have hmem : Set.Tree.succSet T_M (w.map Multiplicative.ofAdd) ∈ eM := hM_succ _ hw
    change Multiplicative.ofAdd ⁻¹' Set.Tree.succSet T_M (w.map Multiplicative.ofAdd) ∈ e at hmem
    exact Filter.mem_of_superset hmem fun s hs ↦ by simpa [T] using hs
  · let iso : Fin w.length ≃o Fin (w.map Multiplicative.ofAdd).length :=
      Fin.castOrderIso (List.length_map _).symm
    let α' : Fin k → Finset (Fin (w.map Multiplicative.ofAdd).length) :=
      fun j ↦ (α j).map iso.toOrderEmbedding.toEmbedding
    obtain ⟨hinj_M, _, hmem_M⟩ := hM_blk (w.map Multiplicative.ofAdd) hw α' (fun j ↦ (hα j).map)
      fun i j hij a ha b hb ↦ by
        obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_map.mp ha; obtain ⟨b₀, hb₀, rfl⟩ := Finset.mem_map.mp hb
        exact iso.strictMono (hα_lt hij a₀ ha₀ b₀ hb₀)
    let p_M : Fin k → Multiplicative S := fun j ↦ Semigroup.orderedProd
      (fun idx : Fin (w.map Multiplicative.ofAdd).length ↦ (w.map Multiplicative.ofAdd)[idx.1])
      (α' j) (hα j).map
    let p : Fin k → S := fun j ↦
      AddSemigroup.orderedAddProd (fun idx : Fin w.length ↦ w[idx.1]) (α j) (hα j)
    have hp_eq : p = fun j ↦ Multiplicative.toAdd (p_M j) := by
      ext j; dsimp only [p, p_M]; rw [AddSemigroup.orderedAddProd_def]; congr 1
      rw [Semigroup.orderedProd_map _ (α j) (hα j) iso.toOrderEmbedding (hα j).map]
      exact Semigroup.orderedProd_congr rfl fun idx _ ↦ by simp [iso]
    have hinj : Function.Injective p := hp_eq ▸ Multiplicative.toAdd.injective.comp hinj_M
    have himg : Finset.univ.image p = (Finset.univ.image p_M).image Multiplicative.toAdd := by
      rw [hp_eq]; ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨j, hj⟩ ↦ ⟨p_M j, ⟨j, rfl⟩, hj⟩, fun ⟨y, ⟨j, hy⟩, hj⟩ ↦ ⟨j, hy ▸ hj⟩⟩
    exact ⟨hinj, by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin],
      himg ▸ hmem_M⟩

end Beiglboeck

end Combinatorics
