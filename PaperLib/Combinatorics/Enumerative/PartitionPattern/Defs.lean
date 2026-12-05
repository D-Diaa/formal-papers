module

public import PaperLib.Combinatorics.PermutationPattern.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Partition.Finpartition

/-!
# Set Partition Patterns, Restricted Growth Functions, and the Pattern Poset

Foundational theory of finite set partitions represented canonically by restricted growth functions
(RGFs) and ordered by RGF pattern containment: restricted growth words
(`PaperLib.RestrictedGrowth`), the bijection with `Finpartition (Finset.univ : Finset (Fin n))`
(`PaperLib.Finpartition.univEquivRestrictedGrowth`), nonempty patterns
(`PaperLib.SetPartitionPattern`), pattern embeddings (`PaperLib.Finpartition.PatternEmbedding`),
containment and avoidance (`PaperLib.Finpartition.ContainsPattern`,
`PaperLib.Finpartition.AvoidsPattern`, `PaperLib.SetPartitionPattern.Contains`,
`PaperLib.SetPartitionPattern.Avoids`), Wilf-equivalence
(`PaperLib.SetPartitionPattern.IsWilfEquivalent`), the locally finite bounded-below pattern poset,
and an incomparable size-2 witness, proved under standard Lean axioms.

## Main declarations

- `PaperLib.RestrictedGrowth`, `PaperLib.RestrictedGrowth.numBlocks`,
  `PaperLib.RestrictedGrowth.toFun_pos`, `PaperLib.RestrictedGrowth.toFun_zero`,
  `PaperLib.RestrictedGrowth.toFun_le_succ`, `PaperLib.RestrictedGrowth.image_toFun_eq_Icc`,
  `PaperLib.RestrictedGrowth.instFintype`, `PaperLib.RestrictedGrowth.eq_of_isOrderIsomorphic`,
  `PaperLib.RestrictedGrowth.toFinpartition`.
- `PaperLib.Finpartition.partMin`, `PaperLib.Finpartition.rgf`,
  `PaperLib.Finpartition.rgf_apply_eq_iff`, `PaperLib.Finpartition.rgf_apply_lt_iff`,
  `PaperLib.Finpartition.numBlocks_rgf`, `PaperLib.Finpartition.rgf_toFinpartition`,
  `PaperLib.Finpartition.toFinpartition_rgf`, `PaperLib.Finpartition.univEquivRestrictedGrowth`.
- `PaperLib.SetPartitionPattern`, `PaperLib.SetPartitionPattern.eq_of_size_eq`,
  `PaperLib.SetPartitionPattern.ext_iff`, `PaperLib.SetPartitionPattern.instDecidableEq`,
  `PaperLib.SetPartitionPattern.rgf`, `PaperLib.SetPartitionPattern.numBlocks`,
  `PaperLib.SetPartitionPattern.ofFinpartition`, `PaperLib.SetPartitionPattern.ofRgf`,
  `PaperLib.SetPartitionPattern.sizeEquiv`, `PaperLib.SetPartitionPattern.patternsOfSize`.
- `PaperLib.Finpartition.PatternEmbedding`, `PaperLib.Finpartition.ContainsPattern`,
  `PaperLib.Finpartition.AvoidsPattern`,
  `PaperLib.Finpartition.containsPattern_iff_exists_eq_and_lt`,
  `PaperLib.Finpartition.containsPattern_iff_exists_partMin`, `PaperLib.Finpartition.avoidSet`,
  `PaperLib.Finpartition.avoidCount`.
- `PaperLib.SetPartitionPattern.Contains`, `PaperLib.SetPartitionPattern.Avoids`,
  `PaperLib.SetPartitionPattern.IsWilfEquivalent`, `PaperLib.SetPartitionPattern.instPartialOrder`,
  `PaperLib.SetPartitionPattern.size_le_of_le`, `PaperLib.SetPartitionPattern.eq_of_le_of_size_le`,
  `PaperLib.SetPartitionPattern.lt_iff_le_and_size_lt`,
  `PaperLib.SetPartitionPattern.instOrderBot`,
  `PaperLib.SetPartitionPattern.instLocallyFiniteOrderBot`,
  `PaperLib.SetPartitionPattern.exists_incomparable_size_two`.

## References

- M. Klazar, *Counting Pattern-free Set Partitions I: A Generalization of Stirling Numbers of the
  Second Kind*, European J. Combin. (2000), `doi:10.1006/eujc.1999.0353`.
- S. C. Milne, *Restricted growth functions, rank row matchings of partition lattices, and
  $q$-Stirling numbers*, Adv. Math. (1982), `doi:10.1016/0001-8708(82)90032-9`.
- M. L. Wachs and D. White, *$p, q$-Stirling numbers and set partition statistics*, J. Combin.
  Theory Ser. A (1991), `doi:10.1016/0097-3165(91)90020-h`.
- S. Kitaev, *Patterns in Permutations and Words*, Springer, Berlin (2011),
  `doi:10.1007/978-3-642-17333-2`.
- R. P. Stanley, *Enumerative Combinatorics*, Cambridge University Press (1997),
  `doi:10.1017/cbo9780511805967`.
-/

public section

namespace PaperLib

open scoped Finset

/-! ### 1. Restricted growth functions -/

/-- A restricted growth function (RGF) of length `n`: a map `Fin n → ℕ` with values at least `1`
such that every `1 ≤ j < toFun i` appears at an earlier position `r < i`. -/
@[ext]
structure RestrictedGrowth (n : ℕ) where
  /-- The underlying word `Fin n → ℕ` of 1-based block labels. -/
  toFun : Fin n → ℕ
  /-- Every label is at least `1`. -/
  one_le : ∀ i, 1 ≤ toFun i
  /-- Every positive label strictly below `toFun i` appears at an earlier index `r < i`. -/
  exists_lt_eq : ∀ (i : Fin n) (j : ℕ), 1 ≤ j → j < toFun i → ∃ r < i, toFun r = j
  deriving DecidableEq

namespace RestrictedGrowth

variable {n : ℕ}

/-- Coercion of a `RestrictedGrowth n` to a function `Fin n → ℕ`. -/
instance instFunLike : FunLike (RestrictedGrowth n) (Fin n) ℕ where
  coe := toFun
  coe_injective u v h := by cases u; cases v; congr

@[simp] theorem coe_mk (f : Fin n → ℕ) (h1 : ∀ i, 1 ≤ f i)
    (h2 : ∀ (i : Fin n) (j : ℕ), 1 ≤ j → j < f i → ∃ r < i, f r = j) : ⇑(mk f h1 h2) = f := rfl

/-- The `FunLike` coercion of a `RestrictedGrowth n` equals its `toFun` field. -/
theorem coe_toFun (w : RestrictedGrowth n) : (w : Fin n → ℕ) = w.toFun := rfl

theorem ext_iff_apply {u v : RestrictedGrowth n} : u = v ↔ ∀ i, u i = v i := DFunLike.ext_iff

@[simp, grind .] theorem toFun_pos (w : RestrictedGrowth n) (i : Fin n) : 0 < w i := w.one_le i

/-- For `n > 0`, the initial entry of a restricted growth function equals `1`. -/
@[simp, grind =] theorem toFun_zero (w : RestrictedGrowth n) (hn : 0 < n) : w ⟨0, hn⟩ = 1 := by
  have hle := w.one_le ⟨0, hn⟩
  by_contra hne
  obtain ⟨r, hr, -⟩ := w.exists_lt_eq ⟨0, hn⟩ 1 le_rfl (lt_of_le_of_ne hle (Ne.symm hne))
  exact Nat.not_lt_zero r.1 hr

/-- The restricted growth bound: the `i`-th entry is at most `i.1 + 1`. -/
theorem toFun_le_succ (w : RestrictedGrowth n) (i : Fin n) : w i ≤ i.1 + 1 := by
  suffices h : ∀ k (hk : k < n), w ⟨k, hk⟩ ≤ k + 1 from h i.1 i.2
  intro k hk; induction k using Nat.strong_induction_on with
  | ind k ih =>
    have h1w : 1 ≤ w ⟨k, hk⟩ := w.one_le ⟨k, hk⟩
    by_cases h1 : w ⟨k, hk⟩ ≤ 1
    · omega
    · obtain ⟨r, hri, hr⟩ := w.exists_lt_eq ⟨k, hk⟩ (w ⟨k, hk⟩ - 1) (by omega)
        (by change w ⟨k, hk⟩ - 1 < w ⟨k, hk⟩; omega)
      have hrec : w r ≤ r.1 + 1 := ih r.1 hri r.2
      have hwr : w r = w ⟨k, hk⟩ - 1 := hr; have hrk : r.1 < k := hri; omega

/-- Every entry of a restricted growth function of length `n` is at most `n`. -/
theorem toFun_le (w : RestrictedGrowth n) (i : Fin n) : w i ≤ n :=
  (w.toFun_le_succ i).trans i.2

/-- The number of distinct block labels occurring in a restricted growth function. -/
@[expose] def numBlocks (w : RestrictedGrowth n) : ℕ := #(Finset.univ.image w.toFun)

theorem numBlocks_def (w : RestrictedGrowth n) : w.numBlocks = #(Finset.univ.image w.toFun) := rfl

/-- The image of a restricted growth function is the interval `Finset.Icc 1 w.numBlocks`. -/
theorem image_toFun_eq_Icc (w : RestrictedGrowth n) :
    Finset.univ.image w.toFun = Finset.Icc 1 w.numBlocks := by
  set S : Finset ℕ := Finset.univ.image w.toFun
  have hsub : S ⊆ Finset.Icc 1 #S := fun y hy ↦ by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
    have hIcc_sub : Finset.Icc 1 (w i) ⊆ S := fun j hj ↦ by
      rw [Finset.mem_Icc] at hj
      rcases eq_or_lt_of_le hj.2 with rfl | hjlt
      · exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
      · obtain ⟨r, -, hr⟩ := w.exists_lt_eq i j hj.1 hjlt
        exact Finset.mem_image.mpr ⟨r, Finset.mem_univ _, hr⟩
    have hle : w i ≤ #S := by
      simpa only [Nat.card_Icc, Nat.add_sub_cancel] using Finset.card_le_card hIcc_sub
    exact Finset.mem_Icc.mpr ⟨w.one_le i, hle⟩
  refine Finset.eq_of_subset_of_card_le hsub ?_
  rw [Nat.card_Icc, Nat.add_sub_cancel, numBlocks_def]

/-- Every value of `w` is at most `w.numBlocks`. -/
theorem le_numBlocks (w : RestrictedGrowth n) (i : Fin n) : w i ≤ w.numBlocks := by
  have hi : w.toFun i ∈ Finset.univ.image w.toFun := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  rw [w.image_toFun_eq_Icc, Finset.mem_Icc] at hi; exact hi.2

/-- The number of blocks of `w : RestrictedGrowth n` is at most `n`. -/
theorem numBlocks_le (w : RestrictedGrowth n) : w.numBlocks ≤ n := by
  rw [numBlocks_def]; exact Finset.card_image_le.trans_eq (Finset.card_fin n)

/-- For `n > 0`, a restricted growth function has at least one block. -/
theorem numBlocks_pos (w : RestrictedGrowth n) (hn : 0 < n) : 0 < w.numBlocks :=
  lt_of_lt_of_le (w.toFun_pos ⟨0, hn⟩) (w.le_numBlocks ⟨0, hn⟩)

/-- Computable `Fintype` instance on `RestrictedGrowth n`. -/
instance instFintype (n : ℕ) : Fintype (RestrictedGrowth n) :=
  let e : RestrictedGrowth n ≃
      { f : (i : Fin n) → Fin (i.1 + 1) //
        ∀ (i : Fin n) (j : ℕ), j < (f i).1 + 1 → 1 ≤ j → ∃ r < i, (f r).1 + 1 = j } :=
    { toFun := fun w ↦
        ⟨fun i ↦ ⟨w i - 1, by
            have h1 := w.one_le i; have h2 := w.toFun_le_succ i; change 1 ≤ w i at h1; omega⟩,
          fun i j hjlt hj1 ↦ by
            have h1 : 1 ≤ w i := w.one_le i
            have hlt : j < w.toFun i := by change j < w i; change j < (w i - 1) + 1 at hjlt; omega
            obtain ⟨r, hri, hr⟩ := w.exists_lt_eq i j hj1 hlt
            have : 1 ≤ w r := w.one_le r; have hwr : w r = j := hr
            exact ⟨r, hri, by change (w r - 1) + 1 = j; omega⟩⟩
      invFun := fun f ↦
        { toFun := fun i ↦ (f.1 i).1 + 1, one_le := fun _ ↦ Nat.le_add_left 1 _
          exists_lt_eq := fun i j hj1 hjlt ↦ f.2 i j hjlt hj1 }
      left_inv := fun w ↦ ext_iff_apply.mpr fun i ↦ Nat.sub_add_cancel (w.one_le i)
      right_inv := fun f ↦ Subtype.ext <| funext fun i ↦ Fin.ext (Nat.add_sub_cancel _ 1) }
  Fintype.ofEquiv _ e.symm

/-- Two restricted growth functions of length `n` that are order-isomorphic as sequences are
equal. -/
theorem eq_of_isOrderIsomorphic {u v : RestrictedGrowth n} (h : IsOrderIsomorphic u v) :
    u = v := by
  have hval : ∀ k (hk : k < n), u ⟨k, hk⟩ = v ⟨k, hk⟩ := fun k hk ↦ by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      have hlt_imp : ∀ {x y : RestrictedGrowth n}, IsOrderIsomorphic x y →
          (∀ r < (⟨k, hk⟩ : Fin n), x r = y r) → ¬ x ⟨k, hk⟩ < y ⟨k, hk⟩ := by
        intro x y hxy hprev hlt
        obtain ⟨r, hrk, hr⟩ := y.exists_lt_eq ⟨k, hk⟩ (x ⟨k, hk⟩) (x.one_le _) hlt
        have hxr : x r = x ⟨k, hk⟩ := (hprev r hrk).trans hr
        have hyeq : y r = y ⟨k, hk⟩ := by
          rcases lt_trichotomy (y r) (y ⟨k, hk⟩) with h1 | h1 | h1
          · exact absurd ((hxy r ⟨k, hk⟩).mpr h1) (by rw [hxr]; exact lt_irrefl _)
          · exact h1
          · exact absurd ((hxy ⟨k, hk⟩ r).mpr h1) (by rw [hxr]; exact lt_irrefl _)
        exact lt_irrefl _ (hyeq ▸ hr ▸ hlt)
      have hprev_uv : ∀ r < (⟨k, hk⟩ : Fin n), u r = v r := fun r hr ↦ ih r.1 hr r.2
      exact le_antisymm (not_lt.mp (hlt_imp h.symm fun r hr ↦ (hprev_uv r hr).symm))
        (not_lt.mp (hlt_imp h hprev_uv))
  exact ext_iff_apply.mpr fun i ↦ hval i.1 i.2

/-- Two restricted growth functions are order-isomorphic iff they are equal. -/
theorem isOrderIsomorphic_iff_eq {u v : RestrictedGrowth n} : IsOrderIsomorphic u v ↔ u = v :=
  ⟨eq_of_isOrderIsomorphic, fun h ↦ h ▸ IsOrderIsomorphic.refl u⟩

/-- The finite partition of `Finset.univ : Finset (Fin n)` induced by the fibers of `w`. -/
@[expose] def toFinpartition (w : RestrictedGrowth n) :
    Finpartition (Finset.univ : Finset (Fin n)) where
  parts := (Finset.univ.image w.toFun).image (fun v ↦ Finset.univ.filter (fun i ↦ w i = v))
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro B₁ hB₁ B₂ hB₂ hne
    obtain ⟨v₁, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hB₁)
    obtain ⟨v₂, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hB₂)
    exact Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ hne <| by
      rw [(Finset.mem_filter.mp hi₁).2.symm.trans (Finset.mem_filter.mp hi₂).2]
  sup_parts := by
    ext i; simp only [Finset.sup_image, Function.id_comp, Finset.mem_sup, Finset.mem_univ, true_and]
    exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩⟩
  bot_notMem := by
    rw [Finset.bot_eq_empty, Finset.mem_image]
    rintro ⟨v, hv, hemp⟩; obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hv
    exact absurd hemp (Finset.Nonempty.ne_empty ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩)

/-- The blocks of `w.toFinpartition` are the nonempty fibers of `w`. -/
theorem parts_toFinpartition (w : RestrictedGrowth n) :
    w.toFinpartition.parts =
      (Finset.univ.image w.toFun).image (fun v ↦ Finset.univ.filter (fun i ↦ w i = v)) := rfl

/-- The block of `w.toFinpartition` containing `i` is the fiber `{k | w k = w i}`. -/
@[simp, grind =] theorem part_toFinpartition (w : RestrictedGrowth n) (i : Fin n) :
    w.toFinpartition.part i = Finset.univ.filter (fun k ↦ w k = w i) := by
  refine Finpartition.part_eq_of_mem _ ?_ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩)
  exact Finset.mem_image.mpr ⟨w i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩, rfl⟩

theorem mem_part_toFinpartition_iff (w : RestrictedGrowth n) {i j : Fin n} :
    j ∈ w.toFinpartition.part i ↔ w j = w i := by
  simp only [part_toFinpartition, Finset.mem_filter, Finset.mem_univ, true_and]

end RestrictedGrowth

/-! ### 2. Bridge between `Finpartition (Finset.univ : Finset (Fin n))` and `RestrictedGrowth n` -/
namespace Finpartition
variable {n : ℕ}

private theorem ext_univ_of_part {P Q : Finpartition (Finset.univ : Finset (Fin n))}
    (h : ∀ i : Fin n, P.part i = Q.part i) : P = Q := by
  have key {A B : Finpartition (Finset.univ : Finset (Fin n))} (hAB : ∀ i, A.part i = B.part i)
      {C : Finset (Fin n)} (hC : C ∈ A.parts) : C ∈ B.parts := by
    obtain ⟨i, hi⟩ := A.nonempty_of_mem_parts hC
    rw [← A.part_eq_of_mem hC hi, hAB i]; exact B.part_mem.mpr (Finset.mem_univ i)
  exact _root_.Finpartition.ext (Finset.ext fun C ↦ ⟨key h, key fun i ↦ (h i).symm⟩)

/-- The smallest element in the block of `P : Finpartition (Finset.univ : Finset (Fin n))`
containing `i`. -/
@[expose] def partMin (P : Finpartition (Finset.univ : Finset (Fin n))) (i : Fin n) : Fin n :=
  (P.part i).min' ⟨i, P.mem_part (Finset.mem_univ i)⟩

theorem partMin_def (P : Finpartition (Finset.univ : Finset (Fin n))) (i : Fin n) :
    partMin P i = (P.part i).min' ⟨i, P.mem_part (Finset.mem_univ i)⟩ := rfl

@[simp, grind .] theorem partMin_mem_part (P : Finpartition (Finset.univ : Finset (Fin n)))
    (i : Fin n) : partMin P i ∈ P.part i := Finset.min'_mem _ _

/-- `Finpartition.partMin P i ≤ j` for every element `j` in the same block as `i`. -/
theorem partMin_le_of_mem {P : Finpartition (Finset.univ : Finset (Fin n))} {i j : Fin n}
    (hj : j ∈ P.part i) : partMin P i ≤ j := Finset.min'_le _ j hj

/-- The block minimum `Finpartition.partMin P i` is at most `i`. -/
theorem partMin_le_self (P : Finpartition (Finset.univ : Finset (Fin n))) (i : Fin n) :
    partMin P i ≤ i := partMin_le_of_mem (P.mem_part (Finset.mem_univ i))

@[simp, grind =] theorem part_partMin_eq (P : Finpartition (Finset.univ : Finset (Fin n)))
    (i : Fin n) : P.part (partMin P i) = P.part i :=
  P.part_eq_of_mem (P.part_mem.mpr (Finset.mem_univ i)) (partMin_mem_part P i)

theorem partMin_eq_iff (P : Finpartition (Finset.univ : Finset (Fin n))) (i j : Fin n) :
    partMin P i = partMin P j ↔ P.part i = P.part j :=
  ⟨fun h ↦ by rw [← part_partMin_eq P i, ← part_partMin_eq P j, h], fun h ↦ by simp [partMin, h]⟩

private lemma mem_parts_filter_lt_partMin_iff {P : Finpartition (Finset.univ : Finset (Fin n))}
    {B : Finset (Fin n)} {x : Fin n} :
    B ∈ P.parts.filter (fun C ↦ if hC : C.Nonempty then C.min' hC < partMin P x else False) ↔
      ∃ hB : B ∈ P.parts, B.min' (P.nonempty_of_mem_parts hB) < partMin P x := by
  simp only [Finset.mem_filter]
  exact ⟨fun ⟨hB, h⟩ ↦ ⟨hB, by rwa [dite_eq_left (P.nonempty_of_mem_parts hB)] at h⟩,
    fun ⟨hB, h⟩ ↦ ⟨hB, by rwa [dite_eq_left (P.nonempty_of_mem_parts hB)]⟩⟩

private lemma rgfCount_lt_iff_partMin_lt (P : Finpartition (Finset.univ : Finset (Fin n)))
    (i j : Fin n) :
    #{B ∈ P.parts | if hB : B.Nonempty then B.min' hB < partMin P i else False} <
      #{B ∈ P.parts | if hB : B.Nonempty then B.min' hB < partMin P j else False} ↔
      partMin P i < partMin P j := by
  classical
  let f : Fin n → Finset (Finset (Fin n)) := fun x ↦
    P.parts.filter (fun B ↦ if hB : B.Nonempty then B.min' hB < partMin P x else False)
  have hmono : ∀ a b : Fin n, partMin P a < partMin P b → #(f a) < #(f b) := fun a b hab ↦ by
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun B hB ↦ ?_, fun heq ↦ ?_⟩)
    · obtain ⟨hB₁, hB₂⟩ := mem_parts_filter_lt_partMin_iff.mp hB
      exact mem_parts_filter_lt_partMin_iff.mpr ⟨hB₁, hB₂.trans hab⟩
    · have hmem : P.part a ∈ f b :=
        mem_parts_filter_lt_partMin_iff.mpr ⟨P.part_mem.mpr (Finset.mem_univ a), hab⟩
      rw [← heq] at hmem
      exact lt_irrefl _ (mem_parts_filter_lt_partMin_iff.mp hmem).2
  refine ⟨fun h ↦ ?_, hmono i j⟩
  rcases lt_trichotomy (partMin P i) (partMin P j) with hlt | heq | hgt
  · exact hlt
  · exact absurd h (not_lt_of_ge (congrArg Finset.card (by simp only [heq])).ge)
  · exact absurd (hmono j i hgt) (not_lt_of_gt h)

/-- The restricted growth function associated to a finite partition `P` of `Fin n`, assigning to
`i` `1` plus the number of blocks of `P` whose minimum element is strictly less than
`partMin P i`. -/
@[expose] def rgf (P : Finpartition (Finset.univ : Finset (Fin n))) : RestrictedGrowth n where
  toFun i := 1 + #{B ∈ P.parts | if hB : B.Nonempty then B.min' hB < partMin P i else False}
  one_le _ := Nat.le_add_right 1 _
  exists_lt_eq i j hj1 hjlt := by
    classical
    let S := P.parts.filter (fun B ↦ if hB : B.Nonempty then B.min' hB < partMin P i else False)
    let minOf : {B // B ∈ S} → Fin n := fun B ↦
      B.1.min' (P.nonempty_of_mem_parts (Finset.mem_filter.mp B.2).1)
    have hminOf_inj : Function.Injective minOf := fun B₁ B₂ h ↦ Subtype.ext <| by
      have hm1 : minOf B₁ ∈ B₁.1 := Finset.min'_mem _ _
      have hm2 : minOf B₂ ∈ B₂.1 := Finset.min'_mem _ _
      rw [← h] at hm2
      exact P.eq_of_mem_parts (Finset.mem_filter.mp B₁.2).1 (Finset.mem_filter.mp B₂.2).1 hm1 hm2
    let M : Finset (Fin n) := S.attach.image minOf
    have hj_sub : j - 1 < M.card := by
      rw [Finset.card_image_of_injective _ hminOf_inj, Finset.card_attach]
      change j < 1 + S.card at hjlt; omega
    let e : Fin M.card ≃o M := M.orderIsoOfFin rfl
    let r : Fin n := (e ⟨j - 1, hj_sub⟩).1
    obtain ⟨B, -, hBr⟩ := Finset.mem_image.mp (e ⟨j - 1, hj_sub⟩).2
    have hr_eq : minOf B = r := hBr
    have hB_part : B.1 ∈ P.parts := (Finset.mem_filter.mp B.2).1
    have hbm_r : partMin P r = r := by
      have hPr : P.part r = B.1 := P.part_eq_of_mem hB_part (hr_eq ▸ Finset.min'_mem _ _)
      simpa only [partMin, hPr] using hr_eq
    have hB_lt : minOf B < partMin P i := (mem_parts_filter_lt_partMin_iff.mp B.2).2
    refine ⟨r, (hr_eq ▸ hB_lt).trans_le (partMin_le_self P i), ?_⟩
    let Sr := P.parts.filter (fun C ↦ if hC : C.Nonempty then C.min' hC < partMin P r else False)
    have hSr_card : Sr.card = j - 1 := by
      have hsub_eq : Sr.card = #{t : Fin M.card | t < ⟨j - 1, hj_sub⟩} := by
        refine Finset.card_bij
          (fun C hC ↦ e.symm ⟨C.min' (P.nonempty_of_mem_parts (Finset.mem_filter.mp hC).1), ?_⟩)
          ?_ ?_ ?_
        · obtain ⟨hCp, hClt⟩ := mem_parts_filter_lt_partMin_iff.mp hC
          exact Finset.mem_image.mpr ⟨⟨C, mem_parts_filter_lt_partMin_iff.mpr
            ⟨hCp, hClt.trans (hbm_r.symm ▸ (hr_eq ▸ hB_lt))⟩⟩, Finset.mem_attach _ _, rfl⟩
        · intro C hC; obtain ⟨hCp, hClt⟩ := mem_parts_filter_lt_partMin_iff.mp hC
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [← e.lt_iff_lt, e.apply_symm_apply]
          exact Subtype.coe_lt_coe.mp (by
            change C.min' (P.nonempty_of_mem_parts hCp) < r; rw [← hbm_r]; exact hClt)
        · intro C₁ hC₁ C₂ hC₂ heq
          have hval := congrArg (fun k : Fin M.card ↦ (e k).1) heq
          simp only [e.apply_symm_apply] at hval
          exact P.eq_of_mem_parts (Finset.mem_filter.mp hC₁).1 (Finset.mem_filter.mp hC₂).1
            (Finset.min'_mem _ _) (by rw [hval]; exact Finset.min'_mem _ _)
        · intro t ht; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
          obtain ⟨C, -, hCe⟩ := Finset.mem_image.mp (e t).2
          refine ⟨C.1, mem_parts_filter_lt_partMin_iff.mpr ⟨(Finset.mem_filter.mp C.2).1, by
            rw [hbm_r]; change minOf C < r; rw [hCe]; exact e.strictMono ht⟩,
            e.injective (Subtype.ext (by simp only [e.apply_symm_apply]; exact hCe))⟩
      rw [hsub_eq, show Finset.univ.filter (fun t : Fin M.card ↦ t < ⟨j - 1, hj_sub⟩) =
        Finset.Iio ⟨j - 1, hj_sub⟩ from Finset.ext fun _ ↦ by simp, Fin.card_Iio]
    change 1 + Sr.card = j; omega

theorem rgf_apply_def (P : Finpartition (Finset.univ : Finset (Fin n))) (i : Fin n) :
    rgf P i =
      1 + #{B ∈ P.parts | if hB : B.Nonempty then B.min' hB < partMin P i else False} := rfl

/-- Relative order of RGF entries coincides with relative order of block minima. -/
theorem rgf_apply_lt_iff (P : Finpartition (Finset.univ : Finset (Fin n))) (i j : Fin n) :
    rgf P i < rgf P j ↔ partMin P i < partMin P j := by
  change 1 + _ < 1 + _ ↔ _; rw [Nat.add_lt_add_iff_left]; exact rgfCount_lt_iff_partMin_lt P i j

/-- Two indices have equal RGF entries iff they lie in the same block of `P`. -/
theorem rgf_apply_eq_iff (P : Finpartition (Finset.univ : Finset (Fin n))) (i j : Fin n) :
    rgf P i = rgf P j ↔ P.part i = P.part j := by
  rw [← partMin_eq_iff P i j]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp only [rgf_apply_def, h]⟩
  rcases lt_trichotomy (partMin P i) (partMin P j) with hlt | heq | hgt
  · exact absurd ((rgf_apply_lt_iff P i j).mpr hlt) (by rw [h]; exact lt_irrefl _)
  · exact heq
  · exact absurd ((rgf_apply_lt_iff P j i).mpr hgt) (by rw [h]; exact lt_irrefl _)

/-- The number of blocks of `rgf P` equals the number of parts of `P`. -/
@[simp, grind =] theorem numBlocks_rgf (P : Finpartition (Finset.univ : Finset (Fin n))) :
    (rgf P).numBlocks = #P.parts := by
  rw [RestrictedGrowth.numBlocks_def]; symm
  refine Finset.card_bij (fun B hB ↦ rgf P (B.min' (P.nonempty_of_mem_parts hB)))
    (fun _ _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ _)) ?_ ?_
  · intro B₁ hB₁ B₂ hB₂ heq; rw [rgf_apply_eq_iff] at heq
    rwa [P.part_eq_of_mem hB₁ (Finset.min'_mem _ _),
      P.part_eq_of_mem hB₂ (Finset.min'_mem _ _)] at heq
  · intro v hv; obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hv
    refine ⟨P.part i, P.part_mem.mpr (Finset.mem_univ i), ?_⟩
    change rgf P ((P.part i).min' _) = rgf P i; rw [rgf_apply_eq_iff]
    exact P.part_eq_of_mem (P.part_mem.mpr (Finset.mem_univ i)) (Finset.min'_mem _ _)

/-- Recovering the partition from `rgf P` returns `P`. -/
@[simp, grind =] theorem toFinpartition_rgf (P : Finpartition (Finset.univ : Finset (Fin n))) :
    (rgf P).toFinpartition = P := by
  refine ext_univ_of_part fun i ↦ Finset.ext fun j ↦ ?_
  rw [RestrictedGrowth.mem_part_toFinpartition_iff, rgf_apply_eq_iff,
    P.mem_part_iff_part_eq_part (Finset.mem_univ j) (Finset.mem_univ i)]

/-- In `w.toFinpartition`, relative order of block minima matches relative order of `w`. -/
theorem partMin_toFinpartition_lt_iff (w : RestrictedGrowth n) (i j : Fin n) :
    partMin w.toFinpartition i < partMin w.toFinpartition j ↔ w i < w j := by
  have himp : ∀ a b : Fin n, w a < w b →
      partMin w.toFinpartition a < partMin w.toFinpartition b := fun a b hab ↦ by
    let mb := partMin w.toFinpartition b
    have hwb : w mb = w b := w.mem_part_toFinpartition_iff.mp (partMin_mem_part w.toFinpartition b)
    obtain ⟨r, hrmb, hr⟩ := w.exists_lt_eq mb (w a) (w.one_le a) (by rw [← hwb] at hab; exact hab)
    exact lt_of_le_of_lt
      (partMin_le_of_mem (w.mem_part_toFinpartition_iff.mpr hr)) hrmb
  refine ⟨fun h ↦ ?_, himp i j⟩
  rcases lt_trichotomy (w i) (w j) with hlt | heq | hgt
  · exact hlt
  · have hpart : w.toFinpartition.part i = w.toFinpartition.part j := by
      simp only [RestrictedGrowth.part_toFinpartition, heq]
    exact absurd ((partMin_eq_iff w.toFinpartition i j).mpr hpart) (ne_of_lt h)
  · exact absurd (himp j i hgt) (not_lt_of_gt h)

/-- Taking the RGF of `w.toFinpartition` recovers `w`. -/
@[simp, grind =] theorem rgf_toFinpartition (w : RestrictedGrowth n) :
    rgf w.toFinpartition = w := by
  refine RestrictedGrowth.eq_of_isOrderIsomorphic fun i j ↦ ?_
  rw [rgf_apply_lt_iff, partMin_toFinpartition_lt_iff]

@[simp, grind =] theorem card_parts_toFinpartition (w : RestrictedGrowth n) :
    #w.toFinpartition.parts = w.numBlocks := by rw [← numBlocks_rgf, rgf_toFinpartition]

/-- The RGF map on `Finpartition (Finset.univ : Finset (Fin n))` is injective. -/
theorem rgf_injective :
    Function.Injective (rgf : Finpartition (Finset.univ : Finset (Fin n)) → RestrictedGrowth n) :=
  fun P Q h ↦ by rw [← toFinpartition_rgf P, ← toFinpartition_rgf Q, h]

/-- The RGF map on `Finpartition (Finset.univ : Finset (Fin n))` is bijective. -/
theorem rgf_bijective :
    Function.Bijective (rgf : Finpartition (Finset.univ : Finset (Fin n)) → RestrictedGrowth n) :=
  ⟨rgf_injective, fun w ↦ ⟨w.toFinpartition, rgf_toFinpartition w⟩⟩

/-- Canonical bijection between set partitions of `Fin n` and RGFs of length `n`. -/
@[expose] def univEquivRestrictedGrowth (n : ℕ) :
    Finpartition (Finset.univ : Finset (Fin n)) ≃ RestrictedGrowth n where
  toFun := rgf; invFun := RestrictedGrowth.toFinpartition
  left_inv := toFinpartition_rgf; right_inv := rgf_toFinpartition

@[simp, grind =] theorem univEquivRestrictedGrowth_apply
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    univEquivRestrictedGrowth n P = rgf P := rfl

@[simp, grind =] theorem univEquivRestrictedGrowth_symm_apply (w : RestrictedGrowth n) :
    (univEquivRestrictedGrowth n).symm w = w.toFinpartition := rfl
end Finpartition

/-! ### 3. Set partition patterns -/

/-- A nonempty finite set partition pattern, represented by its positive ground-set size `size`
and a finite partition of `Fin size`. -/
structure SetPartitionPattern where
  /-- The ground-set size (number of elements) of the partition. -/
  size : ℕ
  /-- Positivity of the ground-set size. -/
  size_pos : 0 < size
  /-- The underlying partition of `Finset.univ : Finset (Fin size)`. -/
  partition : Finpartition (Finset.univ : Finset (Fin size))

namespace SetPartitionPattern

/-- The restricted growth function of a set partition pattern `π`. -/
@[expose] def rgf (π : SetPartitionPattern) : RestrictedGrowth π.size :=
  Finpartition.rgf π.partition

theorem rgf_def (π : SetPartitionPattern) : π.rgf = Finpartition.rgf π.partition := rfl

/-- The number of blocks of a set partition pattern `π`. -/
@[expose] def numBlocks (π : SetPartitionPattern) : ℕ := #π.partition.parts

theorem numBlocks_def (π : SetPartitionPattern) : π.numBlocks = #π.partition.parts := rfl

@[simp, grind =] theorem numBlocks_rgf (π : SetPartitionPattern) :
    π.rgf.numBlocks = π.numBlocks := Finpartition.numBlocks_rgf π.partition

/-- Every set partition pattern has at least one block. -/
theorem numBlocks_pos (π : SetPartitionPattern) : 0 < π.numBlocks := by
  rw [← numBlocks_rgf]; exact π.rgf.numBlocks_pos π.size_pos

/-- The block count of a set partition pattern is at most its ground-set size. -/
theorem numBlocks_le_size (π : SetPartitionPattern) : π.numBlocks ≤ π.size := by
  rw [← numBlocks_rgf]; exact π.rgf.numBlocks_le

/-- Two `SetPartitionPattern` values with equal sizes and equal pointwise RGFs are equal. -/
theorem eq_of_size_eq {σ π : SetPartitionPattern} (hsz : σ.size = π.size)
    (hrgf : ∀ i : Fin σ.size, σ.rgf i = π.rgf (i.cast hsz)) : σ = π := by
  cases σ; cases π; dsimp at hsz; subst hsz; congr 1
  exact Finpartition.rgf_injective (RestrictedGrowth.ext_iff_apply.mpr hrgf)

/-- Extensionality characterization of `SetPartitionPattern` via size and RGF values. -/
theorem ext_iff {σ π : SetPartitionPattern} :
    σ = π ↔ ∃ hsz : σ.size = π.size, ∀ i : Fin σ.size, σ.rgf i = π.rgf (i.cast hsz) :=
  ⟨fun h ↦ by subst h; exact ⟨rfl, fun _ ↦ rfl⟩, fun ⟨hsz, hrgf⟩ ↦ eq_of_size_eq hsz hrgf⟩

/-- Computable decidable equality on `SetPartitionPattern`. -/
instance instDecidableEq : DecidableEq SetPartitionPattern := fun σ π ↦
  if hsz : σ.size = π.size then
    match σ, π, hsz with
    | ⟨_, _, P⟩, ⟨_, _, Q⟩, rfl =>
      if hPQ : P = Q then isTrue (by subst hPQ; rfl) else isFalse (fun h ↦ hPQ (by cases h; rfl))
  else isFalse (fun h ↦ hsz (congrArg size h))

/-- Construct a `SetPartitionPattern` from a positive size and a `Finpartition` of `Fin n`. -/
@[expose] def ofFinpartition {n : ℕ} (hn : 0 < n)
    (P : Finpartition (Finset.univ : Finset (Fin n))) : SetPartitionPattern := ⟨n, hn, P⟩

@[simp, grind =] theorem size_ofFinpartition {n : ℕ} (hn : 0 < n)
    (P : Finpartition (Finset.univ : Finset (Fin n))) : (ofFinpartition hn P).size = n := rfl

@[simp, grind =] theorem partition_ofFinpartition {n : ℕ} (hn : 0 < n)
    (P : Finpartition (Finset.univ : Finset (Fin n))) : (ofFinpartition hn P).partition = P := rfl

@[simp, grind =] theorem rgf_ofFinpartition {n : ℕ} (hn : 0 < n)
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    (ofFinpartition hn P).rgf = Finpartition.rgf P := rfl

@[simp, grind =] theorem numBlocks_ofFinpartition {n : ℕ} (hn : 0 < n)
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    (ofFinpartition hn P).numBlocks = #P.parts := rfl

@[simp, grind =] theorem ofFinpartition_partition (π : SetPartitionPattern) :
    ofFinpartition π.size_pos π.partition = π := rfl

/-- `ofFinpartition hn` is injective for every positive `n`. -/
theorem ofFinpartition_injective {n : ℕ} (hn : 0 < n) : Function.Injective (ofFinpartition hn) :=
  fun _ _ h ↦ by cases h; rfl

/-- Construct a `SetPartitionPattern` from a positive size and a `RestrictedGrowth n`. -/
@[expose] def ofRgf {n : ℕ} (hn : 0 < n) (w : RestrictedGrowth n) : SetPartitionPattern :=
  ofFinpartition hn w.toFinpartition

@[simp, grind =] theorem size_ofRgf {n : ℕ} (hn : 0 < n) (w : RestrictedGrowth n) :
    (ofRgf hn w).size = n := rfl

@[simp, grind =] theorem partition_ofRgf {n : ℕ} (hn : 0 < n) (w : RestrictedGrowth n) :
    (ofRgf hn w).partition = w.toFinpartition := rfl

@[simp, grind =] theorem rgf_ofRgf {n : ℕ} (hn : 0 < n) (w : RestrictedGrowth n) :
    (ofRgf hn w).rgf = w := Finpartition.rgf_toFinpartition w

@[simp, grind =] theorem numBlocks_ofRgf {n : ℕ} (hn : 0 < n) (w : RestrictedGrowth n) :
    (ofRgf hn w).numBlocks = w.numBlocks := Finpartition.card_parts_toFinpartition w

@[simp, grind =] theorem ofRgf_rgf (π : SetPartitionPattern) : ofRgf π.size_pos π.rgf = π := by
  simp only [ofRgf, rgf, Finpartition.toFinpartition_rgf, ofFinpartition_partition]

/-- Canonical bijection between patterns of positive size `n` and partitions of `Fin n`. -/
@[expose] def sizeEquiv (n : ℕ) (hn : 0 < n) :
    {π : SetPartitionPattern // π.size = n} ≃ Finpartition (Finset.univ : Finset (Fin n)) where
  toFun := fun ⟨π, h⟩ ↦ match π, h with | ⟨_, _, P⟩, rfl => P
  invFun P := ⟨ofFinpartition hn P, rfl⟩
  left_inv := fun ⟨π, h⟩ ↦ match π, h with | ⟨_, _, _⟩, rfl => rfl
  right_inv _ := rfl

@[simp, grind =] theorem sizeEquiv_symm_apply {n : ℕ} (hn : 0 < n)
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    ((sizeEquiv n hn).symm P : SetPartitionPattern) = ofFinpartition hn P := rfl

@[simp, grind =] theorem sizeEquiv_ofFinpartition {n : ℕ} (hn : 0 < n)
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    sizeEquiv n hn ⟨ofFinpartition hn P, rfl⟩ = P := rfl

/-- `ofRgf hn` is injective for every positive `n`. -/
theorem ofRgf_injective {n : ℕ} (hn : 0 < n) : Function.Injective (ofRgf hn) := fun u v h ↦ by
  have hp : u.toFinpartition = v.toFinpartition := congrArg (sizeEquiv n hn)
    (Subtype.ext h : (⟨ofRgf hn u, rfl⟩ : {π : SetPartitionPattern // π.size = n}) =
      ⟨ofRgf hn v, rfl⟩)
  rw [← Finpartition.rgf_toFinpartition u, ← Finpartition.rgf_toFinpartition v, hp]

/-- The finset of all set partition patterns of ground-set size `n` (empty when `n = 0`). -/
def patternsOfSize (n : ℕ) : Finset SetPartitionPattern :=
  if hn : 0 < n then Finset.univ.map ⟨ofRgf hn, ofRgf_injective hn⟩ else ∅

@[simp, grind =] theorem mem_patternsOfSize {n : ℕ} {π : SetPartitionPattern} :
    π ∈ patternsOfSize n ↔ π.size = n := by
  unfold patternsOfSize; split_ifs with hn
  · simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and]
    refine ⟨fun ⟨_, hw⟩ ↦ hw ▸ rfl, fun hsz ↦ ?_⟩
    cases π with
    | mk m hm P => dsimp at hsz; subst hsz; exact ⟨Finpartition.rgf P, ofRgf_rgf ⟨m, hm, P⟩⟩
  · simp only [Finset.notMem_empty, false_iff]; exact fun hsz ↦ hn (hsz ▸ π.size_pos)

@[simp, grind =] theorem card_patternsOfSize (n : ℕ) :
    (patternsOfSize n).card =
      if 0 < n then Fintype.card (Finpartition (Finset.univ : Finset (Fin n))) else 0 := by
  unfold patternsOfSize; split_ifs with hn
  · rw [Finset.card_map, Finset.card_univ,
      Fintype.card_congr (Finpartition.univEquivRestrictedGrowth n)]
  · simp

/-- The cardinality of `patternsOfSize n` in terms of `Fintype.card (RestrictedGrowth n)`. -/
theorem card_patternsOfSize_eq_card_rgf (n : ℕ) :
    (patternsOfSize n).card = if 0 < n then Fintype.card (RestrictedGrowth n) else 0 := by
  rw [card_patternsOfSize]
  split_ifs <;> simp [Fintype.card_congr (Finpartition.univEquivRestrictedGrowth n)]

@[simp, grind =] theorem patternsOfSize_zero : patternsOfSize 0 = ∅ := by simp [patternsOfSize]
end SetPartitionPattern

/-! ### 4. Pattern embeddings, containment, and avoidance -/
namespace Finpartition
/-- An embedding of a set partition pattern `π` into a partition `P` of `Fin n`: a strictly
increasing map `Fin π.size ↪o Fin n` whose induced RGF sequence in `P` is order-isomorphic to
`π.rgf`. -/
structure PatternEmbedding {n : ℕ} (π : SetPartitionPattern)
    (P : Finpartition (Finset.univ : Finset (Fin n))) where
  /-- The strictly increasing position map `Fin π.size ↪o Fin n`. -/
  toOrderEmbedding : Fin π.size ↪o Fin n
  /-- Preservation of relative RGF order. -/
  orderIso_rgf : IsOrderIsomorphic (fun i ↦ rgf P (toOrderEmbedding i)) π.rgf
namespace PatternEmbedding
variable {n : ℕ} {σ π : SetPartitionPattern} {P : Finpartition (Finset.univ : Finset (Fin n))}

/-- Coercion of a set partition pattern embedding to a map on positions. -/
instance instFunLike : FunLike (PatternEmbedding π P) (Fin π.size) (Fin n) where
  coe f := f.toOrderEmbedding
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h

@[simp] theorem coe_toOrderEmbedding (f : PatternEmbedding π P) : ⇑f.toOrderEmbedding = ⇑f := rfl

@[ext] theorem ext {f g : PatternEmbedding π P} (h : ∀ i, f i = g i) : f = g := DFunLike.ext f g h

/-- Computable decidable equality on `PatternEmbedding π P`. -/
instance instDecidableEq : DecidableEq (PatternEmbedding π P) := fun f g ↦
  decidable_of_iff (∀ i, f i = g i) ⟨ext, fun h i ↦ congrArg (· i) h⟩

/-- Every pattern embedding is strictly increasing on positions. -/
theorem strictMono (f : PatternEmbedding π P) : StrictMono f := f.toOrderEmbedding.strictMono

/-- Every pattern embedding is injective on positions. -/
theorem injective (f : PatternEmbedding π P) : Function.Injective f := f.toOrderEmbedding.injective

/-- Relative order of RGF entries is preserved and reflected by a pattern embedding. -/
theorem rgf_apply_lt_iff (f : PatternEmbedding π P) (i j : Fin π.size) :
    rgf P (f i) < rgf P (f j) ↔ π.rgf i < π.rgf j := f.orderIso_rgf i j

/-- Equality of RGF entries is preserved and reflected by a pattern embedding. -/
theorem rgf_apply_eq_iff (f : PatternEmbedding π P) (i j : Fin π.size) :
    rgf P (f i) = rgf P (f j) ↔ π.rgf i = π.rgf j := by
  constructor
  · intro h; exact le_antisymm
      (not_lt.mp fun hlt ↦ lt_irrefl _ (h ▸ (f.rgf_apply_lt_iff j i).mpr hlt))
      (not_lt.mp fun hlt ↦ lt_irrefl _ (h ▸ (f.rgf_apply_lt_iff i j).mpr hlt))
  · intro h; exact le_antisymm
      (not_lt.mp fun hlt ↦ lt_irrefl _ (h ▸ (f.rgf_apply_lt_iff j i).mp hlt))
      (not_lt.mp fun hlt ↦ lt_irrefl _ (h ▸ (f.rgf_apply_lt_iff i j).mp hlt))

/-- Relative order of block minima is preserved and reflected by a pattern embedding. -/
theorem partMin_apply_lt_iff (f : PatternEmbedding π P) (i j : Fin π.size) :
    partMin P (f i) < partMin P (f j) ↔ partMin π.partition i < partMin π.partition j := by
  rw [← Finpartition.rgf_apply_lt_iff, ← Finpartition.rgf_apply_lt_iff]
  exact f.rgf_apply_lt_iff i j

/-- Block-sharing is preserved and reflected by a pattern embedding. -/
theorem part_apply_eq_iff (f : PatternEmbedding π P) (i j : Fin π.size) :
    P.part (f i) = P.part (f j) ↔ π.partition.part i = π.partition.part j := by
  rw [← Finpartition.rgf_apply_eq_iff, ← Finpartition.rgf_apply_eq_iff]
  exact f.rgf_apply_eq_iff i j

/-- The identity pattern embedding of a `SetPartitionPattern` into its own partition. -/
@[expose] def refl (π : SetPartitionPattern) : PatternEmbedding π π.partition where
  toOrderEmbedding := (OrderIso.refl (Fin π.size)).toOrderEmbedding
  orderIso_rgf := IsOrderIsomorphic.refl π.rgf

@[simp, grind =] theorem refl_apply (π : SetPartitionPattern) (i : Fin π.size) : refl π i = i := rfl

/-- Composition of set partition pattern embeddings. -/
@[expose] def trans (f : PatternEmbedding π σ.partition) (g : PatternEmbedding σ P) :
    PatternEmbedding π P where
  toOrderEmbedding := f.toOrderEmbedding.trans g.toOrderEmbedding
  orderIso_rgf i j := (g.orderIso_rgf (f i) (f j)).trans (f.orderIso_rgf i j)

@[simp, grind =] theorem trans_apply (f : PatternEmbedding π σ.partition)
    (g : PatternEmbedding σ P) (i : Fin π.size) : (f.trans g) i = g (f i) := rfl

/-- The image finset of positions in `Fin n` hit by a pattern embedding `f`. -/
def img (f : PatternEmbedding π P) : Finset (Fin n) :=
  Finset.univ.map f.toOrderEmbedding.toEmbedding

@[simp, grind =] theorem mem_img {f : PatternEmbedding π P} {x : Fin n} :
    x ∈ f.img ↔ ∃ i, f i = x := by simp [img]

@[simp, grind =] theorem card_img (f : PatternEmbedding π P) : f.img.card = π.size := by simp [img]

/-- The image finset of any pattern embedding is nonempty. -/
theorem img_nonempty (f : PatternEmbedding π P) : f.img.Nonempty :=
  Finset.card_pos.mp (f.card_img.symm ▸ π.size_pos)
end PatternEmbedding

private lemma orderEmb_apply_orderEmbOfFin {k n : ℕ} (e : Fin k ↪o Fin n)
    (hS : (Finset.univ.map e.toEmbedding).card = k) (i : Fin k) :
    (Finset.univ.map e.toEmbedding).orderEmbOfFin hS i = e i := by
  let S := Finset.univ.map e.toEmbedding
  let g : Fin k → Fin k := fun j ↦
    (S.orderIsoOfFin hS).symm ⟨e j, Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩
  have hg : StrictMono g := fun _ _ hij ↦
    (S.orderIsoOfFin hS).symm.strictMono (show (⟨e _, _⟩ : S) < ⟨e _, _⟩ from e.strictMono hij)
  exact (congrArg (fun x : Fin k ↦ ((S.orderIsoOfFin hS x : S) : Fin n))
    (congrFun hg.eq_id i)).symm.trans (by simp [S, g])

/-- A partition `P` of `Fin n` contains a set partition pattern `π` when there exists a pattern
embedding of `π` into `P`. -/
@[expose] def ContainsPattern {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n)))
    (π : SetPartitionPattern) : Prop := Nonempty (PatternEmbedding π P)

theorem containsPattern_def {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n)))
    (π : SetPartitionPattern) : ContainsPattern P π ↔ Nonempty (PatternEmbedding π P) := Iff.rfl

/-- Subset-enumeration characterization of `Finpartition.ContainsPattern`. -/
theorem containsPattern_iff_exists_powersetCard {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) (π : SetPartitionPattern) :
    ContainsPattern P π ↔
      ∃ S ∈ (Finset.powersetCard π.size (Finset.univ : Finset (Fin n))).attach,
        IsOrderIsomorphic
          (fun i ↦ rgf P (S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2 i)) π.rgf := by
  constructor
  · rintro ⟨⟨e, hiso⟩⟩
    let S := Finset.univ.map e.toEmbedding
    have hS : S ∈ Finset.powersetCard π.size (Finset.univ : Finset (Fin n)) :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp [S]⟩
    refine ⟨⟨S, hS⟩, Finset.mem_attach _ _, fun i j ↦ ?_⟩
    have hi := orderEmb_apply_orderEmbOfFin e (Finset.mem_powersetCard.mp hS).2 i
    have hj := orderEmb_apply_orderEmbOfFin e (Finset.mem_powersetCard.mp hS).2 j
    change rgf P (S.orderEmbOfFin _ i) < rgf P (S.orderEmbOfFin _ j) ↔ π.rgf i < π.rgf j
    rw [hi, hj]; exact hiso i j
  · rintro ⟨S, -, hiso⟩; exact ⟨⟨S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2, hiso⟩⟩

/-- Computable decidability of `Finpartition.ContainsPattern`. -/
instance instDecidableContainsPattern {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) (π : SetPartitionPattern) :
    Decidable (ContainsPattern P π) :=
  decidable_of_iff
    (∃ S ∈ (Finset.powersetCard π.size (Finset.univ : Finset (Fin n))).attach,
      ∀ i j : Fin π.size,
        rgf P (S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2 i) <
          rgf P (S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2 j) ↔
        π.rgf i < π.rgf j)
    (containsPattern_iff_exists_powersetCard P π).symm

/-- Sagan's `=` and `<` characterization of set partition pattern containment on RGF values. -/
theorem containsPattern_iff_exists_eq_and_lt {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) (π : SetPartitionPattern) :
    ContainsPattern P π ↔
      ∃ e : Fin π.size ↪o Fin n,
        ∀ i j : Fin π.size,
          (rgf P (e i) = rgf P (e j) ↔ π.rgf i = π.rgf j) ∧
          (rgf P (e i) < rgf P (e j) ↔ π.rgf i < π.rgf j) :=
  ⟨fun ⟨f⟩ ↦ ⟨f.toOrderEmbedding, fun i j ↦ ⟨f.rgf_apply_eq_iff i j, f.rgf_apply_lt_iff i j⟩⟩,
   fun ⟨e, h⟩ ↦ ⟨⟨e, fun i j ↦ (h i j).2⟩⟩⟩

/-- Sagan's implication form of the `=` and `<` condition on RGF values. -/
theorem containsPattern_iff_exists_imp_eq_and_lt {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) (π : SetPartitionPattern) :
    ContainsPattern P π ↔
      ∃ e : Fin π.size ↪o Fin n,
        ∀ i j : Fin π.size,
          (π.rgf i = π.rgf j → rgf P (e i) = rgf P (e j)) ∧
          (π.rgf i < π.rgf j → rgf P (e i) < rgf P (e j)) := by
  refine ⟨fun ⟨f⟩ ↦ ⟨f.toOrderEmbedding, fun i j ↦
    ⟨(f.rgf_apply_eq_iff i j).mpr, (f.rgf_apply_lt_iff i j).mpr⟩⟩, fun ⟨e, h⟩ ↦ ⟨⟨e, fun i j ↦
      ⟨fun hlt ↦ ?_, (h i j).2⟩⟩⟩⟩
  rcases lt_trichotomy (π.rgf i) (π.rgf j) with h1 | h1 | h1
  · exact h1
  · exact absurd ((h i j).1 h1) (ne_of_lt hlt)
  · exact absurd ((h j i).2 h1) (not_lt_of_gt hlt)

/-- Block-minimum characterization of `Finpartition.ContainsPattern`. -/
theorem containsPattern_iff_exists_partMin {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) (π : SetPartitionPattern) :
    ContainsPattern P π ↔
      ∃ e : Fin π.size ↪o Fin n,
        IsOrderIsomorphic (fun i ↦ partMin P (e i)) (partMin π.partition) :=
  ⟨fun ⟨f⟩ ↦ ⟨f.toOrderEmbedding, f.partMin_apply_lt_iff⟩, fun ⟨e, h⟩ ↦ ⟨⟨e, fun i j ↦ by
    change rgf P (e i) < rgf P (e j) ↔ rgf π.partition i < rgf π.partition j
    rw [rgf_apply_lt_iff, rgf_apply_lt_iff]; exact h i j⟩⟩⟩

/-- Pattern containment requires `π.size ≤ n`. -/
theorem size_le_of_containsPattern {n : ℕ} {P : Finpartition (Finset.univ : Finset (Fin n))}
    {π : SetPartitionPattern} (h : ContainsPattern P π) : π.size ≤ n := by
  rcases h with ⟨f⟩; simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f f.injective

/-- No partition of `Fin n` contains a pattern of size strictly greater than `n`. -/
theorem not_containsPattern_of_lt {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n)))
    {π : SetPartitionPattern} (h : n < π.size) : ¬ ContainsPattern P π :=
  fun hc ↦ not_le_of_gt h (size_le_of_containsPattern hc)

@[simp] theorem not_containsPattern_zero (P : Finpartition (Finset.univ : Finset (Fin 0)))
    (π : SetPartitionPattern) : ¬ ContainsPattern P π := not_containsPattern_of_lt P π.size_pos

/-- A partition `P` of `Fin n` avoids a set partition pattern `π` when `P` does not contain
`π`. -/
@[expose] def AvoidsPattern {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n)))
    (π : SetPartitionPattern) : Prop := ¬ ContainsPattern P π

theorem avoidsPattern_def {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n)))
    (π : SetPartitionPattern) : AvoidsPattern P π ↔ ¬ ContainsPattern P π := Iff.rfl

@[simp, grind =] theorem avoidsPattern_iff {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) (π : SetPartitionPattern) :
    AvoidsPattern P π ↔ ¬ ContainsPattern P π := Iff.rfl

/-- Computable decidability of `Finpartition.AvoidsPattern`. -/
instance instDecidableAvoidsPattern {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n)))
    (π : SetPartitionPattern) : Decidable (AvoidsPattern P π) :=
  inferInstanceAs (Decidable (¬ ContainsPattern P π))

/-- Any partition of `Fin n` avoids every pattern of size strictly greater than `n`. -/
theorem avoidsPattern_of_lt {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n)))
    {π : SetPartitionPattern} (h : n < π.size) : AvoidsPattern P π :=
  not_containsPattern_of_lt P h

/-- The unique partition of `Fin 0` avoids every set partition pattern. -/
theorem avoidsPattern_zero (P : Finpartition (Finset.univ : Finset (Fin 0)))
    (π : SetPartitionPattern) : AvoidsPattern P π := not_containsPattern_zero P π

/-- The finset of all partitions of `Fin n` avoiding every pattern in `T`. -/
noncomputable def avoidSet (n : ℕ) (T : Set SetPartitionPattern) :
    Finset (Finpartition (Finset.univ : Finset (Fin n))) := by
  classical
  exact Finset.univ.filter fun P ↦ ∀ π ∈ T, AvoidsPattern P π

@[grind =] theorem mem_avoidSet_iff {n : ℕ} {T : Set SetPartitionPattern}
    {P : Finpartition (Finset.univ : Finset (Fin n))} :
    P ∈ avoidSet n T ↔ ∀ π ∈ T, AvoidsPattern P π := by
  classical
  unfold avoidSet; simp

/-- Avoidance sets are antitone in the forbidden pattern set. -/
theorem avoidSet_anti {n : ℕ} {T R : Set SetPartitionPattern} (h : T ⊆ R) :
    avoidSet n R ⊆ avoidSet n T := fun _ hP ↦
  mem_avoidSet_iff.mpr fun π hπ ↦ mem_avoidSet_iff.mp hP π (h hπ)

@[simp, grind =] theorem avoidSet_zero (T : Set SetPartitionPattern) :
    avoidSet 0 T = Finset.univ := by ext P; simp [mem_avoidSet_iff]

/-- The number of partitions of `Fin n` avoiding every pattern in `T`. -/
@[expose] noncomputable def avoidCount (n : ℕ) (T : Set SetPartitionPattern) : ℕ := #(avoidSet n T)

theorem avoidCount_def (n : ℕ) (T : Set SetPartitionPattern) :
    avoidCount n T = #(avoidSet n T) := rfl

/-- Avoidance counts are antitone in the forbidden pattern set. -/
theorem avoidCount_anti {n : ℕ} {T R : Set SetPartitionPattern} (h : T ⊆ R) :
    avoidCount n R ≤ avoidCount n T := by
  rw [avoidCount_def, avoidCount_def]; exact Finset.card_le_card (avoidSet_anti h)

@[simp, grind =] theorem avoidCount_zero (T : Set SetPartitionPattern) : avoidCount 0 T = 1 := by
  rw [avoidCount_def, avoidSet_zero, Finset.card_univ]
  have hbot : (Finset.univ : Finset (Fin 0)) = ⊥ := rfl
  rw [hbot]; exact Fintype.card_unique
end Finpartition

/-! ### 5. The pattern poset and Wilf-equivalence -/
namespace SetPartitionPattern
/-- A set partition pattern `σ` contains `π` when `σ.partition` contains `π`. -/
@[expose] def Contains (σ π : SetPartitionPattern) : Prop :=
  Finpartition.ContainsPattern σ.partition π

theorem contains_def (σ π : SetPartitionPattern) :
    σ.Contains π ↔ Finpartition.ContainsPattern σ.partition π := Iff.rfl

/-- Computable decidability of `SetPartitionPattern.Contains`. -/
instance instDecidableContains (σ π : SetPartitionPattern) : Decidable (σ.Contains π) :=
  inferInstanceAs (Decidable (Finpartition.ContainsPattern σ.partition π))

/-- A set partition pattern `σ` avoids `π` when `σ` does not contain `π`. -/
@[expose] def Avoids (σ π : SetPartitionPattern) : Prop := ¬ σ.Contains π

theorem avoids_def (σ π : SetPartitionPattern) : σ.Avoids π ↔ ¬ σ.Contains π := Iff.rfl

@[simp, grind =] theorem avoids_iff (σ π : SetPartitionPattern) :
    σ.Avoids π ↔ ¬ σ.Contains π := Iff.rfl

/-- Computable decidability of `SetPartitionPattern.Avoids`. -/
instance instDecidableAvoids (σ π : SetPartitionPattern) : Decidable (σ.Avoids π) :=
  inferInstanceAs (Decidable (¬ σ.Contains π))

/-- Two sets of set partition patterns `T` and `R` are Wilf-equivalent when they have the same
avoidance counts on `Fin n` for every `n ≥ 1`. -/
@[expose] def IsWilfEquivalent (T R : Set SetPartitionPattern) : Prop :=
  ∀ n : ℕ, 1 ≤ n → Finpartition.avoidCount n T = Finpartition.avoidCount n R

/-- Unfolding equivalence for `SetPartitionPattern.IsWilfEquivalent`. -/
theorem isWilfEquivalent_def (T R : Set SetPartitionPattern) :
    IsWilfEquivalent T R ↔
      ∀ n : ℕ, 1 ≤ n → Finpartition.avoidCount n T = Finpartition.avoidCount n R := Iff.rfl

/-- Wilf-equivalence is reflexive. -/
@[refl] theorem IsWilfEquivalent.refl (T : Set SetPartitionPattern) : IsWilfEquivalent T T :=
  fun _ _ ↦ rfl

/-- Wilf-equivalence is symmetric. -/
@[symm] theorem IsWilfEquivalent.symm {T R : Set SetPartitionPattern}
    (h : IsWilfEquivalent T R) : IsWilfEquivalent R T := fun n hn ↦ (h n hn).symm

/-- Wilf-equivalence is transitive. -/
@[trans] theorem IsWilfEquivalent.trans {T R S : Set SetPartitionPattern}
    (hTR : IsWilfEquivalent T R) (hRS : IsWilfEquivalent R S) : IsWilfEquivalent T S :=
  fun n hn ↦ (hTR n hn).trans (hRS n hn)

/-- Bijections between `T`-avoiding and `R`-avoiding partitions witness Wilf-equivalence. -/
theorem isWilfEquivalent_of_equiv {T R : Set SetPartitionPattern}
    (e : ∀ n : ℕ, 1 ≤ n →
      {P : Finpartition (Finset.univ : Finset (Fin n)) //
          ∀ π ∈ T, Finpartition.AvoidsPattern P π} ≃
        {P : Finpartition (Finset.univ : Finset (Fin n)) //
          ∀ π ∈ R, Finpartition.AvoidsPattern P π}) :
    IsWilfEquivalent T R := fun n hn ↦ by
  classical
  have hcard : ∀ U : Set SetPartitionPattern, Finpartition.avoidCount n U = Fintype.card
      {P : Finpartition (Finset.univ : Finset (Fin n)) //
        ∀ π ∈ U, Finpartition.AvoidsPattern P π} :=
    fun U ↦ by
      rw [Finpartition.avoidCount_def, ← Fintype.card_coe]
      exact Fintype.card_congr
        { toFun := fun P ↦ ⟨P.1, Finpartition.mem_avoidSet_iff.mp P.2⟩
          invFun := fun P ↦ ⟨P.1, Finpartition.mem_avoidSet_iff.mpr P.2⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [hcard T, hcard R]; exact Fintype.card_congr (e n hn)

/-- Two patterns of equal size with a pattern embedding between them are equal. -/
theorem eq_of_size_eq_of_embedding {π σ : SetPartitionPattern} (hsz : π.size = σ.size)
    (f : Finpartition.PatternEmbedding π σ.partition) : π = σ := by
  cases π with | mk m hm P => cases σ with | mk n hn Q =>
    dsimp at hsz; subst hsz
    have hid : (f : Fin m → Fin m) = id := f.strictMono.eq_id
    congr 1
    refine Finpartition.rgf_injective (RestrictedGrowth.eq_of_isOrderIsomorphic fun i j ↦ ?_)
    have hi : f i = i := congrFun hid i; have hj : f j = j := congrFun hid j
    have hlt := (f.rgf_apply_lt_iff i j).symm
    change ({ size := m, size_pos := hm, partition := P } : SetPartitionPattern).rgf i <
        ({ size := m, size_pos := hm, partition := P } : SetPartitionPattern).rgf j ↔
        ({ size := m, size_pos := hn, partition := Q } : SetPartitionPattern).rgf (f i) <
        ({ size := m, size_pos := hn, partition := Q } : SetPartitionPattern).rgf (f j) at hlt
    rw [hi, hj] at hlt; exact hlt

/-- The set partition pattern containment partial order: `π ≤ σ` iff `σ.Contains π`. -/
instance instPartialOrder : PartialOrder SetPartitionPattern where
  le π σ := σ.Contains π
  le_refl π := ⟨Finpartition.PatternEmbedding.refl π⟩
  le_trans _ _ _ := fun ⟨f⟩ ⟨g⟩ ↦ ⟨f.trans g⟩
  le_antisymm _ _ := fun ⟨f⟩ ⟨g⟩ ↦ eq_of_size_eq_of_embedding (le_antisymm
    (by simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f f.injective)
    (by simpa only [Fintype.card_fin] using Fintype.card_le_of_injective g g.injective)) f

theorem le_iff_contains {π σ : SetPartitionPattern} : π ≤ σ ↔ σ.Contains π := Iff.rfl

theorem le_iff_nonempty_embedding {π σ : SetPartitionPattern} :
    π ≤ σ ↔ Nonempty (Finpartition.PatternEmbedding π σ.partition) := Iff.rfl

/-- Pattern containment is monotone in ground-set size. -/
theorem size_le_of_le {π σ : SetPartitionPattern} (h : π ≤ σ) : π.size ≤ σ.size :=
  Finpartition.size_le_of_containsPattern h

/-- If `π ≤ σ` and `σ.size ≤ π.size`, then `π = σ`. -/
theorem eq_of_le_of_size_le {π σ : SetPartitionPattern} (hle : π ≤ σ) (hsz : σ.size ≤ π.size) :
    π = σ := by
  rcases hle with ⟨f⟩; exact eq_of_size_eq_of_embedding (le_antisymm (size_le_of_le ⟨f⟩) hsz) f

/-- Strict pattern containment is equivalent to containment with strictly smaller size. -/
theorem lt_iff_le_and_size_lt {π σ : SetPartitionPattern} :
    π < σ ↔ π ≤ σ ∧ π.size < σ.size :=
  ⟨fun h ↦ ⟨h.le, lt_of_le_of_ne (size_le_of_le h.le) fun heq ↦
    h.ne (eq_of_le_of_size_le h.le heq.ge)⟩,
   fun ⟨hle, hlt⟩ ↦ lt_of_le_of_ne hle fun heq ↦ hlt.ne (congrArg size heq)⟩

/-- Strict pattern containment implies strictly smaller ground-set size. -/
theorem size_lt_of_lt {π σ : SetPartitionPattern} (h : π < σ) : π.size < σ.size :=
  (lt_iff_le_and_size_lt.mp h).2

/-- Computable decidability of `π ≤ σ` on `SetPartitionPattern`. -/
instance instDecidableLE : DecidableLE SetPartitionPattern := fun π σ ↦
  inferInstanceAs (Decidable (σ.Contains π))

/-- Computable decidability of `π < σ` on `SetPartitionPattern`. -/
instance instDecidableLT : DecidableLT SetPartitionPattern := fun π σ ↦
  decidable_of_iff (π ≤ σ ∧ π.size < σ.size) lt_iff_le_and_size_lt.symm

/-- Avoidance is closed downward in the host pattern. -/
theorem Avoids.anti_left {τ π σ : SetPartitionPattern} (hπ : π.Avoids σ) (hτπ : τ ≤ π) :
    τ.Avoids σ := fun hστ ↦ hπ (le_trans hστ hτπ)

/-- Avoidance is closed upward in the forbidden pattern. -/
theorem Avoids.mono_right {π σ τ : SetPartitionPattern} (hπ : π.Avoids σ) (hστ : σ ≤ τ) :
    π.Avoids τ := fun hτπ ↦ hπ (le_trans hστ hτπ)

/-- The unique set partition pattern of size `1`. -/
@[expose] def pattern1 : SetPartitionPattern := ofFinpartition Nat.one_pos ⊤

@[simp, grind =] theorem size_pattern1 : pattern1.size = 1 := rfl

/-- Any set partition pattern of size `1` equals `pattern1`. -/
theorem eq_pattern1_of_size_eq_one {π : SetPartitionPattern} (h : π.size = 1) :
    π = pattern1 := by
  refine eq_of_size_eq h fun i ↦ ?_
  have h1 : π.rgf i = 1 := (congrArg π.rgf (Fin.ext (by have hi := i.isLt; omega))).trans
    (π.rgf.toFun_zero (h ▸ Nat.one_pos))
  have hcast : i.cast h = ⟨0, pattern1.size_pos⟩ := Fin.ext (by
    have hi : (i.cast h).1 < 1 := lt_of_lt_of_eq (i.cast h).isLt size_pattern1; omega)
  exact h1.trans
    ((congrArg pattern1.rgf hcast).trans (pattern1.rgf.toFun_zero pattern1.size_pos)).symm

/-- `pattern1` is contained in every set partition pattern. -/
theorem pattern1_le (π : SetPartitionPattern) : pattern1 ≤ π :=
  ⟨{ toOrderEmbedding := OrderEmbedding.ofStrictMono (fun _ ↦ ⟨0, π.size_pos⟩)
       (fun i j _ ↦ by have hi : i.1 < 1 := i.isLt; have hj : j.1 < 1 := j.isLt; omega)
     orderIso_rgf i j := by
       have hi : i.1 < 1 := i.isLt; have hj : j.1 < 1 := j.isLt
       have hij : i = j := Fin.ext (by omega)
       subst hij; exact ⟨fun h ↦ absurd h (lt_irrefl _), fun h ↦ absurd h (lt_irrefl _)⟩ }⟩

/-- `pattern1` is the least element of the set partition pattern poset. -/
instance instOrderBot : OrderBot SetPartitionPattern where bot := pattern1; bot_le := pattern1_le

@[simp, grind =] theorem bot_eq_pattern1 : (⊥ : SetPartitionPattern) = pattern1 := rfl

/-- The finite principal lower set `{σ | σ ≤ π}` of all patterns contained in `π`. -/
def lowerSetFinset (π : SetPartitionPattern) : Finset SetPartitionPattern :=
  ((Finset.Icc 1 π.size).biUnion patternsOfSize).filter (· ≤ π)

@[simp, grind =] theorem mem_lowerSetFinset {σ π : SetPartitionPattern} :
    σ ∈ lowerSetFinset π ↔ σ ≤ π := by
  simp only [lowerSetFinset, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Icc,
    mem_patternsOfSize, and_iff_right_iff_imp]
  intro hle; exact ⟨σ.size, ⟨σ.size_pos, size_le_of_le hle⟩, rfl⟩

/-- Computable `LocallyFiniteOrder` instance on `SetPartitionPattern`. -/
instance instLocallyFiniteOrder : LocallyFiniteOrder SetPartitionPattern where
  finsetIcc σ π := (lowerSetFinset π).filter (σ ≤ ·)
  finsetIco σ π := (lowerSetFinset π).filter (fun τ ↦ σ ≤ τ ∧ τ < π)
  finsetIoc σ π := (lowerSetFinset π).filter (σ < ·)
  finsetIoo σ π := (lowerSetFinset π).filter (fun τ ↦ σ < τ ∧ τ < π)
  finset_mem_Icc _ _ _ := by simp only [Finset.mem_filter, mem_lowerSetFinset]; tauto
  finset_mem_Ico _ _ _ := by
    simp only [Finset.mem_filter, mem_lowerSetFinset]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.2.le, h⟩⟩
  finset_mem_Ioc _ _ _ := by simp only [Finset.mem_filter, mem_lowerSetFinset]; tauto
  finset_mem_Ioo _ _ _ := by
    simp only [Finset.mem_filter, mem_lowerSetFinset]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.2.le, h⟩⟩

/-- Computable `LocallyFiniteOrderBot` instance on `SetPartitionPattern`. -/
instance instLocallyFiniteOrderBot : LocallyFiniteOrderBot SetPartitionPattern where
  finsetIic π := lowerSetFinset π
  finsetIio π := (lowerSetFinset π).filter (· < π)
  finset_mem_Iic _ _ := mem_lowerSetFinset
  finset_mem_Iio _ _ := by
    simp only [Finset.mem_filter, mem_lowerSetFinset]; exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h.le, h⟩⟩

/-- The size-2 set partition pattern with RGF `11` (one block `{0, 1}`). -/
@[expose] def pattern11 : SetPartitionPattern :=
  ofRgf Nat.zero_lt_two
    { toFun := fun _ ↦ 1, one_le := fun _ ↦ le_rfl
      exists_lt_eq := fun _ _ hj1 hjlt ↦ absurd (hj1.trans_lt hjlt) (lt_irrefl 1) }

/-- The size-2 set partition pattern with RGF `12` (two singleton blocks `{0}, {1}`). -/
@[expose] def pattern12 : SetPartitionPattern :=
  ofRgf Nat.zero_lt_two
    { toFun := fun i ↦ i.1 + 1, one_le := fun _ ↦ Nat.le_add_left 1 _
      exists_lt_eq := fun i j hj1 hjlt ↦
        ⟨⟨j - 1, by have := i.isLt; omega⟩, by change j - 1 < i.1; omega, by dsimp; omega⟩ }

@[simp, grind =] theorem size_pattern11 : pattern11.size = 2 := rfl

@[simp, grind =] theorem size_pattern12 : pattern12.size = 2 := rfl

private theorem patternEmbedding_fin2_eq_id {σ π : SetPartitionPattern} (hσ : σ.size = 2)
    (hπ : π.size = 2) (f : Finpartition.PatternEmbedding σ π.partition) :
    f ⟨0, hσ ▸ Nat.zero_lt_two⟩ = ⟨0, hπ ▸ Nat.zero_lt_two⟩ ∧
      f ⟨1, hσ ▸ Nat.one_lt_two⟩ = ⟨1, hπ ▸ Nat.one_lt_two⟩ := by
  have hlt : (f ⟨0, hσ ▸ Nat.zero_lt_two⟩).1 < (f ⟨1, hσ ▸ Nat.one_lt_two⟩).1 :=
    f.strictMono (by change (0 : ℕ) < 1; omega)
  have := lt_of_lt_of_eq (f ⟨0, hσ ▸ Nat.zero_lt_two⟩).isLt hπ
  have := lt_of_lt_of_eq (f ⟨1, hσ ▸ Nat.one_lt_two⟩).isLt hπ
  exact ⟨Fin.ext (by dsimp; omega), Fin.ext (by dsimp; omega)⟩

private lemma pattern12_rgf_lt :
    pattern12.rgf ⟨0, Nat.zero_lt_two⟩ < pattern12.rgf ⟨1, Nat.one_lt_two⟩ := by
  simp only [pattern12, rgf_ofRgf]; decide

private lemma not_pattern11_rgf_lt :
    ¬ pattern11.rgf ⟨0, Nat.zero_lt_two⟩ < pattern11.rgf ⟨1, Nat.one_lt_two⟩ := by
  simp only [pattern11, rgf_ofRgf]; decide

/-- `pattern11` is not contained in `pattern12`. -/
theorem not_pattern11_le_pattern12 : ¬ pattern11 ≤ pattern12 := by
  rintro ⟨f⟩; obtain ⟨h0, h1⟩ := patternEmbedding_fin2_eq_id size_pattern11 size_pattern12 f
  have hlt := f.rgf_apply_lt_iff ⟨0, Nat.zero_lt_two⟩ ⟨1, Nat.one_lt_two⟩
  rw [h0, h1] at hlt; exact not_pattern11_rgf_lt (hlt.mp pattern12_rgf_lt)

/-- `pattern12` is not contained in `pattern11`. -/
theorem not_pattern12_le_pattern11 : ¬ pattern12 ≤ pattern11 := by
  rintro ⟨f⟩; obtain ⟨h0, h1⟩ := patternEmbedding_fin2_eq_id size_pattern12 size_pattern11 f
  have hlt := f.rgf_apply_lt_iff ⟨0, Nat.zero_lt_two⟩ ⟨1, Nat.one_lt_two⟩
  rw [h0, h1] at hlt; exact not_pattern11_rgf_lt (hlt.mpr pattern12_rgf_lt)

/-- Distinctness witness `pattern11 ≠ pattern12`. -/
theorem pattern11_ne_pattern12 : pattern11 ≠ pattern12 := fun h ↦
  not_pattern11_le_pattern12 (h ▸ le_rfl)

/-- Non-vacuity witness: there exist two distinct size-2 patterns (`11` and `12`) that are
incomparable in the set partition pattern poset. -/
theorem exists_incomparable_size_two :
    ∃ σ π : SetPartitionPattern, σ.size = 2 ∧ π.size = 2 ∧ σ ≠ π ∧ ¬ σ ≤ π ∧ ¬ π ≤ σ :=
  ⟨pattern11, pattern12, rfl, rfl, pattern11_ne_pattern12,
    not_pattern11_le_pattern12, not_pattern12_le_pattern11⟩

/-- `SetPartitionPattern` is nontrivial, witnessed by `pattern11 ≠ pattern12`. -/
instance instNontrivial : Nontrivial SetPartitionPattern :=
  ⟨⟨pattern11, pattern12, pattern11_ne_pattern12⟩⟩
end SetPartitionPattern

end PaperLib
