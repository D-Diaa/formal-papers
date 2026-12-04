module

public import PaperLib.Combinatorics.Enumerative.PatriciaTree.Basic
public import Mathlib.MeasureTheory.Constructions.Pi

import PaperLib.Combinatorics.Enumerative.PatriciaTree.Height

/-!
# Measurability and Truncation Approximation for Tuple PATRICIA Heights

This module lifts `PaperLib.PatriciaTree.patriciaHeight` to finite tuples
`x : Fin n → (ℕ → Fin 2)` via `PaperLib.PatriciaTree.patriciaTupleHeight`, proves convergence from
finite prefix truncations `PaperLib.PatriciaTree.truncPrefix`, establishes measurability with
respect to the product $\sigma$-algebra on `Fin n → (ℕ → Fin 2)`, and transports the leave-one-out
self-bounding bounds to `PaperLib.PatriciaTree.patriciaTupleEraseHeight`.

## Main definitions

* `PaperLib.PatriciaTree.patriciaTupleHeight`: PATRICIA height of `{x 0, ..., x (n - 1)}` for a
  tuple `x : Fin n → (ℕ → Fin 2)`.
* `PaperLib.PatriciaTree.truncPrefix`: zero-padded finite prefix truncation of `x : ℕ → Fin 2`
  to length `K`.
* `PaperLib.PatriciaTree.patriciaTupleEraseHeight`: leave-one-out PATRICIA height omitting
  coordinate `i : Fin n` from `x : Fin n → (ℕ → Fin 2)`.

## Main results

* `PaperLib.PatriciaTree.patriciaTupleHeight_def`,
  `PaperLib.PatriciaTree.patriciaTupleHeight_zero`,
  `PaperLib.PatriciaTree.patriciaTupleHeight_one`,
  `PaperLib.PatriciaTree.patriciaTupleHeight_le_sub_one`,
  `PaperLib.PatriciaTree.patriciaTupleHeight_comp_equiv`:
  defining equation, base values, cardinality upper bound, and bijection-reindexing invariance.
* `PaperLib.PatriciaTree.branchingPrefixes_image_truncPrefix`,
  `PaperLib.PatriciaTree.monotone_patriciaTupleHeight_truncPrefix`,
  `PaperLib.PatriciaTree.patriciaTupleHeight_truncPrefix_le`,
  `PaperLib.PatriciaTree.patriciaTupleHeight_eq_iSup_truncPrefix`,
  `PaperLib.PatriciaTree.measurable_patriciaTupleHeight`:
  truncation stability, monotone exhaustion `H(x) = ⨆ K, H(truncPrefix K ∘ x)`, and
  measurability on the product $\sigma$-algebra.
* `PaperLib.PatriciaTree.patriciaTupleEraseHeight_def`,
  `PaperLib.PatriciaTree.patriciaTupleEraseHeight_update`,
  `PaperLib.PatriciaTree.patriciaTupleEraseHeight_eq_succAbove`,
  `PaperLib.PatriciaTree.measurable_patriciaTupleEraseHeight`,
  `PaperLib.PatriciaTree.patriciaTupleEraseHeight_le`,
  `PaperLib.PatriciaTree.patriciaTupleHeight_le_erase_add_one`,
  `PaperLib.PatriciaTree.sum_patriciaTupleHeight_sub_erase_le`:
  coordinate-update invariance, measurability, `0 ≤ H - H_i ≤ 1`, and the tuple self-bounding sum
  inequality.

## References

* S. Boucheron, G. Lugosi, and P. Massart, *Concentration Inequalities*, Oxford University Press,
  2013. DOI: `10.1093/acprof:oso/9780199535255.001.0001`.
* N. Alon and J. H. Spencer, *The Probabilistic Method*, John Wiley & Sons, 2008.
  DOI: `10.1002/9780470277331`.
* S. Boucheron, G. Lugosi, and P. Massart, *A sharp concentration inequality with applications*,
  Random Structures & Algorithms, 2000.
  DOI: `10.1002/(sici)1098-2418(200005)16:3<277::aid-rsa4>3.0.co;2-1`.
* L. Devroye, *Laws of large numbers and tail inequalities for random tries and PATRICIA trees*,
  Journal of Computational and Applied Mathematics, 2002. DOI: `10.1016/s0377-0427(01)00458-7`.
* B. Pittel, *Asymptotical Growth of a Class of Random Trees*, The Annals of Probability, 1985.
  DOI: `10.1214/aop/1176993000`.
-/

public section

namespace PaperLib.PatriciaTree

section TupleHeight

/-- PATRICIA tree height of the finite set `{x 0, ..., x (n - 1)}` associated with a tuple
`x : Fin n → (ℕ → Fin 2)`. -/
noncomputable def patriciaTupleHeight {n : ℕ} (x : Fin n → (ℕ → Fin 2)) : ℕ :=
  let _ := Classical.decEq (ℕ → Fin 2)
  patriciaHeight (Finset.univ.image x)

/-- Defining equation for `patriciaTupleHeight`. -/
theorem patriciaTupleHeight_def [DecidableEq (ℕ → Fin 2)] {n : ℕ} (x : Fin n → (ℕ → Fin 2)) :
    patriciaTupleHeight x = patriciaHeight (Finset.univ.image x) := by
  unfold patriciaTupleHeight
  refine congrArg patriciaHeight ?_
  ext y
  simp only [Finset.mem_image, Finset.mem_univ, true_and]

/-- The PATRICIA height of an empty tuple (`n = 0`) is `0`. -/
@[simp]
theorem patriciaTupleHeight_zero (x : Fin 0 → (ℕ → Fin 2)) : patriciaTupleHeight x = 0 := by
  classical
  rw [patriciaTupleHeight_def, Finset.univ_eq_empty, Finset.image_empty, patriciaHeight_empty]

/-- The PATRICIA height of a length-`1` tuple is `0`. -/
@[simp]
theorem patriciaTupleHeight_one (x : Fin 1 → (ℕ → Fin 2)) : patriciaTupleHeight x = 0 := by
  classical
  rw [patriciaTupleHeight_def, Finset.univ_unique, Finset.image_singleton, patriciaHeight_singleton]

/-- The PATRICIA height of an `n`-tuple is at most `n - 1`. -/
theorem patriciaTupleHeight_le_sub_one {n : ℕ} (x : Fin n → (ℕ → Fin 2)) :
    patriciaTupleHeight x ≤ n - 1 := by
  classical
  rw [patriciaTupleHeight_def]
  calc patriciaHeight (Finset.univ.image x)
    _ ≤ (Finset.univ.image x).card - 1 := patriciaHeight_le_card_sub_one _
    _ ≤ (Finset.univ : Finset (Fin n)).card - 1 :=
        Nat.sub_le_sub_right Finset.card_image_le 1
    _ = n - 1 := by simp

/-- Reindexing an `n`-tuple by a bijection `e : Fin m ≃ Fin n` preserves `patriciaTupleHeight`. -/
theorem patriciaTupleHeight_comp_equiv {m n : ℕ} (e : Fin m ≃ Fin n)
    (x : Fin n → (ℕ → Fin 2)) :
    patriciaTupleHeight (x ∘ e) = patriciaTupleHeight x := by
  classical
  rw [patriciaTupleHeight_def, patriciaTupleHeight_def]
  congr 1
  ext y
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨e i, hi⟩, fun ⟨j, hj⟩ ↦ ⟨e.symm j, by simpa using hj⟩⟩

end TupleHeight

section TruncationAndMeasurability

/-- Zero-pad an infinite binary sequence `x : ℕ → Fin 2` beyond coordinate `K - 1`. -/
def truncPrefix (K : ℕ) (x : ℕ → Fin 2) : ℕ → Fin 2 :=
  fun t ↦ if t < K then x t else 0

/-- Defining equation for `truncPrefix`. -/
theorem truncPrefix_def (K : ℕ) (x : ℕ → Fin 2) :
    truncPrefix K x = fun t ↦ if t < K then x t else 0 := by
  unfold truncPrefix
  rfl

/-- Below `K`, `truncPrefix K x` agrees with `x`. -/
@[simp, grind =]
theorem truncPrefix_apply_lt {K : ℕ} (x : ℕ → Fin 2) {t : ℕ} (ht : t < K) :
    truncPrefix K x t = x t := by
  rw [truncPrefix_def]
  dsimp only
  split_ifs
  rfl

/-- At or above `K`, `truncPrefix K x` equals `0`. -/
theorem truncPrefix_apply_ge {K : ℕ} (x : ℕ → Fin 2) {t : ℕ} (ht : K ≤ t) :
    truncPrefix K x t = 0 := by
  rw [truncPrefix_def]
  dsimp only
  split_ifs with h
  · exact absurd ht (Nat.not_le_of_gt h)
  · rfl

/-- Truncating to length `0` produces the constant zero sequence. -/
@[simp]
theorem truncPrefix_zero (x : ℕ → Fin 2) : truncPrefix 0 x = fun _ ↦ 0 := by
  funext t
  exact truncPrefix_apply_ge x (Nat.zero_le t)

/-- Truncating all sequences of a tuple to length `K` filters `branchingPrefixes` to depths
strictly below `K`. -/
theorem branchingPrefixes_image_truncPrefix [DecidableEq (ℕ → Fin 2)] {n : ℕ} (K : ℕ)
    (x : Fin n → (ℕ → Fin 2)) (i₀ : Fin n) :
    branchingPrefixes (Finset.univ.image (fun i ↦ truncPrefix K (x i))) (truncPrefix K (x i₀)) =
      (branchingPrefixes (Finset.univ.image x) (x i₀)).filter (· < K) := by
  ext k
  simp only [Finset.mem_filter, mem_branchingPrefixes_iff, Finset.mem_image, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨y', ⟨j, rfl⟩, hjne, hall, hne⟩
    by_cases hkK : k < K
    · have hjx : x j ≠ x i₀ := fun h ↦ by
        apply hjne
        rw [h]
      refine ⟨⟨x j, ⟨j, rfl⟩, hjx, fun t ht ↦ ?_, ?_⟩, hkK⟩
      · have h1 := hall t ht
        rw [truncPrefix_apply_lt _ (ht.trans hkK), truncPrefix_apply_lt _ (ht.trans hkK)] at h1
        exact h1
      · rw [truncPrefix_apply_lt _ hkK, truncPrefix_apply_lt _ hkK] at hne
        exact hne
    · exfalso
      have hk_ge : K ≤ k := Nat.le_of_not_lt hkK
      rw [truncPrefix_apply_ge _ hk_ge, truncPrefix_apply_ge _ hk_ge] at hne
      exact hne rfl
  · rintro ⟨⟨y, ⟨j, rfl⟩, _, hall, hne⟩, hkK⟩
    have hjne : truncPrefix K (x j) ≠ truncPrefix K (x i₀) := fun h ↦ by
      have hk := congrFun h k
      rw [truncPrefix_apply_lt _ hkK, truncPrefix_apply_lt _ hkK] at hk
      exact hne hk
    refine ⟨truncPrefix K (x j), ⟨j, rfl⟩, hjne, fun t ht ↦ ?_, ?_⟩
    · rw [truncPrefix_apply_lt _ (ht.trans hkK), truncPrefix_apply_lt _ (ht.trans hkK)]
      exact hall t ht
    · rw [truncPrefix_apply_lt _ hkK, truncPrefix_apply_lt _ hkK]
      exact hne

/-- Truncated PATRICIA tuple height is monotone in the truncation horizon `K`. -/
theorem monotone_patriciaTupleHeight_truncPrefix {n : ℕ} (x : Fin n → (ℕ → Fin 2)) :
    Monotone (fun K ↦ patriciaTupleHeight (fun i ↦ truncPrefix K (x i))) := by
  classical
  intro K₁ K₂ hK
  simp only [patriciaTupleHeight_def, patriciaHeight_eq_sup, Finset.sup_image]
  refine Finset.sup_le fun i hi ↦ ?_
  have hsub :
      branchingPrefixes (Finset.univ.image (fun j ↦ truncPrefix K₁ (x j)))
          (truncPrefix K₁ (x i)) ⊆
        branchingPrefixes (Finset.univ.image (fun j ↦ truncPrefix K₂ (x j)))
          (truncPrefix K₂ (x i)) := by
    rw [branchingPrefixes_image_truncPrefix, branchingPrefixes_image_truncPrefix]
    intro k hk
    rw [Finset.mem_filter] at hk ⊢
    exact ⟨hk.1, lt_of_lt_of_le hk.2 hK⟩
  calc (branchingPrefixes (Finset.univ.image (fun j ↦ truncPrefix K₁ (x j)))
        (truncPrefix K₁ (x i))).card
    _ ≤ (branchingPrefixes (Finset.univ.image (fun j ↦ truncPrefix K₂ (x j)))
        (truncPrefix K₂ (x i))).card := Finset.card_le_card hsub
    _ ≤ Finset.univ.sup (fun j ↦
        (branchingPrefixes (Finset.univ.image (fun t ↦ truncPrefix K₂ (x t)))
          (truncPrefix K₂ (x j))).card) :=
        Finset.le_sup (f := fun j ↦ (branchingPrefixes
          (Finset.univ.image (fun t ↦ truncPrefix K₂ (x t))) (truncPrefix K₂ (x j))).card) hi

/-- Truncating to any horizon `K` never exceeds the true tuple PATRICIA height. -/
theorem patriciaTupleHeight_truncPrefix_le {n : ℕ} (K : ℕ) (x : Fin n → (ℕ → Fin 2)) :
    patriciaTupleHeight (fun i ↦ truncPrefix K (x i)) ≤ patriciaTupleHeight x := by
  classical
  simp only [patriciaTupleHeight_def, patriciaHeight_eq_sup, Finset.sup_image]
  refine Finset.sup_le fun i hi ↦ ?_
  have hle :
      (branchingPrefixes (Finset.univ.image (fun j ↦ truncPrefix K (x j)))
        (truncPrefix K (x i))).card ≤ (branchingPrefixes (Finset.univ.image x) (x i)).card := by
    rw [branchingPrefixes_image_truncPrefix]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  exact hle.trans
    (Finset.le_sup (f := fun j ↦ (branchingPrefixes (Finset.univ.image x) (x j)).card) hi)

/-- The tuple PATRICIA height equals the supremum over truncation horizons `K : ℕ`. -/
theorem patriciaTupleHeight_eq_iSup_truncPrefix {n : ℕ} (x : Fin n → (ℕ → Fin 2)) :
    patriciaTupleHeight x = ⨆ K : ℕ, patriciaTupleHeight (fun i ↦ truncPrefix K (x i)) := by
  classical
  let S : Finset (ℕ → Fin 2) := Finset.univ.image x
  let K₀ : ℕ := maxLcp S + 1
  have hbdd : BddAbove (Set.range fun K ↦ patriciaTupleHeight (fun i ↦ truncPrefix K (x i))) :=
    ⟨patriciaTupleHeight x, fun _ ⟨K, hK⟩ ↦ hK ▸ patriciaTupleHeight_truncPrefix_le K x⟩
  refine le_antisymm ?_ (ciSup_le fun K ↦ patriciaTupleHeight_truncPrefix_le K x)
  have hEq : patriciaTupleHeight x = patriciaTupleHeight (fun i ↦ truncPrefix K₀ (x i)) := by
    simp only [patriciaTupleHeight_def, patriciaHeight_eq_sup, Finset.sup_image]
    refine Finset.sup_congr rfl fun i _hi ↦ ?_
    change (branchingPrefixes (Finset.univ.image x) (x i)).card =
      (branchingPrefixes (Finset.univ.image (fun j ↦ truncPrefix K₀ (x j)))
        (truncPrefix K₀ (x i))).card
    rw [branchingPrefixes_image_truncPrefix]
    congr 1
    ext k
    simp only [Finset.mem_filter, iff_self_and]
    intro hk
    rw [branchingPrefixes_def, Finset.mem_image] at hk
    obtain ⟨y, hy, rfl⟩ := hk
    rw [Finset.mem_erase] at hy
    have hxi : x i ∈ S := Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    have hyS : y ∈ S := hy.2
    exact Nat.lt_succ_of_le (le_maxLcp hxi hyS)
  rw [hEq]
  exact le_ciSup hbdd K₀

private lemma measurable_patriciaTupleHeight_truncPrefix (n K : ℕ) :
    Measurable
      (fun x : Fin n → (ℕ → Fin 2) ↦ patriciaTupleHeight (fun i ↦ truncPrefix K (x i))) := by
  let proj : (Fin n → (ℕ → Fin 2)) → (Fin n → Fin K → Fin 2) := fun x i t ↦ x i t.val
  let lift : (Fin n → Fin K → Fin 2) → ℕ :=
    fun u ↦ patriciaTupleHeight (fun i t ↦ if h : t < K then u i ⟨t, h⟩ else 0)
  have hcomp :
      (fun x : Fin n → (ℕ → Fin 2) ↦ patriciaTupleHeight (fun i ↦ truncPrefix K (x i))) =
        lift ∘ proj := by
    funext x
    simp only [Function.comp_apply, lift, proj, truncPrefix_def]
    congr 1
  rw [hcomp]
  refine Measurable.comp Measurable.of_discrete ?_
  exact measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun t ↦
    (measurable_pi_apply t.val).comp (measurable_pi_apply i)

/-- The tuple PATRICIA height `patriciaTupleHeight` is measurable on the product space
`Fin n → (ℕ → Fin 2)`. -/
theorem measurable_patriciaTupleHeight (n : ℕ) :
    Measurable (patriciaTupleHeight : (Fin n → (ℕ → Fin 2)) → ℕ) := by
  have heq :
      (patriciaTupleHeight : (Fin n → (ℕ → Fin 2)) → ℕ) =
        fun x ↦ ⨆ K : ℕ, patriciaTupleHeight (fun i ↦ truncPrefix K (x i)) :=
    funext patriciaTupleHeight_eq_iSup_truncPrefix
  rw [heq]
  refine measurable_to_countable' fun m ↦ ?_
  have hpre :
      (fun x : Fin n → (ℕ → Fin 2) ↦
          ⨆ K : ℕ, patriciaTupleHeight (fun i ↦ truncPrefix K (x i))) ⁻¹' {m} =
        (⋂ K : ℕ, {x | patriciaTupleHeight (fun i ↦ truncPrefix K (x i)) ≤ m}) ∩
          (⋃ K : ℕ, {x | patriciaTupleHeight (fun i ↦ truncPrefix K (x i)) = m}) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_iUnion, Set.mem_ofPred_eq]
    have hbdd : BddAbove (Set.range fun K ↦ patriciaTupleHeight (fun i ↦ truncPrefix K (x i))) :=
      ⟨patriciaTupleHeight x, fun _ ⟨K, hK⟩ ↦ hK ▸ patriciaTupleHeight_truncPrefix_le K x⟩
    constructor
    · intro hm
      refine ⟨fun K ↦ hm ▸ le_ciSup hbdd K, ?_⟩
      by_contra! hne
      have hle : ∀ K, patriciaTupleHeight (fun i ↦ truncPrefix K (x i)) ≤ m - 1 := by
        intro K
        have hK : patriciaTupleHeight (fun i ↦ truncPrefix K (x i)) ≤ m := hm ▸ le_ciSup hbdd K
        have hneK := hne K
        omega
      have hsup_le : ⨆ K, patriciaTupleHeight (fun i ↦ truncPrefix K (x i)) ≤ m - 1 :=
        ciSup_le hle
      have h0 : m = 0 := by omega
      subst h0
      have hk0 : patriciaTupleHeight (fun i ↦ truncPrefix 0 (x i)) ≤ 0 := hm ▸ le_ciSup hbdd 0
      exact hne 0 (Nat.le_zero.mp hk0)
    · rintro ⟨hle, ⟨K, hK⟩⟩
      exact le_antisymm (ciSup_le hle) (hK ▸ le_ciSup hbdd K)
  rw [hpre]
  refine MeasurableSet.inter ?_ ?_
  · refine MeasurableSet.iInter fun K ↦ ?_
    exact (measurable_patriciaTupleHeight_truncPrefix n K) (measurableSet_Iic)
  · refine MeasurableSet.iUnion fun K ↦ ?_
    exact (measurable_patriciaTupleHeight_truncPrefix n K) (measurableSet_singleton m)

end TruncationAndMeasurability

section TupleLeaveOneOut

/-- Leave-one-out PATRICIA height obtained by omitting coordinate `i : Fin n` from the tuple
`x : Fin n → (ℕ → Fin 2)`. -/
noncomputable def patriciaTupleEraseHeight {n : ℕ} (i : Fin n) (x : Fin n → (ℕ → Fin 2)) : ℕ :=
  let _ := Classical.decEq (ℕ → Fin 2)
  patriciaHeight ((Finset.univ.erase i).image x)

/-- Defining equation for `patriciaTupleEraseHeight`. -/
theorem patriciaTupleEraseHeight_def [DecidableEq (ℕ → Fin 2)] {n : ℕ} (i : Fin n)
    (x : Fin n → (ℕ → Fin 2)) :
    patriciaTupleEraseHeight i x = patriciaHeight ((Finset.univ.erase i).image x) := by
  unfold patriciaTupleEraseHeight
  refine congrArg patriciaHeight ?_
  ext y
  simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]

/-- Updating coordinate `i` does not change `patriciaTupleEraseHeight i`. -/
@[simp]
theorem patriciaTupleEraseHeight_update {n : ℕ} (i : Fin n) (x : Fin n → (ℕ → Fin 2))
    (y : ℕ → Fin 2) :
    patriciaTupleEraseHeight i (Function.update x i y) = patriciaTupleEraseHeight i x := by
  classical
  rw [patriciaTupleEraseHeight_def, patriciaTupleEraseHeight_def]
  congr 1
  refine Finset.image_congr fun j hj ↦ ?_
  rw [Finset.mem_coe, Finset.mem_erase] at hj
  exact Function.update_of_ne hj.1 y x

/-- Dropping coordinate `i : Fin (m + 1)` via `i.succAbove` reduces `patriciaTupleEraseHeight i x`
to `patriciaTupleHeight` on `Fin m`. -/
theorem patriciaTupleEraseHeight_eq_succAbove {m : ℕ} (i : Fin (m + 1))
    (x : Fin (m + 1) → (ℕ → Fin 2)) :
    patriciaTupleEraseHeight i x = patriciaTupleHeight (fun j ↦ x (i.succAbove j)) := by
  classical
  rw [patriciaTupleEraseHeight_def, patriciaTupleHeight_def]
  congr 1
  ext y
  simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
  constructor
  · rintro ⟨k, hki, rfl⟩
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki
    exact ⟨j, rfl⟩
  · rintro ⟨j, rfl⟩
    exact ⟨i.succAbove j, Fin.succAbove_ne i j, rfl⟩

/-- The leave-one-out height `patriciaTupleEraseHeight i` is measurable on
`Fin n → (ℕ → Fin 2)`. -/
theorem measurable_patriciaTupleEraseHeight {n : ℕ} (i : Fin n) :
    Measurable (patriciaTupleEraseHeight i) := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    have heq : patriciaTupleEraseHeight i =
        fun x : Fin (m + 1) → (ℕ → Fin 2) ↦ patriciaTupleHeight (fun j ↦ x (i.succAbove j)) :=
      funext (patriciaTupleEraseHeight_eq_succAbove i)
    rw [heq]
    exact (measurable_patriciaTupleHeight m).comp
      (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (i.succAbove j))

/-- Omitting coordinate `i` does not increase `patriciaTupleHeight`. -/
theorem patriciaTupleEraseHeight_le {n : ℕ} (i : Fin n) (x : Fin n → (ℕ → Fin 2)) :
    patriciaTupleEraseHeight i x ≤ patriciaTupleHeight x := by
  classical
  rw [patriciaTupleEraseHeight_def, patriciaTupleHeight_def]
  exact patriciaHeight_mono (Finset.image_subset_image (Finset.erase_subset i Finset.univ))

/-- Omitting coordinate `i` decreases `patriciaTupleHeight` by at most `1`. -/
theorem patriciaTupleHeight_le_erase_add_one {n : ℕ} (i : Fin n) (x : Fin n → (ℕ → Fin 2)) :
    patriciaTupleHeight x ≤ patriciaTupleEraseHeight i x + 1 := by
  classical
  rw [patriciaTupleHeight_def, patriciaTupleEraseHeight_def]
  have hins : Finset.univ.image x = insert (x i) ((Finset.univ.erase i).image x) := by
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase,
      and_true]
    constructor
    · rintro ⟨j, rfl⟩
      by_cases hji : j = i
      · exact Or.inl (congrArg x hji)
      · exact Or.inr ⟨j, hji, rfl⟩
    · rintro (rfl | ⟨j, _, rfl⟩)
      · exact ⟨i, rfl⟩
      · exact ⟨j, rfl⟩
  rw [hins]
  exact patriciaHeight_insert_le_add_one (x i) ((Finset.univ.erase i).image x)

/-- Tuple leave-one-out self-bounding inequality:
`∑ i : Fin n, (patriciaTupleHeight x - patriciaTupleEraseHeight i x) ≤
patriciaTupleHeight x + 1`. -/
theorem sum_patriciaTupleHeight_sub_erase_le {n : ℕ} (x : Fin n → (ℕ → Fin 2)) :
    ∑ i : Fin n, (patriciaTupleHeight x - patriciaTupleEraseHeight i x) ≤
      patriciaTupleHeight x + 1 := by
  classical
  let S : Finset (ℕ → Fin 2) := Finset.univ.image x
  let U : Finset (Fin n) := Finset.univ.filter (fun i ↦ ∀ j, x j = x i → j = i)
  have hsum_U :
      ∑ i : Fin n, (patriciaTupleHeight x - patriciaTupleEraseHeight i x) =
        ∑ i ∈ U, (patriciaHeight S - patriciaHeight (S.erase (x i))) := by
    rw [← Finset.sum_sdiff (Finset.filter_subset (fun i ↦ ∀ j, x j = x i → j = i) Finset.univ)]
    have hzero :
        ∑ i ∈ Finset.univ \ U, (patriciaTupleHeight x - patriciaTupleEraseHeight i x) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Finset.mem_sdiff, Finset.mem_filter] at hi
      push Not at hi
      obtain ⟨j, hjx, hji⟩ := hi.2 hi.1
      have heq_img : (Finset.univ.erase i).image x = Finset.univ.image x := by
        ext y
        simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
        constructor
        · rintro ⟨k, _, rfl⟩; exact ⟨k, rfl⟩
        · rintro ⟨k, rfl⟩
          by_cases hki : k = i
          · subst hki; exact ⟨j, hji, hjx⟩
          · exact ⟨k, hki, rfl⟩
      have heq : patriciaTupleEraseHeight i x = patriciaTupleHeight x := by
        rw [patriciaTupleEraseHeight_def, patriciaTupleHeight_def, heq_img]
      omega
    rw [hzero, zero_add]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_filter] at hi
    have heq_er : (Finset.univ.erase i).image x = S.erase (x i) := by
      ext y
      simp only [S, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
      constructor
      · rintro ⟨k, hki, rfl⟩
        exact ⟨fun h ↦ hki (hi.2 k h), k, rfl⟩
      · rintro ⟨hyx, k, rfl⟩
        exact ⟨k, fun h ↦ hyx (congrArg x h), rfl⟩
    rw [patriciaTupleHeight_def, patriciaTupleEraseHeight_def, heq_er]
  have hinj : Set.InjOn x U := by
    intro i _hi j hj hij
    have hj' := Finset.mem_filter.mp (Finset.mem_coe.mp hj)
    exact hj'.2 i hij
  have himg_sub : U.image x ⊆ S := Finset.image_subset_image (Finset.filter_subset _ _)
  calc ∑ i : Fin n, (patriciaTupleHeight x - patriciaTupleEraseHeight i x)
    _ = ∑ i ∈ U, (patriciaHeight S - patriciaHeight (S.erase (x i))) := hsum_U
    _ = ∑ s ∈ U.image x, (patriciaHeight S - patriciaHeight (S.erase s)) := by
        symm
        exact Finset.sum_image (fun i hi j hj hij ↦ hinj hi hj hij)
    _ ≤ ∑ s ∈ S, (patriciaHeight S - patriciaHeight (S.erase s)) :=
        Finset.sum_le_sum_of_subset himg_sub
    _ ≤ patriciaHeight S + 1 := sum_patriciaHeight_sub_erase_le S
    _ = patriciaTupleHeight x + 1 := by rw [patriciaTupleHeight_def]

end TupleLeaveOneOut

end PaperLib.PatriciaTree
