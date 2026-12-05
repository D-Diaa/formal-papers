module

public import PaperLib.Combinatorics.Enumerative.PartitionPattern.Defs
public import Mathlib.Combinatorics.Enumerative.Composition

/-!
# Enumeration of Partitions Avoiding Small Set Partition Patterns

Classification and bijective enumeration of finite set partitions avoiding single set partition
patterns of sizes `1`, `2`, and `3` via restricted growth functions and integer compositions,
proved under standard Lean axioms.

## Main definitions

- `PaperLib.SetPartitionPattern.allOnesPattern`: single-block all-ones pattern `1^k` (`k > 0`).
- `PaperLib.SetPartitionPattern.pattern111`, `PaperLib.SetPartitionPattern.pattern112`,
  `PaperLib.SetPartitionPattern.pattern121`, `PaperLib.SetPartitionPattern.pattern122`,
  `PaperLib.SetPartitionPattern.pattern123`: the five size-3 set partition patterns.
- `PaperLib.Finpartition.avoidPattern123Equiv`, `PaperLib.Finpartition.avoidPattern122Equiv`:
  subset bijections for `123`- and `122`-avoiding partitions (`n ≥ 1`).
- `PaperLib.RestrictedGrowth.ofComposition121`, `PaperLib.RestrictedGrowth.ofComposition112`,
  `PaperLib.Finpartition.ofComposition121`, `PaperLib.Finpartition.ofComposition112`,
  `PaperLib.Finpartition.avoidPattern121Equiv`, `PaperLib.Finpartition.avoidPattern112Equiv`:
  composition bijections for `121`- and `112`-avoiding partitions.

## Main results

- `PaperLib.Finpartition.avoidsPattern_allOnesPattern_iff`,
  `PaperLib.Finpartition.avoidCount_pattern11`, `PaperLib.Finpartition.avoidCount_pattern12`,
  `PaperLib.SetPartitionPattern.isWilfEquivalent_pattern11_pattern12`,
  `PaperLib.SetPartitionPattern.not_isWilfEquivalent_pattern1_pattern11`.
- `PaperLib.SetPartitionPattern.patternsOfSize_three_eq`,
  `PaperLib.SetPartitionPattern.size_three_and_two_le_numBlocks_iff`.
- `PaperLib.Finpartition.avoidCount_pattern123`, `PaperLib.Finpartition.avoidCount_pattern122`,
  `PaperLib.Finpartition.avoidCount_pattern121`, `PaperLib.Finpartition.avoidCount_pattern112`.
- `PaperLib.SetPartitionPattern.avoidCount_eq_two_pow_of_size_three`,
  `PaperLib.SetPartitionPattern.isWilfEquivalent_of_size_three`,
  `PaperLib.SetPartitionPattern.not_isWilfEquivalent_pattern111_pattern123`.

## References

- A. M. Goyt, *Avoidance of partitions of a three-element set*, Adv. in Appl. Math. (2007),
  `doi:10.1016/j.aam.2006.07.006`.
- V. Jelínek and T. Mansour, *On Pattern-Avoiding Partitions*, Electron. J. Combin. (2008),
  `doi:10.37236/763`.
- M. Klazar, *Counting Pattern-free Set Partitions I: A Generalization of Stirling Numbers of the
  Second Kind*, European J. Combin. (2000), `doi:10.1006/eujc.1999.0353`.
- S. Kitaev, *Patterns in Permutations and Words*, Springer, Berlin (2011),
  `doi:10.1007/978-3-642-17333-2`.
- L. Comtet, *Advanced Combinatorics*, D. Reidel Publishing Company (1974),
  `doi:10.1007/978-94-010-2196-8`.
-/

public section

namespace PaperLib

open scoped Finset

/-! ### 1. The all-ones pattern and size-2 avoidance -/

namespace RestrictedGrowth

private lemma eq_of_step {n : ℕ} {u w : Fin n → ℕ}
    (h : ∀ idx : Fin n, (∀ r < idx, u r = w r) → u idx = w idx) : u = w := by
  funext i; suffices ∀ k (hk : k < n), u ⟨k, hk⟩ = w ⟨k, hk⟩ from this i.1 i.2
  intro k hk; induction k using Nat.strong_induction_on with
  | ind k ih => exact h ⟨k, hk⟩ fun r hr ↦ ih r.1 hr r.2

private lemma numBlocks_eq_of_bounds {n m : ℕ} (w : RestrictedGrowth n) (hle : ∀ i, w i ≤ m)
    (hex : ∀ v, 1 ≤ v → v ≤ m → ∃ i, w i = v) : w.numBlocks = m := by
  have himg : Finset.univ.image w.toFun = Finset.Icc 1 m := Finset.ext fun v ↦ by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_Icc]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨hi ▸ w.one_le i, hi ▸ hle i⟩, fun ⟨h1, h2⟩ ↦ hex v h1 h2⟩
  rw [numBlocks_def, himg, Nat.card_Icc]; omega

private lemma apply_eq_succ_of_injective {n : ℕ} (w : RestrictedGrowth n)
    (hinj : Function.Injective w) (i : Fin n) : w i = i.1 + 1 := by
  suffices ∀ k (hkn : k < n), w ⟨k, hkn⟩ = k + 1 from this i.1 i.2
  intro k hkn; induction k using Nat.strong_induction_on with
  | ind k ih =>
    refine le_antisymm (w.toFun_le_succ ⟨k, hkn⟩) (le_of_not_gt fun hlt ↦ ?_)
    have hpos : 1 ≤ w ⟨k, hkn⟩ := w.one_le ⟨k, hkn⟩
    have hrk : w ⟨k, hkn⟩ - 1 < k := by omega
    have hwr := ih (w ⟨k, hkn⟩ - 1) hrk (lt_trans hrk hkn)
    exact (ne_of_lt hrk) (congrArg Fin.val (hinj (a₁ := ⟨w ⟨k, hkn⟩ - 1, lt_trans hrk hkn⟩)
      (a₂ := ⟨k, hkn⟩) (by omega)))

end RestrictedGrowth

namespace SetPartitionPattern

/-- The single-block set partition pattern of positive size `k`, whose RGF is constantly `1`. -/
@[expose] def allOnesPattern (k : ℕ) (hk : 0 < k) : SetPartitionPattern :=
  ofRgf hk { toFun := fun _ ↦ 1, one_le := fun _ ↦ le_rfl
             exists_lt_eq := fun _ _ hj1 hjlt ↦ absurd (hj1.trans_lt hjlt) (lt_irrefl 1) }

@[simp, grind =] theorem size_allOnesPattern (k : ℕ) (hk : 0 < k) :
    (allOnesPattern k hk).size = k := rfl

@[grind =] theorem rgf_allOnesPattern_apply (k : ℕ) (hk : 0 < k) (i : Fin k) :
    (allOnesPattern k hk).rgf i = 1 := by simp only [allOnesPattern, rgf_ofRgf]; rfl

@[simp, grind =] theorem numBlocks_allOnesPattern (k : ℕ) (hk : 0 < k) :
    (allOnesPattern k hk).numBlocks = 1 := by
  rw [← numBlocks_rgf]
  exact RestrictedGrowth.numBlocks_eq_of_bounds _ (fun i ↦ (rgf_allOnesPattern_apply k hk i).le)
    (fun v h1 h2 ↦ ⟨⟨0, hk⟩, (rgf_allOnesPattern_apply k hk ⟨0, hk⟩).trans (by omega)⟩)

/-- A set partition pattern has one block iff it equals `allOnesPattern` of its size. -/
theorem eq_allOnesPattern_iff_numBlocks_eq_one {π : SetPartitionPattern} :
    π.numBlocks = 1 ↔ π = allOnesPattern π.size π.size_pos := by
  refine ⟨fun h ↦ eq_of_size_eq rfl fun i ↦ ?_, fun h ↦
    (congrArg numBlocks h).trans (numBlocks_allOnesPattern π.size π.size_pos)⟩
  exact (le_antisymm ((π.rgf.le_numBlocks i).trans_eq (π.numBlocks_rgf.trans h))
    (π.rgf.one_le i)).trans (rgf_allOnesPattern_apply π.size π.size_pos i).symm

end SetPartitionPattern

namespace Finpartition

private lemma avoidCount_eq_card_subtype (n : ℕ) (π : SetPartitionPattern) :
    avoidCount n {π} =
      Fintype.card {P : Finpartition (Finset.univ : Finset (Fin n)) // AvoidsPattern P π} := by
  classical
  rw [avoidCount_def, ← Fintype.card_coe]; exact Fintype.card_congr
    { toFun := fun P ↦ ⟨P.1, mem_avoidSet_iff.mp P.2 π rfl⟩
      invFun := fun P ↦ ⟨P.1, mem_avoidSet_iff.mpr fun _ h ↦ h ▸ P.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

private lemma avoidCount_eq_one_of_iff {n : ℕ} {π : SetPartitionPattern}
    {P₀ : Finpartition (Finset.univ : Finset (Fin n))}
    (h : ∀ P : Finpartition (Finset.univ : Finset (Fin n)), AvoidsPattern P π ↔ P = P₀) :
    avoidCount n {π} = 1 := by
  have hset : avoidSet n {π} = {P₀} := Finset.ext fun P ↦ by
    rw [mem_avoidSet_iff, Finset.mem_singleton]
    exact ⟨fun hp ↦ (h P).mp (hp _ rfl), fun hp _ hπ ↦ hπ ▸ (h P).mpr hp⟩
  rw [avoidCount_def, hset, Finset.card_singleton]

/-- A partition `P` of `Fin n` avoids `allOnesPattern k hk` iff every block has size `< k`. -/
theorem avoidsPattern_allOnesPattern_iff {n k : ℕ} (hk : 0 < k)
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    AvoidsPattern P (SetPartitionPattern.allOnesPattern k hk) ↔ ∀ B ∈ P.parts, B.card < k := by
  suffices hc : ContainsPattern P (SetPartitionPattern.allOnesPattern k hk) ↔
      ∃ B ∈ P.parts, k ≤ B.card by rw [avoidsPattern_iff, hc]; push Not; rfl
  refine ⟨fun ⟨f⟩ ↦ ?_, fun ⟨B, hB, hcard⟩ ↦ ?_⟩
  · let i₀ : Fin k := ⟨0, hk⟩
    have hsub : f.img ⊆ P.part (f i₀) := fun x hx ↦ by
      obtain ⟨j, rfl⟩ := PatternEmbedding.mem_img.mp hx
      have heq := (f.rgf_apply_eq_iff j i₀).mpr
        ((SetPartitionPattern.rgf_allOnesPattern_apply k hk j).trans
          (SetPartitionPattern.rgf_allOnesPattern_apply k hk i₀).symm)
      exact (rgf_apply_eq_iff P (f j) (f i₀)).mp heq ▸ P.mem_part (Finset.mem_univ _)
    exact ⟨P.part (f i₀), P.part_mem.mpr (Finset.mem_univ _), by
      simpa only [f.card_img, SetPartitionPattern.size_allOnesPattern] using
        Finset.card_le_card hsub⟩
  · obtain ⟨S, hSB, hScard⟩ := Finset.exists_subset_card_eq hcard
    let e : Fin k ↪o Fin n := S.orderEmbOfFin hScard
    have hp : ∀ i : Fin k, P.part (e i) = B := fun i ↦
      P.part_eq_of_mem hB (hSB (S.orderEmbOfFin_mem hScard i))
    refine ⟨{ toOrderEmbedding := e, orderIso_rgf := fun i j ↦ ?_ }⟩
    have heq := (rgf_apply_eq_iff P (e i) (e j)).mpr ((hp i).trans (hp j).symm)
    have hri : (SetPartitionPattern.allOnesPattern k hk).rgf i = 1 :=
      SetPartitionPattern.rgf_allOnesPattern_apply k hk i
    have hrj : (SetPartitionPattern.allOnesPattern k hk).rgf j = 1 :=
      SetPartitionPattern.rgf_allOnesPattern_apply k hk j
    change rgf P (e i) < rgf P (e j) ↔ _ < _; rw [heq, hri, hrj]; simp

/-- For every `n : ℕ`, exactly one partition of `Fin n` avoids `11` (the discrete partition). -/
theorem avoidCount_pattern11 (n : ℕ) :
    avoidCount n {SetPartitionPattern.pattern11} = 1 := by
  let w₀ : RestrictedGrowth n :=
    { toFun := fun i ↦ i.1 + 1, one_le := fun _ ↦ Nat.le_add_left 1 _
      exists_lt_eq := fun i j _ hjlt ↦
        ⟨⟨j - 1, by have := i.2; omega⟩, by change j - 1 < i.1; omega, by dsimp; omega⟩ }
  have h11 : SetPartitionPattern.pattern11 =
      SetPartitionPattern.allOnesPattern 2 Nat.zero_lt_two := rfl
  refine avoidCount_eq_one_of_iff (P₀ := w₀.toFinpartition) fun P ↦ ⟨fun hP ↦ ?_, ?_⟩
  · rw [h11, avoidsPattern_allOnesPattern_iff] at hP
    have hinj : Function.Injective (rgf P) := fun i j hij ↦ by
      by_contra hne
      have hj : j ∈ P.part i :=
        (rgf_apply_eq_iff P i j).mp hij ▸ P.mem_part (Finset.mem_univ j)
      exact not_lt_of_ge (Finset.one_lt_card.mpr ⟨i, P.mem_part (Finset.mem_univ i), j, hj, hne⟩)
        (hP (P.part i) (P.part_mem.mpr (Finset.mem_univ i)))
    have hrgf : rgf P = w₀ := RestrictedGrowth.ext_iff_apply.mpr
      (RestrictedGrowth.apply_eq_succ_of_injective (rgf P) hinj)
    rw [← toFinpartition_rgf P, hrgf]
  · rintro rfl ⟨f⟩
    have heq := (f.rgf_apply_eq_iff ⟨0, Nat.zero_lt_two⟩ ⟨1, Nat.one_lt_two⟩).mpr
      ((SetPartitionPattern.rgf_allOnesPattern_apply 2 Nat.zero_lt_two 0).trans
        (SetPartitionPattern.rgf_allOnesPattern_apply 2 Nat.zero_lt_two 1).symm)
    have hlt : (f ⟨0, Nat.zero_lt_two⟩).1 < (f ⟨1, Nat.one_lt_two⟩).1 := f.strictMono (by decide)
    rw [rgf_toFinpartition] at heq; change (f _).1 + 1 = (f _).1 + 1 at heq; omega

/-- For `n ≥ 1`, exactly one partition of `Fin n` avoids `12` (the single-block partition). -/
theorem avoidCount_pattern12 {n : ℕ} (hn : 1 ≤ n) :
    avoidCount n {SetPartitionPattern.pattern12} = 1 := by
  let P₀ : Finpartition (Finset.univ : Finset (Fin n)) :=
    (SetPartitionPattern.allOnesPattern n hn).partition
  have hP₀ : ∀ i : Fin n, rgf P₀ i = 1 := SetPartitionPattern.rgf_allOnesPattern_apply n hn
  have h12_lt : SetPartitionPattern.pattern12.rgf ⟨0, Nat.zero_lt_two⟩ <
      SetPartitionPattern.pattern12.rgf ⟨1, Nat.one_lt_two⟩ := by
    have h0 := SetPartitionPattern.pattern12.rgf.toFun_zero Nat.zero_lt_two
    have h1 : 1 ≤ SetPartitionPattern.pattern12.rgf ⟨1, Nat.one_lt_two⟩ :=
      SetPartitionPattern.pattern12.rgf.one_le _
    refine lt_of_le_of_ne (h0.symm ▸ h1) fun heq ↦ SetPartitionPattern.pattern11_ne_pattern12
      (SetPartitionPattern.eq_of_size_eq
        (SetPartitionPattern.size_pattern11.trans SetPartitionPattern.size_pattern12.symm)
        fun k ↦ match k with
          | ⟨0, _⟩ => (SetPartitionPattern.rgf_allOnesPattern_apply 2 Nat.zero_lt_two 0).trans
              h0.symm
          | ⟨1, _⟩ => (SetPartitionPattern.rgf_allOnesPattern_apply 2 Nat.zero_lt_two 1).trans
              (h0.symm.trans heq)
          | ⟨_ + 2, hm⟩ => by
            exfalso; have := lt_of_lt_of_eq hm SetPartitionPattern.size_pattern11; omega)
  refine avoidCount_eq_one_of_iff (P₀ := P₀) fun P ↦
    ⟨fun hP ↦ rgf_injective (RestrictedGrowth.ext_iff_apply.mpr fun i ↦ ?_), ?_⟩
  · rw [hP₀]; by_contra hne
    have hgt : 1 < rgf P i := lt_of_le_of_ne ((rgf P).one_le i) (Ne.symm hne)
    have h0 : rgf P ⟨0, hn⟩ = 1 := (rgf P).toFun_zero hn
    have hi0 : (⟨0, hn⟩ : Fin n) < i := lt_of_le_of_ne (Nat.zero_le i.1) fun h ↦
      hne ((congrArg (rgf P) h.symm).trans h0)
    refine hP ⟨{ toOrderEmbedding := OrderEmbedding.ofStrictMono
                   (fun r ↦ if r.1 = 0 then ⟨0, hn⟩ else i) (fun a b hab ↦ by
                     have : a.1 < 2 := a.2; have : b.1 < 2 := b.2; have : a.1 < b.1 := hab
                     have ha0 : a.1 = 0 := by omega
                     have hb1 : b.1 = 1 := by omega
                     simp [ha0, hb1, hi0])
                 orderIso_rgf := fun a b ↦ match a, b with
                   | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => by simp
                   | ⟨0, _⟩, ⟨1, _⟩ => ⟨fun _ ↦ h12_lt, fun _ ↦ by
                       change rgf P ⟨0, hn⟩ < rgf P i; omega⟩
                   | ⟨1, _⟩, ⟨0, _⟩ => ⟨fun h ↦ absurd (h0 ▸ h) (not_lt_of_gt hgt),
                       fun h ↦ absurd h (not_lt_of_gt h12_lt)⟩
                   | ⟨k + 2, hk⟩, _ | _, ⟨k + 2, hk⟩ => by
                       exfalso; change k + 2 < 2 at hk; omega }⟩
  · rintro rfl ⟨f⟩
    have hlt := (f.rgf_apply_lt_iff ⟨0, Nat.zero_lt_two⟩ ⟨1, Nat.one_lt_two⟩).mpr h12_lt
    rw [hP₀, hP₀] at hlt; exact lt_irrefl 1 hlt

end Finpartition

namespace SetPartitionPattern

/-- The two patterns `11` and `12` of size `2` are Wilf-equivalent. -/
theorem isWilfEquivalent_pattern11_pattern12 : IsWilfEquivalent {pattern11} {pattern12} :=
  fun n hn ↦ (Finpartition.avoidCount_pattern11 n).trans
    (Finpartition.avoidCount_pattern12 hn).symm

/-- Sharpness witness: `{pattern1}` and `{pattern11}` are not Wilf-equivalent. -/
theorem not_isWilfEquivalent_pattern1_pattern11 : ¬ IsWilfEquivalent {pattern1} {pattern11} := by
  intro h; have h1 := h 1 le_rfl; rw [Finpartition.avoidCount_pattern11 1] at h1
  have h0 : Finpartition.avoidSet 1 {pattern1} = ∅ := Finset.ext fun P ↦ by
    simp only [Finpartition.mem_avoidSet_iff, Set.mem_singleton_iff, forall_eq,
      Finset.notMem_empty, iff_false, Finpartition.avoidsPattern_iff, not_not]
    let πP := ofFinpartition Nat.one_pos P
    exact (eq_pattern1_of_size_eq_one (π := πP) rfl) ▸ (pattern1_le πP)
  rw [Finpartition.avoidCount_def, h0, Finset.card_empty] at h1; exact zero_ne_one h1

/-! ### 2. Classification of size-3 patterns -/

/-- The size-3 set partition pattern with RGF `111`. -/
@[expose] def pattern111 : SetPartitionPattern := allOnesPattern 3 (by omega)

/-- The size-3 set partition pattern with RGF `112`. -/
@[expose] def pattern112 : SetPartitionPattern :=
  ofRgf (by omega : 0 < 3)
    { toFun := fun i ↦ if i.1 < 2 then 1 else 2, one_le := fun _ ↦ by split_ifs <;> omega
      exists_lt_eq := fun i _ _ h ↦ by
        split_ifs at h; · omega
        · exact ⟨⟨0, by omega⟩, by change 0 < i.1; omega, by dsimp; omega⟩ }

/-- The size-3 set partition pattern with RGF `121`. -/
@[expose] def pattern121 : SetPartitionPattern :=
  ofRgf (by omega : 0 < 3)
    { toFun := fun i ↦ if i.1 = 1 then 2 else 1, one_le := fun _ ↦ by split_ifs <;> omega
      exists_lt_eq := fun i _ _ h ↦ by
        split_ifs at h
        · exact ⟨⟨0, by omega⟩, by change 0 < i.1; omega, by dsimp; omega⟩
        · omega }

/-- The size-3 set partition pattern with RGF `122`. -/
@[expose] def pattern122 : SetPartitionPattern :=
  ofRgf (by omega : 0 < 3)
    { toFun := fun i ↦ if i.1 = 0 then 1 else 2, one_le := fun _ ↦ by split_ifs <;> omega
      exists_lt_eq := fun i _ _ h ↦ by
        split_ifs at h; · omega
        · exact ⟨⟨0, by omega⟩, by change 0 < i.1; omega, by dsimp; omega⟩ }

/-- The size-3 set partition pattern with RGF `123`. -/
@[expose] def pattern123 : SetPartitionPattern :=
  ofRgf (by omega : 0 < 3)
    { toFun := fun i ↦ i.1 + 1, one_le := fun _ ↦ Nat.le_add_left 1 _
      exists_lt_eq := fun i j _ h ↦
        ⟨⟨j - 1, by have := i.2; omega⟩, by change j - 1 < i.1; omega, by dsimp; omega⟩ }

private lemma rgf_mk {n : ℕ} (hn : 0 < n) (w : RestrictedGrowth n) (i : Fin n) :
    (ofRgf hn w).rgf i = w.toFun i := congrArg (· i) (rgf_ofRgf hn w)

@[simp, grind =] theorem size_pattern111 : pattern111.size = 3 := rfl

@[simp, grind =] theorem size_pattern112 : pattern112.size = 3 := rfl

@[simp, grind =] theorem size_pattern121 : pattern121.size = 3 := rfl

@[simp, grind =] theorem size_pattern122 : pattern122.size = 3 := rfl

@[simp, grind =] theorem size_pattern123 : pattern123.size = 3 := rfl

@[grind =] theorem rgf_pattern111_apply (i : Fin 3) : pattern111.rgf i = 1 :=
  rgf_allOnesPattern_apply 3 (by omega) i

@[grind =] theorem rgf_pattern112_zero : pattern112.rgf (0 : Fin 3) = 1 := rgf_mk _ _ 0

@[grind =] theorem rgf_pattern112_one : pattern112.rgf (1 : Fin 3) = 1 := rgf_mk _ _ 1

@[grind =] theorem rgf_pattern112_two : pattern112.rgf (2 : Fin 3) = 2 := rgf_mk _ _ 2

@[grind =] theorem rgf_pattern121_zero : pattern121.rgf (0 : Fin 3) = 1 := rgf_mk _ _ 0

@[grind =] theorem rgf_pattern121_one : pattern121.rgf (1 : Fin 3) = 2 := rgf_mk _ _ 1

@[grind =] theorem rgf_pattern121_two : pattern121.rgf (2 : Fin 3) = 1 := rgf_mk _ _ 2

@[grind =] theorem rgf_pattern122_zero : pattern122.rgf (0 : Fin 3) = 1 := rgf_mk _ _ 0

@[grind =] theorem rgf_pattern122_one : pattern122.rgf (1 : Fin 3) = 2 := rgf_mk _ _ 1

@[grind =] theorem rgf_pattern122_two : pattern122.rgf (2 : Fin 3) = 2 := rgf_mk _ _ 2

@[grind =] theorem rgf_pattern123_apply (i : Fin 3) : pattern123.rgf i = i.1 + 1 :=
  rgf_mk _ _ i

@[simp, grind =] theorem numBlocks_pattern111 : pattern111.numBlocks = 1 :=
  numBlocks_allOnesPattern 3 (by omega)

private lemma card_image_size3 {m : ℕ} (hm : m = 3) (f : Fin m → ℕ) :
    #(Finset.univ.image f) = #({f ⟨0, by omega⟩, f ⟨1, by omega⟩, f ⟨2, by omega⟩} : Finset ℕ) := by
  subst hm; congr 1; ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [← hi],
    fun h ↦ by rcases h with rfl | rfl | rfl; exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]⟩

@[simp, grind =] theorem numBlocks_pattern112 : pattern112.numBlocks = 2 := by
  rw [← numBlocks_rgf, RestrictedGrowth.numBlocks_def, card_image_size3 size_pattern112]
  change #({pattern112.rgf (0 : Fin 3), pattern112.rgf (1 : Fin 3),
    pattern112.rgf (2 : Fin 3)} : Finset ℕ) = 2
  rw [rgf_pattern112_zero, rgf_pattern112_one, rgf_pattern112_two]; decide

@[simp, grind =] theorem numBlocks_pattern121 : pattern121.numBlocks = 2 := by
  rw [← numBlocks_rgf, RestrictedGrowth.numBlocks_def, card_image_size3 size_pattern121]
  change #({pattern121.rgf (0 : Fin 3), pattern121.rgf (1 : Fin 3),
    pattern121.rgf (2 : Fin 3)} : Finset ℕ) = 2
  rw [rgf_pattern121_zero, rgf_pattern121_one, rgf_pattern121_two]; decide

@[simp, grind =] theorem numBlocks_pattern122 : pattern122.numBlocks = 2 := by
  rw [← numBlocks_rgf, RestrictedGrowth.numBlocks_def, card_image_size3 size_pattern122]
  change #({pattern122.rgf (0 : Fin 3), pattern122.rgf (1 : Fin 3),
    pattern122.rgf (2 : Fin 3)} : Finset ℕ) = 2
  rw [rgf_pattern122_zero, rgf_pattern122_one, rgf_pattern122_two]; decide

@[simp, grind =] theorem numBlocks_pattern123 : pattern123.numBlocks = 3 := by
  rw [← numBlocks_rgf, RestrictedGrowth.numBlocks_def, card_image_size3 size_pattern123]
  change #({pattern123.rgf (0 : Fin 3), pattern123.rgf (1 : Fin 3),
    pattern123.rgf (2 : Fin 3)} : Finset ℕ) = 3
  rw [rgf_pattern123_apply, rgf_pattern123_apply, rgf_pattern123_apply]; decide

/-- Every set partition pattern of size `3` is one of `111, 112, 121, 122, 123`. -/
theorem eq_of_size_eq_three {σ : SetPartitionPattern} (h : σ.size = 3) :
    σ = pattern111 ∨ σ = pattern112 ∨ σ = pattern121 ∨ σ = pattern122 ∨ σ = pattern123 := by
  let i0 : Fin σ.size := ⟨0, by omega⟩; let i1 : Fin σ.size := ⟨1, by omega⟩
  let i2 : Fin σ.size := ⟨2, by omega⟩
  have h0 : σ.rgf i0 = 1 := σ.rgf.toFun_zero (by omega)
  have : 1 ≤ σ.rgf i1 := σ.rgf.one_le i1; have : σ.rgf i1 ≤ 2 := σ.rgf.toFun_le_succ i1
  have : 1 ≤ σ.rgf i2 := σ.rgf.one_le i2; have : σ.rgf i2 ≤ 3 := σ.rgf.toFun_le_succ i2
  have mk_eq : ∀ (π : SetPartitionPattern) (hπ : π.size = 3),
      π.rgf ⟨0, by omega⟩ = σ.rgf i0 → π.rgf ⟨1, by omega⟩ = σ.rgf i1 →
      π.rgf ⟨2, by omega⟩ = σ.rgf i2 → σ = π := fun π hπ e0 e1 e2 ↦
    eq_of_size_eq (h.trans hπ.symm) fun k ↦ match k with
      | ⟨0, _⟩ => e0.symm | ⟨1, _⟩ => e1.symm | ⟨2, _⟩ => e2.symm | ⟨_ + 3, hk⟩ => by omega
  rcases (by omega : σ.rgf i1 = 1 ∨ σ.rgf i1 = 2) with h1 | h1
  · have h2_ne3 : σ.rgf i2 ≠ 3 := fun h3 ↦ by
      obtain ⟨r, hr, hwr⟩ := σ.rgf.exists_lt_eq i2 2 (by omega) (by change 2 < σ.rgf i2; omega)
      have hwr' : σ.rgf r = 2 := hwr; have hr2 : r.1 < 2 := hr
      rcases (by omega : r.1 = 0 ∨ r.1 = 1) with hr0 | hr1
      · rw [show r = i0 from Fin.ext hr0, h0] at hwr'; omega
      · rw [show r = i1 from Fin.ext hr1, h1] at hwr'; omega
    rcases (by omega : σ.rgf i2 = 1 ∨ σ.rgf i2 = 2) with h2 | h2
    · exact Or.inl <| mk_eq pattern111 rfl ((rgf_pattern111_apply 0).trans h0.symm)
        ((rgf_pattern111_apply 1).trans h1.symm) ((rgf_pattern111_apply 2).trans h2.symm)
    · exact Or.inr <| Or.inl <| mk_eq pattern112 rfl (rgf_pattern112_zero.trans h0.symm)
        (rgf_pattern112_one.trans h1.symm) (rgf_pattern112_two.trans h2.symm)
  · rcases (by omega : σ.rgf i2 = 1 ∨ σ.rgf i2 = 2 ∨ σ.rgf i2 = 3) with h2 | h2 | h2
    · exact Or.inr <| Or.inr <| Or.inl <| mk_eq pattern121 rfl (rgf_pattern121_zero.trans h0.symm)
        (rgf_pattern121_one.trans h1.symm) (rgf_pattern121_two.trans h2.symm)
    · exact Or.inr <| Or.inr <| Or.inr <| Or.inl <| mk_eq pattern122 rfl
        (rgf_pattern122_zero.trans h0.symm) (rgf_pattern122_one.trans h1.symm)
        (rgf_pattern122_two.trans h2.symm)
    · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| mk_eq pattern123 rfl
        ((rgf_pattern123_apply 0).trans h0.symm) ((rgf_pattern123_apply 1).trans h1.symm)
        ((rgf_pattern123_apply 2).trans h2.symm)

/-- The finset `patternsOfSize 3` consists of `111, 112, 121, 122, 123`. -/
theorem patternsOfSize_three_eq :
    patternsOfSize 3 = {pattern111, pattern112, pattern121, pattern122, pattern123} := by
  ext σ; simp only [mem_patternsOfSize, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨eq_of_size_eq_three, by rintro (rfl | rfl | rfl | rfl | rfl) <;> rfl⟩

/-- A pattern has size `3` and at least `2` blocks iff it is `112`, `121`, `122`, or `123`. -/
theorem size_three_and_two_le_numBlocks_iff {σ : SetPartitionPattern} :
    σ.size = 3 ∧ 2 ≤ σ.numBlocks ↔
      σ = pattern112 ∨ σ = pattern121 ∨ σ = pattern122 ∨ σ = pattern123 := by
  refine ⟨fun ⟨hsz, hbl⟩ ↦ ?_, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩
  rcases eq_of_size_eq_three hsz with rfl | rfl | rfl | rfl | rfl <;> simp_all

end SetPartitionPattern

/-! ### 3. Subset bijections and `2 ^ (n - 1)` enumeration for `123` and `122` -/

namespace Finpartition

private lemma containsPattern_of_triple {n : ℕ} {P : Finpartition (Finset.univ : Finset (Fin n))}
    {π : SetPartitionPattern} (hπ : π.size = 3) {v0 v1 v2 : ℕ}
    (r0 : π.rgf ⟨0, by omega⟩ = v0) (r1 : π.rgf ⟨1, by omega⟩ = v1)
    (r2 : π.rgf ⟨2, by omega⟩ = v2) {i j k : Fin n} (hij : i < j) (hjk : j < k)
    (h01 : rgf P i < rgf P j ↔ v0 < v1) (h02 : rgf P i < rgf P k ↔ v0 < v2)
    (h12 : rgf P j < rgf P k ↔ v1 < v2) (h21 : rgf P k < rgf P j ↔ v2 < v1)
    (hi_le : rgf P i ≤ rgf P j ∧ rgf P i ≤ rgf P k) (hv_le : v0 ≤ v1 ∧ v0 ≤ v2) :
    ContainsPattern P π :=
  ⟨{ toOrderEmbedding := OrderEmbedding.ofStrictMono
       (fun r ↦ if r.1 = 0 then i else if r.1 = 1 then j else k) (fun a b hab ↦ by
         have : a.1 < 3 := hπ ▸ a.2; have : b.1 < 3 := hπ ▸ b.2; have : a.1 < b.1 := hab
         rcases (by omega : (a.1 = 0 ∧ b.1 = 1) ∨ (a.1 = 0 ∧ b.1 = 2) ∨ (a.1 = 1 ∧ b.1 = 2))
           with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, hij, hjk, hij.trans hjk])
     orderIso_rgf := fun a b ↦ match a, b with
       | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ => by simp
       | ⟨0, _⟩, ⟨1, _⟩ => by rw [r0, r1]; exact h01
       | ⟨0, _⟩, ⟨2, _⟩ => by rw [r0, r2]; exact h02
       | ⟨1, _⟩, ⟨2, _⟩ => by rw [r1, r2]; exact h12
       | ⟨1, _⟩, ⟨0, _⟩ => by rw [r1, r0]; change rgf P j < rgf P i ↔ v1 < v0; omega
       | ⟨2, _⟩, ⟨0, _⟩ => by rw [r2, r0]; change rgf P k < rgf P i ↔ v2 < v0; omega
       | ⟨2, _⟩, ⟨1, _⟩ => by rw [r2, r1]; exact h21
       | ⟨_ + 3, hm⟩, _ | _, ⟨_ + 3, hm⟩ => by exfalso; omega }⟩

private lemma rgf_triple_of_containsPattern {n : ℕ}
    {P : Finpartition (Finset.univ : Finset (Fin n))} {π : SetPartitionPattern} (hπ : π.size = 3)
    {v0 v1 v2 : ℕ} (r0 : π.rgf ⟨0, by omega⟩ = v0) (r1 : π.rgf ⟨1, by omega⟩ = v1)
    (r2 : π.rgf ⟨2, by omega⟩ = v2) (hc : ContainsPattern P π) :
    ∃ i j k : Fin n, i < j ∧ j < k ∧
      (rgf P i = rgf P j ↔ v0 = v1) ∧ (rgf P j = rgf P k ↔ v1 = v2) ∧
      (rgf P i < rgf P j ↔ v0 < v1) ∧ (rgf P j < rgf P k ↔ v1 < v2) ∧
      (rgf P k < rgf P j ↔ v2 < v1) := by
  rcases hc with ⟨f⟩
  exact ⟨f ⟨0, by omega⟩, f ⟨1, by omega⟩, f ⟨2, by omega⟩,
    f.strictMono (by change 0 < 1; omega), f.strictMono (by change 1 < 2; omega),
    by rw [f.rgf_apply_eq_iff, r0, r1], by rw [f.rgf_apply_eq_iff, r1, r2],
    by rw [f.rgf_apply_lt_iff, r0, r1], by rw [f.rgf_apply_lt_iff, r1, r2],
    by rw [f.rgf_apply_lt_iff, r2, r1]⟩

/-- A partition `P` of `Fin n` avoids `123` iff `P` has at most two blocks. -/
theorem avoidsPattern_pattern123_iff {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n))) :
    AvoidsPattern P SetPartitionPattern.pattern123 ↔ (rgf P).numBlocks ≤ 2 := by
  suffices hc : ContainsPattern P SetPartitionPattern.pattern123 ↔ 3 ≤ (rgf P).numBlocks by
    rw [avoidsPattern_iff, hc]; omega
  refine ⟨fun hc ↦ ?_, fun h3 ↦ ?_⟩
  · obtain ⟨i, j, k, -, -, -, -, h01, h12, -⟩ := rgf_triple_of_containsPattern rfl
      (SetPartitionPattern.rgf_pattern123_apply 0) (SetPartitionPattern.rgf_pattern123_apply 1)
      (SetPartitionPattern.rgf_pattern123_apply 2) hc
    have : 1 ≤ rgf P i := (rgf P).one_le i; have := (rgf P).le_numBlocks k
    have := h01.mpr (by decide); have := h12.mpr (by decide); omega
  · have hmem : 3 ∈ Finset.univ.image (rgf P).toFun := by
      rw [(rgf P).image_toFun_eq_Icc, Finset.mem_Icc]; omega
    obtain ⟨k, -, hk⟩ := Finset.mem_image.mp hmem
    obtain ⟨j, hjk, hj⟩ := (rgf P).exists_lt_eq k 2 (by omega) (by omega)
    obtain ⟨i, hij, hi⟩ := (rgf P).exists_lt_eq j 1 (by omega) (by omega)
    have : rgf P i = 1 := hi; have : rgf P j = 2 := hj; have : rgf P k = 3 := hk
    exact containsPattern_of_triple rfl (SetPartitionPattern.rgf_pattern123_apply 0)
      (SetPartitionPattern.rgf_pattern123_apply 1) (SetPartitionPattern.rgf_pattern123_apply 2)
      hij hjk (by omega) (by omega) (by omega) (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩

private def rgfOfSubset123 {n : ℕ} (hn : 1 ≤ n) (S : Finset (Fin (n - 1))) :
    RestrictedGrowth n where
  toFun k := if hk : k.1 = 0 then 1 else if (⟨k.1 - 1, by omega⟩ : Fin (n - 1)) ∈ S then 2 else 1
  one_le _ := by split_ifs <;> omega
  exists_lt_eq k _ _ hjlt := by
    split_ifs at hjlt; · omega
    · exact ⟨⟨0, hn⟩, by change 0 < k.1; omega, by dsimp; omega⟩
    · omega

/-- Bijection between `123`-avoiding partitions of `Fin n` (`n ≥ 1`) and `Finset (Fin (n - 1))`. -/
def avoidPattern123Equiv {n : ℕ} (hn : 1 ≤ n) :
    {P : Finpartition (Finset.univ : Finset (Fin n)) //
      AvoidsPattern P SetPartitionPattern.pattern123} ≃ Finset (Fin (n - 1)) where
  toFun P := Finset.univ.filter fun i : Fin (n - 1) ↦ rgf P.1 ⟨i.1 + 1, by omega⟩ = 2
  invFun S := ⟨(rgfOfSubset123 hn S).toFinpartition, by
    rw [avoidsPattern_pattern123_iff, rgf_toFinpartition, RestrictedGrowth.numBlocks_def]
    have hsub : Finset.univ.image (rgfOfSubset123 hn S).toFun ⊆ {1, 2} := fun v hv ↦ by
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hv
      change (if hk : k.1 = 0 then 1 else _) ∈ ({1, 2} : Finset ℕ); split_ifs <;> decide
    exact (Finset.card_le_card hsub).trans (by decide)⟩
  left_inv P := Subtype.ext <| by
    have hbl : (rgf P.1).numBlocks ≤ 2 := (avoidsPattern_pattern123_iff P.1).mp P.2
    have hrgf : rgfOfSubset123 hn
        (Finset.univ.filter fun i : Fin (n - 1) ↦ rgf P.1 ⟨i.1 + 1, by omega⟩ = 2) = rgf P.1 :=
      RestrictedGrowth.ext_iff_apply.mpr fun k ↦ by
        change (if hk : k.1 = 0 then 1 else _) = rgf P.1 k; split_ifs with hk0 hm
        · exact ((congrArg (rgf P.1) (Fin.ext hk0)).trans ((rgf P.1).toFun_zero hn)).symm
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
          exact ((congrArg (rgf P.1) (Fin.ext (by dsimp; omega))).trans hm).symm
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
          have : 1 ≤ rgf P.1 k := (rgf P.1).one_le k
          have := ((rgf P.1).le_numBlocks k).trans hbl
          have : rgf P.1 k ≠ 2 := fun h ↦
            hm ((congrArg (rgf P.1) (Fin.ext (by dsimp; omega))).trans h)
          omega
    change (rgfOfSubset123 hn _).toFinpartition = P.1; rw [hrgf, toFinpartition_rgf P.1]
  right_inv S := Finset.ext fun i ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, rgf_toFinpartition]
    change (rgfOfSubset123 hn S).toFun ⟨i.1 + 1, by omega⟩ = 2 ↔ i ∈ S; simp [rgfOfSubset123]

@[simp, grind =] theorem mem_avoidPattern123Equiv_iff {n : ℕ} (hn : 1 ≤ n)
    (P : {P : Finpartition (Finset.univ : Finset (Fin n)) //
      AvoidsPattern P SetPartitionPattern.pattern123}) (i : Fin (n - 1)) :
    i ∈ avoidPattern123Equiv hn P ↔ rgf P.1 ⟨i.1 + 1, by omega⟩ = 2 := by
  simp [avoidPattern123Equiv]

@[simp, grind =] theorem rgf_avoidPattern123Equiv_symm_succ {n : ℕ} (hn : 1 ≤ n)
    (S : Finset (Fin (n - 1))) (i : Fin (n - 1)) :
    rgf ((avoidPattern123Equiv hn).symm S).1 ⟨i.1 + 1, by omega⟩ = if i ∈ S then 2 else 1 := by
  simp only [avoidPattern123Equiv, Equiv.coe_fn_symm_mk, rgf_toFinpartition]
  change (rgfOfSubset123 hn S).toFun ⟨i.1 + 1, by omega⟩ = _; simp [rgfOfSubset123]

/-- For every `n ≥ 1`, `avoidCount n {123} = 2 ^ (n - 1)`. -/
theorem avoidCount_pattern123 {n : ℕ} (hn : 1 ≤ n) :
    avoidCount n {SetPartitionPattern.pattern123} = 2 ^ (n - 1) := by
  rw [avoidCount_eq_card_subtype, Fintype.card_congr (avoidPattern123Equiv hn),
    Fintype.card_finset, Fintype.card_fin]

/-- A partition `P` of `Fin n` avoids `122` iff no label `≥ 2` appears more than once in
`rgf P`. -/
theorem avoidsPattern_pattern122_iff {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n))) :
    AvoidsPattern P SetPartitionPattern.pattern122 ↔
      ∀ i j : Fin n, i < j → 2 ≤ rgf P i → rgf P i ≠ rgf P j := by
  suffices hc : ContainsPattern P SetPartitionPattern.pattern122 ↔
      ∃ i j : Fin n, i < j ∧ 2 ≤ rgf P i ∧ rgf P i = rgf P j by
    rw [avoidsPattern_iff, hc]; push Not; rfl
  refine ⟨fun hc ↦ ?_, fun ⟨i, j, hij, h2, heq⟩ ↦ ?_⟩
  · obtain ⟨i0, i, j, -, hij, -, h12, h01, -, -⟩ := rgf_triple_of_containsPattern rfl
      SetPartitionPattern.rgf_pattern122_zero SetPartitionPattern.rgf_pattern122_one
      SetPartitionPattern.rgf_pattern122_two hc
    have : 1 ≤ rgf P i0 := (rgf P).one_le i0; have := h01.mpr (by omega)
    exact ⟨i, j, hij, by omega, h12.mpr rfl⟩
  · obtain ⟨r, hri, hr⟩ := (rgf P).exists_lt_eq i 1 le_rfl (by change 1 < rgf P i; omega)
    have : rgf P r = 1 := hr
    exact containsPattern_of_triple rfl SetPartitionPattern.rgf_pattern122_zero
      SetPartitionPattern.rgf_pattern122_one SetPartitionPattern.rgf_pattern122_two
      hri hij (by omega) (by omega) (by omega) (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩

/-- Block characterization of `122`-avoidance (`n ≥ 1`): blocks not containing `0` have size `1`. -/
theorem avoidsPattern_pattern122_iff_singleton_blocks {n : ℕ} (hn : 1 ≤ n)
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    AvoidsPattern P SetPartitionPattern.pattern122 ↔
      ∀ B ∈ P.parts, (⟨0, hn⟩ : Fin n) ∉ B → B.card = 1 := by
  rw [avoidsPattern_pattern122_iff]
  have hrgf1 : ∀ x : Fin n, rgf P x = 1 ↔ (⟨0, hn⟩ : Fin n) ∈ P.part x := fun x ↦ by
    rw [← (rgf P).toFun_zero hn, rgf_apply_eq_iff P, eq_comm,
      ← P.mem_part_iff_part_eq_part (Finset.mem_univ _) (Finset.mem_univ _)]
  refine ⟨fun h B hB h0B ↦ le_antisymm (Finset.card_le_one.mpr fun x hx y hy ↦ ?_)
    (P.nonempty_of_mem_parts hB).card_pos, fun h i j hij h2 heq ↦ ?_⟩
  · have hpx := P.part_eq_of_mem hB hx; have hpy := P.part_eq_of_mem hB hy
    have heq := (rgf_apply_eq_iff P x y).mpr (hpx.trans hpy.symm)
    have : rgf P x ≠ 1 := fun h1 ↦ h0B (hpx ▸ (hrgf1 x).mp h1)
    have : rgf P y ≠ 1 := fun h1 ↦ h0B (hpy ▸ (hrgf1 y).mp h1)
    have : 1 ≤ rgf P x := (rgf P).one_le x; have : 1 ≤ rgf P y := (rgf P).one_le y
    rcases lt_trichotomy x y with hlt | rfl | hgt
    · exact absurd heq (h x y hlt (by omega))
    · rfl
    · exact absurd heq.symm (h y x hgt (by omega))
  · have h0i : (⟨0, hn⟩ : Fin n) ∉ P.part i :=
      fun hm ↦ (by omega : rgf P i ≠ 1) ((hrgf1 i).mpr hm)
    have hcard := h (P.part i) (P.part_mem.mpr (Finset.mem_univ i)) h0i
    have hj : j ∈ P.part i := (rgf_apply_eq_iff P i j).mp heq ▸ P.mem_part (Finset.mem_univ j)
    exact (ne_of_lt hij) (Finset.card_le_one.mp hcard.le i (P.mem_part (Finset.mem_univ i)) j hj)

private lemma filter_lt_ssubset {m : ℕ} {S : Finset (Fin m)} {a b : Fin m} (ha : a ∈ S)
    (hab : a < b) : S.filter (· < a) ⊂ S.filter (· < b) :=
  Finset.ssubset_iff_subset_ne.mpr
    ⟨fun _ hz ↦ Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hz).1, (Finset.mem_filter.mp hz).2.trans hab⟩,
     fun heq ↦ by
       have hm : a ∈ S.filter (· < b) := Finset.mem_filter.mpr ⟨ha, hab⟩
       rw [← heq] at hm; exact lt_irrefl _ (Finset.mem_filter.mp hm).2⟩

private def rgfOfSubset122 {n : ℕ} (hn : 1 ≤ n) (S : Finset (Fin (n - 1))) :
    RestrictedGrowth n where
  toFun k :=
    if hk : k.1 = 0 then 1
    else let i : Fin (n - 1) := ⟨k.1 - 1, by omega⟩; if i ∈ S then 2 + #(S.filter (· < i)) else 1
  one_le _ := by dsimp; split_ifs <;> omega
  exists_lt_eq k j hj1 hjlt := by
    dsimp at hjlt; split_ifs at hjlt with hk0 hiS; · omega
    · rcases eq_or_lt_of_le hj1 with rfl | hj2
      · exact ⟨⟨0, hn⟩, by change 0 < k.1; omega, by dsimp⟩
      · let i : Fin (n - 1) := ⟨k.1 - 1, by omega⟩; let T := S.filter (· < i)
        have hjT : j - 2 < #T := by change j < 2 + #T at hjlt; omega
        let g : T → Fin #T := fun x ↦ ⟨#(S.filter (· < x.1)), Finset.card_lt_card
          (filter_lt_ssubset (Finset.mem_filter.mp x.2).1 (Finset.mem_filter.mp x.2).2)⟩
        have hg_mono : StrictMono g := fun x _ hxy ↦
          Finset.card_lt_card (filter_lt_ssubset (Finset.mem_filter.mp x.2).1 hxy)
        obtain ⟨x, hx⟩ := ((Fintype.bijective_iff_injective_and_card g).mpr
          ⟨hg_mono.injective, by simp⟩).2 ⟨j - 2, hjT⟩
        obtain ⟨hxS, hxi⟩ := Finset.mem_filter.mp x.2
        have hcard : #(S.filter (· < x.1)) = j - 2 := congrArg Fin.val hx
        refine ⟨⟨x.1.1 + 1, by omega⟩,
          by change x.1.1 + 1 < k.1; have : x.1.1 < k.1 - 1 := hxi; omega, ?_⟩
        dsimp; rw [ite_eq_left_iff.mpr fun h ↦ absurd hxS h, hcard]; omega
    · omega

private lemma rgfOfSubset122_succ {n : ℕ} (hn : 1 ≤ n) (S : Finset (Fin (n - 1)))
    (i : Fin (n - 1)) :
    rgfOfSubset122 hn S ⟨i.1 + 1, by omega⟩ = if i ∈ S then 2 + #(S.filter (· < i)) else 1 := by
  change (rgfOfSubset122 hn S).toFun ⟨i.1 + 1, by omega⟩ = _; dsimp [rgfOfSubset122]

private lemma rgfOfSubset122_strictMono {n : ℕ} (hn : 1 ≤ n) (S : Finset (Fin (n - 1)))
    {i j : Fin (n - 1)} (hi : i ∈ S) (hj : j ∈ S) (hij : i < j) :
    rgfOfSubset122 hn S ⟨i.1 + 1, by omega⟩ < rgfOfSubset122 hn S ⟨j.1 + 1, by omega⟩ := by
  rw [rgfOfSubset122_succ, rgfOfSubset122_succ, ite_eq_left_iff.mpr fun h ↦ absurd hi h,
    ite_eq_left_iff.mpr fun h ↦ absurd hj h]
  have := Finset.card_lt_card (filter_lt_ssubset hi hij); omega

private lemma avoids122_rgfOfSubset122 {n : ℕ} (hn : 1 ≤ n) (S : Finset (Fin (n - 1))) :
    AvoidsPattern (rgfOfSubset122 hn S).toFinpartition SetPartitionPattern.pattern122 := by
  rw [avoidsPattern_pattern122_iff, rgf_toFinpartition]; intro a b hab h2
  have ha0 : a.1 ≠ 0 := fun h0 ↦ by
    rw [show a = ⟨0, hn⟩ from Fin.ext h0, (rgfOfSubset122 hn S).toFun_zero hn] at h2; omega
  have hb0 : b.1 ≠ 0 := by have : a.1 < b.1 := hab; omega
  let ia : Fin (n - 1) := ⟨a.1 - 1, by omega⟩; let ib : Fin (n - 1) := ⟨b.1 - 1, by omega⟩
  rw [show a = ⟨ia.1 + 1, by omega⟩ from Fin.ext (by dsimp [ia]; omega), rgfOfSubset122_succ]
    at h2 ⊢
  rw [show b = ⟨ib.1 + 1, by omega⟩ from Fin.ext (by dsimp [ib]; omega), rgfOfSubset122_succ]
  have hiaS : ia ∈ S := by by_contra hnot; split_ifs at h2; omega
  by_cases hibS : ib ∈ S
  · have hlt := rgfOfSubset122_strictMono hn S hiaS hibS
      (by change a.1 - 1 < b.1 - 1; have : a.1 < b.1 := hab; omega)
    rw [rgfOfSubset122_succ, rgfOfSubset122_succ] at hlt; exact ne_of_lt hlt
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hibS]; omega

private lemma strictMono_two_le_of_avoids122 {n : ℕ} {w : RestrictedGrowth n}
    (hav : ∀ i j : Fin n, i < j → 2 ≤ w i → w i ≠ w j) {a b : Fin n} (hab : a < b)
    (ha : 2 ≤ w a) (hb : 2 ≤ w b) : w a < w b := by
  rcases lt_trichotomy (w a) (w b) with hlt | heq | hgt
  · exact hlt
  · exact absurd heq (hav a b hab ha)
  · obtain ⟨q, hqa, hqw⟩ := w.exists_lt_eq a (w b) (w.one_le b) hgt
    have hqw' : w q = w b := hqw
    exact absurd hqw' (hav q b (hqa.trans hab) (hqw'.symm ▸ hb))

/-- Bijection between `122`-avoiding partitions of `Fin n` (`n ≥ 1`) and `Finset (Fin (n - 1))`. -/
def avoidPattern122Equiv {n : ℕ} (hn : 1 ≤ n) :
    {P : Finpartition (Finset.univ : Finset (Fin n)) //
      AvoidsPattern P SetPartitionPattern.pattern122} ≃ Finset (Fin (n - 1)) where
  toFun P := Finset.univ.filter fun i : Fin (n - 1) ↦ 2 ≤ rgf P.1 ⟨i.1 + 1, by omega⟩
  invFun S := ⟨(rgfOfSubset122 hn S).toFinpartition, avoids122_rgfOfSubset122 hn S⟩
  left_inv P := Subtype.ext <| by
    let w := rgf P.1
    let S := Finset.univ.filter fun i : Fin (n - 1) ↦ 2 ≤ w ⟨i.1 + 1, by omega⟩
    let u := rgfOfSubset122 hn S
    have hu_av := rgf_toFinpartition u ▸ (avoidsPattern_pattern122_iff _).mp
      (avoids122_rgfOfSubset122 hn S)
    have hw_av := (avoidsPattern_pattern122_iff P.1).mp P.2
    have h2 : ∀ k : Fin n, 2 ≤ u k ↔ 2 ≤ w k := fun k ↦ by
      rcases eq_or_lt_of_le (Nat.zero_le k.1) with hk0 | hkpos
      · rw [show k = ⟨0, hn⟩ from Fin.ext hk0.symm, u.toFun_zero hn, w.toFun_zero hn]
      · let i : Fin (n - 1) := ⟨k.1 - 1, by omega⟩
        rw [show k = ⟨i.1 + 1, by omega⟩ from Fin.ext (by dsimp [i]; omega), rgfOfSubset122_succ]
        by_cases hiS : i ∈ S
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hiS h]
          exact ⟨fun _ ↦ (Finset.mem_filter.mp hiS).2, fun _ ↦ by omega⟩
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hiS]
          exact ⟨by omega, fun hw2 ↦ absurd (show i ∈ S from Finset.mem_filter.mpr
            ⟨Finset.mem_univ i, hw2⟩) hiS⟩
    have huw : u = w := RestrictedGrowth.ext_iff_apply.mpr <| congrFun <|
      RestrictedGrowth.eq_of_step fun k ih ↦ by
        by_cases huk : 2 ≤ u k
        · have hwk : 2 ≤ w k := (h2 k).mp huk
          refine le_antisymm (not_lt.mp fun hlt ↦ ?_) (not_lt.mp fun hlt ↦ ?_)
          · obtain ⟨q, hqk, hqu⟩ := u.exists_lt_eq k (w k) (w.one_le k) hlt
            have hwq : w q = w k := (ih q hqk).symm.trans hqu
            exact lt_irrefl _ (hwq ▸ strictMono_two_le_of_avoids122 hw_av hqk (hwq.symm ▸ hwk) hwk)
          · obtain ⟨q, hqk, hqw⟩ := w.exists_lt_eq k (u k) (u.one_le k) hlt
            have huq : u q = u k := (ih q hqk).trans hqw
            exact lt_irrefl _ (huq ▸ strictMono_two_le_of_avoids122 hu_av hqk (huq.symm ▸ huk) huk)
        · have : ¬ 2 ≤ w k := fun h ↦ huk ((h2 k).mpr h)
          have : 1 ≤ u k := u.one_le k; have : 1 ≤ w k := w.one_le k; omega
    change u.toFinpartition = P.1; rw [huw, toFinpartition_rgf P.1]
  right_inv S := Finset.ext fun i ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, rgf_toFinpartition,
      rgfOfSubset122_succ]
    split_ifs with h <;> simp [h]

@[simp, grind =] theorem mem_avoidPattern122Equiv_iff {n : ℕ} (hn : 1 ≤ n)
    (P : {P : Finpartition (Finset.univ : Finset (Fin n)) //
      AvoidsPattern P SetPartitionPattern.pattern122}) (i : Fin (n - 1)) :
    i ∈ avoidPattern122Equiv hn P ↔ 2 ≤ rgf P.1 ⟨i.1 + 1, by omega⟩ := by
  simp [avoidPattern122Equiv]

/-- The RGF of `(avoidPattern122Equiv hn).symm S` evaluates to `1` at `0`. -/
theorem rgf_avoidPattern122Equiv_symm_zero {n : ℕ} (hn : 1 ≤ n) (S : Finset (Fin (n - 1))) :
    rgf ((avoidPattern122Equiv hn).symm S).1 ⟨0, hn⟩ = 1 := RestrictedGrowth.toFun_zero _ hn

@[simp, grind =] theorem rgf_avoidPattern122Equiv_symm_succ {n : ℕ} (hn : 1 ≤ n)
    (S : Finset (Fin (n - 1))) (i : Fin (n - 1)) :
    rgf ((avoidPattern122Equiv hn).symm S).1 ⟨i.1 + 1, by omega⟩ =
      if i ∈ S then 2 + #(S.filter (· < i)) else 1 := by
  simp only [avoidPattern122Equiv, Equiv.coe_fn_symm_mk, rgf_toFinpartition, rgfOfSubset122_succ]

/-- Outside `S`, `(avoidPattern122Equiv hn).symm S` assigns RGF label `1`. -/
theorem rgf_avoidPattern122Equiv_symm_succ_of_notMem {n : ℕ} (hn : 1 ≤ n)
    {S : Finset (Fin (n - 1))} {i : Fin (n - 1)} (hi : i ∉ S) :
    rgf ((avoidPattern122Equiv hn).symm S).1 ⟨i.1 + 1, by omega⟩ = 1 := by
  rw [rgf_avoidPattern122Equiv_symm_succ, ite_eq_right_iff.mpr fun h ↦ absurd h hi]

/-- On `S`, `(avoidPattern122Equiv hn).symm S` assigns RGF labels at least `2`. -/
theorem two_le_rgf_avoidPattern122Equiv_symm_succ_of_mem {n : ℕ} (hn : 1 ≤ n)
    {S : Finset (Fin (n - 1))} {i : Fin (n - 1)} (hi : i ∈ S) :
    2 ≤ rgf ((avoidPattern122Equiv hn).symm S).1 ⟨i.1 + 1, by omega⟩ := by
  rw [rgf_avoidPattern122Equiv_symm_succ, ite_eq_left_iff.mpr fun h ↦ absurd hi h]; omega

/-- On `S`, the RGF of `(avoidPattern122Equiv hn).symm S` is strictly increasing. -/
theorem rgf_avoidPattern122Equiv_symm_strictMono_on {n : ℕ} (hn : 1 ≤ n)
    (S : Finset (Fin (n - 1))) {i j : Fin (n - 1)} (hi : i ∈ S) (hj : j ∈ S) (hij : i < j) :
    rgf ((avoidPattern122Equiv hn).symm S).1 ⟨i.1 + 1, by omega⟩ <
      rgf ((avoidPattern122Equiv hn).symm S).1 ⟨j.1 + 1, by omega⟩ := by
  simpa only [avoidPattern122Equiv, Equiv.coe_fn_symm_mk, rgf_toFinpartition] using
    rgfOfSubset122_strictMono hn S hi hj hij

/-- For every `n ≥ 1`, `avoidCount n {122} = 2 ^ (n - 1)`. -/
theorem avoidCount_pattern122 {n : ℕ} (hn : 1 ≤ n) :
    avoidCount n {SetPartitionPattern.pattern122} = 2 ^ (n - 1) := by
  rw [avoidCount_eq_card_subtype, Fintype.card_congr (avoidPattern122Equiv hn),
    Fintype.card_finset, Fintype.card_fin]

end Finpartition

namespace SetPartitionPattern

/-- The patterns `123` and `122` are Wilf-equivalent. -/
theorem isWilfEquivalent_pattern123_pattern122 : IsWilfEquivalent {pattern123} {pattern122} :=
  fun _ hn ↦ (Finpartition.avoidCount_pattern123 hn).trans
    (Finpartition.avoidCount_pattern122 hn).symm

end SetPartitionPattern

/-! ### 4. Composition bijections for `121` and `112` and size-3 enumeration -/

namespace RestrictedGrowth

private lemma composition_index_mono {n : ℕ} (a : Composition n) : Monotone a.index := by
  intro i j hij; by_contra hlt; push Not at hlt
  have h1 : j.1 < a.sizeUpTo ((a.index j).1 + 1) := a.lt_sizeUpTo_index_succ j
  have h2 : a.sizeUpTo ((a.index j).1 + 1) ≤ a.sizeUpTo (a.index i) :=
    a.monotone_sizeUpTo (Nat.succ_le_of_lt hlt)
  have h3 : a.sizeUpTo (a.index i) ≤ i.1 := a.sizeUpTo_index_le i
  have : i.1 ≤ j.1 := hij; omega

/-- Monotone RGF `1^{a_1} 2^{a_2} ... m^{a_m}` associated to a composition `a : Composition n`. -/
def ofComposition121 {n : ℕ} (a : Composition n) : RestrictedGrowth n where
  toFun i := (a.index i).1 + 1
  one_le _ := Nat.le_add_left 1 _
  exists_lt_eq i j _ hjlt := by
    let k : Fin a.length := ⟨j - 1, by have := (a.index i).2; omega⟩
    let r : Fin n := a.embedding k ⟨0, a.one_le_blocksFun k⟩
    have hrk : a.index r = k := a.index_embedding k _
    refine ⟨r, lt_of_not_ge fun hle ↦ ?_, by rw [hrk]; dsimp [k]; omega⟩
    have hmono : (a.index i).1 ≤ (a.index r).1 := composition_index_mono a hle
    rw [hrk] at hmono; dsimp [k] at hmono; omega

@[simp, grind =] theorem ofComposition121_apply {n : ℕ} (a : Composition n) (i : Fin n) :
    ofComposition121 a i = (a.index i).1 + 1 := by rfl

@[simp, grind =] theorem numBlocks_ofComposition121 {n : ℕ} (a : Composition n) :
    (ofComposition121 a).numBlocks = a.length :=
  numBlocks_eq_of_bounds _ (fun i ↦ by rw [ofComposition121_apply]; exact (a.index i).2)
    (fun v h1 h2 ↦ ⟨a.embedding ⟨v - 1, by omega⟩ ⟨0, a.one_le_blocksFun _⟩, by
      rw [ofComposition121_apply, a.index_embedding]; dsimp; omega⟩)

/-- Each label `k + 1` occurs `a.blocksFun k` times in `ofComposition121 a`. -/
theorem card_fiber_ofComposition121 {n : ℕ} (a : Composition n) (k : Fin a.length) :
    #{i : Fin n | ofComposition121 a i = k.1 + 1} = a.blocksFun k := by
  have hset : Finset.univ.filter (fun i : Fin n ↦ ofComposition121 a i = k.1 + 1) =
      Finset.univ.map (a.embedding k).toEmbedding := Finset.ext fun i ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ofComposition121_apply,
      Finset.mem_map, RelEmbedding.coe_toEmbedding]
    exact ⟨fun h ↦ Set.mem_range.mp ((a.mem_range_embedding_iff' (j := i) (i := k)).mpr
        (Fin.ext (by omega)).symm), fun ⟨j, hj⟩ ↦ by rw [← hj, a.index_embedding]⟩
  rw [hset, Finset.card_map, Finset.card_fin]

private def fiberComposition {n : ℕ} (w : RestrictedGrowth n) : Composition n where
  blocks := List.ofFn fun k : Fin w.numBlocks ↦ #{i : Fin n | w i = k.1 + 1}
  blocks_pos {b} hb := by
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hb
    have hmem : k.1 + 1 ∈ Finset.univ.image w.toFun := by
      rw [w.image_toFun_eq_Icc, Finset.mem_Icc]; omega
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hmem
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  blocks_sum := by
    rw [Fin.sum_ofFn]
    have huniv : (Finset.univ : Finset (Fin n)) = Finset.univ.biUnion fun k : Fin w.numBlocks ↦
        Finset.univ.filter (fun i : Fin n ↦ w i = k.1 + 1) := Finset.ext fun i ↦ by
      simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
      have : 1 ≤ w i := w.one_le i; have := w.le_numBlocks i
      exact ⟨⟨w i - 1, by omega⟩, by dsimp; omega⟩
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin w.numBlocks)))
        (fun k : Fin w.numBlocks ↦ Finset.univ.filter (fun i : Fin n ↦ w i = k.1 + 1)) :=
      fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ hi₁ hi₂ ↦ hne (Fin.ext (by
        have := (Finset.mem_filter.mp hi₁).2; have := (Finset.mem_filter.mp hi₂).2; omega))
    have hcard := congrArg Finset.card huniv
    rw [Finset.card_fin, Finset.card_biUnion hdisj] at hcard; exact hcard.symm

private lemma fiberComposition_length {n : ℕ} (w : RestrictedGrowth n) :
    (fiberComposition w).length = w.numBlocks := by
  rw [← Composition.blocks_length]; simp [fiberComposition]

private lemma fiberComposition_eq_of_numBlocks {n : ℕ} (w : RestrictedGrowth n)
    (a : Composition n) (hlen : w.numBlocks = a.length)
    (hcard : ∀ k : Fin a.length, #{i : Fin n | w i = k.1 + 1} = a.blocksFun k) :
    fiberComposition w = a := by
  ext1; rw [← a.ofFn_blocksFun]
  change List.ofFn (fun k : Fin w.numBlocks ↦ #{i : Fin n | w i = k.1 + 1}) = List.ofFn a.blocksFun
  refine List.ext_getElem (by simp [hlen]) fun m _ hm₂ ↦ ?_
  have hm' : m < a.length := by simpa only [List.length_ofFn] using hm₂
  simp only [List.getElem_ofFn]; exact hcard ⟨m, hm'⟩

private lemma false_of_lt_eq_ge_ne {m : ℕ} {a b : Fin m → ℕ} (idx : Fin m)
    (hprev : ∀ r : Fin m, r < idx → a r = b r) (hge : ∀ i : Fin m, idx ≤ i → b i ≠ a idx)
    (hc : #{i : Fin m | a i = a idx} = #{i : Fin m | b i = a idx}) : False := by
  have hsub : Finset.univ.filter (fun i : Fin m ↦ b i = a idx) ⊆
      (Finset.univ.filter (fun i : Fin m ↦ a i = a idx)).erase idx := fun i hi ↦ by
    have hbi : b i = a idx := (Finset.mem_filter.mp hi).2
    have hik : i < idx := lt_of_not_ge fun hle ↦ hge i hle hbi
    exact Finset.mem_erase.mpr ⟨ne_of_lt hik,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hprev i hik).trans hbi⟩⟩
  have hmem : idx ∈ Finset.univ.filter (fun i : Fin m ↦ a i = a idx) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  exact (ne_of_lt ((Finset.card_le_card hsub).trans_lt (Finset.card_erase_lt_of_mem hmem))) hc.symm

private lemma eq_of_monotone_fibers {m : ℕ} {u w : Fin m → ℕ} (hu : Monotone u) (hw : Monotone w)
    (hfib : ∀ v : ℕ, #{i : Fin m | u i = v} = #{i : Fin m | w i = v}) : u = w :=
  eq_of_step fun idx hp ↦ le_antisymm
    (not_lt.mp fun hlt ↦ false_of_lt_eq_ge_ne idx (fun r hr ↦ (hp r hr).symm)
      (fun _ hj ↦ ne_of_gt (lt_of_lt_of_le hlt (hu hj))) (hfib _).symm)
    (not_lt.mp fun hlt ↦ false_of_lt_eq_ge_ne idx hp
      (fun _ hj ↦ ne_of_gt (lt_of_lt_of_le hlt (hw hj))) (hfib _))

private lemma eq_of_prefix_antitone_fibers {n m : ℕ} {u w : Fin n → ℕ}
    (hpre : ∀ i : Fin n, i.1 < m → u i = w i)
    (hu : ∀ i j : Fin n, m ≤ i.1 → i ≤ j → u j ≤ u i)
    (hw : ∀ i j : Fin n, m ≤ i.1 → i ≤ j → w j ≤ w i)
    (hfib : ∀ v : ℕ, #{i : Fin n | u i = v} = #{i : Fin n | w i = v}) : u = w :=
  eq_of_step fun idx hp ↦ if hkm : idx.1 < m then hpre idx hkm else le_antisymm
    (not_lt.mp fun hlt ↦ false_of_lt_eq_ge_ne idx hp
      (fun j hj ↦ ne_of_lt (lt_of_le_of_lt (hw idx j (not_lt.mp hkm) hj) hlt)) (hfib _))
    (not_lt.mp fun hlt ↦ false_of_lt_eq_ge_ne idx (fun r hr ↦ (hp r hr).symm)
      (fun j hj ↦ ne_of_lt (lt_of_le_of_lt (hu idx j (not_lt.mp hkm) hj) hlt)) (hfib _).symm)

private lemma le_sizeUpTo_of_le {n : ℕ} (a : Composition n) : ∀ k ≤ a.length, k ≤ a.sizeUpTo k
  | 0, _ => by simp
  | k + 1, hk => by
    have := le_sizeUpTo_of_le a k (Nat.le_of_succ_le hk); have := a.one_le_blocks' hk
    rw [a.sizeUpTo_succ hk]; omega

private def tailSum {n : ℕ} (a : Composition n) (k : ℕ) : ℕ := a.sizeUpTo k - k

private lemma tailSum_zero {n : ℕ} (a : Composition n) : tailSum a 0 = 0 := by simp [tailSum]

private lemma tailSum_succ {n : ℕ} (a : Composition n) (k : Fin a.length) :
    tailSum a (k.1 + 1) = tailSum a k.1 + (a.blocksFun k - 1) := by
  simp only [tailSum, a.sizeUpTo_succ']
  have := le_sizeUpTo_of_le a k.1 k.2.le; have := a.one_le_blocksFun k; omega

private lemma tailSum_length {n : ℕ} (a : Composition n) :
    tailSum a a.length = n - a.length := by simp [tailSum, a.sizeUpTo_length]

private lemma tailSum_mono {n : ℕ} (a : Composition n) :
    ∀ {p q : ℕ}, p ≤ q → q ≤ a.length → tailSum a p ≤ tailSum a q
  | _, 0, hpq, _ => by rw [Nat.eq_zero_of_le_zero hpq]
  | p, q + 1, hpq, hq => by
    rcases eq_or_lt_of_le hpq with rfl | hlt; · exact le_rfl
    · exact (tailSum_mono a (Nat.lt_succ_iff.mp hlt) (Nat.le_of_succ_le hq)).trans
        ((Nat.le_add_right _ _).trans_eq (tailSum_succ a ⟨q, hq⟩).symm)

private def tailIdx {n : ℕ} (a : Composition n) (j : ℕ) : ℕ :=
  #(Finset.univ.filter fun r : Fin a.length ↦ tailSum a (r.1 + 1) ≤ j)

private lemma lt_tailIdx_iff {n : ℕ} (a : Composition n) (j : ℕ) (r : Fin a.length) :
    r.1 < tailIdx a j ↔ tailSum a (r.1 + 1) ≤ j := by
  refine ⟨fun hlt ↦ le_of_not_gt fun hgt ↦ ?_, fun hle ↦ ?_⟩
  · have hsub : (Finset.univ.filter fun s : Fin a.length ↦ tailSum a (s.1 + 1) ≤ j) ⊆
        Finset.Iio r := fun s hs ↦ Finset.mem_Iio.mpr <| lt_of_not_ge fun hrs ↦
      not_le_of_gt hgt ((tailSum_mono a (Nat.add_le_add_right hrs 1) s.2).trans
        (Finset.mem_filter.mp hs).2)
    exact not_le_of_gt hlt ((Finset.card_le_card hsub).trans_eq (Fin.card_Iio r))
  · have hsub : Finset.Iic r ⊆
        Finset.univ.filter fun s : Fin a.length ↦ tailSum a (s.1 + 1) ≤ j :=
      fun s hs ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (tailSum_mono a (Nat.add_le_add_right (Fin.le_def.mp (Finset.mem_Iic.mp hs)) 1) r.2).trans
          hle⟩
    exact Nat.lt_of_succ_le ((Fin.card_Iic r).symm.trans_le (Finset.card_le_card hsub))

private lemma tailIdx_lt {n : ℕ} (a : Composition n) {j : ℕ} (hj : j < n - a.length) :
    tailIdx a j < a.length := by
  have hm : 0 < a.length := a.length_pos_iff.mpr (by omega)
  refine lt_of_not_ge fun hge ↦ not_le_of_gt hj ?_
  have h := (lt_tailIdx_iff a j ⟨a.length - 1, by omega⟩).mp (by dsimp; omega)
  dsimp at h; rwa [Nat.sub_add_cancel hm, tailSum_length] at h

private lemma tailIdx_mono {n : ℕ} (a : Composition n) {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) :
    tailIdx a j₁ ≤ tailIdx a j₂ :=
  Finset.card_le_card fun _ hr ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2.trans h⟩

private lemma tailIdx_eq_iff {n : ℕ} (a : Composition n) (j : ℕ) (k : Fin a.length) :
    tailIdx a j = k.1 ↔ tailSum a k.1 ≤ j ∧ j < tailSum a (k.1 + 1) := by
  have hub := not_congr (lt_tailIdx_iff a j k)
  rcases eq_or_lt_of_le (Nat.zero_le k.1) with hk0 | hkpos
  · rw [← hk0] at hub ⊢; rw [tailSum_zero]; omega
  · have hlb := lt_tailIdx_iff a j ⟨k.1 - 1, lt_trans (Nat.sub_lt hkpos Nat.one_pos) k.2⟩
    dsimp at hlb; rw [Nat.sub_add_cancel hkpos] at hlb; omega

/-- Sagan's `112`-avoiding RGF associated to `a : Composition n`. -/
def ofComposition112 {n : ℕ} (a : Composition n) : RestrictedGrowth n where
  toFun i := if i.1 < a.length then i.1 + 1 else tailIdx a (n - 1 - i.1) + 1
  one_le _ := by split_ifs <;> omega
  exists_lt_eq i j _ hjlt := by
    have hjm : j - 1 < a.length ∧ j - 1 < i.1 := by
      split_ifs at hjlt with hi; · exact ⟨by omega, by omega⟩
      · have := tailIdx_lt a (j := n - 1 - i.1) (by omega); exact ⟨by omega, by omega⟩
    exact ⟨⟨j - 1, lt_trans hjm.2 i.2⟩, hjm.2,
      (ite_eq_left_iff.mpr fun h ↦ absurd hjm.1 h).trans (by dsimp; omega)⟩

@[simp, grind =] theorem ofComposition112_apply_lt {n : ℕ} (a : Composition n) (i : Fin n)
    (hi : i.1 < a.length) : ofComposition112 a i = i.1 + 1 :=
  ite_eq_left_iff.mpr fun h ↦ absurd hi h

private lemma ofComposition112_apply_ge {n : ℕ} (a : Composition n) (i : Fin n)
    (hi : ¬ i.1 < a.length) : ofComposition112 a i = tailIdx a (n - 1 - i.1) + 1 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hi

/-- On positions `≥ a.length`, `ofComposition112 a` is antitone. -/
theorem ofComposition112_anti_ge {n : ℕ} (a : Composition n) {i j : Fin n}
    (hi : a.length ≤ i.1) (hij : i ≤ j) : ofComposition112 a j ≤ ofComposition112 a i := by
  rw [ofComposition112_apply_ge a j (not_lt_of_ge (hi.trans hij)),
    ofComposition112_apply_ge a i (not_lt_of_ge hi)]
  exact Nat.add_le_add_right (tailIdx_mono a (by have : i.1 ≤ j.1 := hij; omega)) 1

@[simp, grind =] theorem numBlocks_ofComposition112 {n : ℕ} (a : Composition n) :
    (ofComposition112 a).numBlocks = a.length :=
  numBlocks_eq_of_bounds _
    (fun i ↦ by
      by_cases hlt : i.1 < a.length; · rw [ofComposition112_apply_lt a i hlt]; omega
      · rw [ofComposition112_apply_ge a i hlt]
        have := tailIdx_lt a (j := n - 1 - i.1) (by omega); omega)
    (fun v h1 h2 ↦ by
      have := a.length_le; let r : Fin n := ⟨v - 1, by omega⟩
      exact ⟨r, (ofComposition112_apply_lt a r (by dsimp [r]; omega)).trans (by dsimp [r]; omega)⟩)

/-- Each label `k + 1` occurs `a.blocksFun k` times in `ofComposition112 a`. -/
theorem card_fiber_ofComposition112 {n : ℕ} (a : Composition n) (k : Fin a.length) :
    #{i : Fin n | ofComposition112 a i = k.1 + 1} = a.blocksFun k := by
  let S := Finset.univ.filter (fun i : Fin n ↦ ofComposition112 a i = k.1 + 1)
  let S₁ := S.filter (fun i : Fin n ↦ i.1 < a.length)
  let S₂ := S.filter (fun i : Fin n ↦ ¬ i.1 < a.length)
  have hsplit : #S = #S₁ + #S₂ := (Finset.card_filter_add_card_filter_not _).symm
  have hS₁ : S₁ = {⟨k.1, lt_of_lt_of_le k.2 a.length_le⟩} := Finset.ext fun i ↦ by
    simp only [S₁, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun ⟨heq, hlt⟩ ↦ ?_, fun h ↦ h ▸ ⟨ofComposition112_apply_lt a _ k.2, k.2⟩⟩
    rw [ofComposition112_apply_lt a i hlt] at heq; exact Fin.ext (by dsimp; omega)
  have hS₂ : #S₂ = #(Finset.Ico (tailSum a k.1) (tailSum a (k.1 + 1))) := by
    refine Finset.card_bij (fun i _ ↦ n - 1 - i.1) ?_ ?_ ?_
    · intro i hi; obtain ⟨heq, hnlt⟩ := Finset.mem_filter.mp hi
      have heq' : ofComposition112 a i = k.1 + 1 := (Finset.mem_filter.mp heq).2
      rw [ofComposition112_apply_ge a i hnlt] at heq'
      exact Finset.mem_Ico.mpr ((tailIdx_eq_iff a (n - 1 - i.1) k).mp (by omega))
    · intro i₁ hi₁ i₂ hi₂ heq
      have := not_lt.mp (Finset.mem_filter.mp hi₁).2
      have := not_lt.mp (Finset.mem_filter.mp hi₂).2; exact Fin.ext (by omega)
    · intro j hj; rw [Finset.mem_Ico] at hj
      have hj_ub : j < n - a.length := lt_of_lt_of_le hj.2
        ((tailSum_mono a (Nat.succ_le_of_lt k.2) le_rfl).trans_eq (tailSum_length a))
      let i : Fin n := ⟨n - 1 - j, by omega⟩
      have hnlt : ¬ i.1 < a.length := by dsimp [i]; omega
      have hji : n - 1 - i.1 = j := by dsimp [i]; omega
      refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hnlt⟩, hji⟩
      rw [ofComposition112_apply_ge a i hnlt, (tailIdx_eq_iff a _ k).mpr (by rwa [hji])]
  rw [hsplit, hS₁, Finset.card_singleton, hS₂, Nat.card_Ico, tailSum_succ]
  have := a.one_le_blocksFun k; omega

end RestrictedGrowth

namespace Finpartition

/-- A partition `P` of `Fin n` avoids `121` iff `rgf P` is monotone. -/
theorem avoidsPattern_pattern121_iff {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n))) :
    AvoidsPattern P SetPartitionPattern.pattern121 ↔ Monotone (rgf P) := by
  suffices hc : ContainsPattern P SetPartitionPattern.pattern121 ↔ ¬ Monotone (rgf P) by
    rw [avoidsPattern_iff, hc, not_not]
  refine ⟨fun hc hmono ↦ ?_, fun hnmono ↦ ?_⟩
  · obtain ⟨-, j, k, -, hjk, -, -, -, -, h21⟩ := rgf_triple_of_containsPattern rfl
      SetPartitionPattern.rgf_pattern121_zero SetPartitionPattern.rgf_pattern121_one
      SetPartitionPattern.rgf_pattern121_two hc
    exact not_le_of_gt (h21.mpr (by omega)) (hmono hjk.le)
  · simp only [Monotone, not_forall, not_le] at hnmono; obtain ⟨j, k, hjk_le, hkj_rgf⟩ := hnmono
    have hjk : j < k := lt_of_le_of_ne hjk_le fun h ↦ lt_irrefl _ (h ▸ hkj_rgf)
    obtain ⟨i, hij, hi⟩ := (rgf P).exists_lt_eq j (rgf P k) ((rgf P).one_le k) hkj_rgf
    have : rgf P i = rgf P k := hi
    exact containsPattern_of_triple rfl SetPartitionPattern.rgf_pattern121_zero
      SetPartitionPattern.rgf_pattern121_one SetPartitionPattern.rgf_pattern121_two
      hij hjk (by omega) (by omega) (by omega) (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩

/-- The `121`-avoiding partition of `Fin n` associated to `a : Composition n`. -/
def ofComposition121 {n : ℕ} (a : Composition n) : Finpartition (Finset.univ : Finset (Fin n)) :=
  (RestrictedGrowth.ofComposition121 a).toFinpartition

theorem ofComposition121_def {n : ℕ} (a : Composition n) :
    ofComposition121 a = (RestrictedGrowth.ofComposition121 a).toFinpartition := by rfl

@[simp, grind =] theorem rgf_ofComposition121 {n : ℕ} (a : Composition n) :
    rgf (ofComposition121 a) = RestrictedGrowth.ofComposition121 a := rgf_toFinpartition _

/-- Every partition `ofComposition121 a` avoids `121`. -/
theorem avoidsPattern_ofComposition121 {n : ℕ} (a : Composition n) :
    AvoidsPattern (ofComposition121 a) SetPartitionPattern.pattern121 := by
  rw [avoidsPattern_pattern121_iff, rgf_ofComposition121]
  exact fun _ _ hij ↦ Nat.add_le_add_right (RestrictedGrowth.composition_index_mono a hij) 1

private lemma card_fiber_of_fiberComposition {n : ℕ} (w u : RestrictedGrowth n)
    (hu_nb : u.numBlocks = (RestrictedGrowth.fiberComposition w).length)
    (hu_card : ∀ k : Fin (RestrictedGrowth.fiberComposition w).length,
      #{i : Fin n | u i = k.1 + 1} = (RestrictedGrowth.fiberComposition w).blocksFun k) (v : ℕ) :
    #{i : Fin n | u i = v} = #{i : Fin n | w i = v} := by
  have hlen := RestrictedGrowth.fiberComposition_length w
  by_cases hv : 1 ≤ v ∧ v ≤ w.numBlocks
  · let k : Fin (RestrictedGrowth.fiberComposition w).length := ⟨v - 1, by omega⟩
    have hk : k.1 + 1 = v := by dsimp [k]; omega
    rw [← hk, hu_card k]; simp [RestrictedGrowth.fiberComposition, Composition.blocksFun, k]
  · have hemp : ∀ x : RestrictedGrowth n, x.numBlocks = w.numBlocks →
        Finset.univ.filter (fun i : Fin n ↦ x i = v) = ∅ := fun x hx ↦ Finset.ext fun i ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro heq; have : 1 ≤ x i := x.one_le i; have := (x.le_numBlocks i).trans_eq hx
      exact hv ⟨by omega, by omega⟩
    rw [hemp u (hu_nb.trans hlen), hemp w rfl]

/-- Bijection between compositions of `n` and `121`-avoiding partitions of `Fin n`. -/
def avoidPattern121Equiv (n : ℕ) :
    Composition n ≃
      {P : Finpartition (Finset.univ : Finset (Fin n)) //
        AvoidsPattern P SetPartitionPattern.pattern121} where
  toFun a := ⟨ofComposition121 a, avoidsPattern_ofComposition121 a⟩
  invFun P := RestrictedGrowth.fiberComposition (rgf P.1)
  left_inv a := by
    dsimp; rw [rgf_ofComposition121]
    exact RestrictedGrowth.fiberComposition_eq_of_numBlocks _ a
      (RestrictedGrowth.numBlocks_ofComposition121 a)
      (RestrictedGrowth.card_fiber_ofComposition121 a)
  right_inv P := Subtype.ext <| by
    let w := rgf P.1; let a := RestrictedGrowth.fiberComposition w
    have hmono_w : Monotone w := (avoidsPattern_pattern121_iff P.1).mp P.2
    have hmono_u : Monotone (RestrictedGrowth.ofComposition121 a) := fun _ _ hij ↦
      Nat.add_le_add_right (RestrictedGrowth.composition_index_mono a hij) 1
    have heq_rgf : RestrictedGrowth.ofComposition121 a = w := RestrictedGrowth.ext_iff_apply.mpr
      (congrFun (RestrictedGrowth.eq_of_monotone_fibers hmono_u hmono_w
        (card_fiber_of_fiberComposition w _ (RestrictedGrowth.numBlocks_ofComposition121 a)
          (RestrictedGrowth.card_fiber_ofComposition121 a))))
    change (RestrictedGrowth.ofComposition121 a).toFinpartition = P.1
    rw [heq_rgf, toFinpartition_rgf P.1]

@[simp, grind =] theorem avoidPattern121Equiv_apply (n : ℕ) (a : Composition n) :
    (avoidPattern121Equiv n a).1 = ofComposition121 a := by rfl

/-- `ofComposition121` is injective on `Composition n`. -/
theorem ofComposition121_injective {n : ℕ} : Function.Injective (ofComposition121 (n := n)) :=
  fun _ _ h ↦ (avoidPattern121Equiv n).injective (Subtype.ext h)

/-- For every `n : ℕ`, `avoidCount n {121} = 2 ^ (n - 1)` (`1` at `n = 0`). -/
theorem avoidCount_pattern121 (n : ℕ) :
    avoidCount n {SetPartitionPattern.pattern121} = 2 ^ (n - 1) := by
  rw [avoidCount_eq_card_subtype, ← Fintype.card_congr (avoidPattern121Equiv n), composition_card]

/-- A partition `P` avoids `112` iff `i < j < l` and `rgf P i = rgf P j` imply
`rgf P l ≤ rgf P j`. -/
theorem avoidsPattern_pattern112_iff {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n))) :
    AvoidsPattern P SetPartitionPattern.pattern112 ↔
      ∀ i j l : Fin n, i < j → j < l → rgf P i = rgf P j → rgf P l ≤ rgf P j := by
  suffices hc : ContainsPattern P SetPartitionPattern.pattern112 ↔
      ∃ i j l : Fin n, i < j ∧ j < l ∧ rgf P i = rgf P j ∧ rgf P j < rgf P l by
    rw [avoidsPattern_iff, hc]; push Not; rfl
  refine ⟨fun hc ↦ ?_, fun ⟨i, j, l, hij, hjl, heq, hlt⟩ ↦ ?_⟩
  · obtain ⟨i, j, l, hij, hjl, h01, -, -, h12, -⟩ := rgf_triple_of_containsPattern rfl
      SetPartitionPattern.rgf_pattern112_zero SetPartitionPattern.rgf_pattern112_one
      SetPartitionPattern.rgf_pattern112_two hc
    exact ⟨i, j, l, hij, hjl, h01.mpr rfl, h12.mpr (by omega)⟩
  · exact containsPattern_of_triple rfl SetPartitionPattern.rgf_pattern112_zero
      SetPartitionPattern.rgf_pattern112_one SetPartitionPattern.rgf_pattern112_two
      hij hjl (by omega) (by omega) (by omega) (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩

/-- The `112`-avoiding partition of `Fin n` associated to `a : Composition n`. -/
def ofComposition112 {n : ℕ} (a : Composition n) : Finpartition (Finset.univ : Finset (Fin n)) :=
  (RestrictedGrowth.ofComposition112 a).toFinpartition

theorem ofComposition112_def {n : ℕ} (a : Composition n) :
    ofComposition112 a = (RestrictedGrowth.ofComposition112 a).toFinpartition := by rfl

@[simp, grind =] theorem rgf_ofComposition112 {n : ℕ} (a : Composition n) :
    rgf (ofComposition112 a) = RestrictedGrowth.ofComposition112 a := rgf_toFinpartition _

/-- Every partition `ofComposition112 a` avoids `112`. -/
theorem avoidsPattern_ofComposition112 {n : ℕ} (a : Composition n) :
    AvoidsPattern (ofComposition112 a) SetPartitionPattern.pattern112 := by
  rw [avoidsPattern_pattern112_iff, rgf_ofComposition112]; intro i j l hij hjl heq
  by_cases hj : j.1 < a.length
  · rw [RestrictedGrowth.ofComposition112_apply_lt a i (lt_trans hij hj),
      RestrictedGrowth.ofComposition112_apply_lt a j hj] at heq
    have : i.1 < j.1 := hij; omega
  · exact RestrictedGrowth.ofComposition112_anti_ge a (not_lt.mp hj) hjl.le

/-- Bijection between compositions of `n` and `112`-avoiding partitions of `Fin n`. -/
def avoidPattern112Equiv (n : ℕ) :
    Composition n ≃
      {P : Finpartition (Finset.univ : Finset (Fin n)) //
        AvoidsPattern P SetPartitionPattern.pattern112} where
  toFun a := ⟨ofComposition112 a, avoidsPattern_ofComposition112 a⟩
  invFun P := RestrictedGrowth.fiberComposition (rgf P.1)
  left_inv a := by
    dsimp; rw [rgf_ofComposition112]
    exact RestrictedGrowth.fiberComposition_eq_of_numBlocks _ a
      (RestrictedGrowth.numBlocks_ofComposition112 a)
      (RestrictedGrowth.card_fiber_ofComposition112 a)
  right_inv P := Subtype.ext <| by
    let w := rgf P.1; let m := w.numBlocks; let a := RestrictedGrowth.fiberComposition w
    let u := RestrictedGrowth.ofComposition112 a
    have hav : ∀ i j l : Fin n, i < j → j < l → w i = w j → w l ≤ w j :=
      (avoidsPattern_pattern112_iff P.1).mp P.2
    have hlen : a.length = m := RestrictedGrowth.fiberComposition_length w
    have hw_prefix : ∀ i : Fin n, i.1 < m → w i = i.1 + 1 := fun i hi ↦ by
      suffices ∀ k, k < m → ∀ (hkn : k < n), w ⟨k, hkn⟩ = k + 1 from this i.1 hi i.2
      intro k hkm hkn; induction k using Nat.strong_induction_on with
      | ind k ih =>
        refine le_antisymm (w.toFun_le_succ ⟨k, hkn⟩) (le_of_not_gt fun hlt ↦ ?_)
        have hpos : 1 ≤ w ⟨k, hkn⟩ := w.one_le ⟨k, hkn⟩
        have hrk : w ⟨k, hkn⟩ - 1 < k := by omega
        have hwr := ih (w ⟨k, hkn⟩ - 1) hrk (lt_trans hrk hkm) (lt_trans hrk hkn)
        have hm_mem : m ∈ Finset.univ.image w.toFun := by
          rw [w.image_toFun_eq_Icc, Finset.mem_Icc]; omega
        obtain ⟨l, -, hwl⟩ := Finset.mem_image.mp hm_mem
        have hwl' : w l = m := hwl; have hml := w.toFun_le_succ l
        have hkl : (⟨k, hkn⟩ : Fin n) < l := lt_of_le_of_ne (by change k ≤ l.1; omega) fun h ↦ by
          rw [← h] at hwl'; omega
        have := hav ⟨w ⟨k, hkn⟩ - 1, lt_trans hrk hkn⟩ ⟨k, hkn⟩ l hrk hkl (by omega); omega
    have hw_anti : ∀ i j : Fin n, m ≤ i.1 → i ≤ j → w j ≤ w i := by
      intro i j hi hij; rcases eq_or_lt_of_le hij with rfl | hlt; · exact le_rfl
      · by_contra hgt; push Not at hgt
        have : 1 ≤ w i := w.one_le i; have := w.le_numBlocks j
        have hwi_lt_m : w i - 1 < m := by omega
        let r : Fin n := ⟨w i - 1, lt_trans hwi_lt_m (lt_of_le_of_lt hi i.2)⟩
        have hwr : w r = w i := (hw_prefix r hwi_lt_m).trans (by dsimp [r]; omega)
        exact not_le_of_gt hgt (hav r i j (by change w i - 1 < i.1; omega) hlt hwr)
    have huw : u = w := RestrictedGrowth.ext_iff_apply.mpr (congrFun
      (RestrictedGrowth.eq_of_prefix_antitone_fibers (m := m)
        (fun i hi ↦ (RestrictedGrowth.ofComposition112_apply_lt a i (hlen.symm ▸ hi)).trans
          (hw_prefix i hi).symm)
        (fun i j hi hij ↦ RestrictedGrowth.ofComposition112_anti_ge a (hlen ▸ hi) hij) hw_anti
        (card_fiber_of_fiberComposition w _ (RestrictedGrowth.numBlocks_ofComposition112 a)
          (RestrictedGrowth.card_fiber_ofComposition112 a))))
    change u.toFinpartition = P.1; rw [huw, toFinpartition_rgf P.1]

@[simp, grind =] theorem avoidPattern112Equiv_apply (n : ℕ) (a : Composition n) :
    (avoidPattern112Equiv n a).1 = ofComposition112 a := by rfl

/-- `ofComposition112` is injective on `Composition n`. -/
theorem ofComposition112_injective {n : ℕ} : Function.Injective (ofComposition112 (n := n)) :=
  fun _ _ h ↦ (avoidPattern112Equiv n).injective (Subtype.ext h)

/-- For every `n : ℕ`, `avoidCount n {112} = 2 ^ (n - 1)` (`1` at `n = 0`). -/
theorem avoidCount_pattern112 (n : ℕ) :
    avoidCount n {SetPartitionPattern.pattern112} = 2 ^ (n - 1) := by
  rw [avoidCount_eq_card_subtype, ← Fintype.card_congr (avoidPattern112Equiv n), composition_card]

end Finpartition

namespace SetPartitionPattern

/-- Every size-3 pattern `σ` with `2 ≤ σ.numBlocks` has `avoidCount n {σ} = 2 ^ (n - 1)`. -/
theorem avoidCount_eq_two_pow_of_size_three {σ : SetPartitionPattern} (hsz : σ.size = 3)
    (hbl : 2 ≤ σ.numBlocks) {n : ℕ} (hn : 1 ≤ n) :
    Finpartition.avoidCount n {σ} = 2 ^ (n - 1) := by
  rcases size_three_and_two_le_numBlocks_iff.mp ⟨hsz, hbl⟩ with rfl | rfl | rfl | rfl
  exacts [Finpartition.avoidCount_pattern112 n, Finpartition.avoidCount_pattern121 n,
    Finpartition.avoidCount_pattern122 hn, Finpartition.avoidCount_pattern123 hn]

/-- Any two size-3 patterns having at least two blocks are Wilf-equivalent. -/
theorem isWilfEquivalent_of_size_three {σ τ : SetPartitionPattern}
    (hσ : σ.size = 3) (hσb : 2 ≤ σ.numBlocks) (hτ : τ.size = 3) (hτb : 2 ≤ τ.numBlocks) :
    IsWilfEquivalent {σ} {τ} :=
  fun _ hn ↦ (avoidCount_eq_two_pow_of_size_three hσ hσb hn).trans
    (avoidCount_eq_two_pow_of_size_three hτ hτb hn).symm

private lemma avoidsPattern111_iff_rgf {n : ℕ} (w : RestrictedGrowth n) :
    Finpartition.AvoidsPattern w.toFinpartition pattern111 ↔
      ∀ i : Fin n, #(Finset.univ.filter (fun k ↦ w k = w i)) < 3 := by
  rw [show pattern111 = allOnesPattern 3 (by omega) from rfl,
    Finpartition.avoidsPattern_allOnesPattern_iff]
  refine ⟨fun h i ↦ ?_, fun h B hB ↦ ?_⟩
  · simpa only [RestrictedGrowth.part_toFinpartition] using
      h (w.toFinpartition.part i) (w.toFinpartition.part_mem.mpr (Finset.mem_univ i))
  · obtain ⟨i, hi⟩ := w.toFinpartition.nonempty_of_mem_parts hB
    rw [← w.toFinpartition.part_eq_of_mem hB hi, RestrictedGrowth.part_toFinpartition]
    exact h i

/-- Sharpness witness for `2 ≤ σ.numBlocks`: `{111}` and `{123}` are not Wilf-equivalent. -/
theorem not_isWilfEquivalent_pattern111_pattern123 :
    ¬ IsWilfEquivalent {pattern111} {pattern123} := by
  intro h; have h4 := h 4 (by omega); rw [Finpartition.avoidCount_pattern123 (by omega)] at h4
  have hcard111 : Finpartition.avoidCount 4 {pattern111} = 10 := by
    rw [Finpartition.avoidCount_eq_card_subtype]
    let e : {P : Finpartition (Finset.univ : Finset (Fin 4)) //
        Finpartition.AvoidsPattern P pattern111} ≃
        {w : RestrictedGrowth 4 // ∀ i : Fin 4, #(Finset.univ.filter (fun k ↦ w k = w i)) < 3} :=
      { toFun := fun P ↦ ⟨Finpartition.rgf P.1,
          (avoidsPattern111_iff_rgf (Finpartition.rgf P.1)).mp
            ((Finpartition.toFinpartition_rgf P.1).symm ▸ P.2)⟩
        invFun := fun w ↦ ⟨w.1.toFinpartition, (avoidsPattern111_iff_rgf w.1).mpr w.2⟩
        left_inv := fun P ↦ Subtype.ext (Finpartition.toFinpartition_rgf P.1)
        right_inv := fun w ↦ Subtype.ext (Finpartition.rgf_toFinpartition w.1) }
    rw [Fintype.card_congr e]; decide
  rw [hcard111] at h4; omega

end SetPartitionPattern

end PaperLib
