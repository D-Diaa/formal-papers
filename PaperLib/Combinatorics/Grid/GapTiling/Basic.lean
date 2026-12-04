module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Partition.Finpartition

import PaperLib.NumberTheory.Diophantine.FrobeniusThreshold

/-!
# Gap-Set Tilings of Integer Intervals and Monotone Lattice Paths

Foundational machinery for one-dimensional gap-set tilings of intervals and `ℤ`, together with
two-dimensional monotone lattice-path tilings of rectangular lattice regions and row-major
reductions from rectangular tilings to interval tilings.

## Main definitions

- `PaperLib.Combinatorics.GapTiling.consecutiveGaps`,
  `PaperLib.Combinatorics.GapTiling.IsTileOfGapSet`: 1D gap multisets and tiles.
- `PaperLib.Combinatorics.GapTiling.TilesInterval`,
  `PaperLib.Combinatorics.GapTiling.TilesSomeInterval`,
  `PaperLib.Combinatorics.GapTiling.TilesRange`,
  `PaperLib.Combinatorics.GapTiling.TilesInt`: interval, range, and `ℤ` tilings.
- `PaperLib.Combinatorics.GapTiling.consecutiveSteps`,
  `PaperLib.Combinatorics.GapTiling.IsMonotonePath`,
  `PaperLib.Combinatorics.GapTiling.IsPathOfType`,
  `PaperLib.Combinatorics.GapTiling.rectRegion`,
  `PaperLib.Combinatorics.GapTiling.TilesLatticeRegion`,
  `PaperLib.Combinatorics.GapTiling.TilesRect`: 2D lattice paths and rectangular tilings.

## Main results

- `PaperLib.Combinatorics.GapTiling.isTileOfGapSet_iff_exists_strictMono`: strict-monotone
  characterization of 1D gap-set tiles.
- `PaperLib.Combinatorics.GapTiling.TilesRange.of_frobenius_pair`,
  `PaperLib.Combinatorics.GapTiling.tilesRange_mod_split`: Frobenius threshold and modular
  splitting for range tilings.
- `PaperLib.Combinatorics.GapTiling.IsPathOfType.image_map_x`,
  `PaperLib.Combinatorics.GapTiling.TilesRect.to_tilesRange`,
  `PaperLib.Combinatorics.GapTiling.tilesRect_mod_split_to_tilesRange`: monotone horizontal
  reindexing and row-major projection from rectangular path tilings to interval tilings.

## References

- D. J. Newman, *Tesselation of integers*, J. Number Theory **9** (1977), 107–111,
  `doi:10.1016/0022-314x(77)90054-3`.
- R. Tijdeman, *Decomposition of the integers as a direct sum of two subsets*, in *Number Theory*,
  Cambridge Univ. Press, 1995, `doi:10.1017/cbo9780511661990.016`.
- E. M. Coven and A. Meyerowitz, *Tiling the integers with translates of one finite set*,
  J. Algebra **212** (1999), 161–174, `doi:10.1006/jabr.1998.7628`.
-/

public section

namespace PaperLib.Combinatorics.GapTiling

/-! ### Private partition, list, and modular utilities -/

section Helpers

private def mapFinpartition {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} {B : Finset α} (hf : Set.InjOn f (B : Set α))
    (P : Finpartition B) : Finpartition (B.image f) where
  parts := P.parts.image (Finset.image f)
  supIndep := (Finset.supIndep_iff_pairwiseDisjoint).mpr fun A hA C hC hAC ↦ by
    rcases Finset.mem_image.mp hA with ⟨A₀, hA₀, rfl⟩
    rcases Finset.mem_image.mp hC with ⟨C₀, hC₀, rfl⟩
    change Disjoint (A₀.image f) (C₀.image f); rw [Finset.disjoint_left]; intro _ hp₁ hp₂
    rcases Finset.mem_image.mp hp₁ with ⟨q₁, hq₁, rfl⟩
    rcases Finset.mem_image.mp hp₂ with ⟨q₂, hq₂, hEq⟩
    exact hAC (by
      rw [P.eq_of_mem_parts hA₀ hC₀ hq₁
        ((hf (P.subset hA₀ hq₁) (P.subset hC₀ hq₂) hEq.symm) ▸ hq₂)])
  sup_parts := by
    rw [Finset.sup_eq_biUnion]; ext p; simp only [Finset.mem_biUnion, id_eq]
    refine ⟨fun ⟨B', hB', hpB'⟩ ↦ ?_, fun hp ↦ ?_⟩
    · rcases Finset.mem_image.mp hB' with ⟨A, hA, rfl⟩
      rcases Finset.mem_image.mp hpB' with ⟨q, hq, rfl⟩
      exact Finset.mem_image.mpr ⟨q, P.subset hA hq, rfl⟩
    · rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩; rcases P.exists_mem hq with ⟨A, hA, hqA⟩
      exact ⟨A.image f, Finset.mem_image.mpr ⟨A, hA, rfl⟩, Finset.mem_image.mpr ⟨q, hqA, rfl⟩⟩
  bot_notMem := fun hbot ↦ by
    rcases Finset.mem_image.mp hbot with ⟨A, hA, hE⟩
    exact ((P.nonempty_of_mem_parts hA).image f).ne_empty hE

private def disjUnionFinpartition {α : Type*} [DecidableEq α] {B₁ B₂ : Finset α}
    (hdisj : Disjoint B₁ B₂) (P₁ : Finpartition B₁) (P₂ : Finpartition B₂) :
    Finpartition (B₁ ∪ B₂) where
  parts := P₁.parts ∪ P₂.parts
  supIndep := (Finset.supIndep_iff_pairwiseDisjoint).mpr fun A hA C hC hAC ↦ by
    change Disjoint A C
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hA) with h₁ | h₂ <;>
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hC) with k₁ | k₂
    · exact P₁.supIndep.pairwiseDisjoint h₁ k₁ hAC
    · exact hdisj.mono (P₁.subset h₁) (P₂.subset k₂)
    · exact (hdisj.mono (P₁.subset k₁) (P₂.subset h₂)).symm
    · exact P₂.supIndep.pairwiseDisjoint h₂ k₂ hAC
  sup_parts := by rw [Finset.sup_union, P₁.sup_parts, P₂.sup_parts]
  bot_notMem := by rw [Finset.mem_union, not_or]; exact ⟨P₁.bot_notMem, P₂.bot_notMem⟩

private def consecutiveDiffs {α : Type*} [Sub α] (L : List α) : Multiset α :=
  Multiset.ofList (L.zipWith (fun a b ↦ b - a) L.tail)

private lemma card_consecutiveDiffs {α : Type*} [Sub α] :
    ∀ L : List α, (consecutiveDiffs L).card = L.length - 1
  | [] => by simp [consecutiveDiffs] | [_] => by simp [consecutiveDiffs]
  | _ :: b :: L => by
    have ih := card_consecutiveDiffs (b :: L)
    simp only [consecutiveDiffs, List.tail_cons, List.zipWith_cons_cons, Multiset.coe_card,
      List.length_cons] at ih ⊢; omega

private lemma consecutiveDiffs_map {α β : Type*} [Sub α] [Sub β]
    (f : α → β) (g : α → β) (hsub : ∀ a b : α, f b - f a = g (b - a)) :
    ∀ L : List α, consecutiveDiffs (L.map f) = (consecutiveDiffs L).map g
  | [] => by simp [consecutiveDiffs] | [_] => by simp [consecutiveDiffs]
  | a :: b :: L => by
    have ih := consecutiveDiffs_map f g hsub (b :: L)
    simp only [consecutiveDiffs, List.map_cons, List.tail_cons, List.zipWith_cons_cons,
      Multiset.map_coe] at ih ⊢
    change Multiset.ofList ((f b - f a) :: _) = Multiset.ofList ((g (b - a)) :: _)
    rw [hsub a b, Multiset.coe_eq_coe] at *; exact (by simpa using ih : List.Perm _ _).cons _

private lemma consecutiveDiffs_append_singleton {α : Type*} [Sub α] :
    ∀ (L : List α) (hL : L ≠ []) (x : α),
      consecutiveDiffs (L ++ [x]) = (x - L.getLast hL) ::ₘ consecutiveDiffs L
  | [], hL, _ => absurd rfl hL | [_], _, _ => by simp [consecutiveDiffs]
  | a :: b :: L, _, x => by
    have ih := consecutiveDiffs_append_singleton (b :: L) (List.cons_ne_nil b L) x
    change (b - a) ::ₘ consecutiveDiffs (b :: L ++ [x]) =
      (x - (b :: L).getLast (List.cons_ne_nil b L)) ::ₘ (b - a) ::ₘ consecutiveDiffs (b :: L)
    rw [ih, Multiset.cons_swap]

private lemma consecutiveDiffs_reverse_sub {α : Type*} [AddCommGroup α] (c : α) :
    ∀ L : List α, consecutiveDiffs ((L.map (c - ·)).reverse) = consecutiveDiffs L
  | [] => by simp [consecutiveDiffs] | [_] => by simp [consecutiveDiffs]
  | a :: b :: L => by
    have ih := consecutiveDiffs_reverse_sub c (b :: L)
    have hne : ((b :: L).map (c - ·)).reverse ≠ [] := by simp
    have hlast : ((b :: L).map (c - ·)).reverse.getLast hne = c - b := by simp
    rw [List.map_cons, List.reverse_cons, consecutiveDiffs_append_singleton _ hne, hlast, ih]
    change ((c - a) - (c - b)) ::ₘ consecutiveDiffs (b :: L) = (b - a) ::ₘ consecutiveDiffs (b :: L)
    rw [sub_sub_sub_cancel_left]

private lemma sort_eq_of_nodup_pairwise {S : Finset ℤ} {L : List ℤ}
    (hnodup : L.Nodup) (hmem : ∀ z, z ∈ S ↔ z ∈ L) (hpw : L.Pairwise (· ≤ ·)) :
    S.sort (· ≤ ·) = L :=
  (show L.toFinset = S by ext z; simp [hmem]) ▸ (List.toFinset_sort (· ≤ ·) hnodup).mpr hpw

private lemma sort_image_of_strictMonoOn {S : Finset ℤ} {f : ℤ → ℤ}
    (hf : StrictMonoOn f (S : Set ℤ)) : (S.image f).sort (· ≤ ·) = (S.sort (· ≤ ·)).map f :=
  sort_eq_of_nodup_pairwise ((S.sort_nodup (· ≤ ·)).map_on fun _ hx _ hy ↦
      hf.injOn ((S.mem_sort (· ≤ ·)).mp hx) ((S.mem_sort (· ≤ ·)).mp hy))
    (fun _ ↦ by simp only [Finset.mem_image, List.mem_map, Finset.mem_sort])
    (List.pairwise_map.mpr <| (S.pairwise_sort (· ≤ ·)).imp_of_mem fun ha hb ↦
      hf.monotoneOn ((S.mem_sort (· ≤ ·)).mp ha) ((S.mem_sort (· ≤ ·)).mp hb))

private lemma sort_image_of_strictAntiOn {S : Finset ℤ} {f : ℤ → ℤ}
    (hf : StrictAntiOn f (S : Set ℤ)) :
    (S.image f).sort (· ≤ ·) = ((S.sort (· ≤ ·)).map f).reverse :=
  sort_eq_of_nodup_pairwise (List.nodup_reverse.mpr <| (S.sort_nodup (· ≤ ·)).map_on fun _ hx _ hy ↦
      hf.injOn ((S.mem_sort (· ≤ ·)).mp hx) ((S.mem_sort (· ≤ ·)).mp hy))
    (fun _ ↦ by simp only [Finset.mem_image, List.mem_reverse, List.mem_map, Finset.mem_sort])
    (List.pairwise_reverse.mpr <| List.pairwise_map.mpr <| (S.pairwise_sort (· ≤ ·)).imp_of_mem
      fun ha hb ↦ hf.antitoneOn ((S.mem_sort (· ≤ ·)).mp ha) ((S.mem_sort (· ≤ ·)).mp hb))

private lemma sort_image_univ_of_strictMono {n : ℕ} {v : Fin n → ℤ} (hv : StrictMono v) :
    (Finset.univ.image v).sort (· ≤ ·) = List.ofFn v :=
  sort_eq_of_nodup_pairwise (List.nodup_ofFn.mpr hv.injective)
    (fun _ ↦ by simp only [Finset.mem_image, Finset.mem_univ, true_and, List.mem_ofFn])
    (List.pairwise_ofFn.mpr fun _ _ hij ↦ hv.monotone hij.le)

private lemma sort_Icc_add_nat (x₀ : ℤ) (n : ℕ) :
    (Finset.Icc x₀ (x₀ + (n : ℤ))).sort (· ≤ ·) =
      (List.range (n + 1)).map (fun i : ℕ ↦ x₀ + (i : ℤ)) :=
  sort_eq_of_nodup_pairwise (List.nodup_range.map fun _ _ h ↦ by omega)
    (fun z ↦ by simp only [Finset.mem_Icc, List.mem_map, List.mem_range]; exact
      ⟨fun ⟨_, _⟩ ↦ ⟨(z - x₀).toNat, by omega, by omega⟩, fun ⟨_, _, h⟩ ↦ by subst h; omega⟩)
    (List.pairwise_map.mpr <| List.pairwise_lt_range.imp fun _ ↦ by omega)

private lemma frobenius_pair_decomp {P : ℕ → Prop}
    (hadd : ∀ {m n}, P m → P n → P (m + n)) (hmul : ∀ {m k}, P m → 0 < k → P (k * m))
    {a b N : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b)
    (hPa : P a) (hPb : P b) (hN_pos : 0 < N) (hN : (a - 1) * (b - 1) ≤ N) : P N := by
  have hgcd : ({a, b} : Finset ℕ).gcd id = 1 := by
    simpa [Finset.gcd_insert, Finset.gcd_singleton, gcd_eq_nat_gcd] using hcop.gcd_eq_one
  obtain ⟨c, hsum⟩ := Nat.exists_sum_mul_of_ge_frobeniusConductor_of_gcd_eq_one hgcd
    (Nat.frobeniusConductor_pair ha hb hcop ▸ hN)
  by_cases hab : a = b
  · subst hab; have ha1 : a = 1 := Nat.eq_one_of_dvd_one (by simpa using hcop)
    subst ha1; rw [Finset.pair_eq_singleton, Finset.sum_singleton] at hsum
    exact hsum ▸ hmul hPa (by omega)
  · rw [Finset.sum_pair hab] at hsum; rw [← hsum]
    rcases eq_or_ne (c a) 0 with hca | hca <;> rcases eq_or_ne (c b) 0 with hcb | hcb
    · simp [hca, hcb] at hsum; omega
    · rw [hca, zero_mul, zero_add]; exact hmul hPb (Nat.pos_of_ne_zero hcb)
    · rw [hcb, zero_mul, add_zero]; exact hmul hPa (Nat.pos_of_ne_zero hca)
    · exact hadd (hmul hPa (Nat.pos_of_ne_zero hca)) (hmul hPb (Nat.pos_of_ne_zero hcb))

private lemma Icc_sub_one_eq_Ico (N : ℕ) : Finset.Icc 0 ((N : ℤ) - 1) = Finset.Ico 0 (N : ℤ) := by
  ext z; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega

private lemma Ico_disj_union_shift (a b : ℕ) :
    Disjoint (Finset.Ico 0 (a : ℤ)) ((Finset.Ico 0 (b : ℤ)).image (· + (a : ℤ))) ∧
      Finset.Ico 0 (a : ℤ) ∪ (Finset.Ico 0 (b : ℤ)).image (· + (a : ℤ)) =
        Finset.Ico 0 ((a + b : ℕ) : ℤ) := by
  refine ⟨Finset.disjoint_left.mpr fun z h₁ h₂ ↦ ?_, ?_⟩
  · rcases Finset.mem_image.mp h₂ with ⟨w, hw, rfl⟩; rw [Finset.mem_Ico] at h₁ hw; omega
  · ext z; simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_image, Nat.cast_add]
    refine ⟨fun h ↦ h.elim (fun _ ↦ by omega) (fun ⟨_, _, _⟩ ↦ by omega), fun ⟨h1, _⟩ ↦ ?_⟩
    exact if hlt : z < a then Or.inl ⟨h1, hlt⟩ else Or.inr ⟨z - a, ⟨by omega, by omega⟩, by omega⟩

private lemma mod_split_Ico {g a r M : ℕ} (hg : 0 < g) (hr : r < g) (hM : M = g * a + r) :
    ((Finset.range g : Finset ℕ) : Set ℕ).PairwiseDisjoint (fun i ↦
      (if i < r then Finset.Ico 0 ((a + 1 : ℕ) : ℤ) else Finset.Ico 0 (a : ℤ)).image
        (fun x ↦ (g : ℤ) * x + (i : ℤ))) ∧
    (Finset.range g).biUnion (fun i ↦
      (if i < r then Finset.Ico 0 ((a + 1 : ℕ) : ℤ) else Finset.Ico 0 (a : ℤ)).image
        (fun x ↦ (g : ℤ) * x + (i : ℤ))) = Finset.Ico 0 (M : ℤ) := by
  have : (M : ℤ) = (g : ℤ) * (a : ℤ) + (r : ℤ) := by exact_mod_cast hM
  let B (i : ℕ) : Finset ℤ := (if i < r then Finset.Ico 0 ((a + 1 : ℕ) : ℤ)
    else Finset.Ico 0 (a : ℤ)).image (fun x ↦ (g : ℤ) * x + (i : ℤ))
  refine ⟨fun i hi j hj _ ↦ ?_, ?_⟩
  · rw [Finset.mem_coe, Finset.mem_range] at hi hj; rw [Function.onFun, Finset.disjoint_left]
    intro z hzi hzj
    have hmod : ∀ k < g, z ∈ B k → z % (g : ℤ) = (k : ℤ) := fun k hk hzk ↦ by
      rcases Finset.mem_image.mp hzk with ⟨x, _, rfl⟩
      rw [Int.add_emod, Int.mul_emod_right, zero_add, Int.emod_emod,
        Int.emod_eq_of_lt (by omega) (by omega)]
    have := hmod i hi hzi; have := hmod j hj hzj; omega
  · ext z; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_Ico]
    refine ⟨fun ⟨i, hi, hzi⟩ ↦ ?_, fun ⟨_, _⟩ ↦ ?_⟩
    · rcases Finset.mem_image.mp hzi with ⟨x, hx, rfl⟩
      split_ifs at hx with hir <;> rw [Finset.mem_Ico] at hx <;> push_cast at hx
      · have : (g : ℤ) * x ≤ (g : ℤ) * (a : ℤ) := by nlinarith
        exact ⟨by nlinarith, by omega⟩
      · have : (g : ℤ) * x ≤ (g : ℤ) * ((a : ℤ) - 1) := by nlinarith
        have : (g : ℤ) * ((a : ℤ) - 1) + (i : ℤ) ≤ (g : ℤ) * (a : ℤ) - 1 := by nlinarith
        exact ⟨by nlinarith, by omega⟩
    · let q : ℤ := z / (g : ℤ); let i : ℕ := (z % (g : ℤ)).toNat
      have hi_nn : 0 ≤ z % (g : ℤ) := Int.emod_nonneg z (by omega)
      have hi_lt : i < g := by have := Int.emod_lt_of_pos z (by omega : 0 < (g : ℤ)); omega
      have hz_eq : (g : ℤ) * q + (i : ℤ) = z := by
        have hdiv := Int.mul_ediv_add_emod z (g : ℤ)
        change (g : ℤ) * q + z % (g : ℤ) = z at hdiv; omega
      refine ⟨i, hi_lt, Finset.mem_image.mpr ⟨q, ?_, hz_eq⟩⟩
      split_ifs with hir
      · have hq_lt := lt_of_mul_lt_mul_left (by nlinarith : (g : ℤ) * q < (g : ℤ) * ((a : ℤ) + 1))
          (by omega : (0 : ℤ) ≤ g)
        exact Finset.mem_Ico.mpr ⟨by nlinarith, by push_cast; exact hq_lt⟩
      · have hq_lt := lt_of_mul_lt_mul_left (by nlinarith : (g : ℤ) * q < (g : ℤ) * (a : ℤ))
          (by omega : (0 : ℤ) ≤ g)
        exact Finset.mem_Ico.mpr ⟨by nlinarith, hq_lt⟩

private lemma range_succ_map_add {α : Type*} (n : ℕ) (x : ℤ) (g : ℤ → α) :
    (List.range (n + 1)).map (fun i : ℕ ↦ g (x + (i : ℤ))) =
      g x :: (List.range n).map (fun i : ℕ ↦ g (x + 1 + (i : ℤ))) := by
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]; congr 1
  · simp
  · exact List.map_congr_left fun i _ ↦ by simp only [Function.comp_def]; congr 1; push_cast; ring

end Helpers

/-! ### 1D gap sets and tile characterization -/

section GapSets1D

/-- The multiset of consecutive differences `b - a` along `L : List ℤ`. -/
def consecutiveGaps (L : List ℤ) : Multiset ℤ :=
  Multiset.ofList (L.zipWith (fun a b ↦ b - a) L.tail)

/-- Definitional unfolding of `PaperLib.Combinatorics.GapTiling.consecutiveGaps`. -/
theorem consecutiveGaps_def (L : List ℤ) :
    consecutiveGaps L = Multiset.ofList (L.zipWith (fun a b ↦ b - a) L.tail) := by rfl

/-- The empty list has no consecutive gaps. -/
@[simp, grind =] theorem consecutiveGaps_nil : consecutiveGaps [] = 0 := by rfl

/-- A singleton list has no consecutive gaps. -/
@[simp, grind =] theorem consecutiveGaps_singleton (x : ℤ) : consecutiveGaps [x] = 0 := by rfl

/-- Unfolding `consecutiveGaps` on a list of length at least two. -/
@[simp] theorem consecutiveGaps_cons_cons (a b : ℤ) (L : List ℤ) :
    consecutiveGaps (a :: b :: L) = (b - a) ::ₘ consecutiveGaps (b :: L) := by rfl

/-- The cardinality of `consecutiveGaps L` is `L.length - 1`. -/
@[simp] theorem card_consecutiveGaps (L : List ℤ) : (consecutiveGaps L).card = L.length - 1 :=
  card_consecutiveDiffs L

/-- Left translation preserves `consecutiveGaps`. -/
theorem consecutiveGaps_map_add_left (c : ℤ) (L : List ℤ) :
    consecutiveGaps (L.map (c + ·)) = consecutiveGaps L := by
  change consecutiveDiffs (L.map (c + ·)) = consecutiveDiffs L
  rw [consecutiveDiffs_map (c + ·) id (fun a b ↦ by simp only [id_eq]; ring) L, Multiset.map_id]

/-- Right translation preserves `consecutiveGaps`. -/
theorem consecutiveGaps_map_add_right (c : ℤ) (L : List ℤ) :
    consecutiveGaps (L.map (· + c)) = consecutiveGaps L := by
  change consecutiveDiffs (L.map (· + c)) = consecutiveDiffs L
  rw [consecutiveDiffs_map (· + c) id (fun a b ↦ by simp only [id_eq]; ring) L, Multiset.map_id]

/-- Scaling a list by `g : ℤ` scales `consecutiveGaps` by `g`. -/
theorem consecutiveGaps_map_mul (g : ℤ) (L : List ℤ) :
    consecutiveGaps (L.map (g * ·)) = (consecutiveGaps L).map (g * ·) :=
  consecutiveDiffs_map (g * ·) (g * ·) (fun a b ↦ by ring) L

/-- Reflecting a list via `c - ·` and reversing preserves `consecutiveGaps`. -/
theorem consecutiveGaps_reverse_sub (c : ℤ) (L : List ℤ) :
    consecutiveGaps ((L.map (c - ·)).reverse) = consecutiveGaps L :=
  consecutiveDiffs_reverse_sub c L

/-- Explicit `Fin`-indexed form of `consecutiveGaps` on `List.ofFn v`. -/
theorem consecutiveGaps_ofFn {n : ℕ} (v : Fin (n + 1) → ℤ) :
    consecutiveGaps (List.ofFn v) =
      Multiset.ofList (List.ofFn fun i : Fin n ↦ v i.succ - v i.castSucc) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsub : List.ofFn (fun i : Fin (n + 1) ↦ v i.succ) =
        v 1 :: List.ofFn (fun i : Fin n ↦ v i.succ.succ) := by rw [List.ofFn_succ]; rfl
    have hrhs : List.ofFn (fun i : Fin (n + 1) ↦ v i.succ - v i.castSucc) =
        (v 1 - v 0) :: List.ofFn (fun i : Fin n ↦ v i.succ.succ - v i.succ.castSucc) := by
      rw [List.ofFn_succ]; rfl
    rw [List.ofFn_succ, hsub, consecutiveGaps_cons_cons, hrhs]
    have ih' := ih (fun i : Fin (n + 1) ↦ v i.succ); rw [hsub] at ih'
    change (v 1 - v 0) ::ₘ consecutiveGaps (v 1 :: List.ofFn fun i : Fin n ↦ v i.succ.succ) =
      (v 1 - v 0) ::ₘ Multiset.ofList
        (List.ofFn fun i : Fin n ↦ v i.succ.succ - v i.succ.castSucc)
    rw [ih']; congr 2

/-- A nonempty `S : Finset ℤ` is a tile of gap set `T` if its sorted gaps equal `T`. -/
def IsTileOfGapSet (T : Multiset ℕ) (S : Finset ℤ) : Prop :=
  S.Nonempty ∧ consecutiveGaps (S.sort (· ≤ ·)) = T.map Int.ofNat

/-- Definitional unfolding of `PaperLib.Combinatorics.GapTiling.IsTileOfGapSet`. -/
theorem isTileOfGapSet_def (T : Multiset ℕ) (S : Finset ℤ) :
    IsTileOfGapSet T S =
      (S.Nonempty ∧ consecutiveGaps (S.sort (· ≤ ·)) = T.map Int.ofNat) := by rfl

/-- Characterization of `PaperLib.Combinatorics.GapTiling.IsTileOfGapSet`. -/
@[simp, grind =] theorem isTileOfGapSet_iff {T : Multiset ℕ} {S : Finset ℤ} :
    IsTileOfGapSet T S ↔
      S.Nonempty ∧ consecutiveGaps (S.sort (· ≤ ·)) = T.map Int.ofNat := Iff.rfl

/-- Every gap-set tile is nonempty. -/
theorem IsTileOfGapSet.nonempty {T : Multiset ℕ} {S : Finset ℤ} (h : IsTileOfGapSet T S) :
    S.Nonempty := h.1

/-- A tile realizing gap set `T` has cardinality `T.card + 1`. -/
theorem IsTileOfGapSet.card_eq {T : Multiset ℕ} {S : Finset ℤ} (h : IsTileOfGapSet T S) :
    S.card = T.card + 1 := by
  have hpos := Finset.card_pos.mpr h.1
  have hcard := congrArg Multiset.card h.2
  rw [card_consecutiveGaps, Finset.length_sort, Multiset.card_map] at hcard; omega

private lemma mem_consecutiveGaps_pos_of_pairwise_lt :
    ∀ {L : List ℤ}, L.Pairwise (· < ·) → ∀ {d : ℤ}, d ∈ consecutiveGaps L → 0 < d
  | [], _, _, hd => by simp at hd | [_], _, _, hd => by simp at hd
  | a :: b :: _, hL, _, hd => by
    rw [consecutiveGaps_cons_cons, Multiset.mem_cons] at hd; rw [List.pairwise_cons] at hL
    rcases hd with rfl | hd'
    · have : a < b := hL.1 b List.mem_cons_self; omega
    · exact mem_consecutiveGaps_pos_of_pairwise_lt hL.2 hd'

/-- Every gap in a realizable gap set is strictly positive. -/
theorem IsTileOfGapSet.pos_of_mem {T : Multiset ℕ} {S : Finset ℤ}
    (h : IsTileOfGapSet T S) : ∀ d ∈ T, 0 < d := fun d hd ↦ by
  have hpos := mem_consecutiveGaps_pos_of_pairwise_lt (S.sortedLT_sort).pairwise
    (h.2 ▸ Multiset.mem_map.mpr ⟨d, hd, rfl⟩)
  change (0 : ℤ) < (d : ℤ) at hpos; omega

/-- `IsTileOfGapSet T S` iff `S` is the image of a `StrictMono` `Fin (T.card + 1) → ℤ`
enumeration with gap multiset `T`. -/
theorem isTileOfGapSet_iff_exists_strictMono {T : Multiset ℕ} {S : Finset ℤ} :
    IsTileOfGapSet T S ↔
      ∃ v : Fin (T.card + 1) → ℤ, StrictMono v ∧ S = Finset.univ.image v ∧
        Multiset.ofList (List.ofFn fun i : Fin T.card ↦ v i.succ - v i.castSucc) =
          T.map Int.ofNat := by
  constructor
  · intro h
    let e := S.orderEmbOfFin h.card_eq
    have hlist : List.ofFn e = S.sort (· ≤ ·) := by
      rw [List.ofFn_eq_map]; exact S.listMap_orderEmbOfFin_finRange h.card_eq
    exact ⟨e, e.strictMono, (S.image_orderEmbOfFin_univ h.card_eq).symm,
      by rw [← consecutiveGaps_ofFn, hlist]; exact h.2⟩
  · rintro ⟨v, hv, rfl, hg⟩
    exact ⟨⟨v 0, Finset.mem_image_of_mem v (Finset.mem_univ 0)⟩,
      by rw [sort_image_univ_of_strictMono hv, consecutiveGaps_ofFn]; exact hg⟩

/-- Left translation `c + ·` preserves `IsTileOfGapSet`. -/
theorem isTileOfGapSet_image_add_left (T : Multiset ℕ) (S : Finset ℤ) (c : ℤ) :
    IsTileOfGapSet T (S.image (c + ·)) ↔ IsTileOfGapSet T S := by
  have hs : StrictMonoOn (c + ·) (S : Set ℤ) := fun _ _ _ _ h ↦ by dsimp only; omega
  simp only [isTileOfGapSet_iff, Finset.image_nonempty,
    sort_image_of_strictMonoOn hs, consecutiveGaps_map_add_left]

/-- Right translation `· + c` preserves `IsTileOfGapSet`. -/
theorem isTileOfGapSet_image_add_right (T : Multiset ℕ) (S : Finset ℤ) (c : ℤ) :
    IsTileOfGapSet T (S.image (· + c)) ↔ IsTileOfGapSet T S := by
  have hs : StrictMonoOn (· + c) (S : Set ℤ) := fun _ _ _ _ h ↦ by dsimp only; omega
  simp only [isTileOfGapSet_iff, Finset.image_nonempty,
    sort_image_of_strictMonoOn hs, consecutiveGaps_map_add_right]

/-- Reflection `c - ·` preserves `IsTileOfGapSet`. -/
theorem isTileOfGapSet_image_sub (T : Multiset ℕ) (S : Finset ℤ) (c : ℤ) :
    IsTileOfGapSet T (S.image (c - ·)) ↔ IsTileOfGapSet T S := by
  have ha : StrictAntiOn (c - ·) (S : Set ℤ) := fun _ _ _ _ h ↦ by dsimp only; omega
  simp only [isTileOfGapSet_iff, Finset.image_nonempty,
    sort_image_of_strictAntiOn ha, consecutiveGaps_reverse_sub]

/-- Scaling by `g > 0` scales the realized gap set by `g`. -/
theorem isTileOfGapSet_image_mul {T : Multiset ℕ} {S : Finset ℤ} {g : ℕ} (hg : 0 < g) :
    IsTileOfGapSet (T.map (g * ·)) (S.image ((g : ℤ) * ·)) ↔ IsTileOfGapSet T S := by
  have hs : StrictMonoOn (fun x : ℤ ↦ (g : ℤ) * x) (S : Set ℤ) := fun _ _ _ _ h ↦ by nlinarith
  have hi : Function.Injective (fun x : ℤ ↦ (g : ℤ) * x) := fun _ _ h ↦ by nlinarith
  simp only [isTileOfGapSet_iff, Finset.image_nonempty,
    sort_image_of_strictMonoOn hs, consecutiveGaps_map_mul]
  have hm : (T.map (g * ·)).map Int.ofNat = (T.map Int.ofNat).map ((g : ℤ) * ·) := by
    rw [Multiset.map_map, Multiset.map_map]
    exact Multiset.map_congr rfl fun d _ ↦ by simp [Int.ofNat_eq_natCast, Nat.cast_mul]
  rw [hm, (Multiset.map_injective hi).eq_iff]

/-- A finite set `S` realizes the empty gap set `0` iff `S` is a singleton. -/
theorem isTileOfGapSet_singleton {S : Finset ℤ} : IsTileOfGapSet 0 S ↔ ∃ x : ℤ, S = {x} := by
  rw [← Finset.card_eq_one]
  exact ⟨fun h ↦ by simpa using h.card_eq, fun hc ↦ by
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hc; simp⟩

/-- Concrete positive witness: `{0, 2, 5}` is a tile of gap set `{2, 3}`. -/
theorem isTileOfGapSet_zero_two_five :
    IsTileOfGapSet ({2, 3} : Multiset ℕ) ({0, 2, 5} : Finset ℤ) := by
  rw [isTileOfGapSet_iff_exists_strictMono]
  let v : Fin 3 → ℤ := fun i ↦ if i.1 = 0 then 0 else if i.1 = 1 then 2 else 5
  exact ⟨v, Fin.strictMono_iff_lt_succ.mpr (fun k ↦ by fin_cases k <;> decide),
    by decide, by decide⟩

/-- Concrete negative witness: `{0, 2, 4}` is not a tile of gap set `{2, 3}`. -/
theorem not_isTileOfGapSet_zero_two_four :
    ¬ IsTileOfGapSet ({2, 3} : Multiset ℕ) ({0, 2, 4} : Finset ℤ) := by
  intro h
  have hsort : ({0, 2, 4} : Finset ℤ).sort (· ≤ ·) = [0, 2, 4] :=
    sort_eq_of_nodup_pairwise (by decide) (fun _ ↦ by simp) (by decide)
  have h3 : (3 : ℤ) ∈ ({2, 3} : Multiset ℕ).map Int.ofNat := by simp
  rw [← h.2, hsort] at h3; simp at h3

end GapSets1D

/-! ### 1D interval and `ℤ` tilings -/

section Tilings1D

/-- A gap set `T` tiles `[a, b]` if `a ≤ b` and `Finset.Icc a b` partitions into `T`-tiles. -/
def TilesInterval (T : Multiset ℕ) (a b : ℤ) : Prop :=
  a ≤ b ∧ ∃ P : Finpartition (Finset.Icc a b), ∀ S ∈ P.parts, IsTileOfGapSet T S

/-- Definitional unfolding of `PaperLib.Combinatorics.GapTiling.TilesInterval`. -/
theorem tilesInterval_def (T : Multiset ℕ) (a b : ℤ) :
    TilesInterval T a b =
      (a ≤ b ∧ ∃ P : Finpartition (Finset.Icc a b), ∀ S ∈ P.parts, IsTileOfGapSet T S) := by rfl

/-- Characterization of `PaperLib.Combinatorics.GapTiling.TilesInterval`. -/
@[grind =] theorem tilesInterval_iff {T : Multiset ℕ} {a b : ℤ} :
    TilesInterval T a b ↔
      a ≤ b ∧ ∃ P : Finpartition (Finset.Icc a b), ∀ S ∈ P.parts, IsTileOfGapSet T S := Iff.rfl

/-- A gap set `T` tiles some nonempty integer interval `[a, b]`. -/
def TilesSomeInterval (T : Multiset ℕ) : Prop := ∃ a b : ℤ, TilesInterval T a b

/-- Definitional unfolding of `PaperLib.Combinatorics.GapTiling.TilesSomeInterval`. -/
theorem tilesSomeInterval_def (T : Multiset ℕ) :
    TilesSomeInterval T = ∃ a b : ℤ, TilesInterval T a b := by rfl

/-- Characterization of `PaperLib.Combinatorics.GapTiling.TilesSomeInterval`. -/
@[grind =] theorem tilesSomeInterval_iff {T : Multiset ℕ} :
    TilesSomeInterval T ↔ ∃ a b : ℤ, TilesInterval T a b := Iff.rfl

/-- A gap set `T` tiles `[0, N - 1]` for positive `N : ℕ`. -/
def TilesRange (T : Multiset ℕ) (N : ℕ) : Prop :=
  0 < N ∧ TilesInterval T 0 ((N : ℤ) - 1)

/-- Definitional unfolding of `PaperLib.Combinatorics.GapTiling.TilesRange`. -/
theorem tilesRange_def (T : Multiset ℕ) (N : ℕ) :
    TilesRange T N = (0 < N ∧ TilesInterval T 0 ((N : ℤ) - 1)) := by rfl

/-- Characterization of `PaperLib.Combinatorics.GapTiling.TilesRange`. -/
@[simp, grind =] theorem tilesRange_iff {T : Multiset ℕ} {N : ℕ} :
    TilesRange T N ↔ 0 < N ∧ TilesInterval T 0 ((N : ℤ) - 1) := Iff.rfl

/-- A gap set `T` tiles `ℤ` via a pairwise-disjoint covering family of `T`-tiles. -/
def TilesInt (T : Multiset ℕ) : Prop :=
  ∃ P : Set (Finset ℤ), (∀ S ∈ P, IsTileOfGapSet T S) ∧
    P.PairwiseDisjoint (fun S ↦ (S : Set ℤ)) ∧ ⋃ S ∈ P, (S : Set ℤ) = Set.univ

/-- Definitional unfolding of `PaperLib.Combinatorics.GapTiling.TilesInt`. -/
theorem tilesInt_def (T : Multiset ℕ) :
    TilesInt T = (∃ P : Set (Finset ℤ), (∀ S ∈ P, IsTileOfGapSet T S) ∧
      P.PairwiseDisjoint (fun S ↦ (S : Set ℤ)) ∧ ⋃ S ∈ P, (S : Set ℤ) = Set.univ) := by rfl

/-- Characterization of `PaperLib.Combinatorics.GapTiling.TilesInt`. -/
@[grind =] theorem tilesInt_iff {T : Multiset ℕ} :
    TilesInt T ↔ ∃ P : Set (Finset ℤ), (∀ S ∈ P, IsTileOfGapSet T S) ∧
      P.PairwiseDisjoint (fun S ↦ (S : Set ℤ)) ∧ ⋃ S ∈ P, (S : Set ℤ) = Set.univ := Iff.rfl

private lemma tilesInterval_map {T : Multiset ℕ} {a b a' b' : ℤ} {f : ℤ → ℤ}
    (h : TilesInterval T a b) (ha'b' : a' ≤ b') (hinj : Set.InjOn f (Finset.Icc a b : Set ℤ))
    (himg : (Finset.Icc a b).image f = Finset.Icc a' b')
    (hf : ∀ S₀, IsTileOfGapSet T S₀ → IsTileOfGapSet T (S₀.image f)) : TilesInterval T a' b' := by
  rcases h with ⟨_, P, hP⟩
  refine ⟨ha'b', (mapFinpartition hinj P).copy himg, fun S hS ↦ ?_⟩
  rw [Finpartition.copy_parts] at hS; rcases Finset.mem_image.mp hS with ⟨S₀, hS₀, rfl⟩
  exact hf S₀ (hP S₀ hS₀)

/-- Translating an interval tiling by `c : ℤ` yields a tiling of `[a + c, b + c]`. -/
theorem TilesInterval.translate {T : Multiset ℕ} {a b : ℤ}
    (h : TilesInterval T a b) (c : ℤ) : TilesInterval T (a + c) (b + c) :=
  have hab := h.1
  tilesInterval_map h (by omega) (fun _ _ _ _ hxy ↦ add_right_cancel hxy)
    (by ext z; simp only [Finset.mem_image, Finset.mem_Icc]
        exact ⟨fun ⟨_, _, _⟩ ↦ by omega, fun _ ↦ ⟨z - c, by omega, by omega⟩⟩)
    fun S₀ hS₀ ↦ (isTileOfGapSet_image_add_right T S₀ c).mpr hS₀

/-- Reflecting an interval tiling via `c - ·` yields a tiling of `[c - b, c - a]`. -/
theorem TilesInterval.reflect_sub {T : Multiset ℕ} {a b : ℤ}
    (h : TilesInterval T a b) (c : ℤ) : TilesInterval T (c - b) (c - a) :=
  have hab := h.1
  tilesInterval_map h (by omega) (fun _ _ _ _ hxy ↦ sub_right_inj.mp hxy)
    (by ext z; simp only [Finset.mem_image, Finset.mem_Icc]
        exact ⟨fun ⟨_, _, _⟩ ↦ by omega, fun _ ↦ ⟨c - z, by omega, by omega⟩⟩)
    fun S₀ hS₀ ↦ (isTileOfGapSet_image_sub T S₀ c).mpr hS₀

/-- Reflecting an interval tiling about `0` yields a tiling of `[-b, -a]`. -/
theorem TilesInterval.reflect {T : Multiset ℕ} {a b : ℤ}
    (h : TilesInterval T a b) : TilesInterval T (-b) (-a) := by simpa using h.reflect_sub 0

/-- A gap set tiles some interval iff it tiles `[0, N - 1]` for some `N > 0`. -/
theorem tilesSomeInterval_iff_exists_tilesRange {T : Multiset ℕ} :
    TilesSomeInterval T ↔ ∃ N : ℕ, TilesRange T N := by
  refine ⟨fun ⟨a, b, h⟩ ↦ ?_, fun ⟨N, _, h⟩ ↦ ⟨0, (N : ℤ) - 1, h⟩⟩
  have hab : a ≤ b := h.1; let N : ℕ := (b - a + 1).toNat
  have hN_eq : (N : ℤ) - 1 = b + -a := by dsimp [N]; omega
  refine ⟨N, by dsimp [N]; omega, ?_⟩; simpa [add_neg_cancel, hN_eq] using h.translate (-a)

/-- Concatenating tilings of `[0, N₁ - 1]` and `[0, N₂ - 1]` tiles `[0, N₁ + N₂ - 1]`. -/
theorem TilesRange.add {T : Multiset ℕ} {N₁ N₂ : ℕ}
    (h₁ : TilesRange T N₁) (h₂ : TilesRange T N₂) : TilesRange T (N₁ + N₂) := by
  rcases h₁ with ⟨hN₁, _, P₁, hP₁⟩; rcases h₂.2.translate (N₁ : ℤ) with ⟨_, P₂, hP₂⟩
  have hI₂ : Finset.Icc (0 + (N₁ : ℤ)) (((N₂ : ℤ) - 1) + (N₁ : ℤ)) =
      (Finset.Ico 0 (N₂ : ℤ)).image (· + (N₁ : ℤ)) := by
    ext z; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_Ico]
    exact ⟨fun _ ↦ ⟨z - N₁, by omega, by omega⟩, fun ⟨_, _, _⟩ ↦ by omega⟩
  obtain ⟨hd, hu⟩ := Ico_disj_union_shift N₁ N₂
  refine ⟨by omega, by omega,
    (disjUnionFinpartition hd (P₁.copy (Icc_sub_one_eq_Ico N₁)) (P₂.copy hI₂)).copy
      (hu.trans (Icc_sub_one_eq_Ico (N₁ + N₂)).symm), fun S hS ↦ ?_⟩
  rw [Finpartition.copy_parts] at hS
  change S ∈ (P₁.copy (Icc_sub_one_eq_Ico N₁)).parts ∪ (P₂.copy hI₂).parts at hS
  rw [Finset.mem_union, Finpartition.copy_parts, Finpartition.copy_parts] at hS
  exact hS.elim (hP₁ S) (hP₂ S)

/-- Positive integer scaling of `TilesRange`. -/
theorem TilesRange.mul {T : Multiset ℕ} {N : ℕ} (h : TilesRange T N)
    {k : ℕ} (hk : 0 < k) : TilesRange T (k * N) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hne
    · simpa using h
    · rw [Nat.succ_mul]; exact (ih (Nat.pos_of_ne_zero hne)).add h

/-- Frobenius-pair threshold for 1D tilings. -/
theorem TilesRange.of_frobenius_pair {T : Multiset ℕ} {a b N : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b) (hta : TilesRange T a)
    (htb : TilesRange T b) (hN_pos : 0 < N) (hN : (a - 1) * (b - 1) ≤ N) : TilesRange T N :=
  frobenius_pair_decomp (P := TilesRange T) (fun h₁ h₂ ↦ h₁.add h₂)
    (fun h hk ↦ h.mul hk) ha hb hcop hta htb hN_pos hN

/-- Any gap set tiling an interval tiles `ℤ`. -/
theorem TilesSomeInterval.tilesInt {T : Multiset ℕ} (h : TilesSomeInterval T) : TilesInt T := by
  obtain ⟨N, hN_pos, _, P₀, hP₀⟩ := tilesSomeInterval_iff_exists_tilesRange.mp h
  let shift (k : ℤ) (S : Finset ℤ) : Finset ℤ := S.image (· + k * (N : ℤ))
  refine ⟨{ S | ∃ k : ℤ, ∃ S₀ ∈ P₀.parts, S = shift k S₀ }, ?_, ?_, ?_⟩
  · rintro S ⟨k, S₀, hS₀, rfl⟩
    exact (isTileOfGapSet_image_add_right T S₀ (k * (N : ℤ))).mpr (hP₀ S₀ hS₀)
  · rintro S₁ ⟨k₁, S₀₁, hS₀₁, rfl⟩ S₂ ⟨k₂, S₀₂, hS₀₂, rfl⟩ hne
    change Disjoint (shift k₁ S₀₁ : Set ℤ) (shift k₂ S₀₂ : Set ℤ)
    rw [Set.disjoint_left]; intro x hx₁ hx₂; rw [Finset.mem_coe, Finset.mem_image] at hx₁ hx₂
    rcases hx₁ with ⟨y₁, hy₁, rfl⟩; rcases hx₂ with ⟨y₂, hy₂, hxy⟩
    have := Finset.mem_Icc.mp (P₀.subset hS₀₁ hy₁); have := Finset.mem_Icc.mp (P₀.subset hS₀₂ hy₂)
    have hk_eq : k₁ = k₂ := by nlinarith
    subst hk_eq; have hy_eq : y₁ = y₂ := by omega
    subst hy_eq; exact hne (by rw [P₀.eq_of_mem_parts hS₀₁ hS₀₂ hy₁ hy₂])
  · ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true, exists_prop]
    have hr_nn : 0 ≤ x % (N : ℤ) := Int.emod_nonneg x (by omega)
    have hr_lt : x % (N : ℤ) < (N : ℤ) := Int.emod_lt_of_pos x (by omega)
    obtain ⟨S₀, hS₀, hrS₀⟩ := P₀.exists_mem (Finset.mem_Icc.mpr ⟨hr_nn, by omega⟩)
    refine ⟨shift (x / (N : ℤ)) S₀, ⟨x / (N : ℤ), S₀, hS₀, rfl⟩,
      Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨x % (N : ℤ), hrS₀, ?_⟩)⟩
    have hdiv := Int.mul_ediv_add_emod x (N : ℤ); linarith

private lemma tilesRange_mod_split_aux {T : Multiset ℕ} {g a r M : ℕ}
    (hg : 0 < g) (hr : r < g) (hM_pos : 0 < M) (hM : M = g * a + r)
    (h₁ : 0 < r → TilesRange T (a + 1)) (h₂ : 0 < a → TilesRange T a) :
    TilesRange (T.map (g * ·)) M := by
  obtain ⟨hdisj, hunion⟩ := mod_split_Ico hg hr hM
  let B (i : ℕ) : Finset ℤ :=
    (if i < r then Finset.Ico 0 ((a + 1 : ℕ) : ℤ) else Finset.Ico 0 (a : ℤ)).image
      (fun x ↦ (g : ℤ) * x + (i : ℤ))
  have hlift : ∀ (k i : ℕ), TilesRange T k → ∃ P : Finpartition ((Finset.Ico 0 (k : ℤ)).image
      (fun x ↦ (g : ℤ) * x + (i : ℤ))), ∀ S ∈ P.parts, IsTileOfGapSet (T.map (g * ·)) S :=
    fun k i ⟨_, _, P₀, hP₀⟩ ↦ by
      have hinj : Set.InjOn (fun x ↦ (g : ℤ) * x + (i : ℤ)) (Finset.Icc 0 ((k : ℤ) - 1) : Set ℤ) :=
        fun _ _ _ _ h ↦ by nlinarith
      refine ⟨(mapFinpartition hinj P₀).copy (by rw [Icc_sub_one_eq_Ico]), fun S hS ↦ ?_⟩
      rw [Finpartition.copy_parts] at hS; rcases Finset.mem_image.mp hS with ⟨S₀, hS₀, rfl⟩
      rw [show S₀.image (fun x ↦ (g : ℤ) * x + (i : ℤ)) =
        (S₀.image ((g : ℤ) * ·)).image (· + (i : ℤ)) by rw [Finset.image_image]; rfl,
        isTileOfGapSet_image_add_right, isTileOfGapSet_image_mul hg]; exact hP₀ S₀ hS₀
  have hP_of : ∀ i : ℕ, ∃ P : Finpartition (B i),
      ∀ S ∈ P.parts, IsTileOfGapSet (T.map (g * ·)) S := fun i ↦ by
    by_cases hir : i < r
    · obtain ⟨P₁, hP₁⟩ := hlift (a + 1) i (h₁ (by omega))
      exact ⟨P₁.copy (by simp [B, hir]),
        fun S hS ↦ hP₁ S (by rwa [Finpartition.copy_parts] at hS)⟩
    · by_cases ha0 : a = 0
      · exact ⟨(Finpartition.empty (Finset ℤ)).copy (by simp [B, hir, ha0]),
          fun _ hS ↦ by simp at hS⟩
      · obtain ⟨P₂, hP₂⟩ := hlift a i (h₂ (Nat.pos_of_ne_zero ha0))
        exact ⟨P₂.copy (by simp [B, hir]),
          fun S hS ↦ hP₂ S (by rwa [Finpartition.copy_parts] at hS)⟩
  let P := Finpartition.combine (I := Finset.range g) (fun i ↦ (hP_of i).choose)
    ((Finset.supIndep_iff_pairwiseDisjoint).mpr hdisj)
  refine ⟨hM_pos, by omega, P.copy (by rw [Finset.sup_eq_biUnion, hunion, Icc_sub_one_eq_Ico]),
    fun S hS ↦ ?_⟩
  rw [Finpartition.copy_parts] at hS
  rcases Finset.mem_biUnion.mp hS with ⟨i, -, hSi⟩; exact (hP_of i).choose_spec S hSi

/-- Scaling a range tiling by `g > 0` yields a range tiling for `T.map (g * ·)` on `g * N`. -/
theorem TilesRange.scale {T : Multiset ℕ} {N : ℕ} (h : TilesRange T N)
    {g : ℕ} (hg : 0 < g) : TilesRange (T.map (g * ·)) (g * N) :=
  tilesRange_mod_split_aux hg hg (Nat.mul_pos hg h.1) rfl
    (fun hr0 ↦ absurd rfl (ne_of_gt hr0)) (fun _ ↦ h)

/-- Scaling an interval-tiling gap set by `g > 0` preserves `TilesSomeInterval`. -/
theorem TilesSomeInterval.scale {T : Multiset ℕ} (h : TilesSomeInterval T)
    {g : ℕ} (hg : 0 < g) : TilesSomeInterval (T.map (g * ·)) := by
  obtain ⟨N, hN⟩ := tilesSomeInterval_iff_exists_tilesRange.mp h
  exact tilesSomeInterval_iff_exists_tilesRange.mpr ⟨g * N, hN.scale hg⟩

/-- Modular interval splitting: if `M = g * a + r` (`r < g`, `g > 0`) and `T` tiles both
`[0, a]` and `[0, a - 1]`, then `T.map (g * ·)` tiles `[0, M - 1]`. -/
theorem tilesRange_mod_split {T : Multiset ℕ} {g a r M : ℕ}
    (hg : 0 < g) (hr : r < g) (hM : M = g * a + r)
    (h₁ : TilesRange T (a + 1)) (h₂ : TilesRange T a) : TilesRange (T.map (g * ·)) M := by
  have := h₂.1; exact tilesRange_mod_split_aux hg hr (by nlinarith) hM (fun _ ↦ h₁) (fun _ ↦ h₂)

end Tilings1D

/-! ### 2D lattice paths and rectangular tilings -/

section LatticePaths2D

/-- The multiset of consecutive step vectors `b - a` along `L : List (ℤ × ℤ)`. -/
def consecutiveSteps (L : List (ℤ × ℤ)) : Multiset (ℤ × ℤ) :=
  Multiset.ofList (L.zipWith (fun a b ↦ b - a) L.tail)

/-- Definitional unfolding of `PaperLib.Combinatorics.GapTiling.consecutiveSteps`. -/
theorem consecutiveSteps_def (L : List (ℤ × ℤ)) :
    consecutiveSteps L = Multiset.ofList (L.zipWith (fun a b ↦ b - a) L.tail) := by rfl

/-- The empty list has no consecutive steps. -/
@[simp, grind =] theorem consecutiveSteps_nil : consecutiveSteps [] = 0 := by rfl

/-- A singleton list has no consecutive steps. -/
@[simp, grind =] theorem consecutiveSteps_singleton (p : ℤ × ℤ) : consecutiveSteps [p] = 0 := by rfl

/-- Unfolding `consecutiveSteps` on a list of length at least two. -/
@[simp] theorem consecutiveSteps_cons_cons (a b : ℤ × ℤ) (L : List (ℤ × ℤ)) :
    consecutiveSteps (a :: b :: L) = (b - a) ::ₘ consecutiveSteps (b :: L) := by rfl

/-- The cardinality of `consecutiveSteps L` is `L.length - 1`. -/
@[simp] theorem card_consecutiveSteps (L : List (ℤ × ℤ)) :
    (consecutiveSteps L).card = L.length - 1 := card_consecutiveDiffs L

/-- A nonempty lattice point list nondecreasing in both coordinates. -/
def IsMonotonePath (L : List (ℤ × ℤ)) : Prop :=
  L ≠ [] ∧ ∀ i (hi : i + 1 < L.length), L[i].1 ≤ L[i + 1].1 ∧ L[i].2 ≤ L[i + 1].2

/-- Definitional unfolding of `PaperLib.Combinatorics.GapTiling.IsMonotonePath`. -/
theorem isMonotonePath_def (L : List (ℤ × ℤ)) :
    IsMonotonePath L =
      (L ≠ [] ∧ ∀ i (hi : i + 1 < L.length), L[i].1 ≤ L[i + 1].1 ∧ L[i].2 ≤ L[i + 1].2) := by rfl

/-- Characterization of `PaperLib.Combinatorics.GapTiling.IsMonotonePath`. -/
@[grind =] theorem isMonotonePath_iff {L : List (ℤ × ℤ)} :
    IsMonotonePath L ↔
      L ≠ [] ∧ ∀ i (hi : i + 1 < L.length), L[i].1 ≤ L[i + 1].1 ∧ L[i].2 ≤ L[i + 1].2 := Iff.rfl

/-- A `Finset (ℤ × ℤ)` is a path of type `T` if it is the vertex set of a nodup monotone path
with `consecutiveSteps L = T`. -/
def IsPathOfType (T : Multiset (ℤ × ℤ)) (P : Finset (ℤ × ℤ)) : Prop :=
  ∃ L : List (ℤ × ℤ), IsMonotonePath L ∧ L.Nodup ∧ (∀ x, x ∈ L ↔ x ∈ P) ∧
    consecutiveSteps L = T

/-- Definitional unfolding of `PaperLib.Combinatorics.GapTiling.IsPathOfType`. -/
theorem isPathOfType_def (T : Multiset (ℤ × ℤ)) (P : Finset (ℤ × ℤ)) :
    IsPathOfType T P = (∃ L : List (ℤ × ℤ), IsMonotonePath L ∧ L.Nodup ∧
      (∀ x, x ∈ L ↔ x ∈ P) ∧ consecutiveSteps L = T) := by rfl

/-- Characterization of `PaperLib.Combinatorics.GapTiling.IsPathOfType`. -/
@[grind =] theorem isPathOfType_iff {T : Multiset (ℤ × ℤ)} {P : Finset (ℤ × ℤ)} :
    IsPathOfType T P ↔ ∃ L : List (ℤ × ℤ), IsMonotonePath L ∧ L.Nodup ∧
      (∀ x, x ∈ L ↔ x ∈ P) ∧ consecutiveSteps L = T := Iff.rfl

/-- Every path of step type `T` is nonempty. -/
theorem IsPathOfType.nonempty {T : Multiset (ℤ × ℤ)} {P : Finset (ℤ × ℤ)}
    (h : IsPathOfType T P) : P.Nonempty := by
  rcases h with ⟨L, hL, -, hmem, -⟩; exact ⟨L.head hL.1, (hmem _).mp (List.head_mem hL.1)⟩

/-- A path of step type `T` has cardinality `T.card + 1`. -/
theorem IsPathOfType.card_eq {T : Multiset (ℤ × ℤ)} {P : Finset (ℤ × ℤ)}
    (h : IsPathOfType T P) : P.card = T.card + 1 := by
  rcases h with ⟨L, hL, hnodup, hmem, rfl⟩
  have hpos : 0 < L.length := List.length_pos_iff.mpr hL.1
  rw [← show L.toFinset = P by ext x; simp [hmem], List.toFinset_card_of_nodup hnodup,
    card_consecutiveSteps]; omega

/-- Translating a path by `v : ℤ × ℤ` preserves `IsPathOfType T`. -/
theorem IsPathOfType.image_add {T : Multiset (ℤ × ℤ)} {P : Finset (ℤ × ℤ)}
    (h : IsPathOfType T P) (v : ℤ × ℤ) : IsPathOfType T (P.image (· + v)) := by
  rcases h with ⟨L, hL, hnodup, hmem, hsteps⟩
  refine ⟨L.map (· + v), ⟨by simp [hL.1], fun i hi ↦ ?_⟩,
    hnodup.map (fun _ _ h ↦ add_right_cancel h),
    fun _ ↦ by simp only [List.mem_map, Finset.mem_image, hmem], ?_⟩
  · simp only [List.length_map] at hi; have := hL.2 i hi
    simp only [List.getElem_map, Prod.fst_add, Prod.snd_add]; omega
  · change consecutiveDiffs (L.map (· + v)) = T
    rw [consecutiveDiffs_map (· + v) id (fun _ _ ↦ by ext <;> simp) L, Multiset.map_id]
    exact hsteps

/-- Reflecting a path via `c - ·` preserves `IsPathOfType T`. -/
theorem IsPathOfType.image_sub {T : Multiset (ℤ × ℤ)} {P : Finset (ℤ × ℤ)}
    (h : IsPathOfType T P) (c : ℤ × ℤ) : IsPathOfType T (P.image (c - ·)) := by
  rcases h with ⟨L, hL, hnodup, hmem, hsteps⟩
  refine ⟨(L.map (c - ·)).reverse, ⟨by simp [hL.1], fun i hi ↦ ?_⟩,
    List.nodup_reverse.mpr (hnodup.map fun _ _ h ↦ sub_right_inj.mp h),
    fun _ ↦ by simp only [List.mem_reverse, List.mem_map, Finset.mem_image, hmem], ?_⟩
  · have hlen : ((L.map (c - ·)).reverse).length = L.length := by simp
    have hstep := hL.2 (L.length - 1 - (i + 1)) (by omega)
    simp only [List.getElem_reverse, List.getElem_map, List.length_map,
      show L.length - 1 - (i + 1) + 1 = L.length - 1 - i by omega,
      Prod.fst_sub, Prod.snd_sub] at hstep ⊢; omega
  · change consecutiveDiffs ((L.map (c - ·)).reverse) = T
    rw [consecutiveDiffs_reverse_sub]; exact hsteps

/-- Reflecting a path through the origin `- ·` preserves `IsPathOfType T`. -/
theorem IsPathOfType.image_reflect {T : Multiset (ℤ × ℤ)} {P : Finset (ℤ × ℤ)}
    (h : IsPathOfType T P) : IsPathOfType T (P.image (- ·)) :=
  (show P.image (- ·) = P.image ((0 : ℤ × ℤ) - ·) by ext x; simp) ▸ h.image_sub (0, 0)

/-- Affine `x`-rescaling `(x, y) ↦ (g * x + c, y)` (`0 < g`) scales horizontal steps by `g`. -/
theorem IsPathOfType.image_mul_add_x {T : Multiset (ℤ × ℤ)} {P : Finset (ℤ × ℤ)}
    (h : IsPathOfType T P) {g : ℕ} (hg : 0 < g) (c : ℤ) :
    IsPathOfType (T.map fun s ↦ ((g : ℤ) * s.1, s.2))
      (P.image fun p ↦ ((g : ℤ) * p.1 + c, p.2)) := by
  rcases h with ⟨L, hL, hnodup, hmem, hsteps⟩
  refine ⟨L.map (fun p ↦ ((g : ℤ) * p.1 + c, p.2)), ⟨by simp [hL.1], fun i hi ↦ ?_⟩,
    hnodup.map (fun _ _ h ↦ Prod.ext (by have := (Prod.mk.inj h).1; nlinarith) (Prod.mk.inj h).2),
    fun _ ↦ by simp only [List.mem_map, Finset.mem_image, hmem], ?_⟩
  · simp only [List.length_map] at hi; have := hL.2 i hi; simp only [List.getElem_map]
    exact ⟨by nlinarith, this.2⟩
  · change consecutiveDiffs (L.map _) = _
    rw [consecutiveDiffs_map (fun p : ℤ × ℤ ↦ ((g : ℤ) * p.1 + c, p.2))
      (fun s : ℤ × ℤ ↦ ((g : ℤ) * s.1, s.2)) (fun _ _ ↦ by ext <;> simp; ring) L, ← hsteps]
    rfl

private lemma consecutiveSteps_map_x_aux (f : ℤ → ℤ) :
    ∀ (L : List (ℤ × ℤ)) (hL : L ≠ []),
      (∀ s ∈ consecutiveSteps L, s = (1, 0) ∨ s.1 = 0) →
      let k := (consecutiveSteps L).count (1, 0)
      (∀ x : ℤ, x ∈ L.map Prod.fst ↔
        (L.head hL).1 ≤ x ∧ x ≤ (L.head hL).1 + (k : ℤ)) ∧
      consecutiveSteps (L.map fun p ↦ (f p.1, p.2)) =
        Multiset.ofList ((List.range k).map fun i : ℕ ↦
          (f ((L.head hL).1 + (i : ℤ) + 1) - f ((L.head hL).1 + (i : ℤ)), (0 : ℤ))) +
        (consecutiveSteps L).filter (fun s ↦ s.1 = 0)
  | [], hL, _ => absurd rfl hL | [_], _, _ => ⟨fun _ ↦ by simp; omega, by simp⟩
  | a :: b :: t, _, hstep => by
    obtain ⟨ih_mem, ih_steps⟩ := consecutiveSteps_map_x_aux f (b :: t) (List.cons_ne_nil b t)
      fun s hs ↦ hstep s (by rw [consecutiveSteps_cons_cons]; exact Multiset.mem_cons_of_mem hs)
    rcases hstep (b - a) (by rw [consecutiveSteps_cons_cons]; exact Multiset.mem_cons_self _ _) with
      h10 | hx0
    · have hbx : b.1 = a.1 + 1 := by have := congrArg Prod.fst h10; simp at this; omega
      have hby : b.2 = a.2 := by have := congrArg Prod.snd h10; simp at this; omega
      have hk : (consecutiveSteps (a :: b :: t)).count (1, 0) =
          (consecutiveSteps (b :: t)).count (1, 0) + 1 := by
        rw [consecutiveSteps_cons_cons, h10, Multiset.count_cons_self]
      refine ⟨fun x ↦ ?_, ?_⟩
      · have ih_m := ih_mem x; simp only [List.map_cons, List.mem_cons, List.head_cons, hbx] at ih_m
        simp only [List.map_cons, List.mem_cons, List.head_cons, hbx, hk]; rw [ih_m]; omega
      · rw [show (consecutiveSteps (a :: b :: t)).count (1, 0) =
          (consecutiveSteps (b :: t)).count (1, 0) + 1 from hk]
        simp only [List.map_cons, consecutiveSteps_cons_cons, List.head_cons] at ih_steps ⊢
        rw [ih_steps, hbx, hby, h10, Multiset.filter_cons_of_neg _ (by decide)]
        have hrange := range_succ_map_add ((consecutiveSteps (b :: t)).count (1, 0)) a.1
          (fun x ↦ (f (x + 1) - f x, (0 : ℤ)))
        have hsub_pt : (f (a.1 + 1), a.2) - (f a.1, a.2) = (f (a.1 + 1) - f a.1, (0 : ℤ)) := by
          ext <;> simp
        rw [hrange, hsub_pt, ← Multiset.cons_add]; rfl
    · have hbx : b.1 = a.1 := by simp at hx0; omega
      have hk : (consecutiveSteps (a :: b :: t)).count (1, 0) =
          (consecutiveSteps (b :: t)).count (1, 0) := by
        rw [consecutiveSteps_cons_cons, Multiset.count_cons_of_ne
          (fun h ↦ by rw [← h] at hx0; simp at hx0)]
      refine ⟨fun x ↦ ?_, ?_⟩
      · have ih_m := ih_mem x; simp only [List.map_cons, List.mem_cons, List.head_cons, hbx] at ih_m
        simp only [List.map_cons, List.mem_cons, List.head_cons, hbx, hk]; rw [ih_m]; omega
      · rw [show (consecutiveSteps (a :: b :: t)).count (1, 0) =
          (consecutiveSteps (b :: t)).count (1, 0) from hk]
        simp only [List.map_cons, consecutiveSteps_cons_cons, List.head_cons] at ih_steps ⊢
        rw [ih_steps, hbx, Multiset.filter_cons_of_pos (p := fun s : ℤ × ℤ ↦ s.1 = 0) _ hx0]
        have hsub_pt : (f a.1, b.2) - (f a.1, a.2) = b - a := by ext <;> simp [hbx]
        rw [hsub_pt, Multiset.add_cons]

/-- Monotone `x`-reindexing of a path whose horizontal steps are `(1, 0)`. -/
theorem IsPathOfType.image_map_x {n : ℕ} {V : Multiset (ℤ × ℤ)} {G : Multiset ℕ}
    {P : Finset (ℤ × ℤ)} {f : ℤ → ℤ}
    (h : IsPathOfType (Multiset.replicate n (1, 0) + V) P) (hV : ∀ s ∈ V, s.1 = 0)
    (hf : StrictMonoOn f (P.image Prod.fst : Set ℤ))
    (hG : IsTileOfGapSet G ((P.image Prod.fst).image f)) :
    IsPathOfType (G.map (fun d : ℕ ↦ ((d : ℤ), (0 : ℤ))) + V)
      (P.image fun p ↦ (f p.1, p.2)) := by
  rcases h with ⟨L, hL, hnodup, hmem, hsteps⟩
  have haux := consecutiveSteps_map_x_aux f L hL.1 fun s hs ↦ by
    rw [hsteps, Multiset.mem_add] at hs
    exact hs.elim (fun h1 ↦ Or.inl (Multiset.eq_of_mem_replicate h1)) (fun h2 ↦ Or.inr (hV s h2))
  have h10_notin : (1, 0) ∉ V := fun hm ↦ by have := hV (1, 0) hm; simp at this
  have hcount : (consecutiveSteps L).count (1, 0) = n := by
    rw [hsteps, Multiset.count_add, Multiset.count_replicate_self,
      Multiset.count_eq_zero.mpr h10_notin, add_zero]
  rw [hcount] at haux; let x₀ : ℤ := (L.head hL.1).1
  have hPx : P.image Prod.fst = Finset.Icc x₀ (x₀ + (n : ℤ)) := by
    ext x; simp only [Finset.mem_image, Finset.mem_Icc]; constructor
    · rintro ⟨p, hp, rfl⟩; exact (haux.1 p.1).mp (List.mem_map.mpr ⟨p, (hmem p).mpr hp, rfl⟩)
    · intro hx; obtain ⟨p, hpL, hpx⟩ := List.mem_map.mp ((haux.1 x).mpr hx)
      exact ⟨p, (hmem p).mp hpL, hpx⟩
  have hfilt : (consecutiveSteps L).filter (fun s ↦ s.1 = 0) = V := by
    rw [hsteps, Multiset.filter_add, Multiset.filter_eq_self.mpr hV]
    have hrep : (Multiset.replicate n ((1 : ℤ), (0 : ℤ))).filter (fun s ↦ s.1 = 0) = 0 := by
      rw [Multiset.filter_eq_nil]; intro s hs; rw [Multiset.eq_of_mem_replicate hs]; decide
    rw [hrep, zero_add]
  have hf_inj : Set.InjOn (fun p : ℤ × ℤ ↦ (f p.1, p.2)) (P : Set (ℤ × ℤ)) :=
    fun _ ha _ hb hab ↦ Prod.ext (hf.injOn (Finset.mem_image_of_mem Prod.fst ha)
      (Finset.mem_image_of_mem Prod.fst hb) (Prod.mk.inj hab).1) (Prod.mk.inj hab).2
  have hL_mono : IsMonotonePath (L.map fun p ↦ (f p.1, p.2)) := by
    refine ⟨by simp [hL.1], fun i hi ↦ ?_⟩
    simp only [List.length_map] at hi; have hstep := hL.2 i hi; simp only [List.getElem_map]
    exact ⟨hf.monotoneOn
      (Finset.mem_image_of_mem Prod.fst ((hmem _).mp (List.getElem_mem (by omega))))
      (Finset.mem_image_of_mem Prod.fst ((hmem _).mp (List.getElem_mem hi))) hstep.1, hstep.2⟩
  have hgaps : Multiset.ofList ((List.range n).map fun i : ℕ ↦
      f (x₀ + (i : ℤ) + 1) - f (x₀ + (i : ℤ))) = G.map Int.ofNat := by
    have hG2 := hG.2
    rw [hPx, sort_image_of_strictMonoOn (hPx ▸ hf), sort_Icc_add_nat x₀ n, List.map_map] at hG2
    have hfn : (List.range (n + 1)).map (fun i : ℕ ↦ f (x₀ + (i : ℤ))) =
        List.ofFn (fun i : Fin (n + 1) ↦ f (x₀ + (i : ℤ))) :=
      List.ext_getElem (by simp) fun i hi _ ↦ by
        rw [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    have hzip : consecutiveGaps ((List.range (n + 1)).map (fun i : ℕ ↦ f (x₀ + (i : ℤ)))) =
        Multiset.ofList ((List.range n).map fun i : ℕ ↦
          f (x₀ + (i : ℤ) + 1) - f (x₀ + (i : ℤ))) := by
      rw [hfn, consecutiveGaps_ofFn]; congr 1
      refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
      rw [List.getElem_ofFn, List.getElem_map, List.getElem_range]; simp; ring_nf
    exact hzip ▸ hG2
  refine ⟨L.map (fun p ↦ (f p.1, p.2)), hL_mono,
    hnodup.map_on (fun a ha b hb ↦ hf_inj ((hmem a).mp ha) ((hmem b).mp hb)),
    fun _ ↦ by simp only [List.mem_map, Finset.mem_image, hmem], ?_⟩
  rw [haux.2, hfilt]
  have hlhs : Multiset.ofList ((List.range n).map fun i : ℕ ↦
      (f (x₀ + (i : ℤ) + 1) - f (x₀ + (i : ℤ)), (0 : ℤ))) =
      (Multiset.ofList ((List.range n).map fun i : ℕ ↦
        f (x₀ + (i : ℤ) + 1) - f (x₀ + (i : ℤ)))).map (fun d : ℤ ↦ (d, (0 : ℤ))) := by
    rw [Multiset.map_coe, List.map_map]; rfl
  change Multiset.ofList ((List.range n).map fun i : ℕ ↦
    (f (x₀ + (i : ℤ) + 1) - f (x₀ + (i : ℤ)), (0 : ℤ))) + V = _
  rw [hlhs, hgaps, Multiset.map_map]; congr 1

/-- Origin-anchored `W × H` integer rectangle `[0, W) × [0, H)` in `ℤ × ℤ`. -/
def rectRegion (W H : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Ico (0 : ℤ) W ×ˢ Finset.Ico (0 : ℤ) H

/-- Definitional unfolding of `PaperLib.Combinatorics.GapTiling.rectRegion`. -/
theorem rectRegion_def (W H : ℕ) :
    rectRegion W H = Finset.Ico (0 : ℤ) W ×ˢ Finset.Ico (0 : ℤ) H := by rfl

/-- Membership characterization for `PaperLib.Combinatorics.GapTiling.rectRegion`. -/
@[simp, grind =] theorem mem_rectRegion {W H : ℕ} {p : ℤ × ℤ} :
    p ∈ rectRegion W H ↔ 0 ≤ p.1 ∧ p.1 < W ∧ 0 ≤ p.2 ∧ p.2 < H := by
  simp only [rectRegion_def, Finset.mem_product, Finset.mem_Ico, and_assoc]

/-- Cardinality of `rectRegion W H` is `W * H`. -/
@[simp] theorem card_rectRegion (W H : ℕ) : (rectRegion W H).card = W * H := by
  rw [rectRegion_def, Finset.card_product, Int.card_Ico, Int.card_Ico]
  simp only [sub_zero, Int.toNat_natCast]

/-- A lattice region `B` is tiled by paths of type `T` if it partitions into `T`-paths. -/
def TilesLatticeRegion (T : Multiset (ℤ × ℤ)) (B : Finset (ℤ × ℤ)) : Prop :=
  ∃ P : Finpartition B, ∀ part ∈ P.parts, IsPathOfType T part

/-- Definitional unfolding of `PaperLib.Combinatorics.GapTiling.TilesLatticeRegion`. -/
theorem tilesLatticeRegion_def (T : Multiset (ℤ × ℤ)) (B : Finset (ℤ × ℤ)) :
    TilesLatticeRegion T B =
      (∃ P : Finpartition B, ∀ part ∈ P.parts, IsPathOfType T part) := by rfl

/-- Characterization of `PaperLib.Combinatorics.GapTiling.TilesLatticeRegion`. -/
@[grind =] theorem tilesLatticeRegion_iff {T : Multiset (ℤ × ℤ)} {B : Finset (ℤ × ℤ)} :
    TilesLatticeRegion T B ↔ ∃ P : Finpartition B, ∀ part ∈ P.parts, IsPathOfType T part :=
  Iff.rfl

/-- A `W × H` rectangular region (`W, H > 0`) is tiled by paths of type `T`. -/
def TilesRect (T : Multiset (ℤ × ℤ)) (W H : ℕ) : Prop :=
  0 < W ∧ 0 < H ∧ TilesLatticeRegion T (rectRegion W H)

/-- Definitional unfolding of `PaperLib.Combinatorics.GapTiling.TilesRect`. -/
theorem tilesRect_def (T : Multiset (ℤ × ℤ)) (W H : ℕ) :
    TilesRect T W H = (0 < W ∧ 0 < H ∧ TilesLatticeRegion T (rectRegion W H)) := by rfl

/-- Characterization of `PaperLib.Combinatorics.GapTiling.TilesRect`. -/
@[grind =] theorem tilesRect_iff {T : Multiset (ℤ × ℤ)} {W H : ℕ} :
    TilesRect T W H ↔ 0 < W ∧ 0 < H ∧ TilesLatticeRegion T (rectRegion W H) := Iff.rfl

private lemma tilesRect_shift_union {T : Multiset (ℤ × ℤ)} {W₁ W₂ H₁ H₂ : ℕ}
    (P₁ : Finpartition (rectRegion W₁ H₁)) (hP₁ : ∀ p ∈ P₁.parts, IsPathOfType T p)
    (P₂ : Finpartition (rectRegion W₂ H₂)) (hP₂ : ∀ p ∈ P₂.parts, IsPathOfType T p)
    (v : ℤ × ℤ) (W H : ℕ)
    (hdisj : Disjoint (rectRegion W₁ H₁) ((rectRegion W₂ H₂).image (· + v)))
    (hunion : rectRegion W₁ H₁ ∪ (rectRegion W₂ H₂).image (· + v) = rectRegion W H) :
    TilesLatticeRegion T (rectRegion W H) := by
  have hinj : Set.InjOn (· + v) (rectRegion W₂ H₂ : Set (ℤ × ℤ)) :=
    fun _ _ _ _ h ↦ add_right_cancel h
  refine ⟨(disjUnionFinpartition hdisj P₁ (mapFinpartition hinj P₂)).copy hunion, fun part hp ↦ ?_⟩
  change part ∈ P₁.parts ∪ (mapFinpartition hinj P₂).parts at hp
  rcases Finset.mem_union.mp hp with hp₁ | hp₂
  · exact hP₁ part hp₁
  · rcases Finset.mem_image.mp hp₂ with ⟨part₀, hpart₀, rfl⟩; exact (hP₂ part₀ hpart₀).image_add v

/-- Horizontal gluing: if `T` tiles `W₁ × H` and `W₂ × H`, then `T` tiles `(W₁ + W₂) × H`. -/
theorem TilesRect.add_width {T : Multiset (ℤ × ℤ)} {W₁ W₂ H : ℕ}
    (h₁ : TilesRect T W₁ H) (h₂ : TilesRect T W₂ H) : TilesRect T (W₁ + W₂) H := by
  rcases h₁ with ⟨hW₁, hH, P₁, hP₁⟩; rcases h₂ with ⟨-, -, P₂, hP₂⟩
  obtain ⟨hd, hu⟩ := Ico_disj_union_shift W₁ W₂
  have himg : (rectRegion W₂ H).image (· + ((W₁ : ℤ), 0)) =
      ((Finset.Ico 0 (W₂ : ℤ)).image (· + (W₁ : ℤ))) ×ˢ Finset.Ico 0 (H : ℤ) := by
    have hfun : (fun p : ℤ × ℤ ↦ p + ((W₁ : ℤ), 0)) = Prod.map (· + (W₁ : ℤ)) id := by
      funext ⟨_, _⟩; simp
    rw [rectRegion_def, hfun, Finset.prodMap_image_product, Finset.image_id]
  have hdisj : Disjoint (rectRegion W₁ H) ((rectRegion W₂ H).image (· + ((W₁ : ℤ), 0))) := by
    rw [himg, rectRegion_def]; exact Finset.disjoint_product.mpr (Or.inl hd)
  have hunion : rectRegion W₁ H ∪ (rectRegion W₂ H).image (· + ((W₁ : ℤ), 0)) =
      rectRegion (W₁ + W₂) H := by
    rw [himg, rectRegion_def, rectRegion_def, ← Finset.union_product, hu]
  exact ⟨by omega, hH, tilesRect_shift_union P₁ hP₁ P₂ hP₂ ((W₁ : ℤ), 0) (W₁ + W₂) H hdisj hunion⟩

/-- Vertical gluing: if `T` tiles `W × H₁` and `W × H₂`, then `T` tiles `W × (H₁ + H₂)`. -/
theorem TilesRect.add_height {T : Multiset (ℤ × ℤ)} {W H₁ H₂ : ℕ}
    (h₁ : TilesRect T W H₁) (h₂ : TilesRect T W H₂) : TilesRect T W (H₁ + H₂) := by
  rcases h₁ with ⟨hW, hH₁, P₁, hP₁⟩; rcases h₂ with ⟨-, -, P₂, hP₂⟩
  obtain ⟨hd, hu⟩ := Ico_disj_union_shift H₁ H₂
  have himg : (rectRegion W H₂).image (· + (0, (H₁ : ℤ))) =
      Finset.Ico 0 (W : ℤ) ×ˢ ((Finset.Ico 0 (H₂ : ℤ)).image (· + (H₁ : ℤ))) := by
    have hfun : (fun p : ℤ × ℤ ↦ p + (0, (H₁ : ℤ))) = Prod.map id (· + (H₁ : ℤ)) := by
      funext ⟨_, _⟩; simp
    rw [rectRegion_def, hfun, Finset.prodMap_image_product, Finset.image_id]
  have hdisj : Disjoint (rectRegion W H₁) ((rectRegion W H₂).image (· + (0, (H₁ : ℤ)))) := by
    rw [himg, rectRegion_def]; exact Finset.disjoint_product.mpr (Or.inr hd)
  have hunion : rectRegion W H₁ ∪ (rectRegion W H₂).image (· + (0, (H₁ : ℤ))) =
      rectRegion W (H₁ + H₂) := by
    rw [himg, rectRegion_def, rectRegion_def, ← Finset.product_union, hu]
  exact ⟨hW, by omega, tilesRect_shift_union P₁ hP₁ P₂ hP₂ (0, (H₁ : ℤ)) W (H₁ + H₂) hdisj hunion⟩

/-- Positive horizontal scaling: if `T` tiles `W × H` and `0 < k`, then `T` tiles `(k * W) × H`. -/
theorem TilesRect.mul_width {T : Multiset (ℤ × ℤ)} {W H : ℕ}
    (h : TilesRect T W H) {k : ℕ} (hk : 0 < k) : TilesRect T (k * W) H := by
  induction k with | zero => omega | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hne; · simpa using h
    rw [Nat.succ_mul]; exact (ih (Nat.pos_of_ne_zero hne)).add_width h

/-- Positive vertical scaling: if `T` tiles `W × H` and `0 < k`, then `T` tiles `W × (k * H)`. -/
theorem TilesRect.mul_height {T : Multiset (ℤ × ℤ)} {W H : ℕ}
    (h : TilesRect T W H) {k : ℕ} (hk : 0 < k) : TilesRect T W (k * H) := by
  induction k with | zero => omega | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hne; · simpa using h
    rw [Nat.succ_mul]; exact (ih (Nat.pos_of_ne_zero hne)).add_height h

/-- Frobenius width extension. -/
theorem TilesRect.frobenius_width {T : Multiset (ℤ × ℤ)} {a b W H : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b)
    (hta : TilesRect T a H) (htb : TilesRect T b H)
    (hW_pos : 0 < W) (hW : (a - 1) * (b - 1) ≤ W) : TilesRect T W H :=
  frobenius_pair_decomp (P := fun w ↦ TilesRect T w H)
    (fun h₁ h₂ ↦ h₁.add_width h₂) (fun h hk ↦ h.mul_width hk) ha hb hcop hta htb hW_pos hW

private lemma map_strict_lt_of_steps_pos (φ : ℤ × ℤ → ℤ)
    (hneg : ∀ p q : ℤ × ℤ, φ (p - q) = φ p - φ q) :
    ∀ L : List (ℤ × ℤ), (∀ s ∈ consecutiveSteps L, 0 < φ s) →
      (L.map φ).Pairwise (· < ·) ∧ consecutiveGaps (L.map φ) = (consecutiveSteps L).map φ
  | [], _ => ⟨by simp, by simp⟩ | [_], _ => ⟨by simp, by simp⟩
  | a :: b :: L, hpos => by
    obtain ⟨ih_pw, ih_gaps⟩ := map_strict_lt_of_steps_pos φ hneg (b :: L) fun s hs ↦
      hpos s (by rw [consecutiveSteps_cons_cons]; exact Multiset.mem_cons_of_mem hs)
    have hba := hpos (b - a) (by rw [consecutiveSteps_cons_cons]; exact Multiset.mem_cons_self _ _)
    have hlt_ab : φ a < φ b := by have := hneg b a; omega
    refine ⟨?_, ?_⟩
    · rw [List.map_cons, List.pairwise_cons]; refine ⟨fun z hz ↦ ?_, ih_pw⟩
      rw [List.map_cons, List.mem_cons] at hz
      exact hz.elim (· ▸ hlt_ab) fun h ↦ hlt_ab.trans ((List.pairwise_cons.mp ih_pw).1 z h)
    · simp only [List.map_cons, consecutiveGaps_cons_cons, consecutiveSteps_cons_cons,
        Multiset.map_cons] at ih_gaps ⊢
      rw [ih_gaps, hneg b a]

/-- Linear flattening `(x, y) ↦ x + W * y` turns a rectangular path tiling into a 1D range
tiling of length `W * H` with gap set `Sx + Multiset.replicate ℓ W`. -/
theorem TilesRect.to_tilesRange {Sx : Multiset ℕ} {ℓ W H : ℕ}
    (h : TilesRect (Sx.map (fun d : ℕ ↦ ((d : ℤ), (0 : ℤ))) +
      Multiset.replicate ℓ ((0 : ℤ), (1 : ℤ))) W H) (hpos : ∀ d ∈ Sx, 0 < d) :
    TilesRange (Sx + Multiset.replicate ℓ W) (W * H) := by
  rcases h with ⟨hW, hH, P, hP⟩
  let φ : ℤ × ℤ → ℤ := fun p ↦ p.1 + (W : ℤ) * p.2
  have hinj : Set.InjOn φ (rectRegion W H : Set (ℤ × ℤ)) := fun a ha b hb hab ↦ by
    rw [Finset.mem_coe, mem_rectRegion] at ha hb
    have hmod := congrArg (· % (W : ℤ)) hab
    simp only [φ, Int.add_emod, Int.mul_emod_right, add_zero, Int.emod_emod] at hmod
    rw [Int.emod_eq_of_lt ha.1 ha.2.1, Int.emod_eq_of_lt hb.1 hb.2.1] at hmod
    exact Prod.ext hmod (by nlinarith)
  have himg : (rectRegion W H).image φ = Finset.Icc 0 (((W * H : ℕ) : ℤ) - 1) := by
    ext z; simp only [Finset.mem_image, mem_rectRegion, Finset.mem_Icc]
    refine ⟨?_, fun ⟨hz0, hzWH⟩ ↦ ?_⟩
    · rintro ⟨⟨px, py⟩, hp, rfl⟩
      have hlt : px + (W : ℤ) * py < (W : ℤ) * (H : ℤ) := by nlinarith
      push_cast; exact ⟨by dsimp [φ]; nlinarith, by dsimp [φ]; omega⟩
    · have hxW : z % (W : ℤ) < (W : ℤ) := Int.emod_lt_of_pos z (by omega)
      have hx0 : 0 ≤ z % (W : ℤ) := Int.emod_nonneg z (by omega)
      have hdiv := Int.mul_ediv_add_emod z (W : ℤ)
      have hz_eq : φ (z % (W : ℤ), z / (W : ℤ)) = z := by dsimp [φ]; linarith
      push_cast at hzWH
      have hy0 : 0 ≤ z / (W : ℤ) := Int.ediv_nonneg hz0 (by omega)
      have hyH : z / (W : ℤ) < (H : ℤ) := by nlinarith
      exact ⟨(z % (W : ℤ), z / (W : ℤ)), ⟨hx0, hxW, hy0, hyH⟩, hz_eq⟩
  refine ⟨Nat.mul_pos hW hH, by push_cast; nlinarith,
    (mapFinpartition hinj P).copy himg, fun S hS ↦ ?_⟩
  change S ∈ P.parts.image (Finset.image φ) at hS
  rcases Finset.mem_image.mp hS with ⟨part, hpart, rfl⟩
  rcases hP part hpart with ⟨L, -, -, hmem, hsteps⟩
  have hstep_pos : ∀ s ∈ consecutiveSteps L, 0 < φ s := fun s hs ↦ by
    rw [hsteps, Multiset.mem_add] at hs
    rcases hs with hsx | hsy
    · rcases Multiset.mem_map.mp hsx with ⟨d, hd, rfl⟩; have := hpos d hd; dsimp [φ]; omega
    · rw [Multiset.eq_of_mem_replicate hsy]; dsimp [φ]; omega
  obtain ⟨hpw, hgaps⟩ := map_strict_lt_of_steps_pos φ (fun p q ↦ by dsimp [φ]; ring) L hstep_pos
  have hsort : (part.image φ).sort (· ≤ ·) = L.map φ :=
    sort_eq_of_nodup_pairwise hpw.nodup
      (fun _ ↦ by simp only [Finset.mem_image, List.mem_map, hmem]) (hpw.imp fun hab ↦ hab.le)
  refine ⟨(hP part hpart).nonempty.image φ, ?_⟩
  rw [hsort, hgaps, hsteps, Multiset.map_add, Multiset.map_map, Multiset.map_replicate,
    Multiset.map_add, Multiset.map_replicate]
  change Multiset.map (fun d : ℕ ↦ φ ((d : ℤ), 0)) Sx + Multiset.replicate ℓ (φ (0, 1)) = _
  simp [φ, Int.ofNat_eq_natCast]

/-- Modular splitting of rectangular tilings. -/
theorem tilesRect_mod_split {T : Multiset (ℤ × ℤ)} {g a r M H : ℕ}
    (hg : 0 < g) (hr : r < g) (hM : M = g * a + r)
    (h₁ : TilesRect T (a + 1) H) (h₂ : TilesRect T a H) :
    TilesRect (T.map fun s ↦ ((g : ℤ) * s.1, s.2)) M H := by
  have ha_pos : 0 < a := h₂.1; have hH_pos : 0 < H := h₂.2.1; have hM_pos : 0 < M := by nlinarith
  obtain ⟨hdisj_x, hunion_x⟩ := mod_split_Ico hg hr hM
  let B (i : ℕ) : Finset (ℤ × ℤ) :=
    (if i < r then rectRegion (a + 1) H else rectRegion a H).image
      (fun p ↦ ((g : ℤ) * p.1 + (i : ℤ), p.2))
  have hB_prod : ∀ i, B i = ((if i < r then Finset.Ico 0 ((a + 1 : ℕ) : ℤ)
      else Finset.Ico 0 (a : ℤ)).image (fun x ↦ (g : ℤ) * x + (i : ℤ))) ×ˢ
      Finset.Ico (0 : ℤ) H := fun i ↦ by
    have hfun : (fun p : ℤ × ℤ ↦ ((g : ℤ) * p.1 + (i : ℤ), p.2)) =
        Prod.map (fun x ↦ (g : ℤ) * x + (i : ℤ)) id := by rfl
    simp only [B]; split_ifs <;>
      rw [rectRegion_def, hfun, Finset.prodMap_image_product, Finset.image_id]
  have hdisj : ((Finset.range g : Finset ℕ) : Set ℕ).PairwiseDisjoint B :=
    fun i hi j hj hij ↦ by
      dsimp only [Function.onFun]; rw [hB_prod i, hB_prod j]
      exact Finset.disjoint_product.mpr (Or.inl (hdisj_x hi hj hij))
  have hunion : (Finset.range g).biUnion B = rectRegion M H := by
    ext ⟨px, py⟩
    have hx := Finset.ext_iff.mp hunion_x px
    simp only [Finset.mem_biUnion, Finset.mem_range, mem_rectRegion, Finset.mem_product,
      Finset.mem_Ico, hB_prod] at hx ⊢
    exact ⟨fun ⟨i, hi, hpx, hpy⟩ ↦ ⟨(hx.mp ⟨i, hi, hpx⟩).1, (hx.mp ⟨i, hi, hpx⟩).2, hpy⟩,
      fun ⟨h0, hM', hy⟩ ↦ let ⟨i, hi, hpx⟩ := hx.mpr ⟨h0, hM'⟩; ⟨i, hi, hpx, hy⟩⟩
  have hlift : ∀ (k i : ℕ), TilesRect T k H → ∃ P : Finpartition ((rectRegion k H).image
      (fun p ↦ ((g : ℤ) * p.1 + (i : ℤ), p.2))),
      ∀ part ∈ P.parts, IsPathOfType (T.map fun s ↦ ((g : ℤ) * s.1, s.2)) part :=
    fun k i ⟨_, _, P₀, hP₀⟩ ↦ ⟨mapFinpartition
      (fun _ _ _ _ hab ↦ Prod.ext (by have := (Prod.mk.inj hab).1; nlinarith) (Prod.mk.inj hab).2)
      P₀, fun part hp ↦ by
        rcases Finset.mem_image.mp hp with ⟨p₀, hp₀, rfl⟩
        exact (hP₀ p₀ hp₀).image_mul_add_x hg (i : ℤ)⟩
  have hP_of : ∀ i : ℕ, ∃ P : Finpartition (B i),
      ∀ part ∈ P.parts, IsPathOfType (T.map fun s ↦ ((g : ℤ) * s.1, s.2)) part := fun i ↦ by
    by_cases hir : i < r
    · obtain ⟨P₁, hP₁⟩ := hlift (a + 1) i h₁
      exact ⟨P₁.copy (by simp [B, hir]), fun p hp ↦ hP₁ p (by rwa [Finpartition.copy_parts] at hp)⟩
    · obtain ⟨P₂, hP₂⟩ := hlift a i h₂
      exact ⟨P₂.copy (by simp [B, hir]), fun p hp ↦ hP₂ p (by rwa [Finpartition.copy_parts] at hp)⟩
  let P := Finpartition.combine (I := Finset.range g) (fun i ↦ (hP_of i).choose)
    ((Finset.supIndep_iff_pairwiseDisjoint).mpr hdisj)
  refine ⟨hM_pos, hH_pos, P.copy (by rw [Finset.sup_eq_biUnion, hunion]), fun part hp ↦ ?_⟩
  rw [Finpartition.copy_parts] at hp
  rcases Finset.mem_biUnion.mp hp with ⟨i, -, hpi⟩; exact (hP_of i).choose_spec part hpi

/-- Modular splitting of rectangular tilings followed by linear flattening onto `[0, M * H - 1]`. -/
theorem tilesRect_mod_split_to_tilesRange {Sx : Multiset ℕ} {ℓ g a r M H : ℕ}
    (hg : 0 < g) (hr : r < g) (hM : M = g * a + r) (hpos : ∀ d ∈ Sx, 0 < d)
    (h₁ : TilesRect (Sx.map (fun d : ℕ ↦ ((d : ℤ), (0 : ℤ))) +
      Multiset.replicate ℓ ((0 : ℤ), (1 : ℤ))) (a + 1) H)
    (h₂ : TilesRect (Sx.map (fun d : ℕ ↦ ((d : ℤ), (0 : ℤ))) +
      Multiset.replicate ℓ ((0 : ℤ), (1 : ℤ))) a H) :
    TilesRange (Sx.map (g * ·) + Multiset.replicate ℓ M) (M * H) := by
  have hsplit := tilesRect_mod_split hg hr hM h₁ h₂
  have htype : (Sx.map (fun d : ℕ ↦ ((d : ℤ), (0 : ℤ))) +
      Multiset.replicate ℓ ((0 : ℤ), (1 : ℤ))).map (fun s ↦ ((g : ℤ) * s.1, s.2)) =
      (Sx.map (g * ·)).map (fun d : ℕ ↦ ((d : ℤ), (0 : ℤ))) +
        Multiset.replicate ℓ ((0 : ℤ), (1 : ℤ)) := by
    rw [Multiset.map_add, Multiset.map_map, Multiset.map_map, Multiset.map_replicate]
    change Multiset.map (fun d : ℕ ↦ ((g : ℤ) * (d : ℤ), (0 : ℤ))) Sx + _ =
      Multiset.map (fun d : ℕ ↦ (((g * d : ℕ) : ℤ), (0 : ℤ))) Sx + _
    simp [Nat.cast_mul]
  rw [htype] at hsplit
  refine hsplit.to_tilesRange fun d hd ↦ ?_
  rcases Multiset.mem_map.mp hd with ⟨d₀, hd₀, rfl⟩; exact Nat.mul_pos hg (hpos d₀ hd₀)

end LatticePaths2D

/-! ### Non-vacuity and rectangular witnesses -/

section Witnesses

private lemma isMonotonePath_three {a b c : ℤ × ℤ}
    (h1 : a.1 ≤ b.1 ∧ a.2 ≤ b.2) (h2 : b.1 ≤ c.1 ∧ b.2 ≤ c.2) : IsMonotonePath [a, b, c] :=
  ⟨by simp, fun i hi ↦ match i with | 0 => h1 | 1 => h2 | _ + 2 => absurd hi (by simp)⟩

/-- Concrete 2D rectangular tiling witness: paths of step multiset `{(1, 0), (0, 1)}` tile
`rectRegion 3 2`. -/
theorem tilesRect_oneZero_zeroOne_three_two :
    TilesRect (Multiset.replicate 1 ((1 : ℤ), (0 : ℤ)) +
      Multiset.replicate 1 ((0 : ℤ), (1 : ℤ))) 3 2 := by
  let P₁ : Finset (ℤ × ℤ) := {(0, 0), (0, 1), (1, 1)}
  let P₂ : Finset (ℤ × ℤ) := {(1, 0), (2, 0), (2, 1)}
  let P : Finpartition (rectRegion 3 2) :=
    { parts := {P₁, P₂}
      supIndep := (Finset.supIndep_iff_pairwiseDisjoint).mpr fun A hA C hC hAC ↦ by
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hA hC
        rcases hA with rfl | rfl <;> rcases hC with rfl | rfl <;>
          first | exact absurd rfl hAC | decide
      sup_parts := by decide
      bot_notMem := by decide }
  refine ⟨by decide, by decide, P, fun part hp ↦ ?_⟩
  rcases Finset.mem_insert.mp hp with rfl | hp'
  · exact ⟨[(0, 0), (0, 1), (1, 1)], isMonotonePath_three (by decide) (by decide), by decide,
      fun _ ↦ by simp only [List.mem_cons, List.not_mem_nil, Finset.mem_insert,
        Finset.mem_singleton, P₁]; tauto, by decide⟩
  · rw [Finset.mem_singleton.mp hp']
    exact ⟨[(1, 0), (2, 0), (2, 1)], isMonotonePath_three (by decide) (by decide), by decide,
      fun _ ↦ by simp only [List.mem_cons, List.not_mem_nil, Finset.mem_insert,
        Finset.mem_singleton, P₂]; tauto, by decide⟩

/-- Concrete 1D tiling witness via `TilesRect.to_tilesRange`: `{1, 3}` tiles `[0, 5]`. -/
theorem tilesRange_one_three_six : TilesRange ({1, 3} : Multiset ℕ) 6 := by
  have hmap : ({1} : Multiset ℕ).map (fun d : ℕ ↦ ((d : ℤ), (0 : ℤ))) +
      Multiset.replicate 1 ((0 : ℤ), (1 : ℤ)) =
      Multiset.replicate 1 ((1 : ℤ), (0 : ℤ)) + Multiset.replicate 1 ((0 : ℤ), (1 : ℤ)) := by simp
  have htr := (hmap.symm ▸ tilesRect_oneZero_zeroOne_three_two).to_tilesRange (by simp)
  rwa [show ({1} : Multiset ℕ) + Multiset.replicate 1 3 = ({1, 3} : Multiset ℕ) by
    simp [Multiset.insert_eq_cons, Multiset.singleton_add],
    show (3 * 2 : ℕ) = 6 by decide] at htr

end Witnesses

end PaperLib.Combinatorics.GapTiling
