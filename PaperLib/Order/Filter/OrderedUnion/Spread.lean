module

public import PaperLib.Order.Filter.RapidUltrafilter
public import PaperLib.Order.Filter.OrderedUnion.Basic

import Mathlib.Data.Finset.Interval

/-!
# Spread Ultrafilters on $\mathbb{N}$ and Equivalence with $q$-Points

This module develops the *spread* property (`PaperLib.Ultrafilter.IsSpread`) for ultrafilters on
$\mathbb{N}$, the finite block-set selector property (`PaperLib.Ultrafilter.HasFinBlockSelector`),
and their relationship to `Ultrafilter.IsQPoint` (`PaperLib.Order.Filter.RapidUltrafilter`),
building on `PaperLib.Order.IsFinBlockSeq` from `PaperLib.Order.Filter.OrderedUnion.Basic`:

1. **Interval block sequences in $\mathbb{N}$**:
   `PaperLib.Order.IsIntervalBlockSeq` (adding interval convexity to
   `PaperLib.Order.IsFinBlockSeq`).
2. **Spread ultrafilters (`PaperLib.Ultrafilter.IsSpread`)**: every interval block sequence `I`
   admits an infinite set `X ∈ U` whose strictly increasing enumeration `x` has
   `I 0 < x n < I m < x (n+1)` for every `n` and some `m`.
3. **Three-way equivalence under `Ultrafilter.IsFree` and unconditional equivalence**:
   - `PaperLib.Ultrafilter.isSpread_tfae_of_isFree`: for a free ultrafilter `U`, `U.IsQPoint`,
     `HasFinBlockSelector U`, and `IsSpread U` are equivalent.
   - `PaperLib.Ultrafilter.isSpread_iff_isQPoint`: unconditionally, `IsSpread U ↔ U.IsQPoint`.
   - `PaperLib.Ultrafilter.hasFinBlockSelector_pure_zero_and_not_isSpread`: principal `pure 0`
     satisfies `HasFinBlockSelector` while failing `IsQPoint` and `IsSpread`, showing sharpness
     of the `U.IsFree` hypothesis in the three-way equivalence.
   - Positive CH witness `PaperLib.Ultrafilter.exists_isSpread_of_continuum_eq_aleph_one`.

## Main declarations

- `PaperLib.Order.IsIntervalBlockSeq`, `PaperLib.Ultrafilter.HasFinBlockSelector`,
  `PaperLib.Ultrafilter.IsSpread`.
- `PaperLib.Ultrafilter.isSpread_tfae_of_isFree`, `PaperLib.Ultrafilter.isSpread_iff_isQPoint`,
  `PaperLib.Ultrafilter.IsQPoint.isSpread`, `PaperLib.Ultrafilter.IsSelective.isSpread`.
- `PaperLib.Ultrafilter.hasFinBlockSelector_pure_zero_and_not_isSpread`,
  `PaperLib.Ultrafilter.not_isSpread_pure`,
  `PaperLib.Ultrafilter.exists_isSpread_of_continuum_eq_aleph_one`.
-/

public section

open Filter Set
open scoped Cardinal

namespace PaperLib.Order

/-- A sequence `I : ℕ → Finset ℕ` is an *interval block sequence* if it is a finite block
sequence and each `I n` is order-convex (`x ≤ y ≤ z` with `x, z ∈ I n` implies `y ∈ I n`). -/
@[expose] def IsIntervalBlockSeq (I : ℕ → Finset ℕ) : Prop :=
  IsFinBlockSeq I ∧ ∀ n x y z : ℕ, x ∈ I n → z ∈ I n → x ≤ y → y ≤ z → y ∈ I n

lemma isIntervalBlockSeq_def (I : ℕ → Finset ℕ) : IsIntervalBlockSeq I =
    (IsFinBlockSeq I ∧ ∀ n x y z : ℕ, x ∈ I n → z ∈ I n → x ≤ y → y ≤ z → y ∈ I n) := rfl

@[grind =]
lemma isIntervalBlockSeq_iff {I : ℕ → Finset ℕ} : IsIntervalBlockSeq I ↔
    (IsFinBlockSeq I ∧ ∀ n x y z : ℕ, x ∈ I n → z ∈ I n → x ≤ y → y ≤ z → y ∈ I n) := Iff.rfl

/-- Shifted singletons `n ↦ {k + n}` form an interval block sequence. -/
lemma isIntervalBlockSeq_singleton_add (k : ℕ) :
    IsIntervalBlockSeq (fun n : ℕ ↦ ({k + n} : Finset ℕ)) :=
  ⟨⟨fun n ↦ ⟨k + n, Finset.mem_singleton_self _⟩, fun n a ha b hb ↦ by
    simp only [Finset.mem_singleton] at ha hb; omega⟩,
   fun n x y z hx hz hxy hyz ↦ by
    simp only [Finset.mem_singleton] at hx hz ⊢; omega⟩

/-- Monotone closed intervals `n ↦ Finset.Icc (a n) (b n)` with `b n < a (n + 1)` form an
interval block sequence. -/
lemma isIntervalBlockSeq_Icc_of_mono {a b : ℕ → ℕ} (hab : ∀ n, a n ≤ b n)
    (hstep : ∀ n, b n < a (n + 1)) :
    IsIntervalBlockSeq (fun n ↦ Finset.Icc (a n) (b n)) :=
  ⟨⟨fun n ↦ ⟨a n, Finset.mem_Icc.mpr ⟨le_rfl, hab n⟩⟩, fun n _ hx _ hy ↦
      ((Finset.mem_Icc.mp hx).2.trans_lt (hstep n)).trans_le (Finset.mem_Icc.mp hy).1⟩,
    fun _ _ _ _ hx hz hxy hyz ↦ Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp hx).1.trans hxy, hyz.trans (Finset.mem_Icc.mp hz).2⟩⟩

end PaperLib.Order

namespace PaperLib.Ultrafilter

open PaperLib.Order _root_.Ultrafilter

/-- An ultrafilter `U` on `ℕ` has the *finite block selector property* if every finite block
sequence `I : ℕ → Finset ℕ` admits `X ∈ U` meeting each `I m` in at most one point. -/
@[expose] def HasFinBlockSelector (U : Ultrafilter ℕ) : Prop :=
  ∀ I : ℕ → Finset ℕ, IsFinBlockSeq I →
    ∃ X ∈ U, ∀ m : ℕ, (X ∩ (I m : Set ℕ)).ncard ≤ 1

lemma hasFinBlockSelector_def (U : Ultrafilter ℕ) : HasFinBlockSelector U =
    (∀ I : ℕ → Finset ℕ, IsFinBlockSeq I →
      ∃ X ∈ U, ∀ m : ℕ, (X ∩ (I m : Set ℕ)).ncard ≤ 1) := rfl

@[grind =]
lemma hasFinBlockSelector_iff {U : Ultrafilter ℕ} : HasFinBlockSelector U ↔
    ∀ I : ℕ → Finset ℕ, IsFinBlockSeq I →
      ∃ X ∈ U, ∀ m : ℕ, (X ∩ (I m : Set ℕ)).ncard ≤ 1 := Iff.rfl

/-- An ultrafilter `U` on `ℕ` is *spread* if for every interval block sequence `I : ℕ → Finset ℕ`,
there is an infinite `X ∈ U` whose strictly increasing enumeration `x_n = Nat.nth (· ∈ X) n`
satisfies `I 0 < x n < I m < x (n + 1)` for every `n` and some `m`. -/
@[expose] def IsSpread (U : Ultrafilter ℕ) : Prop :=
  ∀ I : ℕ → Finset ℕ, IsIntervalBlockSeq I →
    ∃ X ∈ U, X.Infinite ∧ ∀ n : ℕ,
      (∀ a ∈ I 0, a < Nat.nth (· ∈ X) n) ∧
      ∃ m : ℕ, ∀ b ∈ I m, Nat.nth (· ∈ X) n < b ∧ b < Nat.nth (· ∈ X) (n + 1)

lemma isSpread_def (U : Ultrafilter ℕ) : IsSpread U =
    (∀ I : ℕ → Finset ℕ, IsIntervalBlockSeq I →
      ∃ X ∈ U, X.Infinite ∧ ∀ n : ℕ,
        (∀ a ∈ I 0, a < Nat.nth (· ∈ X) n) ∧
        ∃ m : ℕ, ∀ b ∈ I m, Nat.nth (· ∈ X) n < b ∧ b < Nat.nth (· ∈ X) (n + 1)) := rfl

@[grind =]
lemma isSpread_iff {U : Ultrafilter ℕ} : IsSpread U ↔
    (∀ I : ℕ → Finset ℕ, IsIntervalBlockSeq I →
      ∃ X ∈ U, X.Infinite ∧ ∀ n : ℕ,
        (∀ a ∈ I 0, a < Nat.nth (· ∈ X) n) ∧
        ∃ m : ℕ, ∀ b ∈ I m, Nat.nth (· ∈ X) n < b ∧ b < Nat.nth (· ∈ X) (n + 1)) := Iff.rfl

private lemma IsSpread.isFree {U : Ultrafilter ℕ} (hU : IsSpread U) : U.IsFree := by
  classical
  rw [isFree_iff, le_cofinite_iff_compl_singleton_mem]
  intro k
  obtain ⟨X, hXU, _, hsep⟩ := hU _ (isIntervalBlockSeq_singleton_add (k + 1))
  refine mem_of_superset hXU fun y hy hyk ↦ ?_
  rw [Set.mem_singleton_iff] at hyk
  have hlt : k + 1 < Nat.nth (· ∈ X) (Nat.count (· ∈ X) y) :=
    (hsep _).1 (k + 1) (Finset.mem_singleton_self _)
  rw [Nat.nth_count hy] at hlt
  omega

private lemma isQPoint_imp_hasFinBlockSelector {U : Ultrafilter ℕ} (hU : U.IsQPoint) :
    HasFinBlockSelector U := by
  classical
  intro I hI
  let g : ℕ → ℕ := fun x ↦ if hx : ∃ m, x ∈ I m then 2 * hx.choose else 2 * x + 1
  have hpart : IsFiniteNatPartition (fun n ↦ {x : ℕ | g x = n}) := by
    refine ⟨fun n ↦ ?_, fun a b hab ↦ Set.disjoint_left.mpr fun x hxa hxb ↦ ?_, by ext x; simp⟩
    · rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
      · refine (I m).finite_toSet.subset fun x hx ↦ ?_
        simp only [Set.mem_ofPred_eq, g] at hx
        split_ifs at hx with hm
        · have hEq : hm.choose = m := by omega
          simpa [hEq] using hm.choose_spec
        · omega
      · refine (Set.finite_singleton m).subset fun x hx ↦ ?_
        simp only [Set.mem_ofPred_eq, g] at hx
        split_ifs at hx with hm
        · omega
        · simp [show x = m by omega]
    · exact hab (hxa.symm.trans hxb)
  obtain ⟨X, hXU, hcard⟩ :=
    (isQPoint_iff_forall_finite_partition_selector.mp hU).2 _ hpart
  refine ⟨X, hXU, fun m ↦ ?_⟩
  refine (hcard (2 * m)).trans' (Set.ncard_le_ncard (fun x ⟨hxX, hxIm⟩ ↦ ⟨hxX, ?_⟩)
    ((hpart.1 (2 * m)).inter_of_right _))
  simp only [Set.mem_ofPred_eq, g]
  have hx : ∃ k, x ∈ I k := ⟨m, hxIm⟩
  rw [dite_eq_left hx]
  have hk : hx.choose = m := by
    by_contra hne
    exact Set.disjoint_left.mp (hI.pairwise_disjoint hne) hx.choose_spec hxIm
  rw [hk]

private lemma hasFinBlockSelector_imp_isSpread_of_isFree {U : Ultrafilter ℕ}
    (hfree : U.IsFree) (hU : HasFinBlockSelector U) : IsSpread U := by
  classical
  intro I hI
  let a : ℕ → ℕ := fun m ↦ (I m).min' (hI.1.1 m)
  let b : ℕ → ℕ := fun m ↦ (I m).max' (hI.1.1 m)
  have ha_mem : ∀ m, a m ∈ I m := fun m ↦ Finset.min'_mem _ _
  have hb_mem : ∀ m, b m ∈ I m := fun m ↦ Finset.max'_mem _ _
  have hstep : ∀ m, b m < a (m + 1) := fun m ↦ hI.1.2 m (b m) (hb_mem m) (a (m + 1)) (ha_mem _)
  let J : ℕ → Finset ℕ := fun m ↦ Finset.Ico (a m) (a (m + 1))
  have hJ : IsFinBlockSeq J := by
    refine ⟨fun m ↦ ⟨a m, Finset.mem_Ico.mpr ⟨le_rfl, (Finset.min'_le _ _ (hb_mem m)).trans_lt
      (hstep m)⟩⟩, fun _ _ hx _ hy ↦ ?_⟩
    exact (Finset.mem_Ico.mp hx).2.trans_le (Finset.mem_Ico.mp hy).1
  obtain ⟨X₀, hX₀U, hcard⟩ := hU J hJ
  let above : Set ℕ := {z : ℕ | b 0 < z}
  have habove : above ∈ U := by
    have hfin : aboveᶜ.Finite := (Set.finite_le_nat (b 0)).subset fun z hz ↦ by
      simpa [above] using hz
    exact (isFree_iff U).mp hfree (Filter.mem_cofinite.mpr (by simpa using hfin))
  let X : Set ℕ := X₀ ∩ above
  have hXU : X ∈ U := Filter.inter_mem hX₀U habove
  have hXinf : X.Infinite := fun hfin ↦
    (isFree_iff_notMem_of_finite U).mp hfree X hfin hXU
  let x : ℕ → ℕ := fun n ↦ Nat.nth (· ∈ X) n
  have hx_mem : ∀ n, x n ∈ X := Nat.nth_mem_of_infinite hXinf
  have hx_strict : StrictMono x := Nat.nth_strictMono hXinf
  have hx_ge_a0 : ∀ n, a 0 ≤ x n := fun n ↦
    (Finset.min'_le _ _ (hb_mem 0)).trans (hx_mem n).2.le
  have hx_in_J : ∀ n, ∃ k, x n ∈ J k := by
    intro n
    have ha_unb : ∃ m, x n < a m := by
      have ha_strict : StrictMono a := strictMono_nat_of_lt_succ fun m ↦
        (Finset.min'_le _ _ (hb_mem m)).trans_lt (hstep m)
      exact ⟨x n + 1, (ha_strict.id_le (x n + 1)).trans_lt' (Nat.lt_succ_self _)⟩
    let k := Nat.find ha_unb - 1
    have hfind_pos : 0 < Nat.find ha_unb := by
      by_contra h0
      have h0' : Nat.find ha_unb = 0 := by omega
      have hlt0 : x n < a 0 := h0' ▸ Nat.find_spec ha_unb
      have hge0 : a 0 ≤ x n := hx_ge_a0 n
      omega
    refine ⟨k, Finset.mem_Ico.mpr ⟨?_, ?_⟩⟩
    · exact not_lt.mp (Nat.find_min ha_unb (Nat.sub_lt hfind_pos zero_lt_one))
    · have hk1 : k + 1 = Nat.find ha_unb := by omega
      rw [hk1]; exact Nat.find_spec ha_unb
  have hidx_lt : ∀ i j, i < j → ∀ ki kj, x i ∈ J ki → x j ∈ J kj → ki < kj := by
    intro i j hij ki kj hxi hxj
    by_contra hle
    rcases (not_lt.mp hle).eq_or_lt with h_eq | hgt
    · subst h_eq
      have hne : x i ≠ x j := (hx_strict hij).ne
      have hsub : {x i, x j} ⊆ X₀ ∩ (J kj : Set ℕ) := by
        rintro z (rfl | rfl)
        · exact ⟨(hx_mem i).1, hxi⟩
        · exact ⟨(hx_mem j).1, hxj⟩
      have htwo : ({x i, x j} : Set ℕ).ncard = 2 := Set.ncard_pair hne
      have hle1 := (Set.ncard_le_ncard hsub ((J kj).finite_toSet.inter_of_right _)).trans
        (hcard kj)
      omega
    · exact (hJ.lt_of_lt hgt hxj hxi).not_ge (hx_strict hij).le
  let evens : Set ℕ := Set.range (fun n ↦ x (2 * n))
  let odds : Set ℕ := Set.range (fun n ↦ x (2 * n + 1))
  have hunion : X ⊆ evens ∪ odds := fun z hz ↦ by
    have hcnt : x (Nat.count (· ∈ X) z) = z := Nat.nth_count hz
    rcases Nat.even_or_odd' (Nat.count (· ∈ X) z) with ⟨k, hk | hk⟩
    · exact Or.inl ⟨k, by dsimp; rw [← hk, hcnt]⟩
    · exact Or.inr ⟨k, by dsimp; rw [← hk, hcnt]⟩
  have hhelper : ∀ (shift : ℕ), Set.range (fun n ↦ x (2 * n + shift)) ∈ U →
      ∃ S ∈ U, S.Infinite ∧ ∀ n : ℕ,
        (∀ y ∈ I 0, y < Nat.nth (· ∈ S) n) ∧
        ∃ m : ℕ, ∀ z ∈ I m, Nat.nth (· ∈ S) n < z ∧ z < Nat.nth (· ∈ S) (n + 1) := by
    intro shift hSU
    let S := Set.range (fun n ↦ x (2 * n + shift))
    have hf_strict : StrictMono (fun n ↦ x (2 * n + shift)) :=
      hx_strict.comp (fun _ _ huv ↦ by omega)
    have hSinf : S.Infinite := Set.infinite_range_of_injective hf_strict.injective
    have hnth : ∀ n, Nat.nth (· ∈ S) n = x (2 * n + shift) := fun n ↦
      congrFun (((Nat.nth_strictMono hSinf).range_inj_of_wellFoundedLT hf_strict).mp
        (Nat.range_nth_of_infinite hSinf)) n
    refine ⟨S, hSU, hSinf, fun n ↦ ⟨fun y hy ↦ ?_, ?_⟩⟩
    · rw [hnth n]
      exact (Finset.le_max' _ _ hy).trans_lt (hx_mem _).2
    · rw [hnth n, hnth (n + 1)]
      obtain ⟨k₀, hk₀⟩ := hx_in_J (2 * n + shift)
      obtain ⟨k₁, hk₁⟩ := hx_in_J (2 * n + shift + 1)
      obtain ⟨k₂, hk₂⟩ := hx_in_J (2 * (n + 1) + shift)
      have hk₀₁ : k₀ < k₁ := hidx_lt _ _ (by omega) _ _ hk₀ hk₁
      have hk₁₂ : k₁ < k₂ := hidx_lt _ _ (by omega) _ _ hk₁ hk₂
      refine ⟨k₁, fun z hz ↦ ⟨?_, ?_⟩⟩
      · have hk₀_le : k₀ + 1 ≤ k₁ := hk₀₁
        have ha_mono : Monotone a := (strictMono_nat_of_lt_succ fun m ↦
          (Finset.min'_le _ _ (hb_mem m)).trans_lt (hstep m)).monotone
        exact ((Finset.mem_Ico.mp hk₀).2.trans_le (ha_mono hk₀_le)).trans_le
          (Finset.min'_le _ _ hz)
      · have ha_mono : Monotone a := (strictMono_nat_of_lt_succ fun m ↦
          (Finset.min'_le _ _ (hb_mem m)).trans_lt (hstep m)).monotone
        have hlt_a : z < a (k₁ + 1) := (Finset.le_max' _ _ hz).trans_lt (hstep k₁)
        exact hlt_a.trans_le ((ha_mono hk₁₂).trans (Finset.mem_Ico.mp hk₂).1)
  rcases U.union_mem_iff.mp (mem_of_superset hXU hunion) with hev | hod
  · exact hhelper 0 hev
  · exact hhelper 1 hod

private lemma isSpread_imp_isQPoint {U : Ultrafilter ℕ} (hU : IsSpread U) : U.IsQPoint := by
  classical
  have hfree : U.IsFree := hU.isFree
  refine isQPoint_iff_forall_finite_partition_selector.mpr
    ⟨(isFree_iff U).mp hfree, fun I hI ↦ ?_⟩
  have hIfin : ∀ m, (I m).Finite := hI.1
  have hex : ∀ B : ℕ, ∃ M : ℕ, ∀ m a, a ∈ I m → a ≤ B → ∀ b ∈ I m, b ≤ M := by
    intro B
    have hS : {m : ℕ | ∃ a ∈ I m, a ≤ B}.Finite := by
      let f : {a : ℕ // a ≤ B} → ℕ := fun a ↦
        Classical.choose (Set.mem_iUnion.mp (hI.2.2.symm ▸ Set.mem_univ a.1))
      refine (Set.finite_range f).subset ?_
      rintro m ⟨a, ha, hap⟩
      refine ⟨⟨a, hap⟩, ?_⟩
      have hspec := Classical.choose_spec
        (Set.mem_iUnion.mp (hI.2.2.symm ▸ Set.mem_univ a))
      by_contra hne
      exact Set.disjoint_left.mp (hI.2.1 hne) hspec ha
    refine ⟨(hS.biUnion fun m _ ↦ hIfin m).toFinset.sup id, fun m a ha hap b hb ↦ ?_⟩
    exact Finset.le_sup (f := id) ((hS.biUnion fun m _ ↦ hIfin m).mem_toFinset.mpr
      (Set.mem_biUnion ⟨a, ha, hap⟩ hb))
  let supFn : ℕ → ℕ := fun n ↦
    if hne : (I n).Nonempty then ((hIfin n).toFinset).max'
      ⟨hne.some, (hIfin n).mem_toFinset.mpr hne.some_mem⟩
    else 0
  let coverEnd : ℕ → ℕ := Nat.rec (supFn 0) fun k prev ↦
    max (prev + 1) (max (supFn (k + 1)) (hex prev).choose)
  let J : ℕ → Finset ℕ := fun k ↦ match k with
    | 0 => Finset.Icc 0 (coverEnd 0)
    | k + 1 => Finset.Icc (coverEnd k + 1) (coverEnd (k + 1))
  have hcover_lt : ∀ k, coverEnd k < coverEnd (k + 1) := fun k ↦ by
    change coverEnd k < max (coverEnd k + 1) _; omega
  have hJ : IsIntervalBlockSeq J := by
    refine ⟨⟨fun k ↦ ?_, fun k a ha b hb ↦ ?_⟩, fun k x _ z hx hz hxy hyz ↦ ?_⟩
    · cases k with
      | zero => exact ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩⟩
      | succ k => exact ⟨coverEnd k + 1, Finset.mem_Icc.mpr ⟨le_rfl, hcover_lt k⟩⟩
    · cases k with
      | zero => exact (Finset.mem_Icc.mp ha).2.trans_lt (Finset.mem_Icc.mp hb).1
      | succ k => exact (Finset.mem_Icc.mp ha).2.trans_lt (Finset.mem_Icc.mp hb).1
    · cases k with
      | zero => exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, hyz.trans (Finset.mem_Icc.mp hz).2⟩
      | succ k =>
        exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hx).1.trans hxy,
          hyz.trans (Finset.mem_Icc.mp hz).2⟩
  have hcover_prev :
      ∀ k m {a b : ℕ}, a ∈ I m → a ≤ coverEnd k → b ∈ I m → b ≤ coverEnd (k + 1) := by
    intro k m a b ha hac hb
    have hfind : b ≤ (hex (coverEnd k)).choose :=
      (hex (coverEnd k)).choose_spec m a ha hac b hb
    exact hfind.trans ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨X, hXU, hXinf, hsep⟩ := hU J hJ
  refine ⟨X, hXU, fun m ↦ (Set.ncard_le_one_iff ((hIfin m).inter_of_right _)).mpr ?_⟩
  intro x y ⟨hxX, hxIm⟩ ⟨hyX, hyIm⟩
  by_contra hne
  wlog hlt : x < y generalizing x y
  · exact this hyX hyIm hxX hxIm (Ne.symm hne) ((lt_or_gt_of_ne hne).resolve_left hlt)
  let ix := Nat.count (· ∈ X) x
  let iy := Nat.count (· ∈ X) y
  have hix_eq : Nat.nth (· ∈ X) ix = x := Nat.nth_count hxX
  have hiy_eq : Nat.nth (· ∈ X) iy = y := Nat.nth_count hyX
  have hix_lt_iy : ix < iy := by
    by_contra hge
    exact hlt.not_ge ((Nat.nth_strictMono hXinf).monotone (not_lt.mp hge) |>.trans_eq
      hix_eq |>.trans_eq' hiy_eq)
  obtain ⟨ksep, hksep⟩ := (hsep ix).2
  have hsep_lt : ∀ z ∈ J ksep, x < z ∧ z < y := fun z hz ↦ by
    have h1 := (hksep z hz).1
    have h2 := (hksep z hz).2
    have hny : Nat.nth (· ∈ X) (ix + 1) ≤ y := by
      rw [← hiy_eq]; exact (Nat.nth_strictMono hXinf).monotone hix_lt_iy
    exact ⟨hix_eq ▸ h1, h2.trans_le hny⟩
  have hksep_pos : 0 < ksep := by
    by_contra hk0
    have hk0' : ksep = 0 := by omega
    subst hk0'
    obtain ⟨z0, hz0⟩ := hJ.1.1 0
    have h0lt : z0 < x := (hsep ix).1 z0 hz0 |>.trans_eq hix_eq
    have hlt0 : x < z0 := (hsep_lt z0 hz0).1
    omega
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hksep_pos.ne'
  have hbd_lo : coverEnd r + 1 ∈ J (r + 1) := Finset.mem_Icc.mpr ⟨le_rfl, hcover_lt r⟩
  have hbd_hi : coverEnd (r + 1) ∈ J (r + 1) := Finset.mem_Icc.mpr ⟨hcover_lt r, le_rfl⟩
  have hx_le : x ≤ coverEnd r := by
    have hlt_lo := (hsep_lt _ hbd_lo).1
    omega
  have hy_gt : coverEnd (r + 1) < y := (hsep_lt _ hbd_hi).2
  exact (hcover_prev r m hxIm hx_le hyIm).not_gt hy_gt

/-- Three-way equivalence (`List.TFAE`) between `IsQPoint`, `HasFinBlockSelector`, and `IsSpread`
for a free ultrafilter on `ℕ`. -/
theorem isSpread_tfae_of_isFree {U : Ultrafilter ℕ} (hfree : U.IsFree) :
    [U.IsQPoint, HasFinBlockSelector U, IsSpread U].TFAE := by
  tfae_have 1 → 2 := isQPoint_imp_hasFinBlockSelector
  tfae_have 2 → 3 := hasFinBlockSelector_imp_isSpread_of_isFree hfree
  tfae_have 3 → 1 := isSpread_imp_isQPoint
  tfae_finish

/-- Unconditional equivalence between `PaperLib.Ultrafilter.IsSpread` and
`Ultrafilter.IsQPoint`. -/
theorem isSpread_iff_isQPoint {U : Ultrafilter ℕ} : IsSpread U ↔ U.IsQPoint :=
  ⟨isSpread_imp_isQPoint, fun hq ↦
    hasFinBlockSelector_imp_isSpread_of_isFree hq.isFree (isQPoint_imp_hasFinBlockSelector hq)⟩

/-- Every $q$-point on `ℕ` is spread. -/
theorem IsQPoint.isSpread {U : Ultrafilter ℕ} (hU : U.IsQPoint) : IsSpread U :=
  isSpread_iff_isQPoint.mpr hU

/-- Every selective ultrafilter on `ℕ` is spread. -/
theorem IsSelective.isSpread {U : Ultrafilter ℕ} (hU : U.IsSelective) : IsSpread U :=
  IsQPoint.isSpread hU.isQPoint

/-- No principal ultrafilter `pure n` on `ℕ` is spread. -/
theorem not_isSpread_pure (n : ℕ) : ¬ IsSpread (pure n : Ultrafilter ℕ) :=
  fun h ↦ not_isFree_pure n h.isFree

/-- Refutation witnessing the necessity of `U.IsFree` for `(ii) ⇒ (i), (iii)`: `pure 0`
satisfies `HasFinBlockSelector`, yet fails both `IsQPoint` and `IsSpread`. -/
theorem hasFinBlockSelector_pure_zero_and_not_isSpread :
    HasFinBlockSelector (pure 0 : Ultrafilter ℕ) ∧
      ¬ (pure 0 : Ultrafilter ℕ).IsQPoint ∧ ¬ IsSpread (pure 0 : Ultrafilter ℕ) := by
  refine ⟨fun I _ ↦ ⟨{0}, _root_.Ultrafilter.mem_pure.mpr rfl, fun m ↦ ?_⟩,
    not_isQPoint_pure 0, not_isSpread_pure 0⟩
  exact (Set.ncard_le_ncard Set.inter_subset_left (Set.finite_singleton 0)).trans (by simp)

/-- Under `𝔠 = ℵ₁`, there exists a spread ultrafilter on `ℕ`. -/
theorem exists_isSpread_of_continuum_eq_aleph_one (hCH : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ∃ U : Ultrafilter ℕ, IsSpread U :=
  let ⟨U, hU⟩ := exists_isSelective_of_continuum_eq_aleph_one hCH
  ⟨U, IsSelective.isSpread hU⟩

end PaperLib.Ultrafilter
