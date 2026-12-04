module

public import PaperLib.Combinatorics.IPSet.StoneCech
public import Mathlib.Algebra.Free

import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Topology.Algebra.Group.Compact
import TauCeti.Algebra.Module.CharacterModule.Range

/-!
# Strongly Productive and Strongly Summable Ultrafilters

This module develops strongly productive and strongly summable ultrafilters in the sense of
Hindman (see Hindman--Strauss, Chapter 12; Hindman--Protasov--Strauss 1998;
Hindman--Legette Jones 2014):

1. **Definitions and basic properties (`Ultrafilter`)**:
   `Ultrafilter.IsStronglyProductive`, `Ultrafilter.IsStronglySummable`, nonprincipality
   (`mem_remainderSet`), sign trichotomy on `ℤ` (`ici_one_or_iic_neg_one_mem`), pushforward along
   injective homomorphisms (`map_of_injective`), negation invariance (`map_neg`), finite-quotient
   kernel membership (`ker_mem_of_finite`), and `Ultrafilter.StronglySummableExists`.
2. **Idempotence on free semigroups and countable Abelian groups**:
   Every strongly productive ultrafilter on `FreeSemigroup α` is idempotent
   (`IsStronglyProductive.mul_self_freeSemigroup`), and every strongly summable ultrafilter on a
   countable Abelian group is idempotent (`IsStronglySummable.add_self_of_countable`), with
   direct corollaries on `ℤ`, `ℕ`, and `ℕ+`.

## Main declarations

- `Ultrafilter.IsStronglyProductive`, `Ultrafilter.isStronglyProductive_def`,
  `Ultrafilter.isStronglyProductive_iff`, `Ultrafilter.IsStronglySummable`,
  `Ultrafilter.isStronglySummable_def`, `Ultrafilter.isStronglySummable_iff`.
- `Ultrafilter.IsStronglyProductive.mem_remainderSet`,
  `Ultrafilter.IsStronglySummable.mem_remainderSet`,
  `Ultrafilter.IsStronglyProductive.map_of_injective`,
  `Ultrafilter.IsStronglySummable.map_of_injective`,
  `Ultrafilter.IsStronglySummable.map_neg`,
  `Ultrafilter.IsStronglySummable.ici_one_or_iic_neg_one_mem`,
  `Ultrafilter.IsStronglySummable.ker_mem_of_finite`.
- `Ultrafilter.StronglySummableExists`, `Ultrafilter.stronglySummableExists_def`,
  `Ultrafilter.stronglySummableExists_iff`.
- `Ultrafilter.IsStronglyProductive.mul_self_freeSemigroup`,
  `Ultrafilter.IsStronglySummable.add_self_of_countable`,
  `Ultrafilter.IsStronglySummable.add_self_pnat`,
  `Ultrafilter.IsStronglySummable.add_self_nat`.
-/

public section

open Filter Topology
open scoped Finset PaperLib.UltrafilterSemigroup

namespace Ultrafilter

section Definitions

/-- An ultrafilter `U` on a semigroup `S` is *strongly productive* if every `A ∈ U` contains `FP x`
for an injective stream `x : Stream' S` with `{m : S | Hindman.FP x m} ∈ U`. -/
@[to_additive IsStronglySummable
  /-- An ultrafilter `U` on an additive semigroup `S` is *strongly summable* if every `A ∈ U`
  contains `FS x` for an injective stream `x : Stream' S` with `{m : S | Hindman.FS x m} ∈ U`. -/]
def IsStronglyProductive {S : Type*} [Semigroup S] (U : Ultrafilter S) : Prop :=
  ∀ A ∈ U, ∃ x : Stream' S,
    Function.Injective (fun n : ℕ ↦ x.get n) ∧
      (∀ s : S, Hindman.FP x s → s ∈ A) ∧ {s : S | Hindman.FP x s} ∈ U

/-- Definitional equality for `Ultrafilter.IsStronglyProductive`. -/
@[to_additive isStronglySummable_def
  /-- Definitional equality for `Ultrafilter.IsStronglySummable`. -/]
theorem isStronglyProductive_def {S : Type*} [Semigroup S] (U : Ultrafilter S) :
    U.IsStronglyProductive =
      (∀ A ∈ U, ∃ x : Stream' S,
        Function.Injective (fun n : ℕ ↦ x.get n) ∧
          (∀ s : S, Hindman.FP x s → s ∈ A) ∧ {s : S | Hindman.FP x s} ∈ U) := by
  rfl

/-- Unfolding equivalence for `Ultrafilter.IsStronglyProductive`. -/
@[to_additive (attr := simp, grind =) isStronglySummable_iff
  /-- Unfolding equivalence for `Ultrafilter.IsStronglySummable`. -/]
theorem isStronglyProductive_iff {S : Type*} [Semigroup S] {U : Ultrafilter S} :
    U.IsStronglyProductive ↔
      ∀ A ∈ U, ∃ x : Stream' S,
        Function.Injective (fun n : ℕ ↦ x.get n) ∧
          (∀ s : S, Hindman.FP x s → s ∈ A) ∧ {s : S | Hindman.FP x s} ∈ U := by
  exact Iff.rfl

/-- Every strongly productive ultrafilter is nonprincipal. -/
@[to_additive
  /-- Every strongly summable ultrafilter is nonprincipal. -/]
theorem IsStronglyProductive.mem_remainderSet {S : Type*} [Semigroup S] {U : Ultrafilter S}
    (hU : U.IsStronglyProductive) : U ∈ remainderSet S := by
  rw [mem_remainderSet_iff]
  rintro s rfl
  obtain ⟨x, hinv, hx, _⟩ := (isStronglyProductive_iff.mp hU) {s} (mem_pure.mpr rfl)
  have h0 : x.get 0 = s := hx (x.get 0) (Hindman.FP.head x)
  have h1 : x.get 1 = s := hx (x.get 1) (Hindman.FP.of_tail x (x.get 1) (Hindman.FP.head x.tail))
  exact absurd (hinv (h0.trans h1.symm)) (by decide)

/-- Existence of a strongly summable ultrafilter on an additive semigroup `S`. -/
def StronglySummableExists (S : Type*) [AddSemigroup S] : Prop :=
  ∃ U : Ultrafilter S, U.IsStronglySummable

/-- Definitional equality for `Ultrafilter.StronglySummableExists`. -/
theorem stronglySummableExists_def (S : Type*) [AddSemigroup S] :
    StronglySummableExists S = ∃ U : Ultrafilter S, U.IsStronglySummable := by rfl

/-- Unfolding equivalence for `Ultrafilter.StronglySummableExists`. -/
@[simp, grind =]
theorem stronglySummableExists_iff (S : Type*) [AddSemigroup S] :
    StronglySummableExists S ↔ ∃ U : Ultrafilter S, U.IsStronglySummable := by
  exact Iff.rfl

private lemma exists_color_mem {S ι : Type*} [Finite ι] (U : Ultrafilter S) (c : S → ι) :
    ∃ i : ι, {s : S | c s = i} ∈ U := by
  classical
  cases nonempty_fintype ι
  have hcov : (Set.univ : Set S) ⊆ ⋃ i ∈ (Finset.univ : Finset ι), {s : S | c s = i} :=
    fun s _ ↦ Set.mem_iUnion₂.mpr ⟨c s, Finset.mem_univ _, rfl⟩
  have huniv : (⋃ i ∈ (Finset.univ : Finset ι), {s : S | c s = i}) ∈ U :=
    Filter.mem_of_superset Filter.univ_mem hcov
  obtain ⟨i, _, hi⟩ := (Ultrafilter.finite_biUnion_mem_iff (Finset.finite_toSet _)).mp huniv
  exact ⟨i, hi⟩

end Definitions

section GeneralAndFreeSemigroup

/-- If every `A ∈ U` admits a stream `x` with `FP x ⊆ A` and all tail-product sets `FP (x.drop m)`
in `U`, then `U` is idempotent. -/
@[to_additive isIdempotent_of_forall_drop_fs
  /-- If every `A ∈ U` admits a stream `x` with `FS x ⊆ A` and all tail-sum sets `FS (x.drop m)`
  in `U`, then `U` is idempotent. -/]
theorem isIdempotent_of_forall_drop_fp {S : Type*} [Semigroup S] {U : Ultrafilter S}
    (h : ∀ A ∈ U, ∃ x : Stream' S,
      (∀ m : ℕ, {s : S | Hindman.FP (x.drop m) s} ∈ U) ∧ ∀ s : S, Hindman.FP x s → s ∈ A) :
    U * U = U := by
  refine Ultrafilter.ext fun A ↦ ?_
  constructor
  · intro hA
    by_contra hAn
    have hAc : Aᶜ ∈ U := Ultrafilter.compl_mem_iff_notMem.mpr hAn
    obtain ⟨x, hx_drop, hx_sub⟩ := h Aᶜ hAc
    have hmem : {s : S | Hindman.FP x s} ∈ U := by simpa using hx_drop 0
    have hmul : Aᶜ ∈ U * U := by
      rw [mem_mul_iff_leftPreimageSet]
      refine Filter.mem_of_superset hmem fun s hs ↦ ?_
      obtain ⟨m, hm⟩ := Hindman.FP.mul hs
      exact Filter.mem_of_superset (hx_drop m) fun t ht ↦ hx_sub (s * t) (hm t ht)
    exact (Ultrafilter.compl_mem_iff_notMem.mp hmul) hA
  · intro hA
    obtain ⟨x, hx_drop, hx_sub⟩ := h A hA
    have hmem : {s : S | Hindman.FP x s} ∈ U := by simpa using hx_drop 0
    rw [mem_mul_iff_leftPreimageSet]
    refine Filter.mem_of_superset hmem fun s hs ↦ ?_
    obtain ⟨m, hm⟩ := Hindman.FP.mul hs
    exact Filter.mem_of_superset (hx_drop m) fun t ht ↦ hx_sub (s * t) (hm t ht)

/-- Any additive semigroup homomorphism from `S` into a finite left-cancellative additive monoid
sends a `U`-large set to `0` whenever `U` is strongly summable. -/
theorem IsStronglySummable.ker_mem_of_finite {S H : Type*} [AddSemigroup S] [AddMonoid H]
    [IsLeftCancelAdd H] [Finite H] {U : Ultrafilter S} (hU : U.IsStronglySummable)
    (f : S →ₙ+ H) : {s : S | f s = 0} ∈ U := by
  obtain ⟨h, hh⟩ := exists_color_mem U f
  obtain ⟨x, _, hx_sub, _⟩ := (isStronglySummable_iff.mp hU) _ hh
  have hx0 : f (x.get 0) = h := hx_sub (x.get 0) (Hindman.FS.head x)
  have hx1 : f (x.get 1) = h :=
    hx_sub (x.get 1) (Hindman.FS.of_tail x (x.get 1) (Hindman.FS.head x.tail))
  have hx01 : f (x.get 0 + x.get 1) = h :=
    hx_sub (x.get 0 + x.get 1) (Hindman.FS.cons x (x.get 1) (Hindman.FS.head x.tail))
  have hh_idem : h + h = h := by
    calc
      h + h = f (x.get 0) + f (x.get 1) := by rw [hx0, hx1]
      _ = f (x.get 0 + x.get 1) := (map_add f _ _).symm
      _ = h := hx01
  have hh0 : h = 0 := by
    have h' : h + h = h + 0 := by simpa only [add_zero] using hh_idem
    exact add_left_cancel h'
  simpa only [hh0] using hh

private lemma twoVal_factorization_eq {n : ℕ} (hn : 0 < n) :
    n = 2 ^ (n.factorization 2) * (n / 2 ^ (n.factorization 2)) ∧
      ¬ 2 ∣ (n / 2 ^ (n.factorization 2)) := by
  have hdvd : 2 ^ (n.factorization 2) ∣ n := Nat.ordProj_dvd n 2
  refine ⟨(Nat.mul_div_cancel' hdvd).symm, ?_⟩
  exact Nat.not_dvd_ordCompl Nat.prime_two hn.ne'

private lemma factorization_two_mul_pow {v q : ℕ} (hq : 0 < q) (hndvd : ¬ 2 ∣ q) :
    (2 ^ v * q).factorization 2 = v := by
  have hpow : (2 ^ v).factorization 2 = v := by
    rw [Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
  have hq0 : q.factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd hndvd
  rw [Nat.factorization_mul (pow_ne_zero v two_ne_zero) hq.ne', Finsupp.coe_add, Pi.add_apply,
    hpow, hq0, add_zero]

private lemma twoVal_add_ne_of_same_color {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hv : a.factorization 2 = b.factorization 2)
    (hmod : (a / 2 ^ (a.factorization 2)) % 4 = (b / 2 ^ (b.factorization 2)) % 4) :
    (a + b).factorization 2 % 2 ≠ a.factorization 2 % 2 := by
  set v := a.factorization 2
  set p := a / 2 ^ v
  set q := b / 2 ^ v
  obtain ⟨ha_eq, hpa⟩ := twoVal_factorization_eq ha
  obtain ⟨hb_eq, hqb⟩ := twoVal_factorization_eq hb
  rw [← hv] at hb_eq hqb hmod
  change a = 2 ^ v * p at ha_eq
  change b = 2 ^ v * q at hb_eq
  change p % 4 = q % 4 at hmod
  have hp_mod2 : p % 2 = 1 := Nat.mod_two_ne_zero.mp fun h0 ↦ hpa (Nat.dvd_of_mod_eq_zero h0)
  have hsum_mod4 : (p + q) % 4 = 2 := by omega
  have h2dvd : 2 ∣ p + q := by omega
  have hpq_pos : 0 < p + q :=
    Nat.add_pos_left (Nat.div_pos (Nat.le_of_dvd ha (Nat.ordProj_dvd a 2)) (by positivity)) q
  set m := (p + q) / 2
  have hm_eq : p + q = 2 * m := (Nat.mul_div_cancel' h2dvd).symm
  have h2le : 2 ≤ p + q := by
    obtain ⟨k, hk⟩ := h2dvd
    rcases k with _ | k <;> omega
  have hm_pos : 0 < m := by omega
  have hm_ndvd : ¬ 2 ∣ m := by
    intro hm2
    have h4 : 4 ∣ 2 * m := mul_dvd_mul_left 2 hm2
    rw [← hm_eq, Nat.dvd_iff_mod_eq_zero] at h4
    omega
  have hab_eq : a + b = 2 ^ (v + 1) * m := by
    calc
      a + b = 2 ^ v * p + 2 ^ v * q := by rw [ha_eq, hb_eq]
      _ = 2 ^ v * (p + q) := by ring
      _ = 2 ^ v * (2 * m) := by rw [hm_eq]
      _ = 2 ^ (v + 1) * m := by rw [pow_succ]; ring
  have hfac : (a + b).factorization 2 = v + 1 := by
    rw [hab_eq]
    exact factorization_two_mul_pow hm_pos hm_ndvd
  rw [hfac]
  omega

private lemma twoVal_add_eq_min {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hne : a.factorization 2 ≠ b.factorization 2) :
    (a + b).factorization 2 = min (a.factorization 2) (b.factorization 2) := by
  suffices h : ∀ x y : ℕ, 0 < x → 0 < y → x.factorization 2 < y.factorization 2 →
      (x + y).factorization 2 = x.factorization 2 by
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · rw [min_eq_left hlt.le]; exact h a b ha hb hlt
    · rw [min_eq_right hlt.le, add_comm]; exact h b a hb ha hlt
  intro x y hx hy hxy
  set vx := x.factorization 2
  set vy := y.factorization 2
  obtain ⟨hx_eq, hx_ndvd⟩ := twoVal_factorization_eq hx
  obtain ⟨hy_eq, _⟩ := twoVal_factorization_eq hy
  set px := x / 2 ^ vx
  set py := y / 2 ^ vy
  have hpow : 2 ^ vy = 2 ^ vx * 2 ^ (vy - vx) := by
    rw [← pow_add, Nat.add_sub_of_le hxy.le]
  have heven : 2 ∣ 2 ^ (vy - vx) * py := by
    have h1 : 1 ≤ vy - vx := by omega
    have h2 : 2 ∣ 2 ^ (vy - vx) := dvd_pow_self 2 (by omega)
    exact dvd_mul_of_dvd_left h2 py
  have hsum_eq : x + y = 2 ^ vx * (px + 2 ^ (vy - vx) * py) := by
    calc
      x + y = 2 ^ vx * px + 2 ^ vy * py := by rw [hx_eq, hy_eq]
      _ = 2 ^ vx * px + 2 ^ vx * (2 ^ (vy - vx) * py) := by rw [hpow]; ring
      _ = 2 ^ vx * (px + 2 ^ (vy - vx) * py) := by ring
  have hq_pos : 0 < px + 2 ^ (vy - vx) * py := by
    have hpx : 0 < px := Nat.div_pos (Nat.le_of_dvd hx (Nat.ordProj_dvd x 2)) (by positivity)
    omega
  have hq_ndvd : ¬ 2 ∣ (px + 2 ^ (vy - vx) * py) := by
    intro hd
    exact hx_ndvd ((Nat.dvd_add_left heven).mp hd)
  rw [hsum_eq]
  exact factorization_two_mul_pow hq_pos hq_ndvd

private def twoAdicColor (n : ℕ) : Fin 2 × Fin 4 :=
  (⟨n.factorization 2 % 2, Nat.mod_lt _ (by decide)⟩,
    ⟨(n / 2 ^ (n.factorization 2)) % 4, Nat.mod_lt _ (by decide)⟩)

private lemma freeSemigroup_length_pos {α : Type*} (w : FreeSemigroup α) : 0 < w.length :=
  Nat.succ_pos _

private lemma stream_head_drop_eq {S : Type*} (x : Stream' S) (k : ℕ) :
    (x.drop k).head = x.get k := by
  simp only [Stream'.head, Stream'.get_drop, Nat.add_zero]

private lemma stream_drop_succ_eq {S : Type*} (x : Stream' S) (k : ℕ) :
    x.drop (k + 1) = (x.drop k).tail := by
  rw [Stream'.tail_eq_drop, Stream'.drop_drop, add_comm]

private lemma fp_drop_length_twoVal_mem {α : Type*} {x : Stream' (FreeSemigroup α)}
    (hinj : Function.Injective (fun n : ℕ ↦ (x.get n).length.factorization 2)) :
    ∀ {k : ℕ} {w : FreeSemigroup α},
      Hindman.FP (x.drop k) w → ∃ j : ℕ, k ≤ j ∧ w.length.factorization 2 =
        (x.get j).length.factorization 2 := by
  intro k w hw
  generalize hy : x.drop k = y at hw
  induction hw generalizing k with
  | head a =>
    refine ⟨k, le_rfl, ?_⟩
    rw [← hy, stream_head_drop_eq]
  | of_tail a m hm ih =>
    have hdrop : x.drop (k + 1) = a.tail := by
      rw [← hy, ← stream_drop_succ_eq]
    obtain ⟨j, hj, hfac⟩ := ih hdrop
    exact ⟨j, by omega, hfac⟩
  | cons a m hm ih =>
    have hdrop : x.drop (k + 1) = a.tail := by
      rw [← hy, ← stream_drop_succ_eq]
    obtain ⟨j, hj, hfac⟩ := ih hdrop
    have hhead : a.head = x.get k := by rw [← hy, stream_head_drop_eq]
    rw [FreeSemigroup.length_mul, hhead]
    have hne : (x.get k).length.factorization 2 ≠ m.length.factorization 2 := by
      rw [hfac]
      exact fun heq ↦ absurd (hinj heq) (by omega)
    have hmin := twoVal_add_eq_min (freeSemigroup_length_pos (x.get k))
      (freeSemigroup_length_pos m) hne
    rw [hmin, hfac]
    rcases le_total ((x.get k).length.factorization 2) ((x.get j).length.factorization 2) with h | h
    · exact ⟨k, le_rfl, min_eq_left h⟩
    · exact ⟨j, by omega, min_eq_right h⟩

private lemma fp_drop_of_twoVal_lt {α : Type*} {x : Stream' (FreeSemigroup α)}
    (hinj : Function.Injective (fun n : ℕ ↦ (x.get n).length.factorization 2)) :
    ∀ m : ℕ, ∀ {w : FreeSemigroup α}, Hindman.FP x w →
      (∀ i < m, (x.get i).length.factorization 2 < w.length.factorization 2) →
      Hindman.FP (x.drop m) w := by
  intro m
  induction m with
  | zero => intro w hw _; simpa using hw
  | succ m ih =>
    intro w hw hlt
    have hm : Hindman.FP (x.drop m) w := ih hw fun i hi ↦ hlt i (Nat.lt_succ_of_lt hi)
    generalize hy : x.drop m = y at hm
    cases hm with
    | head =>
      have h0 : y.head = x.get m := by rw [← hy, stream_head_drop_eq]
      have hltm := hlt m (Nat.lt_succ_self m)
      rw [h0] at hltm
      exact absurd hltm (lt_irrefl _)
    | @of_tail _ _ hm' =>
      have hdrop : x.drop (m + 1) = y.tail := by rw [← hy, ← stream_drop_succ_eq]
      exact hdrop ▸ hm'
    | @cons _ m' hm' =>
      have hdrop : x.drop (m + 1) = y.tail := by rw [← hy, ← stream_drop_succ_eq]
      obtain ⟨j, hj, hfac⟩ := fp_drop_length_twoVal_mem hinj (hdrop ▸ hm')
      have hhead : y.head = x.get m := by rw [← hy, stream_head_drop_eq]
      have hne : (x.get m).length.factorization 2 ≠ m'.length.factorization 2 := by
        rw [hfac]
        exact fun heq ↦ absurd (hinj heq) (by omega)
      have hmin := twoVal_add_eq_min (freeSemigroup_length_pos (x.get m))
        (freeSemigroup_length_pos m') hne
      have hle : (y.head * m').length.factorization 2 ≤ (x.get m).length.factorization 2 := by
        rw [FreeSemigroup.length_mul, hhead, hmin]
        exact min_le_left _ _
      exact absurd (lt_of_lt_of_le (hlt m (Nat.lt_succ_self m)) hle) (lt_irrefl _)

@[to_additive fs_get_mem]
private lemma fp_get_mem {S : Type*} [Semigroup S] (x : Stream' S) (n : ℕ) :
    Hindman.FP x (x.get n) := by
  induction n generalizing x with
  | zero => exact Hindman.FP.head x
  | succ n ih => exact Hindman.FP.of_tail x (x.get (n + 1)) (ih x.tail)

@[to_additive fs_pair_mem]
private lemma fp_pair_mem {S : Type*} [Semigroup S] (x : Stream' S) {i j : ℕ} (hij : i < j) :
    Hindman.FP x (x.get i * x.get j) := by
  induction i generalizing x j with
  | zero =>
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = k + 1 := ⟨j - 1, by omega⟩
    exact Hindman.FP.cons x (x.tail.get k) (fp_get_mem x.tail k)
  | succ i ih =>
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = k + 1 := ⟨j - 1, by omega⟩
    exact Hindman.FP.of_tail x _ (ih x.tail (by omega))

/-- Every strongly productive ultrafilter on a free semigroup `FreeSemigroup α` is idempotent.
(Hindman--Legette Jones 2014, Lemma 2.2.) -/
theorem IsStronglyProductive.mul_self_freeSemigroup {α : Type*}
    {U : Ultrafilter (FreeSemigroup α)} (hU : U.IsStronglyProductive) : U * U = U := by
  have hdvd_mem : ∀ k : ℕ+, {w : FreeSemigroup α | (k : ℕ) ∣ w.length} ∈ U := by
    intro k
    let f : Additive (FreeSemigroup α) →ₙ+ ZMod k :=
      { toFun := fun w ↦ ((Additive.toMul w).length : ZMod k)
        map_add' := fun w₁ w₂ ↦ by
          change (((Additive.toMul w₁ * Additive.toMul w₂).length : ℕ) : ZMod k) = _
          rw [FreeSemigroup.length_mul, Nat.cast_add] }
    let Uadd : Ultrafilter (Additive (FreeSemigroup α)) := U.map Additive.ofMul
    have hUadd : Uadd.IsStronglySummable := by
      rw [isStronglySummable_iff]
      intro A hA
      obtain ⟨x, hinv, hx_sub, hx_mem⟩ :=
        (isStronglyProductive_iff.mp hU) _ (Ultrafilter.mem_map.mp hA)
      refine ⟨x.map Additive.ofMul, fun m n hmn ↦ hinv (Additive.ofMul.injective hmn), ?_, ?_⟩
      · intro s hs
        obtain ⟨s', rfl⟩ := Additive.ofMul.surjective s
        rw [← Hindman.fp_iff_fs_additive] at hs
        exact hx_sub s' hs
      · have hset : (Additive.ofMul ⁻¹' {t | Hindman.FS (x.map Additive.ofMul) t}) =
            {s : FreeSemigroup α | Hindman.FP x s} := by
          ext s
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, ← Hindman.fp_iff_fs_additive]
        change (Additive.ofMul ⁻¹' {t | Hindman.FS (x.map Additive.ofMul) t}) ∈ U
        rw [hset]
        exact hx_mem
    have hker := hUadd.ker_mem_of_finite f
    change {w : FreeSemigroup α | f (Additive.ofMul w) = 0} ∈ U at hker
    refine Filter.mem_of_superset hker fun w hw ↦ ?_
    change (w.length : ZMod k) = 0 at hw
    exact (ZMod.natCast_eq_zero_iff w.length k).mp hw
  refine isIdempotent_of_forall_drop_fp fun A hA ↦ ?_
  obtain ⟨col, hcol⟩ := exists_color_mem U (fun w : FreeSemigroup α ↦ twoAdicColor w.length)
  obtain ⟨x, hinv, hx_sub, hx_mem⟩ :=
    (isStronglyProductive_iff.mp hU) (A ∩ {w | twoAdicColor w.length = col})
      (Filter.inter_mem hA hcol)
  have hcol_x : ∀ w, Hindman.FP x w → twoAdicColor w.length = col :=
    fun w hw ↦ (hx_sub w hw).2
  have hinj_val : Function.Injective (fun n : ℕ ↦ (x.get n).length.factorization 2) := by
    intro i j hij
    by_contra hne
    suffices hlt_impl : ∀ a b : ℕ, a < b →
        (x.get a).length.factorization 2 = (x.get b).length.factorization 2 → False by
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact hlt_impl i j hlt hij
      · exact hlt_impl j i hlt hij.symm
    intro a b hab hab_val
    have hca : twoAdicColor (x.get a).length = col := hcol_x _ (fp_get_mem x a)
    have hcb : twoAdicColor (x.get b).length = col := hcol_x _ (fp_get_mem x b)
    have hcab : twoAdicColor (x.get a * x.get b).length = col :=
      hcol_x _ (fp_pair_mem x hab)
    have hmod : ((x.get a).length / 2 ^ ((x.get a).length.factorization 2)) % 4 =
        ((x.get b).length / 2 ^ ((x.get b).length.factorization 2)) % 4 := by
      have h1 := congrArg Prod.snd (hca.trans hcb.symm)
      simp only [twoAdicColor, Fin.ext_iff] at h1
      exact h1
    have hne_mod : ((x.get a * x.get b).length.factorization 2) % 2 ≠
        ((x.get a).length.factorization 2) % 2 := by
      rw [FreeSemigroup.length_mul]
      exact twoVal_add_ne_of_same_color (freeSemigroup_length_pos (x.get a))
        (freeSemigroup_length_pos (x.get b)) hab_val hmod
    have heq_mod : ((x.get a * x.get b).length.factorization 2) % 2 =
        ((x.get a).length.factorization 2) % 2 := by
      have h2 := congrArg Prod.fst (hcab.trans hca.symm)
      simp only [twoAdicColor, Fin.ext_iff] at h2
      exact h2
    exact hne_mod heq_mod
  refine ⟨x, fun m ↦ ?_, fun s hs ↦ (hx_sub s hs).1⟩
  let K : ℕ := 1 + (Finset.range m).sup (fun i ↦ (x.get i).length.factorization 2)
  have hpow_mem : {w : FreeSemigroup α | 2 ^ K ∣ w.length} ∈ U := by
    have hk := hdvd_mem ⟨2 ^ K, pow_pos (by decide) K⟩
    simpa only [PNat.mk_coe] using hk
  refine Filter.mem_of_superset (Filter.inter_mem hx_mem hpow_mem) fun w ⟨hw_fp, hw_dvd⟩ ↦ ?_
  refine fp_drop_of_twoVal_lt hinj_val m hw_fp fun i hi ↦ ?_
  have hle_sup : (x.get i).length.factorization 2 ≤
      (Finset.range m).sup (fun j ↦ (x.get j).length.factorization 2) :=
    Finset.le_sup (f := fun j ↦ (x.get j).length.factorization 2) (Finset.mem_range.mpr hi)
  have hK_le : K ≤ w.length.factorization 2 := by
    have hk_le : K ≤ (2 ^ K).factorization 2 := by
      rw [Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
    exact hk_le.trans (Nat.factorization_le_iff_dvd (pow_ne_zero K two_ne_zero)
      (freeSemigroup_length_pos w).ne' |>.mpr hw_dvd 2)
  omega

end GeneralAndFreeSemigroup

section CountableAbelianGroup

private lemma add_self_of_subset_add_self {S : Type*} [AddSemigroup S] {U : Ultrafilter S}
    (h : ∀ A ∈ U, A ∈ U + U) : U + U = U := by
  refine Ultrafilter.ext fun A ↦ ⟨fun hA ↦ ?_, h A⟩
  by_contra hAn
  have hAc : Aᶜ ∈ U + U := h Aᶜ (Ultrafilter.compl_mem_iff_notMem.mpr hAn)
  rw [mem_add_iff_leftAddPreimageSet] at hA hAc
  obtain ⟨x, hx₁, hx₂⟩ := Ultrafilter.nonempty_of_mem (Filter.inter_mem hA hAc)
  obtain ⟨y, hy₁, hy₂⟩ := Ultrafilter.nonempty_of_mem (Filter.inter_mem hx₁ hx₂)
  exact hy₂ hy₁

private lemma tendsto_zero_of_compact_addGroup {G K : Type*} [AddCommGroup G]
    [TopologicalSpace K] [CompactSpace K] [T2Space K] [AddCommGroup K] [ContinuousAdd K]
    {U : Ultrafilter G} (hU : U.IsStronglySummable) (χ : G →+ K) :
    ↑(U.map χ) ≤ 𝓝 (0 : K) := by
  obtain ⟨α, _, hα⟩ := isCompact_univ.ultrafilter_le_nhds (f := U.map χ) (by simp)
  have hα_idem : α + α = α := by
    by_contra hne
    obtain ⟨O₁, O₂, hO₁_open, hO₂_open, hαO₁, hαO₂, hdisj⟩ := t2_separation (Ne.symm hne)
    have hV_mem : (fun p : K × K ↦ p.1 + p.2) ⁻¹' O₂ ∈ 𝓝 (α, α) :=
      (continuous_add.continuousAt).preimage_mem_nhds (by simpa using hO₂_open.mem_nhds hαO₂)
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hV_mem
    obtain ⟨V₁, hV₁, V₂, hV₂, hV_sub⟩ := hV_mem
    have hW_nhds : O₁ ∩ (V₁ ∩ V₂) ∈ 𝓝 α :=
      Filter.inter_mem (hO₁_open.mem_nhds hαO₁) (Filter.inter_mem hV₁ hV₂)
    have hW_mem : χ ⁻¹' (O₁ ∩ (V₁ ∩ V₂)) ∈ U := Ultrafilter.mem_map.mp (hα hW_nhds)
    obtain ⟨x, _, hx_sub, _⟩ := (isStronglySummable_iff.mp hU) _ hW_mem
    have hx0 : χ (x.get 0) ∈ O₁ ∩ (V₁ ∩ V₂) := hx_sub _ (fs_get_mem x 0)
    have hx1 : χ (x.get 1) ∈ O₁ ∩ (V₁ ∩ V₂) := hx_sub _ (fs_get_mem x 1)
    have hx01 : χ (x.get 0 + x.get 1) ∈ O₁ ∩ (V₁ ∩ V₂) :=
      hx_sub _ (fs_pair_mem x (by decide : (0 : ℕ) < 1))
    have hmem_O₂ : χ (x.get 0 + x.get 1) ∈ O₂ := by
      rw [map_add]
      exact hV_sub (Set.mk_mem_prod hx0.2.1 hx1.2.2)
    exact Set.disjoint_left.mp hdisj hx01.1 hmem_O₂
  have hα0 : α = 0 := by
    have h := congrArg (· + (-α)) hα_idem
    simpa [add_assoc] using h
  simpa only [hα0] using hα

private noncomputable def circleRep (z : UnitAddCircle) : ℝ :=
  (AddCircle.equivIoc (1 : ℝ) (-1 / 2) z : ℝ)

private lemma circleRep_mem (z : UnitAddCircle) : -1 / 2 < circleRep z ∧ circleRep z ≤ 1 / 2 := by
  have h := (AddCircle.equivIoc (1 : ℝ) (-1 / 2) z).2
  change (-1 / 2 : ℝ) < circleRep z ∧ circleRep z ≤ (-1 / 2 : ℝ) + 1 at h
  exact ⟨h.1, by linarith [h.2]⟩

private lemma coe_circleRep (z : UnitAddCircle) : (circleRep z : UnitAddCircle) = z :=
  AddCircle.coe_equivIoc

private lemma circleRep_coe_of_mem {r : ℝ} (hlo : -1 / 2 < r) (hhi : r ≤ 1 / 2) :
    circleRep (r : UnitAddCircle) = r := by
  have hr : r ∈ Set.Ioc (-1 / 2 : ℝ) ((-1 / 2 : ℝ) + 1) := ⟨hlo, by linarith⟩
  exact congrArg Subtype.val (AddCircle.equivIoc_coe_eq (p := (1 : ℝ)) (a := (-1 / 2 : ℝ)) hr)

private lemma circleRep_eq_zero_iff {z : UnitAddCircle} : circleRep z = 0 ↔ z = 0 := by
  constructor
  · intro h
    rw [← coe_circleRep z, h, QuotientAddGroup.mk_zero]
  · rintro rfl
    exact circleRep_coe_of_mem (by norm_num) (by norm_num)

private lemma circleRep_eq_half_iff {z : UnitAddCircle} :
    circleRep z = 1 / 2 ↔ z = ((1 / 2 : ℝ) : UnitAddCircle) := by
  constructor
  · intro h
    rw [← coe_circleRep z, h]
  · rintro rfl
    exact circleRep_coe_of_mem (by norm_num) le_rfl

private lemma unitAddCircle_coe_one : ((1 : ℝ) : UnitAddCircle) = 0 :=
  AddCircle.coe_period 1

private lemma circleRep_add_of_mem {z₁ z₂ : UnitAddCircle}
    (hlo : -1 / 2 < circleRep z₁ + circleRep z₂) (hhi : circleRep z₁ + circleRep z₂ ≤ 1 / 2) :
    circleRep (z₁ + z₂) = circleRep z₁ + circleRep z₂ := by
  conv_lhs => rw [← coe_circleRep z₁, ← coe_circleRep z₂, ← AddCircle.coe_add]
  exact circleRep_coe_of_mem hlo hhi

private lemma circleRep_add_pos_flip {z₁ z₂ : UnitAddCircle}
    (h₁ : 1 / 4 < circleRep z₁) (h₁' : circleRep z₁ < 1 / 2)
    (h₂ : 1 / 4 < circleRep z₂) (h₂' : circleRep z₂ < 1 / 2) :
    circleRep (z₁ + z₂) < 0 := by
  have heq : ((circleRep z₁ + circleRep z₂ - 1 : ℝ) : UnitAddCircle) = z₁ + z₂ := by
    rw [AddCircle.coe_sub, AddCircle.coe_add, coe_circleRep, coe_circleRep,
      unitAddCircle_coe_one, sub_zero]
  rw [← heq, circleRep_coe_of_mem (by linarith) (by linarith)]
  linarith

private lemma circleRep_add_neg_flip {z₁ z₂ : UnitAddCircle}
    (h₁ : -1 / 2 < circleRep z₁) (h₁' : circleRep z₁ < -1 / 4)
    (h₂ : -1 / 2 < circleRep z₂) (h₂' : circleRep z₂ < -1 / 4) :
    0 < circleRep (z₁ + z₂) := by
  have heq : ((circleRep z₁ + circleRep z₂ + 1 : ℝ) : UnitAddCircle) = z₁ + z₂ := by
    rw [AddCircle.coe_add, AddCircle.coe_add, coe_circleRep, coe_circleRep,
      unitAddCircle_coe_one, add_zero]
  rw [← heq, circleRep_coe_of_mem (by linarith) (by linarith)]
  linarith

private lemma norm_eq_abs_circleRep (z : UnitAddCircle) : ‖z‖ = |circleRep z| := by
  have hm := circleRep_mem z
  have hab : |circleRep z| ≤ |(1 : ℝ)| / 2 := by
    rw [abs_of_pos zero_lt_one, abs_le]
    exact ⟨by linarith, by linarith⟩
  conv_lhs => rw [← coe_circleRep z]
  exact (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr hab

private lemma exists_tail_fs_of_char_ne_zero {G : Type*} [AddCommGroup G]
    {U : Ultrafilter G} (hU : U.IsStronglySummable) (χ : G →+ UnitAddCircle)
    (hχ : {g : G | χ g ≠ 0} ∈ U) (A : Set G) (hA : A ∈ U) :
    ∃ x : Stream' G, (∀ m : ℕ, {g : G | Hindman.FS (x.drop m) g} ∈ U) ∧
      ∀ g : G, Hindman.FS x g → g ∈ A := by
  have hsmall : {g : G | ‖χ g‖ < 1 / 4} ∈ U := by
    simpa only [Set.preimage, Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right] using
      Ultrafilter.mem_map.mp ((tendsto_zero_of_compact_addGroup hU χ)
        (Metric.ball_mem_nhds (0 : UnitAddCircle) (by norm_num : (0 : ℝ) < 1 / 4)))
  have hB₀ : A ∩ {g : G | χ g ≠ 0} ∩ {g : G | ‖χ g‖ < 1 / 4} ∈ U :=
    Filter.inter_mem (Filter.inter_mem hA hχ) hsmall
  obtain ⟨sgn, hsgn⟩ := exists_color_mem U (fun g : G ↦ decide (0 < circleRep (χ g)))
  obtain ⟨x, _, hx_sub, hx_mem⟩ :=
    (isStronglySummable_iff.mp hU) _ (Filter.inter_mem hB₀ hsgn)
  have hx_prop : ∀ g, Hindman.FS x g → g ∈ A ∧ 0 < |circleRep (χ g)| ∧ |circleRep (χ g)| < 1 / 4 ∧
      decide (0 < circleRep (χ g)) = sgn := by
    intro g hg
    obtain ⟨⟨⟨hgA, hg0⟩, hgnorm⟩, hgsgn⟩ := hx_sub g hg
    refine ⟨hgA, ?_, ?_, hgsgn⟩
    · exact abs_pos.mpr (fun heq ↦ hg0 (circleRep_eq_zero_iff.mp heq))
    · rwa [← norm_eq_abs_circleRep]
  have hrad_add : ∀ {g₁ g₂ : G}, Hindman.FS x g₁ → Hindman.FS x g₂ → Hindman.FS x (g₁ + g₂) →
      |circleRep (χ (g₁ + g₂))| = |circleRep (χ g₁)| + |circleRep (χ g₂)| := by
    intro g₁ g₂ hg₁ hg₂ _
    obtain ⟨_, _, h1b, hs1⟩ := hx_prop g₁ hg₁
    obtain ⟨_, _, h2b, hs2⟩ := hx_prop g₂ hg₂
    have hs : decide (0 < circleRep (χ g₁)) = decide (0 < circleRep (χ g₂)) := hs1.trans hs2.symm
    cases hpos₁ : decide (0 < circleRep (χ g₁)) with
    | true =>
      have hp₁ : 0 < circleRep (χ g₁) := of_decide_eq_true hpos₁
      have hp₂ : 0 < circleRep (χ g₂) := of_decide_eq_true (hs.symm.trans hpos₁)
      have hb₁ : circleRep (χ g₁) < 1 / 4 := (abs_lt.mp h1b).2
      have hb₂ : circleRep (χ g₂) < 1 / 4 := (abs_lt.mp h2b).2
      rw [map_add, circleRep_add_of_mem (by linarith) (by linarith),
        abs_of_pos (add_pos hp₁ hp₂), abs_of_pos hp₁, abs_of_pos hp₂]
    | false =>
      have hn₁ : circleRep (χ g₁) ≤ 0 := not_lt.mp (of_decide_eq_false hpos₁)
      have hn₂ : circleRep (χ g₂) ≤ 0 := not_lt.mp (of_decide_eq_false (hs.symm.trans hpos₁))
      have hb₁ : -1 / 4 < circleRep (χ g₁) := by linarith [(abs_lt.mp h1b).1]
      have hb₂ : -1 / 4 < circleRep (χ g₂) := by linarith [(abs_lt.mp h2b).1]
      rw [map_add, circleRep_add_of_mem (by linarith) (by linarith),
        abs_of_nonpos (add_nonpos hn₁ hn₂), abs_of_nonpos hn₁, abs_of_nonpos hn₂]
      ring
  refine ⟨x, fun m ↦ ?_, fun g hg ↦ (hx_prop g hg).1⟩
  have hdrop_mem : ∀ k g, Hindman.FS (x.drop k) g → Hindman.FS x g := by
    intro k g hg
    induction k generalizing g with
    | zero => simpa using hg
    | succ k ih =>
      apply ih
      rw [stream_drop_succ_eq] at hg
      exact Hindman.FS.of_tail (x.drop k) g hg
  have hfs_drop : ∀ m : ℕ, ∀ {g : G}, Hindman.FS x g →
      (∀ i < m, |circleRep (χ g)| < |circleRep (χ (x.get i))|) → Hindman.FS (x.drop m) g := by
    intro m
    induction m with
    | zero => intro g hg _; simpa using hg
    | succ m ih =>
      intro g hg hlt
      have hm := ih hg fun i hi ↦ hlt i (Nat.lt_succ_of_lt hi)
      generalize hy : x.drop m = y at hm
      cases hm with
      | head =>
        have h0 : y.head = x.get m := by rw [← hy, stream_head_drop_eq]
        have hltm := hlt m (Nat.lt_succ_self m)
        rw [h0] at hltm
        exact absurd hltm (lt_irrefl _)
      | @of_tail _ _ hm' =>
        have hdrop : x.drop (m + 1) = y.tail := by rw [← hy, ← stream_drop_succ_eq]
        exact hdrop ▸ hm'
      | @cons _ g' hg' =>
        have hdrop : x.drop (m + 1) = y.tail := by rw [← hy, ← stream_drop_succ_eq]
        have hg'_fs : Hindman.FS x g' := hdrop_mem (m + 1) g' (hdrop ▸ hg')
        have hhead : y.head = x.get m := by rw [← hy, stream_head_drop_eq]
        have hm_fs : Hindman.FS x (x.get m) := fs_get_mem x m
        have hy_fs : Hindman.FS x (x.get m + g') := hhead ▸ hg
        have heq := hrad_add hm_fs hg'_fs hy_fs
        have hg'_pos : 0 < |circleRep (χ g')| := (hx_prop g' hg'_fs).2.1
        have hltm := hlt m (Nat.lt_succ_self m)
        rw [hhead, heq] at hltm
        linarith
  have hm_ne : (Finset.range (m + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos m)⟩
  let eps : ℝ := (Finset.range (m + 1)).inf' hm_ne fun i ↦ |circleRep (χ (x.get i))|
  have heps_pos : 0 < eps :=
    (Finset.lt_inf'_iff hm_ne).mpr fun i _ ↦ (hx_prop (x.get i) (fs_get_mem x i)).2.1
  have hball : {g : G | ‖χ g‖ < eps} ∈ U := by
    simpa only [Set.preimage, Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right] using
      Ultrafilter.mem_map.mp ((tendsto_zero_of_compact_addGroup hU χ)
        (Metric.ball_mem_nhds (0 : UnitAddCircle) heps_pos))
  refine Filter.mem_of_superset (Filter.inter_mem hx_mem hball) fun g ⟨hg_fs, hg_ball⟩ ↦ ?_
  refine hfs_drop m hg_fs fun i hi ↦ ?_
  have hle : eps ≤ |circleRep (χ (x.get i))| :=
    Finset.inf'_le (fun j ↦ |circleRep (χ (x.get j))|) (Finset.mem_range.mpr (by omega))
  rw [← norm_eq_abs_circleRep]
  exact lt_of_lt_of_le hg_ball hle

private lemma add_self_of_two_torsion_mem {G : Type*} [AddCommGroup G]
    {U : Ultrafilter G} (hU : U.IsStronglySummable) (h2 : {g : G | 2 • g = 0} ∈ U) :
    U + U = U := by
  refine add_self_of_subset_add_self fun A hA ↦ ?_
  by_contra hAn
  have hnotA : {x : G | {y : G | x + y ∈ A} ∈ U}ᶜ ∈ U :=
    Ultrafilter.compl_mem_iff_notMem.mpr hAn
  have h0c : ({0} : Set G)ᶜ ∈ U := by
    rw [Ultrafilter.compl_mem_iff_notMem]
    exact fun h0 ↦ (mem_remainderSet_iff_not_mem_of_finite.mp hU.mem_remainderSet)
      {0} (Set.finite_singleton 0) h0
  have hsub : {x : G | {y : G | x + y ∈ A} ∈ U}ᶜ ⊆ {x : G | {y : G | x + y ∉ A} ∈ U} :=
    fun x hx ↦ Ultrafilter.compl_mem_iff_notMem.mpr hx
  have hB_mem : A ∩ {x : G | {y : G | x + y ∉ A} ∈ U} ∩ {g : G | 2 • g = 0} ∩
      ({0} : Set G)ᶜ ∈ U :=
    Filter.inter_mem (Filter.inter_mem (Filter.inter_mem hA
      (Filter.mem_of_superset hnotA hsub)) h2) h0c
  obtain ⟨x, _, hx_sub, hx_mem⟩ := (isStronglySummable_iff.mp hU) _ hB_mem
  have hx0_mem := hx_sub (x.get 0) (fs_get_mem x 0)
  have hC_mem : {s : G | Hindman.FS x s} ∩ {y : G | x.get 0 + y ∉ A} ∈ U :=
    Filter.inter_mem hx_mem hx0_mem.1.1.2
  obtain ⟨z, _, hz_sub, _⟩ := (isStronglySummable_iff.mp hU) _ hC_mem
  have hz0 := hz_sub (z.get 0) (fs_get_mem z 0)
  have hz1 := hz_sub (z.get 1) (fs_get_mem z 1)
  have hz01 := hz_sub (z.get 0 + z.get 1) (fs_pair_mem z (by decide : (0 : ℕ) < 1))
  obtain ⟨F₀, _, hF₀_eq⟩ := Hindman.fs_iff_exists_finsetSum.mp hz0.1
  obtain ⟨F₁, _, hF₁_eq⟩ := Hindman.fs_iff_exists_finsetSum.mp hz1.1
  have h0_mem_F₀ : (0 : ℕ) ∈ F₀ := by
    by_contra h0
    have hsum : ∑ t ∈ insert 0 F₀, x.get t = x.get 0 + z.get 0 := by
      rw [Finset.sum_insert h0, hF₀_eq]
    have hfs := Hindman.fs_iff_exists_finsetSum.mpr
      ⟨insert 0 F₀, Finset.insert_nonempty _ _, hsum⟩
    exact hz0.2 (hx_sub _ hfs).1.1.1
  have h0_mem_F₁ : (0 : ℕ) ∈ F₁ := by
    by_contra h0
    have hsum : ∑ t ∈ insert 0 F₁, x.get t = x.get 0 + z.get 1 := by
      rw [Finset.sum_insert h0, hF₁_eq]
    have hfs := Hindman.fs_iff_exists_finsetSum.mpr
      ⟨insert 0 F₁, Finset.insert_nonempty _ _, hsum⟩
    exact hz1.2 (hx_sub _ hfs).1.1.1
  have htwo : ∀ i : ℕ, 2 • x.get i = 0 := fun i ↦ (hx_sub (x.get i) (fs_get_mem x i)).1.2
  have hsymm_eq : z.get 0 + z.get 1 = ∑ t ∈ symmDiff F₀ F₁, x.get t := by
    classical
    rw [← hF₀_eq, ← hF₁_eq]
    have hdisj0 : Disjoint (F₀ \ F₁) (F₀ ∩ F₁) :=
      Finset.disjoint_left.mpr fun _ ha hb ↦ (Finset.mem_sdiff.mp ha).2 (Finset.mem_inter.mp hb).2
    have hdisj1 : Disjoint (F₁ \ F₀) (F₀ ∩ F₁) :=
      Finset.disjoint_left.mpr fun _ ha hb ↦ (Finset.mem_sdiff.mp ha).2 (Finset.mem_inter.mp hb).1
    have h0 : F₀ = F₀ \ F₁ ∪ F₀ ∩ F₁ := (Finset.sdiff_union_inter F₀ F₁).symm
    have h1 : F₁ = F₁ \ F₀ ∪ F₀ ∩ F₁ := by
      rw [Finset.inter_comm]
      exact (Finset.sdiff_union_inter F₁ F₀).symm
    have hinter_zero : ∑ t ∈ F₀ ∩ F₁, x.get t + ∑ t ∈ F₀ ∩ F₁, x.get t = 0 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun t _ ↦ by simpa [two_nsmul] using htwo t
    calc
      ∑ t ∈ F₀, x.get t + ∑ t ∈ F₁, x.get t
          = (∑ t ∈ F₀ \ F₁, x.get t + ∑ t ∈ F₀ ∩ F₁, x.get t) +
              (∑ t ∈ F₁ \ F₀, x.get t + ∑ t ∈ F₀ ∩ F₁, x.get t) := by
        conv_lhs => rw [h0, Finset.sum_union hdisj0]; arg 2; rw [h1, Finset.sum_union hdisj1]
      _ = (∑ t ∈ F₀ \ F₁, x.get t + ∑ t ∈ F₁ \ F₀, x.get t) +
            (∑ t ∈ F₀ ∩ F₁, x.get t + ∑ t ∈ F₀ ∩ F₁, x.get t) := by abel
      _ = ∑ t ∈ F₀ \ F₁, x.get t + ∑ t ∈ F₁ \ F₀, x.get t := by rw [hinter_zero, add_zero]
      _ = ∑ t ∈ symmDiff F₀ F₁, x.get t := by
        rw [symmDiff_def, Finset.sum_union disjoint_sdiff_sdiff]
  have hsymm_ne : (symmDiff F₀ F₁).Nonempty := by
    by_contra hem
    rw [Finset.not_nonempty_iff_eq_empty] at hem
    rw [hem, Finset.sum_empty] at hsymm_eq
    exact (hx_sub (z.get 0 + z.get 1) hz01.1).2 hsymm_eq
  have h0_nmem : (0 : ℕ) ∉ symmDiff F₀ F₁ := by
    simp [Finset.mem_symmDiff, h0_mem_F₀, h0_mem_F₁]
  have hsum_ins : ∑ t ∈ insert 0 (symmDiff F₀ F₁), x.get t =
      x.get 0 + (z.get 0 + z.get 1) := by
    rw [Finset.sum_insert h0_nmem, hsymm_eq]
  have hfs_ins := Hindman.fs_iff_exists_finsetSum.mpr
    ⟨insert 0 (symmDiff F₀ F₁), Finset.insert_nonempty _ _, hsum_ins⟩
  exact hz01.2 (hx_sub _ hfs_ins).1.1.1

private noncomputable def ratToUnitAddCircleHom : ℚ →+ UnitAddCircle :=
  (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))).comp (Rat.castHom ℝ).toAddMonoidHom

private noncomputable def ratToUnitAddCircle : AddCircle (1 : ℚ) →+ UnitAddCircle :=
  QuotientAddGroup.lift (AddSubgroup.zmultiples (1 : ℚ)) ratToUnitAddCircleHom
    (AddSubgroup.zmultiples_le.mpr (by
      change ((Rat.castHom ℝ (1 : ℚ) : ℝ) : UnitAddCircle) = 0
      simp only [map_one, unitAddCircle_coe_one]))

private lemma ratToUnitAddCircle_injective : Function.Injective ratToUnitAddCircle := by
  refine (injective_iff_map_eq_zero ratToUnitAddCircle).mpr fun z hz ↦ ?_
  obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective z
  have h0 : ((q : ℝ) : UnitAddCircle) = 0 := by
    simpa [ratToUnitAddCircle, ratToUnitAddCircleHom] using hz
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h0
  have hqn : q = (n : ℚ) := by
    apply Rat.cast_injective (α := ℝ)
    simpa [zsmul_one] using hn.symm
  rw [hqn]
  exact (AddCircle.coe_eq_zero_iff (1 : ℚ)).mpr ⟨n, by simp⟩

private lemma two_nsmul_unitAddCircle_eq_zero_iff {z : UnitAddCircle} :
    2 • z = 0 ↔ circleRep z = 0 ∨ circleRep z = 1 / 2 := by
  constructor
  · intro hz
    have hz' : ((2 * circleRep z : ℝ) : UnitAddCircle) = 0 := by
      simpa [two_nsmul, AddCircle.coe_add, two_mul, coe_circleRep] using hz
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hz'
    have hn_eq : (n : ℝ) = 2 * circleRep z := by simpa [zsmul_one] using hn
    have hmem := circleRep_mem z
    have hn_lo : (-1 : ℤ) < n := by exact_mod_cast (by linarith : (-1 : ℝ) < (n : ℝ))
    have hn_hi : n ≤ (1 : ℤ) := by exact_mod_cast (by linarith : (n : ℝ) ≤ (1 : ℝ))
    have hcases : n = 0 ∨ n = 1 := by omega
    rcases hcases with rfl | rfl
    · left; norm_num at hn_eq; linarith
    · right; norm_num at hn_eq; linarith
  · rintro (h | h)
    · rw [circleRep_eq_zero_iff.mp h, smul_zero]
    · rw [circleRep_eq_half_iff.mp h, two_nsmul, ← AddCircle.coe_add]
      norm_num [unitAddCircle_coe_one]

private lemma unitAddCircle_half_neg :
    -((1 / 2 : ℝ) : UnitAddCircle) = ((1 / 2 : ℝ) : UnitAddCircle) := by
  have h : ((1 / 2 : ℝ) : UnitAddCircle) + ((1 / 2 : ℝ) : UnitAddCircle) = 0 := by
    rw [← AddCircle.coe_add]; norm_num [unitAddCircle_coe_one]
  exact (eq_neg_iff_add_eq_zero.mpr h).symm

private lemma circleRep_neg_of_lt_half {z : UnitAddCircle} (hz : circleRep z < 1 / 2) :
    circleRep (-z) = -circleRep z := by
  have hmem := circleRep_mem z
  have heq : ((-circleRep z : ℝ) : UnitAddCircle) = -z := by
    rw [AddCircle.coe_neg, coe_circleRep]
  rw [← heq, circleRep_coe_of_mem (by linarith) (by linarith)]

private lemma circleRep_add_half_of_pos {z : UnitAddCircle} (hz : 0 < circleRep z) :
    circleRep (z + ((1 / 2 : ℝ) : UnitAddCircle)) = circleRep z - 1 / 2 := by
  have hmem := circleRep_mem z
  have heq : ((circleRep z - 1 / 2 : ℝ) : UnitAddCircle) = z + ((1 / 2 : ℝ) : UnitAddCircle) := by
    rw [AddCircle.coe_sub, coe_circleRep, sub_eq_add_neg, unitAddCircle_half_neg]
  rw [← heq, circleRep_coe_of_mem (by linarith) (by linarith)]

private lemma circleRep_add_half_of_nonpos {z : UnitAddCircle} (hz : circleRep z ≤ 0) :
    circleRep (z + ((1 / 2 : ℝ) : UnitAddCircle)) = circleRep z + 1 / 2 := by
  have hmem := circleRep_mem z
  have heq : ((circleRep z + 1 / 2 : ℝ) : UnitAddCircle) = z + ((1 / 2 : ℝ) : UnitAddCircle) := by
    rw [AddCircle.coe_add, coe_circleRep]
  rw [← heq, circleRep_coe_of_mem (by linarith) (by linarith)]

private lemma coe_sum_circleRep {ι : Type*} (s : Finset ι) (f : ι → UnitAddCircle) :
    ((∑ t ∈ s, circleRep (f t) : ℝ) : UnitAddCircle) = ∑ t ∈ s, f t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp only [Finset.sum_insert ha, AddCircle.coe_add, coe_circleRep, ih]

private noncomputable def b2Color (r : ℝ) : Fin 6 :=
  if r = 1 / 4 then 0
  else if r = -1 / 4 then 1
  else if 1 / 4 < r then 2
  else if r < -1 / 4 then 3
  else if 0 < r then 4
  else 5

private lemma b2Color_pos_iff {r : ℝ} :
    (b2Color r = 0 ∨ b2Color r = 2 ∨ b2Color r = 4) ↔ 0 < r := by
  dsimp only [b2Color]
  split_ifs with h1 h2 h3 h4 h5
  · exact ⟨fun _ ↦ by linarith, fun _ ↦ Or.inl rfl⟩
  · exact ⟨fun h ↦ by rcases h with h | h | h <;> simp_all, fun _ ↦ by linarith⟩
  · exact ⟨fun _ ↦ by linarith, fun _ ↦ Or.inr (Or.inl rfl)⟩
  · exact ⟨fun h ↦ by rcases h with h | h | h <;> simp_all, fun _ ↦ by linarith⟩
  · exact ⟨fun _ ↦ h5, fun _ ↦ Or.inr (Or.inr rfl)⟩
  · exact ⟨fun h ↦ by rcases h with h | h | h <;> simp_all, fun h ↦ absurd h h5⟩

private lemma b2Color_eq_zero_iff {r : ℝ} : b2Color r = 0 ↔ r = 1 / 4 := by
  dsimp only [b2Color]
  split_ifs with h1 h2 h3 h4 h5
  · exact ⟨fun _ ↦ h1, fun _ ↦ rfl⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ by linarith⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ by linarith⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ by linarith⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h h1⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h h1⟩

private lemma b2Color_eq_one_iff {r : ℝ} : b2Color r = 1 ↔ r = -1 / 4 := by
  dsimp only [b2Color]
  split_ifs with h1 h2 h3 h4 h5
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ by linarith⟩
  · exact ⟨fun _ ↦ h2, fun _ ↦ rfl⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ by linarith⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ by linarith⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h h2⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h h2⟩

private lemma b2Color_eq_two_iff {r : ℝ} : b2Color r = 2 ↔ 1 / 4 < r := by
  dsimp only [b2Color]
  split_ifs with h1 h2 h3 h4 h5
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ by linarith⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ by linarith⟩
  · exact ⟨fun _ ↦ h3, fun _ ↦ rfl⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ by linarith⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h h3⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h h3⟩

private lemma b2Color_eq_three_iff {r : ℝ} : b2Color r = 3 ↔ r < -1 / 4 := by
  dsimp only [b2Color]
  split_ifs with h1 h2 h3 h4 h5
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ by linarith⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ by linarith⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ by linarith⟩
  · exact ⟨fun _ ↦ h4, fun _ ↦ rfl⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h h4⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h h4⟩

private lemma b2Color_eq_four_iff {r : ℝ} : b2Color r = 4 ↔ 0 < r ∧ r < 1 / 4 := by
  dsimp only [b2Color]
  split_ifs with h1 h2 h3 h4 h5
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ by linarith⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ by linarith⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ by linarith⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ by linarith⟩
  · exact ⟨fun _ ↦ ⟨h5, lt_of_le_of_ne (not_lt.mp h3) h1⟩, fun _ ↦ rfl⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h.1 h5⟩

private lemma b2Color_eq_five_iff {r : ℝ} : b2Color r = 5 ↔ -1 / 4 < r ∧ r ≤ 0 := by
  dsimp only [b2Color]
  split_ifs with h1 h2 h3 h4 h5
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ by linarith⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ by linarith⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ by linarith⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ by linarith⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ by linarith⟩
  · exact ⟨fun _ ↦ ⟨lt_of_le_of_ne (not_lt.mp h4) (Ne.symm h2), not_lt.mp h5⟩, fun _ ↦ rfl⟩

private lemma exists_subset_sum_Ico_pos {F : Finset ℕ} {r : ℕ → ℝ} (hF : F.Nonempty)
    (hpos : ∀ t ∈ F, 0 < r t ∧ r t < 1 / 4) (hge : 1 / 4 ≤ ∑ t ∈ F, r t) :
    ∃ K ⊆ F, K.Nonempty ∧ 1 / 4 ≤ ∑ t ∈ K, r t ∧ ∑ t ∈ K, r t < 1 / 2 := by
  induction hn : F.card using Nat.strong_induction_on generalizing F with
  | ind n ih =>
    subst hn
    by_cases hlt : ∑ t ∈ F, r t < 1 / 2
    · exact ⟨F, Finset.Subset.rfl, hF, hge, hlt⟩
    · obtain ⟨t₀, ht₀⟩ := hF
      let F' : Finset ℕ := F.erase t₀
      have hcard : F'.card < F.card := Finset.card_erase_lt_of_mem ht₀
      have hsum' : ∑ t ∈ F', r t = (∑ t ∈ F, r t) - r t₀ := by
        have := Finset.add_sum_erase F r ht₀
        linarith
      have hge' : 1 / 4 ≤ ∑ t ∈ F', r t := by linarith [(hpos t₀ ht₀).2]
      have hF' : F'.Nonempty := by
        by_contra hem
        rw [Finset.not_nonempty_iff_eq_empty] at hem
        rw [hem, Finset.sum_empty] at hge'
        linarith
      obtain ⟨K, hKF', hKne, hK1, hK2⟩ :=
        ih F'.card hcard hF' (fun t ht ↦ hpos t (Finset.erase_subset _ _ ht)) hge' rfl
      exact ⟨K, hKF'.trans (Finset.erase_subset _ _), hKne, hK1, hK2⟩

private lemma b2_quarter_contra {G : Type*} [AddCommGroup G] {x : Stream' G} {F₀ : Finset ℕ}
    (hF₀_ne : F₀.Nonempty) (φ : G →+ UnitAddCircle) (hφ_zero : ∑ t ∈ F₀, φ (x.get t) = 0)
    (hφ_t : ∀ t ∈ F₀, circleRep (φ (x.get t)) = 1 / 4)
    (hφ_K : ∀ K ⊆ F₀, K.Nonempty → 2 • φ (∑ t ∈ K, x.get t) ≠ 0 →
      circleRep (φ (∑ t ∈ K, x.get t)) = 1 / 4) : False := by
  have hcard_le : F₀.card ≤ 2 := by
    by_contra hgt2
    have h3 : 3 ≤ F₀.card := by omega
    obtain ⟨K, hKF₀, hKcard⟩ := Finset.exists_subset_card_eq h3
    have hKne : K.Nonempty := Finset.card_pos.mp (by omega)
    have hterm : ∀ t ∈ K, φ (x.get t) = ((1 / 4 : ℝ) : UnitAddCircle) := fun t ht ↦ by
      rw [← coe_circleRep (φ (x.get t)), hφ_t t (hKF₀ ht)]
    have hKsum : φ (∑ t ∈ K, x.get t) = ((-1 / 4 : ℝ) : UnitAddCircle) := by
      rw [map_sum, Finset.sum_congr rfl hterm, Finset.sum_const, hKcard, ← AddCircle.coe_nsmul,
        nsmul_eq_mul, Nat.cast_ofNat]
      have hdiff : ((3 : ℝ) * (1 / 4 : ℝ)) - 1 = -1 / 4 := by norm_num
      rw [← hdiff, AddCircle.coe_sub, unitAddCircle_coe_one, sub_zero]
    have h2ne : 2 • φ (∑ t ∈ K, x.get t) ≠ 0 := by
      rw [hKsum, two_nsmul, ← AddCircle.coe_add]
      intro h0
      obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h0
      have hn' : (n : ℝ) = -1 / 2 := by
        have hn1 : (n : ℝ) = -1 / 4 + -1 / 4 := by simpa [zsmul_one] using hn
        linarith
      have hlt : (-1 : ℤ) < n := by exact_mod_cast (by linarith : (-1 : ℝ) < (n : ℝ))
      have hle : n ≤ (0 : ℤ) := by exact_mod_cast (by linarith : (n : ℝ) ≤ (0 : ℝ))
      have : n = 0 := by omega
      subst this; norm_num at hn'
    have hrep := hφ_K K hKF₀ hKne h2ne
    rw [hKsum, circleRep_coe_of_mem (by norm_num) (by norm_num)] at hrep
    norm_num at hrep
  have hterm : ∀ t ∈ F₀, φ (x.get t) = ((1 / 4 : ℝ) : UnitAddCircle) := fun t ht ↦ by
    rw [← coe_circleRep (φ (x.get t)), hφ_t t ht]
  have hval : (0 : UnitAddCircle) = F₀.card • ((1 / 4 : ℝ) : UnitAddCircle) := by
    rw [← hφ_zero, Finset.sum_congr rfl hterm, Finset.sum_const]
  have hcard_pos := Finset.card_pos.mpr hF₀_ne
  have hcases : F₀.card = 1 ∨ F₀.card = 2 := by omega
  rcases hcases with hc1 | hc2
  · rw [hc1, one_smul] at hval
    have hrep : (0 : ℝ) = 1 / 4 := by
      calc (0 : ℝ) = circleRep (0 : UnitAddCircle) := (circleRep_eq_zero_iff.mpr rfl).symm
        _ = circleRep ((1 / 4 : ℝ) : UnitAddCircle) := congrArg circleRep hval
        _ = 1 / 4 := circleRep_coe_of_mem (by norm_num) (by norm_num)
    norm_num at hrep
  · rw [hc2, two_nsmul, ← AddCircle.coe_add] at hval
    have hrep : (0 : ℝ) = 1 / 2 := by
      calc (0 : ℝ) = circleRep (0 : UnitAddCircle) := (circleRep_eq_zero_iff.mpr rfl).symm
        _ = circleRep ((1 / 2 : ℝ) : UnitAddCircle) := by
          rw [show (1 / 2 : ℝ) = 1 / 4 + 1 / 4 by norm_num]; exact congrArg circleRep hval
        _ = 1 / 2 := circleRep_coe_of_mem (by norm_num) le_rfl
    norm_num at hrep

private lemma b2_gt_quarter_contra {G : Type*} [AddCommGroup G] {x : Stream' G} {F₀ : Finset ℕ}
    (hF₀_ne : F₀.Nonempty) (φ : G →+ UnitAddCircle) (hφ_zero : ∑ t ∈ F₀, φ (x.get t) = 0)
    (hφ_t : ∀ t ∈ F₀, 1 / 4 < circleRep (φ (x.get t)) ∧ circleRep (φ (x.get t)) < 1 / 2)
    (hφ_K : ∀ K ⊆ F₀, K.Nonempty → 2 • φ (∑ t ∈ K, x.get t) ≠ 0 →
      1 / 4 < circleRep (φ (∑ t ∈ K, x.get t)) ∧
        circleRep (φ (∑ t ∈ K, x.get t)) < 1 / 2) : False := by
  by_cases hcard1 : F₀.card = 1
  · obtain ⟨t₁, ht₁_eq⟩ := Finset.card_eq_one.mp hcard1
    have ht₁ : t₁ ∈ F₀ := ht₁_eq ▸ Finset.mem_singleton_self t₁
    rw [ht₁_eq, Finset.sum_singleton] at hφ_zero
    have hr0 := circleRep_eq_zero_iff.mpr hφ_zero
    linarith [(hφ_t t₁ ht₁).1]
  · have hgt1 : 1 < F₀.card := lt_of_le_of_ne (Finset.card_pos.mpr hF₀_ne) (Ne.symm hcard1)
    obtain ⟨t₁, ht₁, t₂, ht₂, ht12⟩ := Finset.one_lt_card.mp hgt1
    let K : Finset ℕ := {t₁, t₂}
    have hKF₀ : K ⊆ F₀ := by
      intro t ht
      rcases Finset.mem_insert.mp ht with rfl | h
      · exact ht₁
      · exact Finset.mem_singleton.mp h ▸ ht₂
    have hKne : K.Nonempty := ⟨t₁, Finset.mem_insert_self _ _⟩
    obtain ⟨hlo₁, hhi₁⟩ := hφ_t t₁ ht₁
    obtain ⟨hlo₂, hhi₂⟩ := hφ_t t₂ ht₂
    have hKsum_val : ∑ t ∈ K, x.get t = x.get t₁ + x.get t₂ := Finset.sum_pair ht12
    have hsum_rep :
        ((circleRep (φ (x.get t₁)) + circleRep (φ (x.get t₂)) - 1 : ℝ) : UnitAddCircle) =
          φ (∑ t ∈ K, x.get t) := by
      rw [hKsum_val, map_add, AddCircle.coe_sub, AddCircle.coe_add, coe_circleRep,
        coe_circleRep, unitAddCircle_coe_one, sub_zero]
    have hrep_eq : circleRep (φ (∑ t ∈ K, x.get t)) =
        circleRep (φ (x.get t₁)) + circleRep (φ (x.get t₂)) - 1 := by
      rw [← hsum_rep]; exact circleRep_coe_of_mem (by linarith) (by linarith)
    have h2ne : 2 • φ (∑ t ∈ K, x.get t) ≠ 0 := by
      intro h0
      rcases two_nsmul_unitAddCircle_eq_zero_iff.mp h0 with heq | heq <;> linarith
    linarith [(hφ_K K hKF₀ hKne h2ne).1]

private lemma b2_lt_quarter_contra {G : Type*} [AddCommGroup G] {x : Stream' G} {F₀ : Finset ℕ}
    (hF₀_ne : F₀.Nonempty) (φ : G →+ UnitAddCircle) (hφ_zero : ∑ t ∈ F₀, φ (x.get t) = 0)
    (hφ_t : ∀ t ∈ F₀, 0 < circleRep (φ (x.get t)) ∧ circleRep (φ (x.get t)) < 1 / 4)
    (hφ_K : ∀ K ⊆ F₀, K.Nonempty → 2 • φ (∑ t ∈ K, x.get t) ≠ 0 →
      0 < circleRep (φ (∑ t ∈ K, x.get t)) ∧
        circleRep (φ (∑ t ∈ K, x.get t)) < 1 / 4) : False := by
  have hsum_lt_qtr : ∑ t ∈ F₀, circleRep (φ (x.get t)) < 1 / 4 := by
    by_contra hge
    push Not at hge
    obtain ⟨K, hKF₀, hKne, hK1, hK2⟩ := exists_subset_sum_Ico_pos hF₀_ne hφ_t hge
    have hsum_coe : ((∑ t ∈ K, circleRep (φ (x.get t)) : ℝ) : UnitAddCircle) =
        φ (∑ t ∈ K, x.get t) := by
      rw [map_sum, coe_sum_circleRep]
    have hrep_eq : circleRep (φ (∑ t ∈ K, x.get t)) =
        ∑ t ∈ K, circleRep (φ (x.get t)) := by
      rw [← hsum_coe]; exact circleRep_coe_of_mem (by linarith) (by linarith)
    have h2ne : 2 • φ (∑ t ∈ K, x.get t) ≠ 0 := by
      intro h0
      rcases two_nsmul_unitAddCircle_eq_zero_iff.mp h0 with heq | heq <;> linarith
    linarith [(hφ_K K hKF₀ hKne h2ne).2]
  have hsum_pos : 0 < ∑ t ∈ F₀, circleRep (φ (x.get t)) :=
    Finset.sum_pos (fun t ht ↦ (hφ_t t ht).1) hF₀_ne
  have hcoe_F₀ : ((∑ t ∈ F₀, circleRep (φ (x.get t)) : ℝ) : UnitAddCircle) = 0 := by
    rw [coe_sum_circleRep, hφ_zero]
  have hrep_0 : ∑ t ∈ F₀, circleRep (φ (x.get t)) = 0 := by
    calc ∑ t ∈ F₀, circleRep (φ (x.get t))
        = circleRep ((∑ t ∈ F₀, circleRep (φ (x.get t)) : ℝ) : UnitAddCircle) :=
          (circleRep_coe_of_mem (by linarith) (by linarith)).symm
      _ = circleRep (0 : UnitAddCircle) := congrArg circleRep hcoe_F₀
      _ = 0 := circleRep_eq_zero_iff.mpr rfl
  linarith

private lemma exists_tail_fs_of_two_smul_ne_zero {G : Type*} [AddCommGroup G] [Countable G]
    {U : Ultrafilter G} (hU : U.IsStronglySummable)
    (hker : ∀ χ : G →+ UnitAddCircle, {g : G | χ g = 0} ∈ U)
    (h2 : {g : G | 2 • g ≠ 0} ∈ U) (A : Set G) (hA : A ∈ U) :
    ∃ x : Stream' G, (∀ m : ℕ, {g : G | Hindman.FS (x.drop m) g} ∈ U) ∧
      ∀ g : G, Hindman.FS x g → g ∈ A := by
  classical
  have hne2 : Nonempty {g : G | 2 • g ≠ 0} :=
    ⟨⟨(Ultrafilter.nonempty_of_mem h2).some, (Ultrafilter.nonempty_of_mem h2).some_mem⟩⟩
  obtain ⟨enum, henum⟩ := exists_surjective_nat {g : G | 2 • g ≠ 0}
  have hchar : ∀ n : ℕ, ∃ χ : G →+ UnitAddCircle, 2 • χ (enum n).1 ≠ 0 := by
    intro n
    set gn : G := (enum n).1
    have hgn : 2 • gn ≠ 0 := (enum n).2
    have hnmem : 2 • gn ∉ (0 : Unit →+ G).range := by
      rintro ⟨_, h0⟩
      exact hgn (by simpa using h0.symm)
    rw [AddMonoidHom.mem_range_iff_forall_characterModule] at hnmem
    push Not at hnmem
    obtain ⟨χ₀, _, hχ₀⟩ := hnmem
    refine ⟨ratToUnitAddCircle.comp χ₀, fun heq ↦ hχ₀ (ratToUnitAddCircle_injective ?_)⟩
    rw [map_nsmul, map_nsmul, map_zero]
    exact heq
  choose ψ hψ using hchar
  have hnu_ex : ∀ g : G, 2 • g ≠ 0 → ∃ n : ℕ, 2 • ψ n g ≠ 0 := by
    intro g hg
    obtain ⟨n, hn⟩ := henum ⟨g, hg⟩
    exact ⟨n, by simpa [hn] using hψ n⟩
  let nu : G → ℕ := fun g ↦ if hg : 2 • g ≠ 0 then Nat.find (hnu_ex g hg) else 0
  have hnu_spec : ∀ {g : G}, 2 • g ≠ 0 → 2 • ψ (nu g) g ≠ 0 := by
    intro g hg
    simpa [nu, hg] using Nat.find_spec (hnu_ex g hg)
  have hnu_min : ∀ {g : G}, 2 • g ≠ 0 → ∀ {k : ℕ}, k < nu g → 2 • ψ k g = 0 := by
    intro g hg k hk
    have hk' : k < Nat.find (hnu_ex g hg) := by simpa [nu, hg] using hk
    exact not_not.mp (Nat.find_min (hnu_ex g hg) hk')
  have hnu_eq_of_lt : ∀ {g₁ g₂ : G}, 2 • g₁ ≠ 0 → 2 • g₂ ≠ 0 → 2 • (g₁ + g₂) ≠ 0 →
      nu g₁ < nu g₂ → nu (g₁ + g₂) = nu g₁ := by
    intro g₁ g₂ hg₁ hg₂ hg₁₂ hlt
    have hnu12 : nu (g₁ + g₂) = Nat.find (hnu_ex (g₁ + g₂) hg₁₂) := by
      dsimp only [nu]; split_ifs; rfl
    rw [hnu12]
    refine (Nat.find_eq_iff (hnu_ex (g₁ + g₂) hg₁₂)).mpr ⟨?_, fun k hk ↦ ?_⟩
    · have h1 : 2 • ψ (nu g₁) g₁ ≠ 0 := hnu_spec hg₁
      have h2 : 2 • ψ (nu g₁) g₂ = 0 := hnu_min hg₂ hlt
      rw [map_add, smul_add, h2, add_zero]
      exact h1
    · have h1 : 2 • ψ k g₁ = 0 := hnu_min hg₁ hk
      have h2 : 2 • ψ k g₂ = 0 := hnu_min hg₂ (lt_trans hk hlt)
      rw [map_add, smul_add, h1, h2, add_zero]
      simp
  let color : G → Fin 6 := fun g ↦ b2Color (circleRep (ψ (nu g) g))
  obtain ⟨col, hcol⟩ := exists_color_mem U color
  let B : Set G := A ∩ {g : G | 2 • g ≠ 0} ∩ {g : G | color g = col}
  have hB : B ∈ U := Filter.inter_mem (Filter.inter_mem hA h2) hcol
  obtain ⟨x, _, hx_sub, hx_mem⟩ := (isStronglySummable_iff.mp hU) B hB
  have hx_prop : ∀ {g : G}, Hindman.FS x g →
      g ∈ A ∧ 2 • g ≠ 0 ∧ color g = col ∧
        -1 / 2 < circleRep (ψ (nu g) g) ∧ circleRep (ψ (nu g) g) < 1 / 2 ∧
        circleRep (ψ (nu g) g) ≠ 0 := by
    intro g hg
    obtain ⟨⟨hgA, hg2⟩, hgc⟩ := hx_sub g hg
    have hmem := circleRep_mem (ψ (nu g) g)
    have h2ne : 2 • ψ (nu g) g ≠ 0 := hnu_spec hg2
    have hne0 : circleRep (ψ (nu g) g) ≠ 0 :=
      fun h0 ↦ h2ne (two_nsmul_unitAddCircle_eq_zero_iff.mpr (Or.inl h0))
    have hne_half : circleRep (ψ (nu g) g) ≠ 1 / 2 :=
      fun h0 ↦ h2ne (two_nsmul_unitAddCircle_eq_zero_iff.mpr (Or.inr h0))
    exact ⟨hgA, hg2, hgc, hmem.1, lt_of_le_of_ne hmem.2 hne_half, hne0⟩
  have hpsi_zero : ∀ {i k : ℕ}, nu (x.get i) < nu (x.get k) →
      ψ (nu (x.get i)) (x.get k) = 0 := by
    intro i k hlt
    have hi_fs : Hindman.FS x (x.get i) := fs_get_mem x i
    have hk_fs : Hindman.FS x (x.get k) := fs_get_mem x k
    have hik_ne : i ≠ k := fun h ↦ by subst h; exact lt_irrefl _ hlt
    have hik_fs : Hindman.FS x (x.get i + x.get k) := by
      rcases lt_or_gt_of_ne hik_ne with h | h
      · exact fs_pair_mem x h
      · rw [add_comm]; exact fs_pair_mem x h
    obtain ⟨_, hi2, hic, _, _, hi_ne0⟩ := hx_prop hi_fs
    obtain ⟨_, hk2, _, _, _, _⟩ := hx_prop hk_fs
    obtain ⟨_, hik2, hikc, _, _, _⟩ := hx_prop hik_fs
    have h2k : 2 • ψ (nu (x.get i)) (x.get k) = 0 := hnu_min hk2 hlt
    rcases two_nsmul_unitAddCircle_eq_zero_iff.mp h2k with hk0 | hk_half
    · exact circleRep_eq_zero_iff.mp hk0
    · exfalso
      have hk_val : ψ (nu (x.get i)) (x.get k) = ((1 / 2 : ℝ) : UnitAddCircle) :=
        circleRep_eq_half_iff.mp hk_half
      have hnu_eq : nu (x.get i + x.get k) = nu (x.get i) := hnu_eq_of_lt hi2 hk2 hik2 hlt
      have hsum_val : ψ (nu (x.get i + x.get k)) (x.get i + x.get k) =
          ψ (nu (x.get i)) (x.get i) + ((1 / 2 : ℝ) : UnitAddCircle) := by
        rw [hnu_eq, map_add, hk_val]
      have hcol_eq : b2Color (circleRep (ψ (nu (x.get i + x.get k)) (x.get i + x.get k))) =
          b2Color (circleRep (ψ (nu (x.get i)) (x.get i))) := hikc.trans hic.symm
      rw [hsum_val] at hcol_eq
      rcases lt_or_gt_of_ne hi_ne0 with hneg | hpos
      · have hrep := circleRep_add_half_of_nonpos hneg.le
        rw [hrep] at hcol_eq
        have hsgn1 : (b2Color (circleRep (ψ (nu (x.get i)) (x.get i)) + 1 / 2) = 0 ∨
            b2Color (circleRep (ψ (nu (x.get i)) (x.get i)) + 1 / 2) = 2 ∨
            b2Color (circleRep (ψ (nu (x.get i)) (x.get i)) + 1 / 2) = 4) :=
          b2Color_pos_iff.mpr (by linarith)
        rw [hcol_eq] at hsgn1
        linarith [b2Color_pos_iff.mp hsgn1]
      · have hrep := circleRep_add_half_of_pos hpos
        rw [hrep] at hcol_eq
        have hsgn1 : (b2Color (circleRep (ψ (nu (x.get i)) (x.get i))) = 0 ∨
            b2Color (circleRep (ψ (nu (x.get i)) (x.get i))) = 2 ∨
            b2Color (circleRep (ψ (nu (x.get i)) (x.get i))) = 4) := b2Color_pos_iff.mpr hpos
        rw [← hcol_eq] at hsgn1
        linarith [b2Color_pos_iff.mp hsgn1]
  refine ⟨x, fun m ↦ ?_, fun g hg ↦ (hx_prop hg).1⟩
  let M : ℕ := 1 + (Finset.range m).sup (fun i ↦ nu (x.get i))
  have hLM : (⋂ i ∈ Finset.range M, {g : G | ψ i g = 0}) ∈ U :=
    (Filter.biInter_mem (Finset.range M).finite_toSet).mpr fun i _ ↦ hker (ψ i)
  refine Filter.mem_of_superset (Filter.inter_mem hx_mem hLM) fun g ⟨hg_fs, hg_L⟩ ↦ ?_
  obtain ⟨F, hF_ne, hF_sum⟩ := Hindman.fs_iff_exists_finsetSum.mp hg_fs
  suffices hge_m : ∀ t ∈ F, m ≤ t by
    let F' : Finset ℕ := F.image (fun t ↦ t - m)
    have hF'_ne : F'.Nonempty := hF_ne.image _
    refine Hindman.fs_iff_exists_finsetSum.mpr ⟨F', hF'_ne, ?_⟩
    rw [Finset.sum_image (fun a ha b hb _ ↦ by
      have ha' := hge_m a ha; have hb' := hge_m b hb; omega)]
    rw [← hF_sum]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [Stream'.get_drop, Nat.add_sub_of_le (hge_m t ht)]
  by_contra hlt_m
  push Not at hlt_m
  obtain ⟨t_bad, ht_bad, ht_bad_lt⟩ := hlt_m
  let n₀ : ℕ := F.inf' hF_ne (fun t ↦ nu (x.get t))
  have hn₀_lt_M : n₀ < M := by
    have hle1 : n₀ ≤ nu (x.get t_bad) := Finset.inf'_le (fun t ↦ nu (x.get t)) ht_bad
    have hle2 : nu (x.get t_bad) ≤ (Finset.range m).sup (fun i ↦ nu (x.get i)) :=
      Finset.le_sup (f := fun i ↦ nu (x.get i)) (Finset.mem_range.mpr ht_bad_lt)
    omega
  have hg_psi0 : ψ n₀ g = 0 := Set.mem_iInter₂.mp hg_L n₀ (Finset.mem_range.mpr hn₀_lt_M)
  let F₀ : Finset ℕ := F.filter (fun t ↦ nu (x.get t) = n₀)
  obtain ⟨t₀, ht₀F, ht₀_eq⟩ := Finset.exists_mem_eq_inf' hF_ne (fun t ↦ nu (x.get t))
  have hF₀_ne : F₀.Nonempty := ⟨t₀, Finset.mem_filter.mpr ⟨ht₀F, ht₀_eq.symm⟩⟩
  have hF₀_sub : F₀ ⊆ F := Finset.filter_subset _ _
  have hsum_F₀ : ∑ t ∈ F₀, ψ n₀ (x.get t) = 0 := by
    rw [← hg_psi0, ← hF_sum, map_sum, ← Finset.sum_sdiff hF₀_sub]
    have hrest : ∑ t ∈ F \ F₀, ψ n₀ (x.get t) = 0 := by
      refine Finset.sum_eq_zero fun t ht ↦ ?_
      obtain ⟨htF, ht_nmem⟩ := Finset.mem_sdiff.mp ht
      have hne_n₀ : nu (x.get t) ≠ n₀ := fun heq ↦ ht_nmem (Finset.mem_filter.mpr ⟨htF, heq⟩)
      have hle_t : n₀ ≤ nu (x.get t) := Finset.inf'_le (fun u ↦ nu (x.get u)) htF
      have hlt_t : nu (x.get t₀) < nu (x.get t) := by rw [← ht₀_eq]; omega
      simpa only [← ht₀_eq] using hpsi_zero hlt_t
    rw [hrest, zero_add]
  have hF₀_fs : ∀ {K : Finset ℕ}, K ⊆ F₀ → K.Nonempty → Hindman.FS x (∑ t ∈ K, x.get t) :=
    fun _ hKne ↦ Hindman.fs_iff_exists_finsetSum.mpr ⟨_, hKne, rfl⟩
  have hF₀_nu : ∀ {K : Finset ℕ}, K ⊆ F₀ → K.Nonempty →
      (∀ j < n₀, 2 • ψ j (∑ t ∈ K, x.get t) = 0) := by
    intro K hKF₀ _ j hj
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_eq_zero fun t ht ↦ ?_
    have ht_nu : nu (x.get t) = n₀ := (Finset.mem_filter.mp (hKF₀ ht)).2
    exact hnu_min (hx_prop (fs_get_mem x t)).2.1 (ht_nu ▸ hj)
  have hF₀_rep : ∀ {K : Finset ℕ}, K ⊆ F₀ → K.Nonempty →
      2 • ψ n₀ (∑ t ∈ K, x.get t) ≠ 0 →
      nu (∑ t ∈ K, x.get t) = n₀ ∧
        b2Color (circleRep (ψ n₀ (∑ t ∈ K, x.get t))) = col ∧
        circleRep (ψ n₀ (∑ t ∈ K, x.get t)) < 1 / 2 := by
    intro K hKF₀ hKne h2ne
    obtain ⟨_, hK2, hKcol, _, hKhi, _⟩ := hx_prop (hF₀_fs hKF₀ hKne)
    have hnuK : nu (∑ t ∈ K, x.get t) = n₀ := by
      have hnuK' : nu (∑ t ∈ K, x.get t) = Nat.find (hnu_ex _ hK2) := by
        dsimp only [nu]; split_ifs; rfl
      rw [hnuK']
      exact (Nat.find_eq_iff (hnu_ex _ hK2)).mpr
        ⟨h2ne, fun j hj ↦ not_not.mpr (hF₀_nu hKF₀ hKne j hj)⟩
    dsimp only [color] at hKcol
    rw [hnuK] at hKcol hKhi
    exact ⟨hnuK, hKcol, hKhi⟩
  have hr_spec : ∀ t ∈ F₀,
      b2Color (circleRep (ψ n₀ (x.get t))) = col ∧
        -1 / 2 < circleRep (ψ n₀ (x.get t)) ∧
        circleRep (ψ n₀ (x.get t)) < 1 / 2 ∧
        circleRep (ψ n₀ (x.get t)) ≠ 0 := by
    intro t ht
    have htnu : nu (x.get t) = n₀ := (Finset.mem_filter.mp ht).2
    obtain ⟨_, _, htc, hlo, hhi, hne0⟩ := hx_prop (fs_get_mem x t)
    dsimp only [color] at htc
    rw [htnu] at htc hlo hhi hne0
    exact ⟨htc, hlo, hhi, hne0⟩
  have hneg_sum : ∑ t ∈ F₀, (-ψ n₀) (x.get t) = 0 := by
    simp only [AddMonoidHom.neg_apply, Finset.sum_neg_distrib, hsum_F₀, neg_zero]
  have hneg_2ne : ∀ K, 2 • (-ψ n₀) (∑ t ∈ K, x.get t) ≠ 0 → 2 • ψ n₀ (∑ t ∈ K, x.get t) ≠ 0 :=
    fun K h h0 ↦ h (by rw [AddMonoidHom.neg_apply, smul_neg, h0, neg_zero])
  fin_cases col
  · exact b2_quarter_contra hF₀_ne (ψ n₀) hsum_F₀
      (fun t ht ↦ b2Color_eq_zero_iff.mp (hr_spec t ht).1)
      (fun K hK hKne h2ne ↦ b2Color_eq_zero_iff.mp (hF₀_rep hK hKne h2ne).2.1)
  · exact b2_quarter_contra hF₀_ne (-ψ n₀) hneg_sum
      (fun t ht ↦ by
        obtain ⟨hc, _, hhi, _⟩ := hr_spec t ht
        rw [AddMonoidHom.neg_apply, circleRep_neg_of_lt_half hhi, b2Color_eq_one_iff.mp hc]
        norm_num)
      (fun K hK hKne h2ne ↦ by
        obtain ⟨_, hc, hhi⟩ := hF₀_rep hK hKne (hneg_2ne K h2ne)
        rw [AddMonoidHom.neg_apply, circleRep_neg_of_lt_half hhi, b2Color_eq_one_iff.mp hc]
        norm_num)
  · exact b2_gt_quarter_contra hF₀_ne (ψ n₀) hsum_F₀
      (fun t ht ↦ ⟨b2Color_eq_two_iff.mp (hr_spec t ht).1, (hr_spec t ht).2.2.1⟩)
      (fun K hK hKne h2ne ↦
        ⟨b2Color_eq_two_iff.mp (hF₀_rep hK hKne h2ne).2.1, (hF₀_rep hK hKne h2ne).2.2⟩)
  · exact b2_gt_quarter_contra hF₀_ne (-ψ n₀) hneg_sum
      (fun t ht ↦ by
        obtain ⟨hc, hlo, hhi, _⟩ := hr_spec t ht
        rw [AddMonoidHom.neg_apply, circleRep_neg_of_lt_half hhi]
        have hlt := b2Color_eq_three_iff.mp hc
        exact ⟨by linarith, by linarith⟩)
      (fun K hK hKne h2ne ↦ by
        obtain ⟨_, hc, hhi⟩ := hF₀_rep hK hKne (hneg_2ne K h2ne)
        have hlo := (circleRep_mem (ψ n₀ (∑ t ∈ K, x.get t))).1
        rw [AddMonoidHom.neg_apply, circleRep_neg_of_lt_half hhi]
        have hlt := b2Color_eq_three_iff.mp hc
        exact ⟨by linarith, by linarith⟩)
  · exact b2_lt_quarter_contra hF₀_ne (ψ n₀) hsum_F₀
      (fun t ht ↦ b2Color_eq_four_iff.mp (hr_spec t ht).1)
      (fun K hK hKne h2ne ↦ b2Color_eq_four_iff.mp (hF₀_rep hK hKne h2ne).2.1)
  · exact b2_lt_quarter_contra hF₀_ne (-ψ n₀) hneg_sum
      (fun t ht ↦ by
        obtain ⟨hc, _, hhi, hne0⟩ := hr_spec t ht
        rw [AddMonoidHom.neg_apply, circleRep_neg_of_lt_half hhi]
        obtain ⟨h1, h2⟩ := b2Color_eq_five_iff.mp hc
        exact ⟨by linarith [lt_of_le_of_ne h2 hne0], by linarith⟩)
      (fun K hK hKne h2ne ↦ by
        obtain ⟨_, hc, hhi⟩ := hF₀_rep hK hKne (hneg_2ne K h2ne)
        have h2ne' : 2 • ψ n₀ (∑ t ∈ K, x.get t) ≠ 0 := hneg_2ne K h2ne
        have hne0 : circleRep (ψ n₀ (∑ t ∈ K, x.get t)) ≠ 0 := fun h0 ↦
          h2ne' (two_nsmul_unitAddCircle_eq_zero_iff.mpr (Or.inl h0))
        rw [AddMonoidHom.neg_apply, circleRep_neg_of_lt_half hhi]
        obtain ⟨h1, h2⟩ := b2Color_eq_five_iff.mp hc
        exact ⟨by linarith [lt_of_le_of_ne h2 hne0], by linarith⟩)

/-- Every strongly summable ultrafilter on a countable Abelian group is idempotent.
(Hindman--Protasov--Strauss 1998, Theorem 2.3.) -/
theorem IsStronglySummable.add_self_of_countable {G : Type*} [AddCommGroup G] [Countable G]
    {U : Ultrafilter G} (hU : U.IsStronglySummable) : U + U = U := by
  by_cases hchar : ∃ χ : G →+ UnitAddCircle, {g : G | χ g ≠ 0} ∈ U
  · obtain ⟨χ, hχ⟩ := hchar
    exact isIdempotent_of_forall_drop_fs (exists_tail_fs_of_char_ne_zero hU χ hχ)
  · push Not at hchar
    have hker : ∀ χ : G →+ UnitAddCircle, {g : G | χ g = 0} ∈ U := fun χ ↦ by
      rcases Ultrafilter.mem_or_compl_mem U {g : G | χ g = 0} with h | hc
      · exact h
      · exact absurd hc (hchar χ)
    rcases Ultrafilter.mem_or_compl_mem U {g : G | 2 • g = 0} with h2 | h2c
    · exact add_self_of_two_torsion_mem hU h2
    · exact isIdempotent_of_forall_drop_fs (exists_tail_fs_of_two_smul_ne_zero hU hker h2c)

end CountableAbelianGroup

section TransportAndExistence

@[to_additive]
private lemma map_mul_of_mulHom {S T : Type*} [Semigroup S] [Semigroup T] (f : S →ₙ* T)
    (p q : Ultrafilter S) : (p * q).map f = p.map f * q.map f := by
  refine Ultrafilter.ext fun A ↦ ?_
  change (∀ᶠ x in ↑(p * q), f x ∈ A) ↔ (∀ᶠ y in ↑(p.map f * q.map f), y ∈ A)
  simp only [Ultrafilter.eventually_mul, Ultrafilter.coe_map, Filter.eventually_map, map_mul]

@[to_additive fs_exists_of_map_aux]
private lemma fp_exists_of_map_aux {S T : Type*} [Semigroup S] [Semigroup T] (f : S →ₙ* T)
    {y : Stream' T} {t : T} (h : Hindman.FP y t) :
    ∀ (x : Stream' S), y = x.map f → ∃ s : S, Hindman.FP x s ∧ f s = t := by
  induction h with
  | head b => exact fun x hy ↦ ⟨x.head, Hindman.FP.head x, by rw [hy]; rfl⟩
  | of_tail b m _ ih =>
    intro x hy
    obtain ⟨s, hs, hfs⟩ := ih x.tail (by rw [hy]; rfl)
    exact ⟨s, Hindman.FP.of_tail x s hs, hfs⟩
  | cons b m _ ih =>
    intro x hy
    obtain ⟨s, hs, hfs⟩ := ih x.tail (by rw [hy]; rfl)
    exact ⟨x.head * s, Hindman.FP.cons x s hs, by rw [map_mul, hfs, hy]; rfl⟩

private lemma ultrafilter_map_injective {α β : Type*} {f : α → β} (hf : Function.Injective f) :
    Function.Injective (Ultrafilter.map f) := by
  intro p q hpq
  ext A
  have h1 : A ∈ p ↔ f '' A ∈ p.map f := by
    rw [Ultrafilter.mem_map, Set.preimage_image_eq A hf]
  have h2 : A ∈ q ↔ f '' A ∈ q.map f := by
    rw [Ultrafilter.mem_map, Set.preimage_image_eq A hf]
  rw [h1, hpq, ← h2]

/-- The pushforward of a strongly productive ultrafilter along an injective semigroup homomorphism
is strongly productive. -/
@[to_additive
  /-- The pushforward of a strongly summable ultrafilter along an injective additive semigroup
  homomorphism is strongly summable. -/]
theorem IsStronglyProductive.map_of_injective {S T : Type*} [Semigroup S] [Semigroup T]
    {U : Ultrafilter S} (hU : U.IsStronglyProductive) (f : S →ₙ* T)
    (hf : Function.Injective f) : (U.map f).IsStronglyProductive := by
  rw [isStronglyProductive_iff]
  intro A hA
  obtain ⟨x, hinv, hx_sub, hx_mem⟩ :=
    (isStronglyProductive_iff.mp hU) (f ⁻¹' A) (Ultrafilter.mem_map.mp hA)
  refine ⟨x.map f, fun m n hmn ↦ hinv (hf hmn), ?_, ?_⟩
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := fp_exists_of_map_aux f ht x rfl
    exact hx_sub s hs
  · have hsub : {s : S | Hindman.FP x s} ⊆ f ⁻¹' {t : T | Hindman.FP (x.map f) t} :=
      fun s hs ↦ Hindman.FP.map f hs
    exact Ultrafilter.mem_map.mpr (Filter.mem_of_superset hx_mem hsub)

/-- Every strongly summable ultrafilter on `ℕ+` is idempotent. -/
theorem IsStronglySummable.add_self_pnat {U : Ultrafilter ℕ+} (hU : U.IsStronglySummable) :
    U + U = U := by
  let f : ℕ+ →ₙ+ ℤ :=
    { toFun := fun n ↦ (n : ℤ)
      map_add' := fun a b ↦ by simp only [PNat.add_coe, Nat.cast_add] }
  have hf : Function.Injective f := fun _ _ h ↦ PNat.coe_inj.mp (Int.ofNat.inj h)
  have hV : (U.map f).IsStronglySummable := hU.map_of_injective f hf
  have hVid := hV.add_self_of_countable
  rw [← map_add_of_addHom f U U] at hVid
  exact ultrafilter_map_injective hf hVid

/-- Every strongly summable ultrafilter on `ℕ` is idempotent. -/
theorem IsStronglySummable.add_self_nat {U : Ultrafilter ℕ} (hU : U.IsStronglySummable) :
    U + U = U := by
  let f : ℕ →ₙ+ ℤ :=
    { toFun := fun n ↦ (n : ℤ)
      map_add' := fun a b ↦ Int.natCast_add a b }
  have hf : Function.Injective f := Nat.cast_injective
  have hV : (U.map f).IsStronglySummable := hU.map_of_injective f hf
  have hVid := hV.add_self_of_countable
  rw [← map_add_of_addHom f U U] at hVid
  exact ultrafilter_map_injective hf hVid

/-- On any additive commutative group `G`, the negation `U.map (- ·)` of a strongly summable
ultrafilter `U` is strongly summable. -/
theorem IsStronglySummable.map_neg {G : Type*} [AddCommGroup G] {U : Ultrafilter G}
    (hU : U.IsStronglySummable) : (U.map (- ·)).IsStronglySummable := by
  let negHom : G →ₙ+ G :=
    { toFun := (- ·)
      map_add' := fun a b ↦ neg_add a b }
  exact hU.map_of_injective negHom neg_injective

/-- Every strongly summable ultrafilter `U : Ultrafilter ℤ` satisfies either `Set.Ici 1 ∈ U` or
`Set.Iic (-1) ∈ U`. -/
theorem IsStronglySummable.ici_one_or_iic_neg_one_mem {U : Ultrafilter ℤ}
    (hU : U.IsStronglySummable) : Set.Ici (1 : ℤ) ∈ U ∨ Set.Iic (-1 : ℤ) ∈ U := by
  have h0c : ({0} : Set ℤ)ᶜ ∈ U := by
    rw [Ultrafilter.compl_mem_iff_notMem]
    exact fun h0 ↦ (mem_remainderSet_iff_not_mem_of_finite.mp hU.mem_remainderSet)
      {0} (Set.finite_singleton 0) h0
  have hunion : ({0} : Set ℤ)ᶜ = Set.Ici (1 : ℤ) ∪ Set.Iic (-1 : ℤ) := by
    ext z; simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_union, Set.mem_Ici,
      Set.mem_Iic]; omega
  rw [hunion] at h0c
  exact (Ultrafilter.union_mem_iff.mp h0c)

end TransportAndExistence

end Ultrafilter
