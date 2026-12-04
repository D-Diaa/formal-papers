/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.CategoryTheory.Abelian.DiamondCategory

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Moment Convergence in Diamond Categories

This module establishes analytic and probabilistic convergence tools for the categorical moment
method in diamond categories: discrete Scheffé convergence without countability assumptions, a
Helly diagonal subsequence principle on countable union supports, Fatou's lemma for nonnegative
series, tail tightness from finite moment covers, and the Sawin–Wood moment convergence theorem
under quadratic epimorphism-count domination. All results are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `CategoryTheory.tendsto_tsum_abs_sub_of_tendsto_of_tsum_eq`,
  `CategoryTheory.tendsto_tsum_abs_sub_of_tendsto_of_tsum_le`,
  `CategoryTheory.tendsto_tsum_subtype_of_tendsto_tsum_abs_sub`: discrete Scheffé convergence in
  `ℓ¹` and restricted-series convergence over arbitrary subtypes.
* `CategoryTheory.exists_subseq_tendsto_of_nonneg_le`,
  `CategoryTheory.summable_and_tsum_le_of_tendsto`: Helly diagonal subsequence extraction on
  countable union supports and the discrete Fatou upper bound.
* `CategoryTheory.isTight_of_moment_cover`: tail tightness from finite linear moment covers.
* `CategoryTheory.tendsto_of_tight_of_epiCount_sq_le_sum`,
  `CategoryTheory.tendsto_of_moment_cover_of_epiCount_sq_le_sum`: pointwise and `ℓ¹` convergence
  of mass functions with converging well-behaved moments under quadratic epimorphism-count
  domination.
* `CategoryTheory.exists_unique_pmf_and_tendsto_of_moment_cover_of_epiCount_sq_le_sum`:
  existence, uniqueness, and pointwise/`ℓ¹` convergence of the limit probability mass function
  from moment covers.
* `CategoryTheory.tendsto_discrete_bool_of_diamondMomentConvergence`: concrete non-vacuity
  witness on `Discrete Bool`.

## References

* Will Sawin and Melanie Matchett Wood, *The moment problem for random objects in a category*,
  Invent. Math. **237** (2024), 349–440, arXiv:2210.06279.
* Saunders Mac Lane, *Categories for the Working Mathematician*, 2nd ed., Graduate Texts in
  Mathematics **5**, Springer-Verlag, New York, 1998, doi:10.1007/978-1-4757-4721-8,
  ISBN 978-0-387-98403-2, MR1712872, Zbl 0906.18001.

## Tags

diamond category, moment problem, Scheffé lemma, Helly selection, Fatou lemma, tightness,
weak convergence
-/

public section
namespace CategoryTheory
open Filter Topology
universe v u

/-! ### 1. Discrete Scheffé lemma -/

section DiscreteScheffe

private theorem tendsto_finset_sum_seq {ι : Type*} (S : Finset ι) {f : ι → ℕ → ℝ} {g : ι → ℝ}
    (hf : ∀ i ∈ S, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun n ↦ ∑ i ∈ S, f i n) atTop (𝓝 (∑ i ∈ S, g i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem exists_finset_tsum_sub_lt {α : Type*} {g : α → ℝ} (hg_sum : Summable g)
    {ε : ℝ} (hε : 0 < ε) : ∃ S : Finset α, (∑' a, g a) - ε < ∑ a ∈ S, g a := by
  by_contra h
  push Not at h
  have hle := hg_sum.tsum_le_of_sum_le h
  linarith

private theorem abs_sub_eq_sub_add_two_mul_max (x y : ℝ) :
    |x - y| = (x - y) + 2 * max (y - x) 0 := by
  rcases le_total y x with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]; ring
  · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]; ring

/-- **Discrete Scheffé lemma** (equal total mass limit): pointwise convergence of nonnegative
summable functions together with convergence of their total sums implies `ℓ¹` convergence. -/
theorem tendsto_tsum_abs_sub_of_tendsto_of_tsum_eq {α : Type*} {f : ℕ → α → ℝ} {g : α → ℝ}
    (hf_nonneg : ∀ n a, 0 ≤ f n a) (hg_nonneg : ∀ a, 0 ≤ g a)
    (hf_sum : ∀ n, Summable (f n)) (hg_sum : Summable g)
    (hpt : ∀ a, Tendsto (fun n ↦ f n a) atTop (𝓝 (g a)))
    (htot : Tendsto (fun n ↦ ∑' a, f n a) atTop (𝓝 (∑' a, g a))) :
    Tendsto (fun n ↦ ∑' a, |f n a - g a|) atTop (𝓝 0) := by
  let h : ℕ → α → ℝ := fun n a ↦ max (g a - f n a) 0
  have hh_nonneg : ∀ n a, 0 ≤ h n a := fun _ _ ↦ le_max_right _ _
  have hh_le : ∀ n a, h n a ≤ g a := fun n a ↦
    max_le (sub_le_self (g a) (hf_nonneg n a)) (hg_nonneg a)
  have hh_sum : ∀ n, Summable (h n) := fun n ↦
    Summable.of_nonneg_of_le (hh_nonneg n) (hh_le n) hg_sum
  have hh_pt : ∀ a, Tendsto (fun n ↦ h n a) atTop (𝓝 0) := fun a ↦ by
    have hsub : Tendsto (fun n ↦ g a - f n a) atTop (𝓝 (g a - g a)) :=
      tendsto_const_nhds.sub (hpt a)
    simpa [h] using hsub.max (tendsto_const_nhds (x := (0 : ℝ)))
  have hh_tsum : Tendsto (fun n ↦ ∑' a, h n a) atTop (𝓝 0) := by
    have hdom := tendsto_tsum_of_dominated_convergence (f := h) (g := fun _ : α ↦ (0 : ℝ))
      hg_sum hh_pt (Eventually.of_forall fun n a ↦ by
        rw [Real.norm_of_nonneg (hh_nonneg n a)]; exact hh_le n a)
    simpa using hdom
  have heq : ∀ n, (∑' a, |f n a - g a|) =
      ((∑' a, f n a) - (∑' a, g a)) + 2 * ∑' a, h n a := fun n ↦ by
    calc (∑' a, |f n a - g a|)
      _ = ∑' a, ((f n a - g a) + 2 * h n a) :=
          tsum_congr fun a ↦ abs_sub_eq_sub_add_two_mul_max (f n a) (g a)
      _ = (∑' a, (f n a - g a)) + ∑' a, (2 * h n a) :=
          ((hf_sum n).sub hg_sum).tsum_add ((hh_sum n).mul_left 2)
      _ = ((∑' a, f n a) - (∑' a, g a)) + 2 * ∑' a, h n a := by
          rw [(hf_sum n).tsum_sub hg_sum, tsum_mul_left]
  simp_rw [heq]
  have hlim : Tendsto (fun n ↦ ((∑' a, f n a) - (∑' a, g a)) + 2 * ∑' a, h n a) atTop
      (𝓝 (((∑' a, g a) - (∑' a, g a)) + 2 * 0)) :=
    (htot.sub tendsto_const_nhds).add (hh_tsum.const_mul 2)
  simpa using hlim

/-- **Discrete Scheffé lemma** (upper-bounded total mass): pointwise convergence of nonnegative
summable functions with `∑' a, f n a ≤ ∑' a, g a` forces convergence of total sums and hence `ℓ¹`
convergence. -/
theorem tendsto_tsum_abs_sub_of_tendsto_of_tsum_le {α : Type*} {f : ℕ → α → ℝ} {g : α → ℝ}
    (hf_nonneg : ∀ n a, 0 ≤ f n a) (hg_nonneg : ∀ a, 0 ≤ g a)
    (hf_sum : ∀ n, Summable (f n)) (hg_sum : Summable g)
    (hpt : ∀ a, Tendsto (fun n ↦ f n a) atTop (𝓝 (g a)))
    (hle : ∀ n, ∑' a, f n a ≤ ∑' a, g a) :
    Tendsto (fun n ↦ ∑' a, |f n a - g a|) atTop (𝓝 0) := by
  have htot : Tendsto (fun n ↦ ∑' a, f n a) atTop (𝓝 (∑' a, g a)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨S, hS_lower⟩ := exists_finset_tsum_sub_lt hg_sum (half_pos hε)
    have hfin : Tendsto (fun n ↦ ∑ a ∈ S, f n a) atTop (𝓝 (∑ a ∈ S, g a)) :=
      tendsto_finset_sum_seq S fun a _ ↦ hpt a
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hfin (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hfn_lower : (∑ a ∈ S, g a) - ε / 2 < ∑ a ∈ S, f n a := by
      have hdist := hN n hn
      rw [Real.dist_eq] at hdist; linarith [(abs_lt.mp hdist).1]
    have hle_tsum : ∑ a ∈ S, f n a ≤ ∑' a, f n a :=
      (hf_sum n).sum_le_tsum S fun a _ ↦ hf_nonneg n a
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith [hle n]⟩
  exact tendsto_tsum_abs_sub_of_tendsto_of_tsum_eq hf_nonneg hg_nonneg hf_sum hg_sum hpt htot

/-- Convergence in `ℓ¹` implies convergence of the restricted series over any subtype predicate. -/
theorem tendsto_tsum_subtype_of_tendsto_tsum_abs_sub {α : Type*} {f : ℕ → α → ℝ} {g : α → ℝ}
    (hf_sum : ∀ n, Summable (f n)) (hg_sum : Summable g)
    (hL1 : Tendsto (fun n ↦ ∑' a, |f n a - g a|) atTop (𝓝 0)) (P : α → Prop) :
    Tendsto (fun n ↦ ∑' a : {a // P a}, f n a.1) atTop (𝓝 (∑' a : {a // P a}, g a.1)) := by
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm (fun n ↦ ?_) hL1
  have hfP : Summable (fun a : {a // P a} ↦ f n a.1) := (hf_sum n).subtype P
  have hgP : Summable (fun a : {a // P a} ↦ g a.1) := hg_sum.subtype P
  have habs_all : Summable (fun a : α ↦ |f n a - g a|) := ((hf_sum n).sub hg_sum).abs
  have habs_sub : Summable (fun a : {a // P a} ↦ |f n a.1 - g a.1|) := habs_all.subtype P
  rw [← hfP.tsum_sub hgP]
  calc ‖∑' a : {a // P a}, (f n a.1 - g a.1)‖
    _ ≤ ∑' a : {a // P a}, ‖f n a.1 - g a.1‖ := norm_tsum_le_tsum_norm habs_sub
    _ = ∑' a : {a // P a}, |f n a.1 - g a.1| := tsum_congr fun _ ↦ Real.norm_eq_abs _
    _ ≤ ∑' a : α, |f n a - g a| :=
        habs_sub.tsum_le_tsum_of_inj Subtype.val Subtype.val_injective
          (fun _ _ ↦ abs_nonneg _) (fun _ ↦ le_rfl) habs_all

end DiscreteScheffe

/-! ### 2. Helly diagonal subsequence and Fatou's lemma -/

section HellyFatou

/-- **Helly diagonal subsequence on countable union support**: any uniformly bounded sequence of
nonnegative summable functions `p : ℕ → α → ℝ` (with no countability assumption on `α`) composed
with an index map `ψ : ℕ → ℕ` admits a strictly increasing subsequence converging pointwise to a
limit `q` supported inside `⋃ n, Function.support (p n)`. -/
theorem exists_subseq_tendsto_of_nonneg_le {α : Type*} {p : ℕ → α → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hp_bounds : ∀ n a, 0 ≤ p n a ∧ p n a ≤ C)
    (hp_sum : ∀ n, Summable (p n)) (ψ : ℕ → ℕ) :
    ∃ (φ : ℕ → ℕ) (q : α → ℝ), StrictMono φ ∧
      (∀ a, 0 ≤ q a ∧ q a ≤ C) ∧
      (∀ a, Tendsto (fun k ↦ p (ψ (φ k)) a) atTop (𝓝 (q a))) ∧
      (∀ a ∉ ⋃ n, Function.support (p n), q a = 0) := by
  classical
  let S : Set α := ⋃ n, Function.support (p n)
  have hS_count : S.Countable := Set.countable_iUnion fun n ↦ (hp_sum n).countable_support
  have _ : Countable S := hS_count.to_subtype
  let K := ↥S → Set.Icc (0 : ℝ) C
  have hK_compact : IsCompact (Set.univ : Set K) := isCompact_univ
  let x : ℕ → K := fun n s ↦ ⟨p (ψ n) s.1, hp_bounds (ψ n) s.1⟩
  obtain ⟨y, -, φ, hφ_mono, hφ_tend⟩ := hK_compact.tendsto_subseq (x := x) (fun _ ↦ Set.mem_univ _)
  let q : α → ℝ := fun a ↦ if ha : a ∈ S then (y ⟨a, ha⟩).1 else 0
  refine ⟨φ, q, hφ_mono, fun a ↦ ?_, fun a ↦ ?_,
    fun a ha ↦ dite_eq_right_iff.mpr fun h ↦ absurd h ha⟩
  · by_cases ha : a ∈ S
    · simp only [q, ha, ↓reduceDIte]
      exact (y ⟨a, ha⟩).2
    · simp only [q, ha, ↓reduceDIte]
      exact ⟨le_rfl, hC⟩
  · by_cases ha : a ∈ S
    · simp only [q, ha, ↓reduceDIte]
      have hcoord : Tendsto (fun k ↦ x (φ k) ⟨a, ha⟩) atTop (𝓝 (y ⟨a, ha⟩)) :=
        (tendsto_pi_nhds.mp hφ_tend) ⟨a, ha⟩
      exact (continuous_subtype_val.tendsto (y ⟨a, ha⟩)).comp hcoord
    · have hzero : ∀ k, p (ψ (φ k)) a = 0 := fun k ↦ by
        by_contra hne
        exact ha (Set.mem_iUnion.mpr ⟨ψ (φ k), hne⟩)
      simp_rw [hzero]
      simp [q, ha]

/-- **Discrete Fatou bound**: if nonnegative summable functions `f k` converge pointwise to `q`
with uniformly bounded total sums `∑' a, f k a ≤ B`, then `q` is summable and `∑' a, q a ≤ B`. -/
theorem summable_and_tsum_le_of_tendsto {α : Type*} {f : ℕ → α → ℝ} {q : α → ℝ} {B : ℝ}
    (hf_nonneg : ∀ k a, 0 ≤ f k a) (hf_sum : ∀ k, Summable (f k))
    (hpt : ∀ a, Tendsto (fun k ↦ f k a) atTop (𝓝 (q a)))
    (hle : ∀ k, ∑' a, f k a ≤ B) :
    Summable q ∧ ∑' a, q a ≤ B := by
  have hq_nonneg : ∀ a, 0 ≤ q a := fun a ↦
    ge_of_tendsto (hpt a) (Eventually.of_forall fun k ↦ hf_nonneg k a)
  have hfin : ∀ F : Finset α, ∑ a ∈ F, q a ≤ B := fun F ↦
    le_of_tendsto (tendsto_finset_sum_seq F fun a _ ↦ hpt a)
      (Eventually.of_forall fun k ↦
        ((hf_sum k).sum_le_tsum F fun a _ ↦ hf_nonneg k a).trans (hle k))
  have hq_sum : Summable q := summable_of_sum_le hq_nonneg hfin
  exact ⟨hq_sum, hq_sum.tsum_le_of_sum_le hfin⟩

end HellyFatou

/-! ### 3. Tail tightness from moment covers -/

section TailTightness
variable {C : Type u} [Category.{v, u} C] [IsDiamondCategory C]

private theorem tsum_epiCount_subtype_le_momentOf {p : IsoClass C → ℝ}
    (hp_nonneg : ∀ c, 0 ≤ p c) (hm_p : HasMoments p) (P : IsoClass C → Prop) (d : IsoClass C) :
    ∑' c : {c : IsoClass C // P c}, (epiCount c.1 d : ℝ) * p c.1 ≤ momentOf p d := by
  rw [momentOf_apply]
  exact ((hasMoments_iff.mp hm_p d).subtype P).tsum_le_tsum_of_inj
    Subtype.val Subtype.val_injective
    (fun c _ ↦ mul_nonneg (Nat.cast_nonneg _) (hp_nonneg c))
    (fun _ ↦ le_rfl) (hasMoments_iff.mp hm_p d)

/-- A sequence of nonnegative mass functions with converging moments is tight whenever every tail
complement admits a nonnegative finite linear combination of epimorphism counts bounding `1` with
arbitrarily small limit moment. -/
theorem isTight_of_moment_cover {p : ℕ → IsoClass C → ℝ} {M : MomentFunction C}
    (hp_nonneg : ∀ n c, 0 ≤ p n c) (hp_sum : ∀ n, Summable (p n))
    (hm_p : ∀ n, HasMoments (p n))
    (htend : ∀ d : IsoClass C, Tendsto (fun n ↦ momentOf (p n) d) atTop (𝓝 (M d)))
    (hcover : ∀ ε > 0, ∃ (S : Finset (IsoClass C)) (W : Finset (IsoClass C × ℝ)),
      (∀ w ∈ W, 0 ≤ w.2) ∧
      (∀ c ∉ S, (1 : ℝ) ≤ ∑ w ∈ W, w.2 * (epiCount c w.1 : ℝ)) ∧
      (∑ w ∈ W, w.2 * M w.1) < ε) :
    ∀ ε > 0, ∃ S : Finset (IsoClass C), ∀ᶠ n in atTop,
      ∑' c : {c : IsoClass C // c ∉ S}, p n c.1 ≤ ε := by
  intro ε hε
  obtain ⟨S, W, hW_nonneg, hW_ge, hW_lt⟩ := hcover ε hε
  refine ⟨S, ?_⟩
  have hsum_tend : Tendsto (fun n ↦ ∑ w ∈ W, w.2 * momentOf (p n) w.1) atTop
      (𝓝 (∑ w ∈ W, w.2 * M w.1)) :=
    tendsto_finset_sum_seq W fun w _ ↦ (htend w.1).const_mul w.2
  have hev : ∀ᶠ n in atTop, ∑ w ∈ W, w.2 * momentOf (p n) w.1 < ε :=
    (tendsto_order.mp hsum_tend).2 ε hW_lt
  refine hev.mono fun n hn ↦ le_of_lt (lt_of_le_of_lt ?_ hn)
  have hsub_sum : ∀ w ∈ W, Summable (fun c : {c : IsoClass C // c ∉ S} ↦
      w.2 * ((epiCount c.1 w.1 : ℝ) * p n c.1)) := fun w _ ↦
    ((hasMoments_iff.mp (hm_p n) w.1).subtype _).mul_left w.2
  have h_rhs_sum : Summable (fun c : {c : IsoClass C // c ∉ S} ↦
      ∑ w ∈ W, w.2 * ((epiCount c.1 w.1 : ℝ) * p n c.1)) :=
    summable_sum hsub_sum
  calc ∑' c : {c : IsoClass C // c ∉ S}, p n c.1
    _ ≤ ∑' c : {c : IsoClass C // c ∉ S},
          ∑ w ∈ W, w.2 * ((epiCount c.1 w.1 : ℝ) * p n c.1) := by
        refine ((hp_sum n).subtype _).tsum_le_tsum (fun c ↦ ?_) h_rhs_sum
        calc p n c.1
          _ = 1 * p n c.1 := (one_mul _).symm
          _ ≤ (∑ w ∈ W, w.2 * (epiCount c.1 w.1 : ℝ)) * p n c.1 :=
              mul_le_mul_of_nonneg_right (hW_ge c.1 c.2) (hp_nonneg n c.1)
          _ = ∑ w ∈ W, w.2 * ((epiCount c.1 w.1 : ℝ) * p n c.1) := by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ w ∈ W, ∑' c : {c : IsoClass C // c ∉ S},
          w.2 * ((epiCount c.1 w.1 : ℝ) * p n c.1) := Summable.tsum_finsetSum hsub_sum
    _ = ∑ w ∈ W, w.2 * ∑' c : {c : IsoClass C // c ∉ S},
          (epiCount c.1 w.1 : ℝ) * p n c.1 :=
        Finset.sum_congr rfl fun _ _ ↦ tsum_mul_left
    _ ≤ ∑ w ∈ W, w.2 * momentOf (p n) w.1 :=
        Finset.sum_le_sum fun w hw ↦ mul_le_mul_of_nonneg_left
          (tsum_epiCount_subtype_le_momentOf (hp_nonneg n) (hm_p n) (fun c ↦ c ∉ S) w.1)
          (hW_nonneg w hw)

end TailTightness

/-! ### 4. Moment convergence in diamond categories -/

section MomentConvergence
variable {C : Type u} [Category.{v, u} C] [IsDiamondCategory C]

private theorem one_le_epiCount_self (c : IsoClass C) : 1 ≤ epiCount c c := by
  rw [← isoClassMk_isoClassRep c, epiCount_isoClassMk]
  exact @Nat.card_pos _ ⟨⟨𝟙 (isoClassRep c), inferInstance⟩⟩ _

private theorem tsum_eq_sum_add_tsum_compl {α : Type*} {f : α → ℝ} (hf : Summable f)
    (S : Finset α) :
    (∑' a, f a) = (∑ a ∈ S, f a) + ∑' a : {a : α // a ∉ S}, f a.1 := by
  classical
  have hsplit := Summable.tsum_add_tsum_compl (s := (S : Set α)) (hf.subtype _) (hf.subtype _)
  have hS : (∑' x : (S : Set α), f x.1) = ∑ a ∈ S, f a := by
    rw [tsum_fintype]
    exact Finset.sum_coe_sort S f
  rw [hS] at hsplit
  exact hsplit.symm

private theorem uniform_bound_of_tight_of_moment_tendsto {p : ℕ → IsoClass C → ℝ}
    {M : MomentFunction C} (hp_nonneg : ∀ n c, 0 ≤ p n c) (hp_sum : ∀ n, Summable (p n))
    (hm_p : ∀ n, HasMoments (p n))
    (hlim : ∀ d : IsoClass C, Tendsto (fun n ↦ momentOf (p n) d) atTop (𝓝 (M d)))
    (htight : ∀ ε > 0, ∃ S : Finset (IsoClass C), ∀ᶠ n in atTop,
      ∑' c : {c : IsoClass C // c ∉ S}, p n c.1 ≤ ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n c, p n c ≤ B := by
  obtain ⟨S, hS_ev⟩ := htight 1 one_pos
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hS_ev
  have hsum_tend : Tendsto (fun n ↦ ∑ d ∈ S, momentOf (p n) d) atTop (𝓝 (∑ d ∈ S, M d)) :=
    tendsto_finset_sum_seq S fun d _ ↦ hlim d
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    ((tendsto_order.mp hsum_tend).2 ((∑ d ∈ S, M d) + 1) (lt_add_one _))
  let N := max N₁ N₂
  let B₁ := max ((∑ d ∈ S, M d) + 1) 1
  let B₂ := ∑ k ∈ Finset.range N, ∑' c, p k c
  refine ⟨max B₁ B₂, le_trans (zero_le_one.trans (le_max_right _ _)) (le_max_left _ _),
    fun n c ↦ ?_⟩
  by_cases hn : n < N
  · have hle : p n c ≤ ∑' c', p n c' :=
      (hp_sum n).le_tsum c fun c' _ ↦ hp_nonneg n c'
    have hleB₂ : ∑' c', p n c' ≤ B₂ :=
      Finset.single_le_sum (fun k _ ↦ tsum_nonneg (hp_nonneg k)) (Finset.mem_range.mpr hn)
    exact (hle.trans hleB₂).trans (le_max_right _ _)
  · push Not at hn
    by_cases hc : c ∈ S
    · have hself_le : p n c ≤ (epiCount c c : ℝ) * p n c := by
        have hpos : (1 : ℝ) ≤ (epiCount c c : ℝ) := by exact_mod_cast one_le_epiCount_self c
        simpa using mul_le_mul_of_nonneg_right hpos (hp_nonneg n c)
      have hterm_le_moment : (epiCount c c : ℝ) * p n c ≤ momentOf (p n) c := by
        rw [momentOf_apply]
        exact (hasMoments_iff.mp (hm_p n) c).le_tsum c fun _ _ ↦
          mul_nonneg (Nat.cast_nonneg _) (hp_nonneg n _)
      have hmoment_le_sum : momentOf (p n) c ≤ ∑ d ∈ S, momentOf (p n) d :=
        Finset.single_le_sum (fun d _ ↦ momentOf_nonneg (hp_nonneg n) d) hc
      have hsum_le : ∑ d ∈ S, momentOf (p n) d ≤ (∑ d ∈ S, M d) + 1 :=
        le_of_lt (hN₂ n (le_trans (le_max_right N₁ N₂) hn))
      exact ((hself_le.trans hterm_le_moment).trans (hmoment_le_sum.trans hsum_le)).trans
        ((le_max_left _ _).trans (le_max_left _ _))
    · have h_le_tail : p n c ≤ ∑' x : {x : IsoClass C // x ∉ S}, p n x.1 :=
        ((hp_sum n).subtype _).le_tsum ⟨c, hc⟩ fun x _ ↦ hp_nonneg n x.1
      have htail_le_one : ∑' x : {x : IsoClass C // x ∉ S}, p n x.1 ≤ 1 :=
        hN₁ n (le_trans (le_max_left N₁ N₂) hn)
      exact (h_le_tail.trans htail_le_one).trans ((le_max_right _ _).trans (le_max_left _ _))

private theorem sq_am_gm_linear {x A : ℝ} (hA : 0 < A) : x ≤ A + x ^ 2 / A := by
  have hsq : 0 ≤ (x - A) ^ 2 := sq_nonneg (x - A)
  have hmul : A * x ≤ A * A + x ^ 2 := by nlinarith
  have hdiv := div_le_div_of_nonneg_right hmul hA.le
  rw [mul_div_cancel_left₀ x hA.ne', add_div, mul_div_cancel_left₀ A hA.ne'] at hdiv
  exact hdiv

private theorem hasMoments_and_momentOf_le_of_tendsto {p : ℕ → IsoClass C → ℝ}
    {M : MomentFunction C} {q : IsoClass C → ℝ} {r : ℕ → ℕ}
    (hp_nonneg : ∀ n c, 0 ≤ p n c) (hm_p : ∀ n, HasMoments (p n))
    (hlim : ∀ d : IsoClass C, Tendsto (fun n ↦ momentOf (p n) d) atTop (𝓝 (M d)))
    (hr : Tendsto r atTop atTop)
    (hpt : ∀ c : IsoClass C, Tendsto (fun k ↦ p (r k) c) atTop (𝓝 (q c))) :
    HasMoments q ∧ ∀ d : IsoClass C, momentOf q d ≤ M d := by
  have hFatou : ∀ d : IsoClass C,
      Summable (fun c ↦ (epiCount c d : ℝ) * q c) ∧ momentOf q d ≤ M d := by
    intro d
    have hq_nonneg : ∀ c, 0 ≤ (epiCount c d : ℝ) * q c := fun c ↦
      mul_nonneg (Nat.cast_nonneg _)
        (ge_of_tendsto (hpt c) (Eventually.of_forall fun k ↦ hp_nonneg (r k) c))
    have hfin : ∀ F : Finset (IsoClass C), ∑ c ∈ F, (epiCount c d : ℝ) * q c ≤ M d := fun F ↦ by
      have hF_tend : Tendsto (fun k ↦ ∑ c ∈ F, (epiCount c d : ℝ) * p (r k) c) atTop
          (𝓝 (∑ c ∈ F, (epiCount c d : ℝ) * q c)) :=
        tendsto_finset_sum_seq F fun c _ ↦ (hpt c).const_mul _
      have hM_tend : Tendsto (fun k ↦ momentOf (p (r k)) d) atTop (𝓝 (M d)) :=
        (hlim d).comp hr
      exact le_of_tendsto_of_tendsto hF_tend hM_tend (Eventually.of_forall fun k ↦ by
        dsimp only; rw [momentOf_apply]
        exact (hasMoments_iff.mp (hm_p (r k)) d).sum_le_tsum F fun c _ ↦
          mul_nonneg (Nat.cast_nonneg _) (hp_nonneg (r k) c))
    have hs : Summable (fun c ↦ (epiCount c d : ℝ) * q c) := summable_of_sum_le hq_nonneg hfin
    exact ⟨hs, by rw [momentOf_apply]; exact hs.tsum_le_of_sum_le hfin⟩
  exact ⟨hasMoments_iff.mpr fun d ↦ (hFatou d).1, fun d ↦ (hFatou d).2⟩

private theorem eventually_tsum_compl_epiCount_le {p : ℕ → IsoClass C → ℝ}
    {M : MomentFunction C} (hp_nonneg : ∀ n c, 0 ≤ p n c) (hp_sum : ∀ n, Summable (p n))
    (hm_p : ∀ n, HasMoments (p n))
    (hlim : ∀ d : IsoClass C, Tendsto (fun n ↦ momentOf (p n) d) atTop (𝓝 (M d)))
    (htight : ∀ ε > 0, ∃ S : Finset (IsoClass C), ∀ᶠ n in atTop,
      ∑' c : {c : IsoClass C // c ∉ S}, p n c.1 ≤ ε)
    {d : IsoClass C} {W : Finset (IsoClass C × ℝ)} (hW_nonneg : ∀ w ∈ W, 0 ≤ w.2)
    (hW_sq : ∀ c : IsoClass C,
      (epiCount c d : ℝ) ^ 2 ≤ ∑ w ∈ W, w.2 * (epiCount c w.1 : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset (IsoClass C), ∀ᶠ n in atTop,
      ∑' c : {c : IsoClass C // c ∉ S}, (epiCount c.1 d : ℝ) * p n c.1 ≤ ε := by
  let L : ℝ := ∑ w ∈ W, w.2 * M w.1
  have hL_nonneg : 0 ≤ L := Finset.sum_nonneg fun w hw ↦
    mul_nonneg (hW_nonneg w hw)
      (ge_of_tendsto (hlim w.1) (Eventually.of_forall fun n ↦ momentOf_nonneg (hp_nonneg n) w.1))
  let A : ℝ := 2 * (L + 1) / ε + 1
  have hA_pos : 0 < A := by positivity
  have hLA : (L + 1) / A < ε / 2 := by
    rw [div_lt_iff₀ hA_pos]
    have hprod : 2 * (L + 1) / ε * (ε / 2) = L + 1 := by field_simp
    nlinarith
  obtain ⟨S, hS_ev⟩ := htight (ε / (2 * A)) (by positivity)
  have hW_tend : Tendsto (fun n ↦ ∑ w ∈ W, w.2 * momentOf (p n) w.1) atTop (𝓝 L) :=
    tendsto_finset_sum_seq W fun w _ ↦ (hlim w.1).const_mul w.2
  have hW_ev : ∀ᶠ n in atTop, ∑ w ∈ W, w.2 * momentOf (p n) w.1 ≤ L + 1 :=
    ((tendsto_order.mp hW_tend).2 (L + 1) (lt_add_one L)).mono fun _ h ↦ le_of_lt h
  refine ⟨S, (hS_ev.and hW_ev).mono fun n ⟨hSn, hWn⟩ ↦ ?_⟩
  have hsum_w : ∀ w ∈ W, Summable (fun c : {c : IsoClass C // c ∉ S} ↦
      (w.2 / A) * ((epiCount c.1 w.1 : ℝ) * p n c.1)) := fun w _ ↦
    ((hasMoments_iff.mp (hm_p n) w.1).subtype _).mul_left (w.2 / A)
  have hsum_A : Summable (fun c : {c : IsoClass C // c ∉ S} ↦ A * p n c.1) :=
    ((hp_sum n).subtype _).mul_left A
  have hsum_dom : Summable (fun c : {c : IsoClass C // c ∉ S} ↦
      A * p n c.1 + ∑ w ∈ W, (w.2 / A) * ((epiCount c.1 w.1 : ℝ) * p n c.1)) :=
    hsum_A.add (summable_sum hsum_w)
  have hle_dom : ∑' c : {c : IsoClass C // c ∉ S}, (epiCount c.1 d : ℝ) * p n c.1 ≤
      ∑' c : {c : IsoClass C // c ∉ S},
        (A * p n c.1 + ∑ w ∈ W, (w.2 / A) * ((epiCount c.1 w.1 : ℝ) * p n c.1)) := by
    refine ((hasMoments_iff.mp (hm_p n) d).subtype _).tsum_le_tsum (fun c ↦ ?_) hsum_dom
    have hbound : (epiCount c.1 d : ℝ) ≤
        A + (∑ w ∈ W, w.2 * (epiCount c.1 w.1 : ℝ)) / A :=
      (sq_am_gm_linear hA_pos).trans
        (add_le_add_right (div_le_div_of_nonneg_right (hW_sq c.1) hA_pos.le) A)
    calc (epiCount c.1 d : ℝ) * p n c.1
      _ ≤ (A + (∑ w ∈ W, w.2 * (epiCount c.1 w.1 : ℝ)) / A) * p n c.1 :=
          mul_le_mul_of_nonneg_right hbound (hp_nonneg n c.1)
      _ = A * p n c.1 + ∑ w ∈ W, (w.2 / A) * ((epiCount c.1 w.1 : ℝ) * p n c.1) := by
          rw [add_mul, div_eq_mul_inv, Finset.sum_mul, Finset.sum_mul]
          congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsplit : ∑' c : {c : IsoClass C // c ∉ S},
        (A * p n c.1 + ∑ w ∈ W, (w.2 / A) * ((epiCount c.1 w.1 : ℝ) * p n c.1)) =
      A * (∑' c : {c : IsoClass C // c ∉ S}, p n c.1) +
        ∑ w ∈ W, (w.2 / A) * ∑' c : {c : IsoClass C // c ∉ S},
          (epiCount c.1 w.1 : ℝ) * p n c.1 := by
    rw [hsum_A.tsum_add (summable_sum hsum_w), tsum_mul_left, Summable.tsum_finsetSum hsum_w]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ tsum_mul_left
  have hle_mom : ∑ w ∈ W, (w.2 / A) * ∑' c : {c : IsoClass C // c ∉ S},
        (epiCount c.1 w.1 : ℝ) * p n c.1 ≤
      (∑ w ∈ W, w.2 * momentOf (p n) w.1) / A := by
    rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_le_sum fun w hw ↦ ?_
    have hmono := tsum_epiCount_subtype_le_momentOf (hp_nonneg n) (hm_p n) (fun c ↦ c ∉ S) w.1
    have hmul := mul_le_mul_of_nonneg_left hmono (div_nonneg (hW_nonneg w hw) hA_pos.le)
    simpa [div_eq_mul_inv, mul_right_comm] using hmul
  have hA_term : A * (∑' c : {c : IsoClass C // c ∉ S}, p n c.1) ≤ ε / 2 := by
    have := mul_le_mul_of_nonneg_left hSn hA_pos.le
    have hsimp : A * (ε / (2 * A)) = ε / 2 := by field_simp
    linarith
  have hW_term : (∑ w ∈ W, w.2 * momentOf (p n) w.1) / A ≤ (L + 1) / A :=
    div_le_div_of_nonneg_right hWn hA_pos.le
  linarith

private theorem momentOf_subseq_limit_eq {p : ℕ → IsoClass C → ℝ} {M : MomentFunction C}
    {q : IsoClass C → ℝ} {r : ℕ → ℕ}
    (hp_nonneg : ∀ n c, 0 ≤ p n c) (hp_sum : ∀ n, Summable (p n))
    (hm_p : ∀ n, HasMoments (p n))
    (hlim : ∀ d : IsoClass C, Tendsto (fun n ↦ momentOf (p n) d) atTop (𝓝 (M d)))
    (htight : ∀ ε > 0, ∃ S : Finset (IsoClass C), ∀ᶠ n in atTop,
      ∑' c : {c : IsoClass C // c ∉ S}, p n c.1 ≤ ε)
    (hsq : ∀ d : IsoClass C, ∃ W : Finset (IsoClass C × ℝ), (∀ w ∈ W, 0 ≤ w.2) ∧
      ∀ c : IsoClass C, (epiCount c d : ℝ) ^ 2 ≤ ∑ w ∈ W, w.2 * (epiCount c w.1 : ℝ))
    (hr : Tendsto r atTop atTop)
    (hpt : ∀ c : IsoClass C, Tendsto (fun k ↦ p (r k) c) atTop (𝓝 (q c))) :
    HasMoments q ∧ momentOf q = M := by
  obtain ⟨hq_hm, hq_le⟩ :=
    hasMoments_and_momentOf_le_of_tendsto hp_nonneg hm_p hlim hr hpt
  refine ⟨hq_hm, funext fun d ↦ le_antisymm (hq_le d) ?_⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨W, hW_nonneg, hW_sq⟩ := hsq d
  obtain ⟨S, htail_ev⟩ :=
    eventually_tsum_compl_epiCount_le hp_nonneg hp_sum hm_p hlim htight hW_nonneg hW_sq hε
  have hcomp_ev : ∀ᶠ k in atTop,
      momentOf (p (r k)) d ≤ (∑ c ∈ S, (epiCount c d : ℝ) * p (r k) c) + ε :=
    (hr.eventually htail_ev).mono fun k hk ↦ by
      rw [momentOf_apply, tsum_eq_sum_add_tsum_compl (hasMoments_iff.mp (hm_p (r k)) d) S]
      linarith
  have hM_le : M d ≤ (∑ c ∈ S, (epiCount c d : ℝ) * q c) + ε :=
    le_of_tendsto_of_tendsto ((hlim d).comp hr)
      ((tendsto_finset_sum_seq S fun c _ ↦ (hpt c).const_mul _).add tendsto_const_nhds) hcomp_ev
  have hS_le_q : ∑ c ∈ S, (epiCount c d : ℝ) * q c ≤ momentOf q d := by
    rw [momentOf_apply]
    exact (hasMoments_iff.mp hq_hm d).sum_le_tsum S fun c _ ↦ mul_nonneg (Nat.cast_nonneg _)
      (ge_of_tendsto (hpt c) (Eventually.of_forall fun k ↦ hp_nonneg (r k) c))
  linarith

private theorem summable_pmf_toReal {α : Type*} (ν : PMF α) :
    Summable (fun a : α ↦ (ν a).toReal) :=
  ENNReal.summable_toReal (by rw [ν.tsum_coe]; exact ENNReal.one_ne_top)

private theorem tendsto_tsum_of_tight_of_pt {α : Type*} {f : ℕ → α → ℝ} {g : α → ℝ}
    (hf_nonneg : ∀ n a, 0 ≤ f n a) (hg_nonneg : ∀ a, 0 ≤ g a)
    (hf_sum : ∀ n, Summable (f n)) (hg_sum : Summable g)
    (hpt : ∀ a, Tendsto (fun n ↦ f n a) atTop (𝓝 (g a)))
    (htight : ∀ ε > 0, ∃ S : Finset α, ∀ᶠ n in atTop, ∑' a : {a : α // a ∉ S}, f n a.1 ≤ ε) :
    Tendsto (fun n ↦ ∑' a, f n a) atTop (𝓝 (∑' a, g a)) := by
  classical
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨S₁, hS₁⟩ := htight (ε / 3) (by positivity)
  obtain ⟨S₂, hS₂⟩ := exists_finset_tsum_sub_lt hg_sum (show 0 < ε / 3 by positivity)
  let S : Finset α := S₁ ∪ S₂
  have htail_g : ∑' a : {a : α // a ∉ S}, g a.1 < ε / 3 := by
    have hsplit_g := tsum_eq_sum_add_tsum_compl hg_sum S
    have hS₂_le_S : ∑ a ∈ S₂, g a ≤ ∑ a ∈ S, g a :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right fun a _ _ ↦ hg_nonneg a
    linarith
  have htail_f : ∀ᶠ n in atTop, ∑' a : {a : α // a ∉ S}, f n a.1 ≤ ε / 3 :=
    hS₁.mono fun n hn ↦ by
      refine le_trans ?_ hn
      exact ((hf_sum n).subtype _).tsum_le_tsum_of_inj
        (fun a ↦ ⟨a.1, fun hmem ↦ a.2 (Finset.mem_union_left S₂ hmem)⟩)
        (fun a b hab ↦ Subtype.ext (congrArg (Subtype.val : {x : α // x ∉ S₁} → α) hab))
        (fun _ _ ↦ hf_nonneg n _) (fun _ ↦ le_rfl) ((hf_sum n).subtype _)
  have hfin_ev : ∀ᶠ n in atTop, |(∑ a ∈ S, f n a) - (∑ a ∈ S, g a)| < ε / 3 := by
    have hfin : Tendsto (fun n ↦ ∑ a ∈ S, f n a) atTop (𝓝 (∑ a ∈ S, g a)) :=
      tendsto_finset_sum_seq S fun a _ ↦ hpt a
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hfin (ε / 3) (by positivity)
    exact eventually_atTop.mpr ⟨N, fun n hn ↦ by simpa [Real.dist_eq] using hN n hn⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp (htail_f.and hfin_ev)
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hfn_tail, hfn_fin⟩ := hN n hn
  have htail_f_nonneg : 0 ≤ ∑' a : {a : α // a ∉ S}, f n a.1 :=
    tsum_nonneg fun a ↦ hf_nonneg n a.1
  have htail_g_nonneg : 0 ≤ ∑' a : {a : α // a ∉ S}, g a.1 :=
    tsum_nonneg fun a ↦ hg_nonneg a.1
  rw [Real.dist_eq, tsum_eq_sum_add_tsum_compl (hf_sum n) S,
    tsum_eq_sum_add_tsum_compl hg_sum S, abs_lt]
  have ⟨hfl, hfr⟩ := abs_lt.mp hfn_fin
  exact ⟨by linarith, by linarith⟩

/-- **Moment convergence in diamond categories**: if a tight sequence of nonnegative mass functions
on `IsoClass C` has finite moments converging to a well-behaved moment function `M` of a `PMF`
`ν`, and every squared epimorphism count is dominated by a nonnegative finite linear combination
of epimorphism counts, then `p n` converges to `ν` both pointwise and in `ℓ¹`. -/
theorem tendsto_of_tight_of_epiCount_sq_le_sum {p : ℕ → IsoClass C → ℝ} {ν : PMF (IsoClass C)}
    {M : MomentFunction C}
    (hp_nonneg : ∀ n c, 0 ≤ p n c) (hp_sum : ∀ n, Summable (p n))
    (hm_p : ∀ n, HasMoments (p n))
    (hν_hm : HasMoments (fun c ↦ (ν c).toReal))
    (hM_eq : momentOf (fun c ↦ (ν c).toReal) = M)
    (hWB : M.IsWellBehaved)
    (hlim : ∀ d : IsoClass C, Tendsto (fun n ↦ momentOf (p n) d) atTop (𝓝 (M d)))
    (htight : ∀ ε > 0, ∃ S : Finset (IsoClass C), ∀ᶠ n in atTop,
      ∑' c : {c : IsoClass C // c ∉ S}, p n c.1 ≤ ε)
    (hsq : ∀ d : IsoClass C, ∃ W : Finset (IsoClass C × ℝ), (∀ w ∈ W, 0 ≤ w.2) ∧
      ∀ c : IsoClass C, (epiCount c d : ℝ) ^ 2 ≤ ∑ w ∈ W, w.2 * (epiCount c w.1 : ℝ)) :
    (∀ c : IsoClass C, Tendsto (fun n ↦ p n c) atTop (𝓝 (ν c).toReal)) ∧
      Tendsto (fun n ↦ ∑' c : IsoClass C, |p n c - (ν c).toReal|) atTop (𝓝 0) := by
  obtain ⟨B, hB_nonneg, hB_le⟩ :=
    uniform_bound_of_tight_of_moment_tendsto hp_nonneg hp_sum hm_p hlim htight
  have hpt : ∀ c : IsoClass C, Tendsto (fun n ↦ p n c) atTop (𝓝 (ν c).toReal) := by
    intro c₀
    refine tendsto_of_subseq_tendsto fun ψ hψ ↦ ?_
    obtain ⟨φ, q, hφ_mono, hq_bounds, hq_pt, -⟩ :=
      exists_subseq_tendsto_of_nonneg_le hB_nonneg (fun n c ↦ ⟨hp_nonneg n c, hB_le n c⟩)
        hp_sum ψ
    have hr : Tendsto (fun k ↦ ψ (φ k)) atTop atTop := hψ.comp hφ_mono.tendsto_atTop
    obtain ⟨hq_hm, hq_mom⟩ :=
      momentOf_subseq_limit_eq hp_nonneg hp_sum hm_p hlim htight hsq hr hq_pt
    have hq_eq : q = fun c ↦ (ν c).toReal :=
      eq_of_momentOf_eq_of_isWellBehaved (fun c ↦ (hq_bounds c).1)
        (fun _ ↦ ENNReal.toReal_nonneg) hq_hm hν_hm hq_mom hM_eq hWB
    exact ⟨φ, by simpa [hq_eq] using hq_pt c₀⟩
  have hν_sum : Summable (fun c ↦ (ν c).toReal) := summable_pmf_toReal ν
  have htot : Tendsto (fun n ↦ ∑' c, p n c) atTop (𝓝 (∑' c, (ν c).toReal)) :=
    tendsto_tsum_of_tight_of_pt hp_nonneg (fun _ ↦ ENNReal.toReal_nonneg) hp_sum hν_sum hpt htight
  exact ⟨hpt, tendsto_tsum_abs_sub_of_tendsto_of_tsum_eq hp_nonneg (fun _ ↦ ENNReal.toReal_nonneg)
    hp_sum hν_sum hpt htot⟩

/-- **Moment convergence from moment covers**: bundled version deducing tail tightness directly
from moment covers via `isTight_of_moment_cover`. -/
theorem tendsto_of_moment_cover_of_epiCount_sq_le_sum {p : ℕ → IsoClass C → ℝ}
    {ν : PMF (IsoClass C)} {M : MomentFunction C}
    (hp_nonneg : ∀ n c, 0 ≤ p n c) (hp_sum : ∀ n, Summable (p n))
    (hm_p : ∀ n, HasMoments (p n))
    (hν_hm : HasMoments (fun c ↦ (ν c).toReal))
    (hM_eq : momentOf (fun c ↦ (ν c).toReal) = M)
    (hWB : M.IsWellBehaved)
    (hlim : ∀ d : IsoClass C, Tendsto (fun n ↦ momentOf (p n) d) atTop (𝓝 (M d)))
    (hcover : ∀ ε > 0, ∃ (S : Finset (IsoClass C)) (W : Finset (IsoClass C × ℝ)),
      (∀ w ∈ W, 0 ≤ w.2) ∧
      (∀ c ∉ S, (1 : ℝ) ≤ ∑ w ∈ W, w.2 * (epiCount c w.1 : ℝ)) ∧
      (∑ w ∈ W, w.2 * M w.1) < ε)
    (hsq : ∀ d : IsoClass C, ∃ W : Finset (IsoClass C × ℝ), (∀ w ∈ W, 0 ≤ w.2) ∧
      ∀ c : IsoClass C, (epiCount c d : ℝ) ^ 2 ≤ ∑ w ∈ W, w.2 * (epiCount c w.1 : ℝ)) :
    (∀ c : IsoClass C, Tendsto (fun n ↦ p n c) atTop (𝓝 (ν c).toReal)) ∧
      Tendsto (fun n ↦ ∑' c : IsoClass C, |p n c - (ν c).toReal|) atTop (𝓝 0) :=
  tendsto_of_tight_of_epiCount_sq_le_sum hp_nonneg hp_sum hm_p hν_hm hM_eq hWB hlim
    (isTight_of_moment_cover hp_nonneg hp_sum hm_p hlim hcover) hsq

/-- **Existence, uniqueness, and convergence from moment covers**: if nonnegative summable mass
functions `p n` on `IsoClass C` have total mass converging to `1` and finite moments converging to
a well-behaved moment function `M`, and `M` admits moment covers and quadratic epimorphism-count
domination, then there exists a unique `PMF` `ν` with moment function `M`, and `p n` converges to
`ν` both pointwise and in `ℓ¹`. -/
theorem exists_unique_pmf_and_tendsto_of_moment_cover_of_epiCount_sq_le_sum
    {p : ℕ → IsoClass C → ℝ} {M : MomentFunction C}
    (hp_nonneg : ∀ n c, 0 ≤ p n c) (hp_sum : ∀ n, Summable (p n))
    (hp_tot : Tendsto (fun n ↦ ∑' c, p n c) atTop (𝓝 1))
    (hm_p : ∀ n, HasMoments (p n))
    (hWB : M.IsWellBehaved)
    (hlim : ∀ d : IsoClass C, Tendsto (fun n ↦ momentOf (p n) d) atTop (𝓝 (M d)))
    (hcover : ∀ ε > 0, ∃ (S : Finset (IsoClass C)) (W : Finset (IsoClass C × ℝ)),
      (∀ w ∈ W, 0 ≤ w.2) ∧
      (∀ c ∉ S, (1 : ℝ) ≤ ∑ w ∈ W, w.2 * (epiCount c w.1 : ℝ)) ∧
      (∑ w ∈ W, w.2 * M w.1) < ε)
    (hsq : ∀ d : IsoClass C, ∃ W : Finset (IsoClass C × ℝ), (∀ w ∈ W, 0 ≤ w.2) ∧
      ∀ c : IsoClass C, (epiCount c d : ℝ) ^ 2 ≤ ∑ w ∈ W, w.2 * (epiCount c w.1 : ℝ)) :
    ∃ ν : PMF (IsoClass C),
      HasMoments (fun c ↦ (ν c).toReal) ∧
      momentOf (fun c ↦ (ν c).toReal) = M ∧
      (∀ ν' : PMF (IsoClass C), HasMoments (fun c ↦ (ν' c).toReal) →
        momentOf (fun c ↦ (ν' c).toReal) = M → ν' = ν) ∧
      (∀ c : IsoClass C, Tendsto (fun n ↦ p n c) atTop (𝓝 (ν c).toReal)) ∧
      Tendsto (fun n ↦ ∑' c : IsoClass C, |p n c - (ν c).toReal|) atTop (𝓝 0) := by
  -- Step 1: deduce tightness, a uniform pointwise bound, and a Helly limit `q` with moments `M`.
  have htight := isTight_of_moment_cover hp_nonneg hp_sum hm_p hlim hcover
  obtain ⟨B, hB_nonneg, hB_le⟩ :=
    uniform_bound_of_tight_of_moment_tendsto hp_nonneg hp_sum hm_p hlim htight
  obtain ⟨φ, q, hφ_mono, hq_bounds, hq_pt, -⟩ :=
    exists_subseq_tendsto_of_nonneg_le hB_nonneg (fun n c ↦ ⟨hp_nonneg n c, hB_le n c⟩)
      hp_sum id
  have hφ_tend : Tendsto φ atTop atTop := hφ_mono.tendsto_atTop
  obtain ⟨hq_hm, hq_mom⟩ :=
    momentOf_subseq_limit_eq hp_nonneg hp_sum hm_p hlim htight hsq hφ_tend hq_pt
  -- Step 2: show `q` has total mass `1` via discrete Fatou and tightness, defining the `PMF` `ν`.
  have htot_sub : Tendsto (fun k ↦ ∑' c, p (φ k) c) atTop (𝓝 1) := hp_tot.comp hφ_tend
  obtain ⟨K, hK⟩ := eventually_atTop.mp ((tendsto_order.mp htot_sub).2 2 (by norm_num))
  have hq_sum : Summable q :=
    (summable_and_tsum_le_of_tendsto (f := fun k ↦ p (φ (k + K))) (B := 2)
      (fun k c ↦ hp_nonneg _ c) (fun k ↦ hp_sum _)
      (fun c ↦ (hq_pt c).comp (tendsto_add_atTop_nat K))
      (fun k ↦ le_of_lt (hK (k + K) (Nat.le_add_left K k)))).1
  have htight_sub : ∀ ε > 0, ∃ S : Finset (IsoClass C), ∀ᶠ k in atTop,
      ∑' c : {c : IsoClass C // c ∉ S}, p (φ k) c.1 ≤ ε := fun ε hε ↦ by
    obtain ⟨S, hS⟩ := htight ε hε
    exact ⟨S, hφ_tend.eventually hS⟩
  have htot_q : Tendsto (fun k ↦ ∑' c, p (φ k) c) atTop (𝓝 (∑' c, q c)) :=
    tendsto_tsum_of_tight_of_pt (fun k c ↦ hp_nonneg (φ k) c) (fun c ↦ (hq_bounds c).1)
      (fun k ↦ hp_sum (φ k)) hq_sum hq_pt htight_sub
  have hq_tsum_one : ∑' c, q c = 1 := tendsto_nhds_unique htot_q htot_sub
  have hq_hasSum : HasSum (fun c ↦ ENNReal.ofReal (q c)) 1 := by
    rw [← ENNReal.ofReal_one, ← hq_tsum_one,
      ENNReal.ofReal_tsum_of_nonneg (fun c ↦ (hq_bounds c).1) hq_sum]
    exact CompleteLattice.summable.hasSum
  let ν : PMF (IsoClass C) := ⟨fun c ↦ ENNReal.ofReal (q c), hq_hasSum⟩
  have hν_toReal : (fun c ↦ (ν c).toReal) = q := funext fun c ↦
    ENNReal.toReal_ofReal (hq_bounds c).1
  have hν_hm : HasMoments (fun c ↦ (ν c).toReal) := hν_toReal ▸ hq_hm
  have hν_mom : momentOf (fun c ↦ (ν c).toReal) = M := hν_toReal ▸ hq_mom
  -- Step 3: conclude uniqueness and pointwise/`ℓ¹` convergence of the full sequence `p`.
  have hν_uniq : ∀ ν' : PMF (IsoClass C), HasMoments (fun c ↦ (ν' c).toReal) →
      momentOf (fun c ↦ (ν' c).toReal) = M → ν' = ν := fun _ hhm hmom ↦
    PMF.eq_of_momentOf_eq_of_isWellBehaved hhm hν_hm hmom hν_mom hWB
  obtain ⟨hpt, hL1⟩ := tendsto_of_tight_of_epiCount_sq_le_sum hp_nonneg hp_sum hm_p
    hν_hm hν_mom hWB hlim htight hsq
  exact ⟨ν, hν_hm, hν_mom, hν_uniq, hpt, hL1⟩

end MomentConvergence

/-! ### 5. Concrete non-vacuity witness on `Discrete Bool` -/

section DiscreteBoolWitness

private theorem isoClass_discrete_bool_eq (c : IsoClass (Discrete Bool)) :
    c = isoClassMk (Discrete.mk true) ∨ c = isoClassMk (Discrete.mk false) := by
  rw [← isoClassMk_isoClassRep c]
  cases h : (isoClassRep c).as
  · exact Or.inr (isoClassMk_eq_iff.mpr ⟨Discrete.eqToIso h⟩)
  · exact Or.inl (isoClassMk_eq_iff.mpr ⟨Discrete.eqToIso h⟩)

private theorem isoClassMk_discrete_bool_inj :
    Function.Injective (fun b : Bool ↦ isoClassMk (Discrete.mk b)) := fun b₁ b₂ h ↦ by
  obtain ⟨e⟩ := isoClassMk_eq_iff.mp h
  exact Discrete.eq_of_hom e.hom

private theorem epiCount_discrete_bool [DecidableEq (IsoClass (Discrete Bool))]
    (c d : IsoClass (Discrete Bool)) :
    epiCount c d = if c = d then 1 else 0 := by
  split_ifs with hcd
  · subst hcd
    rw [← isoClassMk_isoClassRep c, epiCount_isoClassMk]
    have _ : Unique {f : isoClassRep c ⟶ isoClassRep c // Epi f} :=
      { default := ⟨𝟙 _, inferInstance⟩
        uniq := fun ⟨f, _⟩ ↦ Subtype.ext (Subsingleton.elim _ _) }
    exact Nat.card_unique
  · rw [← isoClassMk_isoClassRep c, ← isoClassMk_isoClassRep d, epiCount_isoClassMk]
    have _ : IsEmpty {f : isoClassRep c ⟶ isoClassRep d // Epi f} :=
      ⟨fun ⟨f, _⟩ ↦ hcd <| by
        rw [← isoClassMk_isoClassRep c, ← isoClassMk_isoClassRep d]
        exact isoClassMk_eq_iff.mpr ⟨Discrete.eqToIso (Discrete.eq_of_hom f)⟩⟩
    exact Nat.card_eq_zero.mpr (Or.inl inferInstance)

private theorem momentOf_discrete_bool (f : IsoClass (Discrete Bool) → ℝ)
    (d : IsoClass (Discrete Bool)) : momentOf f d = f d := by
  classical
  rw [momentOf_apply]
  have hcongr : (fun c : IsoClass (Discrete Bool) ↦ (epiCount c d : ℝ) * f c) =
      fun c ↦ if c = d then f d else 0 := funext fun c ↦ by
    rw [epiCount_discrete_bool c d]; split_ifs with h <;> simp [h]
  rw [hcongr, tsum_ite_eq]

private theorem hasSum_bool_pmf_weights :
    HasSum (fun c : IsoClass (Discrete Bool) ↦
      ((1 : ENNReal) / 3) * (epiCount c (isoClassMk (Discrete.mk true)) : ENNReal) +
        ((2 : ENNReal) / 3) * (epiCount c (isoClassMk (Discrete.mk false)) : ENNReal)) 1 := by
  classical
  let cT : IsoClass (Discrete Bool) := isoClassMk (Discrete.mk true)
  let cF : IsoClass (Discrete Bool) := isoClassMk (Discrete.mk false)
  have hne : cT ≠ cF := fun h ↦ Bool.noConfusion (isoClassMk_discrete_bool_inj h)
  have hsum := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional _)
    (f := fun c : IsoClass (Discrete Bool) ↦
      ((1 : ENNReal) / 3) * (epiCount c cT : ENNReal) +
        ((2 : ENNReal) / 3) * (epiCount c cF : ENNReal))
    (s := {cT, cF}) fun c hc ↦ False.elim <| by
      rcases isoClass_discrete_bool_eq c with rfl | rfl <;> simp [cT, cF] at hc
  have heval : (∑ c ∈ ({cT, cF} : Finset (IsoClass (Discrete Bool))),
      (((1 : ENNReal) / 3) * (epiCount c cT : ENNReal) +
        ((2 : ENNReal) / 3) * (epiCount c cF : ENNReal))) = 1 := by
    rw [Finset.sum_pair hne, epiCount_discrete_bool cT cT, epiCount_discrete_bool cT cF,
      epiCount_discrete_bool cF cT, epiCount_discrete_bool cF cF]
    simp only [↓reduceIte, hne, hne.symm, Nat.cast_one, Nat.cast_zero, mul_one, mul_zero,
      add_zero, zero_add]
    rw [← ENNReal.add_div, show (1 : ENNReal) + 2 = 3 by norm_num,
      ENNReal.div_self (by norm_num) (by norm_num)]
  rwa [heval] at hsum

/-- Non-vacuity witness on `Discrete Bool`: an explicit varying sequence of distributions converges
pointwise and in `ℓ¹` to a non-degenerate `PMF` with weights `1/3` and `2/3` via
`tendsto_of_moment_cover_of_epiCount_sq_le_sum`, certifying joint satisfiability of all
hypotheses. -/
theorem tendsto_discrete_bool_of_diamondMomentConvergence :
    ∃ (p : ℕ → IsoClass (Discrete Bool) → ℝ) (ν : PMF (IsoClass (Discrete Bool))),
      (ν (isoClassMk (Discrete.mk true))).toReal = 1 / 3 ∧
      (ν (isoClassMk (Discrete.mk false))).toReal = 2 / 3 ∧
      (∀ n, p n (isoClassMk (Discrete.mk true)) = 1 / 3 + 1 / ((n : ℝ) + 4)) ∧
      (∀ n, p n (isoClassMk (Discrete.mk false)) = 2 / 3 - 1 / ((n : ℝ) + 4)) ∧
      (∀ c : IsoClass (Discrete Bool), Tendsto (fun n ↦ p n c) atTop (𝓝 (ν c).toReal)) ∧
      Tendsto (fun n ↦ ∑' c : IsoClass (Discrete Bool), |p n c - (ν c).toReal|) atTop (𝓝 0) := by
  classical
  let cT : IsoClass (Discrete Bool) := isoClassMk (Discrete.mk true)
  let cF : IsoClass (Discrete Bool) := isoClassMk (Discrete.mk false)
  let p : ℕ → IsoClass (Discrete Bool) → ℝ := fun n c ↦
    (1 / 3 + 1 / ((n : ℝ) + 4)) * (epiCount c cT : ℝ) +
      (2 / 3 - 1 / ((n : ℝ) + 4)) * (epiCount c cF : ℝ)
  let ν : PMF (IsoClass (Discrete Bool)) :=
    ⟨fun c ↦ ((1 : ENNReal) / 3) * (epiCount c cT : ENNReal) +
      ((2 : ENNReal) / 3) * (epiCount c cF : ENNReal), hasSum_bool_pmf_weights⟩
  have hne : cT ≠ cF := fun h ↦ Bool.noConfusion (isoClassMk_discrete_bool_inj h)
  have _ : Finite (IsoClass (Discrete Bool)) :=
    Finite.of_surjective (fun b : Bool ↦ isoClassMk (Discrete.mk b)) fun c ↦ by
      rcases isoClass_discrete_bool_eq c with rfl | rfl
      · exact ⟨true, rfl⟩
      · exact ⟨false, rfl⟩
  have hνT : (ν cT).toReal = (1 : ℝ) / 3 := by
    change (((1 : ENNReal) / 3) * (epiCount cT cT : ENNReal) +
      ((2 : ENNReal) / 3) * (epiCount cT cF : ENNReal)).toReal = 1 / 3
    rw [epiCount_discrete_bool cT cT, epiCount_discrete_bool cT cF]
    simp [hne]
  have hνF : (ν cF).toReal = (2 : ℝ) / 3 := by
    change (((1 : ENNReal) / 3) * (epiCount cF cT : ENNReal) +
      ((2 : ENNReal) / 3) * (epiCount cF cF : ENNReal)).toReal = 2 / 3
    rw [epiCount_discrete_bool cF cT, epiCount_discrete_bool cF cF]
    simp [hne.symm]
  have hpT : ∀ n, p n cT = (1 : ℝ) / 3 + 1 / ((n : ℝ) + 4) := fun n ↦ by
    dsimp only [p]
    rw [epiCount_discrete_bool cT cT, epiCount_discrete_bool cT cF]
    simp [hne]
  have hpF : ∀ n, p n cF = (2 : ℝ) / 3 - 1 / ((n : ℝ) + 4) := fun n ↦ by
    dsimp only [p]
    rw [epiCount_discrete_bool cF cT, epiCount_discrete_bool cF cF]
    simp [hne.symm]
  have hp_nonneg : ∀ n c, 0 ≤ p n c := fun n c ↦ by
    have h4 : (4 : ℝ) ≤ (n : ℝ) + 4 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hinv : 1 / ((n : ℝ) + 4) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h4
    rcases isoClass_discrete_bool_eq c with rfl | rfl
    · rw [show isoClassMk (Discrete.mk true) = cT from rfl, hpT n]
      positivity
    · rw [show isoClassMk (Discrete.mk false) = cF from rfl, hpF n]
      linarith
  have hinv_tend : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 4)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hlim : ∀ d : IsoClass (Discrete Bool),
      Tendsto (fun n ↦ momentOf (p n) d) atTop (𝓝 (momentOf (fun c ↦ (ν c).toReal) d)) := by
    intro d
    rw [momentOf_discrete_bool]
    simp_rw [momentOf_discrete_bool]
    rcases isoClass_discrete_bool_eq d with rfl | rfl
    · simp_rw [show isoClassMk (Discrete.mk true) = cT from rfl, hpT, hνT]
      simpa using (tendsto_const_nhds (x := (1 : ℝ) / 3)).add hinv_tend
    · simp_rw [show isoClassMk (Discrete.mk false) = cF from rfl, hpF, hνF]
      simpa using (tendsto_const_nhds (x := (2 : ℝ) / 3)).sub hinv_tend
  have hm_p : ∀ n, HasMoments (p n) := fun _ ↦ hasMoments_iff.mpr fun _ ↦ Summable.of_finite
  have hν_hm : HasMoments (fun c ↦ (ν c).toReal) := hasMoments_iff.mpr fun _ ↦ Summable.of_finite
  have hWB : (momentOf (fun c ↦ (ν c).toReal)).IsWellBehaved :=
    MomentFunction.isWellBehaved_iff.mpr fun _ ↦ Summable.of_finite
  obtain ⟨hpt, hL1⟩ := tendsto_of_moment_cover_of_epiCount_sq_le_sum hp_nonneg
    (fun _ ↦ Summable.of_finite) hm_p hν_hm rfl hWB hlim
    (fun ε hε ↦ ⟨{cT, cF}, ∅, fun _ h ↦ False.elim (Finset.notMem_empty _ h),
      fun c hc ↦ False.elim <| by
        rcases isoClass_discrete_bool_eq c with rfl | rfl <;> simp [cT, cF] at hc,
      by simpa using hε⟩)
    (fun d ↦ ⟨{(d, 1)}, by simp, fun c ↦ by
      simp only [Finset.sum_singleton, one_mul, epiCount_discrete_bool]
      split_ifs <;> norm_num⟩)
  exact ⟨p, ν, hνT, hνF, hpT, hpF, hpt, hL1⟩

end DiscreteBoolWitness
end CategoryTheory
