module

public import PaperLib.MeasureTheory.Integral.Daniell.Basic

import Mathlib.Data.EReal.BigOperators
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# The Daniell Extension, Beppo Levi, and Dominated Convergence Theorems

Starting from `Z : Type*`, `R : RieszSubspace Z`, and `I : DaniellIntegral R`, this module builds
the Daniell–Stone completion `(I.completionSubspace, I.completion)` and establishes the Beppo Levi
monotone convergence theorem, Lebesgue's dominated convergence theorem, and completion idempotence
without assuming a prior measurable space or measure on `Z`.

## Main declarations

* `MeasureTheory.IsUpperFunction`, `MeasureTheory.ne_bot_of_isUpperFunction`,
  `MeasureTheory.DaniellIntegral.upperElemIntegral`: cone `R^\uparrow` and functional `I^\uparrow`.
* `MeasureTheory.DaniellIntegral.upperIntegral`, `MeasureTheory.DaniellIntegral.lowerIntegral`,
  `MeasureTheory.DaniellIntegral.IsIntegrable`,
  `MeasureTheory.DaniellIntegral.isIntegrable_iff_forall_pos`: upper/lower Daniell integrals and
  the `ε`-sandwich integrability criterion.
* `MeasureTheory.DaniellIntegral.completionSubspace`, `MeasureTheory.DaniellIntegral.completion`,
  `MeasureTheory.DaniellIntegral.isIntegrable_of_monotone_tendsto`,
  `MeasureTheory.DaniellIntegral.tendsto_completion_of_monotone`,
  `MeasureTheory.DaniellIntegral.tendsto_completion_of_antitone`: completed Riesz space `\bar{R}`,
  extended Daniell integral `\bar{I}`, and Beppo Levi monotone convergence.
* `MeasureTheory.DaniellIntegral.mem_completionSubspace_of_dominated_tendsto`,
  `MeasureTheory.DaniellIntegral.tendsto_completion_of_dominated`,
  `MeasureTheory.DaniellIntegral.tendsto_completion_abs_sub_of_dominated`,
  `MeasureTheory.DaniellIntegral.completionSubspace_completion_eq`,
  `MeasureTheory.DaniellIntegral.completion_completion_apply`: Lebesgue dominated convergence and
  completion idempotence.
-/

@[expose] public section

namespace MeasureTheory

open Filter Set Topology

/-! ### 1. Extended-real order and finite-lattice helpers -/

section Helpers

private lemma eReal_iSup_add_iSup_of_monotone {a b : ℕ → ℝ} (ha : Monotone a) (hb : Monotone b) :
    (⨆ n : ℕ, ((a n + b n : ℝ) : EReal)) = (⨆ n : ℕ, (a n : EReal)) + ⨆ n : ℕ, (b n : EReal) := by
  refine le_antisymm (iSup_le fun n ↦ ?_) (EReal.add_le_of_forall_lt fun x hx y hy ↦ ?_)
  · rw [EReal.coe_add]
    exact add_le_add (le_iSup (fun k : ℕ ↦ (a k : EReal)) n) (le_iSup (fun k : ℕ ↦ (b k : EReal)) n)
  · obtain ⟨n, hn⟩ := lt_iSup_iff.mp hx; obtain ⟨m, hm⟩ := lt_iSup_iff.mp hy
    calc x + y ≤ (a (max n m) : EReal) + (b (max n m) : EReal) := add_le_add
          (hn.le.trans (EReal.coe_le_coe_iff.mpr (ha (le_max_left n m))))
          (hm.le.trans (EReal.coe_le_coe_iff.mpr (hb (le_max_right n m))))
      _ = ((a (max n m) + b (max n m) : ℝ) : EReal) := (EReal.coe_add _ _).symm
      _ ≤ ⨆ k : ℕ, ((a k + b k : ℝ) : EReal) :=
          le_iSup (fun k : ℕ ↦ ((a k + b k : ℝ) : EReal)) (max n m)

private lemma eReal_coe_mul_mono_of_nonneg {c : ℝ} (hc : 0 ≤ c) {x y : EReal} (hxy : x ≤ y) :
    (c : EReal) * x ≤ (c : EReal) * y := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp
  · cases x <;> cases y <;>
      simp_all [EReal.coe_mul_bot_of_pos hc_pos, EReal.coe_mul_top_of_pos hc_pos, ← EReal.coe_mul]

private lemma eReal_iSup_mul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (a : ℕ → ℝ) :
    (⨆ n : ℕ, ((c * a n : ℝ) : EReal)) = (c : EReal) * ⨆ n : ℕ, (a n : EReal) := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp
  · refine le_antisymm (iSup_le fun n ↦ (EReal.coe_mul c (a n)).trans_le <|
      eReal_coe_mul_mono_of_nonneg hc_pos.le (le_iSup (fun k : ℕ ↦ (a k : EReal)) n)) ?_
    rw [← EReal.ge_of_forall_gt_iff_ge]; intro r hr
    have hdiv : ((c⁻¹ * r : ℝ) : EReal) < ⨆ n : ℕ, (a n : EReal) := by
      by_contra! hle; have hmul := eReal_coe_mul_mono_of_nonneg hc_pos.le hle
      rw [← EReal.coe_mul, ← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul] at hmul
      exact not_lt_of_ge hmul hr
    obtain ⟨n, hn⟩ := lt_iSup_iff.mp hdiv
    have hnr : r < c * a n := by
      calc r = c * (c⁻¹ * r) := by rw [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul]
        _ < c * a n := mul_lt_mul_of_pos_left (EReal.coe_lt_coe_iff.mp hn) hc_pos
    exact (EReal.coe_lt_coe_iff.mpr hnr).le.trans (le_iSup (fun k : ℕ ↦ ((c * a k : ℝ) : EReal)) n)

private lemma eReal_sup_add_inf (x y : EReal) : (x ⊔ y) + (x ⊓ y) = x + y := by
  rcases le_total x y with h | h
  · rw [sup_eq_right.mpr h, inf_eq_left.mpr h, add_comm]
  · rw [sup_eq_left.mpr h, inf_eq_right.mpr h]

private lemma eReal_sup_zero_add_inf_zero_le {x y : EReal} (hxy : 0 ≤ x + y) :
    (x ⊔ 0) + (y ⊓ 0) ≤ x + y := by
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · rw [sup_eq_left.mpr hx, inf_eq_right.mpr hy, add_zero]; exact le_add_of_nonneg_right hy
  · rw [sup_eq_left.mpr hx, inf_eq_left.mpr hy]
  · rw [sup_eq_right.mpr hx, inf_eq_right.mpr hy, add_zero]; exact hxy
  · rw [sup_eq_right.mpr hx, inf_eq_left.mpr hy, zero_add]; exact hy.trans hxy

private lemma eReal_iSup_coe_eq_sSup_of_bddAbove {a : ℕ → ℝ} (hbdd : BddAbove (Set.range a)) :
    (⨆ k : ℕ, (a k : EReal)) = ((sSup (Set.range a) : ℝ) : EReal) := by
  let s : ℝ := sSup (Set.range a)
  refine le_antisymm (iSup_le fun n ↦ EReal.coe_le_coe_iff.mpr (le_csSup hbdd ⟨n, rfl⟩)) ?_
  generalize hT : (⨆ k : ℕ, (a k : EReal)) = T
  have h0 : (a 0 : EReal) ≤ T := hT ▸ le_iSup (fun k : ℕ ↦ (a k : EReal)) 0
  have hTs : T ≤ (s : EReal) :=
    hT ▸ iSup_le fun n ↦ EReal.coe_le_coe_iff.mpr (le_csSup hbdd ⟨n, rfl⟩)
  lift T to ℝ using ⟨fun ht ↦ EReal.coe_ne_top s (top_le_iff.mp (ht ▸ hTs)),
    fun hb ↦ EReal.coe_ne_bot _ (le_bot_iff.mp (hb ▸ h0))⟩ with t
  rw [EReal.coe_le_coe_iff]; refine csSup_le (Set.range_nonempty _) fun _ ⟨n, hn⟩ ↦ hn ▸ ?_
  exact EReal.coe_le_coe_iff.mp (show (a n : EReal) ≤ t from hT ▸ le_iSup (fun k ↦ (a k : EReal)) n)

private lemma rieszSubspace_coe_finset_sup'_apply {Z ι : Type*} {R : RieszSubspace Z}
    (s : Finset ι) (hs : s.Nonempty) (F : ι → R) (z : Z) :
    ((s.sup' hs F : R) : Z → ℝ) z = s.sup' hs (fun i ↦ (F i : Z → ℝ) z) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton => simp
  | cons _ _ _ ht ih =>
    rw [Finset.sup'_cons ht, Finset.sup'_cons ht, RieszSubspace.coe_sup, Pi.sup_apply, ih]

private lemma rieszSubspace_coe_finset_inf'_apply {Z ι : Type*} {R : RieszSubspace Z}
    (s : Finset ι) (hs : s.Nonempty) (F : ι → R) (z : Z) :
    ((s.inf' hs F : R) : Z → ℝ) z = s.inf' hs (fun i ↦ (F i : Z → ℝ) z) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton => simp
  | cons _ _ _ ht ih =>
    rw [Finset.inf'_cons ht, Finset.inf'_cons ht, RieszSubspace.coe_inf, Pi.inf_apply, ih]

private lemma sum_eps_div_two_pow_le (ε : ℝ) (hε : 0 ≤ ε) (n : ℕ) :
    (∑ k ∈ Finset.range n, ε / (2 : ℝ) ^ (k + 2)) ≤ ε / 2 := by
  have h_id : ∀ m : ℕ, (∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ (k + 2)) = 1 / 2 - (1 / 2) ^ (m + 1) :=
    fun m ↦ by induction m with | zero => simp | succ m ih => rw [Finset.sum_range_succ, ih]; ring
  have h_eq : (∑ k ∈ Finset.range n, ε / (2 : ℝ) ^ (k + 2)) =
      ε * ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ (k + 2) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [one_div, inv_pow, div_eq_mul_inv]
  rw [h_eq, h_id n]; have hpow : 0 ≤ (1 / 2 : ℝ) ^ (n + 1) := by positivity
  nlinarith

end Helpers

/-! ### 2. Upper functions (`IsUpperFunction`) and extended functional (`upperElemIntegral`) -/

/-- A function `u : Z → EReal` belongs to the cone of upper functions of `R : RieszSubspace Z`
(`u ∈ R^\uparrow`) if it is the pointwise supremum in `EReal` of a monotone sequence in `R`. -/
def IsUpperFunction {Z : Type*} (R : RieszSubspace Z) (u : Z → EReal) : Prop :=
  ∃ f : ℕ → R, Monotone f ∧ ∀ z : Z, u z = ⨆ n : ℕ, ((f n : Z → ℝ) z : EReal)

/-- Unfolded propositional definition of `MeasureTheory.IsUpperFunction`. -/
theorem isUpperFunction_def {Z : Type*} (R : RieszSubspace Z) (u : Z → EReal) :
    IsUpperFunction R u =
      (∃ f : ℕ → R, Monotone f ∧ ∀ z : Z, u z = ⨆ n : ℕ, ((f n : Z → ℝ) z : EReal)) := rfl

@[simp, grind =] theorem isUpperFunction_iff {Z : Type*} {R : RieszSubspace Z} {u : Z → EReal} :
    IsUpperFunction R u ↔
      ∃ f : ℕ → R, Monotone f ∧ ∀ z : Z, u z = ⨆ n : ℕ, ((f n : Z → ℝ) z : EReal) := Iff.rfl

section UpperFunctions
variable {Z : Type*} {R : RieszSubspace Z}

/-- Every upper function `u` for `R` takes values strictly above `⊥` (`u z ≠ ⊥`). -/
theorem ne_bot_of_isUpperFunction {u : Z → EReal} (hu : IsUpperFunction R u) (z : Z) : u z ≠ ⊥ := by
  obtain ⟨f, _, hf⟩ := hu; intro hbot
  exact EReal.coe_ne_bot _ (le_bot_iff.mp
    (hbot ▸ hf z ▸ le_iSup (fun n : ℕ ↦ ((f n : Z → ℝ) z : EReal)) 0))

/-- Every elementary function `f ∈ R` defines an upper function via coercion to `EReal`. -/
theorem isUpperFunction_coe (f : R) : IsUpperFunction R (fun z ↦ ((f : Z → ℝ) z : EReal)) :=
  ⟨fun _ ↦ f, monotone_const, fun _ ↦ ciSup_const.symm⟩

/-- The zero function `0 : Z → EReal` is an upper function for every `R : RieszSubspace Z`. -/
theorem isUpperFunction_zero (R : RieszSubspace Z) : IsUpperFunction R 0 := by
  simpa [RieszSubspace.coe_zero] using isUpperFunction_coe (0 : R)

/-- Pointwise sum of two upper functions for `R` is an upper function for `R`. -/
theorem isUpperFunction_add {u v : Z → EReal} (hu : IsUpperFunction R u)
    (hv : IsUpperFunction R v) : IsUpperFunction R (u + v) := by
  obtain ⟨f, hf_mono, hf_eq⟩ := hu; obtain ⟨g, hg_mono, hg_eq⟩ := hv
  refine ⟨fun n ↦ f n + g n, fun _ _ hmn ↦ add_le_add (hf_mono hmn) (hg_mono hmn), fun z ↦ ?_⟩
  rw [Pi.add_apply, hf_eq z, hg_eq z]
  exact (eReal_iSup_add_iSup_of_monotone
    (fun _ _ hmn ↦ hf_mono hmn z) (fun _ _ hmn ↦ hg_mono hmn z)).symm

/-- Nonnegative real scalar multiple `(c : EReal) * u ·` of an upper function is an upper
function. -/
theorem isUpperFunction_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) {u : Z → EReal}
    (hu : IsUpperFunction R u) : IsUpperFunction R (fun z ↦ (c : EReal) * u z) := by
  obtain ⟨f, hf_mono, hf_eq⟩ := hu
  refine ⟨fun n ↦ c • f n, fun _ _ hmn z ↦ mul_le_mul_of_nonneg_left (hf_mono hmn z) hc,
    fun z ↦ ?_⟩
  dsimp only; rw [hf_eq z]; exact (eReal_iSup_mul_of_nonneg hc (fun n ↦ (f n : Z → ℝ) z)).symm

/-- Pointwise binary supremum `u ⊔ v` of two upper functions is an upper function. -/
theorem isUpperFunction_sup {u v : Z → EReal} (hu : IsUpperFunction R u)
    (hv : IsUpperFunction R v) : IsUpperFunction R (u ⊔ v) := by
  obtain ⟨f, hf_mono, hf_eq⟩ := hu; obtain ⟨g, hg_mono, hg_eq⟩ := hv
  refine ⟨fun n ↦ f n ⊔ g n, fun _ _ hmn ↦ sup_le_sup (hf_mono hmn) (hg_mono hmn), fun z ↦ ?_⟩
  rw [Pi.sup_apply, hf_eq z, hg_eq z, ← iSup_sup_eq]
  exact iSup_congr fun n ↦ (Monotone.map_sup EReal.coe_strictMono.monotone _ _).symm

/-- Pointwise binary infimum `u ⊓ v` of two upper functions is an upper function. -/
theorem isUpperFunction_inf {u v : Z → EReal} (hu : IsUpperFunction R u)
    (hv : IsUpperFunction R v) : IsUpperFunction R (u ⊓ v) := by
  obtain ⟨f, hf_mono, hf_eq⟩ := hu; obtain ⟨g, hg_mono, hg_eq⟩ := hv
  refine ⟨fun n ↦ f n ⊓ g n, fun _ _ hmn ↦ inf_le_inf (hf_mono hmn) (hg_mono hmn), fun z ↦ ?_⟩
  rw [Pi.inf_apply, hf_eq z, hg_eq z]
  refine le_antisymm (le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_) (iSup_le fun n ↦ ?_)
  · obtain ⟨⟨n₁, hn₁⟩, ⟨n₂, hn₂⟩⟩ := (lt_inf_iff.mp hr).imp lt_iSup_iff.mp lt_iSup_iff.mp
    have hN : r < (((f (max n₁ n₂) ⊓ g (max n₁ n₂) : R) : Z → ℝ) z : EReal) := by
      rw [RieszSubspace.coe_inf, Pi.inf_apply, Monotone.map_inf EReal.coe_strictMono.monotone]
      exact lt_inf_iff.mpr
        ⟨hn₁.trans_le (EReal.coe_le_coe_iff.mpr (hf_mono (le_max_left n₁ n₂) z)),
         hn₂.trans_le (EReal.coe_le_coe_iff.mpr (hg_mono (le_max_right n₁ n₂) z))⟩
    exact hN.le.trans (le_iSup (fun n : ℕ ↦ (((f n ⊓ g n : R) : Z → ℝ) z : EReal)) (max n₁ n₂))
  · rw [RieszSubspace.coe_inf, Pi.inf_apply, Monotone.map_inf EReal.coe_strictMono.monotone]
    exact inf_le_inf (le_iSup (fun k : ℕ ↦ ((f k : Z → ℝ) z : EReal)) n)
      (le_iSup (fun k : ℕ ↦ ((g k : Z → ℝ) z : EReal)) n)

private lemma exists_monotone_iSup_of_isUpperFunction {u : ℕ → Z → EReal} (hu_mono : Monotone u)
    (hu : ∀ k : ℕ, IsUpperFunction R (u k)) :
    ∃ g : ℕ → R, Monotone g ∧ (∀ (n : ℕ) (z : Z), ((g n : Z → ℝ) z : EReal) ≤ u n z) ∧
      ∀ z : Z, (⨆ k : ℕ, u k z) = ⨆ n : ℕ, ((g n : Z → ℝ) z : EReal) := by
  choose f hf_mono hf_eq using hu
  have hne : ∀ n : ℕ, (Finset.range (n + 1)).Nonempty :=
    fun n ↦ ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n)⟩
  let g : ℕ → R := fun n ↦ (Finset.range (n + 1)).sup' (hne n) (fun k ↦ f k n)
  have hg_mono : Monotone g := monotone_nat_of_le_succ fun n ↦
    Finset.sup'_le (hne n) _ fun k hk ↦ (hf_mono k (Nat.le_succ n)).trans <|
      Finset.le_sup' (f · (n + 1))
        (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)))
  have hgn_le : ∀ (n : ℕ) (z : Z), ((g n : Z → ℝ) z : EReal) ≤ u n z := fun n z ↦ by
    rw [rieszSubspace_coe_finset_sup'_apply]
    obtain ⟨k, hk, hmax⟩ := Finset.exists_mem_eq_sup' (hne n) (fun j ↦ (f j n : Z → ℝ) z)
    rw [hmax]; exact (hf_eq k z ▸ le_iSup (fun m : ℕ ↦ ((f k m : Z → ℝ) z : EReal)) n).trans
      (hu_mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) z)
  refine ⟨g, hg_mono, hgn_le, fun z ↦ le_antisymm ?_
    (iSup_le fun n ↦ (hgn_le n z).trans (le_iSup (fun k : ℕ ↦ u k z) n))⟩
  refine iSup_le fun k ↦ ?_; rw [hf_eq k z]; refine iSup_le fun m ↦ ?_
  let N := max k m
  have hkN : k ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le (le_max_left k m))
  have hle : (f k N : Z → ℝ) z ≤ (g N : Z → ℝ) z := by
    rw [rieszSubspace_coe_finset_sup'_apply]; exact Finset.le_sup' (fun j ↦ (f j N : Z → ℝ) z) hkN
  exact (EReal.coe_le_coe_iff.mpr ((hf_mono k (le_max_right k m) z).trans hle)).trans
    (le_iSup (fun n : ℕ ↦ ((g n : Z → ℝ) z : EReal)) N)

/-- Pointwise countable supremum of a monotone sequence of upper functions is an upper function. -/
theorem isUpperFunction_iSup {u : ℕ → Z → EReal} (hu_mono : Monotone u)
    (hu : ∀ k : ℕ, IsUpperFunction R (u k)) : IsUpperFunction R (fun z ↦ ⨆ k : ℕ, u k z) := by
  obtain ⟨g, hg_mono, _, hg_eq⟩ := exists_monotone_iSup_of_isUpperFunction hu_mono hu
  exact ⟨g, hg_mono, hg_eq⟩

private lemma isUpperFunction_partialSum {u₀ : Z → EReal} (hu₀ : IsUpperFunction R u₀)
    {w : ℕ → Z → EReal} (hw : ∀ k : ℕ, IsUpperFunction R (w k)) (m : ℕ) :
    IsUpperFunction R (fun z ↦ u₀ z + ∑ k ∈ Finset.range (m + 1), w k z) := by
  induction m with
  | zero =>
    have h0 : (fun z ↦ u₀ z + ∑ k ∈ Finset.range 1, w k z) = u₀ + w 0 := by ext z; simp
    exact h0 ▸ isUpperFunction_add hu₀ (hw 0)
  | succ m ih =>
    have hs : (fun z ↦ u₀ z + ∑ k ∈ Finset.range (m + 2), w k z) =
        (fun z ↦ u₀ z + ∑ k ∈ Finset.range (m + 1), w k z) + w (m + 1) := by
      ext z; dsimp only [Pi.add_apply]; rw [Finset.sum_range_succ _ (m + 1), ← add_assoc]
    exact hs ▸ isUpperFunction_add ih (hw (m + 1))

/-- If `u₀` is an upper function and `w : ℕ → Z → EReal` is a sequence of nonnegative upper
functions, then `z ↦ ⨆ m, (u₀ z + ∑ k ∈ range (m + 1), w k z)` is an upper function. -/
theorem isUpperFunction_add_iSup_sum {u₀ : Z → EReal} (hu₀ : IsUpperFunction R u₀)
    {w : ℕ → Z → EReal} (hw : ∀ k : ℕ, IsUpperFunction R (w k))
    (hw_nonneg : ∀ (k : ℕ) (z : Z), 0 ≤ w k z) :
    IsUpperFunction R (fun z ↦ ⨆ m : ℕ, (u₀ z + ∑ k ∈ Finset.range (m + 1), w k z)) :=
  isUpperFunction_iSup (monotone_nat_of_le_succ fun m z ↦ by
    dsimp only; rw [Finset.sum_range_succ _ (m + 1), ← add_assoc]
    exact le_add_of_nonneg_right (hw_nonneg (m + 1) z)) (isUpperFunction_partialSum hu₀ hw)

end UpperFunctions

namespace DaniellIntegral

section UpperElemIntegral
variable {Z : Type*} {R : RieszSubspace Z}

/-- The extended Daniell integral `I.upperElemIntegral u` (`I^\uparrow(u) ∈ EReal`) of
`u : Z → EReal`, defined as the infimum of `⨆ n, (I (f n) : EReal)` over all monotone sequences
`f : ℕ → R` whose pointwise supremum in `EReal` dominates `u`. -/
noncomputable def upperElemIntegral (I : DaniellIntegral R) (u : Z → EReal) : EReal :=
  sInf {c : EReal | ∃ f : ℕ → R, Monotone f ∧
    (∀ z : Z, u z ≤ ⨆ n : ℕ, ((f n : Z → ℝ) z : EReal)) ∧ c = ⨆ n : ℕ, (I (f n) : EReal)}

/-- Unfolded definition of `MeasureTheory.DaniellIntegral.upperElemIntegral`. -/
theorem upperElemIntegral_def (I : DaniellIntegral R) (u : Z → EReal) :
    I.upperElemIntegral u = sInf {c : EReal | ∃ f : ℕ → R, Monotone f ∧
      (∀ z : Z, u z ≤ ⨆ n : ℕ, ((f n : Z → ℝ) z : EReal)) ∧ c = ⨆ n : ℕ, (I (f n) : EReal)} := rfl

/-- **Well-definedness of `I^\uparrow`.** Whenever `f : ℕ → R` is monotone and has pointwise
supremum `u` in `EReal`, `I.upperElemIntegral u = ⨆ n, (I (f n) : EReal)`. -/
theorem upperElemIntegral_eq_iSup (I : DaniellIntegral R) {u : Z → EReal} {f : ℕ → R}
    (hf : Monotone f) (hu : ∀ z : Z, u z = ⨆ n : ℕ, ((f n : Z → ℝ) z : EReal)) :
    I.upperElemIntegral u = ⨆ n : ℕ, (I (f n) : EReal) := by
  refine le_antisymm (sInf_le ⟨f, hf, fun z ↦ (hu z).le, rfl⟩) (le_sInf ?_)
  rintro _ ⟨g, hg, hug, rfl⟩
  exact I.iSup_le_iSup_of_monotone hf hg fun z ↦ (hu z).symm.trans_le (hug z)

/-- Monotonicity of `I.upperElemIntegral`: `u ≤ v` implies
`I.upperElemIntegral u ≤ I.upperElemIntegral v`. -/
theorem upperElemIntegral_mono (I : DaniellIntegral R) {u v : Z → EReal} (huv : u ≤ v) :
    I.upperElemIntegral u ≤ I.upperElemIntegral v :=
  sInf_le_sInf fun _ ⟨f, hf, hvf, hc⟩ ↦ ⟨f, hf, fun z ↦ (huv z).trans (hvf z), hc⟩

@[simp] theorem upperElemIntegral_coe (I : DaniellIntegral R) (f : R) :
    I.upperElemIntegral (fun z ↦ ((f : Z → ℝ) z : EReal)) = I f := by
  rw [I.upperElemIntegral_eq_iSup (f := fun _ ↦ f) monotone_const (fun _ ↦ ciSup_const.symm),
    ciSup_const]

@[simp] theorem upperElemIntegral_zero (I : DaniellIntegral R) : I.upperElemIntegral 0 = 0 := by
  have h0 := I.upperElemIntegral_coe (0 : R)
  simp only [RieszSubspace.coe_zero, Pi.zero_apply, EReal.coe_zero, map_zero] at h0; exact h0

/-- Nonnegativity of `I.upperElemIntegral`: `0 ≤ u` implies `0 ≤ I.upperElemIntegral u`. -/
theorem upperElemIntegral_nonneg (I : DaniellIntegral R) {u : Z → EReal} (hu : 0 ≤ u) :
    0 ≤ I.upperElemIntegral u := by
  simpa [I.upperElemIntegral_zero] using I.upperElemIntegral_mono hu

/-- For every upper function `u`, `I.upperElemIntegral u ≠ ⊥`. -/
theorem upperElemIntegral_ne_bot (I : DaniellIntegral R) {u : Z → EReal}
    (hu : IsUpperFunction R u) : I.upperElemIntegral u ≠ ⊥ := by
  obtain ⟨f, hf, hu_eq⟩ := hu; rw [I.upperElemIntegral_eq_iSup hf hu_eq]; intro hbot
  exact EReal.coe_ne_bot _ (le_bot_iff.mp (hbot ▸ le_iSup (fun n : ℕ ↦ (I (f n) : EReal)) 0))

/-- Additivity of `I.upperElemIntegral` on the cone of upper functions. -/
theorem upperElemIntegral_add (I : DaniellIntegral R) {u v : Z → EReal}
    (hu : IsUpperFunction R u) (hv : IsUpperFunction R v) :
    I.upperElemIntegral (u + v) = I.upperElemIntegral u + I.upperElemIntegral v := by
  obtain ⟨f, hf_mono, hf_eq⟩ := hu; obtain ⟨g, hg_mono, hg_eq⟩ := hv
  have hfg_eq : ∀ z : Z, (u + v) z = ⨆ n : ℕ, (((f n + g n : R) : Z → ℝ) z : EReal) := fun z ↦ by
    rw [Pi.add_apply, hf_eq z, hg_eq z]
    exact (eReal_iSup_add_iSup_of_monotone
      (fun _ _ hmn ↦ hf_mono hmn z) (fun _ _ hmn ↦ hg_mono hmn z)).symm
  rw [I.upperElemIntegral_eq_iSup (fun _ _ hmn ↦ add_le_add (hf_mono hmn) (hg_mono hmn)) hfg_eq,
    I.upperElemIntegral_eq_iSup hf_mono hf_eq, I.upperElemIntegral_eq_iSup hg_mono hg_eq]
  simp_rw [map_add]
  exact eReal_iSup_add_iSup_of_monotone
    (fun _ _ hmn ↦ I.mono (hf_mono hmn)) (fun _ _ hmn ↦ I.mono (hg_mono hmn))

/-- Nonnegative real homogeneity of `I.upperElemIntegral` on upper functions. -/
theorem upperElemIntegral_smul_of_nonneg (I : DaniellIntegral R) {c : ℝ} (hc : 0 ≤ c)
    {u : Z → EReal} (hu : IsUpperFunction R u) :
    I.upperElemIntegral (fun z ↦ (c : EReal) * u z) = (c : EReal) * I.upperElemIntegral u := by
  obtain ⟨f, hf_mono, hf_eq⟩ := hu
  have hcf_eq : ∀ z : Z, (c : EReal) * u z =
      ⨆ n : ℕ, (((c • f n : R) : Z → ℝ) z : EReal) := fun z ↦ by
    rw [hf_eq z]; exact (eReal_iSup_mul_of_nonneg hc (fun n ↦ (f n : Z → ℝ) z)).symm
  rw [I.upperElemIntegral_eq_iSup
      (fun _ _ hmn z ↦ mul_le_mul_of_nonneg_left (hf_mono hmn z) hc) hcf_eq,
    I.upperElemIntegral_eq_iSup hf_mono hf_eq]
  simp_rw [map_smul, smul_eq_mul]; exact eReal_iSup_mul_of_nonneg hc (fun n ↦ I (f n))

/-- Modularity of `I.upperElemIntegral` on upper functions:
`I^\uparrow(u ⊔ v) + I^\uparrow(u ⊓ v) = I^\uparrow(u) + I^\uparrow(v)`. -/
theorem upperElemIntegral_sup_add_inf (I : DaniellIntegral R) {u v : Z → EReal}
    (hu : IsUpperFunction R u) (hv : IsUpperFunction R v) :
    I.upperElemIntegral (u ⊔ v) + I.upperElemIntegral (u ⊓ v) =
      I.upperElemIntegral u + I.upperElemIntegral v := by
  rw [← I.upperElemIntegral_add (isUpperFunction_sup hu hv) (isUpperFunction_inf hu hv),
    ← I.upperElemIntegral_add hu hv]; congr 1; ext z; exact eReal_sup_add_inf (u z) (v z)

/-- Monotone countable continuity of `I.upperElemIntegral` on the cone of upper functions:
`I^\uparrow(⨆ k, u k) = ⨆ k, I^\uparrow(u k)` for every monotone sequence `u` of upper
functions. -/
theorem upperElemIntegral_iSup (I : DaniellIntegral R) {u : ℕ → Z → EReal} (hu_mono : Monotone u)
    (hu : ∀ k : ℕ, IsUpperFunction R (u k)) :
    I.upperElemIntegral (fun z ↦ ⨆ k : ℕ, u k z) = ⨆ k : ℕ, I.upperElemIntegral (u k) := by
  refine le_antisymm ?_ (iSup_le fun k ↦ I.upperElemIntegral_mono fun z ↦ le_iSup (u · z) k)
  obtain ⟨g, hg_mono, hgn_le, hg_eq⟩ := exists_monotone_iSup_of_isUpperFunction hu_mono hu
  rw [I.upperElemIntegral_eq_iSup hg_mono hg_eq]; refine iSup_le fun n ↦ ?_
  calc (I (g n) : EReal)
      = I.upperElemIntegral (fun z ↦ ((g n : Z → ℝ) z : EReal)) := (I.upperElemIntegral_coe _).symm
    _ ≤ I.upperElemIntegral (u n) := I.upperElemIntegral_mono (hgn_le n)
    _ ≤ ⨆ k : ℕ, I.upperElemIntegral (u k) := le_iSup (fun k : ℕ ↦ I.upperElemIntegral (u k)) n

/-- Nonnegative series identity for `I.upperElemIntegral`: for `u₀ ∈ R^\uparrow` and nonnegative
`w k ∈ R^\uparrow`, `I^\uparrow` commutes with the partial-sum supremum. -/
theorem upperElemIntegral_add_iSup_sum (I : DaniellIntegral R) {u₀ : Z → EReal}
    (hu₀ : IsUpperFunction R u₀) {w : ℕ → Z → EReal} (hw : ∀ k : ℕ, IsUpperFunction R (w k))
    (hw_nonneg : ∀ (k : ℕ) (z : Z), 0 ≤ w k z) :
    I.upperElemIntegral (fun z ↦ ⨆ m : ℕ, (u₀ z + ∑ k ∈ Finset.range (m + 1), w k z)) =
      ⨆ m : ℕ, (I.upperElemIntegral u₀ +
        ∑ k ∈ Finset.range (m + 1), I.upperElemIntegral (w k)) := by
  let s : ℕ → Z → EReal := fun m z ↦ u₀ z + ∑ k ∈ Finset.range (m + 1), w k z
  have hs_mono : Monotone s := monotone_nat_of_le_succ fun m z ↦ by
    dsimp only [s]; rw [Finset.sum_range_succ _ (m + 1), ← add_assoc]
    exact le_add_of_nonneg_right (hw_nonneg (m + 1) z)
  rw [I.upperElemIntegral_iSup hs_mono (isUpperFunction_partialSum hu₀ hw)]
  refine iSup_congr fun m ↦ ?_
  induction m with
  | zero =>
    have h0 : s 0 = u₀ + w 0 := by ext z; simp [s]
    rw [h0, I.upperElemIntegral_add hu₀ (hw 0), Finset.range_one, Finset.sum_singleton]
  | succ m ih =>
    have hs1 : s (m + 1) = s m + w (m + 1) := by
      ext z; dsimp [s]; rw [Finset.sum_range_succ _ (m + 1), ← add_assoc]
    rw [hs1, I.upperElemIntegral_add (isUpperFunction_partialSum hu₀ hw m) (hw (m + 1)), ih,
      Finset.sum_range_succ _ (m + 1), add_assoc]

end UpperElemIntegral

/-! ### 3. Upper and lower Daniell integrals and the `ε`-sandwich criterion -/

section UpperLowerIntegral
variable {Z : Type*} {R : RieszSubspace Z}

/-- The upper Daniell integral `I.upperIntegral f` (`\overline{I}(f) ∈ EReal`) of `f : Z → ℝ`,
defined as the infimum of `I.upperElemIntegral u` over all upper functions `u` dominating `f`. -/
noncomputable def upperIntegral (I : DaniellIntegral R) (f : Z → ℝ) : EReal :=
  sInf {c : EReal | ∃ u : Z → EReal, IsUpperFunction R u ∧
    (∀ z : Z, (f z : EReal) ≤ u z) ∧ c = I.upperElemIntegral u}

/-- Unfolded definition of `MeasureTheory.DaniellIntegral.upperIntegral`. -/
theorem upperIntegral_def (I : DaniellIntegral R) (f : Z → ℝ) :
    I.upperIntegral f = sInf {c : EReal | ∃ u : Z → EReal, IsUpperFunction R u ∧
      (∀ z : Z, (f z : EReal) ≤ u z) ∧ c = I.upperElemIntegral u} := rfl

/-- The lower Daniell integral `I.lowerIntegral f` (`\underline{I}(f) ∈ EReal`) of `f : Z → ℝ`,
defined by reflection duality `-I.upperIntegral (-f)`. -/
noncomputable def lowerIntegral (I : DaniellIntegral R) (f : Z → ℝ) : EReal :=
  -I.upperIntegral (-f)

/-- Unfolded definition of `MeasureTheory.DaniellIntegral.lowerIntegral`. -/
theorem lowerIntegral_def (I : DaniellIntegral R) (f : Z → ℝ) :
    I.lowerIntegral f = -I.upperIntegral (-f) := rfl

/-- Supremum characterization of `I.lowerIntegral f` over lower envelopes `-v ≤ f` with
`v ∈ R^\uparrow`. -/
theorem lowerIntegral_eq_sSup (I : DaniellIntegral R) (f : Z → ℝ) :
    I.lowerIntegral f = sSup {c : EReal | ∃ v : Z → EReal, IsUpperFunction R v ∧
      (∀ z : Z, -v z ≤ (f z : EReal)) ∧ c = -I.upperElemIntegral v} := by
  refine le_antisymm ?_ (sSup_le ?_)
  · rw [lowerIntegral_def, EReal.neg_le]; refine le_sInf fun _ ⟨v, hv, hvf, hc⟩ ↦ hc ▸ ?_
    exact EReal.neg_le.mpr (le_sSup ⟨v, hv, fun z ↦ EReal.neg_le.mpr (by simpa using hvf z), rfl⟩)
  · rintro _ ⟨v, hv, hvf, rfl⟩; rw [lowerIntegral_def, EReal.neg_le_neg_iff]
    exact sInf_le ⟨v, hv, fun z ↦ by simpa using EReal.neg_le.mp (hvf z), rfl⟩

/-- If `f : Z → ℝ` is itself an upper function when coerced to `EReal`, then
`I.upperIntegral f = I.upperElemIntegral (fun z ↦ (f z : EReal))`. -/
theorem upperIntegral_of_isUpperFunction (I : DaniellIntegral R) {f : Z → ℝ}
    (hf : IsUpperFunction R (fun z ↦ (f z : EReal))) :
    I.upperIntegral f = I.upperElemIntegral (fun z ↦ (f z : EReal)) :=
  le_antisymm (sInf_le ⟨_, hf, fun _ ↦ le_rfl, rfl⟩)
    (le_sInf fun _ ⟨_, _, hfu, hc⟩ ↦ hc ▸ I.upperElemIntegral_mono hfu)

@[simp] theorem upperIntegral_coe (I : DaniellIntegral R) (f : R) : I.upperIntegral f = I f := by
  rw [I.upperIntegral_of_isUpperFunction (isUpperFunction_coe f), I.upperElemIntegral_coe]

@[simp] theorem lowerIntegral_coe (I : DaniellIntegral R) (f : R) : I.lowerIntegral f = I f := by
  rw [lowerIntegral_def, ← RieszSubspace.coe_neg, I.upperIntegral_coe, map_neg, EReal.coe_neg,
    neg_neg]

@[simp] theorem upperIntegral_zero (I : DaniellIntegral R) : I.upperIntegral 0 = 0 := by
  simpa using I.upperIntegral_coe (0 : R)

@[simp] theorem lowerIntegral_zero (I : DaniellIntegral R) : I.lowerIntegral 0 = 0 := by
  simpa using I.lowerIntegral_coe (0 : R)

@[simp] theorem lowerIntegral_neg (I : DaniellIntegral R) (f : Z → ℝ) :
    I.lowerIntegral (-f) = -I.upperIntegral f := by rw [lowerIntegral_def, neg_neg]

/-- Reflection identity `I.upperIntegral (-f) = -I.lowerIntegral f`. -/
theorem upperIntegral_neg (I : DaniellIntegral R) (f : Z → ℝ) :
    I.upperIntegral (-f) = -I.lowerIntegral f := by rw [lowerIntegral_def, neg_neg]

/-- Monotonicity of `I.upperIntegral`: `f ≤ g` implies `I.upperIntegral f ≤ I.upperIntegral g`. -/
theorem upperIntegral_mono (I : DaniellIntegral R) {f g : Z → ℝ} (hfg : f ≤ g) :
    I.upperIntegral f ≤ I.upperIntegral g :=
  sInf_le_sInf fun _ ⟨u, hu, hgu, hc⟩ ↦
    ⟨u, hu, fun z ↦ (EReal.coe_le_coe_iff.mpr (hfg z)).trans (hgu z), hc⟩

/-- Monotonicity of `I.lowerIntegral`: `f ≤ g` implies `I.lowerIntegral f ≤ I.lowerIntegral g`. -/
theorem lowerIntegral_mono (I : DaniellIntegral R) {f g : Z → ℝ} (hfg : f ≤ g) :
    I.lowerIntegral f ≤ I.lowerIntegral g :=
  EReal.neg_le_neg_iff.mpr (I.upperIntegral_mono (neg_le_neg hfg))

private lemma upperIntegral_smul_le_of_pos (I : DaniellIntegral R) {c : ℝ} (hc : 0 < c)
    (f : Z → ℝ) : I.upperIntegral (c • f) ≤ (c : EReal) * I.upperIntegral f := by
  rw [← EReal.le_of_forall_lt_iff_le]; intro r hr
  have hdiv : I.upperIntegral f < ((c⁻¹ * r : ℝ) : EReal) := by
    by_contra! hle; have hmul := eReal_coe_mul_mono_of_nonneg hc.le hle
    rw [← EReal.coe_mul, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at hmul
    exact not_lt_of_ge hmul hr
  obtain ⟨_, ⟨u, hu, hfu, rfl⟩, hu_lt⟩ := sInf_lt_iff.mp hdiv
  have hcu_dom : ∀ z : Z, ((c • f) z : EReal) ≤ (c : EReal) * u z := fun z ↦ by
    rw [Pi.smul_apply, smul_eq_mul, EReal.coe_mul]; exact eReal_coe_mul_mono_of_nonneg hc.le (hfu z)
  have hle1 : I.upperIntegral (c • f) ≤ I.upperElemIntegral (fun z ↦ (c : EReal) * u z) :=
    sInf_le ⟨_, isUpperFunction_smul_of_nonneg hc.le hu, hcu_dom, rfl⟩
  rw [I.upperElemIntegral_smul_of_nonneg hc.le hu] at hle1
  refine hle1.trans ((eReal_coe_mul_mono_of_nonneg hc.le hu_lt.le).trans_eq ?_)
  rw [← EReal.coe_mul, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]

/-- Nonnegative real scaling of `I.upperIntegral`: for `0 ≤ c`,
`I.upperIntegral (c • f) = (c : EReal) * I.upperIntegral f`. -/
theorem upperIntegral_smul_of_nonneg (I : DaniellIntegral R) {c : ℝ} (hc : 0 ≤ c) (f : Z → ℝ) :
    I.upperIntegral (c • f) = (c : EReal) * I.upperIntegral f := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp
  · refine le_antisymm (I.upperIntegral_smul_le_of_pos hc_pos f) ?_
    have h1 := I.upperIntegral_smul_le_of_pos (inv_pos.mpr hc_pos) (c • f)
    rw [inv_smul_smul₀ hc_pos.ne'] at h1
    have hmul := eReal_coe_mul_mono_of_nonneg hc_pos.le h1
    cases hcf : I.upperIntegral (c • f) with
    | bot =>
      rwa [hcf, EReal.coe_mul_bot_of_pos (inv_pos.mpr hc_pos), EReal.coe_mul_bot_of_pos hc_pos]
        at hmul
    | coe y =>
      rwa [hcf, ← EReal.coe_mul, ← EReal.coe_mul, ← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul]
        at hmul
    | top =>
      rwa [hcf, EReal.coe_mul_top_of_pos (inv_pos.mpr hc_pos), EReal.coe_mul_top_of_pos hc_pos]
        at hmul

/-- Positive real scaling of `I.upperIntegral`: for `0 < c`,
`I.upperIntegral (c • f) = (c : EReal) * I.upperIntegral f`. -/
theorem upperIntegral_smul_of_pos (I : DaniellIntegral R) {c : ℝ} (hc : 0 < c) (f : Z → ℝ) :
    I.upperIntegral (c • f) = (c : EReal) * I.upperIntegral f :=
  I.upperIntegral_smul_of_nonneg hc.le f

/-- Nonnegative real scaling of `I.lowerIntegral`: for `0 ≤ c`,
`I.lowerIntegral (c • f) = (c : EReal) * I.lowerIntegral f`. -/
theorem lowerIntegral_smul_of_nonneg (I : DaniellIntegral R) {c : ℝ} (hc : 0 ≤ c) (f : Z → ℝ) :
    I.lowerIntegral (c • f) = (c : EReal) * I.lowerIntegral f := by
  rw [lowerIntegral_def, ← smul_neg, I.upperIntegral_smul_of_nonneg hc, lowerIntegral_def, mul_neg]

/-- Positive real scaling of `I.lowerIntegral`: for `0 < c`,
`I.lowerIntegral (c • f) = (c : EReal) * I.lowerIntegral f`. -/
theorem lowerIntegral_smul_of_pos (I : DaniellIntegral R) {c : ℝ} (hc : 0 < c) (f : Z → ℝ) :
    I.lowerIntegral (c • f) = (c : EReal) * I.lowerIntegral f :=
  I.lowerIntegral_smul_of_nonneg hc.le f

/-- Subadditivity of `I.upperIntegral` whenever `{I.upperIntegral f, I.upperIntegral g}` avoids
`{⊥, ⊤}`. -/
theorem upperIntegral_add_le (I : DaniellIntegral R) {f g : Z → ℝ}
    (h₁ : I.upperIntegral f ≠ ⊥ ∨ I.upperIntegral g ≠ ⊤)
    (h₂ : I.upperIntegral f ≠ ⊤ ∨ I.upperIntegral g ≠ ⊥) :
    I.upperIntegral (f + g) ≤ I.upperIntegral f + I.upperIntegral g := by
  refine EReal.le_add_of_forall_gt h₁ h₂ fun a ha b hb ↦ ?_
  obtain ⟨_, ⟨u, hu, hfu, rfl⟩, hua⟩ := sInf_lt_iff.mp ha
  obtain ⟨_, ⟨v, hv, hgv, rfl⟩, hvb⟩ := sInf_lt_iff.mp hb
  have huv_dom : ∀ z : Z, ((f + g) z : EReal) ≤ (u + v) z := fun z ↦ by
    rw [Pi.add_apply, EReal.coe_add, Pi.add_apply]; exact add_le_add (hfu z) (hgv z)
  calc I.upperIntegral (f + g)
      ≤ I.upperElemIntegral (u + v) := sInf_le ⟨u + v, isUpperFunction_add hu hv, huv_dom, rfl⟩
    _ = I.upperElemIntegral u + I.upperElemIntegral v := I.upperElemIntegral_add hu hv
    _ ≤ a + b := add_le_add hua.le hvb.le

/-- Subadditivity of `I.upperIntegral` when both upper integrals are `< ⊤`. -/
theorem upperIntegral_add_le_of_lt_top (I : DaniellIntegral R) {f g : Z → ℝ}
    (hf : I.upperIntegral f < ⊤) (hg : I.upperIntegral g < ⊤) :
    I.upperIntegral (f + g) ≤ I.upperIntegral f + I.upperIntegral g :=
  I.upperIntegral_add_le (.inr hg.ne) (.inl hf.ne)

/-- Superadditivity of `I.lowerIntegral` whenever `{I.lowerIntegral f, I.lowerIntegral g}` avoids
`{⊥, ⊤}`. -/
theorem le_lowerIntegral_add (I : DaniellIntegral R) {f g : Z → ℝ}
    (h₁ : I.lowerIntegral f ≠ ⊥ ∨ I.lowerIntegral g ≠ ⊤)
    (h₂ : I.lowerIntegral f ≠ ⊤ ∨ I.lowerIntegral g ≠ ⊥) :
    I.lowerIntegral f + I.lowerIntegral g ≤ I.lowerIntegral (f + g) := by
  rw [lowerIntegral_def (f := f + g), neg_add]
  have h₁' : I.upperIntegral (-f) ≠ ⊥ ∨ I.upperIntegral (-g) ≠ ⊤ := by
    simpa [lowerIntegral_def] using h₂
  have h₂' : I.upperIntegral (-f) ≠ ⊤ ∨ I.upperIntegral (-g) ≠ ⊥ := by
    simpa [lowerIntegral_def] using h₁
  have hneg := EReal.neg_le_neg_iff.mpr (I.upperIntegral_add_le h₁' h₂')
  rwa [EReal.neg_add h₁' h₂', sub_eq_add_neg, ← lowerIntegral_def, ← lowerIntegral_def] at hneg

/-- For every `f : Z → ℝ`, the lower Daniell integral never exceeds the upper Daniell integral. -/
theorem lowerIntegral_le_upperIntegral (I : DaniellIntegral R) (f : Z → ℝ) :
    I.lowerIntegral f ≤ I.upperIntegral f := by
  rw [lowerIntegral_def]; refine le_sInf fun _ ⟨u, hu, hfu, hcu⟩ ↦ hcu ▸ EReal.neg_le.mpr ?_
  refine le_sInf fun _ ⟨v, hv, hnfv, hcv⟩ ↦ hcv ▸ ?_
  have h0_le : (0 : Z → EReal) ≤ u + v := fun z ↦ by
    have h0 : (0 : EReal) = (f z : EReal) + ((-f z : ℝ) : EReal) := by
      rw [← EReal.coe_add, add_neg_cancel, EReal.coe_zero]
    exact h0.trans_le (add_le_add (hfu z) (hnfv z))
  have hI0 : (0 : EReal) ≤ I.upperElemIntegral v + I.upperElemIntegral u := by
    rw [add_comm, ← I.upperElemIntegral_add hu hv]; exact I.upperElemIntegral_nonneg h0_le
  have hsub := EReal.sub_le_of_le_add hI0; rwa [sub_eq_add_neg, zero_add] at hsub

/-- A real-valued function `f : Z → ℝ` is Daniell integrable with respect to `I` (`f ∈ \bar{R}`)
if its lower and upper Daniell integrals agree at a finite real value. -/
def IsIntegrable (I : DaniellIntegral R) (f : Z → ℝ) : Prop :=
  ∃ c : ℝ, I.lowerIntegral f = c ∧ I.upperIntegral f = c

/-- Unfolded propositional definition of `MeasureTheory.DaniellIntegral.IsIntegrable`. -/
theorem isIntegrable_def (I : DaniellIntegral R) (f : Z → ℝ) :
    I.IsIntegrable f = (∃ c : ℝ, I.lowerIntegral f = c ∧ I.upperIntegral f = c) := rfl

@[simp, grind =] theorem isIntegrable_iff (I : DaniellIntegral R) {f : Z → ℝ} :
    I.IsIntegrable f ↔ ∃ c : ℝ, I.lowerIntegral f = c ∧ I.upperIntegral f = c := Iff.rfl

/-- Whenever upper functions `u, v ∈ R^\uparrow` satisfy `-v ≤ f ≤ u` and
`I.upperElemIntegral u + I.upperElemIntegral v < ⊤`, both `I.upperElemIntegral u` and
`I.upperElemIntegral v` are finite and sandwich `I.lowerIntegral f` and `I.upperIntegral f`. -/
theorem upperElemIntegral_ne_top_and_bounds_of_sandwich (I : DaniellIntegral R) {f : Z → ℝ}
    {u v : Z → EReal} (hu : IsUpperFunction R u) (hv : IsUpperFunction R v)
    (hf : ∀ z : Z, -v z ≤ (f z : EReal) ∧ (f z : EReal) ≤ u z)
    (hsum : I.upperElemIntegral u + I.upperElemIntegral v < ⊤) :
    I.upperElemIntegral u ≠ ⊤ ∧ I.upperElemIntegral v ≠ ⊤ ∧
      -I.upperElemIntegral v ≤ I.lowerIntegral f ∧
      I.upperIntegral f ≤ I.upperElemIntegral u := by
  have hne := (EReal.add_ne_top_iff_ne_top₂ (I.upperElemIntegral_ne_bot hu)
    (I.upperElemIntegral_ne_bot hv)).mp hsum.ne
  refine ⟨hne.1, hne.2, ?_, sInf_le ⟨u, hu, fun z ↦ (hf z).2, rfl⟩⟩
  rw [lowerIntegral_def, EReal.neg_le_neg_iff]
  exact sInf_le ⟨v, hv, fun z ↦ by simpa using EReal.neg_le.mp (hf z).1, rfl⟩

/-- **`ε`-sandwich criterion for Daniell integrability.** A function `f : Z → ℝ` is Daniell
integrable iff for every `ε > 0` there exist upper functions `u, v ∈ R^\uparrow` with `-v ≤ f ≤ u`
and `I^\uparrow(u) + I^\uparrow(v) < ε`. -/
theorem isIntegrable_iff_forall_pos (I : DaniellIntegral R) {f : Z → ℝ} :
    I.IsIntegrable f ↔
      ∀ ε : ℝ, 0 < ε → ∃ u v : Z → EReal, IsUpperFunction R u ∧ IsUpperFunction R v ∧
        (∀ z : Z, -v z ≤ (f z : EReal) ∧ (f z : EReal) ≤ u z) ∧
        I.upperElemIntegral u + I.upperElemIntegral v < (ε : EReal) := by
  refine ⟨fun ⟨c, hlow, hupp⟩ ε hε ↦ ?_, fun hsand ↦ ?_⟩
  · have hu_lt : I.upperIntegral f < ((c + ε / 2 : ℝ) : EReal) := by
      rw [hupp, EReal.coe_lt_coe_iff]; linarith
    have hv_lt : I.upperIntegral (-f) < ((-c + ε / 2 : ℝ) : EReal) := by
      rw [upperIntegral_neg, hlow, ← EReal.coe_neg, EReal.coe_lt_coe_iff]; linarith
    obtain ⟨_, ⟨u, hu, hfu, rfl⟩, hu_int⟩ := sInf_lt_iff.mp hu_lt
    obtain ⟨_, ⟨v, hv, hnfv, rfl⟩, hv_int⟩ := sInf_lt_iff.mp hv_lt
    refine ⟨u, v, hu, hv, fun z ↦ ⟨EReal.neg_le.mpr (by simpa using hnfv z), hfu z⟩, ?_⟩
    exact (EReal.add_lt_add hu_int hv_int).trans_eq (by rw [← EReal.coe_add]; congr 1; ring)
  · obtain ⟨u₁, v₁, hu₁, hv₁, hf₁, hsum₁⟩ := hsand 1 one_pos
    obtain ⟨hu₁_top, hv₁_top, hlow₁, hupp₁⟩ := I.upperElemIntegral_ne_top_and_bounds_of_sandwich
      hu₁ hv₁ hf₁ (hsum₁.trans (EReal.coe_lt_top 1))
    have hle := I.lowerIntegral_le_upperIntegral f
    have hlow_bot : I.lowerIntegral f ≠ ⊥ := fun hb ↦
      hv₁_top (EReal.neg_eq_bot_iff.mp (le_bot_iff.mp (hb ▸ hlow₁)))
    have hupp_top : I.upperIntegral f ≠ ⊤ := fun ht ↦ hu₁_top (top_le_iff.mp (ht ▸ hupp₁))
    lift I.lowerIntegral f to ℝ using
      ⟨fun ht ↦ hupp_top (top_le_iff.mp (ht ▸ hle)), hlow_bot⟩ with L hL
    lift I.upperIntegral f to ℝ using
      ⟨hupp_top, fun hb ↦ hlow_bot (le_bot_iff.mp (hb ▸ hle))⟩ with U hU
    have hUL : U ≤ L := le_of_forall_pos_lt_add fun ε hε ↦ by
      obtain ⟨u, v, hu, hv, hf, hsum⟩ := hsand ε hε
      obtain ⟨hu_top, hv_top, hlow, hupp⟩ := I.upperElemIntegral_ne_top_and_bounds_of_sandwich
        hu hv hf (hsum.trans (EReal.coe_lt_top ε))
      lift I.upperElemIntegral u to ℝ using ⟨hu_top, I.upperElemIntegral_ne_bot hu⟩ with a
      lift I.upperElemIntegral v to ℝ using ⟨hv_top, I.upperElemIntegral_ne_bot hv⟩ with b
      have hb : -b ≤ L := EReal.coe_le_coe_iff.mp (by simpa [← hL] using hlow)
      have hab : a + b < ε := EReal.coe_lt_coe_iff.mp (by simpa [← EReal.coe_add] using hsum)
      linarith [EReal.coe_le_coe_iff.mp (hU ▸ hupp)]
    obtain rfl : L = U := le_antisymm (EReal.coe_le_coe_iff.mp hle) hUL
    exact ⟨L, hL.symm, hU.symm⟩

end UpperLowerIntegral

/-! ### 4. Completed Riesz subspace (`completionSubspace`), Beppo Levi, and `completion` -/

section Completion
variable {Z : Type*} {R : RieszSubspace Z}

/-- Every elementary function `f ∈ R` is Daniell integrable. -/
theorem isIntegrable_coe (I : DaniellIntegral R) (f : R) : I.IsIntegrable f :=
  ⟨I f, I.lowerIntegral_coe f, I.upperIntegral_coe f⟩

/-- The zero function `0 : Z → ℝ` is Daniell integrable. -/
theorem isIntegrable_zero (I : DaniellIntegral R) : I.IsIntegrable 0 := I.isIntegrable_coe 0

private lemma lower_and_upperIntegral_add_of_eq (I : DaniellIntegral R) {f g : Z → ℝ} {cf cg : ℝ}
    (hlf : I.lowerIntegral f = cf) (huf : I.upperIntegral f = cf)
    (hlg : I.lowerIntegral g = cg) (hug : I.upperIntegral g = cg) :
    I.lowerIntegral (f + g) = ((cf + cg : ℝ) : EReal) ∧
      I.upperIntegral (f + g) = ((cf + cg : ℝ) : EReal) := by
  have hlow_le : ((cf + cg : ℝ) : EReal) ≤ I.lowerIntegral (f + g) := by
    rw [EReal.coe_add, ← hlf, ← hlg]
    exact I.le_lowerIntegral_add (.inl (hlf ▸ EReal.coe_ne_bot cf))
      (.inl (hlf ▸ EReal.coe_ne_top cf))
  have hupp_le : I.upperIntegral (f + g) ≤ ((cf + cg : ℝ) : EReal) :=
    (I.upperIntegral_add_le_of_lt_top (huf ▸ EReal.coe_lt_top cf)
      (hug ▸ EReal.coe_lt_top cg)).trans_eq (by rw [huf, hug, EReal.coe_add])
  have hmid := I.lowerIntegral_le_upperIntegral (f + g)
  exact ⟨le_antisymm (hmid.trans hupp_le) hlow_le, le_antisymm hupp_le (hlow_le.trans hmid)⟩

private lemma lower_and_upperIntegral_smul_of_eq (I : DaniellIntegral R) (r : ℝ) {f : Z → ℝ}
    {c : ℝ} (hlf : I.lowerIntegral f = c) (huf : I.upperIntegral f = c) :
    I.lowerIntegral (r • f) = ((r * c : ℝ) : EReal) ∧
      I.upperIntegral (r • f) = ((r * c : ℝ) : EReal) := by
  rcases le_total 0 r with hr | hr
  · exact ⟨by rw [I.lowerIntegral_smul_of_nonneg hr, hlf, EReal.coe_mul],
      by rw [I.upperIntegral_smul_of_nonneg hr, huf, EReal.coe_mul]⟩
  · have hnr : 0 ≤ -r := neg_nonneg.mpr hr
    have h_eq : r • f = (-r) • (-f) := by ext z; simp
    refine ⟨?_, ?_⟩
    · rw [h_eq, I.lowerIntegral_smul_of_nonneg hnr, lowerIntegral_neg, huf, ← EReal.coe_neg,
        ← EReal.coe_mul]; congr 1; ring
    · rw [h_eq, I.upperIntegral_smul_of_nonneg hnr, upperIntegral_neg, hlf, ← EReal.coe_neg,
        ← EReal.coe_mul]; congr 1; ring

/-- Negation preserves Daniell integrability. -/
theorem IsIntegrable.neg {I : DaniellIntegral R} {f : Z → ℝ} (hf : I.IsIntegrable f) :
    I.IsIntegrable (-f) := by
  obtain ⟨c, hlow, hupp⟩ := hf
  exact ⟨-c, by rw [lowerIntegral_neg, hupp, EReal.coe_neg],
    by rw [upperIntegral_neg, hlow, EReal.coe_neg]⟩

/-- Pointwise addition preserves Daniell integrability. -/
theorem IsIntegrable.add {I : DaniellIntegral R} {f g : Z → ℝ}
    (hf : I.IsIntegrable f) (hg : I.IsIntegrable g) : I.IsIntegrable (f + g) := by
  obtain ⟨cf, hlf, huf⟩ := hf; obtain ⟨cg, hlg, hug⟩ := hg
  exact ⟨cf + cg, I.lower_and_upperIntegral_add_of_eq hlf huf hlg hug⟩

/-- Pointwise subtraction preserves Daniell integrability. -/
theorem IsIntegrable.sub {I : DaniellIntegral R} {f g : Z → ℝ}
    (hf : I.IsIntegrable f) (hg : I.IsIntegrable g) : I.IsIntegrable (f - g) :=
  sub_eq_add_neg f g ▸ IsIntegrable.add hf (IsIntegrable.neg hg)

/-- Real scalar multiplication preserves Daniell integrability. -/
theorem IsIntegrable.smul {I : DaniellIntegral R} (r : ℝ) {f : Z → ℝ} (hf : I.IsIntegrable f) :
    I.IsIntegrable (r • f) := by
  obtain ⟨c, hlf, huf⟩ := hf; exact ⟨r * c, I.lower_and_upperIntegral_smul_of_eq r hlf huf⟩

/-- Positive part `f⁺ = f ⊔ 0` preserves Daniell integrability. -/
theorem IsIntegrable.posPart {I : DaniellIntegral R} {f : Z → ℝ} (hf : I.IsIntegrable f) :
    I.IsIntegrable f⁺ := by
  rw [isIntegrable_iff_forall_pos] at hf ⊢; intro ε hε
  obtain ⟨u, v, hu, hv, hfv, hsum⟩ := hf ε hε
  have hu' := isUpperFunction_sup hu (isUpperFunction_zero R)
  have hv' := isUpperFunction_inf hv (isUpperFunction_zero R)
  refine ⟨u ⊔ 0, v ⊓ 0, hu', hv', fun z ↦ ⟨?_, ?_⟩, ?_⟩
  · rw [Pi.inf_apply, Pi.zero_apply]
    rcases le_total 0 (v z) with hv0 | hv0
    · rw [inf_eq_right.mpr hv0, neg_zero]; exact EReal.coe_nonneg.mpr (posPart_nonneg f z)
    · rw [inf_eq_left.mpr hv0]; exact (hfv z).1.trans (EReal.coe_le_coe_iff.mpr (le_posPart f z))
  · rw [Pi.sup_apply, Pi.zero_apply]; change (((f z ⊔ 0 : ℝ) : EReal)) ≤ u z ⊔ 0
    rw [Monotone.map_sup EReal.coe_strictMono.monotone, EReal.coe_zero]
    exact sup_le_sup_right (hfv z).2 0
  · have hle : (u ⊔ 0) + (v ⊓ 0) ≤ u + v := fun z ↦ eReal_sup_zero_add_inf_zero_le <| by
      have h0 : (0 : EReal) = (f z : EReal) + ((-f z : ℝ) : EReal) := by
        rw [← EReal.coe_add, add_neg_cancel, EReal.coe_zero]
      exact h0.trans_le (add_le_add (hfv z).2 (by simpa using EReal.neg_le.mp (hfv z).1))
    exact ((I.upperElemIntegral_add hu' hv').symm.trans_le
      ((I.upperElemIntegral_mono hle).trans_eq (I.upperElemIntegral_add hu hv))).trans_lt hsum

/-- Negative part `f⁻ = (-f)⁺` preserves Daniell integrability. -/
theorem IsIntegrable.negPart {I : DaniellIntegral R} {f : Z → ℝ} (hf : I.IsIntegrable f) :
    I.IsIntegrable f⁻ := negPart_def f ▸ IsIntegrable.posPart (IsIntegrable.neg hf)

/-- Pointwise modulus `|f| = f⁺ + f⁻` preserves Daniell integrability. -/
theorem IsIntegrable.abs {I : DaniellIntegral R} {f : Z → ℝ} (hf : I.IsIntegrable f) :
    I.IsIntegrable |f| :=
  posPart_add_negPart f ▸ IsIntegrable.add (IsIntegrable.posPart hf) (IsIntegrable.negPart hf)

/-- The completed Riesz subspace `\bar{R}` of all `I`-integrable real-valued functions on `Z`. -/
noncomputable def completionSubspace (I : DaniellIntegral R) : RieszSubspace Z where
  carrier := {f : Z → ℝ | I.IsIntegrable f}
  zero_mem' := I.isIntegrable_zero
  add_mem' hf hg := IsIntegrable.add hf hg
  smul_mem' r _ hf := IsIntegrable.smul r hf
  abs_mem' hf := IsIntegrable.abs hf

@[simp] theorem mem_completionSubspace {I : DaniellIntegral R} {f : Z → ℝ} :
    f ∈ I.completionSubspace ↔ I.IsIntegrable f := Iff.rfl

/-- Every elementary function in `R` belongs to `I.completionSubspace`. -/
theorem le_completionSubspace (I : DaniellIntegral R) : R ≤ I.completionSubspace :=
  fun f hf ↦ I.isIntegrable_coe ⟨f, hf⟩

/-- Pointwise binary supremum `f ⊔ g` preserves Daniell integrability. -/
theorem IsIntegrable.sup {I : DaniellIntegral R} {f g : Z → ℝ}
    (hf : I.IsIntegrable f) (hg : I.IsIntegrable g) : I.IsIntegrable (f ⊔ g) :=
  I.completionSubspace.sup_mem hf hg

/-- Pointwise binary infimum `f ⊓ g` preserves Daniell integrability. -/
theorem IsIntegrable.inf {I : DaniellIntegral R} {f g : Z → ℝ}
    (hf : I.IsIntegrable f) (hg : I.IsIntegrable g) : I.IsIntegrable (f ⊓ g) :=
  I.completionSubspace.inf_mem hf hg

private lemma coe_toReal_upperIntegral_of_mem (I : DaniellIntegral R) (f : I.completionSubspace) :
    (((I.upperIntegral (f : Z → ℝ)).toReal : ℝ) : EReal) = I.upperIntegral (f : Z → ℝ) := by
  obtain ⟨c, _, hu⟩ := f.2; rw [hu, EReal.toReal_coe]

private lemma coe_toReal_eq_lowerIntegral_of_mem (I : DaniellIntegral R)
    (f : I.completionSubspace) :
    (((I.upperIntegral (f : Z → ℝ)).toReal : ℝ) : EReal) = I.lowerIntegral (f : Z → ℝ) := by
  obtain ⟨c, hl, hu⟩ := f.2; rw [hu, hl, EReal.toReal_coe]

private lemma toReal_upperIntegral_add_of_mem (I : DaniellIntegral R)
    (f g : I.completionSubspace) :
    (I.upperIntegral ((f + g : I.completionSubspace) : Z → ℝ)).toReal =
      (I.upperIntegral (f : Z → ℝ)).toReal + (I.upperIntegral (g : Z → ℝ)).toReal := by
  obtain ⟨cf, hlf, huf⟩ := f.2; obtain ⟨cg, hlg, hug⟩ := g.2
  have heq := (I.lower_and_upperIntegral_add_of_eq hlf huf hlg hug).2
  change (I.upperIntegral ((f : Z → ℝ) + g)).toReal = _
  rw [heq, huf, hug, EReal.toReal_coe, EReal.toReal_coe, EReal.toReal_coe]

private lemma toReal_upperIntegral_smul_of_mem (I : DaniellIntegral R) (r : ℝ)
    (f : I.completionSubspace) :
    (I.upperIntegral ((r • f : I.completionSubspace) : Z → ℝ)).toReal =
      r * (I.upperIntegral (f : Z → ℝ)).toReal := by
  obtain ⟨c, hlf, huf⟩ := f.2
  have heq := (I.lower_and_upperIntegral_smul_of_eq r hlf huf).2
  change (I.upperIntegral (r • (f : Z → ℝ))).toReal = _
  rw [heq, huf, EReal.toReal_coe, EReal.toReal_coe]

private lemma toReal_upperIntegral_nonneg_of_mem (I : DaniellIntegral R)
    {f : I.completionSubspace} (hf : 0 ≤ f) : 0 ≤ (I.upperIntegral (f : Z → ℝ)).toReal := by
  rw [← EReal.coe_nonneg, coe_toReal_upperIntegral_of_mem]; simpa using I.upperIntegral_mono hf

private lemma upperIntegral_le_iSup_of_monotone_dom (I : DaniellIntegral R)
    {f : ℕ → I.completionSubspace} (hf : Monotone f) {g : Z → ℝ}
    (hdom_g : ∀ z : Z, (g z : EReal) ≤ ⨆ k : ℕ, ((f k : Z → ℝ) z : EReal)) :
    I.upperIntegral g ≤ ⨆ k : ℕ, (((I.upperIntegral (f k : Z → ℝ)).toReal : ℝ) : EReal) := by
  let val : I.completionSubspace → ℝ := fun h ↦ (I.upperIntegral (h : Z → ℝ)).toReal
  generalize hS : (⨆ k : ℕ, (val (f k) : EReal)) = S
  cases S with
  | bot =>
    exfalso; exact EReal.coe_ne_bot _
      (le_bot_iff.mp (hS ▸ le_iSup (fun k : ℕ ↦ (val (f k) : EReal)) 0))
  | top => exact le_top
  | coe s =>
    have hs : ∀ k : ℕ, val (f k) ≤ s := fun k ↦
      EReal.coe_le_coe_iff.mp (hS ▸ le_iSup (fun m : ℕ ↦ (val (f m) : EReal)) k)
    rw [← EReal.le_of_forall_lt_iff_le]; intro r hr
    let ε := r - s
    have hε : 0 < ε := sub_pos.mpr (EReal.coe_lt_coe_iff.mp hr)
    obtain ⟨_, ⟨u₀, hu₀, hfu₀, rfl⟩, hu₀_int⟩ := sInf_lt_iff.mp
      (show I.upperIntegral (f 0) < ((val (f 0) + ε / 2 : ℝ) : EReal) by
        rw [← coe_toReal_upperIntegral_of_mem I (f 0), EReal.coe_lt_coe_iff]; linarith)
    let d : ℕ → I.completionSubspace := fun k ↦ f (k + 1) - f k
    have hw_ex : ∀ k : ℕ, ∃ w : Z → EReal, IsUpperFunction R w ∧
        (∀ z : Z, ((d k : Z → ℝ) z : EReal) ≤ w z) ∧
        I.upperElemIntegral w ≤ ((val (d k) + ε / (2 : ℝ) ^ (k + 2) : ℝ) : EReal) := fun k ↦ by
      obtain ⟨_, ⟨w, hw, hdw, rfl⟩, hw_int⟩ := sInf_lt_iff.mp
        (show I.upperIntegral (d k) < ((val (d k) + ε / (2 : ℝ) ^ (k + 2) : ℝ) : EReal) by
          rw [← coe_toReal_upperIntegral_of_mem I (d k), EReal.coe_lt_coe_iff]
          have hp : 0 < ε / (2 : ℝ) ^ (k + 2) := by positivity
          linarith)
      exact ⟨w, hw, hdw, hw_int.le⟩
    choose w hw_upper hw_dom hw_int using hw_ex
    have hw_nonneg : ∀ (k : ℕ) (z : Z), 0 ≤ w k z := fun k z ↦
      (EReal.coe_nonneg.mpr (sub_nonneg.mpr (hf (Nat.le_succ k) z))).trans (hw_dom k z)
    let u : Z → EReal := fun z ↦ ⨆ m : ℕ, (u₀ z + ∑ k ∈ Finset.range (m + 1), w k z)
    have hgu : ∀ z : Z, (g z : EReal) ≤ u z := fun z ↦ (hdom_g z).trans <| iSup_le fun n ↦ by
      cases n with
      | zero =>
        have h0 : u₀ z + w 0 z = u₀ z + ∑ k ∈ Finset.range (0 + 1), w k z := by simp
        exact (hfu₀ z).trans ((le_add_of_nonneg_right (hw_nonneg 0 z)).trans
          (h0.trans_le (le_iSup (fun m : ℕ ↦ u₀ z + ∑ k ∈ Finset.range (m + 1), w k z) 0)))
      | succ m =>
        have htel : (f (m + 1) : Z → ℝ) z =
            (f 0 : Z → ℝ) z + ∑ k ∈ Finset.range (m + 1), (d k : Z → ℝ) z := by
          have hsub := Finset.sum_range_sub (fun k ↦ (f k : Z → ℝ) z) (m + 1)
          dsimp only [d]; simp only [RieszSubspace.coe_sub, Pi.sub_apply]; linarith
        rw [htel, EReal.coe_add, EReal.coe_finsetSum]
        exact (add_le_add (hfu₀ z) (Finset.sum_le_sum fun k _ ↦ hw_dom k z)).trans
          (le_iSup (fun q : ℕ ↦ u₀ z + ∑ k ∈ Finset.range (q + 1), w k z) m)
    have h_le_u : I.upperIntegral g ≤ I.upperElemIntegral u :=
      sInf_le ⟨u, isUpperFunction_add_iSup_sum hu₀ hw_upper hw_nonneg, hgu, rfl⟩
    refine h_le_u.trans ?_; rw [I.upperElemIntegral_add_iSup_sum hu₀ hw_upper hw_nonneg]
    refine iSup_le fun m ↦ (add_le_add hu₀_int.le (Finset.sum_le_sum fun k _ ↦ hw_int k)).trans ?_
    rw [← EReal.coe_finsetSum, ← EReal.coe_add, EReal.coe_le_coe_iff, Finset.sum_add_distrib]
    have hmap : ∀ k, val (d k) = val (f (k + 1)) - val (f k) := fun k ↦ by
      have hadd := toReal_upperIntegral_add_of_mem I (d k) (f k)
      have hdk : d k + f k = f (k + 1) := sub_add_cancel (f (k + 1)) (f k)
      dsimp only [val]; linarith [hdk ▸ hadd]
    have hsub := Finset.sum_range_sub (fun k ↦ val (f k)) (m + 1)
    simp_rw [hmap]; dsimp only [ε]
    linarith [sum_eps_div_two_pow_le ε hε.le (m + 1), hs (m + 1)]

private lemma lower_and_upperIntegral_eq_iSup_of_monotone_tendsto (I : DaniellIntegral R)
    {f : ℕ → I.completionSubspace} (hf : Monotone f) {g : Z → ℝ}
    (hg : ∀ z : Z, Filter.Tendsto (fun n ↦ (f n : Z → ℝ) z) Filter.atTop (nhds (g z))) :
    I.lowerIntegral g = (⨆ k : ℕ, (((I.upperIntegral (f k : Z → ℝ)).toReal : ℝ) : EReal)) ∧
      I.upperIntegral g = ⨆ k : ℕ, (((I.upperIntegral (f k : Z → ℝ)).toReal : ℝ) : EReal) := by
  have hfg : ∀ k : ℕ, (f k : Z → ℝ) ≤ g := fun k z ↦
    ge_of_tendsto (hg z) (Filter.eventually_atTop.mpr ⟨k, fun m hkm ↦ hf hkm z⟩)
  have hS_le_low := iSup_le fun k ↦ (coe_toReal_eq_lowerIntegral_of_mem I (f k)).trans_le
    (I.lowerIntegral_mono (hfg k))
  have hlow_le_upp := I.lowerIntegral_le_upperIntegral g
  have hupp_le_S := upperIntegral_le_iSup_of_monotone_dom I hf fun z ↦
    le_of_tendsto' (EReal.tendsto_coe.mpr (hg z)) fun n ↦
      le_iSup (fun k : ℕ ↦ ((f k : Z → ℝ) z : EReal)) n
  exact ⟨le_antisymm (hlow_le_upp.trans hupp_le_S) hS_le_low,
    le_antisymm hupp_le_S (hS_le_low.trans hlow_le_upp)⟩

private lemma tendsto_toReal_upperIntegral_zero_of_antitone (I : DaniellIntegral R)
    {g : ℕ → I.completionSubspace} (hg_anti : Antitone g) (hg_nonneg : ∀ n, 0 ≤ g n)
    (hg_tendsto : ∀ z : Z, Filter.Tendsto (fun n ↦ (g n : Z → ℝ) z) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n ↦ (I.upperIntegral (g n : Z → ℝ)).toReal) Filter.atTop (nhds 0) := by
  have hneg_lim : ∀ z : Z, Filter.Tendsto (fun n ↦ ((-g n : I.completionSubspace) : Z → ℝ) z)
      Filter.atTop (nhds ((0 : Z → ℝ) z)) := fun z ↦ by simpa using (hg_tendsto z).neg
  have h0 := (lower_and_upperIntegral_eq_iSup_of_monotone_tendsto I
    (fun _ _ hmn ↦ neg_le_neg (hg_anti hmn)) hneg_lim).2
  rw [I.upperIntegral_zero] at h0
  have hI_anti : Antitone (fun n ↦ (I.upperIntegral (g n : Z → ℝ)).toReal) := fun m n hmn ↦ by
    have hsub := toReal_upperIntegral_nonneg_of_mem I (sub_nonneg.mpr (hg_anti hmn))
    have hadd := toReal_upperIntegral_add_of_mem I (g m - g n) (g n)
    rw [sub_add_cancel] at hadd; linarith
  refine tendsto_atTop_isGLB hI_anti ⟨fun _ ⟨n, hn⟩ ↦ hn ▸
    toReal_upperIntegral_nonneg_of_mem I (hg_nonneg n), fun c hc ↦ ?_⟩
  have hle : (0 : EReal) ≤ ((-c : ℝ) : EReal) := h0 ▸ iSup_le fun k ↦ by
    have hnk : (I.upperIntegral ((-g k : I.completionSubspace) : Z → ℝ)).toReal =
        -(I.upperIntegral (g k : Z → ℝ)).toReal := by
      simpa using toReal_upperIntegral_smul_of_mem I (-1) (g k)
    rw [hnk, EReal.coe_le_coe_iff]
    linarith [show c ≤ (I.upperIntegral (g k : Z → ℝ)).toReal from hc ⟨k, rfl⟩]
  linarith [EReal.coe_le_coe_iff.mp hle]

/-- The extended Daniell integral `\bar{I}` on `I.completionSubspace`, packaged as a
`DaniellIntegral I.completionSubspace`. -/
noncomputable def completion (I : DaniellIntegral R) : DaniellIntegral I.completionSubspace :=
  ofTendstoZero
    { toFun := fun f ↦ (I.upperIntegral (f : Z → ℝ)).toReal
      map_add' := fun f g ↦ by exact toReal_upperIntegral_add_of_mem I f g
      map_smul' := fun r f ↦ by
        simp only [RingHom.id_apply, smul_eq_mul]; exact toReal_upperIntegral_smul_of_mem I r f }
    (fun _ hf ↦ by exact toReal_upperIntegral_nonneg_of_mem I hf)
    (fun _ hg_anti hg_nonneg hg_tendsto ↦ by
      exact tendsto_toReal_upperIntegral_zero_of_antitone I hg_anti hg_nonneg hg_tendsto)

/-- `I.completion f` equals `(I.upperIntegral f).toReal`. -/
theorem completion_eq_toReal_upperIntegral (I : DaniellIntegral R) (f : I.completionSubspace) :
    I.completion f = (I.upperIntegral (f : Z → ℝ)).toReal := by simp [completion]

@[simp] theorem completion_apply_coe (I : DaniellIntegral R) (f : R) :
    I.completion ⟨f, I.le_completionSubspace f.2⟩ = I f := by
  rw [completion_eq_toReal_upperIntegral, I.upperIntegral_coe, EReal.toReal_coe]

@[simp] theorem restrict_completion (I : DaniellIntegral R) :
    I.completion.restrict I.le_completionSubspace = I := by ext f; simp

/-- For every `f : I.completionSubspace`, `I.upperIntegral f = (I.completion f : EReal)`. -/
theorem upperIntegral_eq_completion (I : DaniellIntegral R) (f : I.completionSubspace) :
    I.upperIntegral (f : Z → ℝ) = I.completion f := by
  rw [completion_eq_toReal_upperIntegral]; exact (coe_toReal_upperIntegral_of_mem I f).symm

/-- For every `f : I.completionSubspace`, `I.lowerIntegral f = (I.completion f : EReal)`. -/
theorem lowerIntegral_eq_completion (I : DaniellIntegral R) (f : I.completionSubspace) :
    I.lowerIntegral (f : Z → ℝ) = I.completion f := by
  rw [completion_eq_toReal_upperIntegral]; exact (coe_toReal_eq_lowerIntegral_of_mem I f).symm

/-- **Beppo Levi monotone convergence (upper integral formula).** If `f : ℕ → I.completionSubspace`
is monotone and converges pointwise to `g : Z → ℝ`, then
`I.upperIntegral g = ⨆ k, (I.completion (f k) : EReal)`. -/
theorem upperIntegral_eq_iSup_completion_of_monotone (I : DaniellIntegral R)
    {f : ℕ → I.completionSubspace} {g : Z → ℝ} (hf : Monotone f)
    (hg : ∀ z : Z, Filter.Tendsto (fun n ↦ (f n : Z → ℝ) z) Filter.atTop (nhds (g z))) :
    I.upperIntegral g = ⨆ k : ℕ, (I.completion (f k) : EReal) := by
  simp_rw [completion_eq_toReal_upperIntegral]
  exact (lower_and_upperIntegral_eq_iSup_of_monotone_tendsto I hf hg).2

/-- **Beppo Levi monotone convergence (lower integral formula).** If `f : ℕ → I.completionSubspace`
is monotone and converges pointwise to `g : Z → ℝ`, then
`I.lowerIntegral g = ⨆ k, (I.completion (f k) : EReal)`. -/
theorem lowerIntegral_eq_iSup_completion_of_monotone (I : DaniellIntegral R)
    {f : ℕ → I.completionSubspace} {g : Z → ℝ} (hf : Monotone f)
    (hg : ∀ z : Z, Filter.Tendsto (fun n ↦ (f n : Z → ℝ) z) Filter.atTop (nhds (g z))) :
    I.lowerIntegral g = ⨆ k : ℕ, (I.completion (f k) : EReal) := by
  simp_rw [completion_eq_toReal_upperIntegral]
  exact (lower_and_upperIntegral_eq_iSup_of_monotone_tendsto I hf hg).1

/-- **Beppo Levi monotone integrability criterion.** For a monotone sequence
`f : ℕ → I.completionSubspace` converging pointwise to `g : Z → ℝ`, `g` is Daniell integrable iff
`I.completion (f n)` is bounded above in `ℝ`. -/
theorem isIntegrable_iff_bddAbove_of_monotone_tendsto (I : DaniellIntegral R)
    {f : ℕ → I.completionSubspace} {g : Z → ℝ} (hf : Monotone f)
    (hg : ∀ z : Z, Filter.Tendsto (fun n ↦ (f n : Z → ℝ) z) Filter.atTop (nhds (g z))) :
    I.IsIntegrable g ↔ BddAbove (Set.range fun n ↦ I.completion (f n)) := by
  have hlow := I.lowerIntegral_eq_iSup_completion_of_monotone hf hg
  have hupp := I.upperIntegral_eq_iSup_completion_of_monotone hf hg
  refine ⟨fun ⟨c, _, hc⟩ ↦ ⟨c, fun _ ⟨n, hn⟩ ↦ hn ▸ EReal.coe_le_coe_iff.mp
    (hc ▸ hupp ▸ le_iSup (fun k : ℕ ↦ (I.completion (f k) : EReal)) n)⟩, fun hbdd ↦ ?_⟩
  have h_eq := eReal_iSup_coe_eq_sSup_of_bddAbove hbdd
  exact ⟨sSup (Set.range fun n ↦ I.completion (f n)), hlow.trans h_eq, hupp.trans h_eq⟩

/-- **Beppo Levi monotone integrability.** If `f : ℕ → I.completionSubspace` is monotone with
bounded integrals and converges pointwise to `g : Z → ℝ`, then `g` is Daniell integrable. -/
theorem isIntegrable_of_monotone_tendsto (I : DaniellIntegral R)
    {f : ℕ → I.completionSubspace} {g : Z → ℝ} (hf : Monotone f)
    (hbdd : BddAbove (Set.range fun n ↦ I.completion (f n)))
    (hg : ∀ z : Z, Filter.Tendsto (fun n ↦ (f n : Z → ℝ) z) Filter.atTop (nhds (g z))) :
    I.IsIntegrable g :=
  (I.isIntegrable_iff_bddAbove_of_monotone_tendsto hf hg).mpr hbdd

/-- **Beppo Levi supremum formula.** If `f : ℕ → I.completionSubspace` is monotone with integrals
bounded above and converges pointwise to `g` (`hg_mem : g ∈ I.completionSubspace`), then
`I.completion ⟨g, hg_mem⟩ = sSup (Set.range fun n ↦ I.completion (f n))`. -/
theorem completion_eq_sSup_of_monotone (I : DaniellIntegral R)
    {f : ℕ → I.completionSubspace} {g : Z → ℝ} (hf : Monotone f)
    (hbdd : BddAbove (Set.range fun n ↦ I.completion (f n)))
    (hg : ∀ z : Z, Filter.Tendsto (fun n ↦ (f n : Z → ℝ) z) Filter.atTop (nhds (g z)))
    (hg_mem : g ∈ I.completionSubspace) :
    I.completion ⟨g, hg_mem⟩ = sSup (Set.range fun n ↦ I.completion (f n)) := by
  have hupp := I.upperIntegral_eq_iSup_completion_of_monotone hf hg
  rw [I.upperIntegral_eq_completion ⟨g, hg_mem⟩, eReal_iSup_coe_eq_sSup_of_bddAbove hbdd] at hupp
  exact EReal.coe_eq_coe_iff.mp hupp

/-- **Beppo Levi monotone convergence theorem.** If `f : ℕ → I.completionSubspace` is monotone,
`I.completion (f n)` is bounded above in `ℝ`, and `f n` converges pointwise to `g : Z → ℝ`, then
`g ∈ I.completionSubspace` and `I.completion (f n) → I.completion ⟨g, hg_mem⟩`. -/
theorem tendsto_completion_of_monotone (I : DaniellIntegral R)
    {f : ℕ → I.completionSubspace} {g : Z → ℝ} (hf : Monotone f)
    (hbdd : BddAbove (Set.range fun n ↦ I.completion (f n)))
    (hg : ∀ z : Z, Filter.Tendsto (fun n ↦ (f n : Z → ℝ) z) Filter.atTop (nhds (g z))) :
    ∃ hg_mem : g ∈ I.completionSubspace,
      Filter.Tendsto (fun n ↦ I.completion (f n)) Filter.atTop
        (nhds (I.completion ⟨g, hg_mem⟩)) := by
  have hg_mem : g ∈ I.completionSubspace := I.isIntegrable_of_monotone_tendsto hf hbdd hg
  refine ⟨hg_mem, ?_⟩; rw [I.completion_eq_sSup_of_monotone hf hbdd hg hg_mem]
  exact tendsto_atTop_isLUB (fun _ _ hmn ↦ I.completion.mono (hf hmn))
    (isLUB_csSup (Set.range_nonempty _) hbdd)

private lemma bddAbove_range_completion_neg_of_bddBelow (I : DaniellIntegral R)
    {f : ℕ → I.completionSubspace} (hbdd : BddBelow (Set.range fun n ↦ I.completion (f n))) :
    BddAbove (Set.range fun n ↦ I.completion (-f n)) := by
  obtain ⟨b, hb⟩ := hbdd; refine ⟨-b, ?_⟩; rintro _ ⟨n, rfl⟩
  dsimp only; rw [map_neg]; linarith [hb ⟨n, rfl⟩]

/-- **Antitone Beppo Levi integrability criterion.** For an antitone sequence
`f : ℕ → I.completionSubspace` converging pointwise to `g : Z → ℝ`, `g` is Daniell integrable iff
`I.completion (f n)` is bounded below in `ℝ`. -/
theorem isIntegrable_iff_bddBelow_of_antitone_tendsto (I : DaniellIntegral R)
    {f : ℕ → I.completionSubspace} {g : Z → ℝ} (hf : Antitone f)
    (hg : ∀ z : Z, Filter.Tendsto (fun n ↦ (f n : Z → ℝ) z) Filter.atTop (nhds (g z))) :
    I.IsIntegrable g ↔ BddBelow (Set.range fun n ↦ I.completion (f n)) := by
  have hneg_mono : Monotone (fun n ↦ -f n) := fun _ _ hmn ↦ neg_le_neg (hf hmn)
  have hneg_lim : ∀ z : Z, Filter.Tendsto (fun n ↦ ((-f n : I.completionSubspace) : Z → ℝ) z)
      Filter.atTop (nhds ((-g) z)) := fun z ↦ (hg z).neg
  refine ⟨fun hg_int ↦ ?_, fun hbdd ↦ ?_⟩
  · obtain ⟨c, hc⟩ := (I.isIntegrable_iff_bddAbove_of_monotone_tendsto hneg_mono hneg_lim).mp
      (IsIntegrable.neg hg_int)
    exact ⟨-c, fun _ ⟨n, hn⟩ ↦ hn ▸ by
      linarith [show -I.completion (f n) ≤ c by simpa using hc ⟨n, rfl⟩]⟩
  · simpa using IsIntegrable.neg (I.isIntegrable_of_monotone_tendsto hneg_mono
      (bddAbove_range_completion_neg_of_bddBelow I hbdd) hneg_lim)

/-- **Antitone Beppo Levi convergence theorem.** If `f : ℕ → I.completionSubspace` is antitone,
`I.completion (f n)` is bounded below in `ℝ`, and `f n` converges pointwise to `g : Z → ℝ`, then
`g ∈ I.completionSubspace` and `I.completion (f n) → I.completion ⟨g, hg_mem⟩`. -/
theorem tendsto_completion_of_antitone (I : DaniellIntegral R)
    {f : ℕ → I.completionSubspace} {g : Z → ℝ} (hf : Antitone f)
    (hbdd : BddBelow (Set.range fun n ↦ I.completion (f n)))
    (hg : ∀ z : Z, Filter.Tendsto (fun n ↦ (f n : Z → ℝ) z) Filter.atTop (nhds (g z))) :
    ∃ hg_mem : g ∈ I.completionSubspace,
      Filter.Tendsto (fun n ↦ I.completion (f n)) Filter.atTop
        (nhds (I.completion ⟨g, hg_mem⟩)) := by
  have hneg_lim : ∀ z : Z, Filter.Tendsto (fun n ↦ ((-f n : I.completionSubspace) : Z → ℝ) z)
      Filter.atTop (nhds ((-g) z)) := fun z ↦ (hg z).neg
  obtain ⟨hng_mem, hlim⟩ := I.tendsto_completion_of_monotone (fun _ _ hmn ↦ neg_le_neg (hf hmn))
    (bddAbove_range_completion_neg_of_bddBelow I hbdd) hneg_lim
  have hg_mem : g ∈ I.completionSubspace := by simpa using I.completionSubspace.neg_mem hng_mem
  refine ⟨hg_mem, ?_⟩
  have hlim_neg := hlim.neg
  have heq_seq : (fun n ↦ -I.completion (-f n)) = fun n ↦ I.completion (f n) := by ext n; simp
  have heq_val : -I.completion ⟨-g, hng_mem⟩ = I.completion ⟨g, hg_mem⟩ := by
    rw [← map_neg]; congr 1; ext z; simp
  rwa [heq_seq, heq_val] at hlim_neg

end Completion

/-! ### 5. Lebesgue dominated convergence on `(I.completionSubspace, I.completion)` -/

section DominatedConvergence
variable {Z : Type*} {R : RieszSubspace Z}

private lemma tailInf_mem_and_tendsto (I : DaniellIntegral R)
    {F : ℕ → I.completionSubspace} {H : I.completionSubspace}
    (hdom : ∀ n : ℕ, |(F n : Z → ℝ)| ≤ H) {g : Z → ℝ}
    (hlim : ∀ z : Z, Filter.Tendsto (fun n ↦ (F n : Z → ℝ) z) Filter.atTop (nhds (g z))) :
    ∃ hg : g ∈ I.completionSubspace, ∃ Φ : ℕ → I.completionSubspace, (∀ n : ℕ, Φ n ≤ F n) ∧
      Filter.Tendsto (fun n ↦ I.completion (Φ n)) Filter.atTop (nhds (I.completion ⟨g, hg⟩)) := by
  let φ : ℕ → Z → ℝ := fun n z ↦ sInf (Set.range fun j : ℕ ↦ (F (n + j) : Z → ℝ) z)
  have hF_bds : ∀ (k : ℕ) (z : Z), -(H : Z → ℝ) z ≤ (F k : Z → ℝ) z ∧
      (F k : Z → ℝ) z ≤ (H : Z → ℝ) z := fun k z ↦ abs_le.mp (hdom k z)
  have hbdd : ∀ (n : ℕ) (z : Z), BddBelow (Set.range fun j : ℕ ↦ (F (n + j) : Z → ℝ) z) :=
    fun n z ↦ ⟨-(H : Z → ℝ) z, fun _ ⟨j, hj⟩ ↦ hj ▸ (hF_bds (n + j) z).1⟩
  have hφ_mem : ∀ n : ℕ, φ n ∈ I.completionSubspace := fun n ↦ by
    let φ_fin : ℕ → I.completionSubspace := fun m ↦
      (Finset.Icc n (n + m)).inf' (Finset.nonempty_Icc.mpr (Nat.le_add_right n m)) F
    have h_anti : Antitone φ_fin := fun m₁ m₂ hm ↦
      Finset.inf'_mono F (Finset.Icc_subset_Icc_right (Nat.add_le_add_left hm n))
        (Finset.nonempty_Icc.mpr (Nat.le_add_right n m₁))
    have h_bdd : BddBelow (Set.range fun m ↦ I.completion (φ_fin m)) := ⟨I.completion (-H),
      fun _ ⟨_, hm⟩ ↦ hm ▸ I.completion.mono (Finset.le_inf' _ _ fun k _ z ↦ (hF_bds k z).1)⟩
    refine (I.isIntegrable_iff_bddBelow_of_antitone_tendsto h_anti fun z ↦
      tendsto_atTop_isGLB (fun _ _ hm ↦ h_anti hm z) ⟨?_, fun c hc ↦ ?_⟩).mpr h_bdd
    · rintro _ ⟨m, rfl⟩; dsimp only [φ_fin]; rw [rieszSubspace_coe_finset_inf'_apply]
      exact Finset.le_inf' _ _ fun k hk ↦ csInf_le (hbdd n z)
        ⟨k - n, by dsimp only; rw [Nat.add_sub_of_le (Finset.mem_Icc.mp hk).1]⟩
    · refine le_csInf (Set.range_nonempty _) fun _ ⟨j, hj⟩ ↦ hj ▸ (hc ⟨j, rfl⟩).trans ?_
      dsimp only [φ_fin]; rw [rieszSubspace_coe_finset_inf'_apply]
      exact Finset.inf'_le (fun k ↦ (F k : Z → ℝ) z)
        (Finset.mem_Icc.mpr ⟨Nat.le_add_right n j, le_rfl⟩)
  let Φ : ℕ → I.completionSubspace := fun n ↦ ⟨φ n, hφ_mem n⟩
  have hΦ_le_F : ∀ n : ℕ, Φ n ≤ F n := fun n z ↦ csInf_le (hbdd n z) ⟨0, by simp⟩
  have hΦ_mono : Monotone Φ := fun n₁ n₂ hn z ↦ le_csInf (Set.range_nonempty _) fun _ ⟨j, hj⟩ ↦
    hj ▸ csInf_le (hbdd n₁ z) ⟨n₂ - n₁ + j, by dsimp only; rw [← add_assoc, Nat.add_sub_of_le hn]⟩
  have hΦ_bdd : BddAbove (Set.range fun n ↦ I.completion (Φ n)) := ⟨I.completion H,
    fun _ ⟨n, hn⟩ ↦ hn ▸ I.completion.mono ((hΦ_le_F n).trans fun z ↦ (hF_bds n z).2)⟩
  have hΦ_lim : ∀ z : Z, Filter.Tendsto (fun n ↦ (Φ n : Z → ℝ) z) Filter.atTop (nhds (g z)) :=
    fun z ↦ tendsto_atTop_isLUB (fun _ _ hn ↦ hΦ_mono hn z) ⟨?_, fun b hb ↦ ?_⟩
  · obtain ⟨hg, hΦ_int_lim⟩ := I.tendsto_completion_of_monotone hΦ_mono hΦ_bdd hΦ_lim
    exact ⟨hg, Φ, hΦ_le_F, hΦ_int_lim⟩
  · rintro _ ⟨n, rfl⟩; by_contra! hgt; let r := (φ n z + g z) / 2
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      ((hlim z).eventually (Iio_mem_nhds (by dsimp [r]; linarith : g z < r)))
    linarith [csInf_le (hbdd n z) ⟨N, rfl⟩, hN (n + N) (Nat.le_add_left N n),
      show r < φ n z by dsimp [r]; linarith]
  · by_contra! hlt; let r := (b + g z) / 2
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      ((hlim z).eventually (Ioi_mem_nhds (by dsimp [r]; linarith : r < g z)))
    have hr_le : r ≤ φ N z := le_csInf (Set.range_nonempty _) fun _ ⟨j, hj⟩ ↦
      hj ▸ (hN (N + j) (Nat.le_add_right N j)).le
    linarith [hb ⟨N, rfl⟩, show b < r by dsimp [r]; linarith]

/-- **Lebesgue dominated convergence (integrability).** If `h ∈ I.completionSubspace` dominates a
sequence `f : ℕ → Z → ℝ` in `I.completionSubspace` (`|f n| ≤ h` for all `n`) and `f n` converges
pointwise to `g : Z → ℝ`, then `g ∈ I.completionSubspace`. -/
theorem mem_completionSubspace_of_dominated_tendsto (I : DaniellIntegral R)
    {h : Z → ℝ} {f : ℕ → Z → ℝ} {g : Z → ℝ} (hh : h ∈ I.completionSubspace)
    (hf : ∀ n : ℕ, f n ∈ I.completionSubspace) (hdom : ∀ n : ℕ, |f n| ≤ h)
    (hlim : ∀ z : Z, Filter.Tendsto (fun n ↦ f n z) Filter.atTop (nhds (g z))) :
    g ∈ I.completionSubspace :=
  (I.tailInf_mem_and_tendsto (F := fun n ↦ ⟨f n, hf n⟩) (H := ⟨h, hh⟩) hdom hlim).1

/-- **Lebesgue dominated convergence theorem.** If `f : ℕ → I.completionSubspace` satisfies
`|(f n : Z → ℝ)| ≤ h` for some `h : I.completionSubspace` and converges pointwise to `g : Z → ℝ`
with `hg : g ∈ I.completionSubspace`, then `I.completion (f n) → I.completion ⟨g, hg⟩`. -/
theorem tendsto_completion_of_dominated (I : DaniellIntegral R)
    {f : ℕ → I.completionSubspace} {h : I.completionSubspace} {g : Z → ℝ}
    (hdom : ∀ n : ℕ, |(f n : Z → ℝ)| ≤ h)
    (hlim : ∀ z : Z, Filter.Tendsto (fun n ↦ (f n : Z → ℝ) z) Filter.atTop (nhds (g z)))
    (hg : g ∈ I.completionSubspace) :
    Filter.Tendsto (fun n ↦ I.completion (f n)) Filter.atTop (nhds (I.completion ⟨g, hg⟩)) := by
  obtain ⟨hg₁, Φ₁, hΦ₁_le, hΦ₁_lim⟩ := I.tailInf_mem_and_tendsto hdom hlim
  have hlim_neg : ∀ z : Z, Filter.Tendsto (fun n ↦ ((-f n : I.completionSubspace) : Z → ℝ) z)
      Filter.atTop (nhds ((-g) z)) := fun z ↦ (hlim z).neg
  obtain ⟨hng₂, Φ₂, hΦ₂_le, hΦ₂_lim⟩ := I.tailInf_mem_and_tendsto (F := fun n ↦ -f n) (H := h)
    (fun n ↦ by simpa [RieszSubspace.coe_neg] using hdom n) hlim_neg
  have hsub₁ : (⟨g, hg₁⟩ : I.completionSubspace) = ⟨g, hg⟩ := rfl
  have hsub₂ : -I.completion ⟨-g, hng₂⟩ = I.completion ⟨g, hg⟩ := by
    rw [← map_neg]; congr 1; ext z; simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (hsub₁ ▸ hΦ₁_lim)
    (by simpa [hsub₂] using hΦ₂_lim.neg) (fun n ↦ I.completion.mono (hΦ₁_le n)) fun n ↦ ?_
  have hfn_le : f n ≤ -Φ₂ n := fun z ↦ by
    have hle : (Φ₂ n : Z → ℝ) z ≤ -(f n : Z → ℝ) z := hΦ₂_le n z
    change (f n : Z → ℝ) z ≤ -(Φ₂ n : Z → ℝ) z; linarith
  simpa using I.completion.mono hfn_le

/-- **`L¹` convergence in Lebesgue dominated convergence.** Under the hypotheses of
`tendsto_completion_of_dominated`, `I.completion |f n - ⟨g, hg⟩| → 0` as `n → ∞`. -/
theorem tendsto_completion_abs_sub_of_dominated (I : DaniellIntegral R)
    {f : ℕ → I.completionSubspace} {h : I.completionSubspace} {g : Z → ℝ}
    (hdom : ∀ n : ℕ, |(f n : Z → ℝ)| ≤ h)
    (hlim : ∀ z : Z, Filter.Tendsto (fun n ↦ (f n : Z → ℝ) z) Filter.atTop (nhds (g z)))
    (hg : g ∈ I.completionSubspace) :
    Filter.Tendsto (fun n ↦ I.completion |f n - ⟨g, hg⟩|) Filter.atTop (nhds 0) := by
  let G : I.completionSubspace := ⟨g, hg⟩
  let D : ℕ → I.completionSubspace := fun n ↦ |f n - G|
  have hD_dom : ∀ n : ℕ, |(D n : Z → ℝ)| ≤ (h + |G| : I.completionSubspace) := fun n z ↦ by
    change |(|(f n : Z → ℝ) z - g z|)| ≤ (h : Z → ℝ) z + |g z|
    rw [abs_abs]; exact (abs_sub _ _).trans (add_le_add (hdom n z) le_rfl)
  have hD_lim : ∀ z : Z, Filter.Tendsto (fun n ↦ (D n : Z → ℝ) z) Filter.atTop
      (nhds ((0 : Z → ℝ) z)) := fun z ↦ by
    have hsub := ((hlim z).sub (tendsto_const_nhds (x := g z))).abs
    rwa [sub_self, abs_zero] at hsub
  have h0 := I.tendsto_completion_of_dominated hD_dom hD_lim I.completionSubspace.zero_mem
  have hzero : (⟨0, I.completionSubspace.zero_mem⟩ : I.completionSubspace) = 0 := rfl
  rwa [hzero, map_zero] at h0

/-- Specialization of Lebesgue dominated convergence when `|(f n : Z → ℝ)| ≤ f 0` for `n ≥ 1`. -/
theorem tendsto_completion_of_dominated_initial (I : DaniellIntegral R)
    {f : ℕ → I.completionSubspace} {g : Z → ℝ} (hdom : ∀ n : ℕ, 1 ≤ n → |(f n : Z → ℝ)| ≤ f 0)
    (hlim : ∀ z : Z, Filter.Tendsto (fun n ↦ (f n : Z → ℝ) z) Filter.atTop (nhds (g z))) :
    ∃ hg : g ∈ I.completionSubspace,
      Filter.Tendsto (fun n ↦ I.completion (f n)) Filter.atTop (nhds (I.completion ⟨g, hg⟩)) := by
  have hf0_nonneg : 0 ≤ (f 0 : Z → ℝ) := fun z ↦
    (abs_nonneg ((f 1 : Z → ℝ) z)).trans (hdom 1 le_rfl z)
  have hdom_all : ∀ n : ℕ, |(f n : Z → ℝ)| ≤ f 0 := fun n ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · intro z; rw [Pi.abs_apply, abs_of_nonneg (hf0_nonneg z)]
    · exact hdom n hn
  have hg := I.mem_completionSubspace_of_dominated_tendsto (f 0).2 (fun n ↦ (f n).2) hdom_all hlim
  exact ⟨hg, I.tendsto_completion_of_dominated hdom_all hlim hg⟩

end DominatedConvergence

/-! ### 6. Idempotence of Daniell completion -/

section Idempotence
variable {Z : Type*} {R : RieszSubspace Z}

/-- **Idempotence of the upper Daniell integral.** The upper Daniell integral induced by
`I.completion` on `I.completionSubspace` coincides with `I.upperIntegral` on all `f : Z → ℝ`. -/
theorem upperIntegral_completion_eq (I : DaniellIntegral R) (f : Z → ℝ) :
    I.completion.upperIntegral f = I.upperIntegral f := by
  refine le_antisymm (le_sInf ?_) (le_sInf ?_)
  · rintro _ ⟨u, ⟨g, hg_mono, hu_eq⟩, hfu, rfl⟩
    let g' : ℕ → I.completionSubspace := fun n ↦ ⟨g n, I.le_completionSubspace (g n).2⟩
    have hg'_mono : Monotone g' := fun _ _ hmn ↦ hg_mono hmn
    have hle : I.completion.upperIntegral f ≤ I.completion.upperElemIntegral u :=
      sInf_le ⟨u, ⟨g', hg'_mono, hu_eq⟩, hfu, rfl⟩
    rw [I.completion.upperElemIntegral_eq_iSup hg'_mono hu_eq] at hle
    rw [I.upperElemIntegral_eq_iSup hg_mono hu_eq]; simpa [g'] using hle
  · rintro _ ⟨U, ⟨g, hg_mono, hU_eq⟩, hfU, rfl⟩
    rw [I.completion.upperElemIntegral_eq_iSup hg_mono hU_eq]
    simp_rw [completion_eq_toReal_upperIntegral]
    exact upperIntegral_le_iSup_of_monotone_dom I hg_mono fun z ↦ (hfU z).trans_eq (hU_eq z)

/-- **Idempotence of the lower Daniell integral.** The lower Daniell integral induced by
`I.completion` on `I.completionSubspace` coincides with `I.lowerIntegral` on all `f : Z → ℝ`. -/
theorem lowerIntegral_completion_eq (I : DaniellIntegral R) (f : Z → ℝ) :
    I.completion.lowerIntegral f = I.lowerIntegral f := by
  rw [lowerIntegral_def, I.upperIntegral_completion_eq, ← lowerIntegral_def]

/-- A function `f : Z → ℝ` is Daniell integrable with respect to `I.completion` iff it is Daniell
integrable with respect to `I`. -/
theorem isIntegrable_completion_iff (I : DaniellIntegral R) {f : Z → ℝ} :
    I.completion.IsIntegrable f ↔ I.IsIntegrable f := by
  simp only [isIntegrable_iff, I.lowerIntegral_completion_eq, I.upperIntegral_completion_eq]

/-- **Idempotence of Daniell completion (function space).** Completing `(I.completionSubspace,
I.completion)` yields `I.completionSubspace` itself. -/
@[simp] theorem completionSubspace_completion_eq (I : DaniellIntegral R) :
    I.completion.completionSubspace = I.completionSubspace := by
  ext f; exact I.isIntegrable_completion_iff

/-- **Idempotence of Daniell completion (integral functional).** Evaluating
`I.completion.completion` agrees with `I.completion`. -/
theorem completion_completion_apply (I : DaniellIntegral R) (f : I.completion.completionSubspace) :
    I.completion.completion f = I.completion ⟨f, I.isIntegrable_completion_iff.mp f.2⟩ := by
  rw [completion_eq_toReal_upperIntegral, completion_eq_toReal_upperIntegral,
    I.upperIntegral_completion_eq]

end Idempotence

end DaniellIntegral

end MeasureTheory
