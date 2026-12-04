module

public import PaperLib.Probability.Decision.TradeOff.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Convex.Slope
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Distributions.Uniform
import TauCeti.Probability.Cdf

/-!
# Canonical Unit-Interval Realization and Trade-Off Function Class

This module characterizes the class of abstract hypothesis-testing trade-off functions and
constructs their canonical probability-measure realizations on `ℝ` against the standard uniform
distribution:

1. **Generalized trade-off inverse (`tradeOffInv`)**:
   `ProbabilityTheory.tradeOffInv`, order/domain calculus, and exact identification of the swapped
   trade-off function `tradeOffInv (tradeOff P₀ P₁) β = tradeOff P₁ P₀ β`.
2. **Abstract trade-off function class (`IsTradeOffFun`)**:
   `ProbabilityTheory.IsTradeOffFun` (convex, antitone, continuous on `[0, 1]`, with
   `0 ≤ f α ≤ 1 - α`), together with `ProbabilityTheory.isTradeOffFun_tradeOff`,
   `ProbabilityTheory.isTradeOffFun_one_sub_id`, and `ProbabilityTheory.isTradeOffFun_const_zero`.
3. **Canonical Stieltjes realization (`canonicalTradeOffMeasure`)**:
   `ProbabilityTheory.canonicalTradeOffMeasure`, `ProbabilityTheory.cdf_canonicalTradeOffMeasure`,
   and Dong–Roth–Su's exact realization theorem
   `ProbabilityTheory.tradeOff_uniformMeasure_canonicalTradeOffMeasure`.

## Main declarations

- `ProbabilityTheory.tradeOffInv`: generalized left inverse `f⁻¹(t) = inf {x ∈ [0, 1] | f x ≤ t}`.
- `ProbabilityTheory.IsTradeOffFun`: predicate characterizing abstract trade-off functions on
  `[0, 1]`.
- `ProbabilityTheory.canonicalTradeOffMeasure`: probability measure on `ℝ` whose CDF on `[0, 1)`
  equals `1 - f x`.
- `ProbabilityTheory.tradeOff_uniformMeasure_canonicalTradeOffMeasure`: exact realization
  `tradeOff (uniformMeasure 0 1) (canonicalTradeOffMeasure f) α = f α` on `[0, 1]`.
-/

@[expose] public section

open MeasureTheory Set Filter Function TauCeti.Probability
open scoped ENNReal NNReal Real Topology

namespace ProbabilityTheory

/-! ### Generalized trade-off inverse and `IsTradeOffFun` -/

section TradeOffInvAndClass

/-- Generalized left inverse `f⁻¹(t) = inf {x ∈ [0, 1] | f x ≤ t}` of a trade-off function on
`[0, 1]` (defined via `sInf (insert 1 ...)` so an empty sublevel set on `[0, 1]` gives `1`). -/
noncomputable def tradeOffInv (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  sInf (insert (1 : ℝ) {x ∈ Icc (0 : ℝ) 1 | f x ≤ t})

/-- Definitional unfolding of `ProbabilityTheory.tradeOffInv`. -/
lemma tradeOffInv_def (f : ℝ → ℝ) (t : ℝ) :
    tradeOffInv f t = sInf (insert (1 : ℝ) {x ∈ Icc (0 : ℝ) 1 | f x ≤ t}) := rfl

private lemma bddBelow_insert_tradeOffInv (f : ℝ → ℝ) (t : ℝ) :
    BddBelow (insert (1 : ℝ) {x ∈ Icc (0 : ℝ) 1 | f x ≤ t}) :=
  ⟨0, fun x hx ↦ by
    rcases mem_insert_iff.mp hx with rfl | hx'
    · exact zero_le_one
    · exact hx'.1.1⟩

/-- Every value of `tradeOffInv f t` lies in `[0, 1]`. -/
lemma tradeOffInv_mem_Icc (f : ℝ → ℝ) (t : ℝ) : tradeOffInv f t ∈ Icc (0 : ℝ) 1 := by
  rw [tradeOffInv_def]
  refine ⟨le_csInf (insert_nonempty 1 _) fun x hx ↦ ?_,
    csInf_le (bddBelow_insert_tradeOffInv f t) (mem_insert 1 _)⟩
  rcases mem_insert_iff.mp hx with rfl | hx'
  · exact zero_le_one
  · exact hx'.1.1

/-- When `f 1 ≤ t`, `1` already belongs to `{x ∈ [0, 1] | f x ≤ t}` and `tradeOffInv f t`
reduces to the raw `sInf`. -/
lemma tradeOffInv_eq_sInf_of_apply_one_le {f : ℝ → ℝ} {t : ℝ} (hf1 : f 1 ≤ t) :
    tradeOffInv f t = sInf {x ∈ Icc (0 : ℝ) 1 | f x ≤ t} := by
  have hmem : (1 : ℝ) ∈ {x ∈ Icc (0 : ℝ) 1 | f x ≤ t} := ⟨⟨zero_le_one, le_rfl⟩, hf1⟩
  rw [tradeOffInv_def, insert_eq_of_mem hmem]

/-- Monotonicity of `tradeOffInv` in the function `f`: if `f ≤ g` on `[0, 1]`, then
`tradeOffInv f t ≤ tradeOffInv g t`. -/
lemma tradeOffInv_mono {f g : ℝ → ℝ} (hfg : ∀ x ∈ Icc (0 : ℝ) 1, f x ≤ g x) (t : ℝ) :
    tradeOffInv f t ≤ tradeOffInv g t := by
  rw [tradeOffInv_def, tradeOffInv_def]
  refine csInf_le_csInf (bddBelow_insert_tradeOffInv f t) (insert_nonempty 1 _) fun x hx ↦ ?_
  rcases mem_insert_iff.mp hx with rfl | hx'
  · exact mem_insert 1 _
  · exact mem_insert_of_mem 1 ⟨hx'.1, (hfg x hx'.1).trans hx'.2⟩

/-- Antitonicity of `tradeOffInv f` in the level `t`. -/
lemma antitone_tradeOffInv (f : ℝ → ℝ) : Antitone (tradeOffInv f) := by
  intro s t hst
  rw [tradeOffInv_def, tradeOffInv_def]
  refine csInf_le_csInf (bddBelow_insert_tradeOffInv f t) (insert_nonempty 1 _) fun x hx ↦ ?_
  rcases mem_insert_iff.mp hx with rfl | hx'
  · exact mem_insert 1 _
  · exact mem_insert_of_mem 1 ⟨hx'.1, hx'.2.trans hst⟩

/-- Characterization of the swapped trade-off function via `tradeOffInv`. -/
theorem tradeOffInv_tradeOff_eq_tradeOff_swap {X : Type*} [MeasurableSpace X]
    (P₀ P₁ : Measure X) [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {β : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1) :
    tradeOffInv (tradeOff P₀ P₁) β = tradeOff P₁ P₀ β := by
  rw [tradeOffInv_eq_sInf_of_apply_one_le (by simpa using hβ.1), tradeOff_swap_eq_sInf P₀ P₁ hβ]

/-- Pointwise dominance of `tradeOff P₀ P₁ ≤ tradeOff Q₀ Q₁` implies dominance of the swapped
trade-off functions `tradeOff P₁ P₀ ≤ tradeOff Q₁ Q₀` on `[0, 1]`. -/
theorem tradeOff_swap_le_of_tradeOff_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {Q₀ Q₁ : Measure Y} [IsProbabilityMeasure Q₀] [IsProbabilityMeasure Q₁]
    (h : ∀ α ∈ Icc (0 : ℝ) 1, tradeOff P₀ P₁ α ≤ tradeOff Q₀ Q₁ α)
    {β : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1) :
    tradeOff P₁ P₀ β ≤ tradeOff Q₁ Q₀ β := by
  rw [← tradeOffInv_tradeOff_eq_tradeOff_swap P₀ P₁ hβ,
    ← tradeOffInv_tradeOff_eq_tradeOff_swap Q₀ Q₁ hβ]
  exact tradeOffInv_mono h β

/-- Predicate characterizing an abstract **trade-off function** on `[0, 1]`: convex, antitone,
continuous on `[0, 1]`, and taking values in `[0, 1 - α]` for every `α ∈ [0, 1]`. -/
def IsTradeOffFun (f : ℝ → ℝ) : Prop :=
  ConvexOn ℝ (Icc (0 : ℝ) 1) f ∧ AntitoneOn f (Icc (0 : ℝ) 1) ∧
    ContinuousOn f (Icc (0 : ℝ) 1) ∧ ∀ α ∈ Icc (0 : ℝ) 1, 0 ≤ f α ∧ f α ≤ 1 - α

/-- Definitional unfolding of `ProbabilityTheory.IsTradeOffFun`. -/
lemma isTradeOffFun_def (f : ℝ → ℝ) :
    IsTradeOffFun f = (ConvexOn ℝ (Icc (0 : ℝ) 1) f ∧ AntitoneOn f (Icc (0 : ℝ) 1) ∧
      ContinuousOn f (Icc (0 : ℝ) 1) ∧ ∀ α ∈ Icc (0 : ℝ) 1, 0 ≤ f α ∧ f α ≤ 1 - α) := rfl

/-- Characterization of `ProbabilityTheory.IsTradeOffFun`. -/
@[simp, grind =] lemma isTradeOffFun_iff {f : ℝ → ℝ} :
    IsTradeOffFun f ↔ ConvexOn ℝ (Icc (0 : ℝ) 1) f ∧ AntitoneOn f (Icc (0 : ℝ) 1) ∧
      ContinuousOn f (Icc (0 : ℝ) 1) ∧ ∀ α ∈ Icc (0 : ℝ) 1, 0 ≤ f α ∧ f α ≤ 1 - α := Iff.rfl

lemma IsTradeOffFun.convexOn {f : ℝ → ℝ} (hf : IsTradeOffFun f) : ConvexOn ℝ (Icc (0 : ℝ) 1) f :=
  hf.1

lemma IsTradeOffFun.antitoneOn {f : ℝ → ℝ} (hf : IsTradeOffFun f) :
    AntitoneOn f (Icc (0 : ℝ) 1) := hf.2.1

lemma IsTradeOffFun.continuousOn {f : ℝ → ℝ} (hf : IsTradeOffFun f) :
    ContinuousOn f (Icc (0 : ℝ) 1) := hf.2.2.1

lemma IsTradeOffFun.nonneg {f : ℝ → ℝ} (hf : IsTradeOffFun f) {α : ℝ}
    (hα : α ∈ Icc (0 : ℝ) 1) : 0 ≤ f α := (hf.2.2.2 α hα).1

lemma IsTradeOffFun.le_one_sub {f : ℝ → ℝ} (hf : IsTradeOffFun f) {α : ℝ}
    (hα : α ∈ Icc (0 : ℝ) 1) : f α ≤ 1 - α := (hf.2.2.2 α hα).2

lemma IsTradeOffFun.mem_Icc {f : ℝ → ℝ} (hf : IsTradeOffFun f) {α : ℝ}
    (hα : α ∈ Icc (0 : ℝ) 1) : f α ∈ Icc (0 : ℝ) 1 :=
  ⟨hf.nonneg hα, (hf.le_one_sub hα).trans (by linarith [hα.1])⟩

lemma IsTradeOffFun.apply_one {f : ℝ → ℝ} (hf : IsTradeOffFun f) : f 1 = 0 := by
  have h1 := hf.2.2.2 1 ⟨zero_le_one, le_rfl⟩
  linarith

/-- Every `tradeOff P₀ P₁` satisfies `IsTradeOffFun`. -/
theorem isTradeOffFun_tradeOff {X : Type*} [MeasurableSpace X] (P₀ P₁ : Measure X)
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] :
    IsTradeOffFun (tradeOff P₀ P₁) :=
  ⟨convexOn_tradeOff_Icc P₀ P₁, antitoneOn_tradeOff_Icc P₀ P₁,
    continuousOn_tradeOff_Icc P₀ P₁,
    fun α hα ↦ ⟨tradeOff_nonneg P₀ P₁ α, tradeOff_le_one_sub P₀ P₁ hα⟩⟩

/-- The zero-privacy (maximal discrimination) constant function `fun _ ↦ 0` satisfies
`IsTradeOffFun`. -/
theorem isTradeOffFun_const_zero : IsTradeOffFun (fun _ : ℝ ↦ (0 : ℝ)) :=
  ⟨convexOn_const 0 (convex_Icc 0 1), fun _ _ _ _ _ ↦ le_rfl, continuousOn_const,
    fun _ hα ↦ ⟨le_rfl, sub_nonneg.mpr hα.2⟩⟩

/-- The uninformative (no-privacy) identity trade-off function `fun α ↦ 1 - α` satisfies
`IsTradeOffFun`. -/
theorem isTradeOffFun_one_sub_id : IsTradeOffFun (fun α : ℝ ↦ 1 - α) :=
  ⟨(convexOn_const (1 : ℝ) (convex_Icc 0 1)).sub (concaveOn_id (convex_Icc 0 1)),
    fun _ _ _ _ h ↦ sub_le_sub_left h 1, continuousOn_const.sub continuousOn_id,
    fun _ hα ↦ ⟨sub_nonneg.mpr hα.2, le_rfl⟩⟩

/-- For an abstract trade-off function `f` and `β ∈ [0, 1]`, the sublevel set
`{x ∈ [0, 1] | f x ≤ β}` is closed, bounded below, and attains its infimum `tradeOffInv f β`. -/
lemma IsTradeOffFun.apply_tradeOffInv_le {f : ℝ → ℝ} (hf : IsTradeOffFun f)
    {β : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1) :
    f (tradeOffInv f β) ≤ β := by
  let S : Set ℝ := {x ∈ Icc (0 : ℝ) 1 | f x ≤ β}
  have hS_ne : S.Nonempty := ⟨1, ⟨zero_le_one, le_rfl⟩, by simpa [hf.apply_one] using hβ.1⟩
  have hS_cl : IsClosed S := by
    have hS_eq : S = Icc (0 : ℝ) 1 ∩ f ⁻¹' Iic β := rfl
    rw [hS_eq]
    exact hf.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := β))
  have hinf_mem : sInf S ∈ S := hS_cl.csInf_mem hS_ne ⟨0, fun _ hx ↦ hx.1.1⟩
  rw [tradeOffInv_eq_sInf_of_apply_one_le (by simpa [hf.apply_one] using hβ.1)]
  exact hinf_mem.2

/-- Galois equivalence for abstract trade-off functions: for `α, β ∈ [0, 1]`,
`tradeOffInv f β ≤ α ↔ f α ≤ β`. -/
lemma IsTradeOffFun.tradeOffInv_le_iff {f : ℝ → ℝ} (hf : IsTradeOffFun f)
    {α β : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) (hβ : β ∈ Icc (0 : ℝ) 1) :
    tradeOffInv f β ≤ α ↔ f α ≤ β := by
  constructor
  · intro hle
    exact (hf.antitoneOn (tradeOffInv_mem_Icc f β) hα hle).trans (hf.apply_tradeOffInv_le hβ)
  · intro hfa
    rw [tradeOffInv_eq_sInf_of_apply_one_le (by simpa [hf.apply_one] using hβ.1)]
    exact csInf_le ⟨0, fun _ hx ↦ hx.1.1⟩ ⟨hα, hfa⟩

end TradeOffInvAndClass

/-! ### Canonical unit-interval realization of `IsTradeOffFun` -/

section CanonicalRealization

private noncomputable def dyadicIoc (n : ℕ) (k : ℤ) : Set ℝ :=
  Ioc ((k : ℝ) / 2 ^ n) (((k : ℝ) + 1) / 2 ^ n)

private lemma dyadicIoc_eq_union (n : ℕ) (k : ℤ) :
    dyadicIoc n k = dyadicIoc (n + 1) (2 * k) ∪ dyadicIoc (n + 1) (2 * k + 1) := by
  let a : ℝ := (k : ℝ) / 2 ^ n
  let b : ℝ := ((k : ℝ) + 1) / 2 ^ n
  let m : ℝ := (2 * (k : ℝ) + 1) / 2 ^ (n + 1)
  have ha : ((2 * k : ℤ) : ℝ) / 2 ^ (n + 1) = a := by push_cast; ring
  have hb : (((2 * k + 1 : ℤ) : ℝ) + 1) / 2 ^ (n + 1) = b := by push_cast; ring
  have hm_eq : (((2 * k : ℤ) : ℝ) + 1) / 2 ^ (n + 1) = m := by push_cast; rfl
  have hm_eq2 : ((2 * k + 1 : ℤ) : ℝ) / 2 ^ (n + 1) = m := by push_cast; rfl
  have ham : a ≤ m := by
    dsimp [a, m]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    ring_nf
    linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ n by positivity]
  have hmb : m ≤ b := by
    dsimp [m, b]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    ring_nf
    linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ n by positivity]
  change Ioc a b = Ioc (((2 * k : ℤ) : ℝ) / 2 ^ (n + 1)) ((((2 * k : ℤ) : ℝ) + 1) / 2 ^ (n + 1)) ∪
    Ioc (((2 * k + 1 : ℤ) : ℝ) / 2 ^ (n + 1)) ((((2 * k + 1 : ℤ) : ℝ) + 1) / 2 ^ (n + 1))
  rw [ha, hb, hm_eq, hm_eq2, Ioc_union_Ioc_eq_Ioc ham hmb]

private lemma pairwise_disjoint_dyadicIoc (n : ℕ) :
    Pairwise (Disjoint on dyadicIoc n) := by
  intro i j hij
  rw [Function.onFun, Set.disjoint_left]
  intro x hxi hxj
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · have hle : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
    have h1 : (((i : ℝ) + 1) / 2 ^ n) ≤ (j : ℝ) / 2 ^ n :=
      div_le_div_of_nonneg_right hle (by positivity)
    linarith [hxi.2, hxj.1]
  · have hle : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
    have h1 : (((j : ℝ) + 1) / 2 ^ n) ≤ (i : ℝ) / 2 ^ n :=
      div_le_div_of_nonneg_right hle (by positivity)
    linarith [hxi.1, hxj.2]

private lemma measure_le_of_Ioc_le {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ a b : ℝ, a ≤ b → μ (Ioc a b) ≤ ν (Ioc a b)) :
    μ ≤ ν := by
  have hopen : ∀ U : Set ℝ, IsOpen U → μ U ≤ ν U := by
    intro U hU
    let S (n : ℕ) : Set ℤ := {k : ℤ | dyadicIoc n k ⊆ U}
    let Uₙ (n : ℕ) : Set ℝ := ⋃ k : S n, dyadicIoc n k.1
    have hsub : ∀ n, Uₙ n ⊆ U := fun n x hx ↦ by
      rw [mem_iUnion] at hx
      obtain ⟨k, hk⟩ := hx
      exact k.2 hk
    have hmono : Monotone Uₙ := monotone_nat_of_le_succ fun n x hx ↦ by
      rw [mem_iUnion] at hx
      obtain ⟨k, hkx⟩ := hx
      rw [dyadicIoc_eq_union] at hkx
      have hk_eq := dyadicIoc_eq_union n k.1
      have hk1 : dyadicIoc (n + 1) (2 * k.1) ⊆ U :=
        (hk_eq ▸ subset_union_left).trans k.2
      have hk2 : dyadicIoc (n + 1) (2 * k.1 + 1) ⊆ U :=
        (hk_eq ▸ subset_union_right).trans k.2
      rw [mem_iUnion]
      rcases hkx with h1 | h2
      · exact ⟨⟨2 * k.1, hk1⟩, h1⟩
      · exact ⟨⟨2 * k.1 + 1, hk2⟩, h2⟩
    have hunion : (⋃ n : ℕ, Uₙ n) = U := by
      refine Subset.antisymm (iUnion_subset hsub) fun x hx ↦ ?_
      obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hU x hx
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hr_pos zero_lt_two)
        (by norm_num : (1 / 2 : ℝ) < 1)
      have hn' : (1 : ℝ) / 2 ^ n < r / 2 := by simpa [one_div, inv_pow] using hn
      let k : ℤ := ⌈(2 : ℝ) ^ n * x⌉ - 1
      have hmem_k : x ∈ dyadicIoc n k := by
        refine ⟨?_, ?_⟩
        · rw [div_lt_iff₀ (by positivity)]
          have hlt : (⌈(2 : ℝ) ^ n * x⌉ : ℝ) - 1 < (2 : ℝ) ^ n * x :=
            sub_lt_iff_lt_add.mpr (Int.ceil_lt_add_one _)
          have hk_cast : (k : ℝ) = (⌈(2 : ℝ) ^ n * x⌉ : ℝ) - 1 := by push_cast [k]; rfl
          linarith
        · rw [le_div_iff₀ (by positivity)]
          have hle := Int.le_ceil ((2 : ℝ) ^ n * x)
          have hk_cast : (k : ℝ) + 1 = (⌈(2 : ℝ) ^ n * x⌉ : ℝ) := by push_cast [k]; ring
          linarith
      have hk_sub : dyadicIoc n k ⊆ U := fun y hy ↦ by
        refine hball ?_
        rw [Metric.mem_ball, Real.dist_eq]
        have h1 : (k : ℝ) / 2 ^ n < x := hmem_k.1
        have h2 : x ≤ ((k : ℝ) + 1) / 2 ^ n := hmem_k.2
        have hy1 : (k : ℝ) / 2 ^ n < y := hy.1
        have hy2 : y ≤ ((k : ℝ) + 1) / 2 ^ n := hy.2
        have hwidth : ((k : ℝ) + 1) / 2 ^ n - (k : ℝ) / 2 ^ n = 1 / 2 ^ n := by ring
        rw [abs_lt]
        constructor <;> linarith
      exact mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨⟨k, hk_sub⟩, hmem_k⟩⟩
    have hstep : ∀ n : ℕ, μ (Uₙ n) ≤ ν U := fun n ↦ by
      have hdisj : Pairwise (Disjoint on fun k : S n ↦ dyadicIoc n k.1) :=
        fun a b hab ↦ pairwise_disjoint_dyadicIoc n (Subtype.coe_ne_coe.mpr hab)
      have hmeas : ∀ k : S n, MeasurableSet (dyadicIoc n k.1) := fun _ ↦ measurableSet_Ioc
      calc μ (Uₙ n)
          = ∑' k : S n, μ (dyadicIoc n k.1) := measure_iUnion hdisj hmeas
        _ ≤ ∑' k : S n, ν (dyadicIoc n k.1) :=
            tsum_le_tsum fun k ↦ h _ _ (div_le_div_of_nonneg_right (by linarith) (by positivity))
        _ = ν (Uₙ n) := (measure_iUnion hdisj hmeas).symm
        _ ≤ ν U := measure_mono (hsub n)
    calc μ U = μ (⋃ n : ℕ, Uₙ n) := by rw [hunion]
      _ = ⨆ n : ℕ, μ (Uₙ n) := hmono.measure_iUnion
      _ ≤ ν U := iSup_le hstep
  intro s
  rw [s.measure_eq_iInf_isOpen μ, s.measure_eq_iInf_isOpen ν]
  exact iInf_mono fun U ↦ iInf_mono fun _ ↦ iInf_mono fun hU ↦ hopen U hU

private noncomputable def canonicalTradeOffStieltjes (f : ℝ → ℝ) (hf : IsTradeOffFun f) :
    StieltjesFunction ℝ where
  toFun x := if x < 0 then 0 else if 1 ≤ x then 1 else 1 - f x
  mono' x y hxy := by
    let g : ℝ → ℝ := fun t ↦ if t < 0 then 0 else if 1 ≤ t then 1 else 1 - f t
    have hg0 : ∀ t, 0 ≤ g t := fun t ↦ by
      dsimp [g]; split_ifs with ht0 ht1
      · exact le_rfl
      · exact zero_le_one
      · exact sub_nonneg.mpr (hf.mem_Icc ⟨not_lt.mp ht0, (not_le.mp ht1).le⟩).2
    have hg1 : ∀ t, g t ≤ 1 := fun t ↦ by
      dsimp [g]; split_ifs with ht0 ht1
      · exact zero_le_one
      · exact le_rfl
      · exact sub_le_self 1 (hf.nonneg ⟨not_lt.mp ht0, (not_le.mp ht1).le⟩)
    change g x ≤ g y
    rcases lt_or_ge x 0 with hx0 | hx0
    · rw [show g x = 0 from by dsimp [g]; rw [ite_eq_left hx0]]
      exact hg0 y
    rcases le_or_gt 1 y with hy1 | hy1
    · rw [show g y = 1 from by
        dsimp [g]; rw [ite_eq_right (not_lt.mpr (zero_le_one.trans hy1)), ite_eq_left hy1]]
      exact hg1 x
    have hx1 : ¬ 1 ≤ x := not_le.mpr (hxy.trans_lt hy1)
    have hy0 : ¬ y < 0 := not_lt.mpr (hx0.trans hxy)
    dsimp [g]
    rw [ite_eq_right (not_lt.mpr hx0), ite_eq_right hx1, ite_eq_right hy0,
      ite_eq_right (not_le.mpr hy1)]
    exact sub_le_sub_left (hf.antitoneOn ⟨hx0, (not_le.mp hx1).le⟩
      ⟨not_lt.mp hy0, hy1.le⟩ hxy) 1
  right_continuous' x := by
    let g : ℝ → ℝ := fun t ↦ if t < 0 then 0 else if 1 ≤ t then 1 else 1 - f t
    change ContinuousWithinAt g (Ici x) x
    rcases lt_trichotomy x 0 with hx0 | rfl | hx0
    · have hconst : g =ᶠ[𝓝 x] fun _ ↦ 0 := by
        filter_upwards [eventually_lt_nhds hx0] with t ht
        simp [g, ht]
      exact continuousWithinAt_const.congr_of_eventuallyEq
        (hconst.filter_mono nhdsWithin_le_nhds) (by simp [g, hx0])
    · have hc : ContinuousWithinAt (fun t ↦ 1 - f t) (Icc (0 : ℝ) 1) 0 :=
        continuousWithinAt_const.sub (hf.continuousOn 0 ⟨le_rfl, zero_le_one⟩)
      have hcont : ContinuousWithinAt (fun t ↦ 1 - f t) (Ici (0 : ℝ)) 0 :=
        hc.mono_left (nhdsWithin_le_iff.mpr (Icc_mem_nhdsGE zero_lt_one))
      have hev : g =ᶠ[𝓝[Ici (0 : ℝ)] 0] fun t ↦ 1 - f t := by
        filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds zero_lt_one), self_mem_nhdsWithin]
          with t ht1 ht0
        simp [g, not_lt.mpr (ht0 : 0 ≤ t), not_le.mpr ht1]
      exact hcont.congr_of_eventuallyEq hev (by simp [g])
    · rcases lt_or_ge x 1 with hx1 | hx1
      · have hc : ContinuousWithinAt (fun t ↦ 1 - f t) (Icc (0 : ℝ) 1) x :=
          continuousWithinAt_const.sub (hf.continuousOn x ⟨hx0.le, hx1.le⟩)
        have hcont : ContinuousAt (fun t ↦ 1 - f t) x :=
          hc.continuousAt (Icc_mem_nhds hx0 hx1)
        have hev : g =ᶠ[𝓝 x] fun t ↦ 1 - f t := by
          filter_upwards [eventually_gt_nhds hx0, eventually_lt_nhds hx1] with t ht0 ht1
          simp [g, not_lt.mpr ht0.le, not_le.mpr ht1]
        exact hcont.continuousWithinAt.congr_of_eventuallyEq
          (hev.filter_mono nhdsWithin_le_nhds)
          (by simp [g, not_lt.mpr hx0.le, not_le.mpr hx1])
      · have hev : g =ᶠ[𝓝[Ici x] x] fun _ ↦ 1 := by
          filter_upwards [self_mem_nhdsWithin] with t ht
          have ht1 : 1 ≤ t := hx1.trans ht
          simp [g, not_lt.mpr (zero_le_one.trans ht1), ht1]
        exact continuousWithinAt_const.congr_of_eventuallyEq hev
          (by simp [g, not_lt.mpr (zero_le_one.trans hx1), hx1])

private lemma tendsto_canonicalTradeOffStieltjes_atBot (f : ℝ → ℝ) (hf : IsTradeOffFun f) :
    Tendsto (canonicalTradeOffStieltjes f hf) atBot (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
  exact (ite_eq_left hx : (if x < 0 then (0 : ℝ) else if 1 ≤ x then 1 else 1 - f x) = 0).symm

private lemma tendsto_canonicalTradeOffStieltjes_atTop (f : ℝ → ℝ) (hf : IsTradeOffFun f) :
    Tendsto (canonicalTradeOffStieltjes f hf) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have h1 : (if x < 0 then (0 : ℝ) else if 1 ≤ x then 1 else 1 - f x) = 1 := by
    rw [ite_eq_right (not_lt.mpr (zero_le_one.trans hx)), ite_eq_left hx]
  exact h1.symm

/-- The **canonical probability measure on `ℝ`** realizing an abstract trade-off function `f`
against `uniformMeasure 0 1` (`canonicalTradeOffMeasure f` has CDF `1 - f x` on `[0, 1)`, `0`
below `0`, and `1` on `[1, ∞)` whenever `IsTradeOffFun f`; otherwise defaults to
`uniformMeasure 0 1`). -/
@[no_expose] noncomputable def canonicalTradeOffMeasure (f : ℝ → ℝ) : Measure ℝ := by
  classical
  exact if hf : IsTradeOffFun f then (canonicalTradeOffStieltjes f hf).measure
    else uniformMeasure 0 1

/-- `canonicalTradeOffMeasure f` is always a probability measure. -/
instance isProbabilityMeasure_canonicalTradeOffMeasure (f : ℝ → ℝ) :
    IsProbabilityMeasure (canonicalTradeOffMeasure f) := by
  classical
  rw [canonicalTradeOffMeasure]
  split_ifs with hf
  · refine ⟨?_⟩
    rw [StieltjesFunction.measure_univ _ (tendsto_canonicalTradeOffStieltjes_atBot f hf)
      (tendsto_canonicalTradeOffStieltjes_atTop f hf), sub_zero, ENNReal.ofReal_one]
  · exact isProbabilityMeasure_uniformMeasure zero_lt_one

/-- Exact cumulative distribution function of `canonicalTradeOffMeasure f` when
`IsTradeOffFun f`. -/
theorem cdf_canonicalTradeOffMeasure {f : ℝ → ℝ} (hf : IsTradeOffFun f) (x : ℝ) :
    cdf (canonicalTradeOffMeasure f) x =
      if x < 0 then 0 else if 1 ≤ x then 1 else 1 - f x := by
  classical
  have hdef : canonicalTradeOffMeasure f = (canonicalTradeOffStieltjes f hf).measure := by
    rw [canonicalTradeOffMeasure, dite_eq_left hf]
  rw [hdef, cdf_measure_stieltjesFunction _ (tendsto_canonicalTradeOffStieltjes_atBot f hf)
    (tendsto_canonicalTradeOffStieltjes_atTop f hf)]
  rfl

private lemma uniformMeasure_zero_one_Ioc (a b : ℝ) :
    uniformMeasure 0 1 (Ioc a b) = ENNReal.ofReal (min b 1 - max a 0) := by
  rw [uniformMeasure_apply, show Ioc a b ∩ Ioc (0 : ℝ) 1 = Ioc (max a 0) (min b 1) by
    ext x; simp only [mem_inter_iff, mem_Ioc]; constructor
    · rintro ⟨⟨hax, hxb⟩, h0x, hx1⟩; exact ⟨max_lt hax h0x, le_min hxb hx1⟩
    · rintro ⟨hx1, hx2⟩
      exact ⟨⟨(max_lt_iff.mp hx1).1, hx2.trans (min_le_left _ _)⟩,
        ⟨(max_lt_iff.mp hx1).2, hx2.trans (min_le_right _ _)⟩⟩,
    Real.volume_Ioc]
  simp

private lemma canonicalTradeOffMeasure_Ioc_nonneg {f : ℝ → ℝ} (hf : IsTradeOffFun f)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    canonicalTradeOffMeasure f (Ioc a b) = ENNReal.ofReal (f (min a 1) - f (min b 1)) := by
  classical
  have hdef : canonicalTradeOffMeasure f = (canonicalTradeOffStieltjes f hf).measure := by
    rw [canonicalTradeOffMeasure, dite_eq_left hf]
  rw [hdef, StieltjesFunction.measure_Ioc]
  congr 1
  change (if b < 0 then 0 else if 1 ≤ b then 1 else 1 - f b) -
      (if a < 0 then 0 else if 1 ≤ a then 1 else 1 - f a) = f (min a 1) - f (min b 1)
  rw [ite_eq_right (not_lt.mpr (ha.trans hab)), ite_eq_right (not_lt.mpr ha)]
  rcases le_or_gt 1 a with ha1 | ha1 <;> rcases le_or_gt 1 b with hb1 | hb1
  · simp [min_eq_right ha1, min_eq_right hb1, ite_eq_left ha1, ite_eq_left hb1]
  · exact absurd (le_trans ha1 hab) hb1.not_ge
  · simp [min_eq_left ha1.le, min_eq_right hb1, ite_eq_right (not_le.mpr ha1),
      ite_eq_left hb1, hf.apply_one]
  · simp [min_eq_left ha1.le, min_eq_left hb1.le, ite_eq_right (not_le.mpr ha1),
      ite_eq_right (not_le.mpr hb1)]

private lemma Ioc_inter_Ioi_eq (a b c : ℝ) : Ioc a b ∩ Ioi c = Ioc (max a c) (max b c) := by
  ext x; simp only [mem_inter_iff, mem_Ioc, mem_Ioi]; constructor
  · rintro ⟨⟨hax, hxb⟩, hcx⟩; exact ⟨max_lt hax hcx, le_max_of_le_left hxb⟩
  · rintro ⟨hx1, hx2⟩
    rcases le_total b c with hbc | hcb
    · rw [max_eq_right hbc] at hx2
      exact absurd ((max_lt_iff.mp hx1).2.trans_le hx2) (lt_irrefl c)
    · rw [max_eq_left hcb] at hx2
      exact ⟨⟨(max_lt_iff.mp hx1).1, hx2⟩, (max_lt_iff.mp hx1).2⟩

private lemma isRandomizedTest_one_sub {X : Type*} [MeasurableSpace X] {φ : X → ℝ}
    (hφ : IsRandomizedTest φ) : IsRandomizedTest (fun x ↦ 1 - φ x) := by
  rw [isRandomizedTest_iff]
  exact ⟨measurable_const.sub hφ.measurable,
    fun x ↦ ⟨sub_nonneg.mpr (hφ.le_one x), sub_le_self 1 (hφ.nonneg x)⟩⟩

private lemma testPower_one_sub {X : Type*} [MeasurableSpace X] {φ : X → ℝ}
    (hφ : IsRandomizedTest φ) (μ : Measure X) [IsProbabilityMeasure μ] :
    testPower (fun x ↦ 1 - φ x) μ = 1 - testPower φ μ := by
  rw [testPower_def, testPower_def, integral_sub (integrable_const 1) (hφ.integrable μ)]
  simp

private lemma tradeOff_set_nonempty_of_nonneg {X : Type*} [MeasurableSpace X]
    (P₀ P₁ : Measure X) {α : ℝ} (hα : 0 ≤ α) :
    ((fun φ ↦ 1 - testPower φ P₁) ''
      {φ | IsRandomizedTest φ ∧ testPower φ P₀ ≤ α}).Nonempty :=
  ⟨1 - testPower (0 : X → ℝ) P₁, 0,
    ⟨isRandomizedTest_const ⟨le_rfl, zero_le_one⟩, by simpa using hα⟩, rfl⟩

private lemma canonicalTradeOffMeasure_apply_Ioi_zero_eq_zero_of_uniform_null
    {f : ℝ → ℝ} (hf : IsTradeOffFun f) {φ : ℝ → ℝ} (hφ : IsRandomizedTest φ)
    (hzero : testPower φ (uniformMeasure 0 1) = 0) :
    ∫ x in Ioi (0 : ℝ), φ x ∂(canonicalTradeOffMeasure f) = 0 := by
  set U := uniformMeasure 0 1
  set μ := canonicalTradeOffMeasure f
  rw [testPower_def] at hzero
  have hrestrict_le : ∀ n : ℕ,
      ∃ C : ℝ, 0 ≤ C ∧
        μ.restrict (Ioi (1 / ((n : ℝ) + 2))) ≤ (ENNReal.ofReal C) • U := by
    intro n
    let c : ℝ := 1 / ((n : ℝ) + 2)
    have hc_pos : 0 < c := by positivity
    have hc_lt : c < 1 := by dsimp [c]; rw [div_lt_one (by positivity)]; linarith
    let C : ℝ := (f 0 - f c) / c
    have hC_nn : 0 ≤ C := div_nonneg (sub_nonneg.mpr (hf.antitoneOn
      ⟨le_rfl, zero_le_one⟩ ⟨hc_pos.le, hc_lt.le⟩ hc_pos.le)) hc_pos.le
    refine ⟨C, hC_nn, ?_⟩
    have : IsFiniteMeasure ((ENNReal.ofReal C) • U) := ⟨by simp⟩
    refine measure_le_of_Ioc_le fun a b _ ↦ ?_
    rw [Measure.restrict_apply measurableSet_Ioc, smul_apply, smul_eq_mul, Ioc_inter_Ioi_eq]
    set a' := max a c; set b' := max b c
    rcases le_or_gt b' a' with hba | hab'
    · rw [Ioc_eq_empty (not_lt.mpr hba), measure_empty]; exact bot_le
    let a'' := min a' 1; let b'' := min b' 1
    have ha''_Icc : a'' ∈ Icc (0 : ℝ) 1 := ⟨le_min (hc_pos.le.trans (le_max_right a c)) zero_le_one,
      min_le_right _ _⟩
    have hb''_Icc : b'' ∈ Icc (0 : ℝ) 1 := ⟨ha''_Icc.1.trans (min_le_min_right 1 hab'.le),
      min_le_right _ _⟩
    have hμ_val : μ (Ioc a' b') = ENNReal.ofReal (f a'' - f b'') :=
      canonicalTradeOffMeasure_Ioc_nonneg hf (hc_pos.le.trans (le_max_right a c)) hab'.le
    have hslope : f a'' - f b'' ≤ C * (b'' - a'') := by
      rcases eq_or_lt_of_le (min_le_min_right 1 hab'.le : a'' ≤ b'') with h_eq | hlt
      · rw [show a'' = b'' from h_eq]; simp
      have hca'' : c ≤ a'' := le_min (le_max_right a c) hc_lt.le
      have hsec : (f c - f 0) / (c - 0) ≤ (f b'' - f a'') / (b'' - a'') := by
        rcases eq_or_lt_of_le hca'' with hca | hca
        · rw [← hca]; exact hf.convexOn.slope_mono_adjacent ⟨le_rfl, zero_le_one⟩ hb''_Icc hc_pos
            (hca.symm ▸ hlt)
        · exact (hf.convexOn.slope_mono_adjacent ⟨le_rfl, zero_le_one⟩ ha''_Icc hc_pos hca).trans
            (hf.convexOn.slope_mono_adjacent ⟨hc_pos.le, hc_lt.le⟩ hb''_Icc hca hlt)
      have hsec' : -C ≤ (f b'' - f a'') / (b'' - a'') := by
        dsimp [C]; convert hsec using 1; ring
      have hmul := mul_le_mul_of_nonneg_right hsec' (sub_pos.mpr hlt).le
      rw [div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'] at hmul
      linarith
    have hU_val' : ENNReal.ofReal (b'' - a'') ≤ U (Ioc a' b') := by
      rcases le_or_gt 1 a' with ha1 | ha1
      · simp [a'', b'', min_eq_right ha1, min_eq_right (ha1.trans hab'.le)]
      · rw [uniformMeasure_zero_one_Ioc, max_eq_left (hc_pos.le.trans (le_max_right a c))]
        simp [a'', b'', min_eq_left ha1.le]; rfl
    calc μ (Ioc a' b') = ENNReal.ofReal (f a'' - f b'') := hμ_val
      _ ≤ ENNReal.ofReal (C * (b'' - a'')) := ENNReal.ofReal_le_ofReal hslope
      _ = ENNReal.ofReal C * ENNReal.ofReal (b'' - a'') := ENNReal.ofReal_mul hC_nn
      _ ≤ ENNReal.ofReal C * U (Ioc a' b') := mul_le_mul_of_nonneg_left hU_val' bot_le
      _ ≤ ENNReal.ofReal C * U (Ioc a b) := by
          refine mul_le_mul_of_nonneg_left ?_ bot_le
          rw [← Ioc_inter_Ioi_eq]; exact measure_mono inter_subset_left
  have hpiece : ∀ n : ℕ,
      ∫ x in Ioi (1 / ((n : ℝ) + 2)), φ x ∂μ = 0 := by
    intro n
    obtain ⟨C, hC_nn, hle⟩ := hrestrict_le n
    refine le_antisymm ?_ (setIntegral_nonneg measurableSet_Ioi fun x _ ↦ hφ.nonneg x)
    have hint_U : Integrable φ ((ENNReal.ofReal C) • U) :=
      (hφ.integrable U).smul_measure ENNReal.ofReal_ne_top
    calc ∫ x in Ioi (1 / ((n : ℝ) + 2)), φ x ∂μ
        ≤ ∫ x, φ x ∂((ENNReal.ofReal C) • U) :=
          integral_mono_measure hle (ae_of_all _ hφ.nonneg) hint_U
      _ = C * ∫ x, φ x ∂U := by
          rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal hC_nn]
      _ = 0 := by
          have h0 : ∫ x, φ x ∂U = 0 := hzero
          rw [h0, mul_zero]
  have hAe_piece : ∀ n : ℕ, ∀ᵐ x ∂μ, x ∈ Ioi (1 / ((n : ℝ) + 2)) → φ x = 0 := fun n ↦
    (ae_restrict_iff' measurableSet_Ioi).1
      ((setIntegral_eq_zero_iff_of_nonneg_ae
        (ae_of_all _ fun x ↦ hφ.nonneg x) (hφ.integrable μ).integrableOn).1 (hpiece n))
  have hAe_all : ∀ᵐ x ∂μ, x ∈ Ioi (0 : ℝ) → φ x = 0 := by
    filter_upwards [ae_all_iff.mpr hAe_piece] with x hx hx0
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (hx0 : 0 < x)
    exact hx n ((one_div_lt_one_div_of_lt (by positivity) (by linarith)).trans hn)
  exact integral_eq_zero_of_ae ((ae_restrict_iff' measurableSet_Ioi).2 hAe_all)

/-- **Exact canonical trade-off realization (Dong–Roth–Su Proposition 2.2)**:
for any `f` satisfying `IsTradeOffFun f`, the pair
`(uniformMeasure 0 1, canonicalTradeOffMeasure f)` has exact trade-off function `f` on `[0, 1]`. -/
theorem tradeOff_uniformMeasure_canonicalTradeOffMeasure {f : ℝ → ℝ} (hf : IsTradeOffFun f)
    {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    tradeOff (uniformMeasure 0 1) (canonicalTradeOffMeasure f) α = f α := by
  set U := uniformMeasure 0 1
  set μ := canonicalTradeOffMeasure f
  have hU_prob : IsProbabilityMeasure U := isProbabilityMeasure_uniformMeasure zero_lt_one
  have hIio0 : μ (Iio 0) = 0 := by
    have hbot : Iio (0 : ℝ) = ⋃ n : ℕ, Iic (-((n : ℝ) + 1)⁻¹) := by
      ext x; simp only [mem_Iio, mem_iUnion, mem_Iic]; constructor
      · intro hx; obtain ⟨n, hn⟩ := exists_nat_one_div_lt (neg_pos.mpr hx)
        exact ⟨n, by rw [one_div] at hn; linarith⟩
      · rintro ⟨n, hn⟩
        have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
        linarith
    rw [hbot]
    refine measure_iUnion_null fun n ↦ ?_
    have hneg : -((n : ℝ) + 1)⁻¹ < 0 := neg_lt_zero.mpr (by positivity)
    rw [← ofReal_measureReal (μ := μ), ← cdf_eq_real, cdf_canonicalTradeOffMeasure hf,
      ite_eq_left hneg, ENNReal.ofReal_zero]
  have hμ0 : μ.real {0} = 1 - f 0 := by
    have hsdiff : ({(0 : ℝ)} : Set ℝ) = Iic 0 \ Iio 0 := by ext x; simp [le_antisymm_iff]
    rw [hsdiff, measureReal_sdiff Iio_subset_Iic_self measurableSet_Iio, ← cdf_eq_real,
      measureReal_def, hIio0, ENNReal.toReal_zero, sub_zero,
      cdf_canonicalTradeOffMeasure hf 0, ite_eq_right (lt_irrefl 0),
      ite_eq_right (by norm_num : ¬ (1 : ℝ) ≤ 0)]
  refine le_antisymm ?_ ?_
  · rcases eq_or_lt_of_le hα.1 with rfl | hα0
    · let φ₀ : ℝ → ℝ := ({(0 : ℝ)} : Set ℝ).indicator 1
      have hφ₀_rand : IsRandomizedTest φ₀ :=
        isRandomizedTest_indicator_one (measurableSet_singleton 0)
      have hφ₀_U : testPower φ₀ U ≤ 0 := by
        rw [testPower_indicator_one (measurableSet_singleton 0) U, Measure.real,
          uniformMeasure_apply]
        have hinter : {(0 : ℝ)} ∩ Ioc 0 1 = ∅ := by ext x; simp
        simp [hinter]
      have hle := tradeOff_le_one_sub_testPower U μ hφ₀_rand hφ₀_U
      rwa [testPower_indicator_one (measurableSet_singleton 0) μ, hμ0, sub_sub_cancel] at hle
    · rcases eq_or_lt_of_le hα.2 with rfl | hα1
      · rw [tradeOff_one, hf.apply_one]
      · let φ : ℝ → ℝ := (Iic α).indicator 1
        have hφ_rand : IsRandomizedTest φ := isRandomizedTest_indicator_one measurableSet_Iic
        have hφ_U : testPower φ U ≤ α := by
          rw [testPower_indicator_one measurableSet_Iic U, ← cdf_eq_real,
            cdf_uniformMeasure zero_lt_one α, ite_eq_right (not_le.mpr hα0),
            ite_eq_right (not_le.mpr hα1)]
          linarith
        have hle := tradeOff_le_one_sub_testPower U μ hφ_rand hφ_U
        have hφ_μ : testPower φ μ = 1 - f α := by
          rw [testPower_indicator_one measurableSet_Iic μ, ← cdf_eq_real,
            cdf_canonicalTradeOffMeasure hf α, ite_eq_right (not_lt.mpr hα.1),
            ite_eq_right (not_le.mpr hα1)]
        rwa [hφ_μ, sub_sub_cancel] at hle
  · refine le_csInf (tradeOff_set_nonempty_of_nonneg U μ hα.1) ?_
    rintro _ ⟨φ, ⟨hφ, hφ_U⟩, rfl⟩
    change f α ≤ 1 - testPower φ μ
    rcases eq_or_lt_of_le hα.2 with rfl | hα1
    · rw [hf.apply_one, sub_nonneg]; exact hφ.testPower_le_one μ
    rcases eq_or_lt_of_le hα.1 with rfl | hα0
    · have hU0 : testPower φ U = 0 := le_antisymm hφ_U (hφ.testPower_nonneg U)
      have hIoi0 := canonicalTradeOffMeasure_apply_Ioi_zero_eq_zero_of_uniform_null hf hφ hU0
      have hpow : testPower φ μ = φ 0 * μ.real {0} := by
        rw [testPower_def, ← integral_add_compl (s := Iic (0 : ℝ)) measurableSet_Iic
          (hφ.integrable μ), compl_Iic, hIoi0, add_zero, show (Iic (0 : ℝ) : Set ℝ) = Iio 0 ∪ {0}
          from Iio_union_right.symm, setIntegral_union (by simp) (measurableSet_singleton 0)
          (hφ.integrable μ).integrableOn (hφ.integrable μ).integrableOn,
          show ∫ x in Iio (0 : ℝ), φ x ∂μ = 0 by
            rw [Measure.restrict_eq_zero.mpr hIio0, integral_zero_measure],
          zero_add, Measure.restrict_singleton, integral_smul_measure, Measure.real_def,
          integral_dirac, smul_eq_mul, mul_comm]
      rw [hpow, hμ0]
      have hle1 : φ 0 * (1 - f 0) ≤ 1 * (1 - f 0) :=
        mul_le_mul_of_nonneg_right (hφ.le_one 0)
          (sub_nonneg.mpr (hf.mem_Icc ⟨le_rfl, zero_le_one⟩).2)
      linarith
    · have hα_int : α ∈ interior (Icc (0 : ℝ) 1) := by rw [interior_Icc]; exact ⟨hα0, hα1⟩
      set s : ℝ := derivWithin f (Iio α) α
      set k : ℝ := -s
      have hs_le : ∀ x ∈ Icc (0 : ℝ) 1, x < α → (f α - f x) / (α - x) ≤ s := fun x hx hxα ↦ by
        simpa [slope_def_field] using hf.convexOn.slope_le_leftDeriv_of_mem_interior hx hα_int hxα
      have hle_s : ∀ y ∈ Icc (0 : ℝ) 1, α < y → s ≤ (f y - f α) / (y - α) := fun y hy hαy ↦ by
        simpa [slope_def_field] using
          (hf.convexOn.leftDeriv_le_rightDeriv_of_mem_interior hα_int).trans
            (hf.convexOn.rightDeriv_le_slope_of_mem_interior hα_int hy hαy)
      have hk_nn : 0 ≤ k := by
        have h1 := hle_s 1 ⟨zero_le_one, le_rfl⟩ hα1
        have hanti : f 1 - f α ≤ 0 :=
          sub_nonpos.mpr (hf.antitoneOn ⟨hα0.le, hα1.le⟩ ⟨zero_le_one, le_rfl⟩ hα1.le)
        have hs0 : s ≤ 0 := h1.trans (div_nonpos_of_nonpos_of_nonneg hanti (sub_pos.mpr hα1).le)
        dsimp [k]; linarith
      have hsub_le_left : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ α → k * (b - a) ≤ f a - f b := by
        intro a b ha hab hbα
        have ha_Icc : a ∈ Icc (0 : ℝ) 1 := ⟨ha, (hab.le.trans hbα).trans hα1.le⟩
        have hb_Icc : b ∈ Icc (0 : ℝ) 1 := ⟨ha.trans hab.le, hbα.trans hα1.le⟩
        have hsl : (f b - f a) / (b - a) ≤ s := by
          rcases eq_or_lt_of_le hbα with rfl | hbα'
          · exact hs_le a ha_Icc hab
          · exact (hf.convexOn.slope_mono_adjacent ha_Icc ⟨hα0.le, hα1.le⟩ hab hbα').trans
              (hs_le b hb_Icc hbα')
        have hmul := mul_le_mul_of_nonneg_right hsl (sub_pos.mpr hab).le
        rw [div_mul_cancel₀ _ (sub_pos.mpr hab).ne'] at hmul
        dsimp [k]; linarith
      have hsub_le_right : ∀ a b : ℝ, α ≤ a → a < b → b ≤ 1 → f a - f b ≤ k * (b - a) := by
        intro a b hαa hab hb1
        have ha_Icc : a ∈ Icc (0 : ℝ) 1 := ⟨hα0.le.trans hαa, hab.le.trans hb1⟩
        have hb_Icc : b ∈ Icc (0 : ℝ) 1 := ⟨hα0.le.trans (hαa.trans hab.le), hb1⟩
        have hsl : s ≤ (f b - f a) / (b - a) := by
          rcases eq_or_lt_of_le hαa with rfl | hαa'
          · exact hle_s b hb_Icc hab
          · exact (hle_s a ha_Icc hαa').trans
              (hf.convexOn.slope_mono_adjacent ⟨hα0.le, hα1.le⟩ hb_Icc hαa' hab)
        have hmul := mul_le_mul_of_nonneg_right hsl (sub_pos.mpr hab).le
        rw [div_mul_cancel₀ _ (sub_pos.mpr hab).ne'] at hmul
        dsimp [k]; linarith
      have : IsFiniteMeasure ((ENNReal.ofReal k) • U) := ⟨by simp⟩
      have hmeas_left : ((ENNReal.ofReal k) • U).restrict (Iic α) ≤ μ.restrict (Iic α) := by
        refine measure_le_of_Ioc_le fun a b _ ↦ ?_
        rw [Measure.restrict_apply measurableSet_Ioc, Measure.restrict_apply measurableSet_Ioc,
          smul_apply, smul_eq_mul, show Ioc a b ∩ Iic α = Ioc a (min b α) by ext x; simp [mem_Ioc]]
        set b' := min b α
        rcases le_or_gt b' a with hba | hab'
        · rw [Ioc_eq_empty (not_lt.mpr hba), measure_empty, mul_zero]; exact bot_le
        rcases le_or_gt b' 0 with hb0 | hb0
        · rw [uniformMeasure_zero_one_Ioc, min_eq_left (hb0.trans zero_le_one),
            ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr (hb0.trans (le_max_right a 0))), mul_zero]
          exact bot_le
        let a' := max a 0
        have hb'_le : b' ≤ α := min_le_right b α
        have ha'_lt_b' : a' < b' := max_lt hab' hb0
        have hU_val : U (Ioc a b') = ENNReal.ofReal (b' - a') := by
          rw [uniformMeasure_zero_one_Ioc, min_eq_left (hb'_le.trans hα1.le)]
        have hμ_val : ENNReal.ofReal (f a' - f b') ≤ μ (Ioc a b') := by
          calc ENNReal.ofReal (f a' - f b') = μ (Ioc a' b') := by
                rw [canonicalTradeOffMeasure_Ioc_nonneg hf (le_max_right a 0) ha'_lt_b'.le,
                  min_eq_left (ha'_lt_b'.le.trans (hb'_le.trans hα1.le)),
                  min_eq_left (hb'_le.trans hα1.le)]
            _ ≤ μ (Ioc a b') := measure_mono (Ioc_subset_Ioc_left (le_max_left a 0))
        calc ENNReal.ofReal k * U (Ioc a b')
            = ENNReal.ofReal (k * (b' - a')) := by rw [hU_val, ← ENNReal.ofReal_mul hk_nn]
          _ ≤ ENNReal.ofReal (f a' - f b') :=
              ENNReal.ofReal_le_ofReal (hsub_le_left a' b' (le_max_right a 0) ha'_lt_b' hb'_le)
          _ ≤ μ (Ioc a b') := hμ_val
      have hmeas_right : μ.restrict (Ioi α) ≤ ((ENNReal.ofReal k) • U).restrict (Ioi α) := by
        refine measure_le_of_Ioc_le fun a b _ ↦ ?_
        rw [Measure.restrict_apply measurableSet_Ioc, Measure.restrict_apply measurableSet_Ioc,
          smul_apply, smul_eq_mul, Ioc_inter_Ioi_eq]
        set a' := max a α; set b' := max b α
        rcases le_or_gt b' a' with hba | hab'
        · rw [Ioc_eq_empty (not_lt.mpr hba), measure_empty]; exact bot_le
        let a'' := min a' 1; let b'' := min b' 1
        have hμ_val : μ (Ioc a' b') = ENNReal.ofReal (f a'' - f b'') :=
          canonicalTradeOffMeasure_Ioc_nonneg hf (hα0.le.trans (le_max_right a α)) hab'.le
        have hU_val : ENNReal.ofReal (b'' - a'') ≤ U (Ioc a' b') := by
          rcases le_or_gt 1 a' with ha1 | ha1
          · simp [a'', b'', min_eq_right ha1, min_eq_right (ha1.trans hab'.le)]
          · rw [uniformMeasure_zero_one_Ioc, max_eq_left (hα0.le.trans (le_max_right a α))]
            simp [a'', b'', min_eq_left ha1.le]; rfl
        have hslope : f a'' - f b'' ≤ k * (b'' - a'') := by
          rcases eq_or_lt_of_le (min_le_min_right 1 hab'.le : a'' ≤ b'') with h_eq | hlt
          · rw [show a'' = b'' from h_eq]; simp
          exact hsub_le_right a'' b'' (le_min (le_max_right a α) hα1.le) hlt (min_le_right _ _)
        calc μ (Ioc a' b') = ENNReal.ofReal (f a'' - f b'') := hμ_val
          _ ≤ ENNReal.ofReal (k * (b'' - a'')) := ENNReal.ofReal_le_ofReal hslope
          _ = ENNReal.ofReal k * ENNReal.ofReal (b'' - a'') := ENNReal.ofReal_mul hk_nn
          _ ≤ ENNReal.ofReal k * U (Ioc a' b') := mul_le_mul_of_nonneg_left hU_val bot_le
      have h1sub_rand : IsRandomizedTest (fun x ↦ 1 - φ x) := isRandomizedTest_one_sub hφ
      have hleft_int :
          k * ∫ x in Iic α, (1 - φ x) ∂U ≤ ∫ x in Iic α, (1 - φ x) ∂μ := by
        have h1 : ∫ x in Iic α, (1 - φ x) ∂((ENNReal.ofReal k) • U) =
            k * ∫ x in Iic α, (1 - φ x) ∂U := by
          rw [Measure.restrict_smul, integral_smul_measure, smul_eq_mul,
            ENNReal.toReal_ofReal hk_nn]
        rw [← h1]
        exact integral_mono_measure hmeas_left (ae_of_all _ h1sub_rand.nonneg)
          (h1sub_rand.integrable μ).integrableOn
      have hright_int :
          ∫ x in Ioi α, φ x ∂μ ≤ k * ∫ x in Ioi α, φ x ∂U := by
        have h1 : ∫ x in Ioi α, φ x ∂((ENNReal.ofReal k) • U) =
            k * ∫ x in Ioi α, φ x ∂U := by
          rw [Measure.restrict_smul, integral_smul_measure, smul_eq_mul,
            ENNReal.toReal_ofReal hk_nn]
        rw [← h1]
        exact integral_mono_measure hmeas_right (ae_of_all _ hφ.nonneg)
          ((hφ.integrable U).smul_measure ENNReal.ofReal_ne_top).integrableOn
      have hsplit_μ : 1 - testPower φ μ =
          (∫ x in Iic α, (1 - φ x) ∂μ) + ∫ x in Ioi α, (1 - φ x) ∂μ := by
        rw [← testPower_one_sub hφ μ, testPower_def,
          ← integral_add_compl measurableSet_Iic (h1sub_rand.integrable μ), compl_Iic]
      have hright_μ : ∫ x in Ioi α, (1 - φ x) ∂μ =
          μ.real (Ioi α) - ∫ x in Ioi α, φ x ∂μ := by
        rw [integral_sub integrableOn_const (hφ.integrable μ).integrableOn,
          setIntegral_const, smul_eq_mul, mul_one]
      have hμ_Ioi : μ.real (Ioi α) = f α := by
        rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic,
          ← cdf_eq_real, cdf_canonicalTradeOffMeasure hf α,
          ite_eq_right (not_lt.mpr hα0.le), ite_eq_right (not_le.mpr hα1)]
        ring
      have hleft_U : ∫ x in Iic α, (1 - φ x) ∂U =
          U.real (Iic α) - ∫ x in Iic α, φ x ∂U := by
        rw [integral_sub integrableOn_const (hφ.integrable U).integrableOn,
          setIntegral_const, smul_eq_mul, mul_one]
      have hU_Iic : U.real (Iic α) = α := by
        rw [← cdf_eq_real, cdf_uniformMeasure zero_lt_one α,
          ite_eq_right (not_le.mpr hα0), ite_eq_right (not_le.mpr hα1)]
        ring
      have hφ_split_U : testPower φ U =
          (∫ x in Iic α, φ x ∂U) + ∫ x in Ioi α, φ x ∂U := by
        rw [testPower_def, ← integral_add_compl measurableSet_Iic (hφ.integrable U), compl_Iic]
      have hk_gap : 0 ≤ k * (α - testPower φ U) := mul_nonneg hk_nn (sub_nonneg.mpr hφ_U)
      calc f α ≤ f α + k * (α - testPower φ U) := le_add_of_nonneg_right hk_gap
        _ = f α + k * (U.real (Iic α) - ∫ x in Iic α, φ x ∂U - ∫ x in Ioi α, φ x ∂U) := by
            rw [hU_Iic, hφ_split_U]; ring
        _ = f α + k * ∫ x in Iic α, (1 - φ x) ∂U - k * ∫ x in Ioi α, φ x ∂U := by
            rw [hleft_U]; ring
        _ ≤ μ.real (Ioi α) + ∫ x in Iic α, (1 - φ x) ∂μ - ∫ x in Ioi α, φ x ∂μ := by
            rw [hμ_Ioi]; linarith [hleft_int, hright_int]
        _ = 1 - testPower φ μ := by
            rw [hsplit_μ, hright_μ]; ring

/-- Concrete non-vacuity witness: `(uniformMeasure 0 1, canonicalTradeOffMeasure (fun α ↦ 1 - α))`
realizes the uninformative trade-off curve `1 - α`. -/
theorem tradeOff_uniformMeasure_canonicalTradeOffMeasure_one_sub {α : ℝ}
    (hα : α ∈ Icc (0 : ℝ) 1) :
    tradeOff (uniformMeasure 0 1) (canonicalTradeOffMeasure (fun t : ℝ ↦ 1 - t)) α = 1 - α :=
  tradeOff_uniformMeasure_canonicalTradeOffMeasure isTradeOffFun_one_sub_id hα

end CanonicalRealization

end ProbabilityTheory
