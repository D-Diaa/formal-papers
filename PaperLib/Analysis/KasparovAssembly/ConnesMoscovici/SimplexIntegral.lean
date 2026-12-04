/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Iterated 1D Simplex Integrals for the JLO Cocycle

Pure 1D iterated `intervalIntegral` calculus on the standard `m`-simplex
`simplexSet m u = {s : Fin (m + 1) → ℝ | (∀ i, 0 ≤ s i) ∧ ∑ i, s i = u}`:
parametric continuity, linearity, scaling, norm bounds, exact Connes–Moscovici monomial integrals,
triangle Fubini, left-peeling, cyclic rotation invariance, slot-splitting, slot-fusing,
and parametric differentiation.
-/

public section
noncomputable section

open Complex Filter Topology MeasureTheory intervalIntegral
open scoped BigOperators

namespace TauCeti
namespace ConnesMoscovici

/-! ### 1. Simplex Domain and Iterated Integral Definition -/

private lemma continuous_snoc {X : Type*} [TopologicalSpace X] {n : ℕ}
    {f : X → Fin n → ℝ} {g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ Fin.snoc (α := fun _ ↦ ℝ) (f x) (g x)) := by
  refine continuous_pi fun i ↦ ?_
  cases i using Fin.lastCases with
  | last => simpa using hg
  | cast j => simp only [Fin.snoc_castSucc]; exact (continuous_apply j).comp hf

private lemma continuous_cons {X : Type*} [TopologicalSpace X] {n : ℕ}
    {g : X → ℝ} {f : X → Fin n → ℝ} (hg : Continuous g) (hf : Continuous f) :
    Continuous (fun x ↦ Fin.cons (α := fun _ ↦ ℝ) (g x) (f x)) := by
  refine continuous_pi fun i ↦ ?_
  cases i using Fin.cases with
  | zero => simpa using hg
  | succ j => simp only [Fin.cons_succ]; exact (continuous_apply j).comp hf

private lemma finRotate_castSucc {n : ℕ} (i : Fin n) :
    finRotate (n + 1) i.castSucc = i.succ :=
  Fin.ext (coe_finRotate_of_ne_last (Fin.castSucc_ne_last i))

/-- The `m`-simplex of nonnegative `(m + 1)`-tuples summing to `u`. -/
def simplexSet (m : ℕ) (u : ℝ) : Set (Fin (m + 1) → ℝ) :=
  {s | (∀ i, 0 ≤ s i) ∧ ∑ i, s i = u}

theorem mem_simplexSet {m : ℕ} {u : ℝ} {s : Fin (m + 1) → ℝ} :
    s ∈ simplexSet m u ↔ (∀ i, 0 ≤ s i) ∧ ∑ i, s i = u := Iff.rfl

theorem isCompact_simplexSet (m : ℕ) (u : ℝ) : IsCompact (simplexSet m u) := by
  have heq : simplexSet m u =
      (⋂ i : Fin (m + 1), {s : Fin (m + 1) → ℝ | 0 ≤ s i}) ∩
        {s : Fin (m + 1) → ℝ | ∑ i : Fin (m + 1), s i = u} := by
    ext s; simp [simplexSet]
  have hcl : IsClosed (simplexSet m u) := by
    rw [heq]
    exact (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (continuous_finsetSum Finset.univ fun i _ ↦ continuous_apply i) continuous_const)
  have hsub : simplexSet m u ⊆ Set.pi Set.univ (fun _ : Fin (m + 1) ↦ Set.Icc (0 : ℝ) u) := by
    intro s hs i _
    refine ⟨hs.1 i, ?_⟩
    rw [← hs.2]
    exact Finset.single_le_sum (fun j _ ↦ hs.1 j) (Finset.mem_univ i)
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hcl hsub

theorem simplexSet_exists_ge_div {m : ℕ} {u : ℝ}
    {s : Fin (m + 1) → ℝ} (hs : s ∈ simplexSet m u) :
    ∃ i : Fin (m + 1), u / (m + 1 : ℝ) ≤ s i := by
  by_contra! hlt
  have hsum : ∑ i : Fin (m + 1), s i < ∑ _ : Fin (m + 1), u / (m + 1 : ℝ) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hlt i
  rw [hs.2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_succ,
    mul_div_cancel₀ _ (by positivity)] at hsum
  exact lt_irrefl u hsum

theorem simplexSet_snoc {m : ℕ} {u v : ℝ} (hv : v ≤ u) {s : Fin (m + 1) → ℝ}
    (hs : s ∈ simplexSet m v) :
    Fin.snoc s (u - v) ∈ simplexSet (m + 1) u := by
  refine ⟨fun i ↦ ?_, ?_⟩
  · cases i using Fin.lastCases with
    | last => simp [Fin.snoc_last]; linarith
    | cast j => simpa using hs.1 j
  · rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, hs.2]
    ring

theorem simplexSet_cons {m : ℕ} {u w : ℝ} (hw : 0 ≤ w) {s : Fin (m + 1) → ℝ}
    (hs : s ∈ simplexSet m (u - w)) :
    Fin.cons w s ∈ simplexSet (m + 1) u := by
  refine ⟨fun i ↦ ?_, ?_⟩
  · cases i using Fin.cases with
    | zero => simpa using hw
    | succ j => simpa using hs.1 j
  · rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, hs.2]
    ring

theorem simplexSet_comp_equiv {m : ℕ} {u : ℝ} (e : Fin (m + 1) ≃ Fin (m + 1))
    {s : Fin (m + 1) → ℝ} :
    s ∘ e ∈ simplexSet m u ↔ s ∈ simplexSet m u := by
  refine ⟨fun h ↦ ⟨fun i ↦ by simpa using h.1 (e.symm i), ?_⟩,
    fun h ↦ ⟨fun i ↦ h.1 (e i), ?_⟩⟩
  · rw [← h.2]
    exact (Equiv.sum_comp e s).symm
  · rw [← h.2]
    exact Equiv.sum_comp e s

theorem simplexSet_smul {m : ℕ} {c u : ℝ} (hc : 0 ≤ c) {s : Fin (m + 1) → ℝ}
    (hs : s ∈ simplexSet m u) : c • s ∈ simplexSet m (c * u) := by
  refine ⟨fun i ↦ mul_nonneg hc (hs.1 i), ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hs.2]

/-- Pure 1D iterated integral over the standard `m`-simplex of sum `u`. -/
def simplexIntegral : ∀ (m : ℕ), ((Fin (m + 1) → ℝ) → ℂ) → ℝ → ℂ
  | 0, f, u => f (fun _ ↦ u)
  | m + 1, f, u => ∫ v in (0 : ℝ)..u, simplexIntegral m (fun s ↦ f (Fin.snoc s (u - v))) v

@[simp] theorem simplexIntegral_zero_dim (f : (Fin 1 → ℝ) → ℂ) (u : ℝ) :
    simplexIntegral 0 f u = f (fun _ ↦ u) := by rfl

theorem simplexIntegral_succ (m : ℕ) (f : (Fin (m + 2) → ℝ) → ℂ) (u : ℝ) :
    simplexIntegral (m + 1) f u =
      ∫ v in (0 : ℝ)..u, simplexIntegral m (fun s ↦ f (Fin.snoc s (u - v))) v := by rfl

/-! ### 2. Parametric Continuity via Compactness of `[0, 1]` -/

private lemma continuousOn_intervalIntegral_unit {Y : Type*} [TopologicalSpace Y]
    {S : Set Y} {K : Y → ℝ → ℂ}
    (hK : ContinuousOn (fun p : Y × ℝ ↦ K p.1 p.2) (S ×ˢ Set.Icc (0 : ℝ) 1)) :
    ContinuousOn (fun y ↦ ∫ τ in (0 : ℝ)..1, K y τ) S := by
  classical
  intro y₀ hy₀
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  have hloc : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      ∃ U : Set Y, IsOpen U ∧ y₀ ∈ U ∧ ∃ V : Set ℝ, IsOpen V ∧ τ ∈ V ∧
        ∀ y ∈ S ∩ U, ∀ τ' ∈ Set.Icc (0 : ℝ) 1 ∩ V, ‖K y τ' - K y₀ τ‖ < ε / 4 := by
    intro τ hτ
    have hc := hK (y₀, τ) ⟨hy₀, hτ⟩
    rw [ContinuousWithinAt, Metric.tendsto_nhds] at hc
    have hev := hc (ε / 4) (by linarith)
    rw [nhdsWithin_prod_eq, Filter.Eventually, Filter.mem_prod_iff] at hev
    obtain ⟨A, hA, B, hB, hAB⟩ := hev
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hA hB
    obtain ⟨U', hU', hU'A⟩ := hA
    obtain ⟨V', hV', hV'B⟩ := hB
    obtain ⟨U, hUU', hUopen, hy₀U⟩ := mem_nhds_iff.mp hU'
    obtain ⟨V, hVV', hVopen, hτV⟩ := mem_nhds_iff.mp hV'
    refine ⟨U, hUopen, hy₀U, V, hVopen, hτV, fun y hy τ' hτ' ↦ ?_⟩
    have hmem : (y, τ') ∈ A ×ˢ B :=
      ⟨hU'A ⟨hUU' hy.2, hy.1⟩, hV'B ⟨hVV' hτ'.2, hτ'.1⟩⟩
    simpa [dist_eq_norm] using hAB hmem
  choose U hUopen hy₀U V hVopen hτV hbound using hloc
  let U' : ℝ → Set Y := fun τ ↦ if h : τ ∈ Set.Icc (0 : ℝ) 1 then U τ h else Set.univ
  let V' : ℝ → Set ℝ := fun τ ↦ if h : τ ∈ Set.Icc (0 : ℝ) 1 then V τ h else ∅
  have hcov : Set.Icc (0 : ℝ) 1 ⊆ ⋃ τ ∈ Set.Icc (0 : ℝ) 1, V' τ := by
    intro τ hτ
    refine Set.mem_biUnion hτ ?_
    simp only [V', hτ, ↓reduceDIte]
    exact hτV τ hτ
  obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ := isCompact_Icc.elim_finite_subcover_image
    (fun τ hτ ↦ by simp only [V', hτ, ↓reduceDIte]; exact hVopen τ hτ) hcov
  let tf := ht_fin.toFinset
  let U0 : Set Y := ⋂ τ ∈ tf, U' τ
  have hU0_open : IsOpen U0 := by
    dsimp only [U0]
    exact isOpen_biInter_finset fun τ hτ ↦ by
      have hτ' : τ ∈ Set.Icc (0 : ℝ) 1 := ht_sub (ht_fin.mem_toFinset.mp hτ)
      simp only [U', hτ', ↓reduceDIte]
      exact hUopen τ hτ'
  have hy₀U0 : y₀ ∈ U0 := Set.mem_iInter₂.mpr fun τ hτ ↦ by
    have hτ' : τ ∈ Set.Icc (0 : ℝ) 1 := ht_sub (ht_fin.mem_toFinset.mp hτ)
    simp only [U', hτ', ↓reduceDIte]
    exact hy₀U τ hτ'
  have hmem_nhds : S ∩ U0 ∈ 𝓝[S] y₀ := inter_mem_nhdsWithin S (hU0_open.mem_nhds hy₀U0)
  filter_upwards [hmem_nhds] with y hy
  have hKy_cont : ContinuousOn (K y) (Set.Icc 0 1) :=
    hK.comp (continuous_const.prodMk continuous_id).continuousOn fun τ hτ ↦ ⟨hy.1, hτ⟩
  have hKy0_cont : ContinuousOn (K y₀) (Set.Icc 0 1) :=
    hK.comp (continuous_const.prodMk continuous_id).continuousOn fun τ hτ ↦ ⟨hy₀, hτ⟩
  have hdiff_le : ∀ τ' ∈ Set.Icc (0 : ℝ) 1, ‖K y τ' - K y₀ τ'‖ ≤ ε / 2 := by
    intro τ' hτ'
    obtain ⟨τ, hτt, hτ'V⟩ := Set.mem_iUnion₂.mp (ht_cov hτ')
    have hτ_mem : τ ∈ Set.Icc (0 : ℝ) 1 := ht_sub hτt
    simp only [V', hτ_mem, ↓reduceDIte] at hτ'V
    have hyU : y ∈ U τ hτ_mem := by
      have := Set.mem_iInter₂.mp hy.2 τ (ht_fin.mem_toFinset.mpr hτt)
      simpa only [U', hτ_mem, ↓reduceDIte] using this
    have h1 := hbound τ hτ_mem y ⟨hy.1, hyU⟩ τ' ⟨hτ', hτ'V⟩
    have h2 := hbound τ hτ_mem y₀ ⟨hy₀, hy₀U τ hτ_mem⟩ τ' ⟨hτ', hτ'V⟩
    calc ‖K y τ' - K y₀ τ'‖
        = ‖(K y τ' - K y₀ τ) - (K y₀ τ' - K y₀ τ)‖ := by congr 1; ring
      _ ≤ ‖K y τ' - K y₀ τ‖ + ‖K y₀ τ' - K y₀ τ‖ := norm_sub_le _ _
      _ ≤ ε / 4 + ε / 4 := by linarith
      _ = ε / 2 := by ring
  rw [dist_eq_norm, ← intervalIntegral.integral_sub
    (hKy_cont.intervalIntegrable_of_Icc zero_le_one)
    (hKy0_cont.intervalIntegrable_of_Icc zero_le_one)]
  have hle : ‖∫ τ in (0 : ℝ)..1, (K y τ - K y₀ τ)‖ ≤ (ε / 2) * |(1 : ℝ) - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun τ' hτ' ↦
      hdiff_le τ' (by simpa [Set.uIoc_of_le zero_le_one] using Set.Ioc_subset_Icc_self hτ')
  have hle' : ‖∫ τ in (0 : ℝ)..1, (K y τ - K y₀ τ)‖ ≤ ε / 2 := by simpa using hle
  linarith

private lemma continuousOn_intervalIntegral_zero_to {Y : Type*} [TopologicalSpace Y]
    {S : Set Y} {u : Y → ℝ} (hu_cont : ContinuousOn u S) (hu0 : ∀ y ∈ S, 0 ≤ u y)
    {H : Y × ℝ → ℂ} (hH : ContinuousOn H {r : Y × ℝ | r.1 ∈ S ∧ 0 ≤ r.2 ∧ r.2 ≤ u r.1}) :
    ContinuousOn (fun y ↦ ∫ v in (0 : ℝ)..(u y), H (y, v)) S := by
  let K : Y → ℝ → ℂ := fun y τ ↦ H (y, u y * τ)
  have hK : ContinuousOn (fun p : Y × ℝ ↦ K p.1 p.2) (S ×ˢ Set.Icc (0 : ℝ) 1) := by
    have hmap : ContinuousOn (fun p : Y × ℝ ↦ (p.1, u p.1 * p.2)) (S ×ˢ Set.Icc (0 : ℝ) 1) :=
      continuousOn_fst.prodMk
        ((hu_cont.comp continuousOn_fst fun p (hp : p ∈ S ×ˢ Set.Icc (0 : ℝ) 1) ↦ hp.1).mul
          continuousOn_snd)
    refine hH.comp hmap fun p hp ↦ ⟨hp.1, mul_nonneg (hu0 p.1 hp.1) hp.2.1, ?_⟩
    exact mul_le_of_le_one_right (hu0 p.1 hp.1) hp.2.2
  have hc := (Complex.continuous_ofReal.comp_continuousOn hu_cont).mul
    (continuousOn_intervalIntegral_unit hK)
  refine hc.congr fun y hy ↦ ?_
  by_cases huy : u y = 0
  · simp [huy]
  · have hch := intervalIntegral.integral_comp_mul_left (f := fun v ↦ H (y, v)) (a := (0 : ℝ))
      (b := 1) (c := u y) huy
    rw [mul_zero, mul_one, Complex.real_smul] at hch
    change (∫ v in (0 : ℝ)..(u y), H (y, v)) =
      ((u y : ℝ) : ℂ) * ∫ τ in (0 : ℝ)..1, H (y, u y * τ)
    rw [hch, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ huy, Complex.ofReal_one, one_mul]

/-- Parametric continuity of `simplexIntegral` for a family `F : (X × ℝ) → (Fin (m + 1) → ℝ) → ℂ`
varying jointly in a parameter `x ∈ X` and upper simplex sum `u ≥ 0`. -/
theorem continuousOn_simplexIntegral {X : Type*} [TopologicalSpace X] :
    ∀ {m : ℕ} {S : Set (X × ℝ)} (_ : ∀ p ∈ S, 0 ≤ p.2)
      {F : X × ℝ → (Fin (m + 1) → ℝ) → ℂ}
      (_ : ContinuousOn (fun q : (X × ℝ) × (Fin (m + 1) → ℝ) ↦ F q.1 q.2)
        {q | q.1 ∈ S ∧ q.2 ∈ simplexSet m q.1.2}),
      ContinuousOn (fun p : X × ℝ ↦ simplexIntegral m (F p) p.2) S
  | 0, S, hS0, F, hF => by
      have hmap : Continuous (fun p : X × ℝ ↦ (p, fun _ : Fin 1 ↦ p.2)) :=
        continuous_id.prodMk (continuous_pi fun _ ↦ continuous_snd)
      exact hF.comp hmap.continuousOn fun p hp ↦ ⟨hp, fun _ ↦ hS0 p hp, by simp⟩
  | m + 1, S, hS0, F, hF => by
      let S' : Set ((X × ℝ) × ℝ) := {r | r.1 ∈ S ∧ 0 ≤ r.2 ∧ r.2 ≤ r.1.2}
      let F' : ((X × ℝ) × ℝ) → (Fin (m + 1) → ℝ) → ℂ :=
        fun r s ↦ F r.1 (Fin.snoc (α := fun _ ↦ ℝ) s (r.1.2 - r.2))
      have hSnocCont : Continuous (fun q : ((X × ℝ) × ℝ) × (Fin (m + 1) → ℝ) ↦
          (q.1.1, Fin.snoc (α := fun _ ↦ ℝ) q.2 (q.1.1.2 - q.1.2))) :=
        (continuous_fst.comp continuous_fst).prodMk (continuous_snoc continuous_snd
          ((continuous_snd.comp (continuous_fst.comp continuous_fst)).sub
            (continuous_snd.comp continuous_fst)))
      have hF' : ContinuousOn (fun q : ((X × ℝ) × ℝ) × (Fin (m + 1) → ℝ) ↦ F' q.1 q.2)
          {q | q.1 ∈ S' ∧ q.2 ∈ simplexSet m q.1.2} :=
        hF.comp hSnocCont.continuousOn fun q hq ↦ ⟨hq.1.1, simplexSet_snoc hq.1.2.2 hq.2⟩
      have hH := continuousOn_simplexIntegral (m := m) (S := S') (fun r hr ↦ hr.2.1) hF'
      exact continuousOn_intervalIntegral_zero_to continuousOn_snd hS0 hH

/-- Parametric continuity of `simplexIntegral` for a fixed simplex sum `u ≥ 0`. -/
theorem continuousOn_simplexIntegral_fixed {X : Type*} [TopologicalSpace X]
    {m : ℕ} {S : Set X} {u : ℝ} (hu : 0 ≤ u) {F : X → (Fin (m + 1) → ℝ) → ℂ}
    (hF : ContinuousOn (fun q : X × (Fin (m + 1) → ℝ) ↦ F q.1 q.2) (S ×ˢ simplexSet m u)) :
    ContinuousOn (fun x ↦ simplexIntegral m (F x) u) S := by
  let Su : Set (X × ℝ) := S ×ˢ {u}
  have hF' : ContinuousOn (fun q : (X × ℝ) × (Fin (m + 1) → ℝ) ↦ F q.1.1 q.2)
      {q | q.1 ∈ Su ∧ q.2 ∈ simplexSet m q.1.2} := by
    refine hF.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd).continuousOn ?_
    rintro ⟨⟨x, v⟩, s⟩ ⟨⟨hx, hv⟩, hs⟩
    rw [Set.mem_singleton_iff] at hv
    subst hv
    exact ⟨hx, hs⟩
  have hcont := continuousOn_simplexIntegral (m := m) (S := Su) (F := fun p s ↦ F p.1 s)
    (fun p hp ↦ by rcases hp with ⟨_, hpu⟩; rw [Set.mem_singleton_iff] at hpu; linarith) hF'
  exact hcont.comp (continuous_id.prodMk continuous_const).continuousOn
    fun x (hx : x ∈ S) ↦ ⟨hx, Set.mem_singleton u⟩

/-- Continuity of the outer integrand `v ↦ simplexIntegral m (fun s ↦ f (Fin.snoc s (u - v))) v`
on `[0, u]` whenever `f` is continuous on `simplexSet (m + 1) u`. -/
theorem continuousOn_simplexIntegral_snoc {m : ℕ} {u : ℝ}
    {f : (Fin (m + 2) → ℝ) → ℂ} (hf : ContinuousOn f (simplexSet (m + 1) u)) :
    ContinuousOn (fun v ↦ simplexIntegral m (fun s ↦ f (Fin.snoc s (u - v))) v) (Set.Icc 0 u) := by
  let S : Set (Unit × ℝ) := Set.univ ×ˢ Set.Icc 0 u
  have hSnoc : Continuous (fun q : (Unit × ℝ) × (Fin (m + 1) → ℝ) ↦
      Fin.snoc (α := fun _ ↦ ℝ) q.2 (u - q.1.2)) :=
    continuous_snoc continuous_snd (continuous_const.sub (continuous_snd.comp continuous_fst))
  have hF : ContinuousOn (fun q : (Unit × ℝ) × (Fin (m + 1) → ℝ) ↦
      f (Fin.snoc (α := fun _ ↦ ℝ) q.2 (u - q.1.2)))
      {q | q.1 ∈ S ∧ q.2 ∈ simplexSet m q.1.2} :=
    hf.comp hSnoc.continuousOn fun q hq ↦ simplexSet_snoc hq.1.2.2 hq.2
  have hc := continuousOn_simplexIntegral (m := m) (S := S)
    (F := fun p s ↦ f (Fin.snoc (α := fun _ ↦ ℝ) s (u - p.2))) (fun p hp ↦ hp.2.1) hF
  exact hc.comp ((continuous_const (y := ())).prodMk continuous_id).continuousOn fun v hv ↦
    ⟨trivial, hv⟩

/-! ### 3. Congruence, Linearity, Scaling, and Norm Bounds -/

theorem simplexIntegral_congr :
    ∀ {m : ℕ} {u : ℝ} (_ : 0 ≤ u) {f g : (Fin (m + 1) → ℝ) → ℂ}
      (_ : ∀ s ∈ simplexSet m u, f s = g s),
      simplexIntegral m f u = simplexIntegral m g u
  | 0, u, hu, _, _, hfg => hfg _ ⟨fun _ ↦ hu, by simp⟩
  | m + 1, u, hu, f, g, hfg => by
      simp only [simplexIntegral_succ]
      refine intervalIntegral.integral_congr fun v hv ↦ ?_
      rw [Set.uIcc_of_le hu] at hv
      exact simplexIntegral_congr hv.1 fun s hs ↦ hfg _ (simplexSet_snoc hv.2 hs)

theorem simplexIntegral_zero (m : ℕ) (u : ℝ) :
    simplexIntegral m (fun _ ↦ 0) u = 0 := by
  induction m generalizing u with
  | zero => rfl
  | succ m ih => simp [simplexIntegral_succ, ih]

theorem simplexIntegral_const_mul :
    ∀ (m : ℕ) (u : ℝ) (c : ℂ) (f : (Fin (m + 1) → ℝ) → ℂ),
      simplexIntegral m (fun s ↦ c * f s) u = c * simplexIntegral m f u
  | 0, _, _, _ => rfl
  | m + 1, u, c, f => by
      simp only [simplexIntegral_succ, simplexIntegral_const_mul m _ c,
        intervalIntegral.integral_const_mul]

theorem simplexIntegral_neg (m : ℕ) (u : ℝ) (f : (Fin (m + 1) → ℝ) → ℂ) :
    simplexIntegral m (fun s ↦ -f s) u = -simplexIntegral m f u := by
  simpa using simplexIntegral_const_mul m u (-1) f

theorem simplexIntegral_add :
    ∀ {m : ℕ} {u : ℝ} (_ : 0 ≤ u) {f g : (Fin (m + 1) → ℝ) → ℂ}
      (_ : ContinuousOn f (simplexSet m u)) (_ : ContinuousOn g (simplexSet m u)),
      simplexIntegral m (fun s ↦ f s + g s) u = simplexIntegral m f u + simplexIntegral m g u
  | 0, _, _, _, _, _, _ => rfl
  | m + 1, u, hu, f, g, hf, hg => by
      simp only [simplexIntegral_succ]
      have hcongr : ∀ v ∈ Set.uIcc (0 : ℝ) u,
          simplexIntegral m (fun s ↦ f (Fin.snoc s (u - v)) + g (Fin.snoc s (u - v))) v =
            simplexIntegral m (fun s ↦ f (Fin.snoc s (u - v))) v +
              simplexIntegral m (fun s ↦ g (Fin.snoc s (u - v))) v := by
        intro v hv
        rw [Set.uIcc_of_le hu] at hv
        have hsnoc : Continuous (fun s : Fin (m + 1) → ℝ ↦
            Fin.snoc (α := fun _ ↦ ℝ) s (u - v)) :=
          continuous_snoc continuous_id continuous_const
        exact simplexIntegral_add hv.1
          (hf.comp hsnoc.continuousOn fun s hs ↦ simplexSet_snoc hv.2 hs)
          (hg.comp hsnoc.continuousOn fun s hs ↦ simplexSet_snoc hv.2 hs)
      rw [intervalIntegral.integral_congr hcongr,
        intervalIntegral.integral_add
          ((continuousOn_simplexIntegral_snoc hf).intervalIntegrable_of_Icc hu)
          ((continuousOn_simplexIntegral_snoc hg).intervalIntegrable_of_Icc hu)]

theorem simplexIntegral_sub {m : ℕ} {u : ℝ} (hu : 0 ≤ u) {f g : (Fin (m + 1) → ℝ) → ℂ}
    (hf : ContinuousOn f (simplexSet m u)) (hg : ContinuousOn g (simplexSet m u)) :
    simplexIntegral m (fun s ↦ f s - g s) u = simplexIntegral m f u - simplexIntegral m g u := by
  have hg' : ContinuousOn (fun s ↦ (-1 : ℂ) * g s) (simplexSet m u) :=
    (continuousOn_const (c := (-1 : ℂ))).mul hg
  have h1 := simplexIntegral_add hu hf hg'
  rw [simplexIntegral_const_mul] at h1
  simpa [sub_eq_add_neg] using h1

theorem simplexIntegral_finset_sum {ι : Type*} (t : Finset ι) {m : ℕ} {u : ℝ} (hu : 0 ≤ u)
    {f : ι → (Fin (m + 1) → ℝ) → ℂ}
    (hf : ∀ i ∈ t, ContinuousOn (f i) (simplexSet m u)) :
    simplexIntegral m (fun s ↦ ∑ i ∈ t, f i s) u = ∑ i ∈ t, simplexIntegral m (f i) u := by
  classical
  induction t using Finset.induction with
  | empty => simp [simplexIntegral_zero]
  | insert a t ha ih =>
      simp only [Finset.sum_insert ha]
      rw [simplexIntegral_add hu (hf a (Finset.mem_insert_self a t))
        (continuousOn_finsetSum t fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

theorem simplexIntegral_scale :
    ∀ {m : ℕ} {c u : ℝ} (_ : 0 ≤ c) (_ : 0 ≤ u) {f : (Fin (m + 1) → ℝ) → ℂ},
      simplexIntegral m f (c * u) = (c : ℂ) ^ m * simplexIntegral m (fun s ↦ f (c • s)) u
  | 0, c, u, _, _, f => by
      simp only [simplexIntegral_zero_dim, pow_zero, one_mul]
      rfl
  | m + 1, c, u, hc, hu, f => by
      by_cases hc0 : c = 0
      · subst hc0; simp [simplexIntegral_succ]
      · simp only [simplexIntegral_succ]
        have hch := intervalIntegral.integral_comp_mul_left
          (f := fun v ↦ simplexIntegral m (fun s ↦ f (Fin.snoc s (c * u - v))) v)
          (a := 0) (b := u) (c := c) hc0
        rw [mul_zero, Complex.real_smul] at hch
        have h1 : (∫ v in (0 : ℝ)..(c * u),
            simplexIntegral m (fun s ↦ f (Fin.snoc s (c * u - v))) v) =
            (c : ℂ) * ∫ w in (0 : ℝ)..u,
              simplexIntegral m (fun s ↦ f (Fin.snoc s (c * u - c * w))) (c * w) := by
          rw [hch, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hc0,
            Complex.ofReal_one, one_mul]
        rw [h1, pow_succ', mul_assoc]
        congr 1
        have hcongr : ∀ w ∈ Set.uIcc (0 : ℝ) u,
            simplexIntegral m (fun s ↦ f (Fin.snoc s (c * u - c * w))) (c * w) =
              (c : ℂ) ^ m * simplexIntegral m (fun s ↦ f (c • Fin.snoc s (u - w))) w := by
          intro w hw
          rw [Set.uIcc_of_le hu] at hw
          rw [simplexIntegral_scale (m := m) hc hw.1]
          congr 2; ext s; congr 1; ext i
          cases i using Fin.lastCases with
          | last => simp [mul_sub]
          | cast j => simp
        rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]

/-- Norm bound `‖simplexIntegral m f u‖ ≤ u^m / m! * M` for `‖f‖ ≤ M` on `simplexSet m u`. -/
theorem norm_simplexIntegral_le :
    ∀ {m : ℕ} {u M : ℝ} (_ : 0 ≤ u) (_ : 0 ≤ M) {f : (Fin (m + 1) → ℝ) → ℂ}
      (_ : ContinuousOn f (simplexSet m u)) (_ : ∀ s ∈ simplexSet m u, ‖f s‖ ≤ M),
      ‖simplexIntegral m f u‖ ≤ u ^ m / (m.factorial : ℝ) * M
  | 0, u, _, hu, _, _, _, hM => by
      simpa using hM (fun _ ↦ u) ⟨fun _ ↦ hu, by simp⟩
  | m + 1, u, M, hu, hM0, f, hf, hM => by
      rw [simplexIntegral_succ]
      have hcont_g : ContinuousOn (fun v ↦ v ^ m / (m.factorial : ℝ) * M) (Set.Icc 0 u) :=
        (((continuous_pow m).div_const _).mul_const _).continuousOn
      have hle_int := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hu
        (f := fun v ↦ simplexIntegral m (fun s ↦ f (Fin.snoc s (u - v))) v)
        (g := fun v ↦ v ^ m / (m.factorial : ℝ) * M)
        (Filter.Eventually.of_forall fun v hv ↦ by
          have hsnoc : Continuous (fun s : Fin (m + 1) → ℝ ↦
              Fin.snoc (α := fun _ ↦ ℝ) s (u - v)) :=
            continuous_snoc continuous_id continuous_const
          exact norm_simplexIntegral_le (m := m) hv.1.le hM0
            (hf.comp hsnoc.continuousOn fun s hs ↦ simplexSet_snoc hv.2 hs)
            fun s hs ↦ hM _ (simplexSet_snoc hv.2 hs))
        (hcont_g.intervalIntegrable_of_Icc (μ := volume) hu)
      refine hle_int.trans_eq ?_
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_div, integral_pow,
        zero_pow (Nat.succ_ne_zero m), sub_zero]
      have hfac : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hmf : (m.factorial : ℝ) ≠ 0 := by positivity
      rw [hfac]
      push_cast at hm1 ⊢
      field_simp

/-! ### 4. Exact Connes–Moscovici Monomial Integral -/

/-- Partial sum `s_0 + ⋯ + s_j` of the first `j + 1` simplex coordinates (`j : Fin m`). -/
def simplexPartialSum {m : ℕ} (s : Fin (m + 1) → ℝ) (j : Fin m) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ i.1 ≤ j.1), s i

theorem simplexPartialSum_def {m : ℕ} (s : Fin (m + 1) → ℝ) (j : Fin m) :
    simplexPartialSum s j =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ i.1 ≤ j.1), s i := by
  rw [simplexPartialSum]

private lemma simplexPartialSum_snoc_castSucc {m : ℕ} (s : Fin (m + 1) → ℝ) (c : ℝ) (j : Fin m) :
    simplexPartialSum (Fin.snoc s c) j.castSucc = simplexPartialSum s j := by
  simp only [simplexPartialSum, Fin.val_castSucc]
  rw [Finset.sum_filter, Fin.sum_univ_castSucc]
  simp [← Finset.sum_filter]

private lemma simplexPartialSum_snoc_last {m : ℕ} {v : ℝ} {s : Fin (m + 1) → ℝ}
    (hs : s ∈ simplexSet m v) (c : ℝ) :
    simplexPartialSum (Fin.snoc s c) (Fin.last m) = v := by
  simp only [simplexPartialSum, Fin.val_last]
  rw [Finset.sum_filter, Fin.sum_univ_castSucc]
  have hlast : ¬ (Fin.last (m + 1) : Fin (m + 2)).1 ≤ m := by simp
  simp only [hlast, ↓reduceIte, add_zero, Fin.val_castSucc, Fin.snoc_castSucc]
  calc ∑ x : Fin (m + 1), (if x.1 ≤ m then s x else 0)
      = ∑ x : Fin (m + 1), s x := Finset.sum_congr rfl fun x _ ↦ by simp [Nat.le_of_lt_succ x.2]
    _ = v := hs.2

/-- Exact evaluation of the Connes–Moscovici monomial over `simplexSet m u`:
`∫_{Δ_m(u)} ∏_{j=0}^{m-1} (s_0 + ⋯ + s_j)^{k_j} = u^{m + |k|} ∏_j ((∑_{i ≤ j} k_i) + j + 1)⁻¹`. -/
theorem simplexIntegral_cmMonomial :
    ∀ {m : ℕ} (k : Fin m → ℕ) {u : ℝ} (_ : 0 ≤ u),
      simplexIntegral m (fun s ↦ ∏ j : Fin m, (simplexPartialSum s j : ℂ) ^ (k j)) u =
        (u : ℂ) ^ (m + ∑ j : Fin m, k j) *
          ∏ j : Fin m, ((∑ i ∈ Finset.univ.filter (· ≤ j), k i) + j.1 + 1 : ℂ)⁻¹
  | 0, _, _, _ => by simp
  | m + 1, k, u, hu => by
      rw [simplexIntegral_succ]
      let k' : Fin m → ℕ := fun j ↦ k j.castSucc
      have hcongr : ∀ v ∈ Set.uIcc (0 : ℝ) u,
          simplexIntegral m (fun s ↦ ∏ j : Fin (m + 1),
            (simplexPartialSum (Fin.snoc s (u - v)) j : ℂ) ^ (k j)) v =
            (∏ j : Fin m, ((∑ i ∈ Finset.univ.filter (· ≤ j), k' i) + j.1 + 1 : ℂ)⁻¹) *
              (v : ℂ) ^ (m + ∑ j : Fin (m + 1), k j) := by
        intro v hv
        rw [Set.uIcc_of_le hu] at hv
        have hinner : simplexIntegral m (fun s ↦ ∏ j : Fin (m + 1),
              (simplexPartialSum (Fin.snoc s (u - v)) j : ℂ) ^ (k j)) v =
            simplexIntegral m (fun s ↦ (v : ℂ) ^ (k (Fin.last m)) *
              ∏ j : Fin m, (simplexPartialSum s j : ℂ) ^ (k' j)) v := by
          refine simplexIntegral_congr hv.1 fun s hs ↦ ?_
          rw [Fin.prod_univ_castSucc, mul_comm]
          congr 1
          · rw [simplexPartialSum_snoc_last hs]
          · refine Finset.prod_congr rfl fun j _ ↦ ?_
            rw [simplexPartialSum_snoc_castSucc]
        rw [hinner, simplexIntegral_const_mul, simplexIntegral_cmMonomial k' hv.1]
        have hsum : ∑ j : Fin (m + 1), k j = (∑ j : Fin m, k' j) + k (Fin.last m) :=
          Fin.sum_univ_castSucc k
        rw [hsum, show m + ((∑ j : Fin m, k' j) + k (Fin.last m)) =
            k (Fin.last m) + (m + ∑ j : Fin m, k' j) by omega, pow_add]
        ring
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
      have hpow : (∫ v in (0 : ℝ)..u, (v : ℂ) ^ (m + ∑ j : Fin (m + 1), k j)) =
          (u : ℂ) ^ (m + 1 + ∑ j : Fin (m + 1), k j) /
            ((m + ∑ j : Fin (m + 1), k j + 1 : ℕ) : ℂ) := by
        have hreal := intervalIntegral.integral_ofReal (μ := volume)
          (f := fun v : ℝ ↦ v ^ (m + ∑ j : Fin (m + 1), k j)) (a := 0) (b := u)
        simp only [Complex.ofReal_pow] at hreal
        rw [hreal, integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero, Complex.ofReal_div,
          Complex.ofReal_pow]
        push_cast
        rw [show m + 1 + ∑ j : Fin (m + 1), k j = m + ∑ j : Fin (m + 1), k j + 1 by omega]
      rw [hpow, Fin.prod_univ_castSucc]
      have hfilt_cast : ∀ j : Fin m,
          ∑ i ∈ Finset.univ.filter (· ≤ j.castSucc), k i =
            ∑ i ∈ Finset.univ.filter (· ≤ j), k' i := by
        intro j
        rw [Finset.sum_filter, Fin.sum_univ_castSucc]
        have hnot : ¬ Fin.last m ≤ j.castSucc := by
          rw [Fin.le_iff_val_le_val]; simp
        simp only [hnot, ↓reduceIte, add_zero, Fin.castSucc_le_castSucc_iff]
        rw [Finset.sum_filter]
      have hfilt_last : ∑ i ∈ Finset.univ.filter (· ≤ Fin.last m), k i = ∑ i : Fin (m + 1), k i :=
        Finset.sum_congr (Finset.filter_true_of_mem fun i _ ↦ Fin.le_last i) fun _ _ ↦ rfl
      have hprod_eq : (∏ j : Fin m, ((∑ i ∈ Finset.univ.filter (· ≤ j.castSucc), k i) +
          j.castSucc.1 + 1 : ℂ)⁻¹) =
          ∏ j : Fin m, ((∑ i ∈ Finset.univ.filter (· ≤ j), k' i) + j.1 + 1 : ℂ)⁻¹ :=
        Finset.prod_congr rfl fun j _ ↦ by rw [hfilt_cast j]; simp
      rw [hprod_eq, hfilt_last, Fin.val_last, div_eq_mul_inv]
      push_cast; ring

/-! ### 5. Triangle Fubini, Left-Peeling, Cyclic Rotation, and Slot Splitting -/

/-- 2D triangle Fubini swap:
`∫_0^u ∫_0^v g(w, v - w) dw dv = ∫_0^u ∫_0^{u-w} g(w, t) dt dw`. -/
theorem intervalIntegral_swap_triangle {u : ℝ} (hu : 0 ≤ u) {g : ℝ × ℝ → ℂ}
    (hg : ContinuousOn g {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ u}) :
    (∫ v in (0 : ℝ)..u, ∫ w in (0 : ℝ)..v, g (w, v - w)) =
      ∫ w in (0 : ℝ)..u, ∫ t in (0 : ℝ)..(u - w), g (w, t) := by
  let T : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ u}
  have hT_cpt : IsCompact T := by
    have hcl : IsClosed T :=
      (isClosed_le continuous_const continuous_fst).inter
        ((isClosed_le continuous_const continuous_snd).inter
          (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
    refine ((isCompact_Icc (a := (0 : ℝ)) (b := u)).prod
      (isCompact_Icc (a := (0 : ℝ)) (b := u))).of_isClosed_subset
      hcl fun p hp ↦ ⟨⟨hp.1, by linarith [hp.2.1, hp.2.2]⟩, ⟨hp.2.1, by linarith [hp.1, hp.2.2]⟩⟩
  obtain ⟨M, hM⟩ := hT_cpt.exists_bound_of_continuousOn hg
  let A : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ u}
  have hA_cl : IsClosed A :=
    (isClosed_le continuous_const continuous_snd).inter
      ((isClosed_le continuous_snd continuous_fst).inter
        (isClosed_le continuous_fst continuous_const))
  let F : ℝ → ℝ → ℂ := fun v w ↦ A.indicator (fun p ↦ g (p.2, p.1 - p.2)) (v, w)
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 u)
  have hF_meas : AEStronglyMeasurable (Function.uncurry F) (μ.prod μ) := by
    have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ g (p.2, p.1 - p.2)) A :=
      hg.comp (continuous_snd.prodMk (continuous_fst.sub continuous_snd)).continuousOn
        fun p hp ↦ ⟨hp.1, by linarith [hp.2.1], by linarith [hp.2.2]⟩
    exact (aestronglyMeasurable_indicator_iff hA_cl.measurableSet).mpr
      (hcont.aestronglyMeasurable hA_cl.measurableSet)
  have hF_int : Integrable (Function.uncurry F) (μ.prod μ) := by
    refine Integrable.of_bound hF_meas (max M 0) (Filter.Eventually.of_forall fun p ↦ ?_)
    by_cases hp : p ∈ A
    · simp only [Function.uncurry, F, Set.indicator_of_mem hp]
      exact (hM _ ⟨hp.1, by linarith [hp.2.1], by linarith [hp.2.2]⟩).trans (le_max_left M 0)
    · simp [Function.uncurry, F, Set.indicator_of_notMem hp]
  have hswap := MeasureTheory.integral_integral_swap (μ := μ) (ν := μ) hF_int
  have hlhs : (∫ v in (0 : ℝ)..u, ∫ w in (0 : ℝ)..v, g (w, v - w)) =
      ∫ v, ∫ w, F v w ∂μ ∂μ := by
    rw [intervalIntegral.integral_of_le hu]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun v hv ↦ ?_
    rw [intervalIntegral.integral_of_le hv.1.le,
      show Set.Ioc 0 v = Set.Ioc 0 u ∩ Set.Ioc 0 v from
        (Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_right hv.2)).symm,
      ← MeasureTheory.setIntegral_indicator measurableSet_Ioc]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun w hw ↦ ?_
    by_cases hwv : w ≤ v
    · have hmA : (v, w) ∈ A := ⟨hw.1.le, hwv, hv.2⟩
      have hmv : w ∈ Set.Ioc 0 v := ⟨hw.1, hwv⟩
      simp [F, hmA, hmv]
    · have hmA : (v, w) ∉ A := fun h ↦ hwv h.2.1
      have hmv : w ∉ Set.Ioc 0 v := fun h ↦ hwv h.2
      simp [F, hmA, hmv]
  have hrhs : (∫ w in (0 : ℝ)..u, ∫ t in (0 : ℝ)..(u - w), g (w, t)) =
      ∫ w, ∫ v, F v w ∂μ ∂μ := by
    rw [intervalIntegral.integral_of_le hu]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun w hw ↦ ?_
    have hch : (∫ t in (0 : ℝ)..(u - w), g (w, t)) = ∫ v in w..u, g (w, v - w) := by
      simpa using (intervalIntegral.integral_comp_sub_right
        (fun t ↦ g (w, t)) w (a := w) (b := u)).symm
    rw [hch, intervalIntegral.integral_of_le hw.2]
    have hIoc_eq : ∫ v in Set.Ioc w u, g (w, v - w) =
        ∫ v in Set.Ioc 0 u, (Set.Ioc w u).indicator (fun v ↦ g (w, v - w)) v := by
      rw [MeasureTheory.setIntegral_indicator measurableSet_Ioc,
        Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_left hw.1.le)]
    rw [hIoc_eq]
    refine MeasureTheory.setIntegral_congr_ae measurableSet_Ioc ?_
    have hne : ∀ᵐ v ∂volume, v ≠ w := by
      rw [ae_iff]
      simp
    filter_upwards [hne] with v hvw hv
    by_cases hwv : w < v
    · have hmA : (v, w) ∈ A := ⟨hw.1.le, hwv.le, hv.2⟩
      have hmv : v ∈ Set.Ioc w u := ⟨hwv, hv.2⟩
      simp [F, hmA, hmv]
    · have hlt : v < w := lt_of_le_of_ne (not_lt.mp hwv) hvw
      have hmA : (v, w) ∉ A := fun h ↦ not_lt.mpr h.2.1 hlt
      have hmv : v ∉ Set.Ioc w u := fun h ↦ hwv h.1
      simp [F, hmA, hmv]
  rw [hlhs, hrhs, hswap]

/-- Fubini swap between `simplexIntegral` and a 1D `intervalIntegral`. -/
theorem simplexIntegral_intervalIntegral_swap :
    ∀ {m : ℕ} {u a b : ℝ} (_ : 0 ≤ u) {F : ℝ → (Fin (m + 1) → ℝ) → ℂ}
      (_ : ContinuousOn (fun p : ℝ × (Fin (m + 1) → ℝ) ↦ F p.1 p.2)
        (Set.uIcc a b ×ˢ simplexSet m u)),
      simplexIntegral m (fun s ↦ ∫ x in a..b, F x s) u =
        ∫ x in a..b, simplexIntegral m (F x) u
  | 0, _, _, _, _, _, _ => rfl
  | m + 1, u, a, b, hu, F, hF => by
      suffices hle : ∀ {a' b' : ℝ}, a' ≤ b' →
          ContinuousOn (fun p : ℝ × (Fin (m + 2) → ℝ) ↦ F p.1 p.2)
            (Set.Icc a' b' ×ˢ simplexSet (m + 1) u) →
          simplexIntegral (m + 1) (fun s ↦ ∫ x in a'..b', F x s) u =
            ∫ x in a'..b', simplexIntegral (m + 1) (F x) u by
        rcases le_total a b with hab | hba
        · rw [Set.uIcc_of_le hab] at hF; exact hle hab hF
        · rw [Set.uIcc_of_ge hba] at hF
          have h1 := hle hba hF
          simp only [intervalIntegral.integral_symm b a]
          have hneg : (fun s ↦ -(∫ x in b..a, F x s)) = fun s ↦ (-1 : ℂ) * ∫ x in b..a, F x s := by
            ext s; ring
          rw [hneg, simplexIntegral_const_mul, h1]; ring
      intro a' b' hab hF'
      simp only [simplexIntegral_succ]
      have hinner : ∀ v ∈ Set.uIcc (0 : ℝ) u,
          simplexIntegral m (fun s ↦ ∫ x in a'..b', F x (Fin.snoc s (u - v))) v =
            ∫ x in a'..b', simplexIntegral m (fun s ↦ F x (Fin.snoc s (u - v))) v := by
        intro v hv
        rw [Set.uIcc_of_le hu] at hv
        have hsnoc : Continuous (fun p : ℝ × (Fin (m + 1) → ℝ) ↦
            (p.1, Fin.snoc (α := fun _ ↦ ℝ) p.2 (u - v))) :=
          continuous_fst.prodMk (continuous_snoc continuous_snd continuous_const)
        refine simplexIntegral_intervalIntegral_swap (m := m) hv.1 ?_
        rw [Set.uIcc_of_le hab]
        exact hF'.comp hsnoc.continuousOn fun p hp ↦ ⟨hp.1, simplexSet_snoc hv.2 hp.2⟩
      rw [intervalIntegral.integral_congr hinner]
      let G : ℝ → ℝ → ℂ := fun v x ↦ simplexIntegral m (fun s ↦ F x (Fin.snoc s (u - v))) v
      have hG_cont : ContinuousOn (Function.uncurry G) (Set.Icc 0 u ×ˢ Set.Icc a' b') := by
        let S : Set (ℝ × ℝ) := Set.Icc a' b' ×ˢ Set.Icc 0 u
        have hsnoc : Continuous (fun q : (ℝ × ℝ) × (Fin (m + 1) → ℝ) ↦
            (q.1.1, Fin.snoc (α := fun _ ↦ ℝ) q.2 (u - q.1.2))) :=
          (continuous_fst.comp continuous_fst).prodMk (continuous_snoc continuous_snd
            (continuous_const.sub (continuous_snd.comp continuous_fst)))
        have hF2 : ContinuousOn (fun q : (ℝ × ℝ) × (Fin (m + 1) → ℝ) ↦
            F q.1.1 (Fin.snoc (α := fun _ ↦ ℝ) q.2 (u - q.1.2)))
            {q | q.1 ∈ S ∧ q.2 ∈ simplexSet m q.1.2} :=
          hF'.comp hsnoc.continuousOn fun q hq ↦ ⟨hq.1.1, simplexSet_snoc hq.1.2.2 hq.2⟩
        have hcont := continuousOn_simplexIntegral (m := m) (S := S)
          (F := fun p s ↦ F p.1 (Fin.snoc (α := fun _ ↦ ℝ) s (u - p.2))) (fun p hp ↦ hp.2.1) hF2
        exact hcont.comp continuous_swap.continuousOn fun p hp ↦ ⟨hp.2, hp.1⟩
      obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hG_cont
      let μ1 : Measure ℝ := volume.restrict (Set.Ioc 0 u)
      let μ2 : Measure ℝ := volume.restrict (Set.Ioc a' b')
      have hprod : μ1.prod μ2 = (volume.prod volume).restrict (Set.Ioc 0 u ×ˢ Set.Ioc a' b') :=
        Measure.prod_restrict (Set.Ioc 0 u) (Set.Ioc a' b')
      have hG_int : Integrable (Function.uncurry G) (μ1.prod μ2) := by
        have hmeas : AEStronglyMeasurable (Function.uncurry G) (μ1.prod μ2) := by
          have h1 : ContinuousOn (Function.uncurry G) (Set.Ioc 0 u ×ˢ Set.Ioc a' b') :=
            hG_cont.mono (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
          rw [hprod]
          exact h1.aestronglyMeasurable (measurableSet_Ioc.prod measurableSet_Ioc)
        refine Integrable.of_bound hmeas (max M 0) ?_
        rw [hprod]
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
        exact (hM p ⟨Set.Ioc_subset_Icc_self hp.1, Set.Ioc_subset_Icc_self hp.2⟩).trans
          (le_max_left M 0)
      rw [intervalIntegral.integral_of_le hu, intervalIntegral.integral_of_le hab]
      have h1 : (∫ v in Set.Ioc 0 u, ∫ x in a'..b', G v x) =
          ∫ v, ∫ x, G v x ∂μ2 ∂μ1 :=
        MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun v _ ↦
          intervalIntegral.integral_of_le hab
      have h2 : (∫ x in Set.Ioc a' b', ∫ v in (0 : ℝ)..u, G v x) =
          ∫ x, ∫ v, G v x ∂μ1 ∂μ2 :=
        MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun x _ ↦
          intervalIntegral.integral_of_le hu
      rw [h1, h2, MeasureTheory.integral_integral_swap hG_int]

/-- Left-peeling formula: `simplexIntegral (m + 1) f u` peels off the first coordinate `w`. -/
theorem simplexIntegral_succ_left :
    ∀ {m : ℕ} {u : ℝ} (_ : 0 ≤ u) {f : (Fin (m + 2) → ℝ) → ℂ}
      (_ : ContinuousOn f (simplexSet (m + 1) u)),
      simplexIntegral (m + 1) f u =
        ∫ w in (0 : ℝ)..u, simplexIntegral m (fun s ↦ f (Fin.cons w s)) (u - w)
  | 0, u, _, f, _ => by
      simp only [simplexIntegral_succ, simplexIntegral_zero_dim]
      refine intervalIntegral.integral_congr fun w _ ↦ ?_
      congr 1; ext i
      cases i using Fin.cases with
      | zero => simp
      | succ j =>
          have hj : j = 0 := Subsingleton.elim j 0
          subst hj
          rw [Fin.cons_succ, show (0 : Fin 1).succ = Fin.last 1 from rfl, Fin.snoc_last]
  | m + 1, u, hu, f, hf => by
      rw [simplexIntegral_succ]
      have hstep : ∀ v ∈ Set.uIcc (0 : ℝ) u,
          simplexIntegral (m + 1) (fun s ↦ f (Fin.snoc s (u - v))) v =
            ∫ w in (0 : ℝ)..v, simplexIntegral m
              (fun s' ↦ f (Fin.snoc (Fin.cons w s') (u - v))) (v - w) := by
        intro v hv
        rw [Set.uIcc_of_le hu] at hv
        have hsnoc : Continuous (fun s : Fin (m + 2) → ℝ ↦
            Fin.snoc (α := fun _ ↦ ℝ) s (u - v)) :=
          continuous_snoc continuous_id continuous_const
        exact simplexIntegral_succ_left (m := m) hv.1
          (hf.comp hsnoc.continuousOn fun s hs ↦ simplexSet_snoc hv.2 hs)
      rw [intervalIntegral.integral_congr hstep]
      let g : ℝ × ℝ → ℂ := fun p ↦
        simplexIntegral m (fun s' ↦ f (Fin.snoc (Fin.cons p.1 s') (u - (p.1 + p.2)))) p.2
      have hgf : ∀ v ∈ Set.uIcc (0 : ℝ) u,
          (∫ w in (0 : ℝ)..v, simplexIntegral m
            (fun s' ↦ f (Fin.snoc (Fin.cons w s') (u - v))) (v - w)) =
            ∫ w in (0 : ℝ)..v, g (w, v - w) := fun v _ ↦
        intervalIntegral.integral_congr fun w _ ↦ by simp [g]
      rw [intervalIntegral.integral_congr hgf]
      have hg_cont : ContinuousOn g {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ u} := by
        let S : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ u}
        have hmap : Continuous (fun q : (ℝ × ℝ) × (Fin (m + 1) → ℝ) ↦
            Fin.snoc (α := fun _ ↦ ℝ) (Fin.cons (α := fun _ ↦ ℝ) q.1.1 q.2)
              (u - (q.1.1 + q.1.2))) :=
          continuous_snoc (continuous_cons (continuous_fst.comp continuous_fst) continuous_snd)
            (continuous_const.sub
              ((continuous_fst.comp continuous_fst).add (continuous_snd.comp continuous_fst)))
        have hF : ContinuousOn (fun q : (ℝ × ℝ) × (Fin (m + 1) → ℝ) ↦
            f (Fin.snoc (α := fun _ ↦ ℝ) (Fin.cons (α := fun _ ↦ ℝ) q.1.1 q.2)
              (u - (q.1.1 + q.1.2))))
            {q | q.1 ∈ S ∧ q.2 ∈ simplexSet m q.1.2} := by
          refine hf.comp hmap.continuousOn fun q hq ↦ ?_
          have hcons : Fin.cons q.1.1 q.2 ∈ simplexSet (m + 1) (q.1.1 + q.1.2) :=
            simplexSet_cons hq.1.1 (by simpa using hq.2)
          exact simplexSet_snoc hq.1.2.2 hcons
        exact continuousOn_simplexIntegral (m := m) (S := S)
          (F := fun p s' ↦ f (Fin.snoc (α := fun _ ↦ ℝ) (Fin.cons (α := fun _ ↦ ℝ) p.1 s')
            (u - (p.1 + p.2)))) (fun p hp ↦ hp.2.1) hF
      rw [intervalIntegral_swap_triangle hu hg_cont]
      refine intervalIntegral.integral_congr fun w _ ↦ ?_
      rw [simplexIntegral_succ]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      dsimp only [g]
      congr 1; funext s'; congr 1; ext i
      cases i using Fin.lastCases with
      | last => simp; ring
      | cast j =>
          cases j using Fin.cases with
          | zero => simp
          | succ k =>
              rw [Fin.snoc_castSucc, Fin.cons_succ,
                show k.succ.castSucc = k.castSucc.succ from Fin.ext rfl,
                Fin.cons_succ, Fin.snoc_castSucc]

/-- Cyclic rotation invariance of `simplexIntegral`. -/
theorem simplexIntegral_comp_finRotate {m : ℕ} {u : ℝ} (hu : 0 ≤ u)
    {f : (Fin (m + 1) → ℝ) → ℂ} (hf : ContinuousOn f (simplexSet m u)) :
    simplexIntegral m (fun s ↦ f (s ∘ finRotate (m + 1))) u = simplexIntegral m f u := by
  cases m with
  | zero =>
      simp only [simplexIntegral_zero_dim]
      rfl
  | succ m =>
      have hf_rot : ContinuousOn (fun s ↦ f (s ∘ finRotate (m + 2))) (simplexSet (m + 1) u) := by
        have hc : Continuous (fun s : Fin (m + 2) → ℝ ↦ s ∘ finRotate (m + 2)) :=
          continuous_pi fun i ↦ continuous_apply (finRotate (m + 2) i)
        exact hf.comp hc.continuousOn fun s hs ↦ (simplexSet_comp_equiv _).mpr hs
      rw [simplexIntegral_succ_left hu hf_rot, simplexIntegral_succ]
      have hcongr : ∀ w ∈ Set.uIcc (0 : ℝ) u,
          simplexIntegral m (fun s' ↦ f ((Fin.cons w s') ∘ finRotate (m + 2))) (u - w) =
            simplexIntegral m (fun s' ↦ f (Fin.snoc s' w)) (u - w) := by
        intro w _
        congr 1; funext s'; congr 1; ext i
        cases i using Fin.lastCases with
        | last => simp [Function.comp_apply]
        | cast j => simp [Function.comp_apply]
      rw [intervalIntegral.integral_congr hcongr]
      have hsub := intervalIntegral.integral_comp_sub_left
        (fun v ↦ simplexIntegral m (fun s' ↦ f (Fin.snoc s' (u - v))) v) u (a := 0) (b := u)
      simpa using hsub

theorem simplexIntegral_comp_finRotate_pow {m : ℕ} {u : ℝ} (hu : 0 ≤ u) (k : ℕ)
    {f : (Fin (m + 1) → ℝ) → ℂ} (hf : ContinuousOn f (simplexSet m u)) :
    simplexIntegral m (fun s ↦ f (s ∘ ⇑((finRotate (m + 1)) ^ k))) u = simplexIntegral m f u := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hrot : ∀ s : Fin (m + 1) → ℝ,
          s ∘ ⇑((finRotate (m + 1)) ^ (k + 1)) =
            (s ∘ finRotate (m + 1)) ∘ ⇑((finRotate (m + 1)) ^ k) := fun s ↦ by
        ext i; simp [pow_succ']
      simp_rw [hrot]
      have hf' : ContinuousOn (fun s ↦ f (s ∘ ⇑((finRotate (m + 1)) ^ k))) (simplexSet m u) :=
        hf.comp (continuous_pi fun i ↦ continuous_apply _).continuousOn
          fun s hs ↦ (simplexSet_comp_equiv _).mpr hs
      rw [simplexIntegral_comp_finRotate hu hf', ih]

theorem simplexIntegral_comp_finRotate_symm {m : ℕ} {u : ℝ} (hu : 0 ≤ u)
    {f : (Fin (m + 1) → ℝ) → ℂ} (hf : ContinuousOn f (simplexSet m u)) :
    simplexIntegral m (fun s ↦ f (s ∘ (finRotate (m + 1)).symm)) u = simplexIntegral m f u := by
  have hf' : ContinuousOn (fun s ↦ f (s ∘ (finRotate (m + 1)).symm)) (simplexSet m u) :=
    hf.comp (continuous_pi fun i ↦ continuous_apply _).continuousOn
      fun s hs ↦ (simplexSet_comp_equiv _).mpr hs
  have h1 := simplexIntegral_comp_finRotate hu hf'
  have hcomp : (fun s : Fin (m + 1) → ℝ ↦ f ((s ∘ finRotate (m + 1)) ∘ (finRotate (m + 1)).symm)) =
      f := by
    ext s; congr 1; ext i; simp
  rw [hcomp] at h1
  exact h1.symm

/-- Split the last coordinate `σ (Fin.last m)` into `(w, σ (Fin.last m) - w)`. -/
def simplexSplitLast {m : ℕ} (σ : Fin (m + 1) → ℝ) (w : ℝ) : Fin (m + 2) → ℝ :=
  Fin.snoc (Fin.snoc (fun i : Fin m ↦ σ i.castSucc) w) (σ (Fin.last m) - w)

@[simp] theorem simplexSplitLast_last {m : ℕ} (σ : Fin (m + 1) → ℝ) (w : ℝ) :
    simplexSplitLast σ w (Fin.last (m + 1)) = σ (Fin.last m) - w := by
  simp [simplexSplitLast]

@[simp] theorem simplexSplitLast_castSucc_last {m : ℕ} (σ : Fin (m + 1) → ℝ) (w : ℝ) :
    simplexSplitLast σ w (Fin.last m).castSucc = w := by
  simp [simplexSplitLast]

@[simp] theorem simplexSplitLast_castSucc_castSucc {m : ℕ} (σ : Fin (m + 1) → ℝ) (w : ℝ)
    (i : Fin m) :
    simplexSplitLast σ w i.castSucc.castSucc = σ i.castSucc := by
  simp [simplexSplitLast]

theorem continuous_simplexSplitLast {m : ℕ} (σ : Fin (m + 1) → ℝ) :
    Continuous (simplexSplitLast σ) :=
  continuous_snoc (continuous_snoc continuous_const continuous_id)
    (continuous_const.sub continuous_id)

theorem simplexSplitLast_mem {m : ℕ} {u w : ℝ} {σ : Fin (m + 1) → ℝ}
    (hσ : σ ∈ simplexSet m u) (hw0 : 0 ≤ w) (hw : w ≤ σ (Fin.last m)) :
    simplexSplitLast σ w ∈ simplexSet (m + 1) u := by
  refine ⟨fun i ↦ ?_, ?_⟩
  · cases i using Fin.lastCases with
    | last => simpa [simplexSplitLast] using sub_nonneg.mpr hw
    | cast j =>
        cases j using Fin.lastCases with
        | last => simpa [simplexSplitLast] using hw0
        | cast k => simpa [simplexSplitLast] using hσ.1 k.castSucc
  · rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [simplexSplitLast, Fin.snoc_last, Fin.snoc_castSucc]
    have hsum := hσ.2
    rw [Fin.sum_univ_castSucc] at hsum
    linarith

/-- Slot-splitting identity at the last coordinate of `simplexIntegral (m + 1)`. -/
theorem simplexIntegral_split_last {m : ℕ} {u : ℝ} (hu : 0 ≤ u)
    {F : (Fin (m + 2) → ℝ) → ℂ} (hF : ContinuousOn F (simplexSet (m + 1) u)) :
    simplexIntegral (m + 1) F u =
      simplexIntegral m (fun σ ↦ ∫ w in (0 : ℝ)..(σ (Fin.last m)),
        F (simplexSplitLast σ w)) u := by
  cases m with
  | zero =>
      simp only [simplexIntegral_succ, simplexIntegral_zero_dim]
      refine intervalIntegral.integral_congr fun w _ ↦ ?_
      refine congrArg F (funext fun i ↦ ?_)
      cases i using Fin.lastCases with
      | last =>
          rw [Fin.snoc_last, simplexSplitLast, Fin.snoc_last]
      | cast j =>
          have hj : j = 0 := Subsingleton.elim j 0
          subst hj
          rw [Fin.snoc_castSucc, simplexSplitLast, Fin.snoc_castSucc,
            show (0 : Fin 1) = Fin.last 0 from rfl, Fin.snoc_last]
  | succ m =>
      rw [simplexIntegral_succ]
      have hinner : ∀ r ∈ Set.uIcc (0 : ℝ) u,
          simplexIntegral (m + 1) (fun s ↦ F (Fin.snoc s (u - r))) r =
            ∫ v in (0 : ℝ)..r, simplexIntegral m
              (fun σ' ↦ F (Fin.snoc (Fin.snoc σ' (r - v)) (u - r))) v := fun _ _ ↦ rfl
      rw [intervalIntegral.integral_congr hinner]
      let g : ℝ × ℝ → ℂ := fun p ↦
        simplexIntegral m (fun σ' ↦ F (Fin.snoc (Fin.snoc σ' p.2) (u - (p.1 + p.2)))) p.1
      have hg_eq : ∀ r ∈ Set.uIcc (0 : ℝ) u,
          (∫ v in (0 : ℝ)..r, simplexIntegral m
            (fun σ' ↦ F (Fin.snoc (Fin.snoc σ' (r - v)) (u - r))) v) =
            ∫ v in (0 : ℝ)..r, g (v, r - v) := fun r _ ↦
        intervalIntegral.integral_congr fun v _ ↦ by simp [g]
      rw [intervalIntegral.integral_congr hg_eq]
      have hg_cont : ContinuousOn g {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ u} := by
        let S : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ u}
        have hmap : Continuous (fun q : (ℝ × ℝ) × (Fin (m + 1) → ℝ) ↦
            Fin.snoc (α := fun _ ↦ ℝ) (Fin.snoc (α := fun _ ↦ ℝ) q.2 q.1.2)
              (u - (q.1.1 + q.1.2))) :=
          continuous_snoc (continuous_snoc continuous_snd (continuous_snd.comp continuous_fst))
            (continuous_const.sub
              ((continuous_fst.comp continuous_fst).add (continuous_snd.comp continuous_fst)))
        have hF' : ContinuousOn (fun q : (ℝ × ℝ) × (Fin (m + 1) → ℝ) ↦
            F (Fin.snoc (α := fun _ ↦ ℝ) (Fin.snoc (α := fun _ ↦ ℝ) q.2 q.1.2)
              (u - (q.1.1 + q.1.2))))
            {q | q.1 ∈ S ∧ q.2 ∈ simplexSet m q.1.1} := by
          refine hF.comp hmap.continuousOn fun q hq ↦ ?_
          have h1 : Fin.snoc q.2 q.1.2 ∈ simplexSet (m + 1) (q.1.1 + q.1.2) := by
            simpa [add_sub_cancel_left] using simplexSet_snoc (u := q.1.1 + q.1.2)
              (by linarith [hq.1.2.1]) hq.2
          exact simplexSet_snoc hq.1.2.2 h1
        have hswap : ContinuousOn (fun p : ℝ × ℝ ↦ g (p.2, p.1))
            {p : ℝ × ℝ | 0 ≤ p.2 ∧ 0 ≤ p.1 ∧ p.2 + p.1 ≤ u} := by
          let S' : Set (ℝ × ℝ) := {p | 0 ≤ p.2 ∧ 0 ≤ p.1 ∧ p.2 + p.1 ≤ u}
          have hmap2 : Continuous (fun q : (ℝ × ℝ) × (Fin (m + 1) → ℝ) ↦
              ((q.1.2, q.1.1), q.2)) :=
            (continuous_swap.comp continuous_fst).prodMk continuous_snd
          exact continuousOn_simplexIntegral (m := m) (S := S')
            (F := fun p σ' ↦ F (Fin.snoc (α := fun _ ↦ ℝ) (Fin.snoc (α := fun _ ↦ ℝ) σ' p.1)
              (u - (p.2 + p.1)))) (fun p hp ↦ hp.1)
            (hF'.comp hmap2.continuousOn fun q hq ↦ ⟨⟨hq.1.1, hq.1.2.1, hq.1.2.2⟩, hq.2⟩)
        exact hswap.comp continuous_swap.continuousOn fun p hp ↦ ⟨hp.1, hp.2.1, hp.2.2⟩
      rw [intervalIntegral_swap_triangle hu hg_cont, simplexIntegral_succ]
      refine intervalIntegral.integral_congr fun v hv ↦ ?_
      rw [Set.uIcc_of_le hu] at hv
      have hG_cont : ContinuousOn (fun p : ℝ × (Fin (m + 1) → ℝ) ↦
          F (Fin.snoc (Fin.snoc p.2 p.1) (u - (v + p.1))))
          (Set.uIcc 0 (u - v) ×ˢ simplexSet m v) := by
        rw [Set.uIcc_of_le (sub_nonneg.mpr hv.2)]
        have hmap : Continuous (fun p : ℝ × (Fin (m + 1) → ℝ) ↦
            Fin.snoc (α := fun _ ↦ ℝ) (Fin.snoc (α := fun _ ↦ ℝ) p.2 p.1) (u - (v + p.1))) :=
          continuous_snoc (continuous_snoc continuous_snd continuous_fst)
            (continuous_const.sub (continuous_const.add continuous_fst))
        refine hF.comp hmap.continuousOn fun p hp ↦ ?_
        have h1 : Fin.snoc p.2 p.1 ∈ simplexSet (m + 1) (v + p.1) := by
          simpa [add_sub_cancel_left] using simplexSet_snoc (u := v + p.1)
            (by linarith [hp.1.1]) hp.2
        exact simplexSet_snoc (by linarith [hp.1.2]) h1
      rw [← simplexIntegral_intervalIntegral_swap hv.1 hG_cont]
      refine simplexIntegral_congr hv.1 fun σ' _ ↦ ?_
      simp only [Fin.snoc_last]
      refine intervalIntegral.integral_congr fun w _ ↦ ?_
      congr 1; ext i
      cases i using Fin.lastCases with
      | last => simp [simplexSplitLast]; ring
      | cast j =>
          cases j using Fin.lastCases with
          | last => simp [simplexSplitLast]
          | cast k => simp [simplexSplitLast]

/-- Fuse the last two coordinates `(s_m, s_{m+1})` into `s_m + s_{m+1}`. -/
def simplexFuseLast {m : ℕ} (s : Fin (m + 2) → ℝ) : Fin (m + 1) → ℝ :=
  Fin.snoc (fun i : Fin m ↦ s i.castSucc.castSucc) (s (Fin.last m).castSucc + s (Fin.last (m + 1)))

@[simp] theorem simplexFuseLast_last {m : ℕ} (s : Fin (m + 2) → ℝ) :
    simplexFuseLast s (Fin.last m) = s (Fin.last m).castSucc + s (Fin.last (m + 1)) := by
  simp [simplexFuseLast]

@[simp] theorem simplexFuseLast_castSucc {m : ℕ} (s : Fin (m + 2) → ℝ) (i : Fin m) :
    simplexFuseLast s i.castSucc = s i.castSucc.castSucc := by
  simp [simplexFuseLast]

theorem continuous_simplexFuseLast {m : ℕ} :
    Continuous (simplexFuseLast (m := m)) :=
  continuous_snoc (continuous_pi fun i ↦ continuous_apply i.castSucc.castSucc)
    ((continuous_apply (Fin.last m).castSucc).add (continuous_apply (Fin.last (m + 1))))

theorem simplexFuseLast_mem {m : ℕ} {u : ℝ} {s : Fin (m + 2) → ℝ}
    (hs : s ∈ simplexSet (m + 1) u) : simplexFuseLast s ∈ simplexSet m u := by
  refine ⟨fun i ↦ ?_, ?_⟩
  · cases i using Fin.lastCases with
    | last => simpa [simplexFuseLast] using add_nonneg (hs.1 _) (hs.1 _)
    | cast j => simpa [simplexFuseLast] using hs.1 j.castSucc.castSucc
  · rw [Fin.sum_univ_castSucc]
    simp only [simplexFuseLast, Fin.snoc_castSucc, Fin.snoc_last]
    have hsum := hs.2
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at hsum
    linarith

theorem simplexIntegral_fuse_last {m : ℕ} {u : ℝ} (hu : 0 ≤ u)
    {g : (Fin (m + 1) → ℝ) → ℂ} (hg : ContinuousOn g (simplexSet m u)) :
    simplexIntegral (m + 1) (fun s ↦ g (simplexFuseLast s)) u =
      simplexIntegral m (fun σ ↦ (σ (Fin.last m) : ℂ) * g σ) u := by
  have hcont : ContinuousOn (fun s ↦ g (simplexFuseLast s)) (simplexSet (m + 1) u) := by
    have hmap : Continuous (simplexFuseLast (m := m)) :=
      continuous_snoc (continuous_pi fun i ↦ continuous_apply i.castSucc.castSucc)
        ((continuous_apply (Fin.last m).castSucc).add (continuous_apply (Fin.last (m + 1))))
    exact hg.comp hmap.continuousOn fun s hs ↦ simplexFuseLast_mem hs
  rw [simplexIntegral_split_last hu hcont]
  refine simplexIntegral_congr hu fun σ _ ↦ ?_
  have hconst : ∀ w, simplexFuseLast (simplexSplitLast σ w) = σ := fun w ↦ by
    ext i
    cases i using Fin.lastCases with
    | last => simp [simplexFuseLast, simplexSplitLast]
    | cast j => simp [simplexFuseLast, simplexSplitLast]
  simp_rw [hconst]
  rw [intervalIntegral.integral_const, sub_zero, Complex.real_smul]

/-- Fuse the first and last coordinates `(s_0, s_{m+1})` into slot `0`. -/
def simplexFuseFirstLast {m : ℕ} (s : Fin (m + 2) → ℝ) : Fin (m + 1) → ℝ :=
  Fin.cons (s 0 + s (Fin.last (m + 1))) (fun i : Fin m ↦ s i.succ.castSucc)

theorem simplexFuseFirstLast_mem {m : ℕ} {u : ℝ} {s : Fin (m + 2) → ℝ}
    (hs : s ∈ simplexSet (m + 1) u) : simplexFuseFirstLast s ∈ simplexSet m u := by
  refine ⟨fun i ↦ ?_, ?_⟩
  · cases i using Fin.cases with
    | zero => simpa [simplexFuseFirstLast] using add_nonneg (hs.1 _) (hs.1 _)
    | succ j => simpa [simplexFuseFirstLast] using hs.1 _
  · rw [Fin.sum_univ_succ]
    simp only [simplexFuseFirstLast, Fin.cons_zero, Fin.cons_succ]
    have hsum := hs.2
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ] at hsum
    simp only [Fin.castSucc_zero] at hsum
    linarith

private lemma simplexFuseFirstLast_eq_fuseLast_rotate {m : ℕ} (s : Fin (m + 2) → ℝ) :
    simplexFuseFirstLast s =
      (simplexFuseLast (s ∘ finRotate (m + 2))) ∘ (finRotate (m + 1)).symm := by
  ext i
  cases i using Fin.cases with
  | zero =>
      have hsym0 : (finRotate (m + 1)).symm 0 = Fin.last m := by
        apply (finRotate (m + 1)).injective
        simp
      have hrot_last_cast : finRotate (m + 2) (Fin.last m).castSucc = Fin.last (m + 1) := by
        rw [finRotate_castSucc]; rfl
      simp only [simplexFuseFirstLast, Fin.cons_zero, Function.comp_apply, hsym0,
        simplexFuseLast, Fin.snoc_last, hrot_last_cast, finRotate_last, add_comm]
  | succ j =>
      have hsymj : (finRotate (m + 1)).symm j.succ = j.castSucc := by
        apply (finRotate (m + 1)).injective
        simp
      have hrot_j : finRotate (m + 2) j.castSucc.castSucc = j.succ.castSucc := by
        rw [finRotate_castSucc]; rfl
      simp only [simplexFuseFirstLast, Fin.cons_succ, Function.comp_apply, hsymj,
        simplexFuseLast, Fin.snoc_castSucc, hrot_j]

theorem simplexIntegral_fuse_first_last {m : ℕ} {u : ℝ} (hu : 0 ≤ u)
    {g : (Fin (m + 1) → ℝ) → ℂ} (hg : ContinuousOn g (simplexSet m u)) :
    simplexIntegral (m + 1) (fun s ↦ g (simplexFuseFirstLast s)) u =
      simplexIntegral m (fun σ ↦ (σ 0 : ℂ) * g σ) u := by
  let g' : (Fin (m + 1) → ℝ) → ℂ := fun σ ↦ g (σ ∘ (finRotate (m + 1)).symm)
  have hg'_cont : ContinuousOn g' (simplexSet m u) :=
    hg.comp (continuous_pi fun i ↦ continuous_apply _).continuousOn
      fun σ hσ ↦ (simplexSet_comp_equiv _).mpr hσ
  have hfuse_cont : ContinuousOn (fun s ↦ g' (simplexFuseLast s)) (simplexSet (m + 1) u) := by
    have hmap : Continuous (simplexFuseLast (m := m)) :=
      continuous_snoc (continuous_pi fun i ↦ continuous_apply i.castSucc.castSucc)
        ((continuous_apply (Fin.last m).castSucc).add (continuous_apply (Fin.last (m + 1))))
    exact hg'_cont.comp hmap.continuousOn fun s hs ↦ simplexFuseLast_mem hs
  have heq1 : (fun s : Fin (m + 2) → ℝ ↦ g (simplexFuseFirstLast s)) =
      fun s ↦ g' (simplexFuseLast (s ∘ finRotate (m + 2))) := by
    ext s; simp only [g', simplexFuseFirstLast_eq_fuseLast_rotate]
  rw [heq1, simplexIntegral_comp_finRotate hu hfuse_cont, simplexIntegral_fuse_last hu hg'_cont]
  have hmul_cont : ContinuousOn (fun σ : Fin (m + 1) → ℝ ↦ (σ (Fin.last m) : ℂ) * g' σ)
      (simplexSet m u) :=
    (Complex.continuous_ofReal.comp (continuous_apply (Fin.last m))).continuousOn.mul hg'_cont
  rw [← simplexIntegral_comp_finRotate hu hmul_cont]
  refine simplexIntegral_congr hu fun σ _ ↦ ?_
  have hcomp : (σ ∘ finRotate (m + 1)) ∘ (finRotate (m + 1)).symm = σ := by
    ext i; simp
  simp only [g', hcomp, Function.comp_apply, finRotate_last]

/-! ### 6. Fundamental Theorem of Calculus and Parametric Differentiation -/

/-- 1D FTC applied to the split last simplex coordinate, requiring differentiability only on the
open interval `(0, σ_m)` and continuity on `[0, σ_m]`. -/
theorem simplexIntegral_ftc_last {m : ℕ} {u : ℝ} (hu : 0 ≤ u)
    {F : (Fin (m + 2) → ℝ) → ℂ} (hF : ContinuousOn F (simplexSet (m + 1) u))
    {G : (Fin (m + 1) → ℝ) → ℝ → ℂ}
    (hG_cont : ∀ σ ∈ simplexSet m u, ContinuousOn (G σ) (Set.Icc 0 (σ (Fin.last m))))
    (hG_deriv : ∀ σ ∈ simplexSet m u, ∀ w ∈ Set.Ioo (0 : ℝ) (σ (Fin.last m)),
      HasDerivAt (G σ) (F (simplexSplitLast σ w)) w) :
    simplexIntegral (m + 1) F u =
      simplexIntegral m (fun σ ↦ G σ (σ (Fin.last m)) - G σ 0) u := by
  rw [simplexIntegral_split_last hu hF]
  refine simplexIntegral_congr hu fun σ hσ ↦ ?_
  have hF_w : ContinuousOn (fun w ↦ F (simplexSplitLast σ w)) (Set.Icc 0 (σ (Fin.last m))) := by
    have hmap : Continuous (simplexSplitLast σ) :=
      continuous_snoc (continuous_snoc continuous_const continuous_id)
        (continuous_const.sub continuous_id)
    exact hF.comp hmap.continuousOn fun w hw ↦ simplexSplitLast_mem hσ hw.1 hw.2
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (hσ.1 (Fin.last m))
    (hG_cont σ hσ) (hG_deriv σ hσ) (hF_w.intervalIntegrable_of_Icc (hσ.1 (Fin.last m)))

private lemma continuousOn_intervalIntegral_param_fixed {X : Type*} [TopologicalSpace X]
    {S : Set X} {a b : ℝ} {H : ℝ → X → ℂ}
    (hH : ContinuousOn (fun p : ℝ × X ↦ H p.1 p.2) (Set.uIcc a b ×ˢ S)) :
    ContinuousOn (fun x ↦ ∫ r in a..b, H r x) S := by
  let K : X → ℝ → ℂ := fun x τ ↦ H (a + (b - a) * τ) x
  have hK : ContinuousOn (fun p : X × ℝ ↦ K p.1 p.2) (S ×ˢ Set.Icc (0 : ℝ) 1) := by
    have hmap : Continuous (fun p : X × ℝ ↦ (a + (b - a) * p.2, p.1)) :=
      (continuous_const.add (continuous_const.mul continuous_snd)).prodMk continuous_fst
    refine hH.comp hmap.continuousOn fun p hp ↦ ⟨?_, hp.1⟩
    rcases le_total a b with hab | hba
    · rw [Set.uIcc_of_le hab]
      exact ⟨by nlinarith [hp.2.1, hp.2.2], by nlinarith [hp.2.1, hp.2.2]⟩
    · rw [Set.uIcc_of_ge hba]
      exact ⟨by nlinarith [hp.2.1, hp.2.2], by nlinarith [hp.2.1, hp.2.2]⟩
  have hc := (continuousOn_const (c := ((b - a : ℝ) : ℂ))).mul
    (continuousOn_intervalIntegral_unit hK)
  refine hc.congr fun x _ ↦ ?_
  by_cases hba : b - a = 0
  · have hab : a = b := by linarith
    simp [hab]
  · have h1 := intervalIntegral.integral_comp_mul_add (f := fun r ↦ H r x) (a := (0 : ℝ)) (b := 1)
      (c := b - a) hba a
    simp only [mul_zero, zero_add, mul_one, sub_add_cancel, Complex.real_smul] at h1
    have h2 : (∫ τ in (0 : ℝ)..1, H (a + (b - a) * τ) x) =
        ((b - a : ℝ) : ℂ)⁻¹ * ∫ r in a..b, H r x := by
      simpa [add_comm] using h1
    change (∫ r in a..b, H r x) = ((b - a : ℝ) : ℂ) * ∫ τ in (0 : ℝ)..1, H (a + (b - a) * τ) x
    rw [h2, ← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hba), one_mul]

/-- Parametric differentiation under `simplexIntegral` via Fubini + 1D FTC. -/
theorem hasDerivAt_simplexIntegral {m : ℕ} {u x₀ ε : ℝ} (hu : 0 ≤ u) (hε : 0 < ε)
    {F F' : ℝ → (Fin (m + 1) → ℝ) → ℂ}
    (hF0 : ContinuousOn (F x₀) (simplexSet m u))
    (hF' : ContinuousOn (fun p : ℝ × (Fin (m + 1) → ℝ) ↦ F' p.1 p.2)
      (Set.Icc (x₀ - ε) (x₀ + ε) ×ˢ simplexSet m u))
    (hderiv : ∀ x ∈ Set.Icc (x₀ - ε) (x₀ + ε), ∀ s ∈ simplexSet m u,
      HasDerivAt (fun r ↦ F r s) (F' x s) x) :
    HasDerivAt (fun r ↦ simplexIntegral m (F r) u) (simplexIntegral m (F' x₀) u) x₀ := by
  have hcont_d : ContinuousOn (fun r ↦ simplexIntegral m (F' r) u) (Set.Icc (x₀ - ε) (x₀ + ε)) :=
    continuousOn_simplexIntegral_fixed hu hF'
  have hI_mem : Set.Icc (x₀ - ε) (x₀ + ε) ∈ 𝓝 x₀ :=
    Icc_mem_nhds (by linarith) (by linarith)
  have hftc_rhs : HasDerivAt
      (fun x ↦ simplexIntegral m (F x₀) u + ∫ r in x₀..x, simplexIntegral m (F' r) u)
      (simplexIntegral m (F' x₀) u) x₀ := by
    have h1 : HasDerivAt (fun x ↦ ∫ r in x₀..x, simplexIntegral m (F' r) u)
        (simplexIntegral m (F' x₀) u) x₀ := by
      refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ (hcont_d.continuousAt hI_mem)
      · exact (hcont_d.mono (Set.Icc_subset_Icc (by linarith)
          (by linarith))).intervalIntegrable_of_Icc (by linarith)
      · exact ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo
          (hcont_d.mono Set.Ioo_subset_Icc_self) x₀ ⟨by linarith, by linarith⟩
    simpa using h1.const_add (simplexIntegral m (F x₀) u)
  have hev : (fun x ↦ simplexIntegral m (F x) u) =ᶠ[𝓝 x₀]
      fun x ↦ simplexIntegral m (F x₀) u + ∫ r in x₀..x, simplexIntegral m (F' r) u := by
    filter_upwards [hI_mem] with x hx
    have huIcc_sub : Set.uIcc x₀ x ⊆ Set.Icc (x₀ - ε) (x₀ + ε) :=
      Set.uIcc_subset_Icc ⟨by linarith, by linarith⟩ hx
    have hF'_sub : ContinuousOn (fun p : ℝ × (Fin (m + 1) → ℝ) ↦ F' p.1 p.2)
        (Set.uIcc x₀ x ×ˢ simplexSet m u) :=
      hF'.mono (Set.prod_mono huIcc_sub Set.Subset.rfl)
    have hF_sub : ∀ s ∈ simplexSet m u, F x s = F x₀ s + ∫ r in x₀..x, F' r s := by
      intro s hs
      have hcont_s : ContinuousOn (fun r ↦ F' r s) (Set.uIcc x₀ x) :=
        hF'_sub.comp (continuous_id.prodMk continuous_const).continuousOn fun r hr ↦ ⟨hr, hs⟩
      have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun r hr ↦ hderiv r (huIcc_sub hr) s hs) hcont_s.intervalIntegrable
      linear_combination -hint
    rw [simplexIntegral_congr hu hF_sub,
      simplexIntegral_add hu hF0 (continuousOn_intervalIntegral_param_fixed hF'_sub),
      simplexIntegral_intervalIntegral_swap hu hF'_sub]
  exact hftc_rhs.congr_of_eventuallyEq hev

end ConnesMoscovici
end TauCeti
