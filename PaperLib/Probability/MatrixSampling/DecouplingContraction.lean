module

public import PaperLib.Analysis.BanachLocalTheory.Khintchine
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Off-Diagonal Decoupling and Talagrand Rademacher Contraction

This module establishes two core functional-analytic concentration tools for bilinear and submatrix
sampling:

1. **Bourgain–Tzafriri Off-Diagonal Decoupling in Real Banach Spaces**:
   Proves the centered selector decoupling inequality (constant `4`) via uniform Boolean partitions
   `I → Bool` and zero-mean coordinate splicing on `Measure.pi`, and deduces the general uncentered
   off-diagonal decoupling inequality with Rudelson–Vershynin's exact constant `20`.
2. **Talagrand's Rademacher Contraction Inequality**:
   Proves the `1`-Lipschitz Rademacher supremum comparison over finite index sets `T`, together with
   its two-sided `ℓ_∞ → ℓ_1` absolute-value removal corollary on `{-1, 1}^κ` and a concrete
   nontrivial `Fin 2` witness.

## Main declarations

* `ProbabilityTheory.bourgain_tzafriri_offDiag_centered_le`
* `ProbabilityTheory.bourgain_tzafriri_offDiag_le`
* `ProbabilityTheory.rademacher_contraction_sup`
* `ProbabilityTheory.rademacher_sup_inner_abs_le_l1`
* `ProbabilityTheory.rademacher_sup_abs_inner_le_l1`
* `ProbabilityTheory.exists_decoupling_contraction_witness`
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace ProbabilityTheory

/-! ### 1. Bourgain–Tzafriri Off-Diagonal Decoupling in Real Banach Spaces -/

section Decoupling

private lemma integrable_sum_local {ι α E : Type*} [MeasurableSpace α] {ν : Measure α}
    [NormedAddCommGroup E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) ν) : Integrable (fun a ↦ ∑ i ∈ s, f i a) ν := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s' hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s')).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_sum_local {ι α E : Type*} [MeasurableSpace α] {ν : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) ν) :
    ∫ a, (∑ i ∈ s, f i a) ∂ν = ∑ i ∈ s, ∫ a, f i a ∂ν := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s' hi ih =>
    simp_rw [Finset.sum_insert hi]
    have h1 := hf i (Finset.mem_insert_self i s')
    have h2 := integrable_sum_local s' fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    rw [integral_add h1 h2, ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma continuous_sum_local {ι α E : Type*} [TopologicalSpace α] [TopologicalSpace E]
    [AddCommMonoid E] [ContinuousAdd E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction with
  | empty => simp [continuous_const]
  | @insert i s' hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s')).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma norm_sum_integral_smul_le {ι α E : Type*} [MeasurableSpace α] {ν : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι) {c : ι → α → ℝ}
    (hc : ∀ i ∈ s, Integrable (c i) ν) (v : ι → E)
    (hnorm_int : Integrable (fun a ↦ ‖∑ i ∈ s, c i a • v i‖) ν) :
    ‖∑ i ∈ s, (∫ a, c i a ∂ν) • v i‖ ≤ ∫ a, ‖∑ i ∈ s, c i a • v i‖ ∂ν := by
  obtain ⟨g, hg_norm, hg_eq⟩ := exists_dual_vector'' (𝕜 := ℝ) (∑ i ∈ s, (∫ a, c i a ∂ν) • v i)
  have hg_eq' : g (∑ i ∈ s, (∫ a, c i a ∂ν) • v i) = ‖∑ i ∈ s, (∫ a, c i a ∂ν) • v i‖ := by
    simpa using hg_eq
  have hlhs : ‖∑ i ∈ s, (∫ a, c i a ∂ν) • v i‖ = ∫ a, (∑ i ∈ s, c i a * g (v i)) ∂ν := by
    rw [← hg_eq', map_sum]
    simp_rw [map_smul, smul_eq_mul, ← integral_mul_const]
    exact (integral_sum_local s fun i hi ↦ (hc i hi).mul_const (g (v i))).symm
  rw [hlhs]
  refine integral_mono (integrable_sum_local s fun i hi ↦ (hc i hi).mul_const (g (v i)))
    hnorm_int fun a ↦ ?_
  have hmap : ∑ i ∈ s, c i a * g (v i) = g (∑ i ∈ s, c i a • v i) := by
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]
  rw [hmap]
  exact (le_abs_self _).trans
    ((g.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hg_norm))


private lemma measurePreserving_prodFourSwap_local {A B : Type*} [MeasurableSpace A]
    [MeasurableSpace B] (μA : Measure A) (μB : Measure B) [SigmaFinite μA] [SigmaFinite μB] :
    ∃ eSwap : ((A × B) × (A × B)) ≃ᵐ ((A × B) × (A × B)),
      (∀ a₁ b₁ a₂ b₂, eSwap ((a₁, b₁), (a₂, b₂)) = ((a₂, b₁), (a₁, b₂))) ∧
      MeasurePreserving eSwap ((μA.prod μB).prod (μA.prod μB))
        ((μA.prod μB).prod (μA.prod μB)) := by
  let e1 : ((A × B) × (A × B)) ≃ᵐ (A × (B × (A × B))) := MeasurableEquiv.prodAssoc
  let e2 : (B × (A × B)) ≃ᵐ (A × (B × B)) :=
    MeasurableEquiv.prodAssoc.symm.trans
      ((MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl B)).trans
        MeasurableEquiv.prodAssoc)
  let eRearr : ((A × B) × (A × B)) ≃ᵐ ((A × A) × (B × B)) :=
    e1.trans (((MeasurableEquiv.refl A).prodCongr e2).trans MeasurableEquiv.prodAssoc.symm)
  let eCore : ((A × A) × (B × B)) ≃ᵐ ((A × A) × (B × B)) :=
    MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl (B × B))
  let eSwap := eRearr.trans (eCore.trans eRearr.symm)
  have hmp1 := measurePreserving_prodAssoc μA μB (μA.prod μB)
  have hmp2 : MeasurePreserving e2 (μB.prod (μA.prod μB)) (μA.prod (μB.prod μB)) :=
    (measurePreserving_prodAssoc μA μB μB).comp
      (((Measure.measurePreserving_swap (μ := μB) (ν := μA)).prod (MeasurePreserving.id μB)).comp
        (measurePreserving_prodAssoc μB μA μB).symm)
  have hmpRearr : MeasurePreserving eRearr ((μA.prod μB).prod (μA.prod μB))
      ((μA.prod μA).prod (μB.prod μB)) :=
    (measurePreserving_prodAssoc μA μA (μB.prod μB)).symm.comp
      (((MeasurePreserving.id μA).prod hmp2).comp hmp1)
  have hmpCore : MeasurePreserving eCore ((μA.prod μA).prod (μB.prod μB))
      ((μA.prod μA).prod (μB.prod μB)) :=
    (Measure.measurePreserving_swap (μ := μA) (ν := μA)).prod (MeasurePreserving.id _)
  refine ⟨eSwap, fun _ _ _ _ ↦ rfl, hmpRearr.symm.comp (hmpCore.comp hmpRearr)⟩

private def swapFinCoord {m : ℕ} {α : Type*} (k : Fin (m + 1))
    (q : (Fin (m + 1) → α) × (Fin (m + 1) → α)) : (Fin (m + 1) → α) × (Fin (m + 1) → α) :=
  (Function.update q.1 k (q.2 k), Function.update q.2 k (q.1 k))

private lemma measurePreserving_swapFinCoord {m : ℕ} {α : Type*} [MeasurableSpace α]
    (ν : Fin (m + 1) → Measure α) [∀ i, IsProbabilityMeasure (ν i)] (k : Fin (m + 1)) :
    MeasurePreserving (swapFinCoord k) ((Measure.pi ν).prod (Measure.pi ν))
      ((Measure.pi ν).prod (Measure.pi ν)) := by
  let π' := Measure.pi (fun j : Fin m ↦ ν (k.succAbove j))
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ α) k
  have hmp_e : MeasurePreserving e (Measure.pi ν) ((ν k).prod π') :=
    measurePreserving_piFinSuccAbove ν k
  obtain ⟨eSwap, heSwap, hmp_mid⟩ := measurePreserving_prodFourSwap_local (ν k) π'
  have htot : MeasurePreserving
      (fun q : (Fin (m + 1) → α) × (Fin (m + 1) → α) ↦
        (e.symm (eSwap (e q.1, e q.2)).1, e.symm (eSwap (e q.1, e q.2)).2))
      ((Measure.pi ν).prod (Measure.pi ν)) ((Measure.pi ν).prod (Measure.pi ν)) :=
    (hmp_e.symm.prod hmp_e.symm).comp (hmp_mid.comp (hmp_e.prod hmp_e))
  have heq : (swapFinCoord k : ((Fin (m + 1) → α) × (Fin (m + 1) → α)) → _) =
      fun q ↦ (e.symm (eSwap (e q.1, e q.2)).1, e.symm (eSwap (e q.1, e q.2)).2) := by
    ext ⟨x, y⟩ i <;> simp only [heSwap, swapFinCoord]
    · by_cases hik : i = k
      · subst hik; simp [e]
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik; simp [e, Fin.succAbove_ne]; rfl
    · by_cases hik : i = k
      · subst hik; simp [e]
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik; simp [e, Fin.succAbove_ne]; rfl
  rwa [heq]

private def flipFinSet {m : ℕ} {α : Type*} (s : Finset (Fin m))
    (q : (Fin m → α) × (Fin m → α)) : (Fin m → α) × (Fin m → α) :=
  (fun i ↦ if i ∈ s then q.2 i else q.1 i, fun i ↦ if i ∈ s then q.1 i else q.2 i)

private lemma measurePreserving_flipFinSet {m : ℕ} {α : Type*} [MeasurableSpace α]
    (ν : Fin m → Measure α) [∀ i, IsProbabilityMeasure (ν i)] (s : Finset (Fin m)) :
    MeasurePreserving (flipFinSet s) ((Measure.pi ν).prod (Measure.pi ν))
      ((Measure.pi ν).prod (Measure.pi ν)) := by
  rcases m with _ | m'
  · have hs : s = ∅ := Finset.eq_empty_of_isEmpty s
    subst hs
    have heq : (flipFinSet (∅ : Finset (Fin 0)) : ((Fin 0 → α) × (Fin 0 → α)) → _) = id := by
      ext ⟨_, _⟩ i <;> exact Fin.elim0 i
    rw [heq]; exact MeasurePreserving.id _
  · classical
    induction s using Finset.induction with
    | empty =>
      have heq : (flipFinSet (∅ : Finset (Fin (m' + 1))) :
          ((Fin (m' + 1) → α) × (Fin (m' + 1) → α)) → _) = id := by
        ext ⟨_, _⟩ i <;> simp [flipFinSet]
      rw [heq]; exact MeasurePreserving.id _
    | @insert k s' hk ih =>
      have heq : flipFinSet (insert k s') =
          (swapFinCoord k : ((Fin (m' + 1) → α) × _) → _) ∘ flipFinSet s' := by
        ext ⟨x, y⟩ i <;> simp only [Function.comp_apply, flipFinSet, swapFinCoord,
          Finset.mem_insert]
        · by_cases hik : i = k <;> [subst hik; skip] <;> simp [*]
        · by_cases hik : i = k <;> [subst hik; skip] <;> simp [*]
      rw [heq]
      exact (measurePreserving_swapFinCoord ν k).comp ih

private def spliceFinBool {m : ℕ} {α : Type*} (δ : Fin m → Bool)
    (q : (Fin m → α) × (Fin m → α)) : Fin m → α :=
  fun i ↦ if δ i = true then q.1 i else q.2 i

private lemma measurePreserving_spliceFinBool {m : ℕ} {α : Type*} [MeasurableSpace α]
    (ν : Fin m → Measure α) [∀ i, IsProbabilityMeasure (ν i)] (δ : Fin m → Bool) :
    MeasurePreserving (spliceFinBool δ) ((Measure.pi ν).prod (Measure.pi ν)) (Measure.pi ν) := by
  let s : Finset (Fin m) := Finset.univ.filter fun i ↦ δ i = false
  have heq : (spliceFinBool δ : ((Fin m → α) × (Fin m → α)) → _) = Prod.fst ∘ flipFinSet s := by
    ext ⟨x, y⟩ i
    simp only [Function.comp_apply, spliceFinBool, flipFinSet, s, Finset.mem_filter,
      Finset.mem_univ, true_and]
    cases δ i <;> simp
  rw [heq]
  exact (MeasureTheory.measurePreserving_fst (μ := Measure.pi ν) (ν := Measure.pi ν)).comp
    (measurePreserving_flipFinSet ν s)

private lemma expect_bool_sep_eq_quarter {I : Type*} [Fintype I] [DecidableEq I]
    {i j : I} (hij : i ≠ j) :
    (𝔼 δ : I → Bool, if δ i = true ∧ δ j = false then (1 : ℝ) else 0) = 1 / 4 := by
  let toggle (a : I) : (I → Bool) ≃ (I → Bool) :=
    { toFun := fun δ k ↦ if k = a then !δ k else δ k
      invFun := fun δ k ↦ if k = a then !δ k else δ k
      left_inv := fun δ ↦ by ext k; by_cases h : k = a <;> simp [h]
      right_inv := fun δ ↦ by ext k; by_cases h : k = a <;> simp [h] }
  let f (b₁ b₂ : Bool) (δ : I → Bool) : ℝ := if δ i = b₁ ∧ δ j = b₂ then 1 else 0
  have h01 : (𝔼 δ, f false false δ) = 𝔼 δ, f true false δ :=
    Fintype.expect_equiv (toggle i) _ _ fun δ ↦ by simp [f, toggle, hij.symm]
  have h11 : (𝔼 δ, f true true δ) = 𝔼 δ, f true false δ :=
    Fintype.expect_equiv (toggle j) _ _ fun δ ↦ by simp [f, toggle, hij]
  have h00 : (𝔼 δ, f false true δ) = 𝔼 δ, f true true δ :=
    Fintype.expect_equiv (toggle i) _ _ fun δ ↦ by simp [f, toggle, hij.symm]
  have hsum : (𝔼 δ, f true false δ) + (𝔼 δ, f false false δ) +
      (𝔼 δ, f true true δ) + (𝔼 δ, f false true δ) = 1 := by
    simp_rw [← Finset.expect_add_distrib]
    have hpt (δ : I → Bool) :
        f true false δ + f false false δ + f true true δ + f false true δ = 1 := by
      dsimp only [f]; cases δ i <;> cases δ j <;> norm_num
    simp_rw [hpt]
    exact Finset.expect_const Finset.univ_nonempty 1
  dsimp only [f] at h01 h11 h00 hsum
  linarith

private lemma integral_zero_mask_fin_le {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (ν : Fin m → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    {B : ℝ} (hB : 0 ≤ B) (hcoord_bdd : ∀ᵐ u ∂Measure.pi ν, ∀ i : Fin m, |u i| ≤ B)
    (hmean0 : ∀ i : Fin m, ∫ u, u i ∂Measure.pi ν = 0)
    (δ : Fin m → Bool) (y : Fin m → E) :
    ∫ u, ‖∑ i, (if δ i = true then u i else 0) • y i‖ ∂Measure.pi ν ≤
      ∫ u, ‖∑ i, u i • y i‖ ∂Measure.pi ν := by
  let piM := Measure.pi ν
  let M : ℝ := ∑ i : Fin m, B * ‖y i‖
  have hcoord_int (i : Fin m) : Integrable (fun u : Fin m → ℝ ↦ u i) piM := by
    refine Integrable.of_bound (measurable_pi_apply i).aestronglyMeasurable B ?_
    filter_upwards [hcoord_bdd] with u hu; simpa [Real.norm_eq_abs] using hu i
  have hprod_int : Integrable (fun q : (Fin m → ℝ) × (Fin m → ℝ) ↦
      ‖∑ i, spliceFinBool δ q i • y i‖) (piM.prod piM) := by
    have hm : Continuous (fun q : (Fin m → ℝ) × (Fin m → ℝ) ↦
        ‖∑ i, spliceFinBool δ q i • y i‖) := by
      refine continuous_norm.comp (continuous_sum_local _ fun i _ ↦ ?_)
      have hc : Continuous (fun q : (Fin m → ℝ) × (Fin m → ℝ) ↦ spliceFinBool δ q i) := by
        simp only [spliceFinBool]
        cases δ i <;> [exact (continuous_apply i).comp continuous_snd;
          exact (continuous_apply i).comp continuous_fst]
      exact hc.smul continuous_const
    refine Integrable.of_bound hm.aestronglyMeasurable M ?_
    filter_upwards [Filter.Eventually.and
      ((MeasureTheory.measurePreserving_fst (μ := piM)
        (ν := piM)).quasiMeasurePreserving.tendsto_ae.eventually hcoord_bdd)
      ((MeasureTheory.measurePreserving_snd (μ := piM)
        (ν := piM)).quasiMeasurePreserving.tendsto_ae.eventually hcoord_bdd)] with q ⟨hu, hv⟩
    let u := q.1
    let v := q.2
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    simp only [spliceFinBool]
    cases δ i <;> [exact hv i; exact hu i]
  have hpt : ∀ᵐ u ∂piM, ‖∑ i, (if δ i = true then u i else 0) • y i‖ ≤
      ∫ u', ‖∑ i, spliceFinBool δ (u, u') i • y i‖ ∂piM := by
    filter_upwards [hprod_int.prod_right_ae] with u hu_int
    have hc_int (i : Fin m) (_ : i ∈ Finset.univ) :
        Integrable (fun u' ↦ spliceFinBool δ (u, u') i) piM := by
      simp only [spliceFinBool]
      cases δ i <;> [exact hcoord_int i; exact integrable_const (u i)]
    have hc_eq : ∑ i, (if δ i = true then u i else 0) • y i =
        ∑ i, (∫ u', spliceFinBool δ (u, u') i ∂piM) • y i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1; simp only [spliceFinBool]
      cases δ i
      · exact (hmean0 i).symm
      · simp
    rw [hc_eq]
    exact norm_sum_integral_smul_le Finset.univ hc_int y hu_int
  have hlhs_int : Integrable (fun u : Fin m → ℝ ↦
      ‖∑ i, (if δ i = true then u i else 0) • y i‖) piM := by
    have hm : Continuous (fun u : Fin m → ℝ ↦
        ‖∑ i, (if δ i = true then u i else 0) • y i‖) := by
      refine continuous_norm.comp (continuous_sum_local _ fun i _ ↦ ?_)
      cases δ i
      · simp [continuous_const]
      · simp only [↓reduceIte]
        exact (continuous_apply i).smul continuous_const
    refine Integrable.of_bound hm.aestronglyMeasurable M ?_
    filter_upwards [hcoord_bdd] with u hu
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    cases δ i
    · simp [mul_nonneg hB (norm_nonneg (y i))]
    · simp only [↓reduceIte, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hu i) (norm_nonneg _)
  have hmp := measurePreserving_spliceFinBool ν δ
  calc ∫ u, ‖∑ i, (if δ i = true then u i else 0) • y i‖ ∂piM
      ≤ ∫ u, (∫ u', ‖∑ i, spliceFinBool δ (u, u') i • y i‖ ∂piM) ∂piM :=
        integral_mono_ae hlhs_int hprod_int.integral_prod_left hpt
    _ = ∫ q, ‖∑ i, spliceFinBool δ q i • y i‖ ∂(piM.prod piM) := (integral_prod _ hprod_int).symm
    _ = ∫ z, ‖∑ i, z i • y i‖ ∂piM := by
        have hc : Continuous (fun z : Fin m → ℝ ↦ ‖∑ i, z i • y i‖) :=
          continuous_norm.comp (continuous_sum_local _ fun i _ ↦
            (continuous_apply i).smul continuous_const)
        have hmap_s := integral_map (μ := piM.prod piM) hmp.measurable.aemeasurable
          hc.aestronglyMeasurable
        rw [hmp.map_eq] at hmap_s
        exact hmap_s.symm

private lemma decoupled_bool_block_le {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ν : Fin m → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    {B : ℝ} (hB : 0 ≤ B) (hcoord_bdd : ∀ᵐ u ∂Measure.pi ν, ∀ k : Fin m, |u k| ≤ B)
    (hmean0 : ∀ k : Fin m, ∫ u, u k ∂Measure.pi ν = 0)
    (z : Fin m → Fin m → E) (δ : Fin m → Bool) :
    ∫ u, ‖∑ k, ∑ l, (if δ k = true ∧ δ l = false then u k * u l else 0) • z k l‖ ∂Measure.pi ν ≤
      ∫ q, ‖∑ k, ∑ l, (q.1 k * q.2 l) • z k l‖ ∂((Measure.pi ν).prod (Measure.pi ν)) := by
  let piM := Measure.pi ν
  set K : ℝ := ∑ k : Fin m, ∑ l : Fin m, B ^ 2 * ‖z k l‖
  have hmp := measurePreserving_spliceFinBool ν δ
  have h1 : ∫ u, ‖∑ k, ∑ l, (if δ k = true ∧ δ l = false then u k * u l else 0) • z k l‖ ∂piM =
      ∫ q, ‖∑ k, ∑ l, ((if δ k = true then q.1 k else 0) *
        (if (!δ l) = true then q.2 l else 0)) • z k l‖ ∂(piM.prod piM) := by
    have hc_u : Continuous (fun u : Fin m → ℝ ↦
        ‖∑ k, ∑ l, (if δ k = true ∧ δ l = false then u k * u l else 0) • z k l‖) := by
      refine continuous_norm.comp (continuous_sum_local _ fun k _ ↦
        continuous_sum_local _ fun l _ ↦ ?_)
      by_cases h : δ k = true ∧ δ l = false
      · simp only [h, and_self, ↓reduceIte]
        exact ((continuous_apply k).mul (continuous_apply l)).smul continuous_const
      · simp only [h, ↓reduceIte]; exact continuous_const
    have hmap_s := integral_map (μ := piM.prod piM) hmp.measurable.aemeasurable
      hc_u.aestronglyMeasurable
    rw [hmp.map_eq] at hmap_s
    rw [hmap_s]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ⟨u, v⟩ ↦ ?_)
    dsimp only
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [spliceFinBool]; cases δ k <;> cases δ l <;> simp
  rw [h1]
  have hdec_int : Integrable (fun q : (Fin m → ℝ) × (Fin m → ℝ) ↦
      ‖∑ k, ∑ l, (q.1 k * q.2 l) • z k l‖) (piM.prod piM) := by
    have hc : Continuous (fun q : (Fin m → ℝ) × (Fin m → ℝ) ↦
        ‖∑ k, ∑ l, (q.1 k * q.2 l) • z k l‖) :=
      continuous_norm.comp (continuous_sum_local _ fun k _ ↦
        continuous_sum_local _ fun l _ ↦
          (((continuous_apply k).comp continuous_fst).mul
            ((continuous_apply l).comp continuous_snd)).smul continuous_const)
    refine Integrable.of_bound hc.aestronglyMeasurable K ?_
    filter_upwards [Filter.Eventually.and
      ((MeasureTheory.measurePreserving_fst (μ := piM)
        (ν := piM)).quasiMeasurePreserving.tendsto_ae.eventually hcoord_bdd)
      ((MeasureTheory.measurePreserving_snd (μ := piM)
        (ν := piM)).quasiMeasurePreserving.tendsto_ae.eventually hcoord_bdd)] with q ⟨hu, hv⟩
    let u := q.1
    let v := q.2
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_))
    rw [norm_smul, Real.norm_eq_abs, abs_mul, sq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (hu k) (hv l) (abs_nonneg _) hB) (norm_nonneg _)
  have hmasked_int : Integrable (fun q : (Fin m → ℝ) × (Fin m → ℝ) ↦
      ‖∑ k, ∑ l, ((if δ k = true then q.1 k else 0) *
        (if (!δ l) = true then q.2 l else 0)) • z k l‖) (piM.prod piM) := by
    have hc : Continuous (fun q : (Fin m → ℝ) × (Fin m → ℝ) ↦
        ‖∑ k, ∑ l, ((if δ k = true then q.1 k else 0) *
          (if (!δ l) = true then q.2 l else 0)) • z k l‖) := by
      refine continuous_norm.comp (continuous_sum_local _ fun k _ ↦
        continuous_sum_local _ fun l _ ↦ ?_)
      have hc1 : Continuous (fun q : (Fin m → ℝ) × (Fin m → ℝ) ↦
          if δ k = true then q.1 k else 0) := by
        cases δ k <;> [exact continuous_const; exact (continuous_apply k).comp continuous_fst]
      have hc2 : Continuous (fun q : (Fin m → ℝ) × (Fin m → ℝ) ↦
          if (!δ l) = true then q.2 l else 0) := by
        cases δ l <;> [exact (continuous_apply l).comp continuous_snd; exact continuous_const]
      exact (hc1.mul hc2).smul continuous_const
    refine Integrable.of_bound hc.aestronglyMeasurable K ?_
    filter_upwards [Filter.Eventually.and
      ((MeasureTheory.measurePreserving_fst (μ := piM)
        (ν := piM)).quasiMeasurePreserving.tendsto_ae.eventually hcoord_bdd)
      ((MeasureTheory.measurePreserving_snd (μ := piM)
        (ν := piM)).quasiMeasurePreserving.tendsto_ae.eventually hcoord_bdd)] with q ⟨hu, hv⟩
    let u := q.1
    let v := q.2
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_))
    rw [norm_smul, Real.norm_eq_abs, abs_mul, sq]
    refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ ?_ (abs_nonneg _) hB) (norm_nonneg _)
    · cases δ k <;> [simp [hB]; simpa using hu k]
    · cases δ l <;> [simpa using hv l; simp [hB]]
  have hmid_int : Integrable (fun q : (Fin m → ℝ) × (Fin m → ℝ) ↦
      ‖∑ k, ∑ l, (q.1 k * (if (!δ l) = true then q.2 l else 0)) • z k l‖) (piM.prod piM) := by
    have hc : Continuous (fun q : (Fin m → ℝ) × (Fin m → ℝ) ↦
        ‖∑ k, ∑ l, (q.1 k * (if (!δ l) = true then q.2 l else 0)) • z k l‖) := by
      refine continuous_norm.comp (continuous_sum_local _ fun k _ ↦
        continuous_sum_local _ fun l _ ↦ ?_)
      have hc2 : Continuous (fun q : (Fin m → ℝ) × (Fin m → ℝ) ↦
          if (!δ l) = true then q.2 l else 0) := by
        cases δ l <;> [exact (continuous_apply l).comp continuous_snd; exact continuous_const]
      exact (((continuous_apply k).comp continuous_fst).mul hc2).smul continuous_const
    refine Integrable.of_bound hc.aestronglyMeasurable K ?_
    filter_upwards [Filter.Eventually.and
      ((MeasureTheory.measurePreserving_fst (μ := piM)
        (ν := piM)).quasiMeasurePreserving.tendsto_ae.eventually hcoord_bdd)
      ((MeasureTheory.measurePreserving_snd (μ := piM)
        (ν := piM)).quasiMeasurePreserving.tendsto_ae.eventually hcoord_bdd)] with q ⟨hu, hv⟩
    let u := q.1
    let v := q.2
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_))
    rw [norm_smul, Real.norm_eq_abs, abs_mul, sq]
    refine mul_le_mul_of_nonneg_right (mul_le_mul (hu k) ?_ (abs_nonneg _) hB) (norm_nonneg _)
    cases δ l <;> [simpa using hv l; simp [hB]]
  rw [integral_prod_symm _ hmasked_int]
  have hstep1 : ∫ v, (∫ u, ‖∑ k, ∑ l, ((if δ k = true then u k else 0) *
        (if (!δ l) = true then v l else 0)) • z k l‖ ∂piM) ∂piM ≤
      ∫ v, (∫ u, ‖∑ k, ∑ l, (u k * (if (!δ l) = true then v l else 0)) • z k l‖ ∂piM) ∂piM := by
    refine integral_mono hmasked_int.integral_prod_right hmid_int.integral_prod_right fun v ↦ ?_
    simpa only [mul_smul, ← smul_sum] using
      integral_zero_mask_fin_le ν hB hcoord_bdd hmean0 δ
        (fun k ↦ ∑ l, (if (!δ l) = true then v l else 0) • z k l)
  refine hstep1.trans ?_
  rw [← integral_prod_symm _ hmid_int, integral_prod _ hmid_int, integral_prod _ hdec_int]
  refine integral_mono hmid_int.integral_prod_left hdec_int.integral_prod_left fun u ↦ ?_
  have hswap (f : Fin m → ℝ) :
      ‖∑ k, ∑ l, (u k * f l) • z k l‖ = ‖∑ l, f l • (∑ k, u k • z k l)‖ := by
    congr 1; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul, mul_comm]
  simp_rw [hswap]
  exact integral_zero_mask_fin_le ν hB hcoord_bdd hmean0 (fun l ↦ !δ l)
    (fun l ↦ ∑ k, u k • z k l)

private lemma offDiag_bool_sep_avg_le {m : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E]
    (z : Fin m → Fin m → E) (hz_diag : ∀ k, z k k = 0) (u : Fin m → ℝ) :
    ‖∑ k, ∑ l, (u k * u l) • z k l‖ ≤
      4 * 𝔼 δ : Fin m → Bool,
        ‖∑ k, ∑ l, (if δ k = true ∧ δ l = false then u k * u l else 0) • z k l‖ := by
  have hid : ∑ k, ∑ l, (u k * u l) • z k l =
      (4 * (Fintype.card (Fin m → Bool) : ℝ)⁻¹) • ∑ δ : Fin m → Bool,
        ∑ k, ∑ l, (if δ k = true ∧ δ l = false then u k * u l else 0) • z k l := by
    rw [Finset.smul_sum]
    simp_rw [Finset.smul_sum]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin m → Bool)))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases hkl : k = l
    · subst hkl; simp [hz_diag k]
    · have hq := expect_bool_sep_eq_quarter hkl
      rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul] at hq
      have hrew : ∑ δ : Fin m → Bool,
          (4 * (Fintype.card (Fin m → Bool) : ℝ)⁻¹) •
            (if δ k = true ∧ δ l = false then u k * u l else 0) • z k l =
          (4 * ((Fintype.card (Fin m → Bool) : ℝ)⁻¹ *
            ∑ δ : Fin m → Bool, if δ k = true ∧ δ l = false then (1 : ℝ) else 0) *
            (u k * u l)) • z k l := by
        simp_rw [smul_smul]
        rw [← Finset.sum_smul]
        congr 1
        rw [Finset.mul_sum, mul_assoc 4, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun δ _ ↦ ?_
        split_ifs <;> ring
      rw [hrew, hq]; norm_num
  rw [hid, norm_smul, Real.norm_of_nonneg (by positivity), Fintype.expect_eq_sum_div_card,
    div_eq_inv_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (Nat.cast_nonneg _)))
    (by norm_num)

private lemma pi_offDiag_centered_le {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ν : Fin m → Measure ℝ) [∀ k, IsProbabilityMeasure (ν k)]
    {B : ℝ} (hB : 0 ≤ B) (z : Fin m → Fin m → E) (hz_diag : ∀ k, z k k = 0)
    (hcoord_bdd : ∀ᵐ u ∂(Measure.pi ν), ∀ k : Fin m, |u k| ≤ B)
    (hmean0 : ∀ k : Fin m, ∫ u, u k ∂(Measure.pi ν) = 0) :
    ∫ u, ‖∑ k, ∑ l, (u k * u l) • z k l‖ ∂(Measure.pi ν) ≤
      4 * ∫ q, ‖∑ k, ∑ l, (q.1 k * q.2 l) • z k l‖ ∂((Measure.pi ν).prod (Measure.pi ν)) := by
  let piM : Measure (Fin m → ℝ) := Measure.pi ν
  let K : ℝ := ∑ k : Fin m, ∑ l : Fin m, B ^ 2 * ‖z k l‖
  have hpt_avg (u : Fin m → ℝ) := offDiag_bool_sep_avg_le z hz_diag u
  have hlhs_int : Integrable (fun u : Fin m → ℝ ↦ ‖∑ k, ∑ l, (u k * u l) • z k l‖) piM := by
    have hc : Continuous (fun u : Fin m → ℝ ↦ ‖∑ k, ∑ l, (u k * u l) • z k l‖) :=
      continuous_norm.comp (continuous_sum_local _ fun k _ ↦
        continuous_sum_local _ fun l _ ↦
          ((continuous_apply k).mul (continuous_apply l)).smul continuous_const)
    refine Integrable.of_bound hc.aestronglyMeasurable K ?_
    filter_upwards [hcoord_bdd] with u hu
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_))
    rw [norm_smul, Real.norm_eq_abs, abs_mul, sq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (hu k) (hu l) (abs_nonneg _) hB) (norm_nonneg _)
  have hrhs_δ_int (δ : Fin m → Bool) : Integrable (fun u : Fin m → ℝ ↦
      ‖∑ k, ∑ l, (if δ k = true ∧ δ l = false then u k * u l else 0) • z k l‖) piM := by
    have hc : Continuous (fun u : Fin m → ℝ ↦
        ‖∑ k, ∑ l, (if δ k = true ∧ δ l = false then u k * u l else 0) • z k l‖) := by
      refine continuous_norm.comp (continuous_sum_local _ fun k _ ↦
        continuous_sum_local _ fun l _ ↦ ?_)
      by_cases h : δ k = true ∧ δ l = false
      · simp only [h, and_self, ↓reduceIte]
        exact ((continuous_apply k).mul (continuous_apply l)).smul continuous_const
      · simp only [h, ↓reduceIte]; exact continuous_const
    refine Integrable.of_bound hc.aestronglyMeasurable K ?_
    filter_upwards [hcoord_bdd] with u hu
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_))
    split_ifs
    · rw [norm_smul, Real.norm_eq_abs, abs_mul, sq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (hu k) (hu l) (abs_nonneg _) hB) (norm_nonneg _)
    · simp [mul_nonneg (sq_nonneg B) (norm_nonneg (z k l))]
  have hmain_pi : ∫ u, ‖∑ k, ∑ l, (u k * u l) • z k l‖ ∂piM ≤
      4 * ∫ q, ‖∑ k, ∑ l, (q.1 k * q.2 l) • z k l‖ ∂(piM.prod piM) := by
    have h1 := integral_mono hlhs_int
      ((integrable_sum_local _ fun δ _ ↦ hrhs_δ_int δ).const_mul
        (4 * (Fintype.card (Fin m → Bool) : ℝ)⁻¹))
      (fun u ↦ by
        simpa [Fintype.expect_eq_sum_div_card, div_eq_inv_mul, mul_assoc] using hpt_avg u)
    rw [integral_const_mul, integral_sum_local _ fun δ _ ↦ hrhs_δ_int δ] at h1
    refine h1.trans ?_
    have hsum_le : ∑ δ : Fin m → Bool,
        ∫ u, ‖∑ k, ∑ l, (if δ k = true ∧ δ l = false then u k * u l else 0) • z k l‖ ∂piM ≤
        (Fintype.card (Fin m → Bool) : ℝ) *
          ∫ q, ‖∑ k, ∑ l, (q.1 k * q.2 l) • z k l‖ ∂(piM.prod piM) := by
      calc _ ≤ ∑ _δ : Fin m → Bool, ∫ q, ‖∑ k, ∑ l, (q.1 k * q.2 l) • z k l‖ ∂(piM.prod piM) :=
            Finset.sum_le_sum fun δ _ ↦ decoupled_bool_block_le ν hB hcoord_bdd hmean0 z δ
        _ = _ := by simp [Finset.sum_const]
    have hcard_pos : (0 : ℝ) < Fintype.card (Fin m → Bool) := Nat.cast_pos.mpr Fintype.card_pos
    calc 4 * (Fintype.card (Fin m → Bool) : ℝ)⁻¹ * _
        ≤ 4 * (Fintype.card (Fin m → Bool) : ℝ)⁻¹ *
            ((Fintype.card (Fin m → Bool) : ℝ) *
              ∫ q, ‖∑ k, ∑ l, (q.1 k * q.2 l) • z k l‖ ∂(piM.prod piM)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = 4 * ∫ q, ‖∑ k, ∑ l, (q.1 k * q.2 l) • z k l‖ ∂(piM.prod piM) := by
          field_simp [hcard_pos.ne']
  exact hmain_pi

/-- **Centered Bourgain–Tzafriri off-diagonal decoupling (`4` constant).** For mutually independent
bounded mean-zero real random variables `ξ : I → Ω → ℝ` and any off-diagonal Banach-space array
`x : I → I → E` (`∀ i, x i i = 0`),
`∫ ω, ‖∑ i, ∑ j, (ξ_i(ω) ξ_j(ω)) • x_{ij}‖ ∂μ ≤
  4 * ∫ p, ‖∑ i, ∑ j, (ξ_i(p.1) ξ_j(p.2)) • x_{ij}‖ ∂(μ.prod μ)`. -/
theorem bourgain_tzafriri_offDiag_centered_le {I Ω E : Type*} [Fintype I]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ξ : I → Ω → ℝ} (hξ_ind : iIndepFun ξ μ) (hξ_meas : ∀ i, Measurable (ξ i))
    {B : ℝ} (hB : 0 ≤ B) (hξ_bdd : ∀ i, ∀ᵐ ω ∂μ, |ξ i ω| ≤ B)
    (hξ_mean : ∀ i, ∫ ω, ξ i ω ∂μ = 0)
    {x : I → I → E} (hx_diag : ∀ i, x i i = 0) :
    ∫ ω, ‖∑ i, ∑ j, (ξ i ω * ξ j ω) • x i j‖ ∂μ ≤
      4 * ∫ p, ‖∑ i, ∑ j, (ξ i p.1 * ξ j p.2) • x i j‖ ∂(μ.prod μ) := by
  classical
  let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  let m : ℕ := Fintype.card I
  let η : Fin m → Ω → ℝ := fun k ↦ ξ (e.symm k)
  let z : Fin m → Fin m → E := fun k l ↦ x (e.symm k) (e.symm l)
  have hz_diag (k : Fin m) : z k k = 0 := hx_diag (e.symm k)
  have hη_meas (k : Fin m) : Measurable (η k) := hξ_meas (e.symm k)
  have hη_ind : iIndepFun η μ := hξ_ind.precomp e.symm.injective
  have hη_bdd (k : Fin m) : ∀ᵐ ω ∂μ, |η k ω| ≤ B := hξ_bdd (e.symm k)
  let ν : Fin m → Measure ℝ := fun k ↦ μ.map (η k)
  have inst_prob : ∀ k, IsProbabilityMeasure (ν k) := fun k ↦
    (Measure.isProbabilityMeasure_map_iff (hη_meas k).aemeasurable).mpr inferInstance
  let piM : Measure (Fin m → ℝ) := Measure.pi ν
  have hvec_m : Measurable (fun ω k ↦ η k ω) := Measurable.of_eval hη_meas
  have hmap : μ.map (fun ω k ↦ η k ω) = piM :=
    hη_ind.map_fun_eq_pi_map fun k ↦ (hη_meas k).aemeasurable
  have hcoord_bdd : ∀ᵐ u ∂piM, ∀ k : Fin m, |u k| ≤ B := by
    have hms : MeasurableSet {u : Fin m → ℝ | ∀ k : Fin m, |u k| ≤ B} := by
      simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun k ↦
        measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply k)) measurable_const
    rw [← hmap, ae_map_iff hvec_m.aemeasurable hms]
    exact ae_all_iff.mpr hη_bdd
  have hmean0 (k : Fin m) : ∫ u, u k ∂piM = 0 := by
    have hmp := measurePreserving_eval ν k
    have h1 := integral_map (μ := piM) (measurable_pi_apply k).aemeasurable
      (f := id) aestronglyMeasurable_id
    rw [show piM.map (Function.eval k) = ν k from hmp.map_eq] at h1
    exact (h1.symm.trans (integral_map (hη_meas k).aemeasurable aestronglyMeasurable_id)).trans
      (hξ_mean (e.symm k))
  set K : ℝ := ∑ k : Fin m, ∑ l : Fin m, B ^ 2 * ‖z k l‖
  have hpt_avg (u : Fin m → ℝ) :
      ‖∑ k, ∑ l, (u k * u l) • z k l‖ ≤
        4 * 𝔼 δ : Fin m → Bool,
          ‖∑ k, ∑ l, (if δ k = true ∧ δ l = false then u k * u l else 0) • z k l‖ := by
    have hid : ∑ k, ∑ l, (u k * u l) • z k l =
        (4 * (Fintype.card (Fin m → Bool) : ℝ)⁻¹) • ∑ δ : Fin m → Bool,
          ∑ k, ∑ l, (if δ k = true ∧ δ l = false then u k * u l else 0) • z k l := by
      rw [Finset.smul_sum]
      simp_rw [Finset.smul_sum]
      rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin m → Bool)))]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      by_cases hkl : k = l
      · subst hkl; simp [hz_diag k]
      · have hq := expect_bool_sep_eq_quarter hkl
        rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul] at hq
        have hrew : ∑ δ : Fin m → Bool,
            (4 * (Fintype.card (Fin m → Bool) : ℝ)⁻¹) •
              (if δ k = true ∧ δ l = false then u k * u l else 0) • z k l =
            (4 * ((Fintype.card (Fin m → Bool) : ℝ)⁻¹ *
              ∑ δ : Fin m → Bool, if δ k = true ∧ δ l = false then (1 : ℝ) else 0) *
              (u k * u l)) • z k l := by
          simp_rw [smul_smul]
          rw [← Finset.sum_smul]
          congr 1
          rw [Finset.mul_sum, mul_assoc 4, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun δ _ ↦ ?_
          split_ifs <;> ring
        rw [hrew, hq]; norm_num
    rw [hid, norm_smul, Real.norm_of_nonneg (by positivity), Fintype.expect_eq_sum_div_card,
      div_eq_inv_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (Nat.cast_nonneg _)))
      (by norm_num)
  have hmain_pi := pi_offDiag_centered_le ν hB z hz_diag hcoord_bdd hmean0
  have hlhs_eq : ∫ ω, ‖∑ i, ∑ j, (ξ i ω * ξ j ω) • x i j‖ ∂μ =
      ∫ u, ‖∑ k, ∑ l, (u k * u l) • z k l‖ ∂piM := by
    have hc : Continuous (fun u : Fin m → ℝ ↦ ‖∑ k, ∑ l, (u k * u l) • z k l‖) :=
      continuous_norm.comp (continuous_sum_local _ fun k _ ↦
        continuous_sum_local _ fun l _ ↦
          ((continuous_apply k).mul (continuous_apply l)).smul continuous_const)
    rw [← hmap, integral_map hvec_m.aemeasurable hc.aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only; congr 1; rw [← e.symm.sum_comp]
    exact Finset.sum_congr rfl fun k _ ↦ (e.symm.sum_comp _).symm
  have hrhs_eq : ∫ p, ‖∑ i, ∑ j, (ξ i p.1 * ξ j p.2) • x i j‖ ∂(μ.prod μ) =
      ∫ q, ‖∑ k, ∑ l, (q.1 k * q.2 l) • z k l‖ ∂(piM.prod piM) := by
    have hprod_map :
        (μ.prod μ).map (Prod.map (fun ω k ↦ η k ω) (fun ω k ↦ η k ω)) = piM.prod piM := by
      rw [← Measure.map_prod_map _ _ hvec_m hvec_m, hmap]
    have hc : Continuous (fun q : (Fin m → ℝ) × (Fin m → ℝ) ↦
        ‖∑ k, ∑ l, (q.1 k * q.2 l) • z k l‖) :=
      continuous_norm.comp (continuous_sum_local _ fun k _ ↦
        continuous_sum_local _ fun l _ ↦
          (((continuous_apply k).comp continuous_fst).mul
            ((continuous_apply l).comp continuous_snd)).smul continuous_const)
    rw [← hprod_map, integral_map (hvec_m.prodMap hvec_m).aemeasurable hc.aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ⟨ω₁, ω₂⟩ ↦ ?_)
    dsimp only; congr 1; rw [← e.symm.sum_comp]
    exact Finset.sum_congr rfl fun k _ ↦ (e.symm.sum_comp _).symm
  rw [hlhs_eq, hrhs_eq]
  exact hmain_pi

private lemma integrable_bilin_norm {I Ω E : Type*} [Fintype I] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : I → I → E) {C : ℝ} (hC : 0 ≤ C) (f g : I → Ω → ℝ)
    (hf_m : ∀ i, Measurable (f i)) (hg_m : ∀ j, Measurable (g j))
    (hf_b : ∀ i, ∀ᵐ ω ∂μ, |f i ω| ≤ C) (hg_b : ∀ j, ∀ᵐ ω ∂μ, |g j ω| ≤ C) :
    Integrable (fun ω ↦ ‖∑ i, ∑ j, (f i ω * g j ω) • x i j‖) μ := by
  classical
  let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  let m : ℕ := Fintype.card I
  let Φ : (Fin m → ℝ) × (Fin m → ℝ) → ℝ := fun pq ↦
    ‖∑ k : Fin m, ∑ l : Fin m, (pq.1 k * pq.2 l) • x (e.symm k) (e.symm l)‖
  let ψ : Ω → (Fin m → ℝ) × (Fin m → ℝ) := fun ω ↦
    (fun k ↦ f (e.symm k) ω, fun l ↦ g (e.symm l) ω)
  have hc_phi : Continuous Φ :=
    continuous_norm.comp (continuous_sum_local _ fun k _ ↦
      continuous_sum_local _ fun l _ ↦
        (((continuous_apply k).comp continuous_fst).mul
          ((continuous_apply l).comp continuous_snd)).smul continuous_const)
  have hm_psi : Measurable ψ :=
    (Measurable.of_eval fun k ↦ hf_m (e.symm k)).prodMk
      (Measurable.of_eval fun l ↦ hg_m (e.symm l))
  have hm_f : Measurable (fun ω ↦ ‖∑ i, ∑ j, (f i ω * g j ω) • x i j‖) := by
    have hfun : (fun ω ↦ ‖∑ i, ∑ j, (f i ω * g j ω) • x i j‖) = Φ ∘ ψ := by
      funext ω; dsimp only [Function.comp_apply, Φ, ψ]
      congr 1; rw [← e.symm.sum_comp]
      exact Finset.sum_congr rfl fun k _ ↦ (e.symm.sum_comp _).symm
    rw [hfun]
    exact hc_phi.measurable.comp hm_psi
  refine Integrable.of_bound hm_f.aestronglyMeasurable (∑ i : I, ∑ j : I, C ^ 2 * ‖x i j‖) ?_
  filter_upwards [ae_all_iff.mpr hf_b, ae_all_iff.mpr hg_b] with ω h1 h2
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_))
  rw [norm_smul, Real.norm_eq_abs, abs_mul, sq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (h1 i) (h2 j) (abs_nonneg _) hC) (norm_nonneg _)

private lemma offDiag_centered_prod_le_four_mul {I Ω E : Type*} [Fintype I]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : I → I → E) {B D : ℝ} (h2B : 0 ≤ 2 * B)
    {ξ : I → Ω → ℝ} (m : I → ℝ)
    (hη_meas : ∀ i, Measurable (fun ω ↦ ξ i ω - m i))
    (hη_bdd : ∀ i, ∀ᵐ ω ∂μ, |ξ i ω - m i| ≤ 2 * B)
    (hprod_int : Integrable (fun q : Ω × Ω ↦ ‖∑ i, ∑ j, (ξ i q.1 * ξ j q.2) • x i j‖) (μ.prod μ))
    (hi_ξm : Integrable (fun ω ↦ ‖∑ i, ∑ j, (ξ i ω * m j) • x i j‖) μ)
    (hi_mξ : Integrable (fun ω ↦ ‖∑ i, ∑ j, (m i * ξ j ω) • x i j‖) μ)
    (hD_eq : ∫ q, ‖∑ i, ∑ j, (ξ i q.1 * ξ j q.2) • x i j‖ ∂(μ.prod μ) = D)
    (hT2 : ∫ ω, ‖∑ i, ∑ j, (ξ i ω * m j) • x i j‖ ∂μ ≤ D)
    (hT2_sym : ∫ ω, ‖∑ i, ∑ j, (m i * ξ j ω) • x i j‖ ∂μ ≤ D)
    (hmm : ‖∑ i, ∑ j, (m i * m j) • x i j‖ ≤ D) :
    ∫ p, ‖∑ i, ∑ j, ((ξ i p.1 - m i) * (ξ j p.2 - m j)) • x i j‖ ∂(μ.prod μ) ≤ 4 * D := by
  let η : I → Ω → ℝ := fun i ω ↦ ξ i ω - m i
  have hpt (p : Ω × Ω) : ‖∑ i, ∑ j, (η i p.1 * η j p.2) • x i j‖ ≤
      ‖∑ i, ∑ j, (ξ i p.1 * ξ j p.2) • x i j‖ + ‖∑ i, ∑ j, (ξ i p.1 * m j) • x i j‖ +
        ‖∑ i, ∑ j, (m i * ξ j p.2) • x i j‖ + ‖∑ i, ∑ j, (m i * m j) • x i j‖ := by
    have heq : ∑ i, ∑ j, (η i p.1 * η j p.2) • x i j =
        ((∑ i, ∑ j, (ξ i p.1 * ξ j p.2) • x i j) - ∑ i, ∑ j, (ξ i p.1 * m j) • x i j) -
          (∑ i, ∑ j, (m i * ξ j p.2) • x i j) + ∑ i, ∑ j, (m i * m j) • x i j := by
      simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← sub_smul, ← add_smul]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1; dsimp only [η]; ring
    rw [heq]
    linarith [norm_add_le
      (((∑ i, ∑ j, (ξ i p.1 * ξ j p.2) • x i j) - ∑ i, ∑ j, (ξ i p.1 * m j) • x i j) -
        ∑ i, ∑ j, (m i * ξ j p.2) • x i j)
      (∑ i, ∑ j, (m i * m j) • x i j),
      norm_sub_le ((∑ i, ∑ j, (ξ i p.1 * ξ j p.2) • x i j) - ∑ i, ∑ j, (ξ i p.1 * m j) • x i j)
        (∑ i, ∑ j, (m i * ξ j p.2) • x i j),
      norm_sub_le (∑ i, ∑ j, (ξ i p.1 * ξ j p.2) • x i j)
        (∑ i, ∑ j, (ξ i p.1 * m j) • x i j)]
  have hη_prod_int := integrable_bilin_norm (μ := μ.prod μ) x h2B
    (fun i p ↦ η i p.1) (fun j p ↦ η j p.2)
    (fun i ↦ (hη_meas i).comp measurable_fst) (fun j ↦ (hη_meas j).comp measurable_snd)
    (fun i ↦ (MeasureTheory.measurePreserving_fst (μ := μ)
      (ν := μ)).quasiMeasurePreserving.tendsto_ae.eventually (hη_bdd i))
    (fun j ↦ (MeasureTheory.measurePreserving_snd (μ := μ)
      (ν := μ)).quasiMeasurePreserving.tendsto_ae.eventually (hη_bdd j))
  have hi2 := hi_ξm.comp_fst μ
  have hi3 := hi_mξ.comp_snd μ
  have hi4 : Integrable (fun _ : Ω × Ω ↦ ‖∑ i, ∑ j, (m i * m j) • x i j‖) (μ.prod μ) :=
    integrable_const _
  have hint := integral_mono hη_prod_int (((hprod_int.add hi2).add hi3).add hi4) hpt
  dsimp only [Pi.add_apply] at hint
  have hfst : ∫ q : Ω × Ω, ‖∑ i, ∑ j, (ξ i q.1 * m j) • x i j‖ ∂(μ.prod μ) =
      ∫ ω₁, ‖∑ i, ∑ j, (ξ i ω₁ * m j) • x i j‖ ∂μ := by
    simpa using integral_fun_fst (μ := μ) (ν := μ)
      (fun ω₁ ↦ ‖∑ i, ∑ j, (ξ i ω₁ * m j) • x i j‖)
  have hsnd : ∫ q : Ω × Ω, ‖∑ i, ∑ j, (m i * ξ j q.2) • x i j‖ ∂(μ.prod μ) =
      ∫ ω₂, ‖∑ i, ∑ j, (m i * ξ j ω₂) • x i j‖ ∂μ := by
    simpa using integral_fun_snd (μ := μ) (ν := μ)
      (fun ω₂ ↦ ‖∑ i, ∑ j, (m i * ξ j ω₂) • x i j‖)
  rw [integral_add (by exact (hprod_int.add hi2).add hi3) hi4,
    integral_add (by exact hprod_int.add hi2) hi3,
    integral_add hprod_int hi2, hfst, hsnd, integral_const] at hint
  simp only [probReal_univ, one_smul] at hint
  linarith

/-- **Bourgain–Tzafriri off-diagonal decoupling (`20` constant, uncentered).** For mutually
independent bounded real random variables `ξ : I → Ω → ℝ` (not assumed mean-zero) and any
off-diagonal Banach-space array `x : I → I → E` (`∀ i, x i i = 0`),
`∫ ω, ‖∑ i, ∑ j, (ξ_i(ω) ξ_j(ω)) • x_{ij}‖ ∂μ ≤
  20 * ∫ p, ‖∑ i, ∑ j, (ξ_i(p.1) ξ_j(p.2)) • x_{ij}‖ ∂(μ.prod μ)`. -/
theorem bourgain_tzafriri_offDiag_le {I Ω E : Type*} [Fintype I]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ξ : I → Ω → ℝ} (hξ_ind : iIndepFun ξ μ) (hξ_meas : ∀ i, Measurable (ξ i))
    {B : ℝ} (hB : 0 ≤ B) (hξ_bdd : ∀ i, ∀ᵐ ω ∂μ, |ξ i ω| ≤ B)
    {x : I → I → E} (hx_diag : ∀ i, x i i = 0) :
    ∫ ω, ‖∑ i, ∑ j, (ξ i ω * ξ j ω) • x i j‖ ∂μ ≤
      20 * ∫ p, ‖∑ i, ∑ j, (ξ i p.1 * ξ j p.2) • x i j‖ ∂(μ.prod μ) := by
  let m : I → ℝ := fun i ↦ ∫ ω, ξ i ω ∂μ
  let η : I → Ω → ℝ := fun i ω ↦ ξ i ω - m i
  have h2B : 0 ≤ 2 * B := by positivity
  have hξ_int (i : I) : Integrable (ξ i) μ :=
    Integrable.of_bound (hξ_meas i).aestronglyMeasurable B
      (by filter_upwards [hξ_bdd i] with ω hω; simpa [Real.norm_eq_abs] using hω)
  have hm_bdd (i : I) : |m i| ≤ B := by
    have h1 : ‖∫ ω, ξ i ω ∂μ‖ ≤ ∫ ω, ‖ξ i ω‖ ∂μ := norm_integral_le_integral_norm _
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (by
      have := integral_mono_ae (hξ_int i).norm (integrable_const B)
        (by filter_upwards [hξ_bdd i] with ω hω; simpa [Real.norm_eq_abs] using hω)
      simpa using this)
  have hη_ind : iIndepFun η μ :=
    hξ_ind.comp (fun i r ↦ r - m i) (fun i ↦ measurable_id.sub_const (m i))
  have hη_meas (i : I) : Measurable (η i) := (hξ_meas i).sub_const (m i)
  have hη_bdd (i : I) : ∀ᵐ ω ∂μ, |η i ω| ≤ 2 * B := by
    filter_upwards [hξ_bdd i] with ω hω
    calc |ξ i ω - m i| ≤ |ξ i ω| + |m i| := abs_sub _ _
      _ ≤ B + B := add_le_add hω (hm_bdd i)
      _ = 2 * B := by ring
  have hξ_2B (i : I) : ∀ᵐ ω ∂μ, |ξ i ω| ≤ 2 * B := (hξ_bdd i).mono fun _ h ↦ by linarith
  have hm_2B (i : I) : ∀ᵐ _ω ∂μ, |m i| ≤ 2 * B :=
    Filter.Eventually.of_forall fun _ ↦ by linarith [hm_bdd i]
  have hη_mean (i : I) : ∫ ω, η i ω ∂μ = 0 := by
    dsimp only [η]
    rw [integral_sub (hξ_int i) (integrable_const (m i)), integral_const, probReal_univ,
      smul_eq_mul, one_mul, sub_self]
  set D : ℝ := ∫ p, ‖∑ i, ∑ j, (ξ i p.1 * ξ j p.2) • x i j‖ ∂(μ.prod μ)
  have hD_nn : 0 ≤ D := integral_nonneg fun _ ↦ norm_nonneg _
  have hprod_int := integrable_bilin_norm (μ := μ.prod μ) x h2B
    (fun i p ↦ ξ i p.1) (fun j p ↦ ξ j p.2)
    (fun i ↦ (hξ_meas i).comp measurable_fst) (fun j ↦ (hξ_meas j).comp measurable_snd)
    (fun i ↦ (MeasureTheory.measurePreserving_fst (μ := μ)
      (ν := μ)).quasiMeasurePreserving.tendsto_ae.eventually (hξ_2B i))
    (fun j ↦ (MeasureTheory.measurePreserving_snd (μ := μ)
      (ν := μ)).quasiMeasurePreserving.tendsto_ae.eventually (hξ_2B j))
  have hi_ξm := integrable_bilin_norm x h2B ξ (fun j _ ↦ m j) hξ_meas
    (fun _ ↦ measurable_const) hξ_2B hm_2B
  have hi_mξ := integrable_bilin_norm x h2B (fun i _ ↦ m i) ξ
    (fun _ ↦ measurable_const) hξ_meas hm_2B hξ_2B
  have hswap_r (f : I → ℝ) (g : I → ℝ) :
      ∑ i, ∑ j, (f i * g j) • x i j = ∑ j, g j • ∑ i, f i • x i j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, mul_comm]
  have hswap_l (f : I → ℝ) (g : I → ℝ) :
      ∑ i, ∑ j, (f i * g j) • x i j = ∑ i, f i • ∑ j, g j • x i j := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul]
  have hT2 : ∫ ω, ‖∑ i, ∑ j, (ξ i ω * m j) • x i j‖ ∂μ ≤ D := by
    have hpt : ∀ᵐ ω ∂μ, ‖∑ i, ∑ j, (ξ i ω * m j) • x i j‖ ≤
        ∫ ω', ‖∑ i, ∑ j, (ξ i ω * ξ j ω') • x i j‖ ∂μ := by
      filter_upwards [hprod_int.prod_right_ae] with ω hω_int
      simp_rw [hswap_r (fun i ↦ ξ i ω)] at hω_int ⊢
      exact norm_sum_integral_smul_le Finset.univ (fun j _ ↦ hξ_int j)
        (fun j ↦ ∑ i, ξ i ω • x i j) hω_int
    exact (integral_mono_ae hi_ξm hprod_int.integral_prod_left hpt).trans_eq
      (integral_prod _ hprod_int).symm
  have hT2_sym : ∫ ω, ‖∑ i, ∑ j, (m i * ξ j ω) • x i j‖ ∂μ ≤ D := by
    have hpt : ∀ᵐ ω ∂μ, ‖∑ i, ∑ j, (m i * ξ j ω) • x i j‖ ≤
        ∫ ω', ‖∑ i, ∑ j, (ξ i ω' * ξ j ω) • x i j‖ ∂μ := by
      filter_upwards [hprod_int.prod_left_ae] with ω hω_int
      simp_rw [hswap_l _ (fun j ↦ ξ j ω)] at hω_int ⊢
      exact norm_sum_integral_smul_le Finset.univ (fun i _ ↦ hξ_int i)
        (fun i ↦ ∑ j, ξ j ω • x i j) hω_int
    exact (integral_mono_ae hi_mξ hprod_int.integral_prod_right hpt).trans_eq
      (integral_prod_symm _ hprod_int).symm
  have hmm : ‖∑ i, ∑ j, (m i * m j) • x i j‖ ≤ D := by
    have hi_m := hi_ξm
    simp_rw [hswap_l _ m] at hi_m
    have hstep : ‖∑ i, ∑ j, (m i * m j) • x i j‖ ≤ ∫ ω, ‖∑ i, ξ i ω • ∑ j, m j • x i j‖ ∂μ := by
      rw [hswap_l m m]
      exact norm_sum_integral_smul_le Finset.univ (fun i _ ↦ hξ_int i)
        (fun i ↦ ∑ j, m j • x i j) hi_m
    refine hstep.trans ?_
    simp_rw [← hswap_l _ m]
    exact hT2
  have hi_mη := integrable_bilin_norm x h2B (fun i _ ↦ m i) η
    (fun _ ↦ measurable_const) hη_meas hm_2B hη_bdd
  have hT3 : ∫ ω, ‖∑ i, ∑ j, (m i * η j ω) • x i j‖ ∂μ ≤ 2 * D := by
    have hpt (ω : Ω) : ‖∑ i, ∑ j, (m i * η j ω) • x i j‖ ≤
        ‖∑ i, ∑ j, (m i * ξ j ω) • x i j‖ + ‖∑ i, ∑ j, (m i * m j) • x i j‖ := by
      have heq : ∑ i, ∑ j, (m i * η j ω) • x i j =
          (∑ i, ∑ j, (m i * ξ j ω) • x i j) - ∑ i, ∑ j, (m i * m j) • x i j := by
        simp_rw [η, mul_sub, sub_smul, Finset.sum_sub_distrib]
      rw [heq]; exact norm_sub_le _ _
    have hc_int : Integrable (fun _ : Ω ↦ ‖∑ i, ∑ j, (m i * m j) • x i j‖) μ :=
      integrable_const _
    have hint := integral_mono hi_mη (hi_mξ.add hc_int) hpt
    dsimp only [Pi.add_apply] at hint
    rw [integral_add hi_mξ hc_int, integral_const, probReal_univ, smul_eq_mul, one_mul] at hint
    linarith
  have hT1_dec : ∫ p, ‖∑ i, ∑ j, (η i p.1 * η j p.2) • x i j‖ ∂(μ.prod μ) ≤ 4 * D :=
    offDiag_centered_prod_le_four_mul x h2B m hη_meas hη_bdd
      hprod_int hi_ξm hi_mξ rfl hT2 hT2_sym hmm
  have hT1 : ∫ ω, ‖∑ i, ∑ j, (η i ω * η j ω) • x i j‖ ∂μ ≤ 16 * D := by
    have hc := bourgain_tzafriri_offDiag_centered_le hη_ind hη_meas h2B hη_bdd hη_mean hx_diag
    linarith
  have hsplit_pt (ω : Ω) : ‖∑ i, ∑ j, (ξ i ω * ξ j ω) • x i j‖ ≤
      ‖∑ i, ∑ j, (η i ω * η j ω) • x i j‖ + ‖∑ i, ∑ j, (ξ i ω * m j) • x i j‖ +
        ‖∑ i, ∑ j, (m i * η j ω) • x i j‖ := by
    have heq : ∑ i, ∑ j, (ξ i ω * ξ j ω) • x i j =
        (∑ i, ∑ j, (η i ω * η j ω) • x i j) + (∑ i, ∑ j, (ξ i ω * m j) • x i j) +
          ∑ i, ∑ j, (m i * η j ω) • x i j := by
      simp_rw [← Finset.sum_add_distrib, ← add_smul]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1; dsimp only [η]; ring
    rw [heq]
    linarith [norm_add_le
      ((∑ i, ∑ j, (η i ω * η j ω) • x i j) + ∑ i, ∑ j, (ξ i ω * m j) • x i j)
      (∑ i, ∑ j, (m i * η j ω) • x i j),
      norm_add_le (∑ i, ∑ j, (η i ω * η j ω) • x i j) (∑ i, ∑ j, (ξ i ω * m j) • x i j)]
  have hi_ξξ := integrable_bilin_norm x h2B ξ ξ hξ_meas hξ_meas hξ_2B hξ_2B
  have hi_ηη := integrable_bilin_norm x h2B η η hη_meas hη_meas hη_bdd hη_bdd
  have htot := integral_mono hi_ξξ ((hi_ηη.add hi_ξm).add hi_mη) hsplit_pt
  dsimp only [Pi.add_apply] at htot
  rw [integral_add (by exact hi_ηη.add hi_ξm) hi_mη, integral_add hi_ηη hi_ξm] at htot
  linarith

end Decoupling

/-! ### 2. Talagrand's Rademacher Contraction Inequality -/

section Contraction

private lemma sup_contraction_single {T : Type*} [Fintype T] [Nonempty T]
    (g h : T → ℝ) {ψ : ℝ → ℝ} (hψ : ∀ u v : ℝ, |ψ u - ψ v| ≤ |u - v|) :
    ((Finset.univ.sup' Finset.univ_nonempty fun t ↦ g t + ψ (h t)) +
      (Finset.univ.sup' Finset.univ_nonempty fun t ↦ g t - ψ (h t))) / 2 ≤
      ((Finset.univ.sup' Finset.univ_nonempty fun t ↦ g t + h t) +
        (Finset.univ.sup' Finset.univ_nonempty fun t ↦ g t - h t)) / 2 := by
  set R : ℝ := (Finset.univ.sup' Finset.univ_nonempty fun t ↦ g t + h t) +
    (Finset.univ.sup' Finset.univ_nonempty fun t ↦ g t - h t)
  suffices hpair : ∀ t₁ t₂ : T, (g t₁ + ψ (h t₁)) + (g t₂ - ψ (h t₂)) ≤ R by
    have h1 : (Finset.univ.sup' Finset.univ_nonempty fun t ↦ g t + ψ (h t)) ≤
        R - (Finset.univ.sup' Finset.univ_nonempty fun t ↦ g t - ψ (h t)) := by
      refine Finset.sup'_le Finset.univ_nonempty _ fun t₁ _ ↦ ?_
      rw [le_sub_iff_add_le', ← le_sub_iff_add_le]
      refine Finset.sup'_le Finset.univ_nonempty _ fun t₂ _ ↦ ?_
      linarith [hpair t₁ t₂]
    linarith
  intro t₁ t₂
  have hlip := hψ (h t₁) (h t₂)
  rcases le_total (h t₂) (h t₁) with hle | hle
  · have hd : ψ (h t₁) - ψ (h t₂) ≤ h t₁ - h t₂ :=
      (le_abs_self _).trans (hlip.trans_eq (abs_of_nonneg (sub_nonneg.mpr hle)))
    have hs1 := Finset.le_sup' (fun t ↦ g t + h t) (Finset.mem_univ t₁)
    have hs2 := Finset.le_sup' (fun t ↦ g t - h t) (Finset.mem_univ t₂)
    dsimp only [R]; linarith
  · have hd : ψ (h t₁) - ψ (h t₂) ≤ h t₂ - h t₁ :=
      (le_abs_self _).trans (hlip.trans_eq
        (by rw [abs_sub_comm]; exact abs_of_nonneg (sub_nonneg.mpr hle)))
    have hs1 := Finset.le_sup' (fun t ↦ g t + h t) (Finset.mem_univ t₂)
    have hs2 := Finset.le_sup' (fun t ↦ g t - h t) (Finset.mem_univ t₁)
    dsimp only [R]; linarith

/-- **Talagrand's Rademacher contraction inequality.** For finite `[Fintype T] [Nonempty T]`,
`[Fintype ι] [DecidableEq ι]`, offset `g : T → ℝ`, array `a : ι → T → ℝ`, and `1`-Lipschitz maps
`φ : ι → ℝ → ℝ`,
`𝔼_ε sup_t (g t + ∑_i ε_i φ_i(a_i t)) ≤ 𝔼_ε sup_t (g t + ∑_i ε_i a_i t)`. -/
theorem rademacher_contraction_sup {T ι : Type*} [Fintype T] [Nonempty T]
    [Fintype ι] [DecidableEq ι] (g : T → ℝ) (a : ι → T → ℝ)
    {φ : ι → ℝ → ℝ} (hφ : ∀ i u v, |φ i u - φ i v| ≤ |u - v|) :
    (𝔼 ε : ι → ℤˣ, Finset.univ.sup' Finset.univ_nonempty
        fun t ↦ g t + ∑ i, (ε i : ℝ) * φ i (a i t)) ≤
      𝔼 ε : ι → ℤˣ, Finset.univ.sup' Finset.univ_nonempty
        fun t ↦ g t + ∑ i, (ε i : ℝ) * a i t := by
  have hfin : ∀ (m : ℕ) (g₀ : T → ℝ) (b : Fin m → T → ℝ) (ψ : Fin m → ℝ → ℝ),
      (∀ j u v, |ψ j u - ψ j v| ≤ |u - v|) →
        (𝔼 ε : Fin m → ℤˣ, Finset.univ.sup' Finset.univ_nonempty
            fun t ↦ g₀ t + ∑ j, (ε j : ℝ) * ψ j (b j t)) ≤
          𝔼 ε : Fin m → ℤˣ, Finset.univ.sup' Finset.univ_nonempty
            fun t ↦ g₀ t + ∑ j, (ε j : ℝ) * b j t := by
    intro m
    induction m with
    | zero => intro g₀ b ψ _; simp
    | succ m ih =>
      intro g₀ b ψ hψ
      rw [TauCeti.expect_fin_cons, TauCeti.expect_fin_cons]
      have hstep1 : (𝔼 δ : Fin m → ℤˣ,
          ((Finset.univ.sup' Finset.univ_nonempty fun t ↦
              g₀ t + ∑ j : Fin (m + 1),
                (Fin.cons (α := fun _ ↦ ℤˣ) 1 δ j : ℝ) * ψ j (b j t)) +
            (Finset.univ.sup' Finset.univ_nonempty fun t ↦
              g₀ t + ∑ j : Fin (m + 1),
                (Fin.cons (α := fun _ ↦ ℤˣ) (-1) δ j : ℝ) * ψ j (b j t))) / 2) ≤
          𝔼 δ : Fin m → ℤˣ,
            ((Finset.univ.sup' Finset.univ_nonempty fun t ↦
                (g₀ t + b 0 t) + ∑ j : Fin m, (δ j : ℝ) * ψ j.succ (b j.succ t)) +
              (Finset.univ.sup' Finset.univ_nonempty fun t ↦
                (g₀ t - b 0 t) + ∑ j : Fin m, (δ j : ℝ) * ψ j.succ (b j.succ t))) / 2 := by
        refine Finset.expect_le_expect fun δ _ ↦ ?_
        have hrew1 (t : T) :
            g₀ t + ∑ j : Fin (m + 1), (Fin.cons (α := fun _ ↦ ℤˣ) 1 δ j : ℝ) * ψ j (b j t) =
              (g₀ t + ∑ j : Fin m, (δ j : ℝ) * ψ j.succ (b j.succ t)) + ψ 0 (b 0 t) := by
          rw [Fin.sum_univ_succ]; simp; ring
        have hrew2 (t : T) :
            g₀ t + ∑ j : Fin (m + 1), (Fin.cons (α := fun _ ↦ ℤˣ) (-1) δ j : ℝ) * ψ j (b j t) =
              (g₀ t + ∑ j : Fin m, (δ j : ℝ) * ψ j.succ (b j.succ t)) - ψ 0 (b 0 t) := by
          rw [Fin.sum_univ_succ]; simp; ring
        simp_rw [hrew1, hrew2]
        refine (sup_contraction_single
          (fun t ↦ g₀ t + ∑ j : Fin m, (δ j : ℝ) * ψ j.succ (b j.succ t))
          (b 0) (hψ 0)).trans_eq ?_
        congr 2 <;> [congr 1; congr 1] <;> ext t <;> ring
      refine hstep1.trans ?_
      simp_rw [div_eq_mul_inv, add_mul, Finset.expect_add_distrib, ← Finset.expect_mul]
      have hi1 := ih (fun t ↦ g₀ t + b 0 t) (fun j ↦ b j.succ) (fun j ↦ ψ j.succ)
        (fun j ↦ hψ j.succ)
      have hi2 := ih (fun t ↦ g₀ t - b 0 t) (fun j ↦ b j.succ) (fun j ↦ ψ j.succ)
        (fun j ↦ hψ j.succ)
      have hrhs1 : (𝔼 δ : Fin m → ℤˣ, Finset.univ.sup' Finset.univ_nonempty fun t ↦
            (g₀ t + b 0 t) + ∑ j : Fin m, (δ j : ℝ) * b j.succ t) =
          𝔼 δ : Fin m → ℤˣ, Finset.univ.sup' Finset.univ_nonempty fun t ↦
            g₀ t + ∑ j : Fin (m + 1), (Fin.cons (α := fun _ ↦ ℤˣ) 1 δ j : ℝ) * b j t := by
        refine Finset.expect_congr rfl fun δ _ ↦ ?_
        congr 1; ext t; rw [Fin.sum_univ_succ]; simp; ring
      have hrhs2 : (𝔼 δ : Fin m → ℤˣ, Finset.univ.sup' Finset.univ_nonempty fun t ↦
            (g₀ t - b 0 t) + ∑ j : Fin m, (δ j : ℝ) * b j.succ t) =
          𝔼 δ : Fin m → ℤˣ, Finset.univ.sup' Finset.univ_nonempty fun t ↦
            g₀ t + ∑ j : Fin (m + 1), (Fin.cons (α := fun _ ↦ ℤˣ) (-1) δ j : ℝ) * b j t := by
        refine Finset.expect_congr rfl fun δ _ ↦ ?_
        congr 1; ext t; rw [Fin.sum_univ_succ]; simp; ring
      rw [hrhs1] at hi1
      rw [hrhs2] at hi2
      linarith
  let e := Fintype.equivFin ι
  have h := hfin (Fintype.card ι) g (fun j ↦ a (e.symm j)) (fun j ↦ φ (e.symm j))
    (fun j ↦ hφ (e.symm j))
  have hlhs : (𝔼 ε : Fin (Fintype.card ι) → ℤˣ, Finset.univ.sup' Finset.univ_nonempty
        fun t ↦ g t + ∑ j, (ε j : ℝ) * φ (e.symm j) (a (e.symm j) t)) =
      𝔼 ε : ι → ℤˣ, Finset.univ.sup' Finset.univ_nonempty
        fun t ↦ g t + ∑ i, (ε i : ℝ) * φ i (a i t) := by
    refine Fintype.expect_equiv (e.symm.arrowCongr (Equiv.refl ℤˣ)) _ _ fun δ ↦ ?_
    congr 1; ext t; congr 1
    rw [← e.symm.sum_comp (fun i ↦ (((e.symm.arrowCongr (Equiv.refl ℤˣ)) δ i : ℤˣ) : ℝ) *
      φ i (a i t))]
    exact Finset.sum_congr rfl fun j _ ↦ by simp
  have hrhs : (𝔼 ε : Fin (Fintype.card ι) → ℤˣ, Finset.univ.sup' Finset.univ_nonempty
        fun t ↦ g t + ∑ j, (ε j : ℝ) * a (e.symm j) t) =
      𝔼 ε : ι → ℤˣ, Finset.univ.sup' Finset.univ_nonempty
        fun t ↦ g t + ∑ i, (ε i : ℝ) * a i t := by
    refine Fintype.expect_equiv (e.symm.arrowCongr (Equiv.refl ℤˣ)) _ _ fun δ ↦ ?_
    congr 1; ext t; congr 1
    rw [← e.symm.sum_comp (fun i ↦ (((e.symm.arrowCongr (Equiv.refl ℤˣ)) δ i : ℤˣ) : ℝ) *
      a i t)]
    exact Finset.sum_congr rfl fun j _ ↦ by simp
  rwa [hlhs, hrhs] at h

/-- **One-sided `ℓ_∞ → ℓ_1` Rademacher absolute-value contraction.** For `y : ι → κ → ℝ`,
`𝔼_ε sup_{x ∈ {-1, 1}^κ} (∑_i ε_i |∑_j y_{ij} x_j|) ≤ 𝔼_ε ∑_j |∑_i ε_i y_{ij}|`. -/
theorem rademacher_sup_inner_abs_le_l1 {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (y : ι → κ → ℝ) :
    (𝔼 ε : ι → ℤˣ, Finset.univ.sup' Finset.univ_nonempty
        fun x : κ → ℤˣ ↦ ∑ i : ι, (ε i : ℝ) * |∑ j : κ, y i j * (x j : ℝ)|) ≤
      𝔼 ε : ι → ℤˣ, ∑ j : κ, |∑ i : ι, (ε i : ℝ) * y i j| := by
  let a : ι → (κ → ℤˣ) → ℝ := fun i x ↦ ∑ j : κ, y i j * (x j : ℝ)
  have hlip : ∀ (_ : ι) (u v : ℝ), abs (|u| - |v|) ≤ |u - v| :=
    fun _ u v ↦ abs_abs_sub_abs_le_abs_sub u v
  have h1 := rademacher_contraction_sup (T := κ → ℤˣ) (fun _ ↦ 0) a hlip
  simp only [zero_add] at h1
  refine h1.trans (Finset.expect_le_expect fun ε _ ↦ ?_)
  refine Finset.sup'_le Finset.univ_nonempty _ fun x _ ↦ ?_
  dsimp only [a]
  have hswap : ∑ i : ι, (ε i : ℝ) * (∑ j : κ, y i j * (x j : ℝ)) =
      ∑ j : κ, (∑ i : ι, (ε i : ℝ) * y i j) * (x j : ℝ) := by
    rw [Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hswap]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rcases Int.units_eq_one_or (x j) with hx1 | hxm1
  · rw [hx1, Units.val_one, Int.cast_one, mul_one]; exact le_abs_self _
  · rw [hxm1, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, mul_neg_one]
    exact neg_le_abs _

/-- **Two-sided `ℓ_∞ → ℓ_1` Rademacher absolute-value contraction.** For `y : ι → κ → ℝ`,
`𝔼_ε sup_{x ∈ {-1, 1}^κ} |∑_i ε_i |∑_j y_{ij} x_j|| ≤ 2 * 𝔼_ε ∑_j |∑_i ε_i y_{ij}|`. -/
theorem rademacher_sup_abs_inner_le_l1 {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (y : ι → κ → ℝ) :
    (𝔼 ε : ι → ℤˣ, Finset.univ.sup' Finset.univ_nonempty
        fun x : κ → ℤˣ ↦ abs (∑ i : ι, (ε i : ℝ) * |∑ j : κ, y i j * (x j : ℝ)|)) ≤
      2 * 𝔼 ε : ι → ℤˣ, ∑ j : κ, |∑ i : ι, (ε i : ℝ) * y i j| := by
  let a : ι → Option (κ → ℤˣ) → ℝ := fun i t ↦
    match t with
    | none => 0
    | some x => ∑ j : κ, y i j * (x j : ℝ)
  have hlip : ∀ (_ : ι) (u v : ℝ), abs (|u| - |v|) ≤ |u - v| :=
    fun _ u v ↦ abs_abs_sub_abs_le_abs_sub u v
  have h1 := rademacher_contraction_sup (T := Option (κ → ℤˣ)) (fun _ ↦ 0) a hlip
  simp only [zero_add] at h1
  have hsup_nn (ε : ι → ℤˣ) :
      0 ≤ Finset.univ.sup' Finset.univ_nonempty
        fun t : Option (κ → ℤˣ) ↦ ∑ i : ι, (ε i : ℝ) * |a i t| := by
    have hz : (0 : ℝ) = ∑ i : ι, (ε i : ℝ) * |a i none| := by simp [a]
    rw [hz]
    exact Finset.le_sup' (fun t : Option (κ → ℤˣ) ↦ ∑ i : ι, (ε i : ℝ) * |a i t|)
      (Finset.mem_univ none)
  have hpt_two (ε : ι → ℤˣ) :
      (Finset.univ.sup' Finset.univ_nonempty
          fun x : κ → ℤˣ ↦ abs (∑ i : ι, (ε i : ℝ) * |∑ j : κ, y i j * (x j : ℝ)|)) ≤
        (Finset.univ.sup' Finset.univ_nonempty
            fun t : Option (κ → ℤˣ) ↦ ∑ i : ι, (ε i : ℝ) * |a i t|) +
          (Finset.univ.sup' Finset.univ_nonempty
            fun t : Option (κ → ℤˣ) ↦ ∑ i : ι, ((-ε i : ℤˣ) : ℝ) * |a i t|) := by
    refine Finset.sup'_le Finset.univ_nonempty _ fun x _ ↦ ?_
    have hpos : ∑ i : ι, (ε i : ℝ) * |∑ j : κ, y i j * (x j : ℝ)| ≤
        Finset.univ.sup' Finset.univ_nonempty
          fun t : Option (κ → ℤˣ) ↦ ∑ i : ι, (ε i : ℝ) * |a i t| :=
      Finset.le_sup' (fun t : Option (κ → ℤˣ) ↦ ∑ i : ι, (ε i : ℝ) * |a i t|)
        (Finset.mem_univ (some x))
    have hneg : -(∑ i : ι, (ε i : ℝ) * |∑ j : κ, y i j * (x j : ℝ)|) ≤
        Finset.univ.sup' Finset.univ_nonempty
          fun t : Option (κ → ℤˣ) ↦ ∑ i : ι, ((-ε i : ℤˣ) : ℝ) * |a i t| := by
      have h := Finset.le_sup'
        (fun t : Option (κ → ℤˣ) ↦ ∑ i : ι, ((-ε i : ℤˣ) : ℝ) * |a i t|)
        (Finset.mem_univ (some x))
      have heq : (∑ i : ι, ((-ε i : ℤˣ) : ℝ) * |a i (some x)|) =
          -(∑ i : ι, (ε i : ℝ) * |∑ j : κ, y i j * (x j : ℝ)|) := by
        simp [a, Finset.sum_neg_distrib]
      linarith
    have hnn1 : 0 ≤ Finset.univ.sup' Finset.univ_nonempty
        fun t : Option (κ → ℤˣ) ↦ ∑ i : ι, ((-ε i : ℤˣ) : ℝ) * |a i t| := hsup_nn (-ε)
    have hnn2 := hsup_nn ε
    rcases le_total 0 (∑ i : ι, (ε i : ℝ) * |∑ j : κ, y i j * (x j : ℝ)|) with h0 | h0
    · rw [abs_of_nonneg h0]; linarith
    · rw [abs_of_nonpos h0]; linarith
  have hneg_inv : (𝔼 ε : ι → ℤˣ, Finset.univ.sup' Finset.univ_nonempty
        fun t : Option (κ → ℤˣ) ↦ ∑ i : ι, ((-ε i : ℤˣ) : ℝ) * |a i t|) =
      𝔼 ε : ι → ℤˣ, Finset.univ.sup' Finset.univ_nonempty
        fun t : Option (κ → ℤˣ) ↦ ∑ i : ι, (ε i : ℝ) * |a i t| :=
    Fintype.expect_equiv (Equiv.neg (ι → ℤˣ)) _ _ fun _ ↦ rfl
  have hsup_l1 (ε : ι → ℤˣ) :
      (Finset.univ.sup' Finset.univ_nonempty
          fun t : Option (κ → ℤˣ) ↦ ∑ i : ι, (ε i : ℝ) * a i t) ≤
        ∑ j : κ, |∑ i : ι, (ε i : ℝ) * y i j| := by
    refine Finset.sup'_le Finset.univ_nonempty _ fun t _ ↦ ?_
    cases t with
    | none =>
      simp only [a, mul_zero, Finset.sum_const_zero]
      exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    | some x =>
      simp only [a]
      have hswap : ∑ i : ι, (ε i : ℝ) * (∑ j : κ, y i j * (x j : ℝ)) =
          ∑ j : κ, (∑ i : ι, (ε i : ℝ) * y i j) * (x j : ℝ) := by
        rw [Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _, Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hswap]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rcases Int.units_eq_one_or (x j) with hx1 | hxm1
      · simp [hx1, le_abs_self]
      · simp [hxm1, neg_le_abs]
  have hstep_two : (𝔼 ε : ι → ℤˣ, Finset.univ.sup' Finset.univ_nonempty
        fun x : κ → ℤˣ ↦ abs (∑ i : ι, (ε i : ℝ) * |∑ j : κ, y i j * (x j : ℝ)|)) ≤
      2 * 𝔼 ε : ι → ℤˣ, Finset.univ.sup' Finset.univ_nonempty
        fun t : Option (κ → ℤˣ) ↦ ∑ i : ι, (ε i : ℝ) * |a i t| := by
    have := Finset.expect_le_expect (s := Finset.univ) fun ε _ ↦ hpt_two ε
    rw [Finset.expect_add_distrib, hneg_inv] at this; linarith
  have hstep_l1 : (𝔼 ε : ι → ℤˣ, Finset.univ.sup' Finset.univ_nonempty
        fun t : Option (κ → ℤˣ) ↦ ∑ i : ι, (ε i : ℝ) * a i t) ≤
      𝔼 ε : ι → ℤˣ, ∑ j : κ, |∑ i : ι, (ε i : ℝ) * y i j| :=
    Finset.expect_le_expect fun ε _ ↦ hsup_l1 ε
  linarith


/-- Non-vacuity witness on nontrivial `Fin 2 → ℝ` verifying both `rademacher_contraction_sup` and
`bourgain_tzafriri_offDiag_le` on genuine nonzero data. -/
theorem exists_decoupling_contraction_witness :
    ∃ (y : Fin 2 → Fin 2 → ℝ) (μ : Measure (Fin 2 → Bool))
      (ξ : Fin 2 → (Fin 2 → Bool) → ℝ) (x : Fin 2 → Fin 2 → ℝ),
      Nontrivial (Fin 2 → ℝ) ∧
      IsProbabilityMeasure μ ∧
      (∀ i, x i i = 0) ∧
      x 0 1 = 1 ∧
      (𝔼 ε : Fin 2 → ℤˣ, Finset.univ.sup' Finset.univ_nonempty
          fun z : Fin 2 → ℤˣ ↦ abs (∑ i : Fin 2, (ε i : ℝ) * |∑ j : Fin 2, y i j * (z j : ℝ)|)) ≤
        2 * (𝔼 ε : Fin 2 → ℤˣ, ∑ j : Fin 2, |∑ i : Fin 2, (ε i : ℝ) * y i j|) ∧
      ∫ ω, ‖∑ i : Fin 2, ∑ j : Fin 2, (ξ i ω * ξ j ω) • x i j‖ ∂μ ≤
        20 * ∫ p, ‖∑ i : Fin 2, ∑ j : Fin 2, (ξ i p.1 * ξ j p.2) • x i j‖ ∂(μ.prod μ) := by
  let y : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = j then 1 else 0
  let μ : Measure (Fin 2 → Bool) := Measure.pi fun _ ↦ Measure.dirac true
  let ξ : Fin 2 → (Fin 2 → Bool) → ℝ := fun _ _ ↦ 1
  let x : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  have hx_diag (i : Fin 2) : x i i = 0 := by fin_cases i <;> simp [x]
  have hξ_ind : iIndepFun ξ μ := by
    have heq : ξ = fun i (ω : Fin 2 → Bool) ↦ (fun _ : Bool ↦ (1 : ℝ)) (ω i) := rfl
    rw [heq]
    exact (iIndepFun_pi fun _ ↦ aemeasurable_id).comp (fun _ _ ↦ (1 : ℝ)) (fun _ ↦ measurable_const)
  have hξ_bdd (i : Fin 2) : ∀ᵐ ω ∂μ, |ξ i ω| ≤ (1 : ℝ) :=
    Filter.Eventually.of_forall fun _ ↦ by simp [ξ]
  have hbt := bourgain_tzafriri_offDiag_le hξ_ind (fun _ ↦ measurable_const) zero_le_one hξ_bdd
    hx_diag
  exact ⟨y, μ, ξ, x, inferInstance, inferInstance, hx_diag, by simp [x],
    rademacher_sup_abs_inner_le_l1 y, hbt⟩

end Contraction

end ProbabilityTheory

end


