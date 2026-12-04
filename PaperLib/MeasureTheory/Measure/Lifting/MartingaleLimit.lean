module

public import PaperLib.MeasureTheory.Measure.Lifting.Defs
public import Mathlib.MeasureTheory.Measure.Trim

import Mathlib.Probability.Martingale.Convergence

/-!
# Countable-Martingale Limit Extension of a Lower Density

This module constructs the countable-limit lower density
`PaperLib.MeasureTheory.LowerDensity.ofCountableLiftingChain` along an increasing sequence of
sub-$\sigma$-algebras equipped with compatible measure liftings on a finite measure space, using
conditional expectations and Lévy's upward martingale convergence theorem.

## Main definitions

- `PaperLib.MeasureTheory.LowerDensity.ofCountableLiftingChain`: lower density on
  $(\Omega, \bigvee_n \mathcal{F}_n, \mu|_{\bigvee_n \mathcal{F}_n})$ generated from a coherent
  countable sequence of sub-$\sigma$-algebra liftings.

## Main results

- `PaperLib.MeasureTheory.LowerDensity.ofCountableLiftingChain_apply_of_mem`: proves that
  `ofCountableLiftingChain` extends the lifting at each finite stage $\mathcal{F}_m$.

## References

- A. Ionescu Tulcea and C. Ionescu Tulcea, *Topics in the Theory of Lifting*, Springer, 1969,
  `doi:10.1007/978-3-642-88507-5`.
- D. H. Fremlin, *Measure Theory, Vol. 4*, Torres Fremlin, 2003.
- V. I. Bogachev, *Measure Theory, Vol. I, II*, Springer, 2007, `doi:10.1007/978-3-540-34514-5`.
-/

public section

open Set Filter MeasureTheory
open scoped ENNReal symmDiff Topology

namespace PaperLib.MeasureTheory

section CountableMartingaleLimit

private abbrev UnitRat : Type := {q : ℚ // 0 ≤ q ∧ q < 1}

private instance instNonemptyUnitRat : Nonempty UnitRat := ⟨⟨0, le_rfl, zero_lt_one⟩⟩

private lemma bddAbove_unitRat_lt (y : ℝ) :
    BddAbove (Set.range fun q : UnitRat ↦ if (q.1 : ℝ) < y then (q.1 : ℝ) else 0) :=
  ⟨1, by
    rintro _ ⟨q, rfl⟩; dsimp only
    by_cases h : (q.1 : ℝ) < y
    · rw [ite_eq_left h]
      exact (by simpa using (Rat.cast_lt (K := ℝ)).mpr q.2.2 : (q.1 : ℝ) < 1).le
    · rw [ite_eq_right h]; exact zero_le_one⟩

private lemma bddAbove_unitRat_mem {Ω : Type*} (S : UnitRat → Set Ω) (x : Ω) :
    BddAbove (Set.range fun q : UnitRat ↦
      @ite ℝ (x ∈ S q) (Classical.propDecidable _) (q.1 : ℝ) 0) :=
  ⟨1, by
    rintro _ ⟨q, rfl⟩; dsimp only
    by_cases h : x ∈ S q
    · rw [ite_eq_left h]
      exact (by simpa using (Rat.cast_lt (K := ℝ)).mpr q.2.2 : (q.1 : ℝ) < 1).le
    · rw [ite_eq_right h]; exact zero_le_one⟩

private lemma iSup_unitRat_cut_eq {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    (⨆ q : UnitRat, if (q.1 : ℝ) < y then (q.1 : ℝ) else 0) = y := by
  refine le_antisymm (ciSup_le fun q ↦ by split_ifs with h <;> [exact h.le; exact hy0]) ?_
  by_contra hnot
  have hlt : (⨆ q : UnitRat, if (q.1 : ℝ) < y then (q.1 : ℝ) else 0) < y := lt_of_not_ge hnot
  set S : ℝ := ⨆ q : UnitRat, if (q.1 : ℝ) < y then (q.1 : ℝ) else 0
  have hS0 : 0 ≤ S := by
    have h0 : (0 : ℝ) ≤ if ((0 : ℚ) : ℝ) < y then ((0 : ℚ) : ℝ) else 0 := by
      split_ifs <;> norm_num
    exact h0.trans (le_ciSup (bddAbove_unitRat_lt y) ⟨0, le_rfl, zero_lt_one⟩)
  obtain ⟨q, hSq, hqy⟩ := exists_rat_btwn hlt
  let q' : UnitRat := ⟨q, Rat.cast_nonneg.mp (hS0.trans hSq.le), by exact_mod_cast hqy.trans_le hy1⟩
  have hterm : (if (q'.1 : ℝ) < y then (q'.1 : ℝ) else 0) = (q : ℝ) := ite_eq_left hqy
  have hle : (q : ℝ) ≤ S := hterm ▸ le_ciSup (bddAbove_unitRat_lt y) q'
  exact absurd (hSq.trans_le hle) (lt_irrefl _)

private lemma iSup_unitRat_zero : (⨆ _ : UnitRat, (0 : ℝ)) = 0 := by
  refine le_antisymm (ciSup_le fun _ ↦ le_rfl) ?_
  have hbdd : BddAbove (Set.range fun _ : UnitRat ↦ (0 : ℝ)) := ⟨0, by rintro _ ⟨_, rfl⟩; rfl⟩
  exact le_ciSup hbdd ⟨0, le_rfl, zero_lt_one⟩

private lemma iSup_unitRat_one : (⨆ q : UnitRat, (q.1 : ℝ)) = 1 := by
  refine Eq.trans ?_ (iSup_unitRat_cut_eq (y := 1) zero_le_one le_rfl)
  congr 1; ext q
  exact (ite_eq_left (by simpa using (Rat.cast_lt (K := ℝ)).mpr q.2.2)).symm

private lemma measurableSet_const_lt {Ω : Type*} (m : MeasurableSpace Ω) {f : Ω → ℝ}
    (hf : Measurable[m] f) (c : ℝ) : MeasurableSet[m] {x | c < f x} := by
  let _ : MeasurableSpace Ω := m
  exact measurableSet_lt measurable_const hf

private lemma measurableSet_tendsto_one {Ω : Type*} (m : MeasurableSpace Ω) (f : ℕ → Ω → ℝ)
    (hf : ∀ n, Measurable[m] (f n)) (hle1 : ∀ n x, f n x ≤ 1) :
    MeasurableSet[m] {x | Tendsto (fun n ↦ f n x) atTop (𝓝 1)} := by
  let _ : MeasurableSpace Ω := m
  have heq : {x | Tendsto (fun n ↦ f n x) atTop (𝓝 1)} =
      ⋂ k : ℕ, ⋃ N : ℕ, ⋂ n : ℕ, ⋂ _ : N ≤ n, {x | 1 - 1 / ((k : ℝ) + 1) < f n x} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion]
    rw [Metric.tendsto_atTop]
    constructor
    · intro ht k
      obtain ⟨N, hN⟩ := ht (1 / ((k : ℝ) + 1)) (by positivity)
      refine ⟨N, fun n hn ↦ ?_⟩
      linarith [(abs_lt.mp ((Real.dist_eq _ _).symm ▸ hN n hn)).1]
    · intro hk ε hε
      obtain ⟨k, _⟩ := exists_nat_one_div_lt hε
      obtain ⟨N, hN⟩ := hk k
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [Real.dist_eq]
      exact abs_lt.mpr ⟨by linarith [hN n hn], by linarith [hle1 n x]⟩
  rw [heq]
  exact MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun N ↦
    MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦ measurableSet_const_lt m (hf n) _

private noncomputable def seqApproxFun {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ℱ_seq : ℕ → MeasurableSpace Ω) (ρ_seq : ℕ → Set Ω → Set Ω)
    (F : Set Ω) (n : ℕ) (x : Ω) : ℝ :=
  ⨆ q : UnitRat, @ite ℝ
    (x ∈ ρ_seq n {x' | (q.1 : ℝ) <
      condExp (ℱ_seq n) μ (F.indicator (1 : Ω → ℝ)) x'})
    (Classical.propDecidable _) (q.1 : ℝ) 0

private lemma seqApproxFun_nonneg {Ω : Type*} [m0 : MeasurableSpace Ω] (μ : Measure Ω)
    (ℱ_seq : ℕ → MeasurableSpace Ω) (ρ_seq : ℕ → Set Ω → Set Ω)
    (F : Set Ω) (n : ℕ) (x : Ω) :
    0 ≤ seqApproxFun μ ℱ_seq ρ_seq F n x := by
  dsimp only [seqApproxFun]
  let q0 : UnitRat := ⟨0, le_rfl, zero_lt_one⟩
  refine le_trans ?_ (le_ciSup (bddAbove_unitRat_mem _ x) q0)
  by_cases hx : x ∈ ρ_seq n {x' | (q0.1 : ℝ) <
      condExp (ℱ_seq n) μ (F.indicator (1 : Ω → ℝ)) x'}
  · rw [ite_eq_left hx]; exact (Rat.cast_nonneg (K := ℝ)).mpr q0.2.1
  · rw [ite_eq_right hx]

private lemma seqApproxFun_le_one {Ω : Type*} [m0 : MeasurableSpace Ω] (μ : Measure Ω)
    (ℱ_seq : ℕ → MeasurableSpace Ω) (ρ_seq : ℕ → Set Ω → Set Ω)
    (F : Set Ω) (n : ℕ) (x : Ω) :
    seqApproxFun μ ℱ_seq ρ_seq F n x ≤ 1 := by
  dsimp only [seqApproxFun]
  refine ciSup_le fun q ↦ ?_
  by_cases hx : x ∈ ρ_seq n {x' | (q.1 : ℝ) <
      condExp (ℱ_seq n) μ (F.indicator (1 : Ω → ℝ)) x'}
  · rw [ite_eq_left hx]; exact (by simpa using (Rat.cast_lt (K := ℝ)).mpr q.2.2 : (q.1 : ℝ) < 1).le
  · rw [ite_eq_right hx]; exact zero_le_one

private lemma measurable_seqApproxFun {Ω : Type*} (m0 : MeasurableSpace Ω) (μ : @Measure Ω m0)
    (ℱ_seq : ℕ → MeasurableSpace Ω) (ρ_seq : ℕ → Set Ω → Set Ω)
    (hρ_meas : ∀ n ⦃A : Set Ω⦄, MeasurableSet[ℱ_seq n] A → MeasurableSet[ℱ_seq n] (ρ_seq n A))
    (F : Set Ω) (n : ℕ) :
    Measurable[⨆ k, ℱ_seq k] (@seqApproxFun Ω m0 μ ℱ_seq ρ_seq F n) := by
  let _ : MeasurableSpace Ω := ⨆ k, ℱ_seq k
  refine measurable_of_Ioi fun r ↦ ?_
  have hpre : @seqApproxFun Ω m0 μ ℱ_seq ρ_seq F n ⁻¹' Set.Ioi r =
      {x | r < @seqApproxFun Ω m0 μ ℱ_seq ρ_seq F n x} := rfl
  rw [hpre]
  by_cases hr1 : 1 ≤ r
  · have hemp : {x | r < @seqApproxFun Ω m0 μ ℱ_seq ρ_seq F n x} = ∅ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      exact (@seqApproxFun_le_one Ω m0 μ ℱ_seq ρ_seq F n x).trans hr1
    rw [hemp]; exact MeasurableSet.empty
  · push Not at hr1
    by_cases hr0 : r < 0
    · have huniv : {x | r < @seqApproxFun Ω m0 μ ℱ_seq ρ_seq F n x} = Set.univ := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact hr0.trans_le (@seqApproxFun_nonneg Ω m0 μ ℱ_seq ρ_seq F n x)
      rw [huniv]; exact MeasurableSet.univ
    · push Not at hr0
      have heq : {x | r < @seqApproxFun Ω m0 μ ℱ_seq ρ_seq F n x} =
          ⋃ q : {q : UnitRat // r < (q.1 : ℝ)},
            ρ_seq n {x' | (q.1.1 : ℝ) <
              condExp (m := ℱ_seq n) (m₀ := m0) μ (F.indicator (1 : Ω → ℝ)) x'} := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
        dsimp only [seqApproxFun]
        rw [lt_ciSup_iff (bddAbove_unitRat_mem _ x)]
        constructor
        · rintro ⟨q, hq⟩
          by_cases hx : x ∈ ρ_seq n {x' | (q.1 : ℝ) <
              condExp (m := ℱ_seq n) (m₀ := m0) μ (F.indicator (1 : Ω → ℝ)) x'}
          · rw [ite_eq_left hx] at hq; exact ⟨⟨q, hq⟩, hx⟩
          · rw [ite_eq_right hx] at hq; exact absurd (hr0.trans_lt hq) (lt_irrefl _)
        · rintro ⟨⟨q, _⟩, hx⟩; exact ⟨q, (ite_eq_left hx).symm ▸ ‹_›⟩
      rw [heq]
      refine MeasurableSet.iUnion fun q ↦ ?_
      have hg : Measurable[ℱ_seq n]
          (condExp (m := ℱ_seq n) (m₀ := m0) μ (F.indicator (1 : Ω → ℝ))) :=
        (stronglyMeasurable_condExp (m := ℱ_seq n) (m₀ := m0) (μ := μ)
          (f := F.indicator (1 : Ω → ℝ))).measurable
      exact (le_iSup ℱ_seq n : ℱ_seq n ≤ ⨆ k, ℱ_seq k) _
        (hρ_meas n (measurableSet_const_lt (ℱ_seq n) hg (q.1.1 : ℝ)))

private lemma seqApproxFun_ae_eq_condExp {Ω : Type*} [m0 : MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (ℱ_seq : ℕ → MeasurableSpace Ω) (hle : ∀ n, ℱ_seq n ≤ m0)
    (ρ_seq : ℕ → Set Ω → Set Ω)
    (hρ_ae : ∀ n ⦃A : Set Ω⦄, MeasurableSet[ℱ_seq n] A → (ρ_seq n A : Set Ω) =ᵐ[μ] A)
    {F : Set Ω} (hF : MeasurableSet F) (n : ℕ) :
    seqApproxFun μ ℱ_seq ρ_seq F n =ᵐ[μ] condExp (ℱ_seq n) μ (F.indicator 1) := by
  let g := condExp (ℱ_seq n) μ (F.indicator (1 : Ω → ℝ))
  have hg_nonneg : 0 ≤ᵐ[μ] g :=
    condExp_nonneg (Eventually.of_forall fun x ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)
  have hg_le_one : g ≤ᵐ[μ] 1 := by
    have hle1 : F.indicator (1 : Ω → ℝ) ≤ fun _ ↦ (1 : ℝ) :=
      fun x ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le_one) x
    have hint1 : Integrable (fun _ : Ω ↦ (1 : ℝ)) μ := integrable_const (1 : ℝ)
    have hmono := condExp_mono (m := ℱ_seq n) ((integrable_const (1 : ℝ)).indicator hF)
      hint1 (Eventually.of_forall hle1)
    have hc : condExp (ℱ_seq n) μ (fun _ : Ω ↦ (1 : ℝ)) = fun _ ↦ (1 : ℝ) :=
      condExp_const (m := ℱ_seq n) (m₀ := m0) (μ := μ) (hle n) (1 : ℝ)
    rwa [hc] at hmono
  have hcut_all : ∀ᵐ x ∂μ, ∀ q : UnitRat,
      (x ∈ ρ_seq n {x' | (q.1 : ℝ) < g x'}) ↔ ((q.1 : ℝ) < g x) :=
    ae_all_iff.mpr fun q ↦
      hρ_ae n (measurableSet_const_lt (ℱ_seq n) stronglyMeasurable_condExp.measurable _)
  filter_upwards [hg_nonneg, hg_le_one, hcut_all] with x hx0 hx1 hxq
  have hcongr : seqApproxFun μ ℱ_seq ρ_seq F n x =
      ⨆ q : UnitRat, if (q.1 : ℝ) < g x then (q.1 : ℝ) else 0 := by
    dsimp only [seqApproxFun, g]; congr 1; ext q
    by_cases h : x ∈ ρ_seq n {x' | (q.1 : ℝ) < condExp (ℱ_seq n) μ (F.indicator 1) x'}
    · have h' : (q.1 : ℝ) < condExp (ℱ_seq n) μ (F.indicator 1) x := by
        simpa [g, hxq q] using h
      rw [ite_eq_left h, ite_eq_left h']
    · have h' : ¬ ((q.1 : ℝ) < condExp (ℱ_seq n) μ (F.indicator 1) x) := by
        simpa [g, hxq q] using h
      rw [ite_eq_right h, ite_eq_right h']
  rw [hcongr]
  exact iSup_unitRat_cut_eq hx0 hx1

private lemma seqApproxFun_mono {Ω : Type*} [m0 : MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (ℱ_seq : ℕ → MeasurableSpace Ω) (ρ_seq : ℕ → Set Ω → Set Ω)
    (hρ_eq : ∀ n ⦃A B : Set Ω⦄, MeasurableSet[ℱ_seq n] A → MeasurableSet[ℱ_seq n] B →
      (A : Set Ω) =ᵐ[μ] B → ρ_seq n A = ρ_seq n B)
    (hρ_inter : ∀ n ⦃A B : Set Ω⦄, MeasurableSet[ℱ_seq n] A → MeasurableSet[ℱ_seq n] B →
      ρ_seq n (A ∩ B) = ρ_seq n A ∩ ρ_seq n B)
    {F G : Set Ω} (hF : MeasurableSet F) (hG : MeasurableSet G) (hFG : F ⊆ G) (n : ℕ) (x : Ω) :
    seqApproxFun μ ℱ_seq ρ_seq F n x ≤ seqApproxFun μ ℱ_seq ρ_seq G n x := by
  dsimp only [seqApproxFun]
  refine ciSup_le fun q ↦ ?_
  let gF := condExp (ℱ_seq n) μ (F.indicator (1 : Ω → ℝ))
  let gG := condExp (ℱ_seq n) μ (G.indicator (1 : Ω → ℝ))
  have hle : gF ≤ᵐ[μ] gG := condExp_mono (m := ℱ_seq n)
    ((integrable_const (1 : ℝ)).indicator hF) ((integrable_const (1 : ℝ)).indicator hG)
    (Eventually.of_forall (Set.indicator_le_indicator_of_subset hFG fun _ ↦ zero_le_one))
  let BF := {x' | (q.1 : ℝ) < gF x'}
  let BG := {x' | (q.1 : ℝ) < gG x'}
  have hBF : MeasurableSet[ℱ_seq n] BF :=
    measurableSet_const_lt (ℱ_seq n) stronglyMeasurable_condExp.measurable _
  have hBG : MeasurableSet[ℱ_seq n] BG :=
    measurableSet_const_lt (ℱ_seq n) stronglyMeasurable_condExp.measurable _
  have hae : (BF : Set Ω) =ᵐ[μ] (BF ∩ BG) := by
    filter_upwards [hle] with y hy
    simp only [BF, BG, Set.mem_inter_iff, Set.mem_ofPred_eq, iff_self_and]
    exact fun hq ↦ hq.trans_le hy
  have hsub : ρ_seq n BF ⊆ ρ_seq n BG := by
    rw [hρ_eq n hBF (hBF.inter hBG) hae, hρ_inter n hBF hBG]; exact Set.inter_subset_right
  refine le_trans ?_ (le_ciSup (bddAbove_unitRat_mem _ x) q)
  by_cases hxF : x ∈ ρ_seq n BF
  · rw [ite_eq_left hxF, ite_eq_left (hsub hxF)]
  · rw [ite_eq_right hxF]
    by_cases hxG : x ∈ ρ_seq n BG
    · rw [ite_eq_left hxG]; exact (Rat.cast_nonneg (K := ℝ)).mpr q.2.1
    · rw [ite_eq_right hxG]

private lemma seqApproxFun_add_sub_one_le {Ω : Type*} [m0 : MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (ℱ_seq : ℕ → MeasurableSpace Ω) (hle : ∀ n, ℱ_seq n ≤ m0)
    (ρ_seq : ℕ → Set Ω → Set Ω)
    (hρ_eq : ∀ n ⦃A B : Set Ω⦄, MeasurableSet[ℱ_seq n] A → MeasurableSet[ℱ_seq n] B →
      (A : Set Ω) =ᵐ[μ] B → ρ_seq n A = ρ_seq n B)
    (hρ_inter : ∀ n ⦃A B : Set Ω⦄, MeasurableSet[ℱ_seq n] A → MeasurableSet[ℱ_seq n] B →
      ρ_seq n (A ∩ B) = ρ_seq n A ∩ ρ_seq n B)
    {F₁ F₂ : Set Ω} (hF₁ : MeasurableSet F₁) (hF₂ : MeasurableSet F₂) (n : ℕ) (x : Ω) :
    seqApproxFun μ ℱ_seq ρ_seq F₁ n x + seqApproxFun μ ℱ_seq ρ_seq F₂ n x - 1 ≤
      seqApproxFun μ ℱ_seq ρ_seq (F₁ ∩ F₂) n x := by
  by_contra hnot
  set S₁ := seqApproxFun μ ℱ_seq ρ_seq F₁ n x
  set S₂ := seqApproxFun μ ℱ_seq ρ_seq F₂ n x
  set S₁₂ := seqApproxFun μ ℱ_seq ρ_seq (F₁ ∩ F₂) n x
  have hlt : S₁₂ < S₁ + S₂ - 1 := lt_of_not_ge hnot
  have hS₁₂_nonneg : 0 ≤ S₁₂ := seqApproxFun_nonneg μ ℱ_seq ρ_seq (F₁ ∩ F₂) n x
  have hS₁_le : S₁ ≤ 1 := seqApproxFun_le_one μ ℱ_seq ρ_seq F₁ n x
  have hS₂_le : S₂ ≤ 1 := seqApproxFun_le_one μ ℱ_seq ρ_seq F₂ n x
  have hS₁_pos : 0 < S₁ := by linarith
  have hS₂_pos : 0 < S₂ := by linarith
  set δ : ℝ := (S₁ + S₂ - 1 - S₁₂) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  let g₁ := condExp (ℱ_seq n) μ (F₁.indicator (1 : Ω → ℝ))
  let g₂ := condExp (ℱ_seq n) μ (F₂.indicator (1 : Ω → ℝ))
  let g₁₂ := condExp (ℱ_seq n) μ ((F₁ ∩ F₂).indicator (1 : Ω → ℝ))
  have hlt₁ : max 0 (S₁ - δ) < S₁ := max_lt hS₁_pos (by linarith)
  dsimp only [S₁, seqApproxFun] at hlt₁
  obtain ⟨a, ha⟩ := (lt_ciSup_iff (bddAbove_unitRat_mem _ x)).mp hlt₁
  have hxa : x ∈ ρ_seq n {x' | (a.1 : ℝ) < g₁ x'} := by
    by_contra hnot; rw [ite_eq_right hnot] at ha
    exact absurd (le_max_left 0 (S₁ - δ) |>.trans_lt ha) (lt_irrefl _)
  rw [ite_eq_left hxa] at ha
  have ha_gt : S₁ - δ < (a.1 : ℝ) := (le_max_right 0 (S₁ - δ)).trans_lt ha
  have hlt₂ : max 0 (S₂ - δ) < S₂ := max_lt hS₂_pos (by linarith)
  dsimp only [S₂, seqApproxFun] at hlt₂
  obtain ⟨b, hb⟩ := (lt_ciSup_iff (bddAbove_unitRat_mem _ x)).mp hlt₂
  have hxb : x ∈ ρ_seq n {x' | (b.1 : ℝ) < g₂ x'} := by
    by_contra hnot; rw [ite_eq_right hnot] at hb
    exact absurd (le_max_left 0 (S₂ - δ) |>.trans_lt hb) (lt_irrefl _)
  rw [ite_eq_left hxb] at hb
  have hb_gt : S₂ - δ < (b.1 : ℝ) := (le_max_right 0 (S₂ - δ)).trans_lt hb
  dsimp only [δ] at ha_gt hb_gt
  have ha1 : (a.1 : ℝ) < 1 := by simpa using (Rat.cast_lt (K := ℝ)).mpr a.2.2
  have hb1 : (b.1 : ℝ) < 1 := by simpa using (Rat.cast_lt (K := ℝ)).mpr b.2.2
  let c : UnitRat := ⟨a.1 + b.1 - 1, (Rat.cast_nonneg (K := ℝ)).mp (by push_cast; linarith),
    (Rat.cast_lt (K := ℝ)).mp (by push_cast; linarith)⟩
  have hind : F₁.indicator (1 : Ω → ℝ) + F₂.indicator 1 ≤
      (fun _ ↦ (1 : ℝ)) + (F₁ ∩ F₂).indicator 1 := fun y ↦ by
    by_cases hy₁ : y ∈ F₁ <;> by_cases hy₂ : y ∈ F₂ <;> simp [hy₁, hy₂]
  have hint₁ : Integrable (F₁.indicator (1 : Ω → ℝ)) μ := (integrable_const (1 : ℝ)).indicator hF₁
  have hint₂ : Integrable (F₂.indicator (1 : Ω → ℝ)) μ := (integrable_const (1 : ℝ)).indicator hF₂
  have hint₁₂ : Integrable ((F₁ ∩ F₂).indicator (1 : Ω → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator (hF₁.inter hF₂)
  have hcond_ineq : g₁ + g₂ ≤ᵐ[μ] (fun _ ↦ (1 : ℝ)) + g₁₂ := by
    have h1 := condExp_add hint₁ hint₂ (ℱ_seq n)
    have h2 := condExp_mono (m := ℱ_seq n) (hint₁.add hint₂)
      ((integrable_const (1 : ℝ)).add hint₁₂) (Eventually.of_forall hind)
    have h3 := condExp_add (integrable_const (1 : ℝ)) hint₁₂ (ℱ_seq n)
    have hc : condExp (ℱ_seq n) μ (fun _ : Ω ↦ (1 : ℝ)) = fun _ ↦ (1 : ℝ) :=
      condExp_const (m := ℱ_seq n) (m₀ := m0) (μ := μ) (hle n) (1 : ℝ)
    rw [hc] at h3
    filter_upwards [h1, h2, h3] with y hy1 hy2 hy3
    dsimp only [g₁, g₂, g₁₂]; linarith [hy1, hy2, hy3]
  let B₁ := {x' | (a.1 : ℝ) < g₁ x'}
  let B₂ := {x' | (b.1 : ℝ) < g₂ x'}
  let B₁₂ := {x' | (c.1 : ℝ) < g₁₂ x'}
  have hB₁ : MeasurableSet[ℱ_seq n] B₁ :=
    measurableSet_const_lt (ℱ_seq n) stronglyMeasurable_condExp.measurable _
  have hB₂ : MeasurableSet[ℱ_seq n] B₂ :=
    measurableSet_const_lt (ℱ_seq n) stronglyMeasurable_condExp.measurable _
  have hB₁₂ : MeasurableSet[ℱ_seq n] B₁₂ :=
    measurableSet_const_lt (ℱ_seq n) stronglyMeasurable_condExp.measurable _
  have hae_sub : ((B₁ ∩ B₂ : Set Ω) : Set Ω) =ᵐ[μ] (B₁ ∩ B₂ ∩ B₁₂) := by
    filter_upwards [hcond_ineq] with y hy
    simp only [Pi.add_apply] at hy
    simp only [B₁, B₂, B₁₂, c, Set.mem_inter_iff, Set.mem_ofPred_eq, Rat.cast_sub, Rat.cast_add,
      Rat.cast_one, iff_self_and]
    rintro ⟨hy₁, hy₂⟩; linarith [hy, hy₁, hy₂]
  have hsub : ρ_seq n B₁ ∩ ρ_seq n B₂ ⊆ ρ_seq n B₁₂ := by
    rw [← hρ_inter n hB₁ hB₂, hρ_eq n (hB₁.inter hB₂) ((hB₁.inter hB₂).inter hB₁₂) hae_sub,
      hρ_inter n (hB₁.inter hB₂) hB₁₂]
    exact Set.inter_subset_right
  have hc_le : (c.1 : ℝ) ≤ S₁₂ := by
    dsimp only [S₁₂, seqApproxFun]
    have hterm : (@ite ℝ (x ∈ ρ_seq n B₁₂) (Classical.propDecidable _) (c.1 : ℝ) 0) = (c.1 : ℝ) :=
      ite_eq_left (hsub ⟨hxa, hxb⟩)
    rw [← hterm]
    exact le_ciSup
      (bddAbove_unitRat_mem (fun q : UnitRat ↦ ρ_seq n {x' | (q.1 : ℝ) < g₁₂ x'}) x) c
  have hc_val : (c.1 : ℝ) = (a.1 : ℝ) + (b.1 : ℝ) - 1 := by simp [c]
  linarith [ha_gt, hb_gt, hc_val, hc_le, hlt]

private lemma seqApproxFun_of_mem_level {Ω : Type*} [m0 : MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (ℱ_seq : ℕ → MeasurableSpace Ω) (hle : ∀ n, ℱ_seq n ≤ m0)
    (ρ_seq : ℕ → Set Ω → Set Ω)
    (hρ_mono : ∀ m n, m ≤ n → ℱ_seq m ≤ ℱ_seq n ∧
      ∀ ⦃A : Set Ω⦄, MeasurableSet[ℱ_seq m] A → ρ_seq n A = ρ_seq m A)
    {m : ℕ} {F : Set Ω} (hF : MeasurableSet[ℱ_seq m] F) {n : ℕ} (hmn : m ≤ n) :
    seqApproxFun μ ℱ_seq ρ_seq F n =
      fun x ↦ @ite ℝ (x ∈ ρ_seq m F) (Classical.propDecidable _) 1 0 := by
  have hFn : MeasurableSet[ℱ_seq n] F := (hρ_mono m n hmn).1 F hF
  have hcond : condExp (ℱ_seq n) μ (F.indicator (1 : Ω → ℝ)) =
      F.indicator (1 : Ω → ℝ) :=
    condExp_of_stronglyMeasurable (hle n) (stronglyMeasurable_const.indicator hFn)
      ((integrable_const (1 : ℝ)).indicator (hle n F hFn))
  ext x; dsimp only [seqApproxFun]
  have hcut : ∀ q : UnitRat,
      {x' | (q.1 : ℝ) < condExp (ℱ_seq n) μ (F.indicator (1 : Ω → ℝ)) x'} = F := by
    intro q; rw [hcond]; ext y
    by_cases hy : y ∈ F
    · simp only [Set.mem_ofPred_eq, hy, Set.indicator_of_mem, Pi.one_apply, iff_true]
      simpa using (Rat.cast_lt (K := ℝ)).mpr q.2.2
    · simp only [Set.mem_ofPred_eq, hy, not_false_eq_true, Set.indicator_of_notMem, iff_false,
        not_lt]
      exact (Rat.cast_nonneg (K := ℝ)).mpr q.2.1
  have hsup_eq : (⨆ q : UnitRat, @ite ℝ (x ∈ ρ_seq n {x' | (q.1 : ℝ) <
      condExp (ℱ_seq n) μ (F.indicator (1 : Ω → ℝ)) x'})
      (Classical.propDecidable _) (q.1 : ℝ) 0) =
      ⨆ q : UnitRat, @ite ℝ (x ∈ ρ_seq m F) (Classical.propDecidable _) (q.1 : ℝ) 0 := by
    congr 1; ext q; rw [hcut q, (hρ_mono m n hmn).2 hF]
  rw [hsup_eq]
  by_cases hx : x ∈ ρ_seq m F
  · have h1 : (⨆ q : UnitRat, @ite ℝ (x ∈ ρ_seq m F) (Classical.propDecidable _) (q.1 : ℝ) 0) =
        ⨆ q : UnitRat, (q.1 : ℝ) := by congr 1; ext q; exact ite_eq_left hx
    rw [h1, iSup_unitRat_one, ite_eq_left hx]
  · have h0 : (⨆ q : UnitRat, @ite ℝ (x ∈ ρ_seq m F) (Classical.propDecidable _) (q.1 : ℝ) 0) =
        ⨆ _ : UnitRat, (0 : ℝ) := by congr 1; ext q; exact ite_eq_right hx
    rw [h0, iSup_unitRat_zero, ite_eq_right hx]

private noncomputable def countableLimitLowerDensityFun {Ω : Type*} (m0 : MeasurableSpace Ω)
    (μ : @Measure Ω m0) (ℱ_seq : ℕ → MeasurableSpace Ω) (ρ_seq : ℕ → Set Ω → Set Ω)
    (F : Set Ω) : Set Ω :=
  @dite _ (MeasurableSet[⨆ n, ℱ_seq n] F) (Classical.propDecidable _)
    (fun _ ↦ {x | Tendsto (fun n ↦ @seqApproxFun Ω m0 μ ℱ_seq ρ_seq F n x) atTop (𝓝 1)})
    (fun _ ↦ ∅)

private lemma countableLimitLowerDensityFun_ae_eq {Ω : Type*} [m0 : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (ℱ_seq : ℕ → MeasurableSpace Ω) (hle : ∀ n, ℱ_seq n ≤ m0)
    (ρ_seq : ℕ → Set Ω → Set Ω)
    (hρ_ae : ∀ n ⦃A : Set Ω⦄, MeasurableSet[ℱ_seq n] A → (ρ_seq n A : Set Ω) =ᵐ[μ] A)
    (hmono_seq : ∀ m n, m ≤ n → ℱ_seq m ≤ ℱ_seq n)
    {F : Set Ω} (hF : MeasurableSet[⨆ n, ℱ_seq n] F) :
    (countableLimitLowerDensityFun m0 μ ℱ_seq ρ_seq F : Set Ω) =ᵐ[μ] F := by
  let ℱ_filt : Filtration ℕ m0 := ⟨ℱ_seq, hmono_seq, hle⟩
  have hF_filt : MeasurableSet[⨆ n, ℱ_filt n] F := hF
  have hint : Integrable (F.indicator (1 : Ω → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator (iSup_le hle F hF)
  have hlevy := hint.tendsto_ae_condExp (stronglyMeasurable_const.indicator hF_filt)
  have happrox_all : ∀ᵐ x ∂μ, ∀ n,
      seqApproxFun μ ℱ_seq ρ_seq F n x = condExp (ℱ_filt n) μ (F.indicator 1) x :=
    ae_all_iff.mpr fun n ↦ seqApproxFun_ae_eq_condExp ℱ_seq hle ρ_seq hρ_ae (iSup_le hle F hF) n
  filter_upwards [hlevy, happrox_all] with x htx hax
  dsimp only [countableLimitLowerDensityFun]; rw [dite_eq_left hF]
  simp only [Set.mem_ofPred_eq]
  have htx' : Tendsto (fun n ↦ seqApproxFun μ ℱ_seq ρ_seq F n x) atTop
      (𝓝 (F.indicator (1 : Ω → ℝ) x)) := htx.congr fun n ↦ (hax n).symm
  by_cases hxF : x ∈ F
  · simp only [hxF, Set.indicator_of_mem, Pi.one_apply] at htx'; simp [htx', hxF]
  · simp only [hxF, not_false_eq_true, Set.indicator_of_notMem] at htx'
    have hnot : ¬ Tendsto (fun n ↦ seqApproxFun μ ℱ_seq ρ_seq F n x) atTop (𝓝 1) :=
      fun h1 ↦ one_ne_zero (tendsto_nhds_unique h1 htx')
    simp [hnot, hxF]

private lemma countableLimitLowerDensityFun_congr_ae {Ω : Type*} [m0 : MeasurableSpace Ω]
    {μ : Measure Ω} (ℱ_seq : ℕ → MeasurableSpace Ω) (ρ_seq : ℕ → Set Ω → Set Ω)
    (hρ_eq : ∀ n ⦃A B : Set Ω⦄, MeasurableSet[ℱ_seq n] A → MeasurableSet[ℱ_seq n] B →
      (A : Set Ω) =ᵐ[μ] B → ρ_seq n A = ρ_seq n B)
    {F₁ F₂ : Set Ω} (hF₁ : MeasurableSet[⨆ n, ℱ_seq n] F₁)
    (hF₂ : MeasurableSet[⨆ n, ℱ_seq n] F₂) (hF₁₂ : (F₁ : Set Ω) =ᵐ[μ] F₂) :
    countableLimitLowerDensityFun m0 μ ℱ_seq ρ_seq F₁ =
      countableLimitLowerDensityFun m0 μ ℱ_seq ρ_seq F₂ := by
  dsimp only [countableLimitLowerDensityFun]; rw [dite_eq_left hF₁, dite_eq_left hF₂]
  have hind_ae : F₁.indicator (1 : Ω → ℝ) =ᵐ[μ] F₂.indicator 1 := by
    filter_upwards [hF₁₂] with x hx
    by_cases h1 : x ∈ F₁
    · rw [Set.indicator_of_mem h1, Set.indicator_of_mem (hx.mp h1)]
    · have h2 : x ∉ F₂ := fun h ↦ h1 (hx.mpr h)
      rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
  have hfun_eq : ∀ n, seqApproxFun μ ℱ_seq ρ_seq F₁ n = seqApproxFun μ ℱ_seq ρ_seq F₂ n := by
    intro n; ext x; dsimp only [seqApproxFun]; congr 1; ext q
    have hcond_ae := condExp_congr_ae (m := ℱ_seq n) hind_ae
    let B₁ := {x' | (q.1 : ℝ) < condExp (ℱ_seq n) μ (F₁.indicator 1) x'}
    let B₂ := {x' | (q.1 : ℝ) < condExp (ℱ_seq n) μ (F₂.indicator 1) x'}
    have hB₁ : MeasurableSet[ℱ_seq n] B₁ :=
      measurableSet_const_lt (ℱ_seq n) stronglyMeasurable_condExp.measurable _
    have hB₂ : MeasurableSet[ℱ_seq n] B₂ :=
      measurableSet_const_lt (ℱ_seq n) stronglyMeasurable_condExp.measurable _
    have hB_ae : (B₁ : Set Ω) =ᵐ[μ] B₂ := by
      filter_upwards [hcond_ae] with y hy; simp [B₁, B₂, hy]
    rw [hρ_eq n hB₁ hB₂ hB_ae]
  simp_rw [hfun_eq]

private lemma countableLimitLowerDensityFun_of_mem {Ω : Type*} [m0 : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (ℱ_seq : ℕ → MeasurableSpace Ω) (hle : ∀ n, ℱ_seq n ≤ m0)
    (ρ_seq : ℕ → Set Ω → Set Ω)
    (hρ_mono : ∀ m n, m ≤ n → ℱ_seq m ≤ ℱ_seq n ∧
      ∀ ⦃A : Set Ω⦄, MeasurableSet[ℱ_seq m] A → ρ_seq n A = ρ_seq m A)
    {m : ℕ} {F : Set Ω} (hFm : MeasurableSet[ℱ_seq m] F) :
    countableLimitLowerDensityFun m0 μ ℱ_seq ρ_seq F = ρ_seq m F := by
  have hF_lim : MeasurableSet[⨆ n, ℱ_seq n] F :=
    (le_iSup ℱ_seq m : ℱ_seq m ≤ ⨆ n, ℱ_seq n) F hFm
  dsimp only [countableLimitLowerDensityFun]; rw [dite_eq_left hF_lim]
  ext x; simp only [Set.mem_ofPred_eq]
  by_cases hx : x ∈ ρ_seq m F
  · simp only [hx, iff_true]
    refine tendsto_atTop_of_eventually_const (i₀ := m) fun n hmn ↦ ?_
    rw [seqApproxFun_of_mem_level ℱ_seq hle ρ_seq hρ_mono hFm hmn]; exact ite_eq_left hx
  · simp only [hx, iff_false]; intro ht
    have ht0 : Tendsto (fun n ↦ seqApproxFun μ ℱ_seq ρ_seq F n x) atTop (𝓝 0) := by
      refine tendsto_atTop_of_eventually_const (i₀ := m) fun n hmn ↦ ?_
      rw [seqApproxFun_of_mem_level ℱ_seq hle ρ_seq hρ_mono hFm hmn]; exact ite_eq_right hx
    exact one_ne_zero (tendsto_nhds_unique ht ht0)

/-- Countable-martingale limit extension of a lower density: given an increasing sequence of
sub-$\sigma$-algebras $\mathcal{F}_n \le m_0$ equipped with compatible liftings $\rho_n$,
constructs a `LowerDensity` on the supremum $\sigma$-algebra $\bigvee_{n \in \mathbb{N}}
\mathcal{F}_n$ with respect to the trimmed finite measure. -/
noncomputable def LowerDensity.ofCountableLiftingChain {Ω : Type*} (m0 : MeasurableSpace Ω)
    [ℱ_lim : MeasurableSpace Ω] (μ : @Measure Ω m0) (hfin : @IsFiniteMeasure Ω m0 μ)
    (ℱ_seq : ℕ → MeasurableSpace Ω) (hℱ_eq : ℱ_lim = ⨆ n, ℱ_seq n) (hle : ∀ n, ℱ_seq n ≤ m0)
    (ρ_seq : ℕ → Set Ω → Set Ω)
    (hρ_meas : ∀ n ⦃A : Set Ω⦄, MeasurableSet[ℱ_seq n] A → MeasurableSet[ℱ_seq n] (ρ_seq n A))
    (hρ_ae : ∀ n ⦃A : Set Ω⦄, MeasurableSet[ℱ_seq n] A →
      ∀ᵐ x ∂μ, x ∈ ρ_seq n A ↔ x ∈ A)
    (hρ_eq : ∀ n ⦃A B : Set Ω⦄, MeasurableSet[ℱ_seq n] A → MeasurableSet[ℱ_seq n] B →
      (∀ᵐ x ∂μ, x ∈ A ↔ x ∈ B) → ρ_seq n A = ρ_seq n B)
    (hρ_inter : ∀ n ⦃A B : Set Ω⦄, MeasurableSet[ℱ_seq n] A → MeasurableSet[ℱ_seq n] B →
      ρ_seq n (A ∩ B) = ρ_seq n A ∩ ρ_seq n B)
    (hρ_empty : ρ_seq 0 ∅ = ∅) (hρ_univ : ρ_seq 0 Set.univ = Set.univ)
    (hρ_mono : ∀ m n, m ≤ n → ℱ_seq m ≤ ℱ_seq n ∧
      ∀ ⦃A : Set Ω⦄, MeasurableSet[ℱ_seq m] A → ρ_seq n A = ρ_seq m A) :
    LowerDensity (μ.trim (hℱ_eq ▸ iSup_le hle)) := by
  have hℱ_lim : ℱ_lim ≤ m0 := hℱ_eq ▸ iSup_le hle
  have hρ_ae' : ∀ n ⦃A : Set Ω⦄, MeasurableSet[ℱ_seq n] A → (ρ_seq n A : Set Ω) =ᵐ[μ] A := hρ_ae
  have hρ_eq' : ∀ n ⦃A B : Set Ω⦄, MeasurableSet[ℱ_seq n] A → MeasurableSet[ℱ_seq n] B →
      (A : Set Ω) =ᵐ[μ] B → ρ_seq n A = ρ_seq n B := hρ_eq
  let θ_fun := countableLimitLowerDensityFun m0 μ ℱ_seq ρ_seq
  have hθ_meas : ∀ ⦃F : Set Ω⦄, MeasurableSet F → MeasurableSet (θ_fun F) := by
    intro F hF; rw [hℱ_eq] at hF ⊢
    dsimp only [θ_fun, countableLimitLowerDensityFun]; rw [dite_eq_left hF]
    exact measurableSet_tendsto_one (⨆ n, ℱ_seq n) _
      (fun n ↦ measurable_seqApproxFun m0 μ ℱ_seq ρ_seq hρ_meas F n)
      (@seqApproxFun_le_one Ω m0 μ ℱ_seq ρ_seq F)
  refine
    { toFun := θ_fun
      measurableSet_apply' := fun _ hF ↦ hθ_meas hF
      ae_eq' := fun F hF ↦ by
        have hae_m0 := @countableLimitLowerDensityFun_ae_eq Ω m0 μ hfin ℱ_seq hle ρ_seq hρ_ae'
          (fun m n hmn ↦ (hρ_mono m n hmn).1) F (hℱ_eq ▸ hF)
        have hsd_meas : MeasurableSet (θ_fun F ∆ F) := (hθ_meas hF).symmDiff hF
        refine measure_symmDiff_eq_zero_iff.mp ?_
        rw [trim_measurableSet_eq hℱ_lim hsd_meas]
        exact (measure_symmDiff_eq_zero_iff (μ := μ)).mpr hae_m0
      eq_of_ae_eq' := fun F₁ F₂ hF₁ hF₂ hF₁₂ ↦
        @countableLimitLowerDensityFun_congr_ae Ω m0 μ ℱ_seq ρ_seq hρ_eq' F₁ F₂
          (hℱ_eq ▸ hF₁) (hℱ_eq ▸ hF₂) (ae_of_ae_trim hℱ_lim hF₁₂)
      apply_empty' := by
        dsimp only [θ_fun]
        rw [@countableLimitLowerDensityFun_of_mem Ω m0 μ hfin ℱ_seq hle ρ_seq hρ_mono 0 ∅
          (@MeasurableSet.empty Ω (ℱ_seq 0)), hρ_empty]
      apply_univ' := by
        dsimp only [θ_fun]
        rw [@countableLimitLowerDensityFun_of_mem Ω m0 μ hfin ℱ_seq hle ρ_seq hρ_mono 0 Set.univ
          (@MeasurableSet.univ Ω (ℱ_seq 0)), hρ_univ]
      apply_inter' := fun F₁ F₂ hF₁ hF₂ ↦ by
        have hF₁' : MeasurableSet[⨆ n, ℱ_seq n] F₁ := hℱ_eq ▸ hF₁
        have hF₂' : MeasurableSet[⨆ n, ℱ_seq n] F₂ := hℱ_eq ▸ hF₂
        have hF₁_m0 : MeasurableSet[m0] F₁ := hℱ_lim F₁ hF₁
        have hF₂_m0 : MeasurableSet[m0] F₂ := hℱ_lim F₂ hF₂
        have hF₁₂_m0 : MeasurableSet[m0] (F₁ ∩ F₂) := @MeasurableSet.inter Ω m0 F₁ F₂ hF₁_m0 hF₂_m0
        dsimp only [θ_fun, countableLimitLowerDensityFun]
        rw [dite_eq_left (hF₁'.inter hF₂'), dite_eq_left hF₁', dite_eq_left hF₂']
        ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
        constructor
        · intro ht
          exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds
              (fun n ↦ @seqApproxFun_mono Ω m0 μ hfin ℱ_seq ρ_seq hρ_eq' hρ_inter
                (F₁ ∩ F₂) F₁ hF₁₂_m0 hF₁_m0 Set.inter_subset_left n x)
              (@seqApproxFun_le_one Ω m0 μ ℱ_seq ρ_seq F₁ · x),
            tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds
              (fun n ↦ @seqApproxFun_mono Ω m0 μ hfin ℱ_seq ρ_seq hρ_eq' hρ_inter
                (F₁ ∩ F₂) F₂ hF₁₂_m0 hF₂_m0 Set.inter_subset_right n x)
              (@seqApproxFun_le_one Ω m0 μ ℱ_seq ρ_seq F₂ · x)⟩
        · rintro ⟨ht₁, ht₂⟩
          have ht_low : Tendsto (fun n ↦ @seqApproxFun Ω m0 μ ℱ_seq ρ_seq F₁ n x +
              @seqApproxFun Ω m0 μ ℱ_seq ρ_seq F₂ n x - 1) atTop (𝓝 (1 + 1 - 1)) :=
            (ht₁.add ht₂).sub tendsto_const_nhds
          rw [show (1 : ℝ) + 1 - 1 = 1 by norm_num] at ht_low
          exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht_low tendsto_const_nhds
            (fun n ↦ @seqApproxFun_add_sub_one_le Ω m0 μ hfin ℱ_seq hle ρ_seq hρ_eq' hρ_inter
              F₁ F₂ hF₁_m0 hF₂_m0 n x)
            (@seqApproxFun_le_one Ω m0 μ ℱ_seq ρ_seq (F₁ ∩ F₂) · x) }

/-- On any set measurable at finite stage `m`, `LowerDensity.ofCountableLiftingChain` agrees
with `ρ_seq m`. -/
theorem LowerDensity.ofCountableLiftingChain_apply_of_mem {Ω : Type*} (m0 : MeasurableSpace Ω)
    [ℱ_lim : MeasurableSpace Ω] (μ : @Measure Ω m0) (hfin : @IsFiniteMeasure Ω m0 μ)
    (ℱ_seq : ℕ → MeasurableSpace Ω) (hℱ_eq : ℱ_lim = ⨆ n, ℱ_seq n) (hle : ∀ n, ℱ_seq n ≤ m0)
    (ρ_seq : ℕ → Set Ω → Set Ω)
    (hρ_meas : ∀ n ⦃A : Set Ω⦄, MeasurableSet[ℱ_seq n] A → MeasurableSet[ℱ_seq n] (ρ_seq n A))
    (hρ_ae : ∀ n ⦃A : Set Ω⦄, MeasurableSet[ℱ_seq n] A →
      ∀ᵐ x ∂μ, x ∈ ρ_seq n A ↔ x ∈ A)
    (hρ_eq : ∀ n ⦃A B : Set Ω⦄, MeasurableSet[ℱ_seq n] A → MeasurableSet[ℱ_seq n] B →
      (∀ᵐ x ∂μ, x ∈ A ↔ x ∈ B) → ρ_seq n A = ρ_seq n B)
    (hρ_inter : ∀ n ⦃A B : Set Ω⦄, MeasurableSet[ℱ_seq n] A → MeasurableSet[ℱ_seq n] B →
      ρ_seq n (A ∩ B) = ρ_seq n A ∩ ρ_seq n B)
    (hρ_empty : ρ_seq 0 ∅ = ∅) (hρ_univ : ρ_seq 0 Set.univ = Set.univ)
    (hρ_mono : ∀ m n, m ≤ n → ℱ_seq m ≤ ℱ_seq n ∧
      ∀ ⦃A : Set Ω⦄, MeasurableSet[ℱ_seq m] A → ρ_seq n A = ρ_seq m A)
    {m : ℕ} {F : Set Ω} (hFm : MeasurableSet[ℱ_seq m] F) :
    LowerDensity.ofCountableLiftingChain m0 μ hfin ℱ_seq hℱ_eq hle ρ_seq
      hρ_meas hρ_ae hρ_eq hρ_inter hρ_empty hρ_univ hρ_mono F = ρ_seq m F :=
  @countableLimitLowerDensityFun_of_mem Ω m0 μ hfin ℱ_seq hle ρ_seq hρ_mono m F hFm

end CountableMartingaleLimit

end PaperLib.MeasureTheory
