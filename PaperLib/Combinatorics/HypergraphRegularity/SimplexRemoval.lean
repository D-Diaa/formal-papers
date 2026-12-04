module

public import PaperLib.Combinatorics.HypergraphRegularity.LoebTower

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Hypergraph Simplex Removal Lemma via Loeb Product Spaces

This module proves the uniform `r`-uniform `k`-simplex removal lemma (`simplex_removal`) from the
conditional independence, inductive counting, and top-down partition tower lemmas in Loeb product
spaces.

## Main declarations

* `HypergraphRegularity.Loeb.simplex_removal_fin`: simplex removal on `Fin N` vertex sets.
* `HypergraphRegularity.Loeb.simplex_removal`: universe-polymorphic simplex removal for arbitrary
  nonempty finite vertex sets `V`.
-/

open Set Finset Filter MeasureTheory
open scoped ENNReal Topology

namespace HypergraphRegularity.Loeb

public section

/-- **Hypergraph Simplex Removal Lemma on `Fin N`**: for all `1 ≤ r ≤ k` and `ε > 0`, there
exists `δ > 0` such that any family of `e`-dependent sets `E e ⊆ (Fin k → Fin N)` indexed by
`r`-subsets `e` with `finProb (⋂ e, E e) ≤ δ` can be pruned to `e`-dependent `E' e ⊆ E e` with
`finProb (E e \ E' e) ≤ ε` and `⋂ e, E' e = ∅`. -/
theorem simplex_removal_fin {k r : ℕ} (hr : 1 ≤ r) (hrk : r ≤ k)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {N : ℕ} (_ : 0 < N)
        (E : {e : Finset (Fin k) // e.card = r} → Set (Fin k → Fin N)),
        (∀ e, IsDep e.1 (E e)) →
        finProb (⋂ e, E e) ≤ δ →
        ∃ E' : {e : Finset (Fin k) // e.card = r} → Set (Fin k → Fin N),
          (∀ e, IsDep e.1 (E' e)) ∧
          (∀ e, E' e ⊆ E e) ∧
          (∀ e, finProb (E e \ E' e) ≤ ε) ∧
          (⋂ e, E' e) = ∅ := by
  classical
  -- Base case `r = 1`: exact product factorization over disjoint singleton coordinates.
  by_cases hr1 : r = 1
  · subst hr1
    let ε₁ : ℝ := min ε 1
    have hε₁_pos : 0 < ε₁ := lt_min hε zero_lt_one
    refine ⟨ε₁ ^ k, pow_pos hε₁_pos k, fun {N} hN E hE hprob ↦ ?_⟩
    let A : Fin k → Set (Fin k → Fin N) := fun i ↦ E ⟨{i}, Finset.card_singleton i⟩
    have hA_dep : ∀ i, IsDep {i} (A i) := fun i ↦ hE ⟨{i}, Finset.card_singleton i⟩
    have hInter_eq : (⋂ e, E e) = ⋂ i ∈ (Finset.univ : Finset (Fin k)), A i := by
      ext x
      simp only [Set.mem_iInter, Finset.mem_univ, true_implies, A]
      constructor
      · intro hx i; exact hx ⟨{i}, Finset.card_singleton i⟩
      · intro hx ⟨e, he⟩
        obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp he
        exact hx i
    have hprod_eq : ∀ I : Finset (Fin k),
        finProb (⋂ i ∈ I, A i) = ∏ i ∈ I, finProb (A i) := by
      intro I
      induction I using Finset.induction_on with
      | empty => simpa using finProb_univ (k := k) hN
      | insert a s ha ih =>
        have hset : (⋂ i ∈ insert a s, A i) = A a ∩ ⋂ i ∈ s, A i := by
          ext x; simp
        have hdisj : Disjoint ({a} : Finset (Fin k)) s := Finset.disjoint_singleton_left.mpr ha
        have hdep_s : IsDep s (⋂ i ∈ s, A i) :=
          isDep_biInter fun i hi ↦ (hA_dep i).mono (Finset.singleton_subset_iff.mpr hi)
        rw [hset, finProb_inter_of_disjoint_dep hN hdisj (hA_dep a) hdep_s, ih,
          Finset.prod_insert ha]
    have hprod_le : ∏ i : Fin k, finProb (A i) ≤ ε₁ ^ k := by
      rw [← hprod_eq Finset.univ, ← hInter_eq]
      exact hprob
    have hex_small : ∃ i₀ : Fin k, finProb (A i₀) ≤ ε₁ := by
      by_contra hall
      push Not at hall
      have hgt : ε₁ ^ k < ∏ i : Fin k, finProb (A i) := by
        have hpow : ε₁ ^ k = ∏ _i : Fin k, ε₁ := by simp
        rw [hpow]
        let i₀ : Fin k := ⟨0, by omega⟩
        have hi0 : i₀ ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ _
        rw [← Finset.mul_prod_erase _ _ hi0, ← Finset.mul_prod_erase _ _ hi0]
        have hle_er : ∏ _i ∈ Finset.univ.erase i₀, ε₁ ≤
            ∏ i ∈ Finset.univ.erase i₀, finProb (A i) := by
          induction (Finset.univ.erase i₀) using Finset.induction_on with
          | empty => simp
          | insert j s hj ih =>
            rw [Finset.prod_insert hj, Finset.prod_insert hj]
            exact mul_le_mul (hall j).le ih (Finset.prod_nonneg fun _ _ ↦ hε₁_pos.le)
              (finProb_nonneg _)
        calc ε₁ * ∏ _i ∈ Finset.univ.erase i₀, ε₁
            < finProb (A i₀) * ∏ _i ∈ Finset.univ.erase i₀, ε₁ :=
              mul_lt_mul_of_pos_right (hall i₀) (Finset.prod_pos fun _ _ ↦ hε₁_pos)
          _ ≤ finProb (A i₀) * ∏ i ∈ Finset.univ.erase i₀, finProb (A i) :=
              mul_le_mul_of_nonneg_left hle_er (finProb_nonneg _)
      linarith
    obtain ⟨i₀, hi₀⟩ := hex_small
    let E' : {e : Finset (Fin k) // e.card = 1} → Set (Fin k → Fin N) :=
      fun e ↦ if e.1 = {i₀} then ∅ else E e
    refine ⟨E', ?_, ?_, ?_, ?_⟩
    · intro e
      dsimp only [E']
      split_ifs
      · exact isDep_empty e.1
      · exact hE e
    · intro e
      dsimp only [E']
      split_ifs
      · exact Set.empty_subset _
      · exact Set.Subset.rfl
    · intro e
      dsimp only [E']
      split_ifs with he
      · rw [Set.sdiff_empty]
        have hEe : E e = A i₀ := by
          have heq : e = ⟨{i₀}, Finset.card_singleton i₀⟩ := Subtype.ext he
          rw [heq]
        rw [hEe]
        exact hi₀.trans (min_le_left ε 1)
      · rw [Set.sdiff_self, finProb_empty]
        exact hε.le
    · rw [Set.eq_empty_iff_forall_notMem]
      intro x hx
      have h1 := Set.mem_iInter.mp hx ⟨{i₀}, Finset.card_singleton i₀⟩
      simp [E'] at h1
  -- Main case `2 ≤ r ≤ k`: Loeb-space ultraproduct argument.
  have hr2 : 2 ≤ r := by omega
  let ε₁ : ℝ := min ε 1
  have hε₁_pos : 0 < ε₁ := lt_min hε zero_lt_one
  have hε₁_le1 : ε₁ ≤ 1 := min_le_right ε 1
  by_contra hno
  push Not at hno
  have hcounter : ∀ n : ℕ, ∃ (N : ℕ) (_ : 0 < N)
      (E : {e : Finset (Fin k) // e.card = r} → Set (Fin k → Fin N)),
      (∀ e, IsDep e.1 (E e)) ∧
      finProb (⋂ e, E e) ≤ 1 / ((n : ℝ) + 1) ∧
      ∀ E' : {e : Finset (Fin k) // e.card = r} → Set (Fin k → Fin N),
        (∀ e, IsDep e.1 (E' e)) → (∀ e, E' e ⊆ E e) →
        (∀ e, finProb (E e \ E' e) ≤ ε₁) → (⋂ e, E' e).Nonempty := by
    intro n
    obtain ⟨N, hN, E, hE, hprob, hfail⟩ := hno (1 / ((n : ℝ) + 1)) (by positivity)
    refine ⟨N, hN, E, hE, hprob, fun E' h1 h2 h3 ↦ ?_⟩
    exact hfail E' h1 h2 fun e ↦ (h3 e).trans (min_le_left ε 1)
  choose N hN En hEn_dep hEn_prob hEn_fail using hcounter
  let μ : Measure (UltraSpace k N) := loebMeasure hN
  let E : {e : Finset (Fin k) // e.card = r} → Set (UltraSpace k N) :=
    fun e ↦ internalSet (fun n ↦ En n e)
  have hE_alg : ∀ e, E e ∈ internalAlgebra e.1 := fun e ↦
    ⟨fun n ↦ En n e, fun n ↦ hEn_dep n e, rfl⟩
  have hE_m : ∀ e, MeasurableSet (E e) := fun e ↦
    measurableSet_of_mem_internalAlgebra (hE_alg e)
  -- Step 1: `μ (⋂ e, E e) = 0`.
  have hInterE_eq : (⋂ e, E e) = internalSet (fun n ↦ ⋂ e, En n e) := by
    have h1 : (⋂ e, E e) = ⋂ e ∈ (Finset.univ : Finset {e : Finset (Fin k) // e.card = r}),
        internalSet (fun n ↦ En n e) := by
      ext x; simp [E]
    rw [h1, internalSet_biInter]
    congr 1; funext n; ext y; simp
  have hμInterE : μ (⋂ e, E e) = 0 := by
    have htoReal : (μ (⋂ e, E e)).toReal = 0 := by
      rw [hInterE_eq, loebMeasure_internalSet_toReal hN]
      have hlim_nn :
          0 ≤ limUnder (ultraFilter : Filter ℕ) (fun n ↦ finProb (⋂ e, En n e)) :=
        ge_of_tendsto (tendsto_limUnder_ultraFilter fun n ↦ finProb_mem_Icc (hN n) _).1
          (Eventually.of_forall fun n ↦ finProb_nonneg _)
      have hlim_le : ∀ η > 0,
          limUnder (ultraFilter : Filter ℕ) (fun n ↦ finProb (⋂ e, En n e)) ≤ η := by
        intro η hη
        obtain ⟨K, hK⟩ := exists_nat_gt (1 / η)
        have hev : ∀ᶠ n in (ultraFilter : Filter ℕ), finProb (⋂ e, En n e) ≤ η := by
          have hge : ∀ᶠ n in (ultraFilter : Filter ℕ), K ≤ n :=
            Filter.hyperfilter_le_cofinite
              (Nat.cofinite_eq_atTop.symm ▸ Filter.eventually_ge_atTop K)
          refine hge.mono fun n hn ↦ (hEn_prob n).trans ?_
          rw [div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
          have h1 : 1 < (K : ℝ) * η := (div_lt_iff₀ hη).mp hK
          have hKn : (K : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
          nlinarith
        exact le_of_tendsto (tendsto_limUnder_ultraFilter fun n ↦ finProb_mem_Icc (hN n) _).1 hev
      by_contra hne
      have hpos : 0 < limUnder (ultraFilter : Filter ℕ) (fun n ↦ finProb (⋂ e, En n e)) :=
        lt_of_le_of_ne hlim_nn (Ne.symm hne)
      have hhalf :=
        hlim_le (limUnder (ultraFilter : Filter ℕ) (fun n ↦ finProb (⋂ e, En n e)) / 2)
          (by positivity)
      linarith
    exact (ENNReal.toReal_eq_zero_iff _).mp htoReal |>.resolve_right (measure_ne_top μ _)
  -- Step 2: Define `q e = unitCondExp hN e.1 1_{E e}` and `S e = {x | 0 < q e x}`.
  let q : {e : Finset (Fin k) // e.card = r} → UltraSpace k N → ℝ :=
    fun e ↦ unitCondExp hN e.1 ((E e).indicator (fun _ ↦ (1 : ℝ)))
  let S : {e : Finset (Fin k) // e.card = r} → Set (UltraSpace k N) :=
    fun e ↦ {x | 0 < q e x}
  have hS_lower : ∀ e, MeasurableSet[lowerSigma e.1] (S e) := fun e ↦
    (measurable_unitCondExp hN e.1 _) measurableSet_Ioi
  have hS_m : ∀ e, MeasurableSet (S e) := fun e ↦ lowerSigma_le_ambient e.1 _ (hS_lower e)
  have hμDiff_zero : ∀ e, μ (E e \ S e) = 0 := by
    intro e
    have htoReal : (μ (E e \ S e)).toReal = 0 := by
      have hind_int : Integrable ((E e).indicator (fun _ ↦ (1 : ℝ))) μ :=
        (integrable_const (1 : ℝ)).indicator (hE_m e)
      have hind_mem : ∀ x, (E e).indicator (fun _ ↦ (1 : ℝ)) x ∈ Set.Icc (0 : ℝ) 1 := by
        intro x; by_cases hx : x ∈ E e <;> simp [hx]
      have h1 : (μ (E e \ S e)).toReal =
          ∫ x in (S e)ᶜ, (E e).indicator (fun _ ↦ (1 : ℝ)) x ∂μ := by
        rw [← integral_indicator (hS_m e).compl, Set.indicator_indicator, Set.inter_comm,
          integral_indicator_const (1 : ℝ) ((hE_m e).inter (hS_m e).compl), smul_eq_mul, mul_one,
          Measure.real_def, Set.sdiff_eq]
      have h2 : ∫ x in (S e)ᶜ, q e x ∂μ = 0 := by
        have hzero : ∀ x ∈ (S e)ᶜ, q e x = 0 := by
          intro x hx
          have hle0 : q e x ≤ 0 := not_lt.mp hx
          exact le_antisymm hle0 (unitCondExp_mem_Icc hN e.1 _ x).1
        rw [setIntegral_congr_fun (hS_m e).compl hzero, integral_zero]
      rw [h1, ← setIntegral_unitCondExp hN e.1 hind_int hind_mem (hS_lower e).compl, h2]
    exact (ENNReal.toReal_eq_zero_iff _).mp htoReal |>.resolve_right (measure_ne_top μ _)
  -- Step 3: Peeling off `e` via conditional independence gives `∫ ∏ q e = 0`, so `μ(⋂ S e) = 0`.
  have hpeel_q : ∀ K : Finset {e : Finset (Fin k) // e.card = r},
      ∫ x, (∏ e ∈ K, (E e).indicator (fun _ ↦ (1 : ℝ)) x) *
          (∏ e ∈ Finset.univ \ K, q e x) ∂μ =
      ∫ x, ∏ e : {e : Finset (Fin k) // e.card = r}, q e x ∂μ := by
    intro K
    induction K using Finset.induction_on with
    | empty => simp
    | insert e₀ K' he₀ ihK =>
      have hdiff_ins : Finset.univ \ K' = insert e₀ (Finset.univ \ insert e₀ K') := by
        ext e
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert]
        by_cases h : e = e₀ <;> simp [h, he₀]
      have he₀_notDiff : e₀ ∉ Finset.univ \ insert e₀ K' := by simp
      let ι := {e : {e : Finset (Fin k) // e.card = r} // e ≠ e₀}
      let Sι : ι → Finset (Fin k) := fun i ↦ i.1.1
      let gι : ι → UltraSpace k N → ℝ := fun i x ↦
        if i.1 ∈ K' then (E i.1).indicator (fun _ ↦ (1 : ℝ)) x else q i.1 x
      have hSι : ∀ i : ι, ¬ (e₀.1 ⊆ Sι i) := fun i hsub ↦
        i.2 (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [e₀.2, i.1.2])).symm)
      have hgι_meas : ∀ i : ι, Measurable[coordSigma (Sι i)] (gι i) := fun i ↦ by
        dsimp only [gι, Sι]
        split_ifs
        · exact measurable_const.indicator
            (measurableSet_coordSigma_of_mem_internalAlgebra (hE_alg i.1))
        · exact (measurable_unitCondExp hN i.1.1 _).mono (lowerSigma_le_coordSigma i.1.1) le_rfl
      have hgι_bdd : ∀ i x, |gι i x| ≤ 1 := fun i x ↦ by
        dsimp only [gι]
        split_ifs
        · by_cases hx : x ∈ E i.1 <;> simp [hx]
        · have hm := unitCondExp_mem_Icc hN i.1.1 ((E i.1).indicator (fun _ ↦ (1 : ℝ))) x
          rw [abs_of_nonneg hm.1]; exact hm.2
      have hprod_gι : ∀ x, (∏ i : ι, gι i x) =
          (∏ e ∈ K', (E e).indicator (fun _ ↦ (1 : ℝ)) x) *
            (∏ e ∈ Finset.univ \ insert e₀ K', q e x) := by
        intro x
        have herase : Finset.univ.erase e₀ = K' ∪ (Finset.univ \ insert e₀ K') := by
          ext e
          simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
            Finset.mem_sdiff, Finset.mem_insert]
          by_cases h : e = e₀
          · subst h; simp [he₀]
          · by_cases hK : e ∈ K' <;> simp [h, hK]
        have hdisj : Disjoint K' (Finset.univ \ insert e₀ K') := by
          rw [Finset.disjoint_left]
          intro e he1 he2
          exact (Finset.mem_sdiff.mp he2).2 (Finset.mem_insert_of_mem he1)
        have hcoe : (∏ i : ι, gι i x) =
            ∏ e ∈ Finset.univ.erase e₀,
              if e ∈ K' then (E e).indicator (fun _ ↦ (1 : ℝ)) x else q e x := by
          rw [← Finset.prod_coe_sort (Finset.univ.erase e₀)]
          refine Fintype.prod_equiv
            (Equiv.subtypeEquivRight fun e ↦ by simp) _ _ (fun _ ↦ rfl)
        rw [hcoe, herase, Finset.prod_union hdisj]
        congr 1
        · exact Finset.prod_congr rfl fun e he ↦ by simp [he]
        · refine Finset.prod_congr rfl fun e he ↦ ?_
          have hnot : e ∉ K' := fun h ↦ (Finset.mem_sdiff.mp he).2 (Finset.mem_insert_of_mem h)
          simp [hnot]
      have hf0_meas : Measurable[coordSigma e₀.1] ((E e₀).indicator (fun _ ↦ (1 : ℝ))) :=
        measurable_const.indicator (measurableSet_coordSigma_of_mem_internalAlgebra (hE_alg e₀))
      have hf0_mem : ∀ x, (E e₀).indicator (fun _ ↦ (1 : ℝ)) x ∈ Set.Icc (0 : ℝ) 1 := by
        intro x; by_cases hx : x ∈ E e₀ <;> simp [hx]
      have hlhs : (fun x ↦ (∏ e ∈ insert e₀ K', (E e).indicator (fun _ ↦ (1 : ℝ)) x) *
          (∏ e ∈ Finset.univ \ insert e₀ K', q e x)) =
          fun x ↦ (E e₀).indicator (fun _ ↦ (1 : ℝ)) x * ∏ i : ι, gι i x := by
        funext x; rw [hprod_gι x, Finset.prod_insert he₀]; ring
      have hrhs : (fun x ↦ (∏ e ∈ K', (E e).indicator (fun _ ↦ (1 : ℝ)) x) *
          (∏ e ∈ Finset.univ \ K', q e x)) =
          fun x ↦ q e₀ x * ∏ i : ι, gι i x := by
        funext x; rw [hprod_gι x, hdiff_ins, Finset.prod_insert he₀_notDiff]; ring
      rw [hlhs, integral_mul_prod_eq_unitCondExp hN hf0_meas hf0_mem hSι hgι_meas hgι_bdd,
        ← hrhs]
      exact ihK
  have hint_prod_q : ∫ x, ∏ e : {e : Finset (Fin k) // e.card = r}, q e x ∂μ = 0 := by
    have h1 := hpeel_q Finset.univ
    simp only [Finset.sdiff_self, Finset.prod_empty, mul_one] at h1
    rw [← h1]
    have hpt : ∀ x, (∏ e : {e : Finset (Fin k) // e.card = r},
        (E e).indicator (fun _ ↦ (1 : ℝ)) x) =
        (⋂ e, E e).indicator (fun _ ↦ (1 : ℝ)) x := by
      intro x
      by_cases hx : x ∈ ⋂ e, E e
      · rw [Set.indicator_of_mem hx]
        exact Finset.prod_eq_one fun e _ ↦ Set.indicator_of_mem (Set.mem_iInter.mp hx e) _
      · rw [Set.indicator_of_notMem hx]
        simp only [Set.mem_iInter, not_forall] at hx
        obtain ⟨e, he⟩ := hx
        exact Finset.prod_eq_zero (Finset.mem_univ e) (Set.indicator_of_notMem he _)
    simp_rw [hpt]
    rw [integral_indicator_const (1 : ℝ) (MeasurableSet.iInter hE_m), smul_eq_mul, mul_one,
      Measure.real_def, hμInterE, ENNReal.toReal_zero]
  have hμInterS : μ (⋂ e, S e) = 0 := by
    have hprod_m : Measurable (fun x ↦ ∏ e : {e : Finset (Fin k) // e.card = r}, q e x) :=
      Finset.measurable_prod Finset.univ fun e _ ↦
        (measurable_unitCondExp hN e.1 _).mono (lowerSigma_le_ambient e.1) le_rfl
    have hprod_int : Integrable (fun x ↦ ∏ e : {e : Finset (Fin k) // e.card = r}, q e x) μ :=
      Integrable.of_bound hprod_m.aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, Finset.abs_prod]
        exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun e _ ↦ by
          have hm := unitCondExp_mem_Icc hN e.1 ((E e).indicator (fun _ ↦ (1 : ℝ))) x
          rw [abs_of_nonneg hm.1]; exact hm.2)
    have hprod_nn : 0 ≤ᵐ[μ] fun x ↦ ∏ e : {e : Finset (Fin k) // e.card = r}, q e x :=
      Eventually.of_forall fun x ↦ Finset.prod_nonneg fun e _ ↦
        (unitCondExp_mem_Icc hN e.1 _ x).1
    have hae0 : (fun x ↦ ∏ e : {e : Finset (Fin k) // e.card = r}, q e x) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hprod_nn hprod_int).mp hint_prod_q
    have hsub : (⋂ e, S e) ⊆
        {x | (∏ e : {e : Finset (Fin k) // e.card = r}, q e x) ≠ 0} := by
      intro x hx
      exact (Finset.prod_pos fun e _ ↦ Set.mem_iInter.mp hx e).ne'
    exact measure_mono_null hsub (ae_iff.mp hae0)
  -- Step 4: Build the top-down internal partition tower for `S`.
  obtain ⟨M, π, R, δ, γ, η, hM_pos, hπ_mem, hR_top, hη_top, hR_bdd, hδ_bdd, hγ_pos,
    hδ_eq, hη_eq, hparam, htop_approx, hmid_approx⟩ :=
    exists_partition_tower hr2 hrk hN hε₁_pos hε₁_le1 S hS_lower
  let Nr : ℝ := (k.choose r : ℝ)
  have hNr_ge1 : (1 : ℝ) ≤ Nr := Nat.one_le_cast.mpr (Nat.choose_pos hrk)
  have hNr_pos : 0 < Nr := by linarith
  -- Step 5: Define the internal bad sets `BadTop`, `BadZero`, `BadLow`, `BadErr`, and `V e`.
  let BadTop : {e : Finset (Fin k) // e.card = r} → Set (UltraSpace k N) := fun e ↦
    ⋃ a ∈ Finset.univ.filter (fun a : LowerCode M e.1 ↦
      finCondExpVal μ (fullLower π e.1) ((S e).indicator (fun _ ↦ (1 : ℝ))) a <
        1 - 1 / (8 * Nr)),
      fullLower π e.1 ⁻¹' {a}
  let BadZero : Fin k → Set (UltraSpace k N) := fun i ↦
    ⋃ c ∈ Finset.univ.filter (fun c : Fin (M ({i} : Finset (Fin k)).card) ↦
      μ (π {i} ⁻¹' {c}) = 0),
      π {i} ⁻¹' {c}
  let BadLow : Finset (Fin k) → Set (UltraSpace k N) := fun s ↦
    ⋃ p ∈ Finset.univ.filter (fun p : Fin (M s.card) × LowerCode M s ↦
      μ (fullLower π s ⁻¹' {p.2}) = 0 ∨
      (μ (π s ⁻¹' {p.1} ∩ fullLower π s ⁻¹' {p.2})).toReal <
        δ s.card * (μ (fullLower π s ⁻¹' {p.2})).toReal),
      (π s ⁻¹' {p.1} ∩ fullLower π s ⁻¹' {p.2})
  let BadErr : Finset (Fin k) → Set (UltraSpace k N) := fun s ↦
    ⋃ p ∈ Finset.univ.filter (fun p : Fin (M s.card) × LowerCode M s ↦
      γ s.card * (μ (fullLower π s ⁻¹' {p.2})).toReal <
        ∫ x in fullLower π s ⁻¹' {p.2},
          |cellCondExp hN π s p.1 x -
            finCondExpVal μ (fullLower π s) (cellCondExp hN π s p.1) p.2| ∂μ),
      fullLower π s ⁻¹' {p.2}
  let Bad : {e : Finset (Fin k) // e.card = r} → Set (UltraSpace k N) := fun e ↦
    BadTop e ∪ (⋃ i ∈ e.1, BadZero i) ∪
      (⋃ l ∈ Finset.Icc 2 (r - 1), ⋃ s ∈ e.1.powersetCard l, BadLow s ∪ BadErr s)
  let V : {e : Finset (Fin k) // e.card = r} → Set (UltraSpace k N) := fun e ↦ E e \ Bad e
  -- Step 5a: Every `V e` belongs to `internalAlgebra e.1`.
  have hBad_alg : ∀ e, Bad e ∈ internalAlgebra e.1 := by
    intro e
    have h1 : BadTop e ∈ internalAlgebra e.1 :=
      biUnion_mem_internalAlgebra _ fun a _ ↦
        fullLower_fiber_mem_internalAlgebra
          (fun t c h1 h2 ↦ hπ_mem t c h1 (by rw [e.2] at h2; omega)) a
    have h2 : (⋃ i ∈ e.1, BadZero i) ∈ internalAlgebra e.1 :=
      biUnion_mem_internalAlgebra e.1 fun i hi ↦
        biUnion_mem_internalAlgebra _ fun c _ ↦
          internalAlgebra_mono (Finset.singleton_subset_iff.mpr hi)
            (hπ_mem {i} c (by simp) (by simp; omega))
    have h3 : (⋃ l ∈ Finset.Icc 2 (r - 1),
        ⋃ s ∈ e.1.powersetCard l, BadLow s ∪ BadErr s) ∈ internalAlgebra e.1 := by
      refine biUnion_mem_internalAlgebra _ fun l hl ↦
        biUnion_mem_internalAlgebra _ fun s hs ↦ ?_
      have hse : s ⊆ e.1 := (Finset.mem_powersetCard.mp hs).1
      have hsl : s.card = l := (Finset.mem_powersetCard.mp hs).2
      have hl2 : 2 ≤ l := (Finset.mem_Icc.mp hl).1
      have hlr : l ≤ r - 1 := (Finset.mem_Icc.mp hl).2
      refine (isSetRing_internalAlgebra e.1).union_mem ?_ ?_
      · refine biUnion_mem_internalAlgebra _ fun p _ ↦ internalAlgebra_mono hse ?_
        exact inter_mem_internalAlgebra (hπ_mem s p.1 (by omega) (by omega))
          (fullLower_fiber_mem_internalAlgebra
            (fun t c h1 h2 ↦ hπ_mem t c h1 (by omega)) p.2)
      · refine biUnion_mem_internalAlgebra _ fun p _ ↦ internalAlgebra_mono hse ?_
        exact fullLower_fiber_mem_internalAlgebra
          (fun t c h1 h2 ↦ hπ_mem t c h1 (by omega)) p.2
    exact (isSetRing_internalAlgebra e.1).union_mem
      ((isSetRing_internalAlgebra e.1).union_mem h1 h2) h3
  have hV_alg : ∀ e, V e ∈ internalAlgebra e.1 := fun e ↦
    (isSetRing_internalAlgebra e.1).sdiff_mem (hE_alg e) (hBad_alg e)
  -- Step 5b: Measure bound `(μ (E e \ V e)).toReal < ε₁` for every `e`.
  have hBadTop_le : ∀ e, (μ (E e ∩ BadTop e)).toReal < ε₁ / (8 * ((r : ℝ) + 1)) := by
    intro e
    have hsub : E e ∩ BadTop e ⊆ (E e \ S e) ∪ (S e ∩ BadTop e) := by
      intro x ⟨hxE, hxB⟩
      by_cases hxS : x ∈ S e
      · exact Or.inr ⟨hxS, hxB⟩
      · exact Or.inl ⟨hxE, hxS⟩
    have hE_le_S : (μ (E e ∩ BadTop e)).toReal ≤ (μ (S e ∩ BadTop e)).toReal := by
      have h1 : μ (E e ∩ BadTop e) ≤ μ (S e ∩ BadTop e) := by
        calc μ (E e ∩ BadTop e)
            ≤ μ ((E e \ S e) ∪ (S e ∩ BadTop e)) := measure_mono hsub
          _ ≤ μ (E e \ S e) + μ (S e ∩ BadTop e) := measure_union_le _ _
          _ = μ (S e ∩ BadTop e) := by rw [hμDiff_zero e, zero_add]
      exact ENNReal.toReal_mono (measure_ne_top μ _) h1
    let badA := Finset.univ.filter (fun a : LowerCode M e.1 ↦
      finCondExpVal μ (fullLower π e.1) ((S e).indicator (fun _ ↦ (1 : ℝ))) a <
        1 - 1 / (8 * Nr))
    have hfib_m : ∀ a : LowerCode M e.1, MeasurableSet (fullLower π e.1 ⁻¹' {a}) := fun a ↦
      measurableSet_of_mem_internalAlgebra
        (fullLower_fiber_mem_internalAlgebra
          (fun t c h1 h2 ↦ hπ_mem t c h1 (by rw [e.2] at h2; omega)) a)
    have hsum_bound : (μ (S e ∩ BadTop e)).toReal ≤
        ∑ a ∈ badA, (μ (S e ∩ fullLower π e.1 ⁻¹' {a})).toReal := by
      have hunion : S e ∩ BadTop e = ⋃ a ∈ badA, (S e ∩ fullLower π e.1 ⁻¹' {a}) := by
        ext x; simp [BadTop, badA]
      rw [hunion]
      have hle : μ (⋃ a ∈ badA, (S e ∩ fullLower π e.1 ⁻¹' {a})) ≤
          ∑ a ∈ badA, μ (S e ∩ fullLower π e.1 ⁻¹' {a}) := measure_biUnion_finset_le _ _
      calc (μ (⋃ a ∈ badA, (S e ∩ fullLower π e.1 ⁻¹' {a}))).toReal
          ≤ (∑ a ∈ badA, μ (S e ∩ fullLower π e.1 ⁻¹' {a})).toReal :=
            ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top μ _) hle
        _ = ∑ a ∈ badA, (μ (S e ∩ fullLower π e.1 ⁻¹' {a})).toReal :=
            ENNReal.toReal_sum fun _ _ ↦ measure_ne_top μ _
    have hterm : ∀ a ∈ badA, (μ (S e ∩ fullLower π e.1 ⁻¹' {a})).toReal ≤
        (8 * Nr) * ∫ x in fullLower π e.1 ⁻¹' {a},
          |(S e).indicator (fun _ ↦ (1 : ℝ)) x -
            finCondExpVal μ (fullLower π e.1)
              ((S e).indicator (fun _ ↦ (1 : ℝ))) a| ∂μ := by
      intro a ha
      have hhalf : 1 / (8 * Nr) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) zero_lt_two]
        linarith
      have h1 := measure_inter_fiber_le_div_mul_l1 (hS_m e) (hfib_m a)
        (θ := 1 / (8 * Nr)) (by positivity) hhalf (Finset.mem_filter.mp ha).2
      simpa only [one_div_one_div] using h1
    have hint_diff : Integrable (fun x ↦ |(S e).indicator (fun _ ↦ (1 : ℝ)) x -
        finCondExp μ (fullLower π e.1) ((S e).indicator (fun _ ↦ (1 : ℝ))) x|) μ := by
      simp_rw [finCondExp_eq_val]
      exact (((integrable_const (1 : ℝ)).indicator (hS_m e)).sub
        (integrable_of_comp_finPartition hfib_m _)).abs
    have htotal : ∑ a ∈ badA, ∫ x in fullLower π e.1 ⁻¹' {a},
        |(S e).indicator (fun _ ↦ (1 : ℝ)) x -
          finCondExpVal μ (fullLower π e.1) ((S e).indicator (fun _ ↦ (1 : ℝ))) a| ∂μ ≤
        ∫ x, |(S e).indicator (fun _ ↦ (1 : ℝ)) x -
          finCondExp μ (fullLower π e.1) ((S e).indicator (fun _ ↦ (1 : ℝ))) x| ∂μ := by
      rw [integral_eq_sum_fibers hfib_m hint_diff]
      have hsub_le := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ badA)
        (f := fun a ↦ ∫ x in fullLower π e.1 ⁻¹' {a},
          |(S e).indicator (fun _ ↦ (1 : ℝ)) x -
            finCondExp μ (fullLower π e.1) ((S e).indicator (fun _ ↦ (1 : ℝ))) x| ∂μ)
        (fun a _ _ ↦ setIntegral_nonneg (hfib_m a) fun _ _ ↦ abs_nonneg _)
      refine le_trans ?_ hsub_le
      refine Finset.sum_le_sum fun a _ ↦ le_of_eq <| setIntegral_congr_fun (hfib_m a) fun x hx ↦ ?_
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx
      rw [finCondExp_eq_val, hx]
    calc (μ (E e ∩ BadTop e)).toReal
        ≤ (μ (S e ∩ BadTop e)).toReal := hE_le_S
      _ ≤ ∑ a ∈ badA, (μ (S e ∩ fullLower π e.1 ⁻¹' {a})).toReal := hsum_bound
      _ ≤ ∑ a ∈ badA, (8 * Nr) * ∫ x in fullLower π e.1 ⁻¹' {a},
            |(S e).indicator (fun _ ↦ (1 : ℝ)) x -
              finCondExpVal μ (fullLower π e.1)
                ((S e).indicator (fun _ ↦ (1 : ℝ))) a| ∂μ :=
          Finset.sum_le_sum hterm
      _ = (8 * Nr) * ∑ a ∈ badA, ∫ x in fullLower π e.1 ⁻¹' {a},
            |(S e).indicator (fun _ ↦ (1 : ℝ)) x -
              finCondExpVal μ (fullLower π e.1)
                ((S e).indicator (fun _ ↦ (1 : ℝ))) a| ∂μ := by
          rw [Finset.mul_sum]
      _ ≤ (8 * Nr) * ∫ x, |(S e).indicator (fun _ ↦ (1 : ℝ)) x -
            finCondExp μ (fullLower π e.1) ((S e).indicator (fun _ ↦ (1 : ℝ))) x| ∂μ :=
          mul_le_mul_of_nonneg_left htotal (by positivity)
      _ < (8 * Nr) * η r := mul_lt_mul_of_pos_left (htop_approx e) (by positivity)
      _ = ε₁ / (8 * ((r : ℝ) + 1)) := by
          rw [hη_top]
          have hcr : (k.choose r : ℝ) ≠ 0 := hNr_pos.ne'
          dsimp only [Nr]
          field_simp [hcr]
          ring
  have hBadZero_zero : ∀ i : Fin k, μ (BadZero i) = 0 := by
    intro i
    dsimp only [BadZero]
    refine le_antisymm ((measure_biUnion_finset_le _ _).trans ?_) bot_le
    rw [Finset.sum_eq_zero fun c hc ↦ (Finset.mem_filter.mp hc).2]
  have hBadLow_le : ∀ s : Finset (Fin k), 2 ≤ s.card → s.card ≤ r - 1 →
      (μ (BadLow s)).toReal ≤ (M s.card : ℝ) * δ s.card := by
    intro s hs1 hs2
    let badP := Finset.univ.filter (fun p : Fin (M s.card) × LowerCode M s ↦
      μ (fullLower π s ⁻¹' {p.2}) = 0 ∨
      (μ (π s ⁻¹' {p.1} ∩ fullLower π s ⁻¹' {p.2})).toReal <
        δ s.card * (μ (fullLower π s ⁻¹' {p.2})).toReal)
    have hfib_m : ∀ a : LowerCode M s, MeasurableSet (fullLower π s ⁻¹' {a}) := fun a ↦
      measurableSet_of_mem_internalAlgebra
        (fullLower_fiber_mem_internalAlgebra (fun t c h1 h2 ↦ hπ_mem t c h1 (by omega)) a)
    have hsum_fib : ∑ a : LowerCode M s, (μ (fullLower π s ⁻¹' {a})).toReal = 1 := by
      have h1 := integral_eq_sum_fibers (μ := μ) hfib_m (integrable_const (1 : ℝ))
      simp only [integral_const, smul_eq_mul, mul_one, Measure.real_def,
        Measure.restrict_apply_univ, measure_univ, ENNReal.toReal_one] at h1
      exact h1.symm
    have hsub_le : (μ (BadLow s)).toReal ≤
        ∑ p ∈ badP, (μ (π s ⁻¹' {p.1} ∩ fullLower π s ⁻¹' {p.2})).toReal := by
      have hle : μ (BadLow s) ≤
          ∑ p ∈ badP, μ (π s ⁻¹' {p.1} ∩ fullLower π s ⁻¹' {p.2}) :=
        measure_biUnion_finset_le _ _
      calc (μ (BadLow s)).toReal
          ≤ (∑ p ∈ badP, μ (π s ⁻¹' {p.1} ∩ fullLower π s ⁻¹' {p.2})).toReal :=
            ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top μ _) hle
        _ = ∑ p ∈ badP, (μ (π s ⁻¹' {p.1} ∩ fullLower π s ⁻¹' {p.2})).toReal :=
            ENNReal.toReal_sum fun _ _ ↦ measure_ne_top μ _
    have hδ_nn : 0 ≤ δ s.card := (hδ_bdd s.card hs1 hs2).1.le
    calc (μ (BadLow s)).toReal
        ≤ ∑ p ∈ badP,
            (μ (π s ⁻¹' {p.1} ∩ fullLower π s ⁻¹' {p.2})).toReal := hsub_le
      _ ≤ ∑ p ∈ badP, δ s.card * (μ (fullLower π s ⁻¹' {p.2})).toReal := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          rcases (Finset.mem_filter.mp hp).2 with h0 | hlt
          · have hzero : μ (π s ⁻¹' {p.1} ∩ fullLower π s ⁻¹' {p.2}) = 0 :=
              measure_mono_null Set.inter_subset_right h0
            simp [hzero, h0]
          · exact hlt.le
      _ ≤ ∑ p : Fin (M s.card) × LowerCode M s,
            δ s.card * (μ (fullLower π s ⁻¹' {p.2})).toReal :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
            mul_nonneg hδ_nn ENNReal.toReal_nonneg
      _ = ∑ _c : Fin (M s.card), ∑ a : LowerCode M s,
            δ s.card * (μ (fullLower π s ⁻¹' {a})).toReal := Fintype.sum_prod_type _
      _ = (M s.card : ℝ) *
            (δ s.card * ∑ a : LowerCode M s, (μ (fullLower π s ⁻¹' {a})).toReal) := by
          simp [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      _ = (M s.card : ℝ) * δ s.card := by rw [hsum_fib, mul_one]
  have hBadErr_le : ∀ s : Finset (Fin k), 2 ≤ s.card → s.card ≤ r - 1 →
      (μ (BadErr s)).toReal ≤ (M s.card : ℝ) * (η s.card / γ s.card) := by
    intro s hs1 hs2
    let badP := Finset.univ.filter (fun p : Fin (M s.card) × LowerCode M s ↦
      γ s.card * (μ (fullLower π s ⁻¹' {p.2})).toReal <
        ∫ x in fullLower π s ⁻¹' {p.2},
          |cellCondExp hN π s p.1 x -
            finCondExpVal μ (fullLower π s) (cellCondExp hN π s p.1) p.2| ∂μ)
    have hfib_m : ∀ a : LowerCode M s, MeasurableSet (fullLower π s ⁻¹' {a}) := fun a ↦
      measurableSet_of_mem_internalAlgebra
        (fullLower_fiber_mem_internalAlgebra (fun t c h1 h2 ↦ hπ_mem t c h1 (by omega)) a)
    have hγs : 0 < γ s.card := hγ_pos s.card hs1 hs2
    have hsub_le : (μ (BadErr s)).toReal ≤
        ∑ p ∈ badP, (μ (fullLower π s ⁻¹' {p.2})).toReal := by
      have hle : μ (BadErr s) ≤ ∑ p ∈ badP, μ (fullLower π s ⁻¹' {p.2}) :=
        measure_biUnion_finset_le _ _
      calc (μ (BadErr s)).toReal
          ≤ (∑ p ∈ badP, μ (fullLower π s ⁻¹' {p.2})).toReal :=
            ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top μ _) hle
        _ = ∑ p ∈ badP, (μ (fullLower π s ⁻¹' {p.2})).toReal :=
            ENNReal.toReal_sum fun _ _ ↦ measure_ne_top μ _
    have hsum_c : ∀ c : Fin (M s.card),
        ∑ a : LowerCode M s, ∫ x in fullLower π s ⁻¹' {a},
          |cellCondExp hN π s c x -
            finCondExpVal μ (fullLower π s) (cellCondExp hN π s c) a| ∂μ ≤ η s.card := by
      intro c
      have hce_m : Measurable (cellCondExp hN π s c) :=
        (measurable_cellCondExp hN π s c).mono (lowerSigma_le_ambient s) le_rfl
      have hce_int : Integrable (cellCondExp hN π s c) μ :=
        Integrable.of_bound hce_m.aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ by
          have hm := cellCondExp_mem_Icc hN π s c x
          rw [Real.norm_eq_abs, abs_of_nonneg hm.1]; exact hm.2)
      have hint_diff : Integrable (fun x ↦ |cellCondExp hN π s c x -
          finCondExp μ (fullLower π s) (cellCondExp hN π s c) x|) μ := by
        simp_rw [finCondExp_eq_val]
        exact (hce_int.sub (integrable_of_comp_finPartition hfib_m _)).abs
      have heq : ∑ a : LowerCode M s, ∫ x in fullLower π s ⁻¹' {a},
          |cellCondExp hN π s c x -
            finCondExpVal μ (fullLower π s) (cellCondExp hN π s c) a| ∂μ =
          ∫ x, |cellCondExp hN π s c x -
            finCondExp μ (fullLower π s) (cellCondExp hN π s c) x| ∂μ := by
        rw [integral_eq_sum_fibers hfib_m hint_diff]
        refine Finset.sum_congr rfl fun a _ ↦ setIntegral_congr_fun (hfib_m a) fun x hx ↦ ?_
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx
        rw [finCondExp_eq_val, hx]
      rw [heq]
      exact (hmid_approx s c hs1 hs2).le
    calc (μ (BadErr s)).toReal
        ≤ ∑ p ∈ badP, (μ (fullLower π s ⁻¹' {p.2})).toReal := hsub_le
      _ ≤ ∑ p ∈ badP, (1 / γ s.card) * ∫ x in fullLower π s ⁻¹' {p.2},
            |cellCondExp hN π s p.1 x -
              finCondExpVal μ (fullLower π s) (cellCondExp hN π s p.1) p.2| ∂μ := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have hlt := (Finset.mem_filter.mp hp).2
          rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hγs, mul_comm]
          exact hlt.le
      _ ≤ ∑ p : Fin (M s.card) × LowerCode M s,
            (1 / γ s.card) * ∫ x in fullLower π s ⁻¹' {p.2},
            |cellCondExp hN π s p.1 x -
              finCondExpVal μ (fullLower π s) (cellCondExp hN π s p.1) p.2| ∂μ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p _ _ ↦
            mul_nonneg (by positivity) (setIntegral_nonneg (hfib_m p.2) fun _ _ ↦ abs_nonneg _)
      _ = ∑ c : Fin (M s.card), (1 / γ s.card) * ∑ a : LowerCode M s,
            ∫ x in fullLower π s ⁻¹' {a}, |cellCondExp hN π s c x -
              finCondExpVal μ (fullLower π s) (cellCondExp hN π s c) a| ∂μ := by
          rw [Fintype.sum_prod_type]
          exact Finset.sum_congr rfl fun c _ ↦ by rw [Finset.mul_sum]
      _ ≤ ∑ _c : Fin (M s.card), (1 / γ s.card) * η s.card :=
          Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left (hsum_c c) (by positivity)
      _ = (M s.card : ℝ) * (η s.card / γ s.card) := by
          simp [Finset.sum_const, nsmul_eq_mul, div_eq_inv_mul, mul_comm]
  have hDiff_lt : ∀ e, (μ (E e \ V e)).toReal < ε₁ := by
    intro e
    have hsub : E e \ V e ⊆ (E e ∩ BadTop e) ∪ (⋃ i ∈ e.1, BadZero i) ∪
        (⋃ l ∈ Finset.Icc 2 (r - 1), ⋃ s ∈ e.1.powersetCard l, BadLow s ∪ BadErr s) := by
      intro x ⟨hxE, hxV⟩
      have hxB : x ∈ Bad e := by
        by_contra hnot; exact hxV ⟨hxE, hnot⟩
      rcases hxB with (h1 | h2) | h3
      · exact Or.inl (Or.inl ⟨hxE, h1⟩)
      · exact Or.inl (Or.inr h2)
      · exact Or.inr h3
    have hzero_union : μ (⋃ i ∈ e.1, BadZero i) = 0 := by
      refine le_antisymm ((measure_biUnion_finset_le _ _).trans ?_) bot_le
      simp [hBadZero_zero]
    have hmid_le : (μ (⋃ l ∈ Finset.Icc 2 (r - 1),
        ⋃ s ∈ e.1.powersetCard l, BadLow s ∪ BadErr s)).toReal ≤
        ((r - 2 : ℕ) : ℝ) * (3 * ε₁ / (8 * ((r : ℝ) + 1))) := by
      have h1 : μ (⋃ l ∈ Finset.Icc 2 (r - 1),
          ⋃ s ∈ e.1.powersetCard l, BadLow s ∪ BadErr s) ≤
          ∑ l ∈ Finset.Icc 2 (r - 1),
            ∑ s ∈ e.1.powersetCard l, (μ (BadLow s) + μ (BadErr s)) := by
        refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
        refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
        exact measure_union_le _ _
      calc (μ (⋃ l ∈ Finset.Icc 2 (r - 1),
              ⋃ s ∈ e.1.powersetCard l, BadLow s ∪ BadErr s)).toReal
          ≤ (∑ l ∈ Finset.Icc 2 (r - 1),
              ∑ s ∈ e.1.powersetCard l, (μ (BadLow s) + μ (BadErr s))).toReal :=
            ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦
              ENNReal.sum_ne_top.mpr fun _ _ ↦
                ENNReal.add_ne_top.mpr ⟨measure_ne_top μ _, measure_ne_top μ _⟩) h1
        _ = ∑ l ∈ Finset.Icc 2 (r - 1),
              ∑ s ∈ e.1.powersetCard l, ((μ (BadLow s)).toReal + (μ (BadErr s)).toReal) := by
            rw [ENNReal.toReal_sum fun _ _ ↦ ENNReal.sum_ne_top.mpr fun _ _ ↦
              ENNReal.add_ne_top.mpr ⟨measure_ne_top μ _, measure_ne_top μ _⟩]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [ENNReal.toReal_sum fun _ _ ↦
              ENNReal.add_ne_top.mpr ⟨measure_ne_top μ _, measure_ne_top μ _⟩]
            exact Finset.sum_congr rfl fun s _ ↦
              ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)
        _ ≤ ∑ l ∈ Finset.Icc 2 (r - 1), (3 * ε₁ / (8 * ((r : ℝ) + 1))) := by
            refine Finset.sum_le_sum fun l hl ↦ ?_
            have hl2 : 2 ≤ l := (Finset.mem_Icc.mp hl).1
            have hlr : l ≤ r - 1 := (Finset.mem_Icc.mp hl).2
            have hCl_pos : (0 : ℝ) < (k.choose l : ℝ) :=
              Nat.cast_pos.mpr (Nat.choose_pos (by omega))
            have hMl_pos : (0 : ℝ) < (M l : ℝ) := Nat.cast_pos.mpr (hM_pos l (by omega) hlr)
            have hγl_pos : 0 < γ l := hγ_pos l hl2 hlr
            have hcard_le : (e.1.powersetCard l).card ≤ k.choose l := by
              rw [Finset.card_powersetCard, e.2]
              exact Nat.choose_le_choose l hrk
            calc ∑ s ∈ e.1.powersetCard l, ((μ (BadLow s)).toReal + (μ (BadErr s)).toReal)
                ≤ ∑ _s ∈ e.1.powersetCard l,
                    ((M l : ℝ) * δ l + (M l : ℝ) * (η l / γ l)) := by
                  refine Finset.sum_le_sum fun s hs ↦ ?_
                  have hsl : s.card = l := (Finset.mem_powersetCard.mp hs).2
                  rw [← hsl]
                  exact add_le_add (hBadLow_le s (by omega) (by omega))
                    (hBadErr_le s (by omega) (by omega))
              _ = ((e.1.powersetCard l).card : ℝ) *
                    ((M l : ℝ) * δ l + (M l : ℝ) * (η l / γ l)) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (k.choose l : ℝ) * ((M l : ℝ) * δ l + (M l : ℝ) * (η l / γ l)) := by
                  have hnn : 0 ≤ (M l : ℝ) * δ l + (M l : ℝ) * (η l / γ l) := by
                    have hδp := (hδ_bdd l hl2 hlr).1
                    have hηp : 0 ≤ η l := by rw [hη_eq l hl2 hlr]; positivity
                    positivity
                  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_le) hnn
              _ = 3 * ε₁ / (8 * ((r : ℝ) + 1)) := by
                  rw [hδ_eq l hl2 hlr, hη_eq l hl2 hlr]
                  have hr1 : ((r : ℝ) + 1) ≠ 0 := by positivity
                  field_simp [hCl_pos.ne', hMl_pos.ne', hγl_pos.ne', hr1]
                  ring
        _ = ((r - 2 : ℕ) : ℝ) * (3 * ε₁ / (8 * ((r : ℝ) + 1))) := by
            simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
            have hcc : r - 1 + 1 - 2 = r - 2 := by omega
            rw [hcc]
    have htotal : (μ (E e \ V e)).toReal ≤
        (μ (E e ∩ BadTop e)).toReal +
          (μ (⋃ l ∈ Finset.Icc 2 (r - 1),
            ⋃ s ∈ e.1.powersetCard l, BadLow s ∪ BadErr s)).toReal := by
      let Mset : Set (UltraSpace k N) :=
        ⋃ l ∈ Finset.Icc 2 (r - 1), ⋃ s ∈ e.1.powersetCard l, BadLow s ∪ BadErr s
      have h1 : μ (E e \ V e) ≤ μ (E e ∩ BadTop e) + μ Mset := by
        calc μ (E e \ V e)
            ≤ μ ((E e ∩ BadTop e) ∪ (⋃ i ∈ e.1, BadZero i) ∪ Mset) := measure_mono hsub
          _ ≤ μ ((E e ∩ BadTop e) ∪ (⋃ i ∈ e.1, BadZero i)) + μ Mset :=
              measure_union_le _ _
          _ ≤ (μ (E e ∩ BadTop e) + μ (⋃ i ∈ e.1, BadZero i)) + μ Mset :=
              add_le_add (measure_union_le _ _) le_rfl
          _ = μ (E e ∩ BadTop e) + μ Mset := by rw [hzero_union, add_zero]
      calc (μ (E e \ V e)).toReal
          ≤ (μ (E e ∩ BadTop e) + μ Mset).toReal :=
            ENNReal.toReal_mono
              (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ _, measure_ne_top μ _⟩) h1
        _ = (μ (E e ∩ BadTop e)).toReal + (μ Mset).toReal :=
            ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)
    have hr_cast : ((r - 2 : ℕ) : ℝ) = (r : ℝ) - 2 := Nat.cast_sub hr2
    have hlt_eps : ε₁ / (8 * ((r : ℝ) + 1)) +
        ((r - 2 : ℕ) : ℝ) * (3 * ε₁ / (8 * ((r : ℝ) + 1))) < ε₁ := by
      rw [hr_cast]
      have hpos : (0 : ℝ) < 8 * ((r : ℝ) + 1) := by positivity
      rw [← mul_div_assoc, ← add_div, div_lt_iff₀ hpos]
      nlinarith
    linarith [hBadTop_le e, hmid_le, htotal, hlt_eps]
  -- Step 6: Prove `⋂ e, V e = ∅` via `counting_lemma`.
  have hInterV_empty : (⋂ e, V e) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro x₀ hx₀
    let c : ∀ s : Finset (Fin k), Fin (M s.card) := fun s ↦ π s x₀
    have hex_sup : ∀ s : Finset (Fin k), s.card ≤ r →
        ∃ e : {e : Finset (Fin k) // e.card = r}, s ⊆ e.1 := by
      intro s hs
      obtain ⟨e, hse, hec⟩ := Finset.exists_superset_card_eq hs
        (by rw [Fintype.card_fin]; exact hrk)
      exact ⟨⟨e, hec⟩, hse⟩
    -- Check `hH1`, `hH2`, and singleton positivity for `c`.
    have hsing_pos : ∀ i : Fin k, 0 < atomDensity hN π c {i} := by
      intro i
      obtain ⟨e, hie⟩ := hex_sup {i} (by simp; omega)
      have hxV : x₀ ∈ V e := Set.mem_iInter.mp hx₀ e
      have hnotB : x₀ ∉ BadZero i := fun h ↦
        hxV.2 (Or.inl (Or.inr (Set.mem_biUnion (Finset.singleton_subset_iff.mp hie) h)))
      have hne0 : μ (π {i} ⁻¹' {c {i}}) ≠ 0 := by
        intro h0
        apply hnotB
        refine Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩) ?_
        simp [c]
      rw [atomDensity_card_one hN π c (Finset.card_singleton i), atomCell_def]
      exact ENNReal.toReal_pos hne0 (measure_ne_top μ _)
    have hH1 : ∀ s : Finset (Fin k), 2 ≤ s.card → s.card ≤ r - 1 →
        δ s.card ≤ atomDensity hN π c s := by
      intro s hs1 hs2
      obtain ⟨e, hse⟩ := hex_sup s (by omega)
      have hxV : x₀ ∈ V e := Set.mem_iInter.mp hx₀ e
      have hnotLow : x₀ ∉ BadLow s := fun h ↦
        hxV.2 (Or.inr (Set.mem_biUnion (Finset.mem_Icc.mpr ⟨hs1, hs2⟩)
          (Set.mem_biUnion (Finset.mem_powersetCard.mpr ⟨hse, rfl⟩) (Or.inl h))))
      let p0 : Fin (M s.card) × LowerCode M s := (c s, fun t ↦ c t.1)
      have hx_in : x₀ ∈ π s ⁻¹' {p0.1} ∩ fullLower π s ⁻¹' {p0.2} :=
        ⟨rfl, mem_fullLower_fiber_self π s x₀⟩
      have hnot_cond : ¬ (μ (fullLower π s ⁻¹' {p0.2}) = 0 ∨
          (μ (π s ⁻¹' {p0.1} ∩ fullLower π s ⁻¹' {p0.2})).toReal <
            δ s.card * (μ (fullLower π s ⁻¹' {p0.2})).toReal) := by
        intro hcond
        exact hnotLow
          (Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ p0, hcond⟩) hx_in)
      push Not at hnot_cond
      have hfib : fullLower π s ⁻¹' {p0.2} = atomSet π c (s.card - 1) s :=
        fullLower_fiber_eq_atomSet π c s
      rw [hfib] at hnot_cond
      rw [atomDensity_def, atomCell_def, ite_eq_right hnot_cond.1]
      have hpos : 0 < (μ (atomSet π c (s.card - 1) s)).toReal :=
        ENNReal.toReal_pos hnot_cond.1 (measure_ne_top μ _)
      rw [le_div_iff₀ hpos]
      exact hnot_cond.2
    have hH2 : ∀ s : Finset (Fin k), 2 ≤ s.card → s.card ≤ r - 1 →
        ∫ x in atomSet π c (s.card - 1) s,
          |cellCondExp hN π s (c s) x - atomDensity hN π c s| ∂μ ≤
        γ s.card * (μ (atomSet π c (s.card - 1) s)).toReal := by
      intro s hs1 hs2
      obtain ⟨e, hse⟩ := hex_sup s (by omega)
      have hxV : x₀ ∈ V e := Set.mem_iInter.mp hx₀ e
      have hnotErr : x₀ ∉ BadErr s := fun h ↦
        hxV.2 (Or.inr (Set.mem_biUnion (Finset.mem_Icc.mpr ⟨hs1, hs2⟩)
          (Set.mem_biUnion (Finset.mem_powersetCard.mpr ⟨hse, rfl⟩) (Or.inr h))))
      let p0 : Fin (M s.card) × LowerCode M s := (c s, fun t ↦ c t.1)
      have hx_in : x₀ ∈ fullLower π s ⁻¹' {p0.2} := mem_fullLower_fiber_self π s x₀
      have hnot_cond : ¬ (γ s.card * (μ (fullLower π s ⁻¹' {p0.2})).toReal <
          ∫ x in fullLower π s ⁻¹' {p0.2},
            |cellCondExp hN π s p0.1 x -
              finCondExpVal μ (fullLower π s) (cellCondExp hN π s p0.1) p0.2| ∂μ) := by
        intro hcond
        exact hnotErr
          (Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ p0, hcond⟩) hx_in)
      have hle := not_lt.mp hnot_cond
      have hfib : fullLower π s ⁻¹' {p0.2} = atomSet π c (s.card - 1) s :=
        fullLower_fiber_eq_atomSet π c s
      have hval : finCondExpVal μ (fullLower π s) (cellCondExp hN π s p0.1) p0.2 =
          atomDensity hN π c s :=
        finCondExpVal_cellCondExp_eq_atomDensity hN (by omega)
          (fun t ct h1 h2 ↦ hπ_mem t ct h1 (by omega))
          (fun ct ↦ hπ_mem s ct (by omega) hs2) c
      rw [hfib, hval] at hle
      exact hle
    -- Positivity of `D := atomProd hN π c (r - 1) Finset.univ`.
    let D : ℝ := atomProd hN π c (r - 1) Finset.univ
    have hD_pos : 0 < D := by
      dsimp only [D]
      rw [atomProd_def]
      refine Finset.prod_pos fun t ht ↦ ?_
      rw [mem_subSets] at ht
      by_cases ht1 : t.card = 1
      · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp ht1
        exact hsing_pos i
      · exact (hδ_bdd t.card (by omega) ht.2.2).1.trans_le (hH1 t (by omega) ht.2.2)
    have hCL := counting_lemma hN π c R δ γ (r - 1) (by omega)
      hπ_mem (fun l h1 h2 ↦ ⟨(hR_bdd l h1 h2).1.le, (hR_bdd l h1 h2).2⟩)
      hδ_bdd (fun l h1 h2 ↦ (hγ_pos l h1 h2).le) hparam hH1 hH2
    -- Lower bound `(μ (atomSet π c (r - 1) univ)).toReal ≥ (15 / 16) * D`.
    have hatomU_m : MeasurableSet (atomSet π c (r - 1) Finset.univ) :=
      coordSigma_le_ambient Finset.univ _ (measurableSet_atomSet hπ_mem c Finset.univ)
    have hU_ge : (15 / 16 : ℝ) * D ≤ (μ (atomSet π c (r - 1) Finset.univ)).toReal := by
      have h1 := (abs_sub_le_iff.mp
        (hCL Finset.univ ∅ (Finset.empty_subset _) (fun _ ↦ (1 : ℝ)) measurable_const
          (fun _ ↦ ⟨zero_le_one, le_rfl⟩))).2
      have hlhs :
          ∫ x, (1 : ℝ) *
              (atomSet π c (r - 1) Finset.univ).indicator (fun _ ↦ (1 : ℝ)) x ∂μ =
            (μ (atomSet π c (r - 1) Finset.univ)).toReal := by
        simp_rw [one_mul]
        rw [integral_indicator_const (1 : ℝ) hatomU_m, smul_eq_mul, mul_one, Measure.real_def]
      have hrhs :
          ∫ x, (1 : ℝ) *
              (atomSet π c (r - 1) ∅).indicator (fun _ ↦ (1 : ℝ)) x ∂μ = 1 := by
        simp_rw [one_mul, atomSet_empty_coord]
        rw [integral_indicator_const (1 : ℝ) MeasurableSet.univ, smul_eq_mul, mul_one,
          Measure.real_def, measure_univ, ENNReal.toReal_one]
      have hdiff0 : atomDiffProd hN π c (r - 1) Finset.univ ∅ = D :=
        atomDiffProd_empty_right hN π c (r - 1) Finset.univ
      rw [hlhs, hrhs, mul_one, hdiff0, hR_top] at h1
      have hle16 : 1 / (16 * Nr) ≤ 1 / 16 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      nlinarith
    -- Upper bound `(μ ((S e)ᶜ ∩ atomSet π c (r - 1) univ)).toReal ≤ (5 / (16 * Nr)) * D`.
    have hBadE_le : ∀ e : {e : Finset (Fin k) // e.card = r},
        (μ ((S e)ᶜ ∩ atomSet π c (r - 1) Finset.univ)).toReal ≤ (5 / (16 * Nr)) * D := by
      intro e
      have hxV : x₀ ∈ V e := Set.mem_iInter.mp hx₀ e
      have hnotTop : x₀ ∉ BadTop e := fun h ↦ hxV.2 (Or.inl (Or.inl h))
      let a0 : LowerCode M e.1 := fun t ↦ c t.1
      have hx_in : x₀ ∈ fullLower π e.1 ⁻¹' {a0} := mem_fullLower_fiber_self π e.1 x₀
      have hgood : 1 - 1 / (8 * Nr) ≤
          finCondExpVal μ (fullLower π e.1) ((S e).indicator (fun _ ↦ (1 : ℝ))) a0 := by
        by_contra hlt
        push Not at hlt
        exact hnotTop (Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ a0, hlt⟩) hx_in)
      have hfib_eq : fullLower π e.1 ⁻¹' {a0} = atomSet π c (r - 1) e.1 := by
        have h1 := fullLower_fiber_eq_atomSet π c e.1
        simpa [e.2, a0] using h1
      have hFe_m : MeasurableSet (atomSet π c (r - 1) e.1) :=
        coordSigma_le_ambient e.1 _ (measurableSet_atomSet hπ_mem c e.1)
      have hSc_Fe : (μ ((S e)ᶜ ∩ atomSet π c (r - 1) e.1)).toReal ≤
          (1 / (8 * Nr)) * (μ (atomSet π c (r - 1) e.1)).toReal := by
        by_cases h0 : μ (atomSet π c (r - 1) e.1) = 0
        · have hz : μ ((S e)ᶜ ∩ atomSet π c (r - 1) e.1) = 0 :=
            measure_mono_null Set.inter_subset_right h0
          simp [hz, h0]
        · have hpos : 0 < (μ (atomSet π c (r - 1) e.1)).toReal :=
            ENNReal.toReal_pos h0 (measure_ne_top μ _)
          have hintS :
              ∫ x in atomSet π c (r - 1) e.1, (S e).indicator (fun _ ↦ (1 : ℝ)) x ∂μ =
                (μ (S e ∩ atomSet π c (r - 1) e.1)).toReal := by
            rw [← integral_indicator hFe_m, Set.indicator_indicator, Set.inter_comm,
              integral_indicator_const (1 : ℝ) ((hS_m e).inter hFe_m), smul_eq_mul, mul_one,
              Measure.real_def]
          have hval_eq : finCondExpVal μ (fullLower π e.1)
              ((S e).indicator (fun _ ↦ (1 : ℝ))) a0 =
              (μ (S e ∩ atomSet π c (r - 1) e.1)).toReal /
                (μ (atomSet π c (r - 1) e.1)).toReal := by
            rw [finCondExpVal_def, hfib_eq, ite_eq_right h0, hintS]
          rw [hval_eq, le_div_iff₀ hpos] at hgood
          have hunion :
              (S e ∩ atomSet π c (r - 1) e.1) ∪ ((S e)ᶜ ∩ atomSet π c (r - 1) e.1) =
                atomSet π c (r - 1) e.1 := by
            ext x; by_cases hx : x ∈ S e <;> simp [hx]
          have hdisj : Disjoint (S e ∩ atomSet π c (r - 1) e.1)
              ((S e)ᶜ ∩ atomSet π c (r - 1) e.1) :=
            Set.disjoint_left.mpr fun x h1 h2 ↦ h2.1 h1.1
          have hadd : μ (atomSet π c (r - 1) e.1) =
              μ (S e ∩ atomSet π c (r - 1) e.1) +
                μ ((S e)ᶜ ∩ atomSet π c (r - 1) e.1) := by
            conv_lhs => rw [← hunion]
            exact measure_union hdisj ((hS_m e).compl.inter hFe_m)
          have haddR : (μ (atomSet π c (r - 1) e.1)).toReal =
              (μ (S e ∩ atomSet π c (r - 1) e.1)).toReal +
                (μ ((S e)ᶜ ∩ atomSet π c (r - 1) e.1)).toReal := by
            rw [hadd, ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)]
          linarith
      -- Bound `(μ (atomSet π c (r - 1) e.1)).toReal ≤ 2 * atomProd hN π c (r - 1) e.1`.
      have hFe_le :
          (μ (atomSet π c (r - 1) e.1)).toReal ≤ 2 * atomProd hN π c (r - 1) e.1 := by
        have h1 := (abs_sub_le_iff.mp
          (hCL e.1 ∅ (Finset.empty_subset _) (fun _ ↦ (1 : ℝ)) measurable_const
            (fun _ ↦ ⟨zero_le_one, le_rfl⟩))).1
        have hlhs :
            ∫ x, (1 : ℝ) * (atomSet π c (r - 1) e.1).indicator (fun _ ↦ (1 : ℝ)) x ∂μ =
              (μ (atomSet π c (r - 1) e.1)).toReal := by
          simp_rw [one_mul]
          rw [integral_indicator_const (1 : ℝ) hFe_m, smul_eq_mul, mul_one, Measure.real_def]
        have hrhs :
            ∫ x, (1 : ℝ) * (atomSet π c (r - 1) ∅).indicator (fun _ ↦ (1 : ℝ)) x ∂μ = 1 := by
          simp_rw [one_mul, atomSet_empty_coord]
          rw [integral_indicator_const (1 : ℝ) MeasurableSet.univ, smul_eq_mul, mul_one,
            Measure.real_def, measure_univ, ENNReal.toReal_one]
        have hdiff0 : atomDiffProd hN π c (r - 1) e.1 ∅ = atomProd hN π c (r - 1) e.1 :=
          atomDiffProd_empty_right hN π c (r - 1) e.1
        rw [hlhs, hrhs, mul_one, hdiff0] at h1
        have hRle := (hR_bdd (r - 1) (by omega) le_rfl).2
        have hap := atomProd_nonneg hN π c (r - 1) e.1
        nlinarith
      -- Apply `hCL` to `(univ, e.1, 1_{(S e)ᶜ})`.
      have hw_meas : Measurable[coordSigma e.1] ((S e)ᶜ.indicator (fun _ ↦ (1 : ℝ))) :=
        measurable_const.indicator (lowerSigma_le_coordSigma e.1 _ (hS_lower e).compl)
      have hw_mem : ∀ x, (S e)ᶜ.indicator (fun _ ↦ (1 : ℝ)) x ∈ Set.Icc (0 : ℝ) 1 := by
        intro x; by_cases hx : x ∈ (S e)ᶜ <;> simp [hx]
      have hCL_e := (abs_sub_le_iff.mp
        (hCL Finset.univ e.1 (Finset.subset_univ e.1) _ hw_meas hw_mem)).1
      have hint_U : ∫ x, (S e)ᶜ.indicator (fun _ ↦ (1 : ℝ)) x *
          (atomSet π c (r - 1) Finset.univ).indicator (fun _ ↦ (1 : ℝ)) x ∂μ =
          (μ ((S e)ᶜ ∩ atomSet π c (r - 1) Finset.univ)).toReal := by
        have hpt : ∀ x, (S e)ᶜ.indicator (fun _ ↦ (1 : ℝ)) x *
            (atomSet π c (r - 1) Finset.univ).indicator (fun _ ↦ (1 : ℝ)) x =
            ((S e)ᶜ ∩ atomSet π c (r - 1) Finset.univ).indicator (fun _ ↦ (1 : ℝ)) x := by
          intro x
          by_cases h1 : x ∈ (S e)ᶜ <;> by_cases h2 : x ∈ atomSet π c (r - 1) Finset.univ <;>
            simp [h1, h2]
        simp_rw [hpt]
        rw [integral_indicator_const (1 : ℝ) ((hS_m e).compl.inter hatomU_m), smul_eq_mul,
          mul_one, Measure.real_def]
      have hint_e : ∫ x, (S e)ᶜ.indicator (fun _ ↦ (1 : ℝ)) x *
          (atomSet π c (r - 1) e.1).indicator (fun _ ↦ (1 : ℝ)) x ∂μ =
          (μ ((S e)ᶜ ∩ atomSet π c (r - 1) e.1)).toReal := by
        have hpt : ∀ x, (S e)ᶜ.indicator (fun _ ↦ (1 : ℝ)) x *
            (atomSet π c (r - 1) e.1).indicator (fun _ ↦ (1 : ℝ)) x =
            ((S e)ᶜ ∩ atomSet π c (r - 1) e.1).indicator (fun _ ↦ (1 : ℝ)) x := by
          intro x
          by_cases h1 : x ∈ (S e)ᶜ <;> by_cases h2 : x ∈ atomSet π c (r - 1) e.1 <;>
            simp [h1, h2]
        simp_rw [hpt]
        rw [integral_indicator_const (1 : ℝ) ((hS_m e).compl.inter hFe_m), smul_eq_mul,
          mul_one, Measure.real_def]
      rw [hint_U, hint_e, hR_top] at hCL_e
      have hdp_nn : 0 ≤ atomDiffProd hN π c (r - 1) Finset.univ e.1 :=
        (atomDiffProd_mem_Icc hN π c (r - 1) Finset.univ e.1).1
      have hprod_eq : D = atomProd hN π c (r - 1) e.1 *
          atomDiffProd hN π c (r - 1) Finset.univ e.1 :=
        atomProd_eq_mul_atomDiffProd hN π c (r - 1) (Finset.subset_univ e.1)
      calc (μ ((S e)ᶜ ∩ atomSet π c (r - 1) Finset.univ)).toReal
          ≤ atomDiffProd hN π c (r - 1) Finset.univ e.1 *
              (μ ((S e)ᶜ ∩ atomSet π c (r - 1) e.1)).toReal +
              1 / (16 * Nr) * D := by linarith
        _ ≤ atomDiffProd hN π c (r - 1) Finset.univ e.1 *
              ((1 / (8 * Nr)) * (μ (atomSet π c (r - 1) e.1)).toReal) +
              1 / (16 * Nr) * D := by gcongr
        _ ≤ atomDiffProd hN π c (r - 1) Finset.univ e.1 *
              ((1 / (8 * Nr)) * (2 * atomProd hN π c (r - 1) e.1)) +
              1 / (16 * Nr) * D := by gcongr
        _ = (1 / (4 * Nr)) * (atomProd hN π c (r - 1) e.1 *
              atomDiffProd hN π c (r - 1) Finset.univ e.1) + 1 / (16 * Nr) * D := by ring
        _ = (5 / (16 * Nr)) * D := by rw [← hprod_eq]; ring
    -- Union bound over all `Nr = k.choose r` sets `e` contradicts `μ (⋂ e, S e) = 0`.
    have hcard_e : (Fintype.card {e : Finset (Fin k) // e.card = r} : ℝ) = Nr := by
      have h1 : Fintype.card {e : Finset (Fin k) // e.card = r} =
          ((Finset.univ : Finset (Fin k)).powersetCard r).card := by
        rw [← Fintype.card_coe]
        exact Fintype.card_congr (Equiv.subtypeEquivRight fun e ↦ by simp)
      rw [h1, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have hcov : atomSet π c (r - 1) Finset.univ ⊆
        (⋂ e, S e) ∪ ⋃ e : {e : Finset (Fin k) // e.card = r},
          ((S e)ᶜ ∩ atomSet π c (r - 1) Finset.univ) := by
      intro x hx
      by_cases hSall : x ∈ ⋂ e, S e
      · exact Or.inl hSall
      · simp only [Set.mem_iInter, not_forall] at hSall
        obtain ⟨e, he⟩ := hSall
        exact Or.inr (Set.mem_iUnion.mpr ⟨e, he, hx⟩)
    have hle_sum : (μ (atomSet π c (r - 1) Finset.univ)).toReal ≤
        ∑ e : {e : Finset (Fin k) // e.card = r},
          (μ ((S e)ᶜ ∩ atomSet π c (r - 1) Finset.univ)).toReal := by
      have h1 : μ (atomSet π c (r - 1) Finset.univ) ≤
          ∑ e : {e : Finset (Fin k) // e.card = r},
            μ ((S e)ᶜ ∩ atomSet π c (r - 1) Finset.univ) := by
        calc μ (atomSet π c (r - 1) Finset.univ)
            ≤ μ ((⋂ e, S e) ∪ ⋃ e, ((S e)ᶜ ∩ atomSet π c (r - 1) Finset.univ)) :=
              measure_mono hcov
          _ ≤ μ (⋂ e, S e) + μ (⋃ e, ((S e)ᶜ ∩ atomSet π c (r - 1) Finset.univ)) :=
              measure_union_le _ _
          _ = μ (⋃ e ∈ (Finset.univ : Finset {e : Finset (Fin k) // e.card = r}),
                ((S e)ᶜ ∩ atomSet π c (r - 1) Finset.univ)) := by
              rw [hμInterS, zero_add]; congr 1; ext x; simp
          _ ≤ ∑ e : {e : Finset (Fin k) // e.card = r},
                μ ((S e)ᶜ ∩ atomSet π c (r - 1) Finset.univ) := measure_biUnion_finset_le _ _
      calc (μ (atomSet π c (r - 1) Finset.univ)).toReal
          ≤ (∑ e : {e : Finset (Fin k) // e.card = r},
              μ ((S e)ᶜ ∩ atomSet π c (r - 1) Finset.univ)).toReal :=
            ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top μ _) h1
        _ = ∑ e : {e : Finset (Fin k) // e.card = r},
              (μ ((S e)ᶜ ∩ atomSet π c (r - 1) Finset.univ)).toReal :=
            ENNReal.toReal_sum fun _ _ ↦ measure_ne_top μ _
    have hsum_le : ∑ e : {e : Finset (Fin k) // e.card = r},
        (μ ((S e)ᶜ ∩ atomSet π c (r - 1) Finset.univ)).toReal ≤ (5 / 16 : ℝ) * D := by
      calc ∑ e : {e : Finset (Fin k) // e.card = r},
            (μ ((S e)ᶜ ∩ atomSet π c (r - 1) Finset.univ)).toReal
          ≤ ∑ _e : {e : Finset (Fin k) // e.card = r}, ((5 / (16 * Nr)) * D) :=
            Finset.sum_le_sum fun e _ ↦ hBadE_le e
        _ = Nr * ((5 / (16 * Nr)) * D) := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_e]
        _ = (5 / 16 : ℝ) * D := by field_simp [hNr_pos.ne']
    linarith
  -- Step 7: Transfer `V e` back along `ultraFilter` to a finite `n₀`, contradicting `hEn_fail`.
  choose Vn_raw hVn_raw_dep hVn_raw_eq using hV_alg
  let Vn : ∀ n, {e : Finset (Fin k) // e.card = r} → Set (Fin k → Fin (N n)) :=
    fun n e ↦ En n e ∩ Vn_raw e n
  have hVn_dep : ∀ n e, IsDep e.1 (Vn n e) := fun n e ↦
    (hEn_dep n e).inter (hVn_raw_dep e n)
  have hVn_sub : ∀ n e, Vn n e ⊆ En n e := fun _ _ ↦ Set.inter_subset_left
  have hVn_eq : ∀ e, internalSet (fun n ↦ Vn n e) = V e := by
    intro e
    have h1 : internalSet (fun n ↦ Vn n e) = E e ∩ V e := by
      rw [← internalSet_inter, ← hVn_raw_eq e]
    rw [h1, Set.inter_eq_right.mpr Set.sdiff_subset]
  have hev_empty : ∀ᶠ n in (ultraFilter : Filter ℕ), (⋂ e, Vn n e) = ∅ := by
    by_contra hnot
    have hev_ne : ∀ᶠ n in (ultraFilter : Filter ℕ), (⋂ e, Vn n e).Nonempty := by
      have h1 := Ultrafilter.eventually_not.mpr hnot
      exact h1.mono fun n hn ↦ Set.nonempty_iff_ne_empty.mpr hn
    let y : ∀ n, Fin k → Fin (N n) := fun n ↦
      if h : (⋂ e, Vn n e).Nonempty then h.choose else fun _ ↦ ⟨0, hN n⟩
    have hmem : ultraMk y ∈ ⋂ e, V e := by
      refine Set.mem_iInter.mpr fun e ↦ ?_
      rw [← hVn_eq e, ultraMk_mem_internalSet]
      refine hev_ne.mono fun n hn ↦ ?_
      have hy : y n = hn.choose := by dsimp only [y]; rw [dite_eq_left hn]
      rw [hy]
      exact Set.mem_iInter.mp hn.choose_spec e
    rw [hInterV_empty] at hmem
    exact hmem
  have hev_diff : ∀ e, ∀ᶠ n in (ultraFilter : Filter ℕ),
      finProb (En n e \ Vn n e) ≤ ε₁ := by
    intro e
    have hEq : E e \ V e = internalSet (fun n ↦ En n e \ Vn n e) := by
      rw [← hVn_eq e, internalSet_sdiff]
    have hlt :
        limUnder (ultraFilter : Filter ℕ) (fun n ↦ finProb (En n e \ Vn n e)) < ε₁ := by
      have h1 := hDiff_lt e
      rw [hEq, loebMeasure_internalSet_toReal hN] at h1
      exact h1
    have htend := (tendsto_limUnder_ultraFilter
      fun n ↦ finProb_mem_Icc (hN n) (En n e \ Vn n e)).1
    exact (htend.eventually (Iio_mem_nhds hlt)).mono fun _ hn ↦ hn.le
  have hev_all : ∀ᶠ n in (ultraFilter : Filter ℕ),
      (⋂ e, Vn n e) = ∅ ∧ ∀ e, finProb (En n e \ Vn n e) ≤ ε₁ :=
    hev_empty.and (Filter.eventually_all.mpr hev_diff)
  obtain ⟨n₀, hn₀_empty, hn₀_diff⟩ := hev_all.exists
  have hne := hEn_fail n₀ (Vn n₀) (hVn_dep n₀) (hVn_sub n₀) hn₀_diff
  rw [hn₀_empty] at hne
  exact Set.not_nonempty_empty hne

/-- **Universe-polymorphic Hypergraph Simplex Removal Lemma**: for all `1 ≤ r ≤ k` and `ε > 0`,
there exists `δ > 0` such that for every nonempty finite vertex set `V` in universe `u` and every
family of `e`-dependent sets `E e ⊆ (Fin k → V)` (`|e| = r`) with
`|(⋂ e, E e)| ≤ δ * |V| ^ k`, there exist `e`-dependent subsets `E' e ⊆ E e` with
`|E e \ E' e| ≤ ε * |V| ^ k` and `⋂ e, E' e = ∅`. -/
theorem simplex_removal.{u} {k r : ℕ} (hr : 1 ≤ r) (hrk : r ≤ k)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {V : Type u} [Fintype V] [Nonempty V]
        (E : {e : Finset (Fin k) // e.card = r} → Set (Fin k → V)),
        (∀ e, IsDep e.1 (E e)) →
        (((⋂ e, E e).ncard : ℝ) ≤ δ * (Fintype.card V : ℝ) ^ k) →
        ∃ E' : {e : Finset (Fin k) // e.card = r} → Set (Fin k → V),
          (∀ e, IsDep e.1 (E' e)) ∧
          (∀ e, E' e ⊆ E e) ∧
          (∀ e, (((E e \ E' e).ncard : ℝ) ≤ ε * (Fintype.card V : ℝ) ^ k)) ∧
          (⋂ e, E' e) = ∅ := by
  obtain ⟨δ, hδ_pos, hδ⟩ := simplex_removal_fin hr hrk hε
  refine ⟨δ, hδ_pos, fun {V} _ _ E hE hcard ↦ ?_⟩
  let N : ℕ := Fintype.card V
  have hN : 0 < N := Fintype.card_pos
  have hNpow : (0 : ℝ) < (N : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr hN) k
  let eV : V ≃ Fin N := Fintype.equivFin V
  let eFun : (Fin k → Fin N) ≃ (Fin k → V) := Equiv.arrowCongr (Equiv.refl (Fin k)) eV.symm
  let Efin : {e : Finset (Fin k) // e.card = r} → Set (Fin k → Fin N) :=
    fun e ↦ eFun ⁻¹' (E e)
  have hEfin_dep : ∀ e, IsDep e.1 (Efin e) := by
    intro e x y hxy
    apply hE e
    intro i hi
    change eV.symm (x i) = eV.symm (y i)
    rw [hxy i hi]
  have hncard_pre : ∀ S : Set (Fin k → V), (eFun ⁻¹' S).ncard = S.ncard := by
    intro S
    have himg : eFun '' (eFun ⁻¹' S) = S := Set.image_preimage_eq S eFun.surjective
    rw [← Set.ncard_image_of_injective (eFun ⁻¹' S) eFun.injective, himg]
  have hEfin_prob : finProb (⋂ e, Efin e) ≤ δ := by
    rw [finProb_def, div_le_iff₀ hNpow]
    have hpre : (⋂ e, Efin e) = eFun ⁻¹' (⋂ e, E e) := by
      ext x; simp [Efin]
    rw [hpre, hncard_pre]
    exact hcard
  obtain ⟨Efin', hEfin'_dep, hEfin'_sub, hEfin'_diff, hEfin'_empty⟩ :=
    hδ hN Efin hEfin_dep hEfin_prob
  let E' : {e : Finset (Fin k) // e.card = r} → Set (Fin k → V) :=
    fun e ↦ eFun.symm ⁻¹' (Efin' e)
  refine ⟨E', ?_, ?_, ?_, ?_⟩
  · intro e x y hxy
    apply hEfin'_dep e
    intro i hi
    change eV (x i) = eV (y i)
    rw [hxy i hi]
  · intro e x hx
    have h1 := hEfin'_sub e hx
    simpa [Efin, E'] using h1
  · intro e
    have hpre : eFun ⁻¹' (E e \ E' e) = Efin e \ Efin' e := by
      ext x
      simp [Efin, E']
    rw [← hncard_pre (E e \ E' e), hpre]
    have h1 := hEfin'_diff e
    rw [finProb_def] at h1
    exact (div_le_iff₀ hNpow).mp h1
  · ext x
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, E', Set.mem_preimage]
    intro hx
    have h1 : eFun.symm x ∈ ⋂ e, Efin' e := Set.mem_iInter.mpr hx
    rw [hEfin'_empty] at h1
    exact h1

end

end HypergraphRegularity.Loeb
