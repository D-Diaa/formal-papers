module

public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.ActionEntropyJoin

import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Group.Action

/-!
# Abramov–Rokhlin Formula and Ordered-Group Past-Conditioning Formula

Continuation of `PaperLib.Dynamics.Ergodic.KolmogorovSinai.ActionEntropyJoin`, proving:
- the Abramov–Rokhlin addition formula for equivariant factors with monotone finite-partition
  generators (`MeasureTheory.dynamicalEntropyBase2_eq_add_condDynamicalEntropyBase2`) and
  invariant-factor entropy vanishing (`MeasureTheory.dynamicalEntropyBase2_eq_zero_of_preimage_eq`);
- the single-site past-conditioning formula for left-ordered countable abelian group actions
  (`MeasureTheory.tendsto_condPartitionEntropySigmaBase2_div_of_linearOrder`,
  `MeasureTheory.condDynamicalPartitionEntropyBase2_eq_of_linearOrder`,
  `MeasureTheory.dynamicalPartitionEntropyBase2_eq_of_linearOrder`).

## Main declarations

- Abramov–Rokhlin addition formula and invariant-factor vanishing:
  `MeasureTheory.dynamicalEntropyBase2_eq_add_condDynamicalEntropyBase2`,
  `MeasureTheory.dynamicalEntropyBase2_eq_zero_of_preimage_eq`.
- Ordered-group single-site conditional entropy formula:
  `MeasureTheory.tendsto_condPartitionEntropySigmaBase2_div_of_linearOrder`,
  `MeasureTheory.condDynamicalPartitionEntropyBase2_eq_of_linearOrder`,
  `MeasureTheory.dynamicalPartitionEntropyBase2_eq_of_linearOrder`.
-/

public section

open Filter Finset Function
open scoped ENNReal MeasureTheory Topology

namespace MeasureTheory

section AbramovRokhlin

variable {G : Type*}

private lemma limsup_add_le_of_bdd {u v : ℕ → ℝ}
    (hu_lo : Filter.atTop.IsBoundedUnder (· ≥ ·) u)
    (hu_hi : Filter.atTop.IsBoundedUnder (· ≤ ·) u)
    (hv_lo : Filter.atTop.IsBoundedUnder (· ≥ ·) v)
    (hv_hi : Filter.atTop.IsBoundedUnder (· ≤ ·) v) :
    Filter.limsup (fun n ↦ u n + v n) Filter.atTop ≤
      Filter.limsup u Filter.atTop + Filter.limsup v Filter.atTop := by
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  have hlt : Filter.limsup (fun n ↦ u n + v n) Filter.atTop ≤
      Filter.limsup u Filter.atTop + Filter.limsup v Filter.atTop + ε / 2 := by
    have h_lo_uv : Filter.atTop.IsBoundedUnder (· ≥ ·) (fun n ↦ u n + v n) := by
      refine ⟨hu_lo.choose + hv_lo.choose, Filter.eventually_map.mpr ?_⟩
      filter_upwards [Filter.eventually_map.mp hu_lo.choose_spec,
        Filter.eventually_map.mp hv_lo.choose_spec] with n h1 h2
      exact add_le_add h1 h2
    refine Filter.limsup_le_of_le h_lo_uv.isCoboundedUnder_le ?_
    obtain ⟨bu, hbu_ev, hbu_lt⟩ := exists_lt_of_csInf_lt
      (by obtain ⟨b, hb⟩ := hu_hi; exact ⟨b, Filter.eventually_map.mp hb⟩)
      (by linarith : Filter.limsup u Filter.atTop < Filter.limsup u Filter.atTop + ε / 4)
    obtain ⟨bv, hbv_ev, hbv_lt⟩ := exists_lt_of_csInf_lt
      (by obtain ⟨b, hb⟩ := hv_hi; exact ⟨b, Filter.eventually_map.mp hb⟩)
      (by linarith : Filter.limsup v Filter.atTop < Filter.limsup v Filter.atTop + ε / 4)
    filter_upwards [hbu_ev, hbv_ev] with n hn1 hn2
    exact (add_le_add hn1 hn2).trans (by linarith)
  linarith

private lemma shearer_condPartitionEntropySigmaBase2_preimage [AddCommGroup G] [DecidableEq G]
    {X Z : Type*} {m_X : MeasurableSpace X} {m_Z : MeasurableSpace Z}
    {μ : Measure[m_X] X} [IsProbabilityMeasure μ]
    [AddAction G X] [MeasurableConstVAdd G X] [VAddInvariantMeasure G X μ]
    {π : X → Z} (hπ_meas : Measurable[m_X, m_Z] π)
    {R_k : Finpartition (Set.univ : Set Z)} (hR_k : ∀ B ∈ R_k.parts, MeasurableSet[m_Z] B)
    {P : Finpartition (Set.univ : Set X)} (hP : ∀ A ∈ P.parts, MeasurableSet[m_X] A)
    {F : ℕ → Finset G} (hF_ne : ∀ n, (F n).Nonempty)
    (hF_folner : ∀ b : G, Tendsto (fun n ↦ (((F n).image (· + b) \ F n).card : ℝ) / (F n).card)
      Filter.atTop (𝓝 0))
    (A : Finset G) (hA : A.Nonempty) :
    Filter.limsup (fun n ↦
      condPartitionEntropySigmaBase2 μ (finpartitionVAddJoin (fun a x ↦ a +ᵥ x) (F n) P)
        (MeasurableSpace.generateFrom
          ((finpartitionVAddJoin (fun a x ↦ a +ᵥ x) (F n) (R_k.preimage π)).parts : Set (Set X))) /
        (F n).card) Filter.atTop ≤
      condPartitionEntropySigmaBase2 μ (finpartitionVAddJoin (fun a x ↦ a +ᵥ x) A P)
        (MeasurableSpace.generateFrom
          ((finpartitionVAddJoin (fun a x ↦ a +ᵥ x) A (R_k.preimage π)).parts : Set (Set X))) /
        A.card := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let TX : G → X → X := fun a x ↦ a +ᵥ x
  have hTX_add : ∀ a b : G, TX a ∘ TX b = TX (a + b) :=
    fun a b ↦ funext fun x ↦ (add_vadd a b x).symm
  have hTX_meas : ∀ a : G, Measurable[m_X, m_X] (TX a) := fun a ↦ measurable_const_vadd a
  have hmpX : ∀ c : G, MeasurePreserving (TX c) μ μ := fun c ↦
    ⟨hTX_meas c, Measure.ext fun s hs ↦ by
      rw [Measure.map_apply (hTX_meas c) hs, VAddInvariantMeasure.measure_preimage_vadd c hs]⟩
  let PQk : Finpartition (Set.univ : Set X) := R_k.preimage π
  have hPQk_meas : ∀ B ∈ PQk.parts, MeasurableSet[m_X] B := fun _ hB ↦
    @Finpartition.measurableSet_of_mem_preimage X Z m_X m_Z R_k hR_k π hπ_meas _ hB
  let M : ℝ := condPartitionEntropySigmaBase2 μ (finpartitionVAddJoin TX A P)
    (MeasurableSpace.generateFrom ((finpartitionVAddJoin TX A PQk).parts : Set (Set X)))
  have hA_pos : (0 : ℝ) < A.card := Nat.cast_pos.mpr hA.card_pos
  have hM_nn : 0 ≤ M := condPartitionEntropySigmaBase2_nonneg _ _ _
  have hfilter_card (n : ℕ) (b : G) :
      ((F n).filter fun y ↦ y + b ∉ F n).card = ((F n).image (· + b) \ F n).card := by
    have himg : ((F n).filter fun y ↦ y + b ∉ F n).image (· + b) =
        (F n).image (· + b) \ F n := by
      ext z
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_sdiff]
      exact ⟨fun ⟨y, ⟨hy1, hy2⟩, hyz⟩ ↦ ⟨⟨y, hy1, hyz⟩, hyz ▸ hy2⟩,
        fun ⟨⟨y, hy1, hyz⟩, hz2⟩ ↦ ⟨y, ⟨hy1, hyz.symm ▸ hz2⟩, hyz⟩⟩
    rw [← himg, Finset.card_image_of_injective _ (add_left_injective b)]
  have h_n (n : ℕ) :
      condPartitionEntropySigmaBase2 μ (finpartitionVAddJoin TX (F n) P)
        (MeasurableSpace.generateFrom ((finpartitionVAddJoin TX (F n) PQk).parts : Set (Set X))) /
        (F n).card ≤
        M / A.card +
          ((∑ a ∈ A, (((F n).image (· + (-a)) \ F n).card : ℝ) / (F n).card) +
            ∑ a ∈ A, ∑ a' ∈ A, (((F n).image (· + (a' - a)) \ F n).card : ℝ) / (F n).card) *
            Real.logb 2 P.parts.card := by
    have hFn_pos : (0 : ℝ) < (F n).card := Nat.cast_pos.mpr (hF_ne n).card_pos
    let mFn : MeasurableSpace X :=
      MeasurableSpace.generateFrom ((finpartitionVAddJoin TX (F n) PQk).parts : Set (Set X))
    have hmFn_le : mFn ≤ m_X := MeasurableSpace.generateFrom_le fun B hB ↦
      measurableSet_of_mem_finpartitionVAddJoin hTX_meas hPQk_meas B hB
    let φ (E : Finset G) : ℝ :=
      condPartitionEntropySigmaBase2 μ (finpartitionVAddJoin TX E P) mFn
    let L_n : Finset G := (F n).filter fun g ↦ ∀ a ∈ A, a + g ∈ F n
    let E'_n : Finset G := (F n).filter fun x ↦ ∀ a ∈ A, x - a ∈ L_n
    have hE'_sub : E'_n ⊆ F n := Finset.filter_subset _ _
    have h_shearer_n := shearer_finset_le_of_strong_subadditive_local φ
      (by dsimp only [φ]; rw [finpartitionVAddJoin_empty, condPartitionEntropySigmaBase2_def,
        condPartitionEntropySigma_top_finpartition]; simp)
      (fun E₁ E₂ hE ↦ div_le_div_of_nonneg_right (condPartitionEntropySigma_mono_left_of_le hmFn_le
        (measurableSet_of_mem_finpartitionVAddJoin hTX_meas hP)
        (finpartitionVAddJoin_anti TX P hE)) hlog2.le)
      (condPartitionEntropySigmaBase2_finpartitionVAddJoin_union_add_inter_le hmFn_le hTX_meas hP)
      (L := L_n) (A := A) (E := F n) (E' := E'_n) hE'_sub (M := M)
      (fun g hg ↦ by
        have hAg_sub : A.image (· + g) ⊆ F n := by
          intro y hy
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
          exact (Finset.mem_filter.mp hg).2 a ha
        have hm_le : MeasurableSpace.generateFrom
            ((finpartitionVAddJoin TX (A.image (· + g)) PQk).parts : Set (Set X)) ≤ mFn :=
          generateFrom_parts_mono_of_le (finpartitionVAddJoin_anti TX PQk hAg_sub)
        have h1 : φ (A.image (· + g)) ≤ condPartitionEntropySigmaBase2 μ
            (finpartitionVAddJoin TX (A.image (· + g)) P)
            (MeasurableSpace.generateFrom
              ((finpartitionVAddJoin TX (A.image (· + g)) PQk).parts : Set (Set X))) :=
          div_le_div_of_nonneg_right (condPartitionEntropySigma_anti hm_le hmFn_le) hlog2.le
        have h2 : condPartitionEntropySigmaBase2 μ
            (finpartitionVAddJoin TX (A.image (· + g)) P)
            (MeasurableSpace.generateFrom
              ((finpartitionVAddJoin TX (A.image (· + g)) PQk).parts : Set (Set X))) = M := by
          dsimp only [M]
          rw [condPartitionEntropySigmaBase2_def, condPartitionEntropySigmaBase2_def,
            ← finpartitionVAddJoin_preimage hTX_add A P g,
            ← finpartitionVAddJoin_preimage hTX_add A PQk g,
            generateFrom_parts_preimage]
          congr 1
          exact @MeasurePreserving.condPartitionEntropySigma_preimage X X m_X _ m_X μ μ (TX g)
            (hmpX g) _ _ (measurableSet_of_mem_finpartitionVAddJoin hTX_meas hP)
            (MeasurableSpace.generateFrom_le fun B hB ↦
              measurableSet_of_mem_finpartitionVAddJoin hTX_meas hPQk_meas B hB)
        linarith)
      (fun x hxE' ↦ by
        have hsub_img : A.image (fun a ↦ x - a) ⊆ L_n.filter fun g ↦ x ∈ A.image (· + g) := by
          intro g hg
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hg
          exact Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hxE').2 a ha,
              Finset.mem_image.mpr ⟨a, ha, add_sub_cancel a x⟩⟩
        calc A.card = (A.image (fun a ↦ x - a)).card :=
              (Finset.card_image_of_injective A sub_right_injective).symm
          _ ≤ (L_n.filter fun g ↦ x ∈ A.image (· + g)).card := Finset.card_le_card hsub_img)
    have hLn_le : (L_n.card : ℝ) ≤ (F n).card :=
      Nat.cast_le.mpr (Finset.card_filter_le _ _)
    have hE'_bound : φ E'_n ≤ ((F n).card : ℝ) * (M / A.card) := by
      have h1 : (A.card : ℝ) * φ E'_n ≤ ((F n).card : ℝ) * M :=
        h_shearer_n.trans (mul_le_mul_of_nonneg_right hLn_le hM_nn)
      rw [mul_div_assoc', le_div_iff₀ hA_pos]
      linarith
    have hdiff_bound : φ (F n) - φ E'_n ≤
        ((F n \ E'_n).card : ℝ) * Real.logb 2 P.parts.card :=
      (condPartitionEntropySigmaBase2_finpartitionVAddJoin_sdiff_le
        hmFn_le hTX_meas hP hE'_sub).2
    have hbdry_sub : F n \ E'_n ⊆
        (A.biUnion fun a ↦ (F n).filter fun y ↦ y + (-a) ∉ F n) ∪
          (A.biUnion fun a ↦ A.biUnion fun a' ↦ (F n).filter fun y ↦ y + (a' - a) ∉ F n) := by
      intro x hx
      obtain ⟨hxFn, hxnot⟩ := Finset.mem_sdiff.mp hx
      have hnot : ¬∀ a ∈ A, x - a ∈ L_n := fun hall ↦
        hxnot (Finset.mem_filter.mpr ⟨hxFn, hall⟩)
      push Not at hnot
      obtain ⟨a, ha, hnotL⟩ := hnot
      by_cases hxa : x - a ∈ F n
      · have hnot2 : ¬∀ a' ∈ A, a' + (x - a) ∈ F n := fun hall ↦
          hnotL (Finset.mem_filter.mpr ⟨hxa, hall⟩)
        push Not at hnot2
        obtain ⟨a', ha', hnotF⟩ := hnot2
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a, ha,
          Finset.mem_biUnion.mpr ⟨a', ha', Finset.mem_filter.mpr ⟨hxFn, ?_⟩⟩⟩)
        have heq_add : x + (a' - a) = a' + (x - a) := by abel
        rwa [heq_add]
      · refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨a, ha,
          Finset.mem_filter.mpr ⟨hxFn, ?_⟩⟩)
        rwa [← sub_eq_add_neg]
    have hbdry_card : ((F n \ E'_n).card : ℝ) ≤
        (∑ a ∈ A, (((F n).image (· + (-a)) \ F n).card : ℝ)) +
          ∑ a ∈ A, ∑ a' ∈ A, (((F n).image (· + (a' - a)) \ F n).card : ℝ) := by
      have h1 : (F n \ E'_n).card ≤
          (∑ a ∈ A, ((F n).filter fun y ↦ y + (-a) ∉ F n).card) +
            ∑ a ∈ A, ∑ a' ∈ A, ((F n).filter fun y ↦ y + (a' - a) ∉ F n).card :=
        (Finset.card_le_card hbdry_sub).trans
          ((Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_biUnion_le
            (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦
              Finset.card_biUnion_le))))
      have h1_real : ((F n \ E'_n).card : ℝ) ≤
          (∑ a ∈ A, (((F n).filter fun y ↦ y + (-a) ∉ F n).card : ℝ)) +
            ∑ a ∈ A, ∑ a' ∈ A, (((F n).filter fun y ↦ y + (a' - a) ∉ F n).card : ℝ) := by
        exact_mod_cast h1
      simpa only [hfilter_card] using h1_real
    have hlog_nn : 0 ≤ Real.logb 2 P.parts.card := by
      have huniv : (Set.univ : Set X) ≠ ⊥ := fun h ↦
        one_ne_zero ((measure_univ (μ := μ)).symm.trans
          (by rw [h, Set.bot_eq_empty, measure_empty]))
      exact Real.logb_nonneg one_lt_two (by exact_mod_cast (P.parts_nonempty huniv).card_pos)
    calc φ (F n) / (F n).card
        ≤ (((F n).card : ℝ) * (M / A.card) +
            ((F n \ E'_n).card : ℝ) * Real.logb 2 P.parts.card) / (F n).card :=
          div_le_div_of_nonneg_right (by linarith) hFn_pos.le
      _ = M / A.card + (((F n \ E'_n).card : ℝ) / (F n).card) * Real.logb 2 P.parts.card := by
          rw [add_div, mul_div_cancel_left₀ _ hFn_pos.ne', div_mul_eq_mul_div]
      _ ≤ M / A.card +
            ((∑ a ∈ A, (((F n).image (· + (-a)) \ F n).card : ℝ) / (F n).card) +
              ∑ a ∈ A, ∑ a' ∈ A, (((F n).image (· + (a' - a)) \ F n).card : ℝ) / (F n).card) *
              Real.logb 2 P.parts.card := by
          gcongr
          have hsum2 : (∑ a ∈ A, ∑ a' ∈ A, (((F n).image (· + (a' - a)) \ F n).card : ℝ)) /
              (F n).card =
              ∑ a ∈ A, ∑ a' ∈ A, (((F n).image (· + (a' - a)) \ F n).card : ℝ) / (F n).card := by
            rw [sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ sum_div _ _ _
          calc ((F n \ E'_n).card : ℝ) / (F n).card
              ≤ ((∑ a ∈ A, (((F n).image (· + (-a)) \ F n).card : ℝ)) +
                  ∑ a ∈ A, ∑ a' ∈ A, (((F n).image (· + (a' - a)) \ F n).card : ℝ)) /
                  (F n).card := div_le_div_of_nonneg_right hbdry_card hFn_pos.le
            _ = (∑ a ∈ A, (((F n).image (· + (-a)) \ F n).card : ℝ) / (F n).card) +
                  ∑ a ∈ A, ∑ a' ∈ A, (((F n).image (· + (a' - a)) \ F n).card : ℝ) /
                    (F n).card := by
                rw [add_div, sum_div, hsum2]
  have h_rhs_tendsto : Tendsto (fun n ↦ M / A.card +
      ((∑ a ∈ A, (((F n).image (· + (-a)) \ F n).card : ℝ) / (F n).card) +
        ∑ a ∈ A, ∑ a' ∈ A, (((F n).image (· + (a' - a)) \ F n).card : ℝ) / (F n).card) *
        Real.logb 2 P.parts.card) Filter.atTop (𝓝 (M / A.card)) := by
    have hsum1 : ∀ S : Finset G, Tendsto (fun n ↦
        ∑ a ∈ S, (((F n).image (· + (-a)) \ F n).card : ℝ) / (F n).card)
        Filter.atTop (𝓝 0) := fun S ↦ by
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a S' ha ih =>
        simp only [Finset.sum_insert ha]; simpa using (hF_folner (-a)).add ih
    have hsum2 : ∀ S : Finset G, Tendsto (fun n ↦
        ∑ a ∈ S, ∑ a' ∈ A, (((F n).image (· + (a' - a)) \ F n).card : ℝ) / (F n).card)
        Filter.atTop (𝓝 0) := fun S ↦ by
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a S' ha ih =>
        have hinner : ∀ T : Finset G, Tendsto (fun n ↦
            ∑ a' ∈ T, (((F n).image (· + (a' - a)) \ F n).card : ℝ) / (F n).card)
            Filter.atTop (𝓝 0) := fun T ↦ by
          induction T using Finset.induction_on with
          | empty => simp
          | @insert a' T' ha' ih' =>
            simp only [Finset.sum_insert ha']; simpa using (hF_folner (a' - a)).add ih'
        simp only [Finset.sum_insert ha]; simpa using (hinner A).add ih
    have hmul := ((hsum1 A).add (hsum2 A)).mul_const (Real.logb 2 P.parts.card)
    simpa using tendsto_const_nhds.add hmul
  have h_lo_bnd : Filter.atTop.IsBoundedUnder (· ≥ ·) (fun n ↦
      condPartitionEntropySigmaBase2 μ (finpartitionVAddJoin TX (F n) P)
        (MeasurableSpace.generateFrom ((finpartitionVAddJoin TX (F n) PQk).parts : Set (Set X))) /
        (F n).card) :=
    ⟨0, Filter.eventually_map.mpr (Eventually.of_forall fun _ ↦
      div_nonneg (condPartitionEntropySigmaBase2_nonneg _ _ _) (Nat.cast_nonneg _))⟩
  exact (Filter.limsup_le_limsup (Eventually.of_forall h_n)
    h_lo_bnd.isCoboundedUnder_le
    h_rhs_tendsto.isBoundedUnder_le).trans_eq h_rhs_tendsto.limsup_eq

/-- **Abramov–Rokhlin addition formula**: for an equivariant measurable factor `π : X → Z` of a
finite-entropy `G`-system whose target σ-algebra is generated by a monotone sequence of finite
partitions `R k`, `h_{μ,2}(T_X) = h_{π_* μ, 2}(T_Z) + h_{μ,2}(T_X | π⁻¹ B_Z)`. -/
theorem dynamicalEntropyBase2_eq_add_condDynamicalEntropyBase2 [AddCommGroup G] [DecidableEq G]
    {X Z : Type*} {m_X : MeasurableSpace X} {m_Z : MeasurableSpace Z}
    {μ : Measure[m_X] X} [IsProbabilityMeasure μ]
    [AddAction G X] [MeasurableConstVAdd G X] [VAddInvariantMeasure G X μ]
    [AddAction G Z] [MeasurableConstVAdd G Z]
    {π : X → Z} (hπ_meas : Measurable[m_X, m_Z] π)
    (hπ_equiv : ∀ (a : G) (x : X), π (a +ᵥ x) = a +ᵥ π x)
    {R : ℕ → Finpartition (Set.univ : Set Z)}
    (hR_meas : ∀ k, ∀ B ∈ (R k).parts, MeasurableSet[m_Z] B)
    (hR_mono : Monotone (fun k ↦ MeasurableSpace.generateFrom ((R k).parts : Set (Set Z))))
    (hR_gen : ⨆ k, MeasurableSpace.generateFrom ((R k).parts : Set (Set Z)) = m_Z)
    {F : ℕ → Finset G} (hF_ne : ∀ n, (F n).Nonempty)
    (hF_folner : ∀ b : G, Tendsto (fun n ↦ (((F n).image (· + b) \ F n).card : ℝ) / (F n).card)
      Filter.atTop (𝓝 0))
    (hfin : BddAbove {h : ℝ | ∃ P : Finpartition (Set.univ : Set X),
      (∀ A ∈ P.parts, MeasurableSet[m_X] A) ∧
      h = dynamicalPartitionEntropyBase2 μ (fun a x ↦ a +ᵥ x) F P}) :
    dynamicalEntropyBase2 μ (fun a x ↦ a +ᵥ x) F =
      dynamicalEntropyBase2 (μ.map π) (fun a z ↦ a +ᵥ z) F +
        condDynamicalEntropyBase2 μ (fun a x ↦ a +ᵥ x) F (MeasurableSpace.comap π m_Z) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let TX : G → X → X := fun a x ↦ a +ᵥ x
  let TZ : G → Z → Z := fun a z ↦ a +ᵥ z
  have hTX_meas : ∀ a : G, Measurable[m_X, m_X] (TX a) := fun a ↦ measurable_const_vadd a
  have hTZ_meas : ∀ a : G, Measurable[m_Z, m_Z] (TZ a) := fun a ↦ measurable_const_vadd a
  have hπ_mp : MeasurePreserving π μ (μ.map π) := ⟨hπ_meas, rfl⟩
  have _ : VAddInvariantMeasure G Z (μ.map π) :=
    vaddInvariantMeasure_map μ π hπ_equiv hπ_meas
  have _ : IsProbabilityMeasure (μ.map π) :=
    ⟨by rw [Measure.map_apply hπ_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hmZ_le : MeasurableSpace.comap π m_Z ≤ m_X := hπ_meas.comap_le
  have hmZ_inv : ∀ a : G, (MeasurableSpace.comap π m_Z).comap (TX a) =
      MeasurableSpace.comap π m_Z := fun a ↦ by
    rw [MeasurableSpace.comap_comp]
    have heq : π ∘ TX a = TZ a ∘ π := funext fun x ↦ hπ_equiv a x
    rw [heq, ← MeasurableSpace.comap_comp]
    congr 1
    refine le_antisymm (hTZ_meas a).comap_le ?_
    have hinv : MeasurableSpace.comap (TZ (-a) ∘ TZ a) m_Z ≤
        MeasurableSpace.comap (TZ a) m_Z :=
      MeasurableSpace.comap_comp (g := TZ a) (f := TZ (-a)) (m := m_Z) ▸
        MeasurableSpace.comap_mono (hTZ_meas (-a)).comap_le
    have hid : TZ (-a) ∘ TZ a = id := funext fun z ↦ neg_vadd_vadd a z
    rwa [hid, MeasurableSpace.comap_id] at hinv
  have hjoin_pre (Q : Finpartition (Set.univ : Set Z)) (E : Finset G) :
      finpartitionVAddJoin TX E (Q.preimage π) =
        (finpartitionVAddJoin TZ E Q).preimage π := by
    induction E using Finset.induction_on with
    | empty => simp
    | @insert a E _ ih =>
      rw [finpartitionVAddJoin_insert, finpartitionVAddJoin_insert, Finpartition.preimage_inf,
        ih, ← Finpartition.preimage_comp, ← Finpartition.preimage_comp]
      have hcomm : Q.preimage (π ∘ TX a) = Q.preimage (TZ a ∘ π) := by
        congr 1; exact funext fun x ↦ hπ_equiv a x
      rw [hcomm]
  have hpart_pull (Q : Finpartition (Set.univ : Set Z))
      (hQ : ∀ B ∈ Q.parts, MeasurableSet[m_Z] B) :
      dynamicalPartitionEntropyBase2 (μ.map π) TZ F Q =
        dynamicalPartitionEntropyBase2 μ TX F (Q.preimage π) := by
    rw [dynamicalPartitionEntropyBase2_def, dynamicalPartitionEntropyBase2_def,
      condDynamicalPartitionEntropyBase2_def, condDynamicalPartitionEntropyBase2_def]
    congr 1; ext n; congr 1
    rw [hjoin_pre Q (F n), condPartitionEntropySigmaBase2_def, condPartitionEntropySigmaBase2_def,
      ← MeasurableSpace.comap_bot (g := π)]
    congr 1
    exact (hπ_mp.condPartitionEntropySigma_preimage
      (measurableSet_of_mem_finpartitionVAddJoin hTZ_meas hQ) bot_le).symm
  have hZ_bdd : BddAbove {h : ℝ | ∃ Q : Finpartition (Set.univ : Set Z),
      (∀ B ∈ Q.parts, MeasurableSet[m_Z] B) ∧
      h = dynamicalPartitionEntropyBase2 (μ.map π) TZ F Q} := by
    refine ⟨dynamicalEntropyBase2 μ TX F, ?_⟩
    rintro _ ⟨Q, hQ, rfl⟩
    rw [hpart_pull Q hQ]
    exact le_csSup hfin ⟨Q.preimage π, fun _ hA ↦
      @Finpartition.measurableSet_of_mem_preimage X Z m_X m_Z Q hQ π hπ_meas _ hA, rfl⟩
  have hCond_bdd : BddAbove {h : ℝ | ∃ P : Finpartition (Set.univ : Set X),
      (∀ A ∈ P.parts, MeasurableSet[m_X] A) ∧
      h = condDynamicalPartitionEntropyBase2 μ TX F P (MeasurableSpace.comap π m_Z)} := by
    refine ⟨dynamicalEntropyBase2 μ TX F, ?_⟩
    rintro _ ⟨P, hP, rfl⟩
    have hle : condDynamicalPartitionEntropyBase2 μ TX F P (MeasurableSpace.comap π m_Z) ≤
        dynamicalPartitionEntropyBase2 μ TX F P := by
      rw [dynamicalPartitionEntropyBase2_def, condDynamicalPartitionEntropyBase2_def,
        condDynamicalPartitionEntropyBase2_def]
      refine Filter.limsup_le_limsup (Eventually.of_forall fun n ↦ ?_)
        (isBoundedUnder_ge_condPartitionEntropySigmaBase2_div
          μ TX F P (MeasurableSpace.comap π m_Z)).isCoboundedUnder_le
        (isBoundedUnder_le_condPartitionEntropySigmaBase2_div bot_le hTX_meas F hP)
      rw [condPartitionEntropySigmaBase2_def, condPartitionEntropySigmaBase2_def]
      exact div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_right (condPartitionEntropySigma_anti bot_le hmZ_le) hlog2.le)
        (Nat.cast_nonneg _)
    exact hle.trans (le_csSup hfin ⟨P, hP, rfl⟩)
  refine le_antisymm ?_ ?_
  · conv_lhs => rw [dynamicalEntropyBase2_def]
    conv_rhs => rw [condDynamicalEntropyBase2_def]
    refine csSup_le ⟨0, ⟨⊤, fun _ hA ↦ (mem_singleton.mp
      (Finpartition.parts_top_subset Set.univ hA)) ▸ @MeasurableSet.univ X m_X, by
      have h0 : ∀ n, condPartitionEntropySigmaBase2 μ
          (finpartitionVAddJoin (fun a x ↦ a +ᵥ x) (F n) (⊤ : Finpartition (Set.univ : Set X))) ⊥ /
          (F n).card = 0 := fun n ↦ by
        have htop_j : finpartitionVAddJoin (fun a x ↦ a +ᵥ x) (F n)
            (⊤ : Finpartition (Set.univ : Set X)) = ⊤ := by
          induction (F n) using Finset.induction_on with
          | empty => exact finpartitionVAddJoin_empty _ ⊤
          | @insert a s _ ih =>
            rw [finpartitionVAddJoin_insert, ih, Finpartition.preimage_top, top_inf_eq]
        rw [htop_j, condPartitionEntropySigmaBase2_def, condPartitionEntropySigma_top_finpartition]
        simp
      simp [condDynamicalPartitionEntropyBase2_def, h0]⟩⟩ ?_
    rintro _ ⟨P, hP, rfl⟩
    let PQk (k : ℕ) : Finpartition (Set.univ : Set X) := (R k).preimage π
    have hPQk_meas (k : ℕ) : ∀ A ∈ (PQk k).parts, MeasurableSet[m_X] A := fun _ hA ↦
      @Finpartition.measurableSet_of_mem_preimage X Z m_X m_Z (R k) (hR_meas k) π hπ_meas _ hA
    have h_step (k : ℕ) :
        dynamicalPartitionEntropyBase2 μ TX F P ≤
          dynamicalEntropyBase2 (μ.map π) TZ F +
            Filter.limsup (fun n ↦ condPartitionEntropySigmaBase2 μ
              (finpartitionVAddJoin TX (F n) P)
              (MeasurableSpace.generateFrom ((finpartitionVAddJoin TX (F n) (PQk k)).parts :
                Set (Set X))) / (F n).card) Filter.atTop := by
      have h_n (n : ℕ) :
          condPartitionEntropySigmaBase2 μ (finpartitionVAddJoin TX (F n) P) ⊥ / (F n).card ≤
            condPartitionEntropySigmaBase2 (μ.map π) (finpartitionVAddJoin TZ (F n) (R k)) ⊥ /
              (F n).card +
            condPartitionEntropySigmaBase2 μ (finpartitionVAddJoin TX (F n) P)
              (MeasurableSpace.generateFrom ((finpartitionVAddJoin TX (F n) (PQk k)).parts :
                Set (Set X))) / (F n).card := by
        have hFn_pos : (0 : ℝ) < (F n).card := Nat.cast_pos.mpr (hF_ne n).card_pos
        have hinf_meas : ∀ B ∈ (finpartitionVAddJoin TX (F n) P ⊓
            finpartitionVAddJoin TX (F n) (PQk k)).parts, MeasurableSet[m_X] B := by
          intro B hB
          rw [Finpartition.parts_inf, Finset.mem_erase, Finset.mem_image] at hB
          obtain ⟨_, ⟨B₁, B₂⟩, hB12, rfl⟩ := hB
          obtain ⟨hB₁, hB₂⟩ := Finset.mem_product.mp hB12
          exact (measurableSet_of_mem_finpartitionVAddJoin hTX_meas hP B₁ hB₁).inter
            (measurableSet_of_mem_finpartitionVAddJoin hTX_meas (hPQk_meas k) B₂ hB₂)
        have hmono := condPartitionEntropySigma_mono_left_of_le (μ := μ) bot_le hinf_meas
          (inf_le_left : finpartitionVAddJoin TX (F n) P ⊓
            finpartitionVAddJoin TX (F n) (PQk k) ≤ _)
        have hchain := condPartitionEntropySigma_inf_eq_add (μ := μ) bot_le
          (measurableSet_of_mem_finpartitionVAddJoin hTX_meas (hPQk_meas k) (F := F n) (P := PQk k))
          (measurableSet_of_mem_finpartitionVAddJoin hTX_meas hP (F := F n) (P := P))
        have hZ_eq : condPartitionEntropySigma (μ.map π) (finpartitionVAddJoin TZ (F n) (R k)) ⊥ =
            condPartitionEntropySigma μ (finpartitionVAddJoin TX (F n) (PQk k)) ⊥ := by
          dsimp only [PQk]; rw [hjoin_pre, ← MeasurableSpace.comap_bot (g := π)]
          exact (hπ_mp.condPartitionEntropySigma_preimage
            (measurableSet_of_mem_finpartitionVAddJoin hTZ_meas (hR_meas k)) bot_le).symm
        rw [inf_comm] at hmono
        rw [sup_bot_eq] at hchain
        rw [condPartitionEntropySigmaBase2_def, condPartitionEntropySigmaBase2_def,
          condPartitionEntropySigmaBase2_def, ← add_div, ← add_div]
        exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) hlog2.le)
          hFn_pos.le
      have hle2_n (n : ℕ) :
          condPartitionEntropySigmaBase2 μ (finpartitionVAddJoin TX (F n) P)
            (MeasurableSpace.generateFrom ((finpartitionVAddJoin TX (F n) (PQk k)).parts :
              Set (Set X))) / (F n).card ≤
            condPartitionEntropySigmaBase2 μ (finpartitionVAddJoin TX (F n) P) ⊥ / (F n).card :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
          (condPartitionEntropySigma_anti bot_le (MeasurableSpace.generateFrom_le fun B hB ↦
            measurableSet_of_mem_finpartitionVAddJoin hTX_meas (hPQk_meas k) B hB)) hlog2.le)
          (Nat.cast_nonneg _)
      have h_lim_le : Filter.limsup (fun n ↦
          condPartitionEntropySigmaBase2 μ (finpartitionVAddJoin TX (F n) P) ⊥ / (F n).card)
          Filter.atTop ≤
          Filter.limsup (fun n ↦
            condPartitionEntropySigmaBase2 (μ.map π) (finpartitionVAddJoin TZ (F n) (R k)) ⊥ /
              (F n).card +
            condPartitionEntropySigmaBase2 μ (finpartitionVAddJoin TX (F n) P)
              (MeasurableSpace.generateFrom ((finpartitionVAddJoin TX (F n) (PQk k)).parts :
                Set (Set X))) / (F n).card) Filter.atTop :=
        Filter.limsup_le_limsup (Eventually.of_forall h_n)
          (isBoundedUnder_ge_condPartitionEntropySigmaBase2_div μ TX F P ⊥).isCoboundedUnder_le
          (by
            obtain ⟨M1, hM1⟩ := isBoundedUnder_le_condPartitionEntropySigmaBase2_div
              (μ := μ.map π) bot_le hTZ_meas F (hR_meas k)
            obtain ⟨M2, hM2⟩ := isBoundedUnder_le_condPartitionEntropySigmaBase2_div
              (μ := μ) bot_le hTX_meas F hP
            refine ⟨M1 + M2, Filter.eventually_map.mpr ?_⟩
            filter_upwards [Filter.eventually_map.mp hM1, Filter.eventually_map.mp hM2]
              with n hn1 hn2
            linarith [hle2_n n])
      have h_add_lim := limsup_add_le_of_bdd
        (v := fun n ↦ condPartitionEntropySigmaBase2 μ (finpartitionVAddJoin TX (F n) P)
          (MeasurableSpace.generateFrom ((finpartitionVAddJoin TX (F n) (PQk k)).parts :
            Set (Set X))) / (F n).card)
        (isBoundedUnder_ge_condPartitionEntropySigmaBase2_div (μ.map π) TZ F (R k) ⊥)
        (isBoundedUnder_le_condPartitionEntropySigmaBase2_div
          (μ := μ.map π) bot_le hTZ_meas F (hR_meas k))
        ⟨0, Filter.eventually_map.mpr (Eventually.of_forall fun _ ↦
          div_nonneg (condPartitionEntropySigmaBase2_nonneg _ _ _) (Nat.cast_nonneg _))⟩
        (by
          obtain ⟨M2, hM2⟩ := isBoundedUnder_le_condPartitionEntropySigmaBase2_div
            (μ := μ) bot_le hTX_meas F hP
          refine ⟨M2, Filter.eventually_map.mpr ?_⟩
          filter_upwards [Filter.eventually_map.mp hM2] with n hn2
          linarith [hle2_n n])
      have hRk_le : Filter.limsup (fun n ↦
          condPartitionEntropySigmaBase2 (μ.map π) (finpartitionVAddJoin TZ (F n) (R k)) ⊥ /
            (F n).card) Filter.atTop ≤ dynamicalEntropyBase2 (μ.map π) TZ F :=
        le_csSup hZ_bdd ⟨R k, hR_meas k, rfl⟩
      rw [dynamicalPartitionEntropyBase2_def, condDynamicalPartitionEntropyBase2_def]
      linarith
    have h_for_A (A : Finset G) (hA : A.Nonempty) :
        dynamicalPartitionEntropyBase2 μ TX F P ≤
          dynamicalEntropyBase2 (μ.map π) TZ F +
            condPartitionEntropySigmaBase2 μ (finpartitionVAddJoin TX A P)
              (MeasurableSpace.comap π m_Z) / A.card := by
      let mA (k : ℕ) : MeasurableSpace X :=
        MeasurableSpace.generateFrom ((finpartitionVAddJoin TX A (PQk k)).parts : Set (Set X))
      have hmA_mono : Monotone mA := fun i j hij ↦ by
        dsimp only [mA]
        rw [generateFrom_finpartitionVAddJoin_eq_iSup, generateFrom_finpartitionVAddJoin_eq_iSup]
        refine iSup₂_le fun a ha ↦ le_iSup₂_of_le a ha ?_
        dsimp only [PQk]
        rw [generateFrom_parts_preimage, generateFrom_parts_preimage]
        exact MeasurableSpace.comap_mono (g := TX a) (MeasurableSpace.comap_mono (g := π)
          (hR_mono hij))
      have hmA_le (k : ℕ) : mA k ≤ m_X := MeasurableSpace.generateFrom_le fun B hB ↦
        measurableSet_of_mem_finpartitionVAddJoin hTX_meas (hPQk_meas k) B hB
      have hmA_sup : ⨆ k, mA k = MeasurableSpace.comap π m_Z := by
        refine le_antisymm (iSup_le fun k ↦ ?_) ?_
        · dsimp only [mA]
          rw [generateFrom_finpartitionVAddJoin_eq_iSup]
          refine iSup₂_le fun a _ ↦ ?_
          dsimp only [PQk]
          rw [generateFrom_parts_preimage, ← hmZ_inv a]
          exact MeasurableSpace.comap_mono (MeasurableSpace.comap_mono
            (MeasurableSpace.generateFrom_le (hR_meas k)))
        · obtain ⟨a₀, ha₀⟩ := hA
          rw [← hmZ_inv a₀, ← hR_gen, MeasurableSpace.comap_iSup, MeasurableSpace.comap_iSup]
          refine iSup_le fun k ↦ ?_
          have hle_k : MeasurableSpace.comap (TX a₀)
              (MeasurableSpace.comap π (MeasurableSpace.generateFrom ((R k).parts : Set (Set Z)))) ≤
              mA k := by
            dsimp only [mA]
            rw [generateFrom_finpartitionVAddJoin_eq_iSup]
            refine le_iSup₂_of_le a₀ ha₀ ?_
            dsimp only [PQk]; rw [generateFrom_parts_preimage]
          exact hle_k.trans (le_iSup mA k)
      have ht_k := tendsto_condPartitionEntropySigma_of_monotone
        (m := MeasurableSpace.comap π m_Z) (μ := μ)
        (measurableSet_of_mem_finpartitionVAddJoin hTX_meas hP (F := A) (P := P))
        hmA_mono hmA_le hmA_sup
      have ht_k' : Tendsto (fun k ↦ condPartitionEntropySigmaBase2 μ
          (finpartitionVAddJoin TX A P) (mA k) / A.card) Filter.atTop
          (𝓝 (condPartitionEntropySigmaBase2 μ (finpartitionVAddJoin TX A P)
            (MeasurableSpace.comap π m_Z) / A.card)) :=
        (ht_k.div_const (Real.log 2)).div_const (A.card : ℝ)
      refine ge_of_tendsto (tendsto_const_nhds.add ht_k') (Eventually.of_forall fun k ↦ ?_)
      have hsh := shearer_condPartitionEntropySigmaBase2_preimage (μ := μ)
        hπ_meas (hR_meas k) hP hF_ne hF_folner A hA
      linarith [h_step k]
    have h_inf := condDynamicalPartitionEntropyBase2_eq_sInf_of_folner (μ := μ)
      hmZ_le hmZ_inv hTX_meas hP hF_ne hF_folner
    have h_le_condP : dynamicalPartitionEntropyBase2 μ TX F P ≤
        dynamicalEntropyBase2 (μ.map π) TZ F +
          condDynamicalPartitionEntropyBase2 μ TX F P (MeasurableSpace.comap π m_Z) := by
      rw [h_inf]
      have h_sub_le : dynamicalPartitionEntropyBase2 μ TX F P -
          dynamicalEntropyBase2 (μ.map π) TZ F ≤
          sInf {h : ℝ | ∃ A : Finset G, A.Nonempty ∧
            h = condPartitionEntropySigmaBase2 μ (finpartitionVAddJoin TX A P)
              (MeasurableSpace.comap π m_Z) / A.card} := by
        refine le_csInf ⟨_, ⟨F 0, hF_ne 0, rfl⟩⟩ ?_
        rintro _ ⟨A, hA, rfl⟩
        linarith [h_for_A A hA]
      linarith
    have h_condP_le : condDynamicalPartitionEntropyBase2 μ TX F P (MeasurableSpace.comap π m_Z) ≤
        condDynamicalEntropyBase2 μ TX F (MeasurableSpace.comap π m_Z) :=
      le_csSup hCond_bdd ⟨P, hP, rfl⟩
    change dynamicalPartitionEntropyBase2 μ TX F P ≤
      dynamicalEntropyBase2 (μ.map π) TZ F +
        condDynamicalEntropyBase2 μ TX F (MeasurableSpace.comap π m_Z)
    linarith
  · have h_pair : ∀ (Q : Finpartition (Set.univ : Set Z))
        (hQ : ∀ B ∈ Q.parts, MeasurableSet[m_Z] B)
        (P : Finpartition (Set.univ : Set X))
        (hP : ∀ A ∈ P.parts, MeasurableSet[m_X] A),
        dynamicalPartitionEntropyBase2 (μ.map π) TZ F Q +
          condDynamicalPartitionEntropyBase2 μ TX F P (MeasurableSpace.comap π m_Z) ≤
          dynamicalEntropyBase2 μ TX F := by
      intro Q hQ P hP
      let PQ := P ⊓ Q.preimage π
      have hQ_pre : ∀ A ∈ (Q.preimage π).parts, MeasurableSet[m_X] A := fun _ hA ↦
        @Finpartition.measurableSet_of_mem_preimage X Z m_X m_Z Q hQ π hπ_meas _ hA
      have hPQ_meas : ∀ A ∈ PQ.parts, MeasurableSet[m_X] A := by
        intro A hA
        rw [Finpartition.parts_inf, Finset.mem_erase, Finset.mem_image] at hA
        obtain ⟨_, ⟨B₁, B₂⟩, hB12, rfl⟩ := hA
        obtain ⟨hB₁, hB₂⟩ := Finset.mem_product.mp hB12
        exact (hP B₁ hB₁).inter (hQ_pre B₂ hB₂)
      have h_n (n : ℕ) :
          condPartitionEntropySigmaBase2 (μ.map π) (finpartitionVAddJoin TZ (F n) Q) ⊥ /
            (F n).card +
          condPartitionEntropySigmaBase2 μ (finpartitionVAddJoin TX (F n) P)
            (MeasurableSpace.comap π m_Z) / (F n).card ≤
          condPartitionEntropySigmaBase2 μ (finpartitionVAddJoin TX (F n) PQ) ⊥ / (F n).card := by
        have hFn_pos : (0 : ℝ) < (F n).card := Nat.cast_pos.mpr (hF_ne n).card_pos
        have hjoin_inf : finpartitionVAddJoin TX (F n) PQ =
            finpartitionVAddJoin TX (F n) (Q.preimage π) ⊓ finpartitionVAddJoin TX (F n) P := by
          dsimp only [PQ]
          induction (F n) using Finset.induction_on with
          | empty => simp [finpartitionVAddJoin_empty]
          | @insert a E ha ih =>
            rw [finpartitionVAddJoin_insert, finpartitionVAddJoin_insert,
              finpartitionVAddJoin_insert, ih, Finpartition.preimage_inf]
            ac_rfl
        have hchain := condPartitionEntropySigma_inf_eq_add (μ := μ) bot_le
          (measurableSet_of_mem_finpartitionVAddJoin hTX_meas hQ_pre (F := F n) (P := Q.preimage π))
          (measurableSet_of_mem_finpartitionVAddJoin hTX_meas hP (F := F n) (P := P))
        rw [sup_bot_eq] at hchain
        have hZ_eq : condPartitionEntropySigma (μ.map π) (finpartitionVAddJoin TZ (F n) Q) ⊥ =
            condPartitionEntropySigma μ (finpartitionVAddJoin TX (F n) (Q.preimage π)) ⊥ := by
          rw [hjoin_pre, ← MeasurableSpace.comap_bot (g := π)]
          exact (hπ_mp.condPartitionEntropySigma_preimage
            (measurableSet_of_mem_finpartitionVAddJoin hTZ_meas hQ) bot_le).symm
        have hanti : condPartitionEntropySigma μ (finpartitionVAddJoin TX (F n) P)
            (MeasurableSpace.comap π m_Z) ≤
            condPartitionEntropySigma μ (finpartitionVAddJoin TX (F n) P)
              (MeasurableSpace.generateFrom ((finpartitionVAddJoin TX (F n) (Q.preimage π)).parts :
                Set (Set X))) :=
          condPartitionEntropySigma_anti (MeasurableSpace.generateFrom_le fun B hB ↦ by
            rw [hjoin_pre] at hB
            exact @Finpartition.measurableSet_of_mem_preimage X Z
              (MeasurableSpace.comap π m_Z) m_Z _
              (measurableSet_of_mem_finpartitionVAddJoin hTZ_meas hQ) π
              (comap_measurable π) _ hB) hmZ_le
        have hsum : condPartitionEntropySigma (μ.map π) (finpartitionVAddJoin TZ (F n) Q) ⊥ +
            condPartitionEntropySigma μ (finpartitionVAddJoin TX (F n) P)
              (MeasurableSpace.comap π m_Z) ≤
            condPartitionEntropySigma μ
              (finpartitionVAddJoin TX (F n) (Q.preimage π) ⊓
                finpartitionVAddJoin TX (F n) P) ⊥ := by
          linarith
        have hdiv1 := div_le_div_of_nonneg_right hsum hlog2.le
        rw [add_div] at hdiv1
        simp only [condPartitionEntropySigmaBase2_def]
        rw [← add_div, hjoin_inf]
        exact div_le_div_of_nonneg_right hdiv1 hFn_pos.le
      have ht1 := tendsto_condPartitionEntropySigmaBase2_div_of_folner
        (μ := μ.map π) bot_le (fun _ ↦ MeasurableSpace.comap_bot) hTZ_meas hQ hF_ne hF_folner
      have ht2 := tendsto_condPartitionEntropySigmaBase2_div_of_folner (μ := μ)
        hmZ_le hmZ_inv hTX_meas hP hF_ne hF_folner
      have ht3 := tendsto_condPartitionEntropySigmaBase2_div_of_folner (μ := μ)
        bot_le (fun _ ↦ MeasurableSpace.comap_bot) hTX_meas hPQ_meas hF_ne hF_folner
      rw [dynamicalPartitionEntropyBase2_def, condDynamicalPartitionEntropyBase2_def,
        condDynamicalPartitionEntropyBase2_def, ht1.limsup_eq, ht2.limsup_eq]
      have hlim_le : sInf {h : ℝ | ∃ A : Finset G, A.Nonempty ∧
          h = condPartitionEntropySigmaBase2 (μ.map π)
            (finpartitionVAddJoin TZ A Q) ⊥ / A.card} +
          sInf {h : ℝ | ∃ A : Finset G, A.Nonempty ∧
            h = condPartitionEntropySigmaBase2 μ
              (finpartitionVAddJoin TX A P) (MeasurableSpace.comap π m_Z) / A.card} ≤
          dynamicalPartitionEntropyBase2 μ TX F PQ := by
        rw [dynamicalPartitionEntropyBase2_def, condDynamicalPartitionEntropyBase2_def,
          ht3.limsup_eq]
        exact le_of_tendsto_of_tendsto (ht1.add ht2) ht3 (Eventually.of_forall h_n)
      exact hlim_le.trans (le_csSup hfin ⟨PQ, hPQ_meas, rfl⟩)
    have hZ_ne : {h : ℝ | ∃ Q : Finpartition (Set.univ : Set Z),
        (∀ B ∈ Q.parts, MeasurableSet[m_Z] B) ∧
        h = dynamicalPartitionEntropyBase2 (μ.map π) TZ F Q}.Nonempty :=
      ⟨_, ⟨⊤, fun _ hA ↦ (mem_singleton.mp (Finpartition.parts_top_subset Set.univ hA)) ▸
        @MeasurableSet.univ Z m_Z, rfl⟩⟩
    have hC_ne : {h : ℝ | ∃ P : Finpartition (Set.univ : Set X),
        (∀ A ∈ P.parts, MeasurableSet[m_X] A) ∧
        h = condDynamicalPartitionEntropyBase2 μ TX F P (MeasurableSpace.comap π m_Z)}.Nonempty :=
      ⟨_, ⟨⊤, fun _ hA ↦ (mem_singleton.mp (Finpartition.parts_top_subset Set.univ hA)) ▸
        @MeasurableSet.univ X m_X, rfl⟩⟩
    have h1 : dynamicalEntropyBase2 (μ.map π) TZ F ≤
        dynamicalEntropyBase2 μ TX F -
          condDynamicalEntropyBase2 μ TX F (MeasurableSpace.comap π m_Z) := by
      rw [dynamicalEntropyBase2_def, condDynamicalEntropyBase2_def]
      refine csSup_le hZ_ne ?_
      rintro _ ⟨Q, hQ, rfl⟩
      rw [← dynamicalPartitionEntropyBase2_def]
      have h2 : condDynamicalEntropyBase2 μ TX F (MeasurableSpace.comap π m_Z) ≤
          dynamicalEntropyBase2 μ TX F - dynamicalPartitionEntropyBase2 (μ.map π) TZ F Q := by
        rw [condDynamicalEntropyBase2_def]
        refine csSup_le hC_ne ?_
        rintro _ ⟨P, hP, rfl⟩
        linarith [h_pair Q hQ P hP]
      linarith
    linarith

/-- **Invariant factor entropy vanishing**: if `Z` has a monotone generating sequence of finite
partitions `R k` each strictly invariant under `(a +ᵥ ·)` for all `a : G` and `(F n).card → ∞`,
then `h_{ν,2}(T_Z) = 0`. -/
theorem dynamicalEntropyBase2_eq_zero_of_preimage_eq [AddCommGroup G]
    {Z : Type*} {m_Z : MeasurableSpace Z}
    {ν : Measure[m_Z] Z} [IsProbabilityMeasure ν]
    [AddAction G Z] [MeasurableConstVAdd G Z] [VAddInvariantMeasure G Z ν]
    {R : ℕ → Finpartition (Set.univ : Set Z)}
    (hR_meas : ∀ k, ∀ B ∈ (R k).parts, MeasurableSet[m_Z] B)
    (hR_mono : Monotone (fun k ↦ MeasurableSpace.generateFrom ((R k).parts : Set (Set Z))))
    (hR_gen : ⨆ k, MeasurableSpace.generateFrom ((R k).parts : Set (Set Z)) = m_Z)
    (hR_inv : ∀ k (a : G), (R k).preimage (fun z : Z ↦ a +ᵥ z) = R k)
    {F : ℕ → Finset G} (hF_ne : ∀ n, (F n).Nonempty)
    (hF_card : Tendsto (fun n ↦ ((F n).card : ℝ)) Filter.atTop Filter.atTop) :
    dynamicalEntropyBase2 ν (fun a z ↦ a +ᵥ z) F = 0 := by
  classical
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let TZ : G → Z → Z := fun a z ↦ a +ᵥ z
  have hTZ_meas : ∀ a : G, Measurable[m_Z, m_Z] (TZ a) := fun a ↦ measurable_const_vadd a
  have hmp : ∀ c : G, MeasurePreserving (TZ c) ν ν := fun c ↦
    ⟨hTZ_meas c, Measure.ext fun s hs ↦ by
      rw [Measure.map_apply (hTZ_meas c) hs, VAddInvariantMeasure.measure_preimage_vadd c hs]⟩
  have hQ_zero : ∀ Q : Finpartition (Set.univ : Set Z),
      (∀ B ∈ Q.parts, MeasurableSet[m_Z] B) → dynamicalPartitionEntropyBase2 ν TZ F Q = 0 := by
    intro Q hQ
    refine le_antisymm ?_ (condDynamicalPartitionEntropyBase2_nonneg ν TZ F Q ⊥
      (isBoundedUnder_le_condPartitionEntropySigmaBase2_div bot_le hTZ_meas F hQ))
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    have ht_k := tendsto_condPartitionEntropySigma_of_monotone (m₀ := m_Z) (μ := ν) hQ hR_mono
      (fun k ↦ MeasurableSpace.generateFrom_le (hR_meas k)) hR_gen
    have hQ_mZ : condPartitionEntropySigma ν Q m_Z = 0 := by
      rw [condPartitionEntropySigma_def]
      refine Finset.sum_eq_zero fun A hA ↦ ?_
      rw [condExp_of_stronglyMeasurable le_rfl (stronglyMeasurable_const.indicator (hQ A hA))
        ((integrable_const (1 : ℝ)).indicator (hQ A hA)),
        show (fun ω : Z ↦ Real.negMulLog (A.indicator (fun _ ↦ (1 : ℝ)) ω)) = 0 from
          funext fun ω ↦ by by_cases h : ω ∈ A <;> simp [h]]
      simp
    rw [hQ_mZ] at ht_k
    obtain ⟨k₀, hk₀⟩ := Metric.tendsto_atTop.mp (ht_k.div_const (Real.log 2))
      (ε / 2) (half_pos hε)
    have hRk₀_eps : condPartitionEntropySigmaBase2 ν Q
        (MeasurableSpace.generateFrom ((R k₀).parts : Set (Set Z))) < ε / 2 := by
      have h0 := hk₀ k₀ le_rfl
      rw [condPartitionEntropySigmaBase2_def]
      rw [Real.dist_eq, zero_div, sub_zero,
        abs_of_nonneg (div_nonneg (condPartitionEntropySigma_nonneg _ _ _) hlog2.le)] at h0
      exact h0
    have h_n (n : ℕ) :
        condPartitionEntropySigmaBase2 ν (finpartitionVAddJoin TZ (F n) Q) ⊥ / (F n).card ≤
          condPartitionEntropySigmaBase2 ν (R k₀) ⊥ / (F n).card + ε / 2 := by
      have hFn_pos : (0 : ℝ) < (F n).card := Nat.cast_pos.mpr (hF_ne n).card_pos
      have hmono := condPartitionEntropySigma_mono_left_of_le (μ := ν)
        (P := finpartitionVAddJoin TZ (F n) Q ⊓ R k₀) (Q := finpartitionVAddJoin TZ (F n) Q)
        bot_le (fun _ hB ↦ by
          rw [Finpartition.parts_inf, Finset.mem_erase, Finset.mem_image] at hB
          obtain ⟨_, ⟨B₁, B₂⟩, hB12, rfl⟩ := hB
          obtain ⟨hB₁, hB₂⟩ := Finset.mem_product.mp hB12
          exact (measurableSet_of_mem_finpartitionVAddJoin hTZ_meas hQ _ hB₁).inter
            (hR_meas k₀ _ hB₂)) inf_le_left
      have hchain := condPartitionEntropySigma_inf_eq_add (μ := ν) bot_le
        (hR_meas k₀) (measurableSet_of_mem_finpartitionVAddJoin hTZ_meas hQ (F := F n) (P := Q))
      rw [inf_comm] at hmono
      rw [sup_bot_eq] at hchain
      have hsum_F : ∀ E : Finset G,
          condPartitionEntropySigmaBase2 ν (finpartitionVAddJoin TZ E Q)
            (MeasurableSpace.generateFrom ((R k₀).parts : Set (Set Z))) ≤
            (E.card : ℝ) * (ε / 2) := by
        intro E
        induction E using Finset.induction_on with
        | empty =>
          rw [finpartitionVAddJoin_empty, condPartitionEntropySigmaBase2_def,
            condPartitionEntropySigma_top_finpartition]; simp
        | @insert a E ha ih =>
          rw [finpartitionVAddJoin_insert, card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one,
            add_mul, one_mul]
          have hsub := div_le_div_of_nonneg_right (condPartitionEntropySigma_inf_le_add (μ := ν)
            (MeasurableSpace.generateFrom_le (hR_meas k₀))
            (fun _ hA ↦ @Finpartition.measurableSet_of_mem_preimage Z Z m_Z m_Z Q hQ (TZ a)
              (hTZ_meas a) _ hA)
            (measurableSet_of_mem_finpartitionVAddJoin hTZ_meas hQ (F := E) (P := Q))) hlog2.le
          have ha_eq : condPartitionEntropySigmaBase2 ν (Q.preimage (TZ a))
              (MeasurableSpace.generateFrom ((R k₀).parts : Set (Set Z))) =
              condPartitionEntropySigmaBase2 ν Q
                (MeasurableSpace.generateFrom ((R k₀).parts : Set (Set Z))) := by
            rw [condPartitionEntropySigmaBase2_def, condPartitionEntropySigmaBase2_def]
            congr 1
            have hinv_a : (MeasurableSpace.generateFrom ((R k₀).parts : Set (Set Z))).comap
                (TZ a) = MeasurableSpace.generateFrom ((R k₀).parts : Set (Set Z)) := by
              rw [← generateFrom_parts_preimage, hR_inv k₀ a]
            conv_lhs => rw [← hinv_a]
            exact MeasurePreserving.condPartitionEntropySigma_preimage (hmp a) hQ
              (MeasurableSpace.generateFrom_le (hR_meas k₀))
          simp only [condPartitionEntropySigmaBase2_def] at ih ha_eq hRk₀_eps ⊢
          rw [add_div] at hsub
          linarith
      have hFn_bound := hsum_F (F n)
      have htotal : condPartitionEntropySigmaBase2 ν (finpartitionVAddJoin TZ (F n) Q) ⊥ ≤
          condPartitionEntropySigmaBase2 ν (R k₀) ⊥ + (F n).card * (ε / 2) := by
        rw [condPartitionEntropySigmaBase2_def, condPartitionEntropySigmaBase2_def]
        have h1 : condPartitionEntropySigma ν (finpartitionVAddJoin TZ (F n) Q) ⊥ ≤
            condPartitionEntropySigma ν (R k₀) ⊥ +
              condPartitionEntropySigma ν (finpartitionVAddJoin TZ (F n) Q)
                (MeasurableSpace.generateFrom ((R k₀).parts : Set (Set Z))) := by linarith
        have h2 := div_le_div_of_nonneg_right h1 hlog2.le
        rw [add_div] at h2
        simp only [condPartitionEntropySigmaBase2_def] at hFn_bound
        linarith
      calc condPartitionEntropySigmaBase2 ν (finpartitionVAddJoin TZ (F n) Q) ⊥ / (F n).card
          ≤ (condPartitionEntropySigmaBase2 ν (R k₀) ⊥ + (F n).card * (ε / 2)) / (F n).card :=
            div_le_div_of_nonneg_right htotal hFn_pos.le
        _ = condPartitionEntropySigmaBase2 ν (R k₀) ⊥ / (F n).card + ε / 2 := by
            rw [add_div, mul_div_cancel_left₀ _ hFn_pos.ne']
    have ht_rhs : Tendsto (fun n ↦ condPartitionEntropySigmaBase2 ν (R k₀) ⊥ / ((F n).card : ℝ) +
        ε / 2) Filter.atTop (𝓝 (0 + ε / 2)) :=
      (tendsto_const_nhds.div_atTop hF_card).add_const (ε / 2)
    have hlim_le : dynamicalPartitionEntropyBase2 ν TZ F Q ≤ 0 + ε / 2 := by
      rw [dynamicalPartitionEntropyBase2_def, condDynamicalPartitionEntropyBase2_def,
        ← ht_rhs.limsup_eq]
      exact Filter.limsup_le_limsup (Eventually.of_forall h_n)
        (isBoundedUnder_ge_condPartitionEntropySigmaBase2_div ν TZ F Q ⊥).isCoboundedUnder_le
        ht_rhs.isBoundedUnder_le
    linarith
  rw [dynamicalEntropyBase2_def, condDynamicalEntropyBase2_def]
  refine le_antisymm (csSup_le ⟨0, ⟨⊤, fun _ hA ↦ (mem_singleton.mp
      (Finpartition.parts_top_subset Set.univ hA)) ▸ @MeasurableSet.univ Z m_Z,
      (hQ_zero ⊤ (fun _ hA ↦ (mem_singleton.mp
        (Finpartition.parts_top_subset Set.univ hA)) ▸ @MeasurableSet.univ Z m_Z)).symm⟩⟩ ?_) ?_
  · rintro _ ⟨Q, hQ, rfl⟩; exact (hQ_zero Q hQ).le
  · exact le_csSup ⟨0, by rintro _ ⟨Q, hQ, rfl⟩; exact (hQ_zero Q hQ).le⟩
      ⟨⊤, fun _ hA ↦ (mem_singleton.mp (Finpartition.parts_top_subset Set.univ hA)) ▸
        @MeasurableSet.univ Z m_Z, (hQ_zero ⊤ (fun _ hA ↦ (mem_singleton.mp
          (Finpartition.parts_top_subset Set.univ hA)) ▸ @MeasurableSet.univ Z m_Z)).symm⟩

end AbramovRokhlin

section LinearOrderFormula

variable {G X : Type*} {m m₀ : MeasurableSpace X} {μ : Measure[m₀] X}

private lemma condPartitionEntropySigmaBase2_finpartitionVAddJoin_eq_sum_orderIso
    [AddCommGroup G] [LinearOrder G]
    [IsProbabilityMeasure μ] [AddAction G X] [MeasurableConstVAdd G X]
    (hm : m ≤ m₀) {P : Finpartition (Set.univ : Set X)} (hP : ∀ A ∈ P.parts, MeasurableSet[m₀] A)
    (E : Finset G) :
    let e := E.orderIsoOfFin (rfl : E.card = E.card)
    let pref (i : ℕ) : Finset G :=
      (Finset.univ.filter fun j : Fin E.card ↦ (j : ℕ) < i).image fun j ↦ (e j).1
    condPartitionEntropySigmaBase2 μ (finpartitionVAddJoin (fun a x ↦ a +ᵥ x) E P) m =
      ∑ i ∈ Finset.univ, condPartitionEntropySigmaBase2 μ
        (P.preimage (fun x : X ↦ (e i).1 +ᵥ x))
        ((⨆ b ∈ pref i.1, MeasurableSpace.comap (fun x : X ↦ b +ᵥ x)
          (MeasurableSpace.generateFrom (P.parts : Set (Set X)))) ⊔ m) := by
  classical
  let T : G → X → X := fun a x ↦ a +ᵥ x
  have hT_meas : ∀ a : G, Measurable[m₀, m₀] (T a) := fun a ↦ measurable_const_vadd a
  let mP : MeasurableSpace X := MeasurableSpace.generateFrom (P.parts : Set (Set X))
  let mPast (S : Finset G) : MeasurableSpace X := ⨆ b ∈ S, mP.comap (T b)
  dsimp only
  let N := E.card
  let e := E.orderIsoOfFin (rfl : E.card = N)
  let pref (i : ℕ) : Finset G :=
    (Finset.univ.filter fun j : Fin N ↦ (j : ℕ) < i).image fun j ↦ (e j).1
  have hstep_i (i : Fin N) :
      condPartitionEntropySigmaBase2 μ (finpartitionVAddJoin T (pref (i.1 + 1)) P) m -
        condPartitionEntropySigmaBase2 μ (finpartitionVAddJoin T (pref i.1) P) m =
        condPartitionEntropySigmaBase2 μ (P.preimage (T (e i).1)) (mPast (pref i.1) ⊔ m) := by
    have hins : pref (i.1 + 1) = insert (e i).1 (pref i.1) := by
      ext g
      simp only [pref, Finset.mem_image, mem_filter, mem_univ, true_and, mem_insert]
      refine ⟨?_, ?_⟩
      · rintro ⟨j, hj, rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · exact Or.inr ⟨j, hlt, rfl⟩
        · exact Or.inl (congrArg Subtype.val (congrArg e (Fin.ext heq)))
      · rintro (rfl | ⟨j, hj, rfl⟩)
        · exact ⟨i, Nat.lt_succ_self _, rfl⟩
        · exact ⟨j, Nat.lt_succ_of_lt hj, rfl⟩
    rw [hins, finpartitionVAddJoin_insert, inf_comm, condPartitionEntropySigmaBase2_def,
      condPartitionEntropySigmaBase2_def, condPartitionEntropySigmaBase2_def, ← sub_div,
      condPartitionEntropySigma_inf_eq_add hm
        (measurableSet_of_mem_finpartitionVAddJoin hT_meas hP)
        (fun _ hA ↦ @Finpartition.measurableSet_of_mem_preimage X X m₀ m₀ P hP (T (e i).1)
          (hT_meas _) _ hA),
      generateFrom_finpartitionVAddJoin_eq_iSup, add_sub_cancel_left]
  have hpref0 : pref 0 = ∅ := by ext g; simp [pref]
  have hprefN : pref N = E := by
    ext g
    simp only [pref, Finset.mem_image, mem_filter, mem_univ, true_and]
    refine ⟨fun ⟨j, _, hg⟩ ↦ hg ▸ (e j).2, fun hg ↦ ⟨e.symm ⟨g, hg⟩, (e.symm ⟨g, hg⟩).2,
      congrArg Subtype.val (e.apply_symm_apply ⟨g, hg⟩)⟩⟩
  have hsum_fin : ∀ M : ℕ, (hM : M ≤ N) →
      ∑ i : Fin M,
        (condPartitionEntropySigmaBase2 μ
          (finpartitionVAddJoin T (pref (i.1 + 1)) P) m -
          condPartitionEntropySigmaBase2 μ
          (finpartitionVAddJoin T (pref i.1) P) m) =
        condPartitionEntropySigmaBase2 μ (finpartitionVAddJoin T (pref M) P) m -
          condPartitionEntropySigmaBase2 μ (finpartitionVAddJoin T (pref 0) P) m := by
    intro M
    induction M with
    | zero => intro _; simp
    | succ M ih =>
      intro hM
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hM)]
      ring
  rw [← sum_congr rfl fun i _ ↦ hstep_i i, hsum_fin N le_rfl, hprefN, hpref0,
    finpartitionVAddJoin_empty]
  simp [T, condPartitionEntropySigmaBase2_def, condPartitionEntropySigma_top_finpartition]

private lemma condPartitionEntropySigmaBase2_past_le_div_of_linearOrder
    [AddCommGroup G] [LinearOrder G] [AddLeftStrictMono G]
    [IsProbabilityMeasure μ] [AddAction G X] [MeasurableConstVAdd G X]
    [VAddInvariantMeasure G X μ]
    (hm : m ≤ m₀) (hm_inv : ∀ a : G, m.comap (fun x : X ↦ a +ᵥ x) = m)
    {P : Finpartition (Set.univ : Set X)} (hP : ∀ A ∈ P.parts, MeasurableSet[m₀] A)
    {E : Finset G} (hE_ne : E.Nonempty) :
    condPartitionEntropySigmaBase2 μ P
        ((⨆ b < (0 : G), MeasurableSpace.comap (fun x : X ↦ b +ᵥ x)
          (MeasurableSpace.generateFrom (P.parts : Set (Set X)))) ⊔ m) ≤
      condPartitionEntropySigmaBase2 μ (finpartitionVAddJoin (fun a x ↦ a +ᵥ x) E P) m /
        (E.card : ℝ) := by
  classical
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let T : G → X → X := fun a x ↦ a +ᵥ x
  have hT_meas : ∀ a : G, Measurable[m₀, m₀] (T a) := fun a ↦ measurable_const_vadd a
  have hmp : ∀ c : G, MeasurePreserving (T c) μ μ := fun c ↦
    ⟨hT_meas c, Measure.ext fun s hs ↦ by
      rw [Measure.map_apply (hT_meas c) hs, VAddInvariantMeasure.measure_preimage_vadd c hs]⟩
  let mP : MeasurableSpace X := MeasurableSpace.generateFrom (P.parts : Set (Set X))
  have hmP_le : mP ≤ m₀ := MeasurableSpace.generateFrom_le hP
  let mPast (S : Finset G) : MeasurableSpace X := ⨆ b ∈ S, mP.comap (T b)
  let mPast0 : MeasurableSpace X := ⨆ b < (0 : G), mP.comap (T b)
  have hmPast0_le : mPast0 ≤ m₀ :=
    iSup₂_le fun b _ ↦ (MeasurableSpace.comap_mono hmP_le).trans (hT_meas b).comap_le
  let L : ℝ := condPartitionEntropySigmaBase2 μ P (mPast0 ⊔ m)
  have hFn_pos : (0 : ℝ) < (E.card : ℝ) := Nat.cast_pos.mpr hE_ne.card_pos
  change L ≤ condPartitionEntropySigmaBase2 μ (finpartitionVAddJoin T E P) m / (E.card : ℝ)
  rw [le_div_iff₀ hFn_pos,
    condPartitionEntropySigmaBase2_finpartitionVAddJoin_eq_sum_orderIso hm hP E]
  let N := E.card
  let e := E.orderIsoOfFin (rfl : E.card = N)
  let pref (i : ℕ) : Finset G :=
    (Finset.univ.filter fun j : Fin N ↦ (j : ℕ) < i).image fun j ↦ (e j).1
  have hterm_ge (i : Fin N) :
      L ≤ condPartitionEntropySigmaBase2 μ (P.preimage (T (e i).1))
        (mPast (pref i.1) ⊔ m) := by
    have hm_le : mPast (pref i.1) ⊔ m ≤ (mPast0 ⊔ m).comap (T (e i).1) := by
      dsimp only [T]
      rw [MeasurableSpace.comap_sup, hm_inv (e i).1]
      refine sup_le_sup_right ?_ m
      dsimp only [mPast, mPast0]
      rw [MeasurableSpace.comap_iSup]
      refine iSup₂_le fun b hb ↦ ?_
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
      have hlt_g : (e j).1 < (e i).1 := e.strictMono (Fin.mk_lt_mk.mpr (mem_filter.mp hj).2)
      have hdiff_neg : (e j).1 - (e i).1 < 0 := sub_neg.mpr hlt_g
      have hstep1 :
          mP.comap (fun x ↦ (e j).1 +ᵥ x) =
            (mP.comap (fun x ↦ ((e j).1 - (e i).1) +ᵥ x)).comap (fun x ↦ (e i).1 +ᵥ x) := by
        rw [MeasurableSpace.comap_comp]
        congr 1; ext x; dsimp only [comp_apply]; rw [← add_vadd, sub_add_cancel]
      rw [hstep1]
      exact (MeasurableSpace.comap_mono (g := fun x : X ↦ (e i).1 +ᵥ x)
        (le_iSup (fun (_ : (e j).1 - (e i).1 < 0) ↦
          mP.comap (fun x : X ↦ ((e j).1 - (e i).1) +ᵥ x)) hdiff_neg)).trans
        (le_iSup (fun b : G ↦ (⨆ (_ : b < 0), mP.comap (fun x : X ↦ b +ᵥ x)).comap
          (fun x : X ↦ (e i).1 +ᵥ x)) ((e j).1 - (e i).1))
    have hanti := div_le_div_of_nonneg_right
      (condPartitionEntropySigma_anti (m₀ := m₀) (μ := μ) (P := P.preimage (T (e i).1)) hm_le
        (by
          dsimp only [T]
          rw [MeasurableSpace.comap_sup, hm_inv]
          exact sup_le ((MeasurableSpace.comap_mono hmPast0_le).trans
            (measurable_const_vadd _).comap_le) hm)) hlog2.le
    have hpre : condPartitionEntropySigmaBase2 μ (P.preimage (T (e i).1))
        ((mPast0 ⊔ m).comap (T (e i).1)) = L := by
      let _ : MeasurableSpace X := m₀
      dsimp only [L]
      rw [condPartitionEntropySigmaBase2_def, condPartitionEntropySigmaBase2_def]
      congr 1
      exact MeasurePreserving.condPartitionEntropySigma_preimage (hmp (e i).1) hP
        (sup_le hmPast0_le hm)
    simp only [condPartitionEntropySigmaBase2_def] at hpre ⊢
    linarith
  calc L * (E.card : ℝ)
      = ∑ _ : Fin N, L := by simp [N, mul_comm]
    _ ≤ ∑ i : Fin N, condPartitionEntropySigmaBase2 μ (P.preimage (T (e i).1))
          (mPast (pref i.1) ⊔ m) := sum_le_sum fun i _ ↦ hterm_ge i

private lemma exists_past_finset_lt_add
    [AddCommGroup G] [LinearOrder G] [Countable G]
    [IsProbabilityMeasure μ] [AddAction G X] [MeasurableConstVAdd G X]
    (hm : m ≤ m₀) {P : Finpartition (Set.univ : Set X)} (hP : ∀ A ∈ P.parts, MeasurableSet[m₀] A)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Finset G, (∀ b ∈ K, b < 0) ∧
      condPartitionEntropySigmaBase2 μ P
        ((⨆ b ∈ K, MeasurableSpace.comap (fun x : X ↦ b +ᵥ x)
          (MeasurableSpace.generateFrom (P.parts : Set (Set X)))) ⊔ m) ≤
      condPartitionEntropySigmaBase2 μ P
        ((⨆ b < (0 : G), MeasurableSpace.comap (fun x : X ↦ b +ᵥ x)
          (MeasurableSpace.generateFrom (P.parts : Set (Set X)))) ⊔ m) + ε / 2 := by
  classical
  let T : G → X → X := fun a x ↦ a +ᵥ x
  have hT_meas : ∀ a : G, Measurable[m₀, m₀] (T a) := fun a ↦ measurable_const_vadd a
  let mP : MeasurableSpace X := MeasurableSpace.generateFrom (P.parts : Set (Set X))
  have hmP_le : mP ≤ m₀ := MeasurableSpace.generateFrom_le hP
  let mPast (S : Finset G) : MeasurableSpace X := ⨆ b ∈ S, mP.comap (T b)
  have hmPast_le (S : Finset G) : mPast S ≤ m₀ :=
    iSup₂_le fun b _ ↦ (MeasurableSpace.comap_mono hmP_le).trans (hT_meas b).comap_le
  let mPast0 : MeasurableSpace X := ⨆ b < (0 : G), mP.comap (T b)
  let e_neg (h : Nonempty {b : G // b < 0}) : ℕ → {b : G // b < 0} :=
    let _ := h
    Classical.choose (exists_surjective_nat {b : G // b < 0})
  let K_seq : ℕ → Finset G := fun k ↦
    if h : Nonempty {b : G // b < 0} then
      (Finset.range (k + 1)).image fun i ↦ (e_neg h i).1
    else ∅
  have hK_neg (k : ℕ) : ∀ b ∈ K_seq k, b < 0 := by
    intro b hb
    dsimp only [K_seq] at hb
    split_ifs at hb with h
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb; exact (e_neg h i).2
    · simp at hb
  have hK_mono : Monotone K_seq := by
    intro j k hjk b hb
    dsimp only [K_seq] at hb ⊢
    split_ifs at hb ⊢ with h
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hb
      exact Finset.mem_image.mpr ⟨i, mem_range.mpr (by have := mem_range.mp hi; omega), rfl⟩
    · simp at hb
  have hK_sup : ⨆ k, mPast (K_seq k) = mPast0 := by
    refine le_antisymm ?_ ?_
    · refine iSup_le fun k ↦ iSup₂_le fun b hb ↦ ?_
      exact (le_iSup (fun (_ : b < 0) ↦ mP.comap (T b)) (hK_neg k b hb)).trans
        (le_iSup (fun c : G ↦ ⨆ (_ : c < 0), mP.comap (T c)) b)
    · refine iSup₂_le fun b hb ↦ ?_
      have hne : Nonempty {x : G // x < 0} := ⟨⟨b, hb⟩⟩
      have hsurj : Function.Surjective (e_neg hne) :=
        Classical.choose_spec (exists_surjective_nat {x : G // x < 0})
      obtain ⟨i, hi⟩ := hsurj ⟨b, hb⟩
      have hb_mem : b ∈ K_seq i := by
        dsimp only [K_seq]; rw [dite_eq_left hne]
        exact Finset.mem_image.mpr ⟨i, mem_range.mpr (Nat.lt_succ_self i), congrArg Subtype.val hi⟩
      exact ((le_iSup (fun (_ : b ∈ K_seq i) ↦ mP.comap (T b)) hb_mem).trans
        (le_iSup (fun c : G ↦ ⨆ (_ : c ∈ K_seq i), mP.comap (T c)) b)).trans
        (le_iSup (fun k ↦ mPast (K_seq k)) i)
  have hsup_eq : (⨆ k, mPast (K_seq k) ⊔ m) = mPast0 ⊔ m := by
    rw [← hK_sup]
    refine le_antisymm (iSup_le fun k ↦ sup_le_sup_right (le_iSup (fun j ↦ mPast (K_seq j)) k) m)
      (sup_le (iSup_le fun k ↦ le_trans le_sup_left (le_iSup (fun j ↦ mPast (K_seq j) ⊔ m) k))
        (le_trans le_sup_right (le_iSup (fun j ↦ mPast (K_seq j) ⊔ m) 0)))
  have hK_m_mono : Monotone fun k ↦ mPast (K_seq k) ⊔ m := by
    intro j k hjk
    refine sup_le_sup_right (iSup_le fun b ↦ iSup_le fun hb ↦ ?_) m
    exact (le_iSup (fun (_ : b ∈ K_seq k) ↦ mP.comap (T b)) (hK_mono hjk hb)).trans
      (le_iSup (fun c : G ↦ ⨆ (_ : c ∈ K_seq k), mP.comap (T c)) b)
  have ht_K := tendsto_condPartitionEntropySigma_of_monotone (m₀ := m₀) (μ := μ) hP
    hK_m_mono (fun k ↦ sup_le (hmPast_le (K_seq k)) hm) hsup_eq
  obtain ⟨k₀, hk₀⟩ := Metric.tendsto_atTop.mp (ht_K.div_const (Real.log 2)) (ε / 2) (half_pos hε)
  refine ⟨K_seq k₀, hK_neg k₀, ?_⟩
  have h0 := hk₀ k₀ le_rfl
  rw [Real.dist_eq] at h0
  simp only [condPartitionEntropySigmaBase2_def]
  linarith [(le_abs_self _).trans_lt h0]

private lemma condPartitionEntropySigmaBase2_div_lt_past_add_of_linearOrder
    [AddCommGroup G] [LinearOrder G] [AddLeftStrictMono G] [Countable G]
    [IsProbabilityMeasure μ] [AddAction G X] [MeasurableConstVAdd G X]
    [VAddInvariantMeasure G X μ]
    (hm : m ≤ m₀) (hm_inv : ∀ a : G, m.comap (fun x : X ↦ a +ᵥ x) = m)
    {P : Finpartition (Set.univ : Set X)} (hP : ∀ A ∈ P.parts, MeasurableSet[m₀] A)
    {F : ℕ → Finset G} (hF_ne : ∀ n, (F n).Nonempty)
    (hF_folner : ∀ b : G, Tendsto (fun n ↦ (((F n).filter (fun a ↦ a + b ∉ F n)).card : ℝ) /
      (F n).card) Filter.atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in Filter.atTop,
      condPartitionEntropySigmaBase2 μ
          (finpartitionVAddJoin (fun a x ↦ a +ᵥ x) (F n) P) m / (F n).card <
        condPartitionEntropySigmaBase2 μ P
          ((⨆ b < (0 : G), MeasurableSpace.comap (fun x : X ↦ b +ᵥ x)
            (MeasurableSpace.generateFrom (P.parts : Set (Set X)))) ⊔ m) + ε := by
  classical
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let T : G → X → X := fun a x ↦ a +ᵥ x
  have hT_meas : ∀ a : G, Measurable[m₀, m₀] (T a) := fun a ↦ measurable_const_vadd a
  have hmp : ∀ c : G, MeasurePreserving (T c) μ μ := fun c ↦
    ⟨hT_meas c, Measure.ext fun s hs ↦ by
      rw [Measure.map_apply (hT_meas c) hs, VAddInvariantMeasure.measure_preimage_vadd c hs]⟩
  let mP : MeasurableSpace X := MeasurableSpace.generateFrom (P.parts : Set (Set X))
  have hmP_le : mP ≤ m₀ := MeasurableSpace.generateFrom_le hP
  let mPast (S : Finset G) : MeasurableSpace X := ⨆ b ∈ S, mP.comap (T b)
  have hmPast_le (S : Finset G) : mPast S ≤ m₀ :=
    iSup₂_le fun b _ ↦ (MeasurableSpace.comap_mono hmP_le).trans (hT_meas b).comap_le
  let mPast0 : MeasurableSpace X := ⨆ b < (0 : G), mP.comap (T b)
  let L : ℝ := condPartitionEntropySigmaBase2 μ P (mPast0 ⊔ m)
  obtain ⟨K, hK_neg, hK_le⟩ := exists_past_finset_lt_add (G := G) (μ := μ) hm hP hε
  have hlim_bdry : Tendsto (fun n ↦
      (∑ b ∈ K, (((F n).filter fun a ↦ a + b ∉ F n).card : ℝ) / (F n).card) *
        Real.logb 2 P.parts.card) Filter.atTop (𝓝 0) := by
    have hsum_all : ∀ S : Finset G, Tendsto (fun n ↦
        ∑ b ∈ S, (((F n).filter fun a ↦ a + b ∉ F n).card : ℝ) / (F n).card)
        Filter.atTop (𝓝 0) := fun S ↦ by
      induction S using Finset.induction_on with
      | empty => simp
      | @insert b K' hb ih =>
        simp only [Finset.sum_insert hb]
        simpa using (hF_folner b).add ih
    simpa using (hsum_all K).mul_const (Real.logb 2 P.parts.card)
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hlim_bdry (ε / 2) (half_pos hε)
  refine Filter.eventually_atTop.mpr ⟨N₀, fun n hn ↦ ?_⟩
  have hFn_pos : (0 : ℝ) < (F n).card := Nat.cast_pos.mpr (hF_ne n).card_pos
  let N := (F n).card
  let e := (F n).orderIsoOfFin (rfl : (F n).card = N)
  let pref (i : ℕ) : Finset G :=
    (Finset.univ.filter fun j : Fin N ↦ (j : ℕ) < i).image fun j ↦ (e j).1
  let I_int : Finset (Fin N) := Finset.univ.filter fun i ↦ ∀ b ∈ K, (e i).1 + b ∈ F n
  have h_int (i : Fin N) (hi : i ∈ I_int) :
      condPartitionEntropySigmaBase2 μ (P.preimage (T (e i).1)) (mPast (pref i.1) ⊔ m) ≤
        L + ε / 2 := by
    have hsub : K.image (· + (e i).1) ⊆ pref i.1 := by
      intro g hg
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hg
      have hmem : (e i).1 + b ∈ F n := (mem_filter.mp hi).2 b hb
      have hlt : (e i).1 + b < (e i).1 := by
        simpa using add_lt_add_left (hK_neg b hb) (e i).1
      let j := e.symm ⟨(e i).1 + b, hmem⟩
      have hj_val : (e j).1 = (e i).1 + b := congrArg Subtype.val (e.apply_symm_apply _)
      have hj_lt : j < i := e.strictMono.lt_iff_lt.mp (by rw [Subtype.mk_lt_mk, hj_val]; exact hlt)
      exact Finset.mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_univ j, hj_lt⟩, by rw [hj_val, add_comm]⟩
    have hm_le : (mPast K ⊔ m).comap (T (e i).1) ≤ mPast (pref i.1) ⊔ m := by
      rw [MeasurableSpace.comap_sup, hm_inv (e i).1]
      refine sup_le_sup_right ?_ m
      dsimp only [mPast]; rw [MeasurableSpace.comap_iSup]
      refine iSup_le fun b ↦ ?_
      rw [MeasurableSpace.comap_iSup]
      refine iSup_le fun hb ↦ ?_
      have hmem_pref : b + (e i).1 ∈ pref i.1 := hsub (Finset.mem_image.mpr ⟨b, hb, rfl⟩)
      refine le_iSup₂_of_le (b + (e i).1) hmem_pref ?_
      refine le_of_eq ?_
      rw [MeasurableSpace.comap_comp]
      congr 1; ext x; dsimp only [T, comp_apply]; rw [add_vadd]
    have hanti := div_le_div_of_nonneg_right
      (condPartitionEntropySigma_anti (μ := μ) (P := P.preimage (T (e i).1)) hm_le
        (sup_le (hmPast_le (pref i.1)) hm)) hlog2.le
    have hpre : condPartitionEntropySigmaBase2 μ (P.preimage (T (e i).1))
        ((mPast K ⊔ m).comap (T (e i).1)) = condPartitionEntropySigmaBase2 μ P (mPast K ⊔ m) := by
      let _ : MeasurableSpace X := m₀
      rw [condPartitionEntropySigmaBase2_def, condPartitionEntropySigmaBase2_def]
      congr 1
      exact MeasurePreserving.condPartitionEntropySigma_preimage (hmp (e i).1) hP
        (sup_le (hmPast_le K) hm)
    dsimp only [L, mPast0, mP] at hpre hK_le ⊢
    simp only [condPartitionEntropySigmaBase2_def] at hpre hK_le ⊢
    linarith
  have h_bdry (i : Fin N) :
      condPartitionEntropySigmaBase2 μ (P.preimage (T (e i).1)) (mPast (pref i.1) ⊔ m) ≤
        Real.logb 2 P.parts.card := by
    have h1 := condPartitionEntropySigmaBase2_finpartitionVAddJoin_le_card_mul_logb
      (μ := μ) (sup_le (hmPast_le (pref i.1)) hm) hT_meas {(e i).1} hP
    simpa using h1
  have hbdry_card : ((Finset.univ \ I_int).card : ℝ) ≤
      ∑ b ∈ K, (((F n).filter fun a ↦ a + b ∉ F n).card : ℝ) := by
    have hmap : (Finset.univ \ I_int).image (fun i : Fin N ↦ (e i).1) ⊆
        K.biUnion fun b ↦ (F n).filter fun a ↦ a + b ∉ F n := by
      intro a ha
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
      have hnot : ¬∀ b ∈ K, (e i).1 + b ∈ F n := by
        have hi' : i ∉ I_int := (mem_sdiff.mp hi).2
        simpa [I_int] using hi'
      push Not at hnot
      obtain ⟨b, hb, hnotmem⟩ := hnot
      exact mem_biUnion.mpr ⟨b, hb, mem_filter.mpr ⟨(e i).2, hnotmem⟩⟩
    have hinj : Set.InjOn (fun i : Fin N ↦ (e i).1) ↑(Finset.univ \ I_int) := fun i _ j _ h ↦
      e.injective (Subtype.ext h)
    have h1 : (Finset.univ \ I_int).card ≤
        (K.biUnion fun b ↦ (F n).filter fun a ↦ a + b ∉ F n).card := by
      rw [← card_image_of_injOn hinj]; exact card_le_card hmap
    exact_mod_cast h1.trans card_biUnion_le
  have hlog_nn : 0 ≤ Real.logb 2 P.parts.card := by
    have huniv : (Set.univ : Set X) ≠ ⊥ := fun h ↦
      one_ne_zero ((measure_univ (μ := μ)).symm.trans (by rw [h, Set.bot_eq_empty, measure_empty]))
    exact Real.logb_nonneg one_lt_two (by exact_mod_cast (P.parts_nonempty huniv).card_pos)
  have hsum_split : condPartitionEntropySigmaBase2 μ (finpartitionVAddJoin T (F n) P) m ≤
      ((F n).card : ℝ) * (L + ε / 2) +
        ((Finset.univ \ I_int).card : ℝ) * Real.logb 2 P.parts.card := by
    rw [condPartitionEntropySigmaBase2_finpartitionVAddJoin_eq_sum_orderIso hm hP (F n)]
    have hsplit_sum :
        (∑ i : Fin N, condPartitionEntropySigmaBase2 μ (P.preimage (T (e i).1))
          (mPast (pref i.1) ⊔ m)) =
        (∑ i ∈ I_int, condPartitionEntropySigmaBase2 μ (P.preimage (T (e i).1))
          (mPast (pref i.1) ⊔ m)) +
        (∑ i ∈ Finset.univ \ I_int, condPartitionEntropySigmaBase2 μ (P.preimage (T (e i).1))
          (mPast (pref i.1) ⊔ m)) :=
      (sum_sdiff (subset_univ I_int)).symm.trans (add_comm _ _)
    have h1 : ∑ i ∈ I_int, condPartitionEntropySigmaBase2 μ (P.preimage (T (e i).1))
        (mPast (pref i.1) ⊔ m) ≤ (I_int.card : ℝ) * (L + ε / 2) := by
      refine (sum_le_sum h_int).trans_eq ?_
      rw [sum_const, nsmul_eq_mul]
    have h2 : ∑ i ∈ Finset.univ \ I_int, condPartitionEntropySigmaBase2 μ (P.preimage (T (e i).1))
        (mPast (pref i.1) ⊔ m) ≤ ((Finset.univ \ I_int).card : ℝ) * Real.logb 2 P.parts.card := by
      refine (sum_le_sum fun i _ ↦ h_bdry i).trans_eq ?_
      rw [sum_const, nsmul_eq_mul]
    have hI_le : (I_int.card : ℝ) ≤ (F n).card := by
      exact_mod_cast (card_le_univ I_int).trans_eq (Fintype.card_fin N)
    have hL_nn : 0 ≤ L + ε / 2 :=
      add_nonneg (condPartitionEntropySigmaBase2_nonneg _ _ _) (by linarith)
    have h1' : (I_int.card : ℝ) * (L + ε / 2) ≤ ((F n).card : ℝ) * (L + ε / 2) :=
      mul_le_mul_of_nonneg_right hI_le hL_nn
    dsimp only [e] at hsplit_sum h1 h2
    linarith
  have hN₀_n := hN₀ n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (sum_nonneg fun _ _ ↦
    div_nonneg (Nat.cast_nonneg _) hFn_pos.le) hlog_nn)] at hN₀_n
  calc condPartitionEntropySigmaBase2 μ (finpartitionVAddJoin T (F n) P) m / (F n).card
      ≤ (((F n).card : ℝ) * (L + ε / 2) +
          ((Finset.univ \ I_int).card : ℝ) * Real.logb 2 P.parts.card) / (F n).card :=
        div_le_div_of_nonneg_right hsum_split hFn_pos.le
    _ = L + ε / 2 + (((Finset.univ \ I_int).card : ℝ) / (F n).card) *
          Real.logb 2 P.parts.card := by
        rw [add_div, mul_div_cancel_left₀ _ hFn_pos.ne', div_mul_eq_mul_div]
    _ ≤ L + ε / 2 + (∑ b ∈ K, (((F n).filter fun a ↦ a + b ∉ F n).card : ℝ) / (F n).card) *
          Real.logb 2 P.parts.card := by
        gcongr; rw [← sum_div]; exact div_le_div_of_nonneg_right hbdry_card hFn_pos.le
    _ < L + ε := by linarith

/-- **Single-site conditional entropy formula for ordered countable abelian group actions**:
along any Følner sequence `F`, `H_{μ,2}(P^{F_n} | m) / |F_n|` converges to
`H_{μ,2}(P | (⨆ b < 0, (b +ᵥ ·)⁻¹ σ(P)) ⊔ m)`. -/
theorem tendsto_condPartitionEntropySigmaBase2_div_of_linearOrder
    [AddCommGroup G] [LinearOrder G] [AddLeftStrictMono G] [Countable G]
    [IsProbabilityMeasure μ] [AddAction G X] [MeasurableConstVAdd G X]
    [VAddInvariantMeasure G X μ]
    (hm : m ≤ m₀) (hm_inv : ∀ a : G, m.comap (fun x : X ↦ a +ᵥ x) = m)
    {P : Finpartition (Set.univ : Set X)} (hP : ∀ A ∈ P.parts, MeasurableSet[m₀] A)
    {F : ℕ → Finset G} (hF_ne : ∀ n, (F n).Nonempty)
    (hF_folner : ∀ b : G, Tendsto (fun n ↦ (((F n).filter (fun a ↦ a + b ∉ F n)).card : ℝ) /
      (F n).card) Filter.atTop (𝓝 0)) :
    Tendsto (fun n ↦ condPartitionEntropySigmaBase2 μ
        (finpartitionVAddJoin (fun a x ↦ a +ᵥ x) (F n) P) m / (F n).card)
      Filter.atTop (𝓝 (condPartitionEntropySigmaBase2 μ P
        ((⨆ b < (0 : G), MeasurableSpace.comap (fun x : X ↦ b +ᵥ x)
          (MeasurableSpace.generateFrom (P.parts : Set (Set X)))) ⊔ m))) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    (condPartitionEntropySigmaBase2_div_lt_past_add_of_linearOrder (μ := μ)
      hm hm_inv hP hF_ne hF_folner hε)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have hlow := condPartitionEntropySigmaBase2_past_le_div_of_linearOrder (μ := μ)
    hm hm_inv hP (hF_ne n)
  have hup := hN₀ n hn
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlow)]
  linarith

/-- **Single-site conditional entropy formula for ordered countable abelian group actions**
(`condDynamicalPartitionEntropyBase2` equality). -/
theorem condDynamicalPartitionEntropyBase2_eq_of_linearOrder
    [AddCommGroup G] [LinearOrder G] [AddLeftStrictMono G] [Countable G]
    [IsProbabilityMeasure μ] [AddAction G X] [MeasurableConstVAdd G X]
    [VAddInvariantMeasure G X μ]
    (hm : m ≤ m₀) (hm_inv : ∀ a : G, m.comap (fun x : X ↦ a +ᵥ x) = m)
    {P : Finpartition (Set.univ : Set X)} (hP : ∀ A ∈ P.parts, MeasurableSet[m₀] A)
    {F : ℕ → Finset G} (hF_ne : ∀ n, (F n).Nonempty)
    (hF_folner : ∀ b : G, Tendsto (fun n ↦ (((F n).filter (fun a ↦ a + b ∉ F n)).card : ℝ) /
      (F n).card) Filter.atTop (𝓝 0)) :
    condDynamicalPartitionEntropyBase2 μ (fun a x ↦ a +ᵥ x) F P m =
      condPartitionEntropySigmaBase2 μ P
        ((⨆ b < (0 : G), MeasurableSpace.comap (fun x : X ↦ b +ᵥ x)
          (MeasurableSpace.generateFrom (P.parts : Set (Set X)))) ⊔ m) :=
  (tendsto_condPartitionEntropySigmaBase2_div_of_linearOrder
    hm hm_inv hP hF_ne hF_folner).limsup_eq

/-- Unconditional single-site past-conditioning formula for ordered countable abelian group
actions. -/
theorem dynamicalPartitionEntropyBase2_eq_of_linearOrder
    [AddCommGroup G] [LinearOrder G] [AddLeftStrictMono G] [Countable G]
    [IsProbabilityMeasure μ] [AddAction G X] [MeasurableConstVAdd G X]
    [VAddInvariantMeasure G X μ]
    {P : Finpartition (Set.univ : Set X)} (hP : ∀ A ∈ P.parts, MeasurableSet[m₀] A)
    {F : ℕ → Finset G} (hF_ne : ∀ n, (F n).Nonempty)
    (hF_folner : ∀ b : G, Tendsto (fun n ↦ (((F n).filter (fun a ↦ a + b ∉ F n)).card : ℝ) /
      (F n).card) Filter.atTop (𝓝 0)) :
    dynamicalPartitionEntropyBase2 μ (fun a x ↦ a +ᵥ x) F P =
      condPartitionEntropySigmaBase2 μ P
        (⨆ b < (0 : G), MeasurableSpace.comap (fun x : X ↦ b +ᵥ x)
          (MeasurableSpace.generateFrom (P.parts : Set (Set X)))) := by
  simpa [dynamicalPartitionEntropyBase2_def] using
    condDynamicalPartitionEntropyBase2_eq_of_linearOrder (μ := μ) bot_le
      (fun _ ↦ MeasurableSpace.comap_bot) hP hF_ne hF_folner

end LinearOrderFormula

end MeasureTheory
