/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.ActionEntropyJoin

import TauCeti.MeasureTheory.MeasurableSpace.Finpartition

/-!
# Sublattice Blocking and Block Mean-Entropy Rigidity

Sublattice blocking identity, finite-block conditional entropy additivity, and stationary block
mean-entropy rigidity with joint family conditional independence for actions of a countable
discrete abelian group `G`:
- `MeasureTheory.condDynamicalEntropyBase2_mul_card_eq_subgroup`: when a finite tile
  `Q : Finset G` tiles `G` over a subgroup `Λ` (`Λ × Q ≃ G`),
  `|Q| · h_{μ,2}(T_G | m) = h_{μ,2}(T_Λ, P^Q | m)` for any generating partition `P`.
- `MeasureTheory.condPartitionEntropySigmaBase2_finpartitionVAddJoin_eq_card_mul_iff`: for a
  `Λ`-invariant probability measure `μ` and finite window `S : Finset Λ`,
  `H_{μ,2}((P_Q)^S | m) = |S| · H_{μ,2}(P_Q | m)` if and only if the shifted partition
  indicators `1_{A_c}` (`c ∈ S`) factor multiplicatively under conditional expectation given `m`.
- `MeasureTheory.condDynamicalPartitionEntropyBase2_le_single_and_eq_iff`: for a `Λ`-invariant
  probability measure `μ` and monotone `d`-dimensional self-tiling sequence `V : ℕ → Finset Λ`,
  `h_{μ,2}(T_Λ, P_Q | m) ≤ H_{μ,2}(P_Q | m)` with equality if and only if
  `H_{μ,2}((P_Q)^{V_k} | m) = |V_k| · H_{μ,2}(P_Q | m)` for every `k : ℕ`.
- `MeasureTheory.condDynamicalPartitionEntropyBase2_eq_single_iff_iCondIndepFun` and
  `MeasureTheory.condDynamicalPartitionEntropyBase2_eq_single_iff_iCondIndepFun_vadd`: on a
  standard Borel probability space, when translates of `V k` exhaust finite subsets of `Λ`,
  equality `h_{μ,2}(T_Λ, P_Q | m) = H_{μ,2}(P_Q | m)` holds if and only if the entire
  `Λ`-indexed family of shifted block partitions (or observables generating `P_Q`) is
  conditionally independent (`ProbabilityTheory.iCondIndepFun`) given `m`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main results

- `MeasureTheory.condDynamicalEntropyBase2_mul_card_eq_subgroup`
- `MeasureTheory.condPartitionEntropySigmaBase2_finpartitionVAddJoin_eq_card_mul_iff`
- `MeasureTheory.condDynamicalPartitionEntropyBase2_le_single_and_eq_iff`
- `MeasureTheory.condIndepFun_of_condDynamicalPartitionEntropyBase2_eq_single`
- `MeasureTheory.condDynamicalPartitionEntropyBase2_eq_single_iff_iCondIndepFun`
- `MeasureTheory.condDynamicalPartitionEntropyBase2_eq_single_iff_iCondIndepFun_vadd`

## References

* D. S. Ornstein and B. Weiss, *Entropy and isomorphism theorems for actions of amenable groups*,
  J. Anal. Math. 48 (1987), 1-141.
* P. Walters, *An Introduction to Ergodic Theory* (1982), Graduate Texts in Mathematics 79,
  Springer-Verlag, Chapter 4, ISBN 0-387-90599-5.

## Tags

ergodic theory, Kolmogorov-Sinai entropy, sublattice blocking, conditional independence,
Følner sequence
-/

public section

open Filter Finset Function
open scoped ENNReal MeasureTheory Topology

namespace MeasureTheory

section SublatticeBlockingAndRigidity

variable {G X : Type*} {m m₀ : MeasurableSpace X} {μ : Measure[m₀] X}

/-- **Sublattice blocking identity**: if `Q : Finset G` tiles `G` over a subgroup `Λ` (`Λ × Q ≃ G`
via `(c, q) ↦ c + q`), `E n := (C n ×ˢ Q).image (fun p ↦ p.1.1 + p.2)` is Følner in `G`, and
`P` generates `m₀` under `G`, then `|Q| · h_{μ,2}(T_G | m) = h_{μ,2}(T_Λ, P^Q | m)`. -/
theorem condDynamicalEntropyBase2_mul_card_eq_subgroup [AddCommGroup G] [DecidableEq G]
    [IsProbabilityMeasure μ] [AddAction G X] [VAddInvariantMeasure G X μ]
    (hm : m ≤ m₀) (hm_inv : ∀ a : G, m.comap (fun x : X ↦ a +ᵥ x) = m)
    (Λ : AddSubgroup G) (Q : Finset G)
    (hQ_tile : Function.Bijective (fun p : Λ × Q ↦ p.1.1 + p.2.1))
    (C : ℕ → Finset Λ)
    (hE_ne : ∀ n, ((C n ×ˢ Q).image (fun p : Λ × G ↦ p.1.1 + p.2)).Nonempty)
    (hE_folner : ∀ b : G, Tendsto (fun n ↦
      (((((C n ×ˢ Q).image (fun p : Λ × G ↦ p.1.1 + p.2)).image (· + b)) \
        ((C n ×ˢ Q).image (fun p : Λ × G ↦ p.1.1 + p.2))).card : ℝ) /
      ((C n ×ˢ Q).image (fun p : Λ × G ↦ p.1.1 + p.2)).card) Filter.atTop (𝓝 0))
    {P : Finpartition (Set.univ : Set X)} (hP : ∀ A ∈ P.parts, MeasurableSet[m₀] A)
    (hP_gen : ⨆ a : G, MeasurableSpace.comap (fun x : X ↦ a +ᵥ x)
      (MeasurableSpace.generateFrom (P.parts : Set (Set X))) = m₀) :
    (Q.card : ℝ) * condDynamicalEntropyBase2 μ (fun a x ↦ a +ᵥ x)
        (fun n ↦ (C n ×ˢ Q).image (fun p : Λ × G ↦ p.1.1 + p.2)) m =
      condDynamicalPartitionEntropyBase2 μ (fun (c : Λ) (x : X) ↦ c.1 +ᵥ x) C
        (finpartitionVAddJoin (fun a x ↦ a +ᵥ x) Q P) m := by
  let T : G → X → X := fun a x ↦ a +ᵥ x
  let E : ℕ → Finset G := fun n ↦ (C n ×ˢ Q).image (fun p : Λ × G ↦ p.1.1 + p.2)
  have hT_add : ∀ a b : G, T a ∘ T b = T (a + b) := fun a b ↦ funext fun x ↦ (add_vadd a b x).symm
  have hT_meas : ∀ a : G, Measurable[m₀, m₀] (T a) := measurable_vadd_of_generateFrom hP_gen
  -- Step 1: Identify dynamical entropy with the dynamical partition entropy of generator `P`.
  have hgen_eq :
      condDynamicalEntropyBase2 μ T E m = condDynamicalPartitionEntropyBase2 μ T E P m := by
    have hbdd := bddAbove_condDynamicalPartitionEntropyBase2_of_generates (μ := μ)
      hm hm_inv hE_ne hE_folner hP hP_gen
    refine le_antisymm ?_ (le_csSup hbdd ⟨P, hP, rfl⟩)
    refine csSup_le ⟨condDynamicalPartitionEntropyBase2 μ T E P m, ⟨P, hP, rfl⟩⟩ ?_
    rintro _ ⟨R, hR, rfl⟩
    exact condDynamicalPartitionEntropyBase2_le_of_generates hm hm_inv hE_ne hE_folner hP hP_gen hR
  rw [hgen_eq]
  -- Step 2: Relate `E n` cardinalities and `P^{E n}` joins to `C n` and `P^Q`.
  have hQ_ne : Q.Nonempty := by
    obtain ⟨p, _⟩ := hQ_tile.2 0
    exact ⟨p.2.1, p.2.2⟩
  have hQ_pos : (0 : ℝ) < Q.card := Nat.cast_pos.mpr hQ_ne.card_pos
  have hE_card (n : ℕ) : (E n).card = (C n).card * Q.card := by
    dsimp only [E]
    have hinj : Set.InjOn (fun p : Λ × G ↦ p.1.1 + p.2) ↑(C n ×ˢ Q) := by
      intro p₁ hp₁ p₂ hp₂ h12
      simp only [mem_coe, mem_product] at hp₁ hp₂
      have hsub := hQ_tile.1 (a₁ := (p₁.1, ⟨p₁.2, hp₁.2⟩)) (a₂ := (p₂.1, ⟨p₂.2, hp₂.2⟩)) h12
      exact Prod.ext (Prod.mk.inj hsub).1 (congrArg Subtype.val (Prod.mk.inj hsub).2)
    rw [card_image_of_injOn hinj, card_product]
  have hjoin_eq (n : ℕ) :
      finpartitionVAddJoin T (E n) P =
        finpartitionVAddJoin (fun (c : Λ) (x : X) ↦ c.1 +ᵥ x) (C n)
          (finpartitionVAddJoin T Q P) :=
    finpartitionVAddJoin_image_add hT_add (C n) Subtype.val Q P
  have h_n (n : ℕ) :
      (Q.card : ℝ) * (condPartitionEntropySigmaBase2 μ (finpartitionVAddJoin T (E n) P) m /
        (E n).card) =
        condPartitionEntropySigmaBase2 μ
          (finpartitionVAddJoin (fun (c : Λ) (x : X) ↦ c.1 +ᵥ x) (C n)
            (finpartitionVAddJoin T Q P)) m / (C n).card := by
    rw [hjoin_eq n, hE_card n, Nat.cast_mul]
    field_simp [hQ_pos.ne']
  -- Step 3: Pull `|Q|` inside the `limsup`.
  rw [condDynamicalPartitionEntropyBase2_def, condDynamicalPartitionEntropyBase2_def,
    ← limsup_const_mul_of_nonneg hQ_pos.le
      (isBoundedUnder_ge_condPartitionEntropySigmaBase2_div μ T E P m)
      (isBoundedUnder_le_condPartitionEntropySigmaBase2_div hm hT_meas E hP)]
  exact Filter.limsup_congr (Eventually.of_forall h_n)

private lemma condPartitionEntropySigmaBase2_inf_le_add [IsProbabilityMeasure μ]
    (hm : m ≤ m₀) {P₁ P₂ : Finpartition (Set.univ : Set X)}
    (hP₁ : ∀ A ∈ P₁.parts, MeasurableSet[m₀] A)
    (hP₂ : ∀ A ∈ P₂.parts, MeasurableSet[m₀] A) :
    condPartitionEntropySigmaBase2 μ (P₁ ⊓ P₂) m ≤
      condPartitionEntropySigmaBase2 μ P₁ m + condPartitionEntropySigmaBase2 μ P₂ m := by
  rw [condPartitionEntropySigmaBase2_def, condPartitionEntropySigmaBase2_def,
    condPartitionEntropySigmaBase2_def, ← add_div]
  exact div_le_div_of_nonneg_right (condPartitionEntropySigma_inf_le_add hm hP₁ hP₂)
    (Real.log_pos one_lt_two).le

private lemma condPartitionEntropySigmaBase2_preimage_vadd
    {Λ : Type*} [AddCommGroup Λ] [IsProbabilityMeasure μ]
    [AddAction Λ X] [MeasurableConstVAdd Λ X] [VAddInvariantMeasure Λ X μ]
    (hm : m ≤ m₀) (hm_inv : ∀ c : Λ, m.comap (fun x : X ↦ c +ᵥ x) = m)
    {P_Q : Finpartition (Set.univ : Set X)} (hPQ : ∀ A ∈ P_Q.parts, MeasurableSet[m₀] A)
    (c : Λ) :
    condPartitionEntropySigmaBase2 μ (P_Q.preimage (fun x : X ↦ c +ᵥ x)) m =
      condPartitionEntropySigmaBase2 μ P_Q m := by
  have h1 := (measurePreserving_vadd c μ).condPartitionEntropySigma_preimage hPQ hm
  rw [hm_inv c] at h1
  rw [condPartitionEntropySigmaBase2_def, condPartitionEntropySigmaBase2_def]
  exact congrArg (· / Real.log 2) h1

private lemma condPartitionEntropySigmaBase2_finpartitionVAddJoin_le_card_mul
    {Λ : Type*} [AddCommGroup Λ] [IsProbabilityMeasure μ]
    [AddAction Λ X] [MeasurableConstVAdd Λ X] [VAddInvariantMeasure Λ X μ]
    (hm : m ≤ m₀) (hm_inv : ∀ c : Λ, m.comap (fun x : X ↦ c +ᵥ x) = m)
    {P_Q : Finpartition (Set.univ : Set X)} (hPQ : ∀ A ∈ P_Q.parts, MeasurableSet[m₀] A)
    (W : Finset Λ) :
    condPartitionEntropySigmaBase2 μ
        (finpartitionVAddJoin (fun (c : Λ) (x : X) ↦ c +ᵥ x) W P_Q) m ≤
      (W.card : ℝ) * condPartitionEntropySigmaBase2 μ P_Q m := by
  classical
  induction W using Finset.induction_on with
  | empty =>
    rw [finpartitionVAddJoin_empty, condPartitionEntropySigmaBase2_def,
      condPartitionEntropySigma_top_finpartition]; simp
  | @insert c W hc ih =>
    rw [finpartitionVAddJoin_insert, card_insert_of_notMem hc, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul]
    have hsub := condPartitionEntropySigmaBase2_inf_le_add (μ := μ) hm
      (fun _ hA ↦ @Finpartition.measurableSet_of_mem_preimage X X m₀ m₀ P_Q hPQ
        (fun x : X ↦ c +ᵥ x) (measurable_const_vadd c) _ hA)
      (measurableSet_of_mem_finpartitionVAddJoin (fun a ↦ measurable_const_vadd a) hPQ
        (F := W) (P := P_Q))
    have hc_eq := condPartitionEntropySigmaBase2_preimage_vadd (μ := μ) hm hm_inv hPQ c
    linarith

private lemma condPartitionEntropySigmaBase2_finpartitionVAddJoin_eq_card_mul_of_subset
    {Λ : Type*} [AddCommGroup Λ] [IsProbabilityMeasure μ]
    [AddAction Λ X] [MeasurableConstVAdd Λ X] [VAddInvariantMeasure Λ X μ]
    (hm : m ≤ m₀) (hm_inv : ∀ c : Λ, m.comap (fun x : X ↦ c +ᵥ x) = m)
    {P_Q : Finpartition (Set.univ : Set X)} (hPQ : ∀ A ∈ P_Q.parts, MeasurableSet[m₀] A)
    {S W : Finset Λ} (hSW : S ⊆ W)
    (hW : condPartitionEntropySigmaBase2 μ
        (finpartitionVAddJoin (fun (c : Λ) (x : X) ↦ c +ᵥ x) W P_Q) m =
      (W.card : ℝ) * condPartitionEntropySigmaBase2 μ P_Q m) :
    condPartitionEntropySigmaBase2 μ
        (finpartitionVAddJoin (fun (c : Λ) (x : X) ↦ c +ᵥ x) S P_Q) m =
      (S.card : ℝ) * condPartitionEntropySigmaBase2 μ P_Q m := by
  classical
  let act : Λ → X → X := fun c x ↦ c +ᵥ x
  have hact_meas : ∀ c : Λ, Measurable[m₀, m₀] (act c) := fun c ↦ measurable_const_vadd c
  have hS_le := condPartitionEntropySigmaBase2_finpartitionVAddJoin_le_card_mul
    (Λ := Λ) (μ := μ) hm hm_inv hPQ S
  have hWS_le := condPartitionEntropySigmaBase2_finpartitionVAddJoin_le_card_mul
    (Λ := Λ) (μ := μ) hm hm_inv hPQ (W \ S)
  have hunion_le : condPartitionEntropySigmaBase2 μ (finpartitionVAddJoin act W P_Q) m ≤
      condPartitionEntropySigmaBase2 μ (finpartitionVAddJoin act S P_Q) m +
        condPartitionEntropySigmaBase2 μ (finpartitionVAddJoin act (W \ S) P_Q) m := by
    conv_lhs => rw [(Finset.union_sdiff_of_subset hSW).symm, finpartitionVAddJoin_union]
    exact condPartitionEntropySigmaBase2_inf_le_add hm
      (measurableSet_of_mem_finpartitionVAddJoin hact_meas hPQ)
      (measurableSet_of_mem_finpartitionVAddJoin hact_meas hPQ)
  have hcard_sum : (W.card : ℝ) = (S.card : ℝ) + ((W \ S).card : ℝ) := by
    rw [card_sdiff_of_subset hSW, Nat.cast_sub (card_le_card hSW), add_sub_cancel]
  rw [hcard_sum, add_mul] at hW
  linarith

private lemma mem_parts_finpartitionVAddJoin_or_eq_empty {Λ : Type*} [Nonempty X]
    (T : Λ → X → X) (P : Finpartition (Set.univ : Set X)) (S : Finset Λ)
    {A : Λ → Set X} (hA : ∀ c ∈ S, A c ∈ (P.preimage (T c)).parts) :
    (⋂ c ∈ S, A c) = ∅ ∨ (⋂ c ∈ S, A c) ∈ (finpartitionVAddJoin T S P).parts := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    right
    rw [show (⋂ c ∈ (∅ : Finset Λ), A c) = Set.univ from by simp, finpartitionVAddJoin_empty]
    obtain ⟨x₀⟩ := ‹Nonempty X›
    have hsup : (⋃ B ∈ (⊤ : Finpartition (Set.univ : Set X)).parts, B) = Set.univ := by simp
    obtain ⟨B, hB, _⟩ := Set.mem_iUnion₂.mp (hsup.symm ▸ Set.mem_univ x₀)
    rwa [Finset.mem_singleton.mp (Finpartition.parts_top_subset Set.univ hB)] at hB
  | @insert c₀ S _ ih =>
    rw [show (⋂ c ∈ insert c₀ S, A c) = A c₀ ∩ ⋂ c ∈ S, A c from by ext; simp]
    by_cases hemp : A c₀ ∩ (⋂ c ∈ S, A c) = ∅
    · exact Or.inl hemp
    · right
      have hS_ne : (⋂ c ∈ S, A c) ≠ ∅ := fun h0 ↦ hemp (by rw [h0, Set.inter_empty])
      have hS_mem : (⋂ c ∈ S, A c) ∈ (finpartitionVAddJoin T S P).parts :=
        (ih fun c hc ↦ hA c (mem_insert_of_mem hc)).resolve_left hS_ne
      rw [finpartitionVAddJoin_insert, Finpartition.parts_inf, Finset.mem_erase, Finset.mem_image]
      exact ⟨hemp, (A c₀, ⋂ c ∈ S, A c),
        Finset.mem_product.mpr ⟨hA c₀ (mem_insert_self c₀ S), hS_mem⟩, rfl⟩

private lemma exists_parts_eq_biInter_of_mem_finpartitionVAddJoin {Λ : Type*}
    (T : Λ → X → X) (P : Finpartition (Set.univ : Set X)) (S : Finset Λ)
    {B : Set X} (hB : B ∈ (finpartitionVAddJoin T S P).parts) :
    ∃ A : Λ → Set X, (∀ c ∈ S, A c ∈ (P.preimage (T c)).parts) ∧ B = ⋂ c ∈ S, A c := by
  classical
  induction S using Finset.induction_on generalizing B with
  | empty =>
    rw [finpartitionVAddJoin_empty] at hB
    exact ⟨fun _ ↦ Set.univ, fun _ h ↦ absurd h (notMem_empty _),
      (Finset.mem_singleton.mp (Finpartition.parts_top_subset Set.univ hB)).trans (by simp)⟩
  | @insert c₀ S hc₀ ih =>
    rw [finpartitionVAddJoin_insert, Finpartition.parts_inf, Finset.mem_erase,
      Finset.mem_image] at hB
    obtain ⟨_, ⟨D₀, D_S⟩, hprod, rfl⟩ := hB
    obtain ⟨hD₀, hDS⟩ := Finset.mem_product.mp hprod
    obtain ⟨A', hA', hDS_eq⟩ := ih hDS
    dsimp only at hD₀ hDS_eq ⊢
    subst hDS_eq
    refine ⟨Function.update A' c₀ D₀, fun c hc ↦ ?_, ?_⟩
    · rcases mem_insert.mp hc with rfl | hcS
      · rw [Function.update_self]; exact hD₀
      · rw [Function.update_of_ne (ne_of_mem_of_not_mem hcS hc₀)]
        exact hA' c hcS
    · ext x
      simp only [Set.mem_inter_iff, Set.mem_iInter, mem_insert]
      refine ⟨fun ⟨hx0, hxS⟩ c hc ↦ ?_, fun h ↦ ⟨?_, fun c hcS ↦ ?_⟩⟩
      · rcases hc with rfl | hcS
        · simpa using hx0
        · simpa [Function.update_of_ne (ne_of_mem_of_not_mem hcS hc₀)] using hxS c hcS
      · simpa using h c₀ (Or.inl rfl)
      · simpa [Function.update_of_ne (ne_of_mem_of_not_mem hcS hc₀)] using h c (Or.inr hcS)

private lemma sum_parts_inter_indicator_eq (Q : Finpartition (Set.univ : Set X)) (E : Set X) :
    ∑ B ∈ Q.parts, (B ∩ E).indicator (fun _ ↦ (1 : ℝ)) = E.indicator (fun _ ↦ (1 : ℝ)) := by
  classical
  ext x
  rw [Finset.sum_apply]
  let p := Q.indexedPartition.index x
  have hxp : x ∈ p.1 := Q.indexedPartition.mem_iff_index_eq.mpr rfl
  have hsingle : ∑ B ∈ Q.parts, (B ∩ E).indicator (fun _ ↦ (1 : ℝ)) x =
      (p.1 ∩ E).indicator (fun _ ↦ (1 : ℝ)) x :=
    Finset.sum_eq_single p.1
      (fun B hB hne ↦ Set.indicator_of_notMem (fun (hxBE : x ∈ B ∩ E) ↦
        Set.disjoint_left.mp (Q.disjoint p.2 hB hne.symm) hxp hxBE.1) _)
      (fun hnot ↦ absurd p.2 hnot)
  rw [hsingle]
  by_cases hxE : x ∈ E <;> simp [hxp, hxE]

/-- **Finite-block entropy additivity and joint indicator factorization**: for a `Λ`-invariant
probability measure `μ`, `Λ`-invariant sub-σ-algebra `m ≤ m₀`, finite `m₀`-measurable partition
`P_Q`, and finite window `S : Finset Λ`, `H_{μ,2}((P_Q)^S | m) = |S| · H_{μ,2}(P_Q | m)` if and
only if the shifted partition indicators factor multiplicatively under `μ[· | m]`. -/
theorem condPartitionEntropySigmaBase2_finpartitionVAddJoin_eq_card_mul_iff
    {Λ : Type*} [AddCommGroup Λ] [IsProbabilityMeasure μ]
    [AddAction Λ X] [MeasurableConstVAdd Λ X] [VAddInvariantMeasure Λ X μ]
    (hm : m ≤ m₀) (hm_inv : ∀ c : Λ, m.comap (fun x : X ↦ c +ᵥ x) = m)
    {P_Q : Finpartition (Set.univ : Set X)} (hPQ : ∀ A ∈ P_Q.parts, MeasurableSet[m₀] A)
    (S : Finset Λ) :
    condPartitionEntropySigmaBase2 μ
        (finpartitionVAddJoin (fun (c : Λ) (x : X) ↦ c +ᵥ x) S P_Q) m =
      (S.card : ℝ) * condPartitionEntropySigmaBase2 μ P_Q m ↔
      ∀ A : Λ → Set X, (∀ c ∈ S, A c ∈ (P_Q.preimage (fun x : X ↦ c +ᵥ x)).parts) →
        μ[(⋂ c ∈ S, A c).indicator (fun _ ↦ (1 : ℝ)) | m] =ᵐ[μ]
          ∏ c ∈ S, μ[(A c).indicator (fun _ ↦ (1 : ℝ)) | m] := by
  classical
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let act : Λ → X → X := fun c x ↦ c +ᵥ x
  have hneX : Nonempty X := nonempty_of_isProbabilityMeasure μ
  induction S using Finset.induction_on with
  | empty =>
    rw [finpartitionVAddJoin_empty, condPartitionEntropySigmaBase2_def,
      condPartitionEntropySigma_top_finpartition, card_empty]
    simp only [zero_div, CharP.cast_eq_zero, zero_mul, prod_empty, true_iff]
    intro A _
    rw [show (⋂ c ∈ (∅ : Finset Λ), A c) = Set.univ from by simp,
      Set.indicator_univ, condExp_const hm (1 : ℝ)]
    exact Eventually.of_forall fun _ ↦ rfl
  | @insert c₀ S hc₀ ih =>
    let P₀ := P_Q.preimage (act c₀)
    let P_S := finpartitionVAddJoin act S P_Q
    have hP₀ : ∀ B ∈ P₀.parts, MeasurableSet[m₀] B := fun _ hB ↦
      @Finpartition.measurableSet_of_mem_preimage X X m₀ m₀ P_Q hPQ (act c₀)
        (measurable_const_vadd c₀) _ hB
    have hPS : ∀ B ∈ P_S.parts, MeasurableSet[m₀] B :=
      measurableSet_of_mem_finpartitionVAddJoin (fun c ↦ measurable_const_vadd c) hPQ
    have hc₀_eq : condPartitionEntropySigmaBase2 μ P₀ m =
        condPartitionEntropySigmaBase2 μ P_Q m :=
      condPartitionEntropySigmaBase2_preimage_vadd hm hm_inv hPQ c₀
    have hsub_add : condPartitionEntropySigmaBase2 μ (P₀ ⊓ P_S) m ≤
        condPartitionEntropySigmaBase2 μ P₀ m + condPartitionEntropySigmaBase2 μ P_S m :=
      condPartitionEntropySigmaBase2_inf_le_add (μ := μ) hm hP₀ hPS
    have hS_le : condPartitionEntropySigmaBase2 μ P_S m ≤
        (S.card : ℝ) * condPartitionEntropySigmaBase2 μ P_Q m :=
      condPartitionEntropySigmaBase2_finpartitionVAddJoin_le_card_mul hm hm_inv hPQ S
    have hsplit_eq :
        condPartitionEntropySigmaBase2 μ (finpartitionVAddJoin act (insert c₀ S) P_Q) m =
          ((insert c₀ S).card : ℝ) * condPartitionEntropySigmaBase2 μ P_Q m ↔
        condPartitionEntropySigma μ (P₀ ⊓ P_S) m =
          condPartitionEntropySigma μ P₀ m + condPartitionEntropySigma μ P_S m ∧
        condPartitionEntropySigmaBase2 μ P_S m =
          (S.card : ℝ) * condPartitionEntropySigmaBase2 μ P_Q m := by
      rw [finpartitionVAddJoin_insert, card_insert_of_notMem hc₀, Nat.cast_add, Nat.cast_one,
        add_mul, one_mul]
      change condPartitionEntropySigmaBase2 μ (P₀ ⊓ P_S) m = _ ↔ _
      constructor
      · intro heq
        have h1 : condPartitionEntropySigmaBase2 μ (P₀ ⊓ P_S) m =
            condPartitionEntropySigmaBase2 μ P₀ m + condPartitionEntropySigmaBase2 μ P_S m := by
          linarith
        have h2 : condPartitionEntropySigmaBase2 μ P_S m =
            (S.card : ℝ) * condPartitionEntropySigmaBase2 μ P_Q m := by linarith
        rw [condPartitionEntropySigmaBase2_def, condPartitionEntropySigmaBase2_def,
          condPartitionEntropySigmaBase2_def, ← add_div] at h1
        exact ⟨(div_left_inj₀ hlog2.ne').mp h1, h2⟩
      · rintro ⟨h1, h2⟩
        have h1' : condPartitionEntropySigmaBase2 μ (P₀ ⊓ P_S) m =
            condPartitionEntropySigmaBase2 μ P₀ m + condPartitionEntropySigmaBase2 μ P_S m := by
          rw [condPartitionEntropySigmaBase2_def, condPartitionEntropySigmaBase2_def,
            condPartitionEntropySigmaBase2_def, ← add_div, h1]
        linarith
    refine (hsplit_eq.trans ((condPartitionEntropySigma_inf_eq_add_iff hm hP₀ hPS).and ih)).trans
      ⟨?_, ?_⟩
    · rintro ⟨h_inf, h_S⟩ A hA
      rw [show (⋂ c ∈ insert c₀ S, A c) = A c₀ ∩ ⋂ c ∈ S, A c from by ext; simp,
        prod_insert hc₀]
      have hA_S : ∀ c ∈ S, A c ∈ (P_Q.preimage (act c)).parts :=
        fun c hc ↦ hA c (mem_insert_of_mem hc)
      have hA₀ : A c₀ ∈ P₀.parts := hA c₀ (mem_insert_self c₀ S)
      rcases mem_parts_finpartitionVAddJoin_or_eq_empty act P_Q S hA_S with hemp | hmem
      · have h_zero_S := h_S A hA_S
        rw [hemp, Set.indicator_empty, show (fun _ : X ↦ (0 : ℝ)) = 0 from rfl,
          condExp_zero] at h_zero_S
        rw [hemp, Set.inter_empty, Set.indicator_empty, show (fun _ : X ↦ (0 : ℝ)) = 0 from rfl,
          condExp_zero]
        filter_upwards [h_zero_S] with ω hS0
        have hprod0 : (∏ c ∈ S, μ[(A c).indicator (fun _ ↦ (1 : ℝ)) | m] ω) = 0 := by
          simpa [Finset.prod_apply] using hS0.symm
        simp [Finset.prod_apply, hprod0]
      · filter_upwards [h_inf (A c₀) hA₀ _ hmem, h_S A hA_S] with ω h1 h2
        simp only [Pi.mul_apply, Finset.prod_apply] at h1 h2 ⊢
        rw [h1, h2]
    · intro h_ins
      have h_upd (B₀ : Set X) (hB₀ : B₀ ∈ P₀.parts) (A : Λ → Set X)
          (hA : ∀ c ∈ S, A c ∈ (P_Q.preimage (act c)).parts) :
          μ[(B₀ ∩ ⋂ c ∈ S, A c).indicator (fun _ ↦ (1 : ℝ)) | m] =ᵐ[μ]
            μ[B₀.indicator (fun _ ↦ (1 : ℝ)) | m] *
              ∏ c ∈ S, μ[(A c).indicator (fun _ ↦ (1 : ℝ)) | m] := by
        let A' := Function.update A c₀ B₀
        have hA' : ∀ c ∈ insert c₀ S, A' c ∈ (P_Q.preimage (act c)).parts := by
          intro c hc
          rcases mem_insert.mp hc with rfl | hcS
          · dsimp only [A']; rw [Function.update_self]; exact hB₀
          · dsimp only [A']
            rw [Function.update_of_ne (ne_of_mem_of_not_mem hcS hc₀)]
            exact hA c hcS
        have hins' := h_ins A' hA'
        have hinter_eq : (⋂ c ∈ insert c₀ S, A' c) = B₀ ∩ ⋂ c ∈ S, A c := by
          ext x
          simp only [A', Set.mem_iInter, mem_insert, Set.mem_inter_iff]
          refine ⟨fun h ↦ ⟨?_, fun c hcS ↦ ?_⟩, fun ⟨hx0, hxS⟩ c hc ↦ ?_⟩
          · simpa using h c₀ (Or.inl rfl)
          · simpa [Function.update_of_ne (ne_of_mem_of_not_mem hcS hc₀)] using h c (Or.inr hcS)
          · rcases hc with rfl | hcS
            · simpa using hx0
            · simpa [Function.update_of_ne (ne_of_mem_of_not_mem hcS hc₀)] using hxS c hcS
        have hprod_eq : (∏ c ∈ insert c₀ S, μ[(A' c).indicator (fun _ ↦ (1 : ℝ)) | m]) =
            μ[B₀.indicator (fun _ ↦ (1 : ℝ)) | m] *
              ∏ c ∈ S, μ[(A c).indicator (fun _ ↦ (1 : ℝ)) | m] := by
          rw [prod_insert hc₀]
          dsimp only [A']
          rw [Function.update_self]
          congr 1
          exact prod_congr rfl fun c hc ↦ by
            rw [Function.update_of_ne (ne_of_mem_of_not_mem hc hc₀)]
        rwa [hinter_eq, hprod_eq] at hins'
      have h_S : ∀ A : Λ → Set X, (∀ c ∈ S, A c ∈ (P_Q.preimage (act c)).parts) →
          μ[(⋂ c ∈ S, A c).indicator (fun _ ↦ (1 : ℝ)) | m] =ᵐ[μ]
            ∏ c ∈ S, μ[(A c).indicator (fun _ ↦ (1 : ℝ)) | m] := by
        intro A hA
        let E : Set X := ⋂ c ∈ S, A c
        have hE_meas : MeasurableSet[m₀] E := by
          let _ : MeasurableSpace X := m₀
          exact S.measurableSet_biInter fun c hc ↦
            @Finpartition.measurableSet_of_mem_preimage X X m₀ m₀ P_Q hPQ (act c)
              (measurable_const_vadd c) _ (hA c hc)
        have hB₀_all : ∀ᵐ ω ∂μ, ∀ B₀ ∈ (P₀.parts : Set (Set X)),
            μ[(B₀ ∩ E).indicator (fun _ ↦ (1 : ℝ)) | m] ω =
              μ[B₀.indicator (fun _ ↦ (1 : ℝ)) | m] ω *
                (∏ c ∈ S, μ[(A c).indicator (fun _ ↦ (1 : ℝ)) | m] ω) := by
          rw [ae_ball_iff P₀.parts.countable_toSet]
          intro B₀ hB₀
          exact (h_upd B₀ hB₀ A hA).mono fun ω hω ↦ by simpa [Finset.prod_apply] using hω
        have hsum_BE : μ[E.indicator (fun _ ↦ (1 : ℝ)) | m] =ᵐ[μ]
            ∑ B₀ ∈ P₀.parts, μ[(B₀ ∩ E).indicator (fun _ ↦ (1 : ℝ)) | m] := by
          rw [← sum_parts_inter_indicator_eq P₀ E]
          exact condExp_finsetSum (fun B₀ hB₀ ↦
            (integrable_const (1 : ℝ)).indicator (@MeasurableSet.inter X m₀ _ _ (hP₀ B₀ hB₀)
              hE_meas)) m
        have hsum_B0 : (∑ B₀ ∈ P₀.parts, μ[B₀.indicator (fun _ ↦ (1 : ℝ)) | m]) =ᵐ[μ]
            (fun _ ↦ (1 : ℝ)) := by
          have h1 : ∑ B₀ ∈ P₀.parts, B₀.indicator (fun _ ↦ (1 : ℝ)) = fun _ ↦ (1 : ℝ) := by
            simpa using sum_parts_inter_indicator_eq P₀ Set.univ
          have hce := condExp_finsetSum (μ := μ) (s := P₀.parts)
            (fun B₀ hB₀ ↦ (integrable_const (1 : ℝ)).indicator (hP₀ B₀ hB₀)) m
          rw [h1, condExp_const hm (1 : ℝ)] at hce
          exact hce.symm
        filter_upwards [hsum_BE, hsum_B0, hB₀_all] with ω hBE hB0 hall
        simp only [Finset.sum_apply, Finset.prod_apply] at hBE hB0 ⊢
        rw [hBE, sum_congr rfl fun B₀ hB₀ ↦ hall B₀ hB₀, ← sum_mul, hB0, one_mul]
      refine ⟨fun B₀ hB₀ B_S hBS ↦ ?_, h_S⟩
      obtain ⟨A, hA, rfl⟩ := exists_parts_eq_biInter_of_mem_finpartitionVAddJoin act P_Q S hBS
      filter_upwards [h_upd B₀ hB₀ A hA, h_S A hA] with ω h1 h2
      simp only [Pi.mul_apply, Finset.prod_apply] at h1 h2 ⊢
      rw [h1, ← h2]

private lemma measurableSet_of_mem_finpartitionVAddJoin_inf
    {Λ : Type*} [Add Λ] [DecidableEq Λ] (act : Λ → X → X)
    (hact_meas : ∀ c : Λ, Measurable[m₀, m₀] (act c))
    {P_Q : Finpartition (Set.univ : Set X)} (hPQ : ∀ A ∈ P_Q.parts, MeasurableSet[m₀] A)
    (W U : Finset Λ) :
    ∀ B ∈ (U.inf fun u ↦ finpartitionVAddJoin act (W.image (· + u)) P_Q).parts,
      MeasurableSet[m₀] B := by
  classical
  induction U using Finset.induction_on with
  | empty =>
    intro _ hB
    rw [Finset.inf_empty] at hB
    exact (mem_singleton.mp (Finpartition.parts_top_subset Set.univ hB)) ▸
      @MeasurableSet.univ X m₀
  | @insert u U _ ihU =>
    intro B hB
    rw [Finset.inf_insert, Finpartition.parts_inf, Finset.mem_erase, Finset.mem_image] at hB
    obtain ⟨_, ⟨A₁, A₂⟩, hA12, rfl⟩ := hB
    obtain ⟨hA₁, hA₂⟩ := Finset.mem_product.mp hA12
    exact @MeasurableSet.inter X m₀ _ _
      (measurableSet_of_mem_finpartitionVAddJoin hact_meas hPQ A₁ hA₁)
      (ihU A₂ hA₂)

private lemma condPartitionEntropySigmaBase2_inf_finpartitionVAddJoin_image_le
    {Λ : Type*} [AddCommGroup Λ] [DecidableEq Λ] [IsProbabilityMeasure μ]
    [AddAction Λ X] [MeasurableConstVAdd Λ X] [VAddInvariantMeasure Λ X μ]
    (hm : m ≤ m₀) (hm_inv : ∀ c : Λ, m.comap (fun x : X ↦ c +ᵥ x) = m)
    {P_Q : Finpartition (Set.univ : Set X)} (hPQ : ∀ A ∈ P_Q.parts, MeasurableSet[m₀] A)
    (W S : Finset Λ) :
    condPartitionEntropySigmaBase2 μ
        (S.inf fun t ↦ finpartitionVAddJoin (fun (c : Λ) (x : X) ↦ c +ᵥ x) (W.image (· + t)) P_Q)
        m ≤
      (S.card : ℝ) *
        condPartitionEntropySigmaBase2 μ
          (finpartitionVAddJoin (fun (c : Λ) (x : X) ↦ c +ᵥ x) W P_Q) m := by
  classical
  let act : Λ → X → X := fun c x ↦ c +ᵥ x
  have hact_add : ∀ a b : Λ, act a ∘ act b = act (a + b) := fun a b ↦
    funext fun x ↦ (add_vadd a b x).symm
  have hact_meas : ∀ c : Λ, Measurable[m₀, m₀] (act c) := fun c ↦ measurable_const_vadd c
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.inf_empty, condPartitionEntropySigmaBase2_def,
      condPartitionEntropySigma_top_finpartition]; simp
  | @insert t S ht ih =>
    rw [Finset.inf_insert, card_insert_of_notMem ht, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul]
    have hsub := condPartitionEntropySigmaBase2_inf_le_add (μ := μ) hm
      (measurableSet_of_mem_finpartitionVAddJoin hact_meas hPQ
        (F := W.image (· + t)) (P := P_Q))
      (measurableSet_of_mem_finpartitionVAddJoin_inf act hact_meas hPQ W S)
    have ht_eq := condPartitionEntropySigmaBase2_finpartitionVAddJoin_image_add_right
      hm hact_add hact_meas W hPQ t (measurePreserving_vadd t μ) (hm_inv t)
    linarith

/-- **Stationary block mean-entropy rigidity**: for a `Λ`-invariant probability measure `μ`,
`Λ`-invariant `m ≤ m₀`, finite measurable partition `P_Q`, and monotone `d`-dimensional self-tiling
sequence `V : ℕ → Finset Λ`, `h_{μ,2}(T_Λ, P_Q | m) ≤ H_{μ,2}(P_Q | m)` with equality if and only
if `H_{μ,2}((P_Q)^{V_k} | m) = |V_k| · H_{μ,2}(P_Q | m)` for every `k : ℕ`. -/
theorem condDynamicalPartitionEntropyBase2_le_single_and_eq_iff
    {Λ : Type*} [AddCommGroup Λ] [DecidableEq Λ] [IsProbabilityMeasure μ]
    [AddAction Λ X] [MeasurableConstVAdd Λ X] [VAddInvariantMeasure Λ X μ]
    (hm : m ≤ m₀) (hm_inv : ∀ c : Λ, m.comap (fun x : X ↦ c +ᵥ x) = m)
    {P_Q : Finpartition (Set.univ : Set X)} (hPQ : ∀ A ∈ P_Q.parts, MeasurableSet[m₀] A)
    {V : ℕ → Finset Λ} (hV_ne : ∀ k, (V k).Nonempty) (hV_mono : Monotone V)
    {d : ℕ}
    (hV_tile : ∀ (r : ℕ) (k : ℕ), 1 ≤ r → ∃ (T : Finset Λ),
      T.card = r ^ d ∧ (T : Set Λ).PairwiseDisjoint (fun t ↦ ((V k).image (· + t) : Set Λ)) ∧
      T.biUnion (fun t ↦ (V k).image (· + t)) = V (r * (k + 1) - 1)) :
    condDynamicalPartitionEntropyBase2 μ (fun (c : Λ) (x : X) ↦ c +ᵥ x) V P_Q m ≤
        condPartitionEntropySigmaBase2 μ P_Q m ∧
      (condDynamicalPartitionEntropyBase2 μ (fun (c : Λ) (x : X) ↦ c +ᵥ x) V P_Q m =
          condPartitionEntropySigmaBase2 μ P_Q m ↔
        ∀ k : ℕ, condPartitionEntropySigmaBase2 μ
          (finpartitionVAddJoin (fun (c : Λ) (x : X) ↦ c +ᵥ x) (V k) P_Q) m =
          ((V k).card : ℝ) * condPartitionEntropySigmaBase2 μ P_Q m) := by
  let act : Λ → X → X := fun c x ↦ c +ᵥ x
  have hact_meas : ∀ c : Λ, Measurable[m₀, m₀] (act c) := fun c ↦ measurable_const_vadd c
  -- Step 1: Establish the subadditivity upper bound `h_{μ,2}(T_Λ, P_Q | m) ≤ H_{μ,2}(P_Q | m)`.
  have h_le : condDynamicalPartitionEntropyBase2 μ act V P_Q m ≤
      condPartitionEntropySigmaBase2 μ P_Q m := by
    rw [condDynamicalPartitionEntropyBase2_def]
    refine Filter.limsup_le_of_le
      (isBoundedUnder_ge_condPartitionEntropySigmaBase2_div μ act V P_Q m).isCoboundedUnder_le
      (Eventually.of_forall fun k ↦ ?_)
    have hk_pos : (0 : ℝ) < (V k).card := Nat.cast_pos.mpr (hV_ne k).card_pos
    exact (div_le_div_of_nonneg_right
      (condPartitionEntropySigmaBase2_finpartitionVAddJoin_le_card_mul hm hm_inv hPQ (V k))
      hk_pos.le).trans_eq (mul_div_cancel_left₀ _ hk_pos.ne')
  refine ⟨h_le, ⟨?_, ?_⟩⟩
  · -- Step 2: Forward direction — strict deficit at scale `k` persists along all `n ≥ k`.
    intro heq k
    refine le_antisymm
      (condPartitionEntropySigmaBase2_finpartitionVAddJoin_le_card_mul hm hm_inv hPQ (V k)) ?_
    by_contra! hlt
    have hk_pos : (0 : ℝ) < (V k).card := Nat.cast_pos.mpr (hV_ne k).card_pos
    let δ : ℝ := condPartitionEntropySigmaBase2 μ P_Q m -
      condPartitionEntropySigmaBase2 μ (finpartitionVAddJoin act (V k) P_Q) m / (V k).card
    have hδ_pos : 0 < δ := by
      dsimp only [δ]; rw [sub_pos, div_lt_iff₀ hk_pos]; linarith
    have h_tile_bound : ∀ r : ℕ, 1 ≤ r →
        condPartitionEntropySigmaBase2 μ (finpartitionVAddJoin act (V (r * (k + 1) - 1)) P_Q) m ≤
          ((r ^ d : ℕ) : ℝ) *
            condPartitionEntropySigmaBase2 μ (finpartitionVAddJoin act (V k) P_Q) m := by
      intro r hr
      obtain ⟨T, hT_card, _, hT_union⟩ := hV_tile r k hr
      rw [← hT_union, finpartitionVAddJoin_biUnion]
      exact (condPartitionEntropySigmaBase2_inf_finpartitionVAddJoin_image_le
        hm hm_inv hPQ (V k) T).trans_eq (by rw [hT_card])
    have h_tile_card : ∀ r : ℕ, 1 ≤ r → (V (r * (k + 1) - 1)).card = r ^ d * (V k).card := by
      intro r hr
      obtain ⟨T, hT_card, hT_disj, hT_union⟩ := hV_tile r k hr
      rw [← hT_union, card_biUnion (fun _ h₁ _ h₂ hne ↦ Finset.disjoint_coe.mp
        (hT_disj h₁ h₂ hne)),
        sum_congr rfl fun t _ ↦ card_image_of_injective _ (add_left_injective t),
        sum_const, hT_card, smul_eq_mul]
    have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
    have h_ev : ∀ᶠ n in Filter.atTop,
        condPartitionEntropySigmaBase2 μ (finpartitionVAddJoin act (V n) P_Q) m / (V n).card ≤
          condPartitionEntropySigmaBase2 μ P_Q m - δ / (2 : ℝ) ^ d := by
      refine Filter.eventually_atTop.mpr ⟨k, fun n hn ↦ ?_⟩
      let r := (n + 1) / (k + 1)
      have hr : 1 ≤ r := Nat.div_pos (by omega) (Nat.succ_pos k)
      let mr := r * (k + 1) - 1
      let mr1 := (r + 1) * (k + 1) - 1
      have hmr_le : mr ≤ n := by
        have h1 := Nat.div_mul_le_self (n + 1) (k + 1)
        dsimp only [mr, r]; omega
      have hn_le : n ≤ mr1 := by
        have h1 : n + 1 < (k + 1) * (r + 1) := Nat.lt_mul_div_succ (n + 1) (Nat.succ_pos k)
        have h2 : (k + 1) * (r + 1) = (r + 1) * (k + 1) := Nat.mul_comm _ _
        dsimp only [mr1]; omega
      have hsub_mr : V mr ⊆ V n := hV_mono hmr_le
      have hsub_mr1 : V n ⊆ V mr1 := hV_mono hn_le
      have hVn_pos : (0 : ℝ) < (V n).card := Nat.cast_pos.mpr (hV_ne n).card_pos
      have hVn_le_Cmr : ((V n).card : ℝ) ≤ (2 : ℝ) ^ d * ((V mr).card : ℝ) := by
        have h1 : (V n).card ≤ (V mr1).card := card_le_card hsub_mr1
        have hc1 : (V mr1).card = (r + 1) ^ d * (V k).card := h_tile_card (r + 1) (by omega)
        have hc2 : (V mr).card = r ^ d * (V k).card := h_tile_card r hr
        have hpow : (r + 1) ^ d ≤ 2 ^ d * r ^ d := by
          rw [← Nat.mul_pow]
          exact Nat.pow_le_pow_left (by omega) d
        have hnat : (V n).card ≤ 2 ^ d * (V mr).card := by
          calc (V n).card ≤ (V mr1).card := h1
            _ = (r + 1) ^ d * (V k).card := hc1
            _ ≤ (2 ^ d * r ^ d) * (V k).card := Nat.mul_le_mul_right _ hpow
            _ = 2 ^ d * (V mr).card := by rw [hc2, mul_assoc]
        exact_mod_cast hnat
      have hunion : V n = V mr ∪ (V n \ V mr) := (Finset.union_sdiff_of_subset hsub_mr).symm
      have hsplit : condPartitionEntropySigmaBase2 μ (finpartitionVAddJoin act (V n) P_Q) m ≤
          condPartitionEntropySigmaBase2 μ (finpartitionVAddJoin act (V mr) P_Q) m +
            ((V n \ V mr).card : ℝ) * condPartitionEntropySigmaBase2 μ P_Q m := by
        have hsub := condPartitionEntropySigmaBase2_inf_le_add (μ := μ) hm
          (measurableSet_of_mem_finpartitionVAddJoin hact_meas hPQ (F := V mr) (P := P_Q))
          (measurableSet_of_mem_finpartitionVAddJoin hact_meas hPQ (F := V n \ V mr) (P := P_Q))
        rw [← finpartitionVAddJoin_union, ← hunion] at hsub
        have hbd := condPartitionEntropySigmaBase2_finpartitionVAddJoin_le_card_mul
          (Λ := Λ) (μ := μ) hm hm_inv hPQ (V n \ V mr)
        linarith
      have hmr_bd : condPartitionEntropySigmaBase2 μ (finpartitionVAddJoin act (V mr) P_Q) m ≤
          ((V mr).card : ℝ) * (condPartitionEntropySigmaBase2 μ P_Q m - δ) := by
        refine (h_tile_bound r hr).trans_eq ?_
        rw [h_tile_card r hr, Nat.cast_mul, mul_assoc]
        congr 1
        dsimp only [δ]
        rw [sub_sub_cancel, mul_div_cancel₀ _ hk_pos.ne']
      have hsdiff_card : ((V n \ V mr).card : ℝ) = ((V n).card : ℝ) - ((V mr).card : ℝ) := by
        rw [card_sdiff_of_subset hsub_mr, Nat.cast_sub (card_le_card hsub_mr)]
      have h_delta_mul : ((V n).card : ℝ) * (δ / (2 : ℝ) ^ d) ≤ ((V mr).card : ℝ) * δ := by
        rw [mul_div_assoc', div_le_iff₀ h2d_pos]
        calc ((V n).card : ℝ) * δ ≤ ((2 : ℝ) ^ d * ((V mr).card : ℝ)) * δ :=
              mul_le_mul_of_nonneg_right hVn_le_Cmr hδ_pos.le
          _ = ((V mr).card : ℝ) * δ * (2 : ℝ) ^ d := by ring
      have h_num : condPartitionEntropySigmaBase2 μ (finpartitionVAddJoin act (V n) P_Q) m ≤
          ((V n).card : ℝ) * (condPartitionEntropySigmaBase2 μ P_Q m - δ / (2 : ℝ) ^ d) := by
        linarith [hsplit, hmr_bd,
          show ((V n \ V mr).card : ℝ) * condPartitionEntropySigmaBase2 μ P_Q m =
            ((V n).card : ℝ) * condPartitionEntropySigmaBase2 μ P_Q m -
            ((V mr).card : ℝ) * condPartitionEntropySigmaBase2 μ P_Q m by
            rw [hsdiff_card, sub_mul],
          show ((V mr).card : ℝ) * (condPartitionEntropySigmaBase2 μ P_Q m - δ) =
            ((V mr).card : ℝ) * condPartitionEntropySigmaBase2 μ P_Q m -
            ((V mr).card : ℝ) * δ by ring,
          show ((V n).card : ℝ) * (condPartitionEntropySigmaBase2 μ P_Q m - δ / (2 : ℝ) ^ d) =
            ((V n).card : ℝ) * condPartitionEntropySigmaBase2 μ P_Q m -
            ((V n).card : ℝ) * (δ / (2 : ℝ) ^ d) by ring]
      exact (div_le_div_of_nonneg_right h_num hVn_pos.le).trans_eq
        (mul_div_cancel_left₀ _ hVn_pos.ne')
    have hlim_lt := Filter.limsup_le_of_le
      (isBoundedUnder_ge_condPartitionEntropySigmaBase2_div μ act V P_Q m).isCoboundedUnder_le h_ev
    rw [← condDynamicalPartitionEntropyBase2_def] at hlim_lt
    have hdiv_pos : 0 < δ / (2 : ℝ) ^ d := div_pos hδ_pos h2d_pos
    linarith
  · -- Step 3: Converse — exact additivity at every scale makes the sequence constant.
    intro hall
    have h_eq_n (n : ℕ) :
        condPartitionEntropySigmaBase2 μ (finpartitionVAddJoin act (V n) P_Q) m / (V n).card =
          condPartitionEntropySigmaBase2 μ P_Q m := by
      have hn_pos : (0 : ℝ) < (V n).card := Nat.cast_pos.mpr (hV_ne n).card_pos
      rw [hall n, mul_div_cancel_left₀ _ hn_pos.ne']
    have h_fn_eq : (fun n : ℕ ↦
        condPartitionEntropySigmaBase2 μ (finpartitionVAddJoin act (V n) P_Q) m / (V n).card) =
        fun _ : ℕ ↦ condPartitionEntropySigmaBase2 μ P_Q m := funext h_eq_n
    rw [condDynamicalPartitionEntropyBase2_def, h_fn_eq]
    exact Filter.limsup_const _

/-- **Pairwise conditional independence across stationary blocks**: when
`h_{μ,2}(T_Λ, P_Q | m) = H_{μ,2}(P_Q | m)` on a standard Borel probability space, the shifted
partitions `P_Q.preimage (c₁ +ᵥ ·)` and `P_Q.preimage (c₂ +ᵥ ·)` are conditionally independent
given `m` for every pair of distinct sites `c₁ ≠ c₂` in `V k`. -/
theorem condIndepFun_of_condDynamicalPartitionEntropyBase2_eq_single
    {Λ : Type*} [AddCommGroup Λ] [DecidableEq Λ]
    {m : MeasurableSpace X} [m₀ : MeasurableSpace X] [StandardBorelSpace X]
    {μ : Measure[m₀] X} [IsProbabilityMeasure μ]
    [AddAction Λ X] [MeasurableConstVAdd Λ X] [VAddInvariantMeasure Λ X μ]
    (hm : m ≤ m₀) (hm_inv : ∀ c : Λ, m.comap (fun x : X ↦ c +ᵥ x) = m)
    {P_Q : Finpartition (Set.univ : Set X)} (hPQ : ∀ A ∈ P_Q.parts, MeasurableSet[m₀] A)
    {V : ℕ → Finset Λ} (hV_ne : ∀ k, (V k).Nonempty) (hV_mono : Monotone V)
    {d : ℕ}
    (hV_tile : ∀ (r : ℕ) (k : ℕ), 1 ≤ r → ∃ (T : Finset Λ),
      T.card = r ^ d ∧ (T : Set Λ).PairwiseDisjoint (fun t ↦ ((V k).image (· + t) : Set Λ)) ∧
      T.biUnion (fun t ↦ (V k).image (· + t)) = V (r * (k + 1) - 1))
    (heq : condDynamicalPartitionEntropyBase2 μ (fun (c : Λ) (x : X) ↦ c +ᵥ x) V P_Q m =
      condPartitionEntropySigmaBase2 μ P_Q m)
    (k : ℕ) {c₁ c₂ : Λ} (hc₁ : c₁ ∈ V k) (hc₂ : c₂ ∈ V k) (hne : c₁ ≠ c₂) :
    let _ : MeasurableSpace (P_Q.preimage (fun x : X ↦ c₁ +ᵥ x)).parts := ⊤
    let _ : MeasurableSpace (P_Q.preimage (fun x : X ↦ c₂ +ᵥ x)).parts := ⊤
    ProbabilityTheory.CondIndepFun m hm
      (P_Q.preimage (fun x : X ↦ c₁ +ᵥ x)).indexedPartition.index
      (P_Q.preimage (fun x : X ↦ c₂ +ᵥ x)).indexedPartition.index μ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let act : Λ → X → X := fun c x ↦ c +ᵥ x
  have hact_meas : ∀ c : Λ, Measurable[m₀, m₀] (act c) := fun c ↦ measurable_const_vadd c
  have hVk : condPartitionEntropySigmaBase2 μ (finpartitionVAddJoin act (V k) P_Q) m =
      ((V k).card : ℝ) * condPartitionEntropySigmaBase2 μ P_Q m :=
    (condDynamicalPartitionEntropyBase2_le_single_and_eq_iff
      hm hm_inv hPQ hV_ne hV_mono hV_tile).2.mp heq k
  have hpair_sub : ({c₁, c₂} : Finset Λ) ⊆ V k := insert_subset hc₁ (singleton_subset_iff.mpr hc₂)
  have hpair_eq := condPartitionEntropySigmaBase2_finpartitionVAddJoin_eq_card_mul_of_subset
    hm hm_inv hPQ hpair_sub hVk
  rw [card_pair hne, Nat.cast_ofNat] at hpair_eq
  have hjoin2 : finpartitionVAddJoin act {c₁, c₂} P_Q =
      P_Q.preimage (act c₁) ⊓ P_Q.preimage (act c₂) := by
    rw [finpartitionVAddJoin_insert, finpartitionVAddJoin_singleton]
  have hent_eq : condPartitionEntropySigma μ (P_Q.preimage (act c₁) ⊓ P_Q.preimage (act c₂)) m =
      condPartitionEntropySigma μ (P_Q.preimage (act c₁)) m +
        condPartitionEntropySigma μ (P_Q.preimage (act c₂)) m := by
    rw [← hjoin2]
    have h1 : condPartitionEntropySigmaBase2 μ (finpartitionVAddJoin act {c₁, c₂} P_Q) m =
        condPartitionEntropySigmaBase2 μ (P_Q.preimage (act c₁)) m +
          condPartitionEntropySigmaBase2 μ (P_Q.preimage (act c₂)) m := by
      rw [hpair_eq, condPartitionEntropySigmaBase2_preimage_vadd hm hm_inv hPQ c₁,
        condPartitionEntropySigmaBase2_preimage_vadd hm hm_inv hPQ c₂]; ring
    rw [condPartitionEntropySigmaBase2_def, condPartitionEntropySigmaBase2_def,
      condPartitionEntropySigmaBase2_def, ← add_div] at h1
    exact (div_left_inj₀ hlog2.ne').mp h1
  exact (condPartitionEntropySigma_inf_eq_add_iff_condIndepFun hm
    (fun _ hA ↦ @Finpartition.measurableSet_of_mem_preimage X X m₀ m₀ P_Q hPQ (act c₁)
      (hact_meas c₁) _ hA)
    (fun _ hA ↦ @Finpartition.measurableSet_of_mem_preimage X X m₀ m₀ P_Q hPQ (act c₂)
      (hact_meas c₂) _ hA)).mp hent_eq

private lemma indicator_preimage_indexedPartition_eq_sum
    (Q : Finpartition (Set.univ : Set X)) (s : Set Q.parts) :
    (Q.indexedPartition.index ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) =
      (by classical exact
        ∑ A ∈ Finset.univ.filter (fun A : Q.parts ↦ A ∈ s),
          A.1.indicator (fun _ ↦ (1 : ℝ))) := by
  classical
  ext ω; rw [Finset.sum_apply, Set.indicator_apply]
  by_cases hω : Q.indexedPartition.index ω ∈ s
  · have hmem : Q.indexedPartition.index ω ∈
        Finset.univ.filter (fun A : Q.parts ↦ A ∈ s) := mem_filter.mpr ⟨mem_univ _, hω⟩
    have hself : ω ∈ (Q.indexedPartition.index ω).1 := Q.indexedPartition.mem_iff_index_eq.mpr rfl
    simp only [Set.mem_preimage, hω, ↓reduceIte]
    calc (1 : ℝ) = (Q.indexedPartition.index ω).1.indicator (fun _ ↦ (1 : ℝ)) ω :=
          (Set.indicator_of_mem hself (fun _ ↦ (1 : ℝ))).symm
      _ = ∑ A ∈ Finset.univ.filter (fun A : Q.parts ↦ A ∈ s),
            A.1.indicator (fun _ ↦ (1 : ℝ)) ω := by
          symm
          refine Finset.sum_eq_single (Q.indexedPartition.index ω) (fun A _ hAne ↦ ?_)
            (fun h' ↦ absurd hmem h')
          exact Set.indicator_of_notMem (Set.disjoint_left.mp
            (Q.disjoint (Q.indexedPartition.index ω).2 A.2 (fun h ↦ hAne (Subtype.ext h.symm)))
            hself) _
  · simp only [Set.mem_preimage, hω, ↓reduceIte]
    refine (sum_eq_zero fun A hA ↦ Set.indicator_of_notMem (fun hωA ↦ hω ?_) _).symm
    simpa [Q.indexedPartition.mem_iff_index_eq.mp hωA] using (mem_filter.mp hA).2

/-- **Joint family conditional independence equivalence**: on a standard Borel probability space,
when translates of `V k` exhaust all finite subsets of `Λ`, block mean-entropy rigidity
`h_{μ,2}(T_Λ, P_Q | m) = H_{μ,2}(P_Q | m)` holds if and only if the entire `Λ`-indexed family of
shifted block-partition index maps is conditionally independent given `m`. -/
theorem condDynamicalPartitionEntropyBase2_eq_single_iff_iCondIndepFun
    {Λ : Type*} [AddCommGroup Λ] [DecidableEq Λ]
    {m : MeasurableSpace X} [m₀ : MeasurableSpace X] [StandardBorelSpace X]
    {μ : Measure[m₀] X} [IsProbabilityMeasure μ]
    [AddAction Λ X] [MeasurableConstVAdd Λ X] [VAddInvariantMeasure Λ X μ]
    (hm : m ≤ m₀) (hm_inv : ∀ c : Λ, m.comap (fun x : X ↦ c +ᵥ x) = m)
    {P_Q : Finpartition (Set.univ : Set X)} (hPQ : ∀ A ∈ P_Q.parts, MeasurableSet[m₀] A)
    {V : ℕ → Finset Λ} (hV_ne : ∀ k, (V k).Nonempty) (hV_mono : Monotone V)
    {d : ℕ}
    (hV_tile : ∀ (r : ℕ) (k : ℕ), 1 ≤ r → ∃ (T : Finset Λ),
      T.card = r ^ d ∧ (T : Set Λ).PairwiseDisjoint (fun t ↦ ((V k).image (· + t) : Set Λ)) ∧
      T.biUnion (fun t ↦ (V k).image (· + t)) = V (r * (k + 1) - 1))
    (hV_exhaust : ∀ S : Finset Λ, ∃ k : ℕ, ∃ t : Λ, S ⊆ (V k).image (· + t)) :
    condDynamicalPartitionEntropyBase2 μ (fun (c : Λ) (x : X) ↦ c +ᵥ x) V P_Q m =
        condPartitionEntropySigmaBase2 μ P_Q m ↔
      let _ : ∀ c : Λ, MeasurableSpace (P_Q.preimage (fun x : X ↦ c +ᵥ x)).parts := fun _ ↦ ⊤
      ProbabilityTheory.iCondIndepFun m hm
        (fun c : Λ ↦ (P_Q.preimage (fun x : X ↦ c +ᵥ x)).indexedPartition.index) μ := by
  classical
  let act : Λ → X → X := fun c x ↦ c +ᵥ x
  have hact_add : ∀ a b : Λ, act a ∘ act b = act (a + b) := fun a b ↦
    funext fun x ↦ (add_vadd a b x).symm
  have hact_meas : ∀ c : Λ, Measurable[m₀, m₀] (act c) := fun c ↦ measurable_const_vadd c
  let Q : Λ → Finpartition (Set.univ : Set X) := fun c ↦ P_Q.preimage (act c)
  let mQ : ∀ c : Λ, MeasurableSpace (Q c).parts := fun _ ↦ ⊤
  have hQ_meas : ∀ c : Λ, ∀ A ∈ (Q c).parts, MeasurableSet[m₀] A := fun c _ hA ↦
    @Finpartition.measurableSet_of_mem_preimage X X m₀ m₀ P_Q hPQ (act c) (hact_meas c) _ hA
  -- Step 1: Reduce to finite-block additivity across `V k` and product factorization on
  -- `iCondIndepFun`.
  rw [(condDynamicalPartitionEntropyBase2_le_single_and_eq_iff
    hm hm_inv hPQ hV_ne hV_mono hV_tile).2]
  change _ ↔ @ProbabilityTheory.iCondIndepFun X Λ m m₀ _ hm (fun c ↦ (Q c).parts) mQ
    (fun c ↦ (Q c).indexedPartition.index) μ _
  rw [ProbabilityTheory.iCondIndepFun_iff_condExp_inter_preimage_eq_mul mQ
    (fun c ↦ (Q c).indexedPartition.index)
    (fun c ↦ @Finpartition.measurable_indexedPartition_index X m₀ (Q c) (mQ c) (hQ_meas c))]
  constructor
  · -- Step 2: Exhaust finite `S` by a shifted `V k` and expand preimage indicators.
    intro hall S sets _
    obtain ⟨k, t, hS_sub⟩ := hV_exhaust S
    let W := (V k).image (· + t)
    have hW_card : W.card = (V k).card := card_image_of_injective _ (add_left_injective t)
    have hW_ent : condPartitionEntropySigmaBase2 μ (finpartitionVAddJoin act W P_Q) m =
        (W.card : ℝ) * condPartitionEntropySigmaBase2 μ P_Q m := by
      rw [condPartitionEntropySigmaBase2_finpartitionVAddJoin_image_add_right
        hm hact_add hact_meas (V k) hPQ t (measurePreserving_vadd t μ) (hm_inv t), hW_card, hall k]
    have hS_ent := condPartitionEntropySigmaBase2_finpartitionVAddJoin_eq_card_mul_of_subset
      hm hm_inv hPQ hS_sub hW_ent
    have hS_ind := (condPartitionEntropySigmaBase2_finpartitionVAddJoin_eq_card_mul_iff
      hm hm_inv hPQ S).mp hS_ent
    let F : ∀ c : Λ, Finset (Q c).parts := fun c ↦
      Finset.univ.filter (fun p : (Q c).parts ↦ p ∈ sets c)
    let Af : (∀ c ∈ S, (Q c).parts) → Λ → Set X :=
      fun f c ↦ if hc : c ∈ S then (f c hc).1 else Set.univ
    have h_inter_ind :
        (⋂ c ∈ S, (Q c).indexedPartition.index ⁻¹' sets c).indicator (fun _ ↦ (1 : ℝ)) =
          ∑ f ∈ S.pi F, (⋂ c ∈ S, Af f c).indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω
      rw [Finset.sum_apply]
      have h1 : (⋂ c ∈ S, (Q c).indexedPartition.index ⁻¹' sets c).indicator (fun _ ↦ (1 : ℝ)) ω =
          ∏ c ∈ S, ((Q c).indexedPartition.index ⁻¹' sets c).indicator (fun _ ↦ (1 : ℝ)) ω := by
        by_cases hω : ω ∈ ⋂ c ∈ S, (Q c).indexedPartition.index ⁻¹' sets c
        · rw [Set.indicator_of_mem hω, prod_eq_one fun c hc ↦
            Set.indicator_of_mem (Set.mem_iInter₂.mp hω c hc) _]
        · rw [Set.indicator_of_notMem hω]
          rw [Set.mem_iInter₂] at hω; push Not at hω
          obtain ⟨c, hc, hnot⟩ := hω
          exact (prod_eq_zero hc (Set.indicator_of_notMem hnot _)).symm
      rw [h1, prod_congr rfl fun c _ ↦ by
          rw [indicator_preimage_indexedPartition_eq_sum (Q c) (sets c), Finset.sum_apply],
        Finset.prod_sum]
      refine sum_congr rfl fun f _ ↦ ?_
      by_cases hω : ω ∈ ⋂ c ∈ S, Af f c
      · rw [Set.indicator_of_mem hω]
        refine prod_eq_one fun c _ ↦ Set.indicator_of_mem ?_ _
        have hmem := Set.mem_iInter₂.mp hω c.1 c.2
        simpa [Af, c.2] using hmem
      · rw [Set.indicator_of_notMem hω]
        rw [Set.mem_iInter₂] at hω; push Not at hω
        obtain ⟨c, hc, hnot⟩ := hω
        refine prod_eq_zero (mem_attach S ⟨c, hc⟩) (Set.indicator_of_notMem ?_ _)
        simpa [Af, hc] using hnot
    have hce_inter :
        μ[(⋂ c ∈ S, (Q c).indexedPartition.index ⁻¹' sets c).indicator (fun _ ↦ (1 : ℝ)) | m]
          =ᵐ[μ] ∑ f ∈ S.pi F, μ[(⋂ c ∈ S, Af f c).indicator (fun _ ↦ (1 : ℝ)) | m] := by
      rw [h_inter_ind]
      exact condExp_finsetSum (fun f _ ↦ (integrable_const (1 : ℝ)).indicator
        (MeasurableSet.biInter S.countable_toSet fun c hc ↦ by
          have hc' : c ∈ S := Finset.mem_coe.mp hc
          dsimp only [Af]; rw [dite_eq_left hc']; exact hQ_meas c _ (f c hc').2)) m
    have hce_single : ∀ᵐ ω ∂μ, ∀ c ∈ (S : Set Λ),
        μ[((Q c).indexedPartition.index ⁻¹' sets c).indicator (fun _ ↦ (1 : ℝ)) | m] ω =
          ∑ p ∈ F c, μ[p.1.indicator (fun _ ↦ (1 : ℝ)) | m] ω := by
      rw [ae_ball_iff S.countable_toSet]
      intro c _
      have heq := indicator_preimage_indexedPartition_eq_sum (Q c) (sets c)
      rw [heq]
      dsimp only [F]
      exact (condExp_finsetSum (s := Finset.univ.filter (fun p : (Q c).parts ↦ p ∈ sets c))
        (fun p _ ↦ (integrable_const (1 : ℝ)).indicator (hQ_meas c p.1 p.2)) m).mono fun ω hω ↦ by
        simpa [Finset.sum_apply] using hω
    have h_fact_all : ∀ᵐ ω ∂μ, ∀ f ∈ (S.pi F : Set (∀ c ∈ S, (Q c).parts)),
        μ[(⋂ c ∈ S, Af f c).indicator (fun _ ↦ (1 : ℝ)) | m] ω =
          ∏ c ∈ S.attach, μ[(f c.1 c.2).1.indicator (fun _ ↦ (1 : ℝ)) | m] ω := by
      rw [ae_ball_iff (S.pi F).countable_toSet]
      intro f _
      have hf_parts : ∀ c ∈ S, Af f c ∈ (Q c).parts := fun c hc ↦ by
        dsimp only [Af]; rw [dite_eq_left hc]; exact (f c hc).2
      refine (hS_ind (Af f) hf_parts).mono fun ω hω ↦ ?_
      rw [hω, Finset.prod_apply, ← prod_attach S]
      exact prod_congr rfl fun c _ ↦ by dsimp only [Af]; rw [dite_eq_left c.2]
    filter_upwards [hce_inter, hce_single, h_fact_all] with ω hinter hsingle hfact
    simp only [Finset.sum_apply, Finset.prod_apply] at hinter ⊢
    rw [hinter, sum_congr rfl fun f hf ↦ hfact f hf,
      ← Finset.prod_sum S F (fun c p ↦ μ[p.1.indicator (fun _ ↦ (1 : ℝ)) | m] ω)]
    exact prod_congr rfl fun c hc ↦ (hsingle c hc).symm
  · -- Step 3: Converse — specialize joint conditional independence to atom singletons on `V k`.
    intro hCI k
    rw [condPartitionEntropySigmaBase2_finpartitionVAddJoin_eq_card_mul_iff hm hm_inv hPQ (V k)]
    intro A hA
    let sets : ∀ c : Λ, Set (Q c).parts :=
      fun c ↦ if hc : c ∈ V k then {⟨A c, hA c hc⟩} else Set.univ
    have h := hCI (V k) (sets := sets) (fun _ _ ↦ trivial)
    have hpre : ∀ c ∈ V k, (Q c).indexedPartition.index ⁻¹' sets c = A c := by
      intro c hc
      have hs : sets c = {⟨A c, hA c hc⟩} := dite_eq_left hc
      rw [hs]
      ext x
      exact (Q c).indexedPartition.mem_iff_index_eq.symm
    have hinter : (⋂ c ∈ V k, (Q c).indexedPartition.index ⁻¹' sets c) = ⋂ c ∈ V k, A c :=
      Set.iInter₂_congr hpre
    have hprod : (∏ c ∈ V k, μ[((Q c).indexedPartition.index ⁻¹' sets c).indicator
          (fun _ ↦ (1 : ℝ)) | m]) =
        ∏ c ∈ V k, μ[(A c).indicator (fun _ ↦ (1 : ℝ)) | m] :=
      prod_congr rfl fun c hc ↦ by rw [hpre c hc]
    rwa [hinter, hprod] at h

/-- **Joint conditional independence for shifted observables**: on a standard Borel probability
space, if `ξ₀ : X → β` generates the same σ-algebra as `P_Q`, then
`h_{μ,2}(T_Λ, P_Q | m) = H_{μ,2}(P_Q | m)` holds if and only if the shifted observable process
`fun (c : Λ) (x : X) ↦ ξ₀ (c +ᵥ x)` is conditionally independent given `m`. -/
theorem condDynamicalPartitionEntropyBase2_eq_single_iff_iCondIndepFun_vadd
    {Λ β : Type*} [AddCommGroup Λ] [DecidableEq Λ] [mβ : MeasurableSpace β]
    {m : MeasurableSpace X} [m₀ : MeasurableSpace X] [StandardBorelSpace X]
    {μ : Measure[m₀] X} [IsProbabilityMeasure μ]
    [AddAction Λ X] [MeasurableConstVAdd Λ X] [VAddInvariantMeasure Λ X μ]
    (hm : m ≤ m₀) (hm_inv : ∀ c : Λ, m.comap (fun x : X ↦ c +ᵥ x) = m)
    {P_Q : Finpartition (Set.univ : Set X)} (hPQ : ∀ A ∈ P_Q.parts, MeasurableSet[m₀] A)
    {ξ₀ : X → β}
    (hξ₀ : MeasurableSpace.comap ξ₀ mβ = MeasurableSpace.generateFrom (P_Q.parts : Set (Set X)))
    {V : ℕ → Finset Λ} (hV_ne : ∀ k, (V k).Nonempty) (hV_mono : Monotone V)
    {d : ℕ}
    (hV_tile : ∀ (r : ℕ) (k : ℕ), 1 ≤ r → ∃ (T : Finset Λ),
      T.card = r ^ d ∧ (T : Set Λ).PairwiseDisjoint (fun t ↦ ((V k).image (· + t) : Set Λ)) ∧
      T.biUnion (fun t ↦ (V k).image (· + t)) = V (r * (k + 1) - 1))
    (hV_exhaust : ∀ S : Finset Λ, ∃ k : ℕ, ∃ t : Λ, S ⊆ (V k).image (· + t)) :
    condDynamicalPartitionEntropyBase2 μ (fun (c : Λ) (x : X) ↦ c +ᵥ x) V P_Q m =
        condPartitionEntropySigmaBase2 μ P_Q m ↔
      ProbabilityTheory.iCondIndepFun m hm (fun (c : Λ) (x : X) ↦ ξ₀ (c +ᵥ x)) μ := by
  rw [condDynamicalPartitionEntropyBase2_eq_single_iff_iCondIndepFun
    hm hm_inv hPQ hV_ne hV_mono hV_tile hV_exhaust]
  let mQ : ∀ c : Λ, MeasurableSpace (P_Q.preimage (fun x : X ↦ c +ᵥ x)).parts := fun _ ↦ ⊤
  change @ProbabilityTheory.iCondIndepFun X Λ m m₀ _ hm _ mQ
      (fun c ↦ (P_Q.preimage (fun x : X ↦ c +ᵥ x)).indexedPartition.index) μ _ ↔ _
  rw [ProbabilityTheory.iCondIndepFun_iff_iCondIndep m hm mQ _ μ,
    ProbabilityTheory.iCondIndepFun_iff_iCondIndep m hm (fun _ ↦ mβ)
      (fun (c : Λ) (x : X) ↦ ξ₀ (c +ᵥ x)) μ]
  have hsigma : (fun c : Λ ↦ MeasurableSpace.comap
      (P_Q.preimage (fun x : X ↦ c +ᵥ x)).indexedPartition.index (mQ c)) =
      fun c : Λ ↦ MeasurableSpace.comap (fun x : X ↦ ξ₀ (c +ᵥ x)) mβ := by
    ext c : 1
    dsimp only [mQ]
    rw [Finpartition.comap_indexedPartition_index_top, generateFrom_parts_preimage, ← hξ₀,
      MeasurableSpace.comap_comp]
    rfl
  rw [hsigma]

end SublatticeBlockingAndRigidity

end MeasureTheory
