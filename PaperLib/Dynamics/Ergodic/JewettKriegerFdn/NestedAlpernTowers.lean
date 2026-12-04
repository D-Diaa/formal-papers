module

public import PaperLib.Dynamics.Ergodic.JewettKriegerFdn.AlpernTowerCore

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PaperLib.Dynamics.Ergodic.RokhlinAlpern.KalikowTower

/-!
# Inductive Upgrade of Nested Bounded-Return Alpern Towers

This module proves the main inductive nested Alpern tower upgrade theorem
(`exists_next_towerStage`) on top of the bounded-return tower stage and induced base
infrastructure in `PaperLib.Dynamics.Ergodic.JewettKriegerFdn.AlpernTowerCore`.
All results are proved under standard Lean axioms.

## Main results

- `exists_next_towerStage`: upgrades a level-`n` bounded-return tower stage `S` for an ergodic
  aperiodic automorphism `e : X ≃ᵐ X` on a standard Borel probability space `(X, μ)` to a
  level-`(n + 1)` stage `S'` of arbitrarily large minimum height using an independent Alpern
  `(M, M + 1)` multitower on `S.base` and Frobenius coprime good blocks, while maintaining
  uniform column subword frequencies, exact projected column concatenation in `S.columnSet`,
  and modification measure strictly less than `ε`.

## References

- S. Alpern, *Generic properties of measure preserving homeomorphisms*, Lecture Notes in
  Mathematics 729 (1979), 16–27.
- S. Alpern, *Return times and conjugates of an antiperiodic transformation*, Ergodic Theory
  and Dynamical Systems 1 (1981), 135–143.
- W. Krieger, *On unique ergodicity*, Proc. Sixth Berkeley Symp. Math. Statist. Probab., Vol. II
  (1972), 327–346.
- K. E. Petersen, *Ergodic Theory*, Cambridge University Press (1983).
- B. Weiss, *Strictly ergodic models for dynamical systems*, Bull. Amer. Math. Soc. 13 (1985),
  143–147.
-/

public section

namespace PaperLib.Dynamics.Ergodic.JewettKriegerFdn.NestedAlpernTowers

open Filter Function MeasureTheory Set
open scoped Topology ENNReal
open PaperLib.Dynamics.Ergodic.JewettKriegerFdn.RokhlinTowerUniformPartitions
  (itineraryWord wordCylinder subwordFreq)
open PaperLib.Dynamics.Ergodic.JewettKriegerFdn.BlockConcatenation (IsConcatOf)

section InductiveUpgrade

variable {X : Type*} [MeasurableSpace X]

private lemma iterate_symm_iterate_cancel' (e : X ≃ᵐ X) :
    ∀ k : ℕ, ∀ x : X, e.symm^[k] (e^[k] x) = x
  | 0, _ => rfl
  | k + 1, x => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply,
      iterate_symm_iterate_cancel' e k (e x), e.symm_apply_apply]

private lemma iterate_iterate_symm_cancel' (e : X ≃ᵐ X) :
    ∀ k : ℕ, ∀ x : X, e^[k] (e.symm^[k] x) = x :=
  iterate_symm_iterate_cancel' e.symm

private lemma measurable_iterate_equiv' (e : X ≃ᵐ X) : ∀ k : ℕ, Measurable (e^[k])
  | 0 => measurable_id
  | k + 1 => by
    rw [Function.iterate_succ]
    exact (measurable_iterate_equiv' e k).comp e.measurable

private lemma iterate_image_eq_symm_preimage' (e : X ≃ᵐ X) (k : ℕ) (A : Set X) :
    e^[k] '' A = e.symm^[k] ⁻¹' A := by
  ext y
  simp only [mem_image, mem_preimage]
  exact ⟨fun ⟨z, hz, hy⟩ => hy ▸ by rwa [iterate_symm_iterate_cancel'],
    fun hy => ⟨e.symm^[k] y, hy, iterate_iterate_symm_cancel' e k y⟩⟩

private lemma measurableSet_iterate_image' (e : X ≃ᵐ X) (k : ℕ) {A : Set X}
    (hA : MeasurableSet A) : MeasurableSet (e^[k] '' A) := by
  rw [iterate_image_eq_symm_preimage']
  exact (measurable_iterate_equiv' e.symm k) hA

private lemma measure_image_iterate_eq' {e : X ≃ᵐ X} {μ : Measure X}
    (hmp : MeasurePreserving e μ μ) (k : ℕ) {A : Set X} (hA : MeasurableSet A) :
    μ (e^[k] '' A) = μ A := by
  rw [iterate_image_eq_symm_preimage']
  exact ((hmp.symm e).iterate k).measure_preimage hA.nullMeasurableSet

private lemma measurable_to_discrete' {β : Type*} [MeasurableSpace β] [Countable β]
    {f : X → β} (hf : ∀ b : β, MeasurableSet (f ⁻¹' {b})) : Measurable f := by
  intro s _
  have hpre : f ⁻¹' s = ⋃ b ∈ s, f ⁻¹' {b} := by ext x; simp
  rw [hpre]
  exact MeasurableSet.biUnion (to_countable s) fun b _ => hf b

private lemma measurable_snoc_part' {e : X ≃ᵐ X} {μ : Measure X} {n : ℕ}
    (S : TowerStage e μ n) {A : X → Bool} (hA : Measurable A) :
    Measurable (fun x => (Fin.snoc (S.part x) (A x) : Fin (n + 2) → Bool)) := by
  refine Measurable.of_eval fun i => ?_
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [Fin.snoc_last] using hA
  · have hfun : (fun x => (Fin.snoc (S.part x) (A x) : Fin (n + 2) → Bool) j.castSucc) =
        (fun f : Fin (n + 1) → Bool => f j) ∘ S.part := by
      funext x; simp [Fin.snoc_castSucc]
    rw [hfun]
    exact (measurable_pi_apply j).comp S.measurable_part

private lemma measureReal_le_one_prob' {μ : Measure X} [IsProbabilityMeasure μ] (s : Set X) :
    μ.real s ≤ 1 := by
  rw [Measure.real]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by rw [ENNReal.ofReal_one, ← measure_univ (μ := μ)]; exact measure_mono (subset_univ s))

private abbrev StagePartIdx (hMax M : ℕ) : Type :=
  Bool × Fin ((M + 1) * hMax + 1) × Fin ((M + 1) * hMax + 1)

private def stagePartition [StandardBorelSpace X] {e : X ≃ᵐ X} {μ : Measure X} {n : ℕ}
    (S : TowerStage e μ n) (π_tilde : X → (Fin (n + 2) → Bool)) (δ : ℝ) (M : ℕ) :
    StagePartIdx S.hMax M → Set S.base := fun ⟨flag, a, b⟩ =>
  (if flag then S.goodBaseSet π_tilde δ M else (S.goodBaseSet π_tilde δ M)ᶜ) ∩
    {x : S.base | S.retSum M x = a.1} ∩ {x : S.base | S.retSum (M + 1) x = b.1}

private lemma pairwise_disjoint_stagePartition [StandardBorelSpace X] {e : X ≃ᵐ X} {μ : Measure X}
    {n : ℕ} (S : TowerStage e μ n) (π_tilde : X → (Fin (n + 2) → Bool)) (δ : ℝ) (M : ℕ) :
    Pairwise (Disjoint on stagePartition S π_tilde δ M) := by
  rintro ⟨f₁, a₁, b₁⟩ ⟨f₂, a₂, b₂⟩ hne
  change Disjoint _ _; rw [disjoint_left]
  rintro x ⟨⟨hf₁, ha₁⟩, hb₁⟩ ⟨⟨hf₂, ha₂⟩, hb₂⟩
  have hfeq : f₁ = f₂ := by cases f₁ <;> cases f₂ <;> simp_all
  exact hne (by simp [hfeq, Fin.ext (ha₁.symm.trans ha₂), Fin.ext (hb₁.symm.trans hb₂)])

private lemma isMeasurableModZeroPartition_stagePartition [StandardBorelSpace X] {e : X ≃ᵐ X}
    {μ : Measure X} {n : ℕ} (S : TowerStage e μ n)
    (π_tilde : X → (Fin (n + 2) → Bool)) (hπ : Measurable π_tilde) (δ : ℝ) (M : ℕ) :
    IsMeasurableModZeroPartition S.baseProbMeasure (stagePartition S π_tilde δ M) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨flag, a, b⟩
    have hG := S.measurableSet_goodBaseSet π_tilde hπ δ M
    refine ((?_: MeasurableSet _).inter (S.measurable_retSum M (measurableSet_singleton a.1))).inter
      (S.measurable_retSum (M + 1) (measurableSet_singleton b.1))
    cases flag
    · exact hG.compl
    · exact hG
  · exact (pairwise_disjoint_stagePartition S π_tilde δ M).mono fun _ _ h => h.aedisjoint
  · have huniv : (⋃ i, stagePartition S π_tilde δ M i) = Set.univ := by
      ext x; simp only [mem_iUnion, mem_univ, iff_true]
      classical
      have ha : S.retSum M x < (M + 1) * S.hMax + 1 := by
        have := (S.retSum_bounds M x).2; have := S.hMin_le_hMax; nlinarith
      have hb : S.retSum (M + 1) x < (M + 1) * S.hMax + 1 := by
        have := (S.retSum_bounds (M + 1) x).2; omega
      refine ⟨(decide (x ∈ S.goodBaseSet π_tilde δ M), ⟨S.retSum M x, ha⟩,
        ⟨S.retSum (M + 1) x, hb⟩), ⟨⟨?_, rfl⟩, rfl⟩⟩
      by_cases hx : x ∈ S.goodBaseSet π_tilde δ M <;> simp [hx]
    rw [huniv, sdiff_self, measure_empty]

private lemma indep_biUnion_of_isIndepOfPartition {Y ι : Type*} [MeasurableSpace Y]
    {ν : Measure Y} {C : Set Y} {P : ι → Set Y}
    (hCm : MeasurableSet C) (hPm : ∀ i, MeasurableSet (P i))
    (hPdisj : Pairwise (Disjoint on P))
    (hInd : IsIndepOfPartition ν C P) (s : Finset ι) :
    ν (C ∩ ⋃ i ∈ s, P i) = ν C * ν (⋃ i ∈ s, P i) := by
  rw [inter_iUnion₂,
    measure_biUnion_finset (fun i _ j _ hij => (hPdisj hij).mono inter_subset_right
      inter_subset_right) (fun i _ => hCm.inter (hPm i)),
    measure_biUnion_finset (fun i _ j _ hij => hPdisj hij) (fun i _ => hPm i),
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => hInd i

private lemma measure_inter_conull_eq {μ : Measure X} {A D : Set X} (hDc : μ Dᶜ = 0) :
    μ (A ∩ D) = μ A := by
  refine le_antisymm (measure_mono inter_subset_left) ?_
  calc μ A ≤ μ ((A ∩ D) ∪ Dᶜ) :=
        measure_mono fun x hx => by by_cases hd : x ∈ D; exacts [Or.inl ⟨hx, hd⟩, Or.inr hd]
    _ ≤ μ (A ∩ D) + μ Dᶜ := measure_union_le _ _
    _ = μ (A ∩ D) := by rw [hDc, add_zero]

private structure RefinedBaseData [StandardBorelSpace X] {e : X ≃ᵐ X} {μ : Measure X} {n : ℕ}
    (S : TowerStage e μ n) (M : ℕ) (C₀ C₁ : Set S.base) where
  dom' : Set X
  dom'_sub : dom' ⊆ S.dom
  dom'_m : MeasurableSet dom'
  dom'_fwd : MapsTo e dom' dom'
  dom'_bwd : MapsTo e.symm dom' dom'
  dom'_compl : μ dom'ᶜ = 0
  base' : Set X
  base'_eq : base' = Subtype.val '' (C₀ ∪ C₁) ∩ dom'
  base'_m : MeasurableSet base'
  base'_sub_base : base' ⊆ S.base
  base'_pos : 0 < μ base'
  ret' : X → ℕ
  ret'_m : Measurable ret'
  ret'_C₀ : ∀ b : S.base, b ∈ C₀ → ret' b.1 = S.retSum M b
  ret'_notC₀ : ∀ b : S.base, b ∉ C₀ → ret' b.1 = S.retSum (M + 1) b
  C₀_C₁_disj : ∀ b : S.base, b.1 ∈ dom' → b ∈ C₀ → b ∉ C₁
  ret'_bounds : ∀ x ∈ base', M * S.hMin ≤ ret' x ∧ ret' x ≤ (M + 1) * S.hMax
  ret'_spec : ∀ x ∈ base', e^[ret' x] x ∈ base' ∧ ∀ k, 0 < k → k < ret' x → e^[k] x ∉ base'
  dom'_cov : ∀ x ∈ dom', ∃ b ∈ base', ∃ k < ret' b, e^[k] b = x

private lemma build_refinedBaseData [StandardBorelSpace X] {e : X ≃ᵐ X} {μ : Measure X}
    [IsProbabilityMeasure μ] (hmp : MeasurePreserving e μ μ) {n : ℕ} (S : TowerStage e μ n)
    {M : ℕ} (hM1 : 1 ≤ M) {C₀ C₁ : Set S.base}
    (hAlp : IsAlpernMultitower S.inducedEquiv S.baseProbMeasure M C₀ C₁)
    (hC₀_pos : 0 < S.baseProbMeasure C₀) :
    Nonempty (RefinedBaseData S M C₀ C₁) := by
  have hemb : MeasurableEmbedding (Subtype.val : S.base → X) :=
    MeasurableEmbedding.subtype_coe S.measurableSet_base
  let piece := alpernTowerPiece (S.inducedEquiv : S.base → S.base) M C₀ C₁
  let N_B : Set S.base :=
    (Set.univ \ ⋃ p, piece p) ∪
      ⋃ p : Fin M ⊕ Fin (M + 1), ⋃ q : Fin M ⊕ Fin (M + 1),
        ⋃ (_ : p ≠ q), piece p ∩ piece q
  have hpiece_m : ∀ p, MeasurableSet (piece p) := hAlp.2.2.1
  have hN_B_m : MeasurableSet N_B :=
    (MeasurableSet.univ.diff (MeasurableSet.iUnion hpiece_m)).union
      (MeasurableSet.iUnion fun p => MeasurableSet.iUnion fun q =>
        MeasurableSet.iUnion fun _ => (hpiece_m p).inter (hpiece_m q))
  have hN_B_zero : S.baseProbMeasure N_B = 0 :=
    measure_union_null hAlp.2.2.2.2 (measure_iUnion_null fun p =>
      measure_iUnion_null fun q => measure_iUnion_null fun hpq => hAlp.2.2.2.1 hpq)
  have hN_B_img_m : MeasurableSet (Subtype.val '' N_B) := hemb.measurableSet_image.mpr hN_B_m
  have hN_B_img_zero : μ (Subtype.val '' N_B) = 0 := by
    rw [S.measure_image_val_eq hN_B_m, hN_B_zero, mul_zero]
  let N_X : Set X :=
    (⋃ k : ℕ, e^[k] '' (Subtype.val '' N_B)) ∪ (⋃ k : ℕ, e.symm^[k] '' (Subtype.val '' N_B))
  have hN_X_m : MeasurableSet N_X :=
    (MeasurableSet.iUnion fun k => measurableSet_iterate_image' e k hN_B_img_m).union
      (MeasurableSet.iUnion fun k => measurableSet_iterate_image' e.symm k hN_B_img_m)
  have hN_X_zero : μ N_X = 0 :=
    measure_union_null
      (measure_iUnion_null fun k => by
        rw [measure_image_iterate_eq' hmp k hN_B_img_m]; exact hN_B_img_zero)
      (measure_iUnion_null fun k => by
        rw [measure_image_iterate_eq' (hmp.symm e) k hN_B_img_m]; exact hN_B_img_zero)
  have hN_X_fwd : MapsTo e N_X N_X := by
    intro x hx; rcases hx with hx | hx
    · rcases mem_iUnion.mp hx with ⟨k, z, hz, rfl⟩
      exact Or.inl (mem_iUnion.mpr ⟨k + 1, z, hz, Function.iterate_succ_apply' e k z⟩)
    · rcases mem_iUnion.mp hx with ⟨k, z, hz, rfl⟩
      cases k with
      | zero => exact Or.inl (mem_iUnion.mpr ⟨1, z, hz, rfl⟩)
      | succ k =>
        refine Or.inr (mem_iUnion.mpr ⟨k, z, hz, ?_⟩)
        rw [Function.iterate_succ_apply', e.apply_symm_apply]
  have hN_X_bwd : MapsTo e.symm N_X N_X := by
    intro x hx; rcases hx with hx | hx
    · rcases mem_iUnion.mp hx with ⟨k, z, hz, rfl⟩
      cases k with
      | zero => exact Or.inr (mem_iUnion.mpr ⟨1, z, hz, rfl⟩)
      | succ k =>
        refine Or.inl (mem_iUnion.mpr ⟨k, z, hz, ?_⟩)
        rw [Function.iterate_succ_apply', e.symm_apply_apply]
    · rcases mem_iUnion.mp hx with ⟨k, z, hz, rfl⟩
      exact Or.inr (mem_iUnion.mpr ⟨k + 1, z, hz, Function.iterate_succ_apply' e.symm k z⟩)
  let dom' : Set X := S.dom \ N_X
  have hdom'_m : MeasurableSet dom' := S.measurableSet_dom.diff hN_X_m
  have hdom'_fwd : MapsTo e dom' dom' := fun x hx =>
    ⟨S.mapsTo_dom hx.1, fun h => hx.2 (by simpa using hN_X_bwd h)⟩
  have hdom'_bwd : MapsTo e.symm dom' dom' := fun x hx =>
    ⟨S.mapsTo_symm_dom hx.1, fun h => hx.2 (by simpa using hN_X_fwd h)⟩
  have hdom'_compl : μ dom'ᶜ = 0 :=
    measure_mono_null (fun x hx => by
      by_cases h : x ∈ S.dom
      · right; by_contra hnx; exact hx ⟨h, hnx⟩
      · left; exact h) (measure_union_null S.measure_dom_compl hN_X_zero)
  have hdom'_iter : ∀ (k : ℕ) {x : X}, x ∈ dom' → e^[k] x ∈ dom' := by
    intro k; induction k with
    | zero => exact fun hx => hx
    | succ k ih => intro x hx; rw [Function.iterate_succ_apply']; exact hdom'_fwd (ih hx)
  have hdom'_symm_iter : ∀ (k : ℕ) {x : X}, x ∈ dom' → e.symm^[k] x ∈ dom' := by
    intro k; induction k with
    | zero => exact fun hx => hx
    | succ k ih => intro x hx; rw [Function.iterate_succ_apply']; exact hdom'_bwd (ih hx)
  have hdom'_TB : ∀ (b : S.base), b.1 ∈ dom' → ∀ m : ℕ, (S.inducedEquiv^[m] b).1 ∈ dom' :=
    fun b hb m => by rw [← S.iterate_retSum m b]; exact hdom'_iter _ hb
  have hdom'_TB_symm_iter : ∀ (j : ℕ) (b : S.base), b.1 ∈ dom' →
      (S.inducedEquiv.symm^[j] b).1 ∈ dom' := by
    intro j; induction j with
    | zero => exact fun _ hb => hb
    | succ j ih =>
      intro b hb
      rw [Function.iterate_succ_apply']
      set y := S.inducedEquiv.symm^[j] b
      have hy : y.1 ∈ dom' := ih b hb
      have h1 : e^[S.ret (S.inducedEquiv.symm y).1] (S.inducedEquiv.symm y).1 = y.1 := by
        rw [← TowerStage.inducedEquiv_apply]
        exact congrArg Subtype.val (S.inducedEquiv.apply_symm_apply y)
      have h2 : (S.inducedEquiv.symm y).1 = e.symm^[S.ret (S.inducedEquiv.symm y).1] y.1 := by
        rw [← h1, iterate_symm_iterate_cancel']
      rw [h2]; exact hdom'_symm_iter _ hy
  have hnot_NB : ∀ (b : S.base), b.1 ∈ dom' → b ∉ N_B := fun b hb hnb =>
    hb.2 (Or.inl (mem_iUnion.mpr ⟨0, b.1, ⟨b, hnb, rfl⟩, rfl⟩))
  have hpiece_ex : ∀ (b : S.base), b.1 ∈ dom' → ∃ p, b ∈ piece p := fun b hb => by
    by_contra hno; exact hnot_NB b hb (Or.inl ⟨trivial, fun h => hno (mem_iUnion.mp h)⟩)
  have hpiece_uniq : ∀ (b : S.base), b.1 ∈ dom' → ∀ {p q}, b ∈ piece p → b ∈ piece q → p = q := by
    intro b hb p q hp hq; by_contra hpq
    exact hnot_NB b hb (Or.inr (mem_iUnion.mpr ⟨p, mem_iUnion.mpr ⟨q,
      mem_iUnion.mpr ⟨hpq, hp, hq⟩⟩⟩))
  have hC₀_C₁_disj : ∀ (b : S.base), b.1 ∈ dom' → b ∈ C₀ → b ∉ C₁ := fun b hb h0 h1 =>
    Sum.inl_ne_inr (hpiece_uniq b hb
      (⟨b, h0, rfl⟩ : b ∈ piece (Sum.inl ⟨0, by omega⟩))
      (⟨b, h1, rfl⟩ : b ∈ piece (Sum.inr ⟨0, by omega⟩)))
  have hret_TB : ∀ (b : S.base) (_ : b.1 ∈ dom') (K : ℕ) (_ : 1 ≤ K)
      (mk : ∀ j < K, Fin M ⊕ Fin (M + 1))
      (_ : ∀ j (hj : j < K), S.inducedEquiv^[j] b ∈ piece (mk j hj))
      (_ : ∀ j (hj : j < K), 0 < j → mk j hj ≠ Sum.inl ⟨0, by omega⟩ ∧
        mk j hj ≠ Sum.inr ⟨0, by omega⟩)
      (_ : ∀ j (hj : j < M), mk (K - 1) (by omega) ≠ Sum.inl ⟨j, hj⟩ ∨ j + 1 = M)
      (_ : ∀ j (hj : j < M + 1), mk (K - 1) (by omega) ≠ Sum.inr ⟨j, hj⟩ ∨ j + 1 = M + 1),
      S.inducedEquiv^[K] b ∈ C₀ ∪ C₁ ∧ ∀ j, 0 < j → j < K → S.inducedEquiv^[j] b ∉ C₀ ∪ C₁ := by
    intro b hb K hK mk hmk hmk_ne hmk_l hmk_r
    constructor
    · obtain ⟨p, hp⟩ := hpiece_ex (S.inducedEquiv^[K] b) (hdom'_TB b hb K)
      rcases p with ⟨⟨j, hj⟩⟩ | ⟨⟨j, hj⟩⟩
      · cases j with
        | zero => exact Or.inl (by simpa [piece] using hp)
        | succ j =>
          rcases hp with ⟨c, hc, hceq⟩
          have hprev : S.inducedEquiv^[K - 1] b = S.inducedEquiv^[j] c :=
            S.inducedEquiv.injective (by
              rw [← Function.iterate_succ_apply' S.inducedEquiv (K - 1) b,
                Nat.succ_eq_add_one, Nat.sub_add_cancel hK,
                ← Function.iterate_succ_apply' S.inducedEquiv j c]; exact hceq.symm)
          have hmem2 : S.inducedEquiv^[K - 1] b ∈ piece (Sum.inl ⟨j, by omega⟩) :=
            ⟨c, hc, hprev.symm⟩
          have heq := hpiece_uniq _ (hdom'_TB b hb (K - 1)) (hmk (K - 1) (by omega)) hmem2
          rcases hmk_l j (by omega) with hne | hjeq
          · exact False.elim (hne heq)
          · omega
      · cases j with
        | zero => exact Or.inr (by simpa [piece] using hp)
        | succ j =>
          rcases hp with ⟨c, hc, hceq⟩
          have hprev : S.inducedEquiv^[K - 1] b = S.inducedEquiv^[j] c :=
            S.inducedEquiv.injective (by
              rw [← Function.iterate_succ_apply' S.inducedEquiv (K - 1) b,
                Nat.succ_eq_add_one, Nat.sub_add_cancel hK,
                ← Function.iterate_succ_apply' S.inducedEquiv j c]; exact hceq.symm)
          have hmem2 : S.inducedEquiv^[K - 1] b ∈ piece (Sum.inr ⟨j, by omega⟩) :=
            ⟨c, hc, hprev.symm⟩
          have heq := hpiece_uniq _ (hdom'_TB b hb (K - 1)) (hmk (K - 1) (by omega)) hmem2
          rcases hmk_r j (by omega) with hne | hjeq
          · exact False.elim (hne heq)
          · omega
    · intro j hj0 hjK hmem
      rcases hmem with hc0 | hc1
      · exact (hmk_ne j hjK hj0).1 (hpiece_uniq _ (hdom'_TB b hb j) (hmk j hjK)
          (⟨S.inducedEquiv^[j] b, hc0, rfl⟩ : _ ∈ piece (Sum.inl ⟨0, by omega⟩)))
      · exact (hmk_ne j hjK hj0).2 (hpiece_uniq _ (hdom'_TB b hb j) (hmk j hjK)
          (⟨S.inducedEquiv^[j] b, hc1, rfl⟩ : _ ∈ piece (Sum.inr ⟨0, by omega⟩)))
  let base' : Set X := Subtype.val '' (C₀ ∪ C₁) ∩ dom'
  have hbase'_m : MeasurableSet base' :=
    (hemb.measurableSet_image.mpr (hAlp.1.union hAlp.2.1)).inter hdom'_m
  have hbase'_sub_base : base' ⊆ S.base := fun _ hx => by rcases hx.1 with ⟨b, _, rfl⟩; exact b.2
  have hbase'_pos : 0 < μ base' := by
    refine lt_of_lt_of_le ?_ (measure_mono (inter_subset_inter_left dom'
      (image_mono subset_union_left)))
    rw [measure_inter_conull_eq hdom'_compl, S.measure_image_val_eq hAlp.1]
    exact ENNReal.mul_pos S.measure_base_pos.ne' hC₀_pos.ne'
  classical
  let ret' : X → ℕ := fun x =>
    if hx : x ∈ S.base then
      if ⟨x, hx⟩ ∈ C₀ then S.retSum M ⟨x, hx⟩ else S.retSum (M + 1) ⟨x, hx⟩
    else M * S.hMin
  have hret'_C₀ : ∀ b : S.base, b ∈ C₀ → ret' b.1 = S.retSum M b := fun b hb => by
    simp [ret', b.2, hb]
  have hret'_notC₀ : ∀ b : S.base, b ∉ C₀ → ret' b.1 = S.retSum (M + 1) b := fun b hb => by
    simp [ret', b.2, hb]
  have hret'_m : Measurable ret' := by
    refine measurable_to_discrete' fun r => ?_
    have heq : ret' ⁻¹' {r} =
        (Subtype.val '' (C₀ ∩ {b : S.base | S.retSum M b = r})) ∪
        (Subtype.val '' (C₀ᶜ ∩ {b : S.base | S.retSum (M + 1) b = r})) ∪
        (if M * S.hMin = r then S.baseᶜ else ∅) := by
      ext x
      simp only [mem_preimage, mem_union, mem_image, mem_inter_iff, mem_compl_iff, mem_ofPred_eq]
      by_cases hx : x ∈ S.base
      · by_cases hc : (⟨x, hx⟩ : S.base) ∈ C₀
        · rw [mem_singleton_iff, hret'_C₀ ⟨x, hx⟩ hc]
          constructor
          · intro hr; exact Or.inl (Or.inl ⟨⟨x, hx⟩, ⟨hc, hr⟩, rfl⟩)
          · rintro ((⟨b, ⟨_, hr⟩, rfl⟩ | ⟨b, ⟨hnc, _⟩, rfl⟩) | h3)
            · exact hr
            · exact False.elim (hnc hc)
            · split_ifs at h3
              · exact False.elim (h3 hx)
              · exact False.elim h3
        · rw [mem_singleton_iff, hret'_notC₀ ⟨x, hx⟩ hc]
          constructor
          · intro hr; exact Or.inl (Or.inr ⟨⟨x, hx⟩, ⟨hc, hr⟩, rfl⟩)
          · rintro ((⟨b, ⟨hc', _⟩, rfl⟩ | ⟨b, ⟨_, hr⟩, rfl⟩) | h3)
            · exact False.elim (hc hc')
            · exact hr
            · split_ifs at h3
              · exact False.elim (h3 hx)
              · exact False.elim h3
      · have hrx : ret' x = M * S.hMin := by simp only [ret', hx, ↓reduceDIte]
        rw [mem_singleton_iff, hrx]
        constructor
        · intro hr; exact Or.inr (by simp only [hr, ↓reduceIte, mem_compl_iff]; exact hx)
        · rintro ((⟨b, _, rfl⟩ | ⟨b, _, rfl⟩) | h3)
          · exact False.elim (hx b.2)
          · exact False.elim (hx b.2)
          · by_cases hr : M * S.hMin = r
            · exact hr
            · simp only [hr, ↓reduceIte, mem_empty_iff_false] at h3
    rw [heq]
    refine ((hemb.measurableSet_image.mpr
        (hAlp.1.inter (S.measurable_retSum M (measurableSet_singleton r)))).union
      (hemb.measurableSet_image.mpr
        (hAlp.1.compl.inter (S.measurable_retSum (M + 1) (measurableSet_singleton r))))).union ?_
    split_ifs
    · exact S.measurableSet_base.compl
    · exact MeasurableSet.empty
  have hret'_bounds : ∀ x ∈ base', M * S.hMin ≤ ret' x ∧ ret' x ≤ (M + 1) * S.hMax := by
    intro x hx
    have hxb : x ∈ S.base := hbase'_sub_base hx
    by_cases hc : (⟨x, hxb⟩ : S.base) ∈ C₀
    · rw [hret'_C₀ ⟨x, hxb⟩ hc]
      have hb := S.retSum_bounds M ⟨x, hxb⟩
      exact ⟨hb.1, le_trans hb.2 (Nat.mul_le_mul_right S.hMax (Nat.le_succ M))⟩
    · rw [hret'_notC₀ ⟨x, hxb⟩ hc]
      have hb := S.retSum_bounds (M + 1) ⟨x, hxb⟩
      exact ⟨le_trans (Nat.mul_le_mul_right S.hMin (Nat.le_succ M)) hb.1, hb.2⟩
  have hret'_spec : ∀ x ∈ base',
      e^[ret' x] x ∈ base' ∧ ∀ k, 0 < k → k < ret' x → e^[k] x ∉ base' := by
    intro x hx
    have hxb : x ∈ S.base := hbase'_sub_base hx
    let b : S.base := ⟨x, hxb⟩
    have hb_mem : b ∈ C₀ ∪ C₁ := by
      rcases hx.1 with ⟨b', hb', hEq⟩
      exact (Subtype.ext hEq : b' = b) ▸ hb'
    have hstep_K : ∀ K : ℕ, 1 ≤ K →
        S.inducedEquiv^[K] b ∈ C₀ ∪ C₁ →
        (∀ j, 0 < j → j < K → S.inducedEquiv^[j] b ∉ C₀ ∪ C₁) →
        e^[S.retSum K b] x ∈ base' ∧ ∀ k, 0 < k → k < S.retSum K b → e^[k] x ∉ base' := by
      intro K hK hK_mem hK_avoid
      refine ⟨⟨⟨S.inducedEquiv^[K] b, hK_mem, (S.iterate_retSum K b).symm⟩,
        hdom'_iter _ hx.2⟩, fun k hk0 hklt hmem' => ?_⟩
      have hkx_base : e^[k] x ∈ S.base := hbase'_sub_base hmem'
      have hkx_union : (⟨e^[k] x, hkx_base⟩ : S.base) ∈ C₀ ∪ C₁ := by
        rcases hmem'.1 with ⟨b', hb', hEq⟩
        exact (Subtype.ext hEq : b' = ⟨e^[k] x, hkx_base⟩) ▸ hb'
      let sset := (Finset.range K).filter fun j => S.retSum j b ≤ k
      have hs_ne : sset.Nonempty := ⟨0, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), by simp [S.retSum_zero]⟩⟩
      let j := sset.max' hs_ne
      have hj_mem := Finset.mem_filter.mp (Finset.max'_mem sset hs_ne)
      have hjK : j < K := Finset.mem_range.mp hj_mem.1
      have hj_le : S.retSum j b ≤ k := hj_mem.2
      have hj_lt : k < S.retSum (j + 1) b := by
        by_contra hge
        have hle : S.retSum (j + 1) b ≤ k := not_lt.mp hge
        by_cases hsucc : j + 1 < K
        · have := Finset.le_max' sset (j + 1) (Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr hsucc, hle⟩)
          omega
        · have heqK : j + 1 = K := by omega
          rw [heqK] at hle; omega
      rw [S.retSum_succ] at hj_lt
      have hs_lt : k - S.retSum j b < S.ret (S.inducedEquiv^[j] b).1 := by omega
      have hkx_eq : e^[k] x = e^[k - S.retSum j b] (S.inducedEquiv^[j] b).1 := by
        rw [← S.iterate_retSum j b, ← Function.iterate_add_apply,
          show k - S.retSum j b + S.retSum j b = k by omega]
      have hs0 : k - S.retSum j b = 0 := by
        by_contra hne
        exact (S.ret_spec _ (S.inducedEquiv^[j] b).2).2 _ (Nat.pos_of_ne_zero hne) hs_lt
          (hkx_eq ▸ hkx_base)
      have hj0 : 0 < j := by
        by_contra hjz
        have hj_eq : j = 0 := Nat.eq_zero_of_not_pos hjz
        rw [hj_eq, S.retSum_zero] at hs0; omega
      have hbeq : (⟨e^[k] x, hkx_base⟩ : S.base) = S.inducedEquiv^[j] b :=
        Subtype.ext (by dsimp only; rw [hkx_eq, hs0, Function.iterate_zero_apply])
      exact hK_avoid j hj0 hjK (hbeq ▸ hkx_union)
    rcases hb_mem with h0 | h1
    · rw [hret'_C₀ b h0]
      have ⟨h1', h2'⟩ := hret_TB b hx.2 M hM1
        (fun j hj => Sum.inl ⟨j, hj⟩) (fun j _ => ⟨b, h0, rfl⟩)
        (fun j _ hj0 => ⟨by simp; omega, Sum.inl_ne_inr⟩)
        (fun j _ => by by_cases h : j = M - 1 <;> [right; left] <;> simp [h] <;> omega)
        (fun _ _ => Or.inl Sum.inl_ne_inr)
      exact hstep_K M hM1 h1' h2'
    · have hnot0 : b ∉ C₀ := fun hc0 => hC₀_C₁_disj b hx.2 hc0 h1
      rw [hret'_notC₀ b hnot0]
      have ⟨h1', h2'⟩ := hret_TB b hx.2 (M + 1) (Nat.succ_pos M)
        (fun j hj => Sum.inr ⟨j, hj⟩) (fun j _ => ⟨b, h1, rfl⟩)
        (fun j _ hj0 => ⟨Sum.inr_ne_inl, by simp; omega⟩)
        (fun _ _ => Or.inl Sum.inr_ne_inl)
        (fun j _ => by by_cases h : j = M <;> [right; left] <;> simp [h]; omega)
      exact hstep_K (M + 1) (Nat.succ_pos M) h1' h2'
  have hdom'_cov : ∀ x ∈ dom', ∃ b ∈ base', ∃ k < ret' b, e^[k] b = x := by
    intro x hx
    obtain ⟨b₀, hb₀, s, hs, rfl⟩ := S.dom_covered x hx.1
    have hb₀_dom : b₀ ∈ dom' := by
      have := hdom'_symm_iter s hx; rwa [iterate_symm_iterate_cancel'] at this
    have hcov_step : ∀ (c : S.base) (j K : ℕ), j < K →
        S.inducedEquiv^[j] c = ⟨b₀, hb₀⟩ → c ∈ C₀ ∪ C₁ →
        (c.1 ∈ dom' → ret' c.1 = S.retSum K c) →
        ∃ b ∈ base', ∃ k < ret' b, e^[k] b = e^[s] b₀ := by
      intro c j K hj hceq hc_mem hret_c
      have hc_dom : c.1 ∈ dom' := by
        have h1 : c = S.inducedEquiv.symm^[j] ⟨b₀, hb₀⟩ := by
          rw [← hceq, iterate_symm_iterate_cancel']
        rw [h1]; exact hdom'_TB_symm_iter j ⟨b₀, hb₀⟩ hb₀_dom
      refine ⟨c.1, ⟨⟨c, hc_mem, rfl⟩, hc_dom⟩, S.retSum j c + s, ?_, ?_⟩
      · rw [hret_c hc_dom]
        have hs' : s < S.ret (S.inducedEquiv^[j] c).1 := by
          have : (S.inducedEquiv^[j] c).1 = b₀ := congrArg Subtype.val hceq; rwa [this]
        have hlt1 : S.retSum j c + s < S.retSum (j + 1) c := by rw [S.retSum_succ]; omega
        exact lt_of_lt_of_le hlt1 (S.retSum_mono (Nat.succ_le_of_lt hj) c)
      · rw [add_comm, Function.iterate_add_apply, S.iterate_retSum j c,
          show (S.inducedEquiv^[j] c).1 = b₀ from congrArg Subtype.val hceq]
    obtain ⟨p, hp⟩ := hpiece_ex ⟨b₀, hb₀⟩ hb₀_dom
    rcases p with ⟨⟨j, hj⟩⟩ | ⟨⟨j, hj⟩⟩
    · rcases hp with ⟨c, hc, hceq⟩
      exact hcov_step c j M hj hceq (Or.inl hc) (fun _ => hret'_C₀ c hc)
    · rcases hp with ⟨c, hc, hceq⟩
      exact hcov_step c j (M + 1) hj hceq (Or.inr hc)
        (fun hcd => hret'_notC₀ c (fun hc0 => hC₀_C₁_disj c hcd hc0 hc))
  exact ⟨{
    dom' := dom', dom'_sub := sdiff_subset, dom'_m := hdom'_m, dom'_fwd := hdom'_fwd,
    dom'_bwd := hdom'_bwd, dom'_compl := hdom'_compl, base' := base', base'_eq := rfl,
    base'_m := hbase'_m, base'_sub_base := hbase'_sub_base, base'_pos := hbase'_pos,
    ret' := ret', ret'_m := hret'_m, ret'_C₀ := hret'_C₀, ret'_notC₀ := hret'_notC₀,
    C₀_C₁_disj := hC₀_C₁_disj, ret'_bounds := hret'_bounds, ret'_spec := hret'_spec,
    dom'_cov := hdom'_cov
  }⟩

private lemma refined_gcd_pos_ret [StandardBorelSpace X] {e : X ≃ᵐ X} {μ : Measure X}
    [IsProbabilityMeasure μ] (hmp : MeasurePreserving e μ μ) {n : ℕ} (S : TowerStage e μ n)
    (π_tilde : X → (Fin (n + 2) → Bool)) (hπ : Measurable π_tilde) (δ : ℝ) (M : ℕ)
    {C₀ C₁ : Set S.base} (hC₀_m : MeasurableSet C₀) (hC₁_m : MeasurableSet C₁)
    (hC₀_pos : 0 < S.baseProbMeasure C₀) (hC₁_pos : 0 < S.baseProbMeasure C₁)
    (hInd₀ : IsIndepOfPartition S.baseProbMeasure C₀ (stagePartition S π_tilde δ M))
    (hInd₁ : IsIndepOfPartition S.baseProbMeasure C₁ (stagePartition S π_tilde δ M))
    (D : RefinedBaseData S M C₀ C₁) :
    ∀ d : ℕ, (∀ r' : ℕ, 0 < μ (D.base' ∩ D.ret' ⁻¹' {r'}) → d ∣ r') → d = 1 := by
  intro d hd
  have hTB_mp := S.measurePreserving_inducedEquiv hmp
  have hP_m := (isMeasurableModZeroPartition_stagePartition S π_tilde hπ δ M).1
  refine S.gcd_pos_ret d fun r hr => ?_
  let Er : Set S.base := {b : S.base | S.ret b.1 = r}
  have hEr_m : MeasurableSet Er :=
    (S.measurable_ret.comp measurable_subtype_coe) (measurableSet_singleton r)
  have hEr_pos : 0 < S.baseProbMeasure Er := by
    rw [S.baseProbMeasure_apply hEr_m]
    have himg : Subtype.val '' Er = S.base ∩ S.ret ⁻¹' {r} := by
      ext x; simp only [Er, mem_image, mem_ofPred_eq, mem_inter_iff, mem_preimage,
        mem_singleton_iff]
      exact ⟨fun ⟨b, hb, hx⟩ => hx ▸ ⟨b.2, hb⟩, fun ⟨hx, hr'⟩ => ⟨⟨x, hx⟩, hr', rfl⟩⟩
    rw [himg]
    exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (measure_ne_top μ S.base)) hr.ne'
  have hshift_pos : 0 < S.baseProbMeasure ((S.inducedEquiv^[M]) ⁻¹' Er) := by
    rwa [(hTB_mp.iterate M).measure_preimage hEr_m.nullMeasurableSet]
  classical
  let goodIdx : Finset (StagePartIdx S.hMax M) :=
    Finset.univ.filter fun i => i.2.2.1 = i.2.1.1 + r
  have hsub_idx : (S.inducedEquiv^[M]) ⁻¹' Er ⊆
      ⋃ i ∈ goodIdx, stagePartition S π_tilde δ M i := by
    intro x hx
    have hsum_eq : S.retSum (M + 1) x = S.retSum M x + r := by
      rw [S.retSum_succ]; exact congrArg _ hx
    have ha : S.retSum M x < (M + 1) * S.hMax + 1 := by
      have := (S.retSum_bounds M x).2; have := S.hMin_le_hMax; nlinarith
    have hb : S.retSum (M + 1) x < (M + 1) * S.hMax + 1 := by
      have := (S.retSum_bounds (M + 1) x).2; omega
    refine mem_iUnion₂.mpr ⟨(decide (x ∈ S.goodBaseSet π_tilde δ M),
      ⟨S.retSum M x, ha⟩, ⟨S.retSum (M + 1) x, hb⟩),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsum_eq⟩, ⟨⟨?_, rfl⟩, rfl⟩⟩
    by_cases hxg : x ∈ S.goodBaseSet π_tilde δ M <;> simp [hxg]
  have hex_i : ∃ i ∈ goodIdx, 0 < S.baseProbMeasure (stagePartition S π_tilde δ M i) := by
    by_contra hno; push Not at hno
    have h0 : S.baseProbMeasure (⋃ i ∈ goodIdx, stagePartition S π_tilde δ M i) = 0 :=
      measure_iUnion_null fun i => measure_iUnion_null fun hi =>
        nonpos_iff_eq_zero.mp (hno i hi)
    exact hshift_pos.ne' (measure_mono_null hsub_idx h0)
  obtain ⟨i, hi_mem, hi_pos⟩ := hex_i
  have hi_rel : i.2.2.1 = i.2.1.1 + r := (Finset.mem_filter.mp hi_mem).2
  have h0_pos : 0 < S.baseProbMeasure (C₀ ∩ stagePartition S π_tilde δ M i) := by
    rw [hInd₀ i]; exact ENNReal.mul_pos hC₀_pos.ne' hi_pos.ne'
  have h1_pos : 0 < S.baseProbMeasure (C₁ ∩ stagePartition S π_tilde δ M i) := by
    rw [hInd₁ i]; exact ENNReal.mul_pos hC₁_pos.ne' hi_pos.ne'
  have hmeas_dom' : ∀ A : Set S.base, MeasurableSet A → 0 < S.baseProbMeasure A →
      0 < μ (Subtype.val '' A ∩ D.dom') := fun A hAm hApos => by
    rw [measure_inter_conull_eq D.dom'_compl, S.measure_image_val_eq hAm]
    exact ENNReal.mul_pos S.measure_base_pos.ne' hApos.ne'
  have hsub0 : Subtype.val '' (C₀ ∩ stagePartition S π_tilde δ M i) ∩ D.dom' ⊆
      D.base' ∩ D.ret' ⁻¹' {i.2.1.1} := by
    rintro x ⟨⟨b, ⟨hb0, hbi⟩, rfl⟩, hdom⟩
    refine ⟨D.base'_eq.symm ▸ ⟨⟨b, Or.inl hb0, rfl⟩, hdom⟩, ?_⟩
    rw [mem_preimage, mem_singleton_iff, D.ret'_C₀ b hb0]
    exact hbi.1.2
  have hsub1 : Subtype.val '' (C₁ ∩ stagePartition S π_tilde δ M i) ∩ D.dom' ⊆
      D.base' ∩ D.ret' ⁻¹' {i.2.2.1} := by
    rintro x ⟨⟨b, ⟨hb1, hbi⟩, rfl⟩, hdom⟩
    have hnot0 : b ∉ C₀ := fun hc0 => D.C₀_C₁_disj b hdom hc0 hb1
    refine ⟨D.base'_eq.symm ▸ ⟨⟨b, Or.inr hb1, rfl⟩, hdom⟩, ?_⟩
    rw [mem_preimage, mem_singleton_iff, D.ret'_notC₀ b hnot0]
    exact hbi.2
  have hd0 : d ∣ i.2.1.1 := hd i.2.1.1 (lt_of_lt_of_le
    (hmeas_dom' _ (hC₀_m.inter (hP_m i)) h0_pos) (measure_mono hsub0))
  have hd1 : d ∣ i.2.2.1 := hd i.2.2.1 (lt_of_lt_of_le
    (hmeas_dom' _ (hC₁_m.inter (hP_m i)) h1_pos) (measure_mono hsub1))
  rw [hi_rel] at hd1
  exact (Nat.dvd_add_right hd0).mp hd1

private lemma exists_next_towerStage_of_alpern [StandardBorelSpace X]
    {e : X ≃ᵐ X} {μ : Measure X} [IsProbabilityMeasure μ]
    (hmp : MeasurePreserving e μ μ) {n : ℕ} (S : TowerStage e μ n)
    (A : X → Bool) (hA : Measurable A)
    (Htarget F M : ℕ) (δ ε : ℝ) (hδ : 0 < δ)
    (hM1 : 1 ≤ M) (hMH : Htarget ≤ M * S.hMin) (hMF : F ≤ M * S.hMin)
    (hbad_lt : S.baseProbMeasure.real
      (S.goodBaseSet (fun x => Fin.snoc (S.part x) (A x)) δ M)ᶜ < ε / (S.hMax : ℝ))
    (frob : ∀ R : ℕ, F ≤ R → Fin R → (Fin (n + 2) → Bool))
    (hfrob_cat : ∀ R (hR : F ≤ R),
      IsConcatOf S.columnSet (fun i : Fin R => Fin.init (frob R hR i)))
    (hfrob_freq : ∀ R (hR : F ≤ R), ∀ L ≤ n + 2, ∀ w : Fin L → (Fin (n + 2) → Bool),
      |subwordFreq (frob R hR) w -
        μ.real (wordCylinder e (fun x => Fin.snoc (S.part x) (A x)) L w)| ≤ δ)
    (C₀ C₁ : Set S.base)
    (hAlp : IsAlpernMultitower S.inducedEquiv S.baseProbMeasure M C₀ C₁)
    (hInd₀ : IsIndepOfPartition S.baseProbMeasure C₀
      (stagePartition S (fun x => Fin.snoc (S.part x) (A x)) δ M))
    (hInd₁ : IsIndepOfPartition S.baseProbMeasure C₁
      (stagePartition S (fun x => Fin.snoc (S.part x) (A x)) δ M))
    (hμ₀ : S.baseProbMeasure (⋃ j : Fin M, (S.inducedEquiv : S.base → S.base)^[j.1] '' C₀) =
      (2 : ℝ≥0∞)⁻¹)
    (hμ₁ : S.baseProbMeasure (⋃ j : Fin (M + 1), (S.inducedEquiv : S.base → S.base)^[j.1] '' C₁) =
      (2 : ℝ≥0∞)⁻¹) :
    let π_tilde : X → (Fin (n + 2) → Bool) := fun x => Fin.snoc (S.part x) (A x)
    ∃ S' : TowerStage e μ (n + 1),
      S'.dom ⊆ S.dom ∧
      S'.base ⊆ S.base ∧
      Htarget ≤ S'.hMin ∧
      S'.errBound = δ ∧
      S'.targetFreq = (fun L w => μ.real (wordCylinder e π_tilde L w)) ∧
      μ.real {x | S'.part x ≠ π_tilde x} < ε ∧
      ∀ b ∈ S'.base,
        IsConcatOf S.columnSet
          (fun i : Fin (S'.ret b) => Fin.init (itineraryWord e S'.part (S'.ret b) b i)) := by
  intro π_tilde
  have : IsProbabilityMeasure S.baseProbMeasure := S.isProbabilityMeasure_baseProbMeasure
  have hemb : MeasurableEmbedding (Subtype.val : S.base → X) :=
    MeasurableEmbedding.subtype_coe S.measurableSet_base
  have hπ : Measurable π_tilde := measurable_snoc_part' S hA
  have hTB_mp := S.measurePreserving_inducedEquiv hmp
  let G := S.goodBaseSet π_tilde δ M
  have hG_m : MeasurableSet G := S.measurableSet_goodBaseSet π_tilde hπ δ M
  have hP_m := (isMeasurableModZeroPartition_stagePartition S π_tilde hπ δ M).1
  have hP_disj := pairwise_disjoint_stagePartition S π_tilde δ M
  have hmul₀ : (M : ℝ≥0∞) * S.baseProbMeasure C₀ = (2 : ℝ≥0∞)⁻¹ := by
    rw [← hAlp.measure_iUnion_left hTB_mp, hμ₀]
  have hmul₁ : ((M + 1 : ℕ) : ℝ≥0∞) * S.baseProbMeasure C₁ = (2 : ℝ≥0∞)⁻¹ := by
    rw [← hAlp.measure_iUnion_right hTB_mp, hμ₁]
  have hC₀_pos : 0 < S.baseProbMeasure C₀ := by
    by_contra h0
    rw [nonpos_iff_eq_zero.mp (not_lt.mp h0), mul_zero] at hmul₀
    exact (ENNReal.inv_ne_zero.mpr (by norm_num)).symm hmul₀
  have hC₁_pos : 0 < S.baseProbMeasure C₁ := by
    by_contra h0
    rw [nonpos_iff_eq_zero.mp (not_lt.mp h0), mul_zero] at hmul₁
    exact (ENNReal.inv_ne_zero.mpr (by norm_num)).symm hmul₁
  obtain ⟨D⟩ := build_refinedBaseData hmp S hM1 hAlp hC₀_pos
  have hgcd' := refined_gcd_pos_ret hmp S π_tilde hπ δ M hAlp.1 hAlp.2.1 hC₀_pos hC₁_pos
    hInd₀ hInd₁ D
  let hMin' : ℕ := M * S.hMin
  let hMax' : ℕ := (M + 1) * S.hMax
  let badBase : Set X := D.base' \ Subtype.val '' G
  have hbadBase_m : MeasurableSet badBase := D.base'_m.diff (hemb.measurableSet_image.mpr hG_m)
  let badSlice : (r : ℕ) → (k : ℕ) → Set X := fun r k => e^[k] '' (badBase ∩ D.ret' ⁻¹' {r})
  have hbadSlice_m : ∀ r k, MeasurableSet (badSlice r k) := fun r k =>
    measurableSet_iterate_image' e k (hbadBase_m.inter (D.ret'_m (measurableSet_singleton r)))
  have hbadSlice_disj : ∀ {r₁ r₂ k₁ k₂ : ℕ}, k₁ < r₁ → k₂ < r₂ →
      (∃ x, x ∈ badSlice r₁ k₁ ∧ x ∈ badSlice r₂ k₂) → r₁ = r₂ ∧ k₁ = k₂ := by
    rintro r₁ r₂ k₁ k₂ hk₁ hk₂ ⟨x, ⟨b₁, ⟨hb₁, hr₁⟩, hx₁⟩, ⟨b₂, ⟨hb₂, hr₂⟩, hx₂⟩⟩
    have hr₁' : D.ret' b₁ = r₁ := hr₁
    have hr₂' : D.ret' b₂ = r₂ := hr₂
    have ⟨hb_eq, hk_eq⟩ := TowerStage.eq_of_ret_columns_eq e D.base' D.ret' D.ret'_spec
      hb₁.1 hb₂.1 (hr₁'.symm ▸ hk₁) (hr₂'.symm ▸ hk₂) (hx₁.trans hx₂.symm)
    exact ⟨hr₁'.symm.trans (hb_eq ▸ hr₂'), hk_eq⟩
  classical
  let part' : X → (Fin (n + 2) → Bool) := fun x =>
    if h : ∃ r ∈ Finset.Icc hMin' hMax', ∃ k : Fin r, x ∈ badSlice r k.1 then
      frob (Classical.choose h)
        (le_trans hMF (Finset.mem_Icc.mp (Classical.choose_spec h).1).1)
        (Classical.choose (Classical.choose_spec h).2)
    else π_tilde x
  have hpart'_bad : ∀ {r : ℕ} (hr : r ∈ Finset.Icc hMin' hMax') (k : Fin r) {x : X},
      x ∈ badSlice r k.1 → part' x = frob r (le_trans hMF (Finset.mem_Icc.mp hr).1) k := by
    intro r hr k x hx
    have hex : ∃ r' ∈ Finset.Icc hMin' hMax', ∃ k' : Fin r', x ∈ badSlice r' k'.1 :=
      ⟨r, hr, k, hx⟩
    simp only [part', dite_eq_left, hex]
    set r' := Classical.choose hex
    set k' := Classical.choose (Classical.choose_spec hex).2
    have hx' : x ∈ badSlice r' k'.1 := Classical.choose_spec (Classical.choose_spec hex).2
    have ⟨hreq, hkeq⟩ := hbadSlice_disj k'.2 k.2 ⟨x, hx', hx⟩
    subst hreq
    rw [show k' = k from Fin.ext hkeq]
  have hpart'_good : ∀ {b : X}, b ∈ D.base' → b ∉ badBase → ∀ {k : ℕ}, k < D.ret' b →
      part' (e^[k] b) = π_tilde (e^[k] b) := by
    intro b hb hng k hk
    have hno : ¬ ∃ r ∈ Finset.Icc hMin' hMax', ∃ k' : Fin r, e^[k] b ∈ badSlice r k'.1 := by
      rintro ⟨r, _, k', b', ⟨hb', hr'⟩, heq⟩
      have hr'' : D.ret' b' = r := hr'
      have ⟨hbeq, _⟩ := TowerStage.eq_of_ret_columns_eq e D.base' D.ret' D.ret'_spec
        hb'.1 hb (hr''.symm ▸ k'.2) hk heq
      exact hng (hbeq ▸ hb')
    simp only [part', hno, ↓reduceDIte]
  let BadTot : Set X := ⋃ r ∈ Finset.Icc hMin' hMax', ⋃ k : Fin r, badSlice r k.1
  have hBadTot_m : MeasurableSet BadTot :=
    Finset.measurableSet_biUnion _ fun r _ => MeasurableSet.iUnion fun k => hbadSlice_m r k.1
  have hpart'_m : Measurable part' := by
    refine measurable_to_discrete' fun a => ?_
    have heq : part' ⁻¹' {a} =
        (π_tilde ⁻¹' {a} ∩ BadTotᶜ) ∪
        ⋃ r ∈ Finset.Icc hMin' hMax',
          ⋃ k : Fin r,
            if h : r ∈ Finset.Icc hMin' hMax' ∧
                frob r (le_trans hMF (Finset.mem_Icc.mp (by assumption)).1) k = a then
              badSlice r k.1
            else ∅ := by
      ext x
      simp only [mem_preimage, mem_union, mem_inter_iff, mem_compl_iff, mem_iUnion]
      by_cases hbad : x ∈ BadTot
      · have hbad' : ∃ r ∈ Finset.Icc hMin' hMax', ∃ k : Fin r, x ∈ badSlice r k.1 := by
          simpa [BadTot] using hbad
        obtain ⟨r, hr, k, hx⟩ := hbad'
        rw [mem_singleton_iff, hpart'_bad hr k hx]
        constructor
        · intro ha
          right; refine ⟨r, hr, k, ?_⟩
          have hcond : r ∈ Finset.Icc hMin' hMax' ∧
              frob r (le_trans hMF (Finset.mem_Icc.mp hr).1) k = a := ⟨hr, ha⟩
          simp only [hcond]; exact hx
        · rintro (⟨_, hnb⟩ | ⟨r', hr', k', hx'⟩)
          · exact False.elim (hnb hbad)
          · split_ifs at hx' with hcond
            · have ⟨hreq, hkeq⟩ := hbadSlice_disj k'.2 k.2 ⟨x, hx', hx⟩
              subst hreq
              rw [show k = k' from (Fin.ext hkeq).symm]; exact hcond.2
            · exact False.elim hx'
      · have hno : ¬ ∃ r ∈ Finset.Icc hMin' hMax', ∃ k : Fin r, x ∈ badSlice r k.1 := by
          simpa [BadTot] using hbad
        rw [mem_singleton_iff]
        have hpx : part' x = π_tilde x := by simp only [part', hno, ↓reduceDIte]
        rw [hpx]
        constructor
        · intro ha; exact Or.inl ⟨ha, hbad⟩
        · rintro (⟨ha, _⟩ | ⟨r', hr', k', hx'⟩)
          · exact ha
          · split_ifs at hx' with hcond
            · exact False.elim (hno ⟨r', hr', k', hx'⟩)
            · exact False.elim hx'
    rw [heq]
    refine (hπ (measurableSet_singleton a) |>.inter hBadTot_m.compl).union
      (MeasurableSet.iUnion fun r => MeasurableSet.iUnion fun _ =>
        MeasurableSet.iUnion fun k => ?_)
    split_ifs
    · exact hbadSlice_m r k.1
    · exact MeasurableSet.empty
  have hcol_unif : ∀ b ∈ D.base', ∀ L ≤ n + 2, ∀ w : Fin L → (Fin (n + 2) → Bool),
      |subwordFreq (itineraryWord e part' (D.ret' b) b) w -
        μ.real (wordCylinder e π_tilde L w)| ≤ δ := by
    intro b hb L hL w
    by_cases hbad : b ∈ badBase
    · have hword : itineraryWord e part' (D.ret' b) b =
          frob (D.ret' b) (le_trans hMF (D.ret'_bounds b hb).1) := by
        funext i
        exact hpart'_bad (Finset.mem_Icc.mpr (D.ret'_bounds b hb)) i ⟨b, ⟨hbad, rfl⟩, rfl⟩
      rw [hword]
      exact hfrob_freq (D.ret' b) (le_trans hMF (D.ret'_bounds b hb).1) L hL w
    · have hword : itineraryWord e part' (D.ret' b) b = itineraryWord e π_tilde (D.ret' b) b := by
        funext i; exact hpart'_good hb hbad i.2
      rw [hword]
      have hxb : b ∈ S.base := D.base'_sub_base hb
      have hbG : (⟨b, hxb⟩ : S.base) ∈ G := by
        by_contra hng
        exact hbad ⟨hb, fun ⟨b', hb'G, hEq⟩ =>
          hng ((Subtype.ext hEq : b' = ⟨b, hxb⟩) ▸ hb'G)⟩
      have hLfin := hbG ⟨L, Nat.lt_succ_of_le hL⟩ w
      by_cases hc0 : (⟨b, hxb⟩ : S.base) ∈ C₀
      · rw [D.ret'_C₀ ⟨b, hxb⟩ hc0]; exact hLfin.1
      · rw [D.ret'_notC₀ ⟨b, hxb⟩ hc0]; exact hLfin.2
  have hcol_cat : ∀ b ∈ D.base',
      IsConcatOf S.columnSet
        (fun i : Fin (D.ret' b) => Fin.init (itineraryWord e part' (D.ret' b) b i)) := by
    intro b hb
    by_cases hbad : b ∈ badBase
    · have hword : (fun i : Fin (D.ret' b) => Fin.init (itineraryWord e part' (D.ret' b) b i)) =
          (fun i : Fin (D.ret' b) =>
            Fin.init (frob (D.ret' b) (le_trans hMF (D.ret'_bounds b hb).1) i)) := by
        funext i; congr 1
        exact hpart'_bad (Finset.mem_Icc.mpr (D.ret'_bounds b hb)) i ⟨b, ⟨hbad, rfl⟩, rfl⟩
      rw [hword]
      exact hfrob_cat (D.ret' b) (le_trans hMF (D.ret'_bounds b hb).1)
    · have hword : (fun i : Fin (D.ret' b) => Fin.init (itineraryWord e part' (D.ret' b) b i)) =
          (fun i : Fin (D.ret' b) => Fin.init (itineraryWord e π_tilde (D.ret' b) b i)) := by
        funext i; congr 1; exact hpart'_good hb hbad i.2
      rw [hword]
      have hxb : b ∈ S.base := D.base'_sub_base hb
      by_cases hc0 : (⟨b, hxb⟩ : S.base) ∈ C₀
      · rw [D.ret'_C₀ ⟨b, hxb⟩ hc0]; exact S.isConcatOf_init_itineraryWord_retSum A M ⟨b, hxb⟩
      · rw [D.ret'_notC₀ ⟨b, hxb⟩ hc0]
        exact S.isConcatOf_init_itineraryWord_retSum A (M + 1) ⟨b, hxb⟩
  have hdiff_lt : μ.real {x | part' x ≠ π_tilde x} < ε := by
    have hdiff_sub : {x | part' x ≠ π_tilde x} ⊆ BadTot := by
      intro x hx; by_contra hnb
      have hno : ¬ ∃ r ∈ Finset.Icc hMin' hMax', ∃ k : Fin r, x ∈ badSlice r k.1 := by
        simpa [BadTot] using hnb
      exact hx (by simp only [part', hno, ↓reduceDIte])
    let badC₀ : Set S.base := C₀ ∩ Gᶜ
    let badC₁ : Set S.base := C₁ ∩ Gᶜ
    have hBadTot_sub : BadTot ⊆
        (⋃ k ∈ Finset.range (M * S.hMax), e^[k] '' (Subtype.val '' badC₀)) ∪
        (⋃ k ∈ Finset.range ((M + 1) * S.hMax), e^[k] '' (Subtype.val '' badC₁)) := by
      intro x hx
      simp only [BadTot, mem_iUnion] at hx
      obtain ⟨r, _, k, b, ⟨⟨hb_base', hb_ng⟩, hr⟩, rfl⟩ := hx
      have hr' : D.ret' b = r := hr
      have hxb : b ∈ S.base := D.base'_sub_base hb_base'
      have hb_notG : (⟨b, hxb⟩ : S.base) ∈ Gᶜ := fun hg => hb_ng ⟨⟨b, hxb⟩, hg, rfl⟩
      have hb_base'_eq : b ∈ Subtype.val '' (C₀ ∪ C₁) ∩ D.dom' := D.base'_eq ▸ hb_base'
      have hb_union : (⟨b, hxb⟩ : S.base) ∈ C₀ ∪ C₁ := by
        rcases hb_base'_eq.1 with ⟨b', hb', hEq⟩
        exact (Subtype.ext hEq : b' = ⟨b, hxb⟩) ▸ hb'
      rcases hb_union with hc0 | hc1
      · left
        have hklt : k.1 < M * S.hMax := by
          have h1 : r = S.retSum M ⟨b, hxb⟩ := hr'.symm.trans (D.ret'_C₀ ⟨b, hxb⟩ hc0)
          have h2 := (S.retSum_bounds M ⟨b, hxb⟩).2
          have := k.2; omega
        exact mem_iUnion₂.mpr ⟨k.1, Finset.mem_range.mpr hklt, b,
          ⟨⟨b, hxb⟩, ⟨hc0, hb_notG⟩, rfl⟩, rfl⟩
      · right
        have hnot0 : (⟨b, hxb⟩ : S.base) ∉ C₀ :=
          fun hc0 => D.C₀_C₁_disj ⟨b, hxb⟩ hb_base'_eq.2 hc0 hc1
        have hklt : k.1 < (M + 1) * S.hMax := by
          have h1 : r = S.retSum (M + 1) ⟨b, hxb⟩ := hr'.symm.trans (D.ret'_notC₀ ⟨b, hxb⟩ hnot0)
          have h2 := (S.retSum_bounds (M + 1) ⟨b, hxb⟩).2
          have := k.2; omega
        exact mem_iUnion₂.mpr ⟨k.1, Finset.mem_range.mpr hklt, b,
          ⟨⟨b, hxb⟩, ⟨hc1, hb_notG⟩, rfl⟩, rfl⟩
    let falseIdx : Finset (StagePartIdx S.hMax M) := Finset.univ.filter fun i => i.1 = false
    have hGc_eq : Gᶜ = ⋃ i ∈ falseIdx, stagePartition S π_tilde δ M i := by
      ext b
      simp only [mem_compl_iff, mem_iUnion, falseIdx, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hng
        have ha : S.retSum M b < (M + 1) * S.hMax + 1 := by
          have := (S.retSum_bounds M b).2; have := S.hMin_le_hMax; nlinarith
        have hb : S.retSum (M + 1) b < (M + 1) * S.hMax + 1 := by
          have := (S.retSum_bounds (M + 1) b).2; omega
        exact ⟨(false, ⟨S.retSum M b, ha⟩, ⟨S.retSum (M + 1) b, hb⟩), rfl, ⟨⟨hng, rfl⟩, rfl⟩⟩
      · rintro ⟨⟨flag, _, _⟩, hfl, ⟨⟨hmem, _⟩, _⟩⟩
        have : flag = false := hfl; subst this; exact hmem
    have hbadC₀_meas : S.baseProbMeasure badC₀ = S.baseProbMeasure C₀ * S.baseProbMeasure Gᶜ := by
      rw [show badC₀ = C₀ ∩ Gᶜ from rfl, hGc_eq]
      exact indep_biUnion_of_isIndepOfPartition hAlp.1 hP_m hP_disj hInd₀ falseIdx
    have hbadC₁_meas : S.baseProbMeasure badC₁ = S.baseProbMeasure C₁ * S.baseProbMeasure Gᶜ := by
      rw [show badC₁ = C₁ ∩ Gᶜ from rfl, hGc_eq]
      exact indep_biUnion_of_isIndepOfPartition hAlp.2.1 hP_m hP_disj hInd₁ falseIdx
    have hbase_le : μ S.base ≤ 1 := (measure_mono (subset_univ _)).trans_eq measure_univ
    have hbound : ∀ (K : ℕ) (B : Set S.base), MeasurableSet B →
        (K : ℝ≥0∞) * S.baseProbMeasure B = (2 : ℝ≥0∞)⁻¹ →
        S.baseProbMeasure (B ∩ Gᶜ) = S.baseProbMeasure B * S.baseProbMeasure Gᶜ →
        μ (⋃ k ∈ Finset.range (K * S.hMax), e^[k] '' (Subtype.val '' (B ∩ Gᶜ))) ≤
          (S.hMax : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ * S.baseProbMeasure Gᶜ := fun K B hBm hKm hBind => by
      calc μ (⋃ k ∈ Finset.range (K * S.hMax), e^[k] '' (Subtype.val '' (B ∩ Gᶜ)))
          ≤ ∑ k ∈ Finset.range (K * S.hMax), μ (e^[k] '' (Subtype.val '' (B ∩ Gᶜ))) :=
            measure_biUnion_finset_le _ _
        _ = ∑ _k ∈ Finset.range (K * S.hMax), μ (Subtype.val '' (B ∩ Gᶜ)) :=
            Finset.sum_congr rfl fun k _ => measure_image_iterate_eq' hmp k
              (hemb.measurableSet_image.mpr (hBm.inter hG_m.compl))
        _ = ((K * S.hMax : ℕ) : ℝ≥0∞) * μ (Subtype.val '' (B ∩ Gᶜ)) := by
            simp [Finset.sum_const, Finset.card_range]
        _ = (K : ℝ≥0∞) * (S.hMax : ℝ≥0∞) *
              (μ S.base * (S.baseProbMeasure B * S.baseProbMeasure Gᶜ)) := by
            rw [Nat.cast_mul, S.measure_image_val_eq (hBm.inter hG_m.compl), hBind]
        _ ≤ (K : ℝ≥0∞) * (S.hMax : ℝ≥0∞) *
              (1 * (S.baseProbMeasure B * S.baseProbMeasure Gᶜ)) := by gcongr
        _ = (S.hMax : ℝ≥0∞) * ((K : ℝ≥0∞) * S.baseProbMeasure B) * S.baseProbMeasure Gᶜ := by ring
        _ = (S.hMax : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ * S.baseProbMeasure Gᶜ := by rw [hKm]
    have hle_tot : μ BadTot ≤ (S.hMax : ℝ≥0∞) * S.baseProbMeasure Gᶜ := by
      calc μ BadTot
          ≤ μ ((⋃ k ∈ Finset.range (M * S.hMax), e^[k] '' (Subtype.val '' badC₀)) ∪
              (⋃ k ∈ Finset.range ((M + 1) * S.hMax), e^[k] '' (Subtype.val '' badC₁))) :=
            measure_mono hBadTot_sub
        _ ≤ μ (⋃ k ∈ Finset.range (M * S.hMax), e^[k] '' (Subtype.val '' badC₀)) +
            μ (⋃ k ∈ Finset.range ((M + 1) * S.hMax), e^[k] '' (Subtype.val '' badC₁)) :=
            measure_union_le _ _
        _ ≤ (S.hMax : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ * S.baseProbMeasure Gᶜ +
            (S.hMax : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ * S.baseProbMeasure Gᶜ :=
            add_le_add (hbound M C₀ hAlp.1 hmul₀ hbadC₀_meas)
              (hbound (M + 1) C₁ hAlp.2.1 hmul₁ hbadC₁_meas)
        _ = (S.hMax : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹) * S.baseProbMeasure Gᶜ := by ring
        _ = (S.hMax : ℝ≥0∞) * S.baseProbMeasure Gᶜ := by rw [ENNReal.inv_two_add_inv_two, mul_one]
    have hreal_le : μ.real {x | part' x ≠ π_tilde x} ≤
        (S.hMax : ℝ) * S.baseProbMeasure.real Gᶜ := by
      have hfin : (S.hMax : ℝ≥0∞) * S.baseProbMeasure Gᶜ ≠ ⊤ :=
        ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (measure_ne_top _ _)
      have := ENNReal.toReal_mono hfin ((measure_mono hdiff_sub).trans hle_tot)
      simpa only [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_natCast] using this
    have hhMax_pos : (0 : ℝ) < (S.hMax : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le S.hMin_pos S.hMin_le_hMax)
    calc μ.real {x | part' x ≠ π_tilde x}
        ≤ (S.hMax : ℝ) * S.baseProbMeasure.real Gᶜ := hreal_le
      _ < (S.hMax : ℝ) * (ε / (S.hMax : ℝ)) := by gcongr
      _ = ε := mul_div_cancel₀ ε hhMax_pos.ne'
  refine ⟨{
    dom := D.dom', measurableSet_dom := D.dom'_m, mapsTo_dom := D.dom'_fwd,
    mapsTo_symm_dom := D.dom'_bwd, measure_dom_compl := D.dom'_compl, base := D.base',
    measurableSet_base := D.base'_m, base_subset_dom := D.base'_eq ▸ inter_subset_right,
    measure_base_pos := D.base'_pos, hMin := hMin', hMax := hMax',
    hMin_pos := Nat.mul_pos hM1 S.hMin_pos,
    hMin_le_hMax := Nat.mul_le_mul (Nat.le_succ M) S.hMin_le_hMax,
    ret := D.ret', measurable_ret := D.ret'_m, ret_bounds := D.ret'_bounds,
    ret_spec := D.ret'_spec, dom_covered := D.dom'_cov, gcd_pos_ret := hgcd',
    part := part', measurable_part := hpart'_m,
    targetFreq := fun L w => μ.real (wordCylinder e π_tilde L w),
    targetFreq_bounds := fun L w => ⟨measureReal_nonneg, measureReal_le_one_prob' _⟩,
    errBound := δ, errBound_pos := hδ, column_uniform := hcol_unif
  }, D.dom'_sub, D.base'_sub_base, hMH, rfl, rfl, hdiff_lt, hcol_cat⟩

/-- **Inductive Nested Alpern Tower Upgrade Theorem**: given an aperiodic ergodic measurable
automorphism `e : X ≃ᵐ X` on a standard Borel probability space `(X, μ)`, a level-`n` bounded-return
tower stage `S`, a measurable binary map `A : X → Bool`, target minimum height `Htarget`,
frequency tolerance `δ > 0`, and modification tolerance `ε > 0`, there exists a level-`(n + 1)`
bounded-return tower stage `S'` refining `S` (`S'.dom ⊆ S.dom`, `S'.base ⊆ S.base`,
`Htarget ≤ S'.hMin`) with error bound `δ`, cylinder target frequencies for
`π_tilde x := Fin.snoc (S.part x) (A x)`, modification measure `< ε`, and exact projected column
concatenation in `S.columnSet`. -/
theorem exists_next_towerStage [StandardBorelSpace X]
    (e : X ≃ᵐ X) (μ : Measure X) [IsProbabilityMeasure μ]
    (herg : Ergodic e μ) (hap : RokhlinTowerUniformPartitions.IsAperiodic e μ)
    {n : ℕ} (S : TowerStage e μ n)
    (A : X → Bool) (hA : Measurable A)
    (Htarget : ℕ) (δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε) :
    let π_tilde : X → (Fin (n + 2) → Bool) := fun x => Fin.snoc (S.part x) (A x)
    ∃ S' : TowerStage e μ (n + 1),
      S'.dom ⊆ S.dom ∧
      S'.base ⊆ S.base ∧
      Htarget ≤ S'.hMin ∧
      S'.errBound = δ ∧
      S'.targetFreq = (fun L w => μ.real (wordCylinder e π_tilde L w)) ∧
      μ.real {x | S'.part x ≠ π_tilde x} < ε ∧
      ∀ b ∈ S'.base,
        IsConcatOf S.columnSet
          (fun i : Fin (S'.ret b) => Fin.init (itineraryWord e S'.part (S'.ret b) b i)) := by
  intro π_tilde
  have hπ : Measurable π_tilde := measurable_snoc_part' S hA
  obtain ⟨F, _, hF⟩ := S.exists_frobWord_family herg A hA δ hδ
  have hhMax_pos : (0 : ℝ) < (S.hMax : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le S.hMin_pos S.hMin_le_hMax)
  obtain ⟨M, hM_ge, hbad_lt⟩ :=
    S.exists_good_alpern_height herg π_tilde hπ (max Htarget F) δ (ε / (S.hMax : ℝ))
      hδ (div_pos hε hhMax_pos)
  have hM1 : 1 ≤ M := le_trans (le_max_left _ _) hM_ge
  have hMH : Htarget ≤ M * S.hMin :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hM_ge))
      (Nat.le_mul_of_pos_right M S.hMin_pos)
  have hMF : F ≤ M * S.hMin :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hM_ge))
      (Nat.le_mul_of_pos_right M S.hMin_pos)
  have : IsProbabilityMeasure S.baseProbMeasure := S.isProbabilityMeasure_baseProbMeasure
  have : MeasureTheory.IsAperiodic S.inducedEquiv S.baseProbMeasure :=
    S.isAperiodic_inducedEquiv herg hap
  have hP := isMeasurableModZeroPartition_stagePartition S π_tilde hπ δ M
  obtain ⟨C₀, C₁, hAlp, hInd₀, hInd₁, hμ₀, hμ₁⟩ :=
    MeasureTheory.exists_indep_alpernMultitower_half_of_ergodic
      (S.ergodic_inducedEquiv herg) hM1 hP
  exact exists_next_towerStage_of_alpern herg.toMeasurePreserving S A hA Htarget F M δ ε hδ
    hM1 hMH hMF hbad_lt
    (fun R hR => Classical.choose (hF R hR))
    (fun R hR => (Classical.choose_spec (hF R hR)).1)
    (fun R hR => (Classical.choose_spec (hF R hR)).2)
    C₀ C₁ hAlp hInd₀ hInd₁ hμ₀ hμ₁

end InductiveUpgrade

end PaperLib.Dynamics.Ergodic.JewettKriegerFdn.NestedAlpernTowers
