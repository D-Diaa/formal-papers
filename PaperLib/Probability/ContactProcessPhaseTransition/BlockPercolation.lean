module

public import PaperLib.Probability.ContactProcessPhaseTransition.BgBlockRenorm
public import PaperLib.Probability.ContactProcessPhaseTransition.PhaseTransition

/-!
# Oriented Percolation Block Embedding on `SimpleGraph.intLatticeGraph d`

This module embeds the fixed-time space-time block renormalization estimate
(`BgBlockRenorm.exists_fixedTime_blockRenormalization`) into `OrientedContour` Peierls
contours via a $10$-color decoupled block construction (`orientedPercolation_blockSurvival`),
together with measurable finite-list selection (`firstSat`) and finite-seed global survival
decomposition (`globalSurvivalEvent_finset_subset_biUnion`).
-/

open Combinatorics.Grid Finset Filter MeasureTheory Measure SimpleGraph
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory
@[expose] public section
noncomputable section

section Helpers

/-- First element of a list satisfying `P`, defaulting to `dflt`. -/
def firstSat {α : Type*} (dflt : α) : List α → (α → Prop) → α
  | [], _ => dflt
  | a :: l, P => by classical exact if P a then a else firstSat dflt l P

/-- `firstSat` stays inside any `Finset` containing `dflt` and all list elements. -/
theorem firstSat_mem {α : Type*} {dflt : α} {l : List α} {s : Finset α} {P : α → Prop}
    (hd : dflt ∈ s) (hl : ∀ a ∈ l, a ∈ s) : firstSat dflt l P ∈ s := by
  induction l with
  | nil => exact hd
  | cons a rest ih =>
    dsimp only [firstSat]
    split_ifs
    · exact hl a List.mem_cons_self
    · exact ih fun b hb ↦ hl b (List.mem_cons_of_mem a hb)

/-- If some list element satisfies `P`, then `firstSat` satisfies `P`. -/
theorem firstSat_spec {α : Type*} {dflt : α} {l : List α} {P : α → Prop}
    (hex : ∃ a ∈ l, P a) : P (firstSat dflt l P) := by
  induction l with
  | nil => obtain ⟨_, h, _⟩ := hex; simp at h
  | cons a rest ih =>
    dsimp only [firstSat]
    split_ifs with ha
    · exact ha
    · obtain ⟨b, hb, hPb⟩ := hex
      rcases List.mem_cons.mp hb with rfl | hrest
      · exact absurd hPb ha
      · exact ih ⟨b, hrest, hPb⟩

/-- Pointwise congruence for `firstSat` along the list elements. -/
theorem firstSat_congr {α : Type*} (dflt : α) (l : List α) {P Q : α → Prop}
    (h : ∀ a ∈ l, P a ↔ Q a) : firstSat dflt l P = firstSat dflt l Q := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    have ha := h a List.mem_cons_self
    have hrest := ih fun b hb ↦ h b (List.mem_cons_of_mem a hb)
    dsimp only [firstSat]
    by_cases hP : P a
    · simp only [hP, ha.mp hP, ↓reduceIte]
    · simp only [hP, mt ha.mpr hP, ↓reduceIte, hrest]

/-- Measurability of the fiber `{ω | firstSat dflt l (P · ω) = y}`. -/
theorem measurableSet_firstSat_eq {Ω : Type*} [MeasurableSpace Ω] {α : Type*}
    (dflt : α) (l : List α) (P : α → Ω → Prop) (hP : ∀ a ∈ l, MeasurableSet {ω | P a ω})
    (y : α) : MeasurableSet {ω | firstSat dflt l (fun a ↦ P a ω) = y} := by
  induction l with
  | nil =>
    by_cases h : dflt = y <;> simp [firstSat, h]
  | cons a rest ih =>
    have heq : {ω | firstSat dflt (a :: rest) (fun b ↦ P b ω) = y} =
        ({ω | P a ω} ∩ {ω | a = y}) ∪
          ({ω | P a ω}ᶜ ∩ {ω | firstSat dflt rest (fun b ↦ P b ω) = y}) := by
      ext ω
      dsimp only [firstSat, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq]
      by_cases hPa : P a ω <;> simp [hPa]
    rw [heq]
    have hPa_m : MeasurableSet {ω | P a ω} := hP a List.mem_cons_self
    have hconst : MeasurableSet {ω : Ω | a = y} := by
      by_cases h : a = y <;> simp [h]
    exact (hPa_m.inter hconst).union
      (hPa_m.compl.inter (ih fun b hb ↦ hP b (List.mem_cons_of_mem a hb)))

private lemma chain_coord_bound : ∀ (l : List (ℤ × ℤ)) (u : ℤ × ℤ),
    l.head? = some u →
    List.IsChain (fun a b : ℤ × ℤ ↦ (b.1 - a.1).natAbs + (b.2 - a.2).natAbs = 1) l →
    ∀ p ∈ l, (p.1 - u.1).natAbs ≤ l.length ∧ (p.2 - u.2).natAbs ≤ l.length
  | [], _, h, _, _, _ => by simp at h
  | a :: rest, u, h, hc, p, hp => by
    simp only [List.head?_cons, Option.some.injEq] at h; subst h
    rcases List.mem_cons.mp hp with rfl | hrest
    · simp
    · cases rest with
      | nil => simp at hrest
      | cons b bs =>
        rw [List.isChain_cons_cons] at hc
        have hstep := hc.1
        have ih := chain_coord_bound (b :: bs) b rfl hc.2 p hrest
        simp only [List.length_cons] at ih ⊢
        omega

private lemma finite_anchorDualContours' (k : ℕ) : (anchorDualContours k).Finite := by
  let B : Finset ℤ := Finset.Icc (-(2 * (k : ℤ) + 2)) (2 * (k : ℤ) + 2)
  let T := Fin (2 * k + 1) → ↥(B : Set ℤ) × ↥(B : Set ℤ)
  have hmem_B {c : List (ℤ × ℤ)} (hc : c ∈ anchorDualContours k) (i : Fin (2 * k + 1)) :
      (c[i.1]'(by rw [(mem_anchorDualContours_iff.mp hc).1]; exact i.2)).1 ∈ B ∧
      (c[i.1]'(by rw [(mem_anchorDualContours_iff.mp hc).1]; exact i.2)).2 ∈ B := by
    obtain ⟨hlen, hhd, _, _, _, hchain, _⟩ := mem_anchorDualContours_iff.mp hc
    have hi : i.1 < c.length := by rw [hlen]; exact i.2
    have hb := chain_coord_bound c (0, 1) hhd hchain (c[i.1]'hi) (List.getElem_mem hi)
    rw [hlen] at hb
    simp only [B, Finset.mem_Icc]
    omega
  let f : anchorDualContours k → T := fun c i ↦
    let p := c.1[i.1]'(by rw [(mem_anchorDualContours_iff.mp c.2).1]; exact i.2)
    (⟨p.1, Finset.mem_coe.mpr (hmem_B c.2 i).1⟩, ⟨p.2, Finset.mem_coe.mpr (hmem_B c.2 i).2⟩)
  have hinj : Function.Injective f := by
    intro c₁ c₂ heq
    apply Subtype.ext
    have h1 := (mem_anchorDualContours_iff.mp c₁.2).1
    have h2 := (mem_anchorDualContours_iff.mp c₂.2).1
    refine List.ext_getElem (h1.trans h2.symm) fun i hi₁ _ ↦ ?_
    have hi : i < 2 * k + 1 := h1 ▸ hi₁
    have hfi := congrFun heq ⟨i, hi⟩
    exact Prod.ext (congrArg (fun q ↦ q.1.1) hfi) (congrArg (fun q ↦ q.2.1) hfi)
  exact Set.finite_coe_iff.mp (Finite.of_injective f hinj)

private lemma ballStreams_disjoint_of_two_mul_lt_dist {d R : ℕ} {x₁ x₂ : Fin d → ℤ}
    (hdist : 2 * R < intLInfDist x₁ x₂) :
    Disjoint (ballStreams x₁ R) (ballStreams x₂ R) := by
  refine Finset.disjoint_left.mpr fun idx h1 h2 ↦ ?_
  have hmem : ∀ v : Fin d → ℤ, v ∈ intLInfBall x₁ R → v ∈ intLInfBall x₂ R → False := by
    intro v hv₁ hv₂
    have h₁ : intLInfDist x₁ v ≤ R := mem_intLInfBall.mp hv₁
    have h₂ : intLInfDist v x₂ ≤ R := intLInfDist_le_iff.mpr fun j ↦ by
      have := intLInfDist_le_iff.mp (mem_intLInfBall.mp hv₂) j; omega
    have htri := intLInfDist_triangle x₁ v x₂
    omega
  rcases idx with v | ⟨u, _⟩
  · exact hmem v (mem_ballStreams.mp h1) (mem_ballStreams.mp h2)
  · exact hmem u (mem_ballStreams.mp h1).1 (mem_ballStreams.mp h2).1

private lemma intLInfDist_zsmul_sub_ge {d : ℕ} {v₁ v₂ : Fin d → ℤ} {c : ℤ} {m : ℕ}
    (hsep : m ≤ intLInfDist v₁ v₂) :
    c.natAbs * m ≤ intLInfDist (c • v₁) (c • v₂) := by
  by_contra hlt
  push Not at hlt
  rcases eq_or_ne c 0 with rfl | hc
  · simp at hlt
  have hcoord (j : Fin d) : (v₁ j - v₂ j).natAbs < m := by
    have h1 := intLInfDist_le_iff.mp (le_refl (intLInfDist (c • v₁) (c • v₂))) j
    have hmul : (c * (v₁ j - v₂ j)).natAbs = c.natAbs * (v₁ j - v₂ j).natAbs :=
      Int.natAbs_mul c (v₁ j - v₂ j)
    have hsub : (c • v₁) j - (c • v₂) j = c * (v₁ j - v₂ j) := by
      simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [hsub, hmul] at h1
    have hc_pos : 0 < c.natAbs := Int.natAbs_pos.mpr hc
    nlinarith
  have hle : intLInfDist v₁ v₂ ≤ m - 1 :=
    intLInfDist_le_iff.mpr fun j ↦ by have := hcoord j; omega
  have hm_pos : 0 < m := by
    by_contra h0; push Not at h0
    have hm0 : m = 0 := by omega
    rw [hm0, mul_zero] at hlt; omega
  omega

private lemma exists_color_card_ge {S : Finset (ℕ × ℕ)} :
    ∃ c ∈ Finset.range 10, S.card ≤ 10 * (S.filter fun z ↦ z.1 % 10 = c).card := by
  by_contra hall
  push Not at hall
  have hsum : S.card = ∑ c ∈ Finset.range 10, (S.filter fun z ↦ z.1 % 10 = c).card :=
    Finset.card_eq_sum_card_fiberwise fun z _ ↦ Finset.mem_range.mpr (Nat.mod_lt z.1 (by omega))
  have hlt : ∑ c ∈ Finset.range 10, 10 * (S.filter fun z ↦ z.1 % 10 = c).card <
      ∑ _c ∈ Finset.range 10, S.card :=
    Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) hall
  rw [← Finset.mul_sum, ← hsum, Finset.sum_const, Finset.card_range, smul_eq_mul] at hlt
  omega

private lemma isChain_orientedQuadStep_add :
    ∀ (l : List (ℕ × ℕ)) (i : ℕ) (hi : i < l.length),
      List.IsChain OrientedQuadStep l →
      (l[i]'hi).1 + (l[i]'hi).2 = (l[0]'(by omega)).1 + (l[0]'(by omega)).2 + i
  | [], _, hi, _ => by simp at hi
  | a :: rest, 0, _, _ => by simp
  | a :: [], i + 1, hi, _ => by simp at hi
  | a :: b :: rest, i + 1, hi, hc => by
    rw [List.isChain_cons_cons] at hc
    have ih := isChain_orientedQuadStep_add (b :: rest) i (by simp at hi ⊢; omega) hc.2
    have hstep := hc.1.add_eq
    simp only [List.getElem_cons_succ, List.getElem_cons_zero] at ih ⊢
    omega

/-- Global survival from a finite set implies global survival from at least one seed vertex. -/
theorem globalSurvivalEvent_finset_subset_biUnion {V : Type*} (G : SimpleGraph V) (rate : ℝ)
    (A : Finset V) :
    globalSurvivalEvent G rate (A : Set V) ⊆ ⋃ u ∈ A, globalSurvivalEvent G rate {u} := by
  intro ω hω
  by_contra hnot
  simp only [Set.mem_iUnion, exists_prop, not_exists, not_and] at hnot
  have hex (u : V) (hu : u ∈ A) :
      ∃ t : ℝ, 0 ≤ t ∧ (canonicalHarrisEnv rate ω).infectedSet G rate {u} t = ∅ := by
    have h := hnot u hu
    rw [mem_globalSurvivalEvent_iff] at h
    push Not at h
    obtain ⟨t, ht, hempty⟩ := h
    exact ⟨t, ht, hempty⟩
  choose t_ext ht_nn ht_empty using hex
  let T : ℝ := ∑ u ∈ A.attach, t_ext u.1 u.2
  have hT_nn : 0 ≤ T := Finset.sum_nonneg fun u _ ↦ ht_nn u.1 u.2
  obtain ⟨v, hv⟩ := hω T hT_nn
  obtain ⟨u, huA, hp⟩ := (HarrisEnv.mem_infectedSet ..).mp hv
  have huA' : u ∈ A := Finset.mem_coe.mp huA
  have hle : t_ext u huA' ≤ T :=
    Finset.single_le_sum (fun x _ ↦ ht_nn x.1 x.2) (Finset.mem_attach A ⟨u, huA'⟩)
  obtain ⟨w, hpw, _⟩ := (HarrisEnv.hasOpenPath_iff_exists_mid (ht_nn u huA') hle).mp hp
  have hw : w ∈ (canonicalHarrisEnv rate ω).infectedSet G rate {u} (t_ext u huA') :=
    (HarrisEnv.mem_infectedSet ..).mpr ⟨u, Set.mem_singleton u, hpw⟩
  rw [ht_empty u huA'] at hw
  exact hw

end Helpers

/-! ### Oriented Percolation Block Embedding -/

section OrientedBlockEmbedding

/-- **Oriented percolation block survival**: given fixed-time `boxSubgraph d (9 * L)` steering to
two separated targets `v₁, v₂ ∈ intLInfBall 0 (4 * L)` (`intLInfDist v₁ v₂ ≥ 2 * L`) with failure
probability at most `(min (1 / 32) (γ / 32)) ^ 20 / 2`, a $10$-color decoupled Peierls contour
argument produces an infinite oriented chain of infected `n`-balls with probability at least
`1 - γ`. -/
theorem orientedPercolation_blockSurvival {d n L T_macro : ℕ}
    (hL : 1 ≤ L) (hnL : n + 1 ≤ L) {r γ : ℝ} (hγ : 0 < γ)
    {v₁ v₂ : Fin d → ℤ}
    (hsep : 2 * L ≤ intLInfDist v₁ v₂)
    (hblock : ∀ y ∈ intLInfBall (0 : Fin d → ℤ) L,
      ∀ v ∈ ({v₁, v₂} : Finset (Fin d → ℤ)),
        1 - (min (1 / 32) (γ / 32)) ^ 20 / 2 ≤
          (contactGraphicalMeasure (Fin d → ℤ)).real
            {ω | ∃ z ∈ intLInfBall v L,
              (intLInfBall z n : Set (Fin d → ℤ)) ⊆
                (canonicalHarrisEnv r ω).infectedSet (boxSubgraph d (9 * L)) r
                  (intLInfBall y n : Set (Fin d → ℤ)) (T_macro : ℝ)}) :
    1 - γ ≤ (contactGraphicalMeasure (Fin d → ℤ)).real
      {ω | ∀ M : ℕ, ∃ f : Fin (M + 1) → ℕ × ℕ,
        f 0 = (0, 0) ∧
        (∀ m : Fin M, OrientedQuadStep (f m.castSucc) (f m.succ)) ∧
        ∀ m : Fin (M + 1), ∃ y ∈ intLInfBall (0 : Fin d → ℤ) L,
          (intLInfBall (((f m).1 : ℤ) • v₁ + ((f m).2 : ℤ) • v₂ + y) n : Set (Fin d → ℤ)) ⊆
            (canonicalHarrisEnv r ω).infectedSet (intLatticeGraph d) r
              (intLInfBall (0 : Fin d → ℤ) n : Set (Fin d → ℤ))
              (((m.1 * T_macro : ℕ) : ℝ))} := by
  classical
  let μ := contactGraphicalMeasure (Fin d → ℤ)
  let G := intLatticeGraph d
  let Gbox := boxSubgraph d (9 * L)
  let ε₀ : ℝ := min (1 / 32) (γ / 32)
  have hε₀_pos : 0 < ε₀ := lt_min (by norm_num) (by positivity)
  have hε₀_le32 : ε₀ ≤ 1 / 32 := min_le_left _ _
  have hε₀_leγ : ε₀ ≤ γ / 32 := min_le_right _ _
  let η : ℝ := ε₀ ^ 20 / 2
  let x (z : ℕ × ℕ) : Fin d → ℤ := (z.1 : ℤ) • v₁ + (z.2 : ℤ) • v₂
  let tLevel (m : ℕ) : ℝ := ((m * T_macro : ℕ) : ℝ)
  let B_L : List (Fin d → ℤ) := (intLInfBall (0 : Fin d → ℤ) L).toList
  have hBL_mem : ∀ y ∈ B_L, y ∈ intLInfBall (0 : Fin d → ℤ) L :=
    fun _ hy ↦ Finset.mem_toList.mp hy
  let HasBall (z : ℕ × ℕ) (y : Fin d → ℤ) (ω : ContactGraphicalSample (Fin d → ℤ)) : Prop :=
    (intLInfBall (x z + y) n : Set (Fin d → ℤ)) ⊆
      (canonicalHarrisEnv r ω).infectedSet G r
        (intLInfBall (0 : Fin d → ℤ) n : Set (Fin d → ℤ)) (tLevel (z.1 + z.2))
  have hHasBall_meas (z : ℕ × ℕ) (y : Fin d → ℤ) : MeasurableSet {ω | HasBall z y ω} := by
    have heq : {ω | HasBall z y ω} =
        ⋂ u ∈ (intLInfBall (x z + y) n : Set (Fin d → ℤ)),
          {ω | u ∈ (canonicalHarrisEnv r ω).infectedSet G r
            (intLInfBall (0 : Fin d → ℤ) n : Set (Fin d → ℤ)) (tLevel (z.1 + z.2))} := by
      ext ω; simp [HasBall, Set.subset_def]
    rw [heq]
    exact MeasurableSet.biInter (Finset.countable_toSet _) fun u _ ↦
      measurableSet_mem_infectedSet G r _ u measurable_const
  let seedSite (z : ℕ × ℕ) (ω : ContactGraphicalSample (Fin d → ℤ)) : Fin d → ℤ :=
    firstSat (0 : Fin d → ℤ) B_L (fun y ↦ HasBall z y ω)
  have hseed_mem (z : ℕ × ℕ) (ω : ContactGraphicalSample (Fin d → ℤ)) :
      seedSite z ω ∈ intLInfBall (0 : Fin d → ℤ) L :=
    firstSat_mem (self_mem_intLInfBall 0 L) hBL_mem
  have hseed_meas (z : ℕ × ℕ) (y : Fin d → ℤ) : MeasurableSet {ω | seedSite z ω = y} :=
    measurableSet_firstSat_eq 0 B_L (HasBall z) (fun a _ ↦ hHasBall_meas z a) y
  let targets : Finset (Fin d → ℤ) := {v₁, v₂}
  let RawStep (z : ℕ × ℕ) (y₀ : Fin d → ℤ) : Set (ContactGraphicalSample (Fin d → ℤ)) :=
    {ω | ∀ v ∈ targets, ∃ y' ∈ intLInfBall v L,
      (intLInfBall y' n : Set (Fin d → ℤ)) ⊆
        (canonicalHarrisEnv r (comapGraphicalSample (intLatticeTranslateIso (x z)) ω)).infectedSet
          Gbox r (intLInfBall y₀ n : Set (Fin d → ℤ)) (T_macro : ℝ)}
  let OrigStep (z : ℕ × ℕ) (y₀ : Fin d → ℤ) : Set (ContactGraphicalSample (Fin d → ℤ)) :=
    {ω | ∀ v ∈ targets, ∃ y' ∈ intLInfBall v L, ∀ u ∈ intLInfBall y' n,
      ∃ u₀ ∈ intLInfBall y₀ n,
        (canonicalHarrisEnv r (comapGraphicalSample (intLatticeTranslateIso (x z)) ω)).HasOpenPath
          Gbox r (tLevel (z.1 + z.2)) u₀ (tLevel (z.1 + z.2 + 1)) u}
  have hRaw_meas (z : ℕ × ℕ) (y₀ : Fin d → ℤ) : MeasurableSet (RawStep z y₀) := by
    have heq : RawStep z y₀ =
        comapGraphicalSample (intLatticeTranslateIso (x z)) ⁻¹'
          (⋂ v ∈ targets, ⋃ y' ∈ intLInfBall v L, ⋂ u ∈ intLInfBall y' n,
            {ω | u ∈ (canonicalHarrisEnv r ω).infectedSet Gbox r
              (intLInfBall y₀ n : Set (Fin d → ℤ)) (T_macro : ℝ)}) := by
      ext ω; simp [RawStep, Set.subset_def]
    rw [heq]
    refine measurable_comapGraphicalSample _
      (MeasurableSet.biInter (Finset.countable_toSet targets) fun v _ ↦
        MeasurableSet.biUnion (Finset.countable_toSet (intLInfBall v L)) fun y' _ ↦
          MeasurableSet.biInter (Finset.countable_toSet (intLInfBall y' n)) fun u _ ↦
            measurableSet_mem_infectedSet Gbox r _ u measurable_const)
  have hOrig_meas (z : ℕ × ℕ) (y₀ : Fin d → ℤ) : MeasurableSet (OrigStep z y₀) := by
    have heq : OrigStep z y₀ =
        comapGraphicalSample (intLatticeTranslateIso (x z)) ⁻¹'
          (⋂ v ∈ targets, ⋃ y' ∈ intLInfBall v L, ⋂ u ∈ intLInfBall y' n, ⋃ u₀ ∈ intLInfBall y₀ n,
            {ω | (canonicalHarrisEnv r ω).HasOpenPath Gbox r
              (tLevel (z.1 + z.2)) u₀ (tLevel (z.1 + z.2 + 1)) u}) := by
      ext ω; simp [OrigStep]
    rw [heq]
    refine measurable_comapGraphicalSample _
      (MeasurableSet.biInter (Finset.countable_toSet targets) fun v _ ↦
        MeasurableSet.biUnion (Finset.countable_toSet (intLInfBall v L)) fun y' _ ↦
          MeasurableSet.biInter (Finset.countable_toSet (intLInfBall y' n)) fun u _ ↦
            MeasurableSet.biUnion (Finset.countable_toSet (intLInfBall y₀ n)) fun u₀ _ ↦
              measurableSet_hasOpenPath Gbox r u₀ u measurable_const measurable_const)
  have hRaw_prob (z : ℕ × ℕ) {y₀ : Fin d → ℤ} (hy₀ : y₀ ∈ intLInfBall (0 : Fin d → ℤ) L) :
      1 - 2 * η ≤ μ.real (RawStep z y₀) := by
    let Reach (v : Fin d → ℤ) : Set (ContactGraphicalSample (Fin d → ℤ)) :=
      {ω | ∃ y' ∈ intLInfBall v L,
        (intLInfBall y' n : Set (Fin d → ℤ)) ⊆
          (canonicalHarrisEnv r ω).infectedSet Gbox r
            (intLInfBall y₀ n : Set (Fin d → ℤ)) (T_macro : ℝ)}
    have hReach_meas (v : Fin d → ℤ) : MeasurableSet (Reach v) := by
      have heq : Reach v = ⋃ y' ∈ intLInfBall v L, ⋂ u ∈ intLInfBall y' n,
          {ω | u ∈ (canonicalHarrisEnv r ω).infectedSet Gbox r
            (intLInfBall y₀ n : Set (Fin d → ℤ)) (T_macro : ℝ)} := by
        ext ω; simp [Reach, Set.subset_def]
      rw [heq]
      exact MeasurableSet.biUnion (Finset.countable_toSet _) fun y' _ ↦
        MeasurableSet.biInter (Finset.countable_toSet _) fun u _ ↦
          measurableSet_mem_infectedSet Gbox r _ u measurable_const
    have hpre : RawStep z y₀ =
        comapGraphicalSample (intLatticeTranslateIso (x z)) ⁻¹' (Reach v₁ ∩ Reach v₂) := by
      ext ω; simp [RawStep, Reach, targets]
    have hmp := measurePreserving_comapGraphicalSample
      (f := (intLatticeTranslateIso (x z) : (Fin d → ℤ) → Fin d → ℤ))
      (intLatticeTranslateIso (x z)).injective
    have hm12 : MeasurableSet (Reach v₁ ∩ Reach v₂) := (hReach_meas v₁).inter (hReach_meas v₂)
    rw [hpre, measureReal_def, hmp.measure_preimage hm12.nullMeasurableSet, ← measureReal_def]
    have hcompl : μ.real (Reach v₁ ∩ Reach v₂)ᶜ ≤ μ.real (Reach v₁)ᶜ + μ.real (Reach v₂)ᶜ := by
      rw [Set.compl_inter]; exact measureReal_union_le _ _
    rw [probReal_compl_eq_one_sub hm12, probReal_compl_eq_one_sub (hReach_meas v₁),
      probReal_compl_eq_one_sub (hReach_meas v₂)] at hcompl
    have hb1 := hblock y₀ hy₀ v₁ (Finset.mem_insert_self v₁ {v₂})
    have hb2 := hblock y₀ hy₀ v₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self v₂))
    dsimp only [η, ε₀] at hb1 hb2 ⊢
    linarith
  have hRaw_coord (z : ℕ × ℕ) {y₀ : Fin d → ℤ} (hy₀ : y₀ ∈ intLInfBall (0 : Fin d → ℤ) L)
      (ω₁ ω₂ : ContactGraphicalSample (Fin d → ℤ))
      (hagree : ∀ idx ∈ ballStreams (x z) (9 * L), ω₁ idx = ω₂ idx) :
      ω₁ ∈ RawStep z y₀ ↔ ω₂ ∈ RawStep z y₀ := by
    have htr : ∀ idx ∈ ballStreams (0 : Fin d → ℤ) (9 * L),
        comapGraphicalSample (intLatticeTranslateIso (x z)) ω₁ idx =
          comapGraphicalSample (intLatticeTranslateIso (x z)) ω₂ idx := by
      intro idx hidx
      have hshift (u : Fin d → ℤ) (hu : u ∈ intLInfBall (0 : Fin d → ℤ) (9 * L)) :
          intLatticeTranslateIso (x z) u ∈ intLInfBall (x z) (9 * L) := by
        rw [mem_intLInfBall]
        have h1 := mem_intLInfBall.mp hu
        simpa [add_comm] using
          (intLInfDist_add_right (0 : Fin d → ℤ) u (x z)).trans_le h1
      rcases idx with u | ⟨u, w⟩
      · exact hagree (.inl (intLatticeTranslateIso (x z) u))
          (mem_ballStreams.mpr (hshift u (mem_ballStreams.mp hidx)))
      · obtain ⟨hu, hw⟩ := mem_ballStreams.mp hidx
        exact hagree (.inr (intLatticeTranslateIso (x z) u, intLatticeTranslateIso (x z) w))
          (mem_ballStreams.mpr ⟨hshift u hu, hshift w hw⟩)
    simp only [RawStep, Set.mem_ofPred_eq, Set.subset_def, Finset.mem_coe,
      HarrisEnv.mem_infectedSet]
    refine forall₂_congr fun v _ ↦ exists_congr fun y' ↦ and_congr_right fun _ ↦
      forall₂_congr fun u _ ↦ exists_congr fun u₀ ↦ and_congr_right fun hu₀ ↦ ?_
    have hu₀_box : u₀ ∈ intLInfBall (0 : Fin d → ℤ) (9 * L) := by
      rw [mem_intLInfBall]
      have h1 := mem_intLInfBall.mp hy₀
      have h2 := mem_intLInfBall.mp hu₀
      have h3 := intLInfDist_triangle 0 y₀ u₀
      omega
    exact hasOpenPath_boxSubgraph_congr_ballStreams htr hu₀_box
  let goodSite (ω : ContactGraphicalSample (Fin d → ℤ)) (z : ℕ × ℕ) : Bool :=
    @decide (ω ∈ OrigStep z (seedSite z ω)) (Classical.propDecidable _)
  have hgood_meas (z : ℕ × ℕ) : MeasurableSet {ω | goodSite ω z = false} := by
    have heq : {ω | goodSite ω z = false} =
        ⋃ y₀ ∈ intLInfBall (0 : Fin d → ℤ) L, ({ω | seedSite z ω = y₀} ∩ (OrigStep z y₀)ᶜ) := by
      ext ω
      simp only [goodSite, Set.mem_ofPred_eq, decide_eq_false_iff_not, Set.mem_iUnion,
        Set.mem_inter_iff, Set.mem_compl_iff]
      exact ⟨fun h ↦ ⟨seedSite z ω, hseed_mem z ω, rfl, h⟩, fun ⟨_, _, heq, h⟩ ↦ heq ▸ h⟩
    rw [heq]
    exact MeasurableSet.biUnion (Finset.countable_toSet _) fun y₀ _ ↦
      (hseed_meas z y₀).inter (hOrig_meas z y₀).compl
  have hgood_measurable : Measurable goodSite := by
    refine Measurable.of_eval fun z ↦ measurable_to_countable fun ω₀ ↦ ?_
    cases h : goodSite ω₀ z
    · exact hgood_meas z
    · have heq : (fun ω ↦ goodSite ω z) ⁻¹' {true} = {ω | goodSite ω z = false}ᶜ := by
        ext ω; simp
      rw [heq]; exact (hgood_meas z).compl
  -- Step 1: Monochrome finite-set failure bound by strong induction on S.card.
  have hmono_bound : ∀ (k : ℕ) (S : Finset (ℕ × ℕ)) (c : ℕ), S.card ≤ k →
      (∀ z ∈ S, z.1 % 10 = c) →
      μ.real {ω | ∀ z ∈ S, goodSite ω z = false} ≤ (2 * η) ^ S.card := by
    intro k
    induction k with
    | zero =>
      intro S _ hcard _
      have hS0 : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      subst hS0; simp [measureReal_def]
    | succ k ih =>
      intro S c hcard hcol
      by_cases hSempty : S = ∅
      · subst hSempty; simp [measureReal_def]
      have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSempty
      let m_max : ℕ := S.sup fun z ↦ z.1 + z.2
      let S_top : Finset (ℕ × ℕ) := S.filter fun z ↦ z.1 + z.2 = m_max
      let S_low : Finset (ℕ × ℕ) := S.filter fun z ↦ z.1 + z.2 < m_max
      have hStop_ne : S_top.Nonempty := by
        obtain ⟨z₀, hz₀S, hz₀eq⟩ := Finset.exists_mem_eq_sup S hSne (fun z ↦ z.1 + z.2)
        exact ⟨z₀, Finset.mem_filter.mpr ⟨hz₀S, hz₀eq.symm⟩⟩
      have hdisj_SL : Disjoint S_low S_top := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
      have hunion_SL : S_low ∪ S_top = S := by
        ext z; simp only [Finset.mem_union, S_low, S_top, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro hz
          have hle : z.1 + z.2 ≤ m_max := Finset.le_sup (f := fun z : ℕ × ℕ ↦ z.1 + z.2) hz
          rcases lt_or_eq_of_le hle with hlt | heq
          · exact Or.inl ⟨hz, hlt⟩
          · exact Or.inr ⟨hz, heq⟩
      have hcard_sum : S_low.card + S_top.card = S.card := by
        rw [← Finset.card_union_of_disjoint hdisj_SL, hunion_SL]
      have hlow_card : S_low.card ≤ k := by
        have hpos : 0 < S_top.card := Finset.card_pos.mpr hStop_ne; omega
      let t_cut : ℝ := tLevel m_max
      have ht_cut_nn : 0 ≤ t_cut := Nat.cast_nonneg _
      let YVec := ↥S_top → ↥(intLInfBall (0 : Fin d → ℤ) L)
      let PastEv (yv : YVec) : Set (ContactGraphicalSample (Fin d → ℤ)) :=
        (⋂ z ∈ S_low, {ω | goodSite ω z = false}) ∩
          ⋂ z : ↥S_top, {ω | seedSite z.1 ω = (yv z).1}
      have hPast_meas (yv : YVec) : MeasurableSet (PastEv yv) :=
        (MeasurableSet.biInter (Finset.countable_toSet S_low) fun z _ ↦ hgood_meas z).inter
          (MeasurableSet.iInter fun z ↦ hseed_meas z.1 (yv z).1)
      have hPast_disj : Set.PairwiseDisjoint (Set.univ : Set YVec) PastEv := by
        intro yv₁ _ yv₂ _ hne
        refine Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (funext fun z ↦ Subtype.ext ?_)
        have e1 : seedSite z.1 ω = (yv₁ z).1 := (Set.mem_iInter.mp h1.2 z)
        have e2 : seedSite z.1 ω = (yv₂ z).1 := (Set.mem_iInter.mp h2.2 z)
        exact e1.symm.trans e2
      have hPast_union : (⋃ yv ∈ (Finset.univ : Finset YVec), PastEv yv) =
          {ω | ∀ z ∈ S_low, goodSite ω z = false} := by
        ext ω
        simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion, PastEv, Set.mem_inter_iff,
          Set.mem_iInter, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨_, hlow, _⟩; exact hlow
        · intro hlow
          exact ⟨fun z ↦ ⟨seedSite z.1 ω, hseed_mem z.1 ω⟩, hlow, fun _ ↦ rfl⟩
      have hPast_ae (yv : YVec) :
          pastTruncSample r t_cut ⁻¹' PastEv yv =ᵐ[μ] PastEv yv := by
        have htr_ae (z : ℕ × ℕ) :
            ∀ᵐ ω ∂μ, ∀ ⦃s₁ s₂ : ℝ⦄ ⦃u v : Fin d → ℤ⦄, s₂ ≤ t_cut →
              ((canonicalHarrisEnv r (comapGraphicalSample (intLatticeTranslateIso (x z))
                (pastTruncSample r t_cut ω))).HasOpenPath Gbox r s₁ u s₂ v ↔
              (canonicalHarrisEnv r (comapGraphicalSample (intLatticeTranslateIso (x z))
                ω)).HasOpenPath Gbox r s₁ u s₂ v) := by
          have hmp := measurePreserving_comapGraphicalSample
            (f := (intLatticeTranslateIso (x z) : (Fin d → ℤ) → Fin d → ℤ))
            (intLatticeTranslateIso (x z)).injective
          have hae := hmp.quasiMeasurePreserving.ae (ae_pastTruncSample_hasOpenPath_iff Gbox r
            ht_cut_nn)
          filter_upwards [hae] with ω hω s₁ s₂ u v hs₂
          rw [comapGraphicalSample_pastTruncSample]
          exact hω hs₂
        have hall_low : ∀ᵐ ω ∂μ, ∀ z ∈ S_low, ∀ ⦃s₁ s₂ : ℝ⦄ ⦃u v : Fin d → ℤ⦄, s₂ ≤ t_cut →
            ((canonicalHarrisEnv r (comapGraphicalSample (intLatticeTranslateIso (x z))
              (pastTruncSample r t_cut ω))).HasOpenPath Gbox r s₁ u s₂ v ↔
            (canonicalHarrisEnv r (comapGraphicalSample (intLatticeTranslateIso (x z))
              ω)).HasOpenPath Gbox r s₁ u s₂ v) :=
          (ae_ball_iff (Finset.countable_toSet S_low)).mpr fun z _ ↦ htr_ae z
        filter_upwards [ae_pastTruncSample_hasOpenPath_iff G r ht_cut_nn, hall_low]
          with ω hpG hpLow
        have hseed_eq (z : ℕ × ℕ) (hz : z.1 + z.2 ≤ m_max) :
            seedSite z (pastTruncSample r t_cut ω) = seedSite z ω := by
          refine firstSat_congr 0 B_L fun y _ ↦ ?_
          have htle : tLevel (z.1 + z.2) ≤ t_cut := by
            dsimp only [t_cut, tLevel]; exact_mod_cast Nat.mul_le_mul_right T_macro hz
          simp only [HasBall, Set.subset_def, Finset.mem_coe, HarrisEnv.mem_infectedSet]
          exact forall₂_congr fun u _ ↦ exists_congr fun u₀ ↦ and_congr_right fun _ ↦ hpG htle
        have hgood_eq (z : ℕ × ℕ) (hz : z ∈ S_low) :
            goodSite (pastTruncSample r t_cut ω) z = goodSite ω z := by
          have hz_lt : z.1 + z.2 < m_max := (Finset.mem_filter.mp hz).2
          have htle : tLevel (z.1 + z.2 + 1) ≤ t_cut := by
            dsimp only [t_cut, tLevel]
            exact_mod_cast Nat.mul_le_mul_right T_macro (by omega)
          simp only [goodSite, hseed_eq z hz_lt.le, decide_eq_decide]
          simp only [OrigStep, Set.mem_ofPred_eq]
          exact forall₂_congr fun v _ ↦ exists_congr fun y' ↦ and_congr_right fun _ ↦
            forall₂_congr fun u _ ↦ exists_congr fun u₀ ↦ and_congr_right fun _ ↦ hpLow z hz htle
        change pastTruncSample r t_cut ω ∈ PastEv yv ↔ ω ∈ PastEv yv
        simp only [PastEv, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
        refine and_congr (forall₂_congr fun z hz ↦ by rw [hgood_eq z hz])
          (forall_congr' fun z ↦ by
            have hz_eq : z.1.1 + z.1.2 = m_max := (Finset.mem_filter.mp z.2).2
            rw [hseed_eq z.1 hz_eq.le])
      let FutEv (yv : YVec) : Set (ContactGraphicalSample (Fin d → ℤ)) :=
        ⋂ z : ↥S_top, (RawStep z.1 (yv z).1)ᶜ
      have hFut_meas (yv : YVec) : MeasurableSet (FutEv yv) :=
        MeasurableSet.iInter fun z ↦ (hRaw_meas z.1 (yv z).1).compl
      have hFut_prob (yv : YVec) : μ.real (FutEv yv) ≤ (2 * η) ^ S_top.card := by
        have hdisj_top : Pairwise (Function.onFun Disjoint fun z : ↥S_top ↦
            (ballStreams (x z.1) (9 * L) : Set (ContactStreamIndex (Fin d → ℤ)))) := by
          intro z₁ z₂ hne
          have hne' : z₁.1 ≠ z₂.1 := fun h ↦ hne (Subtype.ext h)
          obtain ⟨hz₁S, hz₁m⟩ := Finset.mem_filter.mp z₁.2
          obtain ⟨hz₂S, hz₂m⟩ := Finset.mem_filter.mp z₂.2
          have hfst_ne : z₁.1.1 ≠ z₂.1.1 := fun h ↦ hne' (Prod.ext h (by omega))
          have hmod : z₁.1.1 % 10 = z₂.1.1 % 10 := (hcol z₁.1 hz₁S).trans (hcol z₂.1 hz₂S).symm
          have hdiff_ge : 10 ≤ ((z₁.1.1 : ℤ) - (z₂.1.1 : ℤ)).natAbs := by omega
          have hx_sub : intLInfDist (x z₁.1) (x z₂.1) =
              intLInfDist (((z₁.1.1 : ℤ) - (z₂.1.1 : ℤ)) • v₁)
                (((z₁.1.1 : ℤ) - (z₂.1.1 : ℤ)) • v₂) := by
            have hsum : (z₁.1.1 : ℤ) + (z₁.1.2 : ℤ) = (z₂.1.1 : ℤ) + (z₂.1.2 : ℤ) := by
              exact_mod_cast hz₁m.trans hz₂m.symm
            have hcoord (j : Fin d) : x z₁.1 j - x z₂.1 j =
                (((z₁.1.1 : ℤ) - (z₂.1.1 : ℤ)) • v₁) j -
                  (((z₁.1.1 : ℤ) - (z₂.1.1 : ℤ)) • v₂) j := by
              simp only [x, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              have h2 : (z₁.1.2 : ℤ) - (z₂.1.2 : ℤ) = -((z₁.1.1 : ℤ) - (z₂.1.1 : ℤ)) := by omega
              linear_combination h2 * v₂ j
            refine le_antisymm
              (intLInfDist_le_iff.mpr fun j ↦ by
                rw [hcoord j]; exact intLInfDist_le_iff.mp le_rfl j)
              (intLInfDist_le_iff.mpr fun j ↦ by
                rw [← hcoord j]; exact intLInfDist_le_iff.mp le_rfl j)
          have hdist_ge : 2 * (9 * L) < intLInfDist (x z₁.1) (x z₂.1) := by
            rw [hx_sub]
            have h1 := intLInfDist_zsmul_sub_ge (c := (z₁.1.1 : ℤ) - (z₂.1.1 : ℤ)) hsep
            have h2 : 10 * (2 * L) ≤ ((z₁.1.1 : ℤ) - (z₂.1.1 : ℤ)).natAbs * (2 * L) :=
              Nat.mul_le_mul_right (2 * L) hdiff_ge
            omega
          exact Finset.disjoint_coe.mpr (ballStreams_disjoint_of_two_mul_lt_dist hdist_ge)
        have hEq : FutEv yv = ⋂ z ∈ (Finset.univ : Finset ↥S_top), (RawStep z.1 (yv z).1)ᶜ := by
          ext ω; simp [FutEv]
        rw [hEq, measureReal_iInter_compl_eq_prod_of_disjoint_coords
          (s := (Finset.univ : Finset ↥S_top))
          (coord := fun z : ↥S_top ↦ ballStreams (x z.1) (9 * L))
          (E := fun z : ↥S_top ↦ RawStep z.1 (yv z).1) hdisj_top
          (fun z _ ↦ hRaw_meas z.1 (yv z).1)
          (fun z _ ↦ by
            let coordZ : Set (ContactStreamIndex (Fin d → ℤ)) :=
              (ballStreams (x z.1) (9 * L) : Set _)
            let extZ (w : coordZ → ℕ → ℝ) : ContactGraphicalSample (Fin d → ℤ) :=
              joinSample coordZ (w, fun _ _ ↦ 0)
            refine ⟨extZ ⁻¹' (RawStep z.1 (yv z).1)ᶜ,
              ((measurable_joinSample coordZ).comp (measurable_id.prodMk measurable_const))
                (hRaw_meas z.1 (yv z).1).compl, ?_⟩
            ext ω
            simp only [Set.mem_preimage, Set.mem_compl_iff]
            exact not_congr (hRaw_coord z.1 (yv z).2 ω _ fun idx hidx ↦
              (joinSample_of_mem (I := coordZ) (fun i ↦ ω i.1, fun _ _ ↦ 0)
                (Finset.mem_coe.mpr hidx)).symm))]
        calc ∏ z ∈ (Finset.univ : Finset ↥S_top), (1 - μ.real (RawStep z.1 (yv z).1))
            ≤ ∏ _z ∈ (Finset.univ : Finset ↥S_top), (2 * η) :=
              Finset.prod_le_prod₀ (fun z _ ↦ sub_nonneg.mpr measureReal_le_one)
                (fun z _ ↦ by linarith [hRaw_prob z.1 (yv z).2])
          _ = (2 * η) ^ S_top.card := by simp
      let Slice (yv : YVec) : Set (ContactGraphicalSample (Fin d → ℤ)) :=
        PastEv yv ∩ ⋂ z : ↥S_top, {ω | goodSite ω z.1 = false}
      have hSlice_meas (yv : YVec) : MeasurableSet (Slice yv) :=
        (hPast_meas yv).inter (MeasurableSet.iInter fun z ↦ hgood_meas z.1)
      have hSlice_ae (yv : YVec) :
          Slice yv =ᵐ[μ]
            (pastTruncSample r t_cut ⁻¹' PastEv yv) ∩ (bgmeShiftSample r t_cut ⁻¹' FutEv yv) := by
        have hsh_ae (z : ↥S_top) :
            ∀ᵐ ω ∂μ, ∀ ⦃s₁ s₂ : ℝ⦄ ⦃u v : Fin d → ℤ⦄, 0 ≤ s₁ →
              ((canonicalHarrisEnv r (comapGraphicalSample (intLatticeTranslateIso (x z.1))
                (bgmeShiftSample r t_cut ω))).HasOpenPath Gbox r s₁ u s₂ v ↔
              (canonicalHarrisEnv r (comapGraphicalSample (intLatticeTranslateIso (x z.1))
                ω)).HasOpenPath Gbox r (t_cut + s₁) u (t_cut + s₂) v) := by
          have hmp := measurePreserving_comapGraphicalSample
            (f := (intLatticeTranslateIso (x z.1) : (Fin d → ℤ) → Fin d → ℤ))
            (intLatticeTranslateIso (x z.1)).injective
          have hae := hmp.quasiMeasurePreserving.ae (ae_timeShiftSample_hasOpenPath_iff Gbox r
            ht_cut_nn)
          filter_upwards [hae] with ω hω s₁ s₂ u v hs₁
          rw [comapGraphicalSample_timeShiftSample]
          exact hω hs₁
        have hall_top : ∀ᵐ ω ∂μ, ∀ z : ↥S_top, ∀ ⦃s₁ s₂ : ℝ⦄ ⦃u v : Fin d → ℤ⦄, 0 ≤ s₁ →
            ((canonicalHarrisEnv r (comapGraphicalSample (intLatticeTranslateIso (x z.1))
              (bgmeShiftSample r t_cut ω))).HasOpenPath Gbox r s₁ u s₂ v ↔
            (canonicalHarrisEnv r (comapGraphicalSample (intLatticeTranslateIso (x z.1))
              ω)).HasOpenPath Gbox r (t_cut + s₁) u (t_cut + s₂) v) :=
          ae_all_iff.mpr hsh_ae
        filter_upwards [hPast_ae yv, hall_top] with ω hpast hsh
        have hp_iff : ω ∈ PastEv yv ↔ pastTruncSample r t_cut ω ∈ PastEv yv := hpast.symm
        have hstep_iff (z : ↥S_top) (hseed_z : seedSite z.1 ω = (yv z).1) :
            goodSite ω z.1 = false ↔ bgmeShiftSample r t_cut ω ∉ RawStep z.1 (yv z).1 := by
          have hzm : z.1.1 + z.1.2 = m_max := (Finset.mem_filter.mp z.2).2
          have ht0 : t_cut + 0 = tLevel (z.1.1 + z.1.2) := by
            rw [hzm, add_zero]
          have ht1 : t_cut + (T_macro : ℝ) = tLevel (z.1.1 + z.1.2 + 1) := by
            rw [hzm]; dsimp only [t_cut, tLevel]; push_cast; ring
          simp only [goodSite, decide_eq_false_iff_not, hseed_z]
          refine not_congr ?_
          simp only [OrigStep, RawStep, Set.mem_ofPred_eq, Set.subset_def, Finset.mem_coe,
            HarrisEnv.mem_infectedSet]
          refine forall₂_congr fun v _ ↦ exists_congr fun y' ↦ and_congr_right fun _ ↦
            forall₂_congr fun u _ ↦ exists_congr fun u₀ ↦ and_congr_right fun _ ↦ ?_
          simpa only [ht0, ht1] using (hsh z (s₁ := 0) (s₂ := (T_macro : ℝ)) le_rfl).symm
        change (ω ∈ PastEv yv ∧ ω ∈ ⋂ z : ↥S_top, {ω | goodSite ω z.1 = false}) ↔
          (pastTruncSample r t_cut ω ∈ PastEv yv ∧ bgmeShiftSample r t_cut ω ∈ FutEv yv)
        refine ⟨fun ⟨hp, hbad⟩ ↦ ⟨hp_iff.mp hp, Set.mem_iInter.mpr fun z ↦ ?_⟩,
          fun ⟨hp, hfut⟩ ↦ ⟨hp_iff.mpr hp, Set.mem_iInter.mpr fun z ↦ ?_⟩⟩
        · exact (hstep_iff z (Set.mem_iInter.mp hp.2 z)).mp (Set.mem_iInter.mp hbad z)
        · have hp' := hp_iff.mpr hp
          exact (hstep_iff z (Set.mem_iInter.mp hp'.2 z)).mpr (Set.mem_iInter.mp hfut z)
      have hSlice_prob (yv : YVec) :
          μ.real (Slice yv) ≤ μ.real (PastEv yv) * (2 * η) ^ S_top.card := by
        rw [measureReal_def, measure_congr (hSlice_ae yv),
          (indepFun_pastTruncSample_timeShiftSample r t_cut).measure_inter_preimage_eq_mul
            (PastEv yv) (FutEv yv) (hPast_meas yv) (hFut_meas yv),
          measure_congr (hPast_ae yv),
          (bgasurePreserving_timeShiftSample r t_cut).measure_preimage
            (hFut_meas yv).nullMeasurableSet,
          ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
        exact mul_le_mul_of_nonneg_left (hFut_prob yv) measureReal_nonneg
      have hAll_eq : {ω | ∀ z ∈ S, goodSite ω z = false} =
          ⋃ yv ∈ (Finset.univ : Finset YVec), Slice yv := by
        ext ω
        simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion, Slice, PastEv,
          Set.mem_inter_iff,
          Set.mem_iInter, Set.mem_ofPred_eq]
        constructor
        · intro hall
          refine ⟨fun z ↦ ⟨seedSite z.1 ω, hseed_mem z.1 ω⟩,
            ⟨fun z hz ↦ hall z (Finset.mem_filter.mp hz).1, fun _ ↦ rfl⟩,
            fun z ↦ hall z.1 (Finset.mem_filter.mp z.2).1⟩
        · rintro ⟨_, ⟨hlow, _⟩, htop⟩ z hz
          rw [← hunion_SL] at hz
          rcases Finset.mem_union.mp hz with hzL | hzT
          · exact hlow z hzL
          · exact htop ⟨z, hzT⟩
      have hSlice_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset YVec) : Set YVec) Slice :=
        fun a _ b _ h ↦
          (hPast_disj (Set.mem_univ a) (Set.mem_univ b) h).mono Set.inter_subset_left
            Set.inter_subset_left
      have hPast_sum : ∑ yv ∈ (Finset.univ : Finset YVec), μ.real (PastEv yv) =
          μ.real {ω | ∀ z ∈ S_low, goodSite ω z = false} := by
        rw [← hPast_union, measureReal_biUnion_finset
          (fun a _ b _ h ↦ hPast_disj (Set.mem_univ a) (Set.mem_univ b) h)
          (fun yv _ ↦ hPast_meas yv)]
      have hih := ih S_low c hlow_card fun z hz ↦ hcol z (Finset.mem_filter.mp hz).1
      calc μ.real {ω | ∀ z ∈ S, goodSite ω z = false}
          = ∑ yv ∈ (Finset.univ : Finset YVec), μ.real (Slice yv) := by
            rw [hAll_eq, measureReal_biUnion_finset hSlice_disj fun yv _ ↦ hSlice_meas yv]
        _ ≤ ∑ yv ∈ (Finset.univ : Finset YVec), μ.real (PastEv yv) * (2 * η) ^ S_top.card :=
            Finset.sum_le_sum fun yv _ ↦ hSlice_prob yv
        _ = μ.real {ω | ∀ z ∈ S_low, goodSite ω z = false} * (2 * η) ^ S_top.card := by
            rw [← Finset.sum_mul, hPast_sum]
        _ ≤ (2 * η) ^ S_low.card * (2 * η) ^ S_top.card :=
            mul_le_mul_of_nonneg_right hih (pow_nonneg (by dsimp only [η]; positivity) _)
        _ = (2 * η) ^ S.card := by rw [← pow_add, hcard_sum]
  -- Step 2: Peierls contour sum over anchorDualContours (m + 2).
  let S_inf : Set (ContactGraphicalSample (Fin d → ℤ)) := goodSite ⁻¹' orientedInfEvent
  have hSinf_meas : MeasurableSet S_inf := hgood_measurable measurableSet_orientedInfEvent
  let closedEv (S : Finset (ℕ × ℕ)) : Set (ContactGraphicalSample (Fin d → ℤ)) :=
    {ω | ∀ z ∈ S, goodSite ω z = false}
  let rowEv (m : ℕ) : Set (ContactGraphicalSample (Fin d → ℤ)) :=
    ⋃ c ∈ anchorDualContours (m + 2), closedEv (contourClosedSites c)
  have hcov : S_infᶜ ⊆ {ω | goodSite ω (0, 0) = false} ∪ ⋃ m : ℕ, rowEv m := by
    intro ω hω
    cases h0 : goodSite ω (0, 0)
    · exact Or.inl h0
    · obtain ⟨k, c, hk2, hc, hcl⟩ := exists_anchorDualContour_closed_of_finite_orientedWetCluster
        h0 (Set.not_infinite.mp (by simpa [S_inf, mem_orientedInfEvent_iff] using hω))
      exact Or.inr (Set.mem_iUnion.mpr ⟨k - 2, Set.mem_iUnion₂.mpr
        ⟨c, by rwa [show k - 2 + 2 = k by omega], hcl⟩⟩)
  have h2η_eq : 2 * η = ε₀ ^ 20 := by dsimp only [η]; ring
  have hrow_prob (m : ℕ) :
      μ (rowEv m) ≤ ENNReal.ofReal ((1 / 4 : ℝ) * (16 * ε₀) ^ (m + 2)) := by
    let F := (finite_anchorDualContours' (m + 2)).toFinset
    rw [show rowEv m = ⋃ c ∈ F, closedEv (contourClosedSites c) by simp [rowEv, F]]
    refine (measure_biUnion_finset_le F fun c ↦ closedEv (contourClosedSites c)).trans
      ((Finset.sum_le_sum fun c hcF ↦ (?_ : μ _ ≤ ENNReal.ofReal (ε₀ ^ (m + 2)))).trans ?_)
    · have hc_mem : c ∈ anchorDualContours (m + 2) := (Set.Finite.mem_toFinset _).mp hcF
      obtain ⟨col, _, hcol_card⟩ := exists_color_card_ge (S := contourClosedSites c)
      let S_col := (contourClosedSites c).filter fun z ↦ z.1 % 10 = col
      have hsub : closedEv (contourClosedSites c) ⊆ closedEv S_col :=
        fun ω h z hz ↦ h z (Finset.mem_filter.mp hz).1
      have hcard_ge : m + 2 ≤ 20 * S_col.card := by
        have h1 := le_two_mul_card_contourClosedSites hc_mem
        dsimp only [S_col] at hcol_card ⊢; omega
      have hbound : μ.real (closedEv (contourClosedSites c)) ≤ ε₀ ^ (m + 2) := by
        calc μ.real (closedEv (contourClosedSites c))
            ≤ μ.real (closedEv S_col) := measureReal_mono hsub
          _ ≤ (2 * η) ^ S_col.card :=
              hmono_bound S_col.card S_col col le_rfl fun z hz ↦ (Finset.mem_filter.mp hz).2
          _ = ε₀ ^ (20 * S_col.card) := by rw [h2η_eq, pow_mul]
          _ ≤ ε₀ ^ (m + 2) := pow_le_pow_of_le_one hε₀_pos.le (by linarith) hcard_ge
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ _), ← measureReal_def]
      exact ENNReal.ofReal_le_ofReal hbound
    · rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      have hcard : F.card ≤ 4 ^ (2 * (m + 2) - 1) :=
        Set.ncard_coe_finset F ▸ (Set.Finite.coe_toFinset _).symm ▸ ncard_anchorDualContours_le _
      refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard)
        (pow_nonneg hε₀_pos.le _)).trans_eq ?_)
      push_cast
      rw [show (4 : ℝ) ^ (2 * (m + 2) - 1) = (1 / 4 : ℝ) * (16 : ℝ) ^ (m + 2) by
        rw [show 2 * (m + 2) - 1 = 2 * m + 3 by omega, show (16 : ℝ) = 4 ^ 2 by norm_num,
          ← pow_mul, show 2 * (m + 2) = 2 * m + 3 + 1 by omega, pow_succ']; ring, mul_pow]
      ring
  have h0_prob : μ {ω | goodSite ω (0, 0) = false} ≤ ENNReal.ofReal (2 * η) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ _), ← measureReal_def]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := hmono_bound 1 {(0, 0)} 0 (by simp) (by simp)
    simpa only [Finset.mem_singleton, forall_eq, Finset.card_singleton, pow_one] using h1
  have h16ε_lt1 : 16 * ε₀ ≤ 1 / 2 := by linarith
  have hsumm : Summable fun m : ℕ ↦ (1 / 4 : ℝ) * (16 * ε₀) ^ (m + 2) :=
    ((summable_nat_add_iff 2).mpr
      (summable_geometric_of_lt_one (by positivity) (by linarith))).mul_left (1 / 4 : ℝ)
  have htsum_eq : (∑' m : ℕ, (1 / 4 : ℝ) * (16 * ε₀) ^ (m + 2)) =
      (1 / 4 : ℝ) * ((16 * ε₀) ^ 2 / (1 - 16 * ε₀)) := by
    rw [tsum_mul_left]
    congr 1
    have hpow : (fun m : ℕ ↦ (16 * ε₀) ^ (m + 2)) = fun m : ℕ ↦ (16 * ε₀) ^ 2 * (16 * ε₀) ^ m := by
      funext m; rw [pow_add, mul_comm]
    rw [hpow, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by linarith),
      div_eq_mul_inv]
  have htsum_le : (∑' m : ℕ, (1 / 4 : ℝ) * (16 * ε₀) ^ (m + 2)) ≤ γ / 8 := by
    rw [htsum_eq]
    have hden : (1 : ℝ) / 2 ≤ 1 - 16 * ε₀ := by linarith
    have hdiv : (16 * ε₀) ^ 2 / (1 - 16 * ε₀) ≤ (16 * ε₀) ^ 2 / (1 / 2) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) hden
    have hsq : (16 * ε₀) ^ 2 ≤ (16 * (1 / 32 : ℝ)) * (16 * (γ / 32)) := by
      rw [sq]
      exact mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
    linarith
  have h2η_le : 2 * η ≤ γ / 32 := by
    rw [h2η_eq]
    have h1 : ε₀ ^ 20 ≤ ε₀ ^ 1 := pow_le_pow_of_le_one hε₀_pos.le (by linarith) (by omega)
    rw [pow_one] at h1; linarith
  have hSinf_ge : 1 - γ ≤ μ.real S_inf := by
    have hnn_term : ∀ m : ℕ, 0 ≤ (1 / 4 : ℝ) * (16 * ε₀) ^ (m + 2) := fun _ ↦ by positivity
    have htsum_nn : 0 ≤ ∑' m : ℕ, (1 / 4 : ℝ) * (16 * ε₀) ^ (m + 2) := tsum_nonneg hnn_term
    have hμ_le : μ S_infᶜ ≤
        ENNReal.ofReal (2 * η + ∑' m : ℕ, (1 / 4 : ℝ) * (16 * ε₀) ^ (m + 2)) :=
      ((measure_mono hcov).trans (measure_union_le _ _)).trans <| by
        rw [ENNReal.ofReal_add (by dsimp only [η]; positivity) htsum_nn,
          ENNReal.ofReal_tsum_of_nonneg hnn_term hsumm]
        exact add_le_add h0_prob ((measure_iUnion_le rowEv).trans (tsum_le_tsum hrow_prob))
    have hcompl_le : μ.real S_infᶜ ≤ 2 * η + ∑' m : ℕ, (1 / 4 : ℝ) * (16 * ε₀) ^ (m + 2) := by
      rw [measureReal_def]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hμ_le).trans_eq
        (ENNReal.toReal_ofReal (add_nonneg (by dsimp only [η]; positivity) htsum_nn))
    rw [probReal_compl_eq_one_sub hSinf_meas] at hcompl_le
    linarith
  -- Step 3: Deterministic pathwise extraction on S_inf ∩ {no recovery at t = 0 on B(0, n)}.
  let Target : Set (ContactGraphicalSample (Fin d → ℤ)) :=
    {ω | ∀ M : ℕ, ∃ f : Fin (M + 1) → ℕ × ℕ,
      f 0 = (0, 0) ∧
      (∀ m : Fin M, OrientedQuadStep (f m.castSucc) (f m.succ)) ∧
      ∀ m : Fin (M + 1), ∃ y ∈ intLInfBall (0 : Fin d → ℤ) L,
        (intLInfBall (((f m).1 : ℤ) • v₁ + ((f m).2 : ℤ) • v₂ + y) n : Set (Fin d → ℤ)) ⊆
          (canonicalHarrisEnv r ω).infectedSet G r
            (intLInfBall (0 : Fin d → ℤ) n : Set (Fin d → ℤ)) (((m.1 * T_macro : ℕ) : ℝ))}
  have hZeroRec : ∀ᵐ ω ∂μ, ∀ u ∈ intLInfBall (0 : Fin d → ℤ) n,
      0 ∉ (canonicalHarrisEnv r ω).recoveries u :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr fun u _ ↦ ae_not_mem_recoveries_zero r u
  have hSinf_sub_ae : S_inf ≤ᵐ[μ] Target := by
    filter_upwards [hZeroRec] with ω hrec hinf
    have hstep_prop {a b : ℕ × ℕ} (ha : goodSite ω a = true) (hstep : OrientedQuadStep a b)
        (hball : ∃ y ∈ intLInfBall (0 : Fin d → ℤ) L, HasBall a y ω) :
        ∃ y' ∈ intLInfBall (0 : Fin d → ℤ) L, HasBall b y' ω := by
      have hseed_ok : HasBall a (seedSite a ω) ω :=
        firstSat_spec (P := fun y ↦ HasBall a y ω)
          (by obtain ⟨y, hy, hb⟩ := hball; exact ⟨y, Finset.mem_toList.mpr hy, hb⟩)
      have horig : ω ∈ OrigStep a (seedSite a ω) := by
        simpa only [goodSite, decide_eq_true_eq] using ha
      have hpropagate (v : Fin d → ℤ) (hv_t : v ∈ targets) (hxb : x b = x a + v)
          (htb : b.1 + b.2 = a.1 + a.2 + 1) :
          ∃ y' ∈ intLInfBall (0 : Fin d → ℤ) L, HasBall b y' ω := by
        obtain ⟨y_v, hyv_ball, hreach⟩ := horig v hv_t
        refine ⟨y_v - v, ?_, fun u hu ↦ ?_⟩
        · rw [mem_intLInfBall, intLInfDist_le_iff]
          intro j
          have h1 := intLInfDist_le_iff.mp (mem_intLInfBall.mp hyv_ball) j
          simp only [Pi.zero_apply, Pi.sub_apply, zero_sub]; omega
        · have hu_shift : u - x a ∈ intLInfBall y_v n := by
            rw [mem_intLInfBall, intLInfDist_le_iff]
            intro j
            have h1 := intLInfDist_le_iff.mp (mem_intLInfBall.mp (Finset.mem_coe.mp hu)) j
            rw [hxb] at h1
            simp only [Pi.add_apply, Pi.sub_apply] at h1 ⊢; omega
          obtain ⟨u₀, hu₀_ball, hp_box⟩ := hreach (u - x a) hu_shift
          have hp_G : (canonicalHarrisEnv r
              (comapGraphicalSample (intLatticeTranslateIso (x a)) ω)).HasOpenPath G r
                (tLevel (a.1 + a.2)) u₀ (tLevel (b.1 + b.2)) (u - x a) :=
            htb ▸ hp_box.mono (boxSubgraph_le_intLatticeGraph d (9 * L)) le_rfl
          rw [canonicalHarrisEnv_comapGraphicalSample (intLatticeTranslateIso (x a)) r ω] at hp_G
          have hp_tr := hp_G.map_hom (intLatticeTranslateIso (x a)).toHom
          have hu₀_tr : u₀ + x a ∈ intLInfBall (x a + seedSite a ω) n := by
            rw [mem_intLInfBall, intLInfDist_le_iff]
            intro j
            have h1 := intLInfDist_le_iff.mp (mem_intLInfBall.mp hu₀_ball) j
            simp only [Pi.add_apply]; omega
          obtain ⟨w₀, hw₀, hp1⟩ :=
            (HarrisEnv.mem_infectedSet ..).mp (hseed_ok (Finset.mem_coe.mpr hu₀_tr))
          have hp2 : (canonicalHarrisEnv r ω).HasOpenPath G r
              (tLevel (a.1 + a.2)) (u₀ + x a) (tLevel (b.1 + b.2)) u := by
            simpa [sub_add_cancel] using hp_tr
          exact (HarrisEnv.mem_infectedSet ..).mpr ⟨w₀, hw₀, hp1.trans hp2⟩
      rcases hstep with rfl | rfl
      · refine hpropagate v₁ (Finset.mem_insert_self v₁ {v₂}) ?_ (by omega)
        ext j; simp only [x, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_one]
        ring
      · refine hpropagate v₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self v₂)) ?_ (by omega)
        ext j; simp only [x, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_one]
        ring
    have hpath_prop : ∀ {a b : ℕ × ℕ}, HasOpenOrientedPath (goodSite ω) a b →
        (∃ y ∈ intLInfBall (0 : Fin d → ℤ) L, HasBall a y ω) →
        ∃ y' ∈ intLInfBall (0 : Fin d → ℤ) L, HasBall b y' ω := by
      intro a b hp
      induction hp with
      | refl _ => exact id
      | step ha hst _ ih => intro hball; exact ih (hstep_prop ha hst hball)
    have hbase : ∃ y ∈ intLInfBall (0 : Fin d → ℤ) L, HasBall (0, 0) y ω := by
      refine ⟨0, self_mem_intLInfBall 0 L, fun u hu ↦ ?_⟩
      have hu0 : u ∈ intLInfBall (0 : Fin d → ℤ) n := by
        simpa only [x, Nat.cast_zero, zero_smul, add_zero] using Finset.mem_coe.mp hu
      have ht0 : tLevel (0 + 0) = 0 := by simp [tLevel]
      rw [ht0]
      exact (HarrisEnv.mem_infectedSet ..).mpr ⟨u, Finset.mem_coe.mpr hu0,
        .residence le_rfl ((HarrisEnv.isRecoveryFree_iff ..).mpr fun τ hτ ↦ by
          rw [le_antisymm hτ.2 hτ.1]; exact hrec u hu0)⟩
    intro M
    have hlev : goodSite ω ∈ orientedLevelEvent M :=
      (Set.mem_iInter.mp (orientedInfEvent_eq_iInter ▸ hinf)) M
    obtain ⟨v, hv_path, hv_sum⟩ := hlev
    obtain ⟨l, h0_true, hl_true, hchain, hlast⟩ :=
      (hasOpenOrientedPath_iff_exists_chain (goodSite ω) (0, 0) v).mp hv_path
    have hlen : l.length = M := by
      have hidx : l.length < ((0, 0) :: l).length := by simp
      have hsum := isChain_orientedQuadStep_add ((0, 0) :: l) l.length hidx hchain
      have hgl : ((0, 0) :: l)[l.length]'hidx = v := by
        rw [← hlast, List.getLast_eq_getElem]; rfl
      rw [hgl, List.getElem_cons_zero] at hsum
      omega
    let f : Fin (M + 1) → ℕ × ℕ :=
      fun m ↦ ((0, 0) :: l)[m.1]'(by rw [List.length_cons, hlen]; exact m.2)
    have hf0 : f 0 = (0, 0) := rfl
    have hf_step (m : Fin M) : OrientedQuadStep (f m.castSucc) (f m.succ) :=
      List.isChain_iff_getElem.mp hchain m.1 (by rw [List.length_cons, hlen]; omega)
    have hf_true (m : Fin (M + 1)) : goodSite ω (f m) = true := by
      cases hm : m.1 with
      | zero => simpa [f, hm] using h0_true
      | succ j =>
        have hj : j < l.length := by omega
        have hmem : ((0, 0) :: l)[j + 1]'(by simp [hlen]; omega) ∈ l := by
          simp only [List.getElem_cons_succ]; exact List.getElem_mem hj
        simpa [f, hm] using hl_true _ hmem
    have hf_sum (m : Fin (M + 1)) : (f m).1 + (f m).2 = m.1 := by
      have h := isChain_orientedQuadStep_add ((0, 0) :: l) m.1
        (by rw [List.length_cons, hlen]; exact m.2) hchain
      simpa [f] using h
    have hf_path : ∀ m : Fin (M + 1), HasOpenOrientedPath (goodSite ω) (0, 0) (f m) := by
      intro m
      obtain ⟨j, hj⟩ := m
      induction j with
      | zero => exact .refl h0_true
      | succ j ih =>
        have hprev := ih (by omega)
        have hst : OrientedQuadStep (f ⟨j, by omega⟩) (f ⟨j + 1, hj⟩) := hf_step ⟨j, by omega⟩
        exact hprev.trans (.step (hf_true ⟨j, by omega⟩) hst (.refl (hf_true ⟨j + 1, hj⟩)))
    refine ⟨f, hf0, hf_step, fun m ↦ ?_⟩
    obtain ⟨y, hy, hb⟩ := hpath_prop (hf_path m) hbase
    refine ⟨y, hy, ?_⟩
    simpa only [HasBall, x, tLevel, hf_sum m] using hb
  exact hSinf_ge.trans (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hSinf_sub_ae))

end OrientedBlockEmbedding


end
end
end ProbabilityTheory
