module

public import PaperLib.Analysis.LocallyConvex.SequentialWeb

import Mathlib.Analysis.LocallyConvex.AbsConvexOpen

/-!
# Constructions and Permanence Properties for Sequential and Tight Webs

This module provides first-countable and sequentially retractive inductive-limit constructions of
sequential Robertson webs (`RobertsonWeb.ofFirstCountableTopology`,
`RobertsonWeb.ofSeqRetractiveInductive`), and subspace and finite/countable product permanence for
sequential and tight webs (`RobertsonWeb.comapSubmodule_isTight`, `HasSequentialWeb.submodule`,
`HasSequentialWeb.prod`, `HasSequentialWeb.pi_fintype`, `RobertsonWeb.piNat_isTight`).

## Main declarations

- `RobertsonWeb.ofFirstCountableTopology`, `HasSequentialWeb.of_firstCountableTopology`:
  sequential webs on first-countable locally convex spaces.
- `IsSeqRetractiveInductive`, `RobertsonWeb.ofSeqRetractiveInductive`,
  `HasSequentialWeb.of_seqRetractiveInductive`: Gilsdorf's Proposition 9 (`[TG, Prop. 9, p. 476]`)
  for sequentially retractive inductive limits.
- `RobertsonWeb.comapSubmodule`, `RobertsonWeb.comapSubmodule_isTight`,
  `HasSequentialWeb.submodule`: subspace permanence for tight and sequential webs.
- `RobertsonWeb.prod`, `HasSequentialWeb.prod`, `HasSequentialWeb.pi_fintype`,
  `RobertsonWeb.piNat`, `RobertsonWeb.piNat_isTight`: finite and countable product permanence
  (`[WR, Prop. 5, p. 720]`).
-/

public section

open Filter Function Set Topology
open scoped BigOperators Pointwise

section InternalHelpers

private lemma absConvex_half_smul_subset' {E : Type*} [AddCommGroup E] [Module ℝ E]
    {s : Set E} (hs : AbsConvex ℝ s) : (1 / 2 : ℝ) • s + (1 / 2 : ℝ) • s ⊆ s := by
  rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
  exact hs.2 hx hy (by positivity) (by positivity) (by norm_num)

private lemma absConvex_inter_neg {E : Type*} [AddCommGroup E] [Module ℝ E] {C : Set E}
    (hC0 : (0 : E) ∈ C) (hCc : Convex ℝ C) : AbsConvex ℝ (C ∩ -C) := by
  refine ⟨balanced_iff_smul_mem.mpr fun a ha x ⟨hx1, hx2⟩ ↦ ?_, hCc.inter hCc.neg⟩
  rw [Real.norm_eq_abs, abs_le] at ha
  rcases le_total 0 a with ha0 | ha0
  · refine ⟨?_, ?_⟩
    · simpa using hCc hx1 hC0 ha0 (sub_nonneg.mpr ha.2) (add_sub_cancel a 1)
    · rw [Set.mem_neg, ← smul_neg]
      simpa using hCc hx2 hC0 ha0 (sub_nonneg.mpr ha.2) (add_sub_cancel a 1)
  · have hneg0 : 0 ≤ -a := neg_nonneg.mpr ha0
    have hneg1 : -a ≤ 1 := by linarith
    refine ⟨?_, ?_⟩
    · have heq : a • x = (-a) • (-x) + (1 - (-a)) • (0 : E) := by simp [smul_neg]
      rw [heq]; exact hCc hx2 hC0 hneg0 (sub_nonneg.mpr hneg1) (add_sub_cancel (-a) 1)
    · rw [Set.mem_neg]
      have heq : -(a • x) = (-a) • x + (1 - (-a)) • (0 : E) := by simp [neg_smul]
      rw [heq]; exact hCc hx1 hC0 hneg0 (sub_nonneg.mpr hneg1) (add_sub_cancel (-a) 1)

private lemma exists_seq_absConvex_nhds_basis {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] [FirstCountableTopology E] :
    ∃ V : ℕ → Set E, (∀ k, AbsConvex ℝ (V k)) ∧ (∀ k, V k ∈ 𝓝 (0 : E)) ∧
      (∀ k, V (k + 1) + V (k + 1) ⊆ V k) ∧ HasBasis (𝓝 (0 : E)) (fun _ : ℕ ↦ True) V := by
  obtain ⟨U, hU_basis, -⟩ := IsTopologicalAddGroup.exists_antitone_basis_nhds_zero E
  have hC_ex : ∀ k : ℕ, ∃ C : Set E, C ∈ 𝓝 (0 : E) ∧ Convex ℝ C ∧ C ⊆ U k := fun k ↦ by
    obtain ⟨C, ⟨hC1, hC2⟩, hC3⟩ :=
      (LocallyConvexSpace.convex_basis_zero ℝ E).mem_iff.mp (hU_basis.mem_of_mem trivial)
    exact ⟨C, hC1, hC2, hC3⟩
  choose C hC_mem hC_conv hC_sub using hC_ex
  let D : ℕ → Set E := fun k ↦ C k ∩ -C k
  have hD_abs : ∀ k, AbsConvex ℝ (D k) := fun k ↦
    absConvex_inter_neg (mem_of_mem_nhds (hC_mem k)) (hC_conv k)
  have hD_mem : ∀ k, D k ∈ 𝓝 (0 : E) := fun k ↦ by
    refine inter_mem (hC_mem k) ?_
    exact (continuous_neg.continuousAt.preimage_mem_nhds
      (by simpa using hC_mem k) : (fun x : E ↦ -x) ⁻¹' C k ∈ 𝓝 0)
  let V : ℕ → Set E := Nat.rec (D 0) fun k prev ↦ (1 / 2 : ℝ) • (prev ∩ D (k + 1))
  have hV_abs : ∀ k, AbsConvex ℝ (V k) := Nat.rec (hD_abs 0) fun k ih ↦
    ⟨(ih.1.inter (hD_abs (k + 1)).1).smul (1 / 2), (ih.2.inter (hD_abs (k + 1)).2).smul (1 / 2)⟩
  have hV_mem : ∀ k, V k ∈ 𝓝 (0 : E) := Nat.rec (hD_mem 0) fun k ih ↦
    (set_smul_mem_nhds_zero_iff (by norm_num : (1 / 2 : ℝ) ≠ 0)).mpr (inter_mem ih (hD_mem (k + 1)))
  have hV_add : ∀ k, V (k + 1) + V (k + 1) ⊆ V k := fun k ↦ by
    refine (add_subset_add (smul_set_mono inter_subset_left)
      (smul_set_mono inter_subset_left)).trans (absConvex_half_smul_subset' (hV_abs k))
  have hV_sub_D : ∀ k, V k ⊆ D k := fun k ↦ by
    cases k with
    | zero => exact Subset.rfl
    | succ k =>
      refine (smul_set_mono inter_subset_right).trans ?_
      rintro _ ⟨y, hy, rfl⟩
      dsimp only
      exact (hD_abs (k + 1)).1.smul_mem (by norm_num) hy
  refine ⟨V, hV_abs, hV_mem, hV_add, ⟨fun W ↦ ⟨fun hW ↦ ?_, fun ⟨k, _, hkW⟩ ↦
    mem_of_superset (hV_mem k) hkW⟩⟩⟩
  obtain ⟨k, hkW⟩ := hU_basis.mem_iff.mp hW
  exact ⟨k, trivial, (hV_sub_D k).trans (inter_subset_left.trans ((hC_sub k).trans hkW))⟩

private lemma finset_sum_zero_mem {E : Type*} [AddCommMonoid E]
    (f : ℕ → Set E) (hf0 : ∀ j, (0 : E) ∈ f j) (s : Finset ℕ) :
    (0 : E) ∈ ∑ j ∈ s, f j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact ⟨0, hf0 a, 0, ih, zero_add 0⟩

private lemma set_single_subset_finset_sum {E : Type*} [AddCommMonoid E]
    (f : ℕ → Set E) (hf0 : ∀ j, (0 : E) ∈ f j) {m : ℕ} {s : Finset ℕ} (hm : m ∈ s) :
    f m ⊆ ∑ j ∈ s, f j := by
  classical
  induction s using Finset.induction_on with
  | empty => cases hm
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    rcases Finset.mem_insert.mp hm with rfl | hms
    · exact fun x hx ↦ ⟨x, hx, 0, finset_sum_zero_mem f hf0 s, add_zero x⟩
    · exact fun x hx ↦ ⟨0, hf0 a, x, ih hms hx, zero_add x⟩

private lemma finset_range_sum_set_mono {E : Type*} [AddCommMonoid E]
    {A B : Set E} (hAB : A ⊆ B) (n : ℕ) :
    ∑ _ ∈ Finset.range n, A ⊆ ∑ _ ∈ Finset.range n, B := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    exact add_subset_add ih hAB

private lemma exists_nhds_zero_finset_sum_subset {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] {U : Set E} (hU : U ∈ 𝓝 (0 : E)) :
    ∀ n : ℕ, ∃ W ∈ 𝓝 (0 : E), ∑ _ ∈ Finset.range n, W ⊆ U := by
  intro n
  induction n generalizing U with
  | zero => exact ⟨univ, univ_mem, by simpa using mem_of_mem_nhds hU⟩
  | succ n ih =>
    have hadd : (fun p : E × E ↦ p.1 + p.2) ⁻¹' U ∈ 𝓝 ((0 : E), (0 : E)) :=
      continuous_add.continuousAt.preimage_mem_nhds (by simpa using hU)
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hadd
    rcases hadd with ⟨V₁, hV₁, V₂, hV₂, hV_add⟩
    obtain ⟨W, hW, hW_sum⟩ := ih hV₂
    refine ⟨V₁ ∩ W, inter_mem hV₁ hW, ?_⟩
    rw [Finset.sum_range_succ']
    rintro _ ⟨x, hx, y, hy, rfl⟩
    dsimp only; rw [add_comm x y]
    have hmem : (y, x) ∈ V₁ ×ˢ V₂ :=
      ⟨hy.1, hW_sum (finset_range_sum_set_mono (inter_subset_right : V₁ ∩ W ⊆ W) n hx)⟩
    exact hV_add hmem

end InternalHelpers

section FirstCountableAndInductive

/-- On any first-countable locally convex real TVS, choosing a decreasing sequence of
absolutely convex `0`-neighborhoods `V k` with `V_{k+1} + V_{k+1} ⊆ V_k` produces an ordered
sequential Robertson web whose `k`-th layer consists of `V k` (`[TG, Sec. 2]`). -/
noncomputable def RobertsonWeb.ofFirstCountableTopology (E : Type*) [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] [FirstCountableTopology E] :
    RobertsonWeb E :=
  let V := (exists_seq_absConvex_nhds_basis (E := E)).choose
  let hV := (exists_seq_absConvex_nhds_basis (E := E)).choose_spec
  { sets := fun k _ ↦ V k
    absConvex := fun k _ ↦ hV.1 k
    add_subset := fun k _ _ ↦ hV.2.2.1 k
    absorbent_zero := (absorbent_nhds_zero (hV.2.1 0)).mono
      (subset_iUnion (fun _ : ℕ ↦ V 0) 0)
    absorbsIn_succ := fun k _ x _ ↦ by
      obtain ⟨r, hr_pos, hr⟩ :=
        (absorbent_iff_absorbsIn_univ.mp (absorbent_nhds_zero (hV.2.1 (k + 1)))) x (mem_univ x)
      refine ⟨r, hr_pos, fun c hc ↦ ?_⟩
      rcases hr c hc with ⟨y, hy, hyx⟩
      exact ⟨y, mem_iUnion.mpr ⟨0, hy⟩, hyx⟩ }

/-- `RobertsonWeb.ofFirstCountableTopology E` is ordered and sequential. -/
theorem RobertsonWeb.ofFirstCountableTopology_isOrdered_and_isSequential (E : Type*)
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [FirstCountableTopology E] :
    (RobertsonWeb.ofFirstCountableTopology E).IsOrdered ∧
      (RobertsonWeb.ofFirstCountableTopology E).IsSequential := by
  have hV := (exists_seq_absConvex_nhds_basis (E := E)).choose_spec
  refine ⟨fun _ _ _ _ ↦ Subset.rfl, ⟨fun U hU _ ↦ ?_, fun x hx ↦ ⟨fun _ ↦ 0, fun k ↦ ?_⟩⟩⟩
  · obtain ⟨K, _, hK⟩ := hV.2.2.2.mem_iff.mp hU
    exact ⟨K, hK⟩
  · exact eventually_atTop.mp (hx.eventually_mem (hV.2.1 k))

/-- Every first-countable locally convex real TVS (in particular every metrizable locally convex
space) has a sequential web (`[TG, Sec. 2]`). -/
instance HasSequentialWeb.of_firstCountableTopology (E : Type*) [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] [FirstCountableTopology E] :
    HasSequentialWeb E :=
  ⟨⟨RobertsonWeb.ofFirstCountableTopology E,
    (RobertsonWeb.ofFirstCountableTopology_isOrdered_and_isSequential E).2⟩⟩

/-- A sequence of continuous linear maps `ι m : E_i m →L[ℝ] E` forms a **sequentially retractive
inductive limit** (`IsSeqRetractiveInductive ι`) if `⋃ m, Set.range (ι m) = Set.univ` and every
null sequence in `E` is the image under some `ι m` of a null sequence in `E_i m`. -/
@[expose] def IsSeqRetractiveInductive {E_i : ℕ → Type*} {E : Type*}
    [∀ m, AddCommGroup (E_i m)] [∀ m, Module ℝ (E_i m)] [∀ m, TopologicalSpace (E_i m)]
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (ι : ∀ m : ℕ, E_i m →L[ℝ] E) : Prop :=
  (⋃ m : ℕ, Set.range (ι m)) = univ ∧
    ∀ x : ℕ → E, Tendsto x atTop (𝓝 0) →
      ∃ m : ℕ, ∃ y : ℕ → E_i m, Tendsto y atTop (𝓝 0) ∧ ∀ n : ℕ, ι m (y n) = x n

/-- Characterization of `IsSeqRetractiveInductive`. -/
@[simp, grind =] theorem isSeqRetractiveInductive_iff {E_i : ℕ → Type*} {E : Type*}
    [∀ m, AddCommGroup (E_i m)] [∀ m, Module ℝ (E_i m)] [∀ m, TopologicalSpace (E_i m)]
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (ι : ∀ m : ℕ, E_i m →L[ℝ] E) :
    IsSeqRetractiveInductive ι ↔
      (⋃ m : ℕ, Set.range (ι m)) = univ ∧
        ∀ x : ℕ → E, Tendsto x atTop (𝓝 0) →
          ∃ m : ℕ, ∃ y : ℕ → E_i m, Tendsto y atTop (𝓝 0) ∧ ∀ n : ℕ, ι m (y n) = x n :=
  Iff.rfl

/-- **Gilsdorf's Inductive-Limit Construction (`[TG, Prop. 9, p. 476]`)**: any sequentially
retractive inductive limit of first-countable locally convex spaces admits an ordered sequential
Robertson web (`W.sets k t = ∑ j ∈ Finset.range (t 0 + 1), ι j '' V j k`). -/
noncomputable def RobertsonWeb.ofSeqRetractiveInductive {E_i : ℕ → Type*} {E : Type*}
    [∀ m, AddCommGroup (E_i m)] [∀ m, Module ℝ (E_i m)] [∀ m, TopologicalSpace (E_i m)]
    [∀ m, IsTopologicalAddGroup (E_i m)] [∀ m, ContinuousSMul ℝ (E_i m)]
    [∀ m, LocallyConvexSpace ℝ (E_i m)] [∀ m, FirstCountableTopology (E_i m)]
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (ι : ∀ m : ℕ, E_i m →L[ℝ] E) (hcov : (⋃ m : ℕ, Set.range (ι m)) = univ) :
    RobertsonWeb E :=
  let V := fun m : ℕ ↦ (exists_seq_absConvex_nhds_basis (E := E_i m)).choose
  let hV := fun m : ℕ ↦ (exists_seq_absConvex_nhds_basis (E := E_i m)).choose_spec
  let term : ℕ → ℕ → Set E := fun j k ↦ ι j '' V j k
  have hterm_abs : ∀ j k, AbsConvex ℝ (term j k) := fun j k ↦
    ⟨fun c hc _ ⟨_, ⟨y, hy, rfl⟩, hcy⟩ ↦
        ⟨c • y, ((hV j).1 k).1.smul_mem hc hy, by dsimp only at hcy; rw [← hcy, (ι j).map_smul]⟩,
      ((hV j).1 k).2.linear_image (ι j).toLinearMap⟩
  have hterm_zero : ∀ j k, (0 : E) ∈ term j k := fun j k ↦
    ⟨0, mem_of_mem_nhds ((hV j).2.1 k), map_zero (ι j)⟩
  { sets := fun k t ↦ ∑ j ∈ Finset.range (t 0 + 1), term j k
    absConvex := fun k t ↦ by
      induction (Finset.range (t 0 + 1)) using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty]
        exact ⟨balanced_zero, convex_singleton (0 : E)⟩
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact ⟨(hterm_abs a k).1.add ih.1, (hterm_abs a k).2.add ih.2⟩
    add_subset := fun k t n ↦ by
      have h0 : Fin.snoc (α := fun _ ↦ ℕ) t n 0 = t 0 :=
        Fin.snoc_castSucc (α := fun _ ↦ ℕ) n t (0 : Fin (k + 1))
      rw [h0]
      induction (Finset.range (t 0 + 1)) using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        have hrearr : (term a (k + 1) + ∑ j ∈ s, term j (k + 1)) +
            (term a (k + 1) + ∑ j ∈ s, term j (k + 1)) =
            (term a (k + 1) + term a (k + 1)) +
              (∑ j ∈ s, term j (k + 1) + ∑ j ∈ s, term j (k + 1)) := by
          abel
        rw [hrearr]
        refine add_subset_add ?_ ih
        rintro _ ⟨_, ⟨y₁, hy₁, rfl⟩, _, ⟨y₂, hy₂, rfl⟩, rfl⟩
        dsimp only
        rw [← map_add]
        exact mem_image_of_mem _ ((hV a).2.2.1 k (add_mem_add hy₁ hy₂))
    absorbent_zero := fun x ↦ by
      obtain ⟨m, y, rfl⟩ := mem_iUnion.mp (hcov.symm ▸ mem_univ x)
      obtain ⟨r, hr_pos, hr⟩ :=
        (absorbent_iff_absorbsIn_univ.mp (absorbent_nhds_zero ((hV m).2.1 0))) y (mem_univ y)
      refine Absorbs.of_norm ⟨r, fun c hc z hz ↦ ?_⟩
      rw [mem_singleton_iff.mp hz]
      obtain ⟨u, hu, hu_eq⟩ := hr c hc
      dsimp only at hu_eq
      refine ⟨ι m u, mem_iUnion.mpr ⟨m, ?_⟩, ?_⟩
      · exact set_single_subset_finset_sum (fun j ↦ term j 0) (fun j ↦ hterm_zero j 0)
          (Finset.mem_range.mpr (Nat.lt_succ_self m)) (mem_image_of_mem _ hu)
      · dsimp only
        rw [← (ι m).map_smul, hu_eq]
    absorbsIn_succ := fun k t x hx ↦ by
      have h0 : Fin.snoc (α := fun _ ↦ ℕ) t 0 0 = t 0 :=
        Fin.snoc_castSucc (α := fun _ ↦ ℕ) 0 t (0 : Fin (k + 1))
      have hex : ∀ s : Finset ℕ, ∀ x ∈ ∑ j ∈ s, term j k,
          ∃ r : ℝ, 0 < r ∧ ∀ c : ℝ, r ≤ ‖c‖ → x ∈ c • ∑ j ∈ s, term j (k + 1) := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          intro x hx
          rw [Finset.sum_empty] at hx
          subst hx
          exact ⟨1, one_pos, fun c _ ↦ ⟨0, by simp, smul_zero c⟩⟩
        | insert a s ha ih =>
          intro x hx
          rw [Finset.sum_insert ha] at hx
          rcases hx with ⟨_, ⟨y, _, rfl⟩, w, hw, rfl⟩
          obtain ⟨r₁, hr₁, h₁⟩ :=
            (absorbent_iff_absorbsIn_univ.mp (absorbent_nhds_zero ((hV a).2.1 (k + 1))))
              y (mem_univ y)
          obtain ⟨r₂, hr₂, h₂⟩ := ih w hw
          refine ⟨max r₁ r₂, lt_max_iff.mpr (Or.inl hr₁), fun c hc ↦ ?_⟩
          obtain ⟨u₁, hu₁, hu₁_eq⟩ := h₁ c ((le_max_left r₁ r₂).trans hc)
          obtain ⟨u₂, hu₂, hu₂_eq⟩ := h₂ c ((le_max_right r₁ r₂).trans hc)
          dsimp only at hu₁_eq hu₂_eq
          rw [Finset.sum_insert ha]
          refine ⟨ι a u₁ + u₂, add_mem_add (mem_image_of_mem _ hu₁) hu₂, ?_⟩
          dsimp only
          rw [smul_add, ← (ι a).map_smul, hu₁_eq, hu₂_eq]
      rcases hex (Finset.range (t 0 + 1)) x hx with ⟨r, hr_pos, hr⟩
      refine ⟨r, hr_pos, fun c hc ↦ ?_⟩
      obtain ⟨z, hz, hz_eq⟩ := hr c hc
      refine ⟨z, mem_iUnion.mpr ⟨0, ?_⟩, hz_eq⟩
      rwa [h0] }

/-- `RobertsonWeb.ofSeqRetractiveInductive ι hcov` is ordered and sequential whenever `ι` is
sequentially retractive. -/
theorem RobertsonWeb.ofSeqRetractiveInductive_isOrdered_and_isSequential
    {E_i : ℕ → Type*} {E : Type*}
    [∀ m, AddCommGroup (E_i m)] [∀ m, Module ℝ (E_i m)] [∀ m, TopologicalSpace (E_i m)]
    [∀ m, IsTopologicalAddGroup (E_i m)] [∀ m, ContinuousSMul ℝ (E_i m)]
    [∀ m, LocallyConvexSpace ℝ (E_i m)] [∀ m, FirstCountableTopology (E_i m)]
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    (ι : ∀ m : ℕ, E_i m →L[ℝ] E) (hseq : IsSeqRetractiveInductive ι) :
    (RobertsonWeb.ofSeqRetractiveInductive ι hseq.1).IsOrdered ∧
      (RobertsonWeb.ofSeqRetractiveInductive ι hseq.1).IsSequential := by
  have hV := fun m : ℕ ↦ (exists_seq_absConvex_nhds_basis (E := E_i m)).choose_spec
  let term : ℕ → ℕ → Set E :=
    fun j k ↦ ι j '' (exists_seq_absConvex_nhds_basis (E := E_i j)).choose k
  have hterm_zero : ∀ j k, (0 : E) ∈ term j k := fun j k ↦
    ⟨0, mem_of_mem_nhds ((hV j).2.1 k), map_zero (ι j)⟩
  have hV_anti : ∀ j, Antitone ((exists_seq_absConvex_nhds_basis (E := E_i j)).choose) :=
    fun j ↦ antitone_nat_of_succ_le fun k x hx ↦ by
      have h1 : (1 / 2 : ℝ) • (x + x) ∈
          (exists_seq_absConvex_nhds_basis (E := E_i j)).choose k :=
        ((hV j).1 k).1.smul_mem (by norm_num) ((hV j).2.2.1 k (add_mem_add hx hx))
      have h2 : (1 / 2 : ℝ) • (x + x) = x := by
        rw [← two_smul ℝ x, smul_smul]; norm_num
      rwa [h2] at h1
  refine ⟨fun k r s hrs ↦ Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_subset_range.mpr (Nat.add_le_add_right (hrs 0) 1))
    (fun j _ _ ↦ singleton_subset_iff.mpr (hterm_zero j k)), ⟨fun U hU s ↦ ?_, fun x hx ↦ ?_⟩⟩
  · obtain ⟨W, hW_mem, hW_sum⟩ := exists_nhds_zero_finset_sum_subset hU (s 0 + 1)
    have hK_ex : ∀ j : ℕ, ∃ K : ℕ, term j K ⊆ W := fun j ↦ by
      obtain ⟨K, _, hK⟩ := (hV j).2.2.2.mem_iff.mp
        ((ι j).continuous.continuousAt.preimage_mem_nhds (by simpa using hW_mem))
      exact ⟨K, image_subset_iff.mpr hK⟩
    choose K hK using hK_ex
    let Kmax : ℕ := (Finset.range (s 0 + 1)).sup K
    refine ⟨Kmax, ?_⟩
    have hsub : ∑ j ∈ Finset.range (s 0 + 1), term j Kmax ⊆
        ∑ _ ∈ Finset.range (s 0 + 1), W :=
      Finset.sum_le_sum fun j hj ↦
        (Set.image_mono (hV_anti j (Finset.le_sup hj))).trans (hK j)
    exact hsub.trans hW_sum
  · obtain ⟨m, y, hy_tendsto, hy_eq⟩ := hseq.2 x hx
    refine ⟨fun _ ↦ m, fun k ↦ ?_⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hy_tendsto.eventually_mem ((hV m).2.1 k))
    refine ⟨N, fun n hn ↦ ?_⟩
    exact set_single_subset_finset_sum (fun j ↦ term j k) (fun j ↦ hterm_zero j k)
      (Finset.mem_range.mpr (Nat.lt_succ_self m)) ⟨y n, hN n hn, hy_eq n⟩

/-- Every sequentially retractive inductive limit of first-countable locally convex spaces has a
sequential web (`[TG, Prop. 9, p. 476]`). -/
theorem HasSequentialWeb.of_seqRetractiveInductive {E_i : ℕ → Type*} {E : Type*}
    [∀ m, AddCommGroup (E_i m)] [∀ m, Module ℝ (E_i m)] [∀ m, TopologicalSpace (E_i m)]
    [∀ m, IsTopologicalAddGroup (E_i m)] [∀ m, ContinuousSMul ℝ (E_i m)]
    [∀ m, LocallyConvexSpace ℝ (E_i m)] [∀ m, FirstCountableTopology (E_i m)]
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    (ι : ∀ m : ℕ, E_i m →L[ℝ] E) (hseq : IsSeqRetractiveInductive ι) :
    HasSequentialWeb E :=
  ⟨⟨RobertsonWeb.ofSeqRetractiveInductive ι hseq.1,
    (RobertsonWeb.ofSeqRetractiveInductive_isOrdered_and_isSequential ι hseq).2⟩⟩

end FirstCountableAndInductive

section SubspaceAndProductPermanence

/-- Restriction of a Robertson web to a linear subspace `L ≤ E`. -/
@[expose] def RobertsonWeb.comapSubmodule {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (W : RobertsonWeb E) (L : Submodule ℝ E) : RobertsonWeb L where
  sets k t := L.subtype ⁻¹' W.sets k t
  absConvex k t :=
    ⟨(W.absConvex k t).1.mulActionHom_preimage L.subtype.toMulActionHom,
      (W.absConvex k t).2.linear_preimage L.subtype⟩
  add_subset k t n := fun _ ⟨x, hx, y, hy, hxy⟩ ↦ by
    cases hxy; exact W.add_subset k t n (add_mem_add hx hy)
  absorbent_zero := by
    rw [← preimage_iUnion]
    intro x
    obtain ⟨r, hr_pos, hr⟩ :=
      (absorbent_iff_absorbsIn_univ.mp W.absorbent_zero) (x : E) (mem_univ (x : E))
    refine Absorbs.of_norm ⟨r, fun c hc z hz ↦ ?_⟩
    rw [mem_singleton_iff.mp hz]
    obtain ⟨y, hy, hyx⟩ := hr c hc
    have hc0 : c ≠ 0 := norm_pos_iff.mp (hr_pos.trans_le hc)
    have hy_mem : y ∈ L := by
      have h1 : c⁻¹ • (x : E) ∈ L := L.smul_mem c⁻¹ x.2
      rwa [← hyx, inv_smul_smul₀ hc0] at h1
    exact ⟨⟨y, hy_mem⟩, hy, Subtype.ext hyx⟩
  absorbsIn_succ k t x hx := by
    obtain ⟨r, hr_pos, hr⟩ := W.absorbsIn_succ k t (x : E) hx
    refine ⟨r, hr_pos, fun c hc ↦ ?_⟩
    obtain ⟨y, hy, hyx⟩ := hr c hc
    have hc0 : c ≠ 0 := norm_pos_iff.mp (hr_pos.trans_le hc)
    have hy_mem : y ∈ L := by
      have h1 : c⁻¹ • (x : E) ∈ L := L.smul_mem c⁻¹ x.2
      rwa [← hyx, inv_smul_smul₀ hc0] at h1
    rw [← preimage_iUnion]
    exact ⟨⟨y, hy_mem⟩, hy, Subtype.ext hyx⟩

/-- Evaluation of `(W.comapSubmodule L).sets`. -/
@[simp, grind =] theorem RobertsonWeb.comapSubmodule_sets {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (W : RobertsonWeb E) (L : Submodule ℝ E) (k : ℕ) (t : Fin (k + 1) → ℕ) :
    (W.comapSubmodule L).sets k t = L.subtype ⁻¹' W.sets k t := rfl

/-- Restriction of a tight Robertson web to a closed subspace is tight. -/
theorem RobertsonWeb.comapSubmodule_isTight {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {W : RobertsonWeb E} (hW : W.IsTight)
    (L : Submodule ℝ E) (hL : IsClosed (L : Set E)) :
    (W.comapSubmodule L).IsTight := by
  intro s x hx
  obtain ⟨v, hv_sum, hv_mem⟩ := hW s (fun k ↦ (x k : E)) hx
  have hvL : ∀ m, v m ∈ L := fun m ↦ hL.mem_of_tendsto (hv_sum m).tendsto_sum_nat
    (Eventually.of_forall fun n ↦ L.sum_mem fun r _ ↦ (x (m + r)).2)
  refine ⟨fun m ↦ ⟨v m, hvL m⟩, fun m ↦ ?_, fun k ↦ hv_mem k⟩
  exact (Topology.IsInducing.hasSum_iff (g := L.subtype) Topology.IsInducing.subtypeVal
    (fun r ↦ x (m + r)) ⟨v m, hvL m⟩).mp (hv_sum m)

/-- Restriction of a sequential Robertson web to any linear subspace is sequential. -/
theorem RobertsonWeb.comapSubmodule_isSequential {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {W : RobertsonWeb E} (hW : W.IsSequential) (L : Submodule ℝ E) :
    (W.comapSubmodule L).IsSequential := by
  refine ⟨fun U hU s ↦ ?_, fun x hx ↦ ?_⟩
  · rw [nhds_induced, Filter.mem_comap] at hU
    rcases hU with ⟨V, hV, hVU⟩
    obtain ⟨K, hK⟩ := hW.1 V hV s
    exact ⟨K, fun x hx ↦ hVU (hK hx)⟩
  · obtain ⟨s, hs⟩ := hW.2 (fun n ↦ (x n : E)) (continuous_subtype_val.continuousAt.tendsto.comp hx)
    exact ⟨s, hs⟩

/-- Any linear subspace of a space with a sequential web has a sequential web. -/
instance HasSequentialWeb.submodule {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [HasSequentialWeb E] (L : Submodule ℝ E) : HasSequentialWeb L :=
  let ⟨W, hW⟩ := HasSequentialWeb.nonempty_sequentialWeb (E := E)
  ⟨⟨W.comapSubmodule L, RobertsonWeb.comapSubmodule_isSequential hW L⟩⟩

/-- Binary product of two Robertson webs. -/
@[expose] def RobertsonWeb.prod {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    (W₁ : RobertsonWeb E) (W₂ : RobertsonWeb F) : RobertsonWeb (E × F) where
  sets k t :=
    W₁.sets k (fun i ↦ (Nat.unpair (t i)).1) ×ˢ W₂.sets k (fun i ↦ (Nat.unpair (t i)).2)
  absConvex k t :=
    ⟨balanced_iff_smul_mem.mpr fun _ hc _ hp ↦
        ⟨(W₁.absConvex k _).1.smul_mem hc hp.1, (W₂.absConvex k _).1.smul_mem hc hp.2⟩,
      fun _ hx _ hy _ _ ha hb hab ↦
        ⟨(W₁.absConvex k _).2 hx.1 hy.1 ha hb hab, (W₂.absConvex k _).2 hx.2 hy.2 ha hb hab⟩⟩
  add_subset k t n := by
    have h1 : (fun i : Fin (k + 2) ↦ (Nat.unpair (Fin.snoc (α := fun _ ↦ ℕ) t n i)).1) =
        Fin.snoc (fun i : Fin (k + 1) ↦ (Nat.unpair (t i)).1) (Nat.unpair n).1 :=
      funext (Fin.lastCases (by simp) fun j ↦ by simp)
    have h2 : (fun i : Fin (k + 2) ↦ (Nat.unpair (Fin.snoc (α := fun _ ↦ ℕ) t n i)).2) =
        Fin.snoc (fun i : Fin (k + 1) ↦ (Nat.unpair (t i)).2) (Nat.unpair n).2 :=
      funext (Fin.lastCases (by simp) fun j ↦ by simp)
    rw [h1, h2]
    rintro ⟨x₁, x₂⟩ ⟨⟨a₁, a₂⟩, ⟨ha₁, ha₂⟩, ⟨b₁, b₂⟩, ⟨hb₁, hb₂⟩, hEq⟩
    cases hEq
    exact ⟨W₁.add_subset k _ (Nat.unpair n).1 (add_mem_add ha₁ hb₁),
      W₂.add_subset k _ (Nat.unpair n).2 (add_mem_add ha₂ hb₂)⟩
  absorbent_zero := fun ⟨x₁, x₂⟩ ↦ by
    obtain ⟨r₁, hr₁, h₁⟩ := (absorbent_iff_absorbsIn_univ.mp W₁.absorbent_zero) x₁ (mem_univ x₁)
    obtain ⟨r₂, hr₂, h₂⟩ := (absorbent_iff_absorbsIn_univ.mp W₂.absorbent_zero) x₂ (mem_univ x₂)
    refine Absorbs.of_norm ⟨max r₁ r₂, fun c hc z hz ↦ ?_⟩
    rw [mem_singleton_iff.mp hz]
    obtain ⟨y₁, hy₁, hy₁_eq⟩ := h₁ c ((le_max_left r₁ r₂).trans hc)
    obtain ⟨y₂, hy₂, hy₂_eq⟩ := h₂ c ((le_max_right r₁ r₂).trans hc)
    obtain ⟨n₁, hn₁⟩ := mem_iUnion.mp hy₁
    obtain ⟨n₂, hn₂⟩ := mem_iUnion.mp hy₂
    have hm₁ : y₁ ∈ W₁.sets 0 (fun _ ↦ (Nat.unpair (Nat.pair n₁ n₂)).1) := by simpa using hn₁
    have hm₂ : y₂ ∈ W₂.sets 0 (fun _ ↦ (Nat.unpair (Nat.pair n₁ n₂)).2) := by simpa using hn₂
    have hpair : (y₁, y₂) ∈ W₁.sets 0 (fun _ ↦ (Nat.unpair (Nat.pair n₁ n₂)).1) ×ˢ
        W₂.sets 0 (fun _ ↦ (Nat.unpair (Nat.pair n₁ n₂)).2) := ⟨hm₁, hm₂⟩
    exact ⟨(y₁, y₂), mem_iUnion.mpr ⟨Nat.pair n₁ n₂, hpair⟩, Prod.ext hy₁_eq hy₂_eq⟩
  absorbsIn_succ k t p hp := by
    rcases p with ⟨x₁, x₂⟩
    rw [Set.mem_prod] at hp
    rcases hp with ⟨hx₁, hx₂⟩
    obtain ⟨r₁, hr₁, h₁⟩ := W₁.absorbsIn_succ k _ x₁ hx₁
    obtain ⟨r₂, hr₂, h₂⟩ := W₂.absorbsIn_succ k _ x₂ hx₂
    refine ⟨max r₁ r₂, lt_max_iff.mpr (Or.inl hr₁), fun c hc ↦ ?_⟩
    obtain ⟨y₁, hy₁, hy₁_eq⟩ := h₁ c ((le_max_left r₁ r₂).trans hc)
    obtain ⟨y₂, hy₂, hy₂_eq⟩ := h₂ c ((le_max_right r₁ r₂).trans hc)
    obtain ⟨n₁, hn₁⟩ := mem_iUnion.mp hy₁
    obtain ⟨n₂, hn₂⟩ := mem_iUnion.mp hy₂
    have h1 : (fun i : Fin (k + 2) ↦
        (Nat.unpair (Fin.snoc (α := fun _ ↦ ℕ) t (Nat.pair n₁ n₂) i)).1) =
        Fin.snoc (fun i : Fin (k + 1) ↦ (Nat.unpair (t i)).1) n₁ :=
      funext (Fin.lastCases (by simp) fun j ↦ by simp)
    have h2 : (fun i : Fin (k + 2) ↦
        (Nat.unpair (Fin.snoc (α := fun _ ↦ ℕ) t (Nat.pair n₁ n₂) i)).2) =
        Fin.snoc (fun i : Fin (k + 1) ↦ (Nat.unpair (t i)).2) n₂ :=
      funext (Fin.lastCases (by simp) fun j ↦ by simp)
    refine ⟨(y₁, y₂), mem_iUnion.mpr ⟨Nat.pair n₁ n₂, ?_⟩, Prod.ext hy₁_eq hy₂_eq⟩
    rw [h1, h2]; exact ⟨hn₁, hn₂⟩

/-- Binary product of two sequential Robertson webs is sequential (`[main.tex, Prop. 1(b)]`). -/
theorem RobertsonWeb.prod_isSequential {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    {W₁ : RobertsonWeb E} {W₂ : RobertsonWeb F}
    (hW₁ : W₁.IsSequential) (hW₂ : W₂.IsSequential) :
    (W₁.prod W₂).IsSequential := by
  refine ⟨fun U hU s ↦ ?_, fun w hw ↦ ?_⟩
  · rw [nhds_prod_eq, Filter.mem_prod_iff] at hU
    rcases hU with ⟨U₁, hU₁, U₂, hU₂, hU_sub⟩
    obtain ⟨K₁, hK₁⟩ := hW₁.1 U₁ hU₁ (fun i ↦ (Nat.unpair (s i)).1)
    obtain ⟨K₂, hK₂⟩ := hW₂.1 U₂ hU₂ (fun i ↦ (Nat.unpair (s i)).2)
    refine ⟨max K₁ K₂, fun p hp ↦ ?_⟩
    rcases p with ⟨x₁, x₂⟩
    simp only [RobertsonWeb.strand_apply, RobertsonWeb.prod, Set.mem_prod] at hp
    rcases hp with ⟨hx₁, hx₂⟩
    refine hU_sub ⟨hK₁ ?_, hK₂ ?_⟩
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (le_max_left K₁ K₂)
      rcases W₁.strand_add_subset_pow_half_smul (fun i ↦ (Nat.unpair (s i)).1) K₁ d
        (hd ▸ hx₁) with ⟨y, hy, rfl⟩
      exact (W₁.absConvex K₁ _).1.smul_mem
        (by rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
            exact pow_le_one₀ (by positivity) (by norm_num)) hy
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (le_max_right K₁ K₂)
      rcases W₂.strand_add_subset_pow_half_smul (fun i ↦ (Nat.unpair (s i)).2) K₂ d
        (hd ▸ hx₂) with ⟨y, hy, rfl⟩
      exact (W₂.absConvex K₂ _).1.smul_mem
        (by rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
            exact pow_le_one₀ (by positivity) (by norm_num)) hy
  · obtain ⟨s₁, hs₁⟩ := hW₁.2 (fun n ↦ (w n).1) (continuous_fst.continuousAt.tendsto.comp hw)
    obtain ⟨s₂, hs₂⟩ := hW₂.2 (fun n ↦ (w n).2) (continuous_snd.continuousAt.tendsto.comp hw)
    refine ⟨fun i ↦ Nat.pair (s₁ i) (s₂ i), fun k ↦ ?_⟩
    obtain ⟨N₁, hN₁⟩ := hs₁ k
    obtain ⟨N₂, hN₂⟩ := hs₂ k
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    simp only [RobertsonWeb.strand_apply, RobertsonWeb.prod, Nat.unpair_pair, Set.mem_prod]
    exact ⟨hN₁ n ((le_max_left N₁ N₂).trans hn), hN₂ n ((le_max_right N₁ N₂).trans hn)⟩

/-- Binary product of two spaces with sequential webs has a sequential web
(`[main.tex, Prop. 1(b)]`). -/
instance HasSequentialWeb.prod {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [HasSequentialWeb E] [HasSequentialWeb F] : HasSequentialWeb (E × F) :=
  let ⟨W₁, hW₁⟩ := HasSequentialWeb.nonempty_sequentialWeb (E := E)
  let ⟨W₂, hW₂⟩ := HasSequentialWeb.nonempty_sequentialWeb (E := F)
  ⟨⟨W₁.prod W₂, RobertsonWeb.prod_isSequential hW₁ hW₂⟩⟩

private def robertsonWebMapCLE {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] (e : E ≃L[ℝ] F) (W : RobertsonWeb E) :
    RobertsonWeb F where
  sets k t := e '' W.sets k t
  absConvex k t :=
    ⟨fun c hc _ ⟨_, ⟨y, hy, rfl⟩, hcy⟩ ↦
        ⟨c • y, (W.absConvex k t).1.smul_mem hc hy, by dsimp only at hcy; rw [← hcy, e.map_smul]⟩,
      (W.absConvex k t).2.linear_image e.toLinearMap⟩
  add_subset k t n _ := fun ⟨_, ⟨x₁, hx₁, h₁⟩, _, ⟨x₂, hx₂, h₂⟩, hadd⟩ ↦
    ⟨x₁ + x₂, W.add_subset k t n (add_mem_add hx₁ hx₂),
      by dsimp only at h₁ h₂ hadd; rw [← hadd, ← h₁, ← h₂, map_add]⟩
  absorbent_zero x := by
    obtain ⟨r, hr_pos, hr⟩ :=
      (absorbent_iff_absorbsIn_univ.mp W.absorbent_zero) (e.symm x) (mem_univ (e.symm x))
    refine Absorbs.of_norm ⟨r, fun c hc z hz ↦ ?_⟩
    rw [mem_singleton_iff.mp hz]
    obtain ⟨y, hy, hyx⟩ := hr c hc
    dsimp only at hyx
    obtain ⟨n₀, hn₀⟩ := mem_iUnion.mp hy
    refine ⟨e y, mem_iUnion.mpr ⟨n₀, mem_image_of_mem _ hn₀⟩, ?_⟩
    change c • e y = x
    rw [← e.map_smul, hyx, e.apply_symm_apply]
  absorbsIn_succ k t x hx := by
    rcases hx with ⟨y, hy, rfl⟩
    obtain ⟨r, hr_pos, hr⟩ := W.absorbsIn_succ k t y hy
    refine ⟨r, hr_pos, fun c hc ↦ ?_⟩
    obtain ⟨z, hz, hzy⟩ := hr c hc
    dsimp only at hzy
    obtain ⟨n, hn⟩ := mem_iUnion.mp hz
    exact ⟨e z, mem_iUnion.mpr ⟨n, mem_image_of_mem _ hn⟩,
      (e.map_smul c z).symm.trans (congrArg e hzy)⟩

private lemma robertsonWebMapCLE_isSequential {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    (e : E ≃L[ℝ] F) {W : RobertsonWeb E} (hW : W.IsSequential) :
    (robertsonWebMapCLE e W).IsSequential := by
  refine ⟨fun U hU s ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨K, hK⟩ := hW.1 (e ⁻¹' U) (e.continuous.continuousAt.preimage_mem_nhds
      (by simpa using hU)) s
    exact ⟨K, image_subset_iff.mpr hK⟩
  · obtain ⟨s, hs⟩ := hW.2 (fun n ↦ e.symm (x n))
      (map_zero e.symm ▸ e.symm.continuous.continuousAt.tendsto.comp hx)
    refine ⟨s, fun k ↦ ?_⟩
    obtain ⟨N, hN⟩ := hs k
    exact ⟨N, fun n hn ↦ ⟨e.symm (x n), hN n hn, e.apply_symm_apply (x n)⟩⟩

private lemma hasSequentialWeb_pi_fin : ∀ (n : ℕ) (E : Fin n → Type*)
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)] [∀ i, TopologicalSpace (E i)]
    [∀ i, HasSequentialWeb (E i)], HasSequentialWeb (∀ i, E i)
  | 0, E, _, _, _, _ =>
    ⟨⟨{
      sets := fun _ _ ↦ univ
      absConvex := fun _ _ ↦ ⟨balanced_univ, convex_univ⟩
      add_subset := fun _ _ _ _ _ ↦ mem_univ _
      absorbent_zero := fun x ↦ by simp only [iUnion_const]; exact absorbent_univ x
      absorbsIn_succ := fun _ _ x _ ↦ ⟨1, one_pos, fun _ _ ↦
        ⟨0, mem_iUnion.mpr ⟨0, mem_univ _⟩, Subsingleton.elim _ _⟩⟩
    }, ⟨fun U hU _ ↦ ⟨0, fun x _ ↦ by convert mem_of_mem_nhds hU⟩,
      fun _ _ ↦ ⟨fun _ ↦ 0, fun _ ↦ ⟨0, fun _ _ ↦ mem_univ _⟩⟩⟩⟩⟩
  | n + 1, E, _, _, _, _ => by
    obtain ⟨W₀, hW₀⟩ := HasSequentialWeb.nonempty_sequentialWeb (E := E 0)
    obtain ⟨W₁, hW₁⟩ := hasSequentialWeb_pi_fin n (fun i : Fin n ↦ E i.succ)
    let equiv : (E 0 × ∀ i : Fin n, E i.succ) ≃L[ℝ] (∀ i : Fin (n + 1), E i) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun f ↦ (f 0, fun i ↦ f i.succ)
        map_add' := fun _ _ ↦ by ext i; cases i using Fin.cases <;> rfl
        map_smul' := fun _ _ ↦ by ext i; cases i using Fin.cases <;> rfl
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun f ↦ by ext i; cases i using Fin.cases <;> rfl
        continuous_toFun := continuous_pi fun i ↦
          Fin.cases continuous_fst (fun j ↦ (continuous_apply j).comp continuous_snd) i
        continuous_invFun := continuous_prodMk.mpr
          ⟨continuous_apply 0, continuous_pi fun i ↦ continuous_apply i.succ⟩ }
    exact ⟨⟨robertsonWebMapCLE equiv (W₀.prod W₁),
      robertsonWebMapCLE_isSequential equiv (RobertsonWeb.prod_isSequential hW₀ hW₁)⟩⟩

/-- Finite products of spaces with sequential webs have sequential webs. -/
instance HasSequentialWeb.pi_fintype {ι : Type*} [Finite ι] {E : ι → Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)] [∀ i, TopologicalSpace (E i)]
    [∀ i, HasSequentialWeb (E i)] : HasSequentialWeb (∀ i, E i) := by
  obtain ⟨_⟩ := nonempty_fintype ι
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let eCLE := ContinuousLinearEquiv.piCongrLeft ℝ E e
  obtain ⟨W, hW⟩ := hasSequentialWeb_pi_fin (Fintype.card ι) (fun i ↦ E (e i))
  exact ⟨⟨robertsonWebMapCLE eCLE W, robertsonWebMapCLE_isSequential eCLE hW⟩⟩

/-- Coordinate projection `decodeCoord n j` extracted via iterated Cantor unpairing. -/
@[expose] def decodeCoord : ℕ → ℕ → ℕ
  | n, 0 => (Nat.unpair n).1
  | n, j + 1 => decodeCoord (Nat.unpair n).2 j

@[simp] lemma decodeCoord_zero (n : ℕ) : decodeCoord n 0 = (Nat.unpair n).1 := rfl

@[simp] lemma decodeCoord_succ (n j : ℕ) :
    decodeCoord n (j + 1) = decodeCoord (Nat.unpair n).2 j := rfl

private lemma exists_decodeCoord_eq :
    ∀ (M : ℕ) (f : Fin M → ℕ), ∃ n : ℕ, ∀ j : Fin M, decodeCoord n j.1 = f j
  | 0, _ => ⟨0, fun j ↦ j.elim0⟩
  | M + 1, f => by
    obtain ⟨n', hn'⟩ := exists_decodeCoord_eq M (fun j : Fin M ↦ f j.succ)
    refine ⟨Nat.pair (f 0) n', Fin.cases ?_ fun j ↦ ?_⟩
    · simp
    · simpa using hn' j

private lemma mem_sets_cast {E : Type*} (S : ∀ k : ℕ, (Fin (k + 1) → ℕ) → Set E)
    {k₁ k₂ : ℕ} (hk : k₁ = k₂) {f₁ : Fin (k₁ + 1) → ℕ} {f₂ : Fin (k₂ + 1) → ℕ}
    (hf : ∀ (i : ℕ) (h₁ : i < k₁ + 1) (h₂ : i < k₂ + 1), f₁ ⟨i, h₁⟩ = f₂ ⟨i, h₂⟩)
    {x : E} (hx : x ∈ S k₁ f₁) : x ∈ S k₂ f₂ := by
  subst hk
  have hfun : f₁ = f₂ := funext fun ⟨i, hi⟩ ↦ hf i hi hi
  rw [← hfun]
  exact hx

private lemma decodeCoord_snoc_piNat {k j n i : ℕ} (hj : j ≤ k) (hi_lt : i < k - j + 1 + 1)
    (t : Fin (k + 1) → ℕ) :
    decodeCoord (Fin.snoc (α := fun _ ↦ ℕ) t n ⟨j + i, by omega⟩) j =
      Fin.snoc (α := fun _ ↦ ℕ)
        (fun r : Fin (k - j + 1) ↦ decodeCoord (t ⟨j + r.1, by omega⟩) j)
        (decodeCoord n j) ⟨i, hi_lt⟩ := by
  by_cases hi : i < k - j + 1
  · have h1 : (⟨j + i, by omega⟩ : Fin (k + 2)) = Fin.castSucc ⟨j + i, by omega⟩ := rfl
    have h2 : (⟨i, hi_lt⟩ : Fin (k - j + 1 + 1)) = Fin.castSucc ⟨i, hi⟩ := rfl
    rw [h1, Fin.snoc_castSucc (α := fun _ ↦ ℕ), h2, Fin.snoc_castSucc (α := fun _ ↦ ℕ)]
  · have hi_eq : i = k - j + 1 := by omega
    have h1 : (⟨j + i, by omega⟩ : Fin (k + 2)) = Fin.last (k + 1) := Fin.ext (by simp; omega)
    have h2 : (⟨i, hi_lt⟩ : Fin (k - j + 1 + 1)) = Fin.last (k - j + 1) :=
      Fin.ext (by simp; omega)
    rw [h1, Fin.snoc_last (α := fun _ ↦ ℕ), h2, Fin.snoc_last (α := fun _ ↦ ℕ)]

/-- Countable product `∀ j : ℕ, E j` of Robertson webs (`[WR, Prop. 5, p. 720]`). -/
@[expose] def RobertsonWeb.piNat {E : ℕ → Type*} [∀ j, AddCommGroup (E j)] [∀ j, Module ℝ (E j)]
    [∀ j, TopologicalSpace (E j)] (W : ∀ j : ℕ, RobertsonWeb (E j)) :
    RobertsonWeb (∀ j : ℕ, E j) where
  sets k t := {x : ∀ j : ℕ, E j | ∀ (j : ℕ) (hj : j ≤ k),
    x j ∈ (W j).sets (k - j) (fun i : Fin (k - j + 1) ↦ decodeCoord (t ⟨j + i.1, by omega⟩) j)}
  absConvex k t :=
    ⟨balanced_iff_smul_mem.mpr fun c hc x hx j hj ↦
        ((W j).absConvex (k - j) _).1.smul_mem hc (hx j hj),
      fun x hx y hy a b ha hb hab j hj ↦
        ((W j).absConvex (k - j) _).2 (hx j hj) (hy j hj) ha hb hab⟩
  add_subset k t n := by
    rintro _ ⟨x, hx, y, hy, rfl⟩ j hj
    let t_j : Fin (k - j + 1) → ℕ := fun i ↦ decodeCoord (t ⟨j + i.1, by omega⟩) j
    have hx' : x j ∈ (W j).sets ((k - j) + 1) (Fin.snoc t_j (decodeCoord n j)) :=
      mem_sets_cast (W j).sets (by omega)
        (fun i _ h₂ ↦ decodeCoord_snoc_piNat (by omega) h₂ t) (hx j (by omega))
    have hy' : y j ∈ (W j).sets ((k - j) + 1) (Fin.snoc t_j (decodeCoord n j)) :=
      mem_sets_cast (W j).sets (by omega)
        (fun i _ h₂ ↦ decodeCoord_snoc_piNat (by omega) h₂ t) (hy j (by omega))
    exact (W j).add_subset (k - j) t_j (decodeCoord n j) (add_mem_add hx' hy')
  absorbent_zero x := by
    obtain ⟨r, hr_pos, hr⟩ :=
      (absorbent_iff_absorbsIn_univ.mp (W 0).absorbent_zero) (x 0) (mem_univ (x 0))
    refine Absorbs.of_norm ⟨r, fun c hc z hz ↦ ?_⟩
    rw [mem_singleton_iff.mp hz]
    obtain ⟨y₀, hy₀, hy₀_eq⟩ := hr c hc
    dsimp only at hy₀_eq
    obtain ⟨m₀, hm₀⟩ := mem_iUnion.mp hy₀
    have hc0 : c ≠ 0 := norm_pos_iff.mp (hr_pos.trans_le hc)
    let y : ∀ j : ℕ, E j := fun j ↦ if h : j = 0 then h ▸ y₀ else c⁻¹ • x j
    refine ⟨y, mem_iUnion.mpr ⟨Nat.pair m₀ 0, fun j hj ↦ ?_⟩, ?_⟩
    · obtain rfl : j = 0 := by omega
      simp only [y, ↓reduceDIte]
      exact mem_sets_cast (W 0).sets (by omega) (fun i _ h₂ ↦ by
        obtain rfl : i = 0 := by omega
        simp [decodeCoord]) hm₀
    · ext j
      rcases eq_or_ne j 0 with rfl | hj0
      · simp [y, hy₀_eq]
      · simp [y, hj0, smul_smul, mul_inv_cancel₀ hc0, one_smul]
  absorbsIn_succ k t x hx := by
    have hr₁_ex : ∀ j : Fin (k + 1), ∃ r : ℝ, 0 < r ∧ ∀ c : ℝ, r ≤ ‖c‖ →
        x j.1 ∈ c • (⋃ m : ℕ, (W j.1).sets ((k - j.1) + 1)
          (Fin.snoc (fun i : Fin (k - j.1 + 1) ↦ decodeCoord (t ⟨j.1 + i.1, by omega⟩) j.1) m)) :=
      fun j ↦ (W j.1).absorbsIn_succ (k - j.1) _ (x j.1) (hx j.1 (by omega))
    choose r₁ hr₁_pos hr₁ using hr₁_ex
    obtain ⟨r₂, hr₂_pos, hr₂⟩ := (absorbent_iff_absorbsIn_univ.mp (W (k + 1)).absorbent_zero)
      (x (k + 1)) (mem_univ (x (k + 1)))
    let r : ℝ := 1 + r₂ + ∑ j : Fin (k + 1), r₁ j
    have hr_pos : 0 < r := by
      have hsum_nonneg : 0 ≤ ∑ j : Fin (k + 1), r₁ j :=
        Finset.sum_nonneg fun j _ ↦ (hr₁_pos j).le
      linarith
    refine ⟨r, hr_pos, fun c hc ↦ ?_⟩
    have hc0 : c ≠ 0 := norm_pos_iff.mp (hr_pos.trans_le hc)
    have hm₁_ex : ∀ j : Fin (k + 1), ∃ m : ℕ,
        c⁻¹ • x j.1 ∈ (W j.1).sets ((k - j.1) + 1)
          (Fin.snoc (fun i : Fin (k - j.1 + 1) ↦ decodeCoord (t ⟨j.1 + i.1, by omega⟩) j.1) m) :=
      fun j ↦ by
        have hle : r₁ j ≤ ‖c‖ := by
          have h1 : r₁ j ≤ ∑ i : Fin (k + 1), r₁ i :=
            Finset.single_le_sum (fun i _ ↦ (hr₁_pos i).le) (Finset.mem_univ j)
          linarith
        obtain ⟨z, hz, hzx⟩ := hr₁ j c hle
        dsimp only at hzx
        obtain ⟨m, hm⟩ := mem_iUnion.mp hz
        refine ⟨m, ?_⟩
        rwa [← hzx, inv_smul_smul₀ hc0]
    choose m₁ hm₁ using hm₁_ex
    obtain ⟨z₂, hz₂, hz₂x⟩ := hr₂ c (by
      have hsum_nonneg : 0 ≤ ∑ j : Fin (k + 1), r₁ j :=
        Finset.sum_nonneg fun j _ ↦ (hr₁_pos j).le
      linarith)
    dsimp only at hz₂x
    obtain ⟨m₂, hm₂⟩ := mem_iUnion.mp hz₂
    have hz₂_inv : c⁻¹ • x (k + 1) ∈ (W (k + 1)).sets 0 (fun _ ↦ m₂) := by
      rwa [← hz₂x, inv_smul_smul₀ hc0]
    obtain ⟨n, hn⟩ := exists_decodeCoord_eq (k + 2) (Fin.snoc m₁ m₂)
    refine ⟨c⁻¹ • x, mem_iUnion.mpr ⟨n, fun j hj ↦ ?_⟩, smul_inv_smul₀ hc0 x⟩
    rcases eq_or_lt_of_le hj with rfl | hj_lt
    · exact mem_sets_cast (W (k + 1)).sets (by omega) (fun i _ _ ↦ by
        obtain rfl : i = 0 := by omega
        have hidx : (⟨(k + 1) + 0, by omega⟩ : Fin (k + 2)) = Fin.last (k + 1) := Fin.ext rfl
        rw [hidx, Fin.snoc_last (α := fun _ ↦ ℕ)]
        have hlast : Fin.snoc (α := fun _ ↦ ℕ) m₁ m₂ (Fin.last (k + 1)) = m₂ :=
          Fin.snoc_last (α := fun _ ↦ ℕ) m₂ m₁
        exact ((hn (Fin.last (k + 1))).trans hlast).symm) hz₂_inv
    · have hk_eq : k - (⟨j, hj_lt⟩ : Fin (k + 1)).1 + 1 = k + 1 - j := by
        dsimp only; omega
      exact mem_sets_cast (W j).sets hk_eq (fun i h₁ _ ↦ by
        have h₁' : i < k - j + 1 + 1 := h₁
        have hsn := decodeCoord_snoc_piNat (n := n) (by omega : j ≤ k) h₁' t
        have hmn : decodeCoord n j = m₁ ⟨j, hj_lt⟩ := by
          have hcast : (⟨j, by omega⟩ : Fin (k + 2)) = Fin.castSucc ⟨j, hj_lt⟩ := rfl
          have h0 := hn ⟨j, by omega⟩
          rw [hcast, Fin.snoc_castSucc (α := fun _ ↦ ℕ)] at h0
          exact h0
        exact (hsn.trans (by rw [hmn])).symm) (hm₁ ⟨j, hj_lt⟩)

/-- Evaluation of `(RobertsonWeb.piNat W).sets`. -/
@[simp, grind =] theorem RobertsonWeb.piNat_sets {E : ℕ → Type*}
    [∀ j, AddCommGroup (E j)] [∀ j, Module ℝ (E j)] [∀ j, TopologicalSpace (E j)]
    (W : ∀ j : ℕ, RobertsonWeb (E j)) (k : ℕ) (t : Fin (k + 1) → ℕ) :
    (RobertsonWeb.piNat W).sets k t =
      {x : ∀ j : ℕ, E j | ∀ (j : ℕ) (hj : j ≤ k),
        x j ∈ (W j).sets (k - j)
          (fun i : Fin (k - j + 1) ↦ decodeCoord (t ⟨j + i.1, by omega⟩) j)} :=
  rfl

/-- Countable product of tight Robertson webs is tight (`[WR, Prop. 5, p. 720]`). -/
theorem RobertsonWeb.piNat_isTight {E : ℕ → Type*} [∀ j, AddCommGroup (E j)] [∀ j, Module ℝ (E j)]
    [∀ j, TopologicalSpace (E j)] [∀ j, IsTopologicalAddGroup (E j)]
    {W : ∀ j : ℕ, RobertsonWeb (E j)} (hW : ∀ j, (W j).IsTight) :
    (RobertsonWeb.piNat W).IsTight := by
  intro s x hx
  have hcoord : ∀ j : ℕ, ∃ v_j : ℕ → E j,
      (∀ m, HasSum (fun r ↦ x (j + (m + r)) j) (v_j m)) ∧
        ∀ d : ℕ, v_j (d + 2) ∈
          (W j).strand (fun i ↦ decodeCoord (s (j + i)) j) d := fun j ↦ by
    refine hW j (fun i ↦ decodeCoord (s (j + i)) j) (fun d ↦ x (j + d) j) fun d ↦ ?_
    exact mem_sets_cast (W j).sets (by omega)
      (f₂ := fun i ↦ decodeCoord (s (j + i.1)) j) (fun i _ _ ↦ rfl) (hx (j + d) j (by omega))
  choose v_j hv_sum hv_mem using hcoord
  let v : ℕ → (∀ j : ℕ, E j) := fun m j ↦
    if j ≤ m then v_j j (m - j) else (∑ r ∈ Finset.range (j - m), x (m + r) j) + v_j j 0
  have hpi : ∀ (f : ℕ → ∀ j, E j) (g : ∀ j, E j),
      HasSum f g ↔ ∀ j, HasSum (fun r ↦ f r j) (g j) := fun f g ↦ by
    simp only [HasSum, tendsto_pi_nhds, Finset.sum_apply]
  refine ⟨v, fun m ↦ (hpi _ _).mpr fun j ↦ ?_, fun k j hj ↦ ?_⟩
  · by_cases hjm : j ≤ m
    · simp only [v, ite_eq_left hjm]
      have hidx : ∀ r, m + r = j + (m - j + r) := fun r ↦ by omega
      simp_rw [hidx]
      exact hv_sum j (m - j)
    · simp only [v, ite_eq_right hjm]
      rw [add_comm, ← hasSum_nat_add_iff (j - m)]
      have hidx : ∀ r, m + (r + (j - m)) = j + (0 + r) := fun r ↦ by omega
      simp_rw [hidx]
      exact hv_sum j 0
  · have hjk2 : j ≤ k + 2 := by omega
    simp only [v, ite_eq_left hjk2]
    have hidx : k + 2 - j = (k - j) + 2 := by omega
    rw [hidx]
    exact mem_sets_cast (W j).sets (by omega)
      (f₂ := fun i ↦ decodeCoord (s (j + i.1)) j) (fun i _ _ ↦ rfl) (hv_mem j (k - j))

/-- Countable product of sequential Robertson webs is sequential. -/
theorem RobertsonWeb.piNat_isSequential {E : ℕ → Type*}
    [∀ j, AddCommGroup (E j)] [∀ j, Module ℝ (E j)] [∀ j, TopologicalSpace (E j)]
    [∀ j, ContinuousSMul ℝ (E j)] {W : ∀ j : ℕ, RobertsonWeb (E j)}
    (hW : ∀ j, (W j).IsSequential) :
    (RobertsonWeb.piNat W).IsSequential := by
  classical
  refine ⟨fun U hU s ↦ ?_, fun x hx ↦ ?_⟩
  · rw [nhds_pi, Filter.mem_pi'] at hU
    rcases hU with ⟨I, V, hV, hVU⟩
    have hK_ex : ∀ j : ℕ, ∃ K_j : ℕ, ∀ d ≥ K_j,
        (W j).strand (fun i ↦ decodeCoord (s (j + i)) j) d ⊆
          if j ∈ I then V j else univ := fun j ↦ by
      by_cases hj : j ∈ I
      · simpa [hj] using
          (hW j).1.eventually_subset (hV j) (fun i ↦ decodeCoord (s (j + i)) j)
      · exact ⟨0, fun _ _ _ _ ↦ by simp [hj]⟩
    choose K_j hK_j using hK_ex
    let K : ℕ := max (I.sup id) (I.sup fun j ↦ j + K_j j)
    refine ⟨K, fun x hx ↦ hVU fun j hjI ↦ ?_⟩
    have hj_le : j ≤ K := (Finset.le_sup (f := id) hjI).trans (le_max_left _ _)
    have hjK_le : j + K_j j ≤ K :=
      (Finset.le_sup (f := fun m ↦ m + K_j m) hjI).trans (le_max_right _ _)
    have hmem : x j ∈ (W j).strand (fun i ↦ decodeCoord (s (j + i)) j) (K - j) :=
      mem_sets_cast (W j).sets rfl (fun _ _ _ ↦ rfl) (hx j hj_le)
    have hsub := hK_j j (K - j) (by omega) hmem
    have hjI' : j ∈ I := hjI
    rw [ite_eq_left hjI'] at hsub
    exact hsub
  · have hs_ex : ∀ j : ℕ, ∃ s_j : ℕ → ℕ, ∀ d : ℕ, ∃ N : ℕ, ∀ n ≥ N,
        x n j ∈ (W j).strand s_j d := fun j ↦
      (hW j).2 (fun n ↦ x n j) ((continuous_apply j).continuousAt.tendsto.comp hx)
    choose s_j hs_j using hs_ex
    choose N hN using hs_j
    have hs_code : ∀ k : ℕ, ∃ c : ℕ, ∀ j : Fin (k + 1), decodeCoord c j.1 = s_j j.1 (k - j.1) :=
      fun k ↦ exists_decodeCoord_eq (k + 1) (fun j : Fin (k + 1) ↦ s_j j.1 (k - j.1))
    choose s hs using hs_code
    refine ⟨s, fun k ↦ ⟨(Finset.range (k + 1)).sup fun j ↦ N j (k - j), fun n hn j hj ↦ ?_⟩⟩
    have hle : N j (k - j) ≤ n :=
      (Finset.le_sup (f := fun m ↦ N m (k - m)) (Finset.mem_range.mpr (by omega))).trans hn
    refine mem_sets_cast (W j).sets rfl
      (f₁ := fun i : Fin (k - j + 1) ↦ s_j j i.1)
      (f₂ := fun i : Fin (k - j + 1) ↦ decodeCoord (s (j + i.1)) j)
      (fun i h₁ _ ↦ ?_) (hN j (k - j) n hle)
    have hj_add : j + i ≤ k := by omega
    have h1 := hs (j + i) ⟨j, by omega⟩
    have hidx : j + i - j = i := by omega
    rw [hidx] at h1
    exact h1.symm

/-- Countable products of spaces with sequential webs have sequential webs. -/
instance HasSequentialWeb.pi_nat {E : ℕ → Type*}
    [∀ j, AddCommGroup (E j)] [∀ j, Module ℝ (E j)] [∀ j, TopologicalSpace (E j)]
    [∀ j, ContinuousSMul ℝ (E j)] [∀ j, HasSequentialWeb (E j)] :
    HasSequentialWeb (∀ j : ℕ, E j) := by
  choose W hW using fun j ↦ HasSequentialWeb.nonempty_sequentialWeb (E := E j)
  exact ⟨⟨RobertsonWeb.piNat W, RobertsonWeb.piNat_isSequential hW⟩⟩

/-- Sequential webs transfer along continuous linear equivalences. -/
theorem HasSequentialWeb.of_continuousLinearEquiv {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    (e : E ≃L[ℝ] F) [HasSequentialWeb E] : HasSequentialWeb F := by
  obtain ⟨W, hW⟩ := HasSequentialWeb.nonempty_sequentialWeb (E := E)
  exact ⟨⟨robertsonWebMapCLE e W, robertsonWebMapCLE_isSequential e hW⟩⟩

/-- Sequential webs pull back along injective inducing continuous linear maps. -/
theorem HasSequentialWeb.of_isInducing {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    (f : E →L[ℝ] F) (hf_ind : Topology.IsInducing f) (hf_inj : Function.Injective f)
    [HasSequentialWeb F] : HasSequentialWeb E := by
  let e : E ≃L[ℝ] LinearMap.range f.toLinearMap :=
    { toFun := fun x ↦ ⟨f x, LinearMap.mem_range_self f.toLinearMap x⟩
      invFun := fun y ↦ y.2.choose
      map_add' := fun x₁ x₂ ↦ Subtype.ext (f.map_add x₁ x₂)
      map_smul' := fun c x ↦ Subtype.ext (f.map_smul c x)
      left_inv := fun x ↦ hf_inj (LinearMap.mem_range_self f.toLinearMap x).choose_spec
      right_inv := fun y ↦ Subtype.ext y.2.choose_spec
      continuous_toFun := f.continuous.subtype_mk _
      continuous_invFun := by
        rw [hf_ind.continuous_iff]
        refine continuous_subtype_val.congr fun y ↦ ?_
        exact y.2.choose_spec.symm }
  exact HasSequentialWeb.of_continuousLinearEquiv e.symm

end SubspaceAndProductPermanence

end
