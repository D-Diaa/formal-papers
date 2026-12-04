module

public import PaperLib.Dynamics.SymbolicDynamics.SturmianFactor
public import PaperLib.Dynamics.SymbolicDynamics.SyncCodebook

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Int.Interval

/-!
# Primitive Symbolic Embedding and Density of Conjugacy Classes in Totally Transitive SFTs

This module proves the marker-based symbolic embedding and conjugacy-class density theorems for
infinite totally transitive subsystems of two-sided topological Markov shifts (the symbolic
engine behind Pavlov–Schmieding Theorems 6.4 and 6.8):

1. **Matching `n₀`-language embedding
   (`Dynamics.exists_conjugate_in_twoSidedMarkovShift_matching_biLanguage`)**:
   given finite discrete alphabets `A, B`, a transition relation `T : A → A → Prop`, an infinite
   totally transitive subsystem `W ∈ infiniteTotallyTransitiveSubsystems (twoSidedMarkovShift T)`,
   a language depth `n₀ : ℕ`, and any nonempty aperiodic subexponential-complexity two-sided
   subshift `S : Subshift B ℤ`, there exist a subsystem `Z : SubsystemSpace (twoSidedMarkovShift T)`
   and a topological conjugacy `φ : S ≃ₜ Z` intertwining `S.restrictShift (1 : ℤ)` and
   `Z.restrictHomeomorph` such that `(subshiftOfMarkovSubsystem Z).biLanguageOfLength n₀ =
   (subshiftOfMarkovSubsystem W).biLanguageOfLength n₀`.
2. **Hausdorff-distance approximation
   (`Dynamics.exists_conjugate_in_twoSidedMarkovShift_dist_lt`)**:
   for every `ε > 0`, produces `Z : SubsystemSpace (twoSidedMarkovShift T)` with `dist Z W < ε`
   and a topological conjugacy `φ : S ≃ₜ Z`.
3. **Density of conjugacy classes in
   `closure (infiniteTotallyTransitiveSubsystems (twoSidedMarkovShift T))`
   (`Dynamics.dense_conjugacyClass_in_infiniteTotallyTransitive_sft`)**: for any nonempty aperiodic
   totally transitive subexponential-complexity subshift `S : Subshift B ℤ`, the set of subsystems
   in `closure (infiniteTotallyTransitiveSubsystems (twoSidedMarkovShift T))` topologically
   conjugate to `S` is dense in
   `closure (infiniteTotallyTransitiveSubsystems (twoSidedMarkovShift T))`.
4. **Active nontrivial Sturmian witness
   (`Dynamics.exists_nontrivial_primitiveEmbedding_sturmian`)**:
   embeds the irrational Sturmian subshift of slope `√2 - 1` into `twoSidedShift Bool`.

## Main declarations

- `Dynamics.exists_conjugate_in_twoSidedMarkovShift_matching_biLanguage`
- `Dynamics.exists_conjugate_in_twoSidedMarkovShift_dist_lt`
- `Dynamics.dense_conjugacyClass_in_infiniteTotallyTransitive_sft`
- `Dynamics.exists_nontrivial_primitiveEmbedding_sturmian`
-/

@[expose] public section

open Filter Function Set SymbolicDynamics.FullShift Topology
open scoped Matrix Topology

namespace Dynamics

/-! ### 1. Hausdorff-Metric / Finite-Language Bridge on Markov Subsystems -/

section HausdorffBridge

variable {A : Type*} [TopologicalSpace A] [DiscreteTopology A]

attribute [local instance] twoSidedMarkovMetricSpace

private lemma dist_twoSidedMarkovSpace_le_pow {T : A → A → Prop} {ω η : TwoSidedMarkovSpace T}
    {N : ℕ} (h : ∀ m < N, ω.1 (intNatEquiv.symm m) = η.1 (intNatEquiv.symm m)) :
    dist ω η ≤ (1 / 2 : ℝ) ^ N := by
  let _ : MetricSpace (ℕ → A) := oneSidedShiftMetricSpace A
  change dist (fun m ↦ ω.1 (intNatEquiv.symm m)) (fun m ↦ η.1 (intNatEquiv.symm m)) ≤ _
  exact PiNat.mem_cylinder_iff_dist_le.mp (PiNat.mem_cylinder_iff.mpr h)

private lemma exists_radius_dist_lt_of_agree_Icc {T : A → A → Prop} {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, 1 ≤ m ∧ ∀ ω η : TwoSidedMarkovSpace T,
      (∀ k : ℤ, -(m : ℤ) ≤ k → k ≤ (m : ℤ) → ω.1 k = η.1 k) → dist ω η < ε := by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  let m : ℕ := max 1 ((Finset.range N).sup fun r ↦ (intNatEquiv.symm r).natAbs)
  refine ⟨m, le_max_left _ _, fun ω η h ↦ lt_of_le_of_lt (dist_twoSidedMarkovSpace_le_pow ?_) hN⟩
  intro r hr
  have habs : (intNatEquiv.symm r).natAbs ≤ m :=
    (Finset.le_sup (f := fun r ↦ (intNatEquiv.symm r).natAbs) (Finset.mem_range.mpr hr)).trans
      (le_max_right _ _)
  exact h _ (by omega) (by omega)

private lemma exists_radius_dist_subsystem_lt {T : A → A → Prop} {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, 1 ≤ m ∧ ∀ Y₁ Y₂ : SubsystemSpace (twoSidedMarkovShift T),
      (subshiftOfMarkovSubsystem Y₁).biLanguageOfLength (2 * m + 1) =
        (subshiftOfMarkovSubsystem Y₂).biLanguageOfLength (2 * m + 1) →
      dist Y₁ Y₂ < ε := by
  obtain ⟨m, hm1, hm⟩ := exists_radius_dist_lt_of_agree_Icc (T := T) (half_pos hε)
  refine ⟨m, hm1, fun Y₁ Y₂ heq ↦ ?_⟩
  have hmatch : ∀ Z₁ Z₂ : SubsystemSpace (twoSidedMarkovShift T),
      (subshiftOfMarkovSubsystem Z₁).biLanguageOfLength (2 * m + 1) ⊆
        (subshiftOfMarkovSubsystem Z₂).biLanguageOfLength (2 * m + 1) →
      ∀ ω ∈ Z₁, ∃ η ∈ Z₂, dist ω η ≤ ε / 2 := by
    intro Z₁ Z₂ hsub ω hω
    have hmem : InfiniteWord.biSlice ω.1 (-(m : ℤ)) (2 * m + 1) ∈
        (subshiftOfMarkovSubsystem Z₂).biLanguageOfLength (2 * m + 1) :=
      hsub ⟨ω.1, ⟨ω, hω, rfl⟩, -(m : ℤ), rfl⟩
    obtain ⟨_, ⟨η', hη', rfl⟩, hslice⟩ := Subshift.mem_biLanguageOfLength_iff_zero.mp hmem
    let η : TwoSidedMarkovSpace T := (twoSidedMarkovShift T ^ (m : ℤ)) η'
    refine ⟨η, Z₂.mapsTo_zpow (m : ℤ) hη', (hm ω η fun k hk1 hk2 ↦ ?_).le⟩
    have hidx : (k + (m : ℤ)).toNat < 2 * m + 1 := by omega
    have hget := congrArg (fun l : List A ↦ l[(k + (m : ℤ)).toNat]?) hslice
    rw [List.getElem?_eq_getElem (by rw [InfiniteWord.length_biSlice]; exact hidx),
      List.getElem?_eq_getElem (by rw [InfiniteWord.length_biSlice]; exact hidx),
      InfiniteWord.getElem_biSlice, InfiniteWord.getElem_biSlice] at hget
    have hval := Option.some.inj hget
    change ω.1 k = ((twoSidedMarkovShift T ^ (m : ℤ)) η' : ℤ → A) k
    rw [twoSidedMarkovShift_zpow_coe_apply]
    have h1 : (0 : ℤ) + (((k + (m : ℤ)).toNat : ℕ) : ℤ) = k + (m : ℤ) := by omega
    have h2 : -(m : ℤ) + (((k + (m : ℤ)).toNat : ℕ) : ℤ) = k := by omega
    rw [h1, h2] at hval
    exact hval.symm
  have hle : Metric.hausdorffDist (Y₁ : Set (TwoSidedMarkovSpace T))
      (Y₂ : Set (TwoSidedMarkovSpace T)) ≤ ε / 2 :=
    Metric.hausdorffDist_le_of_mem_dist (half_pos hε).le
      (hmatch Y₁ Y₂ heq.subset) (hmatch Y₂ Y₁ heq.symm.subset)
  exact lt_of_le_of_lt hle (half_lt_self hε)

end HausdorffBridge

/-! ### 2. Marker-Based Coding Map and Language-Matching Conjugacy -/

section PrimitiveEmbedding

variable {A B : Type*}

private lemma rauzy_seq_biSlice_eq {L₀ : ℕ} {V : Set (List A)}
    (hV_len : ∀ u ∈ V, u.length = L₀) {seqV : ℤ → V}
    (hstep : ∀ k : ℤ, rauzyOverlapRel L₀ V (seqV k) (seqV (k + 1)))
    (j : ℤ) (r : ℕ) (hr : r < L₀) :
    ((seqV j).1)[r]'(by rw [hV_len _ (seqV j).2]; exact hr) =
      ((seqV (j + (r : ℤ))).1)[0]'(by rw [hV_len _ (seqV _).2]; omega) := by
  induction r generalizing j with
  | zero => simp
  | succ r ih =>
    have hrel : (seqV j).1.drop 1 = (seqV (j + 1)).1.take (L₀ - 1) := hstep j
    have hget := congrArg (fun l : List A ↦ l[r]?) hrel
    have hlen_j : (seqV j).1.length = L₀ := hV_len _ (seqV j).2
    have hlen_j1 : (seqV (j + 1)).1.length = L₀ := hV_len _ (seqV (j + 1)).2
    rw [List.getElem?_eq_getElem (by rw [List.length_drop, hlen_j]; omega),
      List.getElem_drop,
      List.getElem?_eq_getElem
        (by rw [List.length_take, hlen_j1, Nat.min_eq_left (by omega)]; omega),
      List.getElem_take] at hget
    have hval := Option.some.inj hget
    have hval' : ((seqV j).1)[r + 1]'(by rw [hlen_j]; omega) =
        ((seqV (j + 1)).1)[r]'(by rw [hlen_j1]; omega) := by
      simpa only [Nat.add_comm 1 r] using hval
    have hidx : j + 1 + (r : ℤ) = j + ((r + 1 : ℕ) : ℤ) := by omega
    rw [hval', ih (j + 1) (by omega)]
    simp only [hidx]

private lemma rauzy_seq_biSlice_full {L₀ : ℕ} {V : Set (List A)}
    (hV_len : ∀ u ∈ V, u.length = L₀) {seqV : ℤ → V}
    (hstep : ∀ k : ℤ, rauzyOverlapRel L₀ V (seqV k) (seqV (k + 1)))
    (hL₀ : 1 ≤ L₀) (j : ℤ) :
    InfiniteWord.biSlice (fun k : ℤ ↦ ((seqV k).1)[0]'(by rw [hV_len _ (seqV k).2]; omega)) j L₀ =
      (seqV j).1 := by
  refine List.ext_getElem (by rw [InfiniteWord.length_biSlice, hV_len _ (seqV j).2]) ?_
  intro r hr _
  rw [InfiniteWord.length_biSlice] at hr
  rw [InfiniteWord.getElem_biSlice]
  exact (rauzy_seq_biSlice_eq hV_len hstep j r hr).symm

/-- **Marker-based symbolic embedding with finite-language matching**:
Given finite discrete alphabets `A, B`, a transition relation `T : A → A → Prop`, an infinite
totally transitive subsystem `W ∈ infiniteTotallyTransitiveSubsystems (twoSidedMarkovShift T)`,
a language length `n₀ : ℕ`, and any nonempty aperiodic subexponential-complexity subshift
`S : Subshift B ℤ`, there exist a subsystem `Z : SubsystemSpace (twoSidedMarkovShift T)` and a
topological conjugacy `φ : S ≃ₜ Z` intertwining `S.restrictShift (1 : ℤ)` and
`Z.restrictHomeomorph` whose `n₀`-language matches `W`:
`(subshiftOfMarkovSubsystem Z).biLanguageOfLength n₀ =
  (subshiftOfMarkovSubsystem W).biLanguageOfLength n₀`. -/
theorem exists_conjugate_in_twoSidedMarkovShift_matching_biLanguage
    [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    [TopologicalSpace B] [DiscreteTopology B] [Finite B]
    {T : A → A → Prop} {W : SubsystemSpace (twoSidedMarkovShift T)}
    (hW : W ∈ infiniteTotallyTransitiveSubsystems (twoSidedMarkovShift T))
    (n₀ : ℕ) (S : Subshift B ℤ)
    (hS_ne : (S : Set (ℤ → B)).Nonempty)
    (hS_aper : ∀ x : S, ∀ q : ℕ, 0 < q → (S.restrictShift (1 : ℤ))^[q] x ≠ x)
    (hS_subexp : Tendsto (fun n : ℕ ↦ Real.log (S.biComplexity n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    ∃ (Z : SubsystemSpace (twoSidedMarkovShift T)) (φ : S ≃ₜ Z),
      Function.Semiconj φ (S.restrictShift (1 : ℤ)) Z.restrictHomeomorph ∧
      (subshiftOfMarkovSubsystem Z).biLanguageOfLength n₀ =
        (subshiftOfMarkovSubsystem W).biLanguageOfLength n₀ := by
  classical
  let L₀ : ℕ := max 2 n₀
  have hL₀ : 2 ≤ L₀ := le_max_left 2 n₀
  have hn₀L₀ : n₀ ≤ L₀ := le_max_right 2 n₀
  let V : Set (List A) := (subshiftOfMarkovSubsystem W).biLanguageOfLength L₀
  have hV_len : ∀ u ∈ V, u.length = L₀ := fun _ hu ↦
    Subshift.length_eq_of_mem_biLanguageOfLength hu
  have hV_fin : V.Finite := (subshiftOfMarkovSubsystem W).biLanguageOfLength_finite L₀
  let _ : Fintype V := hV_fin.fintype
  let R : V → V → Prop := rauzyOverlapRel L₀ V
  obtain ⟨hprim, hnt⟩ := isPrimitive_rauzyRel_of_mem_infiniteTotallyTransitive hW hL₀
  obtain ⟨v₀, v_out, N₀, H, off, hN₀1, hH1, hcodebook⟩ :=
    exists_sync_codebook_of_subexponential hprim S hS_subexp
  let N : ℕ := N₀
  have hN1 : 1 ≤ N := hN₀1
  obtain ⟨hHoff_le, code, hcode_prop, hcode_inj⟩ := hcodebook N le_rfl
  obtain ⟨F, hF_clopen, hF_sep, hF_fwd, hF_bwd⟩ :=
    exists_clopen_marker_of_aperiodic S hS_aper hN1
  obtain ⟨RF, hRF⟩ := exists_radius_mem_clopen_subshift hF_clopen
  let inF : S → ℤ → Prop := fun x k ↦ S.restrictShift k x ∈ F
  have hinF_shift : ∀ (x : S) (s k : ℤ), inF (S.restrictShift s x) k ↔ inF x (s + k) := by
    intro x s k
    simp only [inF, ← Subshift.restrictShift_add]
  have hback_ex : ∀ (x : S) (j : ℤ), ∃ d : ℕ, d ≤ 2 * N - 2 ∧ inF x (j - (d : ℤ)) := by
    intro x j
    obtain ⟨d, hd, hmem⟩ := hF_bwd (S.restrictShift j x)
    refine ⟨d, hd, ?_⟩
    rw [← Subshift.restrictShift_add] at hmem
    simpa only [inF, sub_eq_add_neg] using hmem
  let backDist : S → ℤ → ℕ := fun x j ↦ Nat.find (hback_ex x j)
  have hback_le : ∀ (x : S) (j : ℤ), backDist x j ≤ 2 * N - 2 := fun x j ↦
    (Nat.find_spec (hback_ex x j)).1
  have hback_inF : ∀ (x : S) (j : ℤ), inF x (j - (backDist x j : ℤ)) := fun x j ↦
    (Nat.find_spec (hback_ex x j)).2
  have hback_min : ∀ (x : S) (j : ℤ) (d : ℕ), d < backDist x j → ¬ inF x (j - (d : ℤ)) := by
    intro x j d hd hmem
    have hle : d ≤ 2 * N - 2 := (lt_of_lt_of_le hd (hback_le x j)).le
    exact Nat.find_min (hback_ex x j) hd ⟨hle, hmem⟩
  let mStart : S → ℤ → ℤ := fun x j ↦ j - (backDist x j : ℤ)
  have hmStart_inF : ∀ (x : S) (j : ℤ), inF x (mStart x j) := hback_inF
  have hmStart_le : ∀ (x : S) (j : ℤ), mStart x j ≤ j := fun x j ↦ by dsimp [mStart]; omega
  have hmStart_no_between : ∀ (x : S) (j k : ℤ), mStart x j < k → k ≤ j → ¬ inF x k := by
    intro x j k hk1 hk2 hmem
    have hd_lt : (j - k).toNat < backDist x j := by dsimp [mStart] at hk1; omega
    have hkeq : j - ((j - k).toNat : ℤ) = k := by omega
    exact hback_min x j (j - k).toNat hd_lt (hkeq.symm ▸ hmem)
  have hgap_ex : ∀ (x : S) (m : ℤ), inF x m →
      ∃ g : ℕ, N ≤ g ∧ g ≤ 2 * N - 1 ∧ inF x (m + (g : ℤ)) ∧
        ∀ k : ℕ, 1 ≤ k → k < g → ¬ inF x (m + (k : ℤ)) := by
    intro x m hm
    obtain ⟨g, hg1, hg2, hmg, hmin⟩ := clopen_marker_return_gap hN1 hF_sep hF_fwd hm
    refine ⟨g, hg1, hg2, ?_, fun k hk1 hkg hmk ↦ ?_⟩
    · rw [S.restrictShift_iterate, ← Subshift.restrictShift_add] at hmg
      exact hmg
    · have h1 := hmin k hk1 hkg
      rw [S.restrictShift_iterate, ← Subshift.restrictShift_add] at h1
      exact h1 hmk
  let mGap : S → ℤ → ℕ := fun x j ↦ (hgap_ex x (mStart x j) (hmStart_inF x j)).choose
  have hmGap_spec : ∀ (x : S) (j : ℤ),
      N ≤ mGap x j ∧ mGap x j ≤ 2 * N - 1 ∧
      inF x (mStart x j + (mGap x j : ℤ)) ∧
      ∀ k : ℕ, 1 ≤ k → k < mGap x j → ¬ inF x (mStart x j + (k : ℤ)) := fun x j ↦
    (hgap_ex x (mStart x j) (hmStart_inF x j)).choose_spec
  have hback_lt_gap : ∀ (x : S) (j : ℤ), backDist x j < mGap x j := by
    intro x j
    by_contra hge
    have hle : mGap x j ≤ backDist x j := not_lt.mp hge
    have h1 : mStart x j < mStart x j + (mGap x j : ℤ) := by
      have := (hmGap_spec x j).1; omega
    have h2 : mStart x j + (mGap x j : ℤ) ≤ j := by dsimp [mStart]; omega
    exact hmStart_no_between x j _ h1 h2 (hmGap_spec x j).2.2.1
  have hmStart_mGap_const : ∀ (x : S) (m j : ℤ) (g : ℕ),
      inF x m → inF x (m + (g : ℤ)) → 1 ≤ g →
      (∀ k : ℕ, 1 ≤ k → k < g → ¬ inF x (m + (k : ℤ))) →
      m ≤ j → j < m + (g : ℤ) →
      mStart x j = m ∧ mGap x j = g := by
    intro x m j g hm hmg hg1 hno hmj hjg
    have hms_eq : mStart x j = m := by
      have hle_back : backDist x j ≤ (j - m).toNat := by
        by_contra hgt
        have hlt : (j - m).toNat < backDist x j := not_le.mp hgt
        have hmeq : j - ((j - m).toNat : ℤ) = m := by omega
        exact hback_min x j (j - m).toNat hlt (hmeq.symm ▸ hm)
      by_contra hne
      have hgt : m < mStart x j := by dsimp [mStart] at hle_back hne ⊢; omega
      have hk1 : 1 ≤ (mStart x j - m).toNat := by omega
      have hkg : (mStart x j - m).toNat < g := by have := hmStart_le x j; omega
      have heq : m + ((mStart x j - m).toNat : ℤ) = mStart x j := by omega
      exact hno _ hk1 hkg (heq.symm ▸ hmStart_inF x j)
    refine ⟨hms_eq, ?_⟩
    have hspec := hmGap_spec x j
    rw [hms_eq] at hspec
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hno (mGap x j) (by omega) hlt hspec.2.2.1
    · exact hspec.2.2.2 g hg1 hgt hmg
  have hmStart_shift : ∀ (x : S) (s j : ℤ),
      mStart (S.restrictShift s x) j = mStart x (j + s) - s ∧
      mGap (S.restrictShift s x) j = mGap x (j + s) := by
    intro x s j
    have hspec := hmGap_spec x (j + s)
    have h1 : inF (S.restrictShift s x) (mStart x (j + s) - s) := by
      rw [hinF_shift, show s + (mStart x (j + s) - s) = mStart x (j + s) by omega]
      exact hmStart_inF x (j + s)
    have h2 : inF (S.restrictShift s x) (mStart x (j + s) - s + (mGap x (j + s) : ℤ)) := by
      rw [hinF_shift,
        show s + (mStart x (j + s) - s + (mGap x (j + s) : ℤ)) =
          mStart x (j + s) + (mGap x (j + s) : ℤ) by omega]
      exact hspec.2.2.1
    have hno : ∀ k : ℕ, 1 ≤ k → k < mGap x (j + s) →
        ¬ inF (S.restrictShift s x) (mStart x (j + s) - s + (k : ℤ)) := by
      intro k hk1 hkg hmem
      rw [hinF_shift,
        show s + (mStart x (j + s) - s + (k : ℤ)) = mStart x (j + s) + (k : ℤ) by omega] at hmem
      exact hspec.2.2.2 k hk1 hkg hmem
    have hlt_j : j < mStart x (j + s) - s + (mGap x (j + s) : ℤ) := by
      have := hback_lt_gap x (j + s)
      dsimp [mStart] at *
      omega
    have hle_j : mStart x (j + s) - s ≤ j := by
      have := hmStart_le x (j + s)
      omega
    exact hmStart_mGap_const (S.restrictShift s x) (mStart x (j + s) - s) j (mGap x (j + s))
      h1 h2 (by omega) hno hle_j hlt_j
  -- Define the Rauzy vertex sequence `seqV x j : V` and letter sequence `seqA x j : A`.
  let retWord : S → ℤ → List B := fun x j ↦
    InfiniteWord.biSlice x.1 (mStart x j) (mGap x j)
  have hretWord_mem : ∀ (x : S) (j : ℤ), retWord x j ∈ S.biLanguage := fun x j ↦
    ⟨x.1, x.2, mStart x j, by rw [InfiniteWord.length_biSlice]⟩
  have hretWord_len : ∀ (x : S) (j : ℤ), (retWord x j).length = mGap x j := fun x j ↦
    InfiniteWord.length_biSlice x.1 (mStart x j) (mGap x j)
  have hcode_ret : ∀ (x : S) (j : ℤ),
      let cw := code (retWord x j)
      cw.length = mGap x j ∧ IsGraphWalk R v₀ v₀ cw ∧ (∀ u : V, u ∈ cw) ∧
      (∀ r : ℕ, r < H + off → cw[r]? ≠ some v_out) ∧
      cw[H + off]? = some v_out ∧
      (∀ a : ℕ, H + off ≤ a → a + H ≤ cw.length → ∃ r : ℕ, r < H ∧ cw[a + r]? = some v_out) ∧
      (∃ r : ℕ, r < H ∧ cw[cw.length - 1 - r]? = some v_out) := by
    intro x j
    have hspec := hmGap_spec x j
    have hlen := hretWord_len x j
    have h := hcode_prop (retWord x j) (hretWord_mem x j) (by omega) (by omega)
    simpa only [hlen] using h
  let seqV : S → ℤ → V := fun x j ↦
    (code (retWord x j))[backDist x j]'(by rw [(hcode_ret x j).1]; exact hback_lt_gap x j)
  have hseqV_block : ∀ (x : S) (m : ℤ) (g : ℕ)
      (hm : inF x m) (hmg : inF x (m + (g : ℤ))) (hg1 : 1 ≤ g)
      (hno : ∀ k : ℕ, 1 ≤ k → k < g → ¬ inF x (m + (k : ℤ)))
      (r : ℕ) (hr : r < g),
        some (seqV x (m + (r : ℤ))) = (code (InfiniteWord.biSlice x.1 m g))[r]? := by
    intro x m g hm hmg hg1 hno r hr
    have h1 := hmStart_mGap_const x m (m + (r : ℤ)) g hm hmg hg1 hno (by omega) (by omega)
    have hbd : backDist x (m + (r : ℤ)) = r := by
      have h := h1.1
      dsimp [mStart] at h
      omega
    have hlen_cw : (code (InfiniteWord.biSlice x.1 m g)).length = g := by
      have h2 := (hcode_ret x (m + (r : ℤ))).1
      dsimp only [retWord] at h2
      rw [h1.1, h1.2] at h2
      exact h2
    rw [List.getElem?_eq_getElem (by rw [hlen_cw]; exact hr)]
    congr 1
    dsimp only [seqV, retWord]
    simp only [h1.1, h1.2, hbd]
  have hseqV_shift : ∀ (x : S) (s j : ℤ),
      seqV (S.restrictShift s x) j = seqV x (j + s) := by
    intro x s j
    have hsh := hmStart_shift x s j
    have hbd : backDist (S.restrictShift s x) j = backDist x (j + s) := by
      have h := hsh.1
      dsimp [mStart] at h
      omega
    have hret_eq : retWord (S.restrictShift s x) j = retWord x (j + s) := by
      dsimp only [retWord]
      rw [Subshift.coe_restrictShift, biSlice_shift_int, hsh.1, hsh.2, sub_add_cancel]
    dsimp only [seqV]
    simp only [hret_eq, hbd]
  have hseqV_step : ∀ (x : S) (j : ℤ), R (seqV x j) (seqV x (j + 1)) := by
    intro x j
    have hspec := hmGap_spec x j
    have hbd_lt := hback_lt_gap x j
    have hcw := hcode_ret x j
    by_cases hlast : backDist x j + 1 < mGap x j
    · have hnext := hmStart_mGap_const x (mStart x j) (j + 1) (mGap x j)
        (hmStart_inF x j) hspec.2.2.1 (by omega) hspec.2.2.2
        (by dsimp [mStart]; omega) (by dsimp [mStart]; omega)
      have hbd1 : backDist x (j + 1) = backDist x j + 1 := by
        have h := hnext.1
        dsimp [mStart] at h ⊢
        omega
      have hret1 : retWord x (j + 1) = retWord x j := by
        dsimp only [retWord]
        rw [hnext.1, hnext.2]
      have hwrap := isGraphWalk_closed_wrap hcw.2.1 (by rw [hcw.1]; omega)
      have hstep := hwrap.2.2 (backDist x j) (by rw [hcw.1]; exact hlast)
      dsimp only [seqV]
      simpa only [hret1, hbd1] using hstep
    · -- `j + 1 = mStart x j + mGap x j` is the start of the NEXT return block!
      have hj1_eq : j + 1 = mStart x j + (mGap x j : ℤ) := by dsimp [mStart]; omega
      have hj1_inF : inF x (j + 1) := hj1_eq ▸ hspec.2.2.1
      have hbd1 : backDist x (j + 1) = 0 := by
        by_contra hne
        have h0 : 0 < backDist x (j + 1) := Nat.pos_of_ne_zero hne
        exact hback_min x (j + 1) 0 h0 (by simpa using hj1_inF)
      have hwrap_cur := isGraphWalk_closed_wrap hcw.2.1 (by rw [hcw.1]; omega)
      have hlast_eq : seqV x j = v₀ := by
        dsimp only [seqV]
        have hidx : backDist x j = (code (retWord x j)).length - 1 := by rw [hcw.1]; omega
        simpa only [hidx] using hwrap_cur.2.1
      have hcw_next := hcode_ret x (j + 1)
      have hwrap_next := isGraphWalk_closed_wrap hcw_next.2.1
        (by rw [hcw_next.1]; have := (hmGap_spec x (j + 1)).1; omega)
      have hfirst_step : R v₀ (seqV x (j + 1)) := by
        dsimp only [seqV]
        simpa only [hbd1] using hwrap_next.1
      rw [hlast_eq]
      exact hfirst_step
  -- Define `seqA x j : A := (seqV x j).1[0]` and prove it lies in `TwoSidedMarkovSpace T`!
  let seqA : S → ℤ → A := fun x j ↦
    ((seqV x j).1)[0]'(by rw [hV_len _ (seqV x j).2]; omega)
  have hseqA_biSlice : ∀ (x : S) (j : ℤ),
      InfiniteWord.biSlice (seqA x) j L₀ = (seqV x j).1 := fun x j ↦
    rauzy_seq_biSlice_full hV_len (hseqV_step x) (by omega) j
  have hseqA_adm : ∀ x : S, IsTwoSidedMarkovAdmissible T (seqA x) := by
    intro x k
    have hmemV : InfiniteWord.biSlice (seqA x) k L₀ ∈ V := by
      rw [hseqA_biSlice x k]
      exact (seqV x k).2
    obtain ⟨_, ⟨ω, hω, rfl⟩, hslice⟩ := Subshift.mem_biLanguageOfLength_iff_zero.mp hmemV
    have h0 := congrArg (fun l : List A ↦ l[0]?) hslice
    have h1 := congrArg (fun l : List A ↦ l[1]?) hslice
    rw [List.getElem?_eq_getElem (by rw [InfiniteWord.length_biSlice]; omega),
      List.getElem?_eq_getElem (by rw [InfiniteWord.length_biSlice]; omega),
      InfiniteWord.getElem_biSlice, InfiniteWord.getElem_biSlice, Nat.cast_zero, add_zero,
      add_zero] at h0
    rw [List.getElem?_eq_getElem (by rw [InfiniteWord.length_biSlice]; omega),
      List.getElem?_eq_getElem (by rw [InfiniteWord.length_biSlice]; omega),
      InfiniteWord.getElem_biSlice, InfiniteWord.getElem_biSlice, Nat.cast_one, zero_add] at h1
    rw [← Option.some.inj h0, ← Option.some.inj h1]
    exact ω.2 0
  let embM : S → TwoSidedMarkovSpace T := fun x ↦ ⟨seqA x, hseqA_adm x⟩
  have hembM_shift :
      ∀ x : S, embM (S.restrictShift (1 : ℤ) x) = twoSidedMarkovShift T (embM x) := by
    intro x
    apply Subtype.ext
    funext j
    change seqA (S.restrictShift 1 x) j = seqA x (j + 1)
    dsimp only [seqA]
    simp only [hseqV_shift]
  -- Continuity of `embM`: `seqA x j` depends only on `x` in `[j - 2N - RF, j + 2N + RF]`.
  have hembM_cont : Continuous embM := by
    refine Continuous.subtype_mk (continuous_pi fun j ↦ ?_) _
    rw [continuous_discrete_rng]
    intro a
    rw [isOpen_iff_forall_mem_open]
    intro x hx
    let rad : ℕ := j.natAbs + 2 * N + RF + 2
    let U : Set S := {y : S | ∀ k : ℤ, -(rad : ℤ) ≤ k → k ≤ (rad : ℤ) → y.1 k = x.1 k}
    have hU_open : IsOpen U := by
      have heq : U = ⋂ k ∈ Finset.Icc (-(rad : ℤ)) (rad : ℤ),
          (fun y : S ↦ y.1 k) ⁻¹' {x.1 k} := by
        ext y
        simp only [U, mem_ofPred_eq, mem_iInter, Finset.mem_Icc, mem_preimage, mem_singleton_iff]
        exact ⟨fun h k hk ↦ h k hk.1 hk.2, fun h k h1 h2 ↦ h k ⟨h1, h2⟩⟩
      rw [heq]
      exact (Finset.Icc (-(rad : ℤ)) (rad : ℤ)).finite_toSet.isOpen_biInter fun k _ ↦
        (isOpen_discrete _).preimage ((continuous_apply k).comp continuous_subtype_val)
    refine ⟨U, fun y hy ↦ ?_, hU_open, fun _ _ _ ↦ rfl⟩
    change seqA y j = a
    rw [← hx]
    change seqA y j = seqA x j
    -- Show `inF y k ↔ inF x k` for all `k ∈ [mStart x j, mStart x j + mGap x j]`.
    have hspec := hmGap_spec x j
    have hinF_eq : ∀ k : ℤ, mStart x j ≤ k → k ≤ mStart x j + (mGap x j : ℤ) →
        (inF y k ↔ inF x k) := by
      intro k hk1 hk2
      refine hRF (S.restrictShift k y) (S.restrictShift k x) fun t ht1 ht2 ↦ ?_
      change y.1 (k + t) = x.1 (k + t)
      have hbd := hback_le x j
      dsimp [mStart] at hk1 hk2
      exact hy (k + t) (by omega) (by omega)
    have hmy := hmStart_mGap_const y (mStart x j) j (mGap x j)
      ((hinF_eq _ le_rfl (by omega)).mpr (hmStart_inF x j))
      ((hinF_eq _ (by omega) le_rfl).mpr hspec.2.2.1)
      (by omega)
      (fun k hk1 hkg hmk ↦ hspec.2.2.2 k hk1 hkg
        ((hinF_eq _ (by omega) (by omega)).mp hmk))
      (hmStart_le x j) (by have := hback_lt_gap x j; dsimp [mStart]; omega)
    have hbd_y : backDist y j = backDist x j := by
      have h := hmy.1; dsimp [mStart] at h; omega
    have hret_y : retWord y j = retWord x j := by
      dsimp only [retWord]
      rw [hmy.1, hmy.2]
      refine List.ext_getElem (by simp) fun t ht _ ↦ ?_
      rw [InfiniteWord.length_biSlice] at ht
      rw [InfiniteWord.getElem_biSlice, InfiniteWord.getElem_biSlice]
      have hbd := hback_le x j
      dsimp [mStart]
      exact hy (j - (backDist x j : ℤ) + (t : ℤ)) (by omega) (by omega)
    dsimp only [seqA, seqV]
    simp only [hret_y, hbd_y]
  -- **Self-synchronization decoding**: in `seqV x`, a coordinate `m : ℤ` satisfies `inF x m`
  -- if and only if `seqV x (m + H + off) = v_out` and `∀ r < H + off, seqV x (m + r) ≠ v_out`!
  have hsync_iff : ∀ (x : S) (m : ℤ),
      inF x m ↔
        (seqV x (m + ((H + off : ℕ) : ℤ)) = v_out ∧
          ∀ r : ℕ, r < H + off → seqV x (m + (r : ℤ)) ≠ v_out) := by
    intro x m
    constructor
    · intro hm
      have hbd0 : backDist x m = 0 := by
        by_contra hne
        exact hback_min x m 0 (Nat.pos_of_ne_zero hne) (by simpa using hm)
      have hms0 : mStart x m = m := by dsimp [mStart]; omega
      have hspec := hmGap_spec x m
      rw [hms0] at hspec
      have hcw := hcode_ret x m
      have hgap_ge : H + off + 1 ≤ mGap x m := by omega
      constructor
      · have hval := hseqV_block x m (mGap x m) hm hspec.2.2.1 (by omega) hspec.2.2.2
          (H + off) (by omega)
        have hret_eq : InfiniteWord.biSlice x.1 m (mGap x m) = retWord x m := by
          dsimp [retWord]; rw [hms0]
        rw [hret_eq, hcw.2.2.2.2.1] at hval
        exact Option.some.inj hval
      · intro r hr
        have hval := hseqV_block x m (mGap x m) hm hspec.2.2.1 (by omega) hspec.2.2.2
          r (by omega)
        have hret_eq : InfiniteWord.biSlice x.1 m (mGap x m) = retWord x m := by
          dsimp [retWord]; rw [hms0]
        rw [hret_eq] at hval
        intro heq
        exact hcw.2.2.2.1 r hr (hval.symm.trans (congrArg some heq))
    · rintro ⟨hhit, hfree⟩
      by_contra hnot
      -- Look at the block `[m₀, m₀ + g)` containing `m`, where `m₀ = mStart x m < m`.
      let m₀ : ℤ := mStart x m
      let g : ℕ := mGap x m
      have hm₀_inF : inF x m₀ := hmStart_inF x m
      have hspec := hmGap_spec x m
      have hd_pos : 1 ≤ backDist x m := by
        by_contra h0
        have : backDist x m = 0 := by omega
        have : m₀ = m := by dsimp [m₀, mStart]; omega
        exact hnot (this ▸ hm₀_inF)
      have hd_lt : backDist x m < g := hback_lt_gap x m
      let d : ℕ := backDist x m
      have hm_eq : m = m₀ + (d : ℤ) := by dsimp [m₀, mStart, d]; omega
      have hcw := hcode_ret x m
      have hret_eq : InfiniteWord.biSlice x.1 m₀ g = retWord x m := rfl
      -- Case 1: `d ≤ H + off`; `m₀ + H + off = m + (H + off - d)` with `H + off - d < H + off`.
      by_cases hc1 : d ≤ H + off
      · have hr_lt : H + off - d < H + off := by omega
        have hpos_eq : m + ((H + off - d : ℕ) : ℤ) = m₀ + ((H + off : ℕ) : ℤ) := by omega
        have h1 := hfree (H + off - d) hr_lt
        rw [hpos_eq] at h1
        have hval := hseqV_block x m₀ g hm₀_inF hspec.2.2.1 (by omega) hspec.2.2.2
          (H + off) (by omega)
        rw [hret_eq, hcw.2.2.2.2.1] at hval
        exact h1 (Option.some.inj hval)
      · -- Case 2: `H + off < d`.
        -- Subcase 2a: `d + H ≤ g`. By interior density, `v_out` occurs in `[d, d + H)`.
        by_cases hc2 : d + H ≤ g
        · obtain ⟨r, hrH, hopt⟩ := hcw.2.2.2.2.2.1 d (by omega) (by rw [hcw.1]; exact hc2)
          have hval := hseqV_block x m₀ g hm₀_inF hspec.2.2.1 (by omega) hspec.2.2.2
            (d + r) (by omega)
          have hidx_eq : m + (r : ℤ) = m₀ + ((d + r : ℕ) : ℤ) := by omega
          have h1 := hfree r (by omega)
          rw [hidx_eq] at h1
          rw [hret_eq, hopt] at hval
          exact h1 (Option.some.inj hval)
        · -- Subcase 2b: `g < d + H`, so `m + (H + off)` lands inside the prefix `[0, H + off)`
          -- of the next block `m₁ = m₀ + g`, which avoids `v_out`, contradicting `hhit`.
          let m₁ : ℤ := m₀ + (g : ℤ)
          have hm₁_inF : inF x m₁ := hspec.2.2.1
          have hbd1 : backDist x m₁ = 0 := by
            by_contra hne
            exact hback_min x m₁ 0 (Nat.pos_of_ne_zero hne) (by simpa using hm₁_inF)
          have hms1 : mStart x m₁ = m₁ := by dsimp [mStart]; omega
          have hspec1 := hmGap_spec x m₁
          rw [hms1] at hspec1
          have hcw1 := hcode_ret x m₁
          let r₁ : ℕ := d + H + off - g
          have hr₁_lt : r₁ < H + off := by omega
          have hr₁_lt_g1 : r₁ < mGap x m₁ := by omega
          have hpos_eq : m + ((H + off : ℕ) : ℤ) = m₁ + (r₁ : ℤ) := by dsimp [m₁, r₁]; omega
          rw [hpos_eq] at hhit
          have hval := hseqV_block x m₁ (mGap x m₁) hm₁_inF hspec1.2.2.1 (by omega)
            hspec1.2.2.2 r₁ hr₁_lt_g1
          have hret1 : InfiniteWord.biSlice x.1 m₁ (mGap x m₁) = retWord x m₁ := by
            dsimp [retWord]; rw [hms1]
          rw [hret1] at hval
          exact hcw1.2.2.2.1 r₁ hr₁_lt (hval.symm.trans (congrArg some hhit))
  -- **Injectivity of `embM`**: `seqA x = seqA y` determines `seqV x = seqV y`, which by
  -- `hsync_iff` determines `inF x = inF y`, hence identical marker intervals `[m, m + g)` and
  -- identical codewords `code (retWord x j) = code (retWord y j)`, hence
  -- `retWord x j = retWord y j` by `hcode_inj`, hence `x = y`.
  have hembM_inj : Function.Injective embM := by
    intro x y hxy
    have hseqA_eq : seqA x = seqA y := congrArg Subtype.val hxy
    have hseqV_eq : ∀ j : ℤ, seqV x j = seqV y j := fun j ↦ by
      apply Subtype.ext
      rw [← hseqA_biSlice x j, ← hseqA_biSlice y j, hseqA_eq]
    have hinF_eq : ∀ m : ℤ, inF x m ↔ inF y m := fun m ↦ by
      rw [hsync_iff x m, hsync_iff y m]
      simp only [hseqV_eq]
    apply Subtype.ext
    funext j
    have hspec := hmGap_spec x j
    have hmy := hmStart_mGap_const y (mStart x j) j (mGap x j)
      ((hinF_eq _).mp (hmStart_inF x j))
      ((hinF_eq _).mp hspec.2.2.1)
      (by omega)
      (fun k hk1 hkg hmk ↦ hspec.2.2.2 k hk1 hkg ((hinF_eq _).mpr hmk))
      (hmStart_le x j) (by have := hback_lt_gap x j; dsimp [mStart]; omega)
    have hcw_eq : code (retWord x j) = code (retWord y j) := by
      have hlen_x := (hcode_ret x j).1
      have hlen_y := (hcode_ret y j).1
      refine List.ext_getElem (by rw [hlen_x, hlen_y, hmy.2]) fun r hr hr' ↦ ?_
      have hr_gap : r < mGap x j := by rw [hlen_x] at hr; exact hr
      have hx_r := hseqV_block x (mStart x j) (mGap x j) (hmStart_inF x j) hspec.2.2.1
        (by omega) hspec.2.2.2 r hr_gap
      have hy_r := hseqV_block y (mStart x j) (mGap x j)
        ((hinF_eq _).mp (hmStart_inF x j)) ((hinF_eq _).mp hspec.2.2.1)
        (by omega) (fun k hk1 hkg hmk ↦ hspec.2.2.2 k hk1 hkg ((hinF_eq _).mpr hmk)) r hr_gap
      have hret_x : InfiniteWord.biSlice x.1 (mStart x j) (mGap x j) = retWord x j := rfl
      have hret_y : InfiniteWord.biSlice y.1 (mStart x j) (mGap x j) = retWord y j := by
        dsimp [retWord]; rw [hmy.1, hmy.2]
      rw [hret_x, List.getElem?_eq_getElem hr] at hx_r
      rw [hret_y, List.getElem?_eq_getElem hr'] at hy_r
      exact Option.some.inj (hx_r.symm.trans ((congrArg some (hseqV_eq _)).trans hy_r))
    have hret_eq : retWord x j = retWord y j :=
      hcode_inj (retWord x j) (hretWord_mem x j) (retWord y j) (hretWord_mem y j)
        (by rw [hretWord_len]; exact hspec.1) (by rw [hretWord_len]; exact hspec.2.1)
        (by rw [hretWord_len, hmy.2]; exact hspec.1) (by rw [hretWord_len, hmy.2]; exact hspec.2.1)
        hcw_eq
    have hbd_lt := hback_lt_gap x j
    have hget := congrArg (fun l : List B ↦ l[backDist x j]?) hret_eq
    rw [List.getElem?_eq_getElem (by rw [hretWord_len]; exact hbd_lt),
      List.getElem?_eq_getElem (by rw [hretWord_len, hmy.2]; exact hbd_lt)] at hget
    have hval := Option.some.inj hget
    dsimp only [retWord] at hval
    rw [InfiniteWord.getElem_biSlice, InfiniteWord.getElem_biSlice, hmy.1] at hval
    have hidx : mStart x j + (backDist x j : ℤ) = j := by dsimp [mStart]; omega
    rwa [hidx] at hval
  -- Package `Z := range embM` as a `SubsystemSpace (twoSidedMarkovShift T)` and `φ : S ≃ₜ Z`.
  let Z : SubsystemSpace (twoSidedMarkovShift T) :=
    { carrier := Set.range embM
      isCompact' := isCompact_range hembM_cont
      nonempty' := let ⟨x₀, hx₀⟩ := hS_ne; ⟨embM ⟨x₀, hx₀⟩, ⟨⟨x₀, hx₀⟩, rfl⟩⟩
      image_eq' := by
        ext ω
        constructor
        · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
          exact ⟨S.restrictShift 1 x, hembM_shift x⟩
        · rintro ⟨x, rfl⟩
          refine ⟨embM (S.restrictShift (-1) x), ⟨S.restrictShift (-1) x, rfl⟩, ?_⟩
          rw [← hembM_shift, ← Subshift.restrictShift_add, neg_add_cancel,
            Subshift.restrictShift_zero] }
  let φ_toFun : S → Z := fun x ↦ ⟨embM x, ⟨x, rfl⟩⟩
  have hφ_cont : Continuous φ_toFun := hembM_cont.subtype_mk _
  have hφ_bij : Function.Bijective φ_toFun :=
    ⟨fun x y h ↦ hembM_inj (congrArg Subtype.val h), by
      rintro ⟨_, x, rfl⟩
      exact ⟨x, rfl⟩⟩
  let φ : S ≃ₜ Z := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ_toFun hφ_bij)
    hφ_cont
  have hφ_semi : Function.Semiconj φ (S.restrictShift (1 : ℤ)) Z.restrictHomeomorph := by
    intro x
    apply Subtype.ext
    exact hembM_shift x
  -- Language matching at length `n₀`:
  -- First show `(subshiftOfMarkovSubsystem Z).biLanguageOfLength L₀ = V`.
  have hlang_L₀ : (subshiftOfMarkovSubsystem Z).biLanguageOfLength L₀ = V := by
    ext u
    constructor
    · rintro ⟨_, ⟨_, ⟨x, rfl⟩, rfl⟩, j, rfl⟩
      change InfiniteWord.biSlice (seqA x) j L₀ ∈ V
      rw [hseqA_biSlice x j]
      exact (seqV x j).2
    · intro huV
      obtain ⟨x₀, hx₀⟩ := hS_ne
      let x : S := ⟨x₀, hx₀⟩
      have hcw := hcode_ret x 0
      obtain ⟨r, hr_lt, hr_eq⟩ := List.mem_iff_getElem.mp (hcw.2.2.1 ⟨u, huV⟩)
      have hspec := hmGap_spec x 0
      have hr_lt_g : r < mGap x 0 := by rw [hcw.1] at hr_lt; exact hr_lt
      have hseq_r := hseqV_block x (mStart x 0) (mGap x 0) (hmStart_inF x 0) hspec.2.2.1
        (by omega) hspec.2.2.2 r hr_lt_g
      have hret_eq : InfiniteWord.biSlice x.1 (mStart x 0) (mGap x 0) = retWord x 0 := rfl
      rw [hret_eq, List.getElem?_eq_getElem hr_lt] at hseq_r
      refine ⟨seqA x, ⟨embM x, ⟨x, rfl⟩, rfl⟩, mStart x 0 + (r : ℤ), ?_⟩
      rw [hseqA_biSlice x _, Option.some.inj hseq_r, hr_eq]
  -- Taking length-`n₀` prefixes transfers `L₀`-language equality to `n₀`-language equality!
  have htake_lang : ∀ (X : Subshift A ℤ),
      List.take n₀ '' X.biLanguageOfLength L₀ = X.biLanguageOfLength n₀ := by
    intro X
    ext u
    constructor
    · rintro ⟨w, ⟨x, hx, j, rfl⟩, rfl⟩
      refine ⟨x, hx, j, ?_⟩
      rw [InfiniteWord.biSlice_take, Nat.min_eq_left hn₀L₀]
    · rintro ⟨x, hx, j, rfl⟩
      refine ⟨InfiniteWord.biSlice x j L₀, ⟨x, hx, j, rfl⟩, ?_⟩
      rw [InfiniteWord.biSlice_take, Nat.min_eq_left hn₀L₀]
  have hlang_n₀ : (subshiftOfMarkovSubsystem Z).biLanguageOfLength n₀ =
      (subshiftOfMarkovSubsystem W).biLanguageOfLength n₀ := by
    rw [← htake_lang (subshiftOfMarkovSubsystem Z), hlang_L₀,
      htake_lang (subshiftOfMarkovSubsystem W)]
  exact ⟨Z, φ, hφ_semi, hlang_n₀⟩

/-- **Hausdorff-distance marker embedding**: under the hypotheses of
`Dynamics.exists_conjugate_in_twoSidedMarkovShift_matching_biLanguage`, for every `ε > 0` there
exist `Z : SubsystemSpace (twoSidedMarkovShift T)` with `dist Z W < ε` and a topological conjugacy
`φ : S ≃ₜ Z` intertwining `S.restrictShift (1 : ℤ)` and `Z.restrictHomeomorph`. -/
theorem exists_conjugate_in_twoSidedMarkovShift_dist_lt
    [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    [TopologicalSpace B] [DiscreteTopology B] [Finite B]
    {T : A → A → Prop} {W : SubsystemSpace (twoSidedMarkovShift T)}
    (hW : W ∈ infiniteTotallyTransitiveSubsystems (twoSidedMarkovShift T))
    {ε : ℝ} (hε : 0 < ε) (S : Subshift B ℤ)
    (hS_ne : (S : Set (ℤ → B)).Nonempty)
    (hS_aper : ∀ x : S, ∀ q : ℕ, 0 < q → (S.restrictShift (1 : ℤ))^[q] x ≠ x)
    (hS_subexp : Tendsto (fun n : ℕ ↦ Real.log (S.biComplexity n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    let _ : MetricSpace (TwoSidedMarkovSpace T) := twoSidedMarkovMetricSpace T
    ∃ (Z : SubsystemSpace (twoSidedMarkovShift T)) (φ : S ≃ₜ Z),
      Function.Semiconj φ (S.restrictShift (1 : ℤ)) Z.restrictHomeomorph ∧
      dist Z W < ε := by
  let _ : MetricSpace (TwoSidedMarkovSpace T) := twoSidedMarkovMetricSpace T
  obtain ⟨m, -, hm⟩ := exists_radius_dist_subsystem_lt (T := T) hε
  obtain ⟨Z, φ, hsemi, hlang⟩ :=
    exists_conjugate_in_twoSidedMarkovShift_matching_biLanguage hW (2 * m + 1) S hS_ne hS_aper
      hS_subexp
  exact ⟨Z, φ, hsemi, hm Z W hlang⟩

/-- **Density of conjugacy classes in `closure TT'(Σ, σ)`** (Pavlov–Schmieding Theorems 6.4 / 6.8):
for any nonempty aperiodic totally transitive subexponential-complexity two-sided subshift
`S : Subshift B ℤ`, its conjugacy class is dense in
`closure (infiniteTotallyTransitiveSubsystems (twoSidedMarkovShift T))`. -/
theorem dense_conjugacyClass_in_infiniteTotallyTransitive_sft
    [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    [TopologicalSpace B] [DiscreteTopology B] [Finite B]
    (T : A → A → Prop) (S : Subshift B ℤ)
    (hS_ne : (S : Set (ℤ → B)).Nonempty)
    (hS_aper : ∀ x : S, ∀ q : ℕ, 0 < q → (S.restrictShift (1 : ℤ))^[q] x ≠ x)
    (hS_tot : IsTotallyTransitive (S.restrictShift (1 : ℤ)))
    (hS_subexp : Tendsto (fun n : ℕ ↦ Real.log (S.biComplexity n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    let _ : MetricSpace (TwoSidedMarkovSpace T) := twoSidedMarkovMetricSpace T
    Dense {Z : ↥(closure (infiniteTotallyTransitiveSubsystems (twoSidedMarkovShift T))) |
      ∃ φ : S ≃ₜ Z.1, Function.Semiconj φ (S.restrictShift (1 : ℤ)) Z.1.restrictHomeomorph} := by
  let _ : MetricSpace (TwoSidedMarkovSpace T) := twoSidedMarkovMetricSpace T
  rw [Metric.dense_iff]
  rintro ⟨Y, hYcl⟩ ε hε
  obtain ⟨W, hW_TT, hW_ball⟩ := Metric.mem_closure_iff.mp hYcl (ε / 2) (half_pos hε)
  obtain ⟨Z, φ, hsemi, hdist_ZW⟩ :=
    exists_conjugate_in_twoSidedMarkovShift_dist_lt hW_TT (half_pos hε) S hS_ne hS_aper hS_subexp
  have hZ_tot : IsTotallyTransitive (⇑Z.restrictHomeomorph) := by
    intro n hn U V hU hUne hV hVne
    obtain ⟨k, _, ⟨x, hxU, rfl⟩, hkxV⟩ := hS_tot n hn (φ ⁻¹' U) (φ ⁻¹' V)
      (hU.preimage φ.continuous)
      (let ⟨y, hy⟩ := hUne; ⟨φ.symm y, by simpa using hy⟩)
      (hV.preimage φ.continuous)
      (let ⟨y, hy⟩ := hVne; ⟨φ.symm y, by simpa using hy⟩)
    refine ⟨k, _, ⟨φ x, hxU, rfl⟩, ?_⟩
    have hsemi_n : Function.Semiconj φ ((S.restrictShift (1 : ℤ))^[n])
        ((⇑Z.restrictHomeomorph)^[n]) := hsemi.iterate_right n
    have hsemi_nk : Function.Semiconj φ (((S.restrictShift (1 : ℤ))^[n])^[k])
        (((⇑Z.restrictHomeomorph)^[n])^[k]) := hsemi_n.iterate_right k
    rw [← hsemi_nk x]
    exact hkxV
  have hS_inf : Infinite S := by
    obtain ⟨x₀, hx₀⟩ := hS_ne
    refine Infinite.of_injective (fun n : ℕ ↦ (S.restrictShift (1 : ℤ))^[n] ⟨x₀, hx₀⟩) ?_
    intro m n hmn
    by_contra hne
    wlog hlt : m < n generalizing m n
    · exact this hmn.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
    have hfix : (S.restrictShift (1 : ℤ))^[n - m] ((S.restrictShift (1 : ℤ))^[m] ⟨x₀, hx₀⟩) =
        (S.restrictShift (1 : ℤ))^[m] ⟨x₀, hx₀⟩ := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le]
      exact hmn.symm
    exact hS_aper _ (n - m) (Nat.sub_pos_of_lt hlt) hfix
  have hZ_inf : (Z : Set (TwoSidedMarkovSpace T)).Infinite := by
    have : Infinite Z := Infinite.of_injective φ φ.injective
    exact Set.infinite_coe_iff.mp this
  have hZ_cl : Z ∈ closure (infiniteTotallyTransitiveSubsystems (twoSidedMarkovShift T)) :=
    subset_closure ⟨hZ_tot, hZ_inf⟩
  have hdist_ZY : dist (⟨Z, hZ_cl⟩ :
      ↥(closure (infiniteTotallyTransitiveSubsystems (twoSidedMarkovShift T)))) ⟨Y, hYcl⟩ < ε := by
    change dist Z Y < ε
    have hWY : dist W Y < ε / 2 := by rwa [dist_comm]
    linarith [dist_triangle Z W Y]
  exact ⟨⟨Z, hZ_cl⟩, Metric.mem_ball.mpr hdist_ZY, ⟨φ, hsemi⟩⟩

end PrimitiveEmbedding

/-! ### 3. Active Nontrivial Sturmian Witness in `twoSidedShift Bool` -/

section Witness

private lemma tendsto_log_add_one_div_atTop :
    Tendsto (fun n : ℕ ↦ Real.log ((n + 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero
  have h2 : Tendsto (fun n : ℕ ↦ Real.log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    h1.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hratio : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) + (n : ℝ)⁻¹) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rw [add_zero] at hinv
    refine hinv.congr' (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp [hn0]
  have hmul : Tendsto (fun n : ℕ ↦
      (Real.log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) * (((n + 1 : ℕ) : ℝ) / (n : ℝ)))
      atTop (𝓝 (0 * 1)) := h2.mul hratio
  rw [zero_mul] at hmul
  refine hmul.congr' (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  field_simp [hne]

/-- **Active nontrivial witness**: for the full binary shift `twoSidedShift Bool` (realized as
`twoSidedMarkovShift (fun _ _ : Bool ↦ True)`), there exist an irrational Sturmian subshift
`sturmianSubshift α` (`α = √2 - 1 ∈ (0, 1)`), a compact shift-invariant subsystem
`Z : SubsystemSpace (twoSidedMarkovShift (fun _ _ : Bool ↦ True))`, and a topological conjugacy
`φ : sturmianSubshift α ≃ₜ Z` intertwining the unit shifts such that `Z` sees all length-`2`
binary words. -/
theorem exists_nontrivial_primitiveEmbedding_sturmian :
    ∃ (α : ℝ) (Z : SubsystemSpace (twoSidedMarkovShift (fun _ _ : Bool ↦ True)))
      (φ : sturmianSubshift α ≃ₜ Z),
      α ∈ Set.Ioo (0 : ℝ) 1 ∧ Irrational α ∧
      Function.Semiconj φ ((sturmianSubshift α).restrictShift (1 : ℤ)) Z.restrictHomeomorph ∧
      (subshiftOfMarkovSubsystem Z).biLanguageOfLength 2 =
        (twoSidedMarkovSubshift (fun _ _ : Bool ↦ True)).biLanguageOfLength 2 := by
  let T : Bool → Bool → Prop := fun _ _ ↦ True
  obtain ⟨α, hα, hα_irr, _, _, haper_coord⟩ := exists_nontrivial_sturmianSubshift_minimal_aperiodic
  have hS_ne : ((sturmianSubshift α : Subshift Bool ℤ) : Set (ℤ → Bool)).Nonempty :=
    ⟨sturmianSeq α 0, sturmianSeq_zero_mem_sturmianSubshift α⟩
  have hS_aper : ∀ x : sturmianSubshift α, ∀ q : ℕ, 0 < q →
      ((sturmianSubshift α).restrictShift (1 : ℤ))^[q] x ≠ x := by
    intro x q hq hfix
    obtain ⟨n, hn⟩ := haper_coord x q hq
    apply hn
    have h1 := congrArg (fun z : sturmianSubshift α ↦ z.1 n) hfix
    rw [Subshift.coe_restrictShift_iterate, shift_apply, add_comm] at h1
    exact h1
  have hS_subexp : Tendsto (fun n : ℕ ↦
      Real.log ((sturmianSubshift α).biComplexity n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    refine tendsto_log_add_one_div_atTop.congr fun n ↦ ?_
    rw [biComplexity_sturmianSubshift hα hα_irr n]
  let W : SubsystemSpace (twoSidedMarkovShift T) :=
    { carrier := Set.univ
      isCompact' := isCompact_univ
      nonempty' := ⟨⟨fun _ ↦ false, fun _ ↦ trivial⟩, mem_univ _⟩
      image_eq' := Set.image_univ.trans (twoSidedMarkovShift T).surjective.range_eq }
  have hW_mix : IsTopologicallyMixing (⇑(twoSidedMarkovShift T)) := by
    refine isTopologicallyMixing_twoSidedMarkovShift_of_isPrimitive ?_
    refine ⟨Matrix.transitionMatrix_nonneg ℝ T, 1, Nat.one_pos, fun i j ↦ ?_⟩
    rw [pow_one, Matrix.transitionMatrix_pos_iff]
    trivial
  have hW_tot : IsTotallyTransitive (⇑W.restrictHomeomorph) := by
    intro n hn U V hU hUne hV hVne
    let e : W ≃ₜ TwoSidedMarkovSpace T := Homeomorph.setCongr rfl |>.trans (Homeomorph.Set.univ _)
    have hsemi : Function.Semiconj e (⇑W.restrictHomeomorph) (⇑(twoSidedMarkovShift T)) :=
      fun _ ↦ rfl
    have hU' : IsOpen (e '' U) := e.isOpenMap U hU
    have hV' : IsOpen (e '' V) := e.isOpenMap V hV
    obtain ⟨N, hN⟩ := hW_mix (e '' U) (e '' V) hU' (hUne.image e) hV' (hVne.image e)
    let k : ℕ := N + 1
    have hnk : N ≤ n * k := by
      have : 1 * (N + 1) ≤ n * (N + 1) := Nat.mul_le_mul_right (N + 1) hn
      dsimp [k]
      omega
    obtain ⟨_, ⟨_, ⟨u, huU, rfl⟩, rfl⟩, v, hvV, huv⟩ := hN (n * k) hnk
    refine ⟨k, _, ⟨u, huU, rfl⟩, ?_⟩
    have hiter : ((⇑W.restrictHomeomorph)^[n])^[k] u = (⇑W.restrictHomeomorph)^[n * k] u := by
      rw [← Function.iterate_mul, mul_comm]
    rw [hiter]
    have heq : e ((⇑W.restrictHomeomorph)^[n * k] u) = e v := by
      rw [hsemi.iterate_right (n * k) u]
      exact huv.symm
    exact e.injective heq ▸ hvV
  have hW_inf : (W : Set (TwoSidedMarkovSpace T)).Infinite := by
    rw [show (W : Set (TwoSidedMarkovSpace T)) = Set.univ from rfl, Set.infinite_univ_iff]
    refine Infinite.of_injective (fun n : ℕ ↦
      (⟨fun k : ℤ ↦ decide (k = (n : ℤ)), fun _ ↦ trivial⟩ : TwoSidedMarkovSpace T)) ?_
    intro m n hmn
    have h := congrArg (fun ω : TwoSidedMarkovSpace T ↦ ω.1 (m : ℤ)) hmn
    simp only [decide_true] at h
    exact Nat.cast_inj.mp (of_decide_eq_true h.symm)
  have hW_mem : W ∈ infiniteTotallyTransitiveSubsystems (twoSidedMarkovShift T) :=
    ⟨hW_tot, hW_inf⟩
  obtain ⟨Z, φ, hsemi, hlang⟩ :=
    exists_conjugate_in_twoSidedMarkovShift_matching_biLanguage hW_mem 2 (sturmianSubshift α)
      hS_ne hS_aper hS_subexp
  have hW_sub : subshiftOfMarkovSubsystem W = twoSidedMarkovSubshift T := by
    ext x
    simp only [mem_subshiftOfMarkovSubsystem_iff]
    exact ⟨fun ⟨ω, _, h⟩ ↦ h ▸ ω.2, fun hx ↦ ⟨⟨x, hx⟩, mem_univ _, rfl⟩⟩
  rw [hW_sub] at hlang
  exact ⟨α, Z, φ, hα, hα_irr, hsemi, hlang⟩

end Witness

end Dynamics
