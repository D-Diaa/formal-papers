module

public import PaperLib.Dynamics.TopologicalAnosovRigidity.GridTriangulation

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Nth
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Sequences

/-!
# Foliated Grid Level Traces and Limit Holonomy Cycles

Given continuous strictly monotone edge data `GridFoliation N` on the 1-skeleton of the
standard `N × N` grid triangulation of `[0, N]²` increasing counterclockwise on `∂([0, N]²)`,
a vertex-avoiding level trace enters `[0, N]²`, never exits the boundary, and spirals into a
fixed return cycle (`GridFoliation.exists_limit_holonomy_cycle`).
-/

@[expose] public section

namespace Dynamics

open Complex Filter Metric Set Topology

/-! ### 2. Foliated grid data and vertex-avoiding level trace -/

section GridFoliationTrace

private lemma fin3_cases {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2)
    (k : Fin 3) : P k := by
  rcases k with ⟨_ | _ | _ | k, hk⟩
  · exact h0
  · exact h1
  · exact h2
  · omega

private lemma fin3_0_add_1 : (0 : Fin 3) + 1 = 1 := rfl

private lemma fin3_1_add_1 : (1 : Fin 3) + 1 = 2 := rfl

private lemma fin3_2_add_1 : (2 : Fin 3) + 1 = 0 := rfl

/-- Continuous strictly monotone edge data on the 1-skeleton of the `N × N` grid triangulation,
increasing counterclockwise along `∂([0, N]²)` and compatible in orientation across shared
interior edges. -/
structure GridFoliation (N : ℕ) where
  /-- Local transverse coordinate along the `k`-th edge of triangle `T`, on `[0, 1]`. -/
  val : GridTri N → Fin 3 → ℝ → ℝ
  cont : ∀ T k, ContinuousOn (val T k) (Set.Icc (0 : ℝ) 1)
  strictMono_or_strictAnti : ∀ T k,
    StrictMonoOn (val T k) (Set.Icc (0 : ℝ) 1) ∨
    StrictAntiOn (val T k) (Set.Icc (0 : ℝ) 1)
  vert_compat : ∀ T (k : Fin 3), val T k 1 = val T (k + 1) 0
  vert_distinct : ∀ T (k₁ k₂ : Fin 3), k₁ ≠ k₂ → val T k₁ 0 ≠ val T k₂ 0
  shared_compat : ∀ T k T' k', triNeighbor T k = some (T', k') →
    (val T k 0 < val T k 1 ↔ val T' k' 1 < val T' k' 0)
  bdy_inc : ∀ T k, triNeighbor T k = none → val T k 0 < val T k 1

namespace GridFoliation

variable {N : ℕ} (G : GridFoliation N)

lemma strictMonoOn_of_lt {T : GridTri N} {k : Fin 3} (h : G.val T k 0 < G.val T k 1) :
    StrictMonoOn (G.val T k) (Set.Icc (0 : ℝ) 1) := by
  rcases G.strictMono_or_strictAnti T k with hm | ha
  · exact hm
  · exact (lt_asymm h (ha ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one)).elim

lemma strictAntiOn_of_gt {T : GridTri N} {k : Fin 3} (h : G.val T k 1 < G.val T k 0) :
    StrictAntiOn (G.val T k) (Set.Icc (0 : ℝ) 1) := by
  rcases G.strictMono_or_strictAnti T k with hm | ha
  · exact (lt_asymm h (hm ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one)).elim
  · exact ha

lemma vert_ne_succ (T : GridTri N) (k : Fin 3) : G.val T k 0 ≠ G.val T k 1 := by
  rw [G.vert_compat T k]
  exact G.vert_distinct T k (k + 1) (by fin_cases k <;> decide)

lemma existsUnique_of_lt {T : GridTri N} {k : Fin 3} {c : ℝ}
    (h1 : G.val T k 0 < c) (h2 : c < G.val T k 1) :
    ∃! t : ℝ, t ∈ Set.Ioo (0 : ℝ) 1 ∧ G.val T k t = c := by
  have hm := G.strictMonoOn_of_lt (h1.trans h2)
  have hmem : c ∈ Set.Icc (G.val T k 0) (G.val T k 1) := ⟨h1.le, h2.le⟩
  obtain ⟨t, ht, hteq⟩ := intermediate_value_Icc (zero_le_one (α := ℝ)) (G.cont T k) hmem
  have ht_oo : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne ht.1 fun h0 ↦ by subst h0; linarith,
    lt_of_le_of_ne ht.2 fun h0 ↦ by subst h0; linarith⟩
  refine ⟨t, ⟨ht_oo, hteq⟩, fun s ⟨hs, hseq⟩ ↦ ?_⟩
  exact hm.injOn (Set.Ioo_subset_Icc_self hs) ht (hseq.trans hteq.symm)

lemma existsUnique_of_gt {T : GridTri N} {k : Fin 3} {c : ℝ}
    (h1 : G.val T k 1 < c) (h2 : c < G.val T k 0) :
    ∃! t : ℝ, t ∈ Set.Ioo (0 : ℝ) 1 ∧ G.val T k t = c := by
  have ha := G.strictAntiOn_of_gt (h1.trans h2)
  have hmem : c ∈ Set.Icc (G.val T k 1) (G.val T k 0) := ⟨h1.le, h2.le⟩
  obtain ⟨t, ht, hteq⟩ := intermediate_value_Icc' (zero_le_one (α := ℝ)) (G.cont T k) hmem
  have ht_oo : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne ht.1 fun h0 ↦ by subst h0; linarith,
    lt_of_le_of_ne ht.2 fun h0 ↦ by subst h0; linarith⟩
  refine ⟨t, ⟨ht_oo, hteq⟩, fun s ⟨hs, hseq⟩ ↦ ?_⟩
  exact ha.injOn (Set.Ioo_subset_Icc_self hs) ht (hseq.trans hteq.symm)

/-- Valid entry state `(T, k, t)`: `t ∈ (0, 1)` and `G.val T k` is strictly increasing. -/
def ValidEntry (st : GridTri N × Fin 3 × ℝ) : Prop :=
  st.2.2 ∈ Set.Ioo (0 : ℝ) 1 ∧ G.val st.1 st.2.1 0 < G.val st.1 st.2.1 1

/-- Exit edge and parameter inside `T` when entering across `(T, k)` at `t` without hitting the
opposite vertex `k + 2`. -/
lemma exists_exit_of_valid {T : GridTri N} {k : Fin 3} {t : ℝ}
    (hv : G.ValidEntry (T, k, t)) (havoid : G.val T k t ≠ G.val T (k + 2) 0) :
    ∃ k_out : Fin 3, ∃ t_out ∈ Set.Ioo (0 : ℝ) 1,
      k_out ≠ k ∧
      G.val T k_out 1 < G.val T k_out 0 ∧
      G.val T k_out t_out = G.val T k t ∧
      (∃ T' k', triNeighbor T k_out = some (T', k') ∧
        G.ValidEntry (T', k', 1 - t_out)) := by
  have hm := G.strictMonoOn_of_lt hv.2
  have hc0 : G.val T k 0 < G.val T k t :=
    hm ⟨le_rfl, zero_le_one⟩ (Set.Ioo_subset_Icc_self hv.1) hv.1.1
  have hc1 : G.val T k t < G.val T k 1 :=
    hm (Set.Ioo_subset_Icc_self hv.1) ⟨zero_le_one, le_rfl⟩ hv.1.2
  have hvc1 : G.val T k 1 = G.val T (k + 1) 0 := G.vert_compat T k
  have hvc2 : G.val T (k + 1) 1 = G.val T (k + 2) 0 := by
    simpa [add_assoc] using G.vert_compat T (k + 1)
  have hvc3 : G.val T (k + 2) 1 = G.val T k 0 := by
    have hk3 : k + 2 + 1 = k := by fin_cases k <;> decide
    simpa [hk3] using G.vert_compat T (k + 2)
  rcases lt_or_gt_of_ne havoid with hlt | hgt
  · -- `c < v_{k+2}`: exits on `k + 2` (`v_{k+2} → v_k`).
    have h1 : G.val T (k + 2) 1 < G.val T k t := by linarith
    have h2 : G.val T k t < G.val T (k + 2) 0 := hlt
    obtain ⟨t_out, ⟨ht_oo, hteq⟩, _⟩ := G.existsUnique_of_gt h1 h2
    have hdec : G.val T (k + 2) 1 < G.val T (k + 2) 0 := h1.trans h2
    have hnb_ne : triNeighbor T (k + 2) ≠ none := fun hnone ↦
      lt_asymm hdec (G.bdy_inc T (k + 2) hnone)
    obtain ⟨⟨T', k'⟩, hnb⟩ := Option.ne_none_iff_exists'.mp hnb_ne
    have hinc' : G.val T' k' 0 < G.val T' k' 1 :=
      (G.shared_compat T' k' T (k + 2) (triNeighbor_symm hnb)).mpr hdec
    refine ⟨k + 2, t_out, ht_oo, by fin_cases k <;> decide, hdec, hteq,
      T', k', hnb, ⟨⟨by linarith [ht_oo.2], by linarith [ht_oo.1]⟩, hinc'⟩⟩
  · -- `v_{k+2} < c`: exits on `k + 1` (`v_{k+1} → v_{k+2}`).
    have h1 : G.val T (k + 1) 1 < G.val T k t := by linarith
    have h2 : G.val T k t < G.val T (k + 1) 0 := by linarith
    obtain ⟨t_out, ⟨ht_oo, hteq⟩, _⟩ := G.existsUnique_of_gt h1 h2
    have hdec : G.val T (k + 1) 1 < G.val T (k + 1) 0 := h1.trans h2
    have hnb_ne : triNeighbor T (k + 1) ≠ none := fun hnone ↦
      lt_asymm hdec (G.bdy_inc T (k + 1) hnone)
    obtain ⟨⟨T', k'⟩, hnb⟩ := Option.ne_none_iff_exists'.mp hnb_ne
    have hinc' : G.val T' k' 0 < G.val T' k' 1 :=
      (G.shared_compat T' k' T (k + 1) (triNeighbor_symm hnb)).mpr hdec
    refine ⟨k + 1, t_out, ht_oo, by fin_cases k <;> decide, hdec, hteq,
      T', k', hnb, ⟨⟨by linarith [ht_oo.2], by linarith [ht_oo.1]⟩, hinc'⟩⟩

/-- Uniqueness of the exit edge and parameter for a given level `c` inside triangle `T`. -/
lemma unique_inc_edge_of_val {T : GridTri N} {k₁ k₂ : Fin 3} {t₁ t₂ : ℝ}
    (hv₁ : G.ValidEntry (T, k₁, t₁)) (hv₂ : G.ValidEntry (T, k₂, t₂))
    (heq : G.val T k₁ t₁ = G.val T k₂ t₂) : k₁ = k₂ ∧ t₁ = t₂ := by
  have hm₁ := G.strictMonoOn_of_lt hv₁.2
  have hm₂ := G.strictMonoOn_of_lt hv₂.2
  have h1a : G.val T k₁ 0 < G.val T k₁ t₁ :=
    hm₁ ⟨le_rfl, zero_le_one⟩ (Set.Ioo_subset_Icc_self hv₁.1) hv₁.1.1
  have h1b : G.val T k₁ t₁ < G.val T k₁ 1 :=
    hm₁ (Set.Ioo_subset_Icc_self hv₁.1) ⟨zero_le_one, le_rfl⟩ hv₁.1.2
  have h2a : G.val T k₂ 0 < G.val T k₂ t₂ :=
    hm₂ ⟨le_rfl, zero_le_one⟩ (Set.Ioo_subset_Icc_self hv₂.1) hv₂.1.1
  have h2b : G.val T k₂ t₂ < G.val T k₂ 1 :=
    hm₂ (Set.Ioo_subset_Icc_self hv₂.1) ⟨zero_le_one, le_rfl⟩ hv₂.1.2
  have hk : k₁ = k₂ := by
    by_contra hne
    have hvc : ∀ j : Fin 3, G.val T j 1 = G.val T (j + 1) 0 := G.vert_compat T
    fin_cases k₁ <;> fin_cases k₂ <;> simp_all <;> linarith [hvc 0, hvc 1, hvc 2]
  subst hk
  exact ⟨rfl,
    hm₁.injOn (Set.Ioo_subset_Icc_self hv₁.1) (Set.Ioo_subset_Icc_self hv₂.1) heq⟩

/-- Single deterministic transition step of the level trace across a triangle (`none` iff the
level hits the opposite vertex `k + 2`). -/
noncomputable def stepState (st : GridTri N × Fin 3 × ℝ) : Option (GridTri N × Fin 3 × ℝ) :=
  @dite _ (G.ValidEntry st ∧ G.val st.1 st.2.1 st.2.2 ≠ G.val st.1 (st.2.1 + 2) 0)
    (Classical.propDecidable _)
    (fun h ↦
      let ex := G.exists_exit_of_valid h.1 h.2
      let ex1 := Classical.choose_spec ex
      let t_out := Classical.choose ex1
      let ex2 := Classical.choose_spec ex1
      let T' := Classical.choose ex2.2.2.2.2
      let ex3 := Classical.choose_spec ex2.2.2.2.2
      let k' := Classical.choose ex3
      some (T', k', 1 - t_out))
    (fun _ ↦ none)

lemma stepState_eq_some_iff {st st' : GridTri N × Fin 3 × ℝ} :
    G.stepState st = some st' ↔
      G.ValidEntry st ∧ G.val st.1 st.2.1 st.2.2 ≠ G.val st.1 (st.2.1 + 2) 0 ∧
      ∃ k_out : Fin 3, k_out ≠ st.2.1 ∧
        G.val st.1 k_out 1 < G.val st.1 k_out 0 ∧
        G.val st.1 k_out (1 - st'.2.2) = G.val st.1 st.2.1 st.2.2 ∧
        triNeighbor st.1 k_out = some (st'.1, st'.2.1) ∧
        G.ValidEntry st' := by
  constructor
  · intro hs
    unfold stepState at hs
    by_cases h : G.ValidEntry st ∧ G.val st.1 st.2.1 st.2.2 ≠ G.val st.1 (st.2.1 + 2) 0
    · rw [dite_eq_left_of_eq_true (eq_true h)] at hs
      simp only [Option.some.injEq] at hs
      let ex := G.exists_exit_of_valid h.1 h.2
      let k_out := Classical.choose ex
      let ex1 := Classical.choose_spec ex
      let t_out := Classical.choose ex1
      let ex2 := Classical.choose_spec ex1
      let T' := Classical.choose ex2.2.2.2.2
      let ex3 := Classical.choose_spec ex2.2.2.2.2
      let k' := Classical.choose ex3
      have hspec := Classical.choose_spec ex3
      have hval' : G.val st.1 k_out (1 - (1 - t_out)) = G.val st.1 st.2.1 st.2.2 := by
        rw [sub_sub_cancel]; exact ex2.2.2.2.1
      rw [← hs]
      exact ⟨h.1, h.2, k_out, ex2.2.1, ex2.2.2.1, hval', hspec.1, hspec.2⟩
    · rw [dite_eq_right_of_eq_false (eq_false h)] at hs
      cases hs
  · rintro ⟨hv, hav, k_out, hkne, hdec, hval, hnb, hv'⟩
    unfold stepState
    rw [dite_eq_left_of_eq_true (eq_true ⟨hv, hav⟩)]
    let ex := G.exists_exit_of_valid hv hav
    let k_out₀ := Classical.choose ex
    let ex1 := Classical.choose_spec ex
    let t_out₀ := Classical.choose ex1
    let ex2 := Classical.choose_spec ex1
    let T'₀ := Classical.choose ex2.2.2.2.2
    let ex3 := Classical.choose_spec ex2.2.2.2.2
    let k'₀ := Classical.choose ex3
    have hspec₀ := Classical.choose_spec ex3
    have hk_eq : k_out₀ = k_out := by
      have ha₀ := G.strictAntiOn_of_gt ex2.2.2.1
      have ha₁ := G.strictAntiOn_of_gt hdec
      have h0a : G.val st.1 k_out₀ 1 < G.val st.1 st.2.1 st.2.2 := by
        rw [← ex2.2.2.2.1]
        exact ha₀ (Set.Ioo_subset_Icc_self ex2.1) ⟨zero_le_one, le_rfl⟩ ex2.1.2
      have h0b : G.val st.1 st.2.1 st.2.2 < G.val st.1 k_out₀ 0 := by
        rw [← ex2.2.2.2.1]
        exact ha₀ ⟨le_rfl, zero_le_one⟩ (Set.Ioo_subset_Icc_self ex2.1) ex2.1.1
      have h1a : G.val st.1 k_out 1 < G.val st.1 st.2.1 st.2.2 := by
        rw [← hval]
        exact ha₁ (Set.Ioo_subset_Icc_self ⟨by linarith [hv'.1.2], by linarith [hv'.1.1]⟩)
          ⟨zero_le_one, le_rfl⟩ (by linarith [hv'.1.1])
      have h1b : G.val st.1 st.2.1 st.2.2 < G.val st.1 k_out 0 := by
        rw [← hval]
        exact ha₁ ⟨le_rfl, zero_le_one⟩
          (Set.Ioo_subset_Icc_self ⟨by linarith [hv'.1.2], by linarith [hv'.1.1]⟩)
          (by linarith [hv'.1.2])
      by_contra hne
      have hvc : ∀ j : Fin 3, G.val st.1 j 1 = G.val st.1 (j + 1) 0 := G.vert_compat st.1
      have h01 := hvc 0; have h12 := hvc 1; have h20 := hvc 2
      simp only [fin3_0_add_1, fin3_1_add_1, fin3_2_add_1] at h01 h12 h20
      generalize hk0 : k_out₀ = a at h0a h0b hne
      induction a using fin3_cases <;> induction k_out using fin3_cases
      all_goals first | exact (hne rfl).elim | linarith
    have hnb0 : triNeighbor st.1 k_out = some (T'₀, k'₀) := by rw [← hk_eq]; exact hspec₀.1
    have hnb_eq : (T'₀, k'₀) = (st'.1, st'.2.1) := Option.some.inj (hnb0.symm.trans hnb)
    have ht_eq : t_out₀ = 1 - st'.2.2 := by
      have ha := G.strictAntiOn_of_gt hdec
      have hval0 : G.val st.1 k_out t_out₀ = G.val st.1 st.2.1 st.2.2 := by
        rw [← hk_eq]; exact ex2.2.2.2.1
      exact ha.injOn (Set.Ioo_subset_Icc_self ex2.1)
        (Set.Ioo_subset_Icc_self ⟨by linarith [hv'.1.2], by linarith [hv'.1.1]⟩)
        (hval0.trans hval.symm)
    rcases st' with ⟨T', k', t'⟩
    simp only [Prod.mk.injEq] at hnb_eq
    rcases hnb_eq with ⟨hT, hk⟩
    exact congrArg some (Prod.ext hT (Prod.ext hk (by dsimp at ht_eq; linarith)))

/-- Backward determinism: `stepState` is injective on states with `some` output. -/
lemma stepState_injective {st₁ st₂ st' : GridTri N × Fin 3 × ℝ}
    (h₁ : G.stepState st₁ = some st')
    (h₂ : G.stepState st₂ = some st') : st₁ = st₂ := by
  obtain ⟨hv₁, _, k₁, _, _, hval₁, hnb₁, _⟩ := G.stepState_eq_some_iff.mp h₁
  obtain ⟨hv₂, _, k₂, _, _, hval₂, hnb₂, _⟩ := G.stepState_eq_some_iff.mp h₂
  have hprev : (st₁.1, k₁) = (st₂.1, k₂) :=
    Option.some.inj ((triNeighbor_symm hnb₁).symm.trans (triNeighbor_symm hnb₂))
  rcases st₁ with ⟨T₁, kin₁, t₁⟩
  rcases st₂ with ⟨T₂, kin₂, t₂⟩
  simp only [Prod.mk.injEq] at hprev
  rcases hprev with ⟨rfl, rfl⟩
  have heq : G.val T₁ kin₁ t₁ = G.val T₁ kin₂ t₂ := hval₁.symm.trans hval₂
  obtain ⟨rfl, rfl⟩ := G.unique_inc_edge_of_val hv₁ hv₂ heq
  rfl

/-- Iterated trace state starting from `((0, 0, false), 0, t₀)`. -/
noncomputable def iterState (G : GridFoliation N) (hN : 1 ≤ N) (t₀ : ℝ) :
    ℕ → Option (GridTri N × Fin 3 × ℝ)
  | 0 => some ((⟨0, hN⟩, ⟨0, hN⟩, false), ⟨0, by omega⟩, t₀)
  | n + 1 => (iterState G hN t₀ n).bind G.stepState

@[simp] lemma iterState_zero (G : GridFoliation N) (hN : 1 ≤ N) (t₀ : ℝ) :
    G.iterState hN t₀ 0 = some ((⟨0, hN⟩, ⟨0, hN⟩, false), ⟨0, by omega⟩, t₀) := rfl

lemma iterState_injective (hN : 1 ≤ N) (n : ℕ) {t₁ t₂ : ℝ}
    {st : GridTri N × Fin 3 × ℝ}
    (h₁ : G.iterState hN t₁ n = some st)
    (h₂ : G.iterState hN t₂ n = some st) : t₁ = t₂ := by
  induction n generalizing st with
  | zero =>
    rcases st with ⟨T, k, t⟩
    simp only [iterState, Option.some.injEq, Prod.mk.injEq] at h₁ h₂
    exact h₁.2.2.trans h₂.2.2.symm
  | succ n ih =>
    simp only [iterState, Option.bind_eq_some_iff] at h₁ h₂
    obtain ⟨st₁, hs₁, hstep₁⟩ := h₁
    obtain ⟨st₂, hs₂, hstep₂⟩ := h₂
    have heq := G.stepState_injective hstep₁ hstep₂
    subst heq
    exact ih hs₁ hs₂

/-- Existence of a starting parameter `t₀ ∈ (0, 1)` on boundary edge `((0, 0, false), 0)` whose
level trace avoids all grid vertices for all `n : ℕ`. -/
lemma exists_vertex_avoiding_trace (hN : 1 ≤ N) :
    ∃ state : ℕ → GridTri N × Fin 3 × ℝ,
      state 0 = ((⟨0, hN⟩, ⟨0, hN⟩, false), ⟨0, by omega⟩, (state 0).2.2) ∧
      (state 0).2.2 ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∀ n, G.ValidEntry (state n)) ∧
      (∀ n, G.stepState (state n) = some (state (n + 1))) := by
  let hitAt : ℕ → Set ℝ := fun n ↦
    {t₀ | t₀ ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∃ st, G.iterState hN t₀ n = some st ∧
        G.ValidEntry st ∧ G.val st.1 st.2.1 st.2.2 = G.val st.1 (st.2.1 + 2) 0}
  have hfin : ∀ n, (hitAt n).Finite := by
    intro n
    let f : ↥(hitAt n) → GridTri N × Fin 3 := fun x ↦
      let st := Classical.choose x.2.2
      (st.1, st.2.1)
    have hf_inj : Function.Injective f := by
      intro x y hxy
      let stx := Classical.choose x.2.2
      let sty := Classical.choose y.2.2
      have hx := Classical.choose_spec x.2.2
      have hy := Classical.choose_spec y.2.2
      simp only [f, Prod.mk.injEq] at hxy
      have hTx : stx.1 = sty.1 := hxy.1
      have hkx : stx.2.1 = sty.2.1 := hxy.2
      have ht_eq : stx.2.2 = sty.2.2 := by
        have hm := G.strictMonoOn_of_lt hx.2.1.2
        have hval_eq : G.val stx.1 stx.2.1 stx.2.2 = G.val stx.1 stx.2.1 sty.2.2 := by
          rw [hx.2.2, hTx, hkx]; exact hy.2.2.symm
        exact hm.injOn (Set.Ioo_subset_Icc_self hx.2.1.1) (Set.Ioo_subset_Icc_self hy.2.1.1)
          hval_eq
      have hst_eq : stx = sty := Prod.ext hTx (Prod.ext hkx ht_eq)
      have hy' : G.iterState hN y.1 n = some stx := by rw [hst_eq]; exact hy.1
      exact Subtype.ext (G.iterState_injective hN n hx.1 hy')
    exact Set.finite_coe_iff.mp (Finite.of_injective f hf_inj)
  have hcount : (⋃ n : ℕ, hitAt n).Countable :=
    Set.countable_iUnion fun n ↦ (hfin n).countable
  have hne : (Set.Ioo (0 : ℝ) 1 \ ⋃ n : ℕ, hitAt n).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    have hIoo_count : (Set.Ioo (0 : ℝ) 1).Countable := hcount.mono hemp
    have hunc : ¬ (Set.Ioo (0 : ℝ) 1).Countable := by
      rw [Set.countable_iff_exists_injective]
      intro ⟨g, hg⟩
      have hle : Cardinal.mk (Set.Ioo (0 : ℝ) 1) ≤ Cardinal.aleph0 := by
        simpa [Cardinal.mk_nat] using Cardinal.mk_le_of_injective hg
      rw [Cardinal.mk_Ioo_real (zero_lt_one (α := ℝ))] at hle
      exact not_lt_of_ge hle Cardinal.aleph0_lt_continuum
    exact hunc hIoo_count
  obtain ⟨t₀, ht₀_oo, ht₀_good⟩ := hne
  have h0_bdy :
      triNeighbor (N := N) (⟨0, hN⟩, ⟨0, hN⟩, false) ⟨0, by omega⟩ = none :=
    triNeighbor_origin_false_zero hN
  have h0_inc : G.val (⟨0, hN⟩, ⟨0, hN⟩, false) ⟨0, by omega⟩ 0 <
      G.val (⟨0, hN⟩, ⟨0, hN⟩, false) ⟨0, by omega⟩ 1 :=
    G.bdy_inc _ _ h0_bdy
  have hall : ∀ n, ∃ st, G.iterState hN t₀ n = some st ∧ G.ValidEntry st := by
    intro n
    induction n with
    | zero => exact ⟨_, rfl, ht₀_oo, h0_inc⟩
    | succ n ih =>
      obtain ⟨st, hst, hv⟩ := ih
      have hav : G.val st.1 st.2.1 st.2.2 ≠ G.val st.1 (st.2.1 + 2) 0 := fun heq ↦
        ht₀_good (Set.mem_iUnion.mpr ⟨n, ht₀_oo, st, hst, hv, heq⟩)
      obtain ⟨k_out, t_out, _, hkne, hdec, hval, T', k', hnb, hv'⟩ :=
        G.exists_exit_of_valid hv hav
      have hstep : G.stepState st = some (T', k', 1 - t_out) :=
        G.stepState_eq_some_iff.mpr ⟨hv, hav, k_out, hkne, hdec,
          by simpa [sub_sub_cancel] using hval, hnb, hv'⟩
      exact ⟨(T', k', 1 - t_out), by simp [iterState, hst, hstep], hv'⟩
  choose state hstate_eq hstate_val using hall
  refine ⟨state, ?_, ?_, hstate_val, fun n ↦ ?_⟩
  · have h0 := hstate_eq 0
    simp only [iterState, Option.some.injEq] at h0
    rw [← h0]
  · have h0 := hstate_eq 0
    simp only [iterState, Option.some.injEq] at h0
    rw [← h0]; exact ht₀_oo
  · have hn1 := hstate_eq (n + 1)
    simp only [iterState, hstate_eq n, Option.bind_some] at hn1
    exact hn1

end GridFoliation

end GridFoliationTrace

section ChordDisjointness

/-- Any two chords of `G` inside the same triangle `T` at distinct levels `c₁ ≠ c₂` are
disjoint on the closed interval `[0, 1]`. -/
lemma grid_chords_disjoint {N : ℕ} (G : GridFoliation N) (T : GridTri N)
    {kin₁ kout₁ kin₂ kout₂ : Fin 3} {sin₁ sout₁ sin₂ sout₂ : ℝ}
    (hsin₁ : sin₁ ∈ Set.Ioo (0 : ℝ) 1) (hsout₁ : sout₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hsin₂ : sin₂ ∈ Set.Ioo (0 : ℝ) 1) (hsout₂ : sout₂ ∈ Set.Ioo (0 : ℝ) 1)
    (hinc₁ : G.val T kin₁ 0 < G.val T kin₁ 1)
    (hdec₁ : G.val T kout₁ 1 < G.val T kout₁ 0)
    (hinc₂ : G.val T kin₂ 0 < G.val T kin₂ 1)
    (hdec₂ : G.val T kout₂ 1 < G.val T kout₂ 0)
    (heq₁ : G.val T kin₁ sin₁ = G.val T kout₁ sout₁)
    (heq₂ : G.val T kin₂ sin₂ = G.val T kout₂ sout₂)
    (hne : G.val T kin₁ sin₁ ≠ G.val T kin₂ sin₂) {r₁ r₂ : ℝ}
    (hr₁ : r₁ ∈ Set.Icc (0 : ℝ) 1) (hr₂ : r₂ ∈ Set.Icc (0 : ℝ) 1) :
    seg (triEdgeSeg T kin₁ sin₁) (triEdgeSeg T kout₁ sout₁) r₁ ≠
      seg (triEdgeSeg T kin₂ sin₂) (triEdgeSeg T kout₂ sout₂) r₂ := by
  suffices hlt_case : ∀ (kA₁ kB₁ kA₂ kB₂ : Fin 3) (sA₁ sB₁ sA₂ sB₂ : ℝ),
      sA₁ ∈ Set.Ioo (0 : ℝ) 1 → sB₁ ∈ Set.Ioo (0 : ℝ) 1 →
      sA₂ ∈ Set.Ioo (0 : ℝ) 1 → sB₂ ∈ Set.Ioo (0 : ℝ) 1 →
      G.val T kA₁ 0 < G.val T kA₁ 1 → G.val T kB₁ 1 < G.val T kB₁ 0 →
      G.val T kA₂ 0 < G.val T kA₂ 1 → G.val T kB₂ 1 < G.val T kB₂ 0 →
      G.val T kA₁ sA₁ = G.val T kB₁ sB₁ → G.val T kA₂ sA₂ = G.val T kB₂ sB₂ →
      G.val T kA₁ sA₁ < G.val T kA₂ sA₂ →
      ∀ rA rB : ℝ, rA ∈ Set.Icc (0 : ℝ) 1 → rB ∈ Set.Icc (0 : ℝ) 1 →
      seg (triEdgeSeg T kA₁ sA₁) (triEdgeSeg T kB₁ sB₁) rA ≠
        seg (triEdgeSeg T kA₂ sA₂) (triEdgeSeg T kB₂ sB₂) rB by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hlt_case kin₁ kout₁ kin₂ kout₂ sin₁ sout₁ sin₂ sout₂ hsin₁ hsout₁
        hsin₂ hsout₂ hinc₁ hdec₁ hinc₂ hdec₂ heq₁ heq₂ hlt r₁ r₂ hr₁ hr₂
    · exact (hlt_case kin₂ kout₂ kin₁ kout₁ sin₂ sout₂ sin₁ sout₁ hsin₂ hsout₂
        hsin₁ hsout₁ hinc₂ hdec₂ hinc₁ hdec₁ heq₂ heq₁ hgt r₂ r₁
        hr₂ hr₁).symm
  intro kA₁ kB₁ kA₂ kB₂ sA₁ sB₁ sA₂ sB₂ hsA₁ hsB₁ hsA₂ hsB₂
    hincA₁ hdecB₁ hincA₂ hdecB₂ hval₁ hval₂ hlt rA rB hrA hrB
  have hvc : ∀ j : Fin 3, G.val T j 1 = G.val T (j + 1) 0 := G.vert_compat T
  have hparam_lt : ∀ (k : Fin 3) (s₁ s₂ : ℝ),
      s₁ ∈ Set.Ioo (0 : ℝ) 1 → s₂ ∈ Set.Ioo (0 : ℝ) 1 →
      G.val T k 0 < G.val T k 1 → G.val T k s₁ < G.val T k s₂ → s₁ < s₂ := by
    intro k s₁ s₂ h1 h2 hinc hlt'
    have hm := G.strictMonoOn_of_lt hinc
    by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with rfl | hgt'
    · exact lt_irrefl _ hlt'
    · exact lt_asymm hlt' (hm (Set.Ioo_subset_Icc_self h2) (Set.Ioo_subset_Icc_self h1) hgt')
  have hparam_gt : ∀ (k : Fin 3) (s₁ s₂ : ℝ),
      s₁ ∈ Set.Ioo (0 : ℝ) 1 → s₂ ∈ Set.Ioo (0 : ℝ) 1 →
      G.val T k 1 < G.val T k 0 → G.val T k s₁ < G.val T k s₂ → 1 - s₁ < 1 - s₂ := by
    intro k s₁ s₂ h1 h2 hdec hlt'
    have ha := G.strictAntiOn_of_gt hdec
    by_contra hge; push Not at hge
    have hle : s₁ ≤ s₂ := by linarith
    rcases eq_or_lt_of_le hle with rfl | hgt'
    · exact lt_irrefl _ hlt'
    · exact lt_asymm hlt' (ha (Set.Ioo_subset_Icc_self h1) (Set.Ioo_subset_Icc_self h2) hgt')
  have hA₁_lo : G.val T kA₁ 0 < G.val T kA₁ sA₁ :=
    (G.strictMonoOn_of_lt hincA₁)
      ⟨le_rfl, zero_le_one⟩ (Set.Ioo_subset_Icc_self hsA₁) hsA₁.1
  have hA₁_hi : G.val T kA₁ sA₁ < G.val T (kA₁ + 1) 0 := by
    rw [← hvc kA₁]
    exact (G.strictMonoOn_of_lt hincA₁)
      (Set.Ioo_subset_Icc_self hsA₁) ⟨zero_le_one, le_rfl⟩ hsA₁.2
  have hB₁_lo : G.val T (kB₁ + 1) 0 < G.val T kA₁ sA₁ := by
    rw [← hvc kB₁, hval₁]
    exact (G.strictAntiOn_of_gt hdecB₁)
      (Set.Ioo_subset_Icc_self hsB₁) ⟨zero_le_one, le_rfl⟩ hsB₁.2
  have hB₁_hi : G.val T kA₁ sA₁ < G.val T kB₁ 0 := by
    rw [hval₁]
    exact (G.strictAntiOn_of_gt hdecB₁)
      ⟨le_rfl, zero_le_one⟩ (Set.Ioo_subset_Icc_self hsB₁) hsB₁.1
  have hA₂_lo : G.val T kA₂ 0 < G.val T kA₂ sA₂ :=
    (G.strictMonoOn_of_lt hincA₂)
      ⟨le_rfl, zero_le_one⟩ (Set.Ioo_subset_Icc_self hsA₂) hsA₂.1
  have hA₂_hi : G.val T kA₂ sA₂ < G.val T (kA₂ + 1) 0 := by
    rw [← hvc kA₂]
    exact (G.strictMonoOn_of_lt hincA₂)
      (Set.Ioo_subset_Icc_self hsA₂) ⟨zero_le_one, le_rfl⟩ hsA₂.2
  have hB₂_lo : G.val T (kB₂ + 1) 0 < G.val T kA₂ sA₂ := by
    rw [← hvc kB₂, hval₂]
    exact (G.strictAntiOn_of_gt hdecB₂)
      (Set.Ioo_subset_Icc_self hsB₂) ⟨zero_le_one, le_rfl⟩ hsB₂.2
  have hB₂_hi : G.val T kA₂ sA₂ < G.val T kB₂ 0 := by
    rw [hval₂]
    exact (G.strictAntiOn_of_gt hdecB₂)
      ⟨le_rfl, zero_le_one⟩ (Set.Ioo_subset_Icc_self hsB₂) hsB₂.1
  have hcase_same_A : kA₁ = kA₂ →
      seg (triEdgeSeg T kA₁ sA₁) (triEdgeSeg T kB₁ sB₁) rA ≠
        seg (triEdgeSeg T kA₂ sA₂) (triEdgeSeg T kB₂ sB₂) rB := by
    rintro rfl
    have hsa : sA₁ < sA₂ := hparam_lt kA₁ sA₁ sA₂ hsA₁ hsA₂ hincA₁ hlt
    by_cases hB : kB₁ = kB₂
    · subst hB
      have hsb : 1 - sB₁ < 1 - sB₂ :=
        hparam_gt kB₁ sB₁ sB₂ hsB₁ hsB₂ hdecB₁
          (by rw [← hval₁, ← hval₂]; exact hlt)
      have hneAB : kA₁ ≠ kB₁ := fun h ↦ by subst h; linarith
      have hsB₁' : 0 < 1 - sB₁ := by linarith [hsB₁.2]
      have hsB₂' : 1 - sB₂ < 1 := by linarith [hsB₂.1]
      induction kA₁ using fin3_cases <;> induction kB₁ using fin3_cases
      all_goals simp only [triEdgeSeg_def, fin3_0_add_1, fin3_1_add_1, fin3_2_add_1]
      · exact (hneAB rfl).elim
      · have hdet := triVert_det2_ne_zero T 0 2 1 (by decide) (by decide) (by decide)
        simpa only [seg_symm (triVertC T 2) (triVertC T 1)]
          using chord_disj_upper hdet hsA₂.2 hsB₂' hsa hsb hrA hrB
      · have hdet := triVert_det2_ne_zero T 0 2 1 (by decide) (by decide) (by decide)
        simpa only [seg_symm (triVertC T 0) (triVertC T 2)]
          using chord_disj_lower hdet hsA₁.1 hsB₁' hsa hsb hrA hrB
      · have hdet := triVert_det2_ne_zero T 1 0 2 (by decide) (by decide) (by decide)
        simpa only [seg_symm (triVertC T 1) (triVertC T 0)]
          using chord_disj_lower hdet hsA₁.1 hsB₁' hsa hsb hrA hrB
      · exact (hneAB rfl).elim
      · have hdet := triVert_det2_ne_zero T 1 0 2 (by decide) (by decide) (by decide)
        simpa only [seg_symm (triVertC T 0) (triVertC T 2)]
          using chord_disj_upper hdet hsA₂.2 hsB₂' hsa hsb hrA hrB
      · have hdet := triVert_det2_ne_zero T 2 1 0 (by decide) (by decide) (by decide)
        simpa only [seg_symm (triVertC T 1) (triVertC T 0)]
          using chord_disj_upper hdet hsA₂.2 hsB₂' hsa hsb hrA hrB
      · have hdet := triVert_det2_ne_zero T 2 1 0 (by decide) (by decide) (by decide)
        simpa only [seg_symm (triVertC T 2) (triVertC T 1)]
          using chord_disj_lower hdet hsA₁.1 hsB₁' hsa hsb hrA hrB
      · exact (hneAB rfl).elim
    · have hneAB₁ : kA₁ ≠ kB₁ := fun h ↦ by subst h; linarith
      have hneAB₂ : kA₁ ≠ kB₂ := fun h ↦ by subst h; linarith
      have hsB₁' : 1 - sB₁ ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨by linarith [hsB₁.2], by linarith [hsB₁.1]⟩
      have hsB₂' : 1 - sB₂ ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨by linarith [hsB₂.2], by linarith [hsB₂.1]⟩
      induction kA₁ using fin3_cases <;> induction kB₁ using fin3_cases <;>
        induction kB₂ using fin3_cases
      all_goals first
        | exact (hneAB₁ rfl).elim
        | exact (hneAB₂ rfl).elim
        | exact (hB rfl).elim
        | (exfalso
           simp only [fin3_0_add_1, fin3_1_add_1, fin3_2_add_1]
             at hB₁_lo hB₁_hi hB₂_lo hB₂_hi
           linarith)
        | (have hdet := triVert_det2_ne_zero T 0 2 1 (by decide) (by decide) (by decide)
           simpa only [triEdgeSeg_def, fin3_0_add_1, fin3_1_add_1, fin3_2_add_1,
             seg_symm (triVertC T 0) (triVertC T 2),
             seg_symm (triVertC T 2) (triVertC T 1)]
             using chord_disj_split hdet hsA₁ hsB₁' hsA₂ hsB₂' hsa hrA hrB)
        | (have hdet := triVert_det2_ne_zero T 1 0 2 (by decide) (by decide) (by decide)
           simpa only [triEdgeSeg_def, fin3_0_add_1, fin3_1_add_1, fin3_2_add_1,
             seg_symm (triVertC T 1) (triVertC T 0),
             seg_symm (triVertC T 0) (triVertC T 2)]
             using chord_disj_split hdet hsA₁ hsB₁' hsA₂ hsB₂' hsa hrA hrB)
        | (have hdet := triVert_det2_ne_zero T 2 1 0 (by decide) (by decide) (by decide)
           simpa only [triEdgeSeg_def, fin3_0_add_1, fin3_1_add_1, fin3_2_add_1,
             seg_symm (triVertC T 2) (triVertC T 1),
             seg_symm (triVertC T 1) (triVertC T 0)]
             using chord_disj_split hdet hsA₁ hsB₁' hsA₂ hsB₂' hsa hrA hrB)
  have hcase_same_B : kB₁ = kB₂ →
      seg (triEdgeSeg T kA₁ sA₁) (triEdgeSeg T kB₁ sB₁) rA ≠
        seg (triEdgeSeg T kA₂ sA₂) (triEdgeSeg T kB₂ sB₂) rB := by
    rintro rfl
    by_cases hA : kA₁ = kA₂
    · exact hcase_same_A hA
    · have hsb : 1 - sB₁ < 1 - sB₂ :=
        hparam_gt kB₁ sB₁ sB₂ hsB₁ hsB₂ hdecB₁
          (by rw [← hval₁, ← hval₂]; exact hlt)
      have hneAB₁ : kA₁ ≠ kB₁ := fun h ↦ by subst h; linarith
      have hneAB₂ : kA₂ ≠ kB₁ := fun h ↦ by subst h; linarith
      rw [seg_symm (triEdgeSeg T kB₁ sB₁) (triEdgeSeg T kA₁ sA₁),
        seg_symm (triEdgeSeg T kB₁ sB₂) (triEdgeSeg T kA₂ sA₂)]
      have hrA' : 1 - rA ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hrA.2], by linarith [hrA.1]⟩
      have hrB' : 1 - rB ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hrB.2], by linarith [hrB.1]⟩
      have hsB₁' : 1 - sB₁ ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨by linarith [hsB₁.2], by linarith [hsB₁.1]⟩
      have hsB₂' : 1 - sB₂ ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨by linarith [hsB₂.2], by linarith [hsB₂.1]⟩
      induction kB₁ using fin3_cases <;> induction kA₁ using fin3_cases <;>
        induction kA₂ using fin3_cases
      all_goals first
        | exact (hneAB₁ rfl).elim
        | exact (hneAB₂ rfl).elim
        | exact (hA rfl).elim
        | (exfalso
           simp only [fin3_0_add_1, fin3_1_add_1, fin3_2_add_1]
             at hA₁_lo hA₁_hi hA₂_lo hA₂_hi
           linarith)
        | (have hdet := triVert_det2_ne_zero T 1 2 0 (by decide) (by decide) (by decide)
           simpa only [triEdgeSeg_def, fin3_0_add_1, fin3_1_add_1, fin3_2_add_1,
             seg_symm (triVertC T 1) (triVertC T 0)]
             using chord_disj_split hdet hsB₁' hsA₁ hsB₂' hsA₂ hsb hrA' hrB')
        | (have hdet := triVert_det2_ne_zero T 2 0 1 (by decide) (by decide) (by decide)
           simpa only [triEdgeSeg_def, fin3_0_add_1, fin3_1_add_1, fin3_2_add_1,
             seg_symm (triVertC T 2) (triVertC T 1)]
             using chord_disj_split hdet hsB₁' hsA₁ hsB₂' hsA₂ hsb hrA' hrB')
        | (have hdet := triVert_det2_ne_zero T 0 1 2 (by decide) (by decide) (by decide)
           simpa only [triEdgeSeg_def, fin3_0_add_1, fin3_1_add_1, fin3_2_add_1,
             seg_symm (triVertC T 0) (triVertC T 2)]
             using chord_disj_split hdet hsB₁' hsA₁ hsB₂' hsA₂ hsb hrA' hrB')
  by_cases hA : kA₁ = kA₂
  · exact hcase_same_A hA
  · by_cases hB : kB₁ = kB₂
    · exact hcase_same_B hB
    · exfalso
      have hne1 : kA₁ ≠ kB₁ := fun h ↦ by subst h; linarith
      have hne2 : kA₂ ≠ kB₂ := fun h ↦ by subst h; linarith
      induction kA₁ using fin3_cases <;> induction kA₂ using fin3_cases <;>
        induction kB₁ using fin3_cases <;> induction kB₂ using fin3_cases
      all_goals first
        | exact (hA rfl).elim
        | exact (hB rfl).elim
        | exact (hne1 rfl).elim
        | exact (hne2 rfl).elim
        | (simp only [fin3_0_add_1, fin3_1_add_1, fin3_2_add_1] at *
           linarith)

end ChordDisjointness

/-! ### 4. Main theorem: existence of a limit holonomy cycle -/

section LimitHolonomyCycle

/-- **Foliated Grid Limit Holonomy Cycle Theorem**: Every foliated `N × N` grid (`N ≥ 1`) admits
a fixed cycle of `L ≥ 1` triangles `(T i, k_in i, k_out i)` with limit parameters
`t_lim : Fin (L + 1) → [0, 1]` satisfying `t_lim 0 = t_lim L`, and an approximating sequence
`t_seq j : Fin (L + 1) → (0, 1)` converging to `t_lim` with `t_seq j 0 ≠ t_seq j L` and exact
level matching across every triangle in the cycle. -/
theorem GridFoliation.exists_limit_holonomy_cycle {N : ℕ} (hN : 1 ≤ N)
    (G : GridFoliation N) :
    ∃ (L : ℕ) (_ : 1 ≤ L)
      (T : Fin L → GridTri N) (k_in k_out : Fin L → Fin 3)
      (t_lim : Fin (L + 1) → ℝ) (t_seq : ℕ → Fin (L + 1) → ℝ),
      (∀ i : Fin L, k_in i ≠ k_out i) ∧
      (∀ i : Fin L,
        triNeighbor (T i) (k_out i) =
          some (T ⟨(i.1 + 1) % L, Nat.mod_lt _ (by omega)⟩,
                k_in ⟨(i.1 + 1) % L, Nat.mod_lt _ (by omega)⟩)) ∧
      (∀ i : Fin (L + 1), t_lim i ∈ Set.Icc (0 : ℝ) 1) ∧
      t_lim 0 = t_lim ⟨L, Nat.lt_succ_self L⟩ ∧
      (∀ j : ℕ, ∀ i : Fin (L + 1), t_seq j i ∈ Set.Ioo (0 : ℝ) 1) ∧
      (∀ j : ℕ, t_seq j 0 ≠ t_seq j ⟨L, Nat.lt_succ_self L⟩) ∧
      (∀ i : Fin (L + 1),
        Filter.Tendsto (fun j ↦ t_seq j i) Filter.atTop (nhds (t_lim i))) ∧
      (∀ j : ℕ, ∀ i : Fin L,
        G.val (T i) (k_in i) (t_seq j ⟨i.1, by omega⟩) =
          G.val (T i) (k_out i) (1 - t_seq j ⟨i.1 + 1, by omega⟩)) ∧
      (∀ i : Fin L,
        G.val (T i) (k_in i) (t_lim ⟨i.1, by omega⟩) =
          G.val (T i) (k_out i) (1 - t_lim ⟨i.1 + 1, by omega⟩)) := by
  -- Step 1: Build the infinite vertex-avoiding level trace.
  obtain ⟨state, hst0, _, hst_val, hst_step⟩ := G.exists_vertex_avoiding_trace hN
  have hstep_data : ∀ n : ℕ, ∃ k_out : Fin 3,
      k_out ≠ (state n).2.1 ∧
      G.val (state n).1 k_out 1 < G.val (state n).1 k_out 0 ∧
      G.val (state n).1 k_out (1 - (state (n + 1)).2.2) =
        G.val (state n).1 (state n).2.1 (state n).2.2 ∧
      triNeighbor (state n).1 k_out = some ((state (n + 1)).1, (state (n + 1)).2.1) := fun n ↦ by
    obtain ⟨_, _, k_out, hne, hdec, hval, hnb, _⟩ := G.stepState_eq_some_iff.mp (hst_step n)
    exact ⟨k_out, hne, hdec, hval, hnb⟩
  choose kout hkout_ne hkout_dec hkout_val hkout_nb using hstep_data
  -- Step 2: `state` is globally injective (boundary start + backward determinism).
  have hst0_bdy : triNeighbor (state 0).1 (state 0).2.1 = none := by
    rw [hst0]; exact triNeighbor_origin_false_zero hN
  have hst_succ_int : ∀ n : ℕ, triNeighbor (state (n + 1)).1 (state (n + 1)).2.1 ≠ none := by
    intro n
    rw [triNeighbor_symm (hkout_nb n)]
    exact Option.some_ne_none _
  have hst_inj : Function.Injective state := by
    intro n₁ n₂ heq
    induction n₁ generalizing n₂ with
    | zero =>
      cases n₂ with
      | zero => rfl
      | succ m => exact (hst_succ_int m (heq ▸ hst0_bdy)).elim
    | succ m₁ ih =>
      cases n₂ with
      | zero => exact (hst_succ_int m₁ (heq.symm ▸ hst0_bdy)).elim
      | succ m₂ =>
        congr 1
        exact ih (G.stepState_injective (hst_step m₁) (heq ▸ hst_step m₂))
  -- Step 3: Define the planar polygonal ray `P`.
  let P : ℕ → ℂ := fun n ↦ triEdgeSeg (state n).1 (state n).2.1 (state n).2.2
  have hP_succ : ∀ n : ℕ,
      P (n + 1) = triEdgeSeg (state n).1 (kout n) (1 - (state (n + 1)).2.2) := by
    intro n
    have h := triNeighbor_edgeSeg (hkout_nb n) (1 - (state (n + 1)).2.2)
    simpa only [sub_sub_cancel] using h
  -- Each open segment `(n, n + 1)` lies strictly inside `inTriInt (state n).1`.
  have hray_inTriInt : ∀ (n : ℕ) (r : ℝ), r ∈ Set.Ioo (0 : ℝ) 1 →
      inTriInt (state n).1 (polyRay P ((n : ℝ) + r)) := by
    intro n r hr
    have h1 : (n : ℝ) ≤ (n : ℝ) + r := by linarith [hr.1]
    have h2 : (n : ℝ) + r ≤ (n : ℝ) + 1 := by linarith [hr.2]
    rw [polyRay_eq_seg (P := P) h1 h2]
    have hsub : (n : ℝ) + r - (n : ℝ) = r := by ring
    rw [hsub, hP_succ n]
    exact seg_inTriInt_of_distinct_edges (state n).1 (hkout_ne n).symm (hst_val n).1
      ⟨by linarith [(hst_val (n + 1)).1.2], by linarith [(hst_val (n + 1)).1.1]⟩ hr
  -- Step 4: Global injectivity of `polyRay P` on `[0, ∞)`.
  have hP_inj : Function.Injective P := by
    intro n₁ n₂ heq
    by_contra hne
    have hpair_ne : ((state n₁).1, (state n₁).2.1) ≠ ((state n₂).1, (state n₂).2.1) := by
      intro hpair
      simp only [Prod.mk.injEq] at hpair
      obtain ⟨hT, hk⟩ := hpair
      have hseg_eq : triEdgeSeg (state n₁).1 (state n₁).2.1 (state n₁).2.2 =
          triEdgeSeg (state n₁).1 (state n₁).2.1 (state n₂).2.2 := by
        simpa [P, hT, hk] using heq
      have ht_eq := seg_injective (triVertC_ne_succ (state n₁).1 (state n₁).2.1) hseg_eq
      have hst_eq : state n₁ = state n₂ := Prod.ext hT (Prod.ext hk ht_eq)
      exact hne (hst_inj hst_eq)
    have hnb_ne : triNeighbor (state n₁).1 (state n₁).2.1 ≠
        some ((state n₂).1, (state n₂).2.1) := by
      intro hnb
      have h1 := (hst_val n₁).2
      have h2 := (hst_val n₂).2
      exact lt_asymm h2 ((G.shared_compat _ _ _ _ hnb).mp h1)
    exact Set.disjoint_left.mp (triEdge_open_disjoint hpair_ne hnb_ne)
      ⟨(state n₁).2.2, (hst_val n₁).1, rfl⟩
      ⟨(state n₂).2.2, (hst_val n₂).1, heq.symm⟩
  have hray_inj : Set.InjOn (polyRay P) (Set.Ici (0 : ℝ)) := by
    intro t₁ ht₁ t₂ ht₂ heq
    set n₁ : ℕ := ⌊t₁⌋₊
    set n₂ : ℕ := ⌊t₂⌋₊
    have hn₁_le : (n₁ : ℝ) ≤ t₁ := Nat.floor_le ht₁
    have hn₁_lt : t₁ < (n₁ : ℝ) + 1 := Nat.lt_floor_add_one t₁
    have hn₂_le : (n₂ : ℝ) ≤ t₂ := Nat.floor_le ht₂
    have hn₂_lt : t₂ < (n₂ : ℝ) + 1 := Nat.lt_floor_add_one t₂
    rcases eq_or_lt_of_le hn₁_le with h1 | h1 <;> rcases eq_or_lt_of_le hn₂_le with h2 | h2
    · rw [← h1, ← h2, polyRay_nat, polyRay_nat] at heq
      rw [← h1, ← h2, hP_inj heq]
    · exfalso
      have hmem2 : inTriInt (state n₂).1 (polyRay P t₂) := by
        have ht2_eq : t₂ = (n₂ : ℝ) + (t₂ - (n₂ : ℝ)) := by ring
        rw [ht2_eq]
        exact hray_inTriInt n₂ (t₂ - (n₂ : ℝ)) ⟨by linarith, by linarith⟩
      rw [← heq, ← h1, polyRay_nat] at hmem2
      exact not_inTriInt_of_mem_edge (state n₂).1 (state n₁).1 (state n₁).2.1
        (state n₁).2.2 hmem2
    · exfalso
      have hmem1 : inTriInt (state n₁).1 (polyRay P t₁) := by
        have ht1_eq : t₁ = (n₁ : ℝ) + (t₁ - (n₁ : ℝ)) := by ring
        rw [ht1_eq]
        exact hray_inTriInt n₁ (t₁ - (n₁ : ℝ)) ⟨by linarith, by linarith⟩
      rw [heq, ← h2, polyRay_nat] at hmem1
      exact not_inTriInt_of_mem_edge (state n₁).1 (state n₂).1 (state n₂).2.1
        (state n₂).2.2 hmem1
    · have hmem1 : inTriInt (state n₁).1 (polyRay P t₁) := by
        have ht1_eq : t₁ = (n₁ : ℝ) + (t₁ - (n₁ : ℝ)) := by ring
        rw [ht1_eq]; exact hray_inTriInt n₁ (t₁ - (n₁ : ℝ)) ⟨by linarith, by linarith⟩
      have hmem2 : inTriInt (state n₂).1 (polyRay P t₂) := by
        have ht2_eq : t₂ = (n₂ : ℝ) + (t₂ - (n₂ : ℝ)) := by ring
        rw [ht2_eq]; exact hray_inTriInt n₂ (t₂ - (n₂ : ℝ)) ⟨by linarith, by linarith⟩
      have hT_eq : (state n₁).1 = (state n₂).1 := inTriInt_unique hmem1 (heq ▸ hmem2)
      by_cases hn_eq : n₁ = n₂
      · rw [polyRay_eq_seg (P := P) hn₁_le hn₁_lt.le,
          polyRay_eq_seg (P := P) hn₂_le hn₂_lt.le] at heq
        rw [hn_eq] at heq
        have hne_end : P n₂ ≠ P (n₂ + 1) :=
          fun h ↦ Nat.ne_of_lt (Nat.lt_succ_self n₂) (hP_inj h)
        linarith [seg_injective hne_end heq]
      · exfalso
        have hval_ne : G.val (state n₁).1 (state n₁).2.1 (state n₁).2.2 ≠
            G.val (state n₁).1 (state n₂).2.1 (state n₂).2.2 := by
          intro hveq
          have hv₂' : G.ValidEntry ((state n₁).1, (state n₂).2.1, (state n₂).2.2) := by
            rw [hT_eq]; exact hst_val n₂
          obtain ⟨hk_eq, ht_eq⟩ := G.unique_inc_edge_of_val (hst_val n₁) hv₂' hveq
          have hst_eq : state n₁ = state n₂ := Prod.ext hT_eq (Prod.ext hk_eq ht_eq)
          exact hn_eq (hst_inj hst_eq)
        rw [polyRay_eq_seg (P := P) hn₁_le hn₁_lt.le,
          polyRay_eq_seg (P := P) hn₂_le hn₂_lt.le,
          hP_succ n₁, hP_succ n₂] at heq
        have hdisj := grid_chords_disjoint G (state n₁).1
          (kin₁ := (state n₁).2.1) (kout₁ := kout n₁)
          (kin₂ := (state n₂).2.1) (kout₂ := kout n₂)
          (sin₁ := (state n₁).2.2) (sout₁ := 1 - (state (n₁ + 1)).2.2)
          (sin₂ := (state n₂).2.2) (sout₂ := 1 - (state (n₂ + 1)).2.2)
          (hst_val n₁).1
          ⟨by linarith [(hst_val (n₁ + 1)).1.2], by linarith [(hst_val (n₁ + 1)).1.1]⟩
          (hst_val n₂).1
          ⟨by linarith [(hst_val (n₂ + 1)).1.2], by linarith [(hst_val (n₂ + 1)).1.1]⟩
          (hst_val n₁).2 (hkout_dec n₁)
          (hT_eq ▸ (hst_val n₂).2) (hT_eq ▸ hkout_dec n₂)
          (hkout_val n₁).symm (hT_eq ▸ (hkout_val n₂).symm) hval_ne
          (r₁ := t₁ - (n₁ : ℝ)) (r₂ := t₂ - (n₂ : ℝ))
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
        exact hdisj (by simpa [P, hT_eq] using heq)
  -- Step 5: Every positively oriented interior edge satisfies `CrossingEdge P`.
  have hcross : ∀ (T : GridTri N) (k : Fin 3),
      triNeighbor T k ≠ none → G.val T k 0 < G.val T k 1 →
      CrossingEdge P (triVertC T k) (triVertC T (k + 1)) := by
    intro T k hnb_ne hinc
    refine ⟨triVertC_ne_succ T k, ?_, ?_⟩
    · intro t ht hmem
      set n : ℕ := ⌊t⌋₊
      have hn_le : (n : ℝ) ≤ t := Nat.floor_le ht
      have hn_lt : t < (n : ℝ) + 1 := Nat.lt_floor_add_one t
      rcases eq_or_lt_of_le hn_le with hnt | hnt
      · have hPmem : P n ∈ triEdgeSeg T k '' Set.Icc (0 : ℝ) 1 := by
          simpa only [← hnt, polyRay_nat, Set.mem_image, triEdgeSeg_def] using hmem
        -- Show `((state n).1, (state n).2.1) = (T, k)` so `n ≥ 1` and `q ∈ Ioo 0 1`.
        obtain ⟨q, hq, hqeq⟩ := hPmem
        have hq_oo : q ∈ Set.Ioo (0 : ℝ) 1 := by
          refine ⟨lt_of_le_of_ne hq.1 fun h0 ↦ ?_, lt_of_le_of_ne hq.2 fun h1 ↦ ?_⟩
          · subst h0
            rw [triEdgeSeg_zero] at hqeq
            exact triEdgeSeg_ne_gridPtC (state n).1 (state n).2.1 (hst_val n).1
              (triVert T k) hqeq.symm
          · subst h1
            rw [triEdgeSeg_one] at hqeq
            exact triEdgeSeg_ne_gridPtC (state n).1 (state n).2.1 (hst_val n).1
              (triVert T (k + 1)) hqeq.symm
        have hpair_eq : ((state n).1, (state n).2.1) = (T, k) := by
          by_contra hne
          have hnb' : triNeighbor (state n).1 (state n).2.1 ≠ some (T, k) := fun hnb ↦
            lt_asymm hinc ((G.shared_compat _ _ _ _ hnb).mp (hst_val n).2)
          exact Set.disjoint_left.mp (triEdge_open_disjoint hne hnb')
            ⟨(state n).2.2, (hst_val n).1, rfl⟩ ⟨q, hq_oo, hqeq⟩
        have hn_pos : 1 ≤ n := by
          by_contra h0
          have hn0 : n = 0 := by omega
          rw [hn0, Prod.mk.injEq] at hpair_eq
          have h1 : triNeighbor (state 0).1 (state 0).2.1 = triNeighbor T k := by
            rw [hpair_eq.1, hpair_eq.2]
          exact hnb_ne (h1.symm.trans hst0_bdy)
        exact ⟨n, hn_pos, hnt.symm, q, hq_oo, hqeq.symm⟩
      · exfalso
        obtain ⟨q, _, hqeq⟩ := hmem
        have hmem_int : inTriInt (state n).1 (polyRay P t) := by
          have ht_eq : t = (n : ℝ) + (t - (n : ℝ)) := by ring
          rw [ht_eq]; exact hray_inTriInt n (t - (n : ℝ)) ⟨by linarith, by linarith⟩
        rw [← hqeq] at hmem_int
        exact not_inTriInt_of_mem_edge (state n).1 T k q hmem_int
    · -- `det2 < 0` on `P (j - 1) - triVertC T k` and `det2 > 0` on `P (j + 1) - triVertC T k`.
      rintro j hj ⟨s, hs, hPj_eq⟩
      have hPj : P j = seg (triVertC T k) (triVertC T (k + 1)) s := hPj_eq.symm
      have hpair_eq : ((state j).1, (state j).2.1) = (T, k) := by
        by_contra hne
        have hnb' : triNeighbor (state j).1 (state j).2.1 ≠ some (T, k) := fun hnb ↦
          lt_asymm hinc ((G.shared_compat _ _ _ _ hnb).mp (hst_val j).2)
        exact Set.disjoint_left.mp (triEdge_open_disjoint hne hnb')
          ⟨(state j).2.2, (hst_val j).1, rfl⟩ ⟨s, hs, hPj.symm⟩
      simp only [Prod.mk.injEq] at hpair_eq
      obtain ⟨hT_eq, hk_eq⟩ := hpair_eq
      refine ⟨?_, ?_⟩
      · have hj1 : j - 1 + 1 = j := by omega
        have hnb_prev : triNeighbor (state (j - 1)).1 (kout (j - 1)) = some (T, k) := by
          have := hkout_nb (j - 1); rw [hj1, hT_eq, hk_eq] at this; exact this
        -- The midpoint of segment `[P (j - 1), P j]` lies in `inTriInt (state (j - 1)).1`.
        have hmid : inTriInt (state (j - 1)).1 (seg (P (j - 1)) (P j) (1 / 2)) := by
          have hseg := hray_inTriInt (j - 1) (1 / 2) ⟨by norm_num, by norm_num⟩
          have hle1 : ((j - 1 : ℕ) : ℝ) ≤ ((j - 1 : ℕ) : ℝ) + 1 / 2 := by linarith
          have hle2 : ((j - 1 : ℕ) : ℝ) + 1 / 2 ≤ ((j - 1 : ℕ) : ℝ) + 1 := by linarith
          rwa [polyRay_eq_seg (P := P) hle1 hle2, add_sub_cancel_left, hj1] at hseg
        have hpos := det2_triEdge_inTriInt (state (j - 1)).1 (kout (j - 1)) hmid
        obtain ⟨hv1, hv2⟩ := triNeighbor_verts hnb_prev
        have hneg : det2 (triVertC T (k + 1) - triVertC T k)
            (seg (P (j - 1)) (P j) (1 / 2) - triVertC T k) < 0 := by
          have hd_eq : triVertC T (k + 1) - triVertC T k =
              -(triVertC (state (j - 1)).1 (kout (j - 1) + 1) -
                triVertC (state (j - 1)).1 (kout (j - 1))) := by
            simp only [triVertC_def, hv1, hv2]; ring
          have hsub_eq : seg (P (j - 1)) (P j) (1 / 2) - triVertC T k =
              (seg (P (j - 1)) (P j) (1 / 2) - triVertC (state (j - 1)).1 (kout (j - 1))) -
                (triVertC (state (j - 1)).1 (kout (j - 1) + 1) -
                  triVertC (state (j - 1)).1 (kout (j - 1))) := by
            simp only [triVertC_def, hv1]; ring
          have hcalc : det2 (triVertC T (k + 1) - triVertC T k)
              (seg (P (j - 1)) (P j) (1 / 2) - triVertC T k) =
              -det2 (triVertC (state (j - 1)).1 (kout (j - 1) + 1) -
                  triVertC (state (j - 1)).1 (kout (j - 1)))
                (seg (P (j - 1)) (P j) (1 / 2) -
                  triVertC (state (j - 1)).1 (kout (j - 1))) := by
            rw [hd_eq, hsub_eq]
            simp only [det2_def, Complex.neg_re, Complex.neg_im, Complex.sub_re, Complex.sub_im]
            ring
          linarith
        rw [det2_seg_affine, hPj, det2_seg_sub] at hneg
        linarith
      · have hmid : inTriInt T (seg (P j) (P (j + 1)) (1 / 2)) := by
          have hseg := hray_inTriInt j (1 / 2) ⟨by norm_num, by norm_num⟩
          rw [hT_eq] at hseg
          rwa [polyRay_eq_seg (P := P) (by linarith : (j : ℝ) ≤ (j : ℝ) + 1 / 2)
            (by linarith : (j : ℝ) + 1 / 2 ≤ (j : ℝ) + 1), add_sub_cancel_left] at hseg
        have hpos := det2_triEdge_inTriInt T k hmid
        rw [det2_seg_affine, hPj, det2_seg_sub] at hpos
        linarith
  -- Step 6: Pigeonhole on interior edges `((state (n + 1)).1, (state (n + 1)).2.1)`.
  obtain ⟨⟨Tstar, kstar⟩, hinf⟩ := Finite.exists_infinite_fiber
    (fun n : ℕ ↦ ((state (n + 1)).1, (state (n + 1)).2.1))
  let Sstar : Set ℕ := {k : ℕ | 1 ≤ k ∧ ((state k).1, (state k).2.1) = (Tstar, kstar)}
  have hSstar_inf : Sstar.Infinite := by
    have himg : (Nat.succ '' ((fun n : ℕ ↦ ((state (n + 1)).1, (state (n + 1)).2.1)) ⁻¹'
        {(Tstar, kstar)})).Infinite :=
      (Set.infinite_coe_iff.mp hinf).image (Nat.succ_injective.injOn)
    refine himg.mono ?_
    rintro _ ⟨n, hn, rfl⟩
    exact ⟨Nat.succ_pos n, hn⟩
  obtain ⟨n₀, hn₀_pos, hn₀_eq⟩ := hSstar_inf.nonempty
  have hstar_nb : triNeighbor Tstar kstar ≠ none := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n₀ ≠ 0)
    have hT : (state (m + 1)).1 = Tstar := congrArg Prod.fst hn₀_eq
    have hk : (state (m + 1)).2.1 = kstar := congrArg Prod.snd hn₀_eq
    rw [← hT, ← hk]
    exact hst_succ_int m
  have hstar_inc : G.val Tstar kstar 0 < G.val Tstar kstar 1 := by
    have hT : (state n₀).1 = Tstar := congrArg Prod.fst hn₀_eq
    have hk : (state n₀).2.1 = kstar := congrArg Prod.snd hn₀_eq
    rw [← hT, ← hk]
    exact (hst_val n₀).2
  have hc_star : CrossingEdge P (triVertC Tstar kstar) (triVertC Tstar (kstar + 1)) :=
    hcross Tstar kstar hstar_nb hstar_inc
  -- Enumerate `Sstar` in strictly increasing order via `Nat.nth`.
  let m : ℕ → ℕ := Nat.nth (· ∈ Sstar)
  have hm_mono : StrictMono m := Nat.nth_strictMono hSstar_inf
  have hm_mem : ∀ r, m r ∈ Sstar := fun r ↦ Nat.nth_mem_of_infinite hSstar_inf r
  have hm_pos : ∀ r, 1 ≤ m r := fun r ↦ (hm_mem r).1
  have hm_T : ∀ r, (state (m r)).1 = Tstar := fun r ↦ congrArg Prod.fst (hm_mem r).2
  have hm_k : ∀ r, (state (m r)).2.1 = kstar := fun r ↦ congrArg Prod.snd (hm_mem r).2
  let s : ℕ → ℝ := fun r ↦ (state (m r)).2.2
  have hs_oo : ∀ r, s r ∈ Set.Ioo (0 : ℝ) 1 := fun r ↦ (hst_val (m r)).1
  have hPm : ∀ r, P (m r) = seg (triVertC Tstar kstar) (triVertC Tstar (kstar + 1)) (s r) :=
    fun r ↦ by simp only [P, s, triEdgeSeg_def, hm_T r, hm_k r]
  have hhit_iff : ∀ k, P k ∈ seg (triVertC Tstar kstar) (triVertC Tstar (kstar + 1)) ''
      Set.Icc (0 : ℝ) 1 ↔ k ∈ Sstar := by
    intro k
    constructor
    · intro hhit
      obtain ⟨j, hj1, hkj, q, hq_oo, hPj⟩ :=
        hc_star.hits_at_pos_nat (k : ℝ) (Nat.cast_nonneg k) (by simpa [polyRay_nat] using hhit)
      have hjk : j = k := Nat.cast_injective hkj.symm
      subst hjk
      have hpair : ((state j).1, (state j).2.1) = (Tstar, kstar) := by
        by_contra hne
        have hnb' : triNeighbor (state j).1 (state j).2.1 ≠ some (Tstar, kstar) := fun hnb ↦
          lt_asymm hstar_inc ((G.shared_compat _ _ _ _ hnb).mp (hst_val j).2)
        exact Set.disjoint_left.mp (triEdge_open_disjoint hne hnb')
          ⟨(state j).2.2, (hst_val j).1, rfl⟩ ⟨q, hq_oo, hPj.symm⟩
      exact ⟨hj1, hpair⟩
    · intro hk
      have hT : (state k).1 = Tstar := congrArg Prod.fst hk.2
      have hk' : (state k).2.1 = kstar := congrArg Prod.snd hk.2
      exact ⟨(state k).2.2, Set.Ioo_subset_Icc_self (hst_val k).1,
        by simp only [P, triEdgeSeg_def, hT, hk']⟩
  have hconsec : ∀ k, P k ∈ seg (triVertC Tstar kstar) (triVertC Tstar (kstar + 1)) ''
      Set.Icc (0 : ℝ) 1 → ∃ r, m r = k := by
    intro k hk
    have hkS : k ∈ Sstar := (hhit_iff k).mp hk
    exact ⟨Nat.count (· ∈ Sstar) k, Nat.nth_count hkS⟩
  -- Step 7: Monotonicity of `s` along `m r` ⇒ `s r` converges to `s_lim ∈ [0, 1]`.
  have hs_mono_or_anti : StrictMono s ∨ StrictAnti s :=
    (monotone_crossing_and_separation hray_inj hc_star hm_mono hm_pos hs_oo hPm hconsec).1
  have hs_tendsto : ∃ s_lim ∈ Set.Icc (0 : ℝ) 1,
      Filter.Tendsto s Filter.atTop (nhds s_lim) := by
    rcases hs_mono_or_anti with hsm | hsa
    · refine ⟨⨆ r, s r,
        ⟨le_ciSup_of_le ⟨1, fun _ ⟨r, hr⟩ ↦ hr ▸ (hs_oo r).2.le⟩ 0 (hs_oo 0).1.le,
        ciSup_le fun r ↦ (hs_oo r).2.le⟩,
        tendsto_atTop_ciSup hsm.monotone ⟨1, fun _ ⟨r, hr⟩ ↦ hr ▸ (hs_oo r).2.le⟩⟩
    · refine ⟨⨅ r, s r, ⟨le_ciInf fun r ↦ (hs_oo r).1.le,
        ciInf_le_of_le ⟨0, fun _ ⟨r, hr⟩ ↦ hr ▸ (hs_oo r).1.le⟩ 0 (hs_oo 0).2.le⟩,
        tendsto_atTop_ciInf hsa.antitone ⟨0, fun _ ⟨r, hr⟩ ↦ hr ▸ (hs_oo r).1.le⟩⟩
  obtain ⟨s_lim, _, hs_lim⟩ := hs_tendsto
  -- Step 8: Uniform bound on return length `m (r + 1) - m r ≤ Fintype.card (GridTri N × Fin 3)`
  -- via `simple_return_loop`.
  let M_bound : ℕ := Fintype.card (GridTri N × Fin 3)
  have hret_bound : ∀ r, m (r + 1) - m r ≤ M_bound := by
    intro r
    have hlt_r : m r < m (r + 1) := hm_mono (Nat.lt_succ_self r)
    let len : ℕ := m (r + 1) - m r
    have hlen_pos : 1 ≤ len := by omega
    let f_ex : Fin len → GridTri N × Fin 3 := fun i ↦
      ((state (m r + i.1)).1, (state (m r + i.1)).2.1)
    have hf_inj : Function.Injective f_ex := by
      intro i₁ i₂ heq
      by_contra hne
      suffices hlt : ∀ a b : Fin len, a.1 < b.1 → f_ex a = f_ex b → False by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h1 | h2
        · exact hlt i₁ i₂ h1 heq
        · exact hlt i₂ i₁ h2 heq.symm
      intro a b hab heq'
      have hconsec_r : ∀ k, m r < k → k < m (r + 1) →
          P k ∉ seg (triVertC Tstar kstar) (triVertC Tstar (kstar + 1)) ''
            Set.Icc (0 : ℝ) 1 := by
        intro k hk1 hk2 hhit
        obtain ⟨j, rfl⟩ := hconsec k hhit
        have h1 : r < j := hm_mono.lt_iff_lt.mp hk1
        have h2 : j < r + 1 := hm_mono.lt_iff_lt.mp hk2
        omega
      rcases eq_or_lt_of_le (Nat.zero_le a.1) with ha0 | ha_pos
      · -- `a = 0`: `f_ex b = f_ex 0 = (Tstar, kstar)`, contradicting consecutiveness!
        have hb_mem : m r + b.1 ∈ Sstar := by
          refine ⟨by omega, ?_⟩
          have : f_ex b = f_ex a := heq'.symm
          simpa [f_ex, ← ha0, hm_T r, hm_k r] using this
        exact hconsec_r (m r + b.1) (by omega) (by omega) ((hhit_iff _).mpr hb_mem)
      · -- `0 < a < b < len`: two interior crossings of `(Ta, ka)` between `m r` and `m (r + 1)`.
        let Ta := (state (m r + a.1)).1
        let ka := (state (m r + a.1)).2.1
        have ha_nb : triNeighbor Ta ka ≠ none := by
          obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m r + a.1 ≠ 0)
          rw [Nat.succ_eq_add_one] at hq
          have hq' := hst_succ_int q; rw [← hq] at hq'; exact hq'
        have ha_inc : G.val Ta ka 0 < G.val Ta ka 1 := (hst_val (m r + a.1)).2
        have hpair_ne : (Tstar, kstar) ≠ (Ta, ka) := by
          intro hpeq
          have ha_mem : m r + a.1 ∈ Sstar := ⟨by omega, hpeq.symm⟩
          exact hconsec_r (m r + a.1) (by omega) (by omega) ((hhit_iff _).mpr ha_mem)
        have hnb_ne : triNeighbor Tstar kstar ≠ some (Ta, ka) := fun hnb ↦
          lt_asymm ha_inc ((G.shared_compat _ _ _ _ hnb).mp hstar_inc)
        have hdisj := triEdge_open_disjoint hpair_ne hnb_ne
        simp only [f_ex, Prod.mk.injEq] at heq'
        have hTa_b : (state (m r + b.1)).1 = Ta := heq'.1.symm
        have hka_b : (state (m r + b.1)).2.1 = ka := heq'.2.symm
        exact simple_return_loop hray_inj hc_star (hcross Ta ka ha_nb ha_inc) hdisj
          ⟨s r, hs_oo r, (hPm r).symm⟩ ⟨s (r + 1), hs_oo (r + 1), (hPm (r + 1)).symm⟩
          hconsec_r (by omega : m r < m r + a.1) (by omega : m r + a.1 < m r + b.1)
          (by omega : m r + b.1 < m (r + 1))
          ⟨(state (m r + a.1)).2.2, (hst_val (m r + a.1)).1, rfl⟩
          ⟨(state (m r + b.1)).2.2, (hst_val (m r + b.1)).1,
            by simp only [P, triEdgeSeg_def, hTa_b, hka_b]⟩
    simpa [len, M_bound] using Fintype.card_le_of_injective f_ex hf_inj
  -- Step 9: Second pigeonhole on bounded-length excursions `excursion r`.
  let ExcursionType := Σ L : Fin (M_bound + 1), Fin L.1 → (GridTri N × Fin 3 × Fin 3)
  let excursion : ℕ → ExcursionType := fun r ↦
    ⟨⟨m (r + 1) - m r, Nat.lt_succ_of_le (hret_bound r)⟩,
      fun i ↦ ((state (m r + i.1)).1, (state (m r + i.1)).2.1, kout (m r + i.1))⟩
  obtain ⟨⟨⟨L, hL_lt⟩, cyc⟩, hinf_cyc⟩ := Finite.exists_infinite_fiber excursion
  -- Extract a strictly increasing sequence `r_seq : ℕ → ℕ` in the infinite fiber.
  let Rset : Set ℕ := excursion ⁻¹' {⟨⟨L, hL_lt⟩, cyc⟩}
  have hRset_inf : Rset.Infinite := Set.infinite_coe_iff.mp hinf_cyc
  let r_seq : ℕ → ℕ := Nat.nth (· ∈ Rset)
  have hr_mono : StrictMono r_seq := Nat.nth_strictMono hRset_inf
  have hr_mem : ∀ j, excursion (r_seq j) = ⟨⟨L, hL_lt⟩, cyc⟩ :=
    fun j ↦ Nat.nth_mem_of_infinite hRset_inf j
  have hlen_eq : ∀ j, m (r_seq j + 1) - m (r_seq j) = L := fun j ↦ by
    have := congrArg Sigma.fst (hr_mem j)
    exact congrArg Fin.val this
  have hL_pos : 1 ≤ L := by
    have hlt := hm_mono (Nat.lt_add_one (r_seq 0))
    have := hlen_eq 0
    omega
  let T : Fin L → GridTri N := fun i ↦ (cyc i).1
  let k_in : Fin L → Fin 3 := fun i ↦ (cyc i).2.1
  let k_out : Fin L → Fin 3 := fun i ↦ (cyc i).2.2
  have hcyc_eq : ∀ j (i : Fin L),
      (state (m (r_seq j) + i.1)).1 = T i ∧
      (state (m (r_seq j) + i.1)).2.1 = k_in i ∧
      kout (m (r_seq j) + i.1) = k_out i := by
    intro j i
    have h := hr_mem j
    have hlen := hlen_eq j
    have hfun : ∀ (L₁ L₂ : Fin (M_bound + 1))
        (f₁ : Fin L₁.1 → GridTri N × Fin 3 × Fin 3)
        (f₂ : Fin L₂.1 → GridTri N × Fin 3 × Fin 3),
        (⟨L₁, f₁⟩ : ExcursionType) = ⟨L₂, f₂⟩ →
        ∀ (idx : ℕ) (h1 : idx < L₁.1) (h2 : idx < L₂.1),
          f₁ ⟨idx, h1⟩ = f₂ ⟨idx, h2⟩ := by
      rintro L₁ _ f₁ f₂ heq idx h1 h2
      cases heq
      rfl
    have hi1 : i.1 < (⟨m (r_seq j + 1) - m (r_seq j),
        Nat.lt_succ_of_le (hret_bound (r_seq j))⟩ : Fin (M_bound + 1)).1 := by
      dsimp; omega
    have heq := hfun _ _ _ _ h i.1 hi1 i.2
    exact ⟨congrArg Prod.fst heq, congrArg (fun p ↦ p.2.1) heq,
      congrArg (fun p ↦ p.2.2) heq⟩
  have hT0 : T ⟨0, hL_pos⟩ = Tstar := by
    have h := (hcyc_eq 0 ⟨0, hL_pos⟩).1
    simpa [hm_T] using h.symm
  have hk0 : k_in ⟨0, hL_pos⟩ = kstar := by
    have h := (hcyc_eq 0 ⟨0, hL_pos⟩).2.1
    simpa [hm_k] using h.symm
  -- Step 10: Bolzano–Weierstrass on `t_raw j : Fin (L + 1) → [0, 1]`.
  let t_raw : ℕ → Fin (L + 1) → ℝ := fun j i ↦ (state (m (r_seq j) + i.1)).2.2
  have ht_raw_Icc : ∀ j,
      t_raw j ∈ Set.pi Set.univ (fun _ : Fin (L + 1) ↦ Set.Icc (0 : ℝ) 1) :=
    fun j i _ ↦ Set.Ioo_subset_Icc_self (hst_val (m (r_seq j) + i.1)).1
  have hcomp : IsCompact (Set.pi Set.univ (fun _ : Fin (L + 1) ↦ Set.Icc (0 : ℝ) 1)) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  obtain ⟨t_lim, ht_lim_mem, φ, hφ_mono, ht_conv⟩ := hcomp.tendsto_subseq ht_raw_Icc
  let t_seq : ℕ → Fin (L + 1) → ℝ := fun j ↦ t_raw (φ j)
  have ht_conv_coord : ∀ i : Fin (L + 1),
      Filter.Tendsto (fun j ↦ t_seq j i) Filter.atTop (nhds (t_lim i)) :=
    fun i ↦ (continuous_apply i).continuousAt.tendsto.comp ht_conv
  -- Show `t_lim 0 = s_lim = t_lim L`.
  have hcomp_mono : StrictMono (r_seq ∘ φ) := hr_mono.comp hφ_mono
  have ht_seq_0 : ∀ j, t_seq j 0 = s (r_seq (φ j)) := fun j ↦ by simp [t_seq, t_raw, s]
  have ht_seq_L : ∀ j, t_seq j ⟨L, Nat.lt_succ_self L⟩ = s (r_seq (φ j) + 1) := fun j ↦ by
    have hlen := hlen_eq (φ j)
    have hlt := hm_mono (Nat.lt_add_one (r_seq (φ j)))
    have hsum : m (r_seq (φ j)) + L = m (r_seq (φ j) + 1) := by omega
    simp [t_seq, t_raw, s, hsum]
  have hlim0 : t_lim 0 = s_lim := by
    have ht0 : Filter.Tendsto (fun j ↦ t_seq j 0) Filter.atTop (nhds s_lim) := by
      have heq : (fun j ↦ t_seq j 0) = s ∘ r_seq ∘ φ := funext ht_seq_0
      rw [heq]
      exact hs_lim.comp hcomp_mono.tendsto_atTop
    exact tendsto_nhds_unique (ht_conv_coord 0) ht0
  have hlimL : t_lim ⟨L, Nat.lt_succ_self L⟩ = s_lim := by
    have htL : Filter.Tendsto (fun j ↦ t_seq j ⟨L, Nat.lt_succ_self L⟩)
        Filter.atTop (nhds s_lim) := by
      have hcomp1 : Filter.Tendsto (fun j ↦ r_seq (φ j) + 1) Filter.atTop Filter.atTop :=
        (Filter.tendsto_add_atTop_nat 1).comp hcomp_mono.tendsto_atTop
      have heq : (fun j ↦ t_seq j ⟨L, Nat.lt_succ_self L⟩) =
          s ∘ fun j ↦ r_seq (φ j) + 1 := funext ht_seq_L
      rw [heq]
      exact hs_lim.comp hcomp1
    exact tendsto_nhds_unique (ht_conv_coord ⟨L, Nat.lt_succ_self L⟩) htL
  refine ⟨L, hL_pos, T, k_in, k_out, t_lim, t_seq,
    ?_, ?_, ?_, ?_, ?_, ?_, ht_conv_coord, ?_, ?_⟩
  · intro i
    have h := hcyc_eq 0 i
    rw [← h.2.1, ← h.2.2]
    exact (hkout_ne (m (r_seq 0) + i.1)).symm
  · intro i
    have hi0 := hcyc_eq 0 i
    have hnb := hkout_nb (m (r_seq 0) + i.1)
    rw [hi0.1, hi0.2.2] at hnb
    by_cases hlast : i.1 + 1 < L
    · have hmod : (i.1 + 1) % L = i.1 + 1 := Nat.mod_eq_of_lt hlast
      have hi1 := hcyc_eq 0 ⟨i.1 + 1, hlast⟩
      have hadd : m (r_seq 0) + i.1 + 1 = m (r_seq 0) + (i.1 + 1) := by omega
      rw [hadd, hi1.1, hi1.2.1] at hnb
      simpa [hmod] using hnb
    · have hiL : i.1 + 1 = L := by omega
      have hmod : (i.1 + 1) % L = 0 := by rw [hiL, Nat.mod_self]
      have hlen0 := hlen_eq 0
      have hlt0 := hm_mono (Nat.lt_succ_self (r_seq 0))
      have hsum : m (r_seq 0) + i.1 + 1 = m (r_seq 0 + 1) := by omega
      rw [hsum, hm_T, hm_k] at hnb
      simpa [hmod, hT0, hk0] using hnb
  · intro i; exact ht_lim_mem i (Set.mem_univ i)
  · rw [hlim0, hlimL]
  · intro j i; exact (hst_val (m (r_seq (φ j)) + i.1)).1
  · intro j
    rw [ht_seq_0 j, ht_seq_L j]
    rcases hs_mono_or_anti with hsm | hsa
    · exact ne_of_lt (hsm (Nat.lt_succ_self _))
    · exact ne_of_gt (hsa (Nat.lt_succ_self _))
  · intro j i
    have h := hcyc_eq (φ j) i
    have hv := hkout_val (m (r_seq (φ j)) + i.1)
    have hadd : m (r_seq (φ j)) + i.1 + 1 = m (r_seq (φ j)) + (i.1 + 1) := by omega
    rw [h.1, h.2.1, h.2.2, hadd] at hv
    exact hv.symm
  · intro i
    have h1 : Filter.Tendsto (fun j ↦ G.val (T i) (k_in i) (t_seq j ⟨i.1, by omega⟩))
        Filter.atTop (nhds (G.val (T i) (k_in i) (t_lim ⟨i.1, by omega⟩))) := by
      have hcont := (G.cont (T i) (k_in i)).continuousWithinAt
        (ht_lim_mem ⟨i.1, by omega⟩ (Set.mem_univ _))
      exact hcont.tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (ht_conv_coord ⟨i.1, by omega⟩)
          (Filter.Eventually.of_forall fun j ↦
            Set.Ioo_subset_Icc_self (hst_val (m (r_seq (φ j)) + i.1)).1))
    have h2 : Filter.Tendsto (fun j ↦ G.val (T i) (k_out i) (1 - t_seq j ⟨i.1 + 1, by omega⟩))
        Filter.atTop (nhds (G.val (T i) (k_out i) (1 - t_lim ⟨i.1 + 1, by omega⟩))) := by
      have hlim_in : 1 - t_lim ⟨i.1 + 1, by omega⟩ ∈ Set.Icc (0 : ℝ) 1 := by
        have hm := ht_lim_mem ⟨i.1 + 1, by omega⟩ (Set.mem_univ _)
        exact ⟨by linarith [hm.2], by linarith [hm.1]⟩
      have hcont := (G.cont (T i) (k_out i)).continuousWithinAt hlim_in
      have hsub : Filter.Tendsto (fun j ↦ 1 - t_seq j ⟨i.1 + 1, by omega⟩) Filter.atTop
          (nhds (1 - t_lim ⟨i.1 + 1, by omega⟩)) :=
        tendsto_const_nhds.sub (ht_conv_coord ⟨i.1 + 1, by omega⟩)
      exact hcont.tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsub
          (Filter.Eventually.of_forall fun j ↦ by
            have hm := (hst_val (m (r_seq (φ j)) + (i.1 + 1))).1
            exact ⟨by linarith [hm.2], by linarith [hm.1]⟩))
    have heq_fn : (fun j ↦ G.val (T i) (k_in i) (t_seq j ⟨i.1, by omega⟩)) =
        (fun j ↦ G.val (T i) (k_out i) (1 - t_seq j ⟨i.1 + 1, by omega⟩)) := by
      funext j
      have h := hcyc_eq (φ j) i
      have hv := hkout_val (m (r_seq (φ j)) + i.1)
      have hadd : m (r_seq (φ j)) + i.1 + 1 = m (r_seq (φ j)) + (i.1 + 1) := by omega
      rw [h.1, h.2.1, h.2.2, hadd] at hv
      exact hv.symm
    rw [heq_fn] at h1
    exact tendsto_nhds_unique h1 h2

end LimitHolonomyCycle

end Dynamics
