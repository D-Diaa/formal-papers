module

public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.ProjectionComplex.Defs
public import Mathlib.Order.Interval.Finset.Nat

/-!
# BBF Modified Projection Distance (BBF10 Theorem 3.1)

Given a Bestvina–Bromberg–Fujiwara (BBF) projection family `Metric.IsBBFProjection θ π` on
pseudometric spaces `(X i)_{i : ι}`, this module constructs the BBF equivalence relation
`Metric.bbfModEqv θ π`, proves the bounded-diameter theorem (`bbfDist ≤ 2 * θ` on equivalence
classes), defines the modified projection distance `Metric.bbfModDist θ π`, and proves that it
satisfies the strong BBF projection axioms `Metric.IsStrongBBFDist (10 * θ)` while remaining
within `4 * θ` of the raw projection distance `Metric.bbfDist π`.

## Main declarations

- `Metric.bbfModRel`, `Metric.bbfModEqv`,
  `Metric.IsBBFProjection.bbfDist_le_two_theta_of_bbfModEqv`:
  the BBF equivalence relation on `ι \ {x₀}` and the bounded-diameter theorem.
- `Metric.bbfModDist`, `Metric.IsStrongBBFDist`,
  `Metric.bbfModDist_le_bbfDist`,
  `Metric.IsBBFProjection.bbfDist_sub_four_theta_le_bbfModDist`,
  `Metric.IsBBFProjection.isStrongBBFDist_bbfModDist`:
  the modified projection distance, strong BBF axioms (`ξ = 10 * θ`), and `4 * θ` approximation.
- Concrete `[Nontrivial]` positive and negative witnesses for `Metric.IsStrongBBFDist`.
-/

@[expose] public section

open Set

namespace Metric

/-! ### 1. BBF Equivalence Relation and Bounded-Diameter Theorem -/

section ModRelAndDiameter

variable {ι : Type*} {X : ι → Type*} [∀ i, PseudoMetricSpace (X i)]

/-- Symmetric generator relation for the BBF modified-distance equivalence on `ι \ {x₀}`:
`u` and `v` are directly related relative to `x₀` if `u = v` or one sees the other at
projection distance strictly greater than `6 * θ` from `x₀`. -/
def bbfModRel (θ : ℝ) (π : ∀ i : ι, ι → Set (X i)) (x₀ u v : ι) : Prop :=
  u = v ∨ 6 * θ < bbfDist π u x₀ v ∨ 6 * θ < bbfDist π v x₀ u

/-- Definitional unfolding of `Metric.bbfModRel`. -/
theorem bbfModRel_def (θ : ℝ) (π : ∀ i : ι, ι → Set (X i)) (x₀ u v : ι) :
    bbfModRel θ π x₀ u v =
      (u = v ∨ 6 * θ < bbfDist π u x₀ v ∨ 6 * θ < bbfDist π v x₀ u) := rfl

@[simp, grind =] theorem bbfModRel_iff {θ : ℝ} {π : ∀ i : ι, ι → Set (X i)} {x₀ u v : ι} :
    bbfModRel θ π x₀ u v ↔
      u = v ∨ 6 * θ < bbfDist π u x₀ v ∨ 6 * θ < bbfDist π v x₀ u := Iff.rfl

/-- Reflexivity of `Metric.bbfModRel`. -/
theorem bbfModRel_refl (θ : ℝ) (π : ∀ i : ι, ι → Set (X i)) (x₀ u : ι) :
    bbfModRel θ π x₀ u u := Or.inl rfl

/-- Symmetry of `Metric.bbfModRel`. -/
theorem bbfModRel_symm {θ : ℝ} {π : ∀ i : ι, ι → Set (X i)} {x₀ u v : ι}
    (h : bbfModRel θ π x₀ u v) : bbfModRel θ π x₀ v u := by
  rcases h with rfl | h1 | h2
  · exact Or.inl rfl
  · exact Or.inr (Or.inr h1)
  · exact Or.inr (Or.inl h2)

/-- The BBF modified-distance equivalence relation `Relation.EqvGen (bbfModRel θ π x₀)`. -/
def bbfModEqv (θ : ℝ) (π : ∀ i : ι, ι → Set (X i)) (x₀ : ι) : ι → ι → Prop :=
  Relation.EqvGen (bbfModRel θ π x₀)

/-- Definitional unfolding of `Metric.bbfModEqv`. -/
theorem bbfModEqv_def (θ : ℝ) (π : ∀ i : ι, ι → Set (X i)) (x₀ : ι) :
    bbfModEqv θ π x₀ = Relation.EqvGen (bbfModRel θ π x₀) := rfl

@[simp, grind =] theorem bbfModEqv_iff {θ : ℝ} {π : ∀ i : ι, ι → Set (X i)} {x₀ u v : ι} :
    bbfModEqv θ π x₀ u v ↔ Relation.EqvGen (bbfModRel θ π x₀) u v := Iff.rfl

/-- Reflexivity of `Metric.bbfModEqv`. -/
theorem bbfModEqv_refl (θ : ℝ) (π : ∀ i : ι, ι → Set (X i)) (x₀ u : ι) :
    bbfModEqv θ π x₀ u u := Relation.EqvGen.refl u

/-- Symmetry of `Metric.bbfModEqv`. -/
theorem bbfModEqv_symm {θ : ℝ} {π : ∀ i : ι, ι → Set (X i)} {x₀ u v : ι}
    (h : bbfModEqv θ π x₀ u v) : bbfModEqv θ π x₀ v u := Relation.EqvGen.symm u v h

/-- Transitivity of `Metric.bbfModEqv`. -/
theorem bbfModEqv_trans {θ : ℝ} {π : ∀ i : ι, ι → Set (X i)} {x₀ u v w : ι}
    (h1 : bbfModEqv θ π x₀ u v) (h2 : bbfModEqv θ π x₀ v w) : bbfModEqv θ π x₀ u w :=
  Relation.EqvGen.trans u v w h1 h2

/-- Any single `Metric.bbfModRel` step witnesses `Metric.bbfModEqv`. -/
theorem bbfModEqv_of_rel {θ : ℝ} {π : ∀ i : ι, ι → Set (X i)} {x₀ u v : ι}
    (h : bbfModRel θ π x₀ u v) : bbfModEqv θ π x₀ u v := Relation.EqvGen.rel u v h

private lemma exists_seq_of_bbfModEqv {θ : ℝ} {π : ∀ i : ι, ι → Set (X i)} {x₀ u v : ι}
    (h : bbfModEqv θ π x₀ u v) :
    ∃ (n : ℕ) (s : ℕ → ι), s 0 = u ∧ s n = v ∧ ∀ i < n, bbfModRel θ π x₀ (s i) (s (i + 1)) := by
  induction h with
  | rel a b hab =>
    exact ⟨1, fun i ↦ if i = 0 then a else b, rfl, rfl, fun i hi ↦ by
      have hi0 : i = 0 := by omega
      subst hi0; simpa using hab⟩
  | refl a =>
    exact ⟨0, fun _ ↦ a, rfl, rfl, fun _ hi ↦ (Nat.not_lt_zero _ hi).elim⟩
  | symm a b _ ih =>
    obtain ⟨n, s, hs0, hsn, hrel⟩ := ih
    refine ⟨n, fun i ↦ s (n - i), by simp [hsn], by simp [hs0], fun i hi ↦ ?_⟩
    dsimp only
    have heq : n - i = (n - (i + 1)) + 1 := by omega
    rw [heq]
    exact bbfModRel_symm (hrel (n - (i + 1)) (by omega))
  | trans a b c _ _ ih1 ih2 =>
    obtain ⟨n₁, s₁, h10, h1n, hrel1⟩ := ih1
    obtain ⟨n₂, s₂, h20, h2n, hrel2⟩ := ih2
    refine ⟨n₁ + n₂, fun i ↦ if i ≤ n₁ then s₁ i else s₂ (i - n₁), by simp [h10], ?_, fun i hi ↦ ?_⟩
    · by_cases h2 : n₂ = 0
      · subst h2; simp [h1n, ← h20, h2n]
      · simp [show ¬ n₁ + n₂ ≤ n₁ by omega, h2n]
    · by_cases hi1 : i + 1 ≤ n₁
      · simp only [show i ≤ n₁ by omega, hi1, ↓reduceIte]; exact hrel1 i (by omega)
      · by_cases hi0 : i = n₁
        · simp only [hi0, le_refl, ↓reduceIte, show ¬ n₁ + 1 ≤ n₁ by omega,
            Nat.add_sub_cancel_left]
          rw [h1n, ← h20]; exact hrel2 0 (by omega)
        · simp only [show ¬ i ≤ n₁ by omega, show ¬ i + 1 ≤ n₁ by omega, ↓reduceIte]
          have hsub : i + 1 - n₁ = (i - n₁) + 1 := by omega
          rw [hsub]; exact hrel2 (i - n₁) (by omega)

/-- Restriction of `Metric.bbfModRel θ π x₀` to `ι \ {x₀}`: two vertices distinct from `x₀`
satisfy the bounded-step relation. -/
private def bbfModRelNe (θ : ℝ) (π : ∀ i : ι, ι → Set (X i)) (x₀ u v : ι) : Prop :=
  u ≠ x₀ ∧ v ≠ x₀ ∧ bbfModRel θ π x₀ u v

private lemma chain_gt_two_theta {θ : ℝ} {π : ∀ i : ι, ι → Set (X i)}
    (hBBF : IsBBFProjection θ π) {y : ι} :
    ∀ {m : ℕ} (u : ℕ → ι), 0 < m → (∀ i ≤ m, u i ≠ y) →
      (∀ i < m, u i ≠ u (i + 1) ∧ 3 * θ < bbfDist π (u i) y (u (i + 1))) →
      u 0 ≠ u m ∧ 2 * θ < bbfDist π (u 0) y (u m)
  | 0, _, hm, _, _ => (Nat.lt_irrefl 0 hm).elim
  | 1, u, _, _, hstep =>
    ⟨(hstep 0 (by omega)).1, by linarith [(hstep 0 (by omega)).2, hBBF.theta_pos]⟩
  | m + 2, u, _, hne, hstep => by
    have hprev := chain_gt_two_theta hBBF (m := m + 1) (fun i ↦ u (i + 1)) (by omega)
      (fun i hi ↦ hne (i + 1) (by omega))
      (fun i hi ↦ hstep (i + 1) (by omega))
    have h01 := hstep 0 (by omega)
    have hu0y : u 0 ≠ y := hne 0 (by omega)
    have hu1y : u 1 ≠ y := hne 1 (by omega)
    have h0_ne_m : u 0 ≠ u (m + 2) := by
      intro heq
      have h10 : bbfDist π (u 1) y (u 0) ≤ θ := by
        rw [bbfDist_comm π (u 1) y (u 0)]
        exact hBBF.behrstock_of_gt h01.1.symm hu0y hu1y
          (bbfDist_comm π (u 0) y (u 1) ▸ (by linarith [h01.2, hBBF.theta_pos]))
      rw [← heq] at hprev
      linarith [hprev.2, hBBF.theta_pos]
    have h1_0m : θ < bbfDist π (u 1) (u 0) (u (m + 2)) := by
      have h1_y0 : bbfDist π (u 1) y (u 0) ≤ θ := by
        rw [bbfDist_comm π (u 1) y (u 0)]
        exact hBBF.behrstock_of_gt h01.1.symm hu0y hu1y
          (bbfDist_comm π (u 0) y (u 1) ▸ (by linarith [h01.2, hBBF.theta_pos]))
      have htri := hBBF.bbfDist_le_add hu1y.symm h01.1 hprev.1.symm
      linarith [hprev.2, hBBF.theta_pos]
    have h0_1m : bbfDist π (u 0) (u 1) (u (m + 2)) ≤ θ :=
      hBBF.behrstock_of_gt h01.1 hprev.1 h0_ne_m h1_0m
    have htri0 := hBBF.bbfDist_le_add hu0y.symm h0_ne_m.symm h01.1.symm
    rw [bbfDist_comm π (u 0) (u (m + 2)) (u 1)] at htri0
    exact ⟨h0_ne_m, by linarith [h01.2]⟩

private lemma exists_minimal_of_acyclic {α : Type*} {r : α → α → Prop}
    (hacyc : ∀ (m : ℕ) (u : ℕ → α), 0 < m → (∀ i < m, r (u i) (u (i + 1))) → u 0 ≠ u m)
    {S : Finset α} (hS : S.Nonempty) :
    ∃ a ∈ S, ∀ b ∈ S, ¬ r b a := by
  by_contra hnone
  push Not at hnone
  have hstep : ∀ a : {x // x ∈ S}, ∃ b : {x // x ∈ S}, r b.1 a.1 := fun a ↦ by
    obtain ⟨b, hbS, hba⟩ := hnone a.1 a.2
    exact ⟨⟨b, hbS⟩, hba⟩
  choose f hf using hstep
  obtain ⟨a₀, ha₀⟩ := hS
  let seq : ℕ → {x // x ∈ S} := fun k ↦ f^[k] ⟨a₀, ha₀⟩
  have hnot_inj : ¬ Function.Injective seq := fun hinj ↦ by
    have : Finite ℕ := Finite.of_injective seq hinj
    exact _root_.not_finite ℕ
  rw [Function.Injective] at hnot_inj
  push Not at hnot_inj
  obtain ⟨i, j, hij_eq, hij_ne⟩ := hnot_inj
  wlog hlt : i < j generalizing i j
  · exact this j i hij_eq.symm hij_ne.symm (by omega)
  let m : ℕ := j - i
  have hm : 0 < m := by omega
  let u : ℕ → α := fun k ↦ (seq (j - k)).1
  have hu_step : ∀ k < m, r (u k) (u (k + 1)) := by
    intro k hk
    have hjk : j - k = (j - (k + 1)) + 1 := by omega
    change r (f^[j - k] ⟨a₀, ha₀⟩).1 (f^[j - (k + 1)] ⟨a₀, ha₀⟩).1
    rw [hjk, Function.iterate_succ_apply']
    exact hf (f^[j - (k + 1)] ⟨a₀, ha₀⟩)
  have hu_eq : u 0 = u m := by
    simp only [u, m, Nat.sub_zero, Nat.sub_sub_self hlt.le]
    exact congrArg Subtype.val hij_eq.symm
  exact hacyc m u hm hu_step hu_eq

private lemma IsBBFProjection.bounded_diameter_path {θ : ℝ} {π : ∀ i : ι, ι → Set (X i)}
    (hBBF : IsBBFProjection θ π) :
    ∀ (n : ℕ) (x₀ y : ι) (v : ℕ → ι),
      (∀ i ≤ n, v i ≠ x₀ ∧ v i ≠ y) →
      (∀ i < n, bbfModRel θ π x₀ (v i) (v (i + 1))) →
      (∀ i ≤ n, bbfDist π (v i) x₀ y ≤ θ) →
      bbfDist π y (v 0) (v n) ≤ 2 * θ := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x₀ y v hne hrel hbound
    have hθ : 0 < θ := hBBF.theta_pos
    rcases n with _ | _ | n'
    · linarith [hBBF.bbfDist_self_le (hne 0 le_rfl).2]
    · by_cases h01 : v 0 = v 1
      · rw [h01]; linarith [hBBF.bbfDist_self_le (hne 1 le_rfl).2]
      · rcases hrel 0 (by omega) with heq | hgt | hgt
        · exact (h01 heq).elim
        · have htri := hBBF.bbfDist_le_add (hne 0 (by omega)).1.symm
            (hne 0 (by omega)).2.symm (Ne.symm h01)
          have hv0y : 5 * θ < bbfDist π (v 0) y (v 1) := by linarith [hbound 0 (by omega)]
          have hy01 : bbfDist π y (v 0) (v 1) ≤ θ :=
            hBBF.behrstock_of_gt (hne 0 (by omega)).2.symm h01 (hne 1 (by omega)).2.symm
              (by linarith)
          linarith
        · have htri := hBBF.bbfDist_le_add (hne 1 (by omega)).1.symm
            (hne 1 (by omega)).2.symm h01
          have hv1y : 5 * θ < bbfDist π (v 1) y (v 0) := by linarith [hbound 1 (by omega)]
          have hy10 : bbfDist π y (v 1) (v 0) ≤ θ :=
            hBBF.behrstock_of_gt (hne 1 (by omega)).2.symm (Ne.symm h01) (hne 0 (by omega)).2.symm
              (by linarith)
          rw [bbfDist_comm π y (v 0) (v 1)]; linarith
    · set n := n' + 2
      let S : Finset ι := (Finset.range (n + 1)).image v
      let r : ι → ι → Prop := fun a b ↦ a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ 3 * θ < bbfDist π a y b
      have hacyc : ∀ (k : ℕ) (u : ℕ → ι), 0 < k → (∀ i < k, r (u i) (u (i + 1))) → u 0 ≠ u k := by
        intro k u hk hu
        have hu_ney : ∀ i ≤ k, u i ≠ y := fun i hi ↦ by
          have hiS : u i ∈ S := if hlt : i < k then (hu i hlt).1
            else by
              have hik : i = (k - 1) + 1 := by omega
              rw [hik]; exact (hu (k - 1) (by omega)).2.1
          obtain ⟨j, hj, hvj⟩ := Finset.mem_image.mp hiS
          rw [← hvj]
          exact (hne j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).2
        exact (chain_gt_two_theta hBBF u hk hu_ney (fun i hi ↦ (hu i hi).2.2)).1
      have hSne : S.Nonempty :=
        ⟨v 0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩⟩
      obtain ⟨M, hMS, hMmin⟩ := exists_minimal_of_acyclic hacyc hSne
      obtain ⟨m, hm_range, hm_eq⟩ := Finset.mem_image.mp hMS
      have hm_le : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm_range)
      have hM_ne : M ≠ x₀ ∧ M ≠ y := hm_eq ▸ hne m hm_le
      have hM_bound : bbfDist π M x₀ y ≤ θ := hm_eq ▸ hbound m hm_le
      have hM_min_le : ∀ k ≤ n, v k ≠ M → bbfDist π (v k) y M ≤ 3 * θ := by
        intro k hk hvkM
        by_contra! hgt
        have hvkS : v k ∈ S := Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩
        exact hMmin (v k) hvkS ⟨hvkS, hMS, hvkM, hgt⟩
      have hclaim_dir : ∀ (w : ℕ → ι) (m₀ : ℕ), m₀ ≤ n →
          (∀ i ≤ n, w i ≠ x₀ ∧ w i ≠ y) →
          (∀ i < n, bbfModRel θ π x₀ (w i) (w (i + 1))) →
          (∀ i ≤ n, bbfDist π (w i) x₀ y ≤ θ) →
          (∀ k ≤ n, w k ≠ M → bbfDist π (w k) y M ≤ 3 * θ) →
          w m₀ = M →
          ∀ k, m₀ ≤ k → k ≤ n → w k = M ∨ 2 * θ < bbfDist π M y (w k) := by
        intro w m₀ hm₀ hne_w hrel_w hbd_w hmin_w hwm₀
        by_contra hfail
        push Not at hfail
        let B : Finset ℕ := (Finset.range (n + 1)).filter
          fun k ↦ m₀ ≤ k ∧ w k ≠ M ∧ bbfDist π M y (w k) ≤ 2 * θ
        have hBne : B.Nonempty := by
          obtain ⟨k, hmk, hkn, hkM, hkd⟩ := hfail
          exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hmk, hkM, hkd⟩⟩
        let j : ℕ := B.min' hBne
        have hjB : j ∈ B := Finset.min'_mem B hBne
        have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hjB).1)
        have hmj : m₀ < j := lt_of_le_of_ne (Finset.mem_filter.mp hjB).2.1
          (fun heq ↦ (Finset.mem_filter.mp hjB).2.2.1 (heq ▸ hwm₀))
        have hjM : w j ≠ M := (Finset.mem_filter.mp hjB).2.2.1
        have hjd : bbfDist π M y (w j) ≤ 2 * θ := (Finset.mem_filter.mp hjB).2.2.2
        have hj_min : ∀ k, m₀ ≤ k → k < j → w k = M ∨ 2 * θ < bbfDist π M y (w k) := by
          intro k hmk hkj
          by_contra hnot; push Not at hnot
          have hkB : k ∈ B := Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by omega), hmk, hnot.1, hnot.2⟩
          exact hkj.not_ge (Finset.min'_le B k hkB)
        let P : Finset ℕ := (Finset.range j).filter fun k ↦ m₀ ≤ k ∧ w k = M
        have hPne : P.Nonempty := ⟨m₀, Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr hmj, le_rfl, hwm₀⟩⟩
        let p : ℕ := P.max' hPne
        have hpP : p ∈ P := Finset.max'_mem P hPne
        have hp_lt_j : p < j := Finset.mem_range.mp (Finset.mem_filter.mp hpP).1
        have hmp : m₀ ≤ p := (Finset.mem_filter.mp hpP).2.1
        have hpM : w p = M := (Finset.mem_filter.mp hpP).2.2
        have hbetween_ne : ∀ k, p < k → k < j → w k ≠ M := by
          intro k hpk hkj hkM
          have hkP : k ∈ P := Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr hkj, by omega, hkM⟩
          exact hpk.not_ge (Finset.le_max' P k hkP)
        have hstep_w : ∀ i < n, w i ≠ w (i + 1) →
            5 * θ < bbfDist π (w i) y (w (i + 1)) ∨ 5 * θ < bbfDist π (w (i + 1)) y (w i) := by
          intro i hi hnei
          rcases hrel_w i hi with heq | hgt | hgt
          · exact (hnei heq).elim
          · left
            have htri := hBBF.bbfDist_le_add (hne_w i (by omega)).1.symm
              (hne_w i (by omega)).2.symm hnei.symm
            linarith [hbd_w i (by omega)]
          · right
            have htri := hBBF.bbfDist_le_add (hne_w (i + 1) (by omega)).1.symm
              (hne_w (i + 1) (by omega)).2.symm hnei
            linarith [hbd_w (i + 1) (by omega)]
        have hp1_ne : w (p + 1) ≠ M := by
          rcases eq_or_lt_of_le (Nat.succ_le_of_lt hp_lt_j) with heq | hlt
          · rw [Nat.succ_eq_add_one] at heq; rw [heq]; exact hjM
          · exact hbetween_ne (p + 1) (Nat.lt_succ_self p) hlt
        have hp1_gt : 5 * θ < bbfDist π M y (w (p + 1)) := by
          have hne_p : w p ≠ w (p + 1) := by rw [hpM]; exact hp1_ne.symm
          rcases hstep_w p (by omega) hne_p with h1 | h2
          · rwa [hpM] at h1
          · rw [hpM] at h2
            linarith [hmin_w (p + 1) (by omega) hp1_ne]
        have hp1_lt_j : p + 1 < j := by
          by_contra! hge
          have heq : p + 1 = j := by omega
          rw [heq] at hp1_gt; linarith
        have hj1_ne_M : w (j - 1) ≠ M := hbetween_ne (j - 1) (by omega) (by omega)
        have hj1_gt : 2 * θ < bbfDist π M y (w (j - 1)) :=
          (hj_min (j - 1) (by omega) (by omega)).resolve_left hj1_ne_M
        have hM_j1_j : bbfDist π M (w (j - 1)) (w j) ≤ θ := by
          by_cases heq : w (j - 1) = w j
          · rw [heq]; exact hBBF.bbfDist_self_le hjM
          · have hstep_j := hstep_w (j - 1) (by omega) (by
              rwa [Nat.sub_add_cancel (by omega : 1 ≤ j)])
            rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at hstep_j
            rcases hstep_j with h1 | h2
            · have h_j1_yM : bbfDist π (w (j - 1)) y M ≤ θ := by
                rw [bbfDist_comm π (w (j - 1)) y M]
                exact hBBF.behrstock_of_gt hj1_ne_M hM_ne.2 (hne_w (j - 1) (by omega)).2
                  (bbfDist_comm π M y (w (j - 1)) ▸ (by linarith))
              have htri := hBBF.bbfDist_le_add (hne_w (j - 1) (by omega)).2.symm
                hj1_ne_M.symm (Ne.symm heq)
              have h_j1_Mj : 4 * θ < bbfDist π (w (j - 1)) M (w j) := by linarith
              exact hBBF.behrstock_of_gt hj1_ne_M.symm heq hjM.symm (by linarith)
            · have h_j_yM : bbfDist π (w j) y M ≤ 3 * θ := hmin_w j hj_le hjM
              have htri := hBBF.bbfDist_le_add (hne_w j hj_le).2.symm hjM.symm heq
              have h_j_Mj1 : 2 * θ < bbfDist π (w j) M (w (j - 1)) := by linarith
              rw [bbfDist_comm π M (w (j - 1)) (w j)]
              exact hBBF.behrstock_of_gt hjM.symm (Ne.symm heq) hj1_ne_M.symm (by linarith)
        have hM_gap : 2 * θ < bbfDist π M (w (p + 1)) (w (j - 1)) := by
          have htri1 := hBBF.bbfDist_le_add hM_ne.2.symm hjM hp1_ne
          have htri2 := hBBF.bbfDist_le_add hjM hj1_ne_M hp1_ne
          rw [bbfDist_comm π M (w j) (w (j - 1)), bbfDist_comm π M (w (j - 1)) (w (p + 1))] at htri2
          linarith
        let len' : ℕ := j - 1 - (p + 1)
        have hlen'_lt : len' < n := by omega
        let w' : ℕ → ι := fun i ↦ w (p + 1 + i)
        have hw'_ne : ∀ i ≤ len', w' i ≠ x₀ ∧ w' i ≠ M := fun i hi ↦
          ⟨(hne_w (p + 1 + i) (by omega)).1, hbetween_ne (p + 1 + i) (by omega) (by omega)⟩
        have hw'_rel : ∀ i < len', bbfModRel θ π x₀ (w' i) (w' (i + 1)) := fun i hi ↦ by
          dsimp only [w']; rw [show p + 1 + (i + 1) = (p + 1 + i) + 1 by omega]
          exact hrel_w (p + 1 + i) (by omega)
        have hw'_bd : ∀ i ≤ len', bbfDist π (w' i) x₀ M ≤ θ := by
          intro i hi
          have hgt_y : 2 * θ < bbfDist π M y (w' i) :=
            (hj_min (p + 1 + i) (by omega) (by omega)).resolve_left (hw'_ne i hi).2
          have htri := hBBF.bbfDist_le_add hM_ne.2.symm hM_ne.1.symm (hw'_ne i hi).2
          rw [bbfDist_comm π M y x₀] at htri
          have hM_x0_wi : θ < bbfDist π M x₀ (w' i) := by linarith
          rw [bbfDist_comm π (w' i) x₀ M]
          exact hBBF.behrstock_of_gt (hw'_ne i hi).2 hM_ne.1 (hw'_ne i hi).1
            (bbfDist_comm π M x₀ (w' i) ▸ hM_x0_wi)
        have hsub := ih len' hlen'_lt x₀ M w' hw'_ne hw'_rel hw'_bd
        have h0_eq : w' 0 = w (p + 1) := by simp [w']
        have hend_eq : w' len' = w (j - 1) := by dsimp only [w', len']; congr 1; omega
        rw [h0_eq, hend_eq] at hsub
        linarith
      have hclaim_right : ∀ k, m ≤ k → k ≤ n → v k = M ∨ 2 * θ < bbfDist π M y (v k) :=
        hclaim_dir v m hm_le hne hrel hbound hM_min_le hm_eq
      have hclaim_left : ∀ k, k ≤ m → v k = M ∨ 2 * θ < bbfDist π M y (v k) := by
        intro k hkm
        let vr : ℕ → ι := fun i ↦ v (n - i)
        have hvr_ne : ∀ i ≤ n, vr i ≠ x₀ ∧ vr i ≠ y := fun i hi ↦ hne (n - i) (by omega)
        have hvr_rel : ∀ i < n, bbfModRel θ π x₀ (vr i) (vr (i + 1)) := fun i hi ↦ by
          dsimp only [vr]
          rw [show n - i = (n - (i + 1)) + 1 by omega]
          exact bbfModRel_symm (hrel (n - (i + 1)) (by omega))
        have hvr_bd : ∀ i ≤ n, bbfDist π (vr i) x₀ y ≤ θ := fun i hi ↦ hbound (n - i) (by omega)
        have hvr_min : ∀ i ≤ n, vr i ≠ M → bbfDist π (vr i) y M ≤ 3 * θ :=
          fun i hi hne' ↦ hM_min_le (n - i) (by omega) hne'
        have hvr_m : vr (n - m) = M := by dsimp only [vr]; rw [Nat.sub_sub_self hm_le]; exact hm_eq
        have hres := hclaim_dir vr (n - m) (by omega) hvr_ne hvr_rel hvr_bd hvr_min hvr_m
          (n - k) (by omega) (by omega)
        simpa [vr, Nat.sub_sub_self (hkm.trans hm_le)] using hres
      have h_y_M_vk : ∀ k ≤ n, bbfDist π y M (v k) ≤ θ := by
        intro k hk
        by_cases hvkM : v k = M
        · rw [hvkM]; exact hBBF.bbfDist_self_le hM_ne.2
        · have hgt : 2 * θ < bbfDist π M y (v k) :=
            (if hmk : m ≤ k then hclaim_right k hmk hk else hclaim_left k (by omega)).resolve_left
              hvkM
          exact hBBF.behrstock_of_gt hM_ne.2.symm (Ne.symm hvkM) (hne k hk).2.symm (by linarith)
      have htri := hBBF.bbfDist_le_add (hne 0 (by omega)).2 hM_ne.2 (hne n le_rfl).2
      rw [bbfDist_comm π y (v 0) M] at htri
      linarith [h_y_M_vk 0 (by omega), h_y_M_vk n le_rfl]

/-- Equivalence relation generated by `Metric.bbfModRel θ π x₀` restricted to `ι \ {x₀}`.
This guards against diagonal junk values of `bbfDist π x₀ x₀ u` when `x₀` itself is passed. -/
def bbfModRelOn (θ : ℝ) (π : ∀ i : ι, ι → Set (X i)) (x₀ u v : ι) : Prop :=
  u ≠ x₀ ∧ v ≠ x₀ ∧ bbfModRel θ π x₀ u v

/-- Definitional unfolding of `Metric.bbfModRelOn`. -/
theorem bbfModRelOn_def (θ : ℝ) (π : ∀ i : ι, ι → Set (X i)) (x₀ u v : ι) :
    bbfModRelOn θ π x₀ u v = (u ≠ x₀ ∧ v ≠ x₀ ∧ bbfModRel θ π x₀ u v) := rfl

@[simp, grind =] theorem bbfModRelOn_iff {θ : ℝ} {π : ∀ i : ι, ι → Set (X i)} {x₀ u v : ι} :
    bbfModRelOn θ π x₀ u v ↔ u ≠ x₀ ∧ v ≠ x₀ ∧ bbfModRel θ π x₀ u v := Iff.rfl

/-- Symmetry of `Metric.bbfModRelOn`. -/
theorem bbfModRelOn_symm {θ : ℝ} {π : ∀ i : ι, ι → Set (X i)} {x₀ u v : ι}
    (h : bbfModRelOn θ π x₀ u v) : bbfModRelOn θ π x₀ v u :=
  ⟨h.2.1, h.1, bbfModRel_symm h.2.2⟩

/-- Off-diagonal BBF equivalence relation `Relation.EqvGen (bbfModRelOn θ π x₀)` on `ι`. -/
def bbfModEqvOn (θ : ℝ) (π : ∀ i : ι, ι → Set (X i)) (x₀ : ι) : ι → ι → Prop :=
  Relation.EqvGen (bbfModRelOn θ π x₀)

/-- Definitional unfolding of `Metric.bbfModEqvOn`. -/
theorem bbfModEqvOn_def (θ : ℝ) (π : ∀ i : ι, ι → Set (X i)) (x₀ : ι) :
    bbfModEqvOn θ π x₀ = Relation.EqvGen (bbfModRelOn θ π x₀) := rfl

@[simp, grind =] theorem bbfModEqvOn_iff {θ : ℝ} {π : ∀ i : ι, ι → Set (X i)} {x₀ u v : ι} :
    bbfModEqvOn θ π x₀ u v ↔ Relation.EqvGen (bbfModRelOn θ π x₀) u v := Iff.rfl

/-- Reflexivity of `Metric.bbfModEqvOn`. -/
theorem bbfModEqvOn_refl (θ : ℝ) (π : ∀ i : ι, ι → Set (X i)) (x₀ u : ι) :
    bbfModEqvOn θ π x₀ u u := Relation.EqvGen.refl u

/-- Symmetry of `Metric.bbfModEqvOn`. -/
theorem bbfModEqvOn_symm {θ : ℝ} {π : ∀ i : ι, ι → Set (X i)} {x₀ u v : ι}
    (h : bbfModEqvOn θ π x₀ u v) : bbfModEqvOn θ π x₀ v u := Relation.EqvGen.symm u v h

/-- Transitivity of `Metric.bbfModEqvOn`. -/
theorem bbfModEqvOn_trans {θ : ℝ} {π : ∀ i : ι, ι → Set (X i)} {x₀ u v w : ι}
    (h1 : bbfModEqvOn θ π x₀ u v) (h2 : bbfModEqvOn θ π x₀ v w) : bbfModEqvOn θ π x₀ u w :=
  Relation.EqvGen.trans u v w h1 h2

/-- Any single `Metric.bbfModRelOn` step witnesses `Metric.bbfModEqvOn`. -/
theorem bbfModEqvOn_of_rel {θ : ℝ} {π : ∀ i : ι, ι → Set (X i)} {x₀ u v : ι}
    (h : bbfModRelOn θ π x₀ u v) : bbfModEqvOn θ π x₀ u v := Relation.EqvGen.rel u v h

private lemma bbfModEqvOn_ne_iff {θ : ℝ} {π : ∀ i : ι, ι → Set (X i)} {x₀ u v : ι}
    (h : bbfModEqvOn θ π x₀ u v) : u ≠ x₀ ↔ v ≠ x₀ := by
  induction h with
  | rel _ _ hab => exact ⟨fun _ ↦ hab.2.1, fun _ ↦ hab.1⟩
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

private lemma exists_seq_of_bbfModEqvOn {θ : ℝ} {π : ∀ i : ι, ι → Set (X i)} {x₀ u v : ι}
    (hu : u ≠ x₀) (h : bbfModEqvOn θ π x₀ u v) :
    ∃ (n : ℕ) (s : ℕ → ι), s 0 = u ∧ s n = v ∧
      (∀ i ≤ n, s i ≠ x₀) ∧ ∀ i < n, bbfModRel θ π x₀ (s i) (s (i + 1)) := by
  induction h with
  | rel a b hab =>
    exact ⟨1, fun i ↦ if i = 0 then a else b, rfl, rfl,
      fun i hi ↦ by
        rcases eq_or_ne i 0 with rfl | hne
        · simpa using hab.1
        · simpa [hne] using hab.2.1,
      fun i hi ↦ by
        have hi0 : i = 0 := by omega
        subst hi0; simpa using hab.2.2⟩
  | refl a =>
    exact ⟨0, fun _ ↦ a, rfl, rfl, fun _ _ ↦ hu, fun _ hi ↦ (Nat.not_lt_zero _ hi).elim⟩
  | symm a b h' ih =>
    have ha : a ≠ x₀ := (bbfModEqvOn_ne_iff h').mpr hu
    obtain ⟨n, s, hs0, hsn, hsne, hrel⟩ := ih ha
    refine ⟨n, fun i ↦ s (n - i), by simp [hsn], by simp [hs0],
      fun i hi ↦ hsne (n - i) (by omega), fun i hi ↦ ?_⟩
    dsimp only
    have heq : n - i = (n - (i + 1)) + 1 := by omega
    rw [heq]
    exact bbfModRel_symm (hrel (n - (i + 1)) (by omega))
  | trans a b c _ _ ih1 ih2 =>
    obtain ⟨n₁, s₁, h10, h1n, h1ne, hrel1⟩ := ih1 hu
    have hb : b ≠ x₀ := h1n ▸ h1ne n₁ le_rfl
    obtain ⟨n₂, s₂, h20, h2n, h2ne, hrel2⟩ := ih2 hb
    refine ⟨n₁ + n₂, fun i ↦ if i ≤ n₁ then s₁ i else s₂ (i - n₁), by simp [h10], ?_, ?_, ?_⟩
    · by_cases h2 : n₂ = 0
      · subst h2; simp [h1n, ← h20, h2n]
      · simp [show ¬ n₁ + n₂ ≤ n₁ by omega, h2n]
    · intro i hi
      by_cases hi1 : i ≤ n₁
      · simp [hi1, h1ne i hi1]
      · simp [hi1, h2ne (i - n₁) (by omega)]
    · intro i hi
      by_cases hi1 : i + 1 ≤ n₁
      · simp only [show i ≤ n₁ by omega, hi1, ↓reduceIte]; exact hrel1 i (by omega)
      · by_cases hi0 : i = n₁
        · simp only [hi0, le_refl, ↓reduceIte, show ¬ n₁ + 1 ≤ n₁ by omega,
            Nat.add_sub_cancel_left]
          rw [h1n, ← h20]; exact hrel2 0 (by omega)
        · simp only [show ¬ i ≤ n₁ by omega, show ¬ i + 1 ≤ n₁ by omega, ↓reduceIte]
          have hsub : i + 1 - n₁ = (i - n₁) + 1 := by omega
          rw [hsub]; exact hrel2 (i - n₁) (by omega)

/-- **BBF10 Theorem 3.1 (Bounded-Diameter Lemma)**: if `y, z ≠ x₀` are equivalent under
`Metric.bbfModEqvOn θ π x₀`, then `bbfDist π x₀ y z ≤ 2 * θ`. -/
theorem IsBBFProjection.bbfDist_le_two_theta_of_bbfModEqvOn {θ : ℝ} {π : ∀ i : ι, ι → Set (X i)}
    (hBBF : IsBBFProjection θ π) {x₀ y z : ι} (hy : y ≠ x₀)
    (heqv : bbfModEqvOn θ π x₀ y z) : bbfDist π x₀ y z ≤ 2 * θ := by
  obtain ⟨n, v, hv0, hvn, hv_ne, hrel⟩ := exists_seq_of_bbfModEqvOn hy heqv
  have hres := hBBF.bounded_diameter_path n x₀ x₀ v
    (fun i hi ↦ ⟨hv_ne i hi, hv_ne i hi⟩) hrel
    (fun i hi ↦ hBBF.bbfDist_self_le (hv_ne i hi).symm)
  rwa [hv0, hvn] at hres

/-- When the diagonal projections satisfy `bbfDist π x₀ x₀ u ≤ 6 * θ` for all `u ≠ x₀`,
`bbfModEqv` coincides with `bbfModEqvOn` on `ι \ {x₀}` and obeys the `2 * θ` diameter bound. -/
theorem IsBBFProjection.bbfDist_le_two_theta_of_bbfModEqv {θ : ℝ} {π : ∀ i : ι, ι → Set (X i)}
    (hBBF : IsBBFProjection θ π) {x₀ y z : ι} (hy : y ≠ x₀)
    (hdiag : ∀ u : ι, u ≠ x₀ → bbfDist π x₀ x₀ u ≤ 6 * θ)
    (heqv : bbfModEqv θ π x₀ y z) : bbfDist π x₀ y z ≤ 2 * θ := by
  obtain ⟨n, v, hv0, hvn, hrel⟩ := exists_seq_of_bbfModEqv heqv
  have hv_ne : ∀ i ≤ n, v i ≠ x₀ := by
    intro i hi
    induction i with
    | zero => exact hv0 ▸ hy
    | succ k ih =>
      have hk : v k ≠ x₀ := ih (by omega)
      intro hsucc
      rcases hrel k (by omega) with heq | h1 | h2
      · exact hk (heq.trans hsucc)
      · rw [hsucc] at h1; linarith [hBBF.bbfDist_self_le hk.symm, hBBF.theta_pos]
      · rw [hsucc] at h2; linarith [hdiag (v k) hk]
  have hres := hBBF.bounded_diameter_path n x₀ x₀ v
    (fun i hi ↦ ⟨hv_ne i hi, hv_ne i hi⟩) hrel
    (fun i hi ↦ hBBF.bbfDist_self_le (hv_ne i hi).symm)
  rwa [hv0, hvn] at hres

end ModRelAndDiameter

/-! ### 2. Modified Projection Distance and Strong BBF Axioms -/

section ModifiedDistance

variable {ι : Type*} {X : ι → Type*} [∀ i, PseudoMetricSpace (X i)]

/-- The BBF modified projection distance `d_x(y, z)` (Bestvina–Bromberg–Fujiwara 2015,
Theorem 3.1): `0` when `y = x ∨ z = x` or `bbfModEqvOn θ π x y z`, and otherwise the infimum of
`bbfDist π x y' z'` over `y' ~_x y`, `z' ~_x z` with `y', z' ≠ x`. -/
noncomputable def bbfModDist (θ : ℝ) (π : ∀ i : ι, ι → Set (X i)) (x y z : ι) : ℝ := by
  classical
  exact if y = x ∨ z = x ∨ bbfModEqvOn θ π x y z then 0
    else sInf {r : ℝ | ∃ y' z' : ι, y' ≠ x ∧ z' ≠ x ∧
      bbfModEqvOn θ π x y y' ∧ bbfModEqvOn θ π x z z' ∧ r = bbfDist π x y' z'}

/-- Definitional unfolding of `Metric.bbfModDist`. -/
theorem bbfModDist_def (θ : ℝ) (π : ∀ i : ι, ι → Set (X i)) (x y z : ι) :
    bbfModDist θ π x y z = by
      classical
      exact if y = x ∨ z = x ∨ bbfModEqvOn θ π x y z then 0
        else sInf {r : ℝ | ∃ y' z' : ι, y' ≠ x ∧ z' ≠ x ∧
          bbfModEqvOn θ π x y y' ∧ bbfModEqvOn θ π x z z' ∧ r = bbfDist π x y' z'} := rfl

@[simp, grind =] theorem bbfModDist_self (θ : ℝ) (π : ∀ i : ι, ι → Set (X i)) (x y : ι) :
    bbfModDist θ π x y y = 0 := by
  classical
  dsimp only [bbfModDist]
  exact ite_eq_left_iff.mpr fun h ↦ (h (Or.inr (Or.inr (bbfModEqvOn_refl θ π x y)))).elim

@[simp, grind =] theorem bbfModDist_left_self (θ : ℝ) (π : ∀ i : ι, ι → Set (X i)) (x z : ι) :
    bbfModDist θ π x x z = 0 := by
  classical simp [bbfModDist]

@[simp, grind =] theorem bbfModDist_right_self (θ : ℝ) (π : ∀ i : ι, ι → Set (X i)) (x y : ι) :
    bbfModDist θ π x y x = 0 := by
  classical simp [bbfModDist]

/-- Nonnegativity of `Metric.bbfModDist`. -/
theorem bbfModDist_nonneg (θ : ℝ) (π : ∀ i : ι, ι → Set (X i)) (x y z : ι) :
    0 ≤ bbfModDist θ π x y z := by
  classical
  dsimp only [bbfModDist]
  split_ifs
  · exact le_rfl
  · exact Real.sInf_nonneg fun _ ⟨_, _, _, _, _, _, hr⟩ ↦ hr ▸ bbfDist_nonneg π x _ _

/-- Symmetry of `Metric.bbfModDist` in its last two arguments. -/
theorem bbfModDist_comm (θ : ℝ) (π : ∀ i : ι, ι → Set (X i)) (x y z : ι) :
    bbfModDist θ π x y z = bbfModDist θ π x z y := by
  classical
  dsimp only [bbfModDist]
  have hcond :
      (y = x ∨ z = x ∨ bbfModEqvOn θ π x y z) ↔ (z = x ∨ y = x ∨ bbfModEqvOn θ π x z y) :=
    ⟨fun h ↦ h.elim (Or.inr ∘ Or.inl)
       (fun h' ↦ h'.elim Or.inl (Or.inr ∘ Or.inr ∘ bbfModEqvOn_symm)),
     fun h ↦ h.elim (Or.inr ∘ Or.inl)
       (fun h' ↦ h'.elim Or.inl (Or.inr ∘ Or.inr ∘ bbfModEqvOn_symm))⟩
  split_ifs with h1 h2 h2
  · rfl
  · exact (h2 (hcond.mp h1)).elim
  · exact (h1 (hcond.mpr h2)).elim
  · congr 1; ext r
    exact ⟨fun ⟨y', z', hy', hz', hy, hz, hr⟩ ↦
        ⟨z', y', hz', hy', hz, hy, hr.trans (bbfDist_comm _ _ _ _)⟩,
      fun ⟨z', y', hz', hy', hz, hy, hr⟩ ↦
        ⟨y', z', hy', hz', hy, hz, hr.trans (bbfDist_comm _ _ _ _)⟩⟩

/-- Invariance of `Metric.bbfModDist θ π x` under `Metric.bbfModEqvOn θ π x`. -/
theorem bbfModDist_congr_eqvOn {θ : ℝ} {π : ∀ i : ι, ι → Set (X i)} {x y y' z z' : ι}
    (hy : y ≠ x) (hy' : y' ≠ x) (hz : z ≠ x) (hz' : z' ≠ x)
    (heq_y : bbfModEqvOn θ π x y y') (heq_z : bbfModEqvOn θ π x z z') :
    bbfModDist θ π x y z = bbfModDist θ π x y' z' := by
  classical
  dsimp only [bbfModDist]
  have hcond :
      (y = x ∨ z = x ∨ bbfModEqvOn θ π x y z) ↔ (y' = x ∨ z' = x ∨ bbfModEqvOn θ π x y' z') := by
    simp only [hy, hz, hy', hz', false_or]
    exact ⟨fun h ↦ bbfModEqvOn_trans (bbfModEqvOn_symm heq_y) (bbfModEqvOn_trans h heq_z),
      fun h ↦ bbfModEqvOn_trans heq_y (bbfModEqvOn_trans h (bbfModEqvOn_symm heq_z))⟩
  split_ifs with h1 h2 h2
  · rfl
  · exact (h2 (hcond.mp h1)).elim
  · exact (h1 (hcond.mpr h2)).elim
  · congr 1; ext r
    exact ⟨fun ⟨a, b, ha, hb, hya, hzb, hr⟩ ↦
        ⟨a, b, ha, hb, bbfModEqvOn_trans (bbfModEqvOn_symm heq_y) hya,
          bbfModEqvOn_trans (bbfModEqvOn_symm heq_z) hzb, hr⟩,
      fun ⟨a, b, ha, hb, hya, hzb, hr⟩ ↦
        ⟨a, b, ha, hb, bbfModEqvOn_trans heq_y hya, bbfModEqvOn_trans heq_z hzb, hr⟩⟩

/-- Upper bound `bbfModDist θ π x y z ≤ bbfDist π x y z`. -/
theorem bbfModDist_le_bbfDist (θ : ℝ) (π : ∀ i : ι, ι → Set (X i)) (x y z : ι) :
    bbfModDist θ π x y z ≤ bbfDist π x y z := by
  classical
  dsimp only [bbfModDist]
  split_ifs with h
  · exact bbfDist_nonneg π x y z
  · push Not at h
    exact csInf_le ⟨0, fun _ ⟨_, _, _, _, _, _, hr⟩ ↦ hr ▸ bbfDist_nonneg π x _ _⟩
      ⟨y, z, h.1, h.2.1, bbfModEqvOn_refl _ _ _ _, bbfModEqvOn_refl _ _ _ _, rfl⟩

/-- Lower bound `bbfDist π x y z - 4 * θ ≤ bbfModDist θ π x y z` for `y ≠ x` and `z ≠ x`. -/
theorem IsBBFProjection.bbfDist_sub_four_theta_le_bbfModDist {θ : ℝ} {π : ∀ i : ι, ι → Set (X i)}
    (hBBF : IsBBFProjection θ π) {x y z : ι} (hy : y ≠ x) (hz : z ≠ x) :
    bbfDist π x y z - 4 * θ ≤ bbfModDist θ π x y z := by
  classical
  dsimp only [bbfModDist]
  split_ifs with h
  · rcases h with rfl | rfl | heqv
    · exact (hy rfl).elim
    · exact (hz rfl).elim
    · linarith [hBBF.bbfDist_le_two_theta_of_bbfModEqvOn hy heqv, hBBF.theta_pos]
  · refine le_csInf ⟨bbfDist π x y z, y, z, hy, hz, bbfModEqvOn_refl _ _ _ _,
        bbfModEqvOn_refl _ _ _ _, rfl⟩ ?_
    rintro r ⟨y', z', hy', hz', heq_y, heq_z, rfl⟩
    have hdy := hBBF.bbfDist_le_two_theta_of_bbfModEqvOn hy heq_y
    have hdz := hBBF.bbfDist_le_two_theta_of_bbfModEqvOn hz heq_z
    have htri1 := hBBF.bbfDist_le_add hy hy' hz
    have htri2 := hBBF.bbfDist_le_add hy' hz' hz
    rw [bbfDist_comm π x z' z] at htri2
    linarith

/-- Strong BBF projection distance axioms with parameter `ξ > 0`:
nonnegativity, symmetry, vanishing on diagonals, `ξ`-coarse triangle inequality,
**Strong Behrstock** (exact equality `D x y w = D x z w` whenever `D y x z > ξ`),
and finiteness of large intervals `{y | y ≠ x ∧ y ≠ z ∧ ξ < D y x z}`. -/
def IsStrongBBFDist (ξ : ℝ) (D : ι → ι → ι → ℝ) : Prop :=
  0 < ξ ∧
    (∀ x y z : ι, 0 ≤ D x y z) ∧
    (∀ x y z : ι, D x y z = D x z y) ∧
    (∀ x y : ι, D x y y = 0) ∧
    (∀ x y w z : ι, y ≠ x → w ≠ x → z ≠ x → D x y z ≤ D x y w + D x w z + ξ) ∧
    (∀ x y z : ι, x ≠ y → y ≠ z → x ≠ z → ξ < D y x z → ∀ w : ι, w ≠ x → D x y w = D x z w) ∧
    (∀ x z : ι, x ≠ z → {y : ι | y ≠ x ∧ y ≠ z ∧ ξ < D y x z}.Finite)

/-- Definitional unfolding of `Metric.IsStrongBBFDist`. -/
theorem isStrongBBFDist_def (ξ : ℝ) (D : ι → ι → ι → ℝ) :
    IsStrongBBFDist ξ D =
      (0 < ξ ∧
        (∀ x y z : ι, 0 ≤ D x y z) ∧
        (∀ x y z : ι, D x y z = D x z y) ∧
        (∀ x y : ι, D x y y = 0) ∧
        (∀ x y w z : ι, y ≠ x → w ≠ x → z ≠ x → D x y z ≤ D x y w + D x w z + ξ) ∧
        (∀ x y z : ι, x ≠ y → y ≠ z → x ≠ z → ξ < D y x z → ∀ w : ι, w ≠ x → D x y w = D x z w) ∧
        (∀ x z : ι, x ≠ z → {y : ι | y ≠ x ∧ y ≠ z ∧ ξ < D y x z}.Finite)) := rfl

@[simp, grind =] theorem isStrongBBFDist_iff {ξ : ℝ} {D : ι → ι → ι → ℝ} :
    IsStrongBBFDist ξ D ↔
      0 < ξ ∧
        (∀ x y z : ι, 0 ≤ D x y z) ∧
        (∀ x y z : ι, D x y z = D x z y) ∧
        (∀ x y : ι, D x y y = 0) ∧
        (∀ x y w z : ι, y ≠ x → w ≠ x → z ≠ x → D x y z ≤ D x y w + D x w z + ξ) ∧
        (∀ x y z : ι, x ≠ y → y ≠ z → x ≠ z → ξ < D y x z → ∀ w : ι, w ≠ x → D x y w = D x z w) ∧
        (∀ x z : ι, x ≠ z → {y : ι | y ≠ x ∧ y ≠ z ∧ ξ < D y x z}.Finite) := Iff.rfl

section StrongBBFAPI
variable {ξ : ℝ} {D : ι → ι → ι → ℝ}

/-- Positivity `0 < ξ` for `Metric.IsStrongBBFDist`. -/
theorem IsStrongBBFDist.xi_pos (h : IsStrongBBFDist ξ D) : 0 < ξ := h.1

/-- Nonnegativity `0 ≤ D x y z` for `Metric.IsStrongBBFDist`. -/
theorem IsStrongBBFDist.nonneg (h : IsStrongBBFDist ξ D) (x y z : ι) : 0 ≤ D x y z := h.2.1 x y z

/-- Symmetry `D x y z = D x z y` for `Metric.IsStrongBBFDist`. -/
theorem IsStrongBBFDist.comm (h : IsStrongBBFDist ξ D) (x y z : ι) : D x y z = D x z y :=
  h.2.2.1 x y z

/-- Diagonal vanishing `D x y y = 0` for `Metric.IsStrongBBFDist`. -/
theorem IsStrongBBFDist.self (h : IsStrongBBFDist ξ D) (x y : ι) : D x y y = 0 := h.2.2.2.1 x y

/-- Coarse triangle inequality `D x y z ≤ D x y w + D x w z + ξ` for `y, w, z ≠ x`. -/
theorem IsStrongBBFDist.triangle (h : IsStrongBBFDist ξ D) {x y w z : ι}
    (hy : y ≠ x) (hw : w ≠ x) (hz : z ≠ x) : D x y z ≤ D x y w + D x w z + ξ :=
  h.2.2.2.2.1 x y w z hy hw hz

/-- Strong Behrstock identity: if `ξ < D y x z` on distinct `x, y, z`, then `D x y w = D x z w`
for every `w ≠ x`. -/
theorem IsStrongBBFDist.strong_behrstock (h : IsStrongBBFDist ξ D) {x y z : ι}
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) (hgt : ξ < D y x z) {w : ι} (hwx : w ≠ x) :
    D x y w = D x z w :=
  h.2.2.2.2.2.1 x y z hxy hyz hxz hgt w hwx

/-- Special case `w = z` of Strong Behrstock: `ξ < D y x z` forces `D x y z = 0`. -/
theorem IsStrongBBFDist.eq_zero_of_gt (h : IsStrongBBFDist ξ D) {x y z : ι}
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) (hgt : ξ < D y x z) : D x y z = 0 := by
  rw [h.strong_behrstock hxy hyz hxz hgt hxz.symm, h.self]

/-- Finiteness of `{y | y ≠ x ∧ y ≠ z ∧ ξ < D y x z}` for `x ≠ z`. -/
theorem IsStrongBBFDist.finite_large (h : IsStrongBBFDist ξ D) {x z : ι} (hxz : x ≠ z) :
    {y : ι | y ≠ x ∧ y ≠ z ∧ ξ < D y x z}.Finite :=
  h.2.2.2.2.2.2 x z hxz

end StrongBBFAPI

/-- **BBF10 Theorem 3.1**: for any BBF projection system `Metric.IsBBFProjection θ π`, the modified
projection distance `Metric.bbfModDist θ π` satisfies `Metric.IsStrongBBFDist (10 * θ)`. -/
theorem IsBBFProjection.isStrongBBFDist_bbfModDist {θ : ℝ} {π : ∀ i : ι, ι → Set (X i)}
    (hBBF : IsBBFProjection θ π) :
    IsStrongBBFDist (10 * θ) (bbfModDist θ π) := by
  have hθ : 0 < θ := hBBF.theta_pos
  refine ⟨by linarith, bbfModDist_nonneg θ π, bbfModDist_comm θ π, bbfModDist_self θ π,
    ?_, ?_, ?_⟩
  · intro x y w z hy hw hz
    have h1 := bbfModDist_le_bbfDist θ π x y z
    have h2 := hBBF.bbfDist_sub_four_theta_le_bbfModDist hy hw
    have h3 := hBBF.bbfDist_sub_four_theta_le_bbfModDist hw hz
    have htri := hBBF.bbfDist_le_add hy hw hz
    linarith
  · intro x y z hxy hyz hxz hgt w hwx
    have hraw : 6 * θ < bbfDist π y x z := by
      linarith [bbfModDist_le_bbfDist θ π y x z]
    have heqv : bbfModEqvOn θ π x y z :=
      bbfModEqvOn_of_rel ⟨hxy.symm, hxz.symm, Or.inr (Or.inl hraw)⟩
    exact bbfModDist_congr_eqvOn hxy.symm hxz.symm hwx hwx heqv (bbfModEqvOn_refl _ _ _ _)
  · intro x z hxz
    refine (hBBF.finite_large_proj hxz).subset fun y ⟨hyx, hyz, hgt⟩ ↦ ?_
    exact ⟨hyx, hyz, by linarith [bbfModDist_le_bbfDist θ π y x z]⟩

end ModifiedDistance

/-! ### 3. Nontrivial Positive and Negative Witnesses for `Metric.IsStrongBBFDist` -/

section Witnesses

/-- Concrete positive `[Nontrivial]` witness: `Metric.bbfModDist 1 Metric.twoLineBBFProj` on
`Fin 2` satisfies `Metric.IsStrongBBFDist 10`. -/
theorem isStrongBBFDist_bbfModDist_twoLineBBFProj :
    IsStrongBBFDist 10 (bbfModDist 1 twoLineBBFProj) := by
  simpa using isBBFProjection_twoLineBBFProj.isStrongBBFDist_bbfModDist

/-- Concrete infinite-index positive `[Nontrivial]` witness: `Metric.bbfModDist (1 / 2)
Metric.intSignBBFProj` on `ℤ` satisfies `Metric.IsStrongBBFDist 5`. -/
theorem isStrongBBFDist_bbfModDist_intSignBBFProj :
    IsStrongBBFDist 5 (bbfModDist (1 / 2) intSignBBFProj) := by
  have h := isBBFProjection_intSignBBFProj.isStrongBBFDist_bbfModDist
  rwa [show (10 : ℝ) * (1 / 2) = 5 by norm_num] at h

/-- Negative `[Nontrivial]` witness: the constant function `D _ _ _ = 2 * ξ` on `Fin 3` fails
`Metric.IsStrongBBFDist ξ` (it violates diagonal vanishing `D x y y = 0`). -/
theorem not_isStrongBBFDist_const_fin_three (ξ : ℝ) :
    ¬ IsStrongBBFDist ξ (fun _ _ _ : Fin 3 ↦ 2 * ξ) := by
  intro h
  have h0 := h.self 0 0
  linarith [h.xi_pos]

/-- Negative `[Nontrivial]` witness on `Fin 3`: `Metric.bbfDist (threePointBehrstockFailProj ξ)`
satisfies symmetry and finiteness, yet fails `Metric.IsStrongBBFDist ξ` because Strong Behrstock
fails on `(0, 1, 2)`. -/
theorem not_isStrongBBFDist_threePointBehrstockFailProj (ξ : ℝ) :
    ¬ IsStrongBBFDist ξ (bbfDist (threePointBehrstockFailProj ξ)) := by
  intro h
  have hξ := h.xi_pos
  have hd (i j : Fin 3) (hi : i ≠ 2) (hj : j ≠ 2) :
      bbfDist (threePointBehrstockFailProj ξ) i j 2 = 2 * ξ := by
    simp [bbfDist_def, threePointBehrstockFailProj_apply, hi, hj, Metric.diam_pair, Real.dist_eq,
      abs_of_nonneg (mul_nonneg zero_le_two hξ.le)]
  have h012 : ξ < bbfDist (threePointBehrstockFailProj ξ) 1 0 2 := by
    rw [hd 1 0 (by decide) (by decide)]; linarith
  have hzero := h.eq_zero_of_gt (by decide : (0 : Fin 3) ≠ 1) (by decide : (1 : Fin 3) ≠ 2)
    (by decide : (0 : Fin 3) ≠ 2) h012
  rw [hd 0 1 (by decide) (by decide)] at hzero
  linarith

end Witnesses

end Metric
