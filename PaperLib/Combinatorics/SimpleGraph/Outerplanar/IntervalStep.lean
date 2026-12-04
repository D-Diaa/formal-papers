module

public import PaperLib.Combinatorics.SimpleGraph.Outerplanar.PrecoloredGluing
import PaperLib.Data.Finset.PairCounting

/-!
# Inductive Step Lemmas for Simultaneous Outerplanar Interval Extensions

Factors the inductive-step case analysis for boundary-constrained proper conflict-free interval list
extensions into modular theorems over stage-indexed induction hypotheses (`SimpleGraph.IntervalIHAt`
and `SimpleGraph.PrecoloredIHAt`):
- Sub-interval interior list-size transfer and left/right endpoint anchor gluing wrappers.
- **Case A** ($p_1 \not\sim_H m - 1$): equal-endpoint extension, Subcase A1, and Subcase A2 (via
  reversal `Fin.revPerm`).
- **Case B ($b \ne a$)**: Subcases B1, B2, and B3 for right-anchor and general forbidden-pair
  extensions.

## Main declarations

- `SimpleGraph.IntervalIHAt`, `SimpleGraph.PrecoloredIHAt`.
- `SimpleGraph.interval_step_case_A`, `SimpleGraph.interval_step_case_B_diff`.
-/

@[expose] public section

namespace SimpleGraph

section IntervalStep

open PaperLib.Finset
open PaperLib.SimpleGraph (ncard_neighborSet_comap_finSubinterval_le
  le_ncard_neighborSet_of_strictMono isChordlessInterval_of_comap_finSubinterval_one
  glueFinColoring isIntervalExtensionColoring_glue
  unique_neighbor_at_zero unique_neighbor_at_last)

variable {C : Type*}

/-- Stage-$m$ boundary-constrained interval-extension induction hypothesis over color type `C`
(carrying the sharp $m = 3$ bad-support refinement used in Subcase B0b). -/
def IntervalIHAt (C : Type*) (m : ℕ) : Prop :=
  3 ≤ m → ∀ (H : SimpleGraph (Fin m)), H.IsNoncrossingInterval →
    ∀ (L : Fin m → Finset C),
      (∀ p : Fin m, 0 < p.val → p.val + 1 < m → (H.neighborSet p).ncard + 2 ≤ (L p).card) →
      ((4 ≤ m → ∀ a ξ η : C, H.AdmitsIntervalExtension L a a ξ η) ∧
       (∀ a ξ : C,
         ((m = 5 ∧ H.IsChordlessInterval) →
           ∃ F : Finset C, F.card ≤ 1 ∧
             ∀ b : C, b ≠ a → b ∉ F → H.AdmitsIntervalExtension L a b ξ a) ∧
         (¬ (m = 5 ∧ H.IsChordlessInterval) →
           ∀ b : C, b ≠ a → H.AdmitsIntervalExtension L a b ξ a)) ∧
       (∀ a ξ : C,
         ((m = 4 ∧ H.IsChordlessInterval) →
           (∀ η : C, ∃ F : Finset C, F.card ≤ 1 ∧
             ∀ b : C, b ≠ a → b ∉ F → H.AdmitsIntervalExtension L a b ξ η) ∨
           (∃ η_star : C, ∃ T : Finset C, T.card ≤ 2 ∧
             (∀ b : C, b ≠ a → b ∉ T → H.AdmitsIntervalExtension L a b ξ η_star) ∧
             (∀ η : C, η ≠ η_star → ∀ b : C, b ≠ a → H.AdmitsIntervalExtension L a b ξ η))) ∧
         ((¬ (m = 4 ∧ H.IsChordlessInterval) ∧ m = 3) →
           ∃ E : Finset C, E.card ≤ 2 ∧
             ∀ η : C, ∃ F : Finset C, F.card ≤ 1 ∧ (η ∉ E → F = ∅) ∧
               ∀ b : C, b ≠ a → b ∉ F → H.AdmitsIntervalExtension L a b ξ η) ∧
         ((¬ (m = 4 ∧ H.IsChordlessInterval) ∧ m ≠ 3) →
           ∀ η : C, ∃ F : Finset C, F.card ≤ 1 ∧
             ∀ b : C, b ≠ a → b ∉ F → H.AdmitsIntervalExtension L a b ξ η)))

/-- Stage-$k$ single-vertex precolored outerplanar proper conflict-free list coloring hypothesis on
`Fin k` over color type `C`. -/
def PrecoloredIHAt (C : Type*) (k : ℕ) : Prop :=
  ∀ (G : SimpleGraph (Fin k)), G.IsOuterplanar → G.Connected →
    ∀ (v₀ : Fin k) (a₀ ξ₀ : C) (L : Fin k → Finset C),
      (∀ v : Fin k, v ≠ v₀ → (G.neighborSet v).ncard + 2 ≤ (L v).card) →
      ∃ c : Fin k → C, G.IsPrecoloredPCFListColoring L v₀ a₀ ξ₀ c

/-- Interior list-size condition transfers to `H.comap Fin.revPerm.toEmbedding`. -/
theorem list_cond_comap_revPerm {m : ℕ} {H : SimpleGraph (Fin m)} {L : Fin m → Finset C}
    (hL : ∀ p : Fin m, 0 < p.val → p.val + 1 < m → (H.neighborSet p).ncard + 2 ≤ (L p).card) :
    ∀ p : Fin m, 0 < p.val → p.val + 1 < m →
      ((H.comap Fin.revPerm.toEmbedding).neighborSet p).ncard + 2 ≤ ((L ∘ Fin.revPerm) p).card := by
  intro p hp0 hpm
  rw [ncard_neighborSet_comap_revPerm]
  exact hL p.rev (by simp [Fin.val_rev]; omega) (by simp [Fin.val_rev]; omega)

/-- Interior list-size condition transfers to any contiguous sub-interval `[s₀, s₀ + k - 1]`. -/
theorem list_cond_comap_finSubinterval {m s₀ k : ℕ} (hs : s₀ + k ≤ m)
    {H : SimpleGraph (Fin m)} {L : Fin m → Finset C}
    (hL : ∀ p : Fin m, 0 < p.val → p.val + 1 < m → (H.neighborSet p).ncard + 2 ≤ (L p).card) :
    ∀ p : Fin k, 0 < p.val → p.val + 1 < k →
      ((H.comap (finSubintervalOrderEmb hs).toEmbedding).neighborSet p).ncard + 2 ≤
        ((L ∘ finSubintervalOrderEmb hs) p).card := by
  intro p hp0 hpk
  have hle := ncard_neighborSet_comap_finSubinterval_le H hs p
  have hLp := hL (finSubintervalOrderEmb hs p)
    (by rw [finSubintervalOrderEmb_val]; omega) (by rw [finSubintervalOrderEmb_val]; omega)
  dsimp only [Function.comp_apply]
  omega

/-- Uniform right-anchor extractor from `IntervalIHAt`: produces `F` with `F.card ≤ 1` and
`(¬ (k = 5 ∧ H.IsChordlessInterval) → F = ∅)`. -/
theorem IntervalIHAt.right_anchor_uniform {k : ℕ} (ih : IntervalIHAt C k) (hk : 3 ≤ k)
    {H : SimpleGraph (Fin k)} (hH : H.IsNoncrossingInterval) {L : Fin k → Finset C}
    (hL : ∀ p : Fin k, 0 < p.val → p.val + 1 < k → (H.neighborSet p).ncard + 2 ≤ (L p).card)
    (a ξ : C) :
    ∃ F : Finset C, F.card ≤ 1 ∧ (¬ (k = 5 ∧ H.IsChordlessInterval) → F = ∅) ∧
      ∀ b : C, b ≠ a → b ∉ F → H.AdmitsIntervalExtension L a b ξ a := by
  obtain ⟨h2_pos, h2_neg⟩ := (ih hk H hH L hL).2.1 a ξ
  by_cases h5 : k = 5 ∧ H.IsChordlessInterval
  · obtain ⟨F, hF1, hF⟩ := h2_pos h5
    exact ⟨F, hF1, fun hn ↦ absurd h5 hn, hF⟩
  · exact ⟨∅, by simp, fun _ ↦ rfl, fun b hba _ ↦ h2_neg h5 b hba⟩

/-- Uniform `F.card ≤ 1` general extractor when `¬ (k = 4 ∧ H.IsChordlessInterval)`. -/
theorem IntervalIHAt.general_not_four {k : ℕ} (ih : IntervalIHAt C k) (hk : 3 ≤ k)
    {H : SimpleGraph (Fin k)} (hH : H.IsNoncrossingInterval)
    (hnot4 : ¬ (k = 4 ∧ H.IsChordlessInterval)) {L : Fin k → Finset C}
    (hL : ∀ p : Fin k, 0 < p.val → p.val + 1 < k → (H.neighborSet p).ncard + 2 ≤ (L p).card)
    (a ξ η : C) :
    ∃ F : Finset C, F.card ≤ 1 ∧
      ∀ b : C, b ≠ a → b ∉ F → H.AdmitsIntervalExtension L a b ξ η := by
  obtain ⟨_, h3_3, h3_gt⟩ := (ih hk H hH L hL).2.2 a ξ
  by_cases hk3 : k = 3
  · obtain ⟨_, _, hη⟩ := h3_3 ⟨hnot4, hk3⟩
    obtain ⟨F, hF1, _, hFb⟩ := hη η
    exact ⟨F, hF1, hFb⟩
  · exact h3_gt ⟨hnot4, hk3⟩ η

/-- Uniform sharp general extractor from `IntervalIHAt` for mutual anchoring (covering $k = 3$,
chordless $k = 4$, and all other $k \ge 3$). -/
theorem IntervalIHAt.general_sharp {k : ℕ} (ih : IntervalIHAt C k) (hk : 3 ≤ k)
    {H : SimpleGraph (Fin k)} (hH : H.IsNoncrossingInterval) {L : Fin k → Finset C}
    (hL : ∀ p : Fin k, 0 < p.val → p.val + 1 < k → (H.neighborSet p).ncard + 2 ≤ (L p).card)
    (a ξ : C) :
    (∃ η_star : C, ∃ T : Finset C, T.card ≤ 2 ∧
      (∀ b : C, b ≠ a → b ∉ T → H.AdmitsIntervalExtension L a b ξ η_star) ∧
      (∀ η : C, η ≠ η_star → ∀ b : C, b ≠ a → H.AdmitsIntervalExtension L a b ξ η)) ∨
    (k = 3 ∧ ∃ E : Finset C, E.card ≤ 2 ∧
      ∀ η : C, ∃ F : Finset C, F.card ≤ 1 ∧ (η ∉ E → F = ∅) ∧
        ∀ b : C, b ≠ a → b ∉ F → H.AdmitsIntervalExtension L a b ξ η) ∨
    (k ≠ 3 ∧ ∀ η : C, ∃ F : Finset C, F.card ≤ 1 ∧
      ∀ b : C, b ≠ a → b ∉ F → H.AdmitsIntervalExtension L a b ξ η) := by
  obtain ⟨h3_4, h3_3, h3_gt⟩ := (ih hk H hH L hL).2.2 a ξ
  by_cases h4 : k = 4 ∧ H.IsChordlessInterval
  · rcases h3_4 h4 with h3a | h3b
    · exact Or.inr (Or.inr ⟨by omega, h3a⟩)
    · exact Or.inl h3b
  · by_cases hk3 : k = 3
    · exact Or.inr (Or.inl ⟨hk3, h3_3 ⟨h4, hk3⟩⟩)
    · exact Or.inr (Or.inr ⟨hk3, h3_gt ⟨h4, hk3⟩⟩)

/-- Left-half coloring builder: either a 2-vertex edge coloring (`s = 1`) or an `(a, γ, ξ, ηL)`
extension on `[0..s]`. -/
theorem build_left_half {m s : ℕ} (hs1 : 1 ≤ s) (hsm : s + 2 ≤ m)
    {H : SimpleGraph (Fin m)} {L : Fin m → Finset C} {a γ ξ ηL : C}
    (h : s = 1 ∨ (H.comap (finSubintervalOrderEmb
      (show 0 + (s + 1) ≤ m by omega)).toEmbedding).AdmitsIntervalExtension
      (L ∘ finSubintervalOrderEmb (show 0 + (s + 1) ≤ m by omega)) a γ ξ ηL) :
    ∃ cL : Fin (s + 1) → C,
      (s = 1 ∧ cL ⟨0, by omega⟩ = a ∧ cL ⟨1, by omega⟩ = γ) ∨
      IsIntervalExtensionColoring
        (H.comap (finSubintervalOrderEmb (show 0 + (s + 1) ≤ m by omega)).toEmbedding)
        (L ∘ finSubintervalOrderEmb (show 0 + (s + 1) ≤ m by omega)) a γ ξ ηL cL := by
  rcases h with rfl | ⟨cL, hcL⟩
  · exact ⟨![a, γ], Or.inl ⟨rfl, rfl, rfl⟩⟩
  · exact ⟨cL, Or.inr hcL⟩

/-- Right-half coloring builder: either a 2-vertex edge coloring (`s + 2 = m`) or a `(γ, b, ξR, η)`
extension on `[s..m - 1]`. -/
theorem build_right_half {m s : ℕ} (hsm : s + 2 ≤ m)
    {H : SimpleGraph (Fin m)} {L : Fin m → Finset C} {γ b ξR η : C}
    (h : s + 2 = m ∨ (H.comap (finSubintervalOrderEmb
      (show s + (m - s) ≤ m by omega)).toEmbedding).AdmitsIntervalExtension
      (L ∘ finSubintervalOrderEmb (show s + (m - s) ≤ m by omega)) γ b ξR η) :
    ∃ cR : Fin (m - s) → C,
      (s + 2 = m ∧ cR ⟨0, by omega⟩ = γ ∧ cR ⟨1, by omega⟩ = b) ∨
      IsIntervalExtensionColoring
        (H.comap (finSubintervalOrderEmb (show s + (m - s) ≤ m by omega)).toEmbedding)
        (L ∘ finSubintervalOrderEmb (show s + (m - s) ≤ m by omega)) γ b ξR η cR := by
  rcases h with h2 | ⟨cR, hcR⟩
  · refine ⟨fun i ↦ if i.val = 0 then γ else b, Or.inl ⟨h2, by simp, by simp⟩⟩
  · exact ⟨cR, Or.inr hcR⟩

/-- High-level Way 1 wrapper: glues `[0..s]` (`ηL = a`) and `[s..m - 1]` (`ξR = a`) anchoring `s`
on `0` (color `a`). -/
theorem glue_anchor_zero {m s : ℕ} (hm : 4 ≤ m) (hs1 : 1 ≤ s) (hsm : s + 2 ≤ m)
    {H : SimpleGraph (Fin m)}
    (hsep : ∀ x y : Fin m, x.val < s → s < y.val → ¬ (x.val = 0 ∧ y.val + 1 = m) → ¬ H.Adj x y)
    (hadj0 : H.Adj ⟨0, by omega⟩ ⟨s, by omega⟩)
    {L : Fin m → Finset C} {a b γ ξ η : C}
    (hL_ext : s = 1 ∨ (H.comap (finSubintervalOrderEmb
      (show 0 + (s + 1) ≤ m by omega)).toEmbedding).AdmitsIntervalExtension
      (L ∘ finSubintervalOrderEmb (show 0 + (s + 1) ≤ m by omega)) a γ ξ a)
    (hR_ext : s + 2 = m ∨ (H.comap (finSubintervalOrderEmb
      (show s + (m - s) ≤ m by omega)).toEmbedding).AdmitsIntervalExtension
      (L ∘ finSubintervalOrderEmb (show s + (m - s) ≤ m by omega)) γ b a η)
    (hγL : γ ∈ L ⟨s, by omega⟩) (hγa : γ ≠ a) (hγξ : γ ≠ ξ)
    (hγm : H.Adj ⟨m - 1, by omega⟩ ⟨s, by omega⟩ → γ ≠ b ∧ γ ≠ η)
    (hba : H.Adj ⟨s, by omega⟩ ⟨m - 1, by omega⟩ → b ≠ a) :
    H.AdmitsIntervalExtension L a b ξ η := by
  obtain ⟨cL, hcL⟩ := build_left_half hs1 hsm hL_ext
  obtain ⟨cR, hcR⟩ := build_right_half hsm hR_ext
  exact ⟨glueFinColoring (by omega) cL cR,
    isIntervalExtensionColoring_glue hm hs1 hsm hsep hcL hcR hγL (fun _ ↦ ⟨hγa, hγξ⟩) hγm
      (unique_neighbor_at_zero hm hs1 hsm hcL hcR hadj0 hba)⟩

/-- High-level Way 2 wrapper: glues `[0..s]` (`ηL = b`) and `[s..m - 1]` (`ξR = b`) anchoring `s`
on `m - 1` (color `b`). -/
theorem glue_anchor_last {m s : ℕ} (hm : 4 ≤ m) (hs1 : 1 ≤ s) (hsm : s + 2 ≤ m)
    {H : SimpleGraph (Fin m)}
    (hsep : ∀ x y : Fin m, x.val < s → s < y.val → ¬ (x.val = 0 ∧ y.val + 1 = m) → ¬ H.Adj x y)
    (hadjm : H.Adj ⟨s, by omega⟩ ⟨m - 1, by omega⟩)
    {L : Fin m → Finset C} {a b γ ξ η : C}
    (hL_ext : s = 1 ∨ (H.comap (finSubintervalOrderEmb
      (show 0 + (s + 1) ≤ m by omega)).toEmbedding).AdmitsIntervalExtension
      (L ∘ finSubintervalOrderEmb (show 0 + (s + 1) ≤ m by omega)) a γ ξ b)
    (hR_ext : s + 2 = m ∨ (H.comap (finSubintervalOrderEmb
      (show s + (m - s) ≤ m by omega)).toEmbedding).AdmitsIntervalExtension
      (L ∘ finSubintervalOrderEmb (show s + (m - s) ≤ m by omega)) γ b b η)
    (hγL : γ ∈ L ⟨s, by omega⟩)
    (hγ0 : H.Adj ⟨0, by omega⟩ ⟨s, by omega⟩ → γ ≠ a ∧ γ ≠ ξ)
    (hγb : γ ≠ b) (hγη : γ ≠ η)
    (hab : H.Adj ⟨0, by omega⟩ ⟨s, by omega⟩ → a ≠ b) :
    H.AdmitsIntervalExtension L a b ξ η := by
  obtain ⟨cL, hcL⟩ := build_left_half hs1 hsm hL_ext
  obtain ⟨cR, hcR⟩ := build_right_half hsm hR_ext
  exact ⟨glueFinColoring (by omega) cL cR,
    isIntervalExtensionColoring_glue hm hs1 hsm hsep hcL hcR hγL hγ0 (fun _ ↦ ⟨hγb, hγη⟩)
      (unique_neighbor_at_last hm hs1 hsm hcL hcR hadjm hab)⟩

/-! ### Case A ($p_1 \not\sim_H m - 1$) -/

private lemma case_A_core {m s : ℕ} (hm : 4 ≤ m) (hs1 : 1 ≤ s) (hsm : s + 3 ≤ m)
    {H : SimpleGraph (Fin m)} (hH : H.IsNoncrossingInterval)
    (ih : ∀ k < m, IntervalIHAt C k)
    (hsep : ∀ x y : Fin m, x.val < s → s < y.val → ¬ (x.val = 0 ∧ y.val + 1 = m) → ¬ H.Adj x y)
    (hadj0 : H.Adj ⟨0, by omega⟩ ⟨s, by omega⟩)
    (hnot_adjm : ¬ H.Adj ⟨s, by omega⟩ ⟨m - 1, by omega⟩)
    {L : Fin m → Finset C}
    (hL : ∀ p : Fin m, 0 < p.val → p.val + 1 < m → (H.neighborSet p).ncard + 2 ≤ (L p).card) :
    (∀ a ξ η : C, H.AdmitsIntervalExtension L a a ξ η) ∧
    (4 ≤ m - s →
      ¬ (m - s = 4 ∧ (H.comap (finSubintervalOrderEmb
          (show s + (m - s) ≤ m by omega)).toEmbedding).IsChordlessInterval) →
      ∀ a b ξ η : C, b ≠ a → H.AdmitsIntervalExtension L a b ξ η) := by
  classical
  let embL := finSubintervalOrderEmb (show 0 + (s + 1) ≤ m by omega)
  let embR := finSubintervalOrderEmb (show s + (m - s) ≤ m by omega)
  let I₀ := H.comap embL.toEmbedding
  let I₁ := H.comap embR.toEmbedding
  have hI₁_nc : I₁.IsNoncrossingInterval := hH.comap_finSubinterval (by omega) (by omega)
  have hI₁_L := list_cond_comap_finSubinterval (show s + (m - s) ≤ m by omega) hL
  have exists_S₁ : ∀ a ξ : C, ∃ S₁ : Finset C, 2 ≤ S₁.card ∧
      ∀ γ ∈ S₁, γ ∈ L ⟨s, by omega⟩ ∧ γ ≠ a ∧ γ ≠ ξ ∧
        (s = 1 ∨ I₀.AdmitsIntervalExtension (L ∘ embL) a γ ξ a) := by
    intro a ξ
    by_cases hs_eq1 : s = 1
    · subst hs_eq1
      have hdeg2 : 2 ≤ (H.neighborSet ⟨1, by omega⟩).ncard :=
        le_ncard_neighborSet_of_strictMono ![⟨0, by omega⟩, ⟨2, by omega⟩]
          (Fin.strictMono_iff_lt_succ.mpr fun
            | ⟨0, _⟩ => by rw [Fin.lt_def]; dsimp; omega)
          (fun
            | ⟨0, _⟩ => hadj0.symm
            | ⟨1, _⟩ => hH.adj_succ ⟨1, by omega⟩ (by dsimp; omega))
      have hLs : 4 ≤ (L ⟨1, by omega⟩).card := by
        have := hL ⟨1, by omega⟩ (by dsimp; omega) (by dsimp; omega); omega
      refine ⟨L ⟨1, by omega⟩ \ {a, ξ},
        card_sdiff_ge_of_le hLs Finset.card_le_two, fun γ hγ ↦ ?_⟩
      obtain ⟨hγL, hγ_not⟩ := Finset.mem_sdiff.mp hγ
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hγ_not
      exact ⟨hγL, hγ_not.1, hγ_not.2, Or.inl rfl⟩
    · have hs2 : 2 ≤ s := by omega
      have hI₀_nc : I₀.IsNoncrossingInterval := hH.comap_finSubinterval (by omega) (by omega)
      have hI₀_L := list_cond_comap_finSubinterval (show 0 + (s + 1) ≤ m by omega) hL
      obtain ⟨FQ, hFQ1, _, hFQ⟩ :=
        (ih (s + 1) (by omega)).right_anchor_uniform (by omega) hI₀_nc hI₀_L a ξ
      have hdeg3 : 3 ≤ (H.neighborSet ⟨s, by omega⟩).ncard := by
        have hprev : H.Adj ⟨s, by omega⟩ ⟨s - 1, by omega⟩ := by
          have hstep := hH.adj_succ ⟨s - 1, by omega⟩ (by dsimp; omega)
          have heq : (⟨s - 1 + 1, by omega⟩ : Fin m) = ⟨s, by omega⟩ := Fin.ext (by dsimp; omega)
          exact (heq ▸ hstep).symm
        exact le_ncard_neighborSet_of_strictMono
          ![⟨0, by omega⟩, ⟨s - 1, by omega⟩, ⟨s + 1, by omega⟩]
          (Fin.strictMono_iff_lt_succ.mpr fun
            | ⟨0, _⟩ => by rw [Fin.lt_def]; dsimp; omega
            | ⟨1, _⟩ => by rw [Fin.lt_def]; dsimp; omega)
          (fun
            | ⟨0, _⟩ => hadj0.symm
            | ⟨1, _⟩ => hprev
            | ⟨2, _⟩ => hH.adj_succ ⟨s, by omega⟩ (by dsimp; omega))
      have hLs : 5 ≤ (L ⟨s, by omega⟩).card := by
        have := hL ⟨s, by omega⟩ (by dsimp; omega) (by dsimp; omega); omega
      have hbad_le : ({a, ξ} ∪ FQ).card ≤ 3 := by
        have := Finset.card_union_le ({a, ξ} : Finset C) FQ
        have := Finset.card_le_two (a := a) (b := ξ); omega
      refine ⟨L ⟨s, by omega⟩ \ ({a, ξ} ∪ FQ),
        card_sdiff_ge_of_le hLs hbad_le, fun γ hγ ↦ ?_⟩
      obtain ⟨hγL, hγ_not⟩ := Finset.mem_sdiff.mp hγ
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hγ_not
      exact ⟨hγL, hγ_not.1.1, hγ_not.1.2, Or.inr (hFQ γ hγ_not.1.1 hγ_not.2)⟩
  refine ⟨fun a ξ η ↦ ?_, fun hms4 hnot4 a b ξ η hba ↦ ?_⟩
  · obtain ⟨S₁, hS₁_card, hS₁_spec⟩ := exists_S₁ a ξ
    obtain ⟨F₁, hF₁_card, _, hF₁⟩ := (ih (m - s) (by omega)).right_anchor_uniform (by omega)
      hI₁_nc.comap_revPerm (list_cond_comap_revPerm hI₁_L) a η
    obtain ⟨γ, hγS₁, hγF₁⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := F₁) (t := S₁) (by omega)
    obtain ⟨hγL, hγa, hγξ, hL_ext⟩ := hS₁_spec γ hγS₁
    have hR_rev := hF₁ γ hγa hγF₁
    have hR : I₁.AdmitsIntervalExtension (L ∘ embR) γ a a η :=
      (admitsIntervalExtension_comap_revPerm_iff I₁ (L ∘ embR) γ a a η).mp hR_rev
    exact glue_anchor_zero hm hs1 (by omega) hsep hadj0 hL_ext (Or.inr hR) hγL hγa hγξ
      (fun hm' ↦ absurd hm'.symm hnot_adjm) (fun hm' ↦ absurd hm' hnot_adjm)
  · obtain ⟨S₁, hS₁_card, hS₁_spec⟩ := exists_S₁ a ξ
    by_cases hbS₁ : b ∈ S₁
    · obtain ⟨hbL, _, hbξ, hL_ext⟩ := hS₁_spec b hbS₁
      have hR : I₁.AdmitsIntervalExtension (L ∘ embR) b b a η :=
        ((ih (m - s) (by omega)) (by omega) I₁ hI₁_nc (L ∘ embR) hI₁_L).1 hms4 b a η
      exact glue_anchor_zero hm hs1 (by omega) hsep hadj0 hL_ext (Or.inr hR) hbL hba hbξ
        (fun hm' ↦ absurd hm'.symm hnot_adjm) (fun _ ↦ hba)
    · have hnot4_rev : ¬ (m - s = 4 ∧ (I₁.comap Fin.revPerm.toEmbedding).IsChordlessInterval) := by
        rwa [isChordlessInterval_comap_revPerm_iff]
      obtain ⟨F₁, hF₁_card, hF₁⟩ := (ih (m - s) (by omega)).general_not_four (by omega)
        hI₁_nc.comap_revPerm hnot4_rev (list_cond_comap_revPerm hI₁_L) b η a
      obtain ⟨γ, hγS₁, hγF₁⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (s := F₁) (t := S₁) (by omega)
      have hγb : γ ≠ b := fun h ↦ hbS₁ (h ▸ hγS₁)
      obtain ⟨hγL, hγa, hγξ, hL_ext⟩ := hS₁_spec γ hγS₁
      have hR_rev := hF₁ γ hγb hγF₁
      have hR : I₁.AdmitsIntervalExtension (L ∘ embR) γ b a η :=
        (admitsIntervalExtension_comap_revPerm_iff I₁ (L ∘ embR) γ b a η).mp hR_rev
      exact glue_anchor_zero hm hs1 (by omega) hsep hadj0 hL_ext (Or.inr hR) hγL hγa hγξ
        (fun hm' ↦ absurd hm'.symm hnot_adjm) (fun _ ↦ hba)

/-- **Inductive Step — Case A ($p_1 \not\sim_H m - 1$)**: establishes (1), (2), and (3) whenever
$(m, H)$ is neither chordless $m = 4$ nor chordless $m = 5$ and $p_1 \not\sim_H m - 1$. -/
theorem interval_step_case_A {m : ℕ} (hm : 4 ≤ m)
    {H : SimpleGraph (Fin m)} (hH : H.IsNoncrossingInterval)
    (hnot4 : ¬ (m = 4 ∧ H.IsChordlessInterval))
    (hnot5 : ¬ (m = 5 ∧ H.IsChordlessInterval))
    (ih : ∀ k < m, IntervalIHAt C k)
    {p₁ : Fin m} (hp₁_1 : 1 ≤ p₁.val) (hp₁_le : p₁.val + 2 ≤ m)
    (hadj0 : H.Adj ⟨0, by omega⟩ p₁)
    (hmax : ∀ y : Fin m, p₁.val < y.val → y.val + 1 < m → ¬ H.Adj ⟨0, by omega⟩ y)
    (hsep : ∀ x y : Fin m, x.val < p₁.val → p₁.val < y.val →
      ¬ (x.val = 0 ∧ y.val + 1 = m) → ¬ H.Adj x y)
    (hnot_adjm : ¬ H.Adj p₁ ⟨m - 1, by omega⟩)
    {L : Fin m → Finset C}
    (hL : ∀ p : Fin m, 0 < p.val → p.val + 1 < m → (H.neighborSet p).ncard + 2 ≤ (L p).card) :
    (∀ a ξ η : C, H.AdmitsIntervalExtension L a a ξ η) ∧
    (∀ a b ξ η : C, b ≠ a → H.AdmitsIntervalExtension L a b ξ η) := by
  have hp₁_3 : p₁.val + 3 ≤ m := by
    by_contra hlt
    have heq : p₁.val + 1 = m - 1 := by omega
    have hadj_succ := hH.adj_succ p₁ (by omega)
    have hfin : (⟨p₁.val + 1, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext heq
    exact hnot_adjm (hfin ▸ hadj_succ)
  have hadj0' : H.Adj ⟨0, by omega⟩ ⟨p₁.val, p₁.isLt⟩ := hadj0
  have hcore := case_A_core hm hp₁_1 hp₁_3 hH ih hsep hadj0' hnot_adjm hL
  refine ⟨hcore.1, fun a b ξ η hba ↦ ?_⟩
  let embR := finSubintervalOrderEmb (show p₁.val + (m - p₁.val) ≤ m by omega)
  by_cases hA1 : 4 ≤ m - p₁.val ∧
      ¬ (m - p₁.val = 4 ∧ (H.comap embR.toEmbedding).IsChordlessInterval)
  · exact hcore.2 hA1.1 hA1.2 a b ξ η hba
  · have hA2 : m - p₁.val = 3 ∨
        (m - p₁.val = 4 ∧ (H.comap embR.toEmbedding).IsChordlessInterval) := by
      by_cases hm3 : m - p₁.val = 3
      · exact Or.inl hm3
      · right
        have h4 : 4 ≤ m - p₁.val := by omega
        have hch : m - p₁.val = 4 ∧ (H.comap embR.toEmbedding).IsChordlessInterval := by
          by_contra hn
          exact hA1 ⟨h4, hn⟩
        exact hch
    have hp₁_ge2 : 2 ≤ p₁.val := by
      by_contra hlt2
      have hp1 : p₁.val = 1 := by omega
      have hnot_1m : ¬ H.Adj ⟨1, by omega⟩ ⟨m - 1, by omega⟩ := by
        have hp_eq : (⟨1, by omega⟩ : Fin m) = p₁ := Fin.ext hp1.symm
        rwa [hp_eq]
      have hmax1 : ∀ y : Fin m, 1 < y.val → y.val + 1 < m → ¬ H.Adj ⟨0, by omega⟩ y :=
        fun y hy1 hym ↦ hmax y (by omega) hym
      have hsub_ch : (H.comap (finSubintervalOrderEmb (a := 1) (k := m - 1)
          (by omega)).toEmbedding).IsChordlessInterval := by
        intro i j hij hnot hadj
        rcases hA2 with hm3 | ⟨_, hch1⟩
        · have := i.isLt; have := j.isLt; omega
        · have hadj' : (H.comap embR.toEmbedding).Adj
              ⟨i.val, by have := i.isLt; omega⟩ ⟨j.val, by have := j.isLt; omega⟩ := by
            change H.Adj ⟨p₁.val + i.val, _⟩ ⟨p₁.val + j.val, _⟩
            have hi' : (⟨p₁.val + i.val, by have := i.isLt; omega⟩ : Fin m) =
                ⟨1 + i.val, by have := i.isLt; omega⟩ := Fin.ext (by dsimp; omega)
            have hj' : (⟨p₁.val + j.val, by have := j.isLt; omega⟩ : Fin m) =
                ⟨1 + j.val, by have := j.isLt; omega⟩ := Fin.ext (by dsimp; omega)
            rwa [hi', hj']
          exact hch1 ⟨i.val, by have := i.isLt; omega⟩ ⟨j.val, by have := j.isLt; omega⟩
            hij (by dsimp; omega) hadj'
      have hch : H.IsChordlessInterval :=
        isChordlessInterval_of_comap_finSubinterval_one hm hmax1 hnot_1m hsub_ch
      rcases hA2 with hm3 | ⟨hm4, _⟩
      · exact hnot4 ⟨by omega, hch⟩
      · exact hnot5 ⟨by omega, hch⟩
    have hm5 : 5 ≤ m := by omega
    let H' := H.comap Fin.revPerm.toEmbedding
    have hH' : H'.IsNoncrossingInterval := hH.comap_revPerm
    have hm_no_int : ∀ z : Fin m, 0 < z.val → z.val + 2 < m → ¬ H.Adj z ⟨m - 1, by omega⟩ := by
      intro z hz0 hzm hadj_zm
      rcases lt_trichotomy z.val p₁.val with hlt | heq | hgt
      · exact hsep z ⟨m - 1, by omega⟩ hlt (by dsimp; omega) (by dsimp; omega) hadj_zm
      · have hz_eq : z = p₁ := Fin.ext heq
        exact hnot_adjm (hz_eq ▸ hadj_zm)
      · rcases hA2 with hm3 | ⟨hm4, hch1⟩
        · omega
        · have hz_p1 : z.val = p₁.val + 1 := by omega
          have hadj_I1 : (H.comap embR.toEmbedding).Adj ⟨1, by omega⟩ ⟨3, by omega⟩ := by
            change H.Adj ⟨p₁.val + 1, _⟩ ⟨p₁.val + 3, _⟩
            have h1 : (⟨p₁.val + 1, by omega⟩ : Fin m) = z := Fin.ext hz_p1.symm
            have h2 : (⟨p₁.val + 3, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rwa [h1, h2]
          exact hch1 ⟨1, by omega⟩ ⟨3, by omega⟩ (by dsimp; omega) (by dsimp; omega) hadj_I1
    have hsep' : ∀ x y : Fin m, x.val < 1 → 1 < y.val →
        ¬ (x.val = 0 ∧ y.val + 1 = m) → ¬ H'.Adj x y := by
      intro x y hx1 hy1 hnot hadj'
      have hx0 : x.val = 0 := by omega
      have hy_lt : y.val + 1 < m := by have := y.isLt; omega
      have hrev_x : x.rev = ⟨m - 1, by omega⟩ := Fin.ext (by simp [Fin.val_rev, hx0])
      have hadj_H : H.Adj y.rev x.rev := hadj'.symm
      rw [hrev_x] at hadj_H
      exact hm_no_int y.rev (by simp [Fin.val_rev]; omega) (by simp [Fin.val_rev]; omega) hadj_H
    have hnot_adjm' : ¬ H'.Adj ⟨1, by omega⟩ ⟨m - 1, by omega⟩ := by
      intro hadj'
      have hadj_H : H.Adj (⟨m - 1, by omega⟩ : Fin m).rev (⟨1, by omega⟩ : Fin m).rev := hadj'.symm
      have h0 : (⟨m - 1, by omega⟩ : Fin m).rev = ⟨0, by omega⟩ :=
        Fin.ext (by simp [Fin.val_rev]; omega)
      have hm2 : (⟨1, by omega⟩ : Fin m).rev = ⟨m - 2, by omega⟩ :=
        Fin.ext (by simp [Fin.val_rev])
      rw [h0, hm2] at hadj_H
      exact hmax ⟨m - 2, by omega⟩ (by dsimp; omega) (by dsimp; omega) hadj_H
    have hnot4' : ¬ (m - 1 = 4 ∧ (H'.comap (finSubintervalOrderEmb
        (show 1 + (m - 1) ≤ m by omega)).toEmbedding).IsChordlessInterval) := by
      rintro ⟨hm1_4, hch'⟩
      have hm_eq5 : m = 5 := by omega
      have hp1_eq2 : p₁.val = 2 := by omega
      have hadj_ch : (H'.comap (finSubintervalOrderEmb
          (show 1 + (m - 1) ≤ m by omega)).toEmbedding).Adj ⟨1, by omega⟩ ⟨3, by omega⟩ := by
        change H.Adj (Fin.rev ⟨1 + 1, by omega⟩) (Fin.rev ⟨1 + 3, by omega⟩)
        have h2 : (Fin.rev (⟨2, by omega⟩ : Fin m)) = p₁ :=
          Fin.ext (by simp [Fin.val_rev]; omega)
        have h4 : (Fin.rev (⟨4, by omega⟩ : Fin m)) = ⟨0, by omega⟩ :=
          Fin.ext (by simp [Fin.val_rev]; omega)
        change H.Adj (Fin.rev (⟨2, by omega⟩ : Fin m)) (Fin.rev (⟨4, by omega⟩ : Fin m))
        rw [h2, h4]
        exact hadj0.symm
      exact hch' ⟨1, by omega⟩ ⟨3, by omega⟩ (by dsimp; omega) (by dsimp; omega) hadj_ch
    have hrev_ext := (case_A_core hm (s := 1) le_rfl (by omega) hH' ih hsep'
      (hH'.adj_succ ⟨0, by omega⟩ (by dsimp; omega)) hnot_adjm'
      (list_cond_comap_revPerm hL)).2 (by omega) hnot4' b a η ξ hba.symm
    exact (admitsIntervalExtension_comap_revPerm_iff H L a b ξ η).mp hrev_ext

/-! ### Case B ($p_1 \sim_H m - 1$), Parts (2) and (3) ($b \ne a$) -/

private lemma chordless_five_right_swap_step {m s : ℕ} (hm : 4 ≤ m) (hs1 : 1 ≤ s)
    (hms5 : m - s = 5) {H : SimpleGraph (Fin m)} (hH : H.IsNoncrossingInterval)
    (hsep : ∀ x y : Fin m, x.val < s → s < y.val → ¬ (x.val = 0 ∧ y.val + 1 = m) → ¬ H.Adj x y)
    (hadj0 : H.Adj ⟨0, by omega⟩ ⟨s, by omega⟩)
    (hch1 : (H.comap (finSubintervalOrderEmb
      (show s + (m - s) ≤ m by omega)).toEmbedding).IsChordlessInterval)
    {L : Fin m → Finset C}
    (hL : ∀ p : Fin m, 0 < p.val → p.val + 1 < m → (H.neighborSet p).ncard + 2 ≤ (L p).card)
    {a ξ η : C} {S : Finset C} (hS2 : 2 ≤ S.card)
    (hS_spec : ∀ γ ∈ S, γ ∈ L ⟨s, by omega⟩ ∧ γ ≠ a ∧ γ ≠ ξ ∧ γ ≠ η ∧
      (s = 1 ∨ (H.comap (finSubintervalOrderEmb
        (show 0 + (s + 1) ≤ m by omega)).toEmbedding).AdmitsIntervalExtension
        (L ∘ finSubintervalOrderEmb (show 0 + (s + 1) ≤ m by omega)) a γ ξ a)) :
    ∃ F : Finset C, F.card ≤ 1 ∧
      ∀ b : C, b ≠ a → b ∉ F → H.AdmitsIntervalExtension L a b ξ η := by
  classical
  let embR := finSubintervalOrderEmb (show s + (m - s) ≤ m by omega)
  let e5 : Fin 5 ≃ Fin (m - s) := finCongr hms5.symm
  let emb5 := finSubintervalOrderEmb (show s + 5 ≤ m by omega)
  have hemb5_eq : ∀ x : Fin 5, emb5 x = embR (e5 x) :=
    fun x ↦ Fin.ext (by simp [emb5, embR, e5, finSubintervalOrderEmb_val])
  let J5 := (H.comap emb5.toEmbedding).comap Fin.revPerm.toEmbedding
  let LJ5 : Fin 5 → Finset C := (L ∘ emb5) ∘ Fin.revPerm
  have hJ5_nc : J5.IsNoncrossingInterval :=
    (hH.comap_finSubinterval (by decide) (show s + 5 ≤ m by omega)).comap_revPerm
  have hJ5_ch : J5.IsChordlessInterval := by
    refine IsChordlessInterval.comap_revPerm fun i j hij hnot hadj ↦ ?_
    have hadj' : (H.comap embR.toEmbedding).Adj (e5 i) (e5 j) := by
      change H.Adj (embR (e5 i)) (embR (e5 j))
      rwa [← hemb5_eq i, ← hemb5_eq j]
    exact hch1 (e5 i) (e5 j) (by simp [e5]; omega) (by simp [e5]; omega) hadj'
  have hLJ5_4 : ∀ i : Fin 5, 0 < i.val → i.val + 1 < 5 → 4 ≤ (LJ5 i).card := by
    intro i hi0 hi5
    have hrev_i : 0 < i.rev.val ∧ i.rev.val + 1 < 5 := by simp [Fin.val_rev]; omega
    let p : Fin (m - s) := e5 i.rev
    have hp0 : 0 < p.val := by simp [p, e5]; omega
    have hpm : p.val + 1 < m - s := by simp [p, e5]; omega
    have hR_nc := hH.comap_finSubinterval (show 2 ≤ m - s by omega)
      (show s + (m - s) ≤ m by omega)
    have hdeg2 : 2 ≤ ((H.comap embR.toEmbedding).neighborSet p).ncard := by
      rw [hR_nc.ncard_neighborSet_interior_of_isChordlessInterval hch1 hp0 hpm]
    have hLp := list_cond_comap_finSubinterval (show s + (m - s) ≤ m by omega) hL p hp0 hpm
    have heq_p : LJ5 i = L (embR p) := by
      change L (emb5 i.rev) = L (embR p)
      rw [hemb5_eq i.rev]
    rw [heq_p]
    dsimp only [Function.comp_apply, embR] at hdeg2 hLp ⊢
    omega
  have anchor_with : ∀ {b γ : C}, b ≠ a → γ ∈ S → γ ≠ b →
      J5.AdmitsIntervalExtension LJ5 b γ η a → H.AdmitsIntervalExtension L a b ξ η := by
    intro b γ hba hγS hγb hJ5
    obtain ⟨hγL, hγa, hγξ, hγη, hL_ext⟩ := hS_spec γ hγS
    have h5_fwd : (H.comap emb5.toEmbedding).AdmitsIntervalExtension (L ∘ emb5) γ b a η :=
      (admitsIntervalExtension_comap_revPerm_iff _ _ γ b a η).mp hJ5
    obtain ⟨c5, hc5⟩ := h5_fwd
    let cR : Fin (m - s) → C := c5 ∘ e5.symm
    have hemb_symm : ∀ z : Fin (m - s), emb5 (e5.symm z) = embR z :=
      fun z ↦ (hemb5_eq (e5.symm z)).trans (congrArg embR (e5.apply_symm_apply z))
    have hR_ext : (H.comap embR.toEmbedding).AdmitsIntervalExtension (L ∘ embR) γ b a η := by
      refine ⟨cR, ?_⟩
      rw [isIntervalExtensionColoring_iff_existsUnique] at hc5 ⊢
      rcases hc5 with ⟨_, h0, hm1, hL5, hprop5, huniq5, hξ5, hη5⟩
      refine ⟨by omega,
        fun p hp0 ↦ h0 (e5.symm p) (by simp [e5, hp0]),
        fun p hpm ↦ hm1 (e5.symm p) (by simp [e5]; omega),
        fun p hp0 hpm ↦ by
          have := hL5 (e5.symm p) (by simp [e5, hp0]) (by simp [e5]; omega)
          simpa [cR, Function.comp_apply, hemb_symm] using this,
        fun x y hxy hn1 hn2 ↦ hprop5 (e5.symm x) (e5.symm y)
          (by change H.Adj (emb5 _) (emb5 _); rwa [hemb_symm, hemb_symm])
          (by simp [e5]; omega) (by simp [e5]; omega),
        fun p hp0 hpm ⟨u, hpu⟩ ↦ ?_,
        fun z p hz0 hp0 hpm hzp ↦ hξ5 (e5.symm z) (e5.symm p) (by simp [e5, hz0])
          (by simp [e5, hp0]) (by simp [e5]; omega)
          (by change H.Adj (emb5 _) (emb5 _); rwa [hemb_symm, hemb_symm]),
        fun z p hzm hp0 hpm hzp ↦ hη5 (e5.symm z) (e5.symm p) (by simp [e5]; omega)
          (by simp [e5, hp0]) (by simp [e5]; omega)
          (by change H.Adj (emb5 _) (emb5 _); rwa [hemb_symm, hemb_symm])⟩
      obtain ⟨α, w, ⟨hpw, hcw⟩, hw_uniq⟩ := huniq5 (e5.symm p) (by simp [e5, hp0])
        (by simp [e5]; omega) ⟨e5.symm u,
          by change H.Adj (emb5 _) (emb5 _); rwa [hemb_symm, hemb_symm]⟩
      refine ⟨α, e5 w, ⟨?_, by simp [cR, hcw]⟩, fun y ⟨hpy, hcy⟩ ↦ ?_⟩
      · change H.Adj (embR p) (embR (e5 w))
        rw [← hemb_symm p, ← hemb5_eq w]
        exact hpw
      · have hy : e5.symm y = w := hw_uniq (e5.symm y)
          ⟨by change H.Adj (emb5 _) (emb5 _); rwa [hemb_symm, hemb_symm], hcy⟩
        simpa using congrArg e5 hy
    exact glue_anchor_zero hm hs1 (by omega) hsep hadj0 hL_ext (Or.inr hR_ext) hγL hγa hγξ
      (fun _ ↦ ⟨hγb, hγη⟩) (fun _ ↦ hba)
  have two_choices : ∀ {b : C}, b ≠ a → 2 ≤ (S \ {b}).card →
      H.AdmitsIntervalExtension L a b ξ η := by
    intro b hba hcard2
    obtain ⟨FJ, hFJ1, hFJ⟩ := hJ5_nc.admitsIntervalExtension_five_chordless_general hJ5_ch
      (hLJ5_4 1 (by decide) (by decide)) (hLJ5_4 2 (by decide) (by decide))
      (hLJ5_4 3 (by decide) (by decide)) b η a
    obtain ⟨γ, hγSb, hγFJ⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := FJ) (t := S \ {b}) (by omega)
    obtain ⟨hγS, hγb⟩ := Finset.mem_sdiff.mp hγSb
    have hγ_ne_b : γ ≠ b := Finset.notMem_singleton.mp hγb
    exact anchor_with hba hγS hγ_ne_b (hFJ γ hγ_ne_b hγFJ)
  by_cases hS3 : 3 ≤ S.card
  · exact ⟨∅, by simp, fun b hba _ ↦
      two_choices hba (card_sdiff_ge_of_le hS3 (Finset.card_singleton b).le)⟩
  · have hS_eq2 : S.card = 2 := by omega
    obtain ⟨u, v, huv, hS_uv⟩ := Finset.card_eq_two.mp hS_eq2
    have huS : u ∈ S := hS_uv ▸ Finset.mem_insert_self u {v}
    have hvS : v ∈ S := hS_uv ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
    have huη : u ≠ η := (hS_spec u huS).2.2.2.1
    rcases hJ5_nc.admitsIntervalExtension_five_chordless_swap hJ5_ch
        (hLJ5_4 1 (by decide) (by decide)) (hLJ5_4 2 (by decide) (by decide))
        (hLJ5_4 3 (by decide) (by decide)) huv huη with huv_ok | hvu_ok
    · refine ⟨{v}, (Finset.card_singleton v).le, fun b hba hbv ↦ ?_⟩
      by_cases hbS : b ∈ S
      · rw [hS_uv, Finset.mem_insert, Finset.mem_singleton] at hbS
        rcases hbS with rfl | rfl
        · exact anchor_with hba hvS huv.symm huv_ok
        · exact absurd (Finset.mem_singleton_self b) hbv
      · have hSb : S \ {b} = S :=
          Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_singleton_right.mpr hbS)
        exact two_choices hba (by rw [hSb]; omega)
    · refine ⟨{u}, (Finset.card_singleton u).le, fun b hba hbu ↦ ?_⟩
      by_cases hbS : b ∈ S
      · rw [hS_uv, Finset.mem_insert, Finset.mem_singleton] at hbS
        rcases hbS with rfl | rfl
        · exact absurd (Finset.mem_singleton_self b) hbu
        · exact anchor_with hba huS huv hvu_ok
      · have hSb : S \ {b} = S :=
          Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_singleton_right.mpr hbS)
        exact two_choices hba (by rw [hSb]; omega)

/-- **Inductive Step — Case B ($p_1 \sim_H m - 1$), Parts (2) and (3) ($b \ne a$)** for $(m, H)$
neither chordless $m = 4$ nor chordless $m = 5$. -/
theorem interval_step_case_B_diff {m : ℕ} (hm : 4 ≤ m)
    {H : SimpleGraph (Fin m)} (hH : H.IsNoncrossingInterval)
    (ih : ∀ k < m, IntervalIHAt C k)
    {p₁ : Fin m} (hp₁_1 : 1 ≤ p₁.val) (hp₁_le : p₁.val + 2 ≤ m)
    (hadj0 : H.Adj ⟨0, by omega⟩ p₁)
    (hsep : ∀ x y : Fin m, x.val < p₁.val → p₁.val < y.val →
      ¬ (x.val = 0 ∧ y.val + 1 = m) → ¬ H.Adj x y)
    (hadjm : H.Adj p₁ ⟨m - 1, by omega⟩)
    {L : Fin m → Finset C}
    (hL : ∀ p : Fin m, 0 < p.val → p.val + 1 < m → (H.neighborSet p).ncard + 2 ≤ (L p).card) :
    (∀ a b ξ : C, b ≠ a → H.AdmitsIntervalExtension L a b ξ a) ∧
    (∀ a ξ η : C, ∃ F : Finset C, F.card ≤ 1 ∧
      ∀ b : C, b ≠ a → b ∉ F → H.AdmitsIntervalExtension L a b ξ η) := by
  classical
  let s := p₁.val
  have hadj0' : H.Adj ⟨0, by omega⟩ ⟨s, by omega⟩ := hadj0
  have hadjm' : H.Adj ⟨s, by omega⟩ ⟨m - 1, by omega⟩ := hadjm
  let embL := finSubintervalOrderEmb (show 0 + (s + 1) ≤ m by omega)
  let embR := finSubintervalOrderEmb (show s + (m - s) ≤ m by omega)
  let I₀ := H.comap embL.toEmbedding
  let I₁ := H.comap embR.toEmbedding
  by_cases hs2 : 2 ≤ s
  · have hI₀_nc : I₀.IsNoncrossingInterval := hH.comap_finSubinterval (by omega) (by omega)
    have hI₀_L := list_cond_comap_finSubinterval (show 0 + (s + 1) ≤ m by omega) hL
    have hprev : H.Adj ⟨s, by omega⟩ ⟨s - 1, by omega⟩ := by
      have hstep := hH.adj_succ ⟨s - 1, by omega⟩ (by dsimp; omega)
      have heq : (⟨s - 1 + 1, by omega⟩ : Fin m) = ⟨s, by omega⟩ := Fin.ext (by dsimp; omega)
      exact (heq ▸ hstep).symm
    by_cases hsm3 : s + 3 ≤ m
    · -- Subcase B3: 2 ≤ s and s + 3 ≤ m (|L(p₁)| ≥ 6)
      have hI₁_nc : I₁.IsNoncrossingInterval := hH.comap_finSubinterval (by omega) (by omega)
      have hI₁_L := list_cond_comap_finSubinterval (show s + (m - s) ≤ m by omega) hL
      have hdeg4 : 4 ≤ (H.neighborSet ⟨s, by omega⟩).ncard :=
        le_ncard_neighborSet_of_strictMono
          ![⟨0, by omega⟩, ⟨s - 1, by omega⟩, ⟨s + 1, by omega⟩, ⟨m - 1, by omega⟩]
          (Fin.strictMono_iff_lt_succ.mpr fun
            | ⟨0, _⟩ => by rw [Fin.lt_def]; dsimp; omega
            | ⟨1, _⟩ => by rw [Fin.lt_def]; dsimp; omega
            | ⟨2, _⟩ => by rw [Fin.lt_def]; dsimp; omega)
          (fun
            | ⟨0, _⟩ => hadj0'.symm
            | ⟨1, _⟩ => hprev
            | ⟨2, _⟩ => hH.adj_succ ⟨s, by omega⟩ (by dsimp; omega)
            | ⟨3, _⟩ => hadjm')
      have hLs6 : 6 ≤ (L ⟨s, by omega⟩).card := by
        have := hL ⟨s, by omega⟩ (by dsimp; omega) (by dsimp; omega); omega
      refine ⟨fun a b ξ hba ↦ ?_, fun a ξ η ↦ ?_⟩
      · by_cases hI₀5 : s + 1 = 5 ∧ I₀.IsChordlessInterval
        · -- Anchor on m - 1: |{a, b, ξ} ∪ F_R(I₀) ∪ F_Q(I₁.rev)| ≤ 3 + 1 + 1 = 5 < 6
          obtain ⟨FR, hFR1, hFR⟩ := (ih (s + 1) (by omega)).general_not_four (by omega)
            hI₀_nc (by omega) hI₀_L a ξ b
          obtain ⟨FQ, hFQ1, _, hFQ⟩ := (ih (m - s) (by omega)).right_anchor_uniform (by omega)
            hI₁_nc.comap_revPerm (list_cond_comap_revPerm hI₁_L) b a
          have hbad5 : (({a, b, ξ} : Finset C) ∪ FR ∪ FQ).card ≤ 5 := by
            have := Finset.card_union_le (({a, b, ξ} : Finset C) ∪ FR) FQ
            have := Finset.card_union_le ({a, b, ξ} : Finset C) FR
            have := Finset.card_le_three (a := a) (b := b) (c := ξ); omega
          obtain ⟨γ, hγL, hγnot⟩ := Finset.exists_mem_notMem_of_card_lt_card
            (s := ({a, b, ξ} : Finset C) ∪ FR ∪ FQ) (t := L ⟨s, by omega⟩) (by omega)
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hγnot
          have hR := (admitsIntervalExtension_comap_revPerm_iff I₁ (L ∘ embR) γ b b a).mp
            (hFQ γ hγnot.1.1.2.1 hγnot.2)
          exact glue_anchor_last hm (by omega) (by omega) hsep hadjm'
            (Or.inr (hFR γ hγnot.1.1.1 hγnot.1.2)) (Or.inr hR) hγL
            (fun _ ↦ ⟨hγnot.1.1.1, hγnot.1.1.2.2⟩) hγnot.1.1.2.1 hγnot.1.1.1 (fun _ ↦ hba.symm)
        · -- Anchor on 0: F_Q(I₀) = ∅, bad set of IH(3) on I₁.rev has size ≤ 2 -> 3 + 2 = 5 < 6
          obtain ⟨FQ, _, hFQ_empty, hFQ⟩ := (ih (s + 1) (by omega)).right_anchor_uniform (by omega)
            hI₀_nc hI₀_L a ξ
          have hFQ0 : FQ = ∅ := hFQ_empty hI₀5
          have hbad_R : ∃ T : Finset C, T.card ≤ 2 ∧
              ∀ γ : C, γ ≠ b → γ ∉ T →
                (I₁.comap Fin.revPerm.toEmbedding).AdmitsIntervalExtension
                  ((L ∘ embR) ∘ Fin.revPerm) b γ a a := by
            rcases (ih (m - s) (by omega)).general_sharp (by omega) hI₁_nc.comap_revPerm
                (list_cond_comap_revPerm hI₁_L) b a with
              ⟨η_star, T, hT2, hT_eq, hT_ne⟩ | ⟨_, _, _, h3⟩ | ⟨_, h3⟩
            · by_cases ha_eq : a = η_star
              · subst ha_eq; exact ⟨T, hT2, hT_eq⟩
              · exact ⟨∅, by simp, fun γ hγb _ ↦ hT_ne a ha_eq γ hγb⟩
            · obtain ⟨F, hF1, _, hFb⟩ := h3 a; exact ⟨F, by omega, hFb⟩
            · obtain ⟨F, hF1, hFb⟩ := h3 a; exact ⟨F, by omega, hFb⟩
          obtain ⟨T, hT2, hT⟩ := hbad_R
          have hbad5 : (({a, b, ξ} : Finset C) ∪ T).card ≤ 5 := by
            have := Finset.card_union_le ({a, b, ξ} : Finset C) T
            have := Finset.card_le_three (a := a) (b := b) (c := ξ); omega
          obtain ⟨γ, hγL, hγnot⟩ := Finset.exists_mem_notMem_of_card_lt_card
            (s := ({a, b, ξ} : Finset C) ∪ T) (t := L ⟨s, by omega⟩) (by omega)
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hγnot
          have hL_ext := hFQ γ hγnot.1.1 (by simp [hFQ0])
          have hR := (admitsIntervalExtension_comap_revPerm_iff I₁ (L ∘ embR) γ b a a).mp
            (hT γ hγnot.1.2.1 hγnot.2)
          exact glue_anchor_zero hm (by omega) (by omega) hsep hadj0'
            (Or.inr hL_ext) (Or.inr hR) hγL hγnot.1.1 hγnot.1.2.2
            (fun _ ↦ ⟨hγnot.1.2.1, hγnot.1.1⟩) (fun _ ↦ hba)
      · -- Subcase B3, Part (3)
        by_cases hcase1 : ¬ (s + 1 = 5 ∧ I₀.IsChordlessInterval) ∧
            ¬ (m - s = 4 ∧ I₁.IsChordlessInterval)
        · refine ⟨∅, by simp, fun b hba _ ↦ ?_⟩
          obtain ⟨FQ, _, hFQ_empty, hFQ⟩ := (ih (s + 1) (by omega)).right_anchor_uniform (by omega)
            hI₀_nc hI₀_L a ξ
          have hFQ0 : FQ = ∅ := hFQ_empty hcase1.1
          have hnot4_rev :
              ¬ (m - s = 4 ∧ (I₁.comap Fin.revPerm.toEmbedding).IsChordlessInterval) := by
            rw [isChordlessInterval_comap_revPerm_iff]; exact hcase1.2
          obtain ⟨FR, hFR1, hFR⟩ := (ih (m - s) (by omega)).general_not_four (by omega)
            hI₁_nc.comap_revPerm hnot4_rev (list_cond_comap_revPerm hI₁_L) b η a
          have hbad5 : (({a, b, ξ, η} : Finset C) ∪ FR).card ≤ 5 := by
            have := Finset.card_union_le ({a, b, ξ, η} : Finset C) FR
            have := Finset.card_le_four (a := a) (b := b) (c := ξ) (d := η); omega
          obtain ⟨γ, hγL, hγnot⟩ := Finset.exists_mem_notMem_of_card_lt_card
            (s := ({a, b, ξ, η} : Finset C) ∪ FR) (t := L ⟨s, by omega⟩) (by omega)
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hγnot
          have hR := (admitsIntervalExtension_comap_revPerm_iff I₁ (L ∘ embR) γ b a η).mp
            (hFR γ hγnot.1.2.1 hγnot.2)
          exact glue_anchor_zero hm (by omega) (by omega) hsep hadj0'
            (Or.inr (hFQ γ hγnot.1.1 (by simp [hFQ0]))) (Or.inr hR) hγL hγnot.1.1 hγnot.1.2.2.1
            (fun _ ↦ ⟨hγnot.1.2.1, hγnot.1.2.2.2⟩) (fun _ ↦ hba)
        · by_cases hcase2 : ¬ (m - s = 5 ∧ I₁.IsChordlessInterval) ∧
              ¬ (s + 1 = 4 ∧ I₀.IsChordlessInterval)
          · refine ⟨∅, by simp, fun b hba _ ↦ ?_⟩
            have hnot5_rev :
                ¬ (m - s = 5 ∧ (I₁.comap Fin.revPerm.toEmbedding).IsChordlessInterval) := by
              rw [isChordlessInterval_comap_revPerm_iff]; exact hcase2.1
            obtain ⟨FQ, _, hFQ_empty, hFQ⟩ := (ih (m - s) (by omega)).right_anchor_uniform
              (by omega) hI₁_nc.comap_revPerm (list_cond_comap_revPerm hI₁_L) b η
            have hFQ0 : FQ = ∅ := hFQ_empty hnot5_rev
            obtain ⟨FR, hFR1, hFR⟩ := (ih (s + 1) (by omega)).general_not_four (by omega)
              hI₀_nc hcase2.2 hI₀_L a ξ b
            have hbad5 : (({a, b, ξ, η} : Finset C) ∪ FR).card ≤ 5 := by
              have := Finset.card_union_le ({a, b, ξ, η} : Finset C) FR
              have := Finset.card_le_four (a := a) (b := b) (c := ξ) (d := η); omega
            obtain ⟨γ, hγL, hγnot⟩ := Finset.exists_mem_notMem_of_card_lt_card
              (s := ({a, b, ξ, η} : Finset C) ∪ FR) (t := L ⟨s, by omega⟩) (by omega)
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hγnot
            have hR := (admitsIntervalExtension_comap_revPerm_iff I₁ (L ∘ embR) γ b b η).mp
              (hFQ γ hγnot.1.2.1 (by simp [hFQ0]))
            exact glue_anchor_last hm (by omega) (by omega) hsep hadjm'
              (Or.inr (hFR γ hγnot.1.1 hγnot.2)) (Or.inr hR) hγL
              (fun _ ↦ ⟨hγnot.1.1, hγnot.1.2.2.1⟩) hγnot.1.2.1 hγnot.1.2.2.2 (fun _ ↦ hba.symm)
          · -- Either both I₀, I₁ are chordless 4, or both I₀, I₁ are chordless 5
            have h44_or_55 : ((s + 1 = 4 ∧ I₀.IsChordlessInterval) ∧
                (m - s = 4 ∧ I₁.IsChordlessInterval)) ∨
                ((s + 1 = 5 ∧ I₀.IsChordlessInterval) ∧
                (m - s = 5 ∧ I₁.IsChordlessInterval)) := by
              by_cases hI₀4 : s + 1 = 4 ∧ I₀.IsChordlessInterval
              · have hI₁4 : m - s = 4 ∧ I₁.IsChordlessInterval := by
                  by_contra hn
                  exact hcase1 ⟨by omega, hn⟩
                exact Or.inl ⟨hI₀4, hI₁4⟩
              · have hI₁5 : m - s = 5 ∧ I₁.IsChordlessInterval := by
                  by_contra hn
                  exact hcase2 ⟨hn, hI₀4⟩
                have hI₀5 : s + 1 = 5 ∧ I₀.IsChordlessInterval := by
                  by_contra hn
                  exact hcase1 ⟨hn, by omega⟩
                exact Or.inr ⟨hI₀5, hI₁5⟩
            rcases h44_or_55 with ⟨_, hms4, _⟩ | ⟨_, hms5, hch1⟩
            · -- Both chordless 4: anchor on m - 1, F_Q(I₁.rev) = ∅, at most one b* on I₀
              have hF_I0 : ∃ B_bad : Finset C, B_bad.card ≤ 1 ∧
                  ∀ b : C, b ∉ B_bad → ∃ FR : Finset C, FR.card ≤ 1 ∧
                    ∀ γ : C, γ ≠ a → γ ∉ FR → I₀.AdmitsIntervalExtension (L ∘ embL) a γ ξ b := by
                rcases (ih (s + 1) (by omega)).general_sharp (by omega) hI₀_nc hI₀_L a ξ with
                  ⟨b_star, _, _, _, hne⟩ | ⟨hs3, _⟩ | ⟨_, h1⟩
                · exact ⟨{b_star}, (Finset.card_singleton b_star).le, fun b hb ↦
                    ⟨∅, by simp, fun γ hγa _ ↦ hne b (Finset.notMem_singleton.mp hb) γ hγa⟩⟩
                · omega
                · exact ⟨∅, by simp, fun b _ ↦ h1 b⟩
              obtain ⟨B_bad, hB1, hB_spec⟩ := hF_I0
              refine ⟨B_bad, hB1, fun b hba hb_not ↦ ?_⟩
              obtain ⟨FR, hFR1, hFR⟩ := hB_spec b hb_not
              obtain ⟨FQ, _, hFQ_empty, hFQ⟩ := (ih (m - s) (by omega)).right_anchor_uniform
                (by omega) hI₁_nc.comap_revPerm (list_cond_comap_revPerm hI₁_L) b η
              have hFQ0 : FQ = ∅ := hFQ_empty (by omega)
              have hbad5 : (({a, b, ξ, η} : Finset C) ∪ FR).card ≤ 5 := by
                have := Finset.card_union_le ({a, b, ξ, η} : Finset C) FR
                have := Finset.card_le_four (a := a) (b := b) (c := ξ) (d := η); omega
              obtain ⟨γ, hγL, hγnot⟩ := Finset.exists_mem_notMem_of_card_lt_card
                (s := ({a, b, ξ, η} : Finset C) ∪ FR) (t := L ⟨s, by omega⟩) (by omega)
              simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hγnot
              have hR := (admitsIntervalExtension_comap_revPerm_iff I₁ (L ∘ embR) γ b b η).mp
                (hFQ γ hγnot.1.2.1 (by simp [hFQ0]))
              exact glue_anchor_last hm (by omega) (by omega) hsep hadjm'
                (Or.inr (hFR γ hγnot.1.1 hγnot.2)) (Or.inr hR) hγL
                (fun _ ↦ ⟨hγnot.1.1, hγnot.1.2.2.1⟩) hγnot.1.2.1 hγnot.1.2.2.2 (fun _ ↦ hba.symm)
            · -- Both chordless 5: chordless_five_right_swap_step
              obtain ⟨FQ, hFQ1, _, hFQ⟩ := (ih (s + 1) (by omega)).right_anchor_uniform
                (by omega) hI₀_nc hI₀_L a ξ
              let S := L ⟨s, by omega⟩ \ (({a, ξ, η} : Finset C) ∪ FQ)
              have hbad4 : (({a, ξ, η} : Finset C) ∪ FQ).card ≤ 4 := by
                have := Finset.card_union_le ({a, ξ, η} : Finset C) FQ
                have := Finset.card_le_three (a := a) (b := ξ) (c := η); omega
              have hS2 : 2 ≤ S.card := card_sdiff_ge_of_le hLs6 hbad4
              exact chordless_five_right_swap_step hm (by omega) hms5 hH hsep hadj0' hch1 hL
                hS2 fun γ hγ ↦ by
                  obtain ⟨hγL, hγnot⟩ := Finset.mem_sdiff.mp hγ
                  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
                    not_or] at hγnot
                  exact ⟨hγL, hγnot.1.1, hγnot.1.2.1, hγnot.1.2.2,
                    Or.inr (hFQ γ hγnot.1.1 hγnot.2)⟩
    · -- Subcase B1: 2 ≤ s and s + 2 = m (|L(p₁)| ≥ 5)
      have hsm2 : s + 2 = m := by omega
      have hdeg3 : 3 ≤ (H.neighborSet ⟨s, by omega⟩).ncard :=
        le_ncard_neighborSet_of_strictMono
          ![⟨0, by omega⟩, ⟨s - 1, by omega⟩, ⟨m - 1, by omega⟩]
          (Fin.strictMono_iff_lt_succ.mpr fun
            | ⟨0, _⟩ => by rw [Fin.lt_def]; dsimp; omega
            | ⟨1, _⟩ => by rw [Fin.lt_def]; dsimp; omega)
          (fun
            | ⟨0, _⟩ => hadj0'.symm
            | ⟨1, _⟩ => hprev
            | ⟨2, _⟩ => hadjm')
      have hLs5 : 5 ≤ (L ⟨s, by omega⟩).card := by
        have := hL ⟨s, by omega⟩ (by dsimp; omega) (by dsimp; omega); omega
      refine ⟨fun a b ξ hba ↦ ?_, fun a ξ η ↦ ?_⟩
      · obtain ⟨FQ, hFQ1, _, hFQ⟩ := (ih (s + 1) (by omega)).right_anchor_uniform
          (by omega) hI₀_nc hI₀_L a ξ
        have hbad4 : (({a, b, ξ} : Finset C) ∪ FQ).card ≤ 4 := by
          have := Finset.card_union_le ({a, b, ξ} : Finset C) FQ
          have := Finset.card_le_three (a := a) (b := b) (c := ξ); omega
        obtain ⟨γ, hγL, hγnot⟩ := Finset.exists_mem_notMem_of_card_lt_card
          (s := ({a, b, ξ} : Finset C) ∪ FQ) (t := L ⟨s, by omega⟩) (by omega)
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hγnot
        exact glue_anchor_zero hm (by omega) (by omega) hsep hadj0'
          (Or.inr (hFQ γ hγnot.1.1 hγnot.2)) (Or.inl hsm2) hγL hγnot.1.1 hγnot.1.2.2
          (fun _ ↦ ⟨hγnot.1.2.1, hγnot.1.1⟩) (fun _ ↦ hba)
      · obtain ⟨FQ, hFQ1, _, hFQ⟩ := (ih (s + 1) (by omega)).right_anchor_uniform
          (by omega) hI₀_nc hI₀_L a ξ
        have hbad4 : (({a, ξ, η} : Finset C) ∪ FQ).card ≤ 4 := by
          have := Finset.card_union_le ({a, ξ, η} : Finset C) FQ
          have := Finset.card_le_three (a := a) (b := ξ) (c := η); omega
        obtain ⟨γ, hγL, hγnot⟩ := Finset.exists_mem_notMem_of_card_lt_card
          (s := ({a, ξ, η} : Finset C) ∪ FQ) (t := L ⟨s, by omega⟩) (by omega)
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hγnot
        refine ⟨{γ}, (Finset.card_singleton γ).le, fun b hba hbγ ↦ ?_⟩
        have hγb : γ ≠ b := fun h ↦ hbγ (Finset.mem_singleton.mpr h.symm)
        exact glue_anchor_zero hm (by omega) (by omega) hsep hadj0'
          (Or.inr (hFQ γ hγnot.1.1 hγnot.2)) (Or.inl hsm2) hγL hγnot.1.1 hγnot.1.2.1
          (fun _ ↦ ⟨hγb, hγnot.1.2.2⟩) (fun _ ↦ hba)
  · -- Subcase B2: s = 1 and s + 3 ≤ m (|L(p₁)| ≥ 5)
    have hs_eq1 : s = 1 := by omega
    have hsm3 : s + 3 ≤ m := by omega
    have hI₁_nc : I₁.IsNoncrossingInterval := hH.comap_finSubinterval (by omega) (by omega)
    have hI₁_L := list_cond_comap_finSubinterval (show s + (m - s) ≤ m by omega) hL
    have hdeg3 : 3 ≤ (H.neighborSet ⟨s, by omega⟩).ncard :=
      le_ncard_neighborSet_of_strictMono
        ![⟨0, by omega⟩, ⟨s + 1, by omega⟩, ⟨m - 1, by omega⟩]
        (Fin.strictMono_iff_lt_succ.mpr fun
          | ⟨0, _⟩ => by rw [Fin.lt_def]; dsimp; omega
          | ⟨1, _⟩ => by rw [Fin.lt_def]; dsimp; omega)
        (fun
          | ⟨0, _⟩ => hadj0'.symm
          | ⟨1, _⟩ => hH.adj_succ ⟨s, by omega⟩ (by dsimp; omega)
          | ⟨2, _⟩ => hadjm')
    have hLs5 : 5 ≤ (L ⟨s, by omega⟩).card := by
      have := hL ⟨s, by omega⟩ (by dsimp; omega) (by dsimp; omega); omega
    refine ⟨fun a b ξ hba ↦ ?_, fun a ξ η ↦ ?_⟩
    · obtain ⟨FQ, hFQ1, _, hFQ⟩ := (ih (m - s) (by omega)).right_anchor_uniform (by omega)
        hI₁_nc.comap_revPerm (list_cond_comap_revPerm hI₁_L) b a
      have hbad4 : (({a, b, ξ} : Finset C) ∪ FQ).card ≤ 4 := by
        have := Finset.card_union_le ({a, b, ξ} : Finset C) FQ
        have := Finset.card_le_three (a := a) (b := b) (c := ξ); omega
      obtain ⟨γ, hγL, hγnot⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (s := ({a, b, ξ} : Finset C) ∪ FQ) (t := L ⟨s, by omega⟩) (by omega)
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hγnot
      have hR := (admitsIntervalExtension_comap_revPerm_iff I₁ (L ∘ embR) γ b b a).mp
        (hFQ γ hγnot.1.2.1 hγnot.2)
      exact glue_anchor_last hm (by omega) (by omega) hsep hadjm'
        (Or.inl hs_eq1) (Or.inr hR) hγL (fun _ ↦ ⟨hγnot.1.1, hγnot.1.2.2⟩)
        hγnot.1.2.1 hγnot.1.1 (fun _ ↦ hba.symm)
    · by_cases hI₁5 : m - s = 5 ∧ I₁.IsChordlessInterval
      · let S := L ⟨s, by omega⟩ \ ({a, ξ, η} : Finset C)
        have hS2 : 2 ≤ S.card := card_sdiff_ge_of_le hLs5 Finset.card_le_three
        exact chordless_five_right_swap_step hm (by omega) hI₁5.1 hH hsep hadj0' hI₁5.2 hL
          hS2 fun γ hγ ↦ by
            obtain ⟨hγL, hγnot⟩ := Finset.mem_sdiff.mp hγ
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hγnot
            exact ⟨hγL, hγnot.1, hγnot.2.1, hγnot.2.2, Or.inl hs_eq1⟩
      · refine ⟨∅, by simp, fun b hba _ ↦ ?_⟩
        have hnot5_rev :
            ¬ (m - s = 5 ∧ (I₁.comap Fin.revPerm.toEmbedding).IsChordlessInterval) := by
          rwa [isChordlessInterval_comap_revPerm_iff]
        obtain ⟨FQ, _, hFQ_empty, hFQ⟩ := (ih (m - s) (by omega)).right_anchor_uniform (by omega)
          hI₁_nc.comap_revPerm (list_cond_comap_revPerm hI₁_L) b η
        have hFQ0 : FQ = ∅ := hFQ_empty hnot5_rev
        obtain ⟨γ, hγL, hγnot⟩ := Finset.exists_mem_notMem_of_card_lt_card
          (s := ({a, b, ξ, η} : Finset C)) (t := L ⟨s, by omega⟩)
          (by have := Finset.card_le_four (a := a) (b := b) (c := ξ) (d := η); omega)
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hγnot
        have hR := (admitsIntervalExtension_comap_revPerm_iff I₁ (L ∘ embR) γ b b η).mp
          (hFQ γ hγnot.2.1 (by simp [hFQ0]))
        exact glue_anchor_last hm (by omega) (by omega) hsep hadjm'
          (Or.inl hs_eq1) (Or.inr hR) hγL (fun _ ↦ ⟨hγnot.1, hγnot.2.2.1⟩)
          hγnot.2.1 hγnot.2.2.2 (fun _ ↦ hba.symm)

end IntervalStep

end SimpleGraph
