module

public import PaperLib.Analysis.QuantitativeRectifiability.CoronaColoring

/-!
# Corona Layer Carleson Packing and BPLG Piece Extraction

This module completes the Azzam–Schul corona decomposition on an inner generation-6 dyadic cell
`Q₀`:
1. Corona layers (`coronaLayer`) and their non-flat / raw-non-flat / raw-tilt stopping strata,
   with mutual disjointness of non-flat strata across all layers (`nonflat_families_disjoint`).
2. Carleson packing of corona layers combining Dorronsoro oscillation
   (`dorronsoro_carleson_packing`) and slope-martingale energy telescoping
   (`slopeEnergy_martingale_drop`), bounding the `H^n` measure of the `K`-th corona layer by
   `δ₁ / 4` (`coronaLayer_measure_le`).
3. Inductive construction of the `HasPatchTreeBounds` hierarchies `Ω_K(c)` and finite pigeonhole
   extraction of a single quantitative BPLG piece (`exists_bplg_piece_on_innerGen6Cell`).
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Topology
open MeasureTheory Set Filter

namespace MeasureTheory

open PaperLib.Analysis.QuantitativeRectifiability

section CoronaLayerPacking

variable {n : ℕ}

/-- Layer `ℓ` of the Azzam–Schul corona tree rooted at `Q₀`. -/
def coronaLayer (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (σ η : ℝ) (Q₀ : DyadicCell n) : ℕ → Set (DyadicCell n)
  | 0 => {Q₀}
  | ℓ + 1 => ⋃ Q ∈ coronaLayer g σ η Q₀ ℓ, cellChildren g σ η Q

@[simp]
lemma coronaLayer_zero (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (σ η : ℝ) (Q₀ : DyadicCell n) : coronaLayer g σ η Q₀ 0 = {Q₀} := rfl

@[simp]
lemma coronaLayer_succ (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (σ η : ℝ) (Q₀ : DyadicCell n) (ℓ : ℕ) :
    coronaLayer g σ η Q₀ (ℓ + 1) =
      ⋃ Q ∈ coronaLayer g σ η Q₀ ℓ, cellChildren g σ η Q := rfl

lemma coronaLayer_subcube (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (σ η : ℝ) (Q₀ : DyadicCell n) :
    ∀ ℓ Q, Q ∈ coronaLayer g σ η Q₀ ℓ → Q.subcube Q₀
  | 0, Q, hQ => by
      have hEq : Q = Q₀ := hQ
      subst hEq
      exact Q.subcube_refl
  | ℓ + 1, R, hR => by
      rcases Set.mem_iUnion₂.mp hR with ⟨Q, hQ, hRQ⟩
      exact DyadicCell.subcube_trans (cellChildren_subcube hRQ)
        (coronaLayer_subcube g σ η Q₀ ℓ Q hQ)

lemma pairwiseDisjoint_coronaLayer
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (σ η : ℝ) (Q₀ : DyadicCell n) :
    ∀ ℓ, Set.Pairwise (coronaLayer g σ η Q₀ ℓ) fun Q₁ Q₂ ↦ Disjoint Q₁.cube Q₂.cube
  | 0 => Set.pairwise_singleton _ _
  | ℓ + 1 => by
      intro R₁ h₁ R₂ h₂ hne
      rcases Set.mem_iUnion₂.mp h₁ with ⟨Q₁, hQ₁, hR₁⟩
      rcases Set.mem_iUnion₂.mp h₂ with ⟨Q₂, hQ₂, hR₂⟩
      by_cases hQ : Q₁ = Q₂
      · subst hQ
        exact pairwiseDisjoint_cellChildren g σ η Q₁ hR₁ hR₂ hne
      · exact (pairwiseDisjoint_coronaLayer g σ η Q₀ ℓ hQ₁ hQ₂ hQ).mono
          (cellChildren_subcube hR₁).2 (cellChildren_subcube hR₂).2

lemma coronaLayer_subcube_or_disjoint_of_lt (hn : 1 ≤ n)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    {σ : ℝ} (η : ℝ) (hσ : 0 < σ) (Q₀ : DyadicCell n) :
    ∀ {ℓ₁ ℓ₂ : ℕ}, ℓ₁ < ℓ₂ → ∀ {Q₁ Q₂ : DyadicCell n},
      Q₁ ∈ coronaLayer g σ η Q₀ ℓ₁ → Q₂ ∈ coronaLayer g σ η Q₀ ℓ₂ →
      Disjoint Q₁.cube Q₂.cube ∨ (Q₂.subcube Q₁ ∧ Q₁.gen + 2 ≤ Q₂.gen)
  | ℓ₁, 0, hlt, _, _, _, _ => absurd hlt (Nat.not_lt_zero _)
  | ℓ₁, ℓ₂ + 1, hlt, Q₁, Q₂, h₁, h₂ => by
      rcases Set.mem_iUnion₂.mp h₂ with ⟨P, hP, hQ₂P⟩
      have hQ₂_sub_P := cellChildren_subcube hQ₂P
      have hQ₂_gen := cellChildren_gen_ge_add_two hn hσ hQ₂P
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hlt) with rfl | hlt'
      · by_cases hPQ : P = Q₁
        · subst hPQ
          exact Or.inr ⟨hQ₂_sub_P, hQ₂_gen⟩
        · exact Or.inl ((pairwiseDisjoint_coronaLayer g σ η Q₀ ℓ₁ h₁ hP (Ne.symm hPQ)).mono_right
            hQ₂_sub_P.2)
      · rcases coronaLayer_subcube_or_disjoint_of_lt hn g η hσ Q₀ hlt' h₁ hP with
          hdisj | ⟨hsub, hgen⟩
        · exact Or.inl (hdisj.mono_right hQ₂_sub_P.2)
        · exact Or.inr ⟨DyadicCell.subcube_trans hQ₂_sub_P hsub, by omega⟩

/-- Non-flat cells in `coronaLayer ℓ`. -/
def nonflatLayer (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (σ η : ℝ) (Q₀ : DyadicCell n) (ℓ : ℕ) : Set (DyadicCell n) :=
  {Q | Q ∈ coronaLayer g σ η Q₀ ℓ ∧ ¬ isFlatCell g η Q}

/-- Non-flat raw stopping cubes of good cells in `coronaLayer ℓ`. -/
def rawNonflatLayer (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (σ η : ℝ) (Q₀ : DyadicCell n) (ℓ : ℕ) : Set (DyadicCell n) :=
  {S | ∃ Q ∈ coronaLayer g σ η Q₀ ℓ,
    isFlatCell g η Q ∧ isNonDegenerateCell g σ Q ∧
      rawStopCell g σ η Q S ∧ ¬ isFlatCell g η S}

/-- Flat tilt-stopping raw stopping cubes of good cells in `coronaLayer ℓ`. -/
def rawTiltLayer (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (σ η : ℝ) (Q₀ : DyadicCell n) (ℓ : ℕ) : Set (DyadicCell n) :=
  {S | ∃ Q ∈ coronaLayer g σ η Q₀ ℓ,
    isFlatCell g η Q ∧ isNonDegenerateCell g σ Q ∧
      rawStopCell g σ η Q S ∧ isFlatCell g η S ∧
        (σ / 16) ^ 2 <
          frobNormSq (fun i m ↦ slopeAvgEntry g S.cube i m - slopeAvgEntry g Q.cube i m)}

private lemma pairwiseDisjoint_rawNonflatLayer
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (σ η : ℝ) (Q₀ : DyadicCell n) (ℓ : ℕ) :
    Set.Pairwise (rawNonflatLayer g σ η Q₀ ℓ) fun S₁ S₂ ↦ Disjoint S₁.cube S₂.cube := by
  rintro S₁ ⟨Q₁, hQ₁, _, _, hS₁, _⟩ S₂ ⟨Q₂, hQ₂, _, _, hS₂, _⟩ hne
  by_cases hQ : Q₁ = Q₂
  · subst hQ
    exact pairwiseDisjoint_isMaximalSubcube Q₁ (rawStopPred g σ η Q₁) hS₁ hS₂ hne
  · exact (pairwiseDisjoint_coronaLayer g σ η Q₀ ℓ hQ₁ hQ₂ hQ).mono hS₁.1.2 hS₂.1.2

private lemma pairwiseDisjoint_rawTiltLayer
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (σ η : ℝ) (Q₀ : DyadicCell n) (ℓ : ℕ) :
    Set.Pairwise (rawTiltLayer g σ η Q₀ ℓ) fun S₁ S₂ ↦ Disjoint S₁.cube S₂.cube := by
  rintro S₁ ⟨Q₁, hQ₁, _, _, hS₁, _, _⟩ S₂ ⟨Q₂, hQ₂, _, _, hS₂, _, _⟩ hne
  by_cases hQ : Q₁ = Q₂
  · subst hQ
    exact pairwiseDisjoint_isMaximalSubcube Q₁ (rawStopPred g σ η Q₁) hS₁ hS₂ hne
  · exact (pairwiseDisjoint_coronaLayer g σ η Q₀ ℓ hQ₁ hQ₂ hQ).mono hS₁.1.2 hS₂.1.2

private lemma rawNonflatLayer_strict_descendant (hn : 1 ≤ n)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    {σ : ℝ} (η : ℝ) (hσ : 0 < σ) (Q₀ : DyadicCell n) {ℓ₁ ℓ₂ : ℕ} (hlt : ℓ₁ < ℓ₂)
    {S P : DyadicCell n} (hS : S ∈ rawNonflatLayer g σ η Q₀ ℓ₁)
    (hP : P ∈ coronaLayer g σ η Q₀ ℓ₂)
    (hinter : (P.cube ∩ S.cube).Nonempty) : S.gen < P.gen := by
  rcases hS with ⟨Q, hQ, hQ_flat, hQ_nd, hSQ, _⟩
  have hex_step : ∃ R ∈ coronaLayer g σ η Q₀ (ℓ₁ + 1), P.subcube R := by
    have hrec : ∀ {k : ℕ}, ℓ₁ + 1 ≤ k → ∀ {X : DyadicCell n},
        X ∈ coronaLayer g σ η Q₀ k → ∃ R ∈ coronaLayer g σ η Q₀ (ℓ₁ + 1), X.subcube R := by
      intro k hk
      induction k with
      | zero => omega
      | succ m ih =>
          intro X hX
          rcases eq_or_lt_of_le hk with heq | hltm
          · rw [← heq] at hX
            exact ⟨X, hX, X.subcube_refl⟩
          · rcases Set.mem_iUnion₂.mp hX with ⟨Y, hY, hXY⟩
            obtain ⟨R, hR, hYR⟩ := ih (Nat.lt_succ_iff.mp hltm) hY
            exact ⟨R, hR, DyadicCell.subcube_trans (cellChildren_subcube hXY) hYR⟩
    exact hrec (Nat.succ_le_of_lt hlt) hP
  obtain ⟨R, hR, hPR⟩ := hex_step
  rcases Set.mem_iUnion₂.mp hR with ⟨Q', hQ', hRQ'⟩
  have hQ'_eq : Q' = Q := by
    by_contra hne
    obtain ⟨u, huP, huS⟩ := hinter
    exact Set.disjoint_left.mp (pairwiseDisjoint_coronaLayer g σ η Q₀ ℓ₁ hQ' hQ hne)
      ((cellChildren_subcube hRQ').2 (hPR.2 huP)) (hSQ.1.2 huS)
  rw [hQ'_eq] at hRQ'
  have hRW : whitneyStopCell g σ η Q R := by
    rw [cellChildren_of_good hQ_flat hQ_nd] at hRQ'; exact hRQ'
  obtain ⟨S', hS', hRS', hS'R⟩ := whitneyStopCell_strict_subcube_rawStop hn hσ hRW
  have hS'_eq : S' = S := by
    by_contra hne
    obtain ⟨u, huP, huS⟩ := hinter
    exact Set.disjoint_left.mp (pairwiseDisjoint_isMaximalSubcube Q (rawStopPred g σ η Q)
      hS' hSQ hne) (hRS'.2 (hPR.2 huP)) huS
  rw [hS'_eq] at hS'R
  exact lt_of_lt_of_le hS'R hPR.1

/-- The families `nonflatLayer ℓ` and `rawNonflatLayer ℓ` are mutually disjoint across all
generations `ℓ : ℕ`, so every non-flat cell is counted at most once in the Dorronsoro sum. -/
lemma nonflat_families_disjoint (hn : 1 ≤ n)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    {σ : ℝ} (η : ℝ) (hσ : 0 < σ) (Q₀ : DyadicCell n) :
    (∀ ℓ₁ ℓ₂, ℓ₁ ≠ ℓ₂ → Disjoint (nonflatLayer g σ η Q₀ ℓ₁) (nonflatLayer g σ η Q₀ ℓ₂)) ∧
    (∀ ℓ₁ ℓ₂, ℓ₁ ≠ ℓ₂ → Disjoint (rawNonflatLayer g σ η Q₀ ℓ₁) (rawNonflatLayer g σ η Q₀ ℓ₂)) ∧
    (∀ ℓ₁ ℓ₂, Disjoint (nonflatLayer g σ η Q₀ ℓ₁) (rawNonflatLayer g σ η Q₀ ℓ₂)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ℓ₁ ℓ₂ hne
    rw [Set.disjoint_left]
    intro S h₁ h₂
    wlog hlt : ℓ₁ < ℓ₂ generalizing ℓ₁ ℓ₂
    · exact this ℓ₂ ℓ₁ hne.symm h₂ h₁ (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
    rcases coronaLayer_subcube_or_disjoint_of_lt hn g η hσ Q₀ hlt h₁.1 h₂.1 with hd | ⟨_, hgen⟩
    · exact Set.disjoint_left.mp hd S.center_mem S.center_mem
    · omega
  · intro ℓ₁ ℓ₂ hne
    rw [Set.disjoint_left]
    intro S h₁ h₂
    wlog hlt : ℓ₁ < ℓ₂ generalizing ℓ₁ ℓ₂
    · exact this ℓ₂ ℓ₁ hne.symm h₂ h₁ (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
    rcases h₂ with ⟨Q₂, hQ₂, _, _, hSQ₂, _⟩
    have hinter : (Q₂.cube ∩ S.cube).Nonempty := ⟨S.center, hSQ₂.1.2 S.center_mem, S.center_mem⟩
    have hlt1 := rawNonflatLayer_strict_descendant hn g η hσ Q₀ hlt h₁ hQ₂ hinter
    have hlt2 := hSQ₂.2.1.1
    omega
  · intro ℓ₁ ℓ₂
    rw [Set.disjoint_left]
    intro S h₁ h₂
    rcases h₂ with ⟨Q₂, hQ₂, hQ₂f, hQ₂nd, hSQ₂, hSnf⟩
    rcases lt_trichotomy ℓ₁ ℓ₂ with hlt | rfl | hgt
    · rcases coronaLayer_subcube_or_disjoint_of_lt hn g η hσ Q₀ hlt h₁.1 hQ₂ with hd | ⟨_, hgen⟩
      · exact Set.disjoint_left.mp hd S.center_mem (hSQ₂.1.2 S.center_mem)
      · have hlt2 := hSQ₂.2.1.1
        omega
    · have hEq : S = Q₂ := by
        by_contra hne
        exact Set.disjoint_left.mp (pairwiseDisjoint_coronaLayer g σ η Q₀ ℓ₁ h₁.1 hQ₂ hne)
          S.center_mem (hSQ₂.1.2 S.center_mem)
      have hlt2 := hSQ₂.2.1.1
      subst hEq
      omega
    · have hlt1 := rawNonflatLayer_strict_descendant hn g η hσ Q₀ hgt
        ⟨Q₂, hQ₂, hQ₂f, hQ₂nd, hSQ₂, hSnf⟩ h₁.1 ⟨S.center, S.center_mem, S.center_mem⟩
      omega

private lemma dorronsoro_sum_finset_le
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    (hg : LipschitzWith 1 g)
    (hsupp : ∀ x : EuclideanSpace ℝ (Fin n),
      (∃ m, x m ∉ Set.Ioo (1 / 8 : ℝ) (7 / 8)) → g x = 0)
    {η : ℝ} (hη : 0 < η) {Q₀ : DyadicCell n} (hQ₀ : isInnerGen6Cell Q₀)
    (F : Finset (DyadicCell n))
    (hF : ∀ S ∈ F, S.subcube Q₀ ∧ ¬ isFlatCell g η S) :
    ∑ S ∈ F, S.scale ^ n ≤ dorronsoroConst n / η := by
  classical
  let N : ℕ := F.sup DyadicCell.gen + 1
  let emb : DyadicCell n → (Σ _ : ℕ, Fin n → ℤ) := fun S ↦ ⟨S.gen, S.idx⟩
  have hemb_inj : Function.Injective emb := by
    intro S₁ S₂ h
    cases S₁; cases S₂
    simp only [emb, Sigma.mk.inj_iff, heq_eq_eq] at h
    rcases h with ⟨rfl, rfl⟩
    rfl
  let target : Finset (Σ _ : ℕ, Fin n → ℤ) := (Finset.range N).sigma (fun j ↦ dyadicGrid n j)
  have himg_sub : F.image emb ⊆ target := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨S, hS, rfl⟩
    refine Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
    · have hle : S.gen ≤ F.sup DyadicCell.gen := Finset.le_sup hS
      simp only [N, emb]
      omega
    · exact idx_mem_dyadicGrid_of_subcube hQ₀ (hF S hS).1
  have hmul : η * ∑ S ∈ F, S.scale ^ n ≤ dorronsoroConst n := by
    calc η * ∑ S ∈ F, S.scale ^ n
        = ∑ S ∈ F, η * S.scale ^ n := Finset.mul_sum F _ η
      _ ≤ ∑ S ∈ F, dorronsoroOscSq g S.gen S.idx * S.scale ^ n := by
          refine Finset.sum_le_sum fun S hS ↦ ?_
          have hlt : η < dorronsoroOscSq g S.gen S.idx := lt_of_not_ge (hF S hS).2
          exact mul_le_mul_of_nonneg_right hlt.le (pow_nonneg S.scale_pos.le n)
      _ = ∑ p ∈ F.image emb, dorronsoroOscSq g p.1 p.2 * (dyadicScale p.1) ^ n := by
          rw [Finset.sum_image (fun _ _ _ _ h ↦ hemb_inj h)]
          rfl
      _ ≤ ∑ p ∈ target, dorronsoroOscSq g p.1 p.2 * (dyadicScale p.1) ^ n := by
          refine Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun p _ _ ↦ ?_
          exact mul_nonneg (dorronsoroOscSq_nonneg g p.1 p.2)
            (pow_nonneg (dyadicScale_nonneg p.1) n)
      _ = ∑ j ∈ Finset.range N, ∑ k ∈ dyadicGrid n j,
            dorronsoroOscSq g j k * (dyadicScale j) ^ n := Finset.sum_sigma _ _ _
      _ ≤ dorronsoroConst n := dorronsoro_carleson_packing hg hsupp N
  exact (le_div_iff₀' hη).mpr hmul

private lemma sum_tsum_le_of_pairwiseDisjoint_finset {ι α : Type*}
    (s : Finset ι) (D : ι → Set α)
    (hdisj : Set.Pairwise (s : Set ι) fun i j ↦ Disjoint (D i) (D j))
    (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) (M : ℝ)
    (hfin : ∀ F : Finset α, (∀ x ∈ F, ∃ i ∈ s, x ∈ D i) → ∑ x ∈ F, f x ≤ M) :
    ∑ i ∈ s, ∑' x : D i, f x.1 ≤ M := by
  classical
  suffices hgen : ∀ (t : Finset ι),
      Set.Pairwise (t : Set ι) (fun i j ↦ Disjoint (D i) (D j)) →
      ∀ (E : Finset α), (∀ x ∈ E, ∀ i ∈ t, x ∉ D i) →
      (∀ F : Finset α, (∀ x ∈ F, x ∈ E ∨ ∃ i ∈ t, x ∈ D i) → ∑ x ∈ F, f x ≤ M) →
      (∑ x ∈ E, f x) + ∑ i ∈ t, ∑' x : D i, f x.1 ≤ M by
    simpa using hgen s hdisj ∅ (by simp) (fun F hF ↦ hfin F fun x hx ↦ by
      rcases hF x hx with h | h
      · exact False.elim (Finset.notMem_empty x h)
      · exact h)
  intro t
  induction t using Finset.induction_on with
  | empty =>
      intro _ E _ hF
      simpa using hF E fun x hx ↦ Or.inl hx
  | insert a t ha ih =>
      intro hdisj' E hE_disj hF
      rw [Finset.sum_insert ha]
      have htsum : ∑' x : D a, f x.1 ≤ M - (∑ x ∈ E, f x) - ∑ i ∈ t, ∑' x : D i, f x.1 := by
        refine Real.tsum_le_of_sum_le (fun x ↦ hf x.1) fun Fa ↦ ?_
        let Ea : Finset α := Fa.image Subtype.val
        have hdisj_EEa : Disjoint E Ea := by
          rw [Finset.disjoint_left]
          intro x hxE hxEa
          rcases Finset.mem_image.mp hxEa with ⟨⟨x', hx'⟩, _, rfl⟩
          exact hE_disj x' hxE a (Finset.mem_insert_self a t) hx'
        have hsum_Ea : ∑ x ∈ Fa, f x.1 = ∑ x ∈ Ea, f x :=
          (Finset.sum_image (f := f) fun _ _ _ _ h ↦ Subtype.ext h).symm
        have hdisj_t : Set.Pairwise (t : Set ι) fun i j ↦ Disjoint (D i) (D j) :=
          hdisj'.mono (Finset.coe_subset.mpr (Finset.subset_insert a t))
        have hE'_disj : ∀ x ∈ E ∪ Ea, ∀ i ∈ t, x ∉ D i := by
          intro x hx i hi
          rcases Finset.mem_union.mp hx with hxE | hxEa
          · exact hE_disj x hxE i (Finset.mem_insert_of_mem hi)
          · rcases Finset.mem_image.mp hxEa with ⟨⟨x', hx'⟩, _, rfl⟩
            have hne : a ≠ i := fun h ↦ ha (h ▸ hi)
            exact Set.disjoint_left.mp
              (hdisj' (Finset.mem_insert_self a t) (Finset.mem_insert_of_mem hi) hne) hx'
        have hF' : ∀ F : Finset α,
            (∀ x ∈ F, x ∈ E ∪ Ea ∨ ∃ i ∈ t, x ∈ D i) → ∑ x ∈ F, f x ≤ M := by
          intro F hFin
          refine hF F fun x hx ↦ ?_
          rcases hFin x hx with hxU | ⟨i, hi, hxi⟩
          · rcases Finset.mem_union.mp hxU with hxE | hxEa
            · exact Or.inl hxE
            · rcases Finset.mem_image.mp hxEa with ⟨⟨x', hx'⟩, _, rfl⟩
              exact Or.inr ⟨a, Finset.mem_insert_self a t, hx'⟩
          · exact Or.inr ⟨i, Finset.mem_insert_of_mem hi, hxi⟩
        have hih := ih hdisj_t (E ∪ Ea) hE'_disj hF'
        rw [Finset.sum_union hdisj_EEa, ← hsum_Ea] at hih
        linarith
      linarith

/-- Total volume `∑_{Q ∈ coronaLayer ℓ} ℓ(Q)^n` of layer `ℓ`. -/
def coronaLayerVol (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (σ η : ℝ) (Q₀ : DyadicCell n) (ℓ : ℕ) : ℝ :=
  ∑' Q : coronaLayer g σ η Q₀ ℓ, Q.1.scale ^ n

/-- Total volume of non-flat cells in `coronaLayer ℓ`. -/
def nonflatLayerVol (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (σ η : ℝ) (Q₀ : DyadicCell n) (ℓ : ℕ) : ℝ :=
  ∑' Q : nonflatLayer g σ η Q₀ ℓ, Q.1.scale ^ n

/-- Total volume of non-flat raw stopping cubes at layer `ℓ`. -/
def rawNonflatLayerVol (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (σ η : ℝ) (Q₀ : DyadicCell n) (ℓ : ℕ) : ℝ :=
  ∑' S : rawNonflatLayer g σ η Q₀ ℓ, S.1.scale ^ n

/-- Total volume of tilt-stopping raw stopping cubes at layer `ℓ`. -/
def rawTiltLayerVol (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (σ η : ℝ) (Q₀ : DyadicCell n) (ℓ : ℕ) : ℝ :=
  ∑' S : rawTiltLayer g σ η Q₀ ℓ, S.1.scale ^ n

/-- Total slope-martingale energy `∑_{Q ∈ coronaLayer ℓ} E(g, Q)` at layer `ℓ`. -/
def coronaLayerEnergy (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (σ η : ℝ) (Q₀ : DyadicCell n) (ℓ : ℕ) : ℝ :=
  ∑' Q : coronaLayer g σ η Q₀ ℓ, slopeEnergy g Q.1.cube

private lemma summable_coronaLayerVol
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (σ η : ℝ) (Q₀ : DyadicCell n) (ℓ : ℕ) :
    Summable fun Q : coronaLayer g σ η Q₀ ℓ ↦ Q.1.scale ^ n :=
  (summable_and_tsum_scale_pow_le_of_pairwiseDisjoint_subcube (coronaLayer g σ η Q₀ ℓ)
    (coronaLayer_subcube g σ η Q₀ ℓ) (pairwiseDisjoint_coronaLayer g σ η Q₀ ℓ)).1

private lemma summable_nonflatLayerVol
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (σ η : ℝ) (Q₀ : DyadicCell n) (ℓ : ℕ) :
    Summable fun Q : nonflatLayer g σ η Q₀ ℓ ↦ Q.1.scale ^ n :=
  (summable_and_tsum_scale_pow_le_of_pairwiseDisjoint_subcube (nonflatLayer g σ η Q₀ ℓ)
    (fun Q hQ ↦ coronaLayer_subcube g σ η Q₀ ℓ Q hQ.1)
    ((pairwiseDisjoint_coronaLayer g σ η Q₀ ℓ).mono fun _ h ↦ h.1)).1

private lemma summable_rawNonflatLayerVol
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (σ η : ℝ) (Q₀ : DyadicCell n) (ℓ : ℕ) :
    Summable fun S : rawNonflatLayer g σ η Q₀ ℓ ↦ S.1.scale ^ n :=
  (summable_and_tsum_scale_pow_le_of_pairwiseDisjoint_subcube (rawNonflatLayer g σ η Q₀ ℓ)
    (fun _S ⟨Q, hQ, _, _, hS, _⟩ ↦
      DyadicCell.subcube_trans hS.1 (coronaLayer_subcube g σ η Q₀ ℓ Q hQ))
    (pairwiseDisjoint_rawNonflatLayer g σ η Q₀ ℓ)).1

private lemma summable_rawTiltLayerVol
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (σ η : ℝ) (Q₀ : DyadicCell n) (ℓ : ℕ) :
    Summable fun S : rawTiltLayer g σ η Q₀ ℓ ↦ S.1.scale ^ n :=
  (summable_and_tsum_scale_pow_le_of_pairwiseDisjoint_subcube (rawTiltLayer g σ η Q₀ ℓ)
    (fun _S ⟨Q, hQ, _, _, hS, _, _⟩ ↦
      DyadicCell.subcube_trans hS.1 (coronaLayer_subcube g σ η Q₀ ℓ Q hQ))
    (pairwiseDisjoint_rawTiltLayer g σ η Q₀ ℓ)).1

private lemma summable_coronaLayerEnergy
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    (hg : LipschitzWith 1 g) (σ η : ℝ) (Q₀ : DyadicCell n) (ℓ : ℕ) :
    Summable fun Q : coronaLayer g σ η Q₀ ℓ ↦ slopeEnergy g Q.1.cube := by
  refine Summable.of_nonneg_of_le (fun Q ↦ slopeEnergy_nonneg g Q.1.cube) (fun Q ↦ ?_)
    ((summable_coronaLayerVol g σ η Q₀ ℓ).mul_left ((n : ℝ) * (n + 1)))
  have hfin : volume Q.1.cube ≠ ⊤ := by
    rw [DyadicCell.cube_def, volume_dyadicCube]; exact ENNReal.ofReal_ne_top
  have hreal : volume.real Q.1.cube = Q.1.scale ^ n := by
    rw [DyadicCell.cube_def, volume_real_dyadicCube, DyadicCell.scale_def]
  have hpos : 0 < volume.real Q.1.cube := by rw [hreal]; exact pow_pos Q.1.scale_pos n
  have hle := slopeEnergy_le hg hfin hpos
  rwa [hreal] at hle

private lemma sum_nonflat_le_dorronsoro (hn : 1 ≤ n)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    (hg : LipschitzWith 1 g)
    (hsupp : ∀ x : EuclideanSpace ℝ (Fin n),
      (∃ m, x m ∉ Set.Ioo (1 / 8 : ℝ) (7 / 8)) → g x = 0)
    {σ η : ℝ} (hσ : 0 < σ) (hη : 0 < η)
    {Q₀ : DyadicCell n} (hQ₀ : isInnerGen6Cell Q₀) (K : ℕ) :
    ∑ ℓ ∈ Finset.range K, (nonflatLayerVol g σ η Q₀ ℓ + rawNonflatLayerVol g σ η Q₀ ℓ) ≤
      dorronsoroConst n / η := by
  classical
  let s : Finset (ℕ × Bool) := (Finset.range K) ×ˢ (Finset.univ : Finset Bool)
  let D : ℕ × Bool → Set (DyadicCell n) := fun p ↦
    if p.2 then rawNonflatLayer g σ η Q₀ p.1 else nonflatLayer g σ η Q₀ p.1
  have hdisj_all := nonflat_families_disjoint hn g η hσ Q₀
  have hdisj : Set.Pairwise (s : Set (ℕ × Bool)) fun p₁ p₂ ↦ Disjoint (D p₁) (D p₂) := by
    rintro ⟨ℓ₁, b₁⟩ _ ⟨ℓ₂, b₂⟩ _ hne
    cases b₁ <;> cases b₂
    · exact hdisj_all.1 ℓ₁ ℓ₂ (fun h ↦ hne (by subst h; rfl))
    · exact hdisj_all.2.2 ℓ₁ ℓ₂
    · exact (hdisj_all.2.2 ℓ₂ ℓ₁).symm
    · exact hdisj_all.2.1 ℓ₁ ℓ₂ (fun h ↦ hne (by subst h; rfl))
  have hfin : ∀ F : Finset (DyadicCell n),
      (∀ S ∈ F, ∃ p ∈ s, S ∈ D p) → ∑ S ∈ F, S.scale ^ n ≤ dorronsoroConst n / η := by
    intro F hF
    refine dorronsoro_sum_finset_le hg hsupp hη hQ₀ F fun S hS ↦ ?_
    obtain ⟨⟨ℓ, b⟩, _, hSD⟩ := hF S hS
    cases b
    · exact ⟨coronaLayer_subcube g σ η Q₀ ℓ S hSD.1, hSD.2⟩
    · rcases hSD with ⟨Q, hQ, _, _, hSQ, hSnf⟩
      exact ⟨DyadicCell.subcube_trans hSQ.1 (coronaLayer_subcube g σ η Q₀ ℓ Q hQ), hSnf⟩
  have hsum := sum_tsum_le_of_pairwiseDisjoint_finset s D hdisj
    (fun S : DyadicCell n ↦ S.scale ^ n) (fun S ↦ pow_nonneg S.scale_pos.le n)
    (dorronsoroConst n / η) hfin
  have heq : ∑ p ∈ s, ∑' S : D p, S.1.scale ^ n =
      ∑ ℓ ∈ Finset.range K, (nonflatLayerVol g σ η Q₀ ℓ + rawNonflatLayerVol g σ η Q₀ ℓ) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    simp [D, nonflatLayerVol, rawNonflatLayerVol, add_comm]
  linarith

private lemma coronaLayerEnergy_step
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    (hg : LipschitzWith 1 g) {σ : ℝ} (η : ℝ) (hσ : 0 < σ) (hn : 1 ≤ n)
    (Q₀ : DyadicCell n) (ℓ : ℕ) :
    coronaLayerEnergy g σ η Q₀ (ℓ + 1) + (σ / 16) ^ 2 * rawTiltLayerVol g σ η Q₀ ℓ ≤
      coronaLayerEnergy g σ η Q₀ ℓ := by
  classical
  have hfin_bound : ∀ (F_next : Finset (coronaLayer g σ η Q₀ (ℓ + 1)))
      (F_tilt : Finset (rawTiltLayer g σ η Q₀ ℓ)),
      (∑ R ∈ F_next, slopeEnergy g R.1.cube) +
        (σ / 16) ^ 2 * ∑ S ∈ F_tilt, S.1.scale ^ n ≤
        coronaLayerEnergy g σ η Q₀ ℓ := by
    intro F_next F_tilt
    have hpar_next : ∀ R : coronaLayer g σ η Q₀ (ℓ + 1),
        ∃ Q : coronaLayer g σ η Q₀ ℓ, R.1 ∈ cellChildren g σ η Q.1 := fun R ↦ by
      rcases Set.mem_iUnion₂.mp R.2 with ⟨Q, hQ, hRQ⟩
      exact ⟨⟨Q, hQ⟩, hRQ⟩
    let parN : coronaLayer g σ η Q₀ (ℓ + 1) → coronaLayer g σ η Q₀ ℓ :=
      fun R ↦ Classical.choose (hpar_next R)
    have hparN_spec : ∀ R, R.1 ∈ cellChildren g σ η (parN R).1 :=
      fun R ↦ Classical.choose_spec (hpar_next R)
    have hpar_tilt : ∀ S : rawTiltLayer g σ η Q₀ ℓ,
        ∃ Q : coronaLayer g σ η Q₀ ℓ,
          isFlatCell g η Q.1 ∧ isNonDegenerateCell g σ Q.1 ∧
            rawStopCell g σ η Q.1 S.1 ∧
            (σ / 16) ^ 2 <
              frobNormSq (fun i m ↦ slopeAvgEntry g S.1.cube i m - slopeAvgEntry g Q.1.cube i m) :=
      fun S ↦ by
        rcases S.2 with ⟨Q, hQ, hQf, hQnd, hSQ, _, htilt⟩
        exact ⟨⟨Q, hQ⟩, hQf, hQnd, hSQ, htilt⟩
    let parT : rawTiltLayer g σ η Q₀ ℓ → coronaLayer g σ η Q₀ ℓ :=
      fun S ↦ Classical.choose (hpar_tilt S)
    have hparT_spec : ∀ S,
        isFlatCell g η (parT S).1 ∧ isNonDegenerateCell g σ (parT S).1 ∧
          rawStopCell g σ η (parT S).1 S.1 ∧
          (σ / 16) ^ 2 <
            frobNormSq
              (fun i m ↦ slopeAvgEntry g S.1.cube i m - slopeAvgEntry g (parT S).1.cube i m) :=
      fun S ↦ Classical.choose_spec (hpar_tilt S)
    let F_par : Finset (coronaLayer g σ η Q₀ ℓ) := F_next.image parN ∪ F_tilt.image parT
    have hsplitN : ∑ R ∈ F_next, slopeEnergy g R.1.cube =
        ∑ Q ∈ F_par, ∑ R ∈ F_next.filter (fun R ↦ parN R = Q), slopeEnergy g R.1.cube :=
      (Finset.sum_fiberwise_of_maps_to
        (fun R hR ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem parN hR)) _).symm
    have hsplitT : ∑ S ∈ F_tilt, S.1.scale ^ n =
        ∑ Q ∈ F_par, ∑ S ∈ F_tilt.filter (fun S ↦ parT S = Q), S.1.scale ^ n :=
      (Finset.sum_fiberwise_of_maps_to
        (fun S hS ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem parT hS)) _).symm
    have hperQ : ∀ Q ∈ F_par,
        (∑ R ∈ F_next.filter (fun R ↦ parN R = Q), slopeEnergy g R.1.cube) +
          (σ / 16) ^ 2 * ∑ S ∈ F_tilt.filter (fun S ↦ parT S = Q), S.1.scale ^ n ≤
          slopeEnergy g Q.1.cube := by
      intro Q _
      let FnQ := F_next.filter (fun R ↦ parN R = Q)
      let FtQ := F_tilt.filter (fun S ↦ parT S = Q)
      have hQ_fin : volume Q.1.cube ≠ ⊤ := by
        rw [DyadicCell.cube_def, volume_dyadicCube]; exact ENNReal.ofReal_ne_top
      by_cases hgood : isFlatCell g η Q.1 ∧ isNonDegenerateCell g σ Q.1
      · have hraw_ex : ∀ R ∈ FnQ, ∃ S : DyadicCell n,
            rawStopCell g σ η Q.1 S ∧ R.1.subcube S := by
          intro R hR
          have hpar := (Finset.mem_filter.mp hR).2
          have hchild : R.1 ∈ cellChildren g σ η Q.1 := hpar ▸ hparN_spec R
          have hW : whitneyStopCell g σ η Q.1 R.1 := by
            rw [cellChildren_of_good hgood.1 hgood.2] at hchild; exact hchild
          obtain ⟨S, hS, hRS, _⟩ := whitneyStopCell_strict_subcube_rawStop hn hσ hW
          exact ⟨S, hS, hRS⟩
        let rawPar : coronaLayer g σ η Q₀ (ℓ + 1) → DyadicCell n := fun R ↦
          if h : R ∈ FnQ then Classical.choose (hraw_ex R h) else Q.1
        let Fraw : Finset (DyadicCell n) := FnQ.image rawPar ∪ FtQ.image Subtype.val
        have hFraw_raw : ∀ S ∈ Fraw, rawStopCell g σ η Q.1 S := by
          intro S hS
          rcases Finset.mem_union.mp hS with h1 | h2
          · rcases Finset.mem_image.mp h1 with ⟨R, hR, rfl⟩
            simp only [rawPar, hR, ↓reduceDIte]
            exact (Classical.choose_spec (hraw_ex R hR)).1
          · rcases Finset.mem_image.mp h2 with ⟨S', hS', rfl⟩
            have hpar := (Finset.mem_filter.mp hS').2
            exact hpar ▸ (hparT_spec S').2.2.1
        have hN_le_raw : ∑ R ∈ FnQ, slopeEnergy g R.1.cube ≤
            ∑ S ∈ Fraw, slopeEnergy g S.cube := by
          rw [← Finset.sum_fiberwise_of_maps_to
            (fun R hR ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem rawPar hR))]
          refine Finset.sum_le_sum fun S hS ↦ ?_
          let FnS := FnQ.filter (fun R ↦ rawPar R = S)
          have hS_fin : volume S.cube ≠ ⊤ := by
            rw [DyadicCell.cube_def, volume_dyadicCube]; exact ENNReal.ofReal_ne_top
          have hdrop := slopeEnergy_martingale_drop hg hS_fin FnS (fun R ↦ R.1.cube)
            (fun R _ ↦ measurableSet_dyadicCube n R.1.gen R.1.idx)
            (fun R hR ↦ by
              rcases Finset.mem_filter.mp hR with ⟨hRn, hEq⟩
              rw [← hEq]; simp only [rawPar, hRn, ↓reduceDIte]
              exact (Classical.choose_spec (hraw_ex R hRn)).2.2)
            (fun R _ ↦ by
              rw [DyadicCell.cube_def, volume_real_dyadicCube]
              exact pow_pos R.1.scale_pos n)
            (fun R₁ _ R₂ _ hne ↦ pairwiseDisjoint_coronaLayer g σ η Q₀ (ℓ + 1) R₁.2 R₂.2
              (Subtype.coe_ne_coe.mpr hne))
          have hnonneg : 0 ≤ ∑ R ∈ FnS, volume.real R.1.cube *
              frobNormSq (fun i m ↦ slopeAvgEntry g R.1.cube i m - slopeAvgEntry g S.cube i m) :=
            Finset.sum_nonneg fun R _ ↦ mul_nonneg ENNReal.toReal_nonneg (frobNormSq_nonneg _)
          linarith
        have hT_le_raw : (σ / 16) ^ 2 * ∑ S ∈ FtQ, S.1.scale ^ n ≤
            ∑ S ∈ Fraw, volume.real S.cube *
              frobNormSq (fun i m ↦ slopeAvgEntry g S.cube i m - slopeAvgEntry g Q.1.cube i m) := by
          have h1 : (σ / 16) ^ 2 * ∑ S ∈ FtQ, S.1.scale ^ n ≤
              ∑ S ∈ FtQ, volume.real S.1.cube *
                frobNormSq (fun i m ↦
                  slopeAvgEntry g S.1.cube i m - slopeAvgEntry g Q.1.cube i m) := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun S hS ↦ ?_
            have hpar := (Finset.mem_filter.mp hS).2
            have htilt : (σ / 16) ^ 2 < frobNormSq (fun i m ↦
                slopeAvgEntry g S.1.cube i m - slopeAvgEntry g Q.1.cube i m) :=
              hpar ▸ (hparT_spec S).2.2.2
            have hvol : volume.real S.1.cube = S.1.scale ^ n := by
              rw [DyadicCell.cube_def, volume_real_dyadicCube, DyadicCell.scale_def]
            rw [hvol, mul_comm]
            exact mul_le_mul_of_nonneg_left htilt.le (pow_nonneg S.1.scale_pos.le n)
          have h2 : ∑ S ∈ FtQ, volume.real S.1.cube *
                frobNormSq (fun i m ↦
                  slopeAvgEntry g S.1.cube i m - slopeAvgEntry g Q.1.cube i m) =
              ∑ S ∈ FtQ.image Subtype.val, volume.real S.cube *
                frobNormSq (fun i m ↦
                  slopeAvgEntry g S.cube i m - slopeAvgEntry g Q.1.cube i m) :=
            (Finset.sum_image
              (f := fun S : DyadicCell n ↦ volume.real S.cube *
                frobNormSq (fun i m ↦
                  slopeAvgEntry g S.cube i m - slopeAvgEntry g Q.1.cube i m))
              (fun _ _ _ _ h ↦ Subtype.ext h)).symm
          have h3 : ∑ S ∈ FtQ.image Subtype.val, volume.real S.cube *
                frobNormSq (fun i m ↦
                  slopeAvgEntry g S.cube i m - slopeAvgEntry g Q.1.cube i m) ≤
              ∑ S ∈ Fraw, volume.real S.cube *
                frobNormSq (fun i m ↦
                  slopeAvgEntry g S.cube i m - slopeAvgEntry g Q.1.cube i m) :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right fun S _ _ ↦
              mul_nonneg ENNReal.toReal_nonneg (frobNormSq_nonneg _)
          exact h1.trans (h2.trans_le h3)
        have hdropQ := slopeEnergy_martingale_drop hg hQ_fin Fraw (fun S ↦ S.cube)
          (fun S _ ↦ measurableSet_dyadicCube n S.gen S.idx)
          (fun S hS ↦ (hFraw_raw S hS).1.2)
          (fun S _ ↦ by
            rw [DyadicCell.cube_def, volume_real_dyadicCube]; exact pow_pos S.scale_pos n)
          (fun S₁ h₁ S₂ h₂ hne ↦ pairwiseDisjoint_isMaximalSubcube Q.1 (rawStopPred g σ η Q.1)
            (hFraw_raw S₁ h₁) (hFraw_raw S₂ h₂) hne)
        linarith
      · have hFtQ_empty : FtQ = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro S hS
          have hpar := (Finset.mem_filter.mp hS).2
          have hsp := hparT_spec S
          rw [hpar] at hsp
          exact hgood ⟨hsp.1, hsp.2.1⟩
        change (∑ R ∈ FnQ, slopeEnergy g R.1.cube) +
            (σ / 16) ^ 2 * ∑ S ∈ FtQ, S.1.scale ^ n ≤ slopeEnergy g Q.1.cube
        rw [hFtQ_empty, Finset.sum_empty, mul_zero, add_zero]
        have hdrop := slopeEnergy_martingale_drop hg hQ_fin FnQ (fun R ↦ R.1.cube)
          (fun R _ ↦ measurableSet_dyadicCube n R.1.gen R.1.idx)
          (fun R hR ↦ by
            have hpar := (Finset.mem_filter.mp hR).2
            exact (cellChildren_subcube (hpar ▸ hparN_spec R)).2)
          (fun R _ ↦ by
            rw [DyadicCell.cube_def, volume_real_dyadicCube]; exact pow_pos R.1.scale_pos n)
          (fun R₁ _ R₂ _ hne ↦ pairwiseDisjoint_coronaLayer g σ η Q₀ (ℓ + 1) R₁.2 R₂.2
            (Subtype.coe_ne_coe.mpr hne))
        have hnonneg : 0 ≤ ∑ R ∈ FnQ, volume.real R.1.cube *
            frobNormSq (fun i m ↦ slopeAvgEntry g R.1.cube i m - slopeAvgEntry g Q.1.cube i m) :=
          Finset.sum_nonneg fun R _ ↦ mul_nonneg ENNReal.toReal_nonneg (frobNormSq_nonneg _)
        linarith
    have hsum_par : (∑ R ∈ F_next, slopeEnergy g R.1.cube) +
        (σ / 16) ^ 2 * ∑ S ∈ F_tilt, S.1.scale ^ n ≤
        ∑ Q ∈ F_par, slopeEnergy g Q.1.cube := by
      rw [hsplitN, hsplitT, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum hperQ
    exact hsum_par.trans ((summable_coronaLayerEnergy hg σ η Q₀ ℓ).sum_le_tsum F_par
      fun Q _ ↦ slopeEnergy_nonneg g Q.1.cube)
  have hstep1 : ∀ F_tilt : Finset (rawTiltLayer g σ η Q₀ ℓ),
      coronaLayerEnergy g σ η Q₀ (ℓ + 1) + (σ / 16) ^ 2 * ∑ S ∈ F_tilt, S.1.scale ^ n ≤
        coronaLayerEnergy g σ η Q₀ ℓ := by
    intro F_tilt
    have h1 : coronaLayerEnergy g σ η Q₀ (ℓ + 1) ≤
        coronaLayerEnergy g σ η Q₀ ℓ - (σ / 16) ^ 2 * ∑ S ∈ F_tilt, S.1.scale ^ n :=
      Real.tsum_le_of_sum_le (fun R ↦ slopeEnergy_nonneg g R.1.cube)
        (fun F_next ↦ by linarith [hfin_bound F_next F_tilt])
    linarith
  have hsq_pos : 0 < (σ / 16) ^ 2 := by positivity
  have hstep2 : rawTiltLayerVol g σ η Q₀ ℓ ≤
      (coronaLayerEnergy g σ η Q₀ ℓ - coronaLayerEnergy g σ η Q₀ (ℓ + 1)) / (σ / 16) ^ 2 := by
    refine Real.tsum_le_of_sum_le (fun S ↦ pow_nonneg S.1.scale_pos.le n) fun F_tilt ↦ ?_
    rw [le_div_iff₀' hsq_pos]
    linarith [hstep1 F_tilt]
  rw [le_div_iff₀' hsq_pos] at hstep2
  linarith

private lemma sum_rawTilt_le_martingale (hn : 1 ≤ n)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    (hg : LipschitzWith 1 g) {σ : ℝ} (η : ℝ) (hσ : 0 < σ) (Q₀ : DyadicCell n) (K : ℕ) :
    ∑ ℓ ∈ Finset.range K, rawTiltLayerVol g σ η Q₀ ℓ ≤
      ((n : ℝ) * (n + 1)) / (σ / 16) ^ 2 := by
  have htele : ∀ k : ℕ, coronaLayerEnergy g σ η Q₀ k +
      (σ / 16) ^ 2 * ∑ ℓ ∈ Finset.range k, rawTiltLayerVol g σ η Q₀ ℓ ≤
      coronaLayerEnergy g σ η Q₀ 0 := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
        rw [Finset.sum_range_succ, mul_add]
        have hstep := coronaLayerEnergy_step hg η hσ hn Q₀ m
        linarith
  have hE0 : coronaLayerEnergy g σ η Q₀ 0 ≤ (n : ℝ) * (n + 1) := by
    have heq : coronaLayerEnergy g σ η Q₀ 0 = slopeEnergy g Q₀.cube := by
      unfold coronaLayerEnergy
      simp
    rw [heq]
    have hfin : volume Q₀.cube ≠ ⊤ := by
      rw [DyadicCell.cube_def, volume_dyadicCube]; exact ENNReal.ofReal_ne_top
    have hreal : volume.real Q₀.cube = Q₀.scale ^ n := by
      rw [DyadicCell.cube_def, volume_real_dyadicCube, DyadicCell.scale_def]
    have hpos : 0 < volume.real Q₀.cube := by rw [hreal]; exact pow_pos Q₀.scale_pos n
    have hle1 : Q₀.scale ^ n ≤ 1 := pow_le_one₀ Q₀.scale_pos.le (dyadicScale_le_one Q₀.gen)
    calc slopeEnergy g Q₀.cube
        ≤ ((n : ℝ) * (n + 1)) * volume.real Q₀.cube := slopeEnergy_le hg hfin hpos
      _ = ((n : ℝ) * (n + 1)) * Q₀.scale ^ n := by rw [hreal]
      _ ≤ ((n : ℝ) * (n + 1)) * 1 := mul_le_mul_of_nonneg_left hle1 (by positivity)
      _ = (n : ℝ) * (n + 1) := mul_one _
  have hEK : 0 ≤ coronaLayerEnergy g σ η Q₀ K :=
    tsum_nonneg fun Q ↦ slopeEnergy_nonneg g Q.1.cube
  have hsq_pos : 0 < (σ / 16) ^ 2 := by positivity
  rw [le_div_iff₀' hsq_pos]
  linarith [htele K]

private lemma coronaLayerVol_succ_le_self
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (σ η : ℝ) (Q₀ : DyadicCell n) (ℓ : ℕ) :
    coronaLayerVol g σ η Q₀ (ℓ + 1) ≤ coronaLayerVol g σ η Q₀ ℓ := by
  classical
  refine Real.tsum_le_of_sum_le (fun R ↦ pow_nonneg R.1.scale_pos.le n) fun F_next ↦ ?_
  have hpar_ex : ∀ R : coronaLayer g σ η Q₀ (ℓ + 1),
      ∃ Q : coronaLayer g σ η Q₀ ℓ, R.1 ∈ cellChildren g σ η Q.1 := fun R ↦ by
    rcases Set.mem_iUnion₂.mp R.2 with ⟨Q, hQ, hRQ⟩
    exact ⟨⟨Q, hQ⟩, hRQ⟩
  let par : coronaLayer g σ η Q₀ (ℓ + 1) → coronaLayer g σ η Q₀ ℓ :=
    fun R ↦ Classical.choose (hpar_ex R)
  have hpar_spec : ∀ R, R.1 ∈ cellChildren g σ η (par R).1 :=
    fun R ↦ Classical.choose_spec (hpar_ex R)
  let F_par := F_next.image par
  calc ∑ R ∈ F_next, R.1.scale ^ n
      = ∑ Q ∈ F_par, ∑ R ∈ F_next.filter (fun R ↦ par R = Q), R.1.scale ^ n :=
        (Finset.sum_fiberwise_of_maps_to (fun R hR ↦ Finset.mem_image_of_mem par hR) _).symm
    _ ≤ ∑ Q ∈ F_par, Q.1.scale ^ n := by
        refine Finset.sum_le_sum fun Q _ ↦ ?_
        let FQ := (F_next.filter (fun R ↦ par R = Q)).image Subtype.val
        have hsum_eq : ∑ R ∈ F_next.filter (fun R ↦ par R = Q), R.1.scale ^ n =
            ∑ R ∈ FQ, R.scale ^ n :=
          (Finset.sum_image (f := fun R : DyadicCell n ↦ R.scale ^ n)
            fun _ _ _ _ h ↦ Subtype.ext h).symm
        rw [hsum_eq]
        refine sum_scale_pow_le_of_pairwiseDisjoint_subcube FQ ?_ ?_
        · intro R hR
          rcases Finset.mem_image.mp hR with ⟨R', hR', rfl⟩
          exact cellChildren_subcube ((Finset.mem_filter.mp hR').2 ▸ hpar_spec R')
        · intro R₁ h₁ R₂ h₂ hne
          rcases Finset.mem_image.mp h₁ with ⟨R₁', _, rfl⟩
          rcases Finset.mem_image.mp h₂ with ⟨R₂', _, rfl⟩
          exact pairwiseDisjoint_coronaLayer g σ η Q₀ (ℓ + 1) R₁'.2 R₂'.2 hne
    _ ≤ coronaLayerVol g σ η Q₀ ℓ :=
        (summable_coronaLayerVol g σ η Q₀ ℓ).sum_le_tsum F_par
          fun Q _ ↦ pow_nonneg Q.1.scale_pos.le n

private lemma coronaLayerVol_anti
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (σ η : ℝ) (Q₀ : DyadicCell n) {ℓ₁ ℓ₂ : ℕ} (hle : ℓ₁ ≤ ℓ₂) :
    coronaLayerVol g σ η Q₀ ℓ₂ ≤ coronaLayerVol g σ η Q₀ ℓ₁ := by
  induction hle with
  | refl => exact le_rfl
  | step _ ih => exact (coronaLayerVol_succ_le_self g σ η Q₀ _).trans ih

private lemma coronaLayerVol_succ_le_stops (hn : 1 ≤ n)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    {σ η : ℝ} (hσ : 0 < σ) (Q₀ : DyadicCell n) (ℓ : ℕ) :
    coronaLayerVol g σ η Q₀ (ℓ + 1) ≤
      nonflatLayerVol g σ η Q₀ ℓ + rawNonflatLayerVol g σ η Q₀ ℓ +
        rawTiltLayerVol g σ η Q₀ ℓ := by
  classical
  refine Real.tsum_le_of_sum_le (fun R ↦ pow_nonneg R.1.scale_pos.le n) fun F_next ↦ ?_
  have hcov_ex : ∀ R : coronaLayer g σ η Q₀ (ℓ + 1),
      (∃ S : nonflatLayer g σ η Q₀ ℓ, R.1.subcube S.1) ∨
      (∃ S : rawNonflatLayer g σ η Q₀ ℓ, R.1.subcube S.1) ∨
      (∃ S : rawTiltLayer g σ η Q₀ ℓ, R.1.subcube S.1) := by
    intro R
    rcases Set.mem_iUnion₂.mp R.2 with ⟨Q, hQ, hRQ⟩
    by_cases hflat : isFlatCell g η Q
    · by_cases hnd : isNonDegenerateCell g σ Q
      · have hRW : whitneyStopCell g σ η Q R.1 := by
          rw [cellChildren_of_good hflat hnd] at hRQ; exact hRQ
        obtain ⟨S, hSQ, hRS, _⟩ := whitneyStopCell_strict_subcube_rawStop hn hσ hRW
        by_cases hSf : isFlatCell g η S
        · right; right
          have htilt : (σ / 16) ^ 2 <
              frobNormSq (fun i m ↦ slopeAvgEntry g S.cube i m - slopeAvgEntry g Q.cube i m) := by
            rcases hSQ.2.1.2 with hnf | ht
            · exact absurd hnf (not_lt.mpr hSf)
            · exact ht
          exact ⟨⟨S, Q, hQ, hflat, hnd, hSQ, hSf, htilt⟩, hRS⟩
        · right; left
          exact ⟨⟨S, Q, hQ, hflat, hnd, hSQ, hSf⟩, hRS⟩
      · rw [cellChildren_of_degenerate hflat hnd] at hRQ
        exact False.elim hRQ
    · left
      exact ⟨⟨Q, hQ, hflat⟩, cellChildren_subcube hRQ⟩
  let F1 := F_next.filter fun R ↦ ∃ S : nonflatLayer g σ η Q₀ ℓ, R.1.subcube S.1
  let F2 := (F_next \ F1).filter fun R ↦ ∃ S : rawNonflatLayer g σ η Q₀ ℓ, R.1.subcube S.1
  let F3 := (F_next \ F1) \ F2
  have hsplit_sum : ∑ R ∈ F_next, R.1.scale ^ n =
      (∑ R ∈ F1, R.1.scale ^ n) + (∑ R ∈ F2, R.1.scale ^ n) + ∑ R ∈ F3, R.1.scale ^ n := by
    have h1 : F1 ⊆ F_next := Finset.filter_subset _ _
    have h2 : F2 ⊆ F_next \ F1 := Finset.filter_subset _ _
    have hs1 := (Finset.sum_sdiff h1
      (f := fun R : coronaLayer g σ η Q₀ (ℓ + 1) ↦ R.1.scale ^ n)).symm
    have hs2 := (Finset.sum_sdiff h2
      (f := fun R : coronaLayer g σ η Q₀ (ℓ + 1) ↦ R.1.scale ^ n)).symm
    linarith
  have hbound_part : ∀ {𝒮 : Set (DyadicCell n)},
      Summable (fun S : 𝒮 ↦ S.1.scale ^ n) →
      ∀ (G : Finset (coronaLayer g σ η Q₀ (ℓ + 1))),
      (∀ R ∈ G, ∃ S : 𝒮, R.1.subcube S.1) →
      ∑ R ∈ G, R.1.scale ^ n ≤ ∑' S : 𝒮, S.1.scale ^ n := by
    intro 𝒮 hsum G hG
    by_cases hGne : G.Nonempty
    · obtain ⟨R₀, hR₀⟩ := hGne
      obtain ⟨S₀, _⟩ := hG R₀ hR₀
      let tag : coronaLayer g σ η Q₀ (ℓ + 1) → 𝒮 := fun R ↦
        if h : R ∈ G then Classical.choose (hG R h) else S₀
      let T := G.image tag
      calc ∑ R ∈ G, R.1.scale ^ n
          = ∑ S ∈ T, ∑ R ∈ G.filter (fun R ↦ tag R = S), R.1.scale ^ n :=
            (Finset.sum_fiberwise_of_maps_to (fun R hR ↦ Finset.mem_image_of_mem tag hR) _).symm
        _ ≤ ∑ S ∈ T, S.1.scale ^ n := by
            refine Finset.sum_le_sum fun S _ ↦ ?_
            let GS := (G.filter (fun R ↦ tag R = S)).image Subtype.val
            have heq : ∑ R ∈ G.filter (fun R ↦ tag R = S), R.1.scale ^ n =
                ∑ R ∈ GS, R.scale ^ n :=
              (Finset.sum_image (f := fun R : DyadicCell n ↦ R.scale ^ n)
                fun _ _ _ _ h ↦ Subtype.ext h).symm
            rw [heq]
            refine sum_scale_pow_le_of_pairwiseDisjoint_subcube GS ?_ ?_
            · intro R hR
              rcases Finset.mem_image.mp hR with ⟨R', hR', rfl⟩
              rcases Finset.mem_filter.mp hR' with ⟨hR'G, htag⟩
              rw [← htag]; simp only [tag, hR'G, ↓reduceDIte]
              exact Classical.choose_spec (hG R' hR'G)
            · intro R₁ h₁ R₂ h₂ hne
              rcases Finset.mem_image.mp h₁ with ⟨R₁', _, rfl⟩
              rcases Finset.mem_image.mp h₂ with ⟨R₂', _, rfl⟩
              exact pairwiseDisjoint_coronaLayer g σ η Q₀ (ℓ + 1) R₁'.2 R₂'.2 hne
        _ ≤ ∑' S : 𝒮, S.1.scale ^ n := hsum.sum_le_tsum T fun S _ ↦ pow_nonneg S.1.scale_pos.le n
    · rw [Finset.not_nonempty_iff_eq_empty.mp hGne, Finset.sum_empty]
      exact tsum_nonneg fun S ↦ pow_nonneg S.1.scale_pos.le n
  have hb1 : ∑ R ∈ F1, R.1.scale ^ n ≤ nonflatLayerVol g σ η Q₀ ℓ :=
    hbound_part (summable_nonflatLayerVol g σ η Q₀ ℓ) F1 fun R hR ↦ (Finset.mem_filter.mp hR).2
  have hb2 : ∑ R ∈ F2, R.1.scale ^ n ≤ rawNonflatLayerVol g σ η Q₀ ℓ :=
    hbound_part (summable_rawNonflatLayerVol g σ η Q₀ ℓ) F2 fun R hR ↦ (Finset.mem_filter.mp hR).2
  have hb3 : ∑ R ∈ F3, R.1.scale ^ n ≤ rawTiltLayerVol g σ η Q₀ ℓ := by
    refine hbound_part (summable_rawTiltLayerVol g σ η Q₀ ℓ) F3 fun R hR ↦ ?_
    rcases Finset.mem_sdiff.mp hR with ⟨hR1, hnot2⟩
    rcases Finset.mem_sdiff.mp hR1 with ⟨hRn, hnot1⟩
    rcases hcov_ex R with h1 | h2 | h3
    · exact absurd (Finset.mem_filter.mpr ⟨hRn, h1⟩) hnot1
    · exact absurd (Finset.mem_filter.mpr ⟨hR1, h2⟩) hnot2
    · exact h3
  linarith

/-- Carleson packing budget controlling `K * coronaLayerVol K` across all layers `K`. -/
def coronaCarlesonBound (n : ℕ) (C δ₁ : ℝ) : ℝ :=
  dorronsoroConst n / coronaEta n (coronaSigma n C δ₁) +
    ((n : ℝ) * (n + 1)) / (coronaSigma n C δ₁ / 16) ^ 2

lemma coronaCarlesonBound_pos {n : ℕ} (hn : 1 ≤ n) {C δ₁ : ℝ} (hC : 0 < C) (hδ₁ : 0 < δ₁) :
    0 < coronaCarlesonBound n C δ₁ := by
  unfold coronaCarlesonBound
  have h1 := dorronsoroConst_pos n
  have h2 := coronaEta_pos hn (coronaSigma_pos hn hC hδ₁)
  have h3 := coronaSigma_pos hn hC hδ₁
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  positivity

/-- Explicit number of corona layers `K(n, C, δ₁) ≥ 1` guaranteeing that the `K`-th layer
carries `H^n`-measure at most `δ₁ / 4`. -/
def coronaLayers (n : ℕ) (C δ₁ : ℝ) : ℕ :=
  Nat.ceil (4 * euclideanHausdorffRatio n * coronaCarlesonBound n C δ₁ / δ₁) + 1

lemma coronaLayers_pos (n : ℕ) (C δ₁ : ℝ) : 0 < coronaLayers n C δ₁ :=
  Nat.succ_pos _

/-- The `K`-th corona layer (with `K = coronaLayers n C δ₁`) has image `H^n`-measure at most
`δ₁ / 4`. -/
theorem coronaLayer_measure_le (hn : 1 ≤ n) {C δ₁ : ℝ} (hC : 0 < C) (hδ₁ : 0 < δ₁)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    (hg : LipschitzWith 1 g)
    (hsupp : ∀ x : EuclideanSpace ℝ (Fin n),
      (∃ m, x m ∉ Set.Ioo (1 / 8 : ℝ) (7 / 8)) → g x = 0)
    {Q₀ : DyadicCell n} (hQ₀ : isInnerGen6Cell Q₀) :
    μH[n] (g '' (WithLp.toLp 2 ''
      ⋃ Q ∈ coronaLayer g (coronaSigma n C δ₁) (coronaEta n (coronaSigma n C δ₁))
        Q₀ (coronaLayers n C δ₁), Q.cube)) ≤ ENNReal.ofReal (δ₁ / 4) := by
  let σ : ℝ := coronaSigma n C δ₁
  let η : ℝ := coronaEta n σ
  let K : ℕ := coronaLayers n C δ₁
  have hσ : 0 < σ := coronaSigma_pos hn hC hδ₁
  have hη : 0 < η := coronaEta_pos hn hσ
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast coronaLayers_pos n C δ₁
  have hK_vol : (K : ℝ) * coronaLayerVol g σ η Q₀ K ≤ coronaCarlesonBound n C δ₁ := by
    have h1 : (K : ℝ) * coronaLayerVol g σ η Q₀ K ≤
        ∑ ℓ ∈ Finset.range K, coronaLayerVol g σ η Q₀ (ℓ + 1) := by
      have hconst : (K : ℝ) * coronaLayerVol g σ η Q₀ K =
          ∑ _ℓ ∈ Finset.range K, coronaLayerVol g σ η Q₀ K := by simp
      rw [hconst]
      refine Finset.sum_le_sum fun ℓ hℓ ↦
        coronaLayerVol_anti g σ η Q₀ (Nat.succ_le_of_lt (Finset.mem_range.mp hℓ))
    have h2 : ∑ ℓ ∈ Finset.range K, coronaLayerVol g σ η Q₀ (ℓ + 1) ≤
        (∑ ℓ ∈ Finset.range K, (nonflatLayerVol g σ η Q₀ ℓ + rawNonflatLayerVol g σ η Q₀ ℓ)) +
          ∑ ℓ ∈ Finset.range K, rawTiltLayerVol g σ η Q₀ ℓ := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun ℓ _ ↦ coronaLayerVol_succ_le_stops hn hσ Q₀ ℓ
    have h3 := sum_nonflat_le_dorronsoro hn hg hsupp hσ hη hQ₀ K
    have h4 := sum_rawTilt_le_martingale hn hg η hσ Q₀ K
    unfold coronaCarlesonBound
    linarith
  have hvol_le : euclideanHausdorffRatio n * coronaLayerVol g σ η Q₀ K ≤ δ₁ / 4 := by
    have hratio := euclideanHausdorffRatio_pos n
    have hCB := coronaCarlesonBound_pos hn hC hδ₁
    have hK_ge : 4 * euclideanHausdorffRatio n * coronaCarlesonBound n C δ₁ / δ₁ ≤ (K : ℝ) := by
      have h1 := Nat.le_ceil (4 * euclideanHausdorffRatio n * coronaCarlesonBound n C δ₁ / δ₁)
      have h2 : (Nat.ceil (4 * euclideanHausdorffRatio n * coronaCarlesonBound n C δ₁ / δ₁) : ℝ) ≤
          (K : ℝ) := by
        simp only [K, coronaLayers, Nat.cast_add, Nat.cast_one]
        linarith
      exact h1.trans h2
    have h4 : 4 * euclideanHausdorffRatio n * coronaCarlesonBound n C δ₁ ≤ (K : ℝ) * δ₁ :=
      (div_le_iff₀ hδ₁).mp hK_ge
    have hmul : (K : ℝ) * (euclideanHausdorffRatio n * coronaLayerVol g σ η Q₀ K) ≤
        (K : ℝ) * (δ₁ / 4) := by
      calc (K : ℝ) * (euclideanHausdorffRatio n * coronaLayerVol g σ η Q₀ K)
          = euclideanHausdorffRatio n * ((K : ℝ) * coronaLayerVol g σ η Q₀ K) := by ring
        _ ≤ euclideanHausdorffRatio n * coronaCarlesonBound n C δ₁ :=
            mul_le_mul_of_nonneg_left hK_vol hratio.le
        _ ≤ (K : ℝ) * (δ₁ / 4) := by linarith
    exact le_of_mul_le_mul_left hmul hK_pos
  have hcov : g '' (WithLp.toLp 2 '' ⋃ Q ∈ coronaLayer g σ η Q₀ K, Q.cube) ⊆
      ⋃ Q : coronaLayer g σ η Q₀ K, g '' (WithLp.toLp 2 '' Q.1.cube) := by
    rintro y ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    rcases Set.mem_iUnion₂.mp hu with ⟨Q, hQ, huQ⟩
    exact Set.mem_iUnion.mpr ⟨⟨Q, hQ⟩, _, ⟨u, huQ, rfl⟩, rfl⟩
  have hpiece : ∀ Q : coronaLayer g σ η Q₀ K,
      μH[n] (g '' (WithLp.toLp 2 '' Q.1.cube)) ≤
        ENNReal.ofReal (euclideanHausdorffRatio n * Q.1.scale ^ n) := by
    intro Q
    refine (hausdorffMeasure_image_le_of_lipschitzOne hg Q.1.cube).trans_eq ?_
    rw [DyadicCell.cube_def, volume_dyadicCube,
      ← ENNReal.ofReal_mul (euclideanHausdorffRatio_pos n).le, DyadicCell.scale_def]
  have htsum_eq : ∑' Q : coronaLayer g σ η Q₀ K,
        ENNReal.ofReal (euclideanHausdorffRatio n * Q.1.scale ^ n) =
      ENNReal.ofReal (euclideanHausdorffRatio n * coronaLayerVol g σ η Q₀ K) := by
    unfold coronaLayerVol
    rw [← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg
      (fun Q ↦ mul_nonneg (euclideanHausdorffRatio_pos n).le (pow_nonneg Q.1.scale_pos.le n))
      ((summable_coronaLayerVol g σ η Q₀ K).mul_left _)]
  calc μH[n] (g '' (WithLp.toLp 2 '' ⋃ Q ∈ coronaLayer g σ η Q₀ K, Q.cube))
      ≤ μH[n] (⋃ Q : coronaLayer g σ η Q₀ K, g '' (WithLp.toLp 2 '' Q.1.cube)) :=
        measure_mono hcov
    _ ≤ ∑' Q : coronaLayer g σ η Q₀ K, μH[n] (g '' (WithLp.toLp 2 '' Q.1.cube)) :=
        measure_iUnion_le _
    _ ≤ ∑' Q : coronaLayer g σ η Q₀ K,
          ENNReal.ofReal (euclideanHausdorffRatio n * Q.1.scale ^ n) := tsum_le_tsum hpiece
    _ = ENNReal.ofReal (euclideanHausdorffRatio n * coronaLayerVol g σ η Q₀ K) := htsum_eq
    _ ≤ ENNReal.ofReal (δ₁ / 4) := ENNReal.ofReal_le_ofReal hvol_le

end CoronaLayerPacking

section PatchTreeAndPigeonhole

variable {n : ℕ}

lemma patchTreeLower_pos (n : ℕ) : ∀ k : ℕ, 0 < patchTreeLower n k
  | 0 => patchTreeBaseLower_pos n
  | k + 1 => patchTreeStepLower_pos n (patchTreeLower_pos n k)

lemma patchTreeUpper_pos (n : ℕ) : ∀ k : ℕ, 0 < patchTreeUpper n k
  | 0 => patchTreeBaseUpper_pos n
  | k + 1 => patchTreeStepUpper_pos n (patchTreeUpper_pos n k) (patchTreeLower_pos n k)

/-- Quantitative BPLG Ahlfors–David regularity constant of the extracted piece `Ω` on `Q₀`. -/
def coronaBPLGConst (n : ℕ) (C δ₁ : ℝ) : ℝ :=
  max (patchTreeUpper n (coronaLayers n C δ₁))
    (patchTreeLower n (coronaLayers n C δ₁))⁻¹

/-- Quantitative BPLG graph-fraction constant of the extracted piece `Ω` on `Q₀`. -/
def coronaBPLGEps (n : ℕ) (C δ₁ : ℝ) : ℝ :=
  patchTreeLower n (coronaLayers n C δ₁)

/-- Quantitative `H^n`-measure lower bound captured by the extracted BPLG piece `Ω` on `Q₀`. -/
def coronaPieceFrac (n : ℕ) (C δ₁ : ℝ) : ℝ :=
  (δ₁ / 2) /
    ((coronaColorCount n (80 * patchRadiusFactor n / coronaSigma n C δ₁) ^
      coronaLayers n C δ₁ : ℕ) : ℝ)

lemma coronaBPLGConst_pos (n : ℕ) (C δ₁ : ℝ) : 0 < coronaBPLGConst n C δ₁ :=
  lt_of_lt_of_le (patchTreeUpper_pos n (coronaLayers n C δ₁)) (le_max_left _ _)

lemma coronaBPLGEps_pos (n : ℕ) (C δ₁ : ℝ) : 0 < coronaBPLGEps n C δ₁ :=
  patchTreeLower_pos n (coronaLayers n C δ₁)

lemma coronaPieceFrac_pos (n : ℕ) (C : ℝ) {δ₁ : ℝ} (hδ₁ : 0 < δ₁) :
    0 < coronaPieceFrac n C δ₁ := by
  unfold coronaPieceFrac
  have hN : 0 < coronaColorCount n (80 * patchRadiusFactor n / coronaSigma n C δ₁) :=
    coronaColorCount_pos n _
  have hpow : (0 : ℝ) <
      ((coronaColorCount n (80 * patchRadiusFactor n / coronaSigma n C δ₁) ^
        coronaLayers n C δ₁ : ℕ) : ℝ) := by
    exact_mod_cast Nat.pow_pos hN
  positivity

/-- **Corona BPLG Piece Extraction on an Inner Generation-6 Cell**:
Given an `(n, C)`-ADR set `E`, a compactly supported `1`-Lipschitz map `g`, an inner generation-6
dyadic cell `Q₀`, and a subset `A₀ ⊆ Q₀.cube` with `μH[n] (E ∩ g(A₀)) ≥ δ₁`, there exists a
quantitative BPLG set `Ω` with `HasBPLGWith n (coronaBPLGConst n C δ₁) (coronaBPLGEps n C δ₁) 1 Ω`
capturing at least `coronaPieceFrac n C δ₁` of `μH[n] (E ∩ g(A₀))`. -/
theorem exists_bplg_piece_on_innerGen6Cell (hn : 1 ≤ n)
    {C δ₁ : ℝ} (hC : 0 < C) (hδ₁ : 0 < δ₁)
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE : IsADRegularSetWith n C E)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    (hg : LipschitzWith 1 g)
    (hsupp : ∀ x : EuclideanSpace ℝ (Fin n),
      (∃ m, x m ∉ Set.Ioo (1 / 8 : ℝ) (7 / 8)) → g x = 0)
    {Q₀ : DyadicCell n} (hQ₀ : isInnerGen6Cell Q₀)
    {A₀ : Set (Fin n → ℝ)} (hA₀_sub : A₀ ⊆ Q₀.cube)
    (hmeas : ENNReal.ofReal δ₁ ≤ μH[n] (E ∩ g '' (WithLp.toLp 2 '' A₀))) :
    ∃ Ω : Set (EuclideanSpace ℝ (Fin (n + 1))),
      HasBPLGWith n (coronaBPLGConst n C δ₁) (coronaBPLGEps n C δ₁) 1 Ω ∧
        ENNReal.ofReal (coronaPieceFrac n C δ₁) ≤
          μH[n] (E ∩ g '' (WithLp.toLp 2 '' A₀) ∩ Ω) := by
  classical
  let σ : ℝ := coronaSigma n C δ₁
  let η : ℝ := coronaEta n σ
  let ρ : ℝ := patchRadiusFactor n
  let sep : ℝ := 20 * ρ / σ
  let K : ℕ := coronaLayers n C δ₁
  let N : ℕ := coronaColorCount n (4 * sep)
  have hσ_pos : 0 < σ := coronaSigma_pos hn hC hδ₁
  have hσ_le : σ ≤ 1 := coronaSigma_le_one n C δ₁
  have hρ_pos : 0 < ρ := patchRadiusFactor_pos hn
  have hρ_bound3 : ((1 : ℝ≥0) : ℝ) * Real.sqrt n ≤ 3 * ρ := by
    simp only [ρ, patchRadiusFactor_def, NNReal.coe_one, one_mul]
    nlinarith [Real.sqrt_nonneg n]
  have hρ_bound4 : 4 * ((1 : ℝ≥0) : ℝ) * Real.sqrt n ≤ ρ := by
    simp only [ρ, patchRadiusFactor_def, NNReal.coe_one, mul_one]
    nlinarith [Real.sqrt_nonneg n]
  have hsep_nn : 0 ≤ sep := by positivity
  have hN_pos : 0 < N := coronaColorCount_pos n (4 * sep)
  have hK_pos : 0 < K := coronaLayers_pos n C δ₁
  let A₁ : Set (Fin n → ℝ) := prunedSubset g σ η Q₀ A₀
  let L_K : Set (Fin n → ℝ) := ⋃ Q ∈ coronaLayer g σ η Q₀ K, Q.cube
  let A₂ : Set (Fin n → ℝ) := A₁ \ L_K
  have hA₁_meas : ENNReal.ofReal ((3 / 4 : ℝ) * δ₁) ≤ μH[n] (E ∩ g '' (WithLp.toLp 2 '' A₁)) :=
    corona_prunedSubset_measure_lower hn hC hδ₁ hE hg hQ₀ hmeas
  have hLK_meas : μH[n] (g '' (WithLp.toLp 2 '' L_K)) ≤ ENNReal.ofReal (δ₁ / 4) :=
    coronaLayer_measure_le hn hC hδ₁ hg hsupp hQ₀
  have hA₂_meas : ENNReal.ofReal (δ₁ / 2) ≤ μH[n] (E ∩ g '' (WithLp.toLp 2 '' A₂)) := by
    have hsplit : E ∩ g '' (WithLp.toLp 2 '' A₁) ⊆
        (E ∩ g '' (WithLp.toLp 2 '' A₂)) ∪ (g '' (WithLp.toLp 2 '' L_K)) := by
      rintro y ⟨hyE, _, ⟨u, huA₁, rfl⟩, rfl⟩
      by_cases huL : u ∈ L_K
      · exact Or.inr ⟨_, ⟨u, huL, rfl⟩, rfl⟩
      · exact Or.inl ⟨hyE, _, ⟨u, ⟨huA₁, huL⟩, rfl⟩, rfl⟩
    have hadd : ENNReal.ofReal (δ₁ / 2) + ENNReal.ofReal (δ₁ / 4) ≤
        μH[n] (E ∩ g '' (WithLp.toLp 2 '' A₂)) + ENNReal.ofReal (δ₁ / 4) := by
      have hsum : ENNReal.ofReal (δ₁ / 2) + ENNReal.ofReal (δ₁ / 4) =
          ENNReal.ofReal ((3 / 4 : ℝ) * δ₁) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring
      rw [hsum]
      exact hA₁_meas.trans ((measure_mono hsplit).trans
        ((measure_union_le _ _).trans (add_le_add le_rfl hLK_meas)))
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hadd
  obtain ⟨Γ₀, hΓ₀_graph, hΓ₀_cov, hΓ₀_attach⟩ :=
    exists_baseGraph hn hg hσ_pos hρ_pos hρ_bound4
      (fun _ _ _ hu₁ _ hu₂ ↦
        coronaTree_cone_bound hn hg hσ_pos hσ_le hQ₀ Q₀.subcube_refl ‹_› hu₁ hu₂)
  let patchData (Q : DyadicCell n) :
      (EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) ×
        (EuclideanSpace ℝ (Fin n) → ℝ) × EuclideanSpace ℝ (Fin n) :=
    if h : Q.subcube Q₀ then
      let hex :=
        exists_cellPatch hn hg hσ_pos hρ_pos hρ_bound4
          (fun hflat _ _ hu₁ _ hu₂ ↦
            coronaTree_cone_bound hn hg hσ_pos hσ_le hQ₀ h hflat hu₁ hu₂)
      let R := Classical.choose hex
      let hex2 := Classical.choose_spec hex
      let φ := Classical.choose hex2
      let hex3 := Classical.choose_spec hex2
      let u₀ := Classical.choose hex3
      (R, φ, u₀)
    else
      (LinearIsometryEquiv.refl ℝ _, fun _ ↦ 0, 0)
  have hpatch_spec : ∀ Q : DyadicCell n, Q.subcube Q₀ →
      LipschitzWith 1 (patchData Q).2.1 ∧
        graphPatch (patchData Q).1 (patchData Q).2.1 (patchData Q).2.2 (cellRadius ρ Q / 4) ⊆
          Metric.ball (cellCenterImg g Q) (cellRadius ρ Q) ∧
        (isFlatCell g η Q → isNonDegenerateCell g σ Q →
          g '' (WithLp.toLp 2 '' coronaGraphDomain g σ η Q) ⊆
            graphPatch (patchData Q).1 (patchData Q).2.1 (patchData Q).2.2 (cellRadius ρ Q / 4)) ∧
        (∀ S ∈ cellChildren g σ η Q,
          ∃ z ∈ graphPatch (patchData Q).1 (patchData Q).2.1 (patchData Q).2.2
            (cellRadius ρ Q / 4), dist (cellCenterImg g S) z ≤ cellRadius ρ S / 2) := by
    intro Q hQQ₀
    simp only [patchData, hQQ₀, ↓reduceDIte]
    exact Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec
        (exists_cellPatch hn hg hσ_pos hρ_pos hρ_bound4
          (fun hflat _ _ hu₁ _ hu₂ ↦
            coronaTree_cone_bound hn hg hσ_pos hσ_le hQ₀ hQQ₀ hflat hu₁ hu₂))))
  let sibCol (Q : DyadicCell n) : DyadicCell n → Fin N :=
    if h : Q.subcube Q₀ then
      Classical.choose
        (exists_sibling_coloring hsep_nn
          (fun hflat hnd _ _ hR₁ hR₂ hinter ↦
            whitneyStopCell_scale_comparable hn hg hσ_pos hσ_le hQ₀ h hflat hnd hR₁ hR₂ hinter))
    else
      fun _ ↦ ⟨0, hN_pos⟩
  have hsibCol_spec : ∀ Q : DyadicCell n, Q.subcube Q₀ →
      ∀ R₁ ∈ cellChildren g σ η Q, ∀ R₂ ∈ cellChildren g σ η Q,
        R₁ ≠ R₂ → sibCol Q R₁ = sibCol Q R₂ →
          Disjoint
            (Metric.ball (cellCenterImg g R₁) (2 * cellRadius ρ R₁))
            (Metric.ball (cellCenterImg g R₂) (2 * cellRadius ρ R₂)) := by
    intro Q hQQ₀
    simp only [sibCol, hQQ₀, ↓reduceDIte]
    exact Classical.choose_spec
      (exists_sibling_coloring hsep_nn
        (fun hflat hnd _ _ hR₁ hR₂ hinter ↦
          whitneyStopCell_scale_comparable hn hg hσ_pos hσ_le hQ₀ hQQ₀ hflat hnd hR₁ hR₂ hinter))
  let activeLayer : (ℕ → Fin N) → ℕ → Set (DyadicCell n) := fun c ↦
    Nat.rec {Q₀} fun k prev ↦
      {R | ∃ Q ∈ prev, R ∈ cellChildren g σ η Q ∧ sibCol Q R = c k}
  let patchSet (Q : DyadicCell n) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
    graphPatch (patchData Q).1 (patchData Q).2.1 (patchData Q).2.2 (cellRadius ρ Q / 4)
  let patchTree : (ℕ → Fin N) → ℕ → Set (EuclideanSpace ℝ (Fin (n + 1))) := fun c ↦
    Nat.rec Γ₀ fun k prev ↦ prev ∪ ⋃ R : activeLayer c (k + 1), patchSet R.1
  have hactive_sub : ∀ c k, activeLayer c k ⊆ coronaLayer g σ η Q₀ k := by
    intro c k
    induction k with
    | zero => exact Subset.rfl
    | succ m ih =>
        rintro R ⟨Q, hQ, hRQ, _⟩
        exact Set.mem_iUnion₂.mpr ⟨Q, ih hQ, hRQ⟩
  have hactive_disj : ∀ c k,
      Set.Pairwise (activeLayer c k) fun R₁ R₂ ↦
        Disjoint
          (Metric.ball (cellCenterImg g R₁) (2 * cellRadius ρ R₁))
          (Metric.ball (cellCenterImg g R₂) (2 * cellRadius ρ R₂)) := by
    intro c k
    induction k with
    | zero => exact Set.pairwise_singleton _ _
    | succ m ih =>
        rintro R₁ ⟨Q₁, hQ₁, hR₁Q₁, hcol₁⟩ R₂ ⟨Q₂, hQ₂, hR₂Q₂, hcol₂⟩ hne
        by_cases hQ : Q₁ = Q₂
        · subst hQ
          exact hsibCol_spec Q₁ (coronaLayer_subcube g σ η Q₀ m Q₁ (hactive_sub c m hQ₁))
            R₁ hR₁Q₁ R₂ hR₂Q₂ hne (hcol₁.trans hcol₂.symm)
        · exact (ih hQ₁ hQ₂ hQ).mono
            (ball_nested_of_mem_cellChildren hn hg hσ_pos hρ_bound3 hR₁Q₁)
            (ball_nested_of_mem_cellChildren hn hg hσ_pos hρ_bound3 hR₂Q₂)
  have htree_mono : ∀ c {k₁ k₂ : ℕ}, k₁ ≤ k₂ → patchTree c k₁ ⊆ patchTree c k₂ := by
    intro c k₁ k₂ hle
    induction hle with
    | refl => exact Subset.rfl
    | step _ ih => exact ih.trans Set.subset_union_left
  have htree_attach : ∀ c k, ∀ R ∈ activeLayer c (k + 1),
      ∃ z ∈ patchTree c k, dist (cellCenterImg g R) z ≤ cellRadius ρ R / 2 := by
    intro c k R hR
    rcases hR with ⟨Q, hQ, hRQ, _⟩
    cases k with
    | zero =>
        have hEq : Q = Q₀ := hQ
        subst hEq
        exact hΓ₀_attach R hRQ
    | succ m =>
        have hQQ₀ := coronaLayer_subcube g σ η Q₀ (m + 1) Q (hactive_sub c (m + 1) hQ)
        obtain ⟨z, hz, hdist⟩ := (hpatch_spec Q hQQ₀).2.2.2 R hRQ
        refine ⟨z, Or.inr (Set.mem_iUnion.mpr ⟨⟨Q, hQ⟩, hz⟩), hdist⟩
  have htree_bounds : ∀ c k,
      HasPatchTreeBounds n (patchTreeUpper n k) (patchTreeLower n k) (patchTree c k) := by
    intro c k
    induction k with
    | zero => exact hΓ₀_graph.hasPatchTreeBounds hn
    | succ m ih =>
        exact ih.addLayer hn
          (fun R : activeLayer c (m + 1) ↦ cellCenterImg g R.1)
          (fun R : activeLayer c (m + 1) ↦ cellRadius ρ R.1)
          (fun R ↦ cellRadius_pos hρ_pos R.1)
          (fun R ↦ (patchData R.1).1)
          (fun R ↦ (patchData R.1).2.1)
          (fun R ↦ (hpatch_spec R.1
            (coronaLayer_subcube g σ η Q₀ (m + 1) R.1 (hactive_sub c (m + 1) R.2))).1)
          (fun R ↦ (patchData R.1).2.2)
          (fun R ↦ (hpatch_spec R.1
            (coronaLayer_subcube g σ η Q₀ (m + 1) R.1 (hactive_sub c (m + 1) R.2))).2.1)
          (fun R ↦ htree_attach c m R.1 R.2)
          (fun R₁ R₂ hne ↦ hactive_disj c (m + 1) R₁.2 R₂.2 (Subtype.coe_ne_coe.mpr hne))
  have hactive_agree : ∀ (c₁ c₂ : ℕ → Fin N) (k : ℕ),
      (∀ j < k, c₁ j = c₂ j) → activeLayer c₁ k = activeLayer c₂ k := by
    intro c₁ c₂ k
    induction k with
    | zero => intro _; rfl
    | succ m ih =>
        intro hag
        have hm : activeLayer c₁ m = activeLayer c₂ m := ih fun j hj ↦ hag j (Nat.lt_succ_of_lt hj)
        have hcm : c₁ m = c₂ m := hag m (Nat.lt_succ_self m)
        ext R
        change (∃ Q ∈ activeLayer c₁ m, R ∈ cellChildren g σ η Q ∧ sibCol Q R = c₁ m) ↔
          (∃ Q ∈ activeLayer c₂ m, R ∈ cellChildren g σ η Q ∧ sibCol Q R = c₂ m)
        rw [hm, hcm]
  have hex_active : ∀ k Q, Q ∈ coronaLayer g σ η Q₀ k → ∃ c : ℕ → Fin N, Q ∈ activeLayer c k := by
    intro k
    induction k with
    | zero =>
        intro Q hQ
        exact ⟨fun _ ↦ ⟨0, hN_pos⟩, hQ⟩
    | succ m ih =>
        intro R hR
        rcases Set.mem_iUnion₂.mp hR with ⟨Q, hQ, hRQ⟩
        obtain ⟨c₀, hQc₀⟩ := ih Q hQ
        let c : ℕ → Fin N := fun j ↦ if j = m then sibCol Q R else c₀ j
        have hQc : Q ∈ activeLayer c m := by
          rw [hactive_agree c c₀ m fun j hj ↦ by simp [c, Nat.ne_of_lt hj]]
          exact hQc₀
        refine ⟨c, Q, hQc, hRQ, ?_⟩
        simp [c]
  let extTuple : (Fin K → Fin N) → (ℕ → Fin N) := fun c j ↦
    if hj : j < K then c ⟨j, hj⟩ else ⟨0, hN_pos⟩
  have hA₂_cov : E ∩ g '' (WithLp.toLp 2 '' A₂) ⊆
      ⋃ c : Fin K → Fin N, E ∩ g '' (WithLp.toLp 2 '' A₀) ∩ patchTree (extTuple c) K := by
    rintro y ⟨hyE, _, ⟨u, huA₂, rfl⟩, rfl⟩
    have huA₁ : u ∈ A₁ := huA₂.1
    have huA₀ : u ∈ A₀ := prunedSubset_subset g σ η Q₀ A₀ huA₁
    have huQ₀ : u ∈ Q₀.cube := hA₀_sub huA₀
    let levels : Finset ℕ := (Finset.range K).filter fun k ↦
      ∃ Q ∈ coronaLayer g σ η Q₀ k, u ∈ Q.cube
    have h0_mem : 0 ∈ levels :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hK_pos, Q₀, Set.mem_singleton Q₀, huQ₀⟩
    let k₀ : ℕ := levels.max' ⟨0, h0_mem⟩
    have hk₀_mem : k₀ ∈ levels := Finset.max'_mem levels ⟨0, h0_mem⟩
    have hk₀_lt : k₀ < K := Finset.mem_range.mp (Finset.mem_filter.mp hk₀_mem).1
    obtain ⟨Q, hQ_lay, huQ⟩ := (Finset.mem_filter.mp hk₀_mem).2
    have hno_child : ∀ R ∈ cellChildren g σ η Q, u ∉ R.cube := by
      intro R hRQ huR
      have hR_lay : R ∈ coronaLayer g σ η Q₀ (k₀ + 1) := Set.mem_iUnion₂.mpr ⟨Q, hQ_lay, hRQ⟩
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk₀_lt) with hEq | hlt
      · rw [Nat.succ_eq_add_one] at hEq
        rw [hEq] at hR_lay
        exact huA₂.2 (Set.mem_iUnion₂.mpr ⟨R, hR_lay, huR⟩)
      · have hmem' : k₀ + 1 ∈ levels :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, R, hR_lay, huR⟩
        have hle := Finset.le_max' levels (k₀ + 1) hmem'
        omega
    have hQQ₀ : Q.subcube Q₀ := coronaLayer_subcube g σ η Q₀ k₀ Q hQ_lay
    have hQ_flat : isFlatCell g η Q := by
      by_contra hnf
      obtain ⟨R, hRgc, huR⟩ := exists_mem_cellGrandchildren huQ
      have hR_ch : R ∈ cellChildren g σ η Q := by
        rw [cellChildren_of_not_flat hnf]; exact hRgc
      exact hno_child R hR_ch huR
    have hQ_nd : isNonDegenerateCell g σ Q :=
      isNonDegenerateCell_of_inter_prunedSubset hQQ₀ hQ_flat ⟨u, huQ, huA₁⟩
    have hu_dom : u ∈ coronaGraphDomain g σ η Q := by
      rcases mem_coronaGoodPoints_or_exists_whitneyStop hn hσ_pos huQ with hgp | ⟨R, hRW, huR⟩
      · exact Or.inl hgp
      · have hR_ch : R ∈ cellChildren g σ η Q := by
          rw [cellChildren_of_good hQ_flat hQ_nd]; exact hRW
        exact absurd huR (hno_child R hR_ch)
    obtain ⟨c₀, hQc₀⟩ := hex_active k₀ Q hQ_lay
    let c : Fin K → Fin N := fun j ↦ c₀ j.1
    have hQc : Q ∈ activeLayer (extTuple c) k₀ := by
      rw [hactive_agree (extTuple c) c₀ k₀ fun j hj ↦ by
        simp [extTuple, c, lt_trans hj hk₀_lt]]
      exact hQc₀
    have hgu_k₀ : g (WithLp.toLp 2 u) ∈ patchTree (extTuple c) k₀ := by
      cases hk₀_eq : k₀ with
      | zero =>
          rw [hk₀_eq] at hQc
          have hEq : Q = Q₀ := hQc
          subst hEq
          exact hΓ₀_cov hQ_flat hQ_nd ⟨_, ⟨u, hu_dom, rfl⟩, rfl⟩
      | succ m =>
          rw [hk₀_eq] at hQc
          refine Or.inr (Set.mem_iUnion.mpr ⟨⟨Q, hQc⟩, ?_⟩)
          exact (hpatch_spec Q hQQ₀).2.2.1 hQ_flat hQ_nd ⟨_, ⟨u, hu_dom, rfl⟩, rfl⟩
    exact Set.mem_iUnion.mpr ⟨c, ⟨hyE, _, ⟨u, huA₀, rfl⟩, rfl⟩,
      htree_mono (extTuple c) hk₀_lt.le hgu_k₀⟩
  have hsum_le : ENNReal.ofReal (δ₁ / 2) ≤
      ∑ c : Fin K → Fin N, μH[n] (E ∩ g '' (WithLp.toLp 2 '' A₀) ∩ patchTree (extTuple c) K) :=
    hA₂_meas.trans ((measure_mono hA₂_cov).trans (measure_iUnion_fintype_le _ _))
  obtain ⟨cStar, _, hcStar_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin K → Fin N))
    (fun c ↦ μH[n] (E ∩ g '' (WithLp.toLp 2 '' A₀) ∩ patchTree (extTuple c) K))
    (by
      have : Nonempty (Fin K → Fin N) := ⟨fun _ ↦ ⟨0, hN_pos⟩⟩
      exact Finset.univ_nonempty)
  let Ω := patchTree (extTuple cStar) K
  have hcard : Fintype.card (Fin K → Fin N) = N ^ K := by simp
  have hcard_pos : (0 : ℝ) < ((N ^ K : ℕ) : ℝ) := by exact_mod_cast Nat.pow_pos hN_pos
  have hsum_max :
      ∑ c : Fin K → Fin N, μH[n] (E ∩ g '' (WithLp.toLp 2 '' A₀) ∩ patchTree (extTuple c) K) ≤
        ENNReal.ofReal ((N ^ K : ℕ) : ℝ) * μH[n] (E ∩ g '' (WithLp.toLp 2 '' A₀) ∩ Ω) := by
    calc ∑ c : Fin K → Fin N,
            μH[n] (E ∩ g '' (WithLp.toLp 2 '' A₀) ∩ patchTree (extTuple c) K)
        ≤ ∑ _c : Fin K → Fin N, μH[n] (E ∩ g '' (WithLp.toLp 2 '' A₀) ∩ Ω) :=
          Finset.sum_le_sum fun c _ ↦ hcStar_max c (Finset.mem_univ c)
      _ = (Fintype.card (Fin K → Fin N) : ℝ≥0∞) *
            μH[n] (E ∩ g '' (WithLp.toLp 2 '' A₀) ∩ Ω) := by simp
      _ = ENNReal.ofReal ((N ^ K : ℕ) : ℝ) *
            μH[n] (E ∩ g '' (WithLp.toLp 2 '' A₀) ∩ Ω) := by
          rw [hcard, ENNReal.ofReal_natCast]
  have hmul_le : ENNReal.ofReal ((N ^ K : ℕ) : ℝ) * ENNReal.ofReal (coronaPieceFrac n C δ₁) ≤
      ENNReal.ofReal ((N ^ K : ℕ) : ℝ) * μH[n] (E ∩ g '' (WithLp.toLp 2 '' A₀) ∩ Ω) := by
    have hprod : ENNReal.ofReal ((N ^ K : ℕ) : ℝ) * ENNReal.ofReal (coronaPieceFrac n C δ₁) =
        ENNReal.ofReal (δ₁ / 2) := by
      have h4sep : 4 * sep = 80 * patchRadiusFactor n / coronaSigma n C δ₁ := by
        simp only [sep, ρ, σ]; ring
      have hN_eq : N = coronaColorCount n (80 * patchRadiusFactor n / coronaSigma n C δ₁) := by
        simp only [N, h4sep]
      rw [← ENNReal.ofReal_mul hcard_pos.le]
      congr 1
      unfold coronaPieceFrac
      rw [hN_eq] at hcard_pos ⊢
      exact mul_div_cancel₀ (δ₁ / 2) hcard_pos.ne'
    rw [hprod]
    exact hsum_le.trans hsum_max
  have hΩ_meas : ENNReal.ofReal (coronaPieceFrac n C δ₁) ≤
      μH[n] (E ∩ g '' (WithLp.toLp 2 '' A₀) ∩ Ω) :=
    (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hcard_pos).ne'
      ENNReal.ofReal_ne_top).mp hmul_le
  exact ⟨Ω, (htree_bounds (extTuple cStar) K).hasBPLGWith, hΩ_meas⟩

end PatchTreeAndPigeonhole

end MeasureTheory

end
