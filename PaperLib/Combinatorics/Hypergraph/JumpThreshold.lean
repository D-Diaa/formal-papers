module

public import PaperLib.Combinatorics.Hypergraph.CopyPacking
public import PaperLib.Combinatorics.Hypergraph.Jump

/-!
# Normalized Hypergraph Lagrangians, Subgraph Non-Jump Criteria, and Jump Thresholds

This module builds on `PaperLib.Combinatorics.Hypergraph.Lagrangian`,
`PaperLib.Combinatorics.Hypergraph.PartBlowup`, `PaperLib.Combinatorics.Hypergraph.Jump`, and
`PaperLib.Combinatorics.Hypergraph.CopyPacking` under standard Lean axioms:

1. **Normalized hypergraph Lagrangian (`normalizedLagrangianPoly`, `normalizedLagrangian`)**:
   - The `r!`-normalized Lagrangian polynomial
     `H.normalizedLagrangianPoly x = r! * H.lagrangianPoly x`
     and normalized Lagrangian `H.normalizedLagrangian = r! * H.lagrangian`, matching the asymptotic
     blow-up edge density normalization relative to `n.choose r`.
   - Supremum characterization `normalizedLagrangian_eq_sSup`, compactness attainment
     `exists_normalizedLagrangianPoly_eq_normalizedLagrangian`, monotonicity under embeddings and
     edge inclusion, isomorphism invariance, bounds `0 ≤ H.normalizedLagrangian ≤ 1` (and `< 1` for
     `2 ≤ r`), and complete-hypergraph benchmarks (`complete 3 (Fin 3)` and `complete 3 (Fin 4)`).
2. **Frankl–Rödl subgraph-Lagrangian non-jump criterion**:
   - Universe-polymorphic embedded-subgraph and induced-restriction sufficient criteria for
     `IsNonJump r α` (`isNonJump_of_forall_exists_embeds_lagrangian_le`,
     `isNonJump_of_forall_exists_embeds_normalizedLagrangian_le`,
     `isNonJump_of_forall_exists_restrict_normalizedLagrangian_le`) for every uniformity `2 ≤ r`.
3. **Least non-jump threshold and the Liu–Mubayi `4/9` conjecture**:
   - `isLeast_isNonJump_of_forall_lt_isJump` and `isLeast_isNonJump_of_not_isJump`,
   - `LiuMubayiJumpThresholdConjecture : Prop` (every `α ∈ [0, 4 / 9)` is a jump and every
     `α ∈ [4 / 9, 1)` is a non-jump for `3`-uniform hypergraphs) and its least-non-jump consequence
     `LiuMubayiJumpThresholdConjecture.isLeast_isNonJump_three`.

## Main declarations

- `TauCeti.UniformHypergraph.normalizedLagrangianPoly`,
  `TauCeti.UniformHypergraph.normalizedLagrangianPoly_def`,
  `TauCeti.UniformHypergraph.normalizedLagrangianPoly_three`,
  `TauCeti.UniformHypergraph.normalizedLagrangian`,
  `TauCeti.UniformHypergraph.normalizedLagrangian_def`,
  `TauCeti.UniformHypergraph.normalizedLagrangian_eq_sSup`,
  `TauCeti.UniformHypergraph.exists_normalizedLagrangianPoly_eq_normalizedLagrangian`,
  `TauCeti.UniformHypergraph.normalizedLagrangianPoly_le_normalizedLagrangian`,
  `TauCeti.UniformHypergraph.normalizedLagrangian_nonneg`,
  `TauCeti.UniformHypergraph.normalizedLagrangian_le_one`,
  `TauCeti.UniformHypergraph.normalizedLagrangian_lt_one`,
  `TauCeti.UniformHypergraph.normalizedLagrangian_mono_of_embeds`,
  `TauCeti.UniformHypergraph.normalizedLagrangian_mono_subset`,
  `TauCeti.UniformHypergraph.normalizedLagrangian_mapEquiv`,
  `TauCeti.UniformHypergraph.Iso.normalizedLagrangian_eq`,
  `TauCeti.UniformHypergraph.normalizedLagrangian_complete_three_three`,
  `TauCeti.UniformHypergraph.normalizedLagrangian_complete_three_four`
- `TauCeti.UniformHypergraph.isNonJump_of_forall_exists_embeds_lagrangian_le`,
  `TauCeti.UniformHypergraph.isNonJump_of_forall_exists_embeds_normalizedLagrangian_le`,
  `TauCeti.UniformHypergraph.isNonJump_of_forall_exists_restrict_normalizedLagrangian_le`
- `TauCeti.UniformHypergraph.isLeast_isNonJump_of_forall_lt_isJump`,
  `TauCeti.UniformHypergraph.isLeast_isNonJump_of_not_isJump`,
  `TauCeti.UniformHypergraph.LiuMubayiJumpThresholdConjecture`,
  `TauCeti.UniformHypergraph.liuMubayiJumpThresholdConjecture_def`,
  `TauCeti.UniformHypergraph.liuMubayiJumpThresholdConjecture_iff`,
  `TauCeti.UniformHypergraph.LiuMubayiJumpThresholdConjecture.isLeast_isNonJump_three`
-/

public section

open Finset Filter

namespace TauCeti.UniformHypergraph

/-! ### 1. Normalized Hypergraph Lagrangian -/

section NormalizedLagrangian

variable {r : ℕ} {U V : Type*}

/-- The `r!`-normalized Lagrangian polynomial
`H.normalizedLagrangianPoly x = r! * ∑ e ∈ H.edges, ∏ v ∈ e, x v` of an `r`-uniform hypergraph `H`.
-/
@[expose] noncomputable def normalizedLagrangianPoly (H : UniformHypergraph r V) (x : V → ℝ) : ℝ :=
  (r.factorial : ℝ) * H.lagrangianPoly x

/-- Definitional unfolding of `H.normalizedLagrangianPoly x`. -/
lemma normalizedLagrangianPoly_def (H : UniformHypergraph r V) (x : V → ℝ) :
    H.normalizedLagrangianPoly x = (r.factorial : ℝ) * H.lagrangianPoly x := rfl

/-- Explicit `3`-uniform formula `H.normalizedLagrangianPoly x = 6 * ∑ e ∈ H.edges, ∏ v ∈ e, x v`.
-/
lemma normalizedLagrangianPoly_three (H : UniformHypergraph 3 V) (x : V → ℝ) :
    H.normalizedLagrangianPoly x = 6 * ∑ e ∈ H.edges, ∏ v ∈ e, x v := by
  rw [normalizedLagrangianPoly_def, lagrangianPoly_def]
  norm_num [Nat.factorial]

/-- The normalized Lagrangian polynomial of the empty hypergraph is identically `0`. -/
@[simp, grind =] lemma normalizedLagrangianPoly_empty (r : ℕ) (V : Type*) (x : V → ℝ) :
    (empty r V).normalizedLagrangianPoly x = 0 := by
  simp [normalizedLagrangianPoly_def]

/-- `H.normalizedLagrangianPoly` is continuous on `V → ℝ`. -/
theorem continuous_normalizedLagrangianPoly (H : UniformHypergraph r V) :
    Continuous H.normalizedLagrangianPoly :=
  continuous_const.mul H.continuous_lagrangianPoly

/-- On nonnegative weights, `H.normalizedLagrangianPoly x` is nonnegative. -/
lemma normalizedLagrangianPoly_nonneg (H : UniformHypergraph r V) {x : V → ℝ}
    (hx : ∀ v, 0 ≤ x v) : 0 ≤ H.normalizedLagrangianPoly x :=
  mul_nonneg (Nat.cast_nonneg _) (H.lagrangianPoly_nonneg hx)

/-- The `r!`-normalized Lagrangian `H.normalizedLagrangian = r! * H.lagrangian` of a finite
`r`-uniform hypergraph `H`. -/
@[expose] noncomputable def normalizedLagrangian [Fintype V] (H : UniformHypergraph r V) : ℝ :=
  (r.factorial : ℝ) * H.lagrangian

/-- Definitional unfolding of `H.normalizedLagrangian`. -/
lemma normalizedLagrangian_def [Fintype V] (H : UniformHypergraph r V) :
    H.normalizedLagrangian = (r.factorial : ℝ) * H.lagrangian := rfl

/-- The normalized Lagrangian of the empty hypergraph is `0`. -/
@[simp, grind =] lemma normalizedLagrangian_empty [Fintype V] (r : ℕ) :
    (empty r V).normalizedLagrangian = 0 := by
  simp [normalizedLagrangian_def]

/-- On an empty vertex type, the normalized Lagrangian is `0`. -/
lemma normalizedLagrangian_of_isEmpty [Fintype V] [IsEmpty V] (H : UniformHypergraph r V) :
    H.normalizedLagrangian = 0 := by
  simp [normalizedLagrangian_def]

/-- The normalized Lagrangian is nonnegative. -/
theorem normalizedLagrangian_nonneg [Fintype V] (H : UniformHypergraph r V) :
    0 ≤ H.normalizedLagrangian :=
  mul_nonneg (Nat.cast_nonneg _) H.lagrangian_nonneg

/-- For every simplex weight `x ∈ simplexSet V`,
`H.normalizedLagrangianPoly x ≤ H.normalizedLagrangian`. -/
theorem normalizedLagrangianPoly_le_normalizedLagrangian [Fintype V] (H : UniformHypergraph r V)
    {x : V → ℝ} (hx : x ∈ simplexSet V) :
    H.normalizedLagrangianPoly x ≤ H.normalizedLagrangian :=
  mul_le_mul_of_nonneg_left (H.lagrangianPoly_le_lagrangian hx) (Nat.cast_nonneg _)

/-- On a nonempty finite vertex type, `H.normalizedLagrangian` is attained at some weight
`x ∈ simplexSet V`. -/
theorem exists_normalizedLagrangianPoly_eq_normalizedLagrangian [Fintype V] [Nonempty V]
    (H : UniformHypergraph r V) :
    ∃ x ∈ simplexSet V, H.normalizedLagrangianPoly x = H.normalizedLagrangian := by
  rcases H.exists_isOptimalWeight with ⟨x, hx⟩
  rcases isOptimalWeight_iff.mp hx with ⟨hxS, hxEq⟩
  exact ⟨x, hxS, by rw [normalizedLagrangianPoly_def, normalizedLagrangian_def, hxEq]⟩

/-- Supremum characterization
`H.normalizedLagrangian = sSup (H.normalizedLagrangianPoly '' simplexSet V)`. -/
theorem normalizedLagrangian_eq_sSup [Fintype V] (H : UniformHypergraph r V) :
    H.normalizedLagrangian = sSup (H.normalizedLagrangianPoly '' simplexSet V) := by
  by_cases hV : Nonempty V
  · rcases H.exists_normalizedLagrangianPoly_eq_normalizedLagrangian with ⟨x, hx, hEq⟩
    have hne : (H.normalizedLagrangianPoly '' simplexSet V).Nonempty := ⟨_, x, hx, rfl⟩
    have hbdd : BddAbove (H.normalizedLagrangianPoly '' simplexSet V) :=
      ⟨H.normalizedLagrangian, by
        rintro _ ⟨y, hy, rfl⟩
        exact H.normalizedLagrangianPoly_le_normalizedLagrangian hy⟩
    refine le_antisymm ?_ (csSup_le hne ?_)
    · exact hEq ▸ le_csSup hbdd ⟨x, hx, rfl⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact H.normalizedLagrangianPoly_le_normalizedLagrangian hy
  · have : IsEmpty V := not_nonempty_iff.mp hV
    have hemp : simplexSet V = ∅ := by
      ext x
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hx
      exact hV ((nonempty_simplexSet_iff V).mp ⟨x, hx⟩)
    rw [H.normalizedLagrangian_of_isEmpty, hemp, Set.image_empty, Real.sSup_empty]

/-- For `1 ≤ r`, `H.normalizedLagrangian ≤ 1`. -/
theorem normalizedLagrangian_le_one [Fintype V] (H : UniformHypergraph r V) (hr : 1 ≤ r) :
    H.normalizedLagrangian ≤ 1 :=
  H.factorial_mul_lagrangian_le_one hr

/-- For `2 ≤ r`, `H.normalizedLagrangian < 1`. -/
theorem normalizedLagrangian_lt_one [Fintype V] (H : UniformHypergraph r V) (hr : 2 ≤ r) :
    H.normalizedLagrangian < 1 :=
  H.factorial_mul_lagrangian_lt_one hr

/-- Monotonicity of `normalizedLagrangian` under hypergraph embeddings. -/
theorem normalizedLagrangian_mono_of_embeds [Fintype U] [Fintype V] [DecidableEq V]
    {G₁ : UniformHypergraph r U} {G₂ : UniformHypergraph r V} (hemb : G₁.Embeds G₂) :
    G₁.normalizedLagrangian ≤ G₂.normalizedLagrangian :=
  mul_le_mul_of_nonneg_left (lagrangian_mono_of_embeds hemb) (Nat.cast_nonneg _)

/-- Monotonicity of `normalizedLagrangian` under edge inclusion. -/
theorem normalizedLagrangian_mono_subset [Fintype V] {G₁ G₂ : UniformHypergraph r V}
    (hsub : G₁.edges ⊆ G₂.edges) : G₁.normalizedLagrangian ≤ G₂.normalizedLagrangian :=
  mul_le_mul_of_nonneg_left (lagrangian_mono_subset hsub) (Nat.cast_nonneg _)

/-- Reindexing along `φ : U ≃ V` preserves `normalizedLagrangian`. -/
theorem normalizedLagrangian_mapEquiv [Fintype U] [Fintype V] (φ : U ≃ V)
    (G : UniformHypergraph r U) :
    (G.mapEquiv φ).normalizedLagrangian = G.normalizedLagrangian := by
  rw [normalizedLagrangian_def, normalizedLagrangian_def, lagrangian_mapEquiv]

/-- Isomorphic hypergraphs have equal normalized Lagrangians. -/
theorem Iso.normalizedLagrangian_eq [Fintype U] [Fintype V]
    {G₁ : UniformHypergraph r U} {G₂ : UniformHypergraph r V} (φ : G₁.Iso G₂) :
    G₁.normalizedLagrangian = G₂.normalizedLagrangian := by
  rw [normalizedLagrangian_def, normalizedLagrangian_def, φ.lagrangian_eq]

/-- Benchmark: `(complete 3 (Fin 3)).normalizedLagrangian = 2 / 9`. -/
theorem normalizedLagrangian_complete_three_three :
    (complete 3 (Fin 3)).normalizedLagrangian = 2 / 9 := by
  rw [normalizedLagrangian_def, lagrangian_complete_three_three]
  norm_num [Nat.factorial]

/-- Benchmark: `(complete 3 (Fin 4)).normalizedLagrangian = 3 / 8`. -/
theorem normalizedLagrangian_complete_three_four :
    (complete 3 (Fin 4)).normalizedLagrangian = 3 / 8 := by
  rw [normalizedLagrangian_def, lagrangian_complete_three_four]
  norm_num [Nat.factorial]

end NormalizedLagrangian

/-! ### 2. Frankl–Rödl Subgraph-Lagrangian Non-Jump Criterion -/

section SubgraphNonJumpCriterion

private lemma induceFinset_mapEquiv_embeds {r : ℕ} {V W : Type*} [DecidableEq V]
    (G : UniformHypergraph r V) (U : Finset V) (φ : ↥U ≃ W) :
    ((G.induceFinset U).mapEquiv φ).Embeds G := by
  refine embeds_iff.mpr ⟨Subtype.val ∘ φ.symm, isEmbed_iff.mpr
    ⟨Subtype.val_injective.comp φ.symm.injective, isHom_iff.mpr fun e he ↦ ?_⟩⟩
  have he' := mem_edges_induceFinset_iff.mp (mem_mapEquiv_edges_iff.mp he)
  rwa [show e.image (Subtype.val ∘ φ.symm) =
      (e.map φ.symm.toEmbedding).map (Function.Embedding.subtype _) by
    rw [Finset.map_eq_image, Finset.map_eq_image, Finset.image_image]; rfl]

/-- **Frankl–Rödl subgraph-Lagrangian non-jump criterion** (unnormalized form, `2 ≤ r`):
if `α ∈ [0, 1)` and for every `m : ℕ` there exists a finite `r`-graph `G` with
`α / r! < G.lagrangian` whose subgraphs on at most `m` vertices all satisfy
`H.lagrangian ≤ α / r!`, then `IsNonJump r α`. -/
theorem isNonJump_of_forall_exists_embeds_lagrangian_le.{u, v} {r : ℕ} {α : ℝ}
    (hr : 2 ≤ r) (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (h : ∀ m : ℕ, ∃ (V : Type u) (_ : Fintype V) (_ : DecidableEq V) (G : UniformHypergraph r V),
      α / (r.factorial : ℝ) < G.lagrangian ∧
        ∀ {W : Type v} [Fintype W], Fintype.card W ≤ m →
          ∀ H : UniformHypergraph r W, H.Embeds G → H.lagrangian ≤ α / (r.factorial : ℝ)) :
    IsNonJump r α := by
  rw [isNonJump_iff_forall_finset_lagrangian hr hα.1 hα.2]
  intro ℱ hℱ
  let M : ℕ := ℱ.sup Sigma.fst
  obtain ⟨V, _, _, G, hGlag, hGsub⟩ := h M
  have hfact_pos : (0 : ℝ) < (r.factorial : ℝ) := by positivity
  have hGpos : 0 < G.lagrangian := lt_of_le_of_lt (div_nonneg hα.1 hfact_pos.le) hGlag
  have hneV : Nonempty V := by
    by_contra hno
    have : IsEmpty V := not_nonempty_iff.mp hno
    linarith [G.lagrangian_of_isEmpty]
  obtain ⟨y, hy⟩ := G.exists_isOptimalWeight
  have hα_lt : α < (r.factorial : ℝ) * G.lagrangian := (div_lt_iff₀' hfact_pos).mp hGlag
  let ε : ℝ := ((r.factorial : ℝ) * G.lagrangian - α) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨N₁, hN₁⟩ := exists_nat_le_edgeDensity_partBlowup_ceil (by omega : 1 ≤ r) hy hε
  have hlim := (tendsto_turanNumber_div_choose_turanDensity r (ℱ : Set _)).eventually
    (Iio_mem_nhds (by linarith : turanDensity r (ℱ : Set _) < α + ε))
  rcases eventually_atTop.mp hlim with ⟨N₂, hN₂⟩
  let n : ℕ := max N₁ (max N₂ r)
  let w : V → ℕ := fun v ↦ ⌈(n : ℝ) * y v⌉₊
  let B := G.partBlowup w
  have hn_le_card : n ≤ Fintype.card (Σ v : V, Fin (w v)) := by
    have hcard_eq : Fintype.card (Σ v : V, Fin (w v)) = ∑ v : V, w v := by
      simp [Fintype.card_sigma]
    rw [hcard_eq]
    have hySum : ∑ v : V, y v = 1 := (mem_simplexSet_iff.mp (isOptimalWeight_iff.mp hy).1).2
    have hreal : (n : ℝ) ≤ ((∑ v : V, w v : ℕ) : ℝ) := by
      calc (n : ℝ) = (n : ℝ) * ∑ v : V, y v := by rw [hySum, mul_one]
        _ = ∑ v : V, (n : ℝ) * y v := by rw [mul_sum]
        _ ≤ ∑ v : V, (w v : ℝ) := sum_le_sum fun v _ ↦ Nat.le_ceil _
        _ = ((∑ v : V, w v : ℕ) : ℝ) := by rw [Nat.cast_sum]
    exact_mod_cast hreal
  have hBdens : α + ε ≤ (B.edgeDensity : ℝ) := by
    have h := hN₁ n (le_max_left _ _)
    dsimp only [ε] at h ⊢
    linarith
  have hnot_free : ¬ B.IsFree (ℱ : Set _) := by
    intro hfree
    have hN₂_le : N₂ ≤ Fintype.card (Σ v : V, Fin (w v)) :=
      ((le_max_left N₂ r).trans (le_max_right N₁ _)).trans hn_le_card
    have hr_le : r ≤ Fintype.card (Σ v : V, Fin (w v)) :=
      ((le_max_right N₂ r).trans (le_max_right N₁ _)).trans hn_le_card
    have hedges := card_edges_le_turanNumber_of_fintype hfree
    have hchoose_pos : (0 : ℝ) ≤ ((Fintype.card (Σ v : V, Fin (w v))).choose r : ℝ) :=
      Nat.cast_nonneg _
    have hBle : (B.edgeDensity : ℝ) ≤
        (turanNumber r (ℱ : Set _) (Fintype.card (Σ v : V, Fin (w v))) : ℝ) /
          ((Fintype.card (Σ v : V, Fin (w v))).choose r : ℝ) := by
      rw [edgeDensity_def, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hedges) hchoose_pos
    have hlt := hN₂ _ hN₂_le
    let _ := hr_le
    linarith
  rw [isFree_iff] at hnot_free
  push Not at hnot_free
  rcases hnot_free with ⟨F, hF, hFemb⟩
  have hF_mem : F ∈ ℱ := Finset.mem_coe.mp hF
  have hFM : F.1 ≤ M := Finset.le_sup (f := Sigma.fst) hF_mem
  obtain ⟨U, hUcard, hUemb⟩ := embeds_uniformBlowup_induceFinset_of_embeds_partBlowup
    (s := max F.1 1) ((Fintype.card_fin F.1).trans_le (le_max_left F.1 1)) hFemb
  have hUcard_le : #U ≤ M := (by simpa using hUcard : #U ≤ F.1).trans hFM
  let φ : ↥U ≃ ULift.{v} (Fin #U) :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe U)).trans Equiv.ulift.symm
  let H : UniformHypergraph r (ULift.{v} (Fin #U)) := (G.induceFinset U).mapEquiv φ
  have hHcard : Fintype.card (ULift.{v} (Fin #U)) ≤ M := by
    simpa [Fintype.card_ulift, Fintype.card_fin] using hUcard_le
  have hHemb : H.Embeds G := induceFinset_mapEquiv_embeds G U φ
  have hHle : H.lagrangian ≤ α / (r.factorial : ℝ) := hGsub hHcard H hHemb
  refine ⟨F, hF_mem, ?_⟩
  calc F.2.lagrangian
      ≤ ((G.induceFinset U).uniformBlowup (max F.1 1)).lagrangian :=
        lagrangian_mono_of_embeds hUemb
    _ = (G.induceFinset U).lagrangian :=
        lagrangian_uniformBlowup (G.induceFinset U) (le_max_right F.1 1)
    _ = H.lagrangian := (lagrangian_mapEquiv φ (G.induceFinset U)).symm
    _ ≤ α / (r.factorial : ℝ) := hHle

/-- **Frankl–Rödl subgraph-Lagrangian non-jump criterion** (normalized form, `2 ≤ r`):
if `α ∈ [0, 1)` and for every `m : ℕ` there exists a finite `r`-graph `G` with
`α < G.normalizedLagrangian` whose subgraphs `H` on at most `m` vertices all satisfy
`H.normalizedLagrangian ≤ α`, then `IsNonJump r α`. -/
theorem isNonJump_of_forall_exists_embeds_normalizedLagrangian_le.{u, v} {r : ℕ} {α : ℝ}
    (hr : 2 ≤ r) (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (h : ∀ m : ℕ, ∃ (V : Type u) (_ : Fintype V) (_ : DecidableEq V) (G : UniformHypergraph r V),
      α < G.normalizedLagrangian ∧
        ∀ {W : Type v} [Fintype W], Fintype.card W ≤ m →
          ∀ H : UniformHypergraph r W, H.Embeds G → H.normalizedLagrangian ≤ α) :
    IsNonJump r α := by
  have hfact_pos : (0 : ℝ) < (r.factorial : ℝ) := by positivity
  refine isNonJump_of_forall_exists_embeds_lagrangian_le.{u, v} hr hα fun m ↦ ?_
  obtain ⟨V, _, _, G, hgt, hle⟩ := h m
  refine ⟨V, inferInstance, inferInstance, G, ?_, fun {W} _ hW H hemb ↦ ?_⟩
  · rw [div_lt_iff₀' hfact_pos]
    exact hgt
  · rw [le_div_iff₀' hfact_pos]
    exact hle hW H hemb

/-- **Frankl–Rödl induced-restriction non-jump criterion** (normalized form, `2 ≤ r`):
if `α ∈ [0, 1)` and for every `m : ℕ` there exists a finite `r`-graph `G` with
`α < G.normalizedLagrangian` such that `(G.restrict S).normalizedLagrangian ≤ α` for every
`S : Finset V` with `#S ≤ m`, then `IsNonJump r α`. -/
theorem isNonJump_of_forall_exists_restrict_normalizedLagrangian_le.{u} {r : ℕ} {α : ℝ}
    (hr : 2 ≤ r) (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (h : ∀ m : ℕ, ∃ (V : Type u) (_ : Fintype V) (_ : DecidableEq V) (G : UniformHypergraph r V),
      α < G.normalizedLagrangian ∧
        ∀ S : Finset V, #S ≤ m → (G.restrict S).normalizedLagrangian ≤ α) :
    IsNonJump r α := by
  refine isNonJump_of_forall_exists_embeds_normalizedLagrangian_le.{u, u} hr hα fun m ↦ ?_
  obtain ⟨V, _, _, G, hgt, hle⟩ := h m
  refine ⟨V, inferInstance, inferInstance, G, hgt, fun {W} _ hW H hemb ↦ ?_⟩
  classical
  rcases embeds_iff.mp hemb with ⟨f, hf⟩
  rcases isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
  let S : Finset V := univ.image f
  have hScard : #S ≤ m := (card_image_le.trans_eq card_univ).trans hW
  have hHemb : H.Embeds (G.restrict S) := by
    refine embeds_iff.mpr ⟨fun w ↦ ⟨f w, mem_image_of_mem f (mem_univ w)⟩,
      isEmbed_iff.mpr ⟨fun w₁ w₂ hEq ↦ hfinj (congrArg Subtype.val hEq),
        isHom_iff.mpr fun e he ↦ ?_⟩⟩
    rw [mem_edges_restrict_iff]
    have hmap : (e.image fun w ↦ (⟨f w, mem_image_of_mem f (mem_univ w)⟩ : ↥S)).map
        (Function.Embedding.subtype _) = e.image f := by
      rw [Finset.map_eq_image, Finset.image_image]
      rfl
    rw [hmap]
    exact (isHom_iff.mp hfhom) e he
  exact (normalizedLagrangian_mono_of_embeds hHemb).trans (hle S hScard)

end SubgraphNonJumpCriterion

/-! ### 3. Least Non-Jump Threshold and Liu–Mubayi Conjecture -/

section JumpThreshold

/-- If `α₀` is a non-jump for `r`-uniform hypergraphs and every `α ∈ [0, α₀)` is a jump, then `α₀`
is the least non-jump for `r`-uniform hypergraphs. -/
theorem isLeast_isNonJump_of_forall_lt_isJump {r : ℕ} {α₀ : ℝ}
    (hnon : IsNonJump r α₀) (hjump : ∀ α ∈ Set.Ico 0 α₀, IsJump r α) :
    IsLeast {α : ℝ | IsNonJump r α} α₀ := by
  refine ⟨hnon, fun α hα ↦ ?_⟩
  rw [Set.mem_ofPred_eq, isNonJump_def] at hα
  by_contra hlt
  exact hα.2.2 (hjump α ⟨hα.1, not_le.mp hlt⟩)

/-- Variant of `isLeast_isNonJump_of_forall_lt_isJump` assuming `α₀ ∈ [0, 1)` and `¬ IsJump r α₀`.
-/
theorem isLeast_isNonJump_of_not_isJump {r : ℕ} {α₀ : ℝ} (hα₀ : α₀ ∈ Set.Ico 0 1)
    (hnot : ¬ IsJump r α₀) (hjump : ∀ α ∈ Set.Ico 0 α₀, IsJump r α) :
    IsLeast {α : ℝ | IsNonJump r α} α₀ :=
  isLeast_isNonJump_of_forall_lt_isJump (isNonJump_iff.mpr ⟨hα₀.1, hα₀.2, hnot⟩) hjump

/-- **Liu–Mubayi `4/9` Jump-Threshold Conjecture**:
every `α ∈ [0, 4 / 9)` is a jump for `3`-uniform hypergraphs and every `α ∈ [4 / 9, 1)` is a
non-jump for `3`-uniform hypergraphs. -/
@[expose] def LiuMubayiJumpThresholdConjecture : Prop :=
  (∀ α ∈ Set.Ico (0 : ℝ) (4 / 9), IsJump 3 α) ∧
    (∀ α ∈ Set.Ico (4 / 9 : ℝ) 1, IsNonJump 3 α)

/-- Definitional unfolding of `LiuMubayiJumpThresholdConjecture`. -/
lemma liuMubayiJumpThresholdConjecture_def :
    LiuMubayiJumpThresholdConjecture =
      ((∀ α ∈ Set.Ico (0 : ℝ) (4 / 9), IsJump 3 α) ∧
        (∀ α ∈ Set.Ico (4 / 9 : ℝ) 1, IsNonJump 3 α)) := rfl

/-- Equivalence characterization of `LiuMubayiJumpThresholdConjecture`. -/
@[simp, grind =] lemma liuMubayiJumpThresholdConjecture_iff :
    LiuMubayiJumpThresholdConjecture ↔
      (∀ α ∈ Set.Ico (0 : ℝ) (4 / 9), IsJump 3 α) ∧
        (∀ α ∈ Set.Ico (4 / 9 : ℝ) 1, IsNonJump 3 α) := Iff.rfl

/-- Under `LiuMubayiJumpThresholdConjecture`, `4 / 9` is the minimum non-jump for `3`-uniform
hypergraphs. -/
theorem LiuMubayiJumpThresholdConjecture.isLeast_isNonJump_three
    (h : LiuMubayiJumpThresholdConjecture) : IsLeast {α : ℝ | IsNonJump 3 α} (4 / 9) :=
  isLeast_isNonJump_of_forall_lt_isJump (h.2 (4 / 9) (by norm_num)) h.1

end JumpThreshold

end TauCeti.UniformHypergraph
