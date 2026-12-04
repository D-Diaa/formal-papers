module

public import PaperLib.Combinatorics.MinDegreeThreshold.AndrasfaiCliqueChromatic
public import PaperLib.Combinatorics.MinDegreeThreshold.CliqueBlowupVC

/-!
# Extremal Clique Joins and Exact Minimum-Degree Thresholds for Cliques

This module completes the unconditional evaluation (under standard Lean axioms) of the
minimum-degree thresholds of
complete graphs `K_s` (`(⊤ : SimpleGraph (Fin s))` for `3 ≤ s`):

1. **Exact chromatic, homomorphism, and blow-up thresholds of `K_s` (`3 ≤ s`)**: combining the
   Hajnal–Kneser lower bound `chromaticThreshold_top_fin_ge`, the universal chain
   `δ_χ(K_s) ≤ δ_hom(K_s) ≤ δ_B(K_s)`, and the bounded blow-up quotient upper bound
   `blowupThreshold_top_fin_le` yields
   `δ_χ(K_s) = δ_hom(K_s) = δ_B(K_s) = (2s - 5) / (2s - 3)` (equal to `1 / 3` at `s = 3`).
2. **Andrásfai–Turán complete joins and exact VC-bounded homomorphism threshold `δ_hom^VC(K_s)`**:
   forming the complete join `SimpleGraph.andrasfaiJoinTuranGraph s d` of `andrasfaiGraph d` with
   the balanced `(s - 3)`-partite Turán graph of part size `2d - 1` produces `K_s`-free regular
   graphs of order `(2s - 3)d - (s - 2)`, degree `(2s - 5)d - (s - 3)`, VC-dimension at most
   `(s - 3) + 3`, and minimum target order `≥ 3d - 1` under homomorphisms into `K_s`-free graphs,
   proving `δ_hom^VC(K_s) = (2s - 5) / (2s - 3)` (`3 ≤ s`).
3. **Erdős–Hajnal shift-graph joins and exact VC-bounded chromatic threshold `δ_χ^VC(K_s)`**:
   embedding the finite shift graph `SimpleGraph.finShiftGraph N` into the partial complete join
   `SimpleGraph.shiftJoinTuranGraph s N M` with an `(s - 2)`-partite Turán graph refutes
   VC-chromatic admissibility below `(s - 3) / (s - 2)` for `s ≥ 4`, proving
   `δ_χ^VC(K_s) = (s - 3) / (s - 2)` for all `3 ≤ s` and `δ_χ^VC(K_3) = 0`.

## Main declarations

- `SimpleGraph.chromaticThreshold_top_fin`, `SimpleGraph.homThreshold_top_fin`,
  `SimpleGraph.blowupThreshold_top_fin`, `SimpleGraph.chromaticThreshold_top_fin_three`,
  `SimpleGraph.homThreshold_top_fin_three`, `SimpleGraph.blowupThreshold_top_fin_three`: exact
  evaluations `(2s - 5) / (2s - 3)` (`3 ≤ s`) and `1 / 3` (`s = 3`).
- `SimpleGraph.andrasfaiJoinTuranGraph`, `SimpleGraph.injective_of_hom_andrasfaiGraph`,
  `SimpleGraph.not_isVCHomAdmissible_top_fin`, `SimpleGraph.vcHomThreshold_top_fin`,
  `SimpleGraph.vcHomThreshold_top_fin_three`: Andrásfai–Turán extremal join and exact evaluation of
  `δ_hom^VC(K_s)` (`3 ≤ s`).
- `SimpleGraph.finShiftGraph`, `SimpleGraph.shiftJoinTuranGraph`,
  `SimpleGraph.not_isVCChromaticAdmissible_top_fin_of_lt`,
  `SimpleGraph.vcChromaticThreshold_top_fin`,
  `SimpleGraph.vcChromaticThreshold_top_fin_three`: Erdős–Hajnal shift-graph join and exact
  evaluation of `δ_χ^VC(K_s)` (`3 ≤ s`).
-/

open scoped Finset

namespace SimpleGraph

/-! ### 1. Exact Chromatic, Homomorphism, and Blow-Up Thresholds of Cliques -/

section ExactCliqueThresholds

/-- **Exact chromatic threshold of cliques** (Erdős–Simonovits / Hajnal / Goddard–Lyle): for every
`s ≥ 3`, `(⊤ : SimpleGraph (Fin s)).chromaticThreshold = (2 * s - 5) / (2 * s - 3)`. -/
public theorem chromaticThreshold_top_fin {s : ℕ} (hs : 3 ≤ s) :
    (⊤ : SimpleGraph (Fin s)).chromaticThreshold =
      (2 * (s : ℝ) - 5) / (2 * (s : ℝ) - 3) :=
  le_antisymm
    (((chromaticThreshold_le_homThreshold _).trans (homThreshold_le_blowupThreshold _)).trans
      (blowupThreshold_top_fin_le hs))
    (chromaticThreshold_top_fin_ge hs)

/-- **Exact homomorphism threshold of cliques** (Łuczak / Goddard–Lyle): for every `s ≥ 3`,
`(⊤ : SimpleGraph (Fin s)).homThreshold = (2 * s - 5) / (2 * s - 3)`. -/
public theorem homThreshold_top_fin {s : ℕ} (hs : 3 ≤ s) :
    (⊤ : SimpleGraph (Fin s)).homThreshold =
      (2 * (s : ℝ) - 5) / (2 * (s : ℝ) - 3) :=
  le_antisymm
    ((homThreshold_le_blowupThreshold _).trans (blowupThreshold_top_fin_le hs))
    ((chromaticThreshold_top_fin_ge hs).trans (chromaticThreshold_le_homThreshold _))

/-- **Exact blow-up threshold of cliques** (Oberkampf–Schacht / Goddard–Lyle): for every `s ≥ 3`,
`(⊤ : SimpleGraph (Fin s)).blowupThreshold = (2 * s - 5) / (2 * s - 3)`. -/
public theorem blowupThreshold_top_fin {s : ℕ} (hs : 3 ≤ s) :
    (⊤ : SimpleGraph (Fin s)).blowupThreshold =
      (2 * (s : ℝ) - 5) / (2 * (s : ℝ) - 3) :=
  le_antisymm
    (blowupThreshold_top_fin_le hs)
    (((chromaticThreshold_top_fin_ge hs).trans (chromaticThreshold_le_homThreshold _)).trans
      (homThreshold_le_blowupThreshold _))

/-- Exact chromatic threshold of `K_3`: `(⊤ : SimpleGraph (Fin 3)).chromaticThreshold = 1 / 3`. -/
@[simp]
public theorem chromaticThreshold_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).chromaticThreshold = 1 / 3 := by
  rw [chromaticThreshold_top_fin (by decide)]
  norm_num

/-- Exact homomorphism threshold of `K_3`: `(⊤ : SimpleGraph (Fin 3)).homThreshold = 1 / 3`. -/
@[simp]
public theorem homThreshold_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).homThreshold = 1 / 3 := by
  rw [homThreshold_top_fin (by decide)]
  norm_num

/-- Exact blow-up threshold of `K_3`: `(⊤ : SimpleGraph (Fin 3)).blowupThreshold = 1 / 3`. -/
@[simp]
public theorem blowupThreshold_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).blowupThreshold = 1 / 3 := by
  rw [blowupThreshold_top_fin (by decide)]
  norm_num

end ExactCliqueThresholds

/-! ### 2. Andrásfai–Turán Complete Joins and Exact `δ_hom^VC(K_s)` -/

section AndrasfaiTuranJoin

private lemma card_sum_finset_eq {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (S : Finset (α ⊕ β)) :
    #S = #(Finset.univ.filter fun x : α ↦ Sum.inl x ∈ S) +
      #(Finset.univ.filter fun a : β ↦ Sum.inr a ∈ S) := by
  let SL : Finset (α ⊕ β) :=
    (Finset.univ.filter fun x : α ↦ Sum.inl x ∈ S).map ⟨Sum.inl, Sum.inl_injective⟩
  let SR : Finset (α ⊕ β) :=
    (Finset.univ.filter fun a : β ↦ Sum.inr a ∈ S).map ⟨Sum.inr, Sum.inr_injective⟩
  have hdisj : Disjoint SL SR := Finset.disjoint_left.mpr fun u huL huR ↦ by
    obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp huL
    obtain ⟨_, _, h⟩ := Finset.mem_map.mp huR
    cases h
  have hunion : SL ∪ SR = S := by ext u; rcases u with x | a <;> simp [SL, SR]
  conv_lhs => rw [← hunion]
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]

private lemma card_le_of_shatters_of_neighborFinset_eq {V α : Type*} [Fintype V] [DecidableEq V]
    [Fintype α] {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
    (hS : G.neighborFamily.Shatters S) (f : V → α)
    (hfib : ∀ u ∈ S, ∀ v ∈ S, f u = f v → G.neighborFinset u = G.neighborFinset v) :
    #S ≤ Fintype.card α := by
  classical
  have hinj : (S : Set V).InjOn f := fun u hu v hv hfuv ↦ by
    by_contra hne
    have hsub : ({u} : Finset V) ⊆ S := Finset.singleton_subset_iff.mpr hu
    obtain ⟨A, hA, hSA⟩ := hS hsub
    obtain ⟨w, rfl⟩ := mem_neighborFamily.mp hA
    have hu_mem : u ∈ S ∩ G.neighborFinset w := hSA ▸ Finset.mem_singleton_self u
    have hwu : G.Adj w u := (G.mem_neighborFinset w u).mp (Finset.mem_inter.mp hu_mem).2
    have huv_nb : G.neighborFinset u = G.neighborFinset v := hfib u hu v hv hfuv
    have hwv : G.Adj w v := by
      have : w ∈ G.neighborFinset v := huv_nb ▸ (G.mem_neighborFinset u w).mpr hwu.symm
      exact ((G.mem_neighborFinset v w).mp this).symm
    have hv_mem : v ∈ ({u} : Finset V) :=
      hSA ▸ Finset.mem_inter.mpr ⟨hv, (G.mem_neighborFinset w v).mpr hwv⟩
    exact hne (Finset.mem_singleton.mp hv_mem).symm
  exact (Finset.card_image_of_injOn hinj).symm.trans_le (Finset.card_le_univ _)

private lemma card_inr_filter_le_of_shatters {α : Type*} {t m : ℕ} [Fintype α] [DecidableEq α]
    {G : SimpleGraph (α ⊕ Fin t × Fin m)} [DecidableRel G.Adj] {S : Finset (α ⊕ Fin t × Fin m)}
    (hS : G.neighborFamily.Shatters S)
    (htwin : ∀ a b : Fin t × Fin m, a.1 = b.1 →
      G.neighborFinset (.inr a) = G.neighborFinset (.inr b)) :
    #(Finset.univ.filter fun a : Fin t × Fin m ↦ Sum.inr a ∈ S) ≤ t := by
  let SR0 : Finset (Fin t × Fin m) := Finset.univ.filter fun a ↦ Sum.inr a ∈ S
  by_cases hne : SR0.Nonempty
  · obtain ⟨a₀, _⟩ := hne
    let SR : Finset (α ⊕ Fin t × Fin m) := SR0.map ⟨Sum.inr, Sum.inr_injective⟩
    have hSR_sub : SR ⊆ S := fun u hu ↦ by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hu; exact (Finset.mem_filter.mp ha).2
    have h := card_le_of_shatters_of_neighborFinset_eq (hS.mono_right hSR_sub)
      (fun u ↦ match u with | .inl _ => a₀.1 | .inr a => a.1)
      (fun u hu v hv hf ↦ by
        obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hu
        obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp hv
        exact htwin a b hf)
    simpa [SR, SR0] using h
  · dsimp only [SR0] at hne
    rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le t

private lemma not_free_top_fin_three_of_adj {W : Type*} {H : SimpleGraph W} {u v w : W}
    (huv : H.Adj u v) (huw : H.Adj u w) (hvw : H.Adj v w)
    (hfree : (⊤ : SimpleGraph (Fin 3)).Free H) : False := by
  let f : Fin 3 → W := fun i ↦ if i = 0 then u else if i = 1 then v else w
  have hadj : Pairwise fun i j : Fin 3 ↦ H.Adj (f i) (f j) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> dsimp only [f]
    all_goals first
      | exact (hij rfl).elim
      | exact huv
      | exact huw
      | exact huv.symm
      | exact hvw
      | exact huw.symm
      | exact hvw.symm
  exact hfree ⟨⟨⟨f, fun {i j} hij ↦ hadj hij⟩, fun i j hfij ↦ by
    by_contra hij; exact (hadj hij).ne hfij⟩⟩

private lemma exists_three_inl_adj {s : ℕ} {α β : Type*} {G : SimpleGraph (α ⊕ β)}
    (φ : (⊤ : SimpleGraph (Fin s)).Copy G)
    (hL : 3 ≤ #(Finset.univ.filter fun i : Fin s ↦ (φ i).isLeft)) :
    ∃ x₁ x₂ x₃ : α, G.Adj (.inl x₁) (.inl x₂) ∧ G.Adj (.inl x₁) (.inl x₃) ∧
      G.Adj (.inl x₂) (.inl x₃) := by
  obtain ⟨T, hTL, hTcard⟩ := Finset.exists_subset_card_eq hL
  obtain ⟨i₁, i₂, i₃, hi12, hi13, hi23, rfl⟩ := Finset.card_eq_three.mp hTcard
  have h1L : (φ i₁).isLeft := (Finset.mem_filter.mp (hTL (by simp))).2
  have h2L : (φ i₂).isLeft := (Finset.mem_filter.mp (hTL (by simp))).2
  have h3L : (φ i₃).isLeft := (Finset.mem_filter.mp (hTL (by simp))).2
  rcases h1 : φ i₁ with x₁ | _
  · rcases h2 : φ i₂ with x₂ | _
    · rcases h3 : φ i₃ with x₃ | _
      · have hadj12 : G.Adj (φ i₁) (φ i₂) := φ.toHom.map_rel hi12
        have hadj13 : G.Adj (φ i₁) (φ i₃) := φ.toHom.map_rel hi13
        have hadj23 : G.Adj (φ i₂) (φ i₃) := φ.toHom.map_rel hi23
        rw [h1, h2] at hadj12; rw [h1, h3] at hadj13; rw [h2, h3] at hadj23
        exact ⟨x₁, x₂, x₃, hadj12, hadj13, hadj23⟩
      · simp [h3] at h3L
    · simp [h2] at h2L
  · simp [h1] at h1L

/-- The complete join `Γ_d ∨ T_{s - 3}(2d - 1)` of the Andrásfai graph `andrasfaiGraph d` on
`Fin (3 * d - 1)` with the balanced `(s - 3)`-partite Turán graph of part size `2 * d - 1` on
`Fin (s - 3) × Fin (2 * d - 1)`. -/
@[expose] public def andrasfaiJoinTuranGraph (s d : ℕ) :
    SimpleGraph (Fin (3 * d - 1) ⊕ Fin (s - 3) × Fin (2 * d - 1)) where
  Adj
    | .inl x, .inl y => (PaperLib.SimpleGraph.andrasfaiGraph d).Adj x y
    | .inl _, .inr _ => True
    | .inr _, .inl _ => True
    | .inr a, .inr b => a.1 ≠ b.1
  symm := ⟨by
    rintro (x₁ | a₁) (x₂ | a₂) h
    · exact (PaperLib.SimpleGraph.andrasfaiGraph d).adj_symm h
    · exact trivial
    · exact trivial
    · exact h.symm⟩
  loopless := ⟨by
    rintro (x | a) h
    · exact (PaperLib.SimpleGraph.andrasfaiGraph d).loopless.irrefl x h
    · exact h rfl⟩

/-- Definitional unfolding of `SimpleGraph.andrasfaiJoinTuranGraph`. -/
public theorem andrasfaiJoinTuranGraph_def (s d : ℕ) :
    andrasfaiJoinTuranGraph s d =
      { Adj := fun u v ↦ match u, v with
          | .inl x, .inl y => (PaperLib.SimpleGraph.andrasfaiGraph d).Adj x y
          | .inl _, .inr _ => True
          | .inr _, .inl _ => True
          | .inr a, .inr b => a.1 ≠ b.1
        symm := ⟨by
          rintro (x₁ | a₁) (x₂ | a₂) h
          · exact (PaperLib.SimpleGraph.andrasfaiGraph d).adj_symm h
          · exact trivial
          · exact trivial
          · exact h.symm⟩
        loopless := ⟨by
          rintro (x | a) h
          · exact (PaperLib.SimpleGraph.andrasfaiGraph d).loopless.irrefl x h
          · exact h rfl⟩ } :=
  rfl

/-- Decidable adjacency instance for `SimpleGraph.andrasfaiJoinTuranGraph`. -/
public instance instDecidableRelAndrasfaiJoinTuranGraphAdj (s d : ℕ) :
    DecidableRel (andrasfaiJoinTuranGraph s d).Adj
  | .inl x, .inl y =>
      inferInstanceAs (Decidable ((PaperLib.SimpleGraph.andrasfaiGraph d).Adj x y))
  | .inl _, .inr _ => isTrue trivial
  | .inr _, .inl _ => isTrue trivial
  | .inr a, .inr b => inferInstanceAs (Decidable (a.1 ≠ b.1))

/-- Full adjacency characterization of `SimpleGraph.andrasfaiJoinTuranGraph`. -/
public theorem andrasfaiJoinTuranGraph_adj {s d : ℕ}
    {u v : Fin (3 * d - 1) ⊕ Fin (s - 3) × Fin (2 * d - 1)} :
    (andrasfaiJoinTuranGraph s d).Adj u v ↔
      (∃ x y, u = .inl x ∧ v = .inl y ∧ (PaperLib.SimpleGraph.andrasfaiGraph d).Adj x y) ∨
      (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft) ∨
      (∃ a b, u = .inr a ∧ v = .inr b ∧ a.1 ≠ b.1) := by
  rcases u with x | a <;> rcases v with y | b <;> simp [andrasfaiJoinTuranGraph]

@[simp, grind =]
public theorem andrasfaiJoinTuranGraph_adj_inl_inl {s d : ℕ} {x y : Fin (3 * d - 1)} :
    (andrasfaiJoinTuranGraph s d).Adj (.inl x) (.inl y) ↔
      (PaperLib.SimpleGraph.andrasfaiGraph d).Adj x y :=
  Iff.rfl

@[simp]
public theorem andrasfaiJoinTuranGraph_adj_inl_inr {s d : ℕ} {x : Fin (3 * d - 1)}
    {a : Fin (s - 3) × Fin (2 * d - 1)} :
    (andrasfaiJoinTuranGraph s d).Adj (.inl x) (.inr a) :=
  trivial

@[simp]
public theorem andrasfaiJoinTuranGraph_adj_inr_inl {s d : ℕ} {a : Fin (s - 3) × Fin (2 * d - 1)}
    {x : Fin (3 * d - 1)} :
    (andrasfaiJoinTuranGraph s d).Adj (.inr a) (.inl x) :=
  trivial

@[simp, grind =]
public theorem andrasfaiJoinTuranGraph_adj_inr_inr {s d : ℕ}
    {a b : Fin (s - 3) × Fin (2 * d - 1)} :
    (andrasfaiJoinTuranGraph s d).Adj (.inr a) (.inr b) ↔ a.1 ≠ b.1 :=
  Iff.rfl

/-- Exact vertex count of `andrasfaiJoinTuranGraph s d` for `3 ≤ s` and `1 ≤ d`:
`Fintype.card _ = (2 * s - 3) * d - (s - 2)`. -/
public theorem card_vertex_andrasfaiJoinTuranGraph {s d : ℕ} (hs : 3 ≤ s) (hd : 1 ≤ d) :
    Fintype.card (Fin (3 * d - 1) ⊕ Fin (s - 3) × Fin (2 * d - 1)) =
      (2 * s - 3) * d - (s - 2) := by
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hle : s - 2 ≤ (2 * s - 3) * d :=
    (by omega : s - 2 ≤ 2 * s - 3).trans (Nat.le_mul_of_pos_right _ hd)
  have hZ : (((3 * d - 1) + (s - 3) * (2 * d - 1) : ℕ) : ℤ) =
      (((2 * s - 3) * d - (s - 2) : ℕ) : ℤ) := by
    zify [hle, hs, show 1 ≤ 3 * d by omega, show 1 ≤ 2 * d by omega,
      show 3 ≤ 2 * s by omega, show 2 ≤ s by omega]
    ring
  exact Int.ofNat.inj hZ

/-- For `3 ≤ s` and `1 ≤ d`, every vertex of `andrasfaiJoinTuranGraph s d` has exact degree
`(2 * s - 5) * d - (s - 3)`. -/
public theorem degree_andrasfaiJoinTuranGraph {s d : ℕ} (hs : 3 ≤ s) (hd : 1 ≤ d)
    (v : Fin (3 * d - 1) ⊕ Fin (s - 3) × Fin (2 * d - 1)) :
    (andrasfaiJoinTuranGraph s d).degree v = (2 * s - 5) * d - (s - 3) := by
  let G := andrasfaiJoinTuranGraph s d
  rw [← G.card_neighborFinset_eq_degree, card_sum_finset_eq]
  have hle_rhs : s - 3 ≤ (2 * s - 5) * d :=
    (by omega : s - 3 ≤ 2 * s - 5).trans (Nat.le_mul_of_pos_right _ hd)
  rcases v with x | ⟨j, y⟩
  · have hL : (Finset.univ.filter fun x' ↦ Sum.inl x' ∈ G.neighborFinset (.inl x)) =
        (PaperLib.SimpleGraph.andrasfaiGraph d).neighborFinset x := by ext x'; simp [G]
    have hR : (Finset.univ.filter fun a' ↦ Sum.inr a' ∈ G.neighborFinset (.inl x)) =
        Finset.univ := by ext a'; simp [G]
    rw [hL, (PaperLib.SimpleGraph.andrasfaiGraph d).card_neighborFinset_eq_degree,
      PaperLib.SimpleGraph.degree_andrasfaiGraph hd x, hR,
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    have hZ : ((d + (s - 3) * (2 * d - 1) : ℕ) : ℤ) =
        (((2 * s - 5) * d - (s - 3) : ℕ) : ℤ) := by
      zify [hle_rhs, hs, show 1 ≤ 2 * d by omega, show 5 ≤ 2 * s by omega]; ring
    exact Int.ofNat.inj hZ
  · have hs4 : 4 ≤ s := by have := j.isLt; omega
    have hL : (Finset.univ.filter fun x' ↦ Sum.inl x' ∈ G.neighborFinset (.inr (j, y))) =
        Finset.univ := by ext x'; simp [G]
    have hR : (Finset.univ.filter fun a' ↦ Sum.inr a' ∈ G.neighborFinset (.inr (j, y))) =
        (Finset.univ.erase j : Finset (Fin (s - 3))) ×ˢ Finset.univ := by
      ext ⟨j', y'⟩; simp [G, eq_comm]
    rw [hL, Finset.card_univ, Fintype.card_fin, hR, Finset.card_product,
      Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin, Finset.card_univ,
      Fintype.card_fin, show (s - 3) - 1 = s - 4 by omega]
    have hZ : (((3 * d - 1) + (s - 4) * (2 * d - 1) : ℕ) : ℤ) =
        (((2 * s - 5) * d - (s - 3) : ℕ) : ℤ) := by
      zify [hle_rhs, hs, hs4, show 1 ≤ 3 * d by omega, show 1 ≤ 2 * d by omega,
        show 5 ≤ 2 * s by omega]; ring
    exact Int.ofNat.inj hZ

/-- For `3 ≤ s` and `1 ≤ d`, `andrasfaiJoinTuranGraph s d` has minimum degree
`(2 * s - 5) * d - (s - 3)`. -/
public theorem minDegree_andrasfaiJoinTuranGraph {s d : ℕ} (hs : 3 ≤ s) (hd : 1 ≤ d) :
    (andrasfaiJoinTuranGraph s d).minDegree = (2 * s - 5) * d - (s - 3) := by
  have : Nonempty (Fin (3 * d - 1) ⊕ Fin (s - 3) × Fin (2 * d - 1)) := ⟨.inl ⟨0, by omega⟩⟩
  obtain ⟨v, hv⟩ := (andrasfaiJoinTuranGraph s d).exists_minimal_degree_vertex
  rw [hv, degree_andrasfaiJoinTuranGraph hs hd v]

/-- For `3 ≤ s`, `andrasfaiJoinTuranGraph s d` is `K_s`-free. -/
public theorem free_top_fin_andrasfaiJoinTuranGraph {s d : ℕ} (hs : 3 ≤ s) :
    (⊤ : SimpleGraph (Fin s)).Free (andrasfaiJoinTuranGraph s d) := by
  classical
  rintro ⟨φ⟩
  let L : Finset (Fin s) := Finset.univ.filter fun i ↦ (φ i).isLeft
  let R : Finset (Fin s) := Finset.univ.filter fun i ↦ ¬ (φ i).isLeft
  have hpart : #L + #R = s :=
    (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin s)))
      (fun i : Fin s ↦ (φ i).isLeft)).trans (by simp)
  have hR_ex : ∀ j ∈ R, ∃ a, φ j = .inr a := fun j hj ↦ by
    rcases hp : φ j with x | a
    · exact ((Finset.mem_filter.mp hj).2 (by simp [hp])).elim
    · exact ⟨a, rfl⟩
  have hR_le : #R ≤ s - 3 := by
    let proj : R → Fin (s - 3) := fun i ↦ (Classical.choose (hR_ex i.1 i.2)).1
    have hproj_inj : Function.Injective proj := by
      intro i₁ i₂ heq; by_contra hne
      have hadj : (andrasfaiJoinTuranGraph s d).Adj (φ i₁.1) (φ i₂.1) :=
        φ.toHom.map_rel (Subtype.val_injective.ne hne)
      rw [Classical.choose_spec (hR_ex i₁.1 i₁.2),
        Classical.choose_spec (hR_ex i₂.1 i₂.2)] at hadj
      exact hadj heq
    simpa only [Fintype.card_coe, Fintype.card_fin] using
      Fintype.card_le_of_injective proj hproj_inj
  have hL_ge : 3 ≤ #L := by omega
  obtain ⟨x₁, x₂, x₃, h12, h13, h23⟩ := exists_three_inl_adj φ hL_ge
  simp only [andrasfaiJoinTuranGraph_adj_inl_inl, PaperLib.SimpleGraph.andrasfaiGraph_adj]
    at h12 h13 h23
  omega

/-- The VC-dimension of `andrasfaiJoinTuranGraph s d` is at most `(s - 3) + 3`, uniformly in `d`. -/
public theorem vcDim_andrasfaiJoinTuranGraph_le (s d : ℕ) :
    (andrasfaiJoinTuranGraph s d).vcDim ≤ (s - 3) + 3 := by
  let V := Fin (3 * d - 1) ⊕ Fin (s - 3) × Fin (2 * d - 1)
  let G := andrasfaiJoinTuranGraph s d
  rw [G.vcDim_le_iff]
  intro S hS
  let SL0 : Finset (Fin (3 * d - 1)) := Finset.univ.filter fun x ↦ Sum.inl x ∈ S
  let SR0 : Finset (Fin (s - 3) × Fin (2 * d - 1)) := Finset.univ.filter fun a ↦ Sum.inr a ∈ S
  let SL : Finset V := SL0.map ⟨Sum.inl, Sum.inl_injective⟩
  have hSL_sub : SL ⊆ S := fun u hu ↦ by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hu; exact (Finset.mem_filter.mp hx).2
  have hcard_S : #S = #SL0 + #SR0 := card_sum_finset_eq S
  have hSR_le : #SR0 ≤ s - 3 :=
    card_inr_filter_le_of_shatters hS fun a b hab ↦ by
      ext w; rcases w with x | c
      · simp [G]
      · simp [G, hab]
  have hSL_le : #SL0 ≤ 3 := by
    by_contra hgt
    push Not at hgt
    obtain ⟨Q, hQsub, hQcard⟩ := Finset.exists_subset_card_eq hgt
    let e := Q.orderEmbOfFin hQcard
    let x₀ := e 0; let x₁ := e 1; let x₂ := e 2; let x₃ := e 3
    have hx01 : x₀.val < x₁.val := e.strictMono (by decide : (0 : Fin 4) < 1)
    have hx12 : x₁.val < x₂.val := e.strictMono (by decide : (1 : Fin 4) < 2)
    have hx23 : x₂.val < x₃.val := e.strictMono (by decide : (2 : Fin 4) < 3)
    let Q' : Finset V := Q.map ⟨Sum.inl, Sum.inl_injective⟩
    have hQ'_sub : Q' ⊆ SL := Finset.map_subset_map.mpr hQsub
    have hQ'_shat : G.neighborFamily.Shatters Q' := hS.mono_right (hQ'_sub.trans hSL_sub)
    let T : Finset V := {.inl x₀, .inl x₂}
    have hT_sub : T ⊆ Q' := by
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu₂
      · exact Finset.mem_map_of_mem _ (Q.orderEmbOfFin_mem hQcard 0)
      · rw [Finset.mem_singleton.mp hu₂]
        exact Finset.mem_map_of_mem _ (Q.orderEmbOfFin_mem hQcard 2)
    obtain ⟨A, hA, hQA⟩ := hQ'_shat hT_sub
    obtain ⟨w, rfl⟩ := mem_neighborFamily.mp hA
    have hmem_iff : ∀ i : Fin 4, G.Adj w (.inl (e i)) ↔ (.inl (e i) : V) ∈ T := fun i ↦ by
      have hiQ' : (.inl (e i) : V) ∈ Q' :=
        Finset.mem_map_of_mem _ (Q.orderEmbOfFin_mem hQcard i)
      constructor
      · intro hadj
        exact hQA ▸ Finset.mem_inter.mpr ⟨hiQ', (G.mem_neighborFinset w _).mpr hadj⟩
      · intro hTmem
        exact (G.mem_neighborFinset w _).mp (Finset.mem_inter.mp (hQA.symm ▸ hTmem)).2
    have h0 : G.Adj w (.inl x₀) := (hmem_iff 0).mpr (by simp [T, x₀])
    have h1 : ¬ G.Adj w (.inl x₁) := by
      rw [hmem_iff 1]
      simp only [T, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq, Fin.ext_iff, x₀, x₂]
      omega
    have h2 : G.Adj w (.inl x₂) := (hmem_iff 2).mpr (by simp [T, x₂])
    have h3 : ¬ G.Adj w (.inl x₃) := by
      rw [hmem_iff 3]
      simp only [T, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq, Fin.ext_iff, x₀, x₂]
      omega
    rcases w with z | a
    · simp only [G, andrasfaiJoinTuranGraph_adj_inl_inl,
        PaperLib.SimpleGraph.andrasfaiGraph_adj] at h0 h1 h2 h3
      have hz := z.isLt; have h3lt := x₃.isLt
      omega
    · exact h1 trivial
  omega

private lemma hom_andrasfaiGraph_zero_ne {d : ℕ} (hd : 2 ≤ d) {W : Type*} {H : SimpleGraph W}
    (hfree : (⊤ : SimpleGraph (Fin 3)).Free H) (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r ≤ d - 1)
    (φ : PaperLib.SimpleGraph.andrasfaiGraph d →g H)
    (heq : φ ⟨0, by omega⟩ = φ ⟨r, by omega⟩) : False := by
  let x₀ : Fin (3 * d - 1) := ⟨0, by omega⟩
  let y₀ : Fin (3 * d - 1) := ⟨r, by omega⟩
  let u₀ : Fin (3 * d - 1) := ⟨d, by omega⟩
  let v₀ : Fin (3 * d - 1) := ⟨r + (2 * d - 1), by omega⟩
  have hxu : (PaperLib.SimpleGraph.andrasfaiGraph d).Adj x₀ u₀ := by
    rw [PaperLib.SimpleGraph.andrasfaiGraph_adj]; dsimp [x₀, u₀]; omega
  have hyv : (PaperLib.SimpleGraph.andrasfaiGraph d).Adj y₀ v₀ := by
    rw [PaperLib.SimpleGraph.andrasfaiGraph_adj]; dsimp [y₀, v₀]; omega
  have huv : (PaperLib.SimpleGraph.andrasfaiGraph d).Adj u₀ v₀ := by
    rw [PaperLib.SimpleGraph.andrasfaiGraph_adj]; dsimp [u₀, v₀]; omega
  exact not_free_top_fin_three_of_adj (φ.map_rel hxu) (heq.symm ▸ φ.map_rel hyv)
    (φ.map_rel huv) hfree

/-- **Homomorphism rigidity of Andrásfai graphs**: for `2 ≤ d`, every graph homomorphism from
`andrasfaiGraph d` into a triangle-free graph `H` is injective. -/
public theorem injective_of_hom_andrasfaiGraph {d : ℕ} (hd : 2 ≤ d) {W : Type*}
    {H : SimpleGraph W} (hfree : (⊤ : SimpleGraph (Fin 3)).Free H)
    (ψ : PaperLib.SimpleGraph.andrasfaiGraph d →g H) :
    Function.Injective ψ := by
  have haux : ∀ {x y : Fin (3 * d - 1)}, x.val < y.val → ψ x = ψ y → False := by
    intro x y hlt heq
    have hnadj : ¬ (PaperLib.SimpleGraph.andrasfaiGraph d).Adj x y := fun hadj ↦ by
      have hHH : H.Adj (ψ x) (ψ y) := ψ.map_rel hadj
      rw [heq] at hHH
      exact H.loopless.irrefl (ψ y) hHH
    rw [PaperLib.SimpleGraph.andrasfaiGraph_adj, max_eq_right hlt.le,
      min_eq_left hlt.le] at hnadj
    have hx := x.isLt; have hy := y.isLt
    by_cases hdiff : y.val - x.val < d
    · let φ := ψ.comp (PaperLib.SimpleGraph.andrasfaiGraphShiftIso d x.val).toHom
      have hx0 : PaperLib.SimpleGraph.andrasfaiGraphShiftIso d x.val ⟨0, by omega⟩ = x := by
        ext; simp [PaperLib.SimpleGraph.andrasfaiGraphShiftIso_apply, Nat.mod_eq_of_lt hx]
      have hyr :
          PaperLib.SimpleGraph.andrasfaiGraphShiftIso d x.val ⟨y.val - x.val, by omega⟩ = y := by
        ext
        simp only [PaperLib.SimpleGraph.andrasfaiGraphShiftIso_apply,
          show y.val - x.val + x.val = y.val by omega, Nat.mod_eq_of_lt hy]
      exact hom_andrasfaiGraph_zero_ne hd hfree (y.val - x.val) (by omega) (by omega) φ
        (by dsimp [φ]; rw [hx0, hyr, heq])
    · have hge2d : 2 * d ≤ y.val - x.val := by omega
      let r := (3 * d - 1) - (y.val - x.val)
      let φ := ψ.comp (PaperLib.SimpleGraph.andrasfaiGraphShiftIso d y.val).toHom
      have hy0 : PaperLib.SimpleGraph.andrasfaiGraphShiftIso d y.val ⟨0, by omega⟩ = y := by
        ext; simp [PaperLib.SimpleGraph.andrasfaiGraphShiftIso_apply, Nat.mod_eq_of_lt hy]
      have hxr : PaperLib.SimpleGraph.andrasfaiGraphShiftIso d y.val ⟨r, by omega⟩ = x := by
        ext
        simp only [PaperLib.SimpleGraph.andrasfaiGraphShiftIso_apply]
        rw [show r + y.val = x.val + (3 * d - 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
      exact hom_andrasfaiGraph_zero_ne hd hfree r (by omega) (by omega) φ
        (by dsimp [φ]; rw [hy0, hxr, heq.symm])
  intro x y heq
  rcases lt_trichotomy x.val y.val with hlt | hval | hgt
  · exact (haux hlt heq).elim
  · exact Fin.ext hval
  · exact (haux hgt heq.symm).elim

/-- Any `K_s`-free target graph `F` (`3 ≤ s`) admitting a homomorphism from
`andrasfaiJoinTuranGraph s d` (`2 ≤ d`) has at least `3 * d - 1` vertices. -/
public theorem card_ge_of_hom_andrasfaiJoinTuranGraph {s d : ℕ} (hs : 3 ≤ s) (hd : 2 ≤ d)
    {W : Type*} [Fintype W] {F : SimpleGraph W}
    (hfree : (⊤ : SimpleGraph (Fin s)).Free F)
    (Φ : andrasfaiJoinTuranGraph s d →g F) :
    3 * d - 1 ≤ Fintype.card W := by
  let rep : Fin (s - 3) → Fin (s - 3) × Fin (2 * d - 1) := fun j ↦ (j, ⟨0, by omega⟩)
  let W₀ : Set W := {w : W | ∀ j : Fin (s - 3), F.Adj w (Φ (.inr (rep j)))}
  have hmem_W₀ : ∀ x : Fin (3 * d - 1), Φ (.inl x) ∈ W₀ := fun x j ↦
    Φ.map_rel (andrasfaiJoinTuranGraph_adj_inl_inr (x := x) (a := rep j))
  let ψ : PaperLib.SimpleGraph.andrasfaiGraph d →g F.induce W₀ :=
    { toFun := fun x ↦ ⟨Φ (.inl x), hmem_W₀ x⟩
      map_rel' := fun hadj ↦ Φ.map_rel hadj }
  have hW₀_free : (⊤ : SimpleGraph (Fin 3)).Free (F.induce W₀) := by
    rintro ⟨τ⟩
    let g : Fin s → W := fun k ↦
      if hk : k.val < 3 then (τ ⟨k.val, hk⟩).1
      else Φ (.inr (rep ⟨k.val - 3, by have := k.isLt; omega⟩))
    have hadj : Pairwise fun a b : Fin s ↦ F.Adj (g a) (g b) := fun a b hab ↦ by
      have ha := a.isLt; have hb := b.isLt; have habv : a.val ≠ b.val := Fin.val_ne_of_ne hab
      dsimp only [g]
      split_ifs with ha3 hb3 hb3'
      · exact τ.toHom.map_rel (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
      · exact (τ ⟨a.val, ha3⟩).2 _
      · exact ((τ ⟨b.val, hb3'⟩).2 _).symm
      · refine Φ.map_rel (andrasfaiJoinTuranGraph_adj_inr_inr.mpr ?_)
        intro h; have := congrArg Fin.val h; dsimp [rep] at this; omega
    have hinj : Function.Injective g := fun a b hgab ↦ by
      by_contra hab; exact (hadj hab).ne hgab
    exact hfree ⟨⟨⟨g, fun {a b} hab ↦ hadj hab⟩, hinj⟩⟩
  have hψ_inj : Function.Injective ψ := injective_of_hom_andrasfaiGraph hd hW₀_free ψ
  have hinl_inj : Function.Injective (fun x : Fin (3 * d - 1) ↦ Φ (.inl x)) :=
    fun x y hxy ↦ hψ_inj (Subtype.ext hxy)
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ hinl_inj

/-- **Sharp VC-homomorphism non-admissibility at `(2s - 5) / (2s - 3)`**: for every `s ≥ 3`,
`(2 * s - 5) / (2 * s - 3)` is not VC-homomorphically admissible for `K_s`. -/
public theorem not_isVCHomAdmissible_top_fin {s : ℕ} (hs : 3 ≤ s) :
    ¬ (⊤ : SimpleGraph (Fin s)).IsVCHomAdmissible ((2 * (s : ℝ) - 5) / (2 * (s : ℝ) - 3)) := by
  classical
  rw [isVCHomAdmissible_iff]
  intro h
  obtain ⟨m, F, hF_free, hm⟩ := h s
  let d := m + 2
  have hd2 : 2 ≤ d := by omega
  have hd1 : 1 ≤ d := by omega
  let V := Fin (3 * d - 1) ⊕ Fin (s - 3) × Fin (2 * d - 1)
  let G := andrasfaiJoinTuranGraph s d
  let n := Fintype.card V
  let e : V ≃ Fin n := Fintype.equivFin V
  let G' : SimpleGraph (Fin n) := G.comap e.symm
  let iso : G ≃g G' := { toEquiv := e, map_rel_iff' := by simp [G'] }
  have hfreeG' : (⊤ : SimpleGraph (Fin s)).Free G' :=
    (free_congr .refl iso).mp (free_top_fin_andrasfaiJoinTuranGraph hs)
  have hvcG' : G'.vcDim ≤ s := by
    rw [← vcDim_eq_of_iso iso]
    exact (vcDim_andrasfaiJoinTuranGraph_le s d).trans_eq (by omega)
  have hn_eq : n = (2 * s - 3) * d - (s - 2) := card_vertex_andrasfaiJoinTuranGraph hs hd1
  have hminG' : G'.minDegree = (2 * s - 5) * d - (s - 3) := by
    rw [← iso.minDegree_eq, minDegree_andrasfaiJoinTuranGraph hs hd1]
  have hdegG' : ((2 * (s : ℝ) - 5) / (2 * (s : ℝ) - 3)) * (n : ℝ) ≤ (G'.minDegree : ℝ) := by
    have hsR : (3 : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr hs
    have hden_pos : (0 : ℝ) < 2 * (s : ℝ) - 3 := by linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
    have hle_n : s - 2 ≤ (2 * s - 3) * d :=
      (by omega : s - 2 ≤ 2 * s - 3).trans (Nat.le_mul_of_pos_right _ hd1)
    have hle_deg : s - 3 ≤ (2 * s - 5) * d :=
      (by omega : s - 3 ≤ 2 * s - 5).trans (Nat.le_mul_of_pos_right _ hd1)
    have hnR : (n : ℝ) = (2 * (s : ℝ) - 3) * (d : ℝ) - ((s : ℝ) - 2) := by
      rw [hn_eq, Nat.cast_sub hle_n, Nat.cast_mul, Nat.cast_sub (by omega : 3 ≤ 2 * s),
        Nat.cast_sub (by omega : 2 ≤ s)]
      push_cast; ring
    have hminR : (G'.minDegree : ℝ) = (2 * (s : ℝ) - 5) * (d : ℝ) - ((s : ℝ) - 3) := by
      rw [hminG', Nat.cast_sub hle_deg, Nat.cast_mul, Nat.cast_sub (by omega : 5 ≤ 2 * s),
        Nat.cast_sub hs]
      push_cast; ring
    rw [hnR, hminR]
    nlinarith
  obtain ⟨φ'⟩ := hm n G' hfreeG' hvcG' hdegG'
  have hcard := card_ge_of_hom_andrasfaiJoinTuranGraph hs hd2 hF_free (φ'.comp iso.toHom)
  rw [Fintype.card_fin] at hcard
  omega

/-- Lower bound `(2 * s - 5) / (2 * s - 3) ≤ (⊤ : SimpleGraph (Fin s)).vcHomThreshold` for every
`s ≥ 3`. -/
public theorem vcHomThreshold_top_fin_ge {s : ℕ} (hs : 3 ≤ s) :
    (2 * (s : ℝ) - 5) / (2 * (s : ℝ) - 3) ≤ (⊤ : SimpleGraph (Fin s)).vcHomThreshold := by
  have : Nonempty (Fin s) := ⟨⟨0, by omega⟩⟩
  refine le_csInf (nonempty_vcHomAdmissibleSet _) fun α ⟨_, hα⟩ ↦ ?_
  by_contra hlt
  push Not at hlt
  exact not_isVCHomAdmissible_top_fin hs (hα.mono hlt.le)

/-- **Exact VC-bounded homomorphism threshold of cliques**: for every `s ≥ 3`,
`(⊤ : SimpleGraph (Fin s)).vcHomThreshold = (2 * s - 5) / (2 * s - 3)`. -/
public theorem vcHomThreshold_top_fin {s : ℕ} (hs : 3 ≤ s) :
    (⊤ : SimpleGraph (Fin s)).vcHomThreshold =
      (2 * (s : ℝ) - 5) / (2 * (s : ℝ) - 3) :=
  le_antisymm
    ((vcHomThreshold_le_homThreshold _).trans_eq (homThreshold_top_fin hs))
    (vcHomThreshold_top_fin_ge hs)

/-- Exact VC-bounded homomorphism threshold of `K_3`:
`(⊤ : SimpleGraph (Fin 3)).vcHomThreshold = 1 / 3`. -/
@[simp]
public theorem vcHomThreshold_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).vcHomThreshold = 1 / 3 := by
  rw [vcHomThreshold_top_fin (by decide)]
  norm_num

end AndrasfaiTuranJoin

/-! ### 3. Erdős–Hajnal Shift-Graph Joins and Exact `δ_χ^VC(K_s)` -/

section ShiftTuranJoin

/-- The finite Erdős–Hajnal shift graph on ordered pairs `{p : Fin N × Fin N // p.1 < p.2}`, in
which `p` and `q` are adjacent iff `p.1.2 = q.1.1` or `q.1.2 = p.1.1`. -/
def finShiftGraph (N : ℕ) : SimpleGraph {p : Fin N × Fin N // p.1 < p.2} where
  Adj p q := p.1.2 = q.1.1 ∨ q.1.2 = p.1.1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun p h ↦ by rcases h with h | h <;> exact ne_of_lt p.2 h.symm⟩

/-- Definitional unfolding of `SimpleGraph.finShiftGraph`. -/
theorem finShiftGraph_def (N : ℕ) :
    finShiftGraph N =
      { Adj := fun p q ↦ p.1.2 = q.1.1 ∨ q.1.2 = p.1.1
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨fun p h ↦ by rcases h with h | h <;> exact ne_of_lt p.2 h.symm⟩ } :=
  rfl

/-- Decidable adjacency instance for `SimpleGraph.finShiftGraph`. -/
instance instDecidableRelFinShiftGraphAdj (N : ℕ) :
    DecidableRel (finShiftGraph N).Adj :=
  fun p q ↦ inferInstanceAs (Decidable (p.1.2 = q.1.1 ∨ q.1.2 = p.1.1))

@[simp, grind =]
theorem finShiftGraph_adj {N : ℕ} {p q : {p : Fin N × Fin N // p.1 < p.2}} :
    (finShiftGraph N).Adj p q ↔ p.1.2 = q.1.1 ∨ q.1.2 = p.1.1 :=
  Iff.rfl

/-- Every finite shift graph `finShiftGraph N` is triangle-free. -/
theorem free_top_fin_three_finShiftGraph (N : ℕ) :
    (⊤ : SimpleGraph (Fin 3)).Free (finShiftGraph N) := by
  rintro ⟨φ⟩
  let p := φ 0; let q := φ 1; let r := φ 2
  have hp : p.1.1.val < p.1.2.val := p.2
  have hq : q.1.1.val < q.1.2.val := q.2
  have hr : r.1.1.val < r.1.2.val := r.2
  have hpq : (finShiftGraph N).Adj p q := φ.toHom.map_rel (by decide : (0 : Fin 3) ≠ 1)
  have hpr : (finShiftGraph N).Adj p r := φ.toHom.map_rel (by decide : (0 : Fin 3) ≠ 2)
  have hqr : (finShiftGraph N).Adj q r := φ.toHom.map_rel (by decide : (1 : Fin 3) ≠ 2)
  simp only [finShiftGraph_adj, Fin.ext_iff] at hpq hpr hqr
  omega

/-- Whenever `2 ^ C < N`, the shift graph `finShiftGraph N` is not `C`-colorable. -/
theorem not_colorable_finShiftGraph {N C : ℕ} (hN : 2 ^ C < N) :
    ¬ (finShiftGraph N).Colorable C := by
  rintro ⟨c⟩
  let f : Fin N → Finset (Fin C) := fun i ↦
    Finset.univ.filter fun col : Fin C ↦ ∃ (j : Fin N) (hij : i < j), c ⟨(i, j), hij⟩ = col
  have hf_inj : Function.Injective f := by
    have hstep : ∀ {i₁ i₂ : Fin N}, i₁ < i₂ → f i₁ = f i₂ → False := fun {i₁ i₂} hij heq ↦ by
      let col := c ⟨(i₁, i₂), hij⟩
      have hmem₁ : col ∈ f i₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, i₂, hij, rfl⟩
      have hmem₂ : col ∈ f i₂ := heq ▸ hmem₁
      obtain ⟨_, k, hik, hkcol⟩ := Finset.mem_filter.mp hmem₂
      have hadj : (finShiftGraph N).Adj ⟨(i₁, i₂), hij⟩ ⟨(i₂, k), hik⟩ := Or.inl rfl
      exact c.valid hadj hkcol.symm
    intro i₁ i₂ heq
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · exact (hstep hlt heq).elim
    · rfl
    · exact (hstep hgt heq.symm).elim
  have hle := Fintype.card_le_of_injective f hf_inj
  rw [Fintype.card_fin, Fintype.card_finset, Fintype.card_fin] at hle
  omega

/-- The partial complete join of `finShiftGraph N` with the balanced `(s - 2)`-partite Turán graph
on `Fin (s - 2) × Fin M`, where `finShiftGraph N` is completely joined to the first `s - 3` parts
(`a.1.val < s - 3`) and has no edges to the last part (`a.1.val = s - 3`). -/
def shiftJoinTuranGraph (s N M : ℕ) :
    SimpleGraph ({p : Fin N × Fin N // p.1 < p.2} ⊕ Fin (s - 2) × Fin M) where
  Adj
    | .inl p, .inl q => (finShiftGraph N).Adj p q
    | .inl _, .inr a => a.1.val < s - 3
    | .inr a, .inl _ => a.1.val < s - 3
    | .inr a, .inr b => a.1 ≠ b.1
  symm := ⟨by
    rintro (p₁ | a₁) (p₂ | a₂) h
    · exact (finShiftGraph N).adj_symm h
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨by
    rintro (p | a) h
    · exact (finShiftGraph N).loopless.irrefl p h
    · exact h rfl⟩

/-- Definitional unfolding of `SimpleGraph.shiftJoinTuranGraph`. -/
theorem shiftJoinTuranGraph_def (s N M : ℕ) :
    shiftJoinTuranGraph s N M =
      { Adj := fun u v ↦ match u, v with
          | .inl p, .inl q => (finShiftGraph N).Adj p q
          | .inl _, .inr a => a.1.val < s - 3
          | .inr a, .inl _ => a.1.val < s - 3
          | .inr a, .inr b => a.1 ≠ b.1
        symm := ⟨by
          rintro (p₁ | a₁) (p₂ | a₂) h
          · exact (finShiftGraph N).adj_symm h
          · exact h
          · exact h
          · exact h.symm⟩
        loopless := ⟨by
          rintro (p | a) h
          · exact (finShiftGraph N).loopless.irrefl p h
          · exact h rfl⟩ } :=
  rfl

/-- Decidable adjacency instance for `SimpleGraph.shiftJoinTuranGraph`. -/
instance instDecidableRelShiftJoinTuranGraphAdj (s N M : ℕ) :
    DecidableRel (shiftJoinTuranGraph s N M).Adj
  | .inl p, .inl q => inferInstanceAs (Decidable ((finShiftGraph N).Adj p q))
  | .inl _, .inr a => inferInstanceAs (Decidable (a.1.val < s - 3))
  | .inr a, .inl _ => inferInstanceAs (Decidable (a.1.val < s - 3))
  | .inr a, .inr b => inferInstanceAs (Decidable (a.1 ≠ b.1))

/-- Full adjacency characterization of `SimpleGraph.shiftJoinTuranGraph`. -/
@[grind =]
theorem shiftJoinTuranGraph_adj {s N M : ℕ}
    {u v : {p : Fin N × Fin N // p.1 < p.2} ⊕ Fin (s - 2) × Fin M} :
    (shiftJoinTuranGraph s N M).Adj u v ↔
      (∃ p q, u = .inl p ∧ v = .inl q ∧ (finShiftGraph N).Adj p q) ∨
      (∃ p a, u = .inl p ∧ v = .inr a ∧ a.1.val < s - 3) ∨
      (∃ a p, u = .inr a ∧ v = .inl p ∧ a.1.val < s - 3) ∨
      (∃ a b, u = .inr a ∧ v = .inr b ∧ a.1 ≠ b.1) := by
  rcases u with p | a <;> rcases v with q | b <;> simp [shiftJoinTuranGraph]

@[simp, grind =]
theorem shiftJoinTuranGraph_adj_inl_inl {s N M : ℕ}
    {p q : {p : Fin N × Fin N // p.1 < p.2}} :
    (shiftJoinTuranGraph s N M).Adj (.inl p) (.inl q) ↔ (finShiftGraph N).Adj p q :=
  Iff.rfl

@[simp, grind =]
theorem shiftJoinTuranGraph_adj_inl_inr {s N M : ℕ}
    {p : {p : Fin N × Fin N // p.1 < p.2}} {a : Fin (s - 2) × Fin M} :
    (shiftJoinTuranGraph s N M).Adj (.inl p) (.inr a) ↔ a.1.val < s - 3 :=
  Iff.rfl

@[simp, grind =]
theorem shiftJoinTuranGraph_adj_inr_inl {s N M : ℕ}
    {a : Fin (s - 2) × Fin M} {p : {p : Fin N × Fin N // p.1 < p.2}} :
    (shiftJoinTuranGraph s N M).Adj (.inr a) (.inl p) ↔ a.1.val < s - 3 :=
  Iff.rfl

@[simp, grind =]
theorem shiftJoinTuranGraph_adj_inr_inr {s N M : ℕ}
    {a b : Fin (s - 2) × Fin M} :
    (shiftJoinTuranGraph s N M).Adj (.inr a) (.inr b) ↔ a.1 ≠ b.1 :=
  Iff.rfl

/-- For `4 ≤ s`, `shiftJoinTuranGraph s N M` is `K_s`-free. -/
theorem free_top_fin_shiftJoinTuranGraph {s N M : ℕ} (hs : 4 ≤ s) :
    (⊤ : SimpleGraph (Fin s)).Free (shiftJoinTuranGraph s N M) := by
  classical
  rintro ⟨φ⟩
  let L : Finset (Fin s) := Finset.univ.filter fun i ↦ (φ i).isLeft
  let R : Finset (Fin s) := Finset.univ.filter fun i ↦ ¬ (φ i).isLeft
  have hpart : #L + #R = s :=
    (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin s)))
      (fun i : Fin s ↦ (φ i).isLeft)).trans (by simp)
  have hR_ex : ∀ j ∈ R, ∃ a, φ j = .inr a := fun j hj ↦ by
    rcases hp : φ j with p | a
    · exact ((Finset.mem_filter.mp hj).2 (by simp [hp])).elim
    · exact ⟨a, rfl⟩
  let aOf : R → Fin (s - 2) × Fin M := fun j ↦ Classical.choose (hR_ex j.1 j.2)
  have haOf : ∀ j : R, φ j.1 = .inr (aOf j) := fun j ↦ Classical.choose_spec (hR_ex j.1 j.2)
  have hR_inj : Function.Injective (fun j : R ↦ (aOf j).1) := by
    intro j₁ j₂ heq
    by_contra hne
    have hadj : (shiftJoinTuranGraph s N M).Adj (φ j₁.1) (φ j₂.1) :=
      φ.toHom.map_rel (Subtype.val_injective.ne hne)
    rw [haOf j₁, haOf j₂] at hadj
    exact hadj heq
  by_cases hL_ne : L.Nonempty
  · obtain ⟨i₀, hi₀⟩ := hL_ne
    have hi₀_left : (φ i₀).isLeft := (Finset.mem_filter.mp hi₀).2
    rcases h0 : φ i₀ with p₀ | _
    · have hR_lt : ∀ j : R, (aOf j).1.val < s - 3 := fun j ↦ by
        have hj_ne : i₀ ≠ j.1 := fun heq ↦
          (Finset.mem_filter.mp j.2).2 (heq ▸ hi₀_left)
        have hadj : (shiftJoinTuranGraph s N M).Adj (φ i₀) (φ j.1) := φ.toHom.map_rel hj_ne
        rw [h0, haOf j] at hadj
        exact hadj
      let proj3 : R → Fin (s - 3) := fun j ↦ ⟨(aOf j).1.val, hR_lt j⟩
      have hproj3_inj : Function.Injective proj3 := fun j₁ j₂ heq ↦
        hR_inj (Fin.ext (Fin.mk.inj heq))
      have hR_le : #R ≤ s - 3 := by
        simpa only [Fintype.card_coe, Fintype.card_fin] using
          Fintype.card_le_of_injective proj3 hproj3_inj
      have hL_ge : 3 ≤ #L := by omega
      obtain ⟨p₁, p₂, p₃, h12, h13, h23⟩ := exists_three_inl_adj φ hL_ge
      exact not_free_top_fin_three_of_adj (H := finShiftGraph N) h12 h13 h23
        (free_top_fin_three_finShiftGraph N)
    · simp [h0] at hi₀_left
  · have hL0 : #L = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hL_ne)
    have hR_le : #R ≤ s - 2 := by
      simpa only [Fintype.card_coe, Fintype.card_fin] using
        Fintype.card_le_of_injective _ hR_inj
    omega

/-- Whenever `2 ^ C < N`, `shiftJoinTuranGraph s N M` is not `C`-colorable. -/
theorem not_colorable_shiftJoinTuranGraph {s N M C : ℕ} (hN : 2 ^ C < N) :
    ¬ (shiftJoinTuranGraph s N M).Colorable C := by
  intro hcol
  let ι : finShiftGraph N →g shiftJoinTuranGraph s N M :=
    { toFun := Sum.inl, map_rel' := fun h ↦ h }
  exact not_colorable_finShiftGraph hN (hcol.of_hom ι)

/-- For `4 ≤ s` and `1 ≤ M`, every vertex of `shiftJoinTuranGraph s N M` has degree at least
`(s - 3) * M`, so `(s - 3) * M ≤ (shiftJoinTuranGraph s N M).minDegree`. -/
theorem minDegree_shiftJoinTuranGraph_ge {s N M : ℕ} (hs : 4 ≤ s) (hM : 1 ≤ M) :
    (s - 3) * M ≤ (shiftJoinTuranGraph s N M).minDegree := by
  let G := shiftJoinTuranGraph s N M
  have : Nonempty ({p : Fin N × Fin N // p.1 < p.2} ⊕ Fin (s - 2) × Fin M) :=
    ⟨.inr (⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
  rw [hv, ← G.card_neighborFinset_eq_degree]
  rcases v with p | ⟨a, x⟩
  · let emb : Fin (s - 3) × Fin M ↪ {p : Fin N × Fin N // p.1 < p.2} ⊕ Fin (s - 2) × Fin M :=
      { toFun := fun jy ↦ .inr (⟨jy.1.val, by have := jy.1.isLt; omega⟩, jy.2)
        inj' := fun jy₁ jy₂ h ↦ by
          obtain ⟨h1, h2⟩ := Prod.mk.inj (Sum.inr.inj h)
          exact Prod.ext (Fin.ext (Fin.mk.inj h1)) h2 }
    have hsub : Finset.univ.map emb ⊆ G.neighborFinset (.inl p) := fun w hw ↦ by
      obtain ⟨jy, _, rfl⟩ := Finset.mem_map.mp hw
      exact (G.mem_neighborFinset _ _).mpr jy.1.isLt
    have hcard : #(Finset.univ.map emb) = (s - 3) * M := by
      rw [Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact hcard.symm.le.trans (Finset.card_le_card hsub)
  · let S_other : Finset ({p : Fin N × Fin N // p.1 < p.2} ⊕ Fin (s - 2) × Fin M) :=
      ((Finset.univ.erase a : Finset (Fin (s - 2))) ×ˢ (Finset.univ : Finset (Fin M))).map
        ⟨Sum.inr, Sum.inr_injective⟩
    have hsub : S_other ⊆ G.neighborFinset (.inr (a, x)) := fun w hw ↦ by
      obtain ⟨⟨b, y⟩, hby, rfl⟩ := Finset.mem_map.mp hw
      exact (G.mem_neighborFinset _ _).mpr
        (Finset.ne_of_mem_erase (Finset.mem_product.mp hby).1).symm
    have hcard : #S_other = (s - 3) * M := by
      rw [Finset.card_map, Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ a),
        Finset.card_fin, Finset.card_univ, Fintype.card_fin, show (s - 2) - 1 = s - 3 by omega]
    exact hcard.symm.le.trans (Finset.card_le_card hsub)

private lemma filter_eq_mem_insert_image {α β : Type*} [DecidableEq α] [DecidableEq β]
    (Q : Finset α) (key : α → β) (b : β) :
    Q.filter (fun x ↦ key x = b) ∈
      insert ∅ (Q.image fun x₀ ↦ Q.filter fun x ↦ key x = key x₀) := by
  by_cases hne : (Q.filter fun x ↦ key x = b).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    obtain ⟨hx₀Q, hkey⟩ := Finset.mem_filter.mp hx₀
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨x₀, hx₀Q, by simp_rw [hkey]⟩)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    exact Finset.mem_insert_self _ _

/-- The VC-dimension of `shiftJoinTuranGraph s N M` is at most `(s - 2) + 5`, uniformly in `N` and
`M`. -/
theorem vcDim_shiftJoinTuranGraph_le (s N M : ℕ) :
    (shiftJoinTuranGraph s N M).vcDim ≤ (s - 2) + 5 := by
  classical
  let G := shiftJoinTuranGraph s N M
  rw [G.vcDim_le_iff]
  intro S hS
  let SL0 : Finset {p : Fin N × Fin N // p.1 < p.2} := Finset.univ.filter fun p ↦ Sum.inl p ∈ S
  let SR0 : Finset (Fin (s - 2) × Fin M) := Finset.univ.filter fun a ↦ Sum.inr a ∈ S
  let SL : Finset ({p : Fin N × Fin N // p.1 < p.2} ⊕ Fin (s - 2) × Fin M) :=
    SL0.map ⟨Sum.inl, Sum.inl_injective⟩
  have hSL_sub : SL ⊆ S := fun u hu ↦ by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hu; exact (Finset.mem_filter.mp hp).2
  have hcard_S : #S = #SL0 + #SR0 := card_sum_finset_eq S
  have hSR_le : #SR0 ≤ s - 2 :=
    card_inr_filter_le_of_shatters hS fun a b hab ↦ by
      ext w; rcases w with p | c <;> simp [G, hab]
  have hSL_le : #SL0 ≤ 5 := by
    by_contra hgt
    push Not at hgt
    obtain ⟨Q₀, hQ₀sub, hQ₀card⟩ := Finset.exists_subset_card_eq hgt
    let Q : Finset ({p : Fin N × Fin N // p.1 < p.2} ⊕ Fin (s - 2) × Fin M) :=
      Q₀.map ⟨Sum.inl, Sum.inl_injective⟩
    have hQ_sub : Q ⊆ SL := Finset.map_subset_map.mpr hQ₀sub
    have hQ_shat : G.neighborFamily.Shatters Q := hS.mono_right (hQ_sub.trans hSL_sub)
    have htrace_eq : #(G.neighborFamily.trace Q) = 64 := by
      rw [Finset.shatters_iff_card_trace_eq.mp hQ_shat, Finset.card_map, hQ₀card]
      norm_num
    let 𝒜₁ : Finset (Finset {p : Fin N × Fin N // p.1 < p.2}) :=
      insert ∅ (Q₀.image fun p₀ ↦ Q₀.filter fun p ↦ p.1.2 = p₀.1.2)
    let 𝒜₂ : Finset (Finset {p : Fin N × Fin N // p.1 < p.2}) :=
      insert ∅ (Q₀.image fun p₀ ↦ Q₀.filter fun p ↦ p.1.1 = p₀.1.1)
    have hcard₁ : #𝒜₁ ≤ 7 :=
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
        (Finset.card_image_le.trans_eq hQ₀card) 1)
    have hcard₂ : #𝒜₂ ≤ 7 :=
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
        (Finset.card_image_le.trans_eq hQ₀card) 1)
    let ℬ : Finset (Finset ({p : Fin N × Fin N // p.1 < p.2} ⊕ Fin (s - 2) × Fin M)) :=
      ({∅, Q} : Finset _) ∪
        (𝒜₁ ×ˢ 𝒜₂).image fun ab ↦ (ab.1 ∪ ab.2).map ⟨Sum.inl, Sum.inl_injective⟩
    have htrace_sub : G.neighborFamily.trace Q ⊆ ℬ := by
      intro T hT
      obtain ⟨U, hU, rfl⟩ := Finset.mem_trace.mp hT
      obtain ⟨w, rfl⟩ := mem_neighborFamily.mp hU
      rcases w with q | a
      · refine Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨(Q₀.filter (fun p ↦ p.1.2 = q.1.1), Q₀.filter (fun p ↦ p.1.1 = q.1.2)),
            Finset.mem_product.mpr ⟨filter_eq_mem_insert_image Q₀ (fun p ↦ p.1.2) q.1.1,
              filter_eq_mem_insert_image Q₀ (fun p ↦ p.1.1) q.1.2⟩, ?_⟩)
        ext u
        rcases u with p | b
        · simp only [Finset.mem_map, Finset.mem_union, Finset.mem_filter,
            Function.Embedding.coeFn_mk, Sum.inl.injEq, exists_eq_right, Finset.mem_inter, Q,
            G.mem_neighborFinset, G, shiftJoinTuranGraph_adj_inl_inl, finShiftGraph_adj]
          simp only [eq_comm]
          tauto
        · simp [Q]
      · refine Finset.mem_union_left _ ?_
        by_cases ha : a.1.val < s - 3
        · have heq : Q ∩ G.neighborFinset (.inr a) = Q :=
            Finset.inter_eq_left.mpr fun u hu ↦ by
              obtain ⟨p, _, rfl⟩ := Finset.mem_map.mp hu
              exact (G.mem_neighborFinset _ _).mpr ha
          rw [heq]; simp
        · have heq : Q ∩ G.neighborFinset (.inr a) = ∅ :=
            Finset.eq_empty_iff_forall_notMem.mpr fun u hu ↦ by
              obtain ⟨huQ, huN⟩ := Finset.mem_inter.mp hu
              obtain ⟨p, _, rfl⟩ := Finset.mem_map.mp huQ
              exact ha ((G.mem_neighborFinset _ _).mp huN)
          rw [heq]; simp
    have hcard_ℬ : #ℬ ≤ 51 := by
      calc
        #ℬ ≤ #({∅, Q} : Finset _) + #((𝒜₁ ×ˢ 𝒜₂).image fun ab ↦
            (ab.1 ∪ ab.2).map ⟨Sum.inl, Sum.inl_injective⟩) := Finset.card_union_le _ _
        _ ≤ 2 + #(𝒜₁ ×ˢ 𝒜₂) := Nat.add_le_add
            ((Finset.card_insert_le _ _).trans (by simp)) Finset.card_image_le
        _ = 2 + #𝒜₁ * #𝒜₂ := by rw [Finset.card_product]
        _ ≤ 2 + 7 * 7 := Nat.add_le_add_left (Nat.mul_le_mul hcard₁ hcard₂) 2
        _ = 51 := rfl
    have hle := (Finset.card_le_card htrace_sub).trans hcard_ℬ
    omega
  omega

/-- **VC-chromatic non-admissibility below `(s - 3) / (s - 2)`**: for `s ≥ 4`, no real parameter
`α < (s - 3) / (s - 2)` is VC-chromatically admissible for `K_s`. -/
theorem not_isVCChromaticAdmissible_top_fin_of_lt {s : ℕ} (hs : 4 ≤ s) {α : ℝ}
    (hα : α < ((s : ℝ) - 3) / ((s : ℝ) - 2)) :
    ¬ (⊤ : SimpleGraph (Fin s)).IsVCChromaticAdmissible α := by
  classical
  rw [isVCChromaticAdmissible_iff]
  intro h
  obtain ⟨C, hC⟩ := h ((s - 2) + 5)
  let N := 2 ^ C + 1
  have hN : 2 ^ C < N := Nat.lt_succ_self _
  let K := Fintype.card {p : Fin N × Fin N // p.1 < p.2}
  have hsR : (4 : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr hs
  have hs2_pos : (0 : ℝ) < (s : ℝ) - 2 := by linarith
  let D : ℝ := ((s : ℝ) - 3) - α * ((s : ℝ) - 2)
  have hD_pos : 0 < D := by
    have hmul := (lt_div_iff₀ hs2_pos).mp hα
    dsimp only [D]; linarith
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (max α 0 * (K : ℝ) / D)
  let M := max M₀ 1
  have hM1 : 1 ≤ M := le_max_right _ _
  let V := {p : Fin N × Fin N // p.1 < p.2} ⊕ Fin (s - 2) × Fin M
  let G := shiftJoinTuranGraph s N M
  let n := Fintype.card V
  let e : V ≃ Fin n := Fintype.equivFin V
  let G' : SimpleGraph (Fin n) := G.comap e.symm
  let iso : G ≃g G' := { toEquiv := e, map_rel_iff' := by simp [G'] }
  have hfreeG' : (⊤ : SimpleGraph (Fin s)).Free G' :=
    (free_congr .refl iso).mp (free_top_fin_shiftJoinTuranGraph hs)
  have hvcG' : G'.vcDim ≤ (s - 2) + 5 := by
    rw [← vcDim_eq_of_iso iso]
    exact vcDim_shiftJoinTuranGraph_le s N M
  have hn_eq : n = K + (s - 2) * M := by
    simp [n, V, K, Fintype.card_sum, Fintype.card_prod]
  have hminG' : (s - 3) * M ≤ G'.minDegree := by
    rw [← iso.minDegree_eq]
    exact minDegree_shiftJoinTuranGraph_ge hs hM1
  have hdegG' : α * (n : ℝ) ≤ (G'.minDegree : ℝ) := by
    have hminR : ((s : ℝ) - 3) * (M : ℝ) ≤ (G'.minDegree : ℝ) := by
      have hcast : (((s - 3) * M : ℕ) : ℝ) = ((s : ℝ) - 3) * (M : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_sub (by omega : 3 ≤ s)]
        push_cast; ring
      rw [← hcast]
      exact_mod_cast hminG'
    by_cases hα0 : α ≤ 0
    · have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hnonpos : α * (n : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hα0 hn0
      have hnn : 0 ≤ ((s : ℝ) - 3) * (M : ℝ) := by
        have : 0 ≤ (s : ℝ) - 3 := by linarith
        positivity
      linarith
    · push Not at hα0
      have hmaxα : max α 0 = α := max_eq_left hα0.le
      have hM_gt : α * (K : ℝ) / D < (M : ℝ) := by
        rw [hmaxα] at hM₀
        exact hM₀.trans_le (Nat.cast_le.mpr (le_max_left M₀ 1))
      have hDM : α * (K : ℝ) < (M : ℝ) * D := (div_lt_iff₀ hD_pos).mp hM_gt
      have hnR : (n : ℝ) = (K : ℝ) + ((s : ℝ) - 2) * (M : ℝ) := by
        rw [hn_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ s)]
        push_cast; ring
      rw [hnR]
      have hexp : (M : ℝ) * D = ((s : ℝ) - 3) * (M : ℝ) - α * ((s : ℝ) - 2) * (M : ℝ) := by
        dsimp only [D]; ring
      linarith
  have hcolG' : G'.Colorable C := hC n G' hfreeG' hvcG' hdegG'
  exact not_colorable_shiftJoinTuranGraph hN ((colorable_congr iso).mpr hcolG')

/-- Lower bound `((s : ℝ) - 3) / ((s : ℝ) - 2) ≤ (⊤ : SimpleGraph (Fin s)).vcChromaticThreshold`
for every `s ≥ 3`. -/
theorem vcChromaticThreshold_top_fin_ge {s : ℕ} (hs : 3 ≤ s) :
    ((s : ℝ) - 3) / ((s : ℝ) - 2) ≤ (⊤ : SimpleGraph (Fin s)).vcChromaticThreshold := by
  rcases eq_or_lt_of_le hs with rfl | hs4
  · simpa using vcChromaticThreshold_nonneg (⊤ : SimpleGraph (Fin 3))
  · refine le_csInf (nonempty_vcChromaticAdmissibleSet _) fun α ⟨_, hα⟩ ↦ ?_
    by_contra hlt
    push Not at hlt
    exact not_isVCChromaticAdmissible_top_fin_of_lt hs4 hlt hα

/-- **Exact VC-bounded chromatic threshold of cliques** (Łuczak–Thomassé; Kwon–Lin–Sales–Schacht–
Wang–Xing; Liu–Sales–Schacht–Xing): for every `s ≥ 3`,
`(⊤ : SimpleGraph (Fin s)).vcChromaticThreshold = (s - 3) / (s - 2)`. -/
theorem vcChromaticThreshold_top_fin {s : ℕ} (hs : 3 ≤ s) :
    (⊤ : SimpleGraph (Fin s)).vcChromaticThreshold =
      ((s : ℝ) - 3) / ((s : ℝ) - 2) :=
  le_antisymm (vcChromaticThreshold_top_fin_le hs) (vcChromaticThreshold_top_fin_ge hs)

/-- Exact VC-bounded chromatic threshold of `K_3` (Łuczak–Thomassé):
`(⊤ : SimpleGraph (Fin 3)).vcChromaticThreshold = 0`. -/
@[simp]
theorem vcChromaticThreshold_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).vcChromaticThreshold = 0 := by
  rw [vcChromaticThreshold_top_fin (by decide)]
  norm_num

end ShiftTuranJoin

end SimpleGraph
