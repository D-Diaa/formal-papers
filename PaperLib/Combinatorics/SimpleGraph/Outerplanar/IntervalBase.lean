module

public import PaperLib.Combinatorics.SimpleGraph.Outerplanar.Hamiltonian
public import PaperLib.Combinatorics.SimpleGraph.ProperConflictFree

/-!
# Boundary-Constrained Interval List Extensions and Small Chordless Base Cases

Defines boundary-constrained proper conflict-free interval list extensions
(`SimpleGraph.IsIntervalExtensionColoring` and `SimpleGraph.AdmitsIntervalExtension`) on `Fin m`,
establishes root-edge invariance, reversal (`Fin.revPerm`) symmetry, and the exact sequential
characterization on chordless non-crossing intervals, and proves all $m = 3$, chordless $m = 4$,
and chordless $m = 5$ base cases and symmetry lemmas.

## Main declarations

- **Interval list-extension predicates and symmetry**:
  `SimpleGraph.admitsUniqueColorAt_iff_existsUnique`,
  `SimpleGraph.ncard_neighborSet_eq_degree`,
  `SimpleGraph.IsIntervalExtensionColoring`, `SimpleGraph.isIntervalExtensionColoring_def`,
  `SimpleGraph.isIntervalExtensionColoring_iff`,
  `SimpleGraph.AdmitsIntervalExtension`, `SimpleGraph.admitsIntervalExtension_def`,
  `SimpleGraph.admitsIntervalExtension_iff`, `SimpleGraph.AdmitsIntervalExtension.mono_list`,
  `SimpleGraph.admitsIntervalExtension_congr_nonroot`,
  `SimpleGraph.AdmitsIntervalExtension.comap_revPerm`,
  `SimpleGraph.admitsIntervalExtension_comap_revPerm_iff`.
- **Chordless interval characterization and small base cases ($m \in \{3, 4, 5\}$)**:
  `SimpleGraph.IsNoncrossingInterval.admitsIntervalExtension_iff_of_isChordlessInterval`,
  `SimpleGraph.IsNoncrossingInterval.admitsIntervalExtension_three_right_anchor`,
  `SimpleGraph.IsNoncrossingInterval.admitsIntervalExtension_three_general_sharp`,
  `SimpleGraph.IsNoncrossingInterval.admitsIntervalExtension_four_chordless_equal`,
  `SimpleGraph.IsNoncrossingInterval.admitsIntervalExtension_four_chordless_right_anchor`,
  `SimpleGraph.IsNoncrossingInterval.admitsIntervalExtension_four_chordless_general`,
  `SimpleGraph.IsNoncrossingInterval.admitsIntervalExtension_five_chordless_equal`,
  `SimpleGraph.IsNoncrossingInterval.admitsIntervalExtension_five_chordless_general`,
  `SimpleGraph.IsNoncrossingInterval.admitsIntervalExtension_five_chordless_swap`,
  `SimpleGraph.IsNoncrossingInterval.admitsIntervalExtension_five_chordless_coupled_or_const`,
  `SimpleGraph.IsNoncrossingInterval.admitsIntervalExtension_five_chordless_of_const_four`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Decidability-Free Bridges and Boundary-Constrained Interval List Extensions -/

section IntervalExtensionDefs

variable {V C : Type*}

/-- Instance-free existential-uniqueness characterization of `SimpleGraph.AdmitsUniqueColorAt`. -/
theorem admitsUniqueColorAt_iff_existsUnique [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableEq C] {c : V → C} {v : V} :
    G.AdmitsUniqueColorAt c v ↔
      ((∃ u : V, G.Adj v u) → ∃ α : C, ∃! u : V, G.Adj v u ∧ c u = α) := by
  rw [admitsUniqueColorAt_iff]
  have hdeg : 0 < G.degree v ↔ ∃ u : V, G.Adj v u := by
    rw [← G.card_neighborFinset_eq_degree v, Finset.card_pos]
    exact ⟨fun ⟨u, hu⟩ ↦ ⟨u, (G.mem_neighborFinset v u).mp hu⟩,
      fun ⟨u, hu⟩ ↦ ⟨u, (G.mem_neighborFinset v u).mpr hu⟩⟩
  rw [hdeg]
  exact imp_congr_right fun _ ↦ exists_congr fun _ ↦ hasUniqueColorAt_iff_existsUnique

/-- On a finite vertex type, `(G.neighborSet v).ncard` equals `G.degree v`. -/
theorem ncard_neighborSet_eq_degree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (G.neighborSet v).ncard = G.degree v := by
  rw [← G.card_neighborFinset_eq_degree v, ← Set.ncard_coe_finset]
  exact congrArg Set.ncard (G.coe_neighborFinset v).symm

/-- A coloring `c : Fin m → C` is an `(a, b, ξ, η)`-*interval extension coloring* of `H` for `L`
(`SimpleGraph.IsIntervalExtensionColoring`) if $m \ge 3$, $c(0) = a$, $c(m - 1) = b$, interior
vertices $1 \le p \le m - 2$ satisfy $c(p) \in L(p)$ and admit unique neighbor colors in $H$,
every non-root edge $\{x, y\} \ne \{0, m - 1\}$ of $H$ is properly colored, interior neighbors of
$0$ avoid $\xi$, and interior neighbors of $m - 1$ avoid $\eta$. -/
def IsIntervalExtensionColoring {m : ℕ} (H : SimpleGraph (Fin m)) (L : Fin m → Finset C)
    (a b ξ η : C) (c : Fin m → C) : Prop :=
  let _ : DecidableRel H.Adj := Classical.decRel H.Adj
  let _ : DecidableEq C := Classical.decEq C
  3 ≤ m ∧
    (∀ p : Fin m, p.val = 0 → c p = a) ∧
    (∀ p : Fin m, p.val + 1 = m → c p = b) ∧
    (∀ p : Fin m, 0 < p.val → p.val + 1 < m → c p ∈ L p) ∧
    (∀ x y : Fin m, H.Adj x y →
      ¬ (x.val = 0 ∧ y.val + 1 = m) → ¬ (y.val = 0 ∧ x.val + 1 = m) → c x ≠ c y) ∧
    (∀ p : Fin m, 0 < p.val → p.val + 1 < m → H.AdmitsUniqueColorAt c p) ∧
    (∀ z p : Fin m, z.val = 0 → 0 < p.val → p.val + 1 < m → H.Adj z p → c p ≠ ξ) ∧
    (∀ z p : Fin m, z.val + 1 = m → 0 < p.val → p.val + 1 < m → H.Adj z p → c p ≠ η)

/-- Definitional expansion of `SimpleGraph.IsIntervalExtensionColoring`. -/
lemma isIntervalExtensionColoring_def {m : ℕ} (H : SimpleGraph (Fin m)) (L : Fin m → Finset C)
    (a b ξ η : C) (c : Fin m → C) :
    H.IsIntervalExtensionColoring L a b ξ η c =
      (let _ : DecidableRel H.Adj := Classical.decRel H.Adj
        let _ : DecidableEq C := Classical.decEq C
        3 ≤ m ∧
          (∀ p : Fin m, p.val = 0 → c p = a) ∧
          (∀ p : Fin m, p.val + 1 = m → c p = b) ∧
          (∀ p : Fin m, 0 < p.val → p.val + 1 < m → c p ∈ L p) ∧
          (∀ x y : Fin m, H.Adj x y →
            ¬ (x.val = 0 ∧ y.val + 1 = m) → ¬ (y.val = 0 ∧ x.val + 1 = m) → c x ≠ c y) ∧
          (∀ p : Fin m, 0 < p.val → p.val + 1 < m → H.AdmitsUniqueColorAt c p) ∧
          (∀ z p : Fin m, z.val = 0 → 0 < p.val → p.val + 1 < m → H.Adj z p → c p ≠ ξ) ∧
          (∀ z p : Fin m, z.val + 1 = m → 0 < p.val → p.val + 1 < m → H.Adj z p → c p ≠ η)) := rfl

/-- Unfolding characterization of `SimpleGraph.IsIntervalExtensionColoring`. -/
@[simp, grind =]
lemma isIntervalExtensionColoring_iff {m : ℕ} {H : SimpleGraph (Fin m)} {L : Fin m → Finset C}
    {a b ξ η : C} {c : Fin m → C} :
    H.IsIntervalExtensionColoring L a b ξ η c ↔
      (let _ : DecidableRel H.Adj := Classical.decRel H.Adj
        let _ : DecidableEq C := Classical.decEq C
        3 ≤ m ∧
          (∀ p : Fin m, p.val = 0 → c p = a) ∧
          (∀ p : Fin m, p.val + 1 = m → c p = b) ∧
          (∀ p : Fin m, 0 < p.val → p.val + 1 < m → c p ∈ L p) ∧
          (∀ x y : Fin m, H.Adj x y →
            ¬ (x.val = 0 ∧ y.val + 1 = m) → ¬ (y.val = 0 ∧ x.val + 1 = m) → c x ≠ c y) ∧
          (∀ p : Fin m, 0 < p.val → p.val + 1 < m → H.AdmitsUniqueColorAt c p) ∧
          (∀ z p : Fin m, z.val = 0 → 0 < p.val → p.val + 1 < m → H.Adj z p → c p ≠ ξ) ∧
          (∀ z p : Fin m, z.val + 1 = m → 0 < p.val → p.val + 1 < m → H.Adj z p → c p ≠ η)) :=
  Iff.rfl

/-- Instance-free characterization of `SimpleGraph.IsIntervalExtensionColoring` via `∃!`. -/
theorem isIntervalExtensionColoring_iff_existsUnique {m : ℕ} {H : SimpleGraph (Fin m)}
    {L : Fin m → Finset C} {a b ξ η : C} {c : Fin m → C} :
    H.IsIntervalExtensionColoring L a b ξ η c ↔
      3 ≤ m ∧
        (∀ p : Fin m, p.val = 0 → c p = a) ∧
        (∀ p : Fin m, p.val + 1 = m → c p = b) ∧
        (∀ p : Fin m, 0 < p.val → p.val + 1 < m → c p ∈ L p) ∧
        (∀ x y : Fin m, H.Adj x y →
          ¬ (x.val = 0 ∧ y.val + 1 = m) → ¬ (y.val = 0 ∧ x.val + 1 = m) → c x ≠ c y) ∧
        (∀ p : Fin m, 0 < p.val → p.val + 1 < m →
          (∃ u : Fin m, H.Adj p u) → ∃ α : C, ∃! u : Fin m, H.Adj p u ∧ c u = α) ∧
        (∀ z p : Fin m, z.val = 0 → 0 < p.val → p.val + 1 < m → H.Adj z p → c p ≠ ξ) ∧
        (∀ z p : Fin m, z.val + 1 = m → 0 < p.val → p.val + 1 < m → H.Adj z p → c p ≠ η) := by
  let _ : DecidableRel H.Adj := Classical.decRel H.Adj
  let _ : DecidableEq C := Classical.decEq C
  rw [isIntervalExtensionColoring_iff]
  simp only [admitsUniqueColorAt_iff_existsUnique]

/-- A simple graph `H` on `Fin m` *admits an `(a, b, ξ, η)`-interval extension* for `L`
(`SimpleGraph.AdmitsIntervalExtension`) if there exists `c : Fin m → C` satisfying
`H.IsIntervalExtensionColoring L a b ξ η c`. -/
def AdmitsIntervalExtension {m : ℕ} (H : SimpleGraph (Fin m)) (L : Fin m → Finset C)
    (a b ξ η : C) : Prop :=
  ∃ c : Fin m → C, H.IsIntervalExtensionColoring L a b ξ η c

/-- Definitional expansion of `SimpleGraph.AdmitsIntervalExtension`. -/
lemma admitsIntervalExtension_def {m : ℕ} (H : SimpleGraph (Fin m)) (L : Fin m → Finset C)
    (a b ξ η : C) :
    H.AdmitsIntervalExtension L a b ξ η =
      ∃ c : Fin m → C, H.IsIntervalExtensionColoring L a b ξ η c := rfl

/-- Unfolding characterization of `SimpleGraph.AdmitsIntervalExtension`. -/
@[simp, grind =]
lemma admitsIntervalExtension_iff {m : ℕ} {H : SimpleGraph (Fin m)} {L : Fin m → Finset C}
    {a b ξ η : C} :
    H.AdmitsIntervalExtension L a b ξ η ↔
      ∃ c : Fin m → C, H.IsIntervalExtensionColoring L a b ξ η c := Iff.rfl

/-- Lower bound $m \ge 3$ from `SimpleGraph.AdmitsIntervalExtension`. -/
theorem AdmitsIntervalExtension.three_le {m : ℕ} {H : SimpleGraph (Fin m)} {L : Fin m → Finset C}
    {a b ξ η : C} (h : H.AdmitsIntervalExtension L a b ξ η) : 3 ≤ m := by
  rcases h with ⟨_, hc⟩
  exact (isIntervalExtensionColoring_iff_existsUnique.mp hc).1

/-- Monotonicity of `SimpleGraph.AdmitsIntervalExtension` in the interior color lists. -/
theorem AdmitsIntervalExtension.mono_list {m : ℕ} {H : SimpleGraph (Fin m)}
    {L₁ L₂ : Fin m → Finset C} {a b ξ η : C} (h : H.AdmitsIntervalExtension L₁ a b ξ η)
    (hsub : ∀ p : Fin m, 0 < p.val → p.val + 1 < m → L₁ p ⊆ L₂ p) :
    H.AdmitsIntervalExtension L₂ a b ξ η := by
  rcases h with ⟨c, hc⟩
  rw [isIntervalExtensionColoring_iff_existsUnique] at hc
  rcases hc with ⟨hm, h0, hm1, hL, hprop, huniq, hξ, hη⟩
  exact ⟨c, isIntervalExtensionColoring_iff_existsUnique.mpr
    ⟨hm, h0, hm1, fun p hp0 hpm ↦ hsub p hp0 hpm (hL p hp0 hpm), hprop, huniq, hξ, hη⟩⟩

/-- `SimpleGraph.AdmitsIntervalExtension` depends only on non-root edges
$\{x, y\} \ne \{0, m - 1\}$. -/
theorem admitsIntervalExtension_congr_nonroot {m : ℕ} {H₁ H₂ : SimpleGraph (Fin m)}
    (heq : ∀ x y : Fin m, ¬ (x.val = 0 ∧ y.val + 1 = m) → ¬ (y.val = 0 ∧ x.val + 1 = m) →
      (H₁.Adj x y ↔ H₂.Adj x y))
    {L : Fin m → Finset C} {a b ξ η : C} :
    H₁.AdmitsIntervalExtension L a b ξ η ↔ H₂.AdmitsIntervalExtension L a b ξ η := by
  have imp : ∀ {G₁ G₂ : SimpleGraph (Fin m)},
      (∀ x y : Fin m, ¬ (x.val = 0 ∧ y.val + 1 = m) → ¬ (y.val = 0 ∧ x.val + 1 = m) →
        (G₁.Adj x y ↔ G₂.Adj x y)) →
      G₁.AdmitsIntervalExtension L a b ξ η → G₂.AdmitsIntervalExtension L a b ξ η := by
    intro G₁ G₂ hG ⟨c, hc⟩
    rw [isIntervalExtensionColoring_iff_existsUnique] at hc
    rcases hc with ⟨hm, h0, hm1, hL, hprop, huniq, hξ, hη⟩
    have hadj_int : ∀ p u : Fin m, 0 < p.val → p.val + 1 < m → (G₁.Adj p u ↔ G₂.Adj p u) :=
      fun p u hp0 hpm ↦ hG p u (by omega) (by omega)
    refine ⟨c, isIntervalExtensionColoring_iff_existsUnique.mpr
      ⟨hm, h0, hm1, hL,
        fun x y hxy hn1 hn2 ↦ hprop x y ((hG x y hn1 hn2).mpr hxy) hn1 hn2,
        fun p hp0 hpm ⟨u, hpu⟩ ↦ ?_,
        fun z p hz0 hp0 hpm hzp ↦ hξ z p hz0 hp0 hpm ((hadj_int p z hp0 hpm).mpr hzp.symm).symm,
        fun z p hzm hp0 hpm hzp ↦ hη z p hzm hp0 hpm ((hadj_int p z hp0 hpm).mpr hzp.symm).symm⟩⟩
    obtain ⟨α, w, ⟨hpw, hcw⟩, hw_uniq⟩ := huniq p hp0 hpm ⟨u, (hadj_int p u hp0 hpm).mpr hpu⟩
    exact ⟨α, w, ⟨(hadj_int p w hp0 hpm).mp hpw, hcw⟩,
      fun y ⟨hpy, hcy⟩ ↦ hw_uniq y ⟨(hadj_int p y hp0 hpm).mpr hpy, hcy⟩⟩
  exact ⟨imp heq, imp fun x y hn1 hn2 ↦ (heq x y hn1 hn2).symm⟩

/-- Reversal `Fin.revPerm` maps an `(a, b, ξ, η)`-interval extension coloring `c` of `H` to a
`(b, a, η, ξ)`-interval extension coloring `c ∘ Fin.revPerm` on
`H.comap Fin.revPerm.toEmbedding`. -/
theorem IsIntervalExtensionColoring.comap_revPerm {m : ℕ} {H : SimpleGraph (Fin m)}
    {L : Fin m → Finset C} {a b ξ η : C} {c : Fin m → C}
    (hc : H.IsIntervalExtensionColoring L a b ξ η c) :
    (H.comap Fin.revPerm.toEmbedding).IsIntervalExtensionColoring
      (L ∘ Fin.revPerm) b a η ξ (c ∘ Fin.revPerm) := by
  rw [isIntervalExtensionColoring_iff_existsUnique] at hc ⊢
  rcases hc with ⟨hm, h0, hm1, hL, hprop, huniq, hξ, hη⟩
  refine ⟨hm, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp0
    exact hm1 p.rev (by simp [Fin.val_rev]; omega)
  · intro p hpm
    exact h0 p.rev (by simp [Fin.val_rev]; omega)
  · intro p hp0 hpm
    exact hL p.rev (by simp [Fin.val_rev]; omega) (by simp [Fin.val_rev]; omega)
  · intro x y hxy hn1 hn2
    exact hprop x.rev y.rev hxy
      (by simp only [Fin.val_rev]; omega) (by simp only [Fin.val_rev]; omega)
  · intro p hp0 hpm ⟨u, hpu⟩
    obtain ⟨α, w, ⟨hpw, hcw⟩, hw_uniq⟩ := huniq p.rev
      (by simp [Fin.val_rev]; omega) (by simp [Fin.val_rev]; omega) ⟨u.rev, hpu⟩
    refine ⟨α, w.rev, ⟨?_, ?_⟩, fun y ⟨hpy, hcy⟩ ↦ ?_⟩
    · change H.Adj p.rev w.rev.rev; simpa using hpw
    · simpa using hcw
    · have hy : y.rev = w := hw_uniq y.rev ⟨hpy, hcy⟩
      simpa using congrArg Fin.rev hy
  · intro z p hz0 hp0 hpm hzp
    exact hη z.rev p.rev (by simp [Fin.val_rev]; omega)
      (by simp [Fin.val_rev]; omega) (by simp [Fin.val_rev]; omega) hzp
  · intro z p hzm hp0 hpm hzp
    exact hξ z.rev p.rev (by simp [Fin.val_rev]; omega)
      (by simp [Fin.val_rev]; omega) (by simp [Fin.val_rev]; omega) hzp

/-- Reversal `Fin.revPerm` transfers `(a, b, ξ, η)`-interval extensions to `(b, a, η, ξ)`-interval
extensions. -/
theorem AdmitsIntervalExtension.comap_revPerm {m : ℕ} {H : SimpleGraph (Fin m)}
    {L : Fin m → Finset C} {a b ξ η : C} (h : H.AdmitsIntervalExtension L a b ξ η) :
    (H.comap Fin.revPerm.toEmbedding).AdmitsIntervalExtension (L ∘ Fin.revPerm) b a η ξ :=
  let ⟨c, hc⟩ := h; ⟨c ∘ Fin.revPerm, hc.comap_revPerm⟩

/-- Equivalence form of `Fin.revPerm` reversal for `SimpleGraph.AdmitsIntervalExtension`. -/
theorem admitsIntervalExtension_comap_revPerm_iff {m : ℕ} (H : SimpleGraph (Fin m))
    (L : Fin m → Finset C) (a b ξ η : C) :
    (H.comap Fin.revPerm.toEmbedding).AdmitsIntervalExtension (L ∘ Fin.revPerm) b a η ξ ↔
      H.AdmitsIntervalExtension L a b ξ η := by
  refine ⟨fun h ↦ ?_, AdmitsIntervalExtension.comap_revPerm⟩
  have hrev := h.comap_revPerm
  have hH : (H.comap Fin.revPerm.toEmbedding).comap Fin.revPerm.toEmbedding = H := by
    ext u v; simp [Fin.revPerm]
  have hL : (L ∘ Fin.revPerm) ∘ Fin.revPerm = L := by
    funext u; simp [Fin.revPerm]
  rwa [hH, hL] at hrev

/-- Reversal `Fin.revPerm` preserves vertex neighborhood cardinalities. -/
theorem ncard_neighborSet_comap_revPerm {m : ℕ} (H : SimpleGraph (Fin m)) (p : Fin m) :
    ((H.comap Fin.revPerm.toEmbedding).neighborSet p).ncard = (H.neighborSet p.rev).ncard := by
  have himg : Fin.revPerm '' ((H.comap Fin.revPerm.toEmbedding).neighborSet p) =
      H.neighborSet p.rev := by
    ext u
    simp only [Set.mem_image, mem_neighborSet, comap_adj, Equiv.coe_toEmbedding]
    refine ⟨fun ⟨w, hw, hwu⟩ ↦ hwu ▸ hw, fun hu ↦ ⟨u.rev, ?_, by simp [Fin.revPerm]⟩⟩
    simpa [Fin.revPerm] using hu
  rw [← himg, Set.ncard_image_of_injective _ Fin.revPerm.injective]

end IntervalExtensionDefs

/-! ### 2. Chordless Interval Characterization and Small Base Cases ($m \in \{3, 4, 5\}$) -/

section ChordlessBaseCases

variable {C : Type*}

/-- In a chordless non-crossing interval graph on `Fin m`, non-root edges are precisely the
consecutive pairs $\{i, i + 1\}$. -/
theorem IsNoncrossingInterval.adj_iff_of_isChordlessInterval {m : ℕ} {H : SimpleGraph (Fin m)}
    (hH : H.IsNoncrossingInterval) (hch : H.IsChordlessInterval) {x y : Fin m}
    (hn1 : ¬ (x.val = 0 ∧ y.val + 1 = m)) (hn2 : ¬ (y.val = 0 ∧ x.val + 1 = m)) :
    H.Adj x y ↔ x.val + 1 = y.val ∨ y.val + 1 = x.val := by
  refine ⟨fun hadj ↦ ?_, fun hconsec ↦ ?_⟩
  · rcases lt_trichotomy x y with hxy | rfl | hyx
    · rw [Fin.lt_def] at hxy
      by_cases h1 : x.val + 1 = y.val
      · exact Or.inl h1
      · exact False.elim (hch x y (by omega) hn1 hadj)
    · exact False.elim (hadj.ne rfl)
    · rw [Fin.lt_def] at hyx
      by_cases h1 : y.val + 1 = x.val
      · exact Or.inr h1
      · exact False.elim (hch y x (by omega) hn2 hadj.symm)
  · rcases hconsec with h1 | h1
    · have hy : y = ⟨x.val + 1, by omega⟩ := Fin.ext h1.symm
      rw [hy]
      exact hH.adj_succ x (by omega)
    · have hx : x = ⟨y.val + 1, by omega⟩ := Fin.ext h1.symm
      rw [hx]
      exact (hH.adj_succ y (by omega)).symm

/-- Every interior vertex $1 \le p \le m - 2$ of a chordless non-crossing interval graph has
exactly $2$ neighbors (`p - 1` and `p + 1`). -/
theorem IsNoncrossingInterval.ncard_neighborSet_interior_of_isChordlessInterval {m : ℕ}
    {H : SimpleGraph (Fin m)} (hH : H.IsNoncrossingInterval) (hch : H.IsChordlessInterval)
    {p : Fin m} (hp0 : 0 < p.val) (hpm : p.val + 1 < m) :
    (H.neighborSet p).ncard = 2 := by
  have hset : H.neighborSet p = {⟨p.val - 1, by omega⟩, ⟨p.val + 1, hpm⟩} := by
    ext u
    rw [mem_neighborSet, hH.adj_iff_of_isChordlessInterval hch (by omega) (by omega),
      Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff, Fin.ext_iff]
    dsimp
    omega
  rw [hset, Set.ncard_pair]
  intro heq
  have hval := congrArg Fin.val heq
  dsimp at hval
  omega

/-- **Sequential characterization on chordless intervals**: for $m \ge 3$ and a chordless
non-crossing interval graph `H` on `Fin m`, `H.AdmitsIntervalExtension L a b ξ η` holds if and only
if there exists `c : Fin m → C` fixing `0 ↦ a` and `m - 1 ↦ b`, choosing interior colors from `L`,
distinguishing colors at distance $1$ and $2$, and avoiding `ξ` at `1` and `η` at `m - 2`. -/
theorem IsNoncrossingInterval.admitsIntervalExtension_iff_of_isChordlessInterval {m : ℕ}
    {H : SimpleGraph (Fin m)} (hm : 3 ≤ m) (hH : H.IsNoncrossingInterval)
    (hch : H.IsChordlessInterval) (L : Fin m → Finset C) (a b ξ η : C) :
    H.AdmitsIntervalExtension L a b ξ η ↔
      ∃ c : Fin m → C,
        c ⟨0, by omega⟩ = a ∧
        c ⟨m - 1, by omega⟩ = b ∧
        (∀ p : Fin m, 0 < p.val → p.val + 1 < m → c p ∈ L p) ∧
        (∀ i : ℕ, (hi : i + 1 < m) → c ⟨i, by omega⟩ ≠ c ⟨i + 1, hi⟩) ∧
        (∀ i : ℕ, (hi : i + 2 < m) → c ⟨i, by omega⟩ ≠ c ⟨i + 2, hi⟩) ∧
        c ⟨1, by omega⟩ ≠ ξ ∧
        c ⟨m - 2, by omega⟩ ≠ η := by
  rw [admitsIntervalExtension_iff]
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun ⟨c, hc0, hcm, hcL, hd1, hd2, hc1, hcm2⟩ ↦ ?_⟩
  · rw [isIntervalExtensionColoring_iff_existsUnique] at hc
    rcases hc with ⟨_, h0, hm1, hL, hprop, huniq, hξ, hη⟩
    refine ⟨c, h0 ⟨0, by omega⟩ rfl, hm1 ⟨m - 1, by omega⟩ (by simp; omega), hL,
      fun i hi ↦ hprop ⟨i, by omega⟩ ⟨i + 1, hi⟩ (hH.adj_succ ⟨i, by omega⟩ hi)
        (by simp; omega) (by simp),
      fun i hi ↦ ?_,
      hξ ⟨0, by omega⟩ ⟨1, by omega⟩ rfl (by simp) (by simp; omega)
        (hH.adj_succ ⟨0, by omega⟩ (by simp; omega)),
      hη ⟨m - 1, by omega⟩ ⟨m - 2, by omega⟩ (by simp; omega) (by simp; omega) (by simp; omega)
        (by
          have hstep := hH.adj_succ ⟨m - 2, by omega⟩ (by simp; omega)
          have heq : (⟨(⟨m - 2, by omega⟩ : Fin m).val + 1, by simp; omega⟩ : Fin m) =
              ⟨m - 1, by omega⟩ := Fin.ext (by simp; omega)
          rw [heq] at hstep
          exact hstep.symm)⟩
    let p : Fin m := ⟨i + 1, by omega⟩
    have hadj_prev : H.Adj p ⟨i, by omega⟩ := (hH.adj_succ ⟨i, by omega⟩ (by simp; omega)).symm
    have hadj_next : H.Adj p ⟨i + 2, hi⟩ := hH.adj_succ p hi
    obtain ⟨α, w, ⟨hpw, hcw⟩, hw_uniq⟩ :=
      huniq p (by simp [p]) (by simp [p]; omega) ⟨⟨i, by omega⟩, hadj_prev⟩
    intro heq_col
    rcases (hH.adj_iff_of_isChordlessInterval hch (by simp [p]) (by simp [p]; omega)).mp
        hpw with h1 | h1
    · have hw_eq : w = ⟨i + 2, hi⟩ := Fin.ext (by simp [p] at h1 ⊢; omega)
      have hprev_eq := hw_uniq ⟨i, by omega⟩ ⟨hadj_prev, heq_col.trans (hw_eq ▸ hcw)⟩
      have hval := congrArg Fin.val (hprev_eq.trans hw_eq)
      simp at hval
    · have hw_eq : w = ⟨i, by omega⟩ := Fin.ext (by simp [p] at h1 ⊢; omega)
      have hnext_eq := hw_uniq ⟨i + 2, hi⟩ ⟨hadj_next, heq_col.symm.trans (hw_eq ▸ hcw)⟩
      have hval := congrArg Fin.val (hnext_eq.trans hw_eq)
      simp at hval
  · refine ⟨c, isIntervalExtensionColoring_iff_existsUnique.mpr ⟨hm, ?_, ?_, hcL, ?_, ?_, ?_, ?_⟩⟩
    · intro p hp0
      have hp : p = ⟨0, by omega⟩ := Fin.ext hp0
      rw [hp]; exact hc0
    · intro p hpm
      have hp : p = ⟨m - 1, by omega⟩ := Fin.ext (by simp; omega)
      rw [hp]; exact hcm
    · intro x y hxy hn1 hn2
      rcases (hH.adj_iff_of_isChordlessInterval hch hn1 hn2).mp hxy with h1 | h1
      · have hx : x = ⟨x.val, x.isLt⟩ := rfl
        have hy : y = ⟨x.val + 1, by omega⟩ := Fin.ext h1.symm
        simpa [← hx, ← hy] using hd1 x.val (by omega)
      · have hy : y = ⟨y.val, y.isLt⟩ := rfl
        have hx : x = ⟨y.val + 1, by omega⟩ := Fin.ext h1.symm
        exact Ne.symm (by simpa [← hx, ← hy] using hd1 y.val (by omega))
    · intro p hp0 hpm _
      let u : Fin m := ⟨p.val - 1, by omega⟩
      have hpu : H.Adj p u := by
        have hstep := hH.adj_succ u (by simp [u]; omega)
        have heq : (⟨u.val + 1, by simp [u]; omega⟩ : Fin m) = p := Fin.ext (by simp [u]; omega)
        rw [heq] at hstep
        exact hstep.symm
      refine ⟨c u, u, ⟨hpu, rfl⟩, fun w ⟨hpw, hcw⟩ ↦ ?_⟩
      rcases (hH.adj_iff_of_isChordlessInterval hch (by omega) (by omega)).mp hpw with h1 | h1
      · have hw : w = ⟨(p.val - 1) + 2, by omega⟩ := Fin.ext (by simp; omega)
        rw [hw] at hcw
        exact False.elim (hd2 (p.val - 1) (by omega) hcw.symm)
      · exact Fin.ext (by simp [u]; omega)
    · intro z p hz0 hp0 hpm hzp
      rcases (hH.adj_iff_of_isChordlessInterval hch (by omega) (by omega)).mp hzp with h1 | h1
      · have hp1 : p = ⟨1, by omega⟩ := Fin.ext (by simp; omega)
        rw [hp1]; exact hc1
      · omega
    · intro z p hzm hp0 hpm hzp
      rcases (hH.adj_iff_of_isChordlessInterval hch (by omega) (by omega)).mp hzp with h1 | h1
      · omega
      · have hp2 : p = ⟨m - 2, by omega⟩ := Fin.ext (by simp; omega)
        rw [hp2]; exact hcm2

/-- Every graph on `Fin 3` is vacuously chordless as an interval graph. -/
theorem isChordlessInterval_three (H : SimpleGraph (Fin 3)) : H.IsChordlessInterval := by
  intro i j hij hnot _
  have hi := i.isLt; have hj := j.isLt
  omega

/-- **Base case $m = 3$, Part (2) ($\eta = a$)**: every non-crossing interval graph on `Fin 3` with
$|L(1)| \ge 4$ admits an `(a, b, ξ, a)`-interval extension for every `b ≠ a`. -/
theorem IsNoncrossingInterval.admitsIntervalExtension_three_right_anchor
    {H : SimpleGraph (Fin 3)} (hH : H.IsNoncrossingInterval)
    {L : Fin 3 → Finset C} (hL : 4 ≤ (L 1).card)
    {a b ξ : C} (hba : b ≠ a) :
    H.AdmitsIntervalExtension L a b ξ a := by
  classical
  obtain ⟨x, hxL, hxnot⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ({a, b, ξ} : Finset C)) (t := L 1)
    (by have := Finset.card_le_three (a := a) (b := b) (c := ξ); omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxnot
  rw [hH.admitsIntervalExtension_iff_of_isChordlessInterval (by decide)
    (isChordlessInterval_three H)]
  refine ⟨![a, x, b], rfl, rfl, ?_, ?_, ?_, hxnot.2.2, hxnot.1⟩
  · intro p hp0 hpm
    have hp : p = 1 := Fin.ext (by omega)
    simpa [hp] using hxL
  · intro i hi
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · exact Ne.symm hxnot.1
    · exact hxnot.2.1
  · intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    exact hba.symm

/-- **Base case $m = 3$, Part (3) (sharp form)**: for any non-crossing interval graph `H` on
`Fin 3` with $|L(1)| \ge 4$ and any `a, ξ : C`, there exists `E : Finset C` with `E.card ≤ 2` such
that for every `η : C` there is `F : Finset C` with `F.card ≤ 1` (and `F = ∅` whenever `η ∉ E`)
such that `H.AdmitsIntervalExtension L a b ξ η` holds for all `b ≠ a` with `b ∉ F`. -/
theorem IsNoncrossingInterval.admitsIntervalExtension_three_general_sharp
    {H : SimpleGraph (Fin 3)} (hH : H.IsNoncrossingInterval)
    {L : Fin 3 → Finset C} (hL : 4 ≤ (L 1).card) (a ξ : C) :
    ∃ E : Finset C, E.card ≤ 2 ∧
      ∀ η : C, ∃ F : Finset C, F.card ≤ 1 ∧ (η ∉ E → F = ∅) ∧
        ∀ b : C, b ≠ a → b ∉ F → H.AdmitsIntervalExtension L a b ξ η := by
  classical
  let S : Finset C := L 1 \ {a, ξ}
  have hS_card : 2 ≤ S.card := by
    have hle := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_left (s₁ := L 1)
      (s₂ := ({a, ξ} : Finset C)))
    have h2 : (L 1 ∩ {a, ξ}).card ≤ 2 :=
      le_trans (Finset.card_le_card Finset.inter_subset_right) Finset.card_le_two
    have heq : L 1 \ (L 1 ∩ {a, ξ}) = S := by ext z; simp [S]
    rw [heq] at hle; omega
  have build : ∀ {b η x : C}, b ≠ a → x ∈ S → x ≠ b → x ≠ η →
      H.AdmitsIntervalExtension L a b ξ η := by
    intro b η x hba hxS hxb hxη
    obtain ⟨hxL, hx_ax⟩ := Finset.mem_sdiff.mp hxS
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx_ax
    rw [hH.admitsIntervalExtension_iff_of_isChordlessInterval (by decide)
      (isChordlessInterval_three H)]
    refine ⟨![a, x, b], rfl, rfl, ?_, ?_, ?_, hx_ax.2, hxη⟩
    · intro p hp0 hpm; have hp : p = 1 := Fin.ext (by omega); simpa [hp] using hxL
    · intro i hi; rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · exact Ne.symm hx_ax.1
      · exact hxb
    · intro i hi
      have hi0 : i = 0 := by omega
      subst hi0
      exact hba.symm
  by_cases hS3 : 3 ≤ S.card
  · refine ⟨∅, by simp, fun η ↦ ⟨∅, by simp, fun _ ↦ rfl, fun b hba _ ↦ ?_⟩⟩
    obtain ⟨x, hxS, hxnot⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := ({b, η} : Finset C)) (t := S)
      (by have := Finset.card_le_two (a := b) (b := η); omega)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxnot
    exact build hba hxS hxnot.1 hxnot.2
  · have hS2 : S.card = 2 := by omega
    refine ⟨S, by omega, fun η ↦ ?_⟩
    by_cases hηS : η ∈ S
    · obtain ⟨u, huS, huη⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (s := ({η} : Finset C)) (t := S) (by simp [hS2])
      have hu_ne_η : u ≠ η := Finset.notMem_singleton.mp huη
      refine ⟨{u}, (Finset.card_singleton u).le, fun hnot ↦ absurd hηS hnot,
        fun b hba hbF ↦ ?_⟩
      exact build hba huS (fun hux ↦ hbF (Finset.mem_singleton.mpr hux.symm)) hu_ne_η
    · refine ⟨∅, by simp, fun _ ↦ rfl, fun b hba _ ↦ ?_⟩
      obtain ⟨x, hxS, hxb⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (s := ({b} : Finset C)) (t := S) (by simp [hS2])
      exact build hba hxS (Finset.notMem_singleton.mp hxb) (fun hxη ↦ hηS (hxη ▸ hxS))

private lemma sdiff_card_ge_of_card_ge {α : Type*} [DecidableEq α] {L T : Finset α} {k t : ℕ}
    (hL : k ≤ L.card) (hT : T.card ≤ t) : k - t ≤ (L \ T).card := by
  have hle := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_left (s₁ := L) (s₂ := T))
  have hinter : (L ∩ T).card ≤ t := le_trans (Finset.card_le_card Finset.inter_subset_right) hT
  have heq : L \ (L ∩ T) = L \ T := by ext z; simp
  rw [heq] at hle
  omega

private lemma build_four_chordless {H : SimpleGraph (Fin 4)}
    (hH : H.IsNoncrossingInterval) (hch : H.IsChordlessInterval)
    {L : Fin 4 → Finset C} {a b ξ η x₁ x₂ : C}
    (hx₁L : x₁ ∈ L 1) (hx₂L : x₂ ∈ L 2)
    (hx₁a : x₁ ≠ a) (hx₁ξ : x₁ ≠ ξ) (hx₁b : x₁ ≠ b)
    (hx₂x₁ : x₂ ≠ x₁) (hx₂a : x₂ ≠ a) (hx₂b : x₂ ≠ b) (hx₂η : x₂ ≠ η) :
    H.AdmitsIntervalExtension L a b ξ η := by
  rw [hH.admitsIntervalExtension_iff_of_isChordlessInterval (by decide) hch]
  refine ⟨![a, x₁, x₂, b], rfl, rfl, ?_, ?_, ?_, hx₁ξ, hx₂η⟩
  · intro p hp0 hpm
    rcases (by omega : p.val = 1 ∨ p.val = 2) with hp | hp
    · have hp1 : p = 1 := Fin.ext hp; simpa [hp1] using hx₁L
    · have hp2 : p = 2 := Fin.ext hp; simpa [hp2] using hx₂L
  · intro i hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · exact hx₁a.symm
    · exact hx₂x₁.symm
    · exact hx₂b
  · intro i hi
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · exact hx₂a.symm
    · exact hx₁b

/-- **Base case chordless $m = 4$, Part (1) ($b = a$)**: every chordless non-crossing interval graph
on `Fin 4` with $|L(1)|, |L(2)| \ge 4$ admits an `(a, a, ξ, η)`-interval extension. -/
theorem IsNoncrossingInterval.admitsIntervalExtension_four_chordless_equal
    {H : SimpleGraph (Fin 4)} (hH : H.IsNoncrossingInterval) (hch : H.IsChordlessInterval)
    {L : Fin 4 → Finset C} (hL1 : 4 ≤ (L 1).card) (hL2 : 4 ≤ (L 2).card)
    (a ξ η : C) :
    H.AdmitsIntervalExtension L a a ξ η := by
  classical
  obtain ⟨x₁, hx₁L, hx₁not⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ({a, ξ} : Finset C)) (t := L 1) (by have := Finset.card_le_two (a := a) (b := ξ); omega)
  obtain ⟨x₂, hx₂L, hx₂not⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ({x₁, a, η} : Finset C)) (t := L 2)
    (by have := Finset.card_le_three (a := x₁) (b := a) (c := η); omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx₁not hx₂not
  exact build_four_chordless hH hch hx₁L hx₂L hx₁not.1 hx₁not.2 hx₁not.1
    hx₂not.1 hx₂not.2.1 hx₂not.2.1 hx₂not.2.2

/-- **Base case chordless $m = 4$, Part (2) ($\eta = a$)**: every chordless non-crossing interval
graph on `Fin 4` with $|L(1)|, |L(2)| \ge 4$ admits an `(a, b, ξ, a)`-interval extension for every
`a, b, ξ : C`. -/
theorem IsNoncrossingInterval.admitsIntervalExtension_four_chordless_right_anchor
    {H : SimpleGraph (Fin 4)} (hH : H.IsNoncrossingInterval) (hch : H.IsChordlessInterval)
    {L : Fin 4 → Finset C} (hL1 : 4 ≤ (L 1).card) (hL2 : 4 ≤ (L 2).card)
    (a b ξ : C) :
    H.AdmitsIntervalExtension L a b ξ a := by
  classical
  obtain ⟨x₁, hx₁L, hx₁not⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ({a, ξ, b} : Finset C)) (t := L 1)
    (by have := Finset.card_le_three (a := a) (b := ξ) (c := b); omega)
  obtain ⟨x₂, hx₂L, hx₂not⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ({x₁, a, b} : Finset C)) (t := L 2)
    (by have := Finset.card_le_three (a := x₁) (b := a) (c := b); omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx₁not hx₂not
  exact build_four_chordless hH hch hx₁L hx₂L hx₁not.1 hx₁not.2.1 hx₁not.2.2
    hx₂not.1 hx₂not.2.1 hx₂not.2.2 hx₂not.2.1

/-- **Base case chordless $m = 4$, Part (3) (sharp Empty-$T(\eta)$ form)**: for a chordless
non-crossing interval graph on `Fin 4` with $|L(1)|, |L(2)| \ge 4$ and fixed `a, ξ`, either for
every `η` there is `F` with `F.card ≤ 1`, OR there exist `η*` and `T` with `T.card ≤ 2` such that
`T` bounds the bad colors at `η*` and **zero** colors `b ≠ a` fail for any `η ≠ η*`. -/
theorem IsNoncrossingInterval.admitsIntervalExtension_four_chordless_general
    {H : SimpleGraph (Fin 4)} (hH : H.IsNoncrossingInterval) (hch : H.IsChordlessInterval)
    {L : Fin 4 → Finset C} (hL1 : 4 ≤ (L 1).card) (hL2 : 4 ≤ (L 2).card) (a ξ : C) :
    (∀ η : C, ∃ F : Finset C, F.card ≤ 1 ∧
      ∀ b : C, b ≠ a → b ∉ F → H.AdmitsIntervalExtension L a b ξ η) ∨
    (∃ η_star : C, ∃ T : Finset C, T.card ≤ 2 ∧
      (∀ b : C, b ≠ a → b ∉ T → H.AdmitsIntervalExtension L a b ξ η_star) ∧
      (∀ η : C, η ≠ η_star → ∀ b : C, b ≠ a → H.AdmitsIntervalExtension L a b ξ η)) := by
  classical
  let S : Finset C := L 1 \ {a, ξ}
  have hS_ge2 : 2 ≤ S.card := sdiff_card_ge_of_card_ge hL1 Finset.card_le_two
  have two_choices : ∀ {b η : C}, b ≠ a → 2 ≤ (S \ {b}).card →
      H.AdmitsIntervalExtension L a b ξ η := by
    intro b η _ hcard2
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (S \ {b}).card)
    obtain ⟨⟨huL, hu_ax⟩, hub⟩ :=
      (Finset.mem_sdiff.mp hu).imp_left Finset.mem_sdiff.mp
    obtain ⟨⟨hvL, hv_ax⟩, hvb⟩ :=
      (Finset.mem_sdiff.mp hv).imp_left Finset.mem_sdiff.mp
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu_ax hv_ax hub hvb
    by_cases hu_ok : ∃ x₂ ∈ L 2, x₂ ∉ ({u, a, b, η} : Finset C)
    · obtain ⟨x₂, hx₂L, hx₂not⟩ := hu_ok
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx₂not
      exact build_four_chordless hH hch huL hx₂L hu_ax.1 hu_ax.2 hub
        hx₂not.1 hx₂not.2.1 hx₂not.2.2.1 hx₂not.2.2.2
    · push Not at hu_ok
      have hv_ok : ∃ x₂ ∈ L 2, x₂ ∉ ({v, a, b, η} : Finset C) := by
        by_contra hv_not
        push Not at hv_not
        have hsub : L 2 ⊆ {a, b, η} := fun z hz ↦ by
          have hz1 := hu_ok z hz; have hz2 := hv_not z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2 ⊢
          rcases hz1 with rfl | hrest
          · rcases hz2 with hzv | hrest2
            · exact False.elim (huv hzv)
            · exact hrest2
          · exact hrest
        have hle3 : (L 2).card ≤ 3 :=
          le_trans (Finset.card_le_card hsub) Finset.card_le_three
        omega
      obtain ⟨x₂, hx₂L, hx₂not⟩ := hv_ok
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx₂not
      exact build_four_chordless hH hch hvL hx₂L hv_ax.1 hv_ax.2 hvb
        hx₂not.1 hx₂not.2.1 hx₂not.2.2.1 hx₂not.2.2.2
  by_cases hS3 : 3 ≤ S.card
  · exact Or.inl fun η ↦ ⟨∅, by simp, fun b hba _ ↦
      two_choices hba (sdiff_card_ge_of_card_ge hS3 (Finset.card_singleton b).le)⟩
  · have hS2 : S.card = 2 := by omega
    obtain ⟨u, v, huv, hS_eq⟩ := Finset.card_eq_two.mp hS2
    have huS : u ∈ S := hS_eq ▸ Finset.mem_insert_self u {v}
    have hvS : v ∈ S := hS_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
    obtain ⟨huL, hu_ax⟩ := Finset.mem_sdiff.mp huS
    obtain ⟨hvL, hv_ax⟩ := Finset.mem_sdiff.mp hvS
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu_ax hv_ax
    by_cases hrem : (L 2 \ {u, v, a}).card = 1
    · obtain ⟨η_star, hrem_eq⟩ := Finset.card_eq_one.mp hrem
      have hη_mem : η_star ∈ L 2 \ {u, v, a} := hrem_eq ▸ Finset.mem_singleton_self η_star
      obtain ⟨hηL2, hη_uva⟩ := Finset.mem_sdiff.mp hη_mem
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hη_uva
      refine Or.inr ⟨η_star, S, by omega, fun b hba hbS ↦ ?_, fun η hη_ne b hba ↦ ?_⟩
      · have hSb : S \ {b} = S := Finset.sdiff_eq_self_of_disjoint
          (Finset.disjoint_singleton_right.mpr hbS)
        exact two_choices hba (by rw [hSb]; omega)
      · by_cases hbS : b ∈ S
        · rw [hS_eq, Finset.mem_insert, Finset.mem_singleton] at hbS
          rcases hbS with rfl | rfl
          · exact build_four_chordless hH hch hvL hηL2 hv_ax.1 hv_ax.2 huv.symm
              hη_uva.2.1 hη_uva.2.2 hη_uva.1 hη_ne.symm
          · exact build_four_chordless hH hch huL hηL2 hu_ax.1 hu_ax.2 huv
              hη_uva.1 hη_uva.2.2 hη_uva.2.1 hη_ne.symm
        · have hSb : S \ {b} = S := Finset.sdiff_eq_self_of_disjoint
            (Finset.disjoint_singleton_right.mpr hbS)
          exact two_choices hba (by rw [hSb]; omega)
    · left
      intro η
      have hrem_ne1 : (L 2 \ {u, v, a}).card ≠ 1 := hrem
      have hrem_ge1 : 1 ≤ (L 2 \ {u, v, a}).card :=
        sdiff_card_ge_of_card_ge hL2 Finset.card_le_three
      have hrem_ge2 : 2 ≤ (L 2 \ {u, v, a}).card := by omega
      obtain ⟨x₂, hx₂_rem, hx₂_η⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (s := ({η} : Finset C)) (t := L 2 \ {u, v, a}) (by simp; omega)
      obtain ⟨hx₂L2, hx₂_uva⟩ := Finset.mem_sdiff.mp hx₂_rem
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx₂_uva hx₂_η
      refine ⟨∅, by simp, fun b hba _ ↦ ?_⟩
      by_cases hbS : b ∈ S
      · rw [hS_eq, Finset.mem_insert, Finset.mem_singleton] at hbS
        rcases hbS with rfl | rfl
        · exact build_four_chordless hH hch hvL hx₂L2 hv_ax.1 hv_ax.2 huv.symm
            hx₂_uva.2.1 hx₂_uva.2.2 hx₂_uva.1 hx₂_η
        · exact build_four_chordless hH hch huL hx₂L2 hu_ax.1 hu_ax.2 huv
            hx₂_uva.1 hx₂_uva.2.2 hx₂_uva.2.1 hx₂_η
      · have hSb : S \ {b} = S := Finset.sdiff_eq_self_of_disjoint
          (Finset.disjoint_singleton_right.mpr hbS)
        exact two_choices hba (by rw [hSb]; omega)

private lemma build_five_chordless {H : SimpleGraph (Fin 5)}
    (hH : H.IsNoncrossingInterval) (hch : H.IsChordlessInterval)
    {L : Fin 5 → Finset C} {a b ξ η x₁ x₂ x₃ : C}
    (hx₁L : x₁ ∈ L 1) (hx₂L : x₂ ∈ L 2) (hx₃L : x₃ ∈ L 3)
    (hx₁a : x₁ ≠ a) (hx₁ξ : x₁ ≠ ξ)
    (hx₂x₁ : x₂ ≠ x₁) (hx₂a : x₂ ≠ a)
    (hx₃x₂ : x₃ ≠ x₂) (hx₃x₁ : x₃ ≠ x₁) (hx₃b : x₃ ≠ b) (hx₃η : x₃ ≠ η)
    (hx₂b : x₂ ≠ b) :
    H.AdmitsIntervalExtension L a b ξ η := by
  rw [hH.admitsIntervalExtension_iff_of_isChordlessInterval (by decide) hch]
  refine ⟨![a, x₁, x₂, x₃, b], rfl, rfl, ?_, ?_, ?_, hx₁ξ, hx₃η⟩
  · intro p hp0 hpm
    rcases (by omega : p.val = 1 ∨ p.val = 2 ∨ p.val = 3) with hp | hp | hp
    · have hp1 : p = 1 := Fin.ext hp; simpa [hp1] using hx₁L
    · have hp2 : p = 2 := Fin.ext hp; simpa [hp2] using hx₂L
    · have hp3 : p = 3 := Fin.ext hp; simpa [hp3] using hx₃L
  · intro i hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
    · exact hx₁a.symm
    · exact hx₂x₁.symm
    · exact hx₃x₂.symm
    · exact hx₃b
  · intro i hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · exact hx₂a.symm
    · exact hx₃x₁.symm
    · exact hx₂b

/-- **Base case chordless $m = 5$, Part (1) ($b = a$)**: every chordless non-crossing interval graph
on `Fin 5` with $|L(1)|, |L(2)|, |L(3)| \ge 4$ admits an `(a, a, ξ, η)`-interval extension. -/
theorem IsNoncrossingInterval.admitsIntervalExtension_five_chordless_equal
    {H : SimpleGraph (Fin 5)} (hH : H.IsNoncrossingInterval) (hch : H.IsChordlessInterval)
    {L : Fin 5 → Finset C} (hL1 : 4 ≤ (L 1).card) (hL2 : 4 ≤ (L 2).card) (hL3 : 4 ≤ (L 3).card)
    (a ξ η : C) :
    H.AdmitsIntervalExtension L a a ξ η := by
  classical
  obtain ⟨x₁, hx₁L, hx₁not⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ({a, ξ} : Finset C)) (t := L 1) (by have := Finset.card_le_two (a := a) (b := ξ); omega)
  obtain ⟨x₃, hx₃L, hx₃not⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ({a, η, x₁} : Finset C)) (t := L 3)
    (by have := Finset.card_le_three (a := a) (b := η) (c := x₁); omega)
  obtain ⟨x₂, hx₂L, hx₂not⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ({x₁, x₃, a} : Finset C)) (t := L 2)
    (by have := Finset.card_le_three (a := x₁) (b := x₃) (c := a); omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx₁not hx₃not hx₂not
  exact build_five_chordless hH hch hx₁L hx₂L hx₃L hx₁not.1 hx₁not.2
    hx₂not.1 hx₂not.2.2 (Ne.symm hx₂not.2.1) hx₃not.2.2 hx₃not.1 hx₃not.2.1 hx₂not.2.2

/-- Structure of a failing `(a, b, ξ, η)`-extension on a chordless $m = 5$ interval: if $b \ne a$
and `H.AdmitsIntervalExtension L a b ξ η` fails, then `(L 1 \ {a, ξ}).card = 2`,
`L 2 \ {a, b} = L 1 \ {a, ξ}`, `(L 2).card = 4`, and `a, b ∈ L 2` with `b ∉ L 1 \ {a, ξ}`. -/
private lemma five_chordless_fail_spec [DecidableEq C]
    {H : SimpleGraph (Fin 5)} (hH : H.IsNoncrossingInterval) (hch : H.IsChordlessInterval)
    {L : Fin 5 → Finset C} (hL1 : 4 ≤ (L 1).card) (hL2 : 4 ≤ (L 2).card) (hL3 : 4 ≤ (L 3).card)
    {a b ξ η : C} (hba : b ≠ a) (hfail : ¬ H.AdmitsIntervalExtension L a b ξ η) :
    (L 1 \ {a, ξ}).card = 2 ∧ L 2 \ {a, b} = L 1 \ {a, ξ} ∧ (L 2).card = 4 ∧
      a ∈ L 2 ∧ b ∈ L 2 ∧ b ∉ L 1 \ {a, ξ} := by
  let S₁ : Finset C := L 1 \ {a, ξ}
  let S₂ : Finset C := L 2 \ {a, b}
  have hS₁_ge2 : 2 ≤ S₁.card := sdiff_card_ge_of_card_ge hL1 Finset.card_le_two
  have hS₂_ge2 : 2 ≤ S₂.card := sdiff_card_ge_of_card_ge hL2 Finset.card_le_two
  have no_two_x₂ : ∀ x₁ ∈ S₁, ¬ 2 ≤ (S₂ \ {x₁}).card := by
    intro x₁ hx₁ hcard2
    obtain ⟨hx₁L, hx₁_ax⟩ := Finset.mem_sdiff.mp hx₁
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx₁_ax
    obtain ⟨y₁, hy₁, y₂, hy₂, hy12⟩ := Finset.one_lt_card.mp (by omega : 1 < (S₂ \ {x₁}).card)
    obtain ⟨⟨hy₁L, hy₁_ab⟩, hy₁_x1⟩ := (Finset.mem_sdiff.mp hy₁).imp_left Finset.mem_sdiff.mp
    obtain ⟨⟨hy₂L, hy₂_ab⟩, hy₂_x1⟩ := (Finset.mem_sdiff.mp hy₂).imp_left Finset.mem_sdiff.mp
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy₁_ab hy₂_ab hy₁_x1 hy₂_x1
    by_cases h1 : ∃ x₃ ∈ L 3, x₃ ∉ ({y₁, x₁, b, η} : Finset C)
    · obtain ⟨x₃, hx₃L, hx₃not⟩ := h1
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx₃not
      exact hfail (build_five_chordless hH hch hx₁L hy₁L hx₃L hx₁_ax.1 hx₁_ax.2
        hy₁_x1 hy₁_ab.1 hx₃not.1 hx₃not.2.1 hx₃not.2.2.1 hx₃not.2.2.2 hy₁_ab.2)
    · push Not at h1
      have h2 : ∃ x₃ ∈ L 3, x₃ ∉ ({y₂, x₁, b, η} : Finset C) := by
        by_contra h2'
        push Not at h2'
        have hsub : L 3 ⊆ {x₁, b, η} := fun z hz ↦ by
          have hz1 := h1 z hz; have hz2 := h2' z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2 ⊢
          rcases hz1 with rfl | hrest
          · rcases hz2 with hzy2 | hrest2
            · exact False.elim (hy12 hzy2)
            · exact hrest2
          · exact hrest
        have hle3 : (L 3).card ≤ 3 :=
          le_trans (Finset.card_le_card hsub) Finset.card_le_three
        omega
      obtain ⟨x₃, hx₃L, hx₃not⟩ := h2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx₃not
      exact hfail (build_five_chordless hH hch hx₁L hy₂L hx₃L hx₁_ax.1 hx₁_ax.2
        hy₂_x1 hy₂_ab.1 hx₃not.1 hx₃not.2.1 hx₃not.2.2.1 hx₃not.2.2.2 hy₂_ab.2)
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < S₁.card)
  have hS₂_le2 : S₂.card ≤ 2 := by
    by_contra hgt
    exact no_two_x₂ x₀ hx₀ (sdiff_card_ge_of_card_ge (by omega : 3 ≤ S₂.card)
      (Finset.card_singleton x₀).le)
  have hS₂_eq2 : S₂.card = 2 := by omega
  have hS₁_sub_S₂ : S₁ ⊆ S₂ := fun x₁ hx₁ ↦ by
    by_contra hx₁_not
    have hcard : (S₂ \ {x₁}).card = 2 := by
      rw [Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_singleton_right.mpr hx₁_not), hS₂_eq2]
    exact no_two_x₂ x₁ hx₁ (by omega)
  have hS₁_eq2 : S₁.card = 2 := le_antisymm (hS₂_eq2 ▸ Finset.card_le_card hS₁_sub_S₂) hS₁_ge2
  have hS₁_eq_S₂ : S₁ = S₂ := Finset.eq_of_subset_of_card_le hS₁_sub_S₂ (by omega)
  have h_inter_eq : (L 2 ∩ {a, b}).card = 2 := by
    have hle := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_left (s₁ := L 2)
      (s₂ := ({a, b} : Finset C)))
    have heq : L 2 \ (L 2 ∩ {a, b}) = S₂ := by ext z; simp [S₂]
    rw [heq, hS₂_eq2] at hle
    have hle2 : (L 2 ∩ {a, b}).card ≤ 2 :=
      le_trans (Finset.card_le_card Finset.inter_subset_right) Finset.card_le_two
    omega
  have hab_card : ({a, b} : Finset C).card = 2 := Finset.card_pair hba.symm
  have hab_sub : ({a, b} : Finset C) ⊆ L 2 := by
    have heq := Finset.eq_of_subset_of_card_le
      (Finset.inter_subset_right (s₁ := L 2) (s₂ := {a, b})) (by omega)
    exact fun z hz ↦ (Finset.mem_inter.mp (heq ▸ hz)).1
  have hL2_card4 : (L 2).card = 4 := by
    have hle := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_left (s₁ := L 2)
      (s₂ := ({a, b} : Finset C)))
    have heq : L 2 \ (L 2 ∩ {a, b}) = S₂ := by ext z; simp [S₂]
    rw [heq, hS₂_eq2, h_inter_eq] at hle
    exact hle.symm
  have hb_not_S₁ : b ∉ S₁ := by
    rw [hS₁_eq_S₂]
    intro hbS₂
    exact (Finset.mem_sdiff.mp hbS₂).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
  exact ⟨hS₁_eq2, hS₁_eq_S₂.symm, hL2_card4,
    hab_sub (Finset.mem_insert_self a {b}),
    hab_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)),
    hb_not_S₁⟩

/-- **Base case chordless $m = 5$, Parts (2) & (3)**: for a chordless non-crossing interval graph on
`Fin 5` with $|L(1)|, |L(2)|, |L(3)| \ge 4$ and any `a, ξ, η : C`, at most one color `b ≠ a` fails
`H.AdmitsIntervalExtension L a b ξ η`. -/
theorem IsNoncrossingInterval.admitsIntervalExtension_five_chordless_general
    {H : SimpleGraph (Fin 5)} (hH : H.IsNoncrossingInterval) (hch : H.IsChordlessInterval)
    {L : Fin 5 → Finset C} (hL1 : 4 ≤ (L 1).card) (hL2 : 4 ≤ (L 2).card) (hL3 : 4 ≤ (L 3).card)
    (a ξ η : C) :
    ∃ F : Finset C, F.card ≤ 1 ∧
      ∀ b : C, b ≠ a → b ∉ F → H.AdmitsIntervalExtension L a b ξ η := by
  classical
  by_cases hex : ∃ b₀ : C, b₀ ≠ a ∧ ¬ H.AdmitsIntervalExtension L a b₀ ξ η
  · obtain ⟨b₀, hb₀a, hfail₀⟩ := hex
    obtain ⟨_, hS₂_0, _, _, _, _⟩ :=
      five_chordless_fail_spec hH hch hL1 hL2 hL3 hb₀a hfail₀
    refine ⟨{b₀}, (Finset.card_singleton b₀).le, fun b hba hb_ne ↦ ?_⟩
    by_contra hfail
    obtain ⟨_, hS₂_b, _, _, hbL2, _⟩ :=
      five_chordless_fail_spec hH hch hL1 hL2 hL3 hba hfail
    have hb_ne_b0 : b ≠ b₀ := Finset.notMem_singleton.mp hb_ne
    have hb_in_S₂0 : b ∈ L 2 \ {a, b₀} := by
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hbL2, hba, hb_ne_b0⟩
    rw [hS₂_0, ← hS₂_b] at hb_in_S₂0
    exact (Finset.mem_sdiff.mp hb_in_S₂0).2
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
  · push Not at hex
    exact ⟨∅, by simp, fun b hba _ ↦ hex b hba⟩

/-- **Chordless $m = 5$ endpoint-swap lemma**: for distinct `u ≠ v` with `u ≠ ξ`, a chordless
$m = 5$ interval graph cannot fail both `(u, v, ξ, η)` and `(v, u, ξ, η)`. -/
theorem IsNoncrossingInterval.admitsIntervalExtension_five_chordless_swap
    {H : SimpleGraph (Fin 5)} (hH : H.IsNoncrossingInterval) (hch : H.IsChordlessInterval)
    {L : Fin 5 → Finset C} (hL1 : 4 ≤ (L 1).card) (hL2 : 4 ≤ (L 2).card) (hL3 : 4 ≤ (L 3).card)
    {u v ξ η : C} (huv : u ≠ v) (huξ : u ≠ ξ) :
    H.AdmitsIntervalExtension L u v ξ η ∨ H.AdmitsIntervalExtension L v u ξ η := by
  classical
  by_contra hboth
  push Not at hboth
  rcases hboth with ⟨hfail_uv, hfail_vu⟩
  obtain ⟨hcard_u, hSu, _, _, _, _⟩ :=
    five_chordless_fail_spec hH hch hL1 hL2 hL3 huv.symm hfail_uv
  obtain ⟨_, hSv, _, _, _, _⟩ :=
    five_chordless_fail_spec hH hch hL1 hL2 hL3 huv hfail_vu
  have hpair_comm : ({v, u} : Finset C) = {u, v} := Finset.pair_comm v u
  have hS1_eq : L 1 \ {u, ξ} = L 1 \ {v, ξ} := by
    rw [← hSu, ← hSv, hpair_comm]
  have huL1 : u ∈ L 1 := by
    by_contra hu_not
    have hle : 3 ≤ (L 1 \ {u, ξ}).card := by
      have hsub : L 1 \ {ξ} ⊆ L 1 \ {u, ξ} := fun z hz ↦ by
        obtain ⟨hz1, hz2⟩ := Finset.mem_sdiff.mp hz
        rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hz1, fun hzu ↦ hu_not (hzu ▸ hz1), Finset.notMem_singleton.mp hz2⟩
      exact le_trans (sdiff_card_ge_of_card_ge hL1 (Finset.card_singleton ξ).le)
        (Finset.card_le_card hsub)
    omega
  have hu_in_v : u ∈ L 1 \ {v, ξ} := by
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨huL1, huv, huξ⟩
  rw [← hS1_eq] at hu_in_v
  exact (Finset.mem_sdiff.mp hu_in_v).2 (Finset.mem_insert_self u {ξ})

/-- **Chordless $m = 5$ auxiliary fact (i)**: for `γ ≠ δ`, either
`H.AdmitsIntervalExtension L γ δ δ γ` holds, OR `L 1 = L 2 = L 3` with `(L 1).card = 4` and
`γ, δ ∈ L 1`. -/
theorem IsNoncrossingInterval.admitsIntervalExtension_five_chordless_coupled_or_const
    {H : SimpleGraph (Fin 5)} (hH : H.IsNoncrossingInterval) (hch : H.IsChordlessInterval)
    {L : Fin 5 → Finset C} (hL1 : 4 ≤ (L 1).card) (hL2 : 4 ≤ (L 2).card) (hL3 : 4 ≤ (L 3).card)
    {γ δ : C} (hne : γ ≠ δ) :
    H.AdmitsIntervalExtension L γ δ δ γ ∨
      (L 1 = L 2 ∧ L 3 = L 2 ∧ (L 2).card = 4 ∧ γ ∈ L 2 ∧ δ ∈ L 2) := by
  classical
  by_cases hadm : H.AdmitsIntervalExtension L γ δ δ γ
  · exact Or.inl hadm
  · right
    have half_eq : ∀ {G : SimpleGraph (Fin 5)} (hG : G.IsNoncrossingInterval)
        (hGch : G.IsChordlessInterval) {M : Fin 5 → Finset C}
        (hM1 : 4 ≤ (M 1).card) (hM2 : 4 ≤ (M 2).card) (hM3 : 4 ≤ (M 3).card)
        {a b : C} (hab : a ≠ b) (hf : ¬ G.AdmitsIntervalExtension M a b b a),
        M 1 = M 2 ∧ (M 2).card = 4 ∧ a ∈ M 2 ∧ b ∈ M 2 := by
      intro G hG hGch M hM1 hM2 hM3 a b hab hf
      obtain ⟨hS1_card, hS21, hM2_card, haM2, hbM2, _⟩ :=
        five_chordless_fail_spec hG hGch hM1 hM2 hM3 hab.symm hf
      have hab_card : ({a, b} : Finset C).card = 2 := Finset.card_pair hab
      have hM1_inter : (M 1 ∩ {a, b}).card = 2 := by
        have hle := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_left (s₁ := M 1)
          (s₂ := ({a, b} : Finset C)))
        have heq : M 1 \ (M 1 ∩ {a, b}) = M 1 \ {a, b} := by ext z; simp
        rw [heq, hS1_card] at hle
        have hle2 : (M 1 ∩ {a, b}).card ≤ 2 :=
          le_trans (Finset.card_le_card Finset.inter_subset_right) Finset.card_le_two
        omega
      have hab_sub_M1 : ({a, b} : Finset C) ⊆ M 1 := by
        have heq := Finset.eq_of_subset_of_card_le
          (Finset.inter_subset_right (s₁ := M 1) (s₂ := {a, b})) (by omega)
        exact fun z hz ↦ (Finset.mem_inter.mp (heq ▸ hz)).1
      have hM1_eq_M2 : M 1 = M 2 := by
        ext z
        by_cases hzab : z ∈ ({a, b} : Finset C)
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hzab
          rcases hzab with rfl | rfl
          · exact ⟨fun _ ↦ haM2, fun _ ↦ hab_sub_M1 (Finset.mem_insert_self z {b})⟩
          · exact ⟨fun _ ↦ hbM2,
              fun _ ↦ hab_sub_M1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self z))⟩
        · have hz1 : z ∈ M 1 ↔ z ∈ M 1 \ {a, b} := by rw [Finset.mem_sdiff]; tauto
          have hz2 : z ∈ M 2 ↔ z ∈ M 2 \ {a, b} := by rw [Finset.mem_sdiff]; tauto
          rw [hz1, hz2, hS21]
      exact ⟨hM1_eq_M2, hM2_card, haM2, hbM2⟩
    obtain ⟨h12, hcard2, hγ2, hδ2⟩ := half_eq hH hch hL1 hL2 hL3 hne hadm
    have hadm_rev : ¬ (H.comap Fin.revPerm.toEmbedding).AdmitsIntervalExtension
        (L ∘ Fin.revPerm) δ γ γ δ :=
      fun hr ↦ hadm ((admitsIntervalExtension_comap_revPerm_iff H L γ δ δ γ).mp hr)
    have hrev1 : (L ∘ Fin.revPerm) 1 = L 3 := rfl
    have hrev2 : (L ∘ Fin.revPerm) 2 = L 2 := rfl
    have hrev3 : (L ∘ Fin.revPerm) 3 = L 1 := rfl
    obtain ⟨h32, _, _, _⟩ := half_eq hH.comap_revPerm hch.comap_revPerm
      (hrev1 ▸ hL3) (hrev2 ▸ hL2) (hrev3 ▸ hL1) hne.symm hadm_rev
    exact ⟨h12, hrev1 ▸ hrev2 ▸ h32, hcard2, hγ2, hδ2⟩

/-- **Chordless $m = 5$ auxiliary fact (ii)**: if `L 1 = L 2 = L 3 = M` with `M.card = 4`, then
for any `γ, β, δ : C` with `δ ≠ γ` and `δ ≠ β`, `H.AdmitsIntervalExtension L γ δ β γ` holds. -/
theorem IsNoncrossingInterval.admitsIntervalExtension_five_chordless_of_const_four
    {H : SimpleGraph (Fin 5)} (hH : H.IsNoncrossingInterval) (hch : H.IsChordlessInterval)
    {L : Fin 5 → Finset C} {M : Finset C} (hM : M.card = 4)
    (h1 : L 1 = M) (h2 : L 2 = M) (h3 : L 3 = M)
    {γ δ β : C} (hδγ : δ ≠ γ) (hδβ : δ ≠ β) :
    H.AdmitsIntervalExtension L γ δ β γ := by
  classical
  by_cases hδM : δ ∈ M
  · obtain ⟨x₂, hx₂M, hx₂not⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := ({δ, γ} : Finset C)) (t := M)
      (by have := Finset.card_le_two (a := δ) (b := γ); omega)
    obtain ⟨x₃, hx₃M, hx₃not⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := ({x₂, δ, γ} : Finset C)) (t := M)
      (by have := Finset.card_le_three (a := x₂) (b := δ) (c := γ); omega)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx₂not hx₃not
    exact build_five_chordless hH hch (h1 ▸ hδM) (h2 ▸ hx₂M) (h3 ▸ hx₃M)
      hδγ hδβ hx₂not.1 hx₂not.2 hx₃not.1 hx₃not.2.1 hx₃not.2.1 hx₃not.2.2 hx₂not.1
  · obtain ⟨x₁, hx₁M, hx₁not⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := ({γ, β} : Finset C)) (t := M)
      (by have := Finset.card_le_two (a := γ) (b := β); omega)
    obtain ⟨x₂, hx₂M, hx₂not⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := ({x₁, γ} : Finset C)) (t := M)
      (by have := Finset.card_le_two (a := x₁) (b := γ); omega)
    obtain ⟨x₃, hx₃M, hx₃not⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := ({x₂, x₁, γ} : Finset C)) (t := M)
      (by have := Finset.card_le_three (a := x₂) (b := x₁) (c := γ); omega)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx₁not hx₂not hx₃not
    exact build_five_chordless hH hch (h1 ▸ hx₁M) (h2 ▸ hx₂M) (h3 ▸ hx₃M)
      hx₁not.1 hx₁not.2 hx₂not.1 hx₂not.2 hx₃not.1 hx₃not.2.1
      (fun h ↦ hδM (h ▸ hx₃M)) hx₃not.2.2 (fun h ↦ hδM (h ▸ hx₂M))

end ChordlessBaseCases

end SimpleGraph
