module

public import PaperLib.Combinatorics.SimpleGraph.PlanarIncidence.HananiTutteCrossing

/-!
# Independent-Crossing Lemma for Piecewise-Linear Drawings

Establishes the $K_5$ and $K_{3,3}$ parabola obstructions, the piecewise-linear Strong
Hanani–Tutte theorem (Kuratowski form), the linear independent-crossing bound, and the
probabilistic Ajtai–Chvátal–Newborn–Szemerédi and Leighton Crossing Lemma for piecewise-linear
drawings of finite simple graphs under standard Lean axioms.

## Main definitions

- `PaperLib.PlanarIncidence.PLDrawing.IndCrosses`: crossing predicate for unordered pairs of
  vertex-disjoint edges.
- `PaperLib.PlanarIncidence.PLDrawing.indCrossingCount`: count of unordered pairs of
  vertex-disjoint edges whose closed polygonal traces intersect.

## Main results

- `PaperLib.PlanarIncidence.not_plDisjointNonIncident_completeGraph_fin5`: $K_5$ admits no
  piecewise-linear drawing with disjoint non-incident edges.
- `PaperLib.PlanarIncidence.not_plDisjointNonIncident_completeBipartiteGraph_fin3`: $K_{3,3}$
  admits no piecewise-linear drawing with disjoint non-incident edges.
- `PaperLib.PlanarIncidence.PLDrawing.DisjointNonIncident.isKuratowskiPlanar`: piecewise-linear
  Strong Hanani–Tutte theorem (Kuratowski form).
- `PaperLib.PlanarIncidence.PLDrawing.ncard_edgeSet_le_indCrossingCount_add_three_mul`: linear
  bound $|E(G)| \le \mathrm{cr}_{\mathrm{ind}}(D) + 3|V|$.
- `PaperLib.PlanarIncidence.PLDrawing.ncard_edgeSet_pow_three_le_indCrossingCount`:
  independent-crossing Crossing Lemma $|E(G)|^3 \le 64 \, \mathrm{cr}_{\mathrm{ind}}(D) \, |V|^2$
  for $|E(G)| \ge 4 |V|$.

## References

- W. T. Tutte, *Toward a theory of crossing numbers*, J. Combin. Theory **8** (1970), 45–53.
- M. Ajtai, V. Chvátal, M. M. Newborn, and E. Szemerédi, *Crossing-free subgraphs*, Ann. Discrete
  Math. **12** (1982), 9–12.
- L. A. Székely, *Crossing numbers and hard Erdős problems in discrete geometry*, Combin. Probab.
  Comput. **6** (1997), 353–358.
-/

public section

namespace PaperLib.PlanarIncidence

section KuratowskiObstructions

private lemma sym2_eq_min_max {α : Type*} [LinearOrder α] (a b : α) :
    s(a, b) = s(min a b, max a b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, Sym2.eq_swap]

/-- The complete graph $K_5$ admits no piecewise-linear drawing with disjoint non-incident edges. -/
theorem not_plDisjointNonIncident_completeGraph_fin5
    (D : PLDrawing (SimpleGraph.completeGraph (Fin 5))) :
    ¬ D.DisjointNonIncident := by
  have heven : ∀ ⦃u v : Fin 5⦄, (SimpleGraph.completeGraph (Fin 5)).Adj u v →
      ∀ w : Fin 5, w ≠ u → w ≠ v →
        Even ((SimpleGraph.completeGraph (Fin 5)).neighborFinset w \ {u, v}).card := by
    intro u v huv w hwu hwv
    rw [Nat.even_iff]
    revert u v huv w hwu hwv
    decide
  let crossK5 : Fin 5 → Sym2 (Sym2 (Fin 5))
    | 0 => s(s(1, 3), s(2, 4))
    | 1 => s(s(0, 3), s(2, 4))
    | 2 => s(s(0, 3), s(1, 4))
    | 3 => s(s(0, 2), s(1, 4))
    | 4 => s(s(0, 2), s(1, 3))
  have hinj : Function.Injective crossK5 := by decide
  have hset : parabolaCrossPairs (SimpleGraph.completeGraph (Fin 5)) (fun i : Fin 5 ↦ i.1) =
      Finset.univ.image crossK5 := by
    ext q
    simp only [mem_parabolaCrossPairs, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, b, c, d, -, -, -, hint, rfl⟩
      rw [sym2_eq_min_max a b, sym2_eq_min_max c d]
      set a' := min a b; set b' := max a b; set c' := min c d; set d' := max c d
      have ha'b' : a' ≤ b' := min_le_max
      have hc'd' : c' ≤ d' := min_le_max
      have hmin1 : min a.1 b.1 = a'.1 := by
        rcases le_total a b with h | h
        · rw [min_eq_left (Fin.le_def.mp h), show a' = a from min_eq_left h]
        · rw [min_eq_right (Fin.le_def.mp h), show a' = b from min_eq_right h]
      have hmax1 : max a.1 b.1 = b'.1 := by
        rcases le_total a b with h | h
        · rw [max_eq_right (Fin.le_def.mp h), show b' = b from max_eq_right h]
        · rw [max_eq_left (Fin.le_def.mp h), show b' = a from max_eq_left h]
      have hmin2 : min c.1 d.1 = c'.1 := by
        rcases le_total c d with h | h
        · rw [min_eq_left (Fin.le_def.mp h), show c' = c from min_eq_left h]
        · rw [min_eq_right (Fin.le_def.mp h), show c' = d from min_eq_right h]
      have hmax2 : max c.1 d.1 = d'.1 := by
        rcases le_total c d with h | h
        · rw [max_eq_right (Fin.le_def.mp h), show d' = d from max_eq_right h]
        · rw [max_eq_left (Fin.le_def.mp h), show d' = c from max_eq_left h]
      rw [natInterleave_eq_true, hmin1, hmax1, hmin2, hmax2] at hint
      have h5 : ∀ p q r s : Fin 5, p.1 < q.1 → q.1 < r.1 → r.1 < s.1 →
          ∃ k : Fin 5, crossK5 k = s(s(p, r), s(q, s)) := by
        intro p q r s h1 h2 h3
        have hp := p.2; have hs := s.2
        have hc : (p.1 = 0 ∧ q.1 = 1 ∧ r.1 = 2 ∧ s.1 = 3) ∨
            (p.1 = 0 ∧ q.1 = 1 ∧ r.1 = 2 ∧ s.1 = 4) ∨
            (p.1 = 0 ∧ q.1 = 1 ∧ r.1 = 3 ∧ s.1 = 4) ∨
            (p.1 = 0 ∧ q.1 = 2 ∧ r.1 = 3 ∧ s.1 = 4) ∨
            (p.1 = 1 ∧ q.1 = 2 ∧ r.1 = 3 ∧ s.1 = 4) := by omega
        rcases hc with ⟨hp, hq, hr, hs⟩ | ⟨hp, hq, hr, hs⟩ | ⟨hp, hq, hr, hs⟩ |
            ⟨hp, hq, hr, hs⟩ | ⟨hp, hq, hr, hs⟩
        · have : p = 0 := Fin.ext hp; have : q = 1 := Fin.ext hq
          have : r = 2 := Fin.ext hr; have : s = 3 := Fin.ext hs
          exact ⟨4, by simp [crossK5, *]⟩
        · have : p = 0 := Fin.ext hp; have : q = 1 := Fin.ext hq
          have : r = 2 := Fin.ext hr; have : s = 4 := Fin.ext hs
          exact ⟨3, by simp [crossK5, *]⟩
        · have : p = 0 := Fin.ext hp; have : q = 1 := Fin.ext hq
          have : r = 3 := Fin.ext hr; have : s = 4 := Fin.ext hs
          exact ⟨2, by simp [crossK5, *]⟩
        · have : p = 0 := Fin.ext hp; have : q = 2 := Fin.ext hq
          have : r = 3 := Fin.ext hr; have : s = 4 := Fin.ext hs
          exact ⟨1, by simp [crossK5, *]⟩
        · have : p = 1 := Fin.ext hp; have : q = 2 := Fin.ext hq
          have : r = 3 := Fin.ext hr; have : s = 4 := Fin.ext hs
          exact ⟨0, by simp [crossK5, *]⟩
      rcases hint with ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩
      · exact h5 a' c' b' d' h1 h2 h3
      · obtain ⟨k, hk⟩ := h5 c' a' d' b' h1 h2 h3
        exact ⟨k, hk.trans Sym2.eq_swap⟩
    · rintro ⟨k, rfl⟩
      fin_cases k
      · exact ⟨1, 3, 2, 4, by decide, by decide,
          by rintro w ⟨h1, h2⟩; simp only [Sym2.mem_iff] at h1 h2
             rcases h1 with rfl | rfl <;> simp at h2,
          by decide, rfl⟩
      · exact ⟨0, 3, 2, 4, by decide, by decide,
          by rintro w ⟨h1, h2⟩; simp only [Sym2.mem_iff] at h1 h2
             rcases h1 with rfl | rfl <;> simp at h2,
          by decide, rfl⟩
      · exact ⟨0, 3, 1, 4, by decide, by decide,
          by rintro w ⟨h1, h2⟩; simp only [Sym2.mem_iff] at h1 h2
             rcases h1 with rfl | rfl <;> simp at h2,
          by decide, rfl⟩
      · exact ⟨0, 2, 1, 4, by decide, by decide,
          by rintro w ⟨h1, h2⟩; simp only [Sym2.mem_iff] at h1 h2
             rcases h1 with rfl | rfl <;> simp at h2,
          by decide, rfl⟩
      · exact ⟨0, 2, 1, 3, by decide, by decide,
          by rintro w ⟨h1, h2⟩; simp only [Sym2.mem_iff] at h1 h2
             rcases h1 with rfl | rfl <;> simp at h2,
          by decide, rfl⟩
  have hodd : Odd (parabolaCrossPairs (SimpleGraph.completeGraph (Fin 5))
      (fun i : Fin 5 ↦ i.1)).card := by
    rw [hset, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    exact ⟨2, rfl⟩
  exact not_plDisjointNonIncident_of_odd_parabolaCrossPairs heven Fin.val_injective hodd D

@[instance_reducible]
private def instDecidableRelK33 : DecidableRel (completeBipartiteGraph (Fin 3) (Fin 3)).Adj :=
  fun a b ↦ by
    cases a <;> cases b
    · exact isFalse (by simp [completeBipartiteGraph])
    · exact isTrue (by simp [completeBipartiteGraph])
    · exact isTrue (by simp [completeBipartiteGraph])
    · exact isFalse (by simp [completeBipartiteGraph])

/-- The complete bipartite graph $K_{3,3}$ admits no piecewise-linear drawing with disjoint
non-incident edges. -/
theorem not_plDisjointNonIncident_completeBipartiteGraph_fin3
    (D : PLDrawing (completeBipartiteGraph (Fin 3) (Fin 3))) :
    ¬ D.DisjointNonIncident := by
  let _ := instDecidableRelK33
  have heven : ∀ ⦃u v : Fin 3 ⊕ Fin 3⦄, (completeBipartiteGraph (Fin 3) (Fin 3)).Adj u v →
      ∀ w : Fin 3 ⊕ Fin 3, w ≠ u → w ≠ v →
        Even ((completeBipartiteGraph (Fin 3) (Fin 3)).neighborFinset w \ {u, v}).card := by
    intro u v huv w hwu hwv
    have hcard : ((completeBipartiteGraph (Fin 3) (Fin 3)).neighborFinset w \ {u, v}).card = 2 := by
      have hsym : ∀ (i j : Fin 3),
          ((completeBipartiteGraph (Fin 3) (Fin 3)).neighborFinset w \
            {Sum.inl i, Sum.inr j}).card = 2 := fun i j ↦ by
        cases w with
        | inl k =>
          have hs : (completeBipartiteGraph (Fin 3) (Fin 3)).neighborFinset (Sum.inl k) \
              {Sum.inl i, Sum.inr j} = (Finset.univ.erase j).image Sum.inr := by
            ext x
            simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
              Finset.mem_singleton, Finset.mem_image, Finset.mem_erase, Finset.mem_univ]
            cases x <;> simp [completeBipartiteGraph]
          rw [hs, Finset.card_image_of_injective _ Sum.inr_injective,
            Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
        | inr k =>
          have hs : (completeBipartiteGraph (Fin 3) (Fin 3)).neighborFinset (Sum.inr k) \
              {Sum.inl i, Sum.inr j} = (Finset.univ.erase i).image Sum.inl := by
            ext x
            simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
              Finset.mem_singleton, Finset.mem_image, Finset.mem_erase, Finset.mem_univ]
            cases x <;> simp [completeBipartiteGraph]
          rw [hs, Finset.card_image_of_injective _ Sum.inl_injective,
            Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      cases u with
      | inl i =>
        cases v with
        | inl _ => simp [completeBipartiteGraph] at huv
        | inr j => exact hsym i j
      | inr j =>
        cases v with
        | inr _ => simp [completeBipartiteGraph] at huv
        | inl i => rw [Finset.pair_comm]; exact hsym i j
    rw [hcard]; exact ⟨1, rfl⟩
  let f33 : Fin 3 ⊕ Fin 3 → ℕ
    | Sum.inl i => i.1
    | Sum.inr j => j.1 + 3
  have hf33 : Function.Injective f33 := by decide
  let pair3 : Fin 3 → Fin 3 × Fin 3
    | 0 => (0, 1)
    | 1 => (0, 2)
    | 2 => (1, 2)
  let crossK33 : Fin 3 × Fin 3 → Sym2 (Sym2 (Fin 3 ⊕ Fin 3)) := fun p ↦
    s(s(Sum.inl (pair3 p.1).1, Sum.inr (pair3 p.2).1),
      s(Sum.inl (pair3 p.1).2, Sum.inr (pair3 p.2).2))
  have hinj : Function.Injective crossK33 := by decide
  have hset : parabolaCrossPairs (completeBipartiteGraph (Fin 3) (Fin 3)) f33 =
      Finset.univ.image crossK33 := by
    ext q
    simp only [mem_parabolaCrossPairs, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, b, c, d, hab, hcd, -, hint, rfl⟩
      have hdec : ∀ x y : Fin 3 ⊕ Fin 3, (completeBipartiteGraph (Fin 3) (Fin 3)).Adj x y →
          ∃ i j : Fin 3, s(x, y) = s(Sum.inl i, Sum.inr j) ∧
            min (f33 x) (f33 y) = i.1 ∧ max (f33 x) (f33 y) = j.1 + 3 := by
        intro x y hxy
        cases x with
        | inl i =>
          cases y with
          | inl _ => simp [completeBipartiteGraph] at hxy
          | inr j => exact ⟨i, j, rfl, min_eq_left (by simp [f33]; omega),
              max_eq_right (by simp [f33]; omega)⟩
        | inr j =>
          cases y with
          | inr _ => simp [completeBipartiteGraph] at hxy
          | inl i => exact ⟨i, j, Sym2.eq_swap, min_eq_right (by simp [f33]; omega),
              max_eq_left (by simp [f33]; omega)⟩
      obtain ⟨i₁, j₁, he₁, hmin1, hmax1⟩ := hdec a b hab
      obtain ⟨i₂, j₂, he₂, hmin2, hmax2⟩ := hdec c d hcd
      rw [he₁, he₂]
      rw [natInterleave_eq_true, hmin1, hmax1, hmin2, hmax2] at hint
      have hp3 : ∀ a b : Fin 3, a.1 < b.1 → ∃ k : Fin 3, pair3 k = (a, b) := by
        intro a b hab
        have hc : (a.1 = 0 ∧ b.1 = 1) ∨ (a.1 = 0 ∧ b.1 = 2) ∨ (a.1 = 1 ∧ b.1 = 2) := by
          omega
        rcases hc with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
        · have : a = 0 := Fin.ext ha; have : b = 1 := Fin.ext hb
          exact ⟨0, by simp [pair3, *]⟩
        · have : a = 0 := Fin.ext ha; have : b = 2 := Fin.ext hb
          exact ⟨1, by simp [pair3, *]⟩
        · have : a = 1 := Fin.ext ha; have : b = 2 := Fin.ext hb
          exact ⟨2, by simp [pair3, *]⟩
      rcases hint with ⟨⟨hi, _⟩, hj⟩ | ⟨⟨hi, _⟩, hj⟩
      · obtain ⟨ki, hki⟩ := hp3 i₁ i₂ hi
        obtain ⟨kj, hkj⟩ := hp3 j₁ j₂ (by omega)
        exact ⟨(ki, kj), by simp [crossK33, hki, hkj]⟩
      · obtain ⟨ki, hki⟩ := hp3 i₂ i₁ hi
        obtain ⟨kj, hkj⟩ := hp3 j₂ j₁ (by omega)
        exact ⟨(ki, kj), by simp [crossK33, hki, hkj, Sym2.eq_swap]⟩
    · rintro ⟨⟨ki, kj⟩, rfl⟩
      refine ⟨Sum.inl (pair3 ki).1, Sum.inr (pair3 kj).1,
        Sum.inl (pair3 ki).2, Sum.inr (pair3 kj).2, ?_, ?_, ?_, ?_, rfl⟩
      · simp [completeBipartiteGraph]
      · simp [completeBipartiteGraph]
      · rintro w ⟨h1, h2⟩
        simp only [Sym2.mem_iff] at h1 h2
        rcases h1 with rfl | rfl <;> fin_cases ki <;> fin_cases kj <;> simp [pair3] at h2
      · fin_cases ki <;> fin_cases kj <;> decide
  have hodd : Odd (parabolaCrossPairs (completeBipartiteGraph (Fin 3) (Fin 3)) f33).card := by
    rw [hset, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin]
    exact ⟨4, rfl⟩
  exact not_plDisjointNonIncident_of_odd_parabolaCrossPairs heven hf33 hodd D

/-- **Piecewise-linear Strong Hanani–Tutte theorem (Kuratowski form)**: every simple graph admitting
a piecewise-linear drawing with pairwise disjoint non-incident edges is Kuratowski-planar. -/
theorem PLDrawing.DisjointNonIncident.isKuratowskiPlanar {V : Type*} {G : SimpleGraph V}
    {D : PLDrawing G} (hD : D.DisjointNonIncident) : G.IsKuratowskiPlanar := by
  refine ⟨fun h5 ↦ ?_, fun h33 ↦ ?_⟩
  · obtain ⟨D5, hD5⟩ := hD.of_isTopologicalMinor h5
    exact not_plDisjointNonIncident_completeGraph_fin5 D5 hD5
  · obtain ⟨D33, hD33⟩ := hD.of_isTopologicalMinor h33
    exact not_plDisjointNonIncident_completeBipartiteGraph_fin3 D33 hD33

end KuratowskiObstructions

section IndependentCrossingLemma

/-- Two vertex-disjoint edges of `G` whose closed polygonal traces in `D` intersect. -/
@[expose] def PLDrawing.IndCrosses {V : Type*} {G : SimpleGraph V} (D : PLDrawing G)
    (q : Sym2 (Sym2 V)) : Prop :=
  ∃ (u₁ v₁ u₂ v₂ : V) (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂),
    s(s(u₁, v₁), s(u₂, v₂)) = q ∧
    (∀ w : V, ¬ (w ∈ s(u₁, v₁) ∧ w ∈ s(u₂, v₂))) ∧
    ¬ Disjoint (plTrace (D.chain h₁)) (plTrace (D.chain h₂))

/-- Number of unordered pairs of vertex-disjoint edges whose closed traces in `D` intersect. -/
@[expose] noncomputable def PLDrawing.indCrossingCount {V : Type*} {G : SimpleGraph V}
    (D : PLDrawing G) : ℕ :=
  {q : Sym2 (Sym2 V) | D.IndCrosses q}.ncard

private lemma PLDrawing.disjointNonIncident_of_indCrossingCount_eq_zero {V : Type*} [Finite V]
    {G : SimpleGraph V} {D : PLDrawing G} (h0 : D.indCrossingCount = 0) :
    D.DisjointNonIncident := by
  intro u₁ v₁ u₂ v₂ h₁ h₂ hd
  by_contra hnd
  have hmem : s(s(u₁, v₁), s(u₂, v₂)) ∈ {q : Sym2 (Sym2 V) | D.IndCrosses q} :=
    ⟨u₁, v₁, u₂, v₂, h₁, h₂, rfl, hd, hnd⟩
  have hpos : 0 < D.indCrossingCount :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨_, hmem⟩
  omega

private lemma PLDrawing.exists_le_disjointNonIncident_ncard_edgeSet {V : Type*} [Finite V]
    {G : SimpleGraph V} (D : PLDrawing G) :
    ∃ (H : SimpleGraph V) (hle : H ≤ G),
      (D.mono hle).DisjointNonIncident ∧
      G.edgeSet.ncard ≤ H.edgeSet.ncard + D.indCrossingCount := by
  suffices h : ∀ k : ℕ, ∀ (G : SimpleGraph V) (D : PLDrawing G), D.indCrossingCount = k →
      ∃ (H : SimpleGraph V) (hle : H ≤ G),
        (D.mono hle).DisjointNonIncident ∧
        G.edgeSet.ncard ≤ H.edgeSet.ncard + k from h D.indCrossingCount G D rfl
  intro k
  induction k using Nat.strong_induction_on with | ind k ih =>
  intro G D hk
  by_cases hk0 : k = 0
  · subst hk0
    exact ⟨G, le_rfl, D.disjointNonIncident_of_indCrossingCount_eq_zero hk, by omega⟩
  · have hpos : 0 < D.indCrossingCount := by omega
    obtain ⟨q₀, hq₀⟩ := (Set.ncard_pos (Set.toFinite _)).mp hpos
    obtain ⟨u₁, v₁, u₂, v₂, h₁, h₂, rfl, hd, hnd⟩ := hq₀
    let G' : SimpleGraph V := G.deleteEdges {s(u₁, v₁)}
    have hle' : G' ≤ G := SimpleGraph.deleteEdges_le _
    let D' : PLDrawing G' := D.mono hle'
    have hsub : {q : Sym2 (Sym2 V) | D'.IndCrosses q} ⊂
        {q : Sym2 (Sym2 V) | D.IndCrosses q} := by
      refine Set.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
      · rintro q ⟨a₁, b₁, a₂, b₂, ha₁, ha₂, rfl, hdj, hnd'⟩
        simp only [D', PLDrawing.mono_chain] at hnd'
        exact ⟨a₁, b₁, a₂, b₂, hle' ha₁, hle' ha₂, rfl, hdj, hnd'⟩
      · intro heq
        have hmem' : s(s(u₁, v₁), s(u₂, v₂)) ∈ {q : Sym2 (Sym2 V) | D'.IndCrosses q} := by
          rw [heq]; exact ⟨u₁, v₁, u₂, v₂, h₁, h₂, rfl, hd, hnd⟩
        obtain ⟨a₁, b₁, a₂, b₂, ha₁, ha₂, hpair, -, -⟩ := hmem'
        rcases Sym2.eq_iff.mp hpair with ⟨he1, _⟩ | ⟨_, he2⟩
        · have hnot : s(u₁, v₁) ∉ G'.edgeSet := by simp [G']
          exact hnot (he1 ▸ G'.mem_edgeSet.mpr ha₁)
        · have hnot : s(u₁, v₁) ∉ G'.edgeSet := by simp [G']
          exact hnot (he2 ▸ G'.mem_edgeSet.mpr ha₂)
    have hlt : D'.indCrossingCount < k := by
      rw [← hk]; exact Set.ncard_lt_ncard hsub (Set.toFinite _)
    obtain ⟨H, hleH, hHdisj, hHcard⟩ := ih D'.indCrossingCount hlt G' D' rfl
    have hedge_del : G.edgeSet.ncard ≤ G'.edgeSet.ncard + 1 := by
      have hset : G.edgeSet ⊆ insert s(u₁, v₁) G'.edgeSet := by
        intro e he; by_cases hEq : e = s(u₁, v₁)
        · exact Or.inl hEq
        · exact Or.inr (by simp [G', he, hEq])
      exact (Set.ncard_le_ncard hset (Set.toFinite _)).trans (Set.ncard_insert_le _ _)
    refine ⟨H, hleH.trans hle', ?_, by omega⟩
    intro a₁ b₁ a₂ b₂ ha₁ ha₂ hdj
    have := hHdisj ha₁ ha₂ hdj
    simpa only [D', PLDrawing.mono_chain] using this

/-- **Linear independent-crossing bound**: every piecewise-linear drawing `D` of a finite simple
graph `G` satisfies $|E(G)| \le \mathrm{cr}_{\mathrm{ind}}(D) + 3 |V|$. -/
theorem PLDrawing.ncard_edgeSet_le_indCrossingCount_add_three_mul {V : Type*} [Finite V]
    {G : SimpleGraph V} (D : PLDrawing G) :
    G.edgeSet.ncard ≤ D.indCrossingCount + 3 * Nat.card V := by
  obtain ⟨H, hle, hHdisj, hHcard⟩ := D.exists_le_disjointNonIncident_ncard_edgeSet
  have hH_euler : H.edgeSet.ncard ≤ 3 * Nat.card V := by
    by_cases hV : 3 ≤ Nat.card V
    · have htop := hHdisj.isKuratowskiPlanar.isStraightLinePlanar.isTopologicallyPlanar
      have h6 := htop.satisfiesEulerPlanarBound.1 hV
      omega
    · cases nonempty_fintype V; classical
      have hle_sq : H.edgeSet.ncard ≤
          ((Finset.univ : Finset (V × V)).image fun p ↦ s(p.1, p.2)).card := by
        rw [← Set.ncard_coe_finset]
        refine Set.ncard_le_ncard (fun e _ ↦ ?_) (Finset.finite_toSet _)
        induction e using Sym2.ind with | _ u v =>
        exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(u, v), Finset.mem_univ _, rfl⟩)
      have hsq : H.edgeSet.ncard ≤ Nat.card V * Nat.card V :=
        hle_sq.trans (Finset.card_image_le.trans (by simp [Nat.card_eq_fintype_card]))
      have hmul : Nat.card V * Nat.card V ≤ 3 * Nat.card V := Nat.mul_le_mul_right _ (by omega)
      omega
  omega

private lemma sum_powerset_bernoulli_eq_one {α : Type*} (U : Finset α) (p : ℝ) :
    ∑ A ∈ U.powerset, p ^ A.card * (1 - p) ^ (U.card - A.card) = 1 := by
  classical
  induction U using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_powerset_insert hx, ← Finset.sum_add_distrib]
    refine Eq.trans (Finset.sum_congr rfl fun A hA ↦ ?_) ih
    have hle : A.card ≤ s.card := Finset.card_le_card (Finset.mem_powerset.mp hA)
    have hnot : x ∉ A := fun h ↦ hx (Finset.mem_powerset.mp hA h)
    have h2 : (insert x A).card = A.card + 1 := Finset.card_insert_of_notMem hnot
    have h1 : (insert x s).card - A.card = s.card - A.card + 1 := by
      rw [Finset.card_insert_of_notMem hx]; omega
    have h3 : (insert x s).card - (insert x A).card = s.card - A.card := by
      rw [Finset.card_insert_of_notMem hx, h2]; omega
    rw [h3, h1, h2, pow_add, pow_add]; ring

private lemma sum_powerset_superset_bernoulli {V : Type*} [Fintype V] [DecidableEq V]
    (p : ℝ) (T : Finset V) :
    (∑ S ∈ (Finset.univ : Finset V).powerset with T ⊆ S,
      p ^ S.card * (1 - p) ^ (Fintype.card V - S.card)) = p ^ T.card := by
  let U : Finset V := Finset.univ \ T
  have hUcard : U.card = Fintype.card V - T.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
  have hbij : (∑ S ∈ (Finset.univ : Finset V).powerset with T ⊆ S,
      p ^ S.card * (1 - p) ^ (Fintype.card V - S.card)) =
      ∑ A ∈ U.powerset, p ^ T.card * (p ^ A.card * (1 - p) ^ (U.card - A.card)) := by
    refine Finset.sum_bij (fun S _ ↦ S \ T) ?_ ?_ ?_ ?_
    · intro S _; exact Finset.mem_powerset.mpr
        (Finset.sdiff_subset_sdiff (Finset.subset_univ S) (subset_refl T))
    · intro S₁ hS₁ S₂ hS₂ heq; rw [Finset.mem_filter] at hS₁ hS₂
      rw [← Finset.union_sdiff_of_subset hS₁.2, heq, Finset.union_sdiff_of_subset hS₂.2]
    · intro A hA
      have hdisj : Disjoint T A :=
        Finset.disjoint_of_subset_right (Finset.mem_powerset.mp hA) disjoint_sdiff_self_right
      exact ⟨T ∪ A, by simp, Finset.union_sdiff_cancel_left hdisj⟩
    · intro S hS; rw [Finset.mem_filter] at hS
      have hcard : S.card = T.card + (S \ T).card := by
        conv_lhs => rw [← Finset.union_sdiff_of_subset hS.2]
        exact Finset.card_union_of_disjoint disjoint_sdiff_self_right
      have hle : S.card ≤ Fintype.card V := Finset.card_le_univ S
      have hsub : Fintype.card V - S.card = U.card - (S \ T).card := by omega
      rw [hsub, hcard, pow_add]; ring
  rw [hbij, ← Finset.mul_sum, sum_powerset_bernoulli_eq_one, mul_one]

private lemma sum_powerset_bernoulli_mul_card_filter {V ι : Type*} [Fintype V] [DecidableEq V]
    (F : Finset ι) (T : ι → Finset V) (k : ℕ) (hk : ∀ i ∈ F, (T i).card = k) (p : ℝ) :
    ∑ S ∈ (Finset.univ : Finset V).powerset,
      p ^ S.card * (1 - p) ^ (Fintype.card V - S.card) *
        ((F.filter fun i ↦ T i ⊆ S).card : ℝ) = p ^ k * (F.card : ℝ) := by
  calc
    ∑ S ∈ (Finset.univ : Finset V).powerset,
        p ^ S.card * (1 - p) ^ (Fintype.card V - S.card) *
          ((F.filter fun i ↦ T i ⊆ S).card : ℝ) =
        ∑ S ∈ (Finset.univ : Finset V).powerset, ∑ i ∈ F,
          if T i ⊆ S then p ^ S.card * (1 - p) ^ (Fintype.card V - S.card) else 0 := by
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
    _ = ∑ i ∈ F, ∑ S ∈ (Finset.univ : Finset V).powerset with T i ⊆ S,
          p ^ S.card * (1 - p) ^ (Fintype.card V - S.card) := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ (Finset.sum_filter _ _).symm
    _ = ∑ i ∈ F, p ^ k :=
      Finset.sum_congr rfl fun i hi ↦ by rw [sum_powerset_superset_bernoulli, hk i hi]
    _ = p ^ k * (F.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

private lemma bernoulli_indCrossing_ineq {V : Type*} [Finite V] {G : SimpleGraph V}
    (D : PLDrawing G) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    p ^ 2 * (G.edgeSet.ncard : ℝ) - 3 * p * (Nat.card V : ℝ) ≤
      p ^ 4 * (D.indCrossingCount : ℝ) := by
  cases nonempty_fintype V; classical
  let crossFinset : Finset (Sym2 (Sym2 V)) :=
    (Set.toFinite {q : Sym2 (Sym2 V) | D.IndCrosses q}).toFinset
  have hcross : ∀ q, q ∈ crossFinset ↔ D.IndCrosses q := fun q ↦ Set.Finite.mem_toFinset _
  have hcr_card : crossFinset.card = D.indCrossingCount :=
    (Set.ncard_coe_finset crossFinset).symm.trans
      (congrArg Set.ncard (Set.Finite.coe_toFinset _))
  let w : Finset V → ℝ := fun S ↦ p ^ S.card * (1 - p) ^ (Fintype.card V - S.card)
  have hind : ∀ S : Finset V,
      ((G.edgeFinset.filter fun e ↦ e.toFinset ⊆ S).card : ℝ) -
          3 * (((Finset.univ : Finset V).filter fun v ↦ ({v} : Finset V) ⊆ S).card : ℝ) ≤
        ((crossFinset.filter fun q ↦ q.toFinset.biUnion Sym2.toFinset ⊆ S).card : ℝ) := by
    intro S
    have hval : Function.Injective (Subtype.val : ↑(S : Set V) → V) := Subtype.val_injective
    have hedge : (G.induce (S : Set V)).edgeSet.ncard =
        (G.edgeFinset.filter fun e ↦ e.toFinset ⊆ S).card := by
      rw [← Set.ncard_image_of_injective _ (Sym2.map.injective hval), ← Set.ncard_coe_finset]
      congr 1; ext e
      simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter, SimpleGraph.mem_edgeFinset]
      exact ⟨fun ⟨e', he', hme⟩ ↦ by
        subst hme; induction e' using Sym2.ind with | _ a b =>
        refine ⟨he', fun v hv ↦ ?_⟩
        obtain ⟨x, -, rfl⟩ := Sym2.mem_map.mp (Sym2.mem_toFinset.mp hv); exact x.2,
        fun ⟨he, hsub⟩ ↦ by
          induction e using Sym2.ind with | _ u v =>
          exact ⟨s(⟨u, hsub (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left u v))⟩,
            ⟨v, hsub (Sym2.mem_toFinset.mpr (Sym2.mem_mk_right u v))⟩), he, rfl⟩⟩
    have hvert : Nat.card (S : Set V) =
        ((Finset.univ : Finset V).filter fun v ↦ ({v} : Finset V) ⊆ S).card := by
      rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]; congr 1; ext v; simp
    have hcr : (D.induce (S : Set V)).indCrossingCount ≤
        (crossFinset.filter fun q ↦ q.toFinset.biUnion Sym2.toFinset ⊆ S).card := by
      have hf := Sym2.map.injective (Sym2.map.injective hval)
      rw [PLDrawing.indCrossingCount, ← Set.ncard_coe_finset]
      refine (Set.ncard_image_of_injective _ hf).symm.trans_le
        (Set.ncard_le_ncard ?_ (Finset.finite_toSet _))
      rintro _ ⟨_, ⟨u₁, v₁, u₂, v₂, h₁, h₂, rfl, hd, hnd⟩, rfl⟩
      simp only [PLDrawing.induce_chain] at hnd
      rw [Finset.mem_coe, Finset.mem_filter, hcross]
      have hd' : ∀ w : V, ¬ (w ∈ s(u₁.1, v₁.1) ∧ w ∈ s(u₂.1, v₂.1)) :=
        fun w ⟨h1, h2⟩ ↦ by
          rw [Sym2.mem_iff] at h1 h2
          rcases h1 with rfl | rfl <;> rcases h2 with heq | heq
          · exact hd u₁ ⟨Sym2.mem_mk_left _ _, Subtype.ext heq ▸ Sym2.mem_mk_left _ _⟩
          · exact hd u₁ ⟨Sym2.mem_mk_left _ _, Subtype.ext heq ▸ Sym2.mem_mk_right _ _⟩
          · exact hd v₁ ⟨Sym2.mem_mk_right _ _, Subtype.ext heq ▸ Sym2.mem_mk_left _ _⟩
          · exact hd v₁ ⟨Sym2.mem_mk_right _ _, Subtype.ext heq ▸ Sym2.mem_mk_right _ _⟩
      refine ⟨⟨u₁.1, v₁.1, u₂.1, v₂.1, h₁, h₂, by simp, hd', hnd⟩,
        fun w hw ↦ ?_⟩
      simp only [Finset.mem_biUnion, Sym2.mem_toFinset] at hw
      rcases hw with ⟨e, he, hwe⟩
      obtain ⟨_, -, rfl⟩ := Sym2.mem_map.mp he
      obtain ⟨x, -, rfl⟩ := Sym2.mem_map.mp hwe
      exact x.2
    have hlin_nat := (D.induce (S : Set V)).ncard_edgeSet_le_indCrossingCount_add_three_mul
    have hlin : ((G.induce (S : Set V)).edgeSet.ncard : ℝ) - 3 * (Nat.card (S : Set V) : ℝ) ≤
        ((D.induce (S : Set V)).indCrossingCount : ℝ) := by
      have : ((G.induce (S : Set V)).edgeSet.ncard : ℝ) ≤
          ((D.induce (S : Set V)).indCrossingCount : ℝ) + 3 * (Nat.card (S : Set V) : ℝ) := by
        exact_mod_cast hlin_nat
      linarith
    rw [← hedge, ← hvert]
    exact hlin.trans (Nat.cast_le.mpr hcr)
  have hsum : ∑ S ∈ (Finset.univ : Finset V).powerset, w S *
        (((G.edgeFinset.filter fun e ↦ e.toFinset ⊆ S).card : ℝ) -
          3 * (((Finset.univ : Finset V).filter fun v ↦ ({v} : Finset V) ⊆ S).card : ℝ)) ≤
      ∑ S ∈ (Finset.univ : Finset V).powerset, w S *
        ((crossFinset.filter fun q ↦ q.toFinset.biUnion Sym2.toFinset ⊆ S).card : ℝ) :=
    Finset.sum_le_sum fun S _ ↦ mul_le_mul_of_nonneg_left (hind S)
      (mul_nonneg (pow_nonneg hp₀ S.card) (pow_nonneg (sub_nonneg.mpr hp₁) _))
  have he2 := sum_powerset_bernoulli_mul_card_filter G.edgeFinset Sym2.toFinset 2
    (fun e he ↦ by
      induction e using Sym2.ind with | _ u v =>
      have hset : s(u, v).toFinset = {u, v} := by ext x; simp
      rw [hset, Finset.card_pair (G.ne_of_adj (SimpleGraph.mem_edgeFinset.mp he))]) p
  have hv1 := sum_powerset_bernoulli_mul_card_filter (Finset.univ : Finset V)
    (fun v ↦ ({v} : Finset V)) 1 (fun _ _ ↦ Finset.card_singleton _) p
  have hq4 := sum_powerset_bernoulli_mul_card_filter crossFinset
    (fun q ↦ q.toFinset.biUnion Sym2.toFinset) 4
    (fun q hq ↦ by
      obtain ⟨u₁, v₁, u₂, v₂, h₁, h₂, rfl, hd, -⟩ := (hcross q).mp hq
      have hset : (s(s(u₁, v₁), s(u₂, v₂)).toFinset.biUnion Sym2.toFinset) =
          ({u₁, v₁} : Finset V) ∪ {u₂, v₂} := by
        ext x; simp [Sym2.mem_iff]; tauto
      have hdj : Disjoint ({u₁, v₁} : Finset V) {u₂, v₂} := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        exact hd x ⟨by simpa [Sym2.mem_iff] using hx1, by simpa [Sym2.mem_iff] using hx2⟩
      rw [hset, Finset.card_union_of_disjoint hdj, Finset.card_pair h₁.ne,
        Finset.card_pair h₂.ne]) p
  have hm : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [← SimpleGraph.coe_edgeFinset G, Set.ncard_coe_finset]
  have hn : Nat.card V = (Finset.univ : Finset V).card := by
    rw [Nat.card_eq_fintype_card, Finset.card_univ]
  have hsub : ∑ S ∈ (Finset.univ : Finset V).powerset, w S *
        (((G.edgeFinset.filter fun e ↦ e.toFinset ⊆ S).card : ℝ) -
          3 * (((Finset.univ : Finset V).filter fun v ↦ ({v} : Finset V) ⊆ S).card : ℝ)) =
      p ^ 2 * (G.edgeSet.ncard : ℝ) - 3 * p * (Nat.card V : ℝ) := by
    rw [pow_one] at hv1
    rw [hm, hn, mul_assoc (3 : ℝ) p, ← he2, ← hv1, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun S _ ↦ by dsimp [w]; ring
  dsimp [w] at hsum hsub; rw [hsub, hq4, hcr_card] at hsum; exact hsum

/-- **Independent-Crossing Lemma**: for every piecewise-linear drawing `D` of a finite simple
graph `G` with $|E(G)| \ge 4 |V|$,
$|E(G)|^3 \le 64 \, \mathrm{cr}_{\mathrm{ind}}(D) \, |V|^2$. -/
theorem PLDrawing.ncard_edgeSet_pow_three_le_indCrossingCount {V : Type*} [Finite V]
    {G : SimpleGraph V} (D : PLDrawing G) (h : 4 * Nat.card V ≤ G.edgeSet.ncard) :
    G.edgeSet.ncard ^ 3 ≤ 64 * D.indCrossingCount * Nat.card V ^ 2 := by
  by_cases hn : Nat.card V = 0
  · cases nonempty_fintype V
    have : IsEmpty V := by rwa [Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff] at hn
    have hempty : G.edgeSet = ∅ := by
      ext e; induction e using Sym2.ind with | _ u _ => exact isEmptyElim u
    simp [hempty]
  · have hn_pos : (0 : ℝ) < Nat.card V := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hm_ge : 4 * (Nat.card V : ℝ) ≤ (G.edgeSet.ncard : ℝ) := by exact_mod_cast h
    have hm_pos : (0 : ℝ) < G.edgeSet.ncard := by linarith
    let p : ℝ := 4 * (Nat.card V : ℝ) / (G.edgeSet.ncard : ℝ)
    have hp0 : 0 ≤ p := div_nonneg (by linarith) hm_pos.le
    have hp1 : p ≤ 1 := (div_le_one hm_pos).mpr hm_ge
    have hbern := bernoulli_indCrossing_ineq D hp0 hp1
    have hp_mul : p * (G.edgeSet.ncard : ℝ) = 4 * (Nat.card V : ℝ) :=
      div_mul_cancel₀ _ hm_pos.ne'
    have hmul : (G.edgeSet.ncard : ℝ) ^ 3 ≤
        64 * (D.indCrossingCount : ℝ) * (Nat.card V : ℝ) ^ 2 := by
      have hm4 : 0 < (G.edgeSet.ncard : ℝ) ^ 4 := pow_pos hm_pos 4
      have hsc : (G.edgeSet.ncard : ℝ) ^ 4 * (p ^ 2 * (G.edgeSet.ncard : ℝ) -
          3 * p * (Nat.card V : ℝ)) ≤
          (G.edgeSet.ncard : ℝ) ^ 4 * (p ^ 4 * (D.indCrossingCount : ℝ)) :=
        mul_le_mul_of_nonneg_left hbern hm4.le
      have hlhs : (G.edgeSet.ncard : ℝ) ^ 4 * (p ^ 2 * (G.edgeSet.ncard : ℝ) -
          3 * p * (Nat.card V : ℝ)) =
          4 * (Nat.card V : ℝ) ^ 2 * (G.edgeSet.ncard : ℝ) ^ 3 := by
        calc (G.edgeSet.ncard : ℝ) ^ 4 * (p ^ 2 * (G.edgeSet.ncard : ℝ) -
              3 * p * (Nat.card V : ℝ))
            = (G.edgeSet.ncard : ℝ) ^ 3 * ((p * (G.edgeSet.ncard : ℝ)) ^ 2 -
              3 * (p * (G.edgeSet.ncard : ℝ)) * (Nat.card V : ℝ)) := by ring
          _ = (G.edgeSet.ncard : ℝ) ^ 3 * ((4 * (Nat.card V : ℝ)) ^ 2 -
              3 * (4 * (Nat.card V : ℝ)) * (Nat.card V : ℝ)) := by rw [hp_mul]
          _ = 4 * (Nat.card V : ℝ) ^ 2 * (G.edgeSet.ncard : ℝ) ^ 3 := by ring
      have hrhs : (G.edgeSet.ncard : ℝ) ^ 4 * (p ^ 4 * (D.indCrossingCount : ℝ)) =
          256 * (Nat.card V : ℝ) ^ 4 * (D.indCrossingCount : ℝ) := by
        calc (G.edgeSet.ncard : ℝ) ^ 4 * (p ^ 4 * (D.indCrossingCount : ℝ))
            = (p * (G.edgeSet.ncard : ℝ)) ^ 4 * (D.indCrossingCount : ℝ) := by ring
          _ = (4 * (Nat.card V : ℝ)) ^ 4 * (D.indCrossingCount : ℝ) := by rw [hp_mul]
          _ = 256 * (Nat.card V : ℝ) ^ 4 * (D.indCrossingCount : ℝ) := by ring
      rw [hlhs, hrhs] at hsc
      have hdiv : 0 < 4 * (Nat.card V : ℝ) ^ 2 := by positivity
      nlinarith
    exact_mod_cast hmul

end IndependentCrossingLemma

end PaperLib.PlanarIncidence
