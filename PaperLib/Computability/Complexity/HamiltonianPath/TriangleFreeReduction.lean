module

public import PaperLib.Computability.Complexity.HamiltonianPath.Defs
public import PaperLib.Computability.Complexity.ThreeSAT

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-!
# Karp Reduction from 3-SAT to $s$--$t$ Hamiltonian Path and $\mathrm{NP}$-Completeness

Constructs the classical directed-to-bipartite 4-split polynomial-time Karp reduction
`Computability.threeSATToHamiltonianPath` from canonical 3-SAT (`Computability.threeSATLanguage`)
to $s$--$t$ Hamiltonian Path (`Computability.hamiltonianPathLanguage`) and its triangle-free
restriction (`Computability.triangleFreeHamiltonianPathLanguage`), establishes triangle-freeness
(`Computability.threeSATToHamiltonianPath_cliqueFree_three`) and exact soundness/completeness
(`Computability.threeSATToHamiltonianPath_mem_iff`,
`Computability.threeSATToHamiltonianPath_mem_triangleFree_iff`), proves polynomial-time
computability (`Computability.computableInPolyTime_threeSATToHamiltonianPath`), and derives
unconditional $\mathrm{NP}$-completeness and $\mathrm{P} = \mathrm{NP}$ collapse criteria for both
languages in Lean with standard axioms.

## Main declarations

- `Computability.threeSATToHamiltonianPath`, `Computability.threeSATToHamiltonianPath_def`,
  `Computability.threeSATToHamiltonianPath_numVertices`,
  `Computability.threeSATToHamiltonianPath_start`, `Computability.threeSATToHamiltonianPath_target`,
  `Computability.threeSATToHamiltonianPath_cliqueFree_three`,
  `Computability.threeSATToHamiltonianPath_mem_iff`,
  `Computability.threeSATToHamiltonianPath_mem_triangleFree_iff`,
  `Computability.computableInPolyTime_threeSATToHamiltonianPath`.
- `Computability.polyTimeManyOneReducible_threeSAT_hamiltonianPath`,
  `Computability.polyTimeManyOneReducible_threeSAT_triangleFreeHamiltonianPath`,
  `Computability.hamiltonianPathLanguage_isNPHard`,
  `Computability.hamiltonianPathLanguage_isNPComplete`,
  `Computability.inP_hamiltonianPathLanguage_iff_eq`,
  `Computability.triangleFreeHamiltonianPathLanguage_isNPHard`,
  `Computability.triangleFreeHamiltonianPathLanguage_isNPComplete`,
  `Computability.inP_triangleFreeHamiltonianPathLanguage_iff_eq`,
  `Computability.threeSATToHamiltonianPath_satWitness_mem`,
  `Computability.threeSATToHamiltonianPath_unsatWitness_not_mem`.
-/

@[expose] public section

namespace Computability

/-! ### Section 1: Generic Directed-to-Bipartite 4-Split Construction -/

private def digraphToBipartiteGraph {N : ℕ} (arc : Fin N → Fin N → Bool) :
    SimpleGraph (Fin (4 * N)) where
  Adj x y := (x.1 / 4 = y.1 / 4 ∧ (x.1 % 4 + 1 = y.1 % 4 ∨ y.1 % 4 + 1 = x.1 % 4)) ∨
    (x.1 % 4 = 3 ∧ y.1 % 4 = 0 ∧ x.1 / 4 ≠ y.1 / 4 ∧
      arc ⟨x.1 / 4, by omega⟩ ⟨y.1 / 4, by omega⟩ = true) ∨
    (y.1 % 4 = 3 ∧ x.1 % 4 = 0 ∧ y.1 / 4 ≠ x.1 / 4 ∧
      arc ⟨y.1 / 4, by omega⟩ ⟨x.1 / 4, by omega⟩ = true)
  symm := ⟨fun _ _ h ↦ h.elim (fun ⟨hd, h1⟩ ↦ Or.inl ⟨hd.symm, h1.symm⟩) (fun h ↦ Or.inr h.symm)⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨_, h1 | h2⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega⟩

private lemma digraphToBipartiteGraph_cliqueFree_three {N : ℕ} (arc : Fin N → Fin N → Bool) :
    (digraphToBipartiteGraph arc).CliqueFree 3 := by
  refine (SimpleGraph.Coloring.mk
    (fun x : Fin (4 * N) ↦ (⟨x.1 % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2))
    fun {x y} hadj ↦ ?_).colorable.cliqueFree (by simp)
  intro heq; have hmod : x.1 % 2 = y.1 % 2 := Fin.mk.inj heq
  rcases hadj with ⟨_, h1 | h2⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega

private def DirHamPath {N : ℕ} (arc : Fin N → Fin N → Bool) (s t : Fin N) : Prop :=
  ∃ (hN : 0 < N) (seq : Fin N → Fin N), Function.Bijective seq ∧ seq ⟨0, hN⟩ = s ∧
    seq ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ = t ∧
    ∀ k : ℕ, (hk : k + 1 < N) → arc (seq ⟨k, by omega⟩) (seq ⟨k + 1, hk⟩) = true

private lemma digraphToBipartiteGraph_ham_iff {N : ℕ} (arc : Fin N → Fin N → Bool) (s t : Fin N) :
    (∃ p : (digraphToBipartiteGraph arc).Walk ⟨4 * s.1, by omega⟩ ⟨4 * t.1 + 3, by omega⟩,
      p.IsHamiltonian) ↔ DirHamPath arc s t := by
  constructor
  · rintro ⟨p, hp⟩
    have hN : 0 < N := s.pos; have hlen : p.length = 4 * N - 1 := by simpa using hp.length_eq
    let g : ℕ → Fin (4 * N) := p.getVert
    have hg_inj : ∀ {i j : ℕ}, i < 4 * N → j < 4 * N → g i = g j → i = j := fun {i j} hi hj hij ↦ by
      have hpinj := p.isPath_iff_injective_get_support.mp hp.isPath
      have hi' : i < p.support.length := by rw [p.length_support, hlen]; omega
      have hj' : j < p.support.length := by rw [p.length_support, hlen]; omega
      exact Fin.mk.inj (hpinj ((p.getVert_eq_support_getElem (by omega)).symm.trans
        (hij.trans (p.getVert_eq_support_getElem (by omega)))))
    have hg_surj : ∀ x : Fin (4 * N), ∃ i < 4 * N, g i = x := fun x ↦ by
      obtain ⟨i, hi_eq, _⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp (hp.mem_support x)
      exact ⟨i, by omega, hi_eq⟩
    have hg0 : g 0 = ⟨4 * s.1, by omega⟩ := p.getVert_zero
    have hg_end : g (4 * N - 1) = ⟨4 * t.1 + 3, by omega⟩ := by rw [← hlen]; exact p.getVert_length
    have hg_adj : ∀ {i : ℕ}, i + 1 < 4 * N → (digraphToBipartiteGraph arc).Adj (g i) (g (i + 1)) :=
      fun {i} hi ↦ p.adj_getVert_succ (by omega)
    have hdeg12 : ∀ (off : ℕ) (_ : off = 1 ∨ off = 2) (u : Fin N) (y : Fin (4 * N)),
        (digraphToBipartiteGraph arc).Adj ⟨4 * u.1 + off, by omega⟩ y →
          y = ⟨4 * u.1 + (off - 1), by omega⟩ ∨ y = ⟨4 * u.1 + (off + 1), by omega⟩ := by
      intro off hoff u y h; rcases h with ⟨hdiv, h1 | h2⟩ | ⟨h3, _⟩ | ⟨_, h0, _⟩ <;>
        [right; left; (dsimp at h3; omega); (dsimp at h0; omega)] <;>
        exact Fin.ext (by dsimp at *; omega)
    have hfill : ∀ k : ℕ, k < N → (g (4 * k)).1 % 4 = 0 → (∀ m < k, (g (4 * m + 3)).1 % 4 = 3) →
        (g (4 * k + 1)).1 = (g (4 * k)).1 + 1 ∧ (g (4 * k + 2)).1 = (g (4 * k)).1 + 2 ∧
        (g (4 * k + 3)).1 = (g (4 * k)).1 + 3 := by
      intro k hk hmod hprev; let u : Fin N := ⟨(g (4 * k)).1 / 4, by omega⟩
      have hgu : g (4 * k) = ⟨4 * u.1, by omega⟩ := Fin.ext (by dsimp [u]; omega)
      obtain ⟨i, hi_lt, hi_eq⟩ := hg_surj ⟨4 * u.1 + 1, by omega⟩
      have hi0 : i ≠ 0 := fun h ↦ by
        subst h; rw [hg0] at hi_eq; have := congrArg Fin.val hi_eq; dsimp at this; omega
      have hi_end : i ≠ 4 * N - 1 := fun h ↦ by
        subst h; rw [hg_end] at hi_eq; have := congrArg Fin.val hi_eq; dsimp at this; omega
      have hadj_prev := hdeg12 1 (Or.inl rfl) u (g (i - 1))
        (by rw [← hi_eq, show i = i - 1 + 1 by omega]; exact (hg_adj (by omega)).symm)
      have hadj_next := hdeg12 1 (Or.inl rfl) u (g (i + 1))
        (hi_eq ▸ hg_adj (by omega : i + 1 < 4 * N))
      have hprev_or_next : i - 1 = 4 * k ∨ i + 1 = 4 * k := by
        rcases hadj_prev with h | h
        · left; exact hg_inj (by omega) (by omega) (h.trans hgu.symm)
        · rcases hadj_next with h2 | h2
          · right; exact hg_inj (by omega) (by omega) (h2.trans hgu.symm)
          · have heq := hg_inj (by omega) (by omega) (h.trans h2.symm); omega
      have hi_val : i = 4 * k + 1 := by
        rcases hprev_or_next with h | h; · omega
        · cases k with | zero => omega | succ k' =>
            have hi3 : i = 4 * k' + 3 := by omega
            have hm3 := hprev k' (by omega); rw [← hi3, hi_eq] at hm3; dsimp at hm3; omega
      subst hi_val; have hg1 : g (4 * k + 1) = ⟨4 * u.1 + 1, by omega⟩ := hi_eq
      have hg2 : g (4 * k + 2) = ⟨4 * u.1 + 2, by omega⟩ := by
        rcases hdeg12 1 (Or.inl rfl) u (g (4 * k + 2)) (hg1 ▸ hg_adj (by omega)) with h | h <;>
          [exact absurd (hg_inj (by omega) (by omega) (h.trans hgu.symm)) (by omega); exact h]
      have hg3 : g (4 * k + 3) = ⟨4 * u.1 + 3, by omega⟩ := by
        rcases hdeg12 2 (Or.inr rfl) u (g (4 * k + 3)) (hg2 ▸ hg_adj (by omega)) with h | h <;>
          [exact absurd (hg_inj (by omega) (by omega) (h.trans hg1.symm)) (by omega); exact h]
      exact ⟨by rw [hg1, hgu], by rw [hg2, hgu], by rw [hg3, hgu]⟩
    have hblock : ∀ k : ℕ, k < N →
        (g (4 * k)).1 % 4 = 0 ∧ (g (4 * k + 1)).1 = (g (4 * k)).1 + 1 ∧
        (g (4 * k + 2)).1 = (g (4 * k)).1 + 2 ∧ (g (4 * k + 3)).1 = (g (4 * k)).1 + 3 := by
      intro k hk; induction k using Nat.strong_induction_on with | ind k ih =>
        cases k with
        | zero => have h0m : (g 0).1 % 4 = 0 := by rw [hg0]; dsimp; omega
                  exact ⟨h0m, hfill 0 hk h0m (fun _ hm ↦ absurd hm (Nat.not_lt_zero _))⟩
        | succ k' =>
          obtain ⟨hk0, _, hk2, hk3⟩ := ih k' (by omega) (by omega)
          have hadj := hg_adj (by omega : 4 * k' + 3 + 1 < 4 * N)
          rw [show 4 * k' + 3 + 1 = 4 * (k' + 1) by omega] at hadj
          have h4mod : (g (4 * (k' + 1))).1 % 4 = 0 := by
            rcases hadj with ⟨_, h1 | h2⟩ | ⟨_, h0, _⟩ | ⟨_, h0, _⟩ <;> try exact h0
            · omega
            · have : (g (4 * (k' + 1))).1 = (g (4 * k' + 2)).1 := by omega
              exact absurd (hg_inj (by omega) (by omega) (Fin.ext this)) (by omega)
            · omega
          exact ⟨h4mod, hfill (k' + 1) hk h4mod fun m hm ↦ by
            obtain ⟨hm0, _, _, hm3⟩ := ih m (by omega) (by omega); omega⟩
    let seq : Fin N → Fin N := fun k ↦ ⟨(g (4 * k.1)).1 / 4, by omega⟩
    have hseq_inj : Function.Injective seq := fun k₁ k₂ h ↦ by
      have hm1 := (hblock k₁.1 k₁.2).1; have hm2 := (hblock k₂.1 k₂.2).1
      have hv : (g (4 * k₁.1)).1 = (g (4 * k₂.1)).1 := by
        have := congrArg Fin.val h; dsimp [seq] at this; omega
      exact Fin.ext (by have := hg_inj (by omega) (by omega) (Fin.ext hv); omega)
    refine ⟨hN, seq, (Fintype.bijective_iff_injective_and_card seq).mpr ⟨hseq_inj, rfl⟩,
      Fin.ext (by simp [seq, hg0]), ?_, fun k hk ↦ ?_⟩
    · have hb := hblock (N - 1) (by omega); have hge := hb.2.2.2
      rw [show 4 * (N - 1) + 3 = 4 * N - 1 by omega, hg_end] at hge
      dsimp at hge; exact Fin.ext (by dsimp [seq]; omega)
    · obtain ⟨hk0, _, hk2, hk3⟩ := hblock k (by omega)
      have hadj := hg_adj (by omega : 4 * k + 3 + 1 < 4 * N)
      rw [show 4 * k + 3 + 1 = 4 * (k + 1) by omega] at hadj
      rcases hadj with ⟨_, h1 | h2⟩ | ⟨_, _, _, harc⟩ | ⟨_, _, _⟩ <;> try omega
      · have : (g (4 * (k + 1))).1 = (g (4 * k + 2)).1 := by omega
        exact absurd (hg_inj (by omega) (by omega) (Fin.ext this)) (by omega)
      · have hdiv1 : (g (4 * k + 3)).1 / 4 = (g (4 * k)).1 / 4 := by omega
        simpa [seq, hdiv1] using harc
  · rintro ⟨hN, seq, hseq_bij, hseq0, hseq_end, harc⟩
    let f : Fin (4 * N) → Fin (4 * N) := fun idx ↦
      ⟨4 * (seq ⟨idx.1 / 4, by omega⟩).1 + idx.1 % 4, by omega⟩
    have hf_inj : Function.Injective f := fun x y hxy ↦ by
      have hv := congrArg Fin.val hxy; dsimp [f] at hv
      have hdiv : x.1 / 4 = y.1 / 4 := congrArg Fin.val (hseq_bij.injective (Fin.ext (by omega) :
        seq ⟨x.1 / 4, by omega⟩ = seq ⟨y.1 / 4, by omega⟩))
      exact Fin.ext (by omega)
    have hf_adj : ∀ i : ℕ, (hi : i + 1 < 4 * N) →
        (digraphToBipartiteGraph arc).Adj (f ⟨i, by omega⟩) (f ⟨i + 1, hi⟩) := fun i hi ↦ by
      by_cases hr : i % 4 = 3
      · right; left; have hq1 : (i + 1) / 4 = i / 4 + 1 := by omega
        have hne_seq : (seq ⟨i / 4, by omega⟩).1 ≠ (seq ⟨i / 4 + 1, by omega⟩).1 := fun h ↦
          Fin.ne_of_val_ne (by omega : i / 4 ≠ i / 4 + 1) (hseq_bij.injective (Fin.ext h))
        have hdiv0 : (f ⟨i, by omega⟩).1 / 4 = (seq ⟨i / 4, by omega⟩).1 := by dsimp [f]; omega
        have hdiv1 : (f ⟨i + 1, hi⟩).1 / 4 = (seq ⟨i / 4 + 1, by omega⟩).1 := by
          dsimp [f]; rw [show (⟨(i + 1) / 4, by omega⟩ : Fin N) = ⟨i / 4 + 1, by omega⟩ from
            Fin.ext hq1]; omega
        refine ⟨by dsimp [f]; omega, by dsimp [f]; omega, by rw [hdiv0, hdiv1]; exact hne_seq, ?_⟩
        rw [show (⟨(f ⟨i, by omega⟩).1 / 4, by omega⟩ : Fin N) = seq ⟨i / 4, by omega⟩
            from Fin.ext hdiv0,
          show (⟨(f ⟨i + 1, hi⟩).1 / 4, by omega⟩ : Fin N) = seq ⟨i / 4 + 1, by omega⟩
            from Fin.ext hdiv1]; exact harc (i / 4) (by omega)
      · left; refine ⟨by dsimp [f]; rw [show (⟨(i + 1) / 4, by omega⟩ : Fin N) = ⟨i / 4, by omega⟩
            from Fin.ext (by dsimp; omega)]; omega, Or.inl (by dsimp [f]; omega)⟩
    have h0add : (⟨0 + (4 * N - 1), by omega⟩ : Fin (4 * N)) = ⟨4 * N - 1, by omega⟩ :=
      Fin.ext (Nat.zero_add _)
    refine ⟨(walkOfFun f hf_adj 0 (4 * N - 1) (by omega)).copy
      (Fin.ext (by simp [f, hseq0])) ((congrArg f h0add).trans (Fin.ext (by
        dsimp [f]; rw [show (⟨(4 * N - 1) / 4, by omega⟩ : Fin N) = ⟨N - 1, by omega⟩ from
          Fin.ext (by dsimp; omega), hseq_end]; omega))), ?_⟩
    rw [SimpleGraph.Walk.isHamiltonian_copy]
    exact isHamiltonian_walkOfFun (by omega) f
      ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩) hf_adj

/-! ### Section 2: 3-SAT to Hamiltonian Path Reduction and Soundness/Completeness -/

private def clauseSlotVar (Φ : ThreeSATInstance) (j r : ℕ) : ℕ :=
  if r = 0 then clauseLit1Var Φ j else if r = 1 then clauseLit2Var Φ j else clauseLit3Var Φ j

private def clauseSlotPol (Φ : ThreeSATInstance) (j r : ℕ) : Bool :=
  if r = 0 then clauseLit1Pol Φ j else if r = 1 then clauseLit2Pol Φ j else clauseLit3Pol Φ j

private lemma clauseSlotVar_lt {Φ : ThreeSATInstance} {j : ℕ} (hj : j < Φ.clauses.length)
    (r : ℕ) : clauseSlotVar Φ j r < Φ.numVars := by
  by_cases hr0 : r = 0 <;> [simp [clauseSlotVar, hr0, hj];
    (by_cases hr1 : r = 1 <;> simp [clauseSlotVar, hr0, hr1, hj])]

private lemma clause_satisfies_of_slot {Φ : ThreeSATInstance} {j : ℕ} (hj : j < Φ.clauses.length)
    (r : ℕ) (τ : Fin Φ.numVars → Bool)
    (h : τ ⟨clauseSlotVar Φ j r, clauseSlotVar_lt hj r⟩ = clauseSlotPol Φ j r) :
    (Φ.clauses[j]'hj).Satisfies τ := by
  rw [ThreeSATClause.satisfies_iff]; by_cases hr0 : r = 0
  · left; simpa [clauseSlotVar, clauseSlotPol, hr0, hj] using h
  · by_cases hr1 : r = 1
    · right; left; simpa [clauseSlotVar, clauseSlotPol, hr0, hr1, hj] using h
    · right; right; simpa [clauseSlotVar, clauseSlotPol, hr0, hr1, hj] using h

private lemma exists_slot_of_clause_satisfies {Φ : ThreeSATInstance} {j : ℕ}
    (hj : j < Φ.clauses.length) {τ : Fin Φ.numVars → Bool}
    (hsat : (Φ.clauses[j]'hj).Satisfies τ) :
    ∃ r : Fin 3, τ ⟨clauseSlotVar Φ j r.1, clauseSlotVar_lt hj r.1⟩ = clauseSlotPol Φ j r.1 := by
  rw [ThreeSATClause.satisfies_iff] at hsat; rcases hsat with h | h | h
  · exact ⟨0, by simpa [clauseSlotVar, clauseSlotPol, hj] using h⟩
  · exact ⟨1, by simpa [clauseSlotVar, clauseSlotPol, hj] using h⟩
  · exact ⟨2, by simpa [clauseSlotVar, clauseSlotPol, hj] using h⟩

private def slotMatch (Φ : ThreeSATInstance) (j i b r : ℕ) (isToClause : Bool) : Bool :=
  decide (i = clauseSlotVar Φ j r) &&
    decide (b = 3 * (3 * j + r) + (if clauseSlotPol Φ j r == isToClause then 2 else 3))

private def threeSATDirArc (Φ : ThreeSATInstance) (u v : ℕ) : Bool :=
  let n := Φ.numVars; let m := Φ.clauses.length; let K := 9 * m + 3
  let spBase := n + 1; let clBase := spBase + n * K
  let bU := (u - spBase) % K; let iU := (u - spBase) / K
  let bV := (v - spBase) % K; let iV := (v - spBase) / K
  (decide (u < n) && (decide (v = spBase + u * K) || decide (v = spBase + u * K + (K - 1)))) ||
  ((decide (spBase ≤ u) && decide (u < clBase)) && (decide (bU = 0) || decide (bU = K - 1)) &&
    decide (v = iU + 1)) ||
  ((decide (spBase ≤ u) && decide (u < clBase)) && ((decide (bU + 1 < K) && decide (v = u + 1)) ||
    (decide (0 < bU) && decide (v = u - 1)))) ||
  ((decide (spBase ≤ u) && decide (u < clBase) && decide (clBase ≤ v) &&
    decide (v < clBase + m)) && (slotMatch Φ (v - clBase) iU bU 0 true ||
    slotMatch Φ (v - clBase) iU bU 1 true || slotMatch Φ (v - clBase) iU bU 2 true)) ||
  ((decide (clBase ≤ u) && decide (u < clBase + m) && decide (spBase ≤ v) &&
    decide (v < clBase)) && (slotMatch Φ (u - clBase) iV bV 0 false ||
    slotMatch Φ (u - clBase) iV bV 1 false || slotMatch Φ (u - clBase) iV bV 2 false))

private def threeSATNumDirVerts (Φ : ThreeSATInstance) : ℕ :=
  (Φ.numVars + 1) + Φ.numVars * (9 * Φ.clauses.length + 3) + Φ.clauses.length

/-- Karp's polynomial-time reduction mapping a 3-SAT instance `Φ` with `n = Φ.numVars` variables
and `m = Φ.clauses.length` clauses to a triangle-free (bipartite) $s$--$t$ Hamiltonian Path
instance on `4 * ((n + 1) + n * (9 * m + 3) + m)` vertices, with `s = 0` and `t = 4 * n + 3`. -/
def threeSATToHamiltonianPath (Φ : ThreeSATInstance) : HamiltonianPathInstance :=
  let n := Φ.numVars; let m := Φ.clauses.length; let K := 9 * m + 3
  let spBase := n + 1; let clBase := spBase + n * K; let N := clBase + m
  let vOf (j r : ℕ) := if r = 0 then clauseLit1Var Φ j else if r = 1 then clauseLit2Var Φ j else
    clauseLit3Var Φ j
  let pOf (j r : ℕ) := if r = 0 then clauseLit1Pol Φ j else if r = 1 then clauseLit2Pol Φ j else
    clauseLit3Pol Φ j
  let ms (j i b r : ℕ) (c : Bool) := decide (i = vOf j r) &&
    decide (b = 3 * (3 * j + r) + (if pOf j r == c then 2 else 3))
  let dir (u v : ℕ) :=
    (decide (u < n) && (decide (v = spBase + u * K) || decide (v = spBase + u * K + (K - 1)))) ||
    ((decide (spBase ≤ u) && decide (u < clBase)) && (decide ((u - spBase) % K = 0) ||
      decide ((u - spBase) % K = K - 1)) && decide (v = (u - spBase) / K + 1)) ||
    ((decide (spBase ≤ u) && decide (u < clBase)) && ((decide ((u - spBase) % K + 1 < K) &&
      decide (v = u + 1)) || (decide (0 < (u - spBase) % K) && decide (v = u - 1)))) ||
    ((decide (spBase ≤ u) && decide (u < clBase) && decide (clBase ≤ v) &&
      decide (v < clBase + m)) && (ms (v - clBase) ((u - spBase) / K) ((u - spBase) % K) 0 true ||
      ms (v - clBase) ((u - spBase) / K) ((u - spBase) % K) 1 true ||
      ms (v - clBase) ((u - spBase) / K) ((u - spBase) % K) 2 true)) ||
    ((decide (clBase ≤ u) && decide (u < clBase + m) && decide (spBase ≤ v) &&
      decide (v < clBase)) && (ms (u - clBase) ((v - spBase) / K) ((v - spBase) % K) 0 false ||
      ms (u - clBase) ((v - spBase) / K) ((v - spBase) % K) 1 false ||
      ms (u - clBase) ((v - spBase) / K) ((v - spBase) % K) 2 false))
  ((⟨4 * N,
    { Adj := fun x y ↦ (x.1 / 4 = y.1 / 4 ∧ (x.1 % 4 + 1 = y.1 % 4 ∨ y.1 % 4 + 1 = x.1 % 4)) ∨
        (x.1 % 4 = 3 ∧ y.1 % 4 = 0 ∧ x.1 / 4 ≠ y.1 / 4 ∧ dir (x.1 / 4) (y.1 / 4) = true) ∨
        (y.1 % 4 = 3 ∧ x.1 % 4 = 0 ∧ y.1 / 4 ≠ x.1 / 4 ∧ dir (y.1 / 4) (x.1 / 4) = true)
      symm := ⟨fun _ _ h ↦ h.elim (fun ⟨hd, h1⟩ ↦ Or.inl ⟨hd.symm, h1.symm⟩)
        (fun h ↦ Or.inr h.symm)⟩
      loopless := ⟨fun _ h ↦ by rcases h with ⟨_, h1 | h2⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega⟩ }⟩,
    0), 4 * n + 3)

lemma threeSATToHamiltonianPath_def (Φ : ThreeSATInstance) : threeSATToHamiltonianPath Φ =
    (let n := Φ.numVars; let m := Φ.clauses.length; let K := 9 * m + 3
     let spBase := n + 1; let clBase := spBase + n * K; let N := clBase + m
     let vOf (j r : ℕ) := if r = 0 then clauseLit1Var Φ j else if r = 1 then clauseLit2Var Φ j
       else clauseLit3Var Φ j
     let pOf (j r : ℕ) := if r = 0 then clauseLit1Pol Φ j else if r = 1 then clauseLit2Pol Φ j
       else clauseLit3Pol Φ j
     let ms (j i b r : ℕ) (c : Bool) := decide (i = vOf j r) &&
       decide (b = 3 * (3 * j + r) + (if pOf j r == c then 2 else 3))
     let dir (u v : ℕ) :=
       (decide (u < n) && (decide (v = spBase + u * K) ||
         decide (v = spBase + u * K + (K - 1)))) ||
       ((decide (spBase ≤ u) && decide (u < clBase)) && (decide ((u - spBase) % K = 0) ||
         decide ((u - spBase) % K = K - 1)) && decide (v = (u - spBase) / K + 1)) ||
       ((decide (spBase ≤ u) && decide (u < clBase)) && ((decide ((u - spBase) % K + 1 < K) &&
         decide (v = u + 1)) || (decide (0 < (u - spBase) % K) && decide (v = u - 1)))) ||
       ((decide (spBase ≤ u) && decide (u < clBase) && decide (clBase ≤ v) &&
         decide (v < clBase + m)) && (ms (v - clBase) ((u - spBase) / K) ((u - spBase) % K) 0 true
         || ms (v - clBase) ((u - spBase) / K) ((u - spBase) % K) 1 true ||
         ms (v - clBase) ((u - spBase) / K) ((u - spBase) % K) 2 true)) ||
       ((decide (clBase ≤ u) && decide (u < clBase + m) && decide (spBase ≤ v) &&
         decide (v < clBase)) && (ms (u - clBase) ((v - spBase) / K) ((v - spBase) % K) 0 false
         || ms (u - clBase) ((v - spBase) / K) ((v - spBase) % K) 1 false ||
         ms (u - clBase) ((v - spBase) / K) ((v - spBase) % K) 2 false))
     let G : SimpleGraph (Fin (4 * N)) :=
       { Adj := fun x y ↦ (x.1 / 4 = y.1 / 4 ∧ (x.1 % 4 + 1 = y.1 % 4 ∨ y.1 % 4 + 1 = x.1 % 4)) ∨
           (x.1 % 4 = 3 ∧ y.1 % 4 = 0 ∧ x.1 / 4 ≠ y.1 / 4 ∧ dir (x.1 / 4) (y.1 / 4) = true) ∨
           (y.1 % 4 = 3 ∧ x.1 % 4 = 0 ∧ y.1 / 4 ≠ x.1 / 4 ∧ dir (y.1 / 4) (x.1 / 4) = true)
         symm := ⟨fun _ _ h ↦ h.elim (fun ⟨hd, h1⟩ ↦ Or.inl ⟨hd.symm, h1.symm⟩)
           (fun h ↦ Or.inr h.symm)⟩
         loopless := ⟨fun _ h ↦ by rcases h with ⟨_, h1 | h2⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega⟩ }
     ((⟨4 * N, G⟩, 0), 4 * n + 3)) := rfl

@[simp, grind =] lemma threeSATToHamiltonianPath_numVertices (Φ : ThreeSATInstance) :
    (threeSATToHamiltonianPath Φ).1.1.1 =
      4 * ((Φ.numVars + 1) + Φ.numVars * (9 * Φ.clauses.length + 3) + Φ.clauses.length) := rfl

@[simp, grind =] lemma threeSATToHamiltonianPath_start (Φ : ThreeSATInstance) :
    (threeSATToHamiltonianPath Φ).1.2 = 0 := rfl

@[simp, grind =] lemma threeSATToHamiltonianPath_target (Φ : ThreeSATInstance) :
    (threeSATToHamiltonianPath Φ).2 = 4 * Φ.numVars + 3 := rfl

/-- Every graph produced by `threeSATToHamiltonianPath` is triangle-free (`CliqueFree 3`). -/
theorem threeSATToHamiltonianPath_cliqueFree_three (Φ : ThreeSATInstance) :
    (threeSATToHamiltonianPath Φ).1.1.2.CliqueFree 3 := by
  change (digraphToBipartiteGraph (N := threeSATNumDirVerts Φ)
    (fun u v ↦ threeSATDirArc Φ u.1 v.1)).CliqueFree 3
  exact digraphToBipartiteGraph_cliqueFree_three _

private def spV (Φ : ThreeSATInstance) (i b : ℕ) : ℕ :=
  (Φ.numVars + 1) + i * (9 * Φ.clauses.length + 3) + b

private def clV (Φ : ThreeSATInstance) (j : ℕ) : ℕ :=
  (Φ.numVars + 1) + Φ.numVars * (9 * Φ.clauses.length + 3) + j

private lemma spV_lt_clBase {Φ : ThreeSATInstance} {i b : ℕ} (hi : i < Φ.numVars)
    (hb : b < 9 * Φ.clauses.length + 3) :
    spV Φ i b < (Φ.numVars + 1) + Φ.numVars * (9 * Φ.clauses.length + 3) := by
  have hmul := Nat.mul_le_mul_right (9 * Φ.clauses.length + 3) hi
  rw [Nat.add_one_mul] at hmul; dsimp [spV]; omega

private lemma spV_lt {Φ : ThreeSATInstance} {i b : ℕ} (hi : i < Φ.numVars)
    (hb : b < 9 * Φ.clauses.length + 3) : spV Φ i b < threeSATNumDirVerts Φ := by
  have := spV_lt_clBase hi hb; dsimp [threeSATNumDirVerts]; omega

private lemma clV_lt {Φ : ThreeSATInstance} {j : ℕ} (hj : j < Φ.clauses.length) :
    clV Φ j < threeSATNumDirVerts Φ := by dsimp [clV, threeSATNumDirVerts]; omega

private lemma sp_div (n m i b : ℕ) (hb : b < 9 * m + 3) :
    ((n + 1) + i * (9 * m + 3) + b - (n + 1)) / (9 * m + 3) = i := by
  rw [show (n + 1) + i * (9 * m + 3) + b - (n + 1) = i * (9 * m + 3) + b by omega,
    Nat.mul_comm, Nat.mul_add_div (by omega : 0 < 9 * m + 3), Nat.div_eq_of_lt hb, add_zero]

private lemma sp_mod (n m i b : ℕ) (hb : b < 9 * m + 3) :
    ((n + 1) + i * (9 * m + 3) + b - (n + 1)) % (9 * m + 3) = b := by
  rw [show (n + 1) + i * (9 * m + 3) + b - (n + 1) = i * (9 * m + 3) + b by omega,
    Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]

private lemma sp_inj {n m i₁ b₁ i₂ b₂ : ℕ} (hb₁ : b₁ < 9 * m + 3) (hb₂ : b₂ < 9 * m + 3)
    (h : (n + 1) + i₁ * (9 * m + 3) + b₁ = (n + 1) + i₂ * (9 * m + 3) + b₂) :
    i₁ = i₂ ∧ b₁ = b₂ :=
  ⟨by have := congrArg (fun x ↦ (x - (n + 1)) / (9 * m + 3)) h
      rwa [sp_div _ _ _ _ hb₁, sp_div _ _ _ _ hb₂] at this,
   by have := congrArg (fun x ↦ (x - (n + 1)) % (9 * m + 3)) h
      rwa [sp_mod _ _ _ _ hb₁, sp_mod _ _ _ _ hb₂] at this⟩

private lemma isChain_append_of_last_head {α : Type*} {R : α → α → Prop} :
    ∀ {L₁ L₂ : List α} (h₁ : L₁ ≠ []) (h₂ : L₂ ≠ []),
      L₁.IsChain R → L₂.IsChain R → R (L₁.getLast h₁) (L₂.head h₂) → (L₁ ++ L₂).IsChain R
  | [], _, h₁, _, _, _, _ => (h₁ rfl).elim
  | [_], _ :: _, _, _, _, hc₂, hlink => List.isChain_cons_cons.mpr ⟨hlink, hc₂⟩
  | _ :: x :: xs, L₂, _, h₂, hc₁, hc₂, hlink => by
    obtain ⟨hax, hxs⟩ := List.isChain_cons_cons.mp hc₁
    exact List.isChain_cons_cons.mpr ⟨hax, isChain_append_of_last_head
      (List.cons_ne_nil x xs) h₂ hxs hc₂ hlink⟩

private lemma isChain_flatMap_range {α : Type*} {R : α → α → Prop} (k : ℕ)
    (g : ℕ → List α) (hne : ∀ q < k, g q ≠ []) (hc : ∀ q < k, (g q).IsChain R)
    (hlink : ∀ q (hq : q + 1 < k),
      R ((g q).getLast (hne q (by omega))) ((g (q + 1)).head (hne (q + 1) hq))) :
    ((List.range k).flatMap g).IsChain R := by
  induction k with | zero => simp | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    cases k with | zero => simpa using hc 0 (by omega) | succ k' =>
      have hne_prev : (List.range (k' + 1)).flatMap g ≠ [] := by
        rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil]; exact List.append_ne_nil_of_right_ne_nil _ (hne k' (by omega))
      refine isChain_append_of_last_head hne_prev (hne (k' + 1) (by omega))
        (ih (fun q hq ↦ hne q (by omega)) (fun q hq ↦ hc q (by omega))
          (fun q hq ↦ hlink q (by omega))) (hc (k' + 1) (by omega)) ?_
      have hlast : ((List.range (k' + 1)).flatMap g).getLast hne_prev =
          (g k').getLast (hne k' (by omega)) := by
        simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil]; exact List.getLast_append_of_ne_nil _ (hne k' (by omega))
      rw [hlast]; exact hlink k' (by omega)

private lemma flatMap_range_ne_nil {α : Type*} {k : ℕ} (hk : 0 < k) (g : ℕ → List α)
    (h0 : g 0 ≠ []) : (List.range k).flatMap g ≠ [] := by
  rw [show k = 1 + (k - 1) by omega, List.range_add, List.flatMap_append, List.range_one,
    List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact List.append_ne_nil_of_left_ne_nil h0 _

private lemma flatMap_range_head {α : Type*} {k : ℕ} (hk : 0 < k) (g : ℕ → List α)
    (h0 : g 0 ≠ []) (hne : (List.range k).flatMap g ≠ []) :
    ((List.range k).flatMap g).head hne = (g 0).head h0 := by
  rw [List.head_eq_getElem, List.head_eq_getElem]
  have hlen : 0 < (g 0).length := List.length_pos_of_ne_nil h0
  have h1 : ((List.range k).flatMap g)[0]? = some ((g 0)[0]'hlen) := by
    rw [show k = 1 + (k - 1) by omega, List.range_add, List.flatMap_append, List.range_one,
      List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.getElem?_append_left hlen, List.getElem?_eq_getElem hlen]
  exact Option.some.inj ((List.getElem?_eq_getElem (List.length_pos_of_ne_nil hne)).symm.trans h1)

private lemma flatMap_range_getLast {α : Type*} {k : ℕ} (hk : 0 < k) (g : ℕ → List α)
    (hL : g (k - 1) ≠ []) (hne : (List.range k).flatMap g ≠ []) :
    ((List.range k).flatMap g).getLast hne = (g (k - 1)).getLast hL := by
  cases k with | zero => omega | succ k' =>
    have heq : (List.range (k' + 1)).flatMap g = (List.range k').flatMap g ++ g k' := by
      simp [List.range_succ, List.flatMap_append]
    have hcongr : ∀ {l₁ l₂ : List α} (h : l₁ = l₂) (h₁ : l₁ ≠ []),
        l₁.getLast h₁ = l₂.getLast (h ▸ h₁) := by rintro l _ rfl _; rfl
    exact (hcongr heq hne).trans (List.getLast_append_of_ne_nil _ hL)

private lemma threeSATDirArc_sp_sp {Φ : ThreeSATInstance} {i b₁ b₂ : ℕ}
    (hi : i < Φ.numVars) (hb₁ : b₁ < 9 * Φ.clauses.length + 3)
    (hb₂ : b₂ < 9 * Φ.clauses.length + 3) (hadj : b₁ + 1 = b₂ ∨ b₂ + 1 = b₁) :
    threeSATDirArc Φ (spV Φ i b₁) (spV Φ i b₂) = true := by
  have hlt := spV_lt_clBase hi hb₁
  simp only [threeSATDirArc, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  left; left; right; refine ⟨⟨by dsimp [spV]; omega, hlt⟩, ?_⟩
  dsimp only [spV]; rw [sp_mod _ _ _ _ hb₁]
  rcases hadj with h | h <;> [left; right] <;> exact ⟨by omega, by omega⟩

private lemma threeSATDirArc_hub_sp {Φ : ThreeSATInstance} {i b : ℕ}
    (hi : i < Φ.numVars) (hb : b = 0 ∨ b = 9 * Φ.clauses.length + 2) :
    threeSATDirArc Φ i (spV Φ i b) = true := by
  simp only [threeSATDirArc, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  left; left; left; left; refine ⟨hi, ?_⟩
  dsimp only [spV]; rcases hb with rfl | rfl <;> [left; right] <;> omega

private lemma threeSATDirArc_sp_hub {Φ : ThreeSATInstance} {i b : ℕ}
    (hi : i < Φ.numVars) (hb : b = 0 ∨ b = 9 * Φ.clauses.length + 2) :
    threeSATDirArc Φ (spV Φ i b) (i + 1) = true := by
  have hbK : b < 9 * Φ.clauses.length + 3 := by rcases hb with rfl | rfl <;> omega
  have hlt := spV_lt_clBase hi hbK
  simp only [threeSATDirArc, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  left; left; left; right; dsimp only [spV]; rw [sp_div _ _ _ _ hbK, sp_mod _ _ _ _ hbK]
  refine ⟨⟨⟨by omega, hlt⟩, ?_⟩, rfl⟩; rcases hb with rfl | rfl <;> [left; right] <;> omega

private lemma threeSATDirArc_cl_edge {Φ : ThreeSATInstance} {j r : ℕ}
    (hj : j < Φ.clauses.length) (hr : r < 3) (isToClause : Bool) :
    let i := clauseSlotVar Φ j r
    let b := 3 * (3 * j + r) + (if clauseSlotPol Φ j r == isToClause then 2 else 3)
    threeSATDirArc Φ (if isToClause then spV Φ i b else clV Φ j)
      (if isToClause then clV Φ j else spV Φ i b) = true := by
  intro i b; have hi : i < Φ.numVars := clauseSlotVar_lt hj r
  have hbK : b < 9 * Φ.clauses.length + 3 := by
    dsimp [b]; cases clauseSlotPol Φ j r <;> cases isToClause <;> simp <;> omega
  have hlt := spV_lt_clBase hi hbK
  have hslot : slotMatch Φ j i b r isToClause = true := by
    simp only [slotMatch, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨rfl, rfl⟩
  cases isToClause <;> simp only [Bool.false_eq_true, ↓reduceIte, threeSATDirArc, Bool.or_eq_true,
    Bool.and_eq_true, decide_eq_true_eq]
  · right; refine ⟨⟨⟨⟨by dsimp [clV]; omega, by dsimp [clV]; omega⟩,
        by dsimp [spV]; omega⟩, hlt⟩, ?_⟩
    dsimp only [clV, spV]; rw [show Φ.numVars + 1 + Φ.numVars * (9 * Φ.clauses.length + 3) + j -
        (Φ.numVars + 1 + Φ.numVars * (9 * Φ.clauses.length + 3)) = j by omega,
      sp_div _ _ _ _ hbK, sp_mod _ _ _ _ hbK]
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl <;> simp [hslot]
  · left; right; refine ⟨⟨⟨⟨by dsimp [spV]; omega, hlt⟩, by dsimp [clV]; omega⟩,
      by dsimp [clV]; omega⟩, ?_⟩
    dsimp only [clV, spV]; rw [show Φ.numVars + 1 + Φ.numVars * (9 * Φ.clauses.length + 3) + j -
        (Φ.numVars + 1 + Φ.numVars * (9 * Φ.clauses.length + 3)) = j by omega,
      sp_div _ _ _ _ hbK, sp_mod _ _ _ _ hbK]
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl <;> simp [hslot]

private lemma threeSATToHamiltonianPath_dir_complete (Φ : ThreeSATInstance)
    (hΦ : Φ ∈ threeSATLanguage) :
    DirHamPath (N := threeSATNumDirVerts Φ) (fun u v ↦ threeSATDirArc Φ u.1 v.1)
      ⟨0, by dsimp [threeSATNumDirVerts]; omega⟩
      ⟨Φ.numVars, by dsimp [threeSATNumDirVerts]; omega⟩ := by
  rw [mem_threeSATLanguage_iff, ThreeSATInstance.isSatisfiable_iff] at hΦ
  obtain ⟨τ, hτ⟩ := hΦ; classical
  let n := Φ.numVars; let m := Φ.clauses.length; let K := 9 * m + 3; let N := threeSATNumDirVerts Φ
  let pickR : Fin m → Fin 3 := fun j ↦ Classical.choose (exists_slot_of_clause_satisfies j.2
    (hτ (Φ.clauses[j.1]'j.2) (List.getElem_mem j.2)))
  have hpickR : ∀ j : Fin m, τ ⟨clauseSlotVar Φ j.1 (pickR j).1,
      clauseSlotVar_lt j.2 (pickR j).1⟩ = clauseSlotPol Φ j.1 (pickR j).1 := fun j ↦
    Classical.choose_spec (exists_slot_of_clause_satisfies j.2
      (hτ (Φ.clauses[j.1]'j.2) (List.getElem_mem j.2)))
  let det (i q : ℕ) : Bool := if hq : q < 3 * m then
    decide (q % 3 = (pickR ⟨q / 3, by omega⟩).1 ∧ clauseSlotVar Φ (q / 3) (q % 3) = i) else false
  let seg (i q : ℕ) : List ℕ :=
    if det i q then [spV Φ i (3 * q + 1), spV Φ i (3 * q + 2), clV Φ (q / 3), spV Φ i (3 * q + 3)]
    else [spV Φ i (3 * q + 1), spV Φ i (3 * q + 2), spV Φ i (3 * q + 3)]
  let mid (i : ℕ) : List ℕ := [spV Φ i 0] ++ (List.range (3 * m)).flatMap (seg i) ++
    [spV Φ i (9 * m + 1), spV Φ i (9 * m + 2)]
  let varSeg (i : ℕ) : List ℕ :=
    if hi : i < n then i :: (if τ ⟨i, hi⟩ then mid i else (mid i).reverse) else []
  let pathList : List ℕ := ((List.range n).flatMap varSeg) ++ [n]
  have hlen_extra :
      (∑ i : Fin n, ((List.range (3 * m)).filter (fun q ↦ det i.1 q)).length) = m := by
    have hfilter (i : Fin n) : ((List.range (3 * m)).filter (fun q ↦ det i.1 q)).length =
        ∑ q : Fin (3 * m), if det i.1 q.1 = true then 1 else 0 := by
      rw [show List.range (3 * m) = (List.finRange (3 * m)).map Fin.val from
          List.ext_getElem (by simp) fun a _ _ ↦ by simp,
        List.filter_map, List.length_map, ← Finset.sum_filter, ← Finset.card_eq_sum_ones,
        ← List.toFinset_card_of_nodup ((List.nodup_finRange (3 * m)).filter _)]
      congr 1; ext q; simp
    simp_rw [hfilter]; rw [Finset.sum_comm]
    let e : Fin m × Fin 3 ≃ Fin (3 * m) :=
      { toFun := fun p ↦ ⟨3 * p.1.1 + p.2.1, by omega⟩
        invFun := fun q ↦ (⟨q.1 / 3, by omega⟩, ⟨q.1 % 3, Nat.mod_lt _ (by omega)⟩)
        left_inv := fun ⟨j, r⟩ ↦ Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
        right_inv := fun q ↦ Fin.ext (by dsimp; omega) }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    have hinner : ∀ (j : Fin m) (r : Fin 3),
        (∑ i : Fin n, if det i.1 (e (j, r)).1 = true then 1 else 0) =
          if r = pickR j then 1 else 0 := fun j r ↦ by
      have hq : 3 * j.1 + r.1 < 3 * m := by omega
      have hdiv : (3 * j.1 + r.1) / 3 = j.1 := by omega
      have hmod : (3 * j.1 + r.1) % 3 = r.1 := by omega
      change (∑ i : Fin n, if det i.1 (3 * j.1 + r.1) = true then 1 else 0) = _
      by_cases hrp : r = pickR j
      · subst hrp
        have hsum : (∑ i : Fin n, if det i.1 (3 * j.1 + (pickR j).1) = true then 1 else 0) =
            ∑ i : Fin n, if ⟨clauseSlotVar Φ j.1 (pickR j).1, clauseSlotVar_lt j.2 _⟩ = i
              then 1 else 0 := Finset.sum_congr rfl fun i _ ↦ by
            simp only [det, hq, ↓reduceDIte, hdiv, hmod, true_and, decide_eq_true_eq, Fin.ext_iff]
        rw [hsum, Finset.sum_ite_eq]; simp
      · have hne : r.1 ≠ (pickR j).1 := fun h ↦ hrp (Fin.ext h)
        simp [det, hq, hdiv, hmod, hne, hrp]
    simp_rw [hinner]
    have h3 : ∀ r₀ : Fin 3, (∑ r : Fin 3, if r = r₀ then 1 else 0) = 1 := fun r₀ ↦ by
      fin_cases r₀ <;> rfl
    simp only [h3, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  have hvar_len : ∀ i : Fin n, (varSeg i.1).length =
      1 + K + ((List.range (3 * m)).filter (fun q ↦ det i.1 q)).length := fun i ↦ by
    have hsum_L : ∀ L : List ℕ, (L.map (fun q ↦ (seg i.1 q).length)).sum =
        3 * L.length + (L.filter (fun q ↦ det i.1 q)).length := fun L ↦ by
      induction L with | nil => simp | cons a as ih =>
        rw [List.map_cons, List.sum_cons, List.filter_cons]
        cases hda : det i.1 a <;> simp [seg, hda, ih] <;> omega
    have hsum_seg := hsum_L (List.range (3 * m)); rw [List.length_range] at hsum_seg
    have hmid_len : (mid i.1).length =
        K + ((List.range (3 * m)).filter (fun q ↦ det i.1 q)).length := by
      simp only [mid, List.length_append, List.length_cons, List.length_nil,
        List.length_flatMap, hsum_seg, K]; omega
    simp only [varSeg, i.2, ↓reduceDIte, List.length_cons]
    cases τ i <;> simp [List.length_reverse, hmid_len] <;> omega
  have hpath_len : pathList.length = N := by
    have hmap : List.range n = (List.finRange n).map Fin.val :=
      List.ext_getElem (by simp) fun i _ _ ↦ by simp
    simp only [pathList, List.length_append, List.length_singleton, List.length_flatMap, hmap,
      List.map_map, Function.comp_def, List.map_congr_left (fun (i : Fin n) _ ↦ hvar_len i)]
    rw [← Fin.sum_univ_def]; simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one]; rw [hlen_extra]
    dsimp [N, threeSATNumDirVerts, K, m, n]; omega
  have hpath_lt : ∀ x ∈ pathList, x < N := fun x hx ↦ by
    simp only [pathList, List.mem_append, List.mem_flatMap, List.mem_range,
      List.mem_singleton] at hx
    rcases hx with ⟨i, hi, hxi⟩ | rfl
    · simp only [varSeg, hi, ↓reduceDIte, List.mem_cons] at hxi
      rcases hxi with rfl | hxm
      · dsimp [N, threeSATNumDirVerts]; omega
      · have hxm' : x ∈ mid i := by split_ifs at hxm <;> [exact hxm; exact List.mem_reverse.mp hxm]
        simp only [mid, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_flatMap, List.mem_range] at hxm'
        rcases hxm' with ((rfl | ⟨q, hq, hxq⟩) | rfl | rfl) <;>
          try exact spV_lt hi (by omega)
        dsimp only [seg] at hxq; split_ifs at hxq <;>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hxq
        · rcases hxq with rfl | rfl | rfl | rfl <;>
            first | exact spV_lt hi (by omega) | exact clV_lt (by omega)
        · rcases hxq with rfl | rfl | rfl <;> exact spV_lt hi (by omega)
    · dsimp [N, threeSATNumDirVerts]; omega
  have hmem_path : ∀ x < N, x ∈ pathList := fun x hx ↦ by
    dsimp only [N, threeSATNumDirVerts] at hx
    have hmem_var (i : ℕ) (hi : i < n) (y : ℕ) (hy : y ∈ mid i) : y ∈ pathList := by
      refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, ?_⟩)
      simp only [varSeg, hi, ↓reduceDIte]; exact List.mem_cons_of_mem _ (by split_ifs <;> simp [hy])
    by_cases hxn : x < n
    · refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨x, List.mem_range.mpr hxn, ?_⟩)
      simp only [varSeg, hxn, ↓reduceDIte]; exact List.mem_cons_self
    · by_cases hxeqn : x = n; · rw [hxeqn]; simp [pathList]
      · by_cases hxcl : x < (n + 1) + n * K
        · let i := (x - (n + 1)) / K; let b := (x - (n + 1)) % K
          have hi : i < n := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
          have hb : b < K := Nat.mod_lt _ (by omega); refine hmem_var i hi x ?_
          have hx_sp : x = spV Φ i b := by
            dsimp [spV, i, b]; have := Nat.div_add_mod (x - (n + 1)) K
            rw [Nat.mul_comm] at this; dsimp [K, m, n] at *; omega
          rw [hx_sp]
          by_cases hb0 : b = 0
          · rw [hb0]; simp [mid]
          · by_cases hb1 : b = 9 * m + 1
            · rw [hb1]; simp [mid]
            · by_cases hb2 : b = 9 * m + 2
              · rw [hb2]; simp [mid]
              · let q := (b - 1) / 3; have hq : q < 3 * m := by dsimp [q]; omega
                have hb_c : b = 3 * q + 1 ∨ b = 3 * q + 2 ∨ b = 3 * q + 3 := by dsimp [q]; omega
                simp only [mid, List.mem_append, List.mem_flatMap, List.mem_range]
                left; right; refine ⟨q, hq, ?_⟩; dsimp only [seg]
                rcases hb_c with h1 | h1 | h1 <;> rw [h1] <;> split_ifs <;> simp
        · let j := x - ((n + 1) + n * K)
          have hj : j < m := by dsimp only [j, K, m, n] at hxcl ⊢; omega
          let r := (pickR ⟨j, hj⟩).1; let q := 3 * j + r; let i := clauseSlotVar Φ j r
          have hr : r < 3 := (pickR ⟨j, hj⟩).2; have hq : q < 3 * m := by dsimp [q]; omega
          have hi : i < n := clauseSlotVar_lt hj r
          have hdiv3 : q / 3 = j := by dsimp [q]; omega
          have hmod3 : q % 3 = r := by dsimp [q]; omega
          have hdet : det i q = true := by
            simp only [det, hq, ↓reduceDIte, decide_eq_true_eq]
            have hfin : (⟨q / 3, by omega⟩ : Fin m) = ⟨j, hj⟩ := Fin.ext hdiv3
            exact ⟨by rw [hfin, hmod3], by rw [hdiv3, hmod3]⟩
          refine hmem_var i hi x ?_
          have hx_cl : x = clV Φ (q / 3) := by
            rw [hdiv3]; dsimp only [clV, j, K, m, n] at hxcl ⊢; omega
          rw [hx_cl]; simp only [mid, List.mem_append, List.mem_flatMap, List.mem_range]
          left; right; exact ⟨q, hq, by simp [seg, hdet]⟩
  let R : ℕ → ℕ → Prop := fun a b ↦ threeSATDirArc Φ a b = true
  let Rdir (dir : Bool) (a b : ℕ) : Prop := if dir then R a b else R b a
  have hmid_ne : ∀ i, mid i ≠ [] := fun i ↦ by simp [mid]
  have hmid_hd : ∀ i, (mid i).head (hmid_ne i) = spV Φ i 0 := fun i ↦ by simp [mid]
  have hmid_tl : ∀ i, (mid i).getLast (hmid_ne i) = spV Φ i (9 * m + 2) := fun i ↦ by
    simp [mid, List.getLast_append_of_ne_nil]
  have hmid_chain : ∀ (i : Fin n), (mid i.1).IsChain (Rdir (τ i)) := fun i ↦ by
    have hsp_dir : ∀ b₁ b₂, b₁ < K → b₂ < K → (b₁ + 1 = b₂ ∨ b₂ + 1 = b₁) →
        Rdir (τ i) (spV Φ i.1 b₁) (spV Φ i.1 b₂) := fun b₁ b₂ hb₁ hb₂ hadj ↦ by
      cases τ i <;> simp only [Rdir, ↓reduceIte, Bool.false_eq_true, R]
      · exact threeSATDirArc_sp_sp i.2 hb₂ hb₁ hadj.symm
      · exact threeSATDirArc_sp_sp i.2 hb₁ hb₂ hadj
    have hseg_ne : ∀ q, seg i.1 q ≠ [] := fun q ↦ by dsimp [seg]; split_ifs <;> simp
    have hseg_hd : ∀ q, (seg i.1 q).head (hseg_ne q) = spV Φ i.1 (3 * q + 1) := fun q ↦ by
      dsimp [seg]; split_ifs <;> rfl
    have hseg_tl : ∀ q, (seg i.1 q).getLast (hseg_ne q) = spV Φ i.1 (3 * q + 3) := fun q ↦ by
      dsimp [seg]; split_ifs <;> rfl
    have hseg_chain : ∀ q < 3 * m, (seg i.1 q).IsChain (Rdir (τ i)) := fun q hq ↦ by
      have ha1 := hsp_dir (3 * q + 1) (3 * q + 2) (by omega) (by omega) (Or.inl rfl)
      have ha2 := hsp_dir (3 * q + 2) (3 * q + 3) (by omega) (by omega) (Or.inl rfl)
      dsimp only [seg]; split_ifs with hd
      · simp only [det, hq, ↓reduceDIte, decide_eq_true_eq] at hd
        have hj : q / 3 < m := by omega
        have hr : q % 3 < 3 := Nat.mod_lt _ (by omega)
        have hfin_i : (⟨clauseSlotVar Φ (q / 3) (pickR ⟨q / 3, hj⟩).1,
            clauseSlotVar_lt hj _⟩ : Fin n) = i := Fin.ext (by rw [← hd.1]; exact hd.2)
        have hpol : clauseSlotPol Φ (q / 3) (q % 3) = τ i := by
          rw [congrArg (clauseSlotPol Φ (q / 3)) hd.1, ← hpickR ⟨q / 3, hj⟩, hfin_i]
        have hcT := threeSATDirArc_cl_edge hj hr true
        have hcF := threeSATDirArc_cl_edge hj hr false
        simp only [hpol, hd.2, show 3 * (q / 3) + q % 3 = q by omega] at hcT hcF
        have h1 : Rdir (τ i) (spV Φ i.1 (3 * q + 2)) (clV Φ (q / 3)) := by
          cases hτi : τ i <;> rw [hτi] at hcT hcF <;> [exact hcF; exact hcT]
        have h2 : Rdir (τ i) (clV Φ (q / 3)) (spV Φ i.1 (3 * q + 3)) := by
          cases hτi : τ i <;> rw [hτi] at hcT hcF <;> [exact hcT; exact hcF]
        exact List.isChain_cons_cons.mpr ⟨ha1, List.isChain_cons_cons.mpr ⟨h1,
          List.isChain_cons_cons.mpr ⟨h2, List.isChain_singleton _⟩⟩⟩
      · exact List.isChain_cons_cons.mpr ⟨ha1, List.isChain_cons_cons.mpr
          ⟨ha2, List.isChain_singleton _⟩⟩
    have h2 : ([spV Φ i.1 (9 * m + 1), spV Φ i.1 (9 * m + 2)] : List ℕ).IsChain (Rdir (τ i)) :=
      List.isChain_cons_cons.mpr ⟨hsp_dir (9 * m + 1) (9 * m + 2) (by omega) (by omega)
        (Or.inl rfl), List.isChain_singleton _⟩
    cases hm : m with
    | zero =>
      have h2' : ([spV Φ i.1 1, spV Φ i.1 2] : List ℕ).IsChain (Rdir (τ i)) := by
        simpa [hm] using h2
      simp only [mid, hm, Nat.mul_zero, List.range_zero, List.flatMap_nil, List.append_nil]
      exact isChain_append_of_last_head (by simp) (by simp) (List.isChain_singleton _) h2'
        (hsp_dir 0 1 (by omega) (by omega) (Or.inl rfl))
    | succ m' =>
      have hpos3 : 0 < 3 * m := by omega
      have hflat_ne := flatMap_range_ne_nil hpos3 (seg i.1) (hseg_ne 0)
      have hflat_chain : ((List.range (3 * m)).flatMap (seg i.1)).IsChain (Rdir (τ i)) :=
        isChain_flatMap_range (3 * m) (seg i.1) (fun _ _ ↦ hseg_ne _) hseg_chain fun q hq ↦ by
          rw [hseg_tl, hseg_hd]; exact hsp_dir (3 * q + 3) (3 * (q + 1) + 1)
            (by omega) (by omega) (Or.inl (by omega))
      have hflat_hd := (flatMap_range_head hpos3 (seg i.1) (hseg_ne 0) hflat_ne).trans (hseg_hd 0)
      have hflat_tl : ((List.range (3 * m)).flatMap (seg i.1)).getLast hflat_ne =
          spV Φ i.1 (9 * m) := by
        rw [flatMap_range_getLast hpos3 (seg i.1) (hseg_ne _) hflat_ne, hseg_tl,
          show 3 * (3 * m - 1) + 3 = 9 * m by omega]
      refine isChain_append_of_last_head (by simp) (by simp)
        (isChain_append_of_last_head (by simp) hflat_ne (List.isChain_singleton _) hflat_chain
          (by rw [List.getLast_singleton, hflat_hd]
              exact hsp_dir 0 1 (by omega) (by omega) (Or.inl rfl))) h2 ?_
      rw [List.getLast_append_of_ne_nil _ hflat_ne, hflat_tl]
      exact hsp_dir (9 * m) (9 * m + 1) (by omega) (by omega) (Or.inl rfl)
  have hvar_ne : ∀ i < n, varSeg i ≠ [] := fun i hi ↦ by simp [varSeg, hi]
  have hvar_hd : ∀ (i : ℕ) (hi : i < n), (varSeg i).head (hvar_ne i hi) = i := fun i hi ↦ by
    simp [varSeg, hi]
  have hvar_tl : ∀ (i : ℕ) (hi : i < n),
      (varSeg i).getLast (hvar_ne i hi) = if τ ⟨i, hi⟩ then spV Φ i (9 * m + 2) else spV Φ i 0 :=
    fun i hi ↦ by
      simp only [varSeg, hi, ↓reduceDIte]
      by_cases hτi : τ ⟨i, hi⟩ = true <;> simp only [hτi, ↓reduceIte, Bool.false_eq_true]
      · rw [List.getLast_cons (hmid_ne i), hmid_tl]
      · rw [List.getLast_cons (List.reverse_ne_nil_iff.mpr (hmid_ne i)),
          List.getLast_reverse, hmid_hd]
  have hvar_chain : ∀ (i : ℕ) (hi : i < n), (varSeg i).IsChain R := fun i hi ↦ by
    simp only [varSeg, hi, ↓reduceDIte]
    have hmc := hmid_chain ⟨i, hi⟩; have hmhd := hmid_hd i; have hmtl := hmid_tl i
    have hrev_hd : ((mid i).reverse).head (List.reverse_ne_nil_iff.mpr (hmid_ne i)) =
        spV Φ i (9 * m + 2) := (List.head_reverse _).trans hmtl
    by_cases hτi : τ ⟨i, hi⟩ = true
    · simp only [hτi, ↓reduceIte]; have hmc' : (mid i).IsChain R := by simpa [Rdir, hτi] using hmc
      exact isChain_append_of_last_head (L₁ := [i]) (by simp) (hmid_ne i) (List.isChain_singleton _)
        hmc' (by simpa [hmhd] using threeSATDirArc_hub_sp hi (Or.inl rfl))
    · have hτf : τ ⟨i, hi⟩ = false := Bool.eq_false_iff.mpr hτi
      simp only [hτf, Bool.false_eq_true, ↓reduceIte]
      have hmc' : (mid i).IsChain (fun a b ↦ R b a) := by simpa [Rdir, hτf] using hmc
      exact isChain_append_of_last_head (L₁ := [i]) (by simp)
        (List.reverse_ne_nil_iff.mpr (hmid_ne i)) (List.isChain_singleton _)
        (List.isChain_reverse.mpr hmc')
        (by simpa [hrev_hd] using threeSATDirArc_hub_sp hi (Or.inr rfl))
  have hpath_chain : pathList.IsChain R := by
    cases hn0 : n with | zero => simp [pathList, hn0] | succ n' =>
      have hn_pos : 0 < n := by omega
      have hflat_ne := flatMap_range_ne_nil hn_pos varSeg (hvar_ne 0 hn_pos)
      refine isChain_append_of_last_head hflat_ne (by simp)
        (isChain_flatMap_range n varSeg hvar_ne hvar_chain fun q hq ↦ by
          rw [hvar_tl q (by omega), hvar_hd (q + 1) hq]; split_ifs <;>
            [exact threeSATDirArc_sp_hub (by omega) (Or.inr rfl);
             exact threeSATDirArc_sp_hub (by omega) (Or.inl rfl)]) (List.isChain_singleton _) ?_
      rw [flatMap_range_getLast hn_pos varSeg (hvar_ne (n - 1) (by omega)) hflat_ne,
        hvar_tl (n - 1) (by omega), List.head_cons]; have hlast_eq : n - 1 + 1 = n := by omega
      split_ifs <;> [simpa [hlast_eq] using threeSATDirArc_sp_hub (Φ := Φ) (i := n - 1)
          (b := 9 * m + 2) (by omega) (Or.inr rfl);
        simpa [hlast_eq] using threeSATDirArc_sp_hub (Φ := Φ) (i := n - 1) (b := 0) (by omega)
          (Or.inl rfl)]
  let seq : Fin N → Fin N := fun k ↦
    ⟨pathList[k.1]'(by rw [hpath_len]; exact k.2), hpath_lt _ (List.getElem_mem _)⟩
  have hseq_surj : Function.Surjective seq := fun y ↦ by
    obtain ⟨k, _, hkeq⟩ := List.mem_iff_getElem.mp (hmem_path y.1 y.2)
    exact ⟨⟨k, by rwa [← hpath_len]⟩, Fin.ext hkeq⟩
  have hseq0 : seq ⟨0, by dsimp [N, threeSATNumDirVerts]; omega⟩ =
      ⟨0, by dsimp [N, threeSATNumDirVerts]; omega⟩ := by
    ext; dsimp [seq]; cases hn0 : n with | zero => simp [pathList, hn0] | succ n' =>
      have h0 : 0 < n := by omega
      have hflat_ne := flatMap_range_ne_nil h0 varSeg (hvar_ne 0 h0)
      have hne_pl : pathList ≠ [] := by
        rw [← List.length_pos_iff_ne_nil, hpath_len]; dsimp [N, threeSATNumDirVerts]; omega
      rw [← List.head_eq_getElem hne_pl]; dsimp only [pathList]
      rw [List.head_append_of_ne_nil hflat_ne, flatMap_range_head h0 varSeg (hvar_ne 0 h0) hflat_ne,
        hvar_hd 0 h0]
  have hseq_end : seq ⟨N - 1, by dsimp [N, threeSATNumDirVerts]; omega⟩ =
      ⟨n, by dsimp [N, threeSATNumDirVerts]; omega⟩ := by
    ext; dsimp [seq]
    have hne : pathList ≠ [] := by
      rw [← List.length_pos_iff_ne_nil, hpath_len]; dsimp [N, threeSATNumDirVerts]; omega
    simp_rw [show N - 1 = pathList.length - 1 by rw [hpath_len], ← List.getLast_eq_getElem hne]
    exact (List.getLast_congr hne (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
      rfl).trans (by simp)
  exact ⟨by dsimp [N, threeSATNumDirVerts]; omega, seq,
    (Fintype.bijective_iff_surjective_and_card seq).mpr ⟨hseq_surj, rfl⟩, hseq0, hseq_end,
    fun k hk ↦ (List.isChain_iff_getElem.mp hpath_chain) k (by rw [hpath_len]; exact hk)⟩

private lemma dirArc_out_sp {Φ : ThreeSATInstance} {i b v : ℕ}
    (hi : i < Φ.numVars) (hb : b < 9 * Φ.clauses.length + 3)
    (harc : threeSATDirArc Φ (spV Φ i b) v = true) :
    ((b = 0 ∨ b = 9 * Φ.clauses.length + 2) ∧ v = i + 1) ∨
    (b + 1 < 9 * Φ.clauses.length + 3 ∧ v = spV Φ i (b + 1)) ∨
    (0 < b ∧ v = spV Φ i (b - 1)) ∨
    (let clBase := Φ.numVars + 1 + Φ.numVars * (9 * Φ.clauses.length + 3)
     clBase ≤ v ∧ v < clBase + Φ.clauses.length ∧ ∃ r < 3,
      i = clauseSlotVar Φ (v - clBase) r ∧
      b = 3 * (3 * (v - clBase) + r) + (if clauseSlotPol Φ (v - clBase) r then 2 else 3)) := by
  have hlt := spV_lt_clBase hi hb
  simp only [threeSATDirArc, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at harc
  dsimp only [spV] at harc hlt ⊢; rw [sp_div _ _ _ _ hb, sp_mod _ _ _ _ hb] at harc
  rcases harc with (((h | h) | h) | h) | h
  · omega
  · left; exact ⟨by obtain ⟨_, h1 | h1⟩ := h.1 <;> [left; right] <;> omega, h.2⟩
  · right; rcases h.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [left; (right; left)] <;> exact ⟨h1, by omega⟩
  · right; right; right; refine ⟨h.1.1.2, h.1.2, ?_⟩
    rcases h.2 with (h0 | h1) | h2 <;>
      [exact ⟨0, by omega, by simpa [slotMatch] using h0⟩;
       exact ⟨1, by omega, by simpa [slotMatch] using h1⟩;
       exact ⟨2, by omega, by simpa [slotMatch] using h2⟩]
  · omega

private lemma dirArc_in_sp {Φ : ThreeSATInstance} {v i b : ℕ}
    (hi : i < Φ.numVars) (hb : b < 9 * Φ.clauses.length + 3)
    (harc : threeSATDirArc Φ v (spV Φ i b) = true) :
    ((b = 0 ∨ b = 9 * Φ.clauses.length + 2) ∧ v = i) ∨
    (b + 1 < 9 * Φ.clauses.length + 3 ∧ v = spV Φ i (b + 1)) ∨
    (0 < b ∧ v = spV Φ i (b - 1)) ∨
    (let clBase := Φ.numVars + 1 + Φ.numVars * (9 * Φ.clauses.length + 3)
     clBase ≤ v ∧ v < clBase + Φ.clauses.length ∧ ∃ r < 3,
      i = clauseSlotVar Φ (v - clBase) r ∧
      b = 3 * (3 * (v - clBase) + r) + (if clauseSlotPol Φ (v - clBase) r then 3 else 2)) := by
  have hlt := spV_lt_clBase hi hb
  simp only [threeSATDirArc, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at harc
  dsimp only [spV] at harc hlt ⊢; rw [sp_div _ _ _ _ hb, sp_mod _ _ _ _ hb] at harc
  rcases harc with (((h | h) | h) | h) | h
  · left; rcases h.2 with heq | heq
    · obtain ⟨hi_eq, hb_eq⟩ := sp_inj hb (by omega)
        (by omega : (Φ.numVars + 1) + i * (9 * Φ.clauses.length + 3) + b =
          (Φ.numVars + 1) + v * (9 * Φ.clauses.length + 3) + 0)
      exact ⟨Or.inl hb_eq, hi_eq.symm⟩
    · obtain ⟨hi_eq, hb_eq⟩ := sp_inj hb (by omega)
        (by omega : (Φ.numVars + 1) + i * (9 * Φ.clauses.length + 3) + b =
          (Φ.numVars + 1) + v * (9 * Φ.clauses.length + 3) + (9 * Φ.clauses.length + 3 - 1))
      exact ⟨Or.inr (by omega), hi_eq.symm⟩
  · have hltV : (v - (Φ.numVars + 1)) / (9 * Φ.clauses.length + 3) < Φ.numVars :=
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
    have hmul := Nat.mul_le_mul_right (9 * Φ.clauses.length + 3) hltV
    rw [Nat.add_one_mul] at hmul; omega
  · right; have hK : 0 < 9 * Φ.clauses.length + 3 := by omega
    have hltV : (v - (Φ.numVars + 1)) % (9 * Φ.clauses.length + 3) < 9 * Φ.clauses.length + 3 :=
      Nat.mod_lt _ hK
    have hv_eq : v = Φ.numVars + 1 +
        ((v - (Φ.numVars + 1)) / (9 * Φ.clauses.length + 3)) * (9 * Φ.clauses.length + 3) +
          (v - (Φ.numVars + 1)) % (9 * Φ.clauses.length + 3) := by
      have := Nat.div_add_mod (v - (Φ.numVars + 1)) (9 * Φ.clauses.length + 3)
      rw [Nat.mul_comm] at this; omega
    rcases h.2 with ⟨hb1, heq⟩ | ⟨hb0, heq⟩
    · right; left; obtain ⟨hi_eq, hb_eq⟩ := sp_inj hb hb1 (by omega :
          (Φ.numVars + 1) + i * (9 * Φ.clauses.length + 3) + b =
            (Φ.numVars + 1) + ((v - (Φ.numVars + 1)) / (9 * Φ.clauses.length + 3)) *
              (9 * Φ.clauses.length + 3) + ((v - (Φ.numVars + 1)) % (9 * Φ.clauses.length + 3) + 1))
      exact ⟨by omega, by omega⟩
    · left; obtain ⟨hi_eq, hb_eq⟩ := sp_inj hb (by omega :
          (v - (Φ.numVars + 1)) % (9 * Φ.clauses.length + 3) - 1 < 9 * Φ.clauses.length + 3)
        (by omega :
          (Φ.numVars + 1) + i * (9 * Φ.clauses.length + 3) + b =
            (Φ.numVars + 1) + ((v - (Φ.numVars + 1)) / (9 * Φ.clauses.length + 3)) *
              (9 * Φ.clauses.length + 3) + ((v - (Φ.numVars + 1)) % (9 * Φ.clauses.length + 3) - 1))
      exact ⟨by omega, by omega⟩
  · omega
  · right; right; right; refine ⟨h.1.1.1.1, h.1.1.1.2, ?_⟩
    let jv := v - (Φ.numVars + 1 + Φ.numVars * (9 * Φ.clauses.length + 3))
    rcases h.2 with (h0 | h1) | h2
    · cases hp : clauseSlotPol Φ jv 0 <;> exact ⟨0, by omega, by simpa [slotMatch, jv, hp] using h0⟩
    · cases hp : clauseSlotPol Φ jv 1 <;> exact ⟨1, by omega, by simpa [slotMatch, jv, hp] using h1⟩
    · cases hp : clauseSlotPol Φ jv 2 <;> exact ⟨2, by omega, by simpa [slotMatch, jv, hp] using h2⟩

private lemma dirArc_in_cl {Φ : ThreeSATInstance} {v j : ℕ}
    (harc : threeSATDirArc Φ v (clV Φ j) = true) :
    ∃ r < 3, v = spV Φ (clauseSlotVar Φ j r)
      (3 * (3 * j + r) + (if clauseSlotPol Φ j r then 2 else 3)) := by
  simp only [threeSATDirArc, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at harc
  dsimp only [clV, spV] at harc ⊢; rcases harc with (((h | h) | h) | h) | h
  · have hmul := Nat.mul_le_mul_right (9 * Φ.clauses.length + 3) h.1
    rw [Nat.add_one_mul] at hmul; rcases h.2 with heq | heq <;> omega
  · have hltV : (v - (Φ.numVars + 1)) / (9 * Φ.clauses.length + 3) < Φ.numVars :=
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega); omega
  · have hda := Nat.div_add_mod (v - (Φ.numVars + 1)) (9 * Φ.clauses.length + 3)
    rw [Nat.mul_comm] at hda; have hltV : (v - (Φ.numVars + 1)) / (9 * Φ.clauses.length + 3) <
      Φ.numVars := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
    have hmul := Nat.mul_le_mul_right (9 * Φ.clauses.length + 3) hltV
    rw [Nat.add_one_mul] at hmul; rcases h.2 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  · rw [show Φ.numVars + 1 + Φ.numVars * (9 * Φ.clauses.length + 3) + j -
        (Φ.numVars + 1 + Φ.numVars * (9 * Φ.clauses.length + 3)) = j by omega] at h
    have hv_eq : v = (Φ.numVars + 1) +
        ((v - (Φ.numVars + 1)) / (9 * Φ.clauses.length + 3)) * (9 * Φ.clauses.length + 3) +
          (v - (Φ.numVars + 1)) % (9 * Φ.clauses.length + 3) := by
      have hda := Nat.div_add_mod (v - (Φ.numVars + 1)) (9 * Φ.clauses.length + 3)
      rw [Nat.mul_comm] at hda; omega
    rcases h.2 with (h0 | h1) | h2 <;>
      simp only [slotMatch, Bool.and_eq_true, decide_eq_true_eq] at *
    · exact ⟨0, by omega, by rw [hv_eq, h0.1, h0.2]; cases clauseSlotPol Φ j 0 <;> simp⟩
    · exact ⟨1, by omega, by rw [hv_eq, h1.1, h1.2]; cases clauseSlotPol Φ j 1 <;> simp⟩
    · exact ⟨2, by omega, by rw [hv_eq, h2.1, h2.2]; cases clauseSlotPol Φ j 2 <;> simp⟩
  · omega

private lemma threeSATToHamiltonianPath_dir_sound (Φ : ThreeSATInstance)
    (h : DirHamPath (N := threeSATNumDirVerts Φ) (fun u v ↦ threeSATDirArc Φ u.1 v.1)
      ⟨0, by dsimp [threeSATNumDirVerts]; omega⟩
      ⟨Φ.numVars, by dsimp [threeSATNumDirVerts]; omega⟩) :
    Φ ∈ threeSATLanguage := by
  obtain ⟨hN, seq, hseq_bij, hseq0, hseq_end, harc⟩ := h; classical
  let e : Fin (threeSATNumDirVerts Φ) ≃ Fin (threeSATNumDirVerts Φ) :=
    Equiv.ofBijective seq hseq_bij
  let inv : Fin (threeSATNumDirVerts Φ) → Fin (threeSATNumDirVerts Φ) := e.symm
  have hseq_inv : ∀ x, seq (inv x) = x := e.apply_symm_apply
  have hinv_seq : ∀ k, inv (seq k) = k := e.symm_apply_apply
  have hinv_inj : Function.Injective inv := e.symm.injective
  have hinv0 : (inv ⟨0, hN⟩).1 = 0 := by
    have : (⟨0, hN⟩ : Fin _) = seq ⟨0, hN⟩ := hseq0.symm; rw [this, hinv_seq]
  have hinv_end : (inv ⟨Φ.numVars, by dsimp [threeSATNumDirVerts]; omega⟩).1 =
      threeSATNumDirVerts Φ - 1 := by
    have : (⟨Φ.numVars, by dsimp [threeSATNumDirVerts]; omega⟩ : Fin _) =
        seq ⟨threeSATNumDirVerts Φ - 1, Nat.sub_lt hN Nat.one_pos⟩ := hseq_end.symm
    rw [this, hinv_seq]
  have hprev_arc : ∀ {x : Fin (threeSATNumDirVerts Φ)}, x.1 ≠ 0 →
      ∃ p, (inv p).1 + 1 = (inv x).1 ∧ threeSATDirArc Φ p.1 x.1 = true := fun {x} hx0 ↦ by
    have hpos : 0 < (inv x).1 := by
      by_contra hle
      exact hx0 (congrArg Fin.val (hinv_inj (Fin.ext (by omega) : inv x = inv ⟨0, hN⟩)))
    have hlt_inv := (inv x).2
    refine ⟨seq ⟨(inv x).1 - 1, by omega⟩, by rw [hinv_seq]; dsimp; omega, ?_⟩
    have ha := harc ((inv x).1 - 1) (by omega)
    have hidx : (⟨(inv x).1 - 1 + 1, by omega⟩ : Fin (threeSATNumDirVerts Φ)) = inv x :=
      Fin.ext (Nat.sub_add_cancel hpos)
    rwa [hidx, hseq_inv] at ha
  have hnext_arc : ∀ {x : Fin (threeSATNumDirVerts Φ)}, x.1 ≠ Φ.numVars →
      ∃ y, (inv y).1 = (inv x).1 + 1 ∧ threeSATDirArc Φ x.1 y.1 = true := fun {x} hxn ↦ by
    have hlt : (inv x).1 + 1 < threeSATNumDirVerts Φ := by
      by_contra hge; have hlt_inv := (inv x).2
      exact hxn (congrArg Fin.val (hinv_inj (Fin.ext (by omega) :
        inv x = inv ⟨Φ.numVars, by dsimp [threeSATNumDirVerts]; omega⟩)))
    refine ⟨seq ⟨(inv x).1 + 1, hlt⟩, by rw [hinv_seq], ?_⟩
    have ha := harc (inv x).1 hlt; rwa [show seq ⟨(inv x).1, (inv x).2⟩ = x from hseq_inv x] at ha
  have hbuf : ∀ {i q : ℕ} (hi : i < Φ.numVars) (hq : q ≤ 3 * Φ.clauses.length),
      let bL : Fin (threeSATNumDirVerts Φ) := ⟨spV Φ i (3 * q), spV_lt hi (by omega)⟩
      let bM : Fin (threeSATNumDirVerts Φ) := ⟨spV Φ i (3 * q + 1), spV_lt hi (by omega)⟩
      let bR : Fin (threeSATNumDirVerts Φ) := ⟨spV Φ i (3 * q + 2), spV_lt hi (by omega)⟩
      ((inv bM).1 = (inv bL).1 + 1 ∧ (inv bR).1 = (inv bM).1 + 1) ∨
      ((inv bM).1 = (inv bR).1 + 1 ∧ (inv bL).1 = (inv bM).1 + 1) := by
    intro i q hi hq bL bM bR
    obtain ⟨p, hp_inv, hp_arc⟩ := hprev_arc (x := bM) (by dsimp [bM, spV]; omega)
    obtain ⟨nxt, hnxt_inv, hnxt_arc⟩ := hnext_arc (x := bM) (by dsimp [bM, spV]; omega)
    have hpin := dirArc_in_sp hi (by omega : 3 * q + 1 < 9 * Φ.clauses.length + 3) hp_arc
    have hnout := dirArc_out_sp hi (by omega : 3 * q + 1 < 9 * Φ.clauses.length + 3) hnxt_arc
    have hp_lr : p = bL ∨ p = bR := by
      rcases hpin with ⟨h0, _⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, _, r, _, _, hb_cl⟩ <;>
        [ (rcases h0 with h0 | h0 <;> omega); exact Or.inr (Fin.ext heq);
          exact Or.inl (Fin.ext heq); (split_ifs at hb_cl <;> omega)]
    have hnxt_lr : nxt = bL ∨ nxt = bR := by
      rcases hnout with ⟨h0, _⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, _, r, _, _, hb_cl⟩ <;>
        [ (rcases h0 with h0 | h0 <;> omega); exact Or.inr (Fin.ext heq);
          exact Or.inl (Fin.ext heq); (split_ifs at hb_cl <;> omega)]
    have hne : p ≠ nxt := fun h ↦ by subst h; omega
    rcases hp_lr with rfl | rfl <;> rcases hnxt_lr with h_eq | h_eq <;>
      [exact absurd h_eq.symm hne; exact Or.inl ⟨hp_inv.symm, h_eq ▸ hnxt_inv⟩;
       exact Or.inr ⟨hp_inv.symm, h_eq ▸ hnxt_inv⟩; exact absurd h_eq.symm hne]
  have hcl_slot : ∀ {j : ℕ} (hj : j < Φ.clauses.length),
      let c : Fin (threeSATNumDirVerts Φ) := ⟨clV Φ j, clV_lt hj⟩
      ∃ r : ℕ, ∃ (_ : r < 3),
        let i := clauseSlotVar Φ j r; let q := 3 * j + r
        let u : Fin (threeSATNumDirVerts Φ) := ⟨spV Φ i (3 * q + 2),
          spV_lt (clauseSlotVar_lt hj r) (by omega)⟩
        let w : Fin (threeSATNumDirVerts Φ) := ⟨spV Φ i (3 * q + 3),
          spV_lt (clauseSlotVar_lt hj r) (by omega)⟩
        (clauseSlotPol Φ j r = true ∧ (inv c).1 = (inv u).1 + 1 ∧ (inv w).1 = (inv c).1 + 1) ∨
        (clauseSlotPol Φ j r = false ∧ (inv c).1 = (inv w).1 + 1 ∧ (inv u).1 = (inv c).1 + 1) := by
    intro j hj c
    obtain ⟨p, hp_inv, hp_arc⟩ := hprev_arc (x := c) (by dsimp [c, clV]; omega)
    obtain ⟨r, hr, hp_eq⟩ := dirArc_in_cl hp_arc; refine ⟨r, hr, ?_⟩
    let i := clauseSlotVar Φ j r; let q := 3 * j + r; have hi := clauseSlotVar_lt hj r
    let bL : Fin _ := ⟨spV Φ i (3 * q + 1), spV_lt hi (by omega)⟩
    let u : Fin _ := ⟨spV Φ i (3 * q + 2), spV_lt hi (by omega)⟩
    let w : Fin _ := ⟨spV Φ i (3 * q + 3), spV_lt hi (by omega)⟩
    let bR : Fin _ := ⟨spV Φ i (3 * q + 4), spV_lt hi (by omega)⟩
    have hbL := hbuf hi (by omega : q ≤ 3 * Φ.clauses.length)
    have hbR := hbuf hi (by omega : q + 1 ≤ 3 * Φ.clauses.length)
    have hsp_adj : ∀ {off : ℕ} (_ : off = 2 ∨ off = 3) (z : Fin (threeSATNumDirVerts Φ)),
        ((inv z).1 + 1 = (inv ⟨spV Φ i (3 * q + off), spV_lt hi (by omega)⟩).1 ∧
          threeSATDirArc Φ z.1 (spV Φ i (3 * q + off)) = true) ∨
        ((inv ⟨spV Φ i (3 * q + off), spV_lt hi (by omega)⟩).1 + 1 = (inv z).1 ∧
          threeSATDirArc Φ (spV Φ i (3 * q + off)) z.1 = true) →
        z = ⟨spV Φ i (3 * q + off - 1), spV_lt hi (by omega)⟩ ∨
        z = ⟨spV Φ i (3 * q + off + 1), spV_lt hi (by omega)⟩ ∨ z = c := fun {off} hoff z hz ↦ by
      have hadj : ((3 * q + off = 0 ∨ 3 * q + off = 9 * Φ.clauses.length + 2) ∧
            (z.1 = i ∨ z.1 = i + 1)) ∨
          (3 * q + off + 1 < 9 * Φ.clauses.length + 3 ∧ z.1 = spV Φ i (3 * q + off + 1)) ∨
          (0 < 3 * q + off ∧ z.1 = spV Φ i (3 * q + off - 1)) ∨
          (let clBase := Φ.numVars + 1 + Φ.numVars * (9 * Φ.clauses.length + 3)
           clBase ≤ z.1 ∧ z.1 < clBase + Φ.clauses.length ∧ ∃ r' < 3,
            i = clauseSlotVar Φ (z.1 - clBase) r' ∧
            (3 * q + off = 3 * (3 * (z.1 - clBase) + r') + 2 ∨
              3 * q + off = 3 * (3 * (z.1 - clBase) + r') + 3)) := by
        rcases hz with ⟨_, ha⟩ | ⟨_, ha⟩
        · rcases dirArc_in_sp hi (by omega : 3 * q + off < 9 * Φ.clauses.length + 3) ha with
            ⟨h0, h1⟩ | h1 | h1 | ⟨h1, h2, r', hr', hi', hb_cl⟩ <;>
            [exact Or.inl ⟨h0, Or.inl h1⟩; exact Or.inr (Or.inl h1);
             exact Or.inr (Or.inr (Or.inl h1));
             exact Or.inr (Or.inr (Or.inr ⟨h1, h2, r', hr', hi',
               by split_ifs at hb_cl <;> [exact Or.inr hb_cl; exact Or.inl hb_cl]⟩))]
        · rcases dirArc_out_sp hi (by omega : 3 * q + off < 9 * Φ.clauses.length + 3) ha with
            ⟨h0, h1⟩ | h1 | h1 | ⟨h1, h2, r', hr', hi', hb_cl⟩ <;>
            [exact Or.inl ⟨h0, Or.inr h1⟩; exact Or.inr (Or.inl h1);
             exact Or.inr (Or.inr (Or.inl h1));
             exact Or.inr (Or.inr (Or.inr ⟨h1, h2, r', hr', hi',
               by split_ifs at hb_cl <;> [exact Or.inl hb_cl; exact Or.inr hb_cl]⟩))]
      rcases hadj with ⟨h0, _⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, _, r', hr', _, hb_cl⟩
      · rcases h0 with h0 | h0 <;> omega
      · exact Or.inr (Or.inl (Fin.ext heq))
      · exact Or.inl (Fin.ext heq)
      · refine Or.inr (Or.inr (Fin.ext (by
          dsimp only [c, clV]; dsimp only [q] at hb_cl
          rcases hoff with rfl | rfl <;> rcases hb_cl with h2 | h2 <;> omega)))
    have hbR' : (inv w).1 = (inv bR).1 + 1 ∨ (inv bR).1 = (inv w).1 + 1 := by
      rcases hbR with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [right; left] <;>
        simpa [bR, w, show 3 * (q + 1) = 3 * q + 3 by omega] using (by assumption)
    have hbL' : (inv u).1 = (inv bL).1 + 1 ∨ (inv bL).1 = (inv u).1 + 1 := by
      rcases hbL with ⟨_, h2⟩ | ⟨h1, _⟩ <;> [left; right] <;> simpa [bL, u] using (by assumption)
    have hno_skip : ∀ (a b ba bb : Fin (threeSATNumDirVerts Φ)),
        a.1 ≠ b.1 → b.1 ≠ c.1 → b.1 ≠ ba.1 → c.1 ≠ ba.1 → (inv c).1 = (inv a).1 + 1 →
        ((inv a).1 = (inv ba).1 + 1 ∨ (inv ba).1 = (inv a).1 + 1) →
        ((inv b).1 = (inv bb).1 + 1 ∨ (inv bb).1 = (inv b).1 + 1) →
        (∀ z : Fin (threeSATNumDirVerts Φ),
          (((inv z).1 + 1 = (inv b).1 ∧ threeSATDirArc Φ z.1 b.1 = true) ∨
           ((inv b).1 + 1 = (inv z).1 ∧ threeSATDirArc Φ b.1 z.1 = true)) →
          z = a ∨ z = bb ∨ z = c) →
        b.1 ≠ 0 → b.1 ≠ Φ.numVars → (inv b).1 = (inv c).1 + 1 := by
      intro a b ba bb hab hbc hbba hcba hca ha_adj hb_adj hnb hb0 hbn; by_contra hne_b
      obtain ⟨pb, hpb_inv, hpb_arc⟩ := hprev_arc hb0; obtain ⟨nb, hnb_inv, hnb_arc⟩ := hnext_arc hbn
      have hpb_mem := hnb pb (Or.inl ⟨hpb_inv, hpb_arc⟩)
      have hnb_mem := hnb nb (Or.inr ⟨hnb_inv.symm, hnb_arc⟩)
      have hpb_ne_c : pb ≠ c := fun h ↦ by rw [h] at hpb_inv; exact hne_b hpb_inv.symm
      have hnb_ne_c : nb ≠ c := fun h ↦ by
        rw [h] at hnb_inv; exact hab (congrArg Fin.val (hinv_inj (Fin.ext (by omega))))
      have hab_diff : (inv b).1 = (inv a).1 + 1 ∨ (inv a).1 = (inv b).1 + 1 := by
        rcases hb_adj with h | h
        · have : pb = bb := hinv_inj (Fin.ext (by omega))
          rcases hnb_mem with h2 | h2 | h2 <;> [exact Or.inr (h2 ▸ hnb_inv);
            (rw [h2, ← this] at hnb_inv; omega); exact (hnb_ne_c h2).elim]
        · have : nb = bb := hinv_inj (Fin.ext (by omega))
          rcases hpb_mem with h2 | h2 | h2 <;> [exact Or.inl (h2 ▸ hpb_inv.symm);
            (rw [h2, ← this] at hpb_inv; omega); exact (hpb_ne_c h2).elim]
      rcases hab_diff with h | h
      · exact hbc (congrArg Fin.val (hinv_inj (Fin.ext (by omega))))
      · rcases ha_adj with h2 | h2 <;>
          [exact hbba (congrArg Fin.val (hinv_inj (Fin.ext (by omega))));
           exact hcba (congrArg Fin.val (hinv_inj (Fin.ext (by omega))))]
    have hlt1 := spV_lt_clBase hi (by omega : 3 * q + 1 < 9 * Φ.clauses.length + 3)
    have hlt2 := spV_lt_clBase hi (by omega : 3 * q + 2 < 9 * Φ.clauses.length + 3)
    have hlt3 := spV_lt_clBase hi (by omega : 3 * q + 3 < 9 * Φ.clauses.length + 3)
    have hlt4 := spV_lt_clBase hi (by omega : 3 * q + 4 < 9 * Φ.clauses.length + 3)
    cases hpol : clauseSlotPol Φ j r
    · rw [hpol] at hp_eq; simp only [Bool.false_eq_true, ↓reduceIte] at hp_eq
      have hpw : p = w := Fin.ext hp_eq; rw [hpw] at hp_inv
      right; refine ⟨rfl, hp_inv.symm, hno_skip w u bR bL (by dsimp [w, u, spV]; omega)
        (by dsimp [u, c, clV, i, q] at hlt2 ⊢; omega) (by dsimp [u, bR, spV, i, q]; omega)
        (by dsimp [c, bR, clV, i, q] at hlt4 ⊢; omega) hp_inv.symm hbR' hbL' (fun z hz ↦ by
          rcases (by simpa [bL, u, w] using hsp_adj (Or.inl rfl) z hz :
            z = bL ∨ z = w ∨ z = c) with h | h | h <;> simp [h])
        (by dsimp [u, spV]; omega) (by dsimp [u, spV]; omega)⟩
    · rw [hpol] at hp_eq; simp only [↓reduceIte] at hp_eq
      have hpu : p = u := Fin.ext hp_eq; rw [hpu] at hp_inv
      left; refine ⟨rfl, hp_inv.symm, hno_skip u w bL bR (by dsimp [u, w, spV]; omega)
        (by dsimp [w, c, clV, i, q] at hlt3 ⊢; omega) (by dsimp [w, bL, spV, i, q]; omega)
        (by dsimp [c, bL, clV, i, q] at hlt1 ⊢; omega) hp_inv.symm hbL' hbR' (fun z hz ↦ by
          rcases (by simpa [u, w, bR] using hsp_adj (Or.inr rfl) z hz :
            z = u ∨ z = bR ∨ z = c) with h | h | h <;> simp [h])
        (by dsimp [w, spV]; omega) (by dsimp [w, spV]; omega)⟩
  have h_cl_ord : ∀ (i : Fin Φ.numVars) (q : ℕ) (hq : q < 3 * Φ.clauses.length)
      (v : Fin (threeSATNumDirVerts Φ)),
      Φ.numVars + 1 + Φ.numVars * (9 * Φ.clauses.length + 3) ≤ v.1 →
      v.1 < threeSATNumDirVerts Φ →
      let u : Fin _ := ⟨spV Φ i.1 (3 * q + 2), spV_lt i.2 (by omega)⟩
      let w : Fin _ := ⟨spV Φ i.1 (3 * q + 3), spV_lt i.2 (by omega)⟩
      (((inv v).1 = (inv u).1 + 1 ∨ (inv w).1 = (inv v).1 + 1) → (inv w).1 = (inv u).1 + 2) ∧
      (((inv v).1 = (inv w).1 + 1 ∨ (inv u).1 = (inv v).1 + 1) → (inv u).1 = (inv w).1 + 2) := by
    intro i q hq v hv0 hv1 u w
    let j := v.1 - (Φ.numVars + 1 + Φ.numVars * (9 * Φ.clauses.length + 3))
    have hj : j < Φ.clauses.length := by dsimp [j, threeSATNumDirVerts] at hv1 ⊢; omega
    obtain ⟨r', hr', hc_cases⟩ := hcl_slot hj
    have hvc : v = ⟨clV Φ j, clV_lt hj⟩ := Fin.ext (by dsimp [j, clV]; omega)
    rw [hvc]; dsimp only [u, w] at *
    have hsp_eq : ∀ {off₁ off₂ : ℕ} (ho₁ : off₁ < 9 * Φ.clauses.length + 3)
        (ho₂ : off₂ < 9 * Φ.clauses.length + 3), (off₁ = 3 * q + 2 ∨ off₁ = 3 * q + 3) →
        (off₂ = 3 * (3 * j + r') + 2 ∨ off₂ = 3 * (3 * j + r') + 3) →
        (inv ⟨spV Φ i.1 off₁, spV_lt i.2 ho₁⟩).1 =
          (inv ⟨spV Φ (clauseSlotVar Φ j r') off₂, spV_lt (clauseSlotVar_lt hj r') ho₂⟩).1 →
        i.1 = clauseSlotVar Φ j r' ∧ q = 3 * j + r' ∧ off₁ = off₂ := fun ho₁ ho₂ h1 h2 heq ↦ by
      have hv := congrArg Fin.val (hinv_inj (Fin.ext heq))
      dsimp only [Fin.val_mk, spV] at hv; obtain ⟨hi_eq, hb_eq⟩ := sp_inj ho₁ ho₂ hv
      exact ⟨hi_eq, by rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> omega, hb_eq⟩
    have hpair : ∀ (hi_eq : i.1 = clauseSlotVar Φ j r') (hq_eq : q = 3 * j + r'),
        (⟨spV Φ i.1 (3 * q + 2), spV_lt i.2 (by omega)⟩ : Fin _) =
          ⟨spV Φ (clauseSlotVar Φ j r') (3 * (3 * j + r') + 2),
            spV_lt (clauseSlotVar_lt hj r') (by omega)⟩ ∧
        (⟨spV Φ i.1 (3 * q + 3), spV_lt i.2 (by omega)⟩ : Fin _) =
          ⟨spV Φ (clauseSlotVar Φ j r') (3 * (3 * j + r') + 3),
            spV_lt (clauseSlotVar_lt hj r') (by omega)⟩ := fun hi_eq hq_eq ↦
      ⟨Fin.ext (by dsimp [spV]; rw [hi_eq, hq_eq]), Fin.ext (by dsimp [spV]; rw [hi_eq, hq_eq])⟩
    rcases hc_cases with ⟨_, h1', h2'⟩ | ⟨_, h1', h2'⟩
    · refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · rcases h with h | h
        · obtain ⟨hi_eq, hq_eq, _⟩ := hsp_eq (by omega) (by omega) (Or.inl rfl) (Or.inl rfl)
            (by omega); have ⟨_, hw⟩ := hpair hi_eq hq_eq; rw [hw]; omega
        · obtain ⟨hi_eq, hq_eq, _⟩ := hsp_eq (by omega) (by omega) (Or.inr rfl) (Or.inr rfl)
            (by omega); have ⟨hu, _⟩ := hpair hi_eq hq_eq; rw [hu]; omega
      · rcases h with h | h <;> [obtain ⟨_, _, _⟩ := hsp_eq (by omega) (by omega) (Or.inr rfl)
            (Or.inl rfl) (by omega); obtain ⟨_, _, _⟩ := hsp_eq (by omega) (by omega) (Or.inl rfl)
            (Or.inr rfl) (by omega)] <;> omega
    · refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · rcases h with h | h <;> [obtain ⟨_, _, _⟩ := hsp_eq (by omega) (by omega) (Or.inl rfl)
            (Or.inr rfl) (by omega); obtain ⟨_, _, _⟩ := hsp_eq (by omega) (by omega) (Or.inr rfl)
            (Or.inl rfl) (by omega)] <;> omega
      · rcases h with h | h
        · obtain ⟨hi_eq, hq_eq, _⟩ := hsp_eq (by omega) (by omega) (Or.inr rfl) (Or.inr rfl)
            (by omega); have ⟨hu, _⟩ := hpair hi_eq hq_eq; rw [hu]; omega
        · obtain ⟨hi_eq, hq_eq, _⟩ := hsp_eq (by omega) (by omega) (Or.inl rfl) (Or.inl rfl)
            (by omega); have ⟨_, hw⟩ := hpair hi_eq hq_eq; rw [hw]; omega
  let τ : Fin Φ.numVars → Bool := fun i ↦ decide
    ((inv ⟨spV Φ i.1 0, spV_lt i.2 (by omega)⟩).1 <
      (inv ⟨spV Φ i.1 1, spV_lt i.2 (by omega)⟩).1)
  have hstep : ∀ (i : Fin Φ.numVars) (q : ℕ) (hq : q < 3 * Φ.clauses.length),
      ((inv ⟨spV Φ i.1 (3 * q), spV_lt i.2 (by omega)⟩).1 <
        (inv ⟨spV Φ i.1 (3 * q + 1), spV_lt i.2 (by omega)⟩).1 →
       (inv ⟨spV Φ i.1 (3 * q + 2), spV_lt i.2 (by omega)⟩).1 <
        (inv ⟨spV Φ i.1 (3 * q + 3), spV_lt i.2 (by omega)⟩).1 ∧
       (inv ⟨spV Φ i.1 (3 * (q + 1)), spV_lt i.2 (by omega)⟩).1 <
        (inv ⟨spV Φ i.1 (3 * (q + 1) + 1), spV_lt i.2 (by omega)⟩).1) ∧
      ((inv ⟨spV Φ i.1 (3 * q + 1), spV_lt i.2 (by omega)⟩).1 <
        (inv ⟨spV Φ i.1 (3 * q), spV_lt i.2 (by omega)⟩).1 →
       (inv ⟨spV Φ i.1 (3 * q + 3), spV_lt i.2 (by omega)⟩).1 <
        (inv ⟨spV Φ i.1 (3 * q + 2), spV_lt i.2 (by omega)⟩).1 ∧
       (inv ⟨spV Φ i.1 (3 * (q + 1) + 1), spV_lt i.2 (by omega)⟩).1 <
        (inv ⟨spV Φ i.1 (3 * (q + 1)), spV_lt i.2 (by omega)⟩).1) := by
    intro i q hq
    let b0 : Fin _ := ⟨spV Φ i.1 (3 * q), spV_lt i.2 (by omega)⟩
    let b1 : Fin _ := ⟨spV Φ i.1 (3 * q + 1), spV_lt i.2 (by omega)⟩
    let u : Fin _ := ⟨spV Φ i.1 (3 * q + 2), spV_lt i.2 (by omega)⟩
    let w : Fin _ := ⟨spV Φ i.1 (3 * q + 3), spV_lt i.2 (by omega)⟩
    let bN : Fin _ := ⟨spV Φ i.1 (3 * q + 4), spV_lt i.2 (by omega)⟩
    have hweq : (⟨spV Φ i.1 (3 * (q + 1)), spV_lt i.2 (by omega)⟩ : Fin _) = w :=
      Fin.ext (by dsimp [w, spV]; omega)
    have hbNeq : (⟨spV Φ i.1 (3 * (q + 1) + 1), spV_lt i.2 (by omega)⟩ : Fin _) = bN :=
      Fin.ext (by dsimp [bN, spV]; omega)
    constructor
    · intro hb01
      have hbL : (inv b1).1 = (inv b0).1 + 1 ∧ (inv u).1 = (inv b1).1 + 1 :=
        (hbuf i.2 (by omega : q ≤ 3 * Φ.clauses.length)).elim id fun ⟨_, h⟩ ↦ absurd hb01 (by omega)
      obtain ⟨nu, hnu_inv, hnu_arc⟩ := hnext_arc (x := u) (by dsimp [u, spV]; omega)
      have huw : (inv u).1 < (inv w).1 := by
        rcases dirArc_out_sp i.2 (by omega : 3 * q + 2 < 9 * Φ.clauses.length + 3) hnu_arc with
          ⟨h0, _⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨hcl0, _⟩ <;>
          [ (rcases h0 with h0 | h0 <;> omega);
            (have hnw : nu = w := Fin.ext heq; rw [hnw] at hnu_inv; omega);
            (have hnb : nu = b1 := Fin.ext heq; rw [hnb] at hnu_inv; omega);
            (have ho := (h_cl_ord i q hq nu hcl0 nu.2).1 (Or.inl hnu_inv);
              dsimp only [u, w] at ho ⊢; omega)]
      obtain ⟨nw, hnw_inv, hnw_arc⟩ := hnext_arc (x := w) (by dsimp [w, spV]; omega)
      have hwb : (inv w).1 < (inv bN).1 := by
        rcases dirArc_out_sp i.2 (by omega : 3 * q + 3 < 9 * Φ.clauses.length + 3) hnw_arc with
          ⟨h0, _⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨hcl0, _⟩ <;>
          [ (rcases h0 with h0 | h0 <;> omega);
            (have hnb : nw = bN := Fin.ext heq; rw [hnb] at hnw_inv; omega);
            (have hnu : nw = u := Fin.ext heq; rw [hnu] at hnw_inv; omega);
            (have ho := (h_cl_ord i q hq nw hcl0 nw.2).2 (Or.inl hnw_inv);
              dsimp only [u, w] at ho huw ⊢; omega)]
      refine ⟨huw, ?_⟩
      rcases hbuf i.2 (by omega : q + 1 ≤ 3 * Φ.clauses.length) with ⟨h1, _⟩ | ⟨_, h2⟩ <;>
        [rw [hweq, hbNeq] at h1 ⊢; rw [hweq, hbNeq] at h2] <;> omega
    · intro hb10
      have hbL : (inv b1).1 = (inv u).1 + 1 ∧ (inv b0).1 = (inv b1).1 + 1 :=
        (hbuf i.2 (by omega : q ≤ 3 * Φ.clauses.length)).elim
          (fun ⟨h, _⟩ ↦ absurd hb10 (by omega)) id
      obtain ⟨pu, hpu_inv, hpu_arc⟩ := hprev_arc (x := u) (by dsimp [u, spV]; omega)
      have hwu : (inv w).1 < (inv u).1 := by
        rcases dirArc_in_sp i.2 (by omega : 3 * q + 2 < 9 * Φ.clauses.length + 3) hpu_arc with
          ⟨h0, _⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨hcl0, _⟩ <;>
          [ (rcases h0 with h0 | h0 <;> omega);
            (have hpw : pu = w := Fin.ext heq; rw [hpw] at hpu_inv; omega);
            (have hpb : pu = b1 := Fin.ext heq; rw [hpb] at hpu_inv; omega);
            (have ho := (h_cl_ord i q hq pu hcl0 pu.2).2 (Or.inr hpu_inv.symm);
              dsimp only [u, w] at ho ⊢; omega)]
      obtain ⟨pw, hpw_inv, hpw_arc⟩ := hprev_arc (x := w) (by dsimp [w, spV]; omega)
      have hbw : (inv bN).1 < (inv w).1 := by
        rcases dirArc_in_sp i.2 (by omega : 3 * q + 3 < 9 * Φ.clauses.length + 3) hpw_arc with
          ⟨h0, _⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨hcl0, _⟩ <;>
          [ (rcases h0 with h0 | h0 <;> omega);
            (have hpb : pw = bN := Fin.ext heq; rw [hpb] at hpw_inv; omega);
            (have hpu : pw = u := Fin.ext heq; rw [hpu] at hpw_inv; omega);
            (have ho := (h_cl_ord i q hq pw hcl0 pw.2).1 (Or.inr hpw_inv.symm);
              dsimp only [u, w] at ho hwu ⊢; omega)]
      refine ⟨hwu, ?_⟩
      rcases hbuf i.2 (by omega : q + 1 ≤ 3 * Φ.clauses.length) with ⟨h1, _⟩ | ⟨_, h2⟩ <;>
        [rw [hweq, hbNeq] at h1; rw [hweq, hbNeq] at h2 ⊢] <;> omega
  have hmono : ∀ (i : Fin Φ.numVars) (q : ℕ) (hq : q ≤ 3 * Φ.clauses.length),
      (τ i = true → (inv ⟨spV Φ i.1 (3 * q), spV_lt i.2 (by omega)⟩).1 <
        (inv ⟨spV Φ i.1 (3 * q + 1), spV_lt i.2 (by omega)⟩).1) ∧
      (τ i = false → (inv ⟨spV Φ i.1 (3 * q + 1), spV_lt i.2 (by omega)⟩).1 <
        (inv ⟨spV Φ i.1 (3 * q), spV_lt i.2 (by omega)⟩).1) := by
    intro i q hq; induction q with
    | zero =>
      simp only [Nat.mul_zero, Nat.zero_add, τ, decide_eq_true_eq, decide_eq_false_iff_not]
      have hb0 := hbuf i.2 (Nat.zero_le _); simp only [Nat.mul_zero, Nat.zero_add] at hb0
      exact ⟨fun h ↦ h, fun h ↦ by rcases hb0 with ⟨h1, _⟩ | ⟨_, h2⟩ <;> omega⟩
    | succ q ih =>
      obtain ⟨ihT, ihF⟩ := ih (by omega)
      exact ⟨fun h ↦ ((hstep i q (by omega)).1 (ihT h)).2,
        fun h ↦ ((hstep i q (by omega)).2 (ihF h)).2⟩
  rw [mem_threeSATLanguage_iff, ThreeSATInstance.isSatisfiable_iff]
  refine ⟨τ, fun c hc ↦ ?_⟩; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
  obtain ⟨r, hr, hc_cases⟩ := hcl_slot hj
  let i : Fin Φ.numVars := ⟨clauseSlotVar Φ j r, clauseSlotVar_lt hj r⟩
  have hmono_q := hmono i (3 * j + r) (by omega)
  have htau_eq : τ i = clauseSlotPol Φ j r := by
    rcases hc_cases with ⟨hpol, h1, h2⟩ | ⟨hpol, h1, h2⟩ <;> rw [hpol] <;> cases hτi : τ i
    · exfalso; have hwu := ((hstep i (3 * j + r) (by omega)).2 (hmono_q.2 hτi)).1
      dsimp only [i] at hwu; omega
    · rfl
    · rfl
    · exfalso; have huw := ((hstep i (3 * j + r) (by omega)).1 (hmono_q.1 hτi)).1
      dsimp only [i] at huw; omega
  exact clause_satisfies_of_slot hj r τ htau_eq

/-- Exact Karp soundness and completeness: `threeSATToHamiltonianPath Φ` has an $s$--$t$
Hamiltonian path if and only if `Φ` is satisfiable. -/
theorem threeSATToHamiltonianPath_mem_iff (Φ : ThreeSATInstance) :
    threeSATToHamiltonianPath Φ ∈ hamiltonianPathLanguage ↔ Φ ∈ threeSATLanguage := by
  rw [mem_hamiltonianPathLanguage_iff]
  change (∃ (hs : 0 < 4 * threeSATNumDirVerts Φ)
      (ht : 4 * Φ.numVars + 3 < 4 * threeSATNumDirVerts Φ)
      (p : (digraphToBipartiteGraph (N := threeSATNumDirVerts Φ)
        (fun u v ↦ threeSATDirArc Φ u.1 v.1)).Walk ⟨0, hs⟩ ⟨4 * Φ.numVars + 3, ht⟩),
      p.IsHamiltonian) ↔ Φ ∈ threeSATLanguage
  constructor
  · rintro ⟨_, _, p, hp⟩; exact threeSATToHamiltonianPath_dir_sound Φ
      ((digraphToBipartiteGraph_ham_iff _ ⟨0, by dsimp [threeSATNumDirVerts]; omega⟩
        ⟨Φ.numVars, by dsimp [threeSATNumDirVerts]; omega⟩).mp ⟨p, hp⟩)
  · intro hΦ; obtain ⟨p, hp⟩ := (digraphToBipartiteGraph_ham_iff _
      ⟨0, by dsimp [threeSATNumDirVerts]; omega⟩
      ⟨Φ.numVars, by dsimp [threeSATNumDirVerts]; omega⟩).mpr
      (threeSATToHamiltonianPath_dir_complete Φ hΦ)
    exact ⟨by dsimp [threeSATNumDirVerts]; omega, by dsimp [threeSATNumDirVerts]; omega, p, hp⟩

/-- Exact Karp soundness and completeness for the triangle-free restriction:
`threeSATToHamiltonianPath Φ` belongs to `triangleFreeHamiltonianPathLanguage` if and only if `Φ`
is satisfiable. -/
theorem threeSATToHamiltonianPath_mem_triangleFree_iff (Φ : ThreeSATInstance) :
    threeSATToHamiltonianPath Φ ∈ triangleFreeHamiltonianPathLanguage ↔ Φ ∈ threeSATLanguage := by
  rw [mem_triangleFreeHamiltonianPathLanguage_iff, threeSATToHamiltonianPath_mem_iff]
  exact ⟨And.right, fun h ↦ ⟨threeSATToHamiltonianPath_cliqueFree_three Φ, h⟩⟩

/-! ### Section 3: Polynomial-Time Computability and Unconditional $\mathrm{NP}$-Completeness -/

section LocalCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] : ComputableInPolyTime
    (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma psnd [Finite αΓ] [Finite βΓ] : ComputableInPolyTime
    (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma pconst [Finite αΓ] (b : β) : ComputableInPolyTime ea eb (fun _ ↦ b) :=
  computableInPolyTime_const ea eb b

private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) : ComputableInPolyTime ea unaryUnit
      (fun x ↦ f x + g x) := (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) : ComputableInPolyTime ea unaryUnit
      (fun x ↦ f x * g x) := (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) : ComputableInPolyTime ea unaryUnit
      (fun x ↦ f x - g x) := (hf.prodMk hg).comp computableInPolyTime_sub_unary

private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) : ComputableInPolyTime ea unaryUnit
      (fun x ↦ f x / g x) := (hf.prodMk hg).comp computableInPolyTime_div_unary

private lemma pmod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) : ComputableInPolyTime ea unaryUnit
      (fun x ↦ f x % g x) := (hf.prodMk hg).comp computableInPolyTime_mod_unary

private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) : ComputableInPolyTime ea encodeBool
      (fun x ↦ decide (f x ≤ g x)) := (hf.prodMk hg).comp computableInPolyTime_le_unary

private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) : ComputableInPolyTime ea encodeBool
      (fun x ↦ decide (f x < g x)) := (hf.prodMk hg).comp computableInPolyTime_lt_unary

private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) : ComputableInPolyTime ea encodeBool
      (fun x ↦ decide (f x = g x)) := (hf.prodMk hg).comp computableInPolyTime_eq_unary
end LocalCombinators

private lemma poly_clauseSlotVar (r : ℕ) :
    ComputableInPolyTime (encodeProdList encodeThreeSAT unaryUnit) unaryUnit
      (fun p ↦ clauseSlotVar p.1 p.2 r) := by
  by_cases hr0 : r = 0
  · exact computableInPolyTime_clauseLit1Var.of_eq fun ⟨_, _⟩ ↦ by simp [clauseSlotVar, hr0]
  · by_cases hr1 : r = 1 <;>
      [(exact computableInPolyTime_clauseLit2Var.of_eq fun ⟨_, _⟩ ↦ by simp [clauseSlotVar, hr1]);
       (exact computableInPolyTime_clauseLit3Var.of_eq fun ⟨_, _⟩ ↦ by
         simp [clauseSlotVar, hr0, hr1])]

private lemma poly_clauseSlotPol (r : ℕ) :
    ComputableInPolyTime (encodeProdList encodeThreeSAT unaryUnit) encodeBool
      (fun p ↦ clauseSlotPol p.1 p.2 r) := by
  by_cases hr0 : r = 0
  · exact computableInPolyTime_clauseLit1Pol.of_eq fun ⟨_, _⟩ ↦ by simp [clauseSlotPol, hr0]
  · by_cases hr1 : r = 1 <;>
      [(exact computableInPolyTime_clauseLit2Pol.of_eq fun ⟨_, _⟩ ↦ by simp [clauseSlotPol, hr1]);
       (exact computableInPolyTime_clauseLit3Pol.of_eq fun ⟨_, _⟩ ↦ by
         simp [clauseSlotPol, hr0, hr1])]

private lemma poly_slotMatch {α : Type} (ea : α → List (Bool ⊕ (Unit ⊕ Unit)))
    {fΦ : α → ThreeSATInstance} {fj fi fb : α → ℕ}
    (hfΦ : ComputableInPolyTime ea encodeThreeSAT fΦ)
    (hfj : ComputableInPolyTime ea unaryUnit fj) (hfi : ComputableInPolyTime ea unaryUnit fi)
    (hfb : ComputableInPolyTime ea unaryUnit fb) (r : ℕ) (isToClause : Bool) :
    ComputableInPolyTime ea encodeBool
      (fun x ↦ slotMatch (fΦ x) (fj x) (fi x) (fb x) r isToClause) :=
  let hvar := (hfΦ.prodMk hfj).comp (poly_clauseSlotVar r)
  let hpol := (hfΦ.prodMk hfj).comp (poly_clauseSlotPol r)
  let hoff := ComputableInPolyTime.ite (hpol.beq_bool (pconst isToClause)) (pconst 2) (pconst 3)
  ((peq hfi hvar).and (peq hfb (padd (pmul (pconst 3)
    (padd (pmul (pconst 3) hfj) (pconst r))) hoff))).of_eq fun x ↦ by simp [slotMatch]

private lemma computableInPolyTime_threeSATDirArc :
    ComputableInPolyTime (encodeProdList encodeThreeSAT (encodeProdList unaryUnit unaryUnit))
      encodeBool (fun q : ThreeSATInstance × ℕ × ℕ ↦ threeSATDirArc q.1 q.2.1 q.2.2) := by
  let enc := encodeProdList encodeThreeSAT (encodeProdList unaryUnit unaryUnit)
  have hΦ : ComputableInPolyTime enc encodeThreeSAT (fun q : ThreeSATInstance × ℕ × ℕ ↦ q.1) :=
    pfst
  have hu : ComputableInPolyTime enc unaryUnit (fun q : ThreeSATInstance × ℕ × ℕ ↦ q.2.1) :=
    psnd.comp pfst
  have hv : ComputableInPolyTime enc unaryUnit (fun q : ThreeSATInstance × ℕ × ℕ ↦ q.2.2) :=
    psnd.comp psnd
  have hn := hΦ.comp computableInPolyTime_numVars_threeSAT
  have hm := hΦ.comp computableInPolyTime_numClauses_threeSAT
  have hK := padd (pmul (pconst 9) hm) (pconst 3)
  have hspBase := padd hn (pconst 1); have hclBase := padd hspBase (pmul hn hK)
  have hhubToSp := (plt hu hn).and ((peq hv (padd hspBase (pmul hu hK))).or
      (peq hv (padd (padd hspBase (pmul hu hK)) (psub hK (pconst 1)))))
  have hbU := pmod (psub hu hspBase) hK; have hiU := pdiv (psub hu hspBase) hK
  have hspU := (ple hspBase hu).and (plt hu hclBase)
  have hspToHub := (hspU.and ((peq hbU (pconst 0)).or (peq hbU (psub hK (pconst 1))))).and
    (peq hv (padd hiU (pconst 1)))
  have hspToSp := hspU.and (((plt (padd hbU (pconst 1)) hK).and (peq hv (padd hu (pconst 1)))).or
      ((plt (pconst 0) hbU).and (peq hv (psub hu (pconst 1)))))
  have hjV := psub hv hclBase; have hbV := pmod (psub hv hspBase) hK
  have hiV := pdiv (psub hv hspBase) hK; have hjU := psub hu hclBase
  have hspToCl := (hspU.and ((ple hclBase hv).and (plt hv (padd hclBase hm)))).and
    (((poly_slotMatch enc hΦ hjV hiU hbU 0 true).or (poly_slotMatch enc hΦ hjV hiU hbU 1 true)).or
      (poly_slotMatch enc hΦ hjV hiU hbU 2 true))
  have hclToSp := (((ple hclBase hu).and (plt hu (padd hclBase hm))).and
      ((ple hspBase hv).and (plt hv hclBase))).and
    (((poly_slotMatch enc hΦ hjU hiV hbV 0 false).or
      (poly_slotMatch enc hΦ hjU hiV hbV 1 false)).or
      (poly_slotMatch enc hΦ hjU hiV hbV 2 false))
  refine ((((hhubToSp.or hspToHub).or hspToSp).or hspToCl).or hclToSp).of_eq fun ⟨Φ, u, v⟩ ↦ ?_
  simp only [threeSATDirArc, Function.comp_apply, Bool.and_assoc]

/-- The Karp reduction `threeSATToHamiltonianPath` is computable in polynomial time from
`encodeThreeSAT` to `encodeHamiltonianPath`. -/
theorem computableInPolyTime_threeSATToHamiltonianPath :
    ComputableInPolyTime encodeThreeSAT encodeHamiltonianPath threeSATToHamiltonianPath := by
  let enc := encodeProdList encodeThreeSAT unaryUnit
  have hΦ : ComputableInPolyTime enc encodeThreeSAT (fun q : ThreeSATInstance × ℕ ↦ q.1) := pfst
  have hk : ComputableInPolyTime enc unaryUnit (fun q : ThreeSATInstance × ℕ ↦ q.2) := psnd
  have hn0 := computableInPolyTime_numVars_threeSAT
  have hm0 := computableInPolyTime_numClauses_threeSAT
  have h4N0 := pmul (pconst 4) (padd (padd (padd hn0 (pconst 1))
    (pmul hn0 (padd (pmul (pconst 9) hm0) (pconst 3)))) hm0)
  have hx := pdiv hk (hΦ.comp h4N0); have hy := pmod hk (hΦ.comp h4N0)
  have hxDiv := pdiv hx (pconst 4); have hxMod := pmod hx (pconst 4)
  have hyDiv := pdiv hy (pconst 4); have hyMod := pmod hy (pconst 4)
  have h1 := (peq hxDiv hyDiv).and
    ((peq (padd hxMod (pconst 1)) hyMod).or (peq (padd hyMod (pconst 1)) hxMod))
  have h2 := ((peq hxMod (pconst 3)).and (peq hyMod (pconst 0))).and ((peq hxDiv hyDiv).not.and
    ((hΦ.prodMk (hxDiv.prodMk hyDiv)).comp computableInPolyTime_threeSATDirArc))
  have h3 := ((peq hyMod (pconst 3)).and (peq hxMod (pconst 0))).and ((peq hyDiv hxDiv).not.and
    ((hΦ.prodMk (hyDiv.prodMk hxDiv)).comp computableInPolyTime_threeSATDirArc))
  have hG : ComputableInPolyTime encodeThreeSAT SimpleGraph.encodeFinGraph
      (fun Φ ↦ (threeSATToHamiltonianPath Φ).1.1) := by
    refine ((pmul h4N0 h4N0).build_bool_list ((h1.or h2).or h3)).of_encode_eq fun Φ ↦ ?_
    let G := (threeSATToHamiltonianPath Φ).1.1
    have hG1 : G.1 = 4 * threeSATNumDirVerts Φ := rfl
    have hpos : 0 < G.1 := by rw [hG1]; dsimp [threeSATNumDirVerts]; omega
    refine List.ext_getElem (by simp only [SimpleGraph.length_encodeFinGraph,
      List.length_map, List.length_range]; rfl) fun k hk1 _ ↦ ?_
    rw [SimpleGraph.length_encodeFinGraph] at hk1
    let x : Fin G.1 := ⟨k / G.1, Nat.div_lt_of_lt_mul hk1⟩
    let y : Fin G.1 := ⟨k % G.1, Nat.mod_lt k hpos⟩
    have hgetD := encodeFinGraph_getD_entry G x y
    rw [show x.1 * G.1 + y.1 = k by dsimp [x, y]; rw [Nat.mul_comm]; exact Nat.div_add_mod k G.1,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by
        rw [SimpleGraph.length_encodeFinGraph]; exact hk1), Option.getD_some] at hgetD
    rw [hgetD]; simp only [List.getElem_map, List.getElem_range]
    apply Bool.eq_iff_iff.mpr; let _ := Classical.decRel G.2.Adj
    simp only [decide_eq_true_eq, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, Function.comp_apply]
    change G.2.Adj x y ↔ _; dsimp only [G, threeSATToHamiltonianPath, x, y]
    simp only [threeSATDirArc, slotMatch, clauseSlotVar, clauseSlotPol,
      Bool.and_assoc, and_assoc, or_assoc]; rfl
  have hs : ComputableInPolyTime encodeThreeSAT unaryUnit
      (fun Φ ↦ (threeSATToHamiltonianPath Φ).1.2) := pconst 0
  have ht : ComputableInPolyTime encodeThreeSAT unaryUnit
      (fun Φ ↦ (threeSATToHamiltonianPath Φ).2) :=
    (padd (pmul (pconst 4) hn0) (pconst 3)).of_eq fun _ ↦ rfl
  exact (hG.prodMk hs).prodMk ht

/-- Polynomial-time many-one reduction from canonical 3-SAT to $s$--$t$ Hamiltonian Path. -/
theorem polyTimeManyOneReducible_threeSAT_hamiltonianPath :
    PolyTimeManyOneReducible encodeThreeSAT encodeHamiltonianPath
      threeSATLanguage hamiltonianPathLanguage :=
  polyTimeManyOneReducible_iff.mpr ⟨threeSATToHamiltonianPath,
    computableInPolyTime_threeSATToHamiltonianPath,
    fun Φ ↦ (threeSATToHamiltonianPath_mem_iff Φ).symm⟩

/-- Polynomial-time many-one reduction from canonical 3-SAT to Triangle-Free $s$--$t$ Hamiltonian
Path. -/
theorem polyTimeManyOneReducible_threeSAT_triangleFreeHamiltonianPath :
    PolyTimeManyOneReducible encodeThreeSAT encodeHamiltonianPath
      threeSATLanguage triangleFreeHamiltonianPathLanguage :=
  polyTimeManyOneReducible_iff.mpr ⟨threeSATToHamiltonianPath,
    computableInPolyTime_threeSATToHamiltonianPath,
    fun Φ ↦ (threeSATToHamiltonianPath_mem_triangleFree_iff Φ).symm⟩

/-- $s$--$t$ Hamiltonian Path (`hamiltonianPathLanguage`) is unconditionally $\mathrm{NP}$-hard
under `encodeHamiltonianPath`. -/
theorem hamiltonianPathLanguage_isNPHard : IsNPHard encodeHamiltonianPath hamiltonianPathLanguage :=
  IsNPHard.of_threeSAT_reducible polyTimeManyOneReducible_threeSAT_hamiltonianPath

/-- $s$--$t$ Hamiltonian Path (`hamiltonianPathLanguage`) is unconditionally
$\mathrm{NP}$-complete under `encodeHamiltonianPath`. -/
theorem hamiltonianPathLanguage_isNPComplete :
    IsNPComplete encodeHamiltonianPath hamiltonianPathLanguage :=
  IsNPComplete.of_threeSAT_reducible hamiltonianPathLanguage_inNP
    polyTimeManyOneReducible_threeSAT_hamiltonianPath

/-- $\mathrm{P} = \mathrm{NP}$ collapse criterion for $s$--$t$ Hamiltonian Path:
`hamiltonianPathLanguage` belongs to `InP encodeHamiltonianPath` if and only if
`InP encodeHamiltonianPath` and `InNP encodeHamiltonianPath` coincide. -/
theorem inP_hamiltonianPathLanguage_iff_eq :
    InP encodeHamiltonianPath hamiltonianPathLanguage ↔
      {S : Set HamiltonianPathInstance | InP encodeHamiltonianPath S} =
        {S : Set HamiltonianPathInstance | InNP encodeHamiltonianPath S} :=
  hamiltonianPathLanguage_isNPComplete.inP_iff_eq

/-- Triangle-Free $s$--$t$ Hamiltonian Path (`triangleFreeHamiltonianPathLanguage`) is
unconditionally $\mathrm{NP}$-hard under `encodeHamiltonianPath`. -/
theorem triangleFreeHamiltonianPathLanguage_isNPHard :
    IsNPHard encodeHamiltonianPath triangleFreeHamiltonianPathLanguage :=
  IsNPHard.of_threeSAT_reducible polyTimeManyOneReducible_threeSAT_triangleFreeHamiltonianPath

/-- Triangle-Free $s$--$t$ Hamiltonian Path (`triangleFreeHamiltonianPathLanguage`) is
unconditionally $\mathrm{NP}$-complete under `encodeHamiltonianPath`. -/
theorem triangleFreeHamiltonianPathLanguage_isNPComplete :
    IsNPComplete encodeHamiltonianPath triangleFreeHamiltonianPathLanguage :=
  IsNPComplete.of_threeSAT_reducible triangleFreeHamiltonianPathLanguage_inNP
    polyTimeManyOneReducible_threeSAT_triangleFreeHamiltonianPath

/-- $\mathrm{P} = \mathrm{NP}$ collapse criterion for Triangle-Free $s$--$t$ Hamiltonian Path:
`triangleFreeHamiltonianPathLanguage` belongs to `InP encodeHamiltonianPath` if and only if
`InP encodeHamiltonianPath` and `InNP encodeHamiltonianPath` coincide. -/
theorem inP_triangleFreeHamiltonianPathLanguage_iff_eq :
    InP encodeHamiltonianPath triangleFreeHamiltonianPathLanguage ↔
      {S : Set HamiltonianPathInstance | InP encodeHamiltonianPath S} =
        {S : Set HamiltonianPathInstance | InNP encodeHamiltonianPath S} :=
  triangleFreeHamiltonianPathLanguage_isNPComplete.inP_iff_eq

/-- Concrete positive reduction witness: `threeSATToHamiltonianPath satWitnessThreeSAT` belongs
to `triangleFreeHamiltonianPathLanguage`. -/
theorem threeSATToHamiltonianPath_satWitness_mem :
    threeSATToHamiltonianPath satWitnessThreeSAT ∈ triangleFreeHamiltonianPathLanguage :=
  (threeSATToHamiltonianPath_mem_triangleFree_iff satWitnessThreeSAT).mpr satWitnessThreeSAT_mem

/-- Concrete negative reduction witness: `threeSATToHamiltonianPath unsatWitnessThreeSAT` does
not belong to `hamiltonianPathLanguage`. -/
theorem threeSATToHamiltonianPath_unsatWitness_not_mem :
    threeSATToHamiltonianPath unsatWitnessThreeSAT ∉ hamiltonianPathLanguage := fun h ↦
  unsatWitnessThreeSAT_not_mem ((threeSATToHamiltonianPath_mem_iff unsatWitnessThreeSAT).mp h)

end Computability
