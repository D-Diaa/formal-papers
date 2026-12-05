module

public import PaperLib.Combinatorics.Digraph.MetricGirth
public import Mathlib.Basic.Real.Basic

/-!
# Shen's Digirth–Defect Theorem and Vertex Blow-Ups

This module formalizes Jian Shen's (2000) digirth–defect lower bound on the order of finite
loopless digraphs, together with the outdegree defect invariant, vertex blow-up construction,
defect-elimination blow-up, and an additive-error digirth corollary:

1. **Outdegree defect (`Digraph.outDegreeDefect`)**:
   the total outdegree shortfall `∑ u : V, (r - D.outDegree u)` relative to a target threshold
   `r : ℕ`, with filtered-sum representation, vanishing characterization, antitonicity in `D`,
   monotonicity in `r`, empty-digraph evaluation, and isomorphism invariance.
2. **Vertex blow-up (`Digraph.blowUp`) and defect elimination**:
   replacing each vertex `v : V` by an independent fiber `Fin (s v)` with adjacency inherited from
   `D`, preserving looplessness, expressing blown-up outdegrees via `Set.indicator`, preserving
   extended digirth whenever `∀ v, 1 ≤ s v`, and eliminating all outdegree defect on any sink-free
   finite digraph by adding `D.outDegreeDefect r` vertices while preserving digirth and
   looplessness.
3. **Shen's digirth theorem (`Digraph.shen_digirth_of_le_outDegree`, `Digraph.shen_digirth_defect`)
   and additive corollary (`Digraph.egirth_le_shen_add_two_mul_sq`,
   `Digraph.exists_indexedCycle_le_shen_add_two_mul_sq`)**:
   a proof under standard Lean axioms by nested induction on `(r, Fintype.card V)` that every
   finite loopless digraph with minimum outdegree at least `r ≥ 1` and finite digirth
   `g ≥ 2 * r - 1` has at least `r * (g - 1) + 1` vertices, its defect-extended version on
   sink-free digraphs, and the real-valued upper bound
   `(Fintype.card V + r + D.outDegreeDefect r) / r + 2 * r ^ 2` for both `Digraph.egirth` and
   `Digraph.IndexedCycle`.
4. **Non-vacuity and sharpness witnesses**:
   explicit realizations on the directed 3-cycle (`Fin 3`, attaining exact equality
   `1 * (3 - 1) + 1 = 3`), the directed 5-cycle (`Fin 5`, `r = 2`, `g = 5`, defect `5`), the
   2-fold vertex blow-up of the directed 3-cycle (`6` vertices, `r = 2`, `g = 3`), and the empty
   digraph `⊥` on `Fin 2` witnessing the sink-free hypothesis.

## Main declarations

- `Digraph.outDegreeDefect`, `Digraph.outDegreeDefect_def`, `Digraph.outDegreeDefect_eq_sum_filter`,
  `Digraph.outDegreeDefect_zero`, `Digraph.outDegreeDefect_eq_zero_iff`,
  `Digraph.outDegreeDefect_anti`, `Digraph.outDegreeDefect_mono`, `Digraph.outDegreeDefect_bot`,
  `Digraph.Iso.outDegreeDefect_eq`
- `Digraph.blowUp`, `Digraph.blowUp_def`, `Digraph.blowUp_adj`, `Digraph.IsLoopless.blowUp`,
  `Digraph.outDegree_blowUp`, `Digraph.outDegree_blowUp_const`, `Digraph.egirth_le_egirth_blowUp`,
  `Digraph.egirth_blowUp_of_forall_pos`, `Digraph.exists_blowUp_defect_elimination`
- `Digraph.egirth_le_edist_add_edist_of_ne`, `Digraph.le_card_of_egirth_eq_natCast`,
  `Digraph.exists_egirth_eq_natCast_of_not_isSink`, `Digraph.shen_digirth_of_le_outDegree`,
  `Digraph.shen_digirth_defect`, `Digraph.egirth_le_shen_add_two_mul_sq`,
  `Digraph.exists_indexedCycle_le_shen_add_two_mul_sq`
- `Digraph.exists_fin_three_shen_digirth_tight`, `Digraph.exists_fin_five_shen_digirth_defect`,
  `Digraph.exists_blowUp_fin_three_shen_digirth`,
  `Digraph.bot_fin_two_isSink_and_outDegreeDefect_two`
-/

@[expose] public section

open Finset Function

namespace Digraph

section OutDegreeDefect
variable {V : Type*} [Fintype V]

/-- The outdegree defect of a finite digraph `D` relative to a threshold `r : ℕ`, defined as the
sum `∑ u : V, (r - D.outDegree u)` of all vertex outdegree shortfalls below `r`. -/
noncomputable def outDegreeDefect (D : Digraph V) (r : ℕ) : ℕ :=
  ∑ u : V, (r - D.outDegree u)

/-- Definitional unfolding of `Digraph.outDegreeDefect`. -/
lemma outDegreeDefect_def (D : Digraph V) (r : ℕ) :
    D.outDegreeDefect r = ∑ u : V, (r - D.outDegree u) := rfl

/-- The outdegree defect relative to `r` may be summed solely over vertices with outdegree at most
`r`. -/
theorem outDegreeDefect_eq_sum_filter (D : Digraph V) (r : ℕ) :
    D.outDegreeDefect r =
      ∑ u ∈ Finset.univ.filter (fun u ↦ D.outDegree u ≤ r), (r - D.outDegree u) := by
  rw [outDegreeDefect_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases h : D.outDegree u ≤ r
  · simp [h]
  · simp [h, Nat.sub_eq_zero_of_le (le_of_not_ge h)]

/-- The outdegree defect at threshold `0` is always `0`. -/
@[simp, grind =] theorem outDegreeDefect_zero (D : Digraph V) : D.outDegreeDefect 0 = 0 := by
  simp [outDegreeDefect_def]

/-- The outdegree defect relative to `r` vanishes if and only if every vertex has outdegree at
least `r`. -/
theorem outDegreeDefect_eq_zero_iff {D : Digraph V} {r : ℕ} :
    D.outDegreeDefect r = 0 ↔ ∀ u, r ≤ D.outDegree u := by
  rw [outDegreeDefect_def, Finset.sum_eq_zero_iff]; simp [Nat.sub_eq_zero_iff_le]

/-- Adding arcs cannot increase the outdegree defect. -/
@[gcongr] theorem outDegreeDefect_anti {D₁ D₂ : Digraph V} (h : D₁ ≤ D₂) (r : ℕ) :
    D₂.outDegreeDefect r ≤ D₁.outDegreeDefect r :=
  Finset.sum_le_sum fun u _ ↦ Nat.sub_le_sub_left (outDegree_mono h u) r

/-- Outdegree defect is monotone in the threshold parameter `r`. -/
@[gcongr] theorem outDegreeDefect_mono (D : Digraph V) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    D.outDegreeDefect r₁ ≤ D.outDegreeDefect r₂ :=
  Finset.sum_le_sum fun u _ ↦ Nat.sub_le_sub_right h (D.outDegree u)

/-- In the empty digraph `⊥`, the outdegree defect at threshold `r` equals `Fintype.card V * r`. -/
@[simp] theorem outDegreeDefect_bot (r : ℕ) :
    (⊥ : Digraph V).outDegreeDefect r = Fintype.card V * r := by
  simp [outDegreeDefect_def]

/-- Digraph isomorphisms preserve the outdegree defect. -/
theorem Iso.outDegreeDefect_eq {W : Type*} [Fintype W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) (r : ℕ) : E.outDegreeDefect r = D.outDegreeDefect r := by
  rw [outDegreeDefect_def, outDegreeDefect_def, ← φ.toEquiv.sum_comp (fun w ↦ r - E.outDegree w)]
  exact Finset.sum_congr rfl fun v _ ↦ by
    change r - E.outDegree (φ v) = r - D.outDegree v; rw [φ.outDegree_eq v]

end OutDegreeDefect

section BlowUp
variable {V : Type*}

/-- The vertex blow-up of a digraph `D` with multiplicity function `s : V → ℕ`: each vertex
`v : V` is replaced by `s v` copies `⟨v, i⟩` (`i : Fin (s v)`), with an arc from `x` to `y`
precisely when `D.Adj x.1 y.1`. -/
def blowUp (D : Digraph V) (s : V → ℕ) : Digraph (Σ v : V, Fin (s v)) where
  Adj x y := D.Adj x.1 y.1

/-- Definitional unfolding of `Digraph.blowUp`. -/
lemma blowUp_def (D : Digraph V) (s : V → ℕ) :
    D.blowUp s = ⟨fun x y ↦ D.Adj x.1 y.1⟩ := rfl

/-- Adjacency in `D.blowUp s` depends only on the base vertices in `D`. -/
@[simp, grind =] theorem blowUp_adj (D : Digraph V) (s : V → ℕ) (x y : Σ v : V, Fin (s v)) :
    (D.blowUp s).Adj x y ↔ D.Adj x.1 y.1 := .rfl

/-- Every vertex blow-up of a loopless digraph is loopless. -/
theorem IsLoopless.blowUp {D : Digraph V} (hD : D.IsLoopless) (s : V → ℕ) :
    (D.blowUp s).IsLoopless := fun x hx ↦ hD x.1 hx

private lemma sum_indicator_outNeighborSet [Fintype V] (D : Digraph V) [DecidableRel D.Adj]
    (u : V) (s : V → ℕ) :
    ∑ w : V, (D.outNeighborSet u).indicator s w =
      ∑ w ∈ Finset.univ.filter (fun w : V ↦ D.Adj u w), s w := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  by_cases h : D.Adj u w
  · simp [h]
  · simp [Set.indicator, h]

/-- In a finite digraph `D`, the outdegree of a blown-up vertex `x` in `D.blowUp s` equals the sum
of multiplicities `s w` over all out-neighbors `w` of `x.1` in `D`. -/
theorem outDegree_blowUp [Fintype V] (D : Digraph V) (s : V → ℕ) (x : Σ v : V, Fin (s v)) :
    (D.blowUp s).outDegree x = ∑ w : V, (D.outNeighborSet x.1).indicator s w := by
  classical
  rw [outDegree_eq_card_filter, sum_indicator_outNeighborSet]
  have hbij : #(Finset.univ.filter (fun y : Σ v : V, Fin (s v) ↦ (D.blowUp s).Adj x y)) =
      #((Finset.univ.filter (fun w : V ↦ D.Adj x.1 w)).sigma
        (fun w ↦ (Finset.univ : Finset (Fin (s w))))) := by
    refine Finset.card_bij (fun y _ ↦ y) ?_ (fun _ _ _ _ h ↦ h) ?_
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, blowUp_adj] at hy
      exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, Finset.mem_univ _⟩
    · intro y hy
      rcases Finset.mem_sigma.mp hy with ⟨hy1, _⟩
      exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy1).2⟩, rfl⟩
  rw [hbij, Finset.card_sigma]
  simp

/-- Blowing up every vertex of a finite digraph by a constant multiplicity `c` multiplies every
outdegree by `c`. -/
theorem outDegree_blowUp_const [Fintype V] (D : Digraph V) (c : ℕ) (x : Σ _ : V, Fin c) :
    (D.blowUp (fun _ ↦ c)).outDegree x = c * D.outDegree x.1 := by
  classical
  rw [outDegree_blowUp, outDegree_eq_card_filter, sum_indicator_outNeighborSet,
    Finset.sum_const, smul_eq_mul, mul_comm]

/-- Blowing up vertices cannot decrease the extended digirth. -/
theorem egirth_le_egirth_blowUp (D : Digraph V) (s : V → ℕ) :
    D.egirth ≤ (D.blowUp s).egirth := by
  rw [le_egirth_iff]
  intro x c hc
  let π : (D.blowUp s).Hom D := ⟨Sigma.fst, fun hadj ↦ hadj⟩
  have hpos : 0 < (π.mapArrowWalk c).length := by
    rw [π.length_mapArrowWalk]
    exact ((TauCeti.ArrowWalk.isCycle_def c).mp hc).1
  simpa only [π.length_mapArrowWalk] using egirth_le_length_of_closed_walk (π.mapArrowWalk c) hpos

/-- Blowing up every vertex with positive multiplicity preserves the extended digirth. -/
theorem egirth_blowUp_of_forall_pos {D : Digraph V} {s : V → ℕ} (hs : ∀ v, 1 ≤ s v) :
    (D.blowUp s).egirth = D.egirth := by
  refine le_antisymm ?_ (egirth_le_egirth_blowUp D s)
  let ι : D.Hom (D.blowUp s) := ⟨fun v ↦ ⟨v, ⟨0, hs v⟩⟩, fun hadj ↦ hadj⟩
  exact Hom.egirth_le_of_injective ι fun u v h ↦ congrArg Sigma.fst h

/-- **Defect-elimination blow-up**: if a finite digraph `D` has no sinks, then for any target
outdegree `r : ℕ` there exists a positive multiplicity function `s : V → ℕ` whose blow-up has
`Fintype.card V + D.outDegreeDefect r` vertices, minimum outdegree at least `r`, the same extended
digirth as `D`, and preserves looplessness. -/
theorem exists_blowUp_defect_elimination [Fintype V] {D : Digraph V}
    (hsink : ∀ v, ¬ D.IsSink v) (r : ℕ) :
    ∃ s : V → ℕ,
      Fintype.card (Σ v : V, Fin (s v)) = Fintype.card V + D.outDegreeDefect r ∧
      (∀ v, 1 ≤ s v) ∧
      (∀ x, r ≤ (D.blowUp s).outDegree x) ∧
      (D.blowUp s).egirth = D.egirth ∧
      (D.IsLoopless → (D.blowUp s).IsLoopless) := by
  classical
  have hex : ∀ v : V, ∃ w : V, D.Adj v w := fun v ↦ by
    have h := hsink v; rw [isSink_iff] at h; push Not at h; exact h
  choose f hf using hex
  let s : V → ℕ := fun w ↦
    1 + ∑ v ∈ Finset.univ.filter (fun v : V ↦ f v = w), (r - D.outDegree v)
  have hs_pos : ∀ v : V, 1 ≤ s v := fun v ↦ Nat.le_add_right 1 _
  have hcard : Fintype.card (Σ v : V, Fin (s v)) = Fintype.card V + D.outDegreeDefect r := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin, s, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, mul_one, outDegreeDefect_def]
    exact congrArg (Fintype.card V + ·) (Finset.sum_fiberwise Finset.univ f _)
  have hdeg : ∀ x : Σ v : V, Fin (s v), r ≤ (D.blowUp s).outDegree x := by
    intro x
    rw [outDegree_blowUp, sum_indicator_outNeighborSet]
    have hsplit : ∑ w ∈ Finset.univ.filter (fun w : V ↦ D.Adj x.1 w), s w =
        D.outDegree x.1 +
          ∑ w ∈ Finset.univ.filter (fun w : V ↦ D.Adj x.1 w),
            ∑ v ∈ Finset.univ.filter (fun v : V ↦ f v = w), (r - D.outDegree v) := by
      simp only [s, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
        outDegree_eq_card_filter]
    rw [hsplit]
    have hmem_v : x.1 ∈ Finset.univ.filter (fun v : V ↦ f v = f x.1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    have hmem_w : f x.1 ∈ Finset.univ.filter (fun w : V ↦ D.Adj x.1 w) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf x.1⟩
    have hle₁ := Finset.single_le_sum (f := fun v ↦ r - D.outDegree v)
      (fun _ _ ↦ Nat.zero_le _) hmem_v
    have hle₂ := Finset.single_le_sum
      (f := fun w ↦ ∑ v ∈ Finset.univ.filter (fun v : V ↦ f v = w), (r - D.outDegree v))
      (fun _ _ ↦ Nat.zero_le _) hmem_w
    omega
  exact ⟨s, hcard, hs_pos, hdeg, egirth_blowUp_of_forall_pos hs_pos, fun hloop ↦ hloop.blowUp s⟩

end BlowUp

section ShenHelpers
variable {V : Type*}

/-- **Round-trip digirth bound**: for any two distinct vertices `u ≠ v` in a digraph `D`,
`D.egirth ≤ D.edist u v + D.edist v u`. -/
theorem egirth_le_edist_add_edist_of_ne {D : Digraph V} {u v : V} (hne : u ≠ v) :
    D.egirth ≤ D.edist u v + D.edist v u := by
  by_cases huv : D.edist u v = ⊤
  · simp [huv]
  by_cases hvu : D.edist v u = ⊤
  · simp [hvu]
  obtain ⟨p, hp⟩ := exists_arrowWalk_length_eq_edist_of_ne_top huv
  obtain ⟨q, hq⟩ := exists_arrowWalk_length_eq_edist_of_ne_top hvu
  have hp_pos : 0 < p.length := by exact_mod_cast (hp ▸ edist_pos_of_ne (D := D) hne)
  have hcomp_len : (p.comp q).length = p.length + q.length :=
    @Quiver.Path.length_comp V ⟨D.AdjHom⟩ u v p u q
  have hle := egirth_le_length_of_closed_walk (p.comp q) (by omega)
  rwa [hcomp_len, Nat.cast_add, hp, hq] at hle

/-- Every finite digraph with finite extended digirth `g` satisfies `g ≤ Fintype.card V`. -/
theorem le_card_of_egirth_eq_natCast [Fintype V] {D : Digraph V} {g : ℕ}
    (hg : D.egirth = (g : ℕ∞)) : g ≤ Fintype.card V := by
  obtain ⟨v, c, hc, hlen⟩ := exists_isCycle_length_eq_egirth_of_ne_top (hg ▸ ENat.natCast_ne_top g)
  have hclen : c.length = g := Nat.cast_injective (hlen.trans hg)
  have hpos : 1 ≤ g := hclen ▸ ((TauCeti.ArrowWalk.isCycle_def c).mp hc).1
  obtain ⟨C⟩ := (exists_isCycle_length_eq_iff_nonempty_indexedCycle hpos).mp ⟨v, c, hc, hclen⟩
  simpa using Fintype.card_le_of_injective C.vertex C.injective

/-- Every finite nonempty sink-free digraph has finite extended digirth `g` with `1 ≤ g` and
`g ≤ Fintype.card V`. -/
theorem exists_egirth_eq_natCast_of_not_isSink [Fintype V] [Nonempty V] {D : Digraph V}
    (hsink : ∀ v, ¬ D.IsSink v) :
    ∃ g : ℕ, D.egirth = (g : ℕ∞) ∧ 1 ≤ g ∧ g ≤ Fintype.card V := by
  have hnot_acyc : ¬ D.IsAcyclic := fun hacyc ↦ by
    obtain ⟨v, hv⟩ := hacyc.exists_isSink; exact hsink v hv
  obtain ⟨g, hg⟩ := ENat.ne_top_iff_exists.mp (egirth_ne_top_iff_not_isAcyclic.mpr hnot_acyc)
  have h1 : 1 ≤ g := by exact_mod_cast (hg.symm ▸ one_le_egirth D)
  exact ⟨g, hg.symm, h1, le_card_of_egirth_eq_natCast hg.symm⟩

private lemma exists_le_outDegree_eq [Fintype V] (D : Digraph V) (r : ℕ)
    (hdeg : ∀ v, r ≤ D.outDegree v) :
    ∃ D' : Digraph V, D' ≤ D ∧ ∀ v, D'.outDegree v = r := by
  classical
  choose S hSsub hScard using fun v : V ↦
    Finset.exists_subset_card_eq (by simpa [outDegree_eq_card_filter] using hdeg v)
  refine ⟨⟨fun v w ↦ w ∈ S v⟩, fun {v w} hvw ↦ (Finset.mem_filter.mp (hSsub v hvw)).2, fun v ↦ ?_⟩
  rw [outDegree_eq_card_filter]
  have hfilt : Finset.univ.filter (fun w : V ↦ w ∈ S v) = S v := by ext w; simp
  rw [hfilt, hScard v]

private lemma ncard_setOf_eq_card_filter [Fintype V] (P : V → Prop) [DecidablePred P] :
    ({v : V | P v}).ncard = #(Finset.univ.filter P) := by
  rw [← Set.ncard_coe_finset]; congr 1; ext v; simp

private lemma exists_row_sum_le_of_pair_sum [Fintype V] [Nonempty V] (f : V → V → ℕ) (c : ℕ)
    (hdiag : ∀ u, f u u = 0) (hpair : ∀ u v, u ≠ v → f u v + f v u ≤ c) :
    ∃ u : V, 2 * ∑ v : V, f u v ≤ c * (Fintype.card V - 1) := by
  classical
  let n := Fintype.card V
  have hn : 1 ≤ n := Fintype.card_pos
  have htot : 2 * ∑ u : V, ∑ v : V, f u v ≤ c * (n * (n - 1)) := by
    calc
      2 * ∑ u : V, ∑ v : V, f u v
          = (∑ u : V, ∑ v : V, f u v) + (∑ v : V, ∑ u : V, f v u) := two_mul _
      _ = ∑ u : V, ∑ v : V, (f u v + f v u) := by
            conv_lhs => rhs; rw [Finset.sum_comm]
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun u _ ↦ (Finset.sum_add_distrib).symm
      _ = ∑ u : V, ∑ v ∈ Finset.univ.erase u, (f u v + f v u) :=
            Finset.sum_congr rfl fun u _ ↦ by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), hdiag u]; simp
      _ ≤ ∑ u : V, ∑ _v ∈ Finset.univ.erase u, c :=
            Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v hv ↦
              hpair u v (Finset.ne_of_mem_erase hv).symm
      _ = c * (n * (n - 1)) := by simp [n]; ring
  by_contra hnot
  push Not at hnot
  have hge : (c * (n - 1) + 1) * n ≤ 2 * ∑ u : V, ∑ v : V, f u v := by
    calc
      (c * (n - 1) + 1) * n = ∑ _u : V, (c * (n - 1) + 1) := by simp [n, mul_comm]
      _ ≤ ∑ u : V, 2 * ∑ v : V, f u v := Finset.sum_le_sum fun u _ ↦ hnot u
      _ = 2 * ∑ u : V, ∑ v : V, f u v := (Finset.mul_sum _ _ _).symm
  have hlt : c * (n * (n - 1)) < (c * (n - 1) + 1) * n := by
    have : c * (n * (n - 1)) + n = (c * (n - 1) + 1) * n := by ring
    omega
  omega

private lemma exists_two_mul_ball_le_of_odd [Fintype V] [Nonempty V] {D : Digraph V} {k : ℕ}
    (hg : D.egirth = ((2 * k + 1 : ℕ) : ℕ∞)) :
    ∃ u : V, 2 * ({v : V | u ≠ v ∧ D.edist u v ≤ (k : ℕ∞)}).ncard ≤ Fintype.card V - 1 := by
  classical
  let ind : V → V → ℕ := fun u v ↦ if u ≠ v ∧ D.edist u v ≤ (k : ℕ∞) then 1 else 0
  have hpair : ∀ u v : V, u ≠ v → ind u v + ind v u ≤ 1 := by
    intro u v hne
    by_cases huv : D.edist u v ≤ (k : ℕ∞)
    · have hvu : ¬ D.edist v u ≤ (k : ℕ∞) := fun hvu ↦ by
        have hle := hg ▸ egirth_le_edist_add_edist_of_ne (D := D) hne
        have hsum : D.edist u v + D.edist v u ≤ ((2 * k : ℕ) : ℕ∞) := by
          rw [two_mul, Nat.cast_add]; exact add_le_add huv hvu
        have : 2 * k + 1 ≤ 2 * k := Nat.cast_le.mp (hle.trans hsum)
        omega
      simp [ind, hne, hne.symm, huv, hvu]
    · by_cases hvu : D.edist v u ≤ (k : ℕ∞) <;> simp [ind, hne, hne.symm, huv, hvu]
  obtain ⟨u, hu⟩ := exists_row_sum_le_of_pair_sum ind 1 (fun u ↦ by simp [ind]) hpair
  refine ⟨u, ?_⟩
  rw [ncard_setOf_eq_card_filter]
  simpa [ind] using hu

private lemma exists_ball_add_ball_le_of_even [Fintype V] [Nonempty V] {D : Digraph V} {k : ℕ}
    (hk : 1 ≤ k) (hg : D.egirth = ((2 * k : ℕ) : ℕ∞)) :
    ∃ u : V,
      ({v : V | u ≠ v ∧ D.edist u v ≤ ((k - 1 : ℕ) : ℕ∞)}).ncard +
        ({v : V | u ≠ v ∧ D.edist u v ≤ (k : ℕ∞)}).ncard ≤ Fintype.card V - 1 := by
  classical
  let ind1 : V → V → ℕ := fun u v ↦ if u ≠ v ∧ D.edist u v ≤ (k : ℕ∞) then 1 else 0
  let ind2 : V → V → ℕ := fun u v ↦ if u ≠ v ∧ D.edist u v ≤ ((k - 1 : ℕ) : ℕ∞) then 1 else 0
  have hno_both : ∀ {x y : V}, x ≠ y → D.edist x y ≤ ((k - 1 : ℕ) : ℕ∞) →
      ¬ D.edist y x ≤ (k : ℕ∞) := fun {x y} hne hxy hyx ↦ by
    have hle := hg ▸ egirth_le_edist_add_edist_of_ne (D := D) hne
    have hsum : D.edist x y + D.edist y x ≤ ((k - 1 + k : ℕ) : ℕ∞) := by
      rw [Nat.cast_add]; exact add_le_add hxy hyx
    have : 2 * k ≤ k - 1 + k := Nat.cast_le.mp (hle.trans hsum)
    omega
  have hpair : ∀ u v : V, u ≠ v → ind1 u v + ind2 u v + (ind1 v u + ind2 v u) ≤ 2 := by
    intro u v hne
    have hle1 : ∀ x y, ind1 x y ≤ 1 := fun x y ↦ by dsimp only [ind1]; split_ifs <;> omega
    have hle2 : ∀ x y, ind2 x y ≤ 1 := fun x y ↦ by dsimp only [ind2]; split_ifs <;> omega
    by_cases huv2 : D.edist u v ≤ ((k - 1 : ℕ) : ℕ∞)
    · have hvu1 : ¬ D.edist v u ≤ (k : ℕ∞) := hno_both hne huv2
      have hvu2 : ¬ D.edist v u ≤ ((k - 1 : ℕ) : ℕ∞) := fun h ↦
        hvu1 (h.trans (Nat.cast_le.mpr (Nat.sub_le k 1)))
      have hi3 : ind1 v u = 0 := ite_eq_right_iff.mpr fun h ↦ (hvu1 h.2).elim
      have hi4 : ind2 v u = 0 := ite_eq_right_iff.mpr fun h ↦ (hvu2 h.2).elim
      have := hle1 u v; have := hle2 u v; omega
    · by_cases hvu2 : D.edist v u ≤ ((k - 1 : ℕ) : ℕ∞)
      · have huv1 : ¬ D.edist u v ≤ (k : ℕ∞) := hno_both hne.symm hvu2
        have hi1 : ind1 u v = 0 := ite_eq_right_iff.mpr fun h ↦ (huv1 h.2).elim
        have hi2 : ind2 u v = 0 := ite_eq_right_iff.mpr fun h ↦ (huv2 h.2).elim
        have := hle1 v u; have := hle2 v u; omega
      · have hi2 : ind2 u v = 0 := ite_eq_right_iff.mpr fun h ↦ (huv2 h.2).elim
        have hi4 : ind2 v u = 0 := ite_eq_right_iff.mpr fun h ↦ (hvu2 h.2).elim
        have := hle1 u v; have := hle1 v u; omega
  obtain ⟨u, hu⟩ :=
    exists_row_sum_le_of_pair_sum (fun x y ↦ ind1 x y + ind2 x y) 2 (fun u ↦ by simp [ind1, ind2])
      hpair
  refine ⟨u, ?_⟩
  have hrow : ∑ v : V, (ind1 u v + ind2 u v) =
      ({v : V | u ≠ v ∧ D.edist u v ≤ ((k - 1 : ℕ) : ℕ∞)}).ncard +
        ({v : V | u ≠ v ∧ D.edist u v ≤ (k : ℕ∞)}).ncard := by
    rw [Finset.sum_add_distrib, ncard_setOf_eq_card_filter, ncard_setOf_eq_card_filter, add_comm]
    simp [ind1, ind2]
  rw [hrow] at hu; omega

private lemma sum_Icc_eq_pairs_add_rest {k : ℕ} {B : Finset ℕ}
    (hBsub : B ⊆ Finset.Icc 2 k) (hBno : ∀ j ∈ B, j - 1 ∉ B) (f : ℕ → ℕ) :
    ∑ t ∈ Finset.Icc 1 k, f t =
      (∑ j ∈ B, (f (j - 1) + f j)) +
        ∑ t ∈ Finset.Icc 1 k \ (B ∪ B.image (· - 1)), f t := by
  let P : Finset ℕ := B.image (· - 1)
  have hPsub : P ⊆ Finset.Icc 1 k := fun t ht ↦ by
    rcases Finset.mem_image.mp ht with ⟨j, hjB, rfl⟩
    rcases Finset.mem_Icc.mp (hBsub hjB) with ⟨hj2, hjk⟩
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hBsub' : B ⊆ Finset.Icc 1 k := fun j hj ↦ by
    rcases Finset.mem_Icc.mp (hBsub hj) with ⟨hj2, hjk⟩
    exact Finset.mem_Icc.mpr ⟨by omega, hjk⟩
  have hdisj : Disjoint B P := Finset.disjoint_right.mpr fun t htP htB ↦ by
    rcases Finset.mem_image.mp htP with ⟨j, hjB, rfl⟩; exact hBno j hjB htB
  have hinj : Set.InjOn (· - 1) (B : Set ℕ) := fun j₁ hj₁ j₂ hj₂ heq ↦ by
    have := (Finset.mem_Icc.mp (hBsub hj₁)).1; have := (Finset.mem_Icc.mp (hBsub hj₂)).1
    dsimp only at heq; omega
  rw [← Finset.sum_sdiff (Finset.union_subset hBsub' hPsub), add_comm,
    Finset.sum_union hdisj, Finset.sum_image hinj, ← Finset.sum_add_distrib]
  exact congrArg (· + _) (Finset.sum_congr rfl fun j _ ↦ add_comm _ _)

private lemma le_of_not_mem_bad {r k : ℕ} {a : ℕ → ℕ} (ha1 : a 1 = r) {t : ℕ}
    (ht : t ∈ Finset.Icc 1 k \
      ((Finset.Icc 2 k).filter (fun j ↦ a j ≤ r - 1) ∪
        ((Finset.Icc 2 k).filter (fun j ↦ a j ≤ r - 1)).image (· - 1))) : r ≤ a t := by
  rcases Finset.mem_sdiff.mp ht with ⟨htI, htnot⟩
  have htnotB : t ∉ (Finset.Icc 2 k).filter (fun j ↦ a j ≤ r - 1) :=
    fun h ↦ htnot (Finset.mem_union_left _ h)
  by_cases ht1 : t = 1
  · rw [ht1, ha1]
  · have ht2 : t ∈ Finset.Icc 2 k := by
      rcases Finset.mem_Icc.mp htI with ⟨_, h2⟩; exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
    by_contra hlt; exact htnotB (Finset.mem_filter.mpr ⟨ht2, by omega⟩)

private lemma sum_Icc_pred_add {a : ℕ → ℕ} {j : ℕ} (hj : 1 ≤ j) :
    ∑ i ∈ Finset.Icc 1 j, a i = (∑ i ∈ Finset.Icc 1 (j - 1), a i) + a j := by
  have hsucc : j - 1 + 1 = j := by omega
  conv_lhs => rw [← hsucc]
  rw [Finset.sum_Icc_succ_top (by omega), hsucc]

private lemma shen_odd_algebra_contradiction {r k n : ℕ} {a S : ℕ → ℕ}
    (hr : 2 ≤ r) (hk : r - 1 ≤ k)
    (hn_low : (r - 1) * (2 * k) + 1 ≤ n) (hn_high : n ≤ r * (2 * k))
    (ha1 : a 1 = r) (hS_eq : ∀ m, S m = ∑ i ∈ Finset.Icc 1 m, a i)
    (hSk : 2 * S k ≤ n - 1) (hpos : ∀ j ∈ Finset.Icc 2 k, 1 ≤ a j)
    (hcut : ∀ j ∈ Finset.Icc 2 k, a j ≤ r - 1 → n ≤ S (j - 1) + a (j - 1) * a j) : False := by
  let B : Finset ℕ := (Finset.Icc 2 k).filter (fun j ↦ a j ≤ r - 1)
  have hBsub : B ⊆ Finset.Icc 2 k := Finset.filter_subset _ _
  have hprod : ∀ j ∈ B, n + 1 + 2 * a j ≤ 2 * a (j - 1) * a j := by
    intro j hj
    have hjI := (Finset.mem_filter.mp hj).1
    have hj2 := (Finset.mem_Icc.mp hjI).1; have hjk := (Finset.mem_Icc.mp hjI).2
    have h1 := hcut j hjI (Finset.mem_filter.mp hj).2
    have hSj : S j = S (j - 1) + a j := by
      rw [hS_eq j, hS_eq (j - 1), sum_Icc_pred_add (by omega)]
    have hmono : S j ≤ S k := by
      rw [hS_eq j, hS_eq k]; exact Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right hjk)
    have hmul : 2 * a (j - 1) * a j = 2 * (a (j - 1) * a j) := mul_assoc 2 _ _
    omega
  have hBno : ∀ j ∈ B, j - 1 ∉ B := fun j hj hjprev ↦ by
    have hp := hprod j hj
    have ha_le : a j ≤ r - 1 := (Finset.mem_filter.mp hj).2
    have hb_le : a (j - 1) ≤ r - 1 := (Finset.mem_filter.mp hjprev).2
    have hr1 : 1 ≤ r := by omega
    zify [hr1] at hp ha_le hb_le hn_low hk hr; nlinarith
  have hpair : ∀ j ∈ B, n ≤ k * (a (j - 1) + a j) := by
    intro j hj
    have hp := hprod j hj; have ha_pos : 1 ≤ a j := hpos j (hBsub hj)
    have ha_le : a j ≤ r - 1 := (Finset.mem_filter.mp hj).2; have hr1 : 1 ≤ r := by omega
    zify [hr1] at hp ha_pos ha_le hn_high hk hr ⊢
    have hstep : (k : ℤ) * ((n : ℤ) + 1 + 2 * (a j : ℤ) + 2 * (a j : ℤ) ^ 2) ≤
        (k : ℤ) * (2 * (a (j - 1) : ℤ) * (a j : ℤ) + 2 * (a j : ℤ) ^ 2) := by nlinarith
    have hkey : (2 * (a j : ℤ)) * (n : ℤ) ≤
        (k : ℤ) * (2 * (a (j - 1) : ℤ) * (a j : ℤ) + 2 * (a j : ℤ) ^ 2) := by
      by_cases hcmp : 2 * (a j : ℤ) ≤ (k : ℤ)
      · nlinarith
      · have hid : (1 + 2 * (a j : ℤ) + 2 * (a j : ℤ) ^ 2) -
            (2 * (a j : ℤ) - (r : ℤ) + 1) * (2 * (r : ℤ)) =
            2 * ((r : ℤ) - (a j : ℤ)) * ((r : ℤ) - (a j : ℤ) - 1) + 1 := by ring
        have hpos_id : 0 ≤ (1 + 2 * (a j : ℤ) + 2 * (a j : ℤ) ^ 2) -
            (2 * (a j : ℤ) - (r : ℤ) + 1) * (2 * (r : ℤ)) := by rw [hid]; nlinarith
        nlinarith
    nlinarith
  have hbound : k * n ≤ 2 * k * S k := by
    have hsum_1 : ∑ _t ∈ Finset.Icc 1 k, (1 : ℕ) = k := by simp
    conv_lhs => rw [← hsum_1, sum_Icc_eq_pairs_add_rest hBsub hBno (fun _ ↦ 1),
      add_mul, Finset.sum_mul, Finset.sum_mul]
    rw [hS_eq k, sum_Icc_eq_pairs_add_rest hBsub hBno a, mul_add, Finset.mul_sum, Finset.mul_sum]
    refine add_le_add (Finset.sum_le_sum fun j hj ↦ by have := hpair j hj; linarith)
      (Finset.sum_le_sum fun t ht ↦ ?_)
    have hat := le_of_not_mem_bad ha1 ht
    calc 1 * n = n := one_mul n
      _ ≤ r * (2 * k) := hn_high
      _ ≤ a t * (2 * k) := Nat.mul_le_mul_right _ hat
      _ = 2 * k * a t := mul_comm _ _
  have h2Sk : n ≤ 2 * S k :=
    Nat.le_of_mul_le_mul_left (by linarith : k * n ≤ k * (2 * S k)) (by omega)
  omega

private lemma shen_even_algebra_contradiction {r k n : ℕ} {a S : ℕ → ℕ}
    (hr : 2 ≤ r) (hk : r ≤ k)
    (hn_low : (r - 1) * (2 * k - 1) + 1 ≤ n) (hn_high : n ≤ r * (2 * k - 1))
    (ha1 : a 1 = r) (hS_eq : ∀ m, S m = ∑ i ∈ Finset.Icc 1 m, a i)
    (hSk : S (k - 1) + S k ≤ n - 1) (hpos : ∀ j ∈ Finset.Icc 2 k, 1 ≤ a j)
    (hcut : ∀ j ∈ Finset.Icc 2 k, a j ≤ r - 1 → n ≤ S (j - 1) + a (j - 1) * a j) : False := by
  let B : Finset ℕ := (Finset.Icc 2 k).filter (fun j ↦ a j ≤ r - 1)
  have hBsub : B ⊆ Finset.Icc 2 k := Finset.filter_subset _ _
  have hr1 : 1 ≤ r := by omega
  have h2k : 1 ≤ 2 * k := by omega
  have hprod : ∀ j ∈ B, n + 1 + a j ≤ 2 * a (j - 1) * a j := by
    intro j hj
    have hjI := (Finset.mem_filter.mp hj).1
    have hj2 := (Finset.mem_Icc.mp hjI).1; have hjk := (Finset.mem_Icc.mp hjI).2
    have h1 := hcut j hjI (Finset.mem_filter.mp hj).2
    have hSj : S j = S (j - 1) + a j := by
      rw [hS_eq j, hS_eq (j - 1), sum_Icc_pred_add (by omega)]
    have hmono1 : S (j - 1) ≤ S (k - 1) := by
      rw [hS_eq (j - 1), hS_eq (k - 1)]
      exact Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right (by omega))
    have hmono2 : S j ≤ S k := by
      rw [hS_eq j, hS_eq k]; exact Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right hjk)
    have hmul : 2 * a (j - 1) * a j = 2 * (a (j - 1) * a j) := mul_assoc 2 _ _
    omega
  have hBno : ∀ j ∈ B, j - 1 ∉ B := fun j hj hjprev ↦ by
    have hp := hprod j hj
    have ha_le : a j ≤ r - 1 := (Finset.mem_filter.mp hj).2
    have hb_le : a (j - 1) ≤ r - 1 := (Finset.mem_filter.mp hjprev).2
    zify [hr1, h2k] at hp ha_le hb_le hn_low hk hr; nlinarith
  have hpair_lt : ∀ j ∈ B, j < k → 2 * n ≤ (2 * k - 1) * (a (j - 1) + a j) := by
    intro j hj _
    have hp := hprod j hj; have ha_pos : 1 ≤ a j := hpos j (hBsub hj)
    have ha_le : a j ≤ r - 1 := (Finset.mem_filter.mp hj).2
    zify [hr1, h2k] at hp ha_pos ha_le hn_high hk hr ⊢
    have hstep : (2 * (k : ℤ) - 1) * ((n : ℤ) + 1 + (a j : ℤ) + 2 * (a j : ℤ) ^ 2) ≤
        (2 * (k : ℤ) - 1) * (2 * (a (j - 1) : ℤ) * (a j : ℤ) + 2 * (a j : ℤ) ^ 2) := by nlinarith
    have hkey : (4 * (a j : ℤ)) * (n : ℤ) ≤
        (2 * (k : ℤ) - 1) * (2 * (a (j - 1) : ℤ) * (a j : ℤ) + 2 * (a j : ℤ) ^ 2) := by
      by_cases hcmp : 4 * (a j : ℤ) ≤ 2 * (k : ℤ) - 1
      · nlinarith
      · have hid : (1 + (a j : ℤ) + 2 * (a j : ℤ) ^ 2) -
            (4 * (a j : ℤ) - 2 * (r : ℤ) + 1) * (r : ℤ) =
            ((r : ℤ) - (a j : ℤ)) * (2 * ((r : ℤ) - (a j : ℤ)) - 1) + 1 := by ring
        have hpos_id : 0 ≤ (1 + (a j : ℤ) + 2 * (a j : ℤ) ^ 2) -
            (4 * (a j : ℤ) - 2 * (r : ℤ) + 1) * (r : ℤ) := by rw [hid]; nlinarith
        nlinarith
    nlinarith
  have hpair_eq : k ∈ B → 3 * n ≤ (2 * k - 1) * (2 * a (k - 1) + a k) := by
    intro hkB
    have hp := hprod k hkB; have ha_pos : 1 ≤ a k := hpos k (hBsub hkB)
    have ha_le : a k ≤ r - 1 := (Finset.mem_filter.mp hkB).2
    zify [hr1, h2k] at hp ha_pos ha_le hn_high hk hr ⊢
    have hstep : (2 * (k : ℤ) - 1) * ((n : ℤ) + 1 + (a k : ℤ) + (a k : ℤ) ^ 2) ≤
        (2 * (k : ℤ) - 1) * (2 * (a (k - 1) : ℤ) * (a k : ℤ) + (a k : ℤ) ^ 2) := by nlinarith
    have hkey : (3 * (a k : ℤ)) * (n : ℤ) ≤
        (2 * (k : ℤ) - 1) * (2 * (a (k - 1) : ℤ) * (a k : ℤ) + (a k : ℤ) ^ 2) := by
      by_cases hcmp : 3 * (a k : ℤ) ≤ 2 * (k : ℤ) - 1
      · nlinarith
      · have hid : (1 + (a k : ℤ) + (a k : ℤ) ^ 2) -
            (3 * (a k : ℤ) - 2 * (r : ℤ) + 1) * (r : ℤ) =
            ((r : ℤ) - (a k : ℤ)) * (2 * (r : ℤ) - (a k : ℤ) - 1) + 1 := by ring
        have hpos_id : 0 ≤ (1 + (a k : ℤ) + (a k : ℤ) ^ 2) -
            (3 * (a k : ℤ) - 2 * (r : ℤ) + 1) * (r : ℤ) := by rw [hid]; nlinarith
        nlinarith
    nlinarith
  let w : ℕ → ℕ := fun t ↦ if t = k then 1 else 2
  have hsum_w : ∑ t ∈ Finset.Icc 1 k, w t = 2 * k - 1 := by
    rw [sum_Icc_pred_add (by omega)]
    have hcongr : ∑ t ∈ Finset.Icc 1 (k - 1), w t = ∑ _t ∈ Finset.Icc 1 (k - 1), 2 :=
      Finset.sum_congr rfl fun t ht ↦ by
        have := (Finset.mem_Icc.mp ht).2; simp [w, show t ≠ k by omega]
    rw [hcongr]; simp [w]; omega
  have hsum_wa : ∑ t ∈ Finset.Icc 1 k, w t * a t = S (k - 1) + S k := by
    have hSk_split : S k = S (k - 1) + a k := by
      rw [hS_eq k, hS_eq (k - 1), sum_Icc_pred_add (by omega)]
    rw [sum_Icc_pred_add (by omega)]
    have hprev : ∑ t ∈ Finset.Icc 1 (k - 1), w t * a t = 2 * S (k - 1) := by
      rw [hS_eq (k - 1), Finset.mul_sum]
      exact Finset.sum_congr rfl fun t ht ↦ by
        have := (Finset.mem_Icc.mp ht).2; simp [w, show t ≠ k by omega]
    rw [hprev]; simp only [w, ↓reduceIte, one_mul]; omega
  have hbound : (2 * k - 1) * n ≤ (2 * k - 1) * (S (k - 1) + S k) := by
    conv_lhs => rw [← hsum_w, sum_Icc_eq_pairs_add_rest hBsub hBno w,
      add_mul, Finset.sum_mul, Finset.sum_mul]
    rw [← hsum_wa, sum_Icc_eq_pairs_add_rest hBsub hBno (fun t ↦ w t * a t),
      mul_add, Finset.mul_sum, Finset.mul_sum]
    refine add_le_add (Finset.sum_le_sum fun j hj ↦ ?_) (Finset.sum_le_sum fun t ht ↦ ?_)
    · have hjk : j ≤ k := (Finset.mem_Icc.mp (hBsub hj)).2
      have hjm_ne : j - 1 ≠ k := by omega
      by_cases hjeq : j = k
      · subst hjeq; have := hpair_eq hj; simp only [w, hjm_ne, ↓reduceIte, one_mul]; linarith
      · have := hpair_lt j hj (lt_of_le_of_ne hjk hjeq); simp only [w, hjm_ne, hjeq, ↓reduceIte]
        linarith
    · have hat := le_of_not_mem_bad ha1 ht
      calc w t * n ≤ w t * (r * (2 * k - 1)) := Nat.mul_le_mul_left _ hn_high
        _ ≤ w t * (a t * (2 * k - 1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hat)
        _ = (2 * k - 1) * (w t * a t) := by ring
  have hle : n ≤ S (k - 1) + S k := Nat.le_of_mul_le_mul_left hbound (by omega)
  omega

private lemma not_isSink_of_pos_outDegree [Fintype V] {D : Digraph V} {v : V}
    (h : 1 ≤ D.outDegree v) : ¬ D.IsSink v := fun hv ↦ by
  have := isSink_iff_outDegree_eq_zero.mp hv; omega

/-- Outdegree and outdegree-defect bounds on the induced `(j - 1)`-ball around `u` in an
`r`-out-regular digraph with finite digirth `g > j`. -/
private lemma induced_ball_degree_and_defect [Fintype V] {D : Digraph V} {r g j : ℕ}
    (hreg : ∀ v, D.outDegree v = r) (hg : D.egirth = (g : ℕ∞)) (hj2 : 2 ≤ j) (hjg : j < g)
    (u : V) :
    let U : Set V := {v : V | u ≠ v ∧ D.edist u v ≤ ((j - 1 : ℕ) : ℕ∞)}
    let a : ℕ → ℕ := fun i ↦ ({v : V | D.edist u v = (i : ℕ∞)}).ncard
    let D₀ : Digraph U := D.induce U
    ∀ [Fintype U],
      (∀ w : U, r - a j ≤ D₀.outDegree w) ∧ D₀.outDegreeDefect r ≤ a (j - 1) * a j := by
  classical
  intro U a D₀ _
  let L : ℕ → Finset V := fun i ↦ Finset.univ.filter (fun v ↦ D.edist u v = (i : ℕ∞))
  let Ufin : Finset V :=
    Finset.univ.filter (fun v : V ↦ u ≠ v ∧ D.edist u v ≤ ((j - 1 : ℕ) : ℕ∞))
  have ha_eq : ∀ i, a i = #(L i) := fun i ↦ ncard_setOf_eq_card_filter _
  have hmemU : ∀ v : V, v ∈ U ↔ v ∈ Ufin := fun v ↦ by simp [U, Ufin]
  have hdeg0_eq : ∀ w : U, D₀.outDegree w = #(Ufin.filter (fun z : V ↦ D.Adj w.1 z)) := fun w ↦ by
    rw [outDegree_eq_card_filter]
    refine Finset.card_bij (fun z _ ↦ z.1)
      (fun z hz ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, D₀, induce_adj] at hz
        exact Finset.mem_filter.mpr ⟨(hmemU z.1).mp z.2, hz⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun z hz ↦ by
        rcases Finset.mem_filter.mp hz with ⟨hzU, hadj⟩
        exact ⟨⟨z, (hmemU z).mpr hzU⟩, by simp [D₀, induce_adj, hadj], rfl⟩)
  have hnbr_ne_u : ∀ w ∈ Ufin, ∀ z : V, D.Adj w z → u ≠ z := by
    intro w hw z hadj heq; subst heq
    have hle1 := hg ▸ egirth_le_one_add_edist_of_adj hadj
    have hle2 : (1 : ℕ∞) + D.edist u w ≤ ((1 + (j - 1) : ℕ) : ℕ∞) := by
      rw [Nat.cast_add, Nat.cast_one]; exact add_le_add_right (Finset.mem_filter.mp hw).2.2 1
    have : g ≤ 1 + (j - 1) := Nat.cast_le.mp (hle1.trans hle2); omega
  have hLsubU : L (j - 1) ⊆ Ufin := fun w hwL ↦ by
    have hdw : D.edist u w = ((j - 1 : ℕ) : ℕ∞) := (Finset.mem_filter.mp hwL).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ w, fun heq ↦ ?_, le_of_eq hdw⟩
    subst heq; rw [edist_self] at hdw; have : j - 1 = 0 := Nat.cast_injective hdw.symm; omega
  have hdeg_inner : ∀ w ∈ Ufin, w ∉ L (j - 1) → #(Ufin.filter (fun z : V ↦ D.Adj w z)) = r := by
    intro w hw hnotL
    have hdw : D.edist u w ≤ ((j - 1 : ℕ) : ℕ∞) := (Finset.mem_filter.mp hw).2.2
    obtain ⟨i, hi⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hdw)
    have hi_le : i ≤ j - 1 := Nat.cast_le.mp (hi.symm ▸ hdw)
    have hi_ne : i ≠ j - 1 := fun heq ↦
      hnotL (Finset.mem_filter.mpr ⟨Finset.mem_univ w, by rw [hi.symm, heq]⟩)
    have heq_f :
        Ufin.filter (fun z : V ↦ D.Adj w z) = Finset.univ.filter (fun z : V ↦ D.Adj w z) := by
      ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      intro hadj
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ z, hnbr_ne_u w hw z hadj, ?_⟩
      calc D.edist u z ≤ D.edist u w + D.edist w z := edist_triangle D u w z
        _ ≤ (i : ℕ∞) + 1 := add_le_add (le_of_eq hi.symm) (edist_le_of_adj hadj)
        _ = ((i + 1 : ℕ) : ℕ∞) := by rw [Nat.cast_add, Nat.cast_one]
        _ ≤ ((j - 1 : ℕ) : ℕ∞) := Nat.cast_le.mpr (by omega)
    rw [heq_f, ← outDegree_eq_card_filter, hreg w]
  have hdeg_bdry : ∀ w ∈ L (j - 1), r ≤ #(Ufin.filter (fun z : V ↦ D.Adj w z)) + a j := by
    intro w hwL
    have hdw : D.edist u w = ((j - 1 : ℕ) : ℕ∞) := (Finset.mem_filter.mp hwL).2
    have hsub : Finset.univ.filter (fun z : V ↦ D.Adj w z) ⊆
        Ufin.filter (fun z : V ↦ D.Adj w z) ∪ L j := by
      intro z hz
      have hadj : D.Adj w z := (Finset.mem_filter.mp hz).2
      have hne : u ≠ z := hnbr_ne_u w (hLsubU hwL) z hadj
      have hle : D.edist u z ≤ (j : ℕ∞) := by
        calc D.edist u z ≤ D.edist u w + D.edist w z := edist_triangle D u w z
          _ ≤ ((j - 1 : ℕ) : ℕ∞) + 1 := add_le_add (le_of_eq hdw) (edist_le_of_adj hadj)
          _ = ((j - 1 + 1 : ℕ) : ℕ∞) := by rw [Nat.cast_add, Nat.cast_one]
          _ = (j : ℕ∞) := by congr 1; omega
      have hne_top : D.edist u z ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top j) hle
      obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hne_top
      have hd_le : d ≤ j := Nat.cast_le.mp (hd.symm ▸ hle)
      by_cases hdj : d = j
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ z, by rw [hd.symm, hdj]⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ z, hne, hd.symm ▸ Nat.cast_le.mpr (by omega)⟩,
            hadj⟩)
    have hcard_le := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rwa [← outDegree_eq_card_filter, hreg w, ← ha_eq j] at hcard_le
  refine ⟨fun w ↦ ?_, ?_⟩
  · rw [hdeg0_eq w]
    by_cases hwL : w.1 ∈ L (j - 1)
    · have := hdeg_bdry w.1 hwL; omega
    · rw [hdeg_inner w.1 ((hmemU w.1).mp w.2) hwL]; omega
  · rw [outDegreeDefect_def]
    let e : U ≃ Ufin := Equiv.subtypeEquivRight hmemU
    calc ∑ w : U, (r - D₀.outDegree w)
        = ∑ w : U, (r - #(Ufin.filter (fun z : V ↦ D.Adj w.1 z))) :=
            Finset.sum_congr rfl fun w _ ↦ by rw [hdeg0_eq w]
      _ = ∑ w : Ufin, (r - #(Ufin.filter (fun z : V ↦ D.Adj w.1 z))) :=
            Fintype.sum_equiv e _ _ fun _ ↦ rfl
      _ = ∑ w ∈ Ufin, (r - #(Ufin.filter (fun z : V ↦ D.Adj w z))) :=
            Finset.sum_coe_sort Ufin (fun w ↦ r - #(Ufin.filter (fun z : V ↦ D.Adj w z)))
      _ = ∑ w ∈ L (j - 1), (r - #(Ufin.filter (fun z : V ↦ D.Adj w z))) :=
            (Finset.sum_subset hLsubU fun w hwU hwNotL ↦ by
              rw [hdeg_inner w hwU hwNotL, Nat.sub_self]).symm
      _ ≤ ∑ _w ∈ L (j - 1), a j := Finset.sum_le_sum fun w hwL ↦ by have := hdeg_bdry w hwL; omega
      _ = a (j - 1) * a j := by rw [Finset.sum_const, smul_eq_mul, ha_eq (j - 1)]

/-- Distance-layer analysis around `u` in an `r`-out-regular minimal counterexample: every layer
`2 ≤ j < g` is nonempty, and whenever `a j ≤ r - 1` the defect-elimination blow-up on the induced
`(j - 1)`-ball forces `n ≤ S (j - 1) + a (j - 1) * a j`. -/
private lemma shen_layer_cut_of_regular.{u} {V : Type u} [Fintype V] {D : Digraph V} {r g n : ℕ}
    (hn : Fintype.card V = n) (hloop : D.IsLoopless) (hreg : ∀ v, D.outDegree v = r)
    (hg : D.egirth = (g : ℕ∞)) (hr2 : 2 ≤ r) (hge : 2 * r - 1 ≤ g) (hn_high : n ≤ r * (g - 1))
    (ih_n : ∀ m < n, ∀ (W : Type u) [Fintype W], Fintype.card W = m → ∀ (E : Digraph W),
      E.IsLoopless → (∀ v, r ≤ E.outDegree v) → ∀ (g' : ℕ), E.egirth = (g' : ℕ∞) →
        2 * r - 1 ≤ g' → r * (g' - 1) + 1 ≤ m)
    (u : V) :
    let a : ℕ → ℕ := fun i ↦ ({v : V | D.edist u v = (i : ℕ∞)}).ncard
    let S : ℕ → ℕ := fun m ↦ ∑ i ∈ Finset.Icc 1 m, a i
    a 1 = r ∧
    (∀ m, S m = ({v : V | u ≠ v ∧ D.edist u v ≤ (m : ℕ∞)}).ncard) ∧
    (∀ j, 2 ≤ j → j < g → 1 ≤ a j) ∧
    (∀ j, 2 ≤ j → j < g → a j ≤ r - 1 → n ≤ S (j - 1) + a (j - 1) * a j) := by
  classical
  let L : ℕ → Finset V := fun i ↦ Finset.univ.filter (fun v ↦ D.edist u v = (i : ℕ∞))
  let a : ℕ → ℕ := fun i ↦ ({v : V | D.edist u v = (i : ℕ∞)}).ncard
  let S : ℕ → ℕ := fun m ↦ ∑ i ∈ Finset.Icc 1 m, a i
  have ha_eq : ∀ i, a i = #(L i) := fun i ↦ ncard_setOf_eq_card_filter _
  have hLdisj : Pairwise (fun i₁ i₂ ↦ Disjoint (L i₁) (L i₂)) := fun _ _ hne ↦
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hne (Nat.cast_injective (h1.symm.trans h2))
  have hS_card : ∀ m, S m = ({v : V | u ≠ v ∧ D.edist u v ≤ (m : ℕ∞)}).ncard := by
    intro m; rw [ncard_setOf_eq_card_filter]
    have hunion : Finset.univ.filter (fun v : V ↦ u ≠ v ∧ D.edist u v ≤ (m : ℕ∞)) =
        (Finset.Icc 1 m).biUnion L := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_Icc,
        L]
      constructor
      · rintro ⟨hne, hle⟩
        have hne_top : D.edist u v ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top m) hle
        obtain ⟨i, hi⟩ := ENat.ne_top_iff_exists.mp hne_top
        have hpos : 0 < i := by exact_mod_cast (hi.symm ▸ edist_pos_of_ne (D := D) hne)
        exact ⟨i, ⟨by omega, Nat.cast_le.mp (hi.symm ▸ hle)⟩, hi.symm⟩
      · rintro ⟨i, ⟨hi1, him⟩, hi_eq⟩
        refine ⟨fun heq ↦ ?_, hi_eq ▸ Nat.cast_le.mpr him⟩
        subst heq; rw [edist_self] at hi_eq; have : i = 0 := Nat.cast_injective hi_eq.symm; omega
    rw [hunion, Finset.card_biUnion (fun _ _ _ _ hne ↦ hLdisj hne)]
    exact Finset.sum_congr rfl fun i _ ↦ ha_eq i
  have ha1 : a 1 = r := by
    rw [ha_eq 1, ← hreg u, outDegree_eq_card_filter]
    congr 1; ext v; simp [L, hloop.edist_eq_one_iff_adj]
  have hcut_core : ∀ j, 2 ≤ j → j < g →
      1 ≤ a j ∧ (a j ≤ r - 1 → n ≤ S (j - 1) + a (j - 1) * a j) := by
    intro j hj2 hjg
    let U : Set V := {v : V | u ≠ v ∧ D.edist u v ≤ ((j - 1 : ℕ) : ℕ∞)}
    let D₀ : Digraph U := D.induce U
    have hcardU : Fintype.card U = S (j - 1) := by
      rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq, hS_card (j - 1)]
    have hU_lt : S (j - 1) < n := by
      rw [hS_card (j - 1), ncard_setOf_eq_card_filter]
      have hle := Finset.card_le_card (s := Finset.univ.filter
        (fun v : V ↦ u ≠ v ∧ D.edist u v ≤ ((j - 1 : ℕ) : ℕ∞))) (t := Finset.univ.erase u)
        fun v hv ↦ Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hv).2.1.symm, Finset.mem_univ v⟩
      have hcard_er : #(Finset.univ.erase u) = n - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hn]
      have : 1 ≤ n := by rw [← hn]; exact Fintype.card_pos_iff.mpr ⟨u⟩
      omega
    have hU_nonempty : Nonempty U := by
      have h1 : r ≤ S (j - 1) := ha1 ▸ Finset.single_le_sum (f := a) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
      exact Fintype.card_pos_iff.mp (by omega)
    obtain ⟨hdeg0_low, hdef0⟩ := induced_ball_degree_and_defect hreg hg hj2 hjg u
    change ∀ w : U, r - a j ≤ D₀.outDegree w at hdeg0_low
    change D₀.outDegreeDefect r ≤ a (j - 1) * a j at hdef0
    have hloop0 : D₀.IsLoopless := hloop.induce _
    have heg0 : (g : ℕ∞) ≤ D₀.egirth := hg ▸ egirth_le_egirth_induce D _
    have ha_pos : 1 ≤ a j := by
      by_contra h0
      have hdeg0_r : ∀ w : U, r ≤ D₀.outDegree w := fun w ↦ by have := hdeg0_low w; omega
      obtain ⟨g₀, hg₀, -, -⟩ := exists_egirth_eq_natCast_of_not_isSink (D := D₀)
        (fun w ↦ not_isSink_of_pos_outDegree (by have := hdeg0_r w; omega))
      have hgg₀ : g ≤ g₀ := Nat.cast_le.mp (hg₀ ▸ heg0)
      have hih := ih_n (S (j - 1)) hU_lt U hcardU D₀ hloop0 hdeg0_r g₀ hg₀ (by omega)
      have := Nat.mul_le_mul_left r (Nat.sub_le_sub_right hgg₀ 1); omega
    refine ⟨ha_pos, fun haj_le ↦ ?_⟩
    have hsink0 : ∀ w : U, ¬ D₀.IsSink w := fun w ↦
      not_isSink_of_pos_outDegree (by have := hdeg0_low w; omega)
    obtain ⟨s, hs_card, hs_pos, hs_deg, hs_eg, hs_loop⟩ :=
      exists_blowUp_defect_elimination hsink0 r
    let V₁ := Σ w : U, Fin (s w)
    have hneV₁ : Nonempty V₁ := by obtain ⟨w₀⟩ := hU_nonempty; exact ⟨⟨w₀, ⟨0, hs_pos w₀⟩⟩⟩
    obtain ⟨g₁, hg₁, -, -⟩ := exists_egirth_eq_natCast_of_not_isSink (D := D₀.blowUp s)
      (fun x ↦ not_isSink_of_pos_outDegree (by have := hs_deg x; omega))
    have hgg₁ : g ≤ g₁ := Nat.cast_le.mp (by rw [← hg₁, hs_eg]; exact heg0)
    by_contra hlt_n
    have hcard₁_lt : Fintype.card V₁ < n := by rw [hs_card, hcardU]; omega
    have hih := ih_n (Fintype.card V₁) hcard₁_lt V₁ rfl (D₀.blowUp s) (hs_loop hloop0) hs_deg
      g₁ hg₁ (by omega)
    have := Nat.mul_le_mul_left r (Nat.sub_le_sub_right hgg₁ 1); omega
  exact ⟨ha1, hS_card, fun j hj2 hjg ↦ (hcut_core j hj2 hjg).1,
    fun j hj2 hjg ↦ (hcut_core j hj2 hjg).2⟩

end ShenHelpers

section ShenDigirthTheorem

/-- Inductive core of Shen's (2000) digirth theorem at fixed universe level `u`, proved by outer
induction on `r` and inner strong induction on `n = Fintype.card V`. -/
private theorem shen_digirth_core.{u} :
    ∀ (r : ℕ), 1 ≤ r →
      ∀ (n : ℕ) (V : Type u) [Fintype V], Fintype.card V = n →
        ∀ (D : Digraph V), D.IsLoopless → (∀ v, r ≤ D.outDegree v) →
          ∀ (g : ℕ), D.egirth = (g : ℕ∞) → 2 * r - 1 ≤ g → r * (g - 1) + 1 ≤ n := by
  intro r hr
  induction r with
  | zero => omega
  | succ r' ih_r =>
    by_cases hr' : r' = 0
    · subst hr'
      intro n V _ hn D _ _ g hg _
      have hg_le : g ≤ n := hn ▸ le_card_of_egirth_eq_natCast hg
      have hg_pos : 1 ≤ g := by exact_mod_cast (hg ▸ one_le_egirth D)
      omega
    · have hr'_ge : 1 ≤ r' := by omega
      let r := r' + 1
      have hr2 : 2 ≤ r := by omega
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih_n =>
        intro V _ hn D hloop hdeg g hg hge
        have hneV : Nonempty V := by
          by_contra hempty
          have : IsEmpty V := not_nonempty_iff.mp hempty
          exact ENat.natCast_ne_top g
            (hg ▸ egirth_eq_top_iff_isAcyclic.mpr (isAcyclic_of_isEmpty D))
        obtain ⟨D', hD'le, hD'reg⟩ := exists_le_outDegree_eq D r hdeg
        have hloop' : D'.IsLoopless := hloop.anti hD'le
        obtain ⟨g', hg', -, -⟩ := exists_egirth_eq_natCast_of_not_isSink
          (fun v ↦ not_isSink_of_pos_outDegree (by rw [hD'reg v]; omega))
        have hgg' : g ≤ g' := Nat.cast_le.mp (by rw [← hg, ← hg']; exact egirth_anti hD'le)
        have hge' : 2 * r - 1 ≤ g' := by omega
        suffices hmain : r * (g' - 1) + 1 ≤ n by
          have := Nat.mul_le_mul_left r (Nat.sub_le_sub_right hgg' 1)
          change r * (g - 1) + 1 ≤ n; omega
        clear hdeg hg hD'le hloop hgg'
        by_contra hcontra
        have hn_high : n ≤ r * (g' - 1) := by omega
        have hn_low : (r - 1) * (g' - 1) + 1 ≤ n := by
          have hdeg_pred : ∀ v : V, r' ≤ D'.outDegree v := fun v ↦ by rw [hD'reg v]; omega
          simpa [r] using ih_r hr'_ge n V hn D' hloop' hdeg_pred g' hg' (by omega)
        rcases Nat.even_or_odd g' with ⟨k, hk_eq⟩ | ⟨k, hk_eq⟩
        · have hg_even : g' = 2 * k := by omega
          have hk_ge : r ≤ k := by omega
          obtain ⟨u, hu⟩ := exists_ball_add_ball_le_of_even (by omega) (hg_even ▸ hg')
          obtain ⟨ha1, hS_card, hpos_j, hcut_j⟩ :=
            shen_layer_cut_of_regular hn hloop' hD'reg hg' hr2 hge' hn_high ih_n u
          dsimp only at ha1 hS_card hpos_j hcut_j
          exact shen_even_algebra_contradiction hr2 hk_ge
            (by rw [hg_even] at hn_low; exact hn_low) (by rw [hg_even] at hn_high; exact hn_high)
            ha1 (fun _ ↦ rfl) (by rw [hS_card (k - 1), hS_card k, ← hn]; exact hu)
            (fun j hj ↦ hpos_j j (Finset.mem_Icc.mp hj).1
              (by have := (Finset.mem_Icc.mp hj).2; omega))
            (fun j hj ↦ hcut_j j (Finset.mem_Icc.mp hj).1
              (by have := (Finset.mem_Icc.mp hj).2; omega))
        · have hg_odd : g' = 2 * k + 1 := hk_eq
          have hk_ge : r - 1 ≤ k := by omega
          obtain ⟨u, hu⟩ := exists_two_mul_ball_le_of_odd (hg_odd ▸ hg')
          obtain ⟨ha1, hS_card, hpos_j, hcut_j⟩ :=
            shen_layer_cut_of_regular hn hloop' hD'reg hg' hr2 hge' hn_high ih_n u
          dsimp only at ha1 hS_card hpos_j hcut_j
          exact shen_odd_algebra_contradiction hr2 hk_ge
            (by rw [hg_odd] at hn_low; simpa using hn_low)
            (by rw [hg_odd] at hn_high; simpa using hn_high)
            ha1 (fun _ ↦ rfl) (by rw [hS_card k, ← hn]; exact hu)
            (fun j hj ↦ hpos_j j (Finset.mem_Icc.mp hj).1
              (by have := (Finset.mem_Icc.mp hj).2; omega))
            (fun j hj ↦ hcut_j j (Finset.mem_Icc.mp hj).1
              (by have := (Finset.mem_Icc.mp hj).2; omega))

/-- **Shen's (2000) digirth theorem (minimum outdegree form)**: if a finite loopless digraph `D`
has minimum outdegree at least `r ≥ 1` and finite extended digirth `g ≥ 2 * r - 1`, then
`r * (g - 1) + 1 ≤ Fintype.card V`. -/
theorem shen_digirth_of_le_outDegree {V : Type*} [Fintype V] {D : Digraph V}
    (hloop : D.IsLoopless) {r g : ℕ} (hr : 1 ≤ r) (hdeg : ∀ v, r ≤ D.outDegree v)
    (hg : D.egirth = (g : ℕ∞)) (hge : 2 * r - 1 ≤ g) :
    r * (g - 1) + 1 ≤ Fintype.card V :=
  shen_digirth_core r hr (Fintype.card V) V rfl D hloop hdeg g hg hge

/-- **Shen's (2000) digirth–defect theorem**: if a finite nonempty loopless sink-free digraph `D`
has finite extended digirth `g ≥ 2 * r - 1`, then
`r * (g - 1) + 1 ≤ Fintype.card V + D.outDegreeDefect r`. -/
theorem shen_digirth_defect {V : Type*} [Fintype V] [Nonempty V] {D : Digraph V}
    (hloop : D.IsLoopless) (hsink : ∀ v, ¬ D.IsSink v) {r g : ℕ}
    (hg : D.egirth = (g : ℕ∞)) (hge : 2 * r - 1 ≤ g) :
    r * (g - 1) + 1 ≤ Fintype.card V + D.outDegreeDefect r := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have hcard : 1 ≤ Fintype.card V := Fintype.card_pos; omega
  · obtain ⟨s, hs_card, -, hs_deg, hs_eg, hs_loop⟩ := exists_blowUp_defect_elimination hsink r
    have hbound := shen_digirth_of_le_outDegree (hs_loop hloop) hr hs_deg (hs_eg.trans hg) hge
    rwa [hs_card] at hbound

/-- **Additive-error digirth corollary**: every finite nonempty loopless sink-free digraph `D` has
finite extended digirth `g` satisfying
`(g : ℝ) ≤ (Fintype.card V + r + D.outDegreeDefect r) / r + 2 * r ^ 2` for every `r ≥ 1`. -/
theorem egirth_le_shen_add_two_mul_sq {V : Type*} [Fintype V] [Nonempty V] {D : Digraph V}
    (hloop : D.IsLoopless) (hsink : ∀ v, ¬ D.IsSink v) {r : ℕ} (hr : 1 ≤ r) :
    ∃ g : ℕ, D.egirth = (g : ℕ∞) ∧
      (g : ℝ) ≤ (Fintype.card V + r + D.outDegreeDefect r : ℝ) / (r : ℝ) + 2 * (r : ℝ) ^ 2 := by
  obtain ⟨g, hg, h1g, -⟩ := exists_egirth_eq_natCast_of_not_isSink hsink
  refine ⟨g, hg, ?_⟩
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  by_cases hge : 2 * r - 1 ≤ g
  · have hshen := shen_digirth_defect hloop hsink hg hge
    have hrg : r * g ≤ Fintype.card V + r + D.outDegreeDefect r := by
      have hmul : r * g = r * (g - 1) + r := by
        calc
          r * g = r * (g - 1 + 1) := by congr 1; omega
          _ = r * (g - 1) + r := by rw [mul_add, mul_one]
      omega
    have hrgR : (g : ℝ) * (r : ℝ) ≤ (Fintype.card V + r + D.outDegreeDefect r : ℝ) := by
      rw [mul_comm]; exact_mod_cast hrg
    have hdiv : (g : ℝ) ≤ (Fintype.card V + r + D.outDegreeDefect r : ℝ) / (r : ℝ) :=
      (le_div_iff₀ hr_pos).mpr hrgR
    have hsq : (0 : ℝ) ≤ 2 * (r : ℝ) ^ 2 := by positivity
    linarith
  · have hle_sq : g ≤ 2 * r ^ 2 := by
      have : r ≤ r ^ 2 := by nlinarith
      omega
    have hle_sqR : (g : ℝ) ≤ 2 * (r : ℝ) ^ 2 := by exact_mod_cast hle_sq
    have hfrac : (0 : ℝ) ≤ (Fintype.card V + r + D.outDegreeDefect r : ℝ) / (r : ℝ) := by
      positivity
    linarith

/-- **Indexed-cycle form of the additive-error digirth corollary**: every finite nonempty loopless
sink-free digraph `D` contains an indexed directed cycle of length `t ≥ 2` satisfying
`(t : ℝ) ≤ (Fintype.card V + r + D.outDegreeDefect r) / r + 2 * r ^ 2` for every `r ≥ 1`. -/
theorem exists_indexedCycle_le_shen_add_two_mul_sq {V : Type*} [Fintype V] [Nonempty V]
    {D : Digraph V} (hloop : D.IsLoopless) (hsink : ∀ v, ¬ D.IsSink v) {r : ℕ} (hr : 1 ≤ r) :
    ∃ t : ℕ, 2 ≤ t ∧
      (t : ℝ) ≤ (Fintype.card V + r + D.outDegreeDefect r : ℝ) / (r : ℝ) + 2 * (r : ℝ) ^ 2 ∧
      Nonempty (D.IndexedCycle t) := by
  obtain ⟨g, hg, hbound⟩ := egirth_le_shen_add_two_mul_sq hloop hsink hr
  obtain ⟨v, c, hc, hlen⟩ := exists_isCycle_length_eq_egirth_of_ne_top (hg ▸ ENat.natCast_ne_top g)
  have hclen : c.length = g := Nat.cast_injective (hlen.trans hg)
  have h2g : 2 ≤ g := hclen ▸ hloop.two_le_length_of_isCycle hc
  have hC : Nonempty (D.IndexedCycle g) :=
    (exists_isCycle_length_eq_iff_nonempty_indexedCycle (by omega : 1 ≤ g)).mp ⟨v, c, hc, hclen⟩
  exact ⟨g, h2g, hbound, hC⟩

end ShenDigirthTheorem

section Witnesses

/-- Directed cycle `0 → 1 → ... → (k + 1) → 0` on `Fin (k + 2)`. -/
private def directedCycleDigraph (k : ℕ) : Digraph (Fin (k + 2)) where
  Adj u v := v = u + 1

private lemma directedCycleDigraph_isLoopless (k : ℕ) : (directedCycleDigraph k).IsLoopless := by
  intro v hv
  have hval : v.val = (v.val + 1) % (k + 2) := congrArg Fin.val hv
  have hvlt := v.isLt
  by_cases hlast : v.val + 1 < k + 2
  · rw [Nat.mod_eq_of_lt hlast] at hval; omega
  · rw [show v.val + 1 = k + 2 by omega, Nat.mod_self] at hval; omega

private lemma directedCycleDigraph_outDegree (k : ℕ) (v : Fin (k + 2)) :
    (directedCycleDigraph k).outDegree v = 1 := by
  classical
  rw [outDegree_eq_card_filter]
  have hfilt : Finset.univ.filter (fun w : Fin (k + 2) ↦ (directedCycleDigraph k).Adj v w) =
      {v + 1} := by
    ext w; rw [Finset.mem_filter, Finset.mem_singleton]; simp [directedCycleDigraph]
  rw [hfilt, Finset.card_singleton]

private lemma directedCycleDigraph_egirth (k : ℕ) :
    (directedCycleDigraph k).egirth = ((k + 2 : ℕ) : ℕ∞) := by
  refine le_antisymm ?_ ?_
  · have hC : Nonempty ((directedCycleDigraph k).IndexedCycle (k + 2)) := by
      refine ⟨⟨id, injective_id, fun i ↦ ?_⟩⟩
      ext; change (i.val + 1) % (k + 2) = (i + 1).val; rw [Fin.val_add]
      rw [show (1 : Fin (k + 2)).val = 1 from Nat.mod_eq_of_lt (by omega : 1 < k + 2)]
    obtain ⟨v, c, hc, hlen⟩ :=
      (exists_isCycle_length_eq_iff_nonempty_indexedCycle (by omega : 1 ≤ k + 2)).mpr hC
    exact (egirth_le_length_of_isCycle hc).trans_eq (congrArg Nat.cast hlen)
  · rw [le_egirth_iff]
    intro v c hc
    have hwalk : ∀ {u w : Fin (k + 2)} (p : TauCeti.ArrowWalk (directedCycleDigraph k).AdjHom u w),
        w.val = (u.val + p.length) % (k + 2) := by
      intro u w p
      induction p with
      | nil => exact (Nat.mod_eq_of_lt u.isLt).symm
      | @cons x y q e ih =>
        have hstep : y.val = (x.val + 1) % (k + 2) := by
          have he : y = x + 1 := e.down; rw [he, Fin.val_add]
          rw [show (1 : Fin (k + 2)).val = 1 from Nat.mod_eq_of_lt (by omega : 1 < k + 2)]
        change y.val = (u.val + (TauCeti.ArrowWalk.length q + 1)) % (k + 2)
        rw [hstep, ih, Nat.mod_add_mod, add_assoc]
    have hcong : v.val + c.length ≡ v.val + 0 [MOD (k + 2)] :=
      (hwalk c).symm.trans (Nat.mod_eq_of_lt v.isLt).symm
    have hdvd : k + 2 ∣ c.length := Nat.dvd_of_mod_eq_zero (Nat.ModEq.add_left_cancel' v.val hcong)
    have hpos : 0 < c.length := ((TauCeti.ArrowWalk.isCycle_def c).mp hc).1
    exact_mod_cast Nat.le_of_dvd hpos hdvd

/-- Sharpness witness on `Fin 3`: the directed 3-cycle is loopless, sink-free, has digirth `3`
and `outDegreeDefect 1 = 0`, attaining exact equality `1 * (3 - 1) + 1 = 3` in Shen's theorem. -/
theorem exists_fin_three_shen_digirth_tight :
    ∃ D : Digraph (Fin 3), D.IsLoopless ∧ (∀ v, D.outDegree v = 1) ∧
      D.egirth = 3 ∧ D.outDegreeDefect 1 = 0 ∧
      1 * (3 - 1) + 1 = Fintype.card (Fin 3) + D.outDegreeDefect 1 := by
  refine ⟨directedCycleDigraph 1, directedCycleDigraph_isLoopless 1,
    directedCycleDigraph_outDegree 1, directedCycleDigraph_egirth 1, ?_, ?_⟩
  · rw [outDegreeDefect_eq_zero_iff]; intro v; rw [directedCycleDigraph_outDegree 1 v]
  · simp [outDegreeDefect_def, directedCycleDigraph_outDegree]

/-- Non-vacuity witness on `Fin 5`: the directed 5-cycle is loopless and sink-free, has digirth
`5` and `outDegreeDefect 2 = 5`, illustrating strict necessity of the defect term in
`Digraph.shen_digirth_defect` at `r = 2`. -/
theorem exists_fin_five_shen_digirth_defect :
    ∃ D : Digraph (Fin 5), D.IsLoopless ∧ (∀ v, ¬ D.IsSink v) ∧
      D.egirth = 5 ∧ D.outDegreeDefect 2 = 5 ∧
      2 * (5 - 1) + 1 ≤ Fintype.card (Fin 5) + D.outDegreeDefect 2 := by
  refine ⟨directedCycleDigraph 3, directedCycleDigraph_isLoopless 3, ?_,
    directedCycleDigraph_egirth 3, ?_, ?_⟩
  · intro v hv
    have := isSink_iff_outDegree_eq_zero.mp hv
    rw [directedCycleDigraph_outDegree 3 v] at this; omega
  · simp [outDegreeDefect_def, directedCycleDigraph_outDegree]
  · simp [outDegreeDefect_def, directedCycleDigraph_outDegree]

/-- Non-vacuity witness for `Digraph.blowUp`: blowing up the directed 3-cycle by constant
multiplicity `2` yields a loopless 2-out-regular digraph on `6` vertices of extended digirth `3`,
witnessing `Digraph.shen_digirth_of_le_outDegree` at `r = 2, g = 3`. -/
theorem exists_blowUp_fin_three_shen_digirth :
    ∃ D : Digraph (Σ _ : Fin 3, Fin 2), D.IsLoopless ∧ (∀ x, D.outDegree x = 2) ∧
      D.egirth = 3 ∧ Fintype.card (Σ _ : Fin 3, Fin 2) = 6 ∧
      2 * (3 - 1) + 1 ≤ Fintype.card (Σ _ : Fin 3, Fin 2) := by
  let B := (directedCycleDigraph 1).blowUp (fun _ ↦ 2)
  refine ⟨B, (directedCycleDigraph_isLoopless 1).blowUp _, fun x ↦ ?_, ?_, by simp, by simp⟩
  · rw [outDegree_blowUp_const, directedCycleDigraph_outDegree 1 x.1]
  · rw [egirth_blowUp_of_forall_pos (fun _ ↦ by omega), directedCycleDigraph_egirth 1]; rfl

/-- Negative witness on `Fin 2`: the empty digraph `⊥` is loopless, has every vertex a sink, has
`outDegreeDefect 2 = 4`, and has infinite extended digirth `⊤`. -/
theorem bot_fin_two_isSink_and_outDegreeDefect_two :
    (⊥ : Digraph (Fin 2)).IsLoopless ∧ (∀ v : Fin 2, (⊥ : Digraph (Fin 2)).IsSink v) ∧
      (⊥ : Digraph (Fin 2)).outDegreeDefect 2 = 4 ∧ (⊥ : Digraph (Fin 2)).egirth = ⊤ :=
  ⟨isLoopless_bot, fun v ↦ isSink_bot v, by simp, egirth_bot⟩

end Witnesses

end Digraph
