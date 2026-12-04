/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Caterpillar.Basic
public import PaperLib.Combinatorics.SimpleGraph.Firefighter.Basic
public import TauCeti.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Expected Damage and Single-Fire Optimality Bounds for Firefighting

Reusable theory of the expected damage functions $E(G; q, b)$, $E(G; q, b, d)$, and
$E_{\mathrm{pr}}(G; q, b, d)$ for classical, distance-restricted, and distance-path-restricted
firefighting on finite simple graphs, including mode monotonicity, isomorphism invariance, the
universal degree-sum lower bound $2 - 2/n \le E(G; 1, 1)$ on connected graphs of order $n \ge 2$,
the equality criterion for single-fire single-firefighter optimality, exact formulas for star graphs
and double stars across all movement modes, and concrete separating witnesses.

## Main declarations

- **Expected damage functionals & API**: `SimpleGraph.expectedDamageMode`,
  `SimpleGraph.expectedDamage`, `SimpleGraph.expectedDamageDist`,
  `SimpleGraph.expectedDamagePath`, `SimpleGraph.expectedDamageMode_def`,
  `SimpleGraph.expectedDamageMode_eq_div`, `SimpleGraph.expectedDamageMode_one`,
  `SimpleGraph.expectedDamageMode_nonneg`, `SimpleGraph.expectedDamageMode_le_card`,
  `SimpleGraph.expectedDamageMode_eq_zero_of_card_lt`, `SimpleGraph.expectedDamageMode_zero_fire`,
  `SimpleGraph.Iso.expectedDamageMode_eq`.
- **Mode comparisons**: `SimpleGraph.expectedDamage_le_expectedDamageDist`,
  `SimpleGraph.expectedDamageDist_le_expectedDamagePath`, `SimpleGraph.expectedDamageDist_anti`,
  `SimpleGraph.expectedDamagePath_anti`, `SimpleGraph.expectedDamageDist_diam_eq_expectedDamage`,
  `SimpleGraph.expectedDamageDist_zero_eq_expectedDamagePath_zero`.
- **Universal degree-sum lower bound & equality criterion**:
  `SimpleGraph.degree_le_finalBurnt_ncard_singleton`,
  `SimpleGraph.maxVerticesSavedMode_singleton_one_le`,
  `SimpleGraph.two_sub_two_div_card_le_expectedDamage`,
  `SimpleGraph.two_sub_two_div_card_le_expectedDamageDist`,
  `SimpleGraph.two_sub_two_div_card_le_expectedDamagePath`,
  `SimpleGraph.expectedDamageMode_one_one_eq_iff`.
- **Exact optimal families & separating witnesses**: `SimpleGraph.expectedDamageMode_starGraph_one`,
  `SimpleGraph.expectedDamageMode_starGraph`, `SimpleGraph.expectedDamageMode_doubleStar`,
  `SimpleGraph.expectedDamage_pathGraph_five`, `SimpleGraph.expectedDamagePath_pathGraph_five`,
  `SimpleGraph.expectedDamage_pathGraph_five_lt_expectedDamagePath`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Expected Damage Functionals and Basic API -/

section ExpectedDamageDefs

variable {V W : Type*}

/-- Expected number of burnt vertices on a finite simple graph `G` when `q` vertices catch fire
uniformly at random and `b` firefighters follow movement rule `mode`. Returns `0` when
`Fintype.card V < q`. -/
noncomputable def expectedDamageMode [Fintype V] (G : SimpleGraph V) (q b : ℕ)
    (mode : MoveMode) : ℝ :=
  ∑ F ∈ (Finset.univ : Finset V).powersetCard q,
    (((Fintype.card V : ℝ) - (maxVerticesSavedMode G (F : Set V) b mode : ℝ)) /
      ((Fintype.card V).choose q : ℝ))

lemma expectedDamageMode_def [Fintype V] (G : SimpleGraph V) (q b : ℕ) (mode : MoveMode) :
    expectedDamageMode G q b mode =
      ∑ F ∈ (Finset.univ : Finset V).powersetCard q,
        (((Fintype.card V : ℝ) - (maxVerticesSavedMode G (F : Set V) b mode : ℝ)) /
          ((Fintype.card V).choose q : ℝ)) := rfl

/-- Classical expected damage $E(G; q, b)$. -/
noncomputable abbrev expectedDamage [Fintype V] (G : SimpleGraph V) (q b : ℕ) : ℝ :=
  expectedDamageMode G q b .unrestricted

/-- Distance-restricted expected damage $E(G; q, b, d)$. -/
noncomputable abbrev expectedDamageDist [Fintype V] (G : SimpleGraph V) (q b : ℕ) (d : ℕ∞) :
    ℝ :=
  expectedDamageMode G q b (.dist d)

/-- Distance-path-restricted expected damage $E_{\mathrm{pr}}(G; q, b, d)$. -/
noncomputable abbrev expectedDamagePath [Fintype V] (G : SimpleGraph V) (q b : ℕ) (d : ℕ∞) :
    ℝ :=
  expectedDamageMode G q b (.pathRestricted d)

theorem expectedDamageMode_eq_div [Fintype V] (G : SimpleGraph V) (q b : ℕ) (mode : MoveMode) :
    expectedDamageMode G q b mode =
      (∑ F ∈ (Finset.univ : Finset V).powersetCard q,
        ((Fintype.card V : ℝ) - (maxVerticesSavedMode G (F : Set V) b mode : ℝ))) /
        ((Fintype.card V).choose q : ℝ) := by
  rw [expectedDamageMode_def]
  simp only [div_eq_mul_inv, ← Finset.sum_mul]

theorem expectedDamageMode_eq_div_nat [Fintype V] (G : SimpleGraph V) (q b : ℕ)
    (mode : MoveMode) :
    expectedDamageMode G q b mode =
      ((∑ F ∈ (Finset.univ : Finset V).powersetCard q,
          (Fintype.card V - maxVerticesSavedMode G (F : Set V) b mode) : ℕ) : ℝ) /
        ((Fintype.card V).choose q : ℝ) := by
  rw [expectedDamageMode_eq_div]
  congr 1
  push_cast
  refine Finset.sum_congr rfl fun F _ ↦ ?_
  rw [Nat.cast_sub (maxVerticesSavedMode_le_card G (F : Set V) b mode)]

/-- Single-fire expected damage $E_{\mathrm{mode}}(G; 1, b)$ averages burnt counts over all
vertices. -/
theorem expectedDamageMode_one [Fintype V] (G : SimpleGraph V) (b : ℕ) (mode : MoveMode) :
    expectedDamageMode G 1 b mode =
      (∑ v : V, ((Fintype.card V : ℝ) - (maxVerticesSavedMode G {v} b mode : ℝ))) /
        (Fintype.card V : ℝ) := by
  rw [expectedDamageMode_eq_div, Finset.powersetCard_one, Nat.choose_one_right, Finset.sum_map]
  simp

theorem expectedDamageMode_nonneg [Fintype V] (G : SimpleGraph V) (q b : ℕ) (mode : MoveMode) :
    0 ≤ expectedDamageMode G q b mode := by
  rw [expectedDamageMode_def]
  refine Finset.sum_nonneg fun F _ ↦ div_nonneg ?_ (Nat.cast_nonneg _)
  have hle := maxVerticesSavedMode_le_card G (F : Set V) b mode
  have hle' : (maxVerticesSavedMode G (F : Set V) b mode : ℝ) ≤ Fintype.card V := by
    exact_mod_cast hle
  linarith

theorem expectedDamageMode_le_card [Fintype V] (G : SimpleGraph V) (q b : ℕ) (mode : MoveMode) :
    expectedDamageMode G q b mode ≤ Fintype.card V := by
  rw [expectedDamageMode_eq_div]
  by_cases hq : q ≤ Fintype.card V
  · have hpos : (0 : ℝ) < ((Fintype.card V).choose q : ℝ) := by
      exact_mod_cast Nat.choose_pos hq
    rw [div_le_iff₀ hpos]
    calc
      ∑ F ∈ (Finset.univ : Finset V).powersetCard q,
          ((Fintype.card V : ℝ) - (maxVerticesSavedMode G (F : Set V) b mode : ℝ))
          ≤ ∑ _F ∈ (Finset.univ : Finset V).powersetCard q, (Fintype.card V : ℝ) := by
            refine Finset.sum_le_sum fun F _ ↦ ?_
            linarith [show (0 : ℝ) ≤ maxVerticesSavedMode G (F : Set V) b mode from
              Nat.cast_nonneg _]
      _ = (((Finset.univ : Finset V).powersetCard q).card : ℝ) * (Fintype.card V : ℝ) := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ = (Fintype.card V : ℝ) * ((Fintype.card V).choose q : ℝ) := by
            rw [Finset.card_powersetCard, Finset.card_univ, mul_comm]
  · have hemp : (Finset.univ : Finset V).powersetCard q = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro F hF
      rw [Finset.mem_powersetCard] at hF
      have hle := Finset.card_le_univ F
      omega
    simp [hemp, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hq)]

theorem expectedDamageMode_eq_zero_of_card_lt [Fintype V] {G : SimpleGraph V} {q : ℕ}
    (hq : Fintype.card V < q) (b : ℕ) (mode : MoveMode) :
    expectedDamageMode G q b mode = 0 := by
  have hemp : (Finset.univ : Finset V).powersetCard q = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro F hF
    rw [Finset.mem_powersetCard] at hF
    have hle := Finset.card_le_univ F
    omega
  rw [expectedDamageMode_def, hemp, Finset.sum_empty]

@[simp]
theorem expectedDamageMode_zero_fire [Fintype V] (G : SimpleGraph V) (b : ℕ) (mode : MoveMode) :
    expectedDamageMode G 0 b mode = 0 := by
  rw [expectedDamageMode_eq_div, Finset.powersetCard_zero, Finset.sum_singleton,
    Nat.choose_zero_right, Nat.cast_one, div_one, Finset.coe_empty]
  suffices h : maxVerticesSavedMode G (∅ : Set V) b mode = Fintype.card V by
    rw [h, sub_self]
  apply le_antisymm (maxVerticesSavedMode_le_card G ∅ b mode)
  rcases isEmpty_or_nonempty V with hE | hne
  · have h0 : Fintype.card V = 0 := Fintype.card_eq_zero
    rw [h0]
    exact Nat.zero_le _
  · obtain ⟨v₀⟩ := hne
    let pos : ℕ → Fin b → V := fun _ _ ↦ v₀
    have hpos : IsFirefighterStrategy G ∅ b mode pos := by
      refine ⟨fun _ h ↦ h, fun t i ↦ ?_⟩
      have hbn : ∀ k, burntSeq G ∅ pos k = ∅ := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih =>
          ext x
          simp [burntSeq_succ, ih]
      have hn : pos (t + 1) i ∉ burntSeq G ∅ pos (t + 1) := by
        rw [hbn]; exact Set.notMem_empty _
      exact ⟨hn, canStepMove_self hn⟩
    have hcnt : finalSavedCount G ∅ pos = Fintype.card V := by
      have hfb : finalBurntSet G ∅ pos = ∅ := by
        rw [finalBurntSet_def, Set.iUnion_eq_empty]
        intro k
        induction k with
        | zero => rfl
        | succ k ih => ext x; simp [burntSeq_succ, ih]
      rw [finalSavedCount_eq_card_sub, hfb, Set.ncard_empty, Nat.sub_zero]
    exact (le_maxVerticesSavedMode_iff (Or.inr (Or.inr ⟨v₀, Set.notMem_empty v₀⟩))).mpr
      ⟨pos, hpos, hcnt.ge⟩

/-- Graph isomorphism invariance of `expectedDamageMode`. -/
theorem Iso.expectedDamageMode_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (q b : ℕ) (mode : MoveMode) :
    expectedDamageMode H q b mode = expectedDamageMode G q b mode := by
  classical
  have hcard : Fintype.card W = Fintype.card V := (Fintype.card_congr e.toEquiv).symm
  rw [expectedDamageMode_eq_div, expectedDamageMode_eq_div, hcard]
  congr 1
  refine Finset.sum_bij (fun (F : Finset W) _ ↦ F.map e.symm.toEquiv.toEmbedding)
    ?_ ?_ ?_ ?_
  · intro F hF
    rw [Finset.mem_powersetCard] at hF ⊢
    exact ⟨Finset.subset_univ _, by simp [hF.2]⟩
  · intro _ _ _ _ heq
    exact Finset.map_injective e.symm.toEquiv.toEmbedding heq
  · intro F hF
    rw [Finset.mem_powersetCard] at hF
    refine ⟨F.map e.toEquiv.toEmbedding, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      by simp [hF.2]⟩, ?_⟩
    ext v
    simp only [Finset.mem_map, RelIso.coe_fn_toEquiv, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨w, ⟨u, hu, rfl⟩, hwu⟩
      have hvw : u = v := by simpa using hwu
      exact hvw ▸ hu
    · intro hv
      exact ⟨e v, ⟨v, hv, rfl⟩, e.symm_apply_apply v⟩
  · intro F _
    have himg : (F : Set W) = e '' ((F.map e.symm.toEquiv.toEmbedding : Finset V) : Set V) := by
      ext w
      simp [Set.mem_image]
    rw [himg, e.maxVerticesSavedMode_eq]

theorem expectedDamage_le_expectedDamageDist [Fintype V] (G : SimpleGraph V) (q b : ℕ)
    (d : ℕ∞) :
    expectedDamage G q b ≤ expectedDamageDist G q b d := by
  rw [expectedDamage, expectedDamageDist, expectedDamageMode_def, expectedDamageMode_def]
  refine Finset.sum_le_sum fun F _ ↦ div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have h := maxVerticesSavedDist_le_maxVerticesSaved G (F : Set V) b d
  have h' : (maxVerticesSavedDist G (F : Set V) b d : ℝ) ≤ maxVerticesSaved G (F : Set V) b := by
    exact_mod_cast h
  linarith

theorem expectedDamageDist_le_expectedDamagePath [Fintype V] (G : SimpleGraph V) (q b : ℕ)
    (d : ℕ∞) :
    expectedDamageDist G q b d ≤ expectedDamagePath G q b d := by
  rw [expectedDamageDist, expectedDamagePath, expectedDamageMode_def, expectedDamageMode_def]
  refine Finset.sum_le_sum fun F _ ↦ div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have h := maxVerticesSavedPath_le_maxVerticesSavedDist G (F : Set V) b d
  have h' : (maxVerticesSavedPath G (F : Set V) b d : ℝ) ≤
      maxVerticesSavedDist G (F : Set V) b d := by
    exact_mod_cast h
  linarith

theorem expectedDamageDist_anti [Fintype V] (G : SimpleGraph V) (q b : ℕ) {d₁ d₂ : ℕ∞}
    (hd : d₁ ≤ d₂) :
    expectedDamageDist G q b d₂ ≤ expectedDamageDist G q b d₁ := by
  rw [expectedDamageDist, expectedDamageDist, expectedDamageMode_def, expectedDamageMode_def]
  refine Finset.sum_le_sum fun F _ ↦ div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have h := maxVerticesSavedDist_mono G (F : Set V) b hd
  have h' : (maxVerticesSavedDist G (F : Set V) b d₁ : ℝ) ≤
      maxVerticesSavedDist G (F : Set V) b d₂ := by
    exact_mod_cast h
  linarith

theorem expectedDamagePath_anti [Fintype V] (G : SimpleGraph V) (q b : ℕ) {d₁ d₂ : ℕ∞}
    (hd : d₁ ≤ d₂) :
    expectedDamagePath G q b d₂ ≤ expectedDamagePath G q b d₁ := by
  rw [expectedDamagePath, expectedDamagePath, expectedDamageMode_def, expectedDamageMode_def]
  refine Finset.sum_le_sum fun F _ ↦ div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have h := maxVerticesSavedPath_mono G (F : Set V) b hd
  have h' : (maxVerticesSavedPath G (F : Set V) b d₁ : ℝ) ≤
      maxVerticesSavedPath G (F : Set V) b d₂ := by
    exact_mod_cast h
  linarith

theorem expectedDamageDist_diam_eq_expectedDamage [Fintype V] (G : SimpleGraph V)
    (hconn : G.Connected) (q b : ℕ) :
    expectedDamageDist G q b G.diam = expectedDamage G q b := by
  rw [expectedDamageDist, expectedDamage, expectedDamageMode_def, expectedDamageMode_def]
  refine Finset.sum_congr rfl fun F _ ↦ ?_
  rw [show maxVerticesSavedMode G (F : Set V) b (.dist G.diam) =
      maxVerticesSavedMode G (F : Set V) b .unrestricted from
    maxVerticesSavedDist_diam_eq_maxVerticesSaved G hconn (F : Set V) b]

theorem expectedDamageDist_zero_eq_expectedDamagePath_zero [Fintype V] (G : SimpleGraph V)
    (q b : ℕ) :
    expectedDamageDist G q b 0 = expectedDamagePath G q b 0 := by
  rw [expectedDamageDist, expectedDamagePath, expectedDamageMode_def, expectedDamageMode_def]
  refine Finset.sum_congr rfl fun F _ ↦ ?_
  rw [show maxVerticesSavedMode G (F : Set V) b (.dist 0) =
      maxVerticesSavedMode G (F : Set V) b (.pathRestricted 0) from
    maxVerticesSavedDist_zero_eq_maxVerticesSavedPath_zero G (F : Set V) b]

end ExpectedDamageDefs

/-! ### 2. Universal Degree-Sum Lower Bound and Optimality Characterization ($q = 1, b = 1$) -/

section DegreeLowerBound

variable {V : Type*}

/-- Under a single initial fire `{v}` and any single-firefighter placement sequence
`pos : ℕ → Fin 1 → V`, at least `G.degree v` vertices ultimately burn. -/
theorem degree_le_finalBurnt_ncard_singleton [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (pos : ℕ → Fin 1 → V) :
    G.degree v ≤ (finalBurntSet G {v} pos).ncard := by
  classical
  let w₀ := pos 0 0
  have hsub : insert v ((G.neighborFinset v).erase w₀) ⊆ (finalBurntSet G {v} pos).toFinset := by
    intro x hx
    rw [Set.mem_toFinset]
    rcases Finset.mem_insert.mp hx with hxv | hx_er
    · exact hxv ▸ burntSeq_subset_finalBurntSet G {v} pos 0 (Set.mem_singleton v)
    · obtain ⟨hx_ne, hx_nbr⟩ := Finset.mem_erase.mp hx_er
      refine burntSeq_subset_finalBurntSet G {v} pos 1 ?_
      rw [burntSeq_succ, burntSeq_zero]
      refine Or.inr ⟨⟨v, rfl, (mem_neighborFinset G v x).mp hx_nbr⟩, ?_⟩
      rintro ⟨i, hi⟩
      rw [Fin.eq_zero i] at hi
      exact hx_ne hi.symm
  have hv_not : v ∉ (G.neighborFinset v).erase w₀ := fun hmem ↦
    G.loopless.irrefl v ((mem_neighborFinset G v v).mp (Finset.mem_erase.mp hmem).2)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hv_not, ← Set.ncard_eq_toFinset_card'] at hcard
  have her : G.degree v - 1 ≤ ((G.neighborFinset v).erase w₀).card := by
    rw [← card_neighborFinset_eq_degree]
    exact Finset.pred_card_le_card_erase
  omega

/-- Every valid 1-firefighter strategy starting from `{v}` saves at most
`Fintype.card V - G.degree v` vertices (and at most `Fintype.card V - 1` vertices). -/
theorem maxVerticesSavedMode_singleton_one_le [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (mode : MoveMode) :
    maxVerticesSavedMode G {v} 1 mode ≤ Fintype.card V - G.degree v ∧
      maxVerticesSavedMode G {v} 1 mode ≤ Fintype.card V - 1 := by
  classical
  refine ⟨maxVerticesSavedMode_le_iff.mpr fun pos _ ↦ ?_,
      maxVerticesSavedMode_le_iff.mpr fun pos _ ↦ ?_⟩
  · have hdeg := degree_le_finalBurnt_ncard_singleton G v pos
    rw [finalSavedCount_eq_card_sub]
    omega
  · have hv : v ∈ finalBurntSet G {v} pos :=
      burntSeq_subset_finalBurntSet G {v} pos 0 (Set.mem_singleton v)
    have h1 : 1 ≤ (finalBurntSet G {v} pos).ncard := by
      have hsub : ({v} : Set V) ⊆ finalBurntSet G {v} pos := Set.singleton_subset_iff.mpr hv
      simpa using Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [finalSavedCount_eq_card_sub]
    omega

private lemma connected_card_sub_one_le_card_edgeFinset [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    Fintype.card V - 1 ≤ G.edgeFinset.card := by
  classical
  obtain ⟨T, hTle, hT⟩ := hG.exists_isTree_le
  have hsub : T.edgeFinset ⊆ G.edgeFinset := by
    intro e he
    rw [mem_edgeFinset] at he ⊢
    exact edgeSet_mono hTle he
  have hcard := Finset.card_le_card hsub
  have hTe := hT.card_edgeFinset
  omega

/-- **Universal Expected Damage Lower Bound ($q = 1, b = 1$)**: on any connected finite graph `G`
of order `n ≥ 2`, the classical expected damage satisfies `2 - 2 / n ≤ expectedDamage G 1 1`. -/
theorem two_sub_two_div_card_le_expectedDamage [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (h2 : 2 ≤ Fintype.card V) :
    2 - 2 / (Fintype.card V : ℝ) ≤ expectedDamage G 1 1 := by
  classical
  rw [expectedDamage, expectedDamageMode_one]
  have hpos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card V)
  have hsum_deg :
      (∑ v : V, (G.degree v : ℝ)) ≤
        ∑ v : V, ((Fintype.card V : ℝ) - (maxVerticesSaved G {v} 1 : ℝ)) := by
    refine Finset.sum_le_sum fun v _ ↦ ?_
    have hmvs := (maxVerticesSavedMode_singleton_one_le G v .unrestricted).1
    have hdeg_le : G.degree v ≤ Fintype.card V :=
      (card_neighborFinset_eq_degree (G := G) (v := v)).symm ▸
        Finset.card_le_univ (G.neighborFinset v)
    have h1 : (maxVerticesSaved G {v} 1 : ℝ) ≤ (Fintype.card V : ℝ) - (G.degree v : ℝ) := by
      have : (maxVerticesSaved G {v} 1 : ℝ) ≤ ((Fintype.card V - G.degree v : ℕ) : ℝ) := by
        exact_mod_cast hmvs
      rwa [Nat.cast_sub hdeg_le] at this
    linarith
  have hhand : ∑ v : V, (G.degree v : ℝ) = 2 * (G.edgeFinset.card : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have hedge : (Fintype.card V : ℝ) - 1 ≤ (G.edgeFinset.card : ℝ) := by
    have := connected_card_sub_one_le_card_edgeFinset hG
    have h1 : 1 ≤ Fintype.card V := by omega
    have hcast : ((Fintype.card V - 1 : ℕ) : ℝ) ≤ (G.edgeFinset.card : ℝ) := by
      exact_mod_cast this
    rwa [Nat.cast_sub h1, Nat.cast_one] at hcast
  have htot : 2 * (Fintype.card V : ℝ) - 2 ≤
      ∑ v : V, ((Fintype.card V : ℝ) - (maxVerticesSaved G {v} 1 : ℝ)) := by
    linarith
  rw [le_div_iff₀ hpos]
  calc
    (2 - 2 / (Fintype.card V : ℝ)) * (Fintype.card V : ℝ) = 2 * (Fintype.card V : ℝ) - 2 := by
      field_simp [hpos.ne']
    _ ≤ ∑ v : V, ((Fintype.card V : ℝ) - (maxVerticesSaved G {v} 1 : ℝ)) := htot

theorem two_sub_two_div_card_le_expectedDamageDist [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (h2 : 2 ≤ Fintype.card V) (d : ℕ∞) :
    2 - 2 / (Fintype.card V : ℝ) ≤ expectedDamageDist G 1 1 d :=
  (two_sub_two_div_card_le_expectedDamage hG h2).trans
    (expectedDamage_le_expectedDamageDist G 1 1 d)

theorem two_sub_two_div_card_le_expectedDamagePath [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (h2 : 2 ≤ Fintype.card V) (d : ℕ∞) :
    2 - 2 / (Fintype.card V : ℝ) ≤ expectedDamagePath G 1 1 d :=
  (two_sub_two_div_card_le_expectedDamageDist hG h2 d).trans
    (expectedDamageDist_le_expectedDamagePath G 1 1 d)

/-- Sharp equality criterion for single-fire, single-firefighter expected damage on connected finite
graphs of order `n ≥ 2`: `expectedDamageMode G 1 1 mode = 2 - 2 / n` if and only if `G` is a tree
and for every vertex `v`, `maxVerticesSavedMode G {v} 1 mode = n - G.degree v`. -/
theorem expectedDamageMode_one_one_eq_iff [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (h2 : 2 ≤ Fintype.card V) (mode : MoveMode) :
    expectedDamageMode G 1 1 mode = 2 - 2 / (Fintype.card V : ℝ) ↔
      G.IsTree ∧ ∀ v : V, maxVerticesSavedMode G {v} 1 mode = Fintype.card V - G.degree v := by
  classical
  have hpos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card V)
  have hdeg_le : ∀ v : V, G.degree v ≤ Fintype.card V := fun v ↦
    (card_neighborFinset_eq_degree (G := G) (v := v)).symm ▸ Finset.card_le_univ _
  have hterm_ge : ∀ v : V, (G.degree v : ℝ) ≤
      (Fintype.card V : ℝ) - (maxVerticesSavedMode G {v} 1 mode : ℝ) := fun v ↦ by
    have hmvs := (maxVerticesSavedMode_singleton_one_le G v mode).1
    have h1 : (maxVerticesSavedMode G {v} 1 mode : ℝ) ≤
        ((Fintype.card V - G.degree v : ℕ) : ℝ) := by
      exact_mod_cast hmvs
    rw [Nat.cast_sub (hdeg_le v)] at h1
    linarith
  have hhand : ∑ v : V, (G.degree v : ℝ) = 2 * (G.edgeFinset.card : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  constructor
  · intro heq
    rw [expectedDamageMode_one, div_eq_iff hpos.ne'] at heq
    have hsum_eq :
        ∑ v : V, ((Fintype.card V : ℝ) - (maxVerticesSavedMode G {v} 1 mode : ℝ)) =
          2 * (Fintype.card V : ℝ) - 2 := by
      calc
        ∑ v : V, ((Fintype.card V : ℝ) - (maxVerticesSavedMode G {v} 1 mode : ℝ))
            = (2 - 2 / (Fintype.card V : ℝ)) * (Fintype.card V : ℝ) := heq
        _ = 2 * (Fintype.card V : ℝ) - 2 := by field_simp [hpos.ne']
    have hedge_le := connected_card_sub_one_le_card_edgeFinset hG
    have hsum_deg_ge : (2 * (Fintype.card V : ℝ) - 2) ≤ ∑ v : V, (G.degree v : ℝ) := by
      have h1 : 1 ≤ Fintype.card V := by omega
      have hcast : ((Fintype.card V - 1 : ℕ) : ℝ) ≤ (G.edgeFinset.card : ℝ) := by
        exact_mod_cast hedge_le
      rw [Nat.cast_sub h1, Nat.cast_one] at hcast
      linarith
    have hsum_le : ∑ v : V, (G.degree v : ℝ) ≤
        ∑ v : V, ((Fintype.card V : ℝ) - (maxVerticesSavedMode G {v} 1 mode : ℝ)) :=
      Finset.sum_le_sum fun v _ ↦ hterm_ge v
    have hdeg_sum_eq : ∑ v : V, (G.degree v : ℝ) = 2 * (Fintype.card V : ℝ) - 2 := by linarith
    have hedge_eq : G.edgeFinset.card + 1 = Fintype.card V := by
      have : (2 * (G.edgeFinset.card : ℝ)) = 2 * (Fintype.card V : ℝ) - 2 := by linarith
      have hnat : 2 * G.edgeFinset.card + 2 = 2 * Fintype.card V := by
        exact_mod_cast (by linarith :
          2 * (G.edgeFinset.card : ℝ) + 2 = 2 * (Fintype.card V : ℝ))
      omega
    have htree : G.IsTree := isTree_iff_connected_and_card.mpr ⟨hG, by
      rw [Nat.card_coe_set_eq, ← G.coe_edgeFinset, Set.ncard_coe_finset,
        Nat.card_eq_fintype_card]
      exact hedge_eq⟩
    refine ⟨htree, fun v ↦ ?_⟩
    have hsub_zero :
        ∑ w : V, (((Fintype.card V : ℝ) - (maxVerticesSavedMode G {w} 1 mode : ℝ)) -
          (G.degree w : ℝ)) = 0 := by
      rw [Finset.sum_sub_distrib, hsum_eq, hdeg_sum_eq, sub_self]
    have hpt : (((Fintype.card V : ℝ) - (maxVerticesSavedMode G {v} 1 mode : ℝ)) -
        (G.degree v : ℝ)) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun w _ ↦ sub_nonneg.mpr (hterm_ge w))).mp
        hsub_zero v (Finset.mem_univ v)
    have hmvs_eq : (maxVerticesSavedMode G {v} 1 mode : ℝ) =
        ((Fintype.card V - G.degree v : ℕ) : ℝ) := by
      rw [Nat.cast_sub (hdeg_le v)]
      linarith
    exact_mod_cast hmvs_eq
  · rintro ⟨htree, hall⟩
    rw [expectedDamageMode_one]
    have hsum_eq :
        ∑ v : V, ((Fintype.card V : ℝ) - (maxVerticesSavedMode G {v} 1 mode : ℝ)) =
          ∑ v : V, (G.degree v : ℝ) := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [hall v, Nat.cast_sub (hdeg_le v)]
      ring
    have hedge := htree.card_edgeFinset
    have hcast_e : 2 * (G.edgeFinset.card : ℝ) = 2 * (Fintype.card V : ℝ) - 2 := by
      have hnat : 2 * G.edgeFinset.card = 2 * Fintype.card V - 2 := by omega
      have h2 : 2 ≤ 2 * Fintype.card V := by omega
      have hr : (2 * (G.edgeFinset.card : ℝ)) = ((2 * Fintype.card V - 2 : ℕ) : ℝ) := by
        exact_mod_cast hnat
      rwa [Nat.cast_sub h2, Nat.cast_mul, Nat.cast_ofNat] at hr
    rw [hsum_eq, hhand, hcast_e, div_eq_iff hpos.ne']
    field_simp [hpos.ne']

end DegreeLowerBound

/-! ### 3. Exact Expected Damage of Stars and Double Stars -/

section OptimalFamilies

variable {V : Type*}

private lemma isFirefighterStrategy_const (G : SimpleGraph V) (F : Set V) (d₀ : V)
    (hd : d₀ ∉ F) (mode : MoveMode) :
    IsFirefighterStrategy G F 1 mode (fun _ _ ↦ d₀) := by
  let pos : ℕ → Fin 1 → V := fun _ _ ↦ d₀
  change IsFirefighterStrategy G F 1 mode pos
  refine ⟨fun _ ↦ hd, fun t i ↦ ?_⟩
  have hn : d₀ ∉ burntSeq G F pos (t + 1) := by
    induction t with
    | zero =>
      rw [burntSeq_succ, burntSeq_zero]
      rintro (hF | ⟨_, hndef⟩)
      · exact hd hF
      · exact hndef ⟨i, rfl⟩
    | succ t ih =>
      rw [burntSeq_succ]
      rintro (hprev | ⟨_, hndef⟩)
      · exact ih hprev
      · exact hndef ((mem_defendSeq_iff pos).mpr ⟨0, Nat.zero_le _, i, rfl⟩)
  exact ⟨hn, canStepMove_self hn⟩

private lemma stationary_strategy_saves_except_singleton [Fintype V] (G : SimpleGraph V) (v d₀ : V)
    (hd : d₀ ≠ v) (hiso : ∀ w : V, G.Adj v w → w = d₀) (mode : MoveMode) :
    Fintype.card V - 1 ≤ maxVerticesSavedMode G {v} 1 mode := by
  let pos : ℕ → Fin 1 → V := fun _ _ ↦ d₀
  have hpos : IsFirefighterStrategy G {v} 1 mode pos :=
    isFirefighterStrategy_const G {v} d₀ hd mode
  have hburn : ∀ t, burntSeq G {v} pos t ⊆ ({v} : Set V) := by
    intro t
    induction t with
    | zero => exact Set.Subset.rfl
    | succ t ih =>
      rw [burntSeq_succ]
      rintro x (hx | ⟨⟨u, hu, hadj⟩, hndef⟩)
      · exact ih hx
      · have hu_eq : u = v := ih hu
        subst hu_eq
        have hxd := hiso x hadj
        subst hxd
        exfalso
        exact hndef ((mem_defendSeq_iff pos).mpr ⟨0, Nat.zero_le _, 0, rfl⟩)
  have hsub_burn : finalBurntSet G {v} pos ⊆ {v} := by
    intro x hx
    rw [finalBurntSet_def, Set.mem_iUnion] at hx
    rcases hx with ⟨t, ht⟩
    exact hburn t ht
  have hle_burn : (finalBurntSet G {v} pos).ncard ≤ 1 := by
    simpa using Set.ncard_le_ncard hsub_burn (Set.toFinite _)
  have hsaved : Fintype.card V - 1 ≤ finalSavedCount G {v} pos := by
    rw [finalSavedCount_eq_card_sub]
    omega
  exact (le_maxVerticesSavedMode_iff (Or.inr (Or.inr ⟨d₀, hd⟩))).mpr ⟨pos, hpos, hsaved⟩

/-- For a 1-vertex graph (`Fintype.card V = 1`), the expected damage of `starGraph c` is `1`
under every movement mode. -/
theorem expectedDamageMode_starGraph_one [Fintype V] (h1 : Fintype.card V = 1) (c : V)
    (mode : MoveMode) :
    expectedDamageMode (starGraph c) 1 1 mode = 1 := by
  classical
  have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp h1.le
  rw [expectedDamageMode_one]
  have huniv : ({c} : Set V) = Set.univ := Set.eq_univ_of_forall fun x ↦ Subsingleton.elim x c
  have hmvs : maxVerticesSavedMode (starGraph c) {c} 1 mode = 0 := by
    rw [huniv]
    exact maxVerticesSavedMode_eq_zero_of_univ (starGraph c) one_pos mode
  have hsum :
      (∑ v : V, ((Fintype.card V : ℝ) - (maxVerticesSavedMode (starGraph c) {v} 1 mode : ℝ))) =
        1 := by
    rw [Finset.sum_eq_single c]
    · simp [hmvs, h1]
    · intro b _ hbc; exact absurd (Subsingleton.elim b c) hbc
    · intro hc; exact absurd (Finset.mem_univ c) hc
  rw [hsum, show (Fintype.card V : ℝ) = 1 from by exact_mod_cast h1, div_one]

/-- **Expected damage of star graphs**: for any finite vertex type `V` with `2 ≤ Fintype.card V`,
center `c : V`, and every movement mode `mode`, `expectedDamageMode (starGraph c) 1 1 mode` equals
`2 - 2 / Fintype.card V`. -/
theorem expectedDamageMode_starGraph [Fintype V] (h2 : 2 ≤ Fintype.card V)
    (c : V) (mode : MoveMode) :
    expectedDamageMode (starGraph c) 1 1 mode = 2 - 2 / (Fintype.card V : ℝ) := by
  classical
  have htree : (starGraph c).IsTree := isTree_starGraph c
  rw [expectedDamageMode_one_one_eq_iff htree.connected h2 mode]
  refine ⟨htree, fun v ↦ ?_⟩
  apply le_antisymm (maxVerticesSavedMode_singleton_one_le (starGraph c) v mode).1
  by_cases hvc : v = c
  · subst hvc
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨w, hw⟩ := exists_ne v
    have hdeg : (starGraph v).degree v = Fintype.card V - 1 := by
      have hset : (starGraph v).neighborFinset v = Finset.univ.erase v := by
        ext x
        simp [mem_neighborFinset, starGraph_adj, ne_comm]
      rw [← card_neighborFinset_eq_degree, hset, Finset.card_erase_of_mem (Finset.mem_univ v),
        Finset.card_univ]
    rw [hdeg, show Fintype.card V - (Fintype.card V - 1) = 1 by omega]
    let pos : ℕ → Fin 1 → V := fun _ _ ↦ w
    have hpos : IsFirefighterStrategy (starGraph v) {v} 1 mode pos :=
      isFirefighterStrategy_const (starGraph v) {v} w hw mode
    have hsaved : 1 ≤ finalSavedCount (starGraph v) {v} pos := by
      have hw_mem : w ∈ finalSavedSet (starGraph v) {v} pos := by
        intro hburn
        rw [finalBurntSet_def, Set.mem_iUnion] at hburn
        rcases hburn with ⟨t, ht⟩
        exact hpos.not_mem_burntSeq t 0 0 ht
      rw [finalSavedCount_def]
      exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨w, hw_mem⟩
    exact (le_maxVerticesSavedMode_iff (Or.inl one_pos)).mpr ⟨pos, hpos, hsaved⟩
  · have hdeg : (starGraph c).degree v = 1 := by
      have hset : (starGraph c).neighborFinset v = {c} := by
        ext x
        simp [mem_neighborFinset, starGraph_adj]
        aesop
      rw [← card_neighborFinset_eq_degree, hset, Finset.card_singleton]
    rw [hdeg]
    exact stationary_strategy_saves_except_singleton (starGraph c) v c (Ne.symm hvc)
      (fun w hw ↦ by
        rw [starGraph_adj] at hw
        exact hw.2.resolve_left (fun heq ↦ hvc heq)) mode

/-- **Expected damage of double stars**: for all `l, t : ℕ` and every movement mode `mode`,
`expectedDamageMode (doubleStar l t) 1 1 mode = 2 - 2 / (l + t + 2)`. -/
theorem expectedDamageMode_doubleStar (l t : ℕ) (mode : MoveMode) :
    expectedDamageMode (doubleStar l t) 1 1 mode = 2 - 2 / ((l + t + 2 : ℕ) : ℝ) := by
  classical
  let G := doubleStar l t
  have hcard : Fintype.card (Option (Fin l) ⊕ Option (Fin t)) = l + t + 2 := by
    simp; omega
  have h2 : 2 ≤ Fintype.card (Option (Fin l) ⊕ Option (Fin t)) := by omega
  have htree : G.IsTree := isTree_doubleStar l t
  rw [← hcard, expectedDamageMode_one_one_eq_iff htree.connected h2 mode]
  refine ⟨htree, fun v ↦ ?_⟩
  apply le_antisymm (maxVerticesSavedMode_singleton_one_le G v mode).1
  have hblock : ∀ (c₁ c₂ : Option (Fin l) ⊕ Option (Fin t))
      (S : Set (Option (Fin l) ⊕ Option (Fin t))),
      c₁ ∈ S → c₂ ∉ S → (∀ a ∈ S, ∀ b, G.Adj a b → b ∈ S ∨ b = c₂) →
      S.ncard ≤ Fintype.card (Option (Fin l) ⊕ Option (Fin t)) →
      Fintype.card (Option (Fin l) ⊕ Option (Fin t)) - S.ncard ≤
        maxVerticesSavedMode G {c₁} 1 mode := by
    intro c₁ c₂ S hc1 hc2 hclosed _
    let pos : ℕ → Fin 1 → Option (Fin l) ⊕ Option (Fin t) := fun _ _ ↦ c₂
    have hc21 : c₂ ≠ c₁ := fun h ↦ hc2 (h ▸ hc1)
    have hpos : IsFirefighterStrategy G {c₁} 1 mode pos :=
      isFirefighterStrategy_const G {c₁} c₂ hc21 mode
    have hburn : ∀ step, burntSeq G {c₁} pos step ⊆ S := by
      intro step
      induction step with
      | zero => exact Set.singleton_subset_iff.mpr hc1
      | succ step ih =>
        rw [burntSeq_succ]
        rintro x (hx | ⟨⟨u, hu, hadj⟩, hndef⟩)
        · exact ih hx
        · rcases hclosed u (ih hu) x hadj with hxS | rfl
          · exact hxS
          · exfalso
            exact hndef ((mem_defendSeq_iff pos).mpr ⟨0, Nat.zero_le _, 0, rfl⟩)
    have hsub_burn : finalBurntSet G {c₁} pos ⊆ S := by
      intro x hx
      rw [finalBurntSet_def, Set.mem_iUnion] at hx
      rcases hx with ⟨step, hstep⟩
      exact hburn step hstep
    have hle_burn : (finalBurntSet G {c₁} pos).ncard ≤ S.ncard :=
      Set.ncard_le_ncard hsub_burn (Set.toFinite _)
    have hsaved : Fintype.card (Option (Fin l) ⊕ Option (Fin t)) - S.ncard ≤
        finalSavedCount G {c₁} pos := by
      rw [finalSavedCount_eq_card_sub]
      omega
    exact (le_maxVerticesSavedMode_iff (Or.inr (Or.inr ⟨c₂, hc21⟩))).mpr ⟨pos, hpos, hsaved⟩
  rcases v with (_ | i) | (_ | j)
  · rw [degree_doubleStar_inl_none]
    let S : Set (Option (Fin l) ⊕ Option (Fin t)) := Sum.inl '' Set.univ
    have hS_card : S.ncard = l + 1 := by
      rw [Set.ncard_image_of_injective _ Sum.inl_injective, Set.ncard_univ,
        Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin]
    have hclosed : ∀ a ∈ S, ∀ b, G.Adj a b → b ∈ S ∨ b = .inr none := by
      rintro _ ⟨a, _, rfl⟩ b hab
      rcases b with (_ | i) | (_ | j)
      · left; exact ⟨none, Set.mem_univ _, rfl⟩
      · left; exact ⟨some i, Set.mem_univ _, rfl⟩
      · right; rfl
      · simp [G] at hab
    simpa [hS_card] using hblock (.inl none) (.inr none) S ⟨none, Set.mem_univ _, rfl⟩
      (by simp [S]) hclosed (by omega)
  · have hdeg : G.degree (.inl (some i)) = 1 :=
      isLeaf_iff_degree_eq_one.mp (isLeaf_doubleStar_inl_some l t i)
    rw [hdeg]
    exact stationary_strategy_saves_except_singleton G (.inl (some i)) (.inl none) (by simp)
      (fun w hw ↦ (isLeaf_doubleStar_inl_some l t i).eq_of_adj hw (by simp)) mode
  · rw [degree_doubleStar_inr_none]
    let S : Set (Option (Fin l) ⊕ Option (Fin t)) := Sum.inr '' Set.univ
    have hS_card : S.ncard = t + 1 := by
      rw [Set.ncard_image_of_injective _ Sum.inr_injective, Set.ncard_univ,
        Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin]
    have hclosed : ∀ a ∈ S, ∀ b, G.Adj a b → b ∈ S ∨ b = .inl none := by
      rintro _ ⟨a, _, rfl⟩ b hab
      rcases b with (_ | i) | (_ | j)
      · right; rfl
      · simp [G] at hab
      · left; exact ⟨none, Set.mem_univ _, rfl⟩
      · left; exact ⟨some j, Set.mem_univ _, rfl⟩
    simpa [hS_card] using hblock (.inr none) (.inl none) S ⟨none, Set.mem_univ _, rfl⟩
      (by simp [S]) hclosed (by omega)
  · have hdeg : G.degree (.inr (some j)) = 1 :=
      isLeaf_iff_degree_eq_one.mp (isLeaf_doubleStar_inr_some l t j)
    rw [hdeg]
    exact stationary_strategy_saves_except_singleton G (.inr (some j)) (.inr none) (by simp)
      (fun w hw ↦ (isLeaf_doubleStar_inr_some l t j).eq_of_adj hw (by simp)) mode

end OptimalFamilies

/-! ### 4. Concrete Separating Witnesses (`P_5` Mode Separation) -/

section Witnesses

private lemma maxVerticesSavedMode_pathGraph_five_endpoint (mode : MoveMode) :
    maxVerticesSavedMode (pathGraph 5) {0} 1 mode = 4 := by
  apply le_antisymm
  · exact (maxVerticesSavedMode_singleton_one_le (pathGraph 5) 0 mode).2
  · let pos : ℕ → Fin 1 → Fin 5 := fun _ _ ↦ 1
    have hpos : IsFirefighterStrategy (pathGraph 5) {0} 1 mode pos :=
      isFirefighterStrategy_const (pathGraph 5) {0} 1 (by decide) mode
    have hburn : ∀ t, burntSeq (pathGraph 5) {0} pos t ⊆ {0} := by
      intro t
      induction t with
      | zero => exact Set.Subset.rfl
      | succ t ih =>
        rw [burntSeq_succ]
        rintro x (hx | ⟨⟨u, hu, hadj⟩, hndef⟩)
        · exact ih hx
        · obtain rfl : u = 0 := ih hu
          rw [pathGraph_adj] at hadj
          have hx1 : x = 1 := Fin.ext (by omega)
          subst hx1
          exfalso
          exact hndef ((mem_defendSeq_iff pos).mpr ⟨0, Nat.zero_le _, 0, rfl⟩)
    have hsaved : 4 ≤ finalSavedCount (pathGraph 5) {0} pos := by
      have hsub : finalBurntSet (pathGraph 5) {0} pos ⊆ {0} := by
        intro x hx; rw [finalBurntSet_def, Set.mem_iUnion] at hx; rcases hx with ⟨t, ht⟩
        exact hburn t ht
      have hle : (finalBurntSet (pathGraph 5) {0} pos).ncard ≤ 1 := by
        simpa using Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [finalSavedCount_eq_card_sub, Fintype.card_fin]; omega
    exact (le_maxVerticesSavedMode_iff (Or.inl (by omega))).mpr ⟨pos, hpos, hsaved⟩

private lemma maxVerticesSavedMode_pathGraph_five_one (mode : MoveMode) :
    maxVerticesSavedMode (pathGraph 5) {1} 1 mode = 3 := by
  apply le_antisymm
  · have hdeg : (pathGraph 5).degree 1 = 2 := by
      have hset : (pathGraph 5).neighborFinset 1 = {0, 2} := by
        ext x; simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff]; omega
      rw [← card_neighborFinset_eq_degree, hset, Finset.card_pair (by decide)]
    have := (maxVerticesSavedMode_singleton_one_le (pathGraph 5) 1 mode).1
    rw [Fintype.card_fin, hdeg] at this
    exact this
  · let pos : ℕ → Fin 1 → Fin 5 := fun _ _ ↦ 2
    have hpos : IsFirefighterStrategy (pathGraph 5) {1} 1 mode pos :=
      isFirefighterStrategy_const (pathGraph 5) {1} 2 (by decide) mode
    have hburn : ∀ t, burntSeq (pathGraph 5) {1} pos t ⊆ {0, 1} := by
      intro t
      induction t with
      | zero => rw [burntSeq_zero]; rintro x rfl; right; rfl
      | succ t ih =>
        rw [burntSeq_succ]
        rintro x (hx | ⟨⟨u, hu, hadj⟩, hndef⟩)
        · exact ih hx
        · rcases ih hu with rfl | rfl <;> rw [pathGraph_adj] at hadj
          · right; exact Fin.ext (by omega)
          · have hx02 : x.1 = 0 ∨ x.1 = 2 := by omega
            rcases hx02 with h0 | h2
            · left; exact Fin.ext h0
            · exfalso
              exact hndef ((mem_defendSeq_iff pos).mpr ⟨0, Nat.zero_le _, 0, Fin.ext h2.symm⟩)
    have hsaved : 3 ≤ finalSavedCount (pathGraph 5) {1} pos := by
      have hsub : finalBurntSet (pathGraph 5) {1} pos ⊆ {0, 1} := by
        intro x hx; rw [finalBurntSet_def, Set.mem_iUnion] at hx; rcases hx with ⟨t, ht⟩
        exact hburn t ht
      have hle : (finalBurntSet (pathGraph 5) {1} pos).ncard ≤ 2 := by
        have := Set.ncard_le_ncard hsub (Set.toFinite _)
        rwa [Set.ncard_pair (by decide)] at this
      rw [finalSavedCount_eq_card_sub, Fintype.card_fin]; omega
    exact (le_maxVerticesSavedMode_iff (Or.inl (by omega))).mpr ⟨pos, hpos, hsaved⟩

private lemma maxVerticesSavedMode_pathGraph_five_symm (v : Fin 5) (mode : MoveMode) :
    maxVerticesSavedMode (pathGraph 5) {v} 1 mode =
      maxVerticesSavedMode (pathGraph 5) {v.rev} 1 mode := by
  let he : pathGraph 5 ≃g pathGraph 5 := TauCeti.pathGraphRevIso 5
  have himg : (he '' ({v} : Set (Fin 5))) = {v.rev} := by
    simp only [Set.image_singleton, he, TauCeti.pathGraphRevIso_apply]
  simpa [himg] using (he.maxVerticesSavedMode_eq {v} 1 mode).symm

/-- Classical expected damage of $P_5$ with 1 fire and 1 firefighter equals `8 / 5 = 2 - 2 / 5`. -/
theorem expectedDamage_pathGraph_five :
    expectedDamage (pathGraph 5) 1 1 = 8 / 5 := by
  rw [expectedDamage, expectedDamageMode_one, Fintype.card_fin, Fin.sum_univ_five]
  have h0 : maxVerticesSavedMode (pathGraph 5) {0} 1 .unrestricted = 4 :=
    maxVerticesSavedMode_pathGraph_five_endpoint .unrestricted
  have h1 : maxVerticesSavedMode (pathGraph 5) {1} 1 .unrestricted = 3 :=
    maxVerticesSavedMode_pathGraph_five_one .unrestricted
  have h2 : maxVerticesSavedMode (pathGraph 5) {2} 1 .unrestricted = 3 :=
    maxVerticesSaved_pathGraph_five_two
  have h3 : maxVerticesSavedMode (pathGraph 5) {3} 1 .unrestricted = 3 := by
    have hs := maxVerticesSavedMode_pathGraph_five_symm 1 .unrestricted
    simpa [Fin.rev] using hs.symm.trans h1
  have h4 : maxVerticesSavedMode (pathGraph 5) {4} 1 .unrestricted = 4 := by
    have hs := maxVerticesSavedMode_pathGraph_five_symm 0 .unrestricted
    simpa [Fin.rev] using hs.symm.trans h0
  rw [h0, h1, h2, h3, h4]
  norm_num

/-- Distance-path-restricted expected damage of $P_5$ with 1 fire and 1 firefighter equals `9 / 5`
for every movement bound `d : ℕ∞`. -/
theorem expectedDamagePath_pathGraph_five (d : ℕ∞) :
    expectedDamagePath (pathGraph 5) 1 1 d = 9 / 5 := by
  rw [expectedDamagePath, expectedDamageMode_one, Fintype.card_fin, Fin.sum_univ_five]
  have h0 : maxVerticesSavedMode (pathGraph 5) {0} 1 (.pathRestricted d) = 4 :=
    maxVerticesSavedMode_pathGraph_five_endpoint (.pathRestricted d)
  have h1 : maxVerticesSavedMode (pathGraph 5) {1} 1 (.pathRestricted d) = 3 :=
    maxVerticesSavedMode_pathGraph_five_one (.pathRestricted d)
  have h2 : maxVerticesSavedMode (pathGraph 5) {2} 1 (.pathRestricted d) = 2 :=
    maxVerticesSavedPath_pathGraph_five_two d
  have h3 : maxVerticesSavedMode (pathGraph 5) {3} 1 (.pathRestricted d) = 3 := by
    have hs := maxVerticesSavedMode_pathGraph_five_symm 1 (.pathRestricted d)
    simpa [Fin.rev] using hs.symm.trans h1
  have h4 : maxVerticesSavedMode (pathGraph 5) {4} 1 (.pathRestricted d) = 4 := by
    have hs := maxVerticesSavedMode_pathGraph_five_symm 0 (.pathRestricted d)
    simpa [Fin.rev] using hs.symm.trans h0
  rw [h0, h1, h2, h3, h4]
  norm_num

/-- Strict separation on $P_5$: classical expected damage `8 / 5` is strictly smaller than
path-restricted expected damage `9 / 5` for every `d : ℕ∞`. -/
theorem expectedDamage_pathGraph_five_lt_expectedDamagePath (d : ℕ∞) :
    expectedDamage (pathGraph 5) 1 1 < expectedDamagePath (pathGraph 5) 1 1 d := by
  rw [expectedDamage_pathGraph_five, expectedDamagePath_pathGraph_five]
  norm_num

end Witnesses

end SimpleGraph
