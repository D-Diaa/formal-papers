module

public import PaperLib.ModelTheory.BackAndForth.EhrenfeuchtFraisseTheorem.EhrenfeuchtFraisseGame
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Mathlib.ModelTheory.Graph

import PaperLib.ModelTheory.BackAndForth.EhrenfeuchtFraisse
import PaperLib.ModelTheory.BackAndForth.EhrenfeuchtFraisseTheorem.OrderedSumThresholds
import PaperLib.ModelTheory.BackAndForth.PartialIsomorphism
import PaperLib.ModelTheory.LinearOrder.StrictOrder
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.ModelTheory.Satisfiability
import Mathlib.ModelTheory.Semantics
import Mathlib.ModelTheory.Syntax
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Simple-Graph Sum Composition, Cycle EF Equivalence, and Graph Connectivity Non-Definability

This module proves Feferman–Vaught disjoint-sum composition for simple graphs
(`simpleGraphSum_efDuplicatorWins`, `simpleGraphSum_rankKElemEquiv`), `k`-round Ehrenfeucht–Fraïssé
indistinguishability between a single long cycle `cycleGraph m` (`m ≥ (2 * k + 9) * 5 ^ k`) and
a disjoint sum of two cycles (`cycleGraph_efDuplicatorWins_sum`, `cycleGraph_rankKElemEquiv_sum`),
and first-order non-definability of graph connectivity
(`not_firstOrder_definable_graphConnected`, `not_firstOrder_definable_graphConnected_fin`),
all under standard Lean axioms.
-/

open FirstOrder FirstOrder.Language FirstOrder.Language.BoundedFormula

namespace PaperLib.ModelTheory.HintikkaEFPreservation

public section

universe w w' w'' w₃

/-! ### SimpleGraph disjoint-sum EF composition -/

private theorem isEmpty_graph_relations_zero : IsEmpty (Language.graph.Relations 0) :=
  ⟨fun R ↦ by cases R⟩

private theorem finite_graph_relations : Finite (Σ l, Language.graph.Relations l) :=
  @Equiv.finite_iff (Σ l, Language.graph.Relations l) Unit
    ⟨fun _ ↦ (), fun _ ↦ ⟨2, .adj⟩, fun ⟨_, .adj⟩ ↦ rfl, fun () ↦ rfl⟩ |>.mpr inferInstance

private def simpleGraphDisjointSumIso {V₁ : Type w} {V₂ : Type w'}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    let _ := isEmpty_graph_relations_zero; let _ := G₁.structure; let _ := G₂.structure
    @Language.Equiv Language.graph (DisjointSum V₁ V₂) (V₁ ⊕ V₂)
      DisjointSum.instStructure (G₁ ⊕g G₂).structure := by
  let _ := isEmpty_graph_relations_zero
  let _ := G₁.structure; let _ := G₂.structure; let _ := (G₁ ⊕g G₂).structure
  refine ⟨DisjointSum.equivSum V₁ V₂, fun fn ↦ isEmptyElim fn, fun {n} R x ↦ ?_⟩
  cases n with | zero => cases R | succ _ =>
    cases R
    change (G₁ ⊕g G₂).Adj (DisjointSum.equivSum V₁ V₂ (x 0)) (DisjointSum.equivSum V₁ V₂ (x 1)) ↔
      @Structure.RelMap Language.graph (DisjointSum V₁ V₂) DisjointSum.instStructure 2
        Language.adj x
    symm
    rcases hx0 : x 0 with u₀ | v₀ <;> rcases hx1 : x 1 with u₁ | v₁
    · rw [show x = DisjointSum.inl ∘ ![u₀, u₁] from by ext i; fin_cases i <;> simp [hx0, hx1],
        disjointSum_relMap_inl]; rfl
    · simp [not_disjointSum_relMap_mixed (L := Language.graph) Language.adj hx0 hx1]
    · simp [not_disjointSum_relMap_mixed (L := Language.graph) Language.adj hx1 hx0]
    · rw [show x = DisjointSum.inr ∘ ![v₀, v₁] from by ext i; fin_cases i <;> simp [hx0, hx1],
        disjointSum_relMap_inr]; rfl

/-- **SimpleGraph disjoint-sum composition for EF games**: if Duplicator wins `k` rounds between
`G₁, H₁` and between `G₂, H₂`, then Duplicator wins `k` rounds between `G₁ ⊕g G₂` and
`H₁ ⊕g H₂`. -/
theorem simpleGraphSum_efDuplicatorWins {k : ℕ}
    {V₁ : Type w} {V₂ : Type w'} {W₁ : Type w''} {W₂ : Type w₃}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂)
    (h₁ : @EFDuplicatorWins Language.graph k V₁ W₁ G₁.structure H₁.structure)
    (h₂ : @EFDuplicatorWins Language.graph k V₂ W₂ G₂.structure H₂.structure) :
    @EFDuplicatorWins Language.graph k (V₁ ⊕ V₂) (W₁ ⊕ W₂)
      (G₁ ⊕g G₂).structure (H₁ ⊕g H₂).structure := by
  let _ := isEmpty_graph_relations_zero
  let _ := G₁.structure; let _ := G₂.structure; let _ := H₁.structure; let _ := H₂.structure
  exact (@EFDuplicatorWins.congr Language.graph k
    (DisjointSum V₁ V₂) (V₁ ⊕ V₂) (DisjointSum W₁ W₂) (W₁ ⊕ W₂)
    DisjointSum.instStructure (G₁ ⊕g G₂).structure
    DisjointSum.instStructure (H₁ ⊕g H₂).structure
    (simpleGraphDisjointSumIso G₁ G₂) (simpleGraphDisjointSumIso H₁ H₂)).mp
    (disjointSum_efDuplicatorWins (L := Language.graph) h₁ h₂)

/-- **SimpleGraph disjoint-sum composition for rank-`k` elementary equivalence**. -/
theorem simpleGraphSum_rankKElemEquiv {k : ℕ}
    {V₁ : Type w} {V₂ : Type w'} {W₁ : Type w''} {W₂ : Type w₃}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂)
    (h₁ : @RankKElemEquiv Language.graph k V₁ W₁ G₁.structure H₁.structure)
    (h₂ : @RankKElemEquiv Language.graph k V₂ W₂ G₂.structure H₂.structure) :
    @RankKElemEquiv Language.graph k (V₁ ⊕ V₂) (W₁ ⊕ W₂)
      (G₁ ⊕g G₂).structure (H₁ ⊕g H₂).structure := by
  let _ := finite_graph_relations
  let _ := G₁.structure; let _ := G₂.structure; let _ := H₁.structure; let _ := H₂.structure
  let _ := (G₁ ⊕g G₂).structure; let _ := (H₁ ⊕g H₂).structure
  exact ehrenfeuchtFraisse_iff_rankKElemEquiv.mp (simpleGraphSum_efDuplicatorWins G₁ G₂ H₁ H₂
    (ehrenfeuchtFraisse_iff_rankKElemEquiv.mpr h₁) (ehrenfeuchtFraisse_iff_rankKElemEquiv.mpr h₂))

/-! ### Cycle-graph EF equivalence and non-definability of graph connectivity -/

/-- Sufficient cycle circumference `(2 * k + 9) * 5 ^ k` guaranteeing that Duplicator wins the
`k`-round Ehrenfeucht–Fraïssé game between a single cycle and a disjoint union of cycles. -/
@[expose] def cycleEFThreshold (k : ℕ) : ℕ := (2 * k + 9) * 5 ^ k

/-- Definitional unfolding of `cycleEFThreshold`. -/
theorem cycleEFThreshold_def (k : ℕ) : cycleEFThreshold k = (2 * k + 9) * 5 ^ k := rfl

private def cycRad (i : ℕ) : ℕ := 5 ^ i

private def cycDist (N : ℕ) (x y : Fin N) : ℕ := min (x - y).1 (y - x).1

private lemma cycDist_self (N : ℕ) [NeZero N] (x : Fin N) : cycDist N x x = 0 := by
  simp [cycDist]

private lemma cycDist_comm (N : ℕ) (x y : Fin N) : cycDist N x y = cycDist N y x := by
  simp [cycDist, min_comm]

private lemma cycDist_eq_zero_iff {N : ℕ} {x y : Fin N} : cycDist N x y = 0 ↔ x = y := by
  have : NeZero N := ⟨x.pos.ne'⟩
  constructor
  · intro h
    unfold cycDist at h
    rcases le_total (x - y).1 (y - x).1 with hle | hle
    · rw [min_eq_left hle] at h
      exact sub_eq_zero.mp (Fin.ext h)
    · rw [min_eq_right hle] at h
      exact (sub_eq_zero.mp (Fin.ext h)).symm
  · rintro rfl; exact cycDist_self N x

private lemma cycDist_le_half {N : ℕ} [NeZero N] (x y : Fin N) : 2 * cycDist N x y ≤ N := by
  by_cases hxy : x = y
  · subst hxy; simp [cycDist]
  · have hne : x - y ≠ 0 := sub_ne_zero.mpr hxy
    have hval : (y - x).1 = N - (x - y).1 := by
      have : y - x = -(x - y) := by abel
      rw [this, Fin.val_neg]; simp [hne]
    have hlt : (x - y).1 < N := (x - y).2
    simp only [cycDist]; omega

private lemma cycDist_eq_one_iff {N : ℕ} (hN : 3 ≤ N) (x y : Fin N) :
    cycDist N x y = 1 ↔ (SimpleGraph.cycleGraph N).Adj x y := by
  have : NeZero N := ⟨by omega⟩
  rw [SimpleGraph.cycleGraph_adj']
  simp only [cycDist]
  have _h1 : 1 < N := by omega
  constructor
  · intro h
    rcases le_total (x - y).1 (y - x).1 with hle | hle
    · rw [min_eq_left hle] at h; exact Or.inl h
    · rw [min_eq_right hle] at h; exact Or.inr h
  · rintro (h | h)
    · have hne : x - y ≠ 0 := fun h0 ↦ by rw [h0] at h; simp at h
      have hneg : (y - x).1 = N - (x - y).1 := by
        rw [show y - x = -(x - y) by abel, Fin.val_neg]; simp [hne]
      omega
    · have hne : y - x ≠ 0 := fun h0 ↦ by rw [h0] at h; simp at h
      have hneg : (x - y).1 = N - (y - x).1 := by
        rw [show x - y = -(y - x) by abel, Fin.val_neg]; simp [hne]
      omega

private lemma cycDist_triangle {N : ℕ} [NeZero N] (x y z : Fin N) :
    cycDist N x z ≤ cycDist N x y + cycDist N y z := by
  have hadd : ∀ a b : Fin N, (a + b).1 ≤ a.1 + b.1 := fun a b ↦ by
    simpa [Fin.val_add] using Nat.mod_le (a.1 + b.1) N
  have hsub : ∀ a b : Fin N, min (a - b).1 (b - a).1 ≤ a.1 + b.1 := fun a b ↦ by
    by_cases hab : b.1 ≤ a.1
    · have : (a - b).1 = a.1 - b.1 := Fin.coe_sub_iff_le.mpr hab
      omega
    · have hba : a.1 ≤ b.1 := le_of_not_ge hab
      have : (b - a).1 = b.1 - a.1 := Fin.coe_sub_iff_le.mpr hba
      omega
  simp only [cycDist]
  by_cases h1 : (x - y).1 ≤ (y - x).1 <;> by_cases h2 : (y - z).1 ≤ (z - y).1
  · have hxz : (x - z).1 ≤ (x - y).1 + (y - z).1 := by
      simpa [sub_add_sub_cancel] using hadd (x - y) (y - z)
    omega
  · have := hsub (x - y) (z - y)
    have hxz1 : (x - y) - (z - y) = x - z := by abel
    have hxz2 : (z - y) - (x - y) = z - x := by abel
    rw [hxz1, hxz2] at this; omega
  · have := hsub (y - x) (y - z)
    have hxz1 : (y - x) - (y - z) = z - x := by abel
    have hxz2 : (y - z) - (y - x) = x - z := by abel
    rw [hxz1, hxz2] at this; rw [min_comm (z - x).1 (x - z).1] at this; omega
  · have hzx : (z - x).1 ≤ (z - y).1 + (y - x).1 := by
      simpa [sub_add_sub_cancel] using hadd (z - y) (y - x)
    omega

private def finInt {N : ℕ} [NeZero N] (δ : ℤ) : Fin N :=
  ⟨(δ % (N : ℤ)).toNat, by
    have hN : (0 : ℤ) < N := Int.natCast_pos.mpr (NeZero.pos N)
    have h1 : 0 ≤ δ % (N : ℤ) := Int.emod_nonneg δ hN.ne'
    have h2 : δ % (N : ℤ) < N := Int.emod_lt_of_pos δ hN
    omega⟩

private lemma finInt_ofNat {N : ℕ} [NeZero N] (n : ℕ) :
    finInt (N := N) (n : ℤ) = Fin.ofNat N n :=
  Fin.ext (by
    change ((n : ℤ) % (N : ℤ)).toNat = (Fin.ofNat N n).1
    rw [Fin.val_ofNat, ← Int.natCast_emod, Int.toNat_natCast])

private lemma finInt_add {N : ℕ} [NeZero N] (a b : ℤ) :
    finInt (N := N) (a + b) = finInt a + finInt b := by
  apply Fin.ext
  change ((a + b) % (N : ℤ)).toNat = ((a % (N : ℤ)).toNat + (b % (N : ℤ)).toNat) % N
  have hN : (0 : ℤ) < N := Int.natCast_pos.mpr (NeZero.pos N)
  have ha : ((a % (N : ℤ)).toNat : ℤ) = a % (N : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg a hN.ne')
  have hb : ((b % (N : ℤ)).toNat : ℤ) = b % (N : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg b hN.ne')
  calc ((a + b) % (N : ℤ)).toNat
      = ((a % (N : ℤ) + b % (N : ℤ)) % (N : ℤ)).toNat := by rw [Int.add_emod]
    _ = (((((a % (N : ℤ)).toNat + (b % (N : ℤ)).toNat : ℕ) : ℤ) % (N : ℤ))).toNat := by
        conv_lhs => rw [← ha, ← hb, ← Int.natCast_add]
    _ = ((a % (N : ℤ)).toNat + (b % (N : ℤ)).toNat) % N := by
        rw [← Int.natCast_emod, Int.toNat_natCast]

private lemma finInt_neg {N : ℕ} [NeZero N] (a : ℤ) : finInt (N := N) (-a) = -finInt a :=
  eq_neg_of_add_eq_zero_left (by
    rw [← finInt_add, neg_add_cancel]
    exact Fin.ext (by simp [finInt]))

private lemma finInt_sub {N : ℕ} [NeZero N] (a b : ℤ) :
    finInt (N := N) (a - b) = finInt a - finInt b := by
  rw [sub_eq_add_neg, finInt_add, finInt_neg, sub_eq_add_neg]

private def cycOffset (N : ℕ) (x y : Fin N) : ℤ :=
  if (y - x).1 ≤ (x - y).1 then ((y - x).1 : ℤ) else -((x - y).1 : ℤ)

private lemma cycOffset_natAbs {N : ℕ} (x y : Fin N) :
    (cycOffset N x y).natAbs = cycDist N x y := by
  unfold cycOffset cycDist; split_ifs <;> omega

private lemma cycOffset_add {N : ℕ} [NeZero N] (x y : Fin N) :
    x + finInt (cycOffset N x y) = y := by
  unfold cycOffset
  split_ifs
  · rw [finInt_ofNat, show Fin.ofNat N (y - x).1 = y - x from
      Fin.ext (by rw [Fin.val_ofNat, Nat.mod_eq_of_lt (y - x).2])]
    abel
  · rw [finInt_neg, finInt_ofNat, show Fin.ofNat N (x - y).1 = x - y from
      Fin.ext (by rw [Fin.val_ofNat, Nat.mod_eq_of_lt (x - y).2])]
    abel

private lemma cycOffset_add_finInt {N : ℕ} [NeZero N] (y : Fin N) {δ : ℤ}
    (hδ : 2 * δ.natAbs < N) : cycOffset N y (y + finInt δ) = δ := by
  unfold cycOffset
  rw [add_sub_cancel_left, show y - (y + finInt δ) = -finInt δ by abel]
  rcases le_or_gt 0 δ with hpos | hneg
  · obtain ⟨d, rfl⟩ := Int.eq_ofNat_of_zero_le hpos
    have hd : d < N := by omega
    rw [finInt_ofNat]
    have h1 : (Fin.ofNat N d).1 = d := by rw [Fin.val_ofNat, Nat.mod_eq_of_lt hd]
    by_cases hd0 : d = 0
    · subst hd0; simp
    · have hne : Fin.ofNat N d ≠ 0 :=
        fun h ↦ hd0 (by simpa [Nat.mod_eq_of_lt hd] using congrArg Fin.val h)
      have h2 : (-Fin.ofNat N d).1 = N - d := by
        rw [Fin.val_neg, ite_eq_right hne, h1]
      rw [h1, h2]
      split_ifs <;> omega
  · have hneg' : 0 < -δ := by omega
    obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le hneg'.le
    have hd0 : d ≠ 0 := by omega
    have hdN : d < N := by omega
    have hδeq : δ = -(d : ℤ) := by omega
    rw [hδeq, finInt_neg, finInt_ofNat, neg_neg]
    have h1 : (Fin.ofNat N d).1 = d := by rw [Fin.val_ofNat, Nat.mod_eq_of_lt hdN]
    have hne : Fin.ofNat N d ≠ 0 :=
      fun h ↦ hd0 (by simpa [Nat.mod_eq_of_lt hdN] using congrArg Fin.val h)
    have h2 : (-Fin.ofNat N d).1 = N - d := by
      rw [Fin.val_neg, ite_eq_right hne, h1]
    rw [h1, h2]
    split_ifs <;> omega

private lemma cycOffset_neg {N : ℕ} [NeZero N] {x y : Fin N} (h : 2 * cycDist N x y < N) :
    cycOffset N y x = -cycOffset N x y := by
  by_cases hxy : x = y
  · subst hxy; simp [cycOffset]
  · have hne : x - y ≠ 0 := sub_ne_zero.mpr hxy
    have hval : (y - x).1 = N - (x - y).1 := by
      rw [show y - x = -(x - y) by abel, Fin.val_neg]; simp [hne]
    simp only [cycDist] at h
    unfold cycOffset; split_ifs <;> omega

private lemma cycOffset_triangle {N : ℕ} [NeZero N] {x u v : Fin N} {R : ℕ}
    (hu : cycDist N x u ≤ R) (hv : cycDist N x v ≤ R) (hN : 4 * R < N) :
    cycOffset N u v = cycOffset N x v - cycOffset N x u ∧
      cycDist N u v = (cycOffset N x v - cycOffset N x u).natAbs := by
  let a := cycOffset N x u; let b := cycOffset N x v
  have ha : a.natAbs ≤ R := by simpa [a, cycOffset_natAbs] using hu
  have hb : b.natAbs ≤ R := by simpa [b, cycOffset_natAbs] using hv
  have hba : 2 * (b - a).natAbs < N := by omega
  have huv : u + finInt (b - a) = v := by
    calc u + finInt (b - a)
        = (x + finInt a) + (finInt b - finInt a) := by rw [cycOffset_add, finInt_sub]
      _ = x + finInt b := by abel
      _ = v := cycOffset_add x v
  have h1 : cycOffset N u v = b - a := by
    rw [← huv]; exact cycOffset_add_finInt u hba
  refine ⟨h1, ?_⟩
  rw [← cycOffset_natAbs, h1]

private def cycUnionGraph (ι : Type) (N : ℕ) : SimpleGraph (ι × Fin N) where
  Adj x y := x.1 = y.1 ∧ (SimpleGraph.cycleGraph N).Adj x.2 y.2
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ (SimpleGraph.cycleGraph N).loopless.irrefl _ h.2⟩

private def cycCond (k : ℕ) (ι₁ ι₂ : Type) (N₁ N₂ : ℕ)
    [Language.graph.Structure (ι₁ × Fin N₁)] [Language.graph.Structure (ι₂ × Fin N₂)]
    (i : Fin (k + 1)) (f : FinitePartialIso Language.graph (ι₁ × Fin N₁) (ι₂ × Fin N₂)) :
    Prop :=
  f.dom_finite.toFinset.card ≤ k - i.1 ∧
    ∀ u v : f.dom,
      ((u.1.1 = v.1.1 ∧ cycDist N₁ u.1.2 v.1.2 ≤ cycRad i.1) →
        (f.toEquiv u).1.1 = (f.toEquiv v).1.1 ∧
          cycDist N₂ (f.toEquiv u).1.2 (f.toEquiv v).1.2 = cycDist N₁ u.1.2 v.1.2) ∧
      (((f.toEquiv u).1.1 = (f.toEquiv v).1.1 ∧
          cycDist N₂ (f.toEquiv u).1.2 (f.toEquiv v).1.2 ≤ cycRad i.1) →
        u.1.1 = v.1.1 ∧ cycDist N₁ u.1.2 v.1.2 = cycDist N₂ (f.toEquiv u).1.2 (f.toEquiv v).1.2)

private lemma cycCond_mono {k : ℕ} {ι₁ ι₂ : Type} {N₁ N₂ : ℕ}
    [Language.graph.Structure (ι₁ × Fin N₁)] [Language.graph.Structure (ι₂ × Fin N₂)]
    {i j : Fin (k + 1)} (hij : i ≤ j)
    {f : FinitePartialIso Language.graph (ι₁ × Fin N₁) (ι₂ × Fin N₂)}
    (hf : cycCond k ι₁ ι₂ N₁ N₂ j f) : cycCond k ι₁ ι₂ N₁ N₂ i f := by
  have hrad : cycRad i.1 ≤ cycRad j.1 := Nat.pow_le_pow_right (by decide) hij
  refine ⟨le_trans hf.1 (Nat.sub_le_sub_left hij k), fun u v ↦ ⟨fun ⟨hc, hd⟩ ↦
    (hf.2 u v).1 ⟨hc, hd.trans hrad⟩, fun ⟨hc, hd⟩ ↦ (hf.2 u v).2 ⟨hc, hd.trans hrad⟩⟩⟩

private lemma cycCond_symm {k : ℕ} {ι₁ ι₂ : Type} {N₁ N₂ : ℕ}
    [Language.graph.Structure (ι₁ × Fin N₁)] [Language.graph.Structure (ι₂ × Fin N₂)]
    {i : Fin (k + 1)}
    {f : FinitePartialIso Language.graph (ι₁ × Fin N₁) (ι₂ × Fin N₂)}
    (hf : cycCond k ι₁ ι₂ N₁ N₂ i f) : cycCond k ι₂ ι₁ N₂ N₁ i f.symm := by
  classical
  have hcard : f.symm.dom_finite.toFinset.card = f.dom_finite.toFinset.card := by
    have hbij : f.dom_finite.toFinset.card = f.cod_finite.toFinset.card :=
      Finset.card_bij
        (fun x hx ↦ (f.toEquiv ⟨x, (f.dom_finite.mem_toFinset).mp hx⟩ : ι₂ × Fin N₂))
        (fun x hx ↦ f.cod_finite.mem_toFinset.mpr
          (f.toEquiv ⟨x, f.dom_finite.mem_toFinset.mp hx⟩).2)
        (fun x₁ hx₁ x₂ hx₂ h ↦ congrArg Subtype.val
          (f.toEquiv.injective (Subtype.ext h)))
        (fun y hy ↦ ⟨(f.toEquiv.symm ⟨y, f.cod_finite.mem_toFinset.mp hy⟩).1,
          f.dom_finite.mem_toFinset.mpr (f.toEquiv.symm ⟨y, _⟩).2,
          congrArg Subtype.val (f.toEquiv.apply_symm_apply _)⟩)
    rw [hbij]
    congr 1; ext y
    simp only [Set.Finite.mem_toFinset, FinitePartialIso.symm_dom]
  refine ⟨hcard ▸ hf.1, fun u v ↦ ?_⟩
  let u' : f.dom := f.toEquiv.symm ⟨u.1, f.symm_dom ▸ u.2⟩
  let v' : f.dom := f.toEquiv.symm ⟨v.1, f.symm_dom ▸ v.2⟩
  have hu1 : (f.symm.toEquiv u : ι₁ × Fin N₁) = u'.1 := by
    simp [u']
  have hv1 : (f.symm.toEquiv v : ι₁ × Fin N₁) = v'.1 := by
    simp [v']
  have hu2 : (f.toEquiv u' : ι₂ × Fin N₂) = u.1 :=
    congrArg Subtype.val (f.toEquiv.apply_symm_apply _)
  have hv2 : (f.toEquiv v' : ι₂ × Fin N₂) = v.1 :=
    congrArg Subtype.val (f.toEquiv.apply_symm_apply _)
  have h := hf.2 u' v'
  rw [hu2, hv2] at h
  rw [hu1, hv1]
  exact ⟨h.2, h.1⟩

private noncomputable def extendGraphIso {V₁ V₂ : Type*}
    [S₁ : Language.graph.Structure V₁] [S₂ : Language.graph.Structure V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (hS₁ : S₁ = G₁.structure) (hS₂ : S₂ = G₂.structure)
    (f : FinitePartialIso Language.graph V₁ V₂)
    {x : V₁} {y : V₂} (hx : x ∉ f.dom) (hy : y ∉ f.cod)
    (hadj : ∀ u : f.dom, G₁.Adj u.1 x ↔ G₂.Adj (f.toEquiv u).1 y) :
    FinitePartialIso Language.graph V₁ V₂ := by
  classical
  exact (
  let e : ↥(insert x f.dom) ≃ ↥(insert y f.cod) :=
    { toFun := fun u ↦ if hu : (u : V₁) ∈ f.dom then
          ⟨f.toEquiv ⟨u, hu⟩, Set.mem_insert_of_mem y (f.toEquiv ⟨u, hu⟩).2⟩
        else ⟨y, Set.mem_insert y f.cod⟩
      invFun := fun v ↦ if hv : (v : V₂) ∈ f.cod then
          ⟨f.toEquiv.symm ⟨v, hv⟩, Set.mem_insert_of_mem x (f.toEquiv.symm ⟨v, hv⟩).2⟩
        else ⟨x, Set.mem_insert x f.dom⟩
      left_inv := fun u ↦ by
        by_cases hu : (u : V₁) ∈ f.dom
        · dsimp only
          rw [dite_eq_left hu, dite_eq_left (f.toEquiv ⟨u, hu⟩).2]
          apply Subtype.ext; dsimp only
          have h1 := congrArg Subtype.val (f.toEquiv.symm_apply_apply ⟨u.1, hu⟩)
          simpa only [Subtype.eta] using h1
        · have hux : (u : V₁) = x := (Set.mem_insert_iff.mp u.2).resolve_right hu
          dsimp only
          rw [dite_eq_right hu, dite_eq_right hy]
          exact Subtype.ext hux.symm
      right_inv := fun v ↦ by
        by_cases hv : (v : V₂) ∈ f.cod
        · dsimp only
          rw [dite_eq_left hv, dite_eq_left (f.toEquiv.symm ⟨v, hv⟩).2]
          apply Subtype.ext; dsimp only
          have h1 := congrArg Subtype.val (f.toEquiv.apply_symm_apply ⟨v.1, hv⟩)
          simpa only [Subtype.eta] using h1
        · have hvy : (v : V₂) = y := (Set.mem_insert_iff.mp v.2).resolve_right hv
          dsimp only
          rw [dite_eq_right hv, dite_eq_right hx]
          exact Subtype.ext hvy.symm }
  { dom := insert x f.dom, cod := insert y f.cod, dom_finite := f.dom_finite.insert x
    toEquiv := e
    map_term_eq {n} a t₁ t₂ := by
      obtain ⟨i, rfl⟩ := relTerm_var_eq (L := Language.graph) t₁
      obtain ⟨j, rfl⟩ := relTerm_var_eq (L := Language.graph) t₂
      simp only [Term.realize_var]
      exact ⟨fun h ↦ congrArg Subtype.val (congrArg e (Subtype.ext h)),
        fun h ↦ congrArg Subtype.val (e.injective (Subtype.ext h))⟩
    map_rel {n l} R a ts := by
      cases l with | zero => cases R | succ _ =>
        cases R
        obtain ⟨i₀, hi₀⟩ := relTerm_var_eq (L := Language.graph) (ts 0)
        obtain ⟨i₁, hi₁⟩ := relTerm_var_eq (L := Language.graph) (ts 1)
        have hts : ts = ![Term.var i₀, Term.var i₁] := by ext k; fin_cases k <;> assumption
        subst hts
        change Structure.RelMap (L := Language.graph) Language.adj
            (fun i ↦ (Term.realize (fun j ↦ (a j : V₁)) (![Term.var i₀, Term.var i₁] i))) ↔
          Structure.RelMap (L := Language.graph) Language.adj
            (fun i ↦ (Term.realize (fun j ↦ (e (a j) : V₂)) (![Term.var i₀, Term.var i₁] i)))
        have hmap := fun (x₀ x₁ : V₁) ↦
          congrFun (congrArg (fun S : Language.graph.Structure V₁ ↦ S.RelMap Language.adj) hS₁)
            ![x₀, x₁]
        have hmap₂ := fun (y₀ y₁ : V₂) ↦
          congrFun (congrArg (fun S : Language.graph.Structure V₂ ↦ S.RelMap Language.adj) hS₂)
            ![y₀, y₁]
        let u := a i₀; let v := a i₁
        have hL : (fun i : Fin 2 ↦ Term.realize (fun j ↦ (a j : V₁))
            (![(Term.var i₀ : Language.graph.Term _), Term.var i₁] i)) = ![u.1, v.1] := by
          ext i; fin_cases i <;> rfl
        have hR : (fun i : Fin 2 ↦ Term.realize (fun j ↦ (e (a j) : V₂))
            (![(Term.var i₀ : Language.graph.Term _), Term.var i₁] i)) =
            ![(e u : V₂), (e v : V₂)] := by
          ext i; fin_cases i <;> rfl
        rw [hL, hR]
        change (S₁.RelMap Language.adj ![u.1, v.1] : Prop) ↔
          (S₂.RelMap Language.adj ![(e u : V₂), (e v : V₂)] : Prop)
        rw [hmap u.1 v.1, hmap₂ (e u : V₂) (e v : V₂)]
        change G₁.Adj u.1 v.1 ↔ G₂.Adj (e u : V₂) (e v : V₂)
        by_cases hu : (u : V₁) ∈ f.dom <;> by_cases hv : (v : V₁) ∈ f.dom
        · dsimp only [e, Equiv.coe_fn_mk]
          rw [dite_eq_left hu, dite_eq_left hv]
          have hm := f.map_rel Language.adj ![⟨u.1, hu⟩, ⟨v.1, hv⟩] ![.var 0, .var 1]
          have hLu : (fun i : Fin 2 ↦ Term.realize (fun j ↦
              ((![(⟨u.1, hu⟩ : f.dom), ⟨v.1, hv⟩] j) : V₁))
              (![(Term.var 0 : Language.graph.Term (Fin 2)), Term.var 1] i)) = ![u.1, v.1] := by
            ext i; fin_cases i <;> rfl
          have hRu : (fun i : Fin 2 ↦ Term.realize (fun j ↦
              ((f.toEquiv (![(⟨u.1, hu⟩ : f.dom), ⟨v.1, hv⟩] j)) : V₂))
              (![(Term.var 0 : Language.graph.Term (Fin 2)), Term.var 1] i)) =
              ![(f.toEquiv ⟨u.1, hu⟩ : V₂), (f.toEquiv ⟨v.1, hv⟩ : V₂)] := by
            ext i; fin_cases i <;> rfl
          change (S₁.RelMap Language.adj _ : Prop) ↔ (S₂.RelMap Language.adj _ : Prop) at hm
          rw [hLu, hRu, hmap, hmap₂] at hm
          exact hm
        · have hvx : (v : V₁) = x := (Set.mem_insert_iff.mp v.2).resolve_right hv
          dsimp only [e, Equiv.coe_fn_mk]
          rw [dite_eq_left hu, dite_eq_right hv]
          dsimp only; rw [hvx]
          exact hadj ⟨u.1, hu⟩
        · have hux : (u : V₁) = x := (Set.mem_insert_iff.mp u.2).resolve_right hu
          dsimp only [e, Equiv.coe_fn_mk]
          rw [dite_eq_right hu, dite_eq_left hv]
          dsimp only; rw [hux]
          rw [G₁.adj_comm, G₂.adj_comm]; exact hadj ⟨v.1, hv⟩
        · have hux : (u : V₁) = x := (Set.mem_insert_iff.mp u.2).resolve_right hu
          have hvx : (v : V₁) = x := (Set.mem_insert_iff.mp v.2).resolve_right hv
          dsimp only [e, Equiv.coe_fn_mk]
          rw [dite_eq_right hu, dite_eq_right hv]
          dsimp only; rw [hux, hvx]
          exact ⟨fun h ↦ absurd h (G₁.loopless.irrefl x),
            fun h ↦ absurd h (G₂.loopless.irrefl y)⟩ })

private lemma extendGraphIso_apply_mem {V₁ V₂ : Type*}
    [S₁ : Language.graph.Structure V₁] [S₂ : Language.graph.Structure V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (hS₁ : S₁ = G₁.structure) (hS₂ : S₂ = G₂.structure)
    (f : FinitePartialIso Language.graph V₁ V₂)
    {x : V₁} {y : V₂} (hx : x ∉ f.dom) (hy : y ∉ f.cod)
    (hadj : ∀ u : f.dom, G₁.Adj u.1 x ↔ G₂.Adj (f.toEquiv u).1 y) (u : f.dom) :
    ((extendGraphIso G₁ G₂ hS₁ hS₂ f hx hy hadj).toEquiv
      ⟨u.1, Set.mem_insert_of_mem x u.2⟩ : V₂) = (f.toEquiv u : V₂) := by
  classical
  change ((dite ((u : V₁) ∈ f.dom)
    (fun hu ↦ ⟨f.toEquiv ⟨u, hu⟩, Set.mem_insert_of_mem y (f.toEquiv ⟨u, hu⟩).2⟩)
    (fun _ ↦ ⟨y, Set.mem_insert y f.cod⟩) : ↥(insert y f.cod)) : V₂) = (f.toEquiv u : V₂)
  rw [dite_eq_left u.2]

private lemma extendGraphIso_apply_self {V₁ V₂ : Type*}
    [S₁ : Language.graph.Structure V₁] [S₂ : Language.graph.Structure V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (hS₁ : S₁ = G₁.structure) (hS₂ : S₂ = G₂.structure)
    (f : FinitePartialIso Language.graph V₁ V₂)
    {x : V₁} {y : V₂} (hx : x ∉ f.dom) (hy : y ∉ f.cod)
    (hadj : ∀ u : f.dom, G₁.Adj u.1 x ↔ G₂.Adj (f.toEquiv u).1 y) :
    ((extendGraphIso G₁ G₂ hS₁ hS₂ f hx hy hadj).toEquiv
      ⟨x, Set.mem_insert x f.dom⟩ : V₂) = y := by
  classical
  change ((dite (x ∈ f.dom)
    (fun hu ↦ ⟨f.toEquiv ⟨x, hu⟩, Set.mem_insert_of_mem y (f.toEquiv ⟨x, hu⟩).2⟩)
    (fun _ ↦ ⟨y, Set.mem_insert y f.cod⟩) : ↥(insert y f.cod)) : V₂) = y
  rw [dite_eq_right hx]

private lemma extendGraphIso_le {V₁ V₂ : Type*}
    [S₁ : Language.graph.Structure V₁] [S₂ : Language.graph.Structure V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (hS₁ : S₁ = G₁.structure) (hS₂ : S₂ = G₂.structure)
    (f : FinitePartialIso Language.graph V₁ V₂)
    {x : V₁} {y : V₂} (hx : x ∉ f.dom) (hy : y ∉ f.cod)
    (hadj : ∀ u : f.dom, G₁.Adj u.1 x ↔ G₂.Adj (f.toEquiv u).1 y) :
    f ≤ extendGraphIso G₁ G₂ hS₁ hS₂ f hx hy hadj := by
  refine ⟨Set.subset_insert x f.dom, fun u ↦ ?_⟩
  exact (extendGraphIso_apply_mem G₁ G₂ hS₁ hS₂ f hx hy hadj u).symm

private lemma cycBall_card_le (N R : ℕ) [NeZero N] (c : Fin N) :
    (Finset.univ.filter (fun z : Fin N ↦ cycDist N c z ≤ R)).card ≤ 2 * R + 1 := by
  have hsub : Finset.univ.filter (fun z : Fin N ↦ cycDist N c z ≤ R) ⊆
      Finset.univ.image (fun j : Fin (2 * R + 1) ↦ c + finInt ((j.1 : ℤ) - (R : ℤ))) := by
    intro z hz
    have hzd := (Finset.mem_filter.mp hz).2
    have ha : (cycOffset N c z).natAbs ≤ R := by rwa [cycOffset_natAbs]
    let j : Fin (2 * R + 1) := ⟨(cycOffset N c z + (R : ℤ)).toNat, by omega⟩
    refine Finset.mem_image.mpr ⟨j, Finset.mem_univ j, ?_⟩
    have hj : ((j.1 : ℤ) - (R : ℤ)) = cycOffset N c z := by simp [j]; omega
    rw [hj, cycOffset_add]
  exact (Finset.card_le_card hsub).trans
    (Finset.card_image_le.trans (by simp [Fintype.card_fin]))

private lemma int_mul_eq_zero_of_sq {c₁ c₂ d₂ sgn : ℤ}
    (hsgn : sgn = 1 ∨ sgn = -1) (h1 : d₂ ^ 2 = c₂ ^ 2)
    (h2 : (d₂ - sgn * c₁) ^ 2 = (c₂ - c₁) ^ 2) : (d₂ - sgn * c₂) * c₁ = 0 := by
  rcases hsgn with rfl | rfl
  · have : 2 * ((d₂ - 1 * c₂) * c₁) =
        (d₂ ^ 2 - c₂ ^ 2) + ((c₂ - c₁) ^ 2 - (d₂ - 1 * c₁) ^ 2) := by ring
    linarith
  · have : 2 * ((d₂ - (-1) * c₂) * c₁) =
        (c₂ ^ 2 - d₂ ^ 2) + ((d₂ - (-1) * c₁) ^ 2 - (c₂ - c₁) ^ 2) := by ring
    linarith

private lemma cycCond_forth {k : ℕ} {ι₁ ι₂ : Type} [Nonempty ι₂] {N₁ N₂ : ℕ}
    [S₁ : Language.graph.Structure (ι₁ × Fin N₁)] [S₂ : Language.graph.Structure (ι₂ × Fin N₂)]
    (hS₁ : S₁ = (cycUnionGraph ι₁ N₁).structure) (hS₂ : S₂ = (cycUnionGraph ι₂ N₂).structure)
    (hN₁ : cycleEFThreshold k ≤ N₁) (hN₂ : cycleEFThreshold k ≤ N₂)
    (i : Fin k)
    {f : FinitePartialIso Language.graph (ι₁ × Fin N₁) (ι₂ × Fin N₂)}
    (hf : cycCond k ι₁ ι₂ N₁ N₂ i.succ f) (x : ι₁ × Fin N₁) :
    ∃ g, cycCond k ι₁ ι₂ N₁ N₂ i.castSucc g ∧ f ≤ g ∧ x ∈ g.dom := by
  classical
  have h5k_pos : 1 ≤ 5 ^ k := Nat.one_le_pow k 5 (by decide)
  have hN1_9 : 9 ≤ N₁ :=
    (Nat.mul_le_mul (by omega : 9 ≤ 2 * k + 9) h5k_pos).trans
      (by simpa [cycleEFThreshold] using hN₁)
  have hN2_9 : 9 ≤ N₂ :=
    (Nat.mul_le_mul (by omega : 9 ≤ 2 * k + 9) h5k_pos).trans
      (by simpa [cycleEFThreshold] using hN₂)
  have : NeZero N₁ := ⟨by omega⟩
  have : NeZero N₂ := ⟨by omega⟩
  have h5k : 5 ^ i.1 ≤ 5 ^ k := Nat.pow_le_pow_right (by decide) (Nat.le_of_lt i.2)
  have _h5s : 5 ^ (i.1 + 1) ≤ 5 ^ k := Nat.pow_le_pow_right (by decide) i.2
  have hR1 : 8 * cycRad i.1 < N₁ := by
    unfold cycRad cycleEFThreshold at *
    calc 8 * 5 ^ i.1 < 9 * 5 ^ i.1 := by have : 0 < 5 ^ i.1 := pow_pos (by decide) i.1; omega
      _ ≤ (2 * k + 9) * 5 ^ k := Nat.mul_le_mul (by omega) h5k
      _ ≤ N₁ := hN₁
  have hR2 : 8 * cycRad i.1 < N₂ := by
    unfold cycRad cycleEFThreshold at *
    calc 8 * 5 ^ i.1 < 9 * 5 ^ i.1 := by have : 0 < 5 ^ i.1 := pow_pos (by decide) i.1; omega
      _ ≤ (2 * k + 9) * 5 ^ k := Nat.mul_le_mul (by omega) h5k
      _ ≤ N₂ := hN₂
  have hR1s : 4 * cycRad i.1 < cycRad i.succ.1 := by
    simp only [cycRad, Fin.val_succ, pow_succ]; have := Nat.one_le_pow i.1 5 (by decide); omega
  by_cases hx : x ∈ f.dom
  · exact ⟨f, cycCond_mono (Fin.castSucc_le_succ i) hf, le_rfl, hx⟩
  · have hcard_succ : f.dom_finite.toFinset.card + 1 ≤ k - i.1 := by
      have := hf.1; simp only [Fin.val_succ] at this; omega
    have choose_ext (y : ι₂ × Fin N₂) (hy : y ∉ f.cod)
        (hagree : ∀ u : f.dom,
          ((x.1 = u.1.1 ∧ cycDist N₁ x.2 u.1.2 ≤ cycRad i.1) →
            y.1 = (f.toEquiv u).1.1 ∧ cycDist N₂ y.2 (f.toEquiv u).1.2 = cycDist N₁ x.2 u.1.2) ∧
          ((y.1 = (f.toEquiv u).1.1 ∧ cycDist N₂ y.2 (f.toEquiv u).1.2 ≤ cycRad i.1) →
            x.1 = u.1.1 ∧ cycDist N₁ x.2 u.1.2 = cycDist N₂ y.2 (f.toEquiv u).1.2)) :
        ∃ g, cycCond k ι₁ ι₂ N₁ N₂ i.castSucc g ∧ f ≤ g ∧ x ∈ g.dom := by
      have hadj : ∀ u : f.dom, (cycUnionGraph ι₁ N₁).Adj u.1 x ↔
          (cycUnionGraph ι₂ N₂).Adj (f.toEquiv u).1 y := fun u ↦ by
        simp only [cycUnionGraph]
        have hN1_3 : 3 ≤ N₁ := by omega
        have hN2_3 : 3 ≤ N₂ := by omega
        rw [← cycDist_eq_one_iff hN1_3, ← cycDist_eq_one_iff hN2_3,
          cycDist_comm N₁ u.1.2 x.2, cycDist_comm N₂ (f.toEquiv u).1.2 y.2]
        have hrad1 : 1 ≤ cycRad i.1 := Nat.one_le_pow i.1 5 (by decide)
        constructor
        · rintro ⟨hc, hd⟩
          have ha := (hagree u).1 ⟨hc.symm, hd.symm ▸ hrad1⟩
          exact ⟨ha.1.symm, ha.2.symm ▸ hd⟩
        · rintro ⟨hc, hd⟩
          have hb := (hagree u).2 ⟨hc.symm, hd.symm ▸ hrad1⟩
          exact ⟨hb.1.symm, hb.2.symm ▸ hd⟩
      let g := extendGraphIso (cycUnionGraph ι₁ N₁) (cycUnionGraph ι₂ N₂) hS₁ hS₂ f hx hy hadj
      have hfg := extendGraphIso_le (cycUnionGraph ι₁ N₁) (cycUnionGraph ι₂ N₂) hS₁ hS₂ f hx hy hadj
      refine ⟨g, ⟨?_, fun u v ↦ ?_⟩, hfg, Set.mem_insert x f.dom⟩
      · have hsub : g.dom_finite.toFinset ⊆ insert x f.dom_finite.toFinset := fun z hz ↦ by
          simp only [Set.Finite.mem_toFinset, Finset.mem_insert] at hz ⊢
          exact hz
        exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans hcard_succ)
      · have hgx : (g.toEquiv ⟨x, Set.mem_insert x f.dom⟩ : ι₂ × Fin N₂) = y :=
          extendGraphIso_apply_self _ _ hS₁ hS₂ f hx hy hadj
        have hgu : ∀ (z : g.dom) (hz : z.1 ∈ f.dom),
            (g.toEquiv z : ι₂ × Fin N₂) = (f.toEquiv ⟨z.1, hz⟩ : ι₂ × Fin N₂) := fun z hz ↦ by
          change (g.toEquiv ⟨z.1, Set.mem_insert_of_mem x hz⟩ : ι₂ × Fin N₂) = _
          exact extendGraphIso_apply_mem _ _ hS₁ hS₂ f hx hy hadj ⟨z.1, hz⟩
        by_cases hu : u.1 ∈ f.dom <;> by_cases hv : v.1 ∈ f.dom
        · rw [hgu u hu, hgu v hv]
          exact (cycCond_mono (Fin.castSucc_le_succ i) hf).2 ⟨u.1, hu⟩ ⟨v.1, hv⟩
        · have hvx : v.1 = x := (Set.mem_insert_iff.mp v.2).resolve_right hv
          have hv' : g.toEquiv v = g.toEquiv ⟨x, Set.mem_insert x f.dom⟩ := by
            congr 1; exact Subtype.ext hvx
          rw [hgu u hu, hv', hgx, hvx]
          have ha := hagree ⟨u.1, hu⟩
          rw [eq_comm (a := u.1.1), eq_comm (a := (f.toEquiv ⟨u.1, hu⟩).1.1),
            cycDist_comm N₁ u.1.2 x.2, cycDist_comm N₂ _ y.2]
          exact ha
        · have hux : u.1 = x := (Set.mem_insert_iff.mp u.2).resolve_right hu
          have hu' : g.toEquiv u = g.toEquiv ⟨x, Set.mem_insert x f.dom⟩ := by
            congr 1; exact Subtype.ext hux
          rw [hgu v hv, hu', hgx, hux]
          exact hagree ⟨v.1, hv⟩
        · have hux : u.1 = x := (Set.mem_insert_iff.mp u.2).resolve_right hu
          have hvx : v.1 = x := (Set.mem_insert_iff.mp v.2).resolve_right hv
          have huv' : u = v := Subtype.ext (hux.trans hvx.symm)
          subst huv'; simp [cycDist_self]
    by_cases hnear : ∃ u : f.dom, u.1.1 = x.1 ∧ cycDist N₁ x.2 u.1.2 ≤ cycRad i.1
    · obtain ⟨u₀, hu₀c, hu₀d⟩ := hnear
      let B : Set f.dom := { v | v.1.1 = u₀.1.1 ∧ cycDist N₁ u₀.1.2 v.1.2 ≤ 2 * cycRad i.1 }
      have hB_img : ∀ v ∈ B, (f.toEquiv v).1.1 = (f.toEquiv u₀).1.1 ∧
          cycDist N₂ (f.toEquiv u₀).1.2 (f.toEquiv v).1.2 = cycDist N₁ u₀.1.2 v.1.2 :=
        fun v ⟨hvc, hvd⟩ ↦
          let h := (hf.2 u₀ v).1 ⟨hvc.symm, hvd.trans (by omega)⟩
          ⟨h.1.symm, h.2⟩
      let sgn : ℤ :=
        if h : ∃ u₁ ∈ B, u₁ ≠ u₀ then
          if cycOffset N₂ (f.toEquiv u₀).1.2 (f.toEquiv h.choose).1.2 =
              cycOffset N₁ u₀.1.2 h.choose.1.2 then 1 else -1
        else 1
      have hsgn : sgn = 1 ∨ sgn = -1 := by
        dsimp only [sgn]; split_ifs <;> simp
      have hB_off : ∀ v ∈ B, cycOffset N₂ (f.toEquiv u₀).1.2 (f.toEquiv v).1.2 =
          sgn * cycOffset N₁ u₀.1.2 v.1.2 := by
        intro v hv
        by_cases hvu : v = u₀
        · subst hvu; simp [cycOffset]
        · have hex : ∃ u₁ ∈ B, u₁ ≠ u₀ := ⟨v, hv, hvu⟩
          let u₁ := hex.choose
          have hu₁B : u₁ ∈ B := hex.choose_spec.1
          have hu₁ne : u₁ ≠ u₀ := hex.choose_spec.2
          have hu₁_img := hB_img u₁ hu₁B
          have hv_img := hB_img v hv
          have hu₁v_d1 : cycDist N₁ u₁.1.2 v.1.2 ≤ 4 * cycRad i.1 := by
            have := cycDist_triangle u₁.1.2 u₀.1.2 v.1.2
            rw [cycDist_comm N₁ u₁.1.2 u₀.1.2] at this
            linarith [hu₁B.2, hv.2]
          have hu₁v_img := (hf.2 u₁ v).1 ⟨hu₁B.1.trans hv.1.symm, hu₁v_d1.trans hR1s.le⟩
          have htri1 := cycOffset_triangle hu₁B.2 hv.2 (by omega)
          have htri2 := cycOffset_triangle (hu₁_img.2 ▸ hu₁B.2) (hv_img.2 ▸ hv.2) (by omega)
          let c₁ := cycOffset N₁ u₀.1.2 u₁.1.2
          let d₁ := cycOffset N₂ (f.toEquiv u₀).1.2 (f.toEquiv u₁).1.2
          let c₂ := cycOffset N₁ u₀.1.2 v.1.2
          let d₂ := cycOffset N₂ (f.toEquiv u₀).1.2 (f.toEquiv v).1.2
          have hc₁0 : c₁ ≠ 0 := fun h0 ↦ hu₁ne (Subtype.ext (Prod.ext hu₁B.1
            (cycDist_eq_zero_iff.mp (by rw [← cycOffset_natAbs]; simp [c₁, h0])).symm))
          have _hc₂0 : c₂ ≠ 0 := fun h0 ↦ hvu (Subtype.ext (Prod.ext hv.1
            (cycDist_eq_zero_iff.mp (by rw [← cycOffset_natAbs]; simp [c₂, h0])).symm))
          have hd₁_eq : d₁ = sgn * c₁ := by
            have habs : d₁.natAbs = c₁.natAbs := by
              simpa [d₁, c₁, cycOffset_natAbs] using hu₁_img.2
            have hcas : d₁ = c₁ ∨ d₁ = -c₁ := by omega
            dsimp only [sgn]; rw [dite_eq_left hex]
            split_ifs with hif
            · simpa [d₁, c₁, u₁] using hif
            · have : d₁ ≠ c₁ := hif
              rcases hcas with heq | heq
              · exact absurd heq this
              · simp [heq]
          have hd₂_abs : d₂.natAbs = c₂.natAbs := by
            simpa [d₂, c₂, cycOffset_natAbs] using hv_img.2
          have hsq1 : d₂ ^ 2 = c₂ ^ 2 := by
            rcases (show d₂ = c₂ ∨ d₂ = -c₂ by omega) with h | h <;> simp [h]
          have hsq2 : (d₂ - d₁) ^ 2 = (c₂ - c₁) ^ 2 := by
            have hdiff : (d₂ - d₁).natAbs = (c₂ - c₁).natAbs := by
              rw [← htri2.2, ← htri1.2]; exact hu₁v_img.2
            rcases (show d₂ - d₁ = c₂ - c₁ ∨ d₂ - d₁ = -(c₂ - c₁) by omega) with h | h
            · rw [h]
            · rw [h, neg_sq]
          have hmul : (d₂ - sgn * c₂) * c₁ = 0 := by
            rw [hd₁_eq] at hsq2
            exact int_mul_eq_zero_of_sq hsgn hsq1 hsq2
          rcases mul_eq_zero.mp hmul with h | h
          · exact sub_eq_zero.mp h
          · exact absurd h hc₁0
      let dx : ℤ := cycOffset N₁ u₀.1.2 x.2
      have hdx : dx.natAbs ≤ cycRad i.1 := by
        simpa [dx, cycOffset_natAbs, cycDist_comm] using hu₀d
      have hdx2 : 2 * (sgn * dx).natAbs < N₂ := by
        have : (sgn * dx).natAbs = dx.natAbs := by
          rcases hsgn with h | h <;> simp [h]
        omega
      let y : ι₂ × Fin N₂ := ((f.toEquiv u₀).1.1, (f.toEquiv u₀).1.2 + finInt (sgn * dx))
      have hy_off : cycOffset N₂ (f.toEquiv u₀).1.2 y.2 = sgn * dx :=
        cycOffset_add_finInt _ hdx2
      have hy_dist : cycDist N₂ (f.toEquiv u₀).1.2 y.2 = dx.natAbs := by
        rw [← cycOffset_natAbs, hy_off]
        rcases hsgn with h | h <;> simp [h]
      have hagree : ∀ u : f.dom,
          ((x.1 = u.1.1 ∧ cycDist N₁ x.2 u.1.2 ≤ cycRad i.1) →
            y.1 = (f.toEquiv u).1.1 ∧ cycDist N₂ y.2 (f.toEquiv u).1.2 = cycDist N₁ x.2 u.1.2) ∧
          ((y.1 = (f.toEquiv u).1.1 ∧ cycDist N₂ y.2 (f.toEquiv u).1.2 ≤ cycRad i.1) →
            x.1 = u.1.1 ∧ cycDist N₁ x.2 u.1.2 = cycDist N₂ y.2 (f.toEquiv u).1.2) := by
        intro u
        have hB_calc : ∀ _huB : u ∈ B, y.1 = (f.toEquiv u).1.1 ∧
            cycDist N₂ y.2 (f.toEquiv u).1.2 = cycDist N₁ x.2 u.1.2 := fun huB ↦ by
          have hu_img := hB_img u huB
          refine ⟨hu_img.1.symm, ?_⟩
          have htri1 := cycOffset_triangle
            (show cycDist N₁ u₀.1.2 x.2 ≤ 2 * cycRad i.1 by rw [cycDist_comm]; omega)
            huB.2 (by omega)
          have htri2 := cycOffset_triangle
            (show cycDist N₂ (f.toEquiv u₀).1.2 y.2 ≤ 2 * cycRad i.1 by omega)
            (hu_img.2 ▸ huB.2) (by omega)
          rw [htri2.2, hy_off, hB_off u huB, htri1.2, ← mul_sub]
          rcases hsgn with h | h
          · rw [h, one_mul]
          · rw [h, neg_one_mul, Int.natAbs_neg]
        refine ⟨fun ⟨hc, _hd⟩ ↦ hB_calc ⟨hc.symm.trans hu₀c.symm, ?_⟩, fun ⟨hc, _hd⟩ ↦ ?_⟩
        · have := cycDist_triangle u₀.1.2 x.2 u.1.2
          rw [cycDist_comm N₁ u₀.1.2 x.2] at this; omega
        · have hd_u0 : cycDist N₂ (f.toEquiv u₀).1.2 (f.toEquiv u).1.2 ≤ 2 * cycRad i.1 := by
            have := cycDist_triangle (f.toEquiv u₀).1.2 y.2 (f.toEquiv u).1.2; omega
          have hc' : (f.toEquiv u₀).1.1 = (f.toEquiv u).1.1 := hc
          have hu_back := (hf.2 u₀ u).2 ⟨hc', hd_u0.trans (by omega)⟩
          have huB : u ∈ B := ⟨hu_back.1.symm, hu_back.2 ▸ hd_u0⟩
          have hbc := hB_calc huB
          exact ⟨hu₀c.symm.trans hu_back.1, hbc.2.symm⟩
      have hy : y ∉ f.cod := fun hyc ↦ by
        let w : f.dom := f.toEquiv.symm ⟨y, hyc⟩
        have hwy : (f.toEquiv w : ι₂ × Fin N₂) = y :=
          congrArg Subtype.val (f.toEquiv.apply_symm_apply _)
        have hback := (hagree w).2 ⟨hwy.symm ▸ rfl, by rw [hwy, cycDist_self]; exact Nat.zero_le _⟩
        rw [hwy, cycDist_self] at hback
        exact hx (Prod.ext hback.1 (cycDist_eq_zero_iff.mp hback.2) ▸ w.2)
      exact choose_ext y hy hagree
    · push Not at hnear
      let s₀ : ι₂ := Classical.arbitrary ι₂
      let bad : Finset (Fin N₂) :=
        f.cod_finite.toFinset.biUnion fun w ↦
          if w.1 = s₀ then Finset.univ.filter (fun z : Fin N₂ ↦ cycDist N₂ w.2 z ≤ cycRad i.1)
          else ∅
      have hbad_card : bad.card < N₂ := by
        have hfcod : f.cod_finite.toFinset.card ≤ k := by
          have hbij : f.dom_finite.toFinset.card = f.cod_finite.toFinset.card :=
            Finset.card_bij
              (fun a ha ↦ (f.toEquiv ⟨a, f.dom_finite.mem_toFinset.mp ha⟩ : ι₂ × Fin N₂))
              (fun a ha ↦ f.cod_finite.mem_toFinset.mpr
                (f.toEquiv ⟨a, f.dom_finite.mem_toFinset.mp ha⟩).2)
              (fun _ _ _ _ h ↦ congrArg Subtype.val (f.toEquiv.injective (Subtype.ext h)))
              (fun b hb ↦ ⟨(f.toEquiv.symm ⟨b, f.cod_finite.mem_toFinset.mp hb⟩).1,
                f.dom_finite.mem_toFinset.mpr (f.toEquiv.symm ⟨b, _⟩).2,
                congrArg Subtype.val (f.toEquiv.apply_symm_apply _)⟩)
          have := hf.1; omega
        have hbound : bad.card ≤ f.cod_finite.toFinset.card * (2 * cycRad i.1 + 1) := by
          refine (Finset.card_biUnion_le).trans ?_
          calc ∑ w ∈ f.cod_finite.toFinset,
                (if w.1 = s₀ then
                  Finset.univ.filter (fun z : Fin N₂ ↦ cycDist N₂ w.2 z ≤ cycRad i.1)
                 else ∅).card
              ≤ ∑ _w ∈ f.cod_finite.toFinset, (2 * cycRad i.1 + 1) :=
                Finset.sum_le_sum fun w _ ↦ by
                  split_ifs
                  · exact cycBall_card_le N₂ (cycRad i.1) w.2
                  · simp
            _ = f.cod_finite.toFinset.card * (2 * cycRad i.1 + 1) := by simp
        have hlt_N2 : k * (2 * cycRad i.1 + 1) < N₂ := by
          have hk5 : k < 5 ^ k := Nat.lt_pow_self (by decide : 1 < 5)
          have hk2 : 2 * k * 5 ^ i.1 ≤ 2 * k * 5 ^ k :=
            Nat.mul_le_mul_left (2 * k) h5k
          unfold cycRad cycleEFThreshold at *
          calc k * (2 * 5 ^ i.1 + 1) = 2 * k * 5 ^ i.1 + k := by ring
            _ < 2 * k * 5 ^ k + 9 * 5 ^ k := by omega
            _ = (2 * k + 9) * 5 ^ k := by ring
            _ ≤ N₂ := hN₂
        exact lt_of_le_of_lt (hbound.trans (Nat.mul_le_mul_right _ hfcod)) hlt_N2
      have hgood : (Finset.univ \ bad).Nonempty := by
        rw [← Finset.card_pos]
        have := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin N₂)) bad
        simp only [Finset.card_univ, Fintype.card_fin, Finset.univ_inter] at this
        omega
      obtain ⟨y₂, hy₂⟩ := hgood
      have hy₂_not : y₂ ∉ bad := (Finset.mem_sdiff.mp hy₂).2
      let y : ι₂ × Fin N₂ := (s₀, y₂)
      have hy_far : ∀ w ∈ f.cod, y.1 = w.1 → cycRad i.1 < cycDist N₂ y.2 w.2 := by
        intro w hw hc
        by_contra hle; push Not at hle
        apply hy₂_not
        refine Finset.mem_biUnion.mpr ⟨w, f.cod_finite.mem_toFinset.mpr hw, ?_⟩
        rw [ite_eq_left hc.symm]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, cycDist_comm N₂ y.2 w.2 ▸ hle⟩
      have hy : y ∉ f.cod := fun hyc ↦ by
        have := hy_far y hyc rfl
        rw [cycDist_self] at this
        omega
      refine choose_ext y hy fun u ↦ ⟨fun ⟨hc, hd⟩ ↦ ?_, fun ⟨hc, hd⟩ ↦ ?_⟩
      · exact absurd hd (not_le_of_gt (hnear u hc.symm))
      · exact absurd hd (not_le_of_gt (hy_far (f.toEquiv u).1 (f.toEquiv u).2 hc))

private lemma cycUnion_efDuplicatorWins {k : ℕ} {ι₁ ι₂ : Type}
    [Nonempty ι₁] [Nonempty ι₂]
    {N₁ N₂ : ℕ} (hN₁ : cycleEFThreshold k ≤ N₁) (hN₂ : cycleEFThreshold k ≤ N₂) :
    @EFDuplicatorWins Language.graph k (ι₁ × Fin N₁) (ι₂ × Fin N₂)
      (cycUnionGraph ι₁ N₁).structure (cycUnionGraph ι₂ N₂).structure := by
  let _ := isEmpty_graph_relations_zero
  let _ := (cycUnionGraph ι₁ N₁).structure; let _ := (cycUnionGraph ι₂ N₂).structure
  refine ⟨fun i ↦ { f | cycCond k ι₁ ι₂ N₁ N₂ i f },
    ⟨FinitePartialIso.empty, by simp, fun ⟨_, hu⟩ ↦ by simp at hu⟩,
    fun _ _ hij _ hf ↦ cycCond_mono hij hf,
    fun i f hf x ↦ cycCond_forth rfl rfl hN₁ hN₂ i hf x,
    fun i f hf y ↦ ?_⟩
  obtain ⟨g, hg, hfg, hyg⟩ := cycCond_forth rfl rfl hN₂ hN₁ i (cycCond_symm hf) y
  exact ⟨g.symm, by simpa using cycCond_symm hg, FinitePartialIso.symm_le_iff.mp hfg,
    (FinitePartialIso.symm_cod g).symm ▸ hyg⟩

private def simpleGraphIsoToLanguageEquiv {V₁ V₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) :
    @Language.Equiv Language.graph V₁ V₂ G₁.structure G₂.structure := by
  let _ := G₁.structure; let _ := G₂.structure
  exact
    { toEquiv := e.toEquiv
      map_fun' := fun fn ↦ isEmptyElim fn
      map_rel' := fun {n} R x ↦ by
        cases n with | zero => cases R | succ _ =>
          cases R
          change G₂.Adj (e (x 0)) (e (x 1)) ↔ G₁.Adj (x 0) (x 1)
          exact e.map_rel_iff }

private def cycleUnionUnitIso (N : ℕ) : cycUnionGraph Unit N ≃g SimpleGraph.cycleGraph N where
  toFun p := p.2
  invFun x := ((), x)
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by intro ⟨_, x⟩ ⟨_, y⟩; simp [cycUnionGraph]

private def cycleUnionBoolIso (N : ℕ) :
    cycUnionGraph Bool N ≃g SimpleGraph.cycleGraph N ⊕g SimpleGraph.cycleGraph N where
  toFun | (true, x) => .inl x | (false, x) => .inr x
  invFun | .inl x => (true, x) | .inr x => (false, x)
  left_inv := fun | (true, _) => rfl | (false, _) => rfl
  right_inv := fun | .inl _ => rfl | .inr _ => rfl
  map_rel_iff' := by
    rintro ⟨b₁, x⟩ ⟨b₂, y⟩
    cases b₁ <;> cases b₂ <;> simp [cycUnionGraph]

/-- **Cycle-graph EF equivalence against a disjoint union of cycles**: for every `k` and
`m, n ≥ cycleEFThreshold k`, Duplicator wins the `k`-round Ehrenfeucht–Fraïssé game between the
single cycle `cycleGraph m` and the disjoint sum `cycleGraph n ⊕g cycleGraph n`. -/
theorem cycleGraph_efDuplicatorWins_sum {k m n : ℕ}
    (hm : cycleEFThreshold k ≤ m) (hn : cycleEFThreshold k ≤ n) :
    @EFDuplicatorWins Language.graph k (Fin m) (Fin n ⊕ Fin n)
      (SimpleGraph.cycleGraph m).structure
      (SimpleGraph.cycleGraph n ⊕g SimpleGraph.cycleGraph n).structure := by
  let _ := (cycUnionGraph Unit m).structure
  let _ := (cycUnionGraph Bool n).structure
  let _ := (SimpleGraph.cycleGraph m).structure
  let _ := (SimpleGraph.cycleGraph n ⊕g SimpleGraph.cycleGraph n).structure
  exact (@EFDuplicatorWins.congr Language.graph k
    (Unit × Fin m) (Fin m) (Bool × Fin n) (Fin n ⊕ Fin n)
    (cycUnionGraph Unit m).structure (SimpleGraph.cycleGraph m).structure
    (cycUnionGraph Bool n).structure
    (SimpleGraph.cycleGraph n ⊕g SimpleGraph.cycleGraph n).structure
    (simpleGraphIsoToLanguageEquiv (cycleUnionUnitIso m))
    (simpleGraphIsoToLanguageEquiv (cycleUnionBoolIso n))).mp
    (cycUnion_efDuplicatorWins hm hn)

/-- **Rank-`k` elementary equivalence between a single long cycle and two disjoint cycles**. -/
theorem cycleGraph_rankKElemEquiv_sum {k m n : ℕ}
    (hm : cycleEFThreshold k ≤ m) (hn : cycleEFThreshold k ≤ n) :
    @RankKElemEquiv Language.graph k (Fin m) (Fin n ⊕ Fin n)
      (SimpleGraph.cycleGraph m).structure
      (SimpleGraph.cycleGraph n ⊕g SimpleGraph.cycleGraph n).structure := by
  let _ := finite_graph_relations
  let _ := (SimpleGraph.cycleGraph m).structure
  let _ := (SimpleGraph.cycleGraph n ⊕g SimpleGraph.cycleGraph n).structure
  exact ehrenfeuchtFraisse_iff_rankKElemEquiv.mp (cycleGraph_efDuplicatorWins_sum hm hn)

private theorem not_connected_sum_of_nonempty {V₁ V₂ : Type*} [Nonempty V₁] [Nonempty V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) : ¬ (G₁ ⊕g G₂).Connected := by
  intro hconn
  have hwalk : ∀ {a b : V₁ ⊕ V₂}, (G₁ ⊕g G₂).Walk a b →
      (∃ u, a = .inl u) → ∃ u', b = .inl u' := by
    intro a b w ha
    induction w with
    | nil => exact ha
    | @cons x y z hadj _ ih =>
      apply ih
      rcases ha with ⟨u, rfl⟩
      rcases y with u' | v'
      · exact ⟨u', rfl⟩
      · rw [SimpleGraph.sum_adj] at hadj; exact False.elim hadj
  obtain ⟨u⟩ := ‹Nonempty V₁›; obtain ⟨v⟩ := ‹Nonempty V₂›
  obtain ⟨w⟩ := hconn.preconnected (.inl u) (.inr v)
  obtain ⟨_, hbad⟩ := hwalk w ⟨u, rfl⟩
  exact Sum.inl_ne_inr hbad.symm

/-- **Graph connectivity is not first-order definable** over finite graphs in `Language.graph`. -/
theorem not_firstOrder_definable_graphConnected :
    ¬ ∃ φ : Language.graph.Sentence,
      ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
        @Sentence.Realize Language.graph V G.structure φ ↔ G.Connected := by
  rintro ⟨φ, hφ⟩
  let k := φ.quantifierRank
  let m := cycleEFThreshold k
  have hm_pos : 0 < m := by
    unfold m cycleEFThreshold; exact Nat.mul_pos (by omega) (pow_pos (by decide) k)
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
  have hconn : (SimpleGraph.cycleGraph m).Connected := by
    rw [hr]; exact SimpleGraph.connected_cycleGraph_add_one
  have hnconn : ¬ (SimpleGraph.cycleGraph m ⊕g SimpleGraph.cycleGraph m).Connected := by
    have : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
    exact not_connected_sum_of_nonempty _ _
  have heq := cycleGraph_rankKElemEquiv_sum (k := k) (m := m) (n := m) le_rfl le_rfl φ le_rfl
  have hiff : (SimpleGraph.cycleGraph m).Connected ↔
      (SimpleGraph.cycleGraph m ⊕g SimpleGraph.cycleGraph m).Connected :=
    (hφ (Fin m) (SimpleGraph.cycleGraph m)).symm.trans
      (heq.trans (hφ (Fin m ⊕ Fin m) (SimpleGraph.cycleGraph m ⊕g SimpleGraph.cycleGraph m)))
  exact hnconn (hiff.mp hconn)

/-- **Graph connectivity is not first-order definable** even restricted to graphs on `Fin n`. -/
theorem not_firstOrder_definable_graphConnected_fin :
    ¬ ∃ φ : Language.graph.Sentence,
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        @Sentence.Realize Language.graph (Fin n) G.structure φ ↔ G.Connected := by
  rintro ⟨φ, hφ⟩
  let k := φ.quantifierRank
  let m := cycleEFThreshold k
  have hm_pos : 0 < m := by
    unfold m cycleEFThreshold; exact Nat.mul_pos (by omega) (pow_pos (by decide) k)
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
  let e : Fin m ⊕ Fin m ≃ Fin (m + m) := finSumFinEquiv
  let G₂ : SimpleGraph (Fin (m + m)) :=
    (SimpleGraph.cycleGraph m ⊕g SimpleGraph.cycleGraph m).map e.toEmbedding
  have hiso : SimpleGraph.cycleGraph m ⊕g SimpleGraph.cycleGraph m ≃g G₂ :=
    ⟨e, fun {u v} ↦ (SimpleGraph.map_adj _ _ _ _).trans
      ⟨fun ⟨u', v', h, hu, hv⟩ ↦ by rwa [← e.injective hu, ← e.injective hv],
        fun h ↦ ⟨u, v, h, rfl, rfl⟩⟩⟩
  have heq_sum := cycleGraph_rankKElemEquiv_sum (k := k) (m := m) (n := m) le_rfl le_rfl
  let _ := (SimpleGraph.cycleGraph m).structure
  let _ := (SimpleGraph.cycleGraph m ⊕g SimpleGraph.cycleGraph m).structure
  let _ := G₂.structure
  have heq_G2 : @RankKElemEquiv Language.graph k (Fin m) (Fin (m + m))
      (SimpleGraph.cycleGraph m).structure G₂.structure :=
    heq_sum.trans (RankKElemEquiv.of_equiv (simpleGraphIsoToLanguageEquiv hiso) k)
  have hconn : (SimpleGraph.cycleGraph m).Connected := by
    rw [hr]; exact SimpleGraph.connected_cycleGraph_add_one
  have hnconn : ¬ G₂.Connected := fun hc ↦ by
    have : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
    exact not_connected_sum_of_nonempty (SimpleGraph.cycleGraph m) (SimpleGraph.cycleGraph m)
      (hiso.connected_iff.mpr hc)
  have hiff : (SimpleGraph.cycleGraph m).Connected ↔ G₂.Connected :=
    (hφ m (SimpleGraph.cycleGraph m)).symm.trans
      ((heq_G2 φ le_rfl).trans (hφ (m + m) G₂))
  exact hnconn (hiff.mp hconn)

/-- **Combined witness for linear-order EF thresholds, evenness, and graph connectivity**:
exhibits the exact `2 ^ k - 1` threshold separating vs. equating finite linear orders, together
with non-definability of even cardinality and graph connectivity via cycle graphs. -/
private theorem linearOrderLengthEF_connectivity_witness :
    (∀ k : ℕ, finOrderThreshold k = 2 ^ k - 1 ∧
      @RankKElemEquiv Language.strictOrder k
        (Fin (finOrderThreshold k)) (Fin (finOrderThreshold k + 1))
        (strictOrderStructure _) (strictOrderStructure _) ∧
      (1 ≤ k → ¬ @RankKElemEquiv Language.strictOrder k
        (Fin (finOrderThreshold k - 1)) (Fin (finOrderThreshold k))
        (strictOrderStructure _) (strictOrderStructure _))) ∧
    (¬ ∃ φ : Language.empty.Sentence,
      ∀ n : ℕ, @Sentence.Realize Language.empty (Fin n) Language.emptyStructure φ ↔ Even n) ∧
    (∀ k : ℕ, ∃ n : ℕ, 0 < n ∧
      (SimpleGraph.cycleGraph n).Connected ∧
      ¬ (SimpleGraph.cycleGraph n ⊕g SimpleGraph.cycleGraph n).Connected ∧
      @RankKElemEquiv Language.graph k (Fin n) (Fin n ⊕ Fin n)
        (SimpleGraph.cycleGraph n).structure
        (SimpleGraph.cycleGraph n ⊕g SimpleGraph.cycleGraph n).structure) ∧
    (¬ ∃ φ : Language.graph.Sentence,
      ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
        @Sentence.Realize Language.graph V G.structure φ ↔ G.Connected) := by
  refine ⟨fun k ↦ ⟨rfl, ?_, fun hk ↦ ?_⟩, not_firstOrder_definable_evenCardinality,
    fun k ↦ ?_, not_firstOrder_definable_graphConnected⟩
  · let _ := strictOrderStructure (Fin (finOrderThreshold k))
    let _ := strictOrderStructure (Fin (finOrderThreshold k + 1))
    rw [fin_strictOrder_rankKElemEquiv_iff]
    simp
  · let _ := strictOrderStructure (Fin (finOrderThreshold k - 1))
    let _ := strictOrderStructure (Fin (finOrderThreshold k))
    rw [fin_strictOrder_rankKElemEquiv_iff]
    have hT : 1 ≤ finOrderThreshold k := by
      rw [finOrderThreshold_def]
      have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
      omega
    omega
  · let n := cycleEFThreshold k
    have hpos : 0 < n := by
      unfold n cycleEFThreshold; exact Nat.mul_pos (by omega) (pow_pos (by decide) k)
    obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    have : Nonempty (Fin n) := ⟨⟨0, hpos⟩⟩
    exact ⟨n, hpos, hr ▸ SimpleGraph.connected_cycleGraph_add_one,
      not_connected_sum_of_nonempty _ _, cycleGraph_rankKElemEquiv_sum le_rfl le_rfl⟩

end

end PaperLib.ModelTheory.HintikkaEFPreservation
