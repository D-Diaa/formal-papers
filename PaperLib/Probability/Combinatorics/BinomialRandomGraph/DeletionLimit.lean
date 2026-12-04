module

public import PaperLib.Combinatorics.SimpleGraph.GlobalImproperColoring
public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Basic

import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Correlation
import PaperLib.Probability.Combinatorics.BinomialRandomGraph.EdgeConcentration
import PaperLib.Probability.Combinatorics.BinomialRandomGraph.PairInterpolation
import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Pseudoforest
import PaperLib.Probability.Concentration.Martingale.McDiarmid
import Mathlib.Data.Fintype.CardEmbedding

/-!
# Scaling Limit and Phase Transition for Edge-Deletion Numbers of Random Graphs

Bayati–Gamarnik–Tetali scaling-limit and positivity-threshold theorem for `G.deletionNumber k`
(`k ≥ 3`) under `SimpleGraph.uniformRandom (Fin n) ⌊d * n / 2⌋₊`.

`thm:bgt-deletion-aux`: `PaperLib.SimpleGraph.bayatiGamarnikTetali_deletionNumber_limit_aux`.

## References
- M. Bayati, D. Gamarnik, and P. Tetali, Ann. Probab. **41**(6) (2013), 4080–4115.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Finset ProbabilityTheory SimpleGraph Topology unitInterval

namespace PaperLib.SimpleGraph

/-! ### 1. Bridge from Ordered Pairs to Simple Graphs and McDiarmid Concentration -/

section SimpleGraphBridge

private instance instDiscreteMeasurableSpaceSym2Fin (n : ℕ) :
    DiscreteMeasurableSpace (Sym2 (Fin n)) :=
  ⟨fun s ↦ MeasurableSet.of_discrete (s := Quot.mk _ ⁻¹' s)⟩

private abbrev UndirEdge (n : ℕ) : Type := {e : Sym2 (Fin n) // ¬ e.IsDiag}

private def tupleGraph (n m : ℕ) (e : Fin m → UndirEdge n) : _root_.SimpleGraph (Fin n) :=
  _root_.SimpleGraph.fromEdgeSet (Set.range fun r : Fin m ↦ (e r).1)

private lemma edgeSet_tupleGraph (n m : ℕ) (e : Fin m → UndirEdge n) :
    (tupleGraph n m e).edgeSet = Set.range (fun r : Fin m ↦ (e r).1) := by
  rw [tupleGraph, _root_.SimpleGraph.edgeSet_fromEdgeSet]
  refine Disjoint.sdiff_eq_left (Set.disjoint_left.mpr ?_)
  rintro _ ⟨r, rfl⟩ hdiag
  exact (e r).2 hdiag

private lemma symmDiff_tupleGraph_update_le_two {n m : ℕ} (e : Fin m → UndirEdge n)
    (r : Fin m) (y : UndirEdge n) :
    (symmDiff (tupleGraph n m (Function.update e r y)).edgeSet (tupleGraph n m e).edgeSet).ncard ≤
      2 := by
  classical
  have hsub : symmDiff (tupleGraph n m (Function.update e r y)).edgeSet
      (tupleGraph n m e).edgeSet ⊆ {y.1, (e r).1} := by
    intro z hz
    rw [edgeSet_tupleGraph, edgeSet_tupleGraph] at hz
    rcases hz with ⟨⟨i, hi⟩, hnot⟩ | ⟨⟨i, hi⟩, hnot⟩
    · by_cases hir : i = r
      · subst hir; simp at hi; exact Set.mem_insert_iff.mpr (Or.inl hi.symm)
      · exfalso; apply hnot; refine ⟨i, ?_⟩; simpa [hir] using hi
    · by_cases hir : i = r
      · subst hir; exact Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr hi.symm)
      · exfalso; apply hnot; refine ⟨i, ?_⟩; simpa [hir] using hi
  exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ((Set.ncard_insert_le _ _).trans (by simp))

private lemma card_sub_card_image_le_dupPairs {α : Type*} [DecidableEq α]
    {m : ℕ} (S : Finset (Fin m)) (g : Fin m → α) :
    #S ≤ #(S.image g) +
      #(Finset.univ.filter fun q : Fin m × Fin m ↦ q.1 < q.2 ∧ g q.1 = g q.2) := by
  let mins : Finset (Fin m) := S.filter fun r ↦ ∀ s ∈ S, g s = g r → r ≤ s
  have hmins_card : #(S.image g) = #mins := by
    symm
    refine Finset.card_bij (fun r _ ↦ g r)
      (fun r hr ↦ Finset.mem_image_of_mem g (Finset.mem_filter.mp hr).1)
      (fun r₁ hr₁ r₂ hr₂ heq ↦ le_antisymm
        ((Finset.mem_filter.mp hr₁).2 r₂ (Finset.mem_filter.mp hr₂).1 heq.symm)
        ((Finset.mem_filter.mp hr₂).2 r₁ (Finset.mem_filter.mp hr₁).1 heq))
      (fun y hy ↦ by
        let fib := S.filter fun s ↦ g s = y
        have hfib_ne : fib.Nonempty := by
          obtain ⟨r, hrS, rfl⟩ := Finset.mem_image.mp hy
          exact ⟨r, Finset.mem_filter.mpr ⟨hrS, rfl⟩⟩
        refine ⟨fib.min' hfib_ne, Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp (Finset.min'_mem fib hfib_ne)).1, fun s hsS hgs ↦
            Finset.min'_le fib s (Finset.mem_filter.mpr ⟨hsS,
              hgs.trans (Finset.mem_filter.mp (Finset.min'_mem fib hfib_ne)).2⟩)⟩,
          (Finset.mem_filter.mp (Finset.min'_mem fib hfib_ne)).2⟩)
  have hpart : #S = #mins + #(S \ mins) := by
    have hsub : mins ⊆ S := Finset.filter_subset _ S
    have h := Finset.card_sdiff_add_card_eq_card hsub
    omega
  rw [hpart, hmins_card]
  refine Nat.add_le_add_left ?_ _
  let toDup : {r : Fin m // r ∈ S \ mins} → Fin m × Fin m := fun r ↦
    let fib := S.filter fun s ↦ g s = g r.1
    have hfib_ne : fib.Nonempty :=
      ⟨r.1, Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp r.2).1, rfl⟩⟩
    (fib.min' hfib_ne, r.1)
  rw [← Finset.card_attach]
  refine Finset.card_le_card_of_injOn toDup (fun r _ ↦ ?_) (fun r₁ _ r₂ _ h ↦ ?_)
  · obtain ⟨hrS, hr_not⟩ := Finset.mem_sdiff.mp r.2
    let fib := S.filter fun s ↦ g s = g r.1
    have hfib_ne : fib.Nonempty := ⟨r.1, Finset.mem_filter.mpr ⟨hrS, rfl⟩⟩
    have hm_mem := Finset.min'_mem fib hfib_ne
    have hm_le : fib.min' hfib_ne ≤ r.1 :=
      Finset.min'_le fib r.1 (Finset.mem_filter.mpr ⟨hrS, rfl⟩)
    have hm_ne : fib.min' hfib_ne ≠ r.1 := by
      intro heq
      apply hr_not
      refine Finset.mem_filter.mpr ⟨hrS, fun s hsS hgs ↦ ?_⟩
      rw [← heq]
      exact Finset.min'_le fib s (Finset.mem_filter.mpr ⟨hsS, hgs⟩)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨lt_of_le_of_ne hm_le hm_ne, (Finset.mem_filter.mp hm_mem).2⟩⟩
  · exact Subtype.ext (congrArg Prod.snd h)

private lemma uniformPi_real_singleton {n : ℕ} (hn : 2 ≤ n) (m : ℕ) (e : Fin m → UndirEdge n) :
    (Measure.pi fun _ : Fin m ↦
      ProbabilityTheory.uniformOn (Set.univ : Set (UndirEdge n))).real {e} =
      1 / ((n.choose 2 : ℝ) ^ m) := by
  have hcard_U : Fintype.card (UndirEdge n) = n.choose 2 := by
    simpa using (Sym2.card_subtype_not_diag (α := Fin n))
  have _ : Nonempty (UndirEdge n) :=
    Fintype.card_pos_iff.mp (hcard_U ▸ Nat.choose_pos hn)
  have hset : ({e} : Set (Fin m → UndirEdge n)) = Set.univ.pi fun i ↦ {e i} := by
    ext x; simp [funext_iff]
  rw [measureReal_def, hset, Measure.pi_pi]
  have h1 : ∀ i : Fin m,
      ProbabilityTheory.uniformOn (Set.univ : Set (UndirEdge n)) {e i} =
        1 / (n.choose 2 : ℝ≥0∞) := fun i ↦ by
    rw [← Finset.coe_univ, ← Finset.coe_singleton (e i), ProbabilityTheory.uniformOn_apply_finset]
    simp [hcard_U]
  simp_rw [h1]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow,
    ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_natCast, one_div_pow]

private lemma uniformPi_real_apply {n : ℕ} (hn : 2 ≤ n) (m : ℕ)
    (S : Set (Fin m → UndirEdge n)) :
    (Measure.pi fun _ : Fin m ↦
      ProbabilityTheory.uniformOn (Set.univ : Set (UndirEdge n))).real S =
      (S.ncard : ℝ) / ((n.choose 2 : ℝ) ^ m) := by
  have hfin : S.Finite := Set.toFinite S
  have hsum : (Measure.pi fun _ : Fin m ↦
      ProbabilityTheory.uniformOn (Set.univ : Set (UndirEdge n))).real S =
      ∑ e ∈ hfin.toFinset, (Measure.pi fun _ : Fin m ↦
        ProbabilityTheory.uniformOn (Set.univ : Set (UndirEdge n))).real {e} := by
    conv_lhs => rw [← hfin.coe_toFinset]
    rw [measureReal_def, ← sum_measure_singleton]
    exact ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _
  rw [hsum, Finset.sum_congr rfl fun e _ ↦ uniformPi_real_singleton hn m e, Finset.sum_const,
    ← Set.ncard_eq_toFinset_card S hfin, nsmul_eq_mul, mul_one_div]

private lemma abs_integral_tupleGraph_sub_meanPairCost_le {k : ℕ} (hk : 1 ≤ k)
    {n : ℕ} (hn : 2 ≤ n) (m : ℕ) :
    let μU : Measure (Fin m → UndirEdge n) :=
      Measure.pi fun _ : Fin m ↦ ProbabilityTheory.uniformOn Set.univ
    |(∫ e, ((tupleGraph n m e).deletionNumber k : ℝ) ∂μU) - meanPairCost k hk n m| ≤
      (m : ℝ) / (n : ℝ) + (m : ℝ) ^ 2 / ((n : ℝ) * ((n : ℝ) - 1)) := by
  classical
  intro μU
  let OD := {p : Fin n × Fin n // p.1 ≠ p.2}
  have hcard_OD : Fintype.card OD = n * (n - 1) := by
    have h1 : Fintype.card OD = #(Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≠ p.2) :=
      Fintype.card_of_subtype _ (by simp)
    have h2 : #(Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 = p.2) +
        #(Finset.univ.filter fun p : Fin n × Fin n ↦ ¬ p.1 = p.2) = n * n := by
      simpa using Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin n × Fin n))) (p := fun p : Fin n × Fin n ↦ p.1 = p.2)
    have hdiag : #(Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 = p.2) = n := by
      conv_rhs => rw [← Fintype.card_fin n, ← Finset.card_univ]
      symm
      refine Finset.card_bij (fun (u : Fin n) _ ↦ (u, u))
        (fun u _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ (u, u), rfl⟩)
        (fun _ _ _ _ h ↦ (Prod.mk.inj h).1)
        (fun p hp ↦ ⟨p.1, Finset.mem_univ p.1, Prod.ext rfl (Finset.mem_filter.mp hp).2⟩)
    rw [h1]
    cases n with
    | zero => omega
    | succ j => simp only [Nat.add_sub_cancel] at *; nlinarith
  have hcard_U : Fintype.card (UndirEdge n) = n.choose 2 := by
    simpa using (Sym2.card_subtype_not_diag (α := Fin n))
  have hOD_pos_nat : 0 < Fintype.card OD := by
    rw [hcard_OD]; exact Nat.mul_pos (by omega) (by omega)
  have hU_pos_nat : 0 < Fintype.card (UndirEdge n) := by
    rw [hcard_U]; exact Nat.choose_pos hn
  have _ : Nonempty OD := Fintype.card_pos_iff.mp hOD_pos_nat
  have _ : Nonempty (UndirEdge n) := Fintype.card_pos_iff.mp hU_pos_nat
  have hint_U : ∀ f : (Fin m → UndirEdge n) → ℝ,
      ∫ e, f e ∂μU =
        (∑ e : Fin m → UndirEdge n, f e) / ((Fintype.card (UndirEdge n) : ℝ) ^ m) := by
    intro f
    rw [integral_fintype Integrable.of_finite]
    have hpt : ∀ e : Fin m → UndirEdge n,
        μU.real {e} = 1 / ((Fintype.card (UndirEdge n) : ℝ) ^ m) := fun e ↦ by
      rw [hcard_U]; exact uniformPi_real_singleton hn m e
    simp_rw [hpt, smul_eq_mul, one_div_mul_eq_div, ← Finset.sum_div]
  let toUndir : OD → UndirEdge n := fun p ↦
    ⟨s(p.1.1, p.1.2), by rw [Sym2.mk_isDiag_iff]; exact p.2⟩
  have hfiber_OD : ∀ u : UndirEdge n, #(Finset.univ.filter fun p : OD ↦ toUndir p = u) = 2 := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with | _ x y =>
    have hxy : x ≠ y := by rwa [Sym2.mk_isDiag_iff] at he
    let p₁ : OD := ⟨(x, y), hxy⟩
    let p₂ : OD := ⟨(y, x), hxy.symm⟩
    have hp_ne : p₁ ≠ p₂ := fun h ↦ hxy (congrArg (fun z : OD ↦ z.1.1) h)
    have hset : (Finset.univ.filter fun p : OD ↦ toUndir p = ⟨s(x, y), he⟩) = {p₁, p₂} := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, toUndir, Subtype.mk.injEq,
        Sym2.eq_iff, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h ↦ h.imp (fun ⟨h1, h2⟩ ↦ Subtype.ext (Prod.ext h1 h2))
        (fun ⟨h1, h2⟩ ↦ Subtype.ext (Prod.ext h1 h2)),
        by rintro (rfl | rfl) <;> simp [p₁, p₂]⟩
    rw [hset, Finset.card_pair hp_ne]
  have hpush_OD : ∀ g : (Fin m → UndirEdge n) → ℝ,
      (∑ q : Fin m → OD, g (toUndir ∘ q)) / ((Fintype.card OD : ℝ) ^ m) =
        (∑ e : Fin m → UndirEdge n, g e) / ((Fintype.card (UndirEdge n) : ℝ) ^ m) := by
    intro g
    have hfib_m : ∀ e : Fin m → UndirEdge n,
        #(Finset.univ.filter fun q : Fin m → OD ↦ toUndir ∘ q = e) = 2 ^ m := fun e ↦ by
      let eqvF : {q : Fin m → OD // toUndir ∘ q = e} ≃
          ∀ i : Fin m, {p : OD // toUndir p = e i} :=
        { toFun := fun q i ↦ ⟨q.1 i, congrFun q.2 i⟩
          invFun := fun f ↦ ⟨fun i ↦ (f i).1, funext fun i ↦ (f i).2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [← Fintype.card_of_subtype
        (Finset.univ.filter fun q : Fin m → OD ↦ toUndir ∘ q = e)
        (p := fun q ↦ toUndir ∘ q = e) (by simp), Fintype.card_congr eqvF, Fintype.card_pi]
      have h2 : ∀ i : Fin m, Fintype.card {p : OD // toUndir p = e i} = 2 := fun i ↦ by
        rw [Fintype.card_of_subtype (Finset.univ.filter fun p : OD ↦ toUndir p = e i) (by simp),
          hfiber_OD (e i)]
      simp [h2]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun q : Fin m → OD ↦ toUndir ∘ q)
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    have hinner : ∀ e : Fin m → UndirEdge n,
        (∑ q ∈ Finset.univ.filter (fun q : Fin m → OD ↦ toUndir ∘ q = e), g (toUndir ∘ q)) =
          (2 : ℝ) ^ m * g e := fun e ↦ by
      rw [Finset.sum_congr rfl fun q hq ↦ by rw [(Finset.mem_filter.mp hq).2],
        Finset.sum_const, hfib_m e, nsmul_eq_mul]
      push_cast; rfl
    simp_rw [hinner, ← Finset.mul_sum]
    have hOD_2U : (Fintype.card OD : ℝ) = 2 * (Fintype.card (UndirEdge n) : ℝ) := by
      have hnat : Fintype.card OD = 2 * Fintype.card (UndirEdge n) := by
        rw [hcard_OD, hcard_U, Nat.choose_two_right, mul_comm 2]
        exact (Nat.div_mul_cancel (Nat.even_mul_pred_self n).two_dvd).symm
      exact_mod_cast hnat
    rw [hOD_2U, mul_pow]
    have h2pos : (2 : ℝ) ^ m ≠ 0 := by positivity
    have hUpos : (Fintype.card (UndirEdge n) : ℝ) ^ m ≠ 0 := by positivity
    field_simp [h2pos, hUpos]
  let cpl : (Fin n × Fin n) × OD → OD := fun pq ↦
    if h : pq.1.1 ≠ pq.1.2 then ⟨pq.1, h⟩ else pq.2
  have hcpl_fiber : ∀ x : OD,
      #(Finset.univ.filter fun pq : (Fin n × Fin n) × OD ↦ cpl pq = x) = n ^ 2 := by
    intro x
    let S₁ := Finset.univ.filter
      fun pq : (Fin n × Fin n) × OD ↦ pq.1.1 ≠ pq.1.2 ∧ cpl pq = x
    let S₂ := Finset.univ.filter
      fun pq : (Fin n × Fin n) × OD ↦ pq.1.1 = pq.1.2 ∧ cpl pq = x
    have hunion : (Finset.univ.filter fun pq : (Fin n × Fin n) × OD ↦ cpl pq = x) = S₁ ∪ S₂ := by
      ext pq; simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h : pq.1.1 = pq.1.2 <;> simp [h]
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro pq h1 h2
      exact (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
    have hcard1 : #S₁ = n * (n - 1) := by
      rw [← hcard_OD]
      symm
      refine Finset.card_bij (fun y _ ↦ (x.1, y))
        (fun y _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x.2, by simp [cpl, x.2]⟩⟩)
        (fun _ _ _ _ h ↦ congrArg Prod.snd h)
        (fun pq hpq ↦ by
          obtain ⟨hne, hc⟩ := (Finset.mem_filter.mp hpq).2
          have h1 : pq.1 = x.1 := by
            dsimp [cpl] at hc
            simp only [hne] at hc
            exact congrArg (·.1) hc
          exact ⟨pq.2, Finset.mem_univ _, Prod.ext h1.symm rfl⟩)
    have hcard2 : #S₂ = n := by
      conv_rhs => rw [← Fintype.card_fin n, ← Finset.card_univ]
      symm
      refine Finset.card_bij (fun (u : Fin n) _ ↦ ((u, u), x))
        (fun u _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨rfl, by simp [cpl]⟩⟩)
        (fun _ _ _ _ h ↦ congrArg (fun pq : (Fin n × Fin n) × OD ↦ pq.1.1) h)
        (fun pq hpq ↦ by
          obtain ⟨heq, hc⟩ := (Finset.mem_filter.mp hpq).2
          have h2 : pq.2 = x := by simpa [cpl, heq] using hc
          exact ⟨pq.1.1, Finset.mem_univ _, Prod.ext (Prod.ext rfl heq) h2.symm⟩)
    rw [hunion, Finset.card_union_of_disjoint hdisj, hcard1, hcard2]
    cases n with
    | zero => omega
    | succ j => simp only [Nat.add_sub_cancel]; ring
  let meanOD : ℝ :=
    (∑ q : Fin m → OD, (minPairCost k hk n m (fun r ↦ (q r).1) : ℝ)) /
      ((Fintype.card OD : ℝ) ^ m)
  have hpart1 : |meanOD - meanPairCost k hk n m| ≤ (m : ℝ) / (n : ℝ) := by
    let PSpace := Fin m → (Fin n × Fin n) × OD
    have hcard_P : (Fintype.card PSpace : ℝ) =
        (((n : ℝ) ^ 2) ^ m) * ((Fintype.card OD : ℝ) ^ m) := by
      simp [PSpace, Fintype.card_pi, Fintype.card_prod, sq, mul_pow]
    have hP_pos : (0 : ℝ) < Fintype.card PSpace := by rw [hcard_P]; positivity
    have hOD_eq : meanOD =
        (∑ z : PSpace, (minPairCost k hk n m (fun r ↦ (cpl (z r)).1) : ℝ)) /
          (Fintype.card PSpace : ℝ) := by
      let cplM : PSpace → (Fin m → OD) := fun z r ↦ cpl (z r)
      have hfibM : ∀ q : Fin m → OD,
          #(Finset.univ.filter fun z : PSpace ↦ cplM z = q) = (n ^ 2) ^ m := fun q ↦ by
        let eqvC : {z : PSpace // cplM z = q} ≃
            ∀ r : Fin m, {pq : (Fin n × Fin n) × OD // cpl pq = q r} :=
          { toFun := fun z r ↦ ⟨z.1 r, congrFun z.2 r⟩
            invFun := fun f ↦ ⟨fun r ↦ (f r).1, funext fun r ↦ (f r).2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        rw [← Fintype.card_of_subtype
          (Finset.univ.filter fun z : PSpace ↦ cplM z = q)
          (p := fun z ↦ cplM z = q) (by simp), Fintype.card_congr eqvC, Fintype.card_pi]
        have hc2 : ∀ r : Fin m, Fintype.card {pq // cpl pq = q r} = n ^ 2 := fun r ↦ by
          rw [Fintype.card_of_subtype
            (Finset.univ.filter fun pq : (Fin n × Fin n) × OD ↦ cpl pq = q r) (by simp),
            hcpl_fiber (q r)]
        simp [hc2]
      symm
      rw [← Finset.sum_fiberwise_of_maps_to (g := cplM) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)]
      have hin : ∀ q : Fin m → OD,
          (∑ z ∈ Finset.univ.filter (fun z : PSpace ↦ cplM z = q),
            (minPairCost k hk n m (fun r ↦ (cpl (z r)).1) : ℝ)) =
            (((n : ℝ) ^ 2) ^ m) * (minPairCost k hk n m (fun r ↦ (q r).1) : ℝ) := fun q ↦ by
        have hcongr : ∀ z ∈ Finset.univ.filter (fun z : PSpace ↦ cplM z = q),
            (minPairCost k hk n m (fun r ↦ (cpl (z r)).1) : ℝ) =
              (minPairCost k hk n m (fun r ↦ (q r).1) : ℝ) := fun z hz ↦ by
          have hz' : cplM z = q := (Finset.mem_filter.mp hz).2
          have hfun : (fun r ↦ (cpl (z r)).1) = (fun r ↦ (q r).1) :=
            funext fun r ↦ congrArg Subtype.val (congrFun hz' r)
          rw [hfun]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hfibM q, nsmul_eq_mul]
        push_cast; rfl
      simp_rw [hin, ← Finset.mul_sum, hcard_P]
      have hn_pos : ((n : ℝ) ^ 2) ^ m ≠ 0 := by positivity
      have hOD_pos : (Fintype.card OD : ℝ) ^ m ≠ 0 := by positivity
      dsimp only [meanOD]
      field_simp [hn_pos, hOD_pos]
    have hMP_eq : meanPairCost k hk n m =
        (∑ z : PSpace, (minPairCost k hk n m (fun r ↦ (z r).1) : ℝ)) /
          (Fintype.card PSpace : ℝ) := by
      have hn0 : n ≠ 0 := by omega
      rw [meanPairCost_def]
      simp only [hn0, ↓reduceIte]
      let eqvP : PSpace ≃ (Fin m → Fin n × Fin n) × (Fin m → OD) :=
        { toFun := fun z ↦ (fun r ↦ (z r).1, fun r ↦ (z r).2)
          invFun := fun pq r ↦ (pq.1 r, pq.2 r)
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      symm
      rw [← eqvP.symm.sum_comp, Fintype.sum_prod_type]
      simp only [eqvP, Equiv.coe_fn_symm_mk, Finset.sum_const, Finset.card_univ, Fintype.card_pi,
        Finset.prod_const, Fintype.card_fin, nsmul_eq_mul]
      rw [← Finset.mul_sum, Nat.cast_pow, hcard_P]
      have hn_pos : ((n : ℝ) ^ 2) ^ m ≠ 0 := by positivity
      have hOD_pos : (Fintype.card OD : ℝ) ^ m ≠ 0 := by positivity
      field_simp [hn_pos, hOD_pos]
    rw [hOD_eq, hMP_eq, ← sub_div, abs_div, abs_of_pos hP_pos, ← Finset.sum_sub_distrib]
    refine (div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hP_pos.le).trans ?_
    have hpt_le : ∀ z : PSpace,
        |(minPairCost k hk n m (fun r ↦ (cpl (z r)).1) : ℝ) -
          (minPairCost k hk n m (fun r ↦ (z r).1) : ℝ)| ≤
          ∑ r : Fin m, if (z r).1.1 = (z r).1.2 then (1 : ℝ) else 0 := fun z ↦ by
      refine (abs_minPairCost_sub_le_hamming hk _ _).trans ?_
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Nat.cast_sum]
      refine Finset.sum_le_sum fun r _ ↦ ?_
      dsimp only [cpl]
      by_cases h : (z r).1.1 = (z r).1.2
      · simp only [ne_eq, h, not_true_eq_false, ↓reduceDIte, ↓reduceIte]
        split_ifs <;> norm_num
      · simp [h]
    refine (div_le_div_of_nonneg_right (Finset.sum_le_sum fun z _ ↦ hpt_le z) hP_pos.le).trans_eq ?_
    rw [Finset.sum_comm]
    have hcoord : ∀ r : Fin m,
        (∑ z : PSpace, if (z r).1.1 = (z r).1.2 then (1 : ℝ) else 0) =
          (Fintype.card PSpace : ℝ) / (n : ℝ) := fun r ↦ by
      let eqvR : PSpace ≃ ((Fin n × Fin n) × OD) × ({j : Fin m // j ≠ r} → (Fin n × Fin n) × OD) :=
        { toFun := fun z ↦ (z r, fun j ↦ z j.1)
          invFun := fun q j ↦ if h : j = r then q.1 else q.2 ⟨j, h⟩
          left_inv := fun z ↦ funext fun j ↦ by by_cases h : j = r <;> simp [h]
          right_inv := fun q ↦ Prod.ext (by simp) (funext fun j ↦ by simp [j.2]) }
      rw [← eqvR.symm.sum_comp, Fintype.sum_prod_type]
      have heval : ∀ pq rest, (eqvR.symm (pq, rest) r) = pq := fun pq rest ↦ by
        simp [eqvR]
      simp_rw [heval, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← Finset.mul_sum]
      have hdiag_OD : (∑ pq : (Fin n × Fin n) × OD, if pq.1.1 = pq.1.2 then (1 : ℝ) else 0) =
          (n : ℝ) * (Fintype.card OD : ℝ) := by
        have hfp : (∑ pq : (Fin n × Fin n) × OD, if pq.1.1 = pq.1.2 then (1 : ℝ) else 0) =
            ∑ p : Fin n × Fin n, ∑ _q : OD, if p.1 = p.2 then (1 : ℝ) else 0 :=
          Fintype.sum_prod_type _
        rw [hfp]
        simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [← Finset.mul_sum, mul_comm]
        congr 1
        rw [Fintype.sum_prod_type]
        simp
      rw [hdiag_OD]
      have hcard_eqv : Fintype.card PSpace =
          (n ^ 2 * Fintype.card OD) *
            Fintype.card ({j : Fin m // j ≠ r} → (Fin n × Fin n) × OD) := by
        have := Fintype.card_congr eqvR
        simpa [Fintype.card_prod, sq] using this
      have hcard_real : (Fintype.card PSpace : ℝ) =
          ((n : ℝ) ^ 2 * (Fintype.card OD : ℝ)) *
            (Fintype.card ({j : Fin m // j ≠ r} → (Fin n × Fin n) × OD) : ℝ) := by
        exact_mod_cast hcard_eqv
      rw [hcard_real]
      have hn_ne : (n : ℝ) ≠ 0 := by positivity
      field_simp [hn_ne]
    simp_rw [hcoord]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hP_pos.ne', (by positivity : (n : ℝ) ≠ 0)]
  have hpart2 : |(∫ e, ((tupleGraph n m e).deletionNumber k : ℝ) ∂μU) - meanOD| ≤
      (m : ℝ) ^ 2 / ((n : ℝ) * ((n : ℝ) - 1)) := by
    have hmeanOD_U : meanOD =
        (∑ e : Fin m → UndirEdge n,
          (((Finset.univ : Finset (Fin n → Fin k)).inf'
            ⟨fun _ ↦ ⟨0, hk⟩, Finset.mem_univ _⟩
            (fun col ↦ #(Finset.univ.filter fun r : Fin m ↦
              (e r).1 ∈ (⊤ : _root_.SimpleGraph (Fin n)).monoEdgeSet col)) : ℕ) : ℝ)) /
          ((Fintype.card (UndirEdge n) : ℝ) ^ m) := by
      dsimp only [meanOD]
      rw [← hpush_OD]
      congr 1
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      congr 1
      rw [minPairCost_def]
      refine Finset.inf'_congr _ rfl fun col _ ↦ ?_
      rw [pairCost_def]
      congr 1; ext r
      simp [toUndir, _root_.SimpleGraph.mk_mem_monoEdgeSet_iff, (q r).2]
    rw [hint_U, hmeanOD_U, ← sub_div, abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < (Fintype.card (UndirEdge n) : ℝ) ^ m),
      ← Finset.sum_sub_distrib]
    have hU_pos : (0 : ℝ) < (Fintype.card (UndirEdge n) : ℝ) ^ m := by positivity
    refine (div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hU_pos.le).trans ?_
    have hpt2 : ∀ e : Fin m → UndirEdge n,
        |((tupleGraph n m e).deletionNumber k : ℝ) -
          (((Finset.univ : Finset (Fin n → Fin k)).inf'
            ⟨fun _ ↦ ⟨0, hk⟩, Finset.mem_univ _⟩
            (fun col ↦ #(Finset.univ.filter fun r : Fin m ↦
              (e r).1 ∈ (⊤ : _root_.SimpleGraph (Fin n)).monoEdgeSet col)) : ℕ) : ℝ)| ≤
          (#(Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 < p.2 ∧ e p.1 = e p.2) : ℝ) := by
      intro e
      let G := tupleGraph n m e
      let multCost : (Fin n → Fin k) → ℕ := fun col ↦
        #(Finset.univ.filter fun r : Fin m ↦
          (e r).1 ∈ (⊤ : _root_.SimpleGraph (Fin n)).monoEdgeSet col)
      let MCost : ℕ := (Finset.univ : Finset (Fin n → Fin k)).inf'
        ⟨fun _ ↦ ⟨0, hk⟩, Finset.mem_univ _⟩ multCost
      change |(G.deletionNumber k : ℝ) - (MCost : ℝ)| ≤ _
      have hmono_img : ∀ col : Fin n → Fin k,
          (G.monoEdgeSet col).ncard =
            #((Finset.univ.filter fun r : Fin m ↦
              (e r).1 ∈ (⊤ : _root_.SimpleGraph (Fin n)).monoEdgeSet col).image
              (fun r ↦ (e r).1)) := by
        intro col
        rw [← Set.ncard_coe_finset]
        congr 1
        ext z
        induction z using Sym2.ind with | _ u v =>
        simp only [Finset.coe_image, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_image,
          Set.mem_ofPred_eq, _root_.SimpleGraph.mk_mem_monoEdgeSet_iff]
        constructor
        · rintro ⟨hadj, hcol⟩
          have hz : s(u, v) ∈ G.edgeSet := hadj
          rw [edgeSet_tupleGraph] at hz
          obtain ⟨r, hr⟩ := hz
          dsimp only at hr
          refine ⟨r, ?_, hr⟩
          rw [hr, _root_.SimpleGraph.mk_mem_monoEdgeSet_iff]
          exact ⟨G.ne_of_adj hadj, hcol⟩
        · rintro ⟨r, hmem, hr⟩
          rw [hr, _root_.SimpleGraph.mk_mem_monoEdgeSet_iff] at hmem
          have hz : s(u, v) ∈ G.edgeSet := by rw [edgeSet_tupleGraph]; exact ⟨r, hr⟩
          exact ⟨hz, hmem.2⟩
      have hle_M : G.deletionNumber k ≤ MCost := by
        obtain ⟨col, -, hcol⟩ := Finset.exists_mem_eq_inf'
          ⟨(fun _ : Fin n ↦ (⟨0, hk⟩ : Fin k)), Finset.mem_univ _⟩ multCost
        have hdel : G.deletionNumber k ≤ (G.monoEdgeSet col).ncard := by
          rw [G.deletionNumber_eq_sInf_monoEdgeSet_ncard]
          exact Nat.sInf_le ⟨col, rfl⟩
        refine hdel.trans ?_
        change (G.monoEdgeSet col).ncard ≤
          (Finset.univ : Finset (Fin n → Fin k)).inf'
            ⟨fun _ ↦ ⟨0, hk⟩, Finset.mem_univ _⟩ multCost
        rw [hcol, hmono_img col]
        exact Finset.card_image_le
      have hM_le : MCost ≤ G.deletionNumber k +
          #(Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 < p.2 ∧ e p.1 = e p.2) := by
        have hne_s :
            {c_val : ℕ | ∃ col : Fin n → Fin k, (G.monoEdgeSet col).ncard = c_val}.Nonempty :=
          ⟨_, fun _ ↦ ⟨0, hk⟩, rfl⟩
        obtain ⟨col, hcol⟩ := Nat.sInf_mem hne_s
        rw [← G.deletionNumber_eq_sInf_monoEdgeSet_ncard] at hcol
        refine (Finset.inf'_le _ (Finset.mem_univ col)).trans ?_
        rw [← hcol, hmono_img col]
        have hdup := card_sub_card_image_le_dupPairs
          (Finset.univ.filter fun r : Fin m ↦
            (e r).1 ∈ (⊤ : _root_.SimpleGraph (Fin n)).monoEdgeSet col)
          (fun r ↦ (e r).1)
        have hsub_dup : (Finset.univ.filter fun p : Fin m × Fin m ↦
            p.1 < p.2 ∧ (e p.1).1 = (e p.2).1) =
            (Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 < p.2 ∧ e p.1 = e p.2) := by
          ext p; simp [Subtype.ext_iff]
        rw [hsub_dup] at hdup
        exact hdup
      have h1r : (G.deletionNumber k : ℝ) ≤ (MCost : ℝ) := by exact_mod_cast hle_M
      have h2r : (MCost : ℝ) ≤ (G.deletionNumber k : ℝ) +
          (#(Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 < p.2 ∧ e p.1 = e p.2) : ℝ) := by
        exact_mod_cast hM_le
      rw [abs_sub_le_iff]
      constructor <;> linarith
    refine (div_le_div_of_nonneg_right (Finset.sum_le_sum fun e _ ↦ hpt2 e) hU_pos.le).trans ?_
    have hsum_dup : (∑ e : Fin m → UndirEdge n,
        (#(Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 < p.2 ∧ e p.1 = e p.2) : ℝ)) =
        (m.choose 2 : ℝ) * ((Fintype.card (UndirEdge n) : ℝ) ^ m) /
          (Fintype.card (UndirEdge n) : ℝ) := by
      simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter, Nat.cast_sum, Nat.cast_ite,
        Nat.cast_one, Nat.cast_zero]
      rw [Finset.sum_comm]
      have hpair : ∀ p : Fin m × Fin m, p.1 < p.2 →
          (∑ e : Fin m → UndirEdge n, if e p.1 = e p.2 then (1 : ℝ) else 0) =
            ((Fintype.card (UndirEdge n) : ℝ) ^ m) / (Fintype.card (UndirEdge n) : ℝ) := by
        intro p hp
        have hne_p : p.1 ≠ p.2 := hp.ne
        let eqv1 : (Fin m → UndirEdge n) ≃
            UndirEdge n × ({j : Fin m // j ≠ p.1} → UndirEdge n) :=
          { toFun := fun e ↦ (e p.1, fun j ↦ e j.1)
            invFun := fun q j ↦ if h : j = p.1 then q.1 else q.2 ⟨j, h⟩
            left_inv := fun e ↦ funext fun j ↦ by by_cases h : j = p.1 <;> simp [h]
            right_inv := fun q ↦ Prod.ext (by simp) (funext fun j ↦ by simp [j.2]) }
        rw [← eqv1.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
        have hone : ∀ rest : {j : Fin m // j ≠ p.1} → UndirEdge n,
            (∑ x : UndirEdge n,
              if eqv1.symm (x, rest) p.1 = eqv1.symm (x, rest) p.2 then (1 : ℝ) else 0) = 1 := by
          intro rest
          have h1 : ∀ x, eqv1.symm (x, rest) p.1 = x := fun x ↦ by simp [eqv1]
          have h2 : ∀ x, eqv1.symm (x, rest) p.2 = rest ⟨p.2, hne_p.symm⟩ := fun x ↦ by
            simp [eqv1, hne_p.symm]
          simp_rw [h1, h2]
          simp
        simp_rw [hone]
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        have hcard_split : Fintype.card (Fin m → UndirEdge n) =
            Fintype.card (UndirEdge n) * Fintype.card ({j : Fin m // j ≠ p.1} → UndirEdge n) := by
          simpa [Fintype.card_prod] using Fintype.card_congr eqv1
        have hcr : ((Fintype.card (UndirEdge n) : ℝ) ^ m) =
            (Fintype.card (UndirEdge n) : ℝ) *
              (Fintype.card ({j : Fin m // j ≠ p.1} → UndirEdge n) : ℝ) := by
          have : Fintype.card (Fin m → UndirEdge n) = (Fintype.card (UndirEdge n)) ^ m := by
            simp [Fintype.card_pi]
          exact_mod_cast this.symm.trans hcard_split
        rw [hcr]
        have hU0 : (Fintype.card (UndirEdge n) : ℝ) ≠ 0 := by positivity
        field_simp [hU0]
      have hrewrite : ∀ p : Fin m × Fin m,
          (∑ e : Fin m → UndirEdge n,
            if p.1 < p.2 ∧ e p.1 = e p.2 then (1 : ℝ) else 0) =
            if p.1 < p.2 then
              ((Fintype.card (UndirEdge n) : ℝ) ^ m) / (Fintype.card (UndirEdge n) : ℝ)
            else 0 := fun p ↦ by
        by_cases hp : p.1 < p.2
        · simp only [hp, true_and, ↓reduceIte]; exact hpair p hp
        · simp [hp]
      simp_rw [hrewrite]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_div_assoc']
      congr 2
      have hlt_card : #(Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 < p.2) = m.choose 2 := by
        have hm_c : m = #(Finset.univ : Finset (Fin m)) := by simp
        conv_rhs => rw [hm_c, ← Finset.card_powersetCard 2 (Finset.univ : Finset (Fin m))]
        refine Finset.card_bij (fun p _ ↦ {p.1, p.2})
          (fun p hp ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
            Finset.card_pair (Finset.mem_filter.mp hp).2.ne⟩)
          (fun p₁ hp₁ p₂ hp₂ heq ↦ by
            have h1 := (Finset.mem_filter.mp hp₁).2
            have h2 := (Finset.mem_filter.mp hp₂).2
            have hm1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin m)) := heq ▸ Finset.mem_insert_self _ _
            have hm2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin m)) :=
              heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
            rcases hm1 with hfst | hbad
            · rcases hm2 with hbad2 | hsnd
              · exact absurd (hfst.trans hbad2.symm) h1.ne
              · exact Prod.ext hfst hsnd
            · rcases hm2 with hbad2 | hsnd
              · exact absurd (h1.trans (hbad2 ▸ h2)) (hbad ▸ lt_irrefl _)
              · exact absurd (hbad.trans hsnd.symm) h1.ne)
          (fun S hS ↦ by
            obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hS).2
            rcases lt_or_gt_of_ne hab with hlt | hgt
            · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
            · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩,
                Finset.pair_comm b a⟩)
      exact_mod_cast hlt_card
    rw [hsum_dup]
    have hU0 : (Fintype.card (UndirEdge n) : ℝ) ≠ 0 := by positivity
    have hsimpl : (m.choose 2 : ℝ) * ((Fintype.card (UndirEdge n) : ℝ) ^ m) /
        (Fintype.card (UndirEdge n) : ℝ) / ((Fintype.card (UndirEdge n) : ℝ) ^ m) =
        (m.choose 2 : ℝ) / (Fintype.card (UndirEdge n) : ℝ) := by
      field_simp [hU0, hU_pos.ne']
    rw [hsimpl, hcard_U, Nat.cast_choose_two, Nat.cast_choose_two]
    have hn_r : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hden_pos : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
    have h1 : ((m : ℝ) * ((m : ℝ) - 1) / 2) / ((n : ℝ) * ((n : ℝ) - 1) / 2) =
        ((m : ℝ) * ((m : ℝ) - 1)) / ((n : ℝ) * ((n : ℝ) - 1)) := by
      field_simp [hden_pos.ne']
    rw [h1]
    refine div_le_div_of_nonneg_right ?_ hden_pos.le
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · simp
    · have : (1 : ℝ) ≤ m := by exact_mod_cast hm_pos
      nlinarith
  linarith [abs_sub_le (∫ e, ((tupleGraph n m e).deletionNumber k : ℝ) ∂μU) meanOD
    (meanPairCost k hk n m)]

private lemma uniformRandom_real_mul_injective_prob {n m : ℕ} (hn : 2 ≤ n)
    (hm : m ≤ n.choose 2) (B : Set (_root_.SimpleGraph (Fin n))) :
    let μU : Measure (Fin m → UndirEdge n) :=
      Measure.pi fun _ : Fin m ↦ ProbabilityTheory.uniformOn Set.univ
    μU.real {e | Function.Injective e} * (_root_.SimpleGraph.uniformRandom (Fin n) m).real B =
      μU.real {e | Function.Injective e ∧ tupleGraph n m e ∈ B} := by
  classical
  intro μU
  have hcard_U : Fintype.card (UndirEdge n) = n.choose 2 := by
    simpa using (Sym2.card_subtype_not_diag (α := Fin n))
  rw [uniformPi_real_apply hn m, uniformPi_real_apply hn m,
    _root_.SimpleGraph.uniformRandom_real_apply, Fintype.card_fin]
  have hinj_ncard : ({e : Fin m → UndirEdge n | Function.Injective e}).ncard =
      m.factorial * (n.choose 2).choose m := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    let eqvEmb : ↥{e : Fin m → UndirEdge n | Function.Injective e} ≃ (Fin m ↪ UndirEdge n) :=
      { toFun := fun e ↦ ⟨e.1, e.2⟩
        invFun := fun f ↦ ⟨f, f.injective⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr eqvEmb, Fintype.card_embedding_eq, Fintype.card_fin, hcard_U,
      Nat.descFactorial_eq_factorial_mul_choose]
  have hB_ncard :
      ({e : Fin m → UndirEdge n | Function.Injective e ∧ tupleGraph n m e ∈ B}).ncard =
        m.factorial * {G ∈ B | G.edgeSet.ncard = m}.ncard := by
    let BG := (Set.toFinite {G ∈ B | G.edgeSet.ncard = m}).toFinset
    let IB := (Set.toFinite {e : Fin m → UndirEdge n |
      Function.Injective e ∧ tupleGraph n m e ∈ B}).toFinset
    rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _),
      Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
    change #IB = m.factorial * #BG
    have hmaps : ∀ e ∈ IB, tupleGraph n m e ∈ BG := by
      intro e he
      have he' : Function.Injective e ∧ tupleGraph n m e ∈ B := (Set.Finite.mem_toFinset _).mp he
      refine (Set.Finite.mem_toFinset _).mpr ⟨he'.2, ?_⟩
      rw [edgeSet_tupleGraph]
      have hinj_val : Function.Injective (fun r : Fin m ↦ (e r).1) :=
        Subtype.val_injective.comp he'.1
      rw [← Set.image_univ, Set.ncard_image_of_injective _ hinj_val, Set.ncard_univ,
        Nat.card_fin]
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    have hfib_G : ∀ G₀ ∈ BG, #(IB.filter fun e ↦ tupleGraph n m e = G₀) = m.factorial := by
      intro G₀ hG₀
      obtain ⟨hG₀_B, hG₀_card⟩ := (Set.Finite.mem_toFinset _).mp hG₀
      let EG : Set (UndirEdge n) := {u : UndirEdge n | u.1 ∈ G₀.edgeSet}
      have hEG_card : Fintype.card EG = m := by
        have hnc : EG.ncard = m := by
          rw [← hG₀_card]
          have himg : Subtype.val '' EG = G₀.edgeSet := by
            ext z; simp only [EG, Set.mem_image, Set.mem_ofPred_eq, Subtype.exists]
            exact ⟨fun ⟨w, _, hw2, heq⟩ ↦ heq ▸ hw2,
              fun hz ↦ ⟨z, G₀.not_isDiag_of_mem_edgeSet hz, hz, rfl⟩⟩
          rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]
        rwa [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card] at hnc
      have hφ_graph : ∀ φ : Fin m ≃ EG, tupleGraph n m (fun r ↦ (φ r).1) = G₀ := fun φ ↦ by
        rw [← _root_.SimpleGraph.edgeSet_inj, edgeSet_tupleGraph]
        ext z
        simp only [Set.mem_range]
        exact ⟨fun ⟨r, hr⟩ ↦ hr ▸ (φ r).2, fun hz ↦ by
          let uz : EG := ⟨⟨z, G₀.not_isDiag_of_mem_edgeSet hz⟩, hz⟩
          exact ⟨φ.symm uz, by simp [uz]⟩⟩
      have hφ_mem : ∀ φ : Fin m ≃ EG,
          (fun r ↦ (φ r).1) ∈ IB.filter (fun e ↦ tupleGraph n m e = G₀) := fun φ ↦
        Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr
          ⟨Subtype.val_injective.comp φ.injective, (hφ_graph φ) ▸ hG₀_B⟩, hφ_graph φ⟩
      let eqvBij : (Fin m ≃ EG) ≃ {e // e ∈ IB.filter fun e ↦ tupleGraph n m e = G₀} :=
        { toFun := fun φ ↦ ⟨fun r ↦ (φ r).1, hφ_mem φ⟩
          invFun := fun e ↦ Equiv.ofBijective
            (fun r ↦ ⟨e.1 r, by
              have hG_eq : tupleGraph n m e.1 = G₀ := (Finset.mem_filter.mp e.2).2
              have hmem : (e.1 r).1 ∈ (tupleGraph n m e.1).edgeSet := by
                rw [edgeSet_tupleGraph]; exact ⟨r, rfl⟩
              change (e.1 r).1 ∈ G₀.edgeSet
              exact (congrArg _root_.SimpleGraph.edgeSet hG_eq) ▸ hmem⟩)
            ((Fintype.bijective_iff_injective_and_card _).mpr
              ⟨fun r₁ r₂ h ↦ ((Set.Finite.mem_toFinset _).mp
                  (Finset.mem_filter.mp e.2).1).1 (congrArg Subtype.val h),
                by rw [Fintype.card_fin, hEG_card]⟩)
          left_inv := fun φ ↦ by ext r; rfl
          right_inv := fun e ↦ by ext r; rfl }
      rw [← Fintype.card_coe, ← Fintype.card_congr eqvBij,
        Fintype.card_equiv (Fintype.equivOfCardEq (by rw [Fintype.card_fin, hEG_card])),
        Fintype.card_fin]
    rw [Finset.sum_congr rfl hfib_G, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [hinj_ncard, hB_ncard]
  have hchoose_pos : (((n.choose 2).choose m : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hm).ne'
  have hpow_pos : ((n.choose 2 : ℝ) ^ m) ≠ 0 := by
    have : 0 < n.choose 2 := Nat.choose_pos hn
    positivity
  push_cast
  field_simp [hchoose_pos, hpow_pos]

private lemma exp_neg_two_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have hquad : 1 + 2 * x + (2 * x) ^ 2 / 2 ≤ Real.exp (2 * x) := by
    simpa [Finset.sum_range_succ, Nat.factorial] using Real.sum_le_exp_of_nonneg (by linarith) 3
  have hmul : 1 ≤ (1 - x) * Real.exp (2 * x) := by
    have h1x : 0 ≤ 1 - x := by linarith
    calc (1 : ℝ) ≤ 1 + x * (1 - 2 * x ^ 2) := by nlinarith
      _ = (1 - x) * (1 + 2 * x + (2 * x) ^ 2 / 2) := by ring
      _ ≤ (1 - x) * Real.exp (2 * x) := mul_le_mul_of_nonneg_left hquad h1x
  have hexp_inv : Real.exp (-2 * x) * Real.exp (2 * x) = 1 := by
    rw [← Real.exp_add]; simp
  have hpos : 0 < Real.exp (-2 * x) := Real.exp_pos _
  nlinarith

private lemma prob_injective_ge_exp {n m : ℕ} {d : ℝ} (hn : 2 ≤ n)
    (hm_half : 2 * m ≤ n.choose 2) (hm_le : (m : ℝ) ≤ d * (n : ℝ) / 2)
    (h_n_ge : 4 ≤ n) :
    let μU : Measure (Fin m → UndirEdge n) :=
      Measure.pi fun _ : Fin m ↦ ProbabilityTheory.uniformOn Set.univ
    Real.exp (-(d ^ 2)) ≤ μU.real {e | Function.Injective e} := by
  classical
  intro μU
  set M := n.choose 2
  have hM_pos : 0 < M := Nat.choose_pos hn
  have hM_r_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
  have hcard_U : Fintype.card (UndirEdge n) = M := by
    dsimp only [M]; simpa using (Sym2.card_subtype_not_diag (α := Fin n))
  have hmeas_inj : μU.real {e | Function.Injective e} =
      (M.descFactorial m : ℝ) / ((M : ℝ) ^ m) := by
    rw [uniformPi_real_apply hn m]
    congr 1
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    let eqvEmb : ↥{e : Fin m → UndirEdge n | Function.Injective e} ≃ (Fin m ↪ UndirEdge n) :=
      { toFun := fun e ↦ ⟨e.1, e.2⟩
        invFun := fun f ↦ ⟨f, f.injective⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr eqvEmb, Fintype.card_embedding_eq, Fintype.card_fin, hcard_U]
  rw [hmeas_inj]
  have hprod_desc : ∀ r : ℕ, r ≤ M →
      (M.descFactorial r : ℝ) / ((M : ℝ) ^ r) =
        ∏ j ∈ Finset.range r, (1 - (j : ℝ) / (M : ℝ)) := by
    intro r
    induction r with
    | zero => intro _; simp
    | succ j ih =>
      intro hjM
      have hj_lt : j < M := Nat.lt_of_succ_le hjM
      rw [Nat.descFactorial_succ, pow_succ, Finset.prod_range_succ, ← ih hj_lt.le]
      push_cast
      rw [Nat.cast_sub hj_lt.le]
      field_simp [hM_r_pos.ne']
  rw [hprod_desc m (by omega)]
  have hprod_ge : ∏ j ∈ Finset.range m, Real.exp (-2 * ((j : ℝ) / (M : ℝ))) ≤
      ∏ j ∈ Finset.range m, (1 - (j : ℝ) / (M : ℝ)) := by
    gcongr with j hj
    have hj_lt : j < m := Finset.mem_range.mp hj
    have hj_half : (j : ℝ) / (M : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hM_r_pos (by norm_num)]
      have : 2 * (j : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 2 * j ≤ M)
      linarith
    exact exp_neg_two_le_one_sub (div_nonneg (Nat.cast_nonneg j) hM_r_pos.le) hj_half
  rw [← Real.exp_sum] at hprod_ge
  refine (Real.exp_le_exp.mpr ?_).trans hprod_ge
  have hsum_j : (∑ j ∈ Finset.range m, -2 * ((j : ℝ) / (M : ℝ))) =
      -((m : ℝ) * ((m : ℝ) - 1) / (M : ℝ)) := by
    have hnat_gen : ∀ k₀ : ℕ, (∑ j ∈ Finset.range k₀, (j : ℝ)) = (k₀ : ℝ) * ((k₀ : ℝ) - 1) / 2 := by
      intro k₀
      induction k₀ with
      | zero => simp
      | succ r ihr => rw [Finset.sum_range_succ, ihr]; push_cast; ring
    have hrw : (∑ j ∈ Finset.range m, -2 * ((j : ℝ) / (M : ℝ))) =
        (-2 / (M : ℝ)) * ∑ j ∈ Finset.range m, (j : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hrw, hnat_gen m]
    field_simp [hM_r_pos.ne']
  rw [hsum_j, neg_le_neg_iff, div_le_iff₀ hM_r_pos]
  have hM_ge : (n : ℝ) ^ 2 / 4 ≤ M := by
    dsimp [M]
    rw [Nat.cast_choose_two]
    have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast h_n_ge
    nlinarith
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp only [CharP.cast_eq_zero, zero_sub, mul_neg, mul_one, neg_zero]
    positivity
  · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm_pos
    have hsq_m : (m : ℝ) * ((m : ℝ) - 1) ≤ (m : ℝ) ^ 2 := by nlinarith
    have hm2_le : (m : ℝ) ^ 2 ≤ d ^ 2 * (n : ℝ) ^ 2 / 4 := by
      have hn_pos : (0 : ℝ) < n := by positivity
      have hd_nn : 0 ≤ d := by nlinarith
      nlinarith [sq_nonneg (d * (n : ℝ) / 2 - (m : ℝ))]
    nlinarith

/-! ### 2. Subcritical `ψ(1/2) = 0` and Scaling Limit Theorem -/

private lemma HasPseudoforestDensity.colorable_three {V : Type*} [Finite V]
    {G : _root_.SimpleGraph V} (hG : G.HasPseudoforestDensity) : G.Colorable 3 := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hdeg2 : G.IsSubgraphDegenerate 2 := by
    rw [_root_.SimpleGraph.isSubgraphDegenerate_iff_forall_induce]
    intro S hSne
    by_contra! hall
    have hsum : 3 * #S ≤ ∑ v : (S : Set V), (G.induce (S : Set V)).degree v := by
      calc 3 * #S = ∑ _v : (S : Set V), 3 := by simp [mul_comm]
        _ ≤ ∑ v : (S : Set V), (G.induce (S : Set V)).degree v :=
            Finset.sum_le_sum fun v _ ↦ hall v
    have hhand := (G.induce (S : Set V)).sum_degrees_eq_twice_card_edges
    have hedge_le : #(G.induce (S : Set V)).edgeFinset ≤ #S := by
      rw [← Set.ncard_coe_finset, _root_.SimpleGraph.coe_edgeFinset]
      exact hG S
    have hcard_pos : 0 < #S := hSne.card_pos
    omega
  exact hdeg2.colorable_of_finite

private lemma uniformRandom_real_mono_edges_of_isUpperSet {V : Type*} [Fintype V]
    {m₁ m₂ : ℕ} (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ (Fintype.card V).choose 2)
    {B : Set (_root_.SimpleGraph V)} (hB : IsUpperSet B) :
    (_root_.SimpleGraph.uniformRandom V m₁).real B ≤
      (_root_.SimpleGraph.uniformRandom V m₂).real B := by
  classical
  set M := (Fintype.card V).choose 2
  rw [_root_.SimpleGraph.uniformRandom_real_apply, _root_.SimpleGraph.uniformRandom_real_apply]
  let S₁ := (Set.toFinite {G ∈ B | G.edgeSet.ncard = m₁}).toFinset
  let S₂ := (Set.toFinite {G ∈ B | G.edgeSet.ncard = m₂}).toFinset
  let U : Finset (Sym2 V) := Finset.univ.filter (¬ ·.IsDiag)
  have hU_card : #U = M := by
    rw [← Fintype.card_of_subtype U (p := fun x ↦ ¬ x.IsDiag) (fun x ↦ by simp [U]),
      Sym2.card_subtype_not_diag]
  let pairs := (S₁ ×ˢ S₂).filter fun p ↦ p.1 ≤ p.2
  have hleft : #S₁ * (M - m₁).choose (m₂ - m₁) ≤ #pairs := by
    have hfib1 : ∀ G₁ ∈ S₁,
        (M - m₁).choose (m₂ - m₁) ≤ #(S₂.filter fun G₂ ↦ G₁ ≤ G₂) := by
      intro G₁ hG₁
      obtain ⟨hG₁_B, hG₁_m⟩ := (Set.Finite.mem_toFinset _).mp hG₁
      let rem : Finset (Sym2 V) := U \ G₁.edgeFinset
      have hsub_U : G₁.edgeFinset ⊆ U := fun e he ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          G₁.not_isDiag_of_mem_edgeSet (_root_.SimpleGraph.mem_edgeFinset.mp he)⟩
      have hG₁_fin : #G₁.edgeFinset = m₁ := by
        rw [← Set.ncard_coe_finset, _root_.SimpleGraph.coe_edgeFinset, hG₁_m]
      have hrem_card : #rem = M - m₁ := by
        rw [Finset.card_sdiff_of_subset hsub_U, hU_card, hG₁_fin]
      rw [← hrem_card, ← Finset.card_powersetCard (m₂ - m₁) rem]
      refine Finset.card_le_card_of_injOn
        (fun A ↦ _root_.SimpleGraph.fromEdgeSet
          ((G₁.edgeFinset ∪ A : Finset (Sym2 V)) : Set (Sym2 V)))
        (fun A hA ↦ ?_) (fun A₁ hA₁ A₂ hA₂ heq ↦ ?_)
      · obtain ⟨hA_rem, hA_card⟩ := Finset.mem_powersetCard.mp hA
        have hdisj_A : Disjoint G₁.edgeFinset A :=
          Finset.disjoint_left.mpr fun e heG heA ↦ (Finset.mem_sdiff.mp (hA_rem heA)).2 heG
        have hno_diag : Disjoint ((G₁.edgeFinset ∪ A : Finset (Sym2 V)) : Set (Sym2 V))
            Sym2.diagSet := by
          rw [Set.disjoint_left]
          intro e he hdiag
          rcases Finset.mem_union.mp he with heG | heA
          · exact (Finset.mem_filter.mp (hsub_U heG)).2 hdiag
          · exact (Finset.mem_filter.mp (Finset.sdiff_subset (hA_rem heA))).2 hdiag
        let G₂ := _root_.SimpleGraph.fromEdgeSet
          ((G₁.edgeFinset ∪ A : Finset (Sym2 V)) : Set (Sym2 V))
        have hG₂_edges : G₂.edgeSet = ((G₁.edgeFinset ∪ A : Finset (Sym2 V)) : Set (Sym2 V)) := by
          rw [_root_.SimpleGraph.edgeSet_fromEdgeSet, hno_diag.sdiff_eq_left]
        have hle12 : G₁ ≤ G₂ := by
          rw [← _root_.SimpleGraph.edgeSet_subset_edgeSet, hG₂_edges]
          intro e he
          exact Finset.mem_coe.mpr
            (Finset.mem_union_left _ (_root_.SimpleGraph.mem_edgeFinset.mpr he))
        have hG₂_ncard : G₂.edgeSet.ncard = m₂ := by
          rw [hG₂_edges, Set.ncard_coe_finset, Finset.card_union_of_disjoint hdisj_A,
            hG₁_fin, hA_card]
          omega
        exact Finset.mem_filter.mpr
          ⟨(Set.Finite.mem_toFinset _).mpr ⟨hB hle12 hG₁_B, hG₂_ncard⟩, hle12⟩
      · obtain ⟨hA₁_rem, _⟩ := Finset.mem_powersetCard.mp hA₁
        obtain ⟨hA₂_rem, _⟩ := Finset.mem_powersetCard.mp hA₂
        have hno : ∀ A : Finset (Sym2 V), A ⊆ rem →
            Disjoint ((G₁.edgeFinset ∪ A : Finset (Sym2 V)) : Set (Sym2 V)) Sym2.diagSet :=
          fun A hAr ↦ Set.disjoint_left.mpr fun e he hd ↦ by
            rcases Finset.mem_union.mp he with h | h
            · exact (Finset.mem_filter.mp (hsub_U h)).2 hd
            · exact (Finset.mem_filter.mp (Finset.sdiff_subset (hAr h))).2 hd
        have hed := congrArg _root_.SimpleGraph.edgeSet heq
        rw [_root_.SimpleGraph.edgeSet_fromEdgeSet, _root_.SimpleGraph.edgeSet_fromEdgeSet,
          (hno A₁ hA₁_rem).sdiff_eq_left, (hno A₂ hA₂_rem).sdiff_eq_left, Finset.coe_inj] at hed
        ext e; constructor <;> intro he
        · exact (Finset.mem_union.mp (hed ▸ Finset.mem_union_right _ he)).resolve_left
            (Finset.mem_sdiff.mp (hA₁_rem he)).2
        · exact (Finset.mem_union.mp (hed.symm ▸ Finset.mem_union_right _ he)).resolve_left
            (Finset.mem_sdiff.mp (hA₂_rem he)).2
    have hpairs_sum : #pairs = ∑ G₁ ∈ S₁, #(S₂.filter fun G₂ ↦ G₁ ≤ G₂) := by
      dsimp only [pairs]; rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [hpairs_sum]
    calc #S₁ * (M - m₁).choose (m₂ - m₁)
        = ∑ _G₁ ∈ S₁, (M - m₁).choose (m₂ - m₁) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ G₁ ∈ S₁, #(S₂.filter fun G₂ ↦ G₁ ≤ G₂) := Finset.sum_le_sum hfib1
  have hright : #pairs ≤ #S₂ * m₂.choose m₁ := by
    have hfib2 : ∀ G₂ ∈ S₂, #(S₁.filter fun G₁ ↦ G₁ ≤ G₂) ≤ m₂.choose m₁ := fun G₂ hG₂ ↦ by
      obtain ⟨_, hG₂_m⟩ := (Set.Finite.mem_toFinset _).mp hG₂
      have hG₂_fin : #G₂.edgeFinset = m₂ := by
        rw [← Set.ncard_coe_finset, _root_.SimpleGraph.coe_edgeFinset, hG₂_m]
      rw [← hG₂_fin, ← Finset.card_powersetCard m₁ G₂.edgeFinset]
      refine Finset.card_le_card_of_injOn (fun G₁ ↦ G₁.edgeFinset) (fun G₁ hG₁ ↦ ?_)
        (fun _ _ _ _ h ↦ _root_.SimpleGraph.edgeFinset_inj.mp h)
      obtain ⟨hG₁_S₁, hle⟩ := Finset.mem_filter.mp hG₁
      refine Finset.mem_powersetCard.mpr ⟨_root_.SimpleGraph.edgeFinset_mono hle, ?_⟩
      rw [← Set.ncard_coe_finset, _root_.SimpleGraph.coe_edgeFinset,
        ((Set.Finite.mem_toFinset _).mp hG₁_S₁).2]
    have hpairs_sum2 : #pairs = ∑ G₂ ∈ S₂, #(S₁.filter fun G₁ ↦ G₁ ≤ G₂) := by
      dsimp only [pairs]; rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product_right]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [hpairs_sum2]
    exact (Finset.sum_le_sum hfib2).trans_eq (by rw [Finset.sum_const, smul_eq_mul])
  have hid := Nat.choose_mul (n := M) hm₁₂
  rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _),
    Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
  have hc1_pos : (0 : ℝ) < (M.choose m₁ : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (hm₁₂.trans hm₂))
  have hc2_pos : (0 : ℝ) < (M.choose m₂ : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hm₂)
  rw [div_le_div_iff₀ hc1_pos hc2_pos]
  have hnat_ineq : #S₁ * (M.choose m₂ * m₂.choose m₁) ≤ #S₂ * (m₂.choose m₁ * M.choose m₁) := by
    rw [hid]
    calc #S₁ * (M.choose m₁ * (M - m₁).choose (m₂ - m₁))
        = (#S₁ * (M - m₁).choose (m₂ - m₁)) * M.choose m₁ := by ring
      _ ≤ (#S₂ * m₂.choose m₁) * M.choose m₁ :=
          Nat.mul_le_mul_right _ (hleft.trans hright)
      _ = #S₂ * (m₂.choose m₁ * M.choose m₁) := by ring
  have hreal_ineq : (#S₁ : ℝ) * ((M.choose m₂ : ℝ) * (m₂.choose m₁ : ℝ)) ≤
      (#S₂ : ℝ) * ((m₂.choose m₁ : ℝ) * (M.choose m₁ : ℝ)) := by exact_mod_cast hnat_ineq
  have hm21_pos : (0 : ℝ) < (m₂.choose m₁ : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hm₁₂)
  nlinarith

private lemma binomialRandom_disintegrate_ge {V : Type*} [Fintype V]
    (q : unitInterval) {m₀ : ℕ} (_hm₀ : m₀ ≤ (Fintype.card V).choose 2)
    {B : Set (_root_.SimpleGraph V)} (hB : IsUpperSet B) :
    (_root_.SimpleGraph.uniformRandom V m₀).real B *
        (G(V, q)).real {G : _root_.SimpleGraph V | m₀ ≤ G.edgeSet.ncard} ≤
      (G(V, q)).real B := by
  set M := (Fintype.card V).choose 2
  let E_ge : Set (_root_.SimpleGraph V) := {G | m₀ ≤ G.edgeSet.ncard}
  rw [_root_.SimpleGraph.binomialRandom_real_apply_eq_sum_uniformRandom q E_ge,
    _root_.SimpleGraph.binomialRandom_real_apply_eq_sum_uniformRandom q B, Finset.mul_sum]
  refine Finset.sum_le_sum fun m hm ↦ ?_
  have hm_le : m ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hw_nn : 0 ≤ (M.choose m : ℝ) * (q : ℝ) ^ m * (1 - (q : ℝ)) ^ (M - m) := by
    have h1 := unitInterval.nonneg q
    have h2 := unitInterval.one_sub_nonneg q
    positivity
  rw [mul_left_comm ((_root_.SimpleGraph.uniformRandom V m₀).real B)]
  refine mul_le_mul_of_nonneg_left ?_ hw_nn
  by_cases hge : m₀ ≤ m
  · have hE1 : (_root_.SimpleGraph.uniformRandom V m).real E_ge = 1 := by
      rw [_root_.SimpleGraph.uniformRandom_real_apply]
      have hset : {G ∈ E_ge | G.edgeSet.ncard = m} = {G | G.edgeSet.ncard = m} := by
        ext G; simp only [E_ge, Set.mem_ofPred_eq]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hge, h⟩⟩
      rw [hset, _root_.SimpleGraph.ncard_setOf_edgeSet_ncard_eq]
      exact div_self (Nat.cast_ne_zero.mpr (Nat.choose_pos hm_le).ne')
    rw [hE1, mul_one]
    exact uniformRandom_real_mono_edges_of_isUpperSet hge hm_le hB
  · have hE0 : (_root_.SimpleGraph.uniformRandom V m).real E_ge = 0 := by
      rw [_root_.SimpleGraph.uniformRandom_real_apply]
      have hset : {G ∈ E_ge | G.edgeSet.ncard = m} = ∅ := by
        ext G; simp only [E_ge, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
          iff_false, not_and]
        intro h1 h2; omega
      simp [hset]
    rw [hE0, mul_zero]
    exact measureReal_nonneg

/-- **Bayati–Gamarnik–Tetali scaling limit and positivity threshold**: for every `k ≥ 3`, there
exist a continuous scaling function `ψ : ℝ → ℝ` on `(0, ∞)` and `dStar > 0` with `ψ = 0` on
`(0, dStar]`, `ψ > 0` on `(dStar, ∞)`, and convergence in probability of
`(G.deletionNumber k : ℝ) / n` to `ψ d` under `SimpleGraph.uniformRandom (Fin n) ⌊d * n / 2⌋₊`
for every `d > 0`. -/
theorem bayatiGamarnikTetali_deletionNumber_limit_aux {k : ℕ} (hk : 3 ≤ k) :
    ∃ (ψ : ℝ → ℝ) (dStar : ℝ),
      0 < dStar ∧
      ContinuousOn ψ (Set.Ioi 0) ∧
      (∀ d ∈ Set.Ioc 0 dStar, ψ d = 0) ∧
      (∀ d ∈ Set.Ioi dStar, 0 < ψ d) ∧
      (∀ d ∈ Set.Ioi 0, ∀ {ε : ℝ}, 0 < ε →
        Filter.Tendsto
          (fun n ↦
            (_root_.SimpleGraph.uniformRandom (Fin n) ⌊d * (n : ℝ) / 2⌋₊).real
              {G : _root_.SimpleGraph (Fin n) |
                |(G.deletionNumber k : ℝ) / (n : ℝ) - ψ d| ≤ ε})
          Filter.atTop (nhds 1)) := by
  have hk1 : 1 ≤ k := by omega
  have hfekete : ∀ d : ℝ, 0 < d →
      ∃ L ∈ Set.Icc (0 : ℝ) (d / 2),
        Tendsto (fun n : ℕ ↦ poissonCost k hk1 (d / 2) n / (n : ℝ)) atTop (𝓝 L) := by
    intro d hd
    exact Subadditive.tendsto_div_of_pos (posSubadditive_poissonCost hk1 (by positivity))
      fun n _ ↦ poissonCost_bounds hk1 (by positivity) n
  let ψ : ℝ → ℝ := fun d ↦
    if hd : 0 < d then Classical.choose (hfekete d hd) else 0
  have hψ_spec : ∀ {d : ℝ} (hd : 0 < d),
      ψ d ∈ Set.Icc (0 : ℝ) (d / 2) ∧
        Tendsto (fun n : ℕ ↦ poissonCost k hk1 (d / 2) n / (n : ℝ)) atTop (𝓝 (ψ d)) := by
    intro d hd
    dsimp only [ψ]; simp only [hd, ↓reduceDIte]
    exact Classical.choose_spec (hfekete d hd)
  have hmean_tendsto : ∀ {d : ℝ} (hd : 0 < d),
      Tendsto (fun n : ℕ ↦ meanPairCost k hk1 n ⌊d * (n : ℝ) / 2⌋₊ / (n : ℝ))
        atTop (𝓝 (ψ d)) := by
    intro d hd
    have hdiff_zero : Tendsto (fun n : ℕ ↦
        (poissonCost k hk1 (d / 2) n - meanPairCost k hk1 n ⌊d * (n : ℝ) / 2⌋₊) / (n : ℝ))
        atTop (𝓝 0) := by
      have hmaj : Tendsto (fun n : ℕ ↦
          (√(d / 2) * √((n : ℝ)⁻¹) + ((n : ℝ))⁻¹)) atTop (𝓝 0) := by
        have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
        have hsqrt : Tendsto (fun n : ℕ ↦ √((n : ℝ)⁻¹)) atTop (𝓝 0) := by
          have h0 := (Real.continuous_sqrt.tendsto 0).comp hinv
          rw [Real.sqrt_zero] at h0
          exact h0
        have h1 := (hsqrt.const_mul √(d / 2)).add hinv
        simpa only [mul_zero, add_zero] using h1
      refine squeeze_zero_norm' ?_ hmaj
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hn_pos]
      have hde := abs_poissonCost_sub_meanPairCost_le hk1 (half_pos hd) hn ⌊d * (n : ℝ) / 2⌋₊
      have hfl : |d / 2 * (n : ℝ) - (⌊d * (n : ℝ) / 2⌋₊ : ℝ)| ≤ 1 := by
        have h1 : (⌊d * (n : ℝ) / 2⌋₊ : ℝ) ≤ d * (n : ℝ) / 2 := Nat.floor_le (by positivity)
        have h2 : d * (n : ℝ) / 2 < (⌊d * (n : ℝ) / 2⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
        rw [show d / 2 * (n : ℝ) = d * (n : ℝ) / 2 by ring, abs_sub_le_iff]
        constructor <;> linarith
      calc |poissonCost k hk1 (d / 2) n - meanPairCost k hk1 n ⌊d * (n : ℝ) / 2⌋₊| / (n : ℝ)
          ≤ (√(d / 2 * (n : ℝ)) + 1) / (n : ℝ) :=
            div_le_div_of_nonneg_right (hde.trans (by linarith)) hn_pos.le
        _ = √(d / 2) * √((n : ℝ)⁻¹) + ((n : ℝ))⁻¹ := by
            rw [add_div, Real.sqrt_mul (by positivity), Real.sqrt_inv, one_div]
            congr 1
            have hs_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
            rw [mul_div_assoc]
            congr 1
            rw [div_eq_iff hn_pos.ne', eq_inv_mul_iff_mul_eq₀ hs_pos.ne',
              Real.mul_self_sqrt hn_pos.le]
    have heq : (fun n : ℕ ↦ meanPairCost k hk1 n ⌊d * (n : ℝ) / 2⌋₊ / (n : ℝ)) =
        fun n : ℕ ↦ poissonCost k hk1 (d / 2) n / (n : ℝ) -
          (poissonCost k hk1 (d / 2) n - meanPairCost k hk1 n ⌊d * (n : ℝ) / 2⌋₊) / (n : ℝ) := by
      ext n; ring
    rw [heq]
    simpa using (hψ_spec hd).2.sub hdiff_zero
  have hconv_prob : ∀ d ∈ Set.Ioi (0 : ℝ), ∀ {ε : ℝ}, 0 < ε →
      Tendsto
        (fun n ↦
          (_root_.SimpleGraph.uniformRandom (Fin n) ⌊d * (n : ℝ) / 2⌋₊).real
            {G : _root_.SimpleGraph (Fin n) |
              |(G.deletionNumber k : ℝ) / (n : ℝ) - ψ d| ≤ ε})
        atTop (𝓝 1) := by
    intro d hd ε hε
    have hd_pos : 0 < d := hd
    let expTuple : ℕ → ℝ := fun n ↦
      ∫ e, ((tupleGraph n ⌊d * (n : ℝ) / 2⌋₊ e).deletionNumber k : ℝ)
        ∂(Measure.pi fun _ : Fin ⌊d * (n : ℝ) / 2⌋₊ ↦ ProbabilityTheory.uniformOn Set.univ)
    have hexp_tendsto : Tendsto (fun n : ℕ ↦ expTuple n / (n : ℝ)) atTop (𝓝 (ψ d)) := by
      have herr_zero : Tendsto (fun n : ℕ ↦
          (expTuple n - meanPairCost k hk1 n ⌊d * (n : ℝ) / 2⌋₊) / (n : ℝ)) atTop (𝓝 0) := by
        have hmaj : Tendsto (fun n : ℕ ↦ (d / 2 + d ^ 2 / 2) * ((n : ℝ))⁻¹) atTop (𝓝 0) := by
          have h0 := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul
            (d / 2 + d ^ 2 / 2)
          rwa [mul_zero] at h0
        refine squeeze_zero_norm' ?_ hmaj
        filter_upwards [eventually_ge_atTop 2] with n hn
        have hn_pos : (0 : ℝ) < n := by positivity
        have hn_r : (2 : ℝ) ≤ n := by exact_mod_cast hn
        rw [Real.norm_eq_abs, abs_div, abs_of_pos hn_pos]
        have hb := abs_integral_tupleGraph_sub_meanPairCost_le hk1 hn ⌊d * (n : ℝ) / 2⌋₊
        set m := ⌊d * (n : ℝ) / 2⌋₊
        have hm_le : (m : ℝ) ≤ d * (n : ℝ) / 2 := Nat.floor_le (by positivity)
        have h1 : (m : ℝ) / (n : ℝ) ≤ d / 2 := by
          rw [div_le_iff₀ hn_pos]; linarith
        have h2 : (m : ℝ) ^ 2 / ((n : ℝ) * ((n : ℝ) - 1)) ≤ d ^ 2 / 2 := by
          have hden : (n : ℝ) ^ 2 / 2 ≤ (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
          have hm2 : (m : ℝ) ^ 2 ≤ d ^ 2 * (n : ℝ) ^ 2 / 4 := by
            have hm0 : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
            nlinarith [sq_nonneg (d * (n : ℝ) / 2 - (m : ℝ))]
          rw [div_le_iff₀ (by nlinarith)]
          nlinarith
        calc |expTuple n - meanPairCost k hk1 n m| / (n : ℝ)
            ≤ (d / 2 + d ^ 2 / 2) / (n : ℝ) :=
              div_le_div_of_nonneg_right (hb.trans (by linarith)) hn_pos.le
          _ = (d / 2 + d ^ 2 / 2) * ((n : ℝ))⁻¹ := div_eq_mul_inv _ _
      have heq : (fun n : ℕ ↦ expTuple n / (n : ℝ)) =
          fun n : ℕ ↦ meanPairCost k hk1 n ⌊d * (n : ℝ) / 2⌋₊ / (n : ℝ) +
            (expTuple n - meanPairCost k hk1 n ⌊d * (n : ℝ) / 2⌋₊) / (n : ℝ) := by
        ext n; ring
      rw [heq]
      simpa using (hmean_tendsto hd).add herr_zero
    have hclose_ev : ∀ᶠ n : ℕ in atTop, |expTuple n / (n : ℝ) - ψ d| ≤ ε / 2 :=
      (Metric.tendsto_nhds.mp hexp_tendsto (ε / 2) (half_pos hε)).mono fun n hn ↦ by
        rw [Real.dist_eq] at hn; exact hn.le
    let badSet : ∀ n : ℕ, Set (_root_.SimpleGraph (Fin n)) := fun n ↦
      {G | ε < |(G.deletionNumber k : ℝ) / (n : ℝ) - ψ d|}
    have hbad_zero : Tendsto (fun n : ℕ ↦
        (_root_.SimpleGraph.uniformRandom (Fin n) ⌊d * (n : ℝ) / 2⌋₊).real (badSet n))
        atTop (𝓝 0) := by
      have hmaj : Tendsto (fun n : ℕ ↦
          2 * Real.exp (d ^ 2) * Real.exp (-(ε ^ 2 / (4 * d)) * (n : ℝ))) atTop (𝓝 0) := by
        have hexp0 : Tendsto (fun n : ℕ ↦ Real.exp (-(ε ^ 2 / (4 * d)) * (n : ℝ)))
            atTop (𝓝 0) := by
          have htop : Tendsto (fun n : ℕ ↦ (ε ^ 2 / (4 * d)) * (n : ℝ)) atTop atTop :=
            Filter.Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop
          have hbot : Tendsto (fun n : ℕ ↦ -(ε ^ 2 / (4 * d)) * (n : ℝ)) atTop atBot :=
            (tendsto_neg_atTop_atBot.comp htop).congr fun _ ↦ (neg_mul _ _).symm
          exact Real.tendsto_exp_atBot.comp hbot
        have h0 := hexp0.const_mul (2 * Real.exp (d ^ 2))
        rwa [mul_zero] at h0
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hmaj
      have hN_big : ∀ᶠ n : ℕ in atTop, 4 ≤ n ∧ 2 * d + 4 ≤ (n : ℝ) ∧ 2 / d ≤ (n : ℝ) := by
        filter_upwards [eventually_ge_atTop 4,
          tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * d + 4),
          tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 / d)] with n h1 h2 h3
        exact ⟨h1, h2, h3⟩
      filter_upwards [hclose_ev, hN_big] with n hclose ⟨hn4, hnd, hn2d⟩
      have hn2 : 2 ≤ n := by omega
      have hn_pos : (0 : ℝ) < n := by positivity
      set m := ⌊d * (n : ℝ) / 2⌋₊
      have hm_le_dn : (m : ℝ) ≤ d * (n : ℝ) / 2 := Nat.floor_le (by positivity)
      have hm_pos : 1 ≤ m := Nat.le_floor (by
        have := (div_le_iff₀ hd_pos).mp hn2d; linarith)
      have hm_half_choose : 2 * m ≤ n.choose 2 := by
        have h1 : 2 * (m : ℝ) ≤ (n.choose 2 : ℝ) := by
          rw [Nat.cast_choose_two]
          nlinarith
        exact_mod_cast h1
      have hm_choose : m ≤ n.choose 2 := by omega
      let μ₀ : Measure (UndirEdge n) := ProbabilityTheory.uniformOn Set.univ
      have hU_ne : Nonempty (UndirEdge n) := by
        apply Fintype.card_pos_iff.mp
        rw [Sym2.card_subtype_not_diag, Fintype.card_fin]
        exact Nat.choose_pos hn2
      have _ : IsProbabilityMeasure μ₀ :=
        ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
      let μU : Measure (Fin m → UndirEdge n) := Measure.pi fun _ : Fin m ↦ μ₀
      have hinj_ge : Real.exp (-(d ^ 2)) ≤ μU.real {e | Function.Injective e} :=
        prob_injective_ge_exp hn2 hm_half_choose hm_le_dn hn4
      have hprod_id := uniformRandom_real_mul_injective_prob hn2 hm_choose (badSet n)
      let f : (Fin m → UndirEdge n) → ℝ := fun e ↦ ((tupleGraph n m e).deletionNumber k : ℝ)
      have hf_meas : Measurable f := Measurable.of_discrete
      have hf_bd :
          ProbabilityTheory.MartingaleConc.HasBoundedDifferences (fun _ : Fin m ↦ (2 : ℝ)) f := by
        classical
        rw [ProbabilityTheory.MartingaleConc.hasBoundedDifferences_iff_update]
        intro r e y
        have hsd := _root_.SimpleGraph.abs_deletionNumber_sub_le_ncard_symmDiff
          (tupleGraph n m (Function.update e r y)) (tupleGraph n m e) k
        have hle2 := symmDiff_tupleGraph_update_le_two e r y
        have hreal : |f (Function.update e r y) - f e| ≤
            ((symmDiff (tupleGraph n m (Function.update e r y)).edgeSet
              (tupleGraph n m e).edgeSet).ncard : ℝ) := by
          dsimp only [f]
          exact_mod_cast hsd
        exact hreal.trans (by exact_mod_cast hle2)
      have hsub_mcd :
          {e : Fin m → UndirEdge n | Function.Injective e ∧ tupleGraph n m e ∈ badSet n} ⊆
            {e : Fin m → UndirEdge n | (ε / 2) * (n : ℝ) ≤ |f e - ∫ y, f y ∂μU|} := by
        intro e ⟨_, he_bad⟩
        change ε < |f e / (n : ℝ) - ψ d| at he_bad
        change (ε / 2) * (n : ℝ) ≤ |f e - expTuple n|
        have htri : |f e / (n : ℝ) - ψ d| ≤
            |f e / (n : ℝ) - expTuple n / (n : ℝ)| + |expTuple n / (n : ℝ) - ψ d| :=
          abs_sub_le _ _ _
        have hgt : ε / 2 ≤ |f e / (n : ℝ) - expTuple n / (n : ℝ)| := by linarith
        rw [← sub_div, abs_div, abs_of_pos hn_pos, le_div_iff₀ hn_pos] at hgt
        exact hgt
      have hmcd := ProbabilityTheory.MartingaleConc.mcdiarmid_pi_abs_ge
        (fun _ : Fin m ↦ μ₀) hf_meas hf_bd (t := (ε / 2) * (n : ℝ)) (by positivity)
      have hsum_c : (∑ _i : Fin m, (2 : ℝ) ^ 2) = 4 * (m : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      rw [hsum_c] at hmcd
      have hexp_le : Real.exp (-2 * ((ε / 2) * (n : ℝ)) ^ 2 / (4 * (m : ℝ))) ≤
          Real.exp (-(ε ^ 2 / (4 * d)) * (n : ℝ)) := by
        apply Real.exp_le_exp.mpr
        have hm_r_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
        have h4m_le : 4 * (m : ℝ) ≤ 2 * d * (n : ℝ) := by linarith
        have h1 : -(ε ^ 2 / (4 * d)) * (n : ℝ) =
            -(2 * ((ε / 2) * (n : ℝ)) ^ 2 / (2 * d * (n : ℝ))) := by
          field_simp [hd_pos.ne', hn_pos.ne']
          ring
        have h2 : -2 * ((ε / 2) * (n : ℝ)) ^ 2 / (4 * (m : ℝ)) =
            -(2 * ((ε / 2) * (n : ℝ)) ^ 2 / (4 * (m : ℝ))) := by ring
        rw [h1, h2, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) h4m_le
      have hprob_bad_U : μU.real {e | Function.Injective e ∧ tupleGraph n m e ∈ badSet n} ≤
          2 * Real.exp (-(ε ^ 2 / (4 * d)) * (n : ℝ)) :=
        (measureReal_mono hsub_mcd).trans (hmcd.trans (by linarith [hexp_le]))
      have hmul_le : μU.real {e | Function.Injective e} *
          (_root_.SimpleGraph.uniformRandom (Fin n) m).real (badSet n) ≤
          2 * Real.exp (-(ε ^ 2 / (4 * d)) * (n : ℝ)) :=
        hprod_id.trans_le hprob_bad_U
      calc (_root_.SimpleGraph.uniformRandom (Fin n) m).real (badSet n)
          = (Real.exp (d ^ 2) * Real.exp (-(d ^ 2))) *
              (_root_.SimpleGraph.uniformRandom (Fin n) m).real (badSet n) := by
            rw [← Real.exp_add]; simp
        _ = Real.exp (d ^ 2) * (Real.exp (-(d ^ 2)) *
              (_root_.SimpleGraph.uniformRandom (Fin n) m).real (badSet n)) := mul_assoc _ _ _
        _ ≤ Real.exp (d ^ 2) * (μU.real {e | Function.Injective e} *
              (_root_.SimpleGraph.uniformRandom (Fin n) m).real (badSet n)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hinj_ge measureReal_nonneg) (Real.exp_pos _).le
        _ ≤ Real.exp (d ^ 2) * (2 * Real.exp (-(ε ^ 2 / (4 * d)) * (n : ℝ))) :=
            mul_le_mul_of_nonneg_left hmul_le (Real.exp_pos _).le
        _ = 2 * Real.exp (d ^ 2) * Real.exp (-(ε ^ 2 / (4 * d)) * (n : ℝ)) := by ring
    have h1_sub : Tendsto (fun n : ℕ ↦
        1 - (_root_.SimpleGraph.uniformRandom (Fin n) ⌊d * (n : ℝ) / 2⌋₊).real (badSet n))
        atTop (𝓝 1) := by simpa using tendsto_const_nhds.sub hbad_zero
    refine h1_sub.congr' ?_
    filter_upwards [eventually_ge_atTop 4,
      tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * d + 4)] with n hn4 hnd
    set m := ⌊d * (n : ℝ) / 2⌋₊
    have hm_choose : m ≤ (Fintype.card (Fin n)).choose 2 := by
      rw [Fintype.card_fin]
      have hm_le : (m : ℝ) ≤ d * (n : ℝ) / 2 := Nat.floor_le (by positivity)
      have hn4_r : (4 : ℝ) ≤ n := by exact_mod_cast hn4
      exact_mod_cast (by rw [Nat.cast_choose_two]; nlinarith : (m : ℝ) ≤ (n.choose 2 : ℝ))
    have _ : IsProbabilityMeasure (_root_.SimpleGraph.uniformRandom (Fin n) m) :=
      _root_.SimpleGraph.isProbabilityMeasure_uniformRandom hm_choose
    have hcompl :
        {G : _root_.SimpleGraph (Fin n) | |(G.deletionNumber k : ℝ) / (n : ℝ) - ψ d| ≤ ε} =
          (badSet n)ᶜ := by ext G; simp [badSet, not_lt]
    rw [hcompl, probReal_compl_eq_one_sub (Set.toFinite _).measurableSet]
  have hψ_mono_lip : ∀ {d₁ d₂ : ℝ}, 0 < d₁ → d₁ ≤ d₂ →
      ψ d₁ ≤ ψ d₂ ∧ ψ d₂ - ψ d₁ ≤ (d₂ - d₁) / 2 := by
    intro d₁ d₂ hd₁ hd₁₂
    have hd₂ : 0 < d₂ := hd₁.trans_le hd₁₂
    have ht1 := hmean_tendsto hd₁
    have ht2 := hmean_tendsto hd₂
    constructor
    · refine le_of_tendsto_of_tendsto ht1 ht2 ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hm12 : ⌊d₁ * (n : ℝ) / 2⌋₊ ≤ ⌊d₂ * (n : ℝ) / 2⌋₊ :=
        Nat.floor_le_floor (by nlinarith)
      exact div_le_div_of_nonneg_right (meanPairCost_mono_m hk1 hn hm12).1 hn_pos.le
    · have hsub_t := ht2.sub ht1
      have hub_t : Tendsto (fun n : ℕ ↦ (d₂ - d₁) / 2 + ((n : ℝ))⁻¹)
          atTop (𝓝 ((d₂ - d₁) / 2 + 0)) :=
        tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      rw [add_zero] at hub_t
      refine le_of_tendsto_of_tendsto hsub_t hub_t ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hm12 : ⌊d₁ * (n : ℝ) / 2⌋₊ ≤ ⌊d₂ * (n : ℝ) / 2⌋₊ :=
        Nat.floor_le_floor (by nlinarith)
      have hdiff := (meanPairCost_mono_m hk1 hn hm12).2
      have hfl1 := Nat.lt_floor_add_one (d₁ * (n : ℝ) / 2)
      have hfl2 : (⌊d₂ * (n : ℝ) / 2⌋₊ : ℝ) ≤ d₂ * (n : ℝ) / 2 := Nat.floor_le (by positivity)
      have hsub_m : ((⌊d₂ * (n : ℝ) / 2⌋₊ - ⌊d₁ * (n : ℝ) / 2⌋₊ : ℕ) : ℝ) ≤
          (d₂ - d₁) * (n : ℝ) / 2 + 1 := by
        rw [Nat.cast_sub hm12]
        linarith
      rw [← sub_div]
      calc (meanPairCost k hk1 n ⌊d₂ * (n : ℝ) / 2⌋₊ -
              meanPairCost k hk1 n ⌊d₁ * (n : ℝ) / 2⌋₊) / (n : ℝ)
          ≤ ((d₂ - d₁) * (n : ℝ) / 2 + 1) / (n : ℝ) :=
            div_le_div_of_nonneg_right (hdiff.trans hsub_m) hn_pos.le
        _ = (d₂ - d₁) / 2 + ((n : ℝ))⁻¹ := by
            field_simp [hn_pos.ne']
  have hψ_cont : ContinuousOn ψ (Set.Ioi 0) := fun d hd ↦ by
    rw [ContinuousWithinAt, Metric.tendsto_nhds]; intro ε hε
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds d hε)] with x hxI hxB
    rw [Metric.mem_ball, Real.dist_eq] at hxB; rw [Real.dist_eq]
    rcases le_total x d with hxd | hdx
    · have hl := hψ_mono_lip hxI hxd
      rw [abs_of_nonpos (by linarith [hl.1])]; rw [abs_of_nonpos (by linarith)] at hxB
      linarith [hl.2]
    · have hl := hψ_mono_lip hd hdx
      rw [abs_of_nonneg (by linarith [hl.1])]; rw [abs_of_nonneg (by linarith)] at hxB
      linarith [hl.2]
  have hψ_half : ψ (1 / 2) = 0 := by
    classical
    by_contra hne
    have hψ_pos : 0 < ψ (1 / 2) := lt_of_le_of_ne ((hψ_spec (by norm_num)).1.1) (Ne.symm hne)
    let q : ℕ → unitInterval := fun n ↦ Set.projIcc (0 : ℝ) 1 zero_le_one (3 / (4 * (n : ℝ)))
    have hq_val : ∀ n : ℕ, 1 ≤ n → (q n : ℝ) = 3 / (4 * (n : ℝ)) := fun n hn ↦ by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one
        ⟨by positivity, by rw [div_le_one (by positivity)]; linarith⟩)
    have hpf_zero : Tendsto (fun n : ℕ ↦ (G(Fin n, q n)).real
        {G : _root_.SimpleGraph (Fin n) | ¬ G.HasPseudoforestDensity}) atTop (𝓝 0) := by
      refine _root_.SimpleGraph.tendsto_binomialRandom_real_not_hasPseudoforestDensity_zero
        ((Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 64)
          tendsto_natCast_atTop_atTop).congr' ?_)
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_ne : (n : ℝ) ≠ 0 := by positivity
      rw [hq_val n hn]; field_simp [hn_ne]; norm_num
    have hnotcol_zero : Tendsto (fun n : ℕ ↦ (G(Fin n, q n)).real
        {G : _root_.SimpleGraph (Fin n) | ¬ G.Colorable k}) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ measureReal_nonneg)
        (fun n ↦ measureReal_mono
          (s₂ := {G : _root_.SimpleGraph (Fin n) | ¬ G.HasPseudoforestDensity})
          (fun _ hG hpf ↦ hG ((HasPseudoforestDensity.colorable_three hpf).mono hk))
          (measure_ne_top _ _))
        hpf_zero
    have hunif_notcol_zero : Tendsto
        (fun n : ℕ ↦ (_root_.SimpleGraph.uniformRandom (Fin n) ⌊(1 / 2 : ℝ) * (n : ℝ) / 2⌋₊).real
          {G : _root_.SimpleGraph (Fin n) | ¬ G.Colorable k}) atTop (𝓝 0) := by
      have h2_zero : Tendsto (fun n : ℕ ↦ 2 * (G(Fin n, q n)).real
          {G : _root_.SimpleGraph (Fin n) | ¬ G.Colorable k}) atTop (𝓝 0) := by
        simpa using hnotcol_zero.const_mul 2
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ h2_zero
      have hcher_small : ∀ᶠ n : ℕ in atTop,
          2 * Real.exp (-(3 * ((n : ℝ) - 1) / 8) * (1 / 6 : ℝ) ^ 2 / 3) ≤ 1 / 2 := by
        have htop : Tendsto (fun n : ℕ ↦ (3 * ((n : ℝ) - 1) / 8) * (1 / 6 : ℝ) ^ 2 / 3)
            atTop atTop :=
          ((Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 288)
            (tendsto_atTop_add_const_right atTop (-1) tendsto_natCast_atTop_atTop))).congr
            fun _ ↦ by ring
        have hexp0 : Tendsto (fun n : ℕ ↦
            2 * Real.exp (-(3 * ((n : ℝ) - 1) / 8) * (1 / 6 : ℝ) ^ 2 / 3)) atTop (𝓝 0) := by
          have hb : Tendsto (fun n : ℕ ↦ -(3 * ((n : ℝ) - 1) / 8) * (1 / 6 : ℝ) ^ 2 / 3)
              atTop atBot :=
            (tendsto_neg_atTop_atBot.comp htop).congr fun _ ↦ by
              dsimp only [Function.comp_def]; ring
          have h0 := (Real.tendsto_exp_atBot.comp hb).const_mul 2
          rwa [mul_zero] at h0
        exact (hexp0.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ h ↦ h.le
      filter_upwards [eventually_ge_atTop 16, hcher_small] with n hn16 hcher
      have hn1 : 1 ≤ n := by omega
      have hn_r : (16 : ℝ) ≤ n := by exact_mod_cast hn16
      set m₀ := ⌊(1 / 2 : ℝ) * (n : ℝ) / 2⌋₊
      have hm₀_le : (m₀ : ℝ) ≤ (n : ℝ) / 4 := by
        linarith [Nat.floor_le (by positivity : 0 ≤ (1 / 2 : ℝ) * (n : ℝ) / 2)]
      have hm₀_choose : m₀ ≤ (Fintype.card (Fin n)).choose 2 := by
        rw [Fintype.card_fin]
        exact_mod_cast (by rw [Nat.cast_choose_two]; nlinarith : (m₀ : ℝ) ≤ (n.choose 2 : ℝ))
      have hupper : IsUpperSet {G : _root_.SimpleGraph (Fin n) | ¬ G.Colorable k} :=
        fun _ _ hle hnot ⟨C₂⟩ ↦
          hnot ⟨_root_.SimpleGraph.Coloring.mk C₂ fun hadj ↦ C₂.valid (hle hadj)⟩
      have hdis := binomialRandom_disintegrate_ge (q n) hm₀_choose hupper
      let μ_e : ℝ := (q n : ℝ) * ((Fintype.card (Fin n)).choose 2 : ℝ)
      have hμ_val : μ_e = 3 * ((n : ℝ) - 1) / 8 := by
        dsimp [μ_e]; rw [hq_val n hn1, Fintype.card_fin, Nat.cast_choose_two]
        field_simp [(by positivity : (n : ℝ) ≠ 0)]; ring
      have htail : (G(Fin n, q n)).real
          {G : _root_.SimpleGraph (Fin n) | (1 / 6 : ℝ) * μ_e < |(#G.edgeFinset : ℝ) - μ_e|} ≤
            1 / 2 := by
        have hc := _root_.SimpleGraph.binomialRandom_real_card_edgeFinset_sub_ge_le
          (V := Fin n) (q n) (δ := 1 / 6) (by norm_num) (by norm_num)
        change (G(Fin n, q n)).real {G | (1 / 6 : ℝ) * μ_e < |(#G.edgeFinset : ℝ) - μ_e|} ≤
          2 * Real.exp (-μ_e * (1 / 6) ^ 2 / 3) at hc
        refine hc.trans ?_; rw [hμ_val]; exact hcher
      have hcompl_sub : {G : _root_.SimpleGraph (Fin n) |
          |(#G.edgeFinset : ℝ) - μ_e| ≤ (1 / 6 : ℝ) * μ_e} ⊆
          {G : _root_.SimpleGraph (Fin n) | m₀ ≤ G.edgeSet.ncard} := fun G hG ↦ by
        change |(#G.edgeFinset : ℝ) - μ_e| ≤ (1 / 6 : ℝ) * μ_e at hG
        rw [abs_le] at hG
        change m₀ ≤ G.edgeSet.ncard
        rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
        exact_mod_cast (by linarith [hμ_val] : (m₀ : ℝ) ≤ (#G.edgeFinset : ℝ))
      have hge_half :
          1 / 2 ≤ (G(Fin n, q n)).real {G : _root_.SimpleGraph (Fin n) |
            m₀ ≤ G.edgeSet.ncard} := by
        have hc_eq :
            {G : _root_.SimpleGraph (Fin n) | |(#G.edgeFinset : ℝ) - μ_e| ≤ (1 / 6 : ℝ) * μ_e} =
            ({G : _root_.SimpleGraph (Fin n) |
              (1 / 6 : ℝ) * μ_e < |(#G.edgeFinset : ℝ) - μ_e|})ᶜ := by ext G; simp [not_lt]
        have hprob1 := probReal_compl_eq_one_sub (μ := G(Fin n, q n))
          (s := {G : _root_.SimpleGraph (Fin n) | (1 / 6 : ℝ) * μ_e < |(#G.edgeFinset : ℝ) - μ_e|})
          (Set.toFinite _).measurableSet
        rw [← hc_eq] at hprob1
        have hpm := measureReal_mono (μ := G(Fin n, q n)) hcompl_sub (measure_ne_top _ _)
        linarith
      have hnn_u : 0 ≤ (_root_.SimpleGraph.uniformRandom (Fin n) m₀).real
          {G : _root_.SimpleGraph (Fin n) | ¬ G.Colorable k} := measureReal_nonneg
      nlinarith
    have hconv_half := hconv_prob (1 / 2) (by norm_num) (ε := ψ (1 / 2) / 2) (half_pos hψ_pos)
    have hle_notcol : ∀ᶠ n : ℕ in atTop,
        (_root_.SimpleGraph.uniformRandom (Fin n) ⌊(1 / 2 : ℝ) * (n : ℝ) / 2⌋₊).real
          {G : _root_.SimpleGraph (Fin n) | |(G.deletionNumber k : ℝ) / (n : ℝ) - ψ (1 / 2)| ≤
            ψ (1 / 2) / 2} ≤
        (_root_.SimpleGraph.uniformRandom (Fin n) ⌊(1 / 2 : ℝ) * (n : ℝ) / 2⌋₊).real
          {G : _root_.SimpleGraph (Fin n) | ¬ G.Colorable k} := by
      filter_upwards [eventually_ge_atTop 16] with n hn16
      have hn_r : (16 : ℝ) ≤ n := by exact_mod_cast hn16
      have hm_ch : ⌊(1 / 2 : ℝ) * (n : ℝ) / 2⌋₊ ≤ (Fintype.card (Fin n)).choose 2 := by
        rw [Fintype.card_fin]
        have hfl := Nat.floor_le (by positivity : 0 ≤ (1 / 2 : ℝ) * (n : ℝ) / 2)
        exact_mod_cast (by
          rw [Nat.cast_choose_two]; nlinarith :
            (⌊(1 / 2 : ℝ) * (n : ℝ) / 2⌋₊ : ℝ) ≤ (n.choose 2 : ℝ))
      have _ : IsProbabilityMeasure
          (_root_.SimpleGraph.uniformRandom (Fin n) ⌊(1 / 2 : ℝ) * (n : ℝ) / 2⌋₊) :=
        _root_.SimpleGraph.isProbabilityMeasure_uniformRandom hm_ch
      refine measureReal_mono (fun G hG hcol ↦ ?_) (measure_ne_top _ _)
      change |(G.deletionNumber k : ℝ) / (n : ℝ) - ψ (1 / 2)| ≤ ψ (1 / 2) / 2 at hG
      have hdel0 : G.deletionNumber k = 0 := Nat.eq_zero_of_le_zero
        ((G.deletionNumber_le_iff (Or.inl hk1)).mpr ⟨⊥, bot_le, by simpa using hcol, by simp⟩)
      rw [hdel0, Nat.cast_zero, zero_div, zero_sub, abs_neg, abs_of_pos hψ_pos] at hG; linarith
    have hzero := squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) hle_notcol
      hunif_notcol_zero
    exact zero_ne_one (tendsto_nhds_unique hzero hconv_half)
  let D_hi : ℝ := 8 * (k : ℝ) * (Real.log (k : ℝ) + 1)
  have hD_hi_pos : 0 < D_hi := by
    dsimp [D_hi]
    have : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
    positivity
  have hψ_Dhi : (1 / 2 : ℝ) ≤ ψ D_hi := by
    refine ge_of_tendsto (hmean_tendsto hD_hi_pos) ?_
    filter_upwards [eventually_ge_atTop 1, supercritical_meanPairCost_ge hk] with n hn1 hge
    rw [le_div_iff₀ (Nat.cast_pos.mpr hn1)]; linarith
  let S₀ : Set ℝ := {d : ℝ | 0 < d ∧ ψ d = 0}
  have hhalf_mem : (1 / 2 : ℝ) ∈ S₀ := ⟨by norm_num, hψ_half⟩
  have hS₀_ne : S₀.Nonempty := ⟨1 / 2, hhalf_mem⟩
  have hS₀_bdd : BddAbove S₀ := ⟨D_hi, fun d hd ↦ by
    by_contra! hlt; linarith [(hψ_mono_lip hD_hi_pos hlt.le).1, hd.2, hψ_Dhi]⟩
  let dStar : ℝ := sSup S₀
  have hdStar_pos : 0 < dStar := by linarith [le_csSup hS₀_bdd hhalf_mem]
  have hψ_lt_dStar : ∀ d : ℝ, 0 < d → d < dStar → ψ d = 0 := fun d hd hlt ↦ by
    obtain ⟨d', hd'S, hdd'⟩ := (lt_csSup_iff hS₀_bdd hS₀_ne).mp hlt
    linarith [(hψ_spec hd).1.1, (hψ_mono_lip hd hdd'.le).1, hd'S.2]
  have hψ_at_dStar : ψ dStar = 0 := by
    let seq : ℕ → ℝ := fun j ↦ dStar * (1 - 1 / ((j : ℝ) + 2))
    have hseq_pos : ∀ j : ℕ, 0 < seq j := fun j ↦
      mul_pos hdStar_pos (sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith)))
    have hseq_lt : ∀ j : ℕ, seq j < dStar := fun j ↦ by
      dsimp [seq]; nlinarith [show (0 : ℝ) < 1 / ((j : ℝ) + 2) by positivity]
    have hseq_tend : Tendsto seq atTop (𝓝 dStar) := by
      have hinv : Tendsto (fun j : ℕ ↦ 1 / ((j : ℝ) + 2)) atTop (𝓝 0) :=
        (tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)).congr
          fun _ ↦ (one_div _).symm
      have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).const_mul dStar
      rw [sub_zero, mul_one] at h1
      exact h1
    have hlim1 : Tendsto (ψ ∘ seq) atTop (𝓝 (ψ dStar)) :=
      (hψ_cont dStar hdStar_pos).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within seq hseq_tend
          (Eventually.of_forall hseq_pos))
    exact tendsto_nhds_unique hlim1
      (tendsto_const_nhds.congr fun j ↦ (hψ_lt_dStar (seq j) (hseq_pos j) (hseq_lt j)).symm)
  refine ⟨ψ, dStar, hdStar_pos, hψ_cont, fun d hd ↦ ?_, fun d (hd : dStar < d) ↦ ?_, hconv_prob⟩
  · exact hd.2.eq_or_lt.elim (fun h ↦ h ▸ hψ_at_dStar) (hψ_lt_dStar d hd.1)
  · by_contra hle
    exact hd.not_ge (le_csSup hS₀_bdd
      ⟨hdStar_pos.trans hd, le_antisymm (not_lt.mp hle) (hψ_spec (hdStar_pos.trans hd)).1.1⟩)

end SimpleGraphBridge

end PaperLib.SimpleGraph
