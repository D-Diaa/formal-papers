module

public import PaperLib.Combinatorics.SimpleGraph.GlobalImproperColoring
public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Basic
public import PaperLib.Probability.Concentration.BernoulliRate

import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Correlation
import PaperLib.Probability.Combinatorics.BinomialRandomGraph.EdgeConcentration
import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Cast

/-!
# Cramér-Tilted Good Subgraph Model, Alteration, and First-Moment Defective Lower Bound

Establishes the cylinder-measure factorization, probabilistic alteration bound, Cramér-tilted
Radon–Nikodym lower bound, and first-moment `kappaRoot` lower bound used in the Kang–McDiarmid
theorem for dense binomial random graphs.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real unitInterval
open scoped ENNReal Finset ProbabilityTheory SimpleGraph Topology

namespace PaperLib.SimpleGraph

/-! ### 1. Clique Pair Sets, Cylinder Factorization, and Probabilistic Alteration -/

section Helpers

/-- Radon–Nikodym sensitivity constant `|log(p / q) - log((1 - p) / (1 - q))|` between `G(k', q)`
and `G(k', p)`. -/
noncomputable def tiltLogLip (p q : ℝ) : ℝ :=
  |Real.log (p / q) - Real.log ((1 - p) / (1 - q))|

/-- Definitional expansion of `PaperLib.SimpleGraph.tiltLogLip`. -/
lemma tiltLogLip_def (p q : ℝ) :
    tiltLogLip p q = |Real.log (p / q) - Real.log ((1 - p) / (1 - q))| := by
  unfold tiltLogLip; rfl

/-- Nonnegativity of `PaperLib.SimpleGraph.tiltLogLip`. -/
lemma tiltLogLip_nonneg (p q : ℝ) : 0 ≤ tiltLogLip p q := by
  rw [tiltLogLip_def]; exact abs_nonneg _

private lemma measureReal_biUnion_finset_le_prob {α ι : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (s : Finset ι) (f : ι → Set α) :
    μ.real (⋃ i ∈ s, f i) ≤ ∑ i ∈ s, μ.real (f i) := by
  rw [measureReal_def]
  refine (ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top _ _)
    (measure_biUnion_finset_le s f)).trans_eq ?_
  rw [ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]
  rfl

private lemma probReal_eq_one_sub_compl {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {E : Set α} (hE : MeasurableSet E) :
    μ.real E = 1 - μ.real Eᶜ := by
  have hsum : μ.real E + μ.real Eᶜ = 1 := by
    rw [measureReal_def, measureReal_def,
      ← ENNReal.toReal_add (measure_ne_top μ E) (measure_ne_top μ Eᶜ),
      measure_add_measure_compl hE, measure_univ, ENNReal.toReal_one]
  linarith

/-- Non-diagonal unordered pairs inside a vertex finset `S`. -/
def cliqueSym2 {V : Type*} [DecidableEq V] (S : Finset V) : Finset (Sym2 V) :=
  S.offDiag.image fun p ↦ s(p.1, p.2)

/-- Pair membership characterization of `PaperLib.SimpleGraph.cliqueSym2`. -/
lemma mem_cliqueSym2_iff {V : Type*} [DecidableEq V] {S : Finset V} {u v : V} :
    s(u, v) ∈ cliqueSym2 S ↔ u ∈ S ∧ v ∈ S ∧ u ≠ v := by
  simp only [cliqueSym2, Finset.mem_image, Finset.mem_offDiag, Prod.exists, Sym2.eq_iff]
  constructor
  · rintro ⟨a, b, ⟨ha, hb, hab⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨ha, hb, hab⟩
    · exact ⟨hb, ha, hab.symm⟩
  · rintro ⟨hu, hv, huv⟩
    exact ⟨u, v, ⟨hu, hv, huv⟩, Or.inl ⟨rfl, rfl⟩⟩

/-- Every unordered pair in `cliqueSym2 S` is non-diagonal. -/
lemma not_isDiag_of_mem_cliqueSym2 {V : Type*} [DecidableEq V] {S : Finset V}
    (e : Sym2 V) (he : e ∈ cliqueSym2 S) : ¬ e.IsDiag := by
  induction e using Sym2.ind with | _ u v =>
  rw [Sym2.mk_isDiag_iff]; exact (mem_cliqueSym2_iff.mp he).2.2

/-- Intersection compatibility of `cliqueSym2`. -/
lemma cliqueSym2_inter {V : Type*} [DecidableEq V] (A B : Finset V) :
    cliqueSym2 A ∩ cliqueSym2 B = cliqueSym2 (A ∩ B) := by
  ext e; induction e using Sym2.ind with | _ u v =>
  simp only [Finset.mem_inter, mem_cliqueSym2_iff]; tauto

/-- Monotonicity of `cliqueSym2` under subset inclusion. -/
lemma cliqueSym2_mono {V : Type*} [DecidableEq V] {A B : Finset V} (h : A ⊆ B) :
    cliqueSym2 A ⊆ cliqueSym2 B := by
  intro e he; induction e using Sym2.ind with | _ u v =>
  obtain ⟨hu, hv, huv⟩ := mem_cliqueSym2_iff.mp he
  exact mem_cliqueSym2_iff.mpr ⟨h hu, h hv, huv⟩

/-- Cardinality of `cliqueSym2 S` equals `(#S).choose 2`. -/
lemma card_cliqueSym2 {V : Type*} [DecidableEq V] (S : Finset V) :
    #(cliqueSym2 S) = (#S).choose 2 := by
  have hmaps : ∀ p ∈ S.offDiag, s(p.1, p.2) ∈ cliqueSym2 S :=
    fun p hp ↦ Finset.mem_image_of_mem _ hp
  have hsum := Finset.card_eq_sum_card_fiberwise hmaps
  have hfib : ∀ e ∈ cliqueSym2 S, #(S.offDiag.filter fun p ↦ s(p.1, p.2) = e) = 2 := by
    intro e he
    induction e using Sym2.ind with | _ u v =>
    obtain ⟨hu, hv, huv⟩ := mem_cliqueSym2_iff.mp he
    have hset : (S.offDiag.filter fun p ↦ s(p.1, p.2) = s(u, v)) = {(u, v), (v, u)} := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_offDiag, Sym2.eq_iff, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]
      exact ⟨fun ⟨_, h⟩ ↦ h, by
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨⟨hu, hv, huv⟩, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨⟨hv, hu, huv.symm⟩, Or.inr ⟨rfl, rfl⟩⟩⟩
    rw [hset, Finset.card_pair fun h ↦ huv (Prod.mk.inj h).1]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, Finset.offDiag_card] at hsum
  have hch : 2 * (#S).choose 2 = #S * #S - #S := by
    cases #S with
    | zero => simp
    | succ m =>
      have hd := (Nat.descFactorial_eq_factorial_mul_choose (m + 1) 2).symm
      simp only [Nat.factorial, Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one,
        Nat.add_sub_cancel, Nat.sub_zero] at hd
      have hsq : (m + 1) * (m + 1) = m * (m + 1) + (m + 1) := by ring
      rw [hd, hsq, Nat.add_sub_cancel]
  omega

/-- Induced edge count on `S` equals the number of edges of `G` in `cliqueSym2 S`. -/
lemma card_edgeFinset_induce_eq_filter_cliqueSym2 {V : Type*} [Fintype V] [DecidableEq V]
    (G : _root_.SimpleGraph V) (S : Finset V)
    [DecidableRel G.Adj] [DecidableRel (G.induce (S : Set V)).Adj] :
    #(G.induce (S : Set V)).edgeFinset = #(G.edgeFinset.filter (· ∈ cliqueSym2 S)) := by
  refine Finset.card_bij (fun e _ ↦ Sym2.map Subtype.val e)
    (fun e he ↦ ?_)
    (fun _ _ _ _ h ↦ Sym2.map.injective Subtype.val_injective h)
    (fun e he ↦ ?_)
  · induction e using Sym2.ind with | _ u v =>
    have hadj : G.Adj u.1 v.1 := _root_.SimpleGraph.mem_edgeFinset.mp he
    exact Finset.mem_filter.mpr ⟨_root_.SimpleGraph.mem_edgeFinset.mpr hadj,
      mem_cliqueSym2_iff.mpr ⟨u.2, v.2, G.ne_of_adj hadj⟩⟩
  · induction e using Sym2.ind with | _ x y =>
    obtain ⟨heG, heS⟩ := Finset.mem_filter.mp he
    obtain ⟨hx, hy, _⟩ := mem_cliqueSym2_iff.mp heS
    have hadj : G.Adj x y := _root_.SimpleGraph.mem_edgeFinset.mp heG
    exact ⟨s(⟨x, hx⟩, ⟨y, hy⟩), _root_.SimpleGraph.mem_edgeFinset.mpr hadj, rfl⟩

/-- Product cylinder weight `p ^ #S * (1 - p) ^ #(F \ S)` on a finite pair set `F`. -/
def cylWeight {n : ℕ} (p : ℝ) (F S : Finset (Sym2 (Fin n))) : ℝ :=
  p ^ #S * (1 - p) ^ #(F \ S)

/-- Definitional expansion of `PaperLib.SimpleGraph.cylWeight`. -/
lemma cylWeight_def {n : ℕ} (p : ℝ) (F S : Finset (Sym2 (Fin n))) :
    cylWeight p F S = p ^ #S * (1 - p) ^ #(F \ S) := by
  unfold cylWeight; rfl

/-- Nonnegativity of `cylWeight` for `p : unitInterval`. -/
lemma cylWeight_nonneg {n : ℕ} (p : unitInterval) (F S : Finset (Sym2 (Fin n))) :
    0 ≤ cylWeight (p : ℝ) F S :=
  mul_nonneg (pow_nonneg (unitInterval.nonneg p) _)
    (pow_nonneg (unitInterval.one_sub_nonneg p) _)

/-- Multiplicativity of `cylWeight` across disjoint pair sets `F₁` and `F₂`. -/
lemma cylWeight_union_disjoint {n : ℕ} (p : ℝ) {F₁ F₂ S₁ S₂ : Finset (Sym2 (Fin n))}
    (hdF : Disjoint F₁ F₂) (hS₁ : S₁ ⊆ F₁) (hS₂ : S₂ ⊆ F₂) :
    cylWeight p (F₁ ∪ F₂) (S₁ ∪ S₂) = cylWeight p F₁ S₁ * cylWeight p F₂ S₂ := by
  have hdS : Disjoint S₁ S₂ := Disjoint.mono hS₁ hS₂ hdF
  have hsdiff : (F₁ ∪ F₂) \ (S₁ ∪ S₂) = (F₁ \ S₁) ∪ (F₂ \ S₂) := by
    ext e; simp only [Finset.mem_sdiff, Finset.mem_union]
    refine ⟨?_, ?_⟩
    · rintro ⟨he1 | he2, hnot⟩
      · exact Or.inl ⟨he1, fun h1 ↦ hnot (Or.inl h1)⟩
      · exact Or.inr ⟨he2, fun h2 ↦ hnot (Or.inr h2)⟩
    · rintro (⟨he1, hn1⟩ | ⟨he2, hn2⟩)
      · exact ⟨Or.inl he1, fun h ↦ h.elim hn1 fun h2 ↦
          Finset.disjoint_left.mp hdF he1 (hS₂ h2)⟩
      · exact ⟨Or.inr he2, fun h ↦ h.elim (fun h1 ↦
          Finset.disjoint_left.mp hdF (hS₁ h1) he2) hn2⟩
  have hd_sdiff : Disjoint (F₁ \ S₁) (F₂ \ S₂) :=
    Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset hdF
  rw [cylWeight_def, cylWeight_def, cylWeight_def, Finset.card_union_of_disjoint hdS, hsdiff,
    Finset.card_union_of_disjoint hd_sdiff, pow_add, pow_add]
  ring

/-- Exact `G(Fin n, p)` cylinder probability for a subset `S ⊆ F` of non-diagonal pairs. -/
lemma binomialRandom_real_cyl {n : ℕ} (p : unitInterval)
    {F S : Finset (Sym2 (Fin n))} (hF : ∀ e ∈ F, ¬ e.IsDiag) (hSF : S ⊆ F) :
    (G(Fin n, p)).real {G : _root_.SimpleGraph (Fin n) |
      ∀ e ∈ F, e ∈ G.edgeSet ↔ e ∈ S} = cylWeight (p : ℝ) F S := by
  let H₁ := _root_.SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin n)))
  let H₂ := _root_.SimpleGraph.fromEdgeSet ((F \ S : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n)))
  have hH₁_edge : H₁.edgeSet = (S : Set (Sym2 (Fin n))) := by
    rw [_root_.SimpleGraph.edgeSet_fromEdgeSet]
    exact Disjoint.sdiff_eq_left (Set.disjoint_left.mpr fun e he hd ↦ hF e (hSF he) hd)
  have hH₂_edge : H₂.edgeSet = ((F \ S : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n))) := by
    rw [_root_.SimpleGraph.edgeSet_fromEdgeSet]
    exact Disjoint.sdiff_eq_left (Set.disjoint_left.mpr fun e he hd ↦
      hF e (Finset.sdiff_subset he) hd)
  have hdisj : Disjoint H₁.edgeSet H₂.edgeSet := by
    rw [hH₁_edge, hH₂_edge, Finset.disjoint_coe]
    exact disjoint_sdiff_self_right
  have hset : {G : _root_.SimpleGraph (Fin n) | ∀ e ∈ F, e ∈ G.edgeSet ↔ e ∈ S} =
      {G : _root_.SimpleGraph (Fin n) | H₁ ≤ G ∧ Disjoint H₂.edgeSet G.edgeSet} := by
    ext G
    simp only [Set.mem_ofPred_eq, ← _root_.SimpleGraph.edgeSet_subset_edgeSet, hH₁_edge, hH₂_edge,
      Set.disjoint_left, Finset.mem_coe, Finset.mem_sdiff]
    refine ⟨fun h ↦ ⟨fun e heS ↦ (h e (hSF heS)).mpr heS,
      fun e ⟨heF, hnS⟩ heG ↦ hnS ((h e heF).mp heG)⟩,
      fun ⟨h1, h2⟩ e heF ↦ ⟨fun heG ↦ by by_contra hnS; exact h2 ⟨heF, hnS⟩ heG,
        fun heS ↦ h1 heS⟩⟩
  rw [hset, _root_.SimpleGraph.binomialRandom_real_le_inter_disjoint p
    (Set.toFinite _) (Set.toFinite _) hdisj, hH₁_edge, hH₂_edge,
    Set.ncard_coe_finset, Set.ncard_coe_finset, cylWeight_def]

/-- Subset of pairs in `F` that belong to `G.edgeSet`. -/
noncomputable def graphEdgesIn {V : Type*} (F : Finset (Sym2 V))
    (G : _root_.SimpleGraph V) : Finset (Sym2 V) := by
  classical exact F.filter (· ∈ G.edgeSet)

/-- Membership characterization of `PaperLib.SimpleGraph.graphEdgesIn`. -/
@[simp]
lemma mem_graphEdgesIn {V : Type*} {F : Finset (Sym2 V)} {G : _root_.SimpleGraph V}
    {e : Sym2 V} :
    e ∈ graphEdgesIn F G ↔ e ∈ F ∧ e ∈ G.edgeSet := by
  unfold graphEdgesIn
  classical exact Finset.mem_filter

/-- Subset inclusion `graphEdgesIn F G ⊆ F`. -/
lemma graphEdgesIn_subset {V : Type*} (F : Finset (Sym2 V)) (G : _root_.SimpleGraph V) :
    graphEdgesIn F G ⊆ F := fun _ h ↦ (mem_graphEdgesIn.mp h).1

/-- Cylinder-sum expansion of any local edge event supported on `F`. -/
lemma binomialRandom_real_local_sum {n : ℕ} (p : unitInterval)
    {F : Finset (Sym2 (Fin n))} (hF : ∀ e ∈ F, ¬ e.IsDiag)
    (P : Finset (Sym2 (Fin n)) → Prop) [DecidablePred P] :
    (G(Fin n, p)).real {G : _root_.SimpleGraph (Fin n) |
      P (graphEdgesIn F G)} =
      ∑ S ∈ F.powerset.filter P, cylWeight (p : ℝ) F S := by
  classical
  let E_S : Finset (Sym2 (Fin n)) → Set (_root_.SimpleGraph (Fin n)) :=
    fun S ↦ {G | ∀ e ∈ F, e ∈ G.edgeSet ↔ e ∈ S}
  have hset : {G : _root_.SimpleGraph (Fin n) | P (graphEdgesIn F G)} =
      ⋃ S ∈ F.powerset.filter P, E_S S := by
    ext G
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_powerset, E_S]
    refine ⟨fun hP ↦ ⟨graphEdgesIn F G, ⟨graphEdgesIn_subset F G, hP⟩,
      fun e heF ↦ by simp [heF]⟩, ?_⟩
    rintro ⟨S, ⟨hSF, hPS⟩, hiff⟩
    have heq : graphEdgesIn F G = S := by
      ext e
      by_cases heF : e ∈ F
      · simp [heF, hiff e heF]
      · have hnS : e ∉ S := fun h ↦ heF (hSF h)
        simp [heF, hnS]
    rwa [heq]
  have hdisj : ((F.powerset.filter P : Finset _) : Set _).PairwiseDisjoint E_S := by
    intro S₁ hS₁ S₂ hS₂ hne
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro G hG1 hG2
    apply hne
    ext e
    by_cases heF : e ∈ F
    · exact (hG1 e heF).symm.trans (hG2 e heF)
    · have hn1 : e ∉ S₁ := fun h ↦ heF ((Finset.mem_powerset.mp (Finset.mem_filter.mp hS₁).1) h)
      have hn2 : e ∉ S₂ := fun h ↦ heF ((Finset.mem_powerset.mp (Finset.mem_filter.mp hS₂).1) h)
      simp [hn1, hn2]
  rw [hset, measureReal_def,
    measure_biUnion_finset hdisj fun _ _ ↦ (Set.toFinite _).measurableSet,
    ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  rw [← measureReal_def]
  exact binomialRandom_real_cyl p hF (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1)

/-- **Probabilistic vertex-deletion alteration bound** for conflict-free subfamilies of a finite
family `U` under an irreflexive conflict relation `R`: if every conflict-free `C ⊆ U` has `#C ≤ M`,
then `θ * #U - θ ^ 2 * #((U ×ˢ U).filter (fun p ↦ R p.1 p.2)) ≤ M` for every `θ ∈ [0, 1]`. -/
lemma alteration_independent_bound {α : Type*} (U : Finset α)
    (R : α → α → Prop) [DecidableRel R] (hirr : ∀ a, ¬ R a a)
    {M : ℕ} (hM : ∀ C ⊆ U, (∀ a ∈ C, ∀ b ∈ C, ¬ R a b) → #C ≤ M)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    θ * (#U : ℝ) - θ ^ 2 * (#((U ×ˢ U).filter (fun p ↦ R p.1 p.2)) : ℝ) ≤ (M : ℝ) := by
  classical
  let V := (U : Set α)
  let wt : (V → Bool) → ℝ := fun f ↦ ∏ u : V, (if f u then θ else 1 - θ)
  have hwt_nn : ∀ f, 0 ≤ wt f := fun f ↦
    Finset.prod_nonneg fun u _ ↦ by split_ifs <;> linarith
  have hsum_wt : (∑ f : V → Bool, wt f) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : V) (b : Bool) ↦ if b then θ else 1 - θ)]
    have h1 : (∑ b : Bool, if b then θ else 1 - θ) = 1 := by
      rw [Fintype.sum_bool]; simp
    rw [Finset.prod_congr rfl fun _ _ ↦ h1, Finset.prod_const_one]
  have h1_mem : ∀ u₀ : V,
      (∑ f : V → Bool, wt f * (if f u₀ then (1 : ℝ) else 0)) = θ := by
    intro u₀
    have hpt : ∀ f : V → Bool,
        wt f * (if f u₀ then (1 : ℝ) else 0) =
          ∏ u : V, (if u = u₀ then (if f u then θ else 0) else (if f u then θ else 1 - θ)) := by
      intro f
      cases hfu : f u₀
      · simp only [Bool.false_eq_true, ↓reduceIte, mul_zero]
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ u₀) (by simp [hfu])
      · simp only [↓reduceIte, mul_one]
        refine Finset.prod_congr rfl fun u _ ↦ ?_
        by_cases hu : u = u₀
        · subst hu; simp [hfu]
        · simp [hu]
    simp_rw [hpt]
    rw [← Fintype.prod_sum (fun (u : V) (b : Bool) ↦
      if u = u₀ then (if b then θ else 0) else (if b then θ else 1 - θ))]
    have h1 : ∀ u : V,
        (∑ b : Bool, if u = u₀ then (if b then θ else 0) else (if b then θ else 1 - θ)) =
          if u = u₀ then θ else 1 := fun u ↦ by
      rw [Fintype.sum_bool]; by_cases hu : u = u₀ <;> simp [hu]
    rw [Finset.prod_congr rfl fun u _ ↦ h1 u, Finset.prod_ite_eq']
    simp
  have h2_mem : ∀ u₁ u₂ : V, u₁ ≠ u₂ →
      (∑ f : V → Bool, wt f * (if f u₁ = true ∧ f u₂ = true then (1 : ℝ) else 0)) = θ ^ 2 := by
    intro u₁ u₂ hne
    have hpt : ∀ f : V → Bool,
        wt f * (if f u₁ = true ∧ f u₂ = true then (1 : ℝ) else 0) =
          ∏ u : V, (if u = u₁ ∨ u = u₂ then (if f u then θ else 0)
            else (if f u then θ else 1 - θ)) := by
      intro f
      by_cases hf12 : f u₁ = true ∧ f u₂ = true
      · simp only [hf12, and_self, ↓reduceIte, mul_one]
        refine Finset.prod_congr rfl fun u _ ↦ ?_
        rcases eq_or_ne u u₁ with rfl | h1
        · simp [hf12.1]
        · rcases eq_or_ne u u₂ with rfl | h2
          · simp [hf12.2]
          · simp [h1, h2]
      · simp only [hf12, ↓reduceIte, mul_zero]
        symm
        rcases not_and_or.mp hf12 with h1 | h2
        · exact Finset.prod_eq_zero (Finset.mem_univ u₁) (by simp [h1])
        · exact Finset.prod_eq_zero (Finset.mem_univ u₂) (by simp [h2])
    simp_rw [hpt]
    rw [← Fintype.prod_sum (fun (u : V) (b : Bool) ↦
      if u = u₁ ∨ u = u₂ then (if b then θ else 0) else (if b then θ else 1 - θ))]
    have h1 : ∀ u : V,
        (∑ b : Bool, if u = u₁ ∨ u = u₂ then (if b then θ else 0)
          else (if b then θ else 1 - θ)) =
          if u ∈ ({u₁, u₂} : Finset V) then θ else 1 := fun u ↦ by
      rw [Fintype.sum_bool]
      by_cases hu : u = u₁ ∨ u = u₂ <;> simp [hu, Finset.mem_insert, Finset.mem_singleton]
    rw [Finset.prod_congr rfl fun u _ ↦ h1 u, ← Finset.prod_filter]
    have hfilt : Finset.univ.filter (· ∈ ({u₁, u₂} : Finset V)) = {u₁, u₂} := by
      ext u; simp
    rw [hfilt, Finset.prod_const, Finset.card_pair hne]
  let T : (V → Bool) → Finset α := fun f ↦
    (Finset.univ.filter (fun u : V ↦ f u = true)).map ⟨Subtype.val, Subtype.val_injective⟩
  have hmem_T : ∀ (f : V → Bool) (u : V), (u : α) ∈ T f ↔ f u = true := by
    intro f u
    simp only [T, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Subtype.exists]
    exact ⟨fun ⟨a, ha, hfa, heq⟩ ↦ by
        have hu_eq : (⟨a, ha⟩ : V) = u := Subtype.ext heq
        exact hu_eq ▸ hfa,
      fun hfu ↦ ⟨u.1, u.2, hfu, rfl⟩⟩
  let B_pairs := (U ×ˢ U).filter (fun p ↦ R p.1 p.2)
  have hpt_bound : ∀ f : V → Bool,
      (#(T f) : ℝ) - (#(B_pairs.filter (fun p ↦ p.1 ∈ T f ∧ p.2 ∈ T f)) : ℝ) ≤ (M : ℝ) := by
    intro f
    let C := (T f).filter (fun a ↦ ∀ b ∈ T f, ¬ R a b)
    have hCU : C ⊆ U := (Finset.filter_subset _ _).trans fun a ha ↦ by
      obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp ha; exact u.2
    have hC_free : ∀ a ∈ C, ∀ b ∈ C, ¬ R a b := fun a ha b hb ↦
      (Finset.mem_filter.mp ha).2 b (Finset.mem_filter.mp hb).1
    have hCM : #C ≤ M := hM C hCU hC_free
    let rem := (T f).filter (fun a ↦ ¬ (∀ b ∈ T f, ¬ R a b))
    have hsplit : #(T f) = #C + #rem :=
      (Finset.card_filter_add_card_filter_not (s := T f) (fun a ↦ ∀ b ∈ T f, ¬ R a b)).symm
    have hrem_le : #rem ≤ #(B_pairs.filter (fun p ↦ p.1 ∈ T f ∧ p.2 ∈ T f)) := by
      have hex : ∀ a ∈ rem, ∃ b ∈ T f, R a b := fun a ha ↦ by
        have hnot := (Finset.mem_filter.mp ha).2
        push Not at hnot; exact hnot
      let pick : ∀ a, a ∈ rem → α := fun a ha ↦ Classical.choose (hex a ha)
      have hpick_spec : ∀ a (ha : a ∈ rem), pick a ha ∈ T f ∧ R a (pick a ha) :=
        fun a ha ↦ Classical.choose_spec (hex a ha)
      have hTU : T f ⊆ U := fun a ha ↦ by
        obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp ha; exact u.2
      refine Finset.card_le_card_of_injOn (fun a ↦ if ha : a ∈ rem then (a, pick a ha) else (a, a))
        (fun a ha ↦ ?_) (fun a₁ ha₁ a₂ ha₂ heq ↦ ?_)
      · have ha' : a ∈ rem := Finset.mem_coe.mp ha
        simp only [ha', ↓reduceDIte]
        obtain ⟨hbT, hRab⟩ := hpick_spec a ha'
        have haT : a ∈ T f := (Finset.mem_filter.mp ha').1
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hTU haT, hTU hbT⟩, hRab⟩, haT, hbT⟩)
      · have ha₁' : a₁ ∈ rem := Finset.mem_coe.mp ha₁
        have ha₂' : a₂ ∈ rem := Finset.mem_coe.mp ha₂
        simp only [ha₁', ha₂', ↓reduceDIte] at heq
        exact (Prod.mk.inj heq).1
    have h1 : (#(T f) : ℝ) = (#C : ℝ) + (#rem : ℝ) := by exact_mod_cast hsplit
    have h2 : (#rem : ℝ) ≤ #(B_pairs.filter (fun p ↦ p.1 ∈ T f ∧ p.2 ∈ T f)) := by
      exact_mod_cast hrem_le
    have h3 : (#C : ℝ) ≤ (M : ℝ) := by exact_mod_cast hCM
    linarith
  have hsum_ineq : (∑ f : V → Bool,
      wt f * ((#(T f) : ℝ) - (#(B_pairs.filter (fun p ↦ p.1 ∈ T f ∧ p.2 ∈ T f)) : ℝ))) ≤
      (M : ℝ) := by
    calc (∑ f : V → Bool,
          wt f * ((#(T f) : ℝ) - (#(B_pairs.filter (fun p ↦ p.1 ∈ T f ∧ p.2 ∈ T f)) : ℝ)))
        ≤ ∑ f : V → Bool, wt f * (M : ℝ) :=
          Finset.sum_le_sum fun f _ ↦ mul_le_mul_of_nonneg_left (hpt_bound f) (hwt_nn f)
      _ = (M : ℝ) := by rw [← Finset.sum_mul, hsum_wt, one_mul]
  have hsum_T : (∑ f : V → Bool, wt f * (#(T f) : ℝ)) = θ * (#U : ℝ) := by
    have hcard_T : ∀ f : V → Bool,
        (#(T f) : ℝ) = ∑ u : V, (if f u then (1 : ℝ) else 0) := fun f ↦ by
      dsimp [T]
      rw [Finset.card_map, Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun u _ ↦ by split_ifs <;> simp
    have hcard_V : (Fintype.card V : ℝ) = (#U : ℝ) := by
      have hc : Fintype.card V = #U := by
        rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset]
      exact_mod_cast hc
    simp_rw [hcard_T, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [h1_mem]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_V, mul_comm]
  have hsum_B : (∑ f : V → Bool,
      wt f * (#(B_pairs.filter (fun p ↦ p.1 ∈ T f ∧ p.2 ∈ T f)) : ℝ)) =
      θ ^ 2 * (#B_pairs : ℝ) := by
    have hcard_B : ∀ f : V → Bool,
        (#(B_pairs.filter (fun p ↦ p.1 ∈ T f ∧ p.2 ∈ T f)) : ℝ) =
          ∑ p ∈ B_pairs, (if p.1 ∈ T f ∧ p.2 ∈ T f then (1 : ℝ) else 0) := fun f ↦ by
      rw [Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> simp
    simp_rw [hcard_B, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm : ∀ p ∈ B_pairs,
        (∑ f : V → Bool, wt f * (if p.1 ∈ T f ∧ p.2 ∈ T f then (1 : ℝ) else 0)) = θ ^ 2 := by
      intro ⟨a, b⟩ hp
      obtain ⟨habU, hRab⟩ := Finset.mem_filter.mp hp
      obtain ⟨haU, hbU⟩ := Finset.mem_product.mp habU
      dsimp only at hRab haU hbU
      let ua : V := ⟨a, haU⟩
      let ub : V := ⟨b, hbU⟩
      have hne : ua ≠ ub := by
        intro h
        have hab : a = b := congrArg Subtype.val h
        subst hab
        exact hirr a hRab
      have hcongr : ∀ f : V → Bool,
          (if a ∈ T f ∧ b ∈ T f then (1 : ℝ) else 0) =
            (if f ua = true ∧ f ub = true then (1 : ℝ) else 0) := fun f ↦ by
        have ha_iff : a ∈ T f ↔ f ua = true := hmem_T f ua
        have hb_iff : b ∈ T f ↔ f ub = true := hmem_T f ub
        simp only [ha_iff, hb_iff]
      simp_rw [hcongr]
      exact h2_mem ua ub hne
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_comm]
  simp_rw [mul_sub, Finset.sum_sub_distrib] at hsum_ineq
  linarith

end Helpers

/-! ### 2. Cramér-Tilted Good Subgraph Model and Radon–Nikodym Bound -/

section TiltedModel

/-- Model event on `SimpleGraph (Fin k')`: local `t_val`-stability together with hereditary
`(q, η₂)`-edge-density balance on all subsets `U` of size `#U ≥ α₀ * k'`. -/
def isGoodModel (k' t_val : ℕ) (q α₀ η₂ : ℝ) (H : _root_.SimpleGraph (Fin k')) : Prop :=
  H.IsLocalStableSet t_val Set.univ ∧
    ∀ U : Finset (Fin k'), α₀ * (k' : ℝ) ≤ (#U : ℝ) →
      |((H.induce (U : Set (Fin k'))).edgeSet.ncard : ℝ) - q * ((#U).choose 2 : ℝ)| ≤
        η₂ * ((#U).choose 2 : ℝ)

/-- Under the tilted measure `G(Fin k', q_ui)`, `isGoodModel` holds with probability at least `1/2`
whenever the vertex-degree and subset-edge-density Chernoff tails are each at most `1/4`. -/
lemma tilted_good_prob_ge_half {k' t_val : ℕ} (_hk'1 : 1 ≤ k')
    (q_ui : unitInterval) (hq0 : 0 < (q_ui : ℝ))
    {η α₀ η₂ : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    (_hα₀_pos : 0 < α₀) (hη₂_pos : 0 < η₂) (hη₂_le : η₂ ≤ (q_ui : ℝ))
    (hdeg_mean : (1 + η / 2) * ((q_ui : ℝ) * ((k' - 1 : ℕ) : ℝ)) ≤ (t_val : ℝ))
    (hdeg_tail : (k' : ℝ) *
      Real.exp (-((q_ui : ℝ) * ((k' - 1 : ℕ) : ℝ)) * (η / 2) ^ 2 / 3) ≤ 1 / 4)
    (hbal_tail : (2 : ℝ) ^ k' *
      (2 * Real.exp (-((⌈α₀ * (k' : ℝ)⌉₊).choose 2 : ℝ) * η₂ ^ 2 / (3 * (q_ui : ℝ)))) ≤ 1 / 4) :
    (1 / 2 : ℝ) ≤ (G(Fin k', q_ui)).real
      {H : _root_.SimpleGraph (Fin k') | isGoodModel k' t_val (q_ui : ℝ) α₀ η₂ H} := by
  classical
  have hdeg_fail : (G(Fin k', q_ui)).real
      {H : _root_.SimpleGraph (Fin k') | ¬ H.IsLocalStableSet t_val Set.univ} ≤ 1 / 4 := by
    have hcov : {H : _root_.SimpleGraph (Fin k') | ¬ H.IsLocalStableSet t_val Set.univ} ⊆
        ⋃ v ∈ (Finset.univ : Finset (Fin k')),
          {H : _root_.SimpleGraph (Fin k') |
            (1 + η / 2) * ((q_ui : ℝ) * ((k' - 1 : ℕ) : ℝ)) ≤ (H.degree v : ℝ)} := by
      intro H hH
      rw [Set.mem_ofPred_eq, _root_.SimpleGraph.isLocalStableSet_iff_encard_le] at hH
      push Not at hH
      obtain ⟨v, _, hv⟩ := hH
      rw [Set.inter_univ, ← H.coe_neighborFinset v, Set.encard_coe_eq_coe_finsetCard,
        Nat.cast_lt] at hv
      have hdeg_gt : (t_val : ℝ) < (H.degree v : ℝ) := by exact_mod_cast hv
      exact Set.mem_biUnion (Finset.mem_univ v) (hdeg_mean.trans hdeg_gt.le)
    have hpt : ∀ v ∈ (Finset.univ : Finset (Fin k')),
        (G(Fin k', q_ui)).real {H : _root_.SimpleGraph (Fin k') |
          (1 + η / 2) * ((q_ui : ℝ) * ((k' - 1 : ℕ) : ℝ)) ≤ (H.degree v : ℝ)} ≤
          Real.exp (-((q_ui : ℝ) * ((k' - 1 : ℕ) : ℝ)) * (η / 2) ^ 2 / 3) := by
      intro v _
      let starV : Finset (Sym2 (Fin k')) := (Finset.univ.erase v).image fun u ↦ s(v, u)
      have hstar_nd : ∀ e ∈ starV, ¬ e.IsDiag := by
        intro e he
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp he
        rw [Sym2.mk_isDiag_iff]
        exact (Finset.mem_erase.mp hu).1.symm
      have hstar_card : #starV = k' - 1 := by
        rw [Finset.card_image_of_injOn, Finset.card_erase_of_mem (Finset.mem_univ v),
          Finset.card_univ, Fintype.card_fin]
        intro u₁ _ u₂ hu₂ heq
        rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h1, _⟩
        · exact h
        · exact False.elim ((Finset.mem_erase.mp hu₂).1 h1.symm)
      have hdeg_eq : ∀ H : _root_.SimpleGraph (Fin k'),
          #(H.edgeFinset.filter (· ∈ starV)) = H.degree v := fun H ↦ by
        rw [← H.card_neighborFinset_eq_degree]
        symm
        refine Finset.card_bij (fun u _ ↦ s(v, u))
          (fun u hu ↦ Finset.mem_filter.mpr
            ⟨_root_.SimpleGraph.mem_edgeFinset.mpr
              ((H.mem_neighborFinset v u).mp hu),
             Finset.mem_image.mpr ⟨u, Finset.mem_erase.mpr
              ⟨(H.ne_of_adj ((H.mem_neighborFinset v u).mp hu)).symm, Finset.mem_univ u⟩, rfl⟩⟩)
          (fun u₁ hu₁ _ _ heq ↦ by
            rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨_, h2⟩
            · exact h
            · exact False.elim ((H.ne_of_adj ((H.mem_neighborFinset v u₁).mp hu₁)) h2.symm))
          (fun e he ↦ by
            obtain ⟨heH, heS⟩ := Finset.mem_filter.mp he
            obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp heS
            exact ⟨u, (H.mem_neighborFinset v u).mpr
              (_root_.SimpleGraph.mem_edgeFinset.mp heH), rfl⟩)
      have hlaw := _root_.SimpleGraph.hasLaw_card_edgeFinset_filter_binomialRandom
        q_ui starV hstar_nd
      rw [hstar_card] at hlaw
      have hfn : (fun H : _root_.SimpleGraph (Fin k') ↦ #(H.edgeFinset.filter (· ∈ starV))) =
          fun H ↦ H.degree v := funext hdeg_eq
      rw [hfn] at hlaw
      exact ProbabilityTheory.measureReal_ge_one_add_mul_le_exp_div_three_of_hasLaw_binomial
        hlaw (by positivity) (by linarith)
    calc (G(Fin k', q_ui)).real {H | ¬ H.IsLocalStableSet t_val Set.univ}
        ≤ ∑ v ∈ (Finset.univ : Finset (Fin k')),
            Real.exp (-((q_ui : ℝ) * ((k' - 1 : ℕ) : ℝ)) * (η / 2) ^ 2 / 3) :=
          (measureReal_mono (μ := G(Fin k', q_ui)) hcov (measure_ne_top _ _)).trans
            ((measureReal_biUnion_finset_le_prob (G(Fin k', q_ui)) _ _).trans
              (Finset.sum_le_sum hpt))
      _ = (k' : ℝ) * Real.exp (-((q_ui : ℝ) * ((k' - 1 : ℕ) : ℝ)) * (η / 2) ^ 2 / 3) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ 1 / 4 := hdeg_tail
  have hbal_fail : (G(Fin k', q_ui)).real
      {H : _root_.SimpleGraph (Fin k') |
        ¬ ∀ U : Finset (Fin k'), α₀ * (k' : ℝ) ≤ (#U : ℝ) →
          |((H.induce (U : Set (Fin k'))).edgeSet.ncard : ℝ) -
            (q_ui : ℝ) * ((#U).choose 2 : ℝ)| ≤ η₂ * ((#U).choose 2 : ℝ)} ≤ 1 / 4 := by
    let bigU := (Finset.univ : Finset (Finset (Fin k'))).filter
      (fun U ↦ α₀ * (k' : ℝ) ≤ (#U : ℝ))
    have hcov : {H : _root_.SimpleGraph (Fin k') |
        ¬ ∀ U : Finset (Fin k'), α₀ * (k' : ℝ) ≤ (#U : ℝ) →
          |((H.induce (U : Set (Fin k'))).edgeSet.ncard : ℝ) -
            (q_ui : ℝ) * ((#U).choose 2 : ℝ)| ≤ η₂ * ((#U).choose 2 : ℝ)} ⊆
        ⋃ U ∈ bigU, {H : _root_.SimpleGraph (Fin k') |
          η₂ * ((#U).choose 2 : ℝ) <
            |((H.induce (U : Set (Fin k'))).edgeSet.ncard : ℝ) -
              (q_ui : ℝ) * ((#U).choose 2 : ℝ)|} := by
      intro H hH
      rw [Set.mem_ofPred_eq] at hH
      push Not at hH
      obtain ⟨U, hUα, hUgt⟩ := hH
      exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ U, hUα⟩) hUgt
    have hpt : ∀ U ∈ bigU,
        (G(Fin k', q_ui)).real {H : _root_.SimpleGraph (Fin k') |
          η₂ * ((#U).choose 2 : ℝ) <
            |((H.induce (U : Set (Fin k'))).edgeSet.ncard : ℝ) -
              (q_ui : ℝ) * ((#U).choose 2 : ℝ)|} ≤
          2 * Real.exp (-((⌈α₀ * (k' : ℝ)⌉₊).choose 2 : ℝ) * η₂ ^ 2 / (3 * (q_ui : ℝ))) := by
      intro U hU
      have hUα : α₀ * (k' : ℝ) ≤ (#U : ℝ) := (Finset.mem_filter.mp hU).2
      let embU : (U : Set (Fin k')) ↪ Fin k' := Function.Embedding.subtype _
      have hmp := _root_.SimpleGraph.measurePreserving_comap_embedding_binomialRandom embU q_ui
      let δ_ch : ℝ := η₂ / (q_ui : ℝ)
      have hδ0 : 0 ≤ δ_ch := div_nonneg hη₂_pos.le hq0.le
      have hδ1 : δ_ch ≤ 1 := (div_le_one hq0).mpr hη₂_le
      have hch := _root_.SimpleGraph.binomialRandom_real_card_edgeFinset_sub_ge_le
        (V := (U : Set (Fin k'))) q_ui hδ0 hδ1
      dsimp only at hch
      have hcardU : Fintype.card (U : Set (Fin k')) = #U := by
        rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset]
      have hpre : {H : _root_.SimpleGraph (Fin k') |
          η₂ * ((#U).choose 2 : ℝ) <
            |((H.induce (U : Set (Fin k'))).edgeSet.ncard : ℝ) -
              (q_ui : ℝ) * ((#U).choose 2 : ℝ)|} =
          (_root_.SimpleGraph.comap embU) ⁻¹'
            {G₀ : _root_.SimpleGraph (U : Set (Fin k')) |
              δ_ch * ((q_ui : ℝ) * ((Fintype.card (U : Set (Fin k'))).choose 2 : ℝ)) <
                |(#G₀.edgeFinset : ℝ) -
                  (q_ui : ℝ) * ((Fintype.card (U : Set (Fin k'))).choose 2 : ℝ)|} := by
        ext H
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, hcardU]
        have hid : δ_ch * ((q_ui : ℝ) * ((#U).choose 2 : ℝ)) = η₂ * ((#U).choose 2 : ℝ) := by
          dsimp [δ_ch]; rw [← mul_assoc, div_mul_cancel₀ _ hq0.ne']
        have hedge : ((H.induce (U : Set (Fin k'))).edgeSet.ncard : ℝ) =
            (#(H.comap embU).edgeFinset : ℝ) := by
          have hc : (H.induce (U : Set (Fin k'))).edgeSet.ncard = #(H.comap embU).edgeFinset := by
            change (H.comap embU).edgeSet.ncard = #(H.comap embU).edgeFinset
            rw [← (H.comap embU).coe_edgeFinset, Set.ncard_coe_finset]
          exact_mod_cast hc
        rw [hid, hedge]
        exact Iff.rfl
      have hmeas_eq : (G(Fin k', q_ui)).real {H : _root_.SimpleGraph (Fin k') |
          η₂ * ((#U).choose 2 : ℝ) <
            |((H.induce (U : Set (Fin k'))).edgeSet.ncard : ℝ) -
              (q_ui : ℝ) * ((#U).choose 2 : ℝ)|} =
          (G((U : Set (Fin k')), q_ui)).real {G₀ |
            δ_ch * ((q_ui : ℝ) * ((Fintype.card (U : Set (Fin k'))).choose 2 : ℝ)) <
              |(#G₀.edgeFinset : ℝ) -
                (q_ui : ℝ) * ((Fintype.card (U : Set (Fin k'))).choose 2 : ℝ)|} := by
        rw [hpre, measureReal_def, measureReal_def,
          hmp.measure_preimage (Set.toFinite _).measurableSet.nullMeasurableSet]
      rw [hmeas_eq]
      refine hch.trans ?_
      rw [hcardU]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two
      have hceil_le : ⌈α₀ * (k' : ℝ)⌉₊ ≤ #U := Nat.ceil_le.mpr hUα
      have hchoose_le : ((⌈α₀ * (k' : ℝ)⌉₊).choose 2 : ℝ) ≤ ((#U).choose 2 : ℝ) := by
        exact_mod_cast Nat.choose_le_choose 2 hceil_le
      have hexp_eq : -((q_ui : ℝ) * ((#U).choose 2 : ℝ)) * δ_ch ^ 2 / 3 =
          -((#U).choose 2 : ℝ) * (η₂ ^ 2 / (3 * (q_ui : ℝ))) := by
        dsimp [δ_ch]
        calc -((q_ui : ℝ) * ((#U).choose 2 : ℝ)) * (η₂ / (q_ui : ℝ)) ^ 2 / 3
            = (-((#U).choose 2 : ℝ) * (η₂ ^ 2 / (3 * (q_ui : ℝ)))) *
                ((q_ui : ℝ) / (q_ui : ℝ)) := by
              rw [div_pow]; ring
          _ = -((#U).choose 2 : ℝ) * (η₂ ^ 2 / (3 * (q_ui : ℝ))) := by
              rw [div_self hq0.ne', mul_one]
      rw [hexp_eq]
      have hm := mul_le_mul_of_nonneg_right hchoose_le
        (show 0 ≤ η₂ ^ 2 / (3 * (q_ui : ℝ)) by positivity)
      linarith [show -((⌈α₀ * (k' : ℝ)⌉₊).choose 2 : ℝ) * η₂ ^ 2 / (3 * (q_ui : ℝ)) =
          -(((⌈α₀ * (k' : ℝ)⌉₊).choose 2 : ℝ) * (η₂ ^ 2 / (3 * (q_ui : ℝ)))) by ring,
        show -((#U).choose 2 : ℝ) * (η₂ ^ 2 / (3 * (q_ui : ℝ))) =
          -(((#U).choose 2 : ℝ) * (η₂ ^ 2 / (3 * (q_ui : ℝ)))) by ring]
    have hcard_bigU : (#bigU : ℝ) ≤ (2 : ℝ) ^ k' := by
      have hc : #bigU ≤ 2 ^ k' :=
        (Finset.card_le_univ bigU).trans_eq (by
          rw [Fintype.card_finset, Fintype.card_fin])
      exact_mod_cast hc
    calc (G(Fin k', q_ui)).real {H |
          ¬ ∀ U : Finset (Fin k'), α₀ * (k' : ℝ) ≤ (#U : ℝ) →
            |((H.induce (U : Set (Fin k'))).edgeSet.ncard : ℝ) -
              (q_ui : ℝ) * ((#U).choose 2 : ℝ)| ≤ η₂ * ((#U).choose 2 : ℝ)}
        ≤ ∑ _U ∈ bigU,
            2 * Real.exp (-((⌈α₀ * (k' : ℝ)⌉₊).choose 2 : ℝ) * η₂ ^ 2 / (3 * (q_ui : ℝ))) :=
          (measureReal_mono (μ := G(Fin k', q_ui)) hcov (measure_ne_top _ _)).trans
            ((measureReal_biUnion_finset_le_prob (G(Fin k', q_ui)) _ _).trans
              (Finset.sum_le_sum hpt))
      _ ≤ (2 : ℝ) ^ k' *
            (2 * Real.exp (-((⌈α₀ * (k' : ℝ)⌉₊).choose 2 : ℝ) * η₂ ^ 2 / (3 * (q_ui : ℝ)))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hcard_bigU (by positivity)
      _ ≤ 1 / 4 := hbal_tail
  have hcompl_eq : (G(Fin k', q_ui)).real
      {H : _root_.SimpleGraph (Fin k') | isGoodModel k' t_val (q_ui : ℝ) α₀ η₂ H} =
      1 - (G(Fin k', q_ui)).real
        {H : _root_.SimpleGraph (Fin k') | ¬ isGoodModel k' t_val (q_ui : ℝ) α₀ η₂ H} := by
    have hset : {H : _root_.SimpleGraph (Fin k') | ¬ isGoodModel k' t_val (q_ui : ℝ) α₀ η₂ H} =
        {H | isGoodModel k' t_val (q_ui : ℝ) α₀ η₂ H}ᶜ := rfl
    rw [hset]
    exact probReal_eq_one_sub_compl (G(Fin k', q_ui)) (Set.toFinite _).measurableSet
  have hbad_sub : {H : _root_.SimpleGraph (Fin k') | ¬ isGoodModel k' t_val (q_ui : ℝ) α₀ η₂ H} ⊆
      {H | ¬ H.IsLocalStableSet t_val Set.univ} ∪
        {H | ¬ ∀ U : Finset (Fin k'), α₀ * (k' : ℝ) ≤ (#U : ℝ) →
          |((H.induce (U : Set (Fin k'))).edgeSet.ncard : ℝ) -
            (q_ui : ℝ) * ((#U).choose 2 : ℝ)| ≤ η₂ * ((#U).choose 2 : ℝ)} := by
    intro H hH
    simp only [Set.mem_ofPred_eq, isGoodModel, not_and_or] at hH
    exact hH
  have hbad_le : (G(Fin k', q_ui)).real
      {H : _root_.SimpleGraph (Fin k') | ¬ isGoodModel k' t_val (q_ui : ℝ) α₀ η₂ H} ≤ 1 / 2 := by
    have hu := (measureReal_mono (μ := G(Fin k', q_ui)) hbad_sub (measure_ne_top _ _)).trans
      (measureReal_union_le _ _)
    linarith
  linarith

private lemma binomialRandom_real_singleton_fin {k' : ℕ} (r : unitInterval)
    (H : _root_.SimpleGraph (Fin k')) [DecidableRel H.Adj] :
    (G(Fin k', r)).real {H} =
      (r : ℝ) ^ #H.edgeFinset * (1 - (r : ℝ)) ^ (k'.choose 2 - #H.edgeFinset) := by
  let F := cliqueSym2 (Finset.univ : Finset (Fin k'))
  have hF_nd : ∀ e ∈ F, ¬ e.IsDiag := fun e he ↦ not_isDiag_of_mem_cliqueSym2 e he
  have hsub : H.edgeFinset ⊆ F := by
    intro e he
    induction e using Sym2.ind with | _ u v =>
    have hadj := _root_.SimpleGraph.mem_edgeFinset.mp he
    exact mem_cliqueSym2_iff.mpr ⟨Finset.mem_univ u, Finset.mem_univ v, H.ne_of_adj hadj⟩
  have hset : ({H} : Set (_root_.SimpleGraph (Fin k'))) =
      {G | ∀ e ∈ F, e ∈ G.edgeSet ↔ e ∈ H.edgeFinset} := by
    ext G
    simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq]
    refine ⟨by rintro rfl e _; exact _root_.SimpleGraph.mem_edgeFinset.symm, fun h ↦ ?_⟩
    ext u v
    rcases eq_or_ne u v with rfl | hne
    · simp
    · have heF : s(u, v) ∈ F := mem_cliqueSym2_iff.mpr ⟨Finset.mem_univ u, Finset.mem_univ v, hne⟩
      simpa [_root_.SimpleGraph.mem_edgeSet, _root_.SimpleGraph.mem_edgeFinset] using h s(u, v) heF
  rw [hset, binomialRandom_real_cyl r hF_nd hsub, cylWeight_def,
    Finset.card_sdiff_of_subset hsub, card_cliqueSym2, Finset.card_univ, Fintype.card_fin]

/-- Cramér-tilted Radon–Nikodym lower bound transferring `isGoodModel` mass from `G(Fin k', q_ui)`
to `G(Fin k', p)`. -/
lemma radon_nikodym_good_prob_lower {k' t_val : ℕ}
    (p q_ui : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hq0 : 0 < (q_ui : ℝ)) (hqp : (q_ui : ℝ) < (p : ℝ))
    {α₀ η₂ : ℝ} (hα₀_le : α₀ ≤ 1)
    (hq_good : (1 / 2 : ℝ) ≤ (G(Fin k', q_ui)).real
      {H : _root_.SimpleGraph (Fin k') | isGoodModel k' t_val (q_ui : ℝ) α₀ η₂ H}) :
    (1 / 2 : ℝ) * Real.exp (-(k'.choose 2 : ℝ) *
        (bernoulliKL (p : ℝ) (q_ui : ℝ) + tiltLogLip (p : ℝ) (q_ui : ℝ) * η₂)) ≤
      (G(Fin k', p)).real
        {H : _root_.SimpleGraph (Fin k') | isGoodModel k' t_val (q_ui : ℝ) α₀ η₂ H} := by
  classical
  have hq1 : (q_ui : ℝ) < 1 := hqp.trans hp1
  have h1p : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
  have h1q : 0 < 1 - (q_ui : ℝ) := sub_pos.mpr hq1
  let goodF := (Finset.univ : Finset (_root_.SimpleGraph (Fin k'))).filter
    (isGoodModel k' t_val (q_ui : ℝ) α₀ η₂)
  have hsum_rel : ∀ r : unitInterval,
      (G(Fin k', r)).real
        {H : _root_.SimpleGraph (Fin k') | isGoodModel k' t_val (q_ui : ℝ) α₀ η₂ H} =
      ∑ H ∈ goodF, (G(Fin k', r)).real {H} := by
    intro r
    have hset : {H : _root_.SimpleGraph (Fin k') | isGoodModel k' t_val (q_ui : ℝ) α₀ η₂ H} =
        ⋃ H ∈ goodF, ({H} : Set (_root_.SimpleGraph (Fin k'))) := by
      ext H; simp [goodF]
    have hdisj : (goodF : Set (_root_.SimpleGraph (Fin k'))).PairwiseDisjoint
        (fun H ↦ ({H} : Set (_root_.SimpleGraph (Fin k')))) :=
      fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne
    rw [hset, measureReal_def,
      measure_biUnion_finset hdisj fun _ _ ↦ (Set.toFinite _).measurableSet,
      ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]
    rfl
  let factor : ℝ := Real.exp (-(k'.choose 2 : ℝ) *
    (bernoulliKL (p : ℝ) (q_ui : ℝ) + tiltLogLip (p : ℝ) (q_ui : ℝ) * η₂))
  have hpt : ∀ H ∈ goodF,
      (G(Fin k', q_ui)).real {H} * factor ≤ (G(Fin k', p)).real {H} := by
    intro H hH
    have hgood := (Finset.mem_filter.mp hH).2
    have hU_univ : α₀ * (k' : ℝ) ≤ (#(Finset.univ : Finset (Fin k')) : ℝ) := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact mul_le_of_le_one_left (Nat.cast_nonneg k') hα₀_le
    have hbal := hgood.2 Finset.univ hU_univ
    have hind_card :
        (H.induce ((Finset.univ : Finset (Fin k')) : Set (Fin k'))).edgeSet.ncard =
          #H.edgeFinset := by
      rw [← (H.induce _).coe_edgeFinset, Set.ncard_coe_finset,
        card_edgeFinset_induce_eq_filter_cliqueSym2 H Finset.univ]
      have hsub : H.edgeFinset ⊆ cliqueSym2 Finset.univ := by
        intro e he
        induction e using Sym2.ind with | _ u v =>
        exact mem_cliqueSym2_iff.mpr ⟨Finset.mem_univ u, Finset.mem_univ v,
          H.ne_of_adj (_root_.SimpleGraph.mem_edgeFinset.mp he)⟩
      rw [Finset.filter_true_of_mem fun e he ↦ hsub he]
    rw [hind_card, Finset.card_univ, Fintype.card_fin] at hbal
    set m := #H.edgeFinset
    set N' := k'.choose 2
    have hm_le : m ≤ N' := by
      have hsub : H.edgeFinset ⊆ cliqueSym2 Finset.univ := by
        intro e he
        induction e using Sym2.ind with | _ u v =>
        exact mem_cliqueSym2_iff.mpr ⟨Finset.mem_univ u, Finset.mem_univ v,
          H.ne_of_adj (_root_.SimpleGraph.mem_edgeFinset.mp he)⟩
      exact (Finset.card_le_card hsub).trans_eq
        (by rw [card_cliqueSym2, Finset.card_univ, Fintype.card_fin])
    rw [binomialRandom_real_singleton_fin p H, binomialRandom_real_singleton_fin q_ui H]
    have hexp_p : (p : ℝ) ^ m * (1 - (p : ℝ)) ^ (N' - m) =
        Real.exp ((m : ℝ) * Real.log (p : ℝ) + ((N' - m : ℕ) : ℝ) * Real.log (1 - (p : ℝ))) := by
      rw [Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul,
        Real.exp_log hp0, Real.exp_log h1p]
    have hexp_q : (q_ui : ℝ) ^ m * (1 - (q_ui : ℝ)) ^ (N' - m) =
        Real.exp ((m : ℝ) * Real.log (q_ui : ℝ) +
          ((N' - m : ℕ) : ℝ) * Real.log (1 - (q_ui : ℝ))) := by
      rw [Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul,
        Real.exp_log hq0, Real.exp_log h1q]
    rw [hexp_p, hexp_q]
    dsimp [factor]
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hNm : ((N' - m : ℕ) : ℝ) = (N' : ℝ) - (m : ℝ) := Nat.cast_sub hm_le
    rw [hNm, bernoulliKL_def, tiltLogLip_def]
    have hl1 : Real.log ((q_ui : ℝ) / (p : ℝ)) = Real.log (q_ui : ℝ) - Real.log (p : ℝ) :=
      Real.log_div hq0.ne' hp0.ne'
    have hl2 : Real.log ((1 - (q_ui : ℝ)) / (1 - (p : ℝ))) =
        Real.log (1 - (q_ui : ℝ)) - Real.log (1 - (p : ℝ)) :=
      Real.log_div h1q.ne' h1p.ne'
    have hl3 : Real.log ((p : ℝ) / (q_ui : ℝ)) = Real.log (p : ℝ) - Real.log (q_ui : ℝ) :=
      Real.log_div hp0.ne' hq0.ne'
    have hl4 : Real.log ((1 - (p : ℝ)) / (1 - (q_ui : ℝ))) =
        Real.log (1 - (p : ℝ)) - Real.log (1 - (q_ui : ℝ)) :=
      Real.log_div h1p.ne' h1q.ne'
    rw [hl1, hl2, hl3, hl4]
    let D_log := (Real.log (p : ℝ) - Real.log (q_ui : ℝ)) -
      (Real.log (1 - (p : ℝ)) - Real.log (1 - (q_ui : ℝ)))
    have _hid : ((m : ℝ) * Real.log (p : ℝ) + ((N' : ℝ) - (m : ℝ)) * Real.log (1 - (p : ℝ))) -
        ((m : ℝ) * Real.log (q_ui : ℝ) + ((N' : ℝ) - (m : ℝ)) * Real.log (1 - (q_ui : ℝ))) =
        -(N' : ℝ) * ((q_ui : ℝ) * (Real.log (q_ui : ℝ) - Real.log (p : ℝ)) +
          (1 - (q_ui : ℝ)) * (Real.log (1 - (q_ui : ℝ)) - Real.log (1 - (p : ℝ)))) +
        ((m : ℝ) - (q_ui : ℝ) * (N' : ℝ)) * D_log := by
      dsimp [D_log]; ring
    have habs_prod : -(|D_log| * (η₂ * (N' : ℝ))) ≤ ((m : ℝ) - (q_ui : ℝ) * (N' : ℝ)) * D_log := by
      have h1 : |((m : ℝ) - (q_ui : ℝ) * (N' : ℝ)) * D_log| ≤ (η₂ * (N' : ℝ)) * |D_log| := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right hbal (abs_nonneg D_log)
      linarith [neg_abs_le (((m : ℝ) - (q_ui : ℝ) * (N' : ℝ)) * D_log),
        show (η₂ * (N' : ℝ)) * |D_log| = |D_log| * (η₂ * (N' : ℝ)) by ring]
    linarith [show -(N' : ℝ) * ((q_ui : ℝ) * (Real.log (q_ui : ℝ) - Real.log (p : ℝ)) +
        (1 - (q_ui : ℝ)) * (Real.log (1 - (q_ui : ℝ)) - Real.log (1 - (p : ℝ))) +
        |D_log| * η₂) =
      -(N' : ℝ) * ((q_ui : ℝ) * (Real.log (q_ui : ℝ) - Real.log (p : ℝ)) +
        (1 - (q_ui : ℝ)) * (Real.log (1 - (q_ui : ℝ)) - Real.log (1 - (p : ℝ)))) -
      |D_log| * (η₂ * (N' : ℝ)) by ring]
  rw [hsum_rel p]
  rw [hsum_rel q_ui] at hq_good
  calc (1 / 2 : ℝ) * factor
      ≤ (∑ H ∈ goodF, (G(Fin k', q_ui)).real {H}) * factor :=
        mul_le_mul_of_nonneg_right hq_good (by dsimp [factor]; positivity)
    _ = ∑ H ∈ goodF, (G(Fin k', q_ui)).real {H} * factor := Finset.sum_mul _ _ _
    _ ≤ ∑ H ∈ goodF, (G(Fin k', p)).real {H} := Finset.sum_le_sum hpt

/-- Edge-subset formulation of local `t_val`-stability and hereditary `(q, η₂)`-balance on `A`. -/
def goodEdgePred {n : ℕ} (t_val : ℕ) (q α₀ η₂ : ℝ) (A : Finset (Fin n))
    (S : Finset (Sym2 (Fin n))) : Prop :=
  (∀ v ∈ A, #(A.filter (fun u ↦ u ≠ v ∧ s(v, u) ∈ S)) ≤ t_val) ∧
    (∀ U ⊆ A, α₀ * (#A : ℝ) ≤ (#U : ℝ) →
      |(#(S.filter (· ∈ cliqueSym2 U)) : ℝ) - q * ((#U).choose 2 : ℝ)| ≤
        η₂ * ((#U).choose 2 : ℝ))

/-- Definitional expansion of `PaperLib.SimpleGraph.goodEdgePred`. -/
lemma goodEdgePred_def {n : ℕ} (t_val : ℕ) (q α₀ η₂ : ℝ) (A : Finset (Fin n))
    (S : Finset (Sym2 (Fin n))) :
    goodEdgePred t_val q α₀ η₂ A S ↔
      (∀ v ∈ A, #(A.filter (fun u ↦ u ≠ v ∧ s(v, u) ∈ S)) ≤ t_val) ∧
        (∀ U ⊆ A, α₀ * (#A : ℝ) ≤ (#U : ℝ) →
          |(#(S.filter (· ∈ cliqueSym2 U)) : ℝ) - q * ((#U).choose 2 : ℝ)| ≤
            η₂ * ((#U).choose 2 : ℝ)) := by
  unfold goodEdgePred; rfl

/-- Graph-level good-subgraph predicate on `A ⊆ Fin n`. -/
def goodSubgraph {n : ℕ} (t_val : ℕ) (q α₀ η₂ : ℝ) (A : Finset (Fin n))
    (G : _root_.SimpleGraph (Fin n)) : Prop :=
  goodEdgePred t_val q α₀ η₂ A (graphEdgesIn (cliqueSym2 A) G)

/-- Definitional expansion of `PaperLib.SimpleGraph.goodSubgraph`. -/
lemma goodSubgraph_def {n : ℕ} (t_val : ℕ) (q α₀ η₂ : ℝ) (A : Finset (Fin n))
    (G : _root_.SimpleGraph (Fin n)) :
    goodSubgraph t_val q α₀ η₂ A G ↔
      goodEdgePred t_val q α₀ η₂ A (graphEdgesIn (cliqueSym2 A) G) := by
  unfold goodSubgraph; rfl

/-- Any `goodSubgraph` vertex subset `A` is locally `t_val`-stable in `G`. -/
lemma isLocalStableSet_of_goodSubgraph {n t_val : ℕ} {q α₀ η₂ : ℝ}
    {A : Finset (Fin n)} {G : _root_.SimpleGraph (Fin n)}
    (h : goodSubgraph t_val q α₀ η₂ A G) :
    G.IsLocalStableSet t_val (A : Set (Fin n)) := by
  rw [_root_.SimpleGraph.isLocalStableSet_iff_encard_le]
  intro v hvA
  have hdeg := h.1 v hvA
  let nb := A.filter (fun u ↦ u ≠ v ∧ s(v, u) ∈ graphEdgesIn (cliqueSym2 A) G)
  have hsub : G.neighborSet v ∩ (A : Set (Fin n)) ⊆ (nb : Set (Fin n)) := by
    intro u ⟨hadj, huA⟩
    have huv : u ≠ v := (G.ne_of_adj hadj).symm
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨huA, huv,
      mem_graphEdgesIn.mpr ⟨mem_cliqueSym2_iff.mpr ⟨hvA, huA, huv.symm⟩,
        by rwa [_root_.SimpleGraph.mem_edgeSet]⟩⟩)
  calc (G.neighborSet v ∩ (A : Set (Fin n))).encard
      ≤ (nb : Set (Fin n)).encard := Set.encard_le_encard hsub
    _ = (#nb : ℕ∞) := Set.encard_coe_eq_coe_finsetCard nb
    _ ≤ (t_val : ℕ∞) := Nat.cast_le.mpr hdeg

private lemma goodSubgraph_iff_comap_orderIso {n k' t_val : ℕ} {q α₀ η₂ : ℝ}
    {A : Finset (Fin n)} (hAc : #A = k') (G : _root_.SimpleGraph (Fin n)) :
    goodSubgraph t_val q α₀ η₂ A G ↔
      isGoodModel k' t_val q α₀ η₂
        (G.comap ((A.orderIsoOfFin hAc).toEquiv.toEmbedding.trans
          (Function.Embedding.subtype (· ∈ A)))) := by
  classical
  let iso := A.orderIsoOfFin hAc
  let emb : Fin k' ↪ Fin n := iso.toEquiv.toEmbedding.trans (Function.Embedding.subtype (· ∈ A))
  have hemb_mem : ∀ i : Fin k', emb i ∈ A := fun i ↦ (iso i).2
  have hemb_surj : ∀ u ∈ A, ∃ i : Fin k', emb i = u := fun u hu ↦
    ⟨iso.symm ⟨u, hu⟩, congrArg Subtype.val (iso.apply_symm_apply ⟨u, hu⟩)⟩
  set H := G.comap emb
  have hloc_iff : (∀ v ∈ A,
      #(A.filter (fun u ↦ u ≠ v ∧ s(v, u) ∈ graphEdgesIn (cliqueSym2 A) G)) ≤ t_val) ↔
      H.IsLocalStableSet t_val Set.univ := by
    rw [_root_.SimpleGraph.isLocalStableSet_iff_encard_le]
    have hdeg_i : ∀ i : Fin k',
        (H.neighborSet i ∩ Set.univ).encard =
          (#(A.filter (fun u ↦ u ≠ emb i ∧
            s(emb i, u) ∈ graphEdgesIn (cliqueSym2 A) G)) : ℕ∞) := by
      intro i
      rw [Set.inter_univ, ← H.coe_neighborFinset i, Set.encard_coe_eq_coe_finsetCard]
      congr 1
      refine Finset.card_bij (fun j _ ↦ emb j)
        (fun j hj ↦ ?_)
        (fun _ _ _ _ h ↦ emb.injective h)
        (fun u hu ↦ ?_)
      · have hadj : G.Adj (emb i) (emb j) := (H.mem_neighborFinset i j).mp hj
        have hne : emb j ≠ emb i := (G.ne_of_adj hadj).symm
        exact Finset.mem_filter.mpr ⟨hemb_mem j, hne,
          mem_graphEdgesIn.mpr ⟨mem_cliqueSym2_iff.mpr ⟨hemb_mem i, hemb_mem j, hne.symm⟩,
            by rwa [_root_.SimpleGraph.mem_edgeSet]⟩⟩
      · obtain ⟨huA, hne, he⟩ := Finset.mem_filter.mp hu
        obtain ⟨j, rfl⟩ := hemb_surj u huA
        have he_edge := (mem_graphEdgesIn.mp he).2
        rw [_root_.SimpleGraph.mem_edgeSet] at he_edge
        exact ⟨j, (H.mem_neighborFinset i j).mpr he_edge, rfl⟩
    refine ⟨fun h i _ ↦ ?_, fun h v hvA ↦ ?_⟩
    · rw [hdeg_i i, Nat.cast_le]
      exact h (emb i) (hemb_mem i)
    · obtain ⟨i, rfl⟩ := hemb_surj v hvA
      have hi := h i (Set.mem_univ i)
      rwa [hdeg_i i, Nat.cast_le] at hi
  have hbal_iff : (∀ U ⊆ A, α₀ * (#A : ℝ) ≤ (#U : ℝ) →
      |(#((graphEdgesIn (cliqueSym2 A) G).filter (· ∈ cliqueSym2 U)) : ℝ) -
        q * ((#U).choose 2 : ℝ)| ≤ η₂ * ((#U).choose 2 : ℝ)) ↔
      (∀ U₀ : Finset (Fin k'), α₀ * (k' : ℝ) ≤ (#U₀ : ℝ) →
        |((H.induce (U₀ : Set (Fin k'))).edgeSet.ncard : ℝ) - q * ((#U₀).choose 2 : ℝ)| ≤
          η₂ * ((#U₀).choose 2 : ℝ)) := by
    rw [hAc]
    have hedge_U₀ : ∀ U₀ : Finset (Fin k'),
        (H.induce (U₀ : Set (Fin k'))).edgeSet.ncard =
          #((graphEdgesIn (cliqueSym2 A) G).filter (· ∈ cliqueSym2 (U₀.map emb))) := by
      intro U₀
      rw [← (H.induce (U₀ : Set (Fin k'))).coe_edgeFinset, Set.ncard_coe_finset,
        card_edgeFinset_induce_eq_filter_cliqueSym2 H U₀]
      refine Finset.card_bij (fun e _ ↦ Sym2.map emb e)
        (fun e he ↦ ?_)
        (fun _ _ _ _ h ↦ Sym2.map.injective emb.injective h)
        (fun e he ↦ ?_)
      · induction e using Sym2.ind with | _ i j =>
        obtain ⟨heH, heU⟩ := Finset.mem_filter.mp he
        obtain ⟨hiU, hjU, hij⟩ := mem_cliqueSym2_iff.mp heU
        have hadj : G.Adj (emb i) (emb j) := _root_.SimpleGraph.mem_edgeFinset.mp heH
        exact Finset.mem_filter.mpr
          ⟨mem_graphEdgesIn.mpr
            ⟨mem_cliqueSym2_iff.mpr ⟨hemb_mem i, hemb_mem j, emb.injective.ne hij⟩,
              by change s(emb i, emb j) ∈ G.edgeSet; rwa [_root_.SimpleGraph.mem_edgeSet]⟩,
           mem_cliqueSym2_iff.mpr ⟨Finset.mem_map_of_mem emb hiU,
            Finset.mem_map_of_mem emb hjU, emb.injective.ne hij⟩⟩
      · induction e using Sym2.ind with | _ x y =>
        obtain ⟨heGA, heU⟩ := Finset.mem_filter.mp he
        obtain ⟨hxM, hyM, hxy⟩ := mem_cliqueSym2_iff.mp heU
        obtain ⟨i, hiU, rfl⟩ := Finset.mem_map.mp hxM
        obtain ⟨j, hjU, rfl⟩ := Finset.mem_map.mp hyM
        have hij : i ≠ j := fun h ↦ hxy (congrArg emb h)
        have hadj := (mem_graphEdgesIn.mp heGA).2
        rw [_root_.SimpleGraph.mem_edgeSet] at hadj
        exact ⟨s(i, j), Finset.mem_filter.mpr
          ⟨_root_.SimpleGraph.mem_edgeFinset.mpr hadj,
           mem_cliqueSym2_iff.mpr ⟨hiU, hjU, hij⟩⟩, rfl⟩
    refine ⟨fun h U₀ hU₀ ↦ ?_, fun h U hUA hU ↦ ?_⟩
    · have hsub : U₀.map emb ⊆ A := by
        intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx; exact hemb_mem i
      have hc : #(U₀.map emb) = #U₀ := Finset.card_map emb
      rw [hedge_U₀ U₀, ← hc]
      exact h (U₀.map emb) hsub (hc.symm ▸ hU₀)
    · let U₀ : Finset (Fin k') := Finset.univ.filter (fun i ↦ emb i ∈ U)
      have hmap_eq : U₀.map emb = U := by
        ext x; simp only [U₀, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨_i, hi, heq⟩ ↦ heq ▸ hi, fun hxU ↦ by
          obtain ⟨i, hi_eq⟩ := hemb_surj x (hUA hxU)
          exact ⟨i, hi_eq.symm ▸ hxU, hi_eq⟩⟩
      have hc : #U₀ = #U := by rw [← Finset.card_map emb, hmap_eq]
      have h0 := h U₀ (hc.symm ▸ hU)
      rwa [hedge_U₀ U₀, hmap_eq, hc] at h0
  exact and_congr hloc_iff hbal_iff

/-- Measure invariance of `goodSubgraph` over all `k'`-subsets `A ⊆ Fin n`. -/
lemma prob_goodSubgraph_eq {n k' t_val : ℕ} (p : unitInterval) {q α₀ η₂ : ℝ}
    {A : Finset (Fin n)} (hAc : #A = k') :
    (G(Fin n, p)).real {G : _root_.SimpleGraph (Fin n) | goodSubgraph t_val q α₀ η₂ A G} =
      (G(Fin k', p)).real {H : _root_.SimpleGraph (Fin k') | isGoodModel k' t_val q α₀ η₂ H} := by
  let emb : Fin k' ↪ Fin n := (A.orderIsoOfFin hAc).toEquiv.toEmbedding.trans
    (Function.Embedding.subtype (· ∈ A))
  have hmp := _root_.SimpleGraph.measurePreserving_comap_embedding_binomialRandom emb p
  have hset : {G : _root_.SimpleGraph (Fin n) | goodSubgraph t_val q α₀ η₂ A G} =
      (_root_.SimpleGraph.comap emb) ⁻¹'
        {H : _root_.SimpleGraph (Fin k') | isGoodModel k' t_val q α₀ η₂ H} := by
    ext G; exact goodSubgraph_iff_comap_orderIso hAc G
  rw [hset, measureReal_def, measureReal_def,
    hmp.measure_preimage (Set.toFinite _).measurableSet.nullMeasurableSet]

private lemma choose_le_pow_tilt_aux (a b : ℕ) : a.choose b ≤ a ^ b := by
  calc a.choose b ≤ b.factorial * a.choose b :=
        Nat.le_mul_of_pos_left _ (Nat.factorial_pos b)
    _ = a.descFactorial b := (Nat.descFactorial_eq_factorial_mul_choose a b).symm
    _ ≤ a ^ b := Nat.descFactorial_le_pow a b

/-- First-moment asymptotic lower bound on `(G.improperChromaticNumber (t n)).toNat` under
`G(Fin n, p)` for all `τ ≥ 0` when `t n / log n → τ`. -/
lemma tendsto_improperChromaticNumber_lower (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {τ : ℝ} (hτ : 0 ≤ τ)
    (t : ℕ → ℕ) (ht : Filter.Tendsto (fun n ↦ (t n : ℝ) / Real.log (n : ℝ)) Filter.atTop (nhds τ))
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto
      (fun n ↦
        (G(Fin n, p)).real
          {G : _root_.SimpleGraph (Fin n) |
            (1 - ε) * ((n : ℝ) /
              (ProbabilityTheory.kappaRoot (p : ℝ) τ * Real.log (n : ℝ))) ≤
              ((G.improperChromaticNumber (t n)).toNat : ℝ)})
      Filter.atTop (nhds 1) := by
  obtain ⟨ε', hε'_def⟩ : ∃ x : ℝ, x = min ε (1 / 2) := ⟨_, rfl⟩
  have hε'0 : 0 < ε' := by rw [hε'_def]; exact lt_min hε (by norm_num)
  have hε'1 : ε' ≤ 1 / 2 := by rw [hε'_def]; exact min_le_right _ _
  have hε'_le : ε' ≤ ε := by rw [hε'_def]; exact min_le_left _ _
  have h1ε'_pos : 0 < 1 - ε' := by linarith
  set κ_star := ProbabilityTheory.kappaRoot (p : ℝ) τ
  have hκ_gt : τ / (p : ℝ) < κ_star := ProbabilityTheory.kappaRoot_gt hp0 hp1 hτ
  have hκ_pos : 0 < κ_star := lt_of_le_of_lt (div_nonneg hτ hp0.le) hκ_gt
  let κ_hi : ℝ := κ_star / (1 - ε')
  have hκ_lt_hi : κ_star < κ_hi := by
    dsimp [κ_hi]; rw [lt_div_iff₀ h1ε'_pos]; linarith [mul_pos hε'0 hκ_pos]
  have hκ_hi_pos : 0 < κ_hi := hκ_pos.trans hκ_lt_hi
  have hκ_hi_gt_τp : τ / (p : ℝ) < κ_hi := hκ_gt.trans hκ_lt_hi
  have hsuper : 1 < (κ_hi / 2) * bernoulliKL (p : ℝ) (τ / κ_hi) :=
    (ProbabilityTheory.kappaRoot_lt_iff hp0 hp1 hτ hκ_hi_gt_τp).mp hκ_lt_hi
  obtain ⟨γ, hγ_def⟩ : ∃ x : ℝ, x = ((κ_hi / 2) * bernoulliKL (p : ℝ) (τ / κ_hi) - 1) / 4 :=
    ⟨_, rfl⟩
  have hγ_pos : 0 < γ := by rw [hγ_def]; linarith
  have hL_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  let k_seq : ℕ → ℕ := fun n ↦ ⌊κ_hi * Real.log (n : ℝ)⌋₊ + 1
  let r_seq : ℕ → ℕ := fun n ↦ (t n * k_seq n) / 2
  have hinv_L : Tendsto (fun n : ℕ ↦ 1 / Real.log (n : ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp hL_top
  have hk_div_L : Tendsto (fun n : ℕ ↦ (k_seq n : ℝ) / Real.log (n : ℝ)) atTop (𝓝 κ_hi) := by
    have hsub : Tendsto
        (fun n : ℕ ↦ (k_seq n : ℝ) / Real.log (n : ℝ) - κ_hi) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hinv_L
      filter_upwards [hL_top.eventually_gt_atTop 1] with n hL1
      have hL_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans hL1
      have hlo : κ_hi * Real.log (n : ℝ) < (k_seq n : ℝ) := by
        dsimp [k_seq]; push_cast; exact Nat.lt_floor_add_one _
      have hhi : (k_seq n : ℝ) ≤ κ_hi * Real.log (n : ℝ) + 1 := by
        dsimp [k_seq]; push_cast
        linarith [Nat.floor_le (show 0 ≤ κ_hi * Real.log (n : ℝ) by positivity)]
      rw [Real.norm_eq_abs, abs_le]
      have hrew : (k_seq n : ℝ) / Real.log (n : ℝ) - κ_hi =
          ((k_seq n : ℝ) - κ_hi * Real.log (n : ℝ)) / Real.log (n : ℝ) := by
        field_simp [hL_pos.ne']
      rw [hrew, ← neg_div, div_le_div_iff_of_pos_right hL_pos, div_le_div_iff_of_pos_right hL_pos]
      exact ⟨by linarith, by linarith⟩
    simpa using hsub.add_const κ_hi
  have hk_sub1_div_L : Tendsto (fun n : ℕ ↦ ((k_seq n : ℝ) - 1) / Real.log (n : ℝ))
      atTop (𝓝 κ_hi) := by
    have h1 : Tendsto (fun n : ℕ ↦ (k_seq n : ℝ) / Real.log (n : ℝ) - 1 / Real.log (n : ℝ))
        atTop (𝓝 (κ_hi - 0)) := hk_div_L.sub hinv_L
    rw [sub_zero] at h1
    exact h1.congr' (by
      filter_upwards [hL_top.eventually_gt_atTop 1] with n _
      rw [sub_div])
  have hrat_lim : Tendsto
      (fun n : ℕ ↦ (r_seq n : ℝ) / ((k_seq n).choose 2 : ℝ)) atTop (𝓝 (τ / κ_hi)) := by
    let upper_f : ℕ → ℝ := fun n ↦
      ((t n : ℝ) / Real.log (n : ℝ)) / (((k_seq n : ℝ) - 1) / Real.log (n : ℝ))
    let lower_f : ℕ → ℝ := fun n ↦ upper_f n - 1 / ((k_seq n).choose 2 : ℝ)
    have hup_lim : Tendsto upper_f atTop (𝓝 (τ / κ_hi)) :=
      ht.div hk_sub1_div_L hκ_hi_pos.ne'
    have hch_top : Tendsto (fun n : ℕ ↦ ((k_seq n).choose 2 : ℝ)) atTop atTop := by
      have hk_top : Tendsto (fun n : ℕ ↦ (k_seq n : ℝ)) atTop atTop := by
        refine tendsto_atTop_mono' atTop ?_ (Tendsto.const_mul_atTop hκ_hi_pos hL_top)
        filter_upwards [hL_top.eventually_ge_atTop 0] with n _
        dsimp [k_seq]; push_cast
        linarith [Nat.lt_floor_add_one (κ_hi * Real.log (n : ℝ))]
      refine tendsto_atTop_mono' atTop ?_ hk_top
      filter_upwards [hk_top.eventually_ge_atTop 4] with n hk4
      rw [Nat.cast_choose_two]
      have h1 : 2 ≤ ((k_seq n : ℝ) - 1) := by linarith
      have hm := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (k_seq n))
      linarith
    have hlo_lim : Tendsto lower_f atTop (𝓝 (τ / κ_hi)) := by
      have hinv_ch : Tendsto (fun n : ℕ ↦ 1 / ((k_seq n).choose 2 : ℝ)) atTop (𝓝 0) := by
        simpa [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp hch_top
      simpa [lower_f] using hup_lim.sub hinv_ch
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hup_lim ?_ ?_
    · filter_upwards [hL_top.eventually_gt_atTop 1,
        hch_top.eventually_gt_atTop 1] with n hL1 hch1
      have hL_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans hL1
      have hk_ge2 : 2 ≤ k_seq n := by
        by_contra! hlt
        interval_cases k_seq n <;> norm_num at hch1
      have h2r : (t n * k_seq n : ℕ) ≤ 2 * r_seq n + 1 := by
        dsimp [r_seq]; omega
      have h2r_real : (t n : ℝ) * (k_seq n : ℝ) / 2 - 1 ≤ (r_seq n : ℝ) := by
        have hr : ((t n * k_seq n : ℕ) : ℝ) ≤ ((2 * r_seq n + 1 : ℕ) : ℝ) := by exact_mod_cast h2r
        push_cast at hr; linarith
      have hid_up : ((t n : ℝ) * (k_seq n : ℝ) / 2) / ((k_seq n).choose 2 : ℝ) = upper_f n := by
        dsimp [upper_f]
        rw [Nat.cast_choose_two]
        have hk1_ne : (k_seq n : ℝ) - 1 ≠ 0 := by
          have : (2 : ℝ) ≤ (k_seq n : ℝ) := by exact_mod_cast hk_ge2
          linarith
        have hk_ne : (k_seq n : ℝ) ≠ 0 := by positivity
        field_simp [hL_pos.ne', hk1_ne, hk_ne]
      dsimp [lower_f]
      rw [← hid_up, ← sub_div]
      exact div_le_div_of_nonneg_right h2r_real (by linarith)
    · filter_upwards [hL_top.eventually_gt_atTop 1,
        hch_top.eventually_gt_atTop 1] with n hL1 hch1
      have hL_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans hL1
      have hk_ge2 : 2 ≤ k_seq n := by
        by_contra! hlt
        interval_cases k_seq n <;> norm_num at hch1
      have h2r : 2 * r_seq n ≤ t n * k_seq n := Nat.mul_div_le _ 2
      have h2r_real : (r_seq n : ℝ) ≤ (t n : ℝ) * (k_seq n : ℝ) / 2 := by
        have hr : ((2 * r_seq n : ℕ) : ℝ) ≤ ((t n * k_seq n : ℕ) : ℝ) := by exact_mod_cast h2r
        push_cast at hr; linarith
      have hid_up : ((t n : ℝ) * (k_seq n : ℝ) / 2) / ((k_seq n).choose 2 : ℝ) = upper_f n := by
        dsimp [upper_f]
        rw [Nat.cast_choose_two]
        have hk1_ne : (k_seq n : ℝ) - 1 ≠ 0 := by
          have : (2 : ℝ) ≤ (k_seq n : ℝ) := by exact_mod_cast hk_ge2
          linarith
        have hk_ne : (k_seq n : ℝ) ≠ 0 := by positivity
        field_simp [hL_pos.ne', hk1_ne, hk_ne]
      rw [← hid_up]
      exact div_le_div_of_nonneg_right h2r_real (by linarith)
  have hτ_div_lt_p : τ / κ_hi < (p : ℝ) :=
    (div_lt_iff₀ hκ_hi_pos).mpr (by linarith [(div_lt_iff₀ hp0).mp hκ_hi_gt_τp])
  have hkl_lim : Tendsto
      (fun n : ℕ ↦ bernoulliKL (p : ℝ) ((r_seq n : ℝ) / ((k_seq n).choose 2 : ℝ)))
      atTop (𝓝 (bernoulliKL (p : ℝ) (τ / κ_hi))) := by
    have hcont : ContinuousWithinAt (bernoulliKL (p : ℝ)) (Set.Icc 0 1) (τ / κ_hi) := by
      have hcomp : ContinuousOn (fun x : ℝ ↦ ((p : ℝ), x)) (Set.Icc (0 : ℝ) 1) :=
        (continuous_const.prodMk continuous_id).continuousOn
      exact (ProbabilityTheory.continuousOn_bernoulliKL.comp hcomp
        fun _ hx ↦ ⟨⟨hp0, hp1⟩, hx⟩).continuousWithinAt
        ⟨div_nonneg hτ hκ_hi_pos.le, hτ_div_lt_p.le.trans hp1.le⟩
    refine hcont.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      hrat_lim ?_)
    filter_upwards [hrat_lim.eventually (Iio_mem_nhds hτ_div_lt_p)] with n hlt
    exact ⟨by positivity, hlt.le.trans hp1.le⟩
  have hprod_lim : Tendsto
      (fun n : ℕ ↦ (((k_seq n : ℝ) - 1) / (2 * Real.log (n : ℝ))) *
        bernoulliKL (p : ℝ) ((r_seq n : ℝ) / ((k_seq n).choose 2 : ℝ)))
      atTop (𝓝 ((κ_hi / 2) * bernoulliKL (p : ℝ) (τ / κ_hi))) := by
    have h1 : Tendsto (fun n : ℕ ↦ ((k_seq n : ℝ) - 1) / (2 * Real.log (n : ℝ)))
        atTop (𝓝 (κ_hi / 2)) := by
      have hd := hk_sub1_div_L.div_const 2
      exact hd.congr fun n ↦ by rw [div_div, mul_comm (Real.log (n : ℝ)) 2]
    exact h1.mul hkl_lim
  have hgt_1γ : 1 + 2 * γ < (κ_hi / 2) * bernoulliKL (p : ℝ) (τ / κ_hi) := by
    rw [hγ_def]; linarith
  have hbad_zero : Tendsto
      (fun n : ℕ ↦ (G(Fin n, p)).real
        {G : _root_.SimpleGraph (Fin n) |
          ((G.improperChromaticNumber (t n)).toNat : ℝ) <
            (1 - ε') * ((n : ℝ) / (κ_star * Real.log (n : ℝ)))})
      atTop (𝓝 0) := by
    have hexp_zero : Tendsto (fun n : ℕ ↦ Real.exp (-γ * Real.log (n : ℝ))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        ((Filter.tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop hγ_pos hL_top)).congr
          fun _ ↦ by dsimp only [Function.comp_apply]; ring)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hexp_zero
    filter_upwards [eventually_ge_atTop 4,
      hL_top.eventually_gt_atTop (max 2 (2 / κ_hi)),
      hrat_lim.eventually (Iio_mem_nhds hτ_div_lt_p),
      hprod_lim.eventually (Ioi_mem_nhds hgt_1γ)] with n _ hL_big hrat_lt hprod_gt
    have hn_pos : (0 : ℝ) < n := by positivity
    have hL2 : 2 < Real.log (n : ℝ) := (le_max_left _ _).trans_lt hL_big
    have hL_pos : 0 < Real.log (n : ℝ) := by linarith
    have hk_gt : κ_hi * Real.log (n : ℝ) < (k_seq n : ℝ) := by
      dsimp [k_seq]; push_cast; exact Nat.lt_floor_add_one _
    have hk_ge2 : 2 ≤ k_seq n := by
      have hdiv : 2 / κ_hi < Real.log (n : ℝ) := (le_max_right _ _).trans_lt hL_big
      have h2lt : 2 < κ_hi * Real.log (n : ℝ) := by
        have hm := (div_lt_iff₀ hκ_hi_pos).mp hdiv
        linarith
      exact_mod_cast (h2lt.trans hk_gt).le
    have hsub_stab : {G : _root_.SimpleGraph (Fin n) |
        ((G.improperChromaticNumber (t n)).toNat : ℝ) <
          (1 - ε') * ((n : ℝ) / (κ_star * Real.log (n : ℝ)))} ⊆
        {G : _root_.SimpleGraph (Fin n) | k_seq n ≤ G.localStabilityNumber (t n)} := by
      intro G hG
      simp only [Set.mem_ofPred_eq] at hG ⊢
      by_contra! hlt_k
      have hfl_le : G.localStabilityNumber (t n) ≤ ⌊κ_hi * Real.log (n : ℝ)⌋₊ :=
        Nat.lt_succ_iff.mp hlt_k
      have hstab_ub : (G.localStabilityNumber (t n) : ℝ) ≤ κ_hi * Real.log (n : ℝ) :=
        (show (G.localStabilityNumber (t n) : ℝ) ≤ (⌊κ_hi * Real.log (n : ℝ)⌋₊ : ℝ) by
          exact_mod_cast hfl_le).trans (Nat.floor_le (by positivity))
      have hprod_ge := G.card_le_toNat_improperChromaticNumber_mul_localStabilityNumber (t n)
      rw [Fintype.card_fin] at hprod_ge
      have hprod_r : (n : ℝ) ≤
          ((G.improperChromaticNumber (t n)).toNat : ℝ) *
            (G.localStabilityNumber (t n) : ℝ) := by exact_mod_cast hprod_ge
      have hrew_lb : (1 - ε') * ((n : ℝ) / (κ_star * Real.log (n : ℝ))) =
          (n : ℝ) / (κ_hi * Real.log (n : ℝ)) := by
        dsimp [κ_hi]
        field_simp [h1ε'_pos.ne', hκ_pos.ne', hL_pos.ne']
      rw [hrew_lb] at hG
      have hmul_lt : ((G.improperChromaticNumber (t n)).toNat : ℝ) *
          (G.localStabilityNumber (t n) : ℝ) < (n : ℝ) := by
        calc ((G.improperChromaticNumber (t n)).toNat : ℝ) *
              (G.localStabilityNumber (t n) : ℝ)
            ≤ ((G.improperChromaticNumber (t n)).toNat : ℝ) *
                (κ_hi * Real.log (n : ℝ)) :=
              mul_le_mul_of_nonneg_left hstab_ub (Nat.cast_nonneg _)
          _ < ((n : ℝ) / (κ_hi * Real.log (n : ℝ))) * (κ_hi * Real.log (n : ℝ)) :=
              mul_lt_mul_of_pos_right hG (mul_pos hκ_hi_pos hL_pos)
          _ = (n : ℝ) := div_mul_cancel₀ _ (mul_pos hκ_hi_pos hL_pos).ne'
      linarith
    by_cases hkn : n < k_seq n
    · have hemp : {G : _root_.SimpleGraph (Fin n) |
          k_seq n ≤ G.localStabilityNumber (t n)} = ∅ := by
        ext G
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        obtain ⟨s, _, hcard⟩ := exists_isNDegKIndepSet_degKIndepNum G (t n + 1)
        have hs_le : #s ≤ n := (Finset.card_le_univ s).trans_eq (by simp)
        rw [G.localStabilityNumber_def (t n), ← hcard]
        exact hs_le.trans_lt hkn
      calc (G(Fin n, p)).real {G | ((G.improperChromaticNumber (t n)).toNat : ℝ) <
            (1 - ε') * ((n : ℝ) / (κ_star * Real.log (n : ℝ)))}
          ≤ (G(Fin n, p)).real {G | k_seq n ≤ G.localStabilityNumber (t n)} :=
            measureReal_mono (μ := G(Fin n, p)) hsub_stab (measure_ne_top _ _)
        _ = 0 := by rw [hemp, measureReal_empty]
        _ ≤ Real.exp (-γ * Real.log (n : ℝ)) := (Real.exp_pos _).le
    · push Not at hkn
      classical
      let P_k := (Finset.univ : Finset (Fin n)).powersetCard (k_seq n)
      have hcov : {G : _root_.SimpleGraph (Fin n) | k_seq n ≤ G.localStabilityNumber (t n)} ⊆
          ⋃ S ∈ P_k, {G : _root_.SimpleGraph (Fin n) |
            #(G.edgeFinset.filter (· ∈ cliqueSym2 S)) ≤ r_seq n} := by
        intro G hG
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion] at hG ⊢
        obtain ⟨S₀, hS₀_deg, hS₀_card⟩ := exists_isNDegKIndepSet_degKIndepNum G (t n + 1)
        have hloc₀ : G.IsLocalStableSet (t n) (S₀ : Set (Fin n)) :=
          _root_.SimpleGraph.isLocalStableSet_iff.mpr hS₀_deg
        have hk_le_S₀ : k_seq n ≤ #S₀ := by
          rw [hS₀_card, ← G.localStabilityNumber_def (t n)]; exact hG
        obtain ⟨S, hSS₀, hSc⟩ := Finset.exists_subset_card_eq hk_le_S₀
        have hlocS : G.IsLocalStableSet (t n) (S : Set (Fin n)) :=
          hloc₀.subset (Finset.coe_subset.mpr hSS₀)
        have hglob := hlocS.isGlobalStableSet S.finite_toSet (le_refl (t n : ℝ))
        have h2e : 2 * ((G.induce (S : Set (Fin n))).edgeSet.ncard : ℝ) ≤
            (t n : ℝ) * ((S : Set (Fin n)).ncard : ℝ) :=
          (_root_.SimpleGraph.isGlobalStableSet_iff.mp hglob).2
        rw [Set.ncard_coe_finset, hSc,
          ← (G.induce (S : Set (Fin n))).coe_edgeFinset, Set.ncard_coe_finset,
          card_edgeFinset_induce_eq_filter_cliqueSym2 G S] at h2e
        have h2e_nat : 2 * #(G.edgeFinset.filter (· ∈ cliqueSym2 S)) ≤ t n * k_seq n := by
          exact_mod_cast h2e
        exact ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hSc⟩,
          by dsimp [r_seq]; omega⟩
      have hch_pos : 0 < (k_seq n).choose 2 := Nat.choose_pos hk_ge2
      have hpt_S : ∀ S ∈ P_k,
          (G(Fin n, p)).real {G : _root_.SimpleGraph (Fin n) |
            #(G.edgeFinset.filter (· ∈ cliqueSym2 S)) ≤ r_seq n} ≤
            Real.exp (-(((k_seq n).choose 2 : ℝ) *
              bernoulliKL (p : ℝ) ((r_seq n : ℝ) / ((k_seq n).choose 2 : ℝ)))) := by
        intro S hS
        have hSc : #S = k_seq n := (Finset.mem_powersetCard.mp hS).2
        have hlaw := _root_.SimpleGraph.hasLaw_card_edgeFinset_filter_binomialRandom p
          (cliqueSym2 S) (fun e he ↦ not_isDiag_of_mem_cliqueSym2 e he)
        rw [card_cliqueSym2, hSc] at hlaw
        have hfn : {G : _root_.SimpleGraph (Fin n) |
            #(G.edgeFinset.filter (· ∈ cliqueSym2 S)) ≤ r_seq n} =
            (fun G : _root_.SimpleGraph (Fin n) ↦
              #(G.edgeFinset.filter (· ∈ cliqueSym2 S))) ⁻¹' {m : ℕ | m ≤ r_seq n} := rfl
        have hmeas : (G(Fin n, p)).real {G |
            #(G.edgeFinset.filter (· ∈ cliqueSym2 S)) ≤ r_seq n} =
            Bin((k_seq n).choose 2, p).real {m : ℕ | m ≤ r_seq n} := by
          rw [hfn, measureReal_def,
            ← Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
            hlaw.map_eq, ← measureReal_def]
        rw [hmeas]
        have hr_le_p : (r_seq n : ℝ) ≤ (p : ℝ) * ((k_seq n).choose 2 : ℝ) :=
          ((div_lt_iff₀ (Nat.cast_pos.mpr hch_pos)).mp hrat_lt).le
        simpa [neg_mul] using
          ProbabilityTheory.binomial_real_le_le_exp_bernoulliKL hp0 hp1 hch_pos hr_le_p
      have hcard_Pk : (#P_k : ℝ) ≤ Real.exp ((k_seq n : ℝ) * Real.log (n : ℝ)) := by
        have hnat : #P_k ≤ n ^ (k_seq n) := by
          rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
          exact choose_le_pow_tilt_aux n (k_seq n)
        have hr : (#P_k : ℝ) ≤ (n : ℝ) ^ (k_seq n) := by exact_mod_cast hnat
        have hexp : (n : ℝ) ^ (k_seq n) = Real.exp ((k_seq n : ℝ) * Real.log (n : ℝ)) := by
          rw [Real.exp_nat_mul, Real.exp_log hn_pos]
        exact hr.trans_eq hexp
      calc (G(Fin n, p)).real {G | ((G.improperChromaticNumber (t n)).toNat : ℝ) <
            (1 - ε') * ((n : ℝ) / (κ_star * Real.log (n : ℝ)))}
          ≤ (G(Fin n, p)).real {G | k_seq n ≤ G.localStabilityNumber (t n)} :=
            measureReal_mono (μ := G(Fin n, p)) hsub_stab (measure_ne_top _ _)
        _ ≤ ∑ _S ∈ P_k, Real.exp (-(((k_seq n).choose 2 : ℝ) *
              bernoulliKL (p : ℝ) ((r_seq n : ℝ) / ((k_seq n).choose 2 : ℝ)))) :=
            (measureReal_mono (μ := G(Fin n, p)) hcov (measure_ne_top _ _)).trans
              ((measureReal_biUnion_finset_le_prob (G(Fin n, p)) _ _).trans
                (Finset.sum_le_sum hpt_S))
        _ ≤ Real.exp ((k_seq n : ℝ) * Real.log (n : ℝ)) *
              Real.exp (-(((k_seq n).choose 2 : ℝ) *
                bernoulliKL (p : ℝ) ((r_seq n : ℝ) / ((k_seq n).choose 2 : ℝ)))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right hcard_Pk (by positivity)
        _ ≤ Real.exp (-γ * Real.log (n : ℝ)) := by
            rw [← Real.exp_add]
            refine Real.exp_le_exp.mpr ?_
            set KL_n := bernoulliKL (p : ℝ) ((r_seq n : ℝ) / ((k_seq n).choose 2 : ℝ))
            have hid : ((k_seq n).choose 2 : ℝ) * KL_n =
                ((k_seq n : ℝ) * Real.log (n : ℝ)) *
                  ((((k_seq n : ℝ) - 1) / (2 * Real.log (n : ℝ))) * KL_n) := by
              rw [Nat.cast_choose_two]
              field_simp [hL_pos.ne']
            have hmul_gt : (1 + 2 * γ) * ((k_seq n : ℝ) * Real.log (n : ℝ)) ≤
                ((k_seq n).choose 2 : ℝ) * KL_n := by
              rw [hid, mul_comm (1 + 2 * γ)]
              exact mul_le_mul_of_nonneg_left hprod_gt.le (by positivity)
            have hk_ge1 : (1 : ℝ) ≤ (k_seq n : ℝ) := by
              have : 1 ≤ k_seq n := by omega
              exact_mod_cast this
            have hγL : γ * Real.log (n : ℝ) ≤ 2 * γ * ((k_seq n : ℝ) * Real.log (n : ℝ)) := by
              have hm := mul_le_mul_of_nonneg_right hk_ge1 (mul_pos hγ_pos hL_pos).le
              linarith [mul_pos hγ_pos hL_pos,
                show 1 * (γ * Real.log (n : ℝ)) = γ * Real.log (n : ℝ) by ring,
                show (k_seq n : ℝ) * (γ * Real.log (n : ℝ)) =
                  γ * ((k_seq n : ℝ) * Real.log (n : ℝ)) by ring]
            linarith
  have hbad_ε : Tendsto
      (fun n : ℕ ↦ (G(Fin n, p)).real
        {G : _root_.SimpleGraph (Fin n) |
          ((G.improperChromaticNumber (t n)).toNat : ℝ) <
            (1 - ε) * ((n : ℝ) / (κ_star * Real.log (n : ℝ)))})
      atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hbad_zero
    filter_upwards [hL_top.eventually_gt_atTop 1] with n hL1
    have _hL_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans hL1
    refine measureReal_mono (μ := G(Fin n, p)) (fun G hG ↦ ?_) (measure_ne_top _ _)
    simp only [Set.mem_ofPred_eq] at hG ⊢
    exact hG.trans_le (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have hlim1 : Tendsto
      (fun n : ℕ ↦ 1 - (G(Fin n, p)).real
        {G : _root_.SimpleGraph (Fin n) |
          ((G.improperChromaticNumber (t n)).toNat : ℝ) <
            (1 - ε) * ((n : ℝ) / (κ_star * Real.log (n : ℝ)))})
      atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hbad_ε
  refine hlim1.congr fun n ↦ ?_
  symm
  have hcompl : {G : _root_.SimpleGraph (Fin n) |
      (1 - ε) * ((n : ℝ) / (κ_star * Real.log (n : ℝ))) ≤
        ((G.improperChromaticNumber (t n)).toNat : ℝ)}ᶜ =
      {G : _root_.SimpleGraph (Fin n) |
        ((G.improperChromaticNumber (t n)).toNat : ℝ) <
          (1 - ε) * ((n : ℝ) / (κ_star * Real.log (n : ℝ)))} := by
    ext G; simp [not_le]
  rw [← hcompl]
  exact probReal_eq_one_sub_compl (G(Fin n, p)) (Set.toFinite _).measurableSet

end TiltedModel

end PaperLib.SimpleGraph
