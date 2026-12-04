module

public import PaperLib.Probability.ConfigurationModel.Basic
public import Mathlib.MeasureTheory.Constructions.SimpleGraph
public import Mathlib.Probability.UniformOn

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Uniform $d$-Regular Simple Graph Space and Bollobás Configuration-Model Fiber Bijection

This module constructs the finite space $\Omega_{V, d}$ of $d$-regular simple graphs and its uniform
probability measure $\mathbb{P}_{V, d}$, and proves Bollobás's exact $(d!)^{|V|}$ fiber theorem from
the constant-degree configuration model $\mathbb{CM}(d)$:

1. **Uniform $d$-regular simple graph space and law**: `PaperLib.SimpleGraph.regularGraphFinset V d`
   ($\Omega_{V, d}$) and `PaperLib.SimpleGraph.uniformRegularMeasure V d` ($\mathbb{P}_{V, d}$ via
   `ProbabilityTheory.uniformOn`), `PaperLib.SimpleGraph.uniformRegularMeasure_real_apply`, and
   `PaperLib.SimpleGraph.isProbabilityMeasure_uniformRegularMeasure` when
   $\Omega_{V, d} \ne \emptyset$.
2. **Exact $(d!)^{|V|}$ configuration fiber equivalence**: `PaperLib.SimpleGraph.constDeg V d`,
   characterization `PaperLib.SimpleGraph.erasedEdgeLoss_eq_zero_iff_isRegularOfDegree`, explicit
   fiber bijection `PaperLib.SimpleGraph.regularConfigFiberEquiv` between
   `{C : Configuration (constDeg V d) // C.toSimpleGraph = G}` and
   `∀ v : V, Fin d ≃ {w : V // G.Adj v w}`, exact fiber cardinality $(d!)^{|V|}$, and exact
   conditional-probability identity transferring events from $\mathbb{CM}(d)$ to $\mathbb{P}_{V,d}$.

## Main definitions

- `PaperLib.SimpleGraph.regularGraphFinset`: the finite set $\Omega_{V, d}$ of $d$-regular simple
  graphs on $V$.
- `PaperLib.SimpleGraph.uniformRegularMeasure`: the uniform probability measure $\mathbb{P}_{V, d}$
  on $\Omega_{V, d}$.
- `PaperLib.SimpleGraph.constDeg`: the constant degree sequence $v \mapsto d$.
- `PaperLib.SimpleGraph.regularConfigFiberEquiv`: the explicit bijection between configurations
  erasing to a $d$-regular graph $G$ and families of local stub-to-neighbor bijections.

## Main results

- `PaperLib.SimpleGraph.regularGraphFinset_def`, `PaperLib.SimpleGraph.coe_regularGraphFinset`,
  `PaperLib.SimpleGraph.mem_regularGraphFinset`
- `PaperLib.SimpleGraph.uniformRegularMeasure_def`,
  `PaperLib.SimpleGraph.isProbabilityMeasure_uniformRegularMeasure`,
  `PaperLib.SimpleGraph.uniformRegularMeasure_real_apply`
- `PaperLib.SimpleGraph.constDeg_def`, `PaperLib.SimpleGraph.degreeSequenceSum_constDeg`,
  `PaperLib.SimpleGraph.stubConst_ext`
- `PaperLib.SimpleGraph.erasedEdgeLoss_eq_zero_iff_isRegularOfDegree`,
  `PaperLib.SimpleGraph.adj_partner_of_regular_graph`,
  `PaperLib.SimpleGraph.card_regularConfigFiber`,
  `PaperLib.SimpleGraph.uniformRegularMeasure_real_mul_configProb_eq`

## References

- Béla Bollobás, *A Probabilistic Proof of an Asymptotic Formula for the Number of Labelled Regular
  Graphs*, European Journal of Combinatorics 1 (1980), 311–316,
  DOI: `10.1016/s0195-6698(80)80030-8`.
- Béla Bollobás, *Random Graphs*, 2nd ed., Cambridge University Press (2001),
  DOI: `10.1017/cbo9780511814068`.
- Nicholas C. Wormald, *Models of Random Regular Graphs*, in *Surveys in Combinatorics, 1999*,
  Cambridge University Press (1999), DOI: `10.1017/cbo9780511721335.010`.
- Noga Alon and Joel H. Spencer, *The Probabilistic Method*, 2nd ed., Wiley (2000),
  DOI: `10.1002/0471722154`.
-/

public section

open Finset MeasureTheory ProbabilityTheory ProbabilityTheory.ConfigurationModel
open scoped BigOperators ENNReal

namespace PaperLib.SimpleGraph

/-! ### 1. Uniform $d$-Regular Simple Graph Space and Measure -/

section SpaceAndMeasure

/-- Finite set $\Omega_{V, d}$ of all $d$-regular simple graphs on vertex type $V$. -/
noncomputable def regularGraphFinset (V : Type*) [Fintype V] (d : ℕ) :
    Finset (SimpleGraph V) :=
  (Set.toFinite {G : SimpleGraph V | ∀ v : V, (G.neighborSet v).ncard = d}).toFinset

/-- Definitional expansion of `PaperLib.SimpleGraph.regularGraphFinset`. -/
theorem regularGraphFinset_def (V : Type*) [Fintype V] (d : ℕ) :
    regularGraphFinset V d =
      (Set.toFinite {G : SimpleGraph V | ∀ v : V, (G.neighborSet v).ncard = d}).toFinset := by
  unfold regularGraphFinset; rfl

/-- Coercion of `regularGraphFinset V d` to `Set (SimpleGraph V)`. -/
@[simp]
theorem coe_regularGraphFinset (V : Type*) [Fintype V] (d : ℕ) :
    (regularGraphFinset V d : Set (SimpleGraph V)) =
      {G : SimpleGraph V | ∀ v : V, (G.neighborSet v).ncard = d} :=
  Set.Finite.coe_toFinset _

/-- Membership characterization for `PaperLib.SimpleGraph.regularGraphFinset`. -/
@[simp]
theorem mem_regularGraphFinset (V : Type*) [Fintype V] (d : ℕ)
    {G : SimpleGraph V} [DecidableRel G.Adj] :
    G ∈ regularGraphFinset V d ↔ G.IsRegularOfDegree d := by
  rw [regularGraphFinset_def, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  refine forall_congr' fun v ↦ ?_
  rw [← G.coe_neighborFinset v, Set.ncard_coe_finset, G.card_neighborFinset_eq_degree]

/-- Uniform probability measure $\mathbb{P}_{V, d}$ on the space $\Omega_{V, d}$ of $d$-regular
simple graphs on $V$. -/
noncomputable def uniformRegularMeasure (V : Type*) [Fintype V] (d : ℕ) :
    Measure (SimpleGraph V) :=
  ProbabilityTheory.uniformOn (regularGraphFinset V d : Set (SimpleGraph V))

/-- Definitional expansion of `PaperLib.SimpleGraph.uniformRegularMeasure`. -/
theorem uniformRegularMeasure_def (V : Type*) [Fintype V] (d : ℕ) :
    uniformRegularMeasure V d =
      ProbabilityTheory.uniformOn (regularGraphFinset V d : Set (SimpleGraph V)) := by
  unfold uniformRegularMeasure; rfl

/-- Whenever $\Omega_{V, d}$ is nonempty, `uniformRegularMeasure V d` is a probability measure. -/
theorem isProbabilityMeasure_uniformRegularMeasure (V : Type*) [Fintype V] (d : ℕ)
    (hne : (regularGraphFinset V d).Nonempty) :
    IsProbabilityMeasure (uniformRegularMeasure V d) := by
  rw [uniformRegularMeasure_def]
  exact ProbabilityTheory.isProbabilityMeasure_uniformOn (Finset.finite_toSet _)
    (Finset.coe_nonempty.mpr hne)

/-- Exact real event probability formula under `uniformRegularMeasure V d`. -/
theorem uniformRegularMeasure_real_apply (V : Type*) [Fintype V] (d : ℕ)
    (E : Set (SimpleGraph V)) :
    (uniformRegularMeasure V d).real E =
      (#(@min (Finset (SimpleGraph V)) (@Finset.instMin _ (Classical.decEq _))
        (regularGraphFinset V d) (Set.toFinite E).toFinset) : ℝ) /
        (#(regularGraphFinset V d) : ℝ) := by
  classical
  have hfinE : E.Finite := Set.toFinite E
  rw [measureReal_def, uniformRegularMeasure_def]
  conv_lhs => enter [1, 2]; rw [← Set.Finite.coe_toFinset hfinE]
  rw [ProbabilityTheory.uniformOn_apply_finset, ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast]

end SpaceAndMeasure

/-! ### 2. Exact $(d!)^{|V|}$ Configuration-Model Fiber Equivalence -/

section FiberEquivalence

/-- Constant degree sequence $v \mapsto d$ on vertex type $V$. -/
abbrev constDeg (V : Type*) (d : ℕ) : V → ℕ := fun _ ↦ d

/-- Definitional expansion of `PaperLib.SimpleGraph.constDeg`. -/
theorem constDeg_def (V : Type*) (d : ℕ) : constDeg V d = fun _ ↦ d := rfl

/-- Total stub sum of `constDeg V d` equals $d \cdot |V|$. -/
@[simp]
theorem degreeSequenceSum_constDeg (V : Type*) [Fintype V] (d : ℕ) :
    degreeSequenceSum (constDeg V d) = d * Fintype.card V := by
  simp [degreeSequenceSum_def, constDeg_def, mul_comm]

/-- Extensionality for stubs of a constant degree sequence. -/
theorem stubConst_ext {V : Type*} {d : ℕ} {x y : Stub (constDeg V d)}
    (h1 : x.1 = y.1) (h2 : x.2 = y.2) : x = y := by
  rcases x with ⟨vx, sx⟩
  rcases y with ⟨vy, sy⟩
  dsimp at h1 h2
  subst h1
  subst h2
  rfl

/-- A configuration $C \in \mathbb{CM}(\mathrm{constDeg}\; V\; d)$ has zero erased-edge loss if and
only if its erased simple graph $C.\mathrm{toSimpleGraph}$ is $d$-regular. -/
theorem erasedEdgeLoss_eq_zero_iff_isRegularOfDegree {V : Type*} [Fintype V] [DecidableEq V]
    {d : ℕ} (C : Configuration (constDeg V d)) :
    C.erasedEdgeLoss = 0 ↔ C.toSimpleGraph.IsRegularOfDegree d := by
  have heven : Even (degreeSequenceSum (constDeg V d)) := by
    rw [← card_stub]
    exact FixedPointFreeInvolution.even_card C
  obtain ⟨m, hm⟩ := heven
  have hm2 : degreeSequenceSum (constDeg V d) = 2 * m := by omega
  have hdiv : degreeSequenceSum (constDeg V d) / 2 = m := by omega
  have hsum_deg : ∑ v : V, C.toSimpleGraph.degree v = 2 * C.toSimpleGraph.edgeFinset.card :=
    C.toSimpleGraph.sum_degrees_eq_twice_card_edges
  have hsum_d : ∑ _v : V, d = 2 * m := by
    simpa [degreeSequenceSum_def, constDeg_def] using hm2
  rw [Configuration.erasedEdgeLoss_def, hdiv, Nat.sub_eq_zero_iff_le]
  constructor
  · intro hle v
    have hge_sum : ∑ _u : V, d ≤ ∑ u : V, C.toSimpleGraph.degree u := by omega
    by_contra hne
    have hlt : C.toSimpleGraph.degree v < d :=
      lt_of_le_of_ne (C.degree_toSimpleGraph_le v) hne
    have hlt_sum : ∑ u : V, C.toSimpleGraph.degree u < ∑ _u : V, d :=
      Finset.sum_lt_sum (fun u _ ↦ C.degree_toSimpleGraph_le u) ⟨v, Finset.mem_univ v, hlt⟩
    omega
  · intro hreg
    have heq_sum : ∑ u : V, C.toSimpleGraph.degree u = ∑ _u : V, d :=
      Finset.sum_congr rfl fun u _ ↦ hreg u
    omega

/-- At every vertex of a configuration erasing to a $d$-regular graph $G$, the $d$ stubs map
injectively into $N_G(v)$. -/
theorem adj_partner_of_regular_graph {V : Type*} [Fintype V] {d : ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsRegularOfDegree d)
    {C : Configuration (constDeg V d)} (hCG : C.toSimpleGraph = G)
    (v : V) (s : Fin d) :
    G.Adj v (C ⟨v, s⟩).1 ∧ Function.Injective (fun t : Fin d ↦ (C ⟨v, t⟩).1) := by
  classical
  have hreg : C.toSimpleGraph.IsRegularOfDegree d := fun u ↦ by
    rw [← C.toSimpleGraph.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset,
      C.toSimpleGraph.coe_neighborFinset, hCG, ← G.coe_neighborFinset,
      Set.ncard_coe_finset, G.card_neighborFinset_eq_degree, hG u]
  let img := (Finset.univ : Finset (Fin d)).image (fun t : Fin d ↦ (C ⟨v, t⟩).1)
  have hsub : C.toSimpleGraph.neighborFinset v ⊆ img := by
    intro w hw
    obtain ⟨_, t, ht⟩ := (Configuration.toSimpleGraph_adj C v w).mp
      ((C.toSimpleGraph.mem_neighborFinset v w).mp hw)
    exact Finset.mem_image.mpr ⟨t, Finset.mem_univ t, ht⟩
  have himg_card : img.card = d := by
    apply le_antisymm (Finset.card_image_le.trans (by simp))
    calc d = C.toSimpleGraph.degree v := (hreg v).symm
      _ = (C.toSimpleGraph.neighborFinset v).card :=
          (C.toSimpleGraph.card_neighborFinset_eq_degree v).symm
      _ ≤ img.card := Finset.card_le_card hsub
  have hinj : Function.Injective (fun t : Fin d ↦ (C ⟨v, t⟩).1) := by
    have hinjOn := Finset.injOn_of_card_image_eq
      (s := (Finset.univ : Finset (Fin d))) (f := fun t : Fin d ↦ (C ⟨v, t⟩).1)
      (by simpa [img] using himg_card)
    exact fun t₁ t₂ h ↦ hinjOn (Finset.mem_univ t₁) (Finset.mem_univ t₂) h
  have heq_finset : C.toSimpleGraph.neighborFinset v = img :=
    Finset.eq_of_subset_of_card_le hsub (by
      rw [C.toSimpleGraph.card_neighborFinset_eq_degree, hreg v, himg_card])
  have hmem : (C ⟨v, s⟩).1 ∈ C.toSimpleGraph.neighborFinset v := by
    rw [heq_finset]
    exact Finset.mem_image.mpr ⟨s, Finset.mem_univ s, rfl⟩
  exact ⟨hCG ▸ (C.toSimpleGraph.mem_neighborFinset v _).mp hmem, hinj⟩

/-- Explicit bijection between configurations $C \in \mathbb{CM}(\mathrm{constDeg}\; V\; d)$ with
$C.\mathrm{toSimpleGraph} = G$ (for $d$-regular $G$) and families of local stub-to-neighbor
bijections $\forall v : V,\; \mathrm{Fin}\; d \simeq \{w : V // G.\mathrm{Adj}\; v\; w\}$. -/
noncomputable def regularConfigFiberEquiv {V : Type*} [Fintype V] {d : ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsRegularOfDegree d) :
    {C : Configuration (constDeg V d) // C.toSimpleGraph = G} ≃
      (∀ v : V, Fin d ≃ {w : V // G.Adj v w}) where
  toFun := fun ⟨C, hCG⟩ v ↦
    Equiv.ofBijective
      (fun s ↦ ⟨(C ⟨v, s⟩).1, (adj_partner_of_regular_graph hG hCG v s).1⟩)
      ⟨fun s₁ s₂ h ↦ (adj_partner_of_regular_graph hG hCG v s₁).2 (congrArg Subtype.val h),
        fun ⟨w, hvw⟩ ↦ by
          obtain ⟨_, s, hs⟩ := (Configuration.toSimpleGraph_adj C v w).mp (hCG.symm ▸ hvw)
          exact ⟨s, Subtype.ext hs⟩⟩
  invFun := fun π ↦
    let step : Stub (constDeg V d) → Stub (constDeg V d) := fun ⟨v, s⟩ ↦
      ⟨(π v s).1, (π (π v s).1).symm ⟨v, (π v s).2.symm⟩⟩
    have hinv : ∀ x, step (step x) = x := fun ⟨v, s⟩ ↦ by
      let w := π v s
      have hw : π w.1 ((π w.1).symm ⟨v, w.2.symm⟩) = ⟨v, w.2.symm⟩ :=
        (π w.1).apply_symm_apply _
      have hv_eq : (π w.1 ((π w.1).symm ⟨v, w.2.symm⟩)).1 = v := congrArg Subtype.val hw
      refine stubConst_ext hv_eq ?_
      dsimp only [step]
      have hsub : ∀ (u : V) (hu : u = v) (p : G.Adj u w.1),
          (π u).symm ⟨w.1, p⟩ = (π v).symm ⟨w.1, hu ▸ p⟩ := by
        intro u hu p; subst hu; rfl
      rw [hsub _ hv_eq _]
      exact (congrArg (π v).symm (Subtype.ext rfl)).trans ((π v).symm_apply_apply s)
    have hfp : ∀ x, step x ≠ x := fun ⟨v, s⟩ h ↦
      G.ne_of_adj (π v s).2 (congrArg Sigma.fst h).symm
    ⟨FixedPointFreeInvolution.ofFun step hinv hfp, by
      ext u w
      rw [Configuration.toSimpleGraph_adj]
      constructor
      · rintro ⟨_, s, hs⟩
        have hw_eq : ((π u s).1 : V) = w := hs
        exact hw_eq ▸ (π u s).2
      · intro huw
        refine ⟨G.ne_of_adj huw, (π u).symm ⟨w, huw⟩, ?_⟩
        change (π u ((π u).symm ⟨w, huw⟩)).1 = w
        simp⟩
  left_inv := fun ⟨C, hCG⟩ ↦ by
    apply Subtype.ext
    ext ⟨v, s⟩
    · rfl
    · apply heq_of_eq
      let e : Fin d ≃ {w : V // G.Adj (C ⟨v, s⟩).1 w} :=
        Equiv.ofBijective
          (fun t ↦ ⟨(C ⟨(C ⟨v, s⟩).1, t⟩).1, (adj_partner_of_regular_graph hG hCG _ t).1⟩)
          ⟨fun s₁ s₂ h ↦ (adj_partner_of_regular_graph hG hCG _ s₁).2 (congrArg Subtype.val h),
            fun ⟨w, hvw⟩ ↦ by
              obtain ⟨_, t, ht⟩ := (Configuration.toSimpleGraph_adj C _ w).mp (hCG.symm ▸ hvw)
              exact ⟨t, Subtype.ext ht⟩⟩
      change e.symm ⟨v, _⟩ = (C ⟨v, s⟩).2
      rw [Equiv.symm_apply_eq]
      apply Subtype.ext
      exact (congrArg Sigma.fst (C.apply_apply ⟨v, s⟩)).symm
  right_inv := fun π ↦ by
    ext v s : 2
    apply Subtype.ext
    rfl

/-- Bollobás's exact fiber cardinality theorem: every $d$-regular simple graph $G$ on $V$ has
exactly $(d!)^{|V|}$ preimages in $\mathbb{CM}(\mathrm{constDeg}\; V\; d)$. -/
theorem card_regularConfigFiber {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsRegularOfDegree d) :
    #(@Finset.filter _ (fun C : Configuration (constDeg V d) ↦ C.toSimpleGraph = G)
        (Classical.decPred _) Finset.univ) =
      (Nat.factorial d) ^ Fintype.card V := by
  classical
  rw [← Fintype.card_of_subtype
    ((Finset.univ : Finset (Configuration (constDeg V d))).filter fun C ↦ C.toSimpleGraph = G)
    (p := fun C ↦ C.toSimpleGraph = G) (fun C ↦ by simp)]
  rw [Fintype.card_congr (regularConfigFiberEquiv hG), Fintype.card_pi]
  have hloc : ∀ v : V, Fintype.card (Fin d ≃ {w : V // G.Adj v w}) = Nat.factorial d := fun v ↦ by
    have hc : Fintype.card {w : V // G.Adj v w} = d := by
      rw [← hG v, ← G.card_neighborFinset_eq_degree v]
      exact (Fintype.card_congr
        ({ toFun := fun x : {w : V // G.Adj v w} ↦
             (⟨x.1, (G.mem_neighborFinset v x.1).mpr x.2⟩ : {w : V // w ∈ G.neighborFinset v})
           invFun := fun x ↦ ⟨x.1, (G.mem_neighborFinset v x.1).mp x.2⟩
           left_inv := fun _ ↦ rfl
           right_inv := fun _ ↦ rfl } :
          {w : V // G.Adj v w} ≃ {w : V // w ∈ G.neighborFinset v})).trans
        (Fintype.card_coe (G.neighborFinset v))
    have heq_fin : {w : V // G.Adj v w} ≃ Fin d :=
      (Fintype.equivFin {w : V // G.Adj v w}).trans (Equiv.cast (congrArg Fin hc))
    rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin d)) heq_fin),
      Fintype.card_perm, Fintype.card_fin]
  simp [hloc]

/-- Exact conditioning identity: for any graph event $E \subseteq \mathrm{SimpleGraph}\; V$,
$\mathbb{P}_{V, d}(E) \cdot \mathbb{P}_{\mathrm{CM}}(\mathrm{erasedEdgeLoss} = 0) =
\mathbb{P}_{\mathrm{CM}}(\mathrm{erasedEdgeLoss} = 0 \land G(C) \in E)$. -/
theorem uniformRegularMeasure_real_mul_configProb_eq {V : Type*} [Fintype V] [DecidableEq V]
    (d : ℕ) (E : Set (SimpleGraph V)) [DecidablePred (· ∈ E)] :
    (uniformRegularMeasure V d).real E *
        configProb (constDeg V d) (fun C ↦ C.erasedEdgeLoss = 0) =
      configProb (constDeg V d) (fun C ↦ C.erasedEdgeLoss = 0 ∧ C.toSimpleGraph ∈ E) := by
  classical
  let Ω := regularGraphFinset V d
  let ΩE := Ω ∩ (Set.toFinite E).toFinset
  have hpart : ∀ S : Finset (SimpleGraph V), S ⊆ Ω →
      #(Finset.univ.filter fun C : Configuration (constDeg V d) ↦ C.toSimpleGraph ∈ S) =
        S.card * (Nat.factorial d) ^ Fintype.card V := by
    intro S hS
    have hbi : (Finset.univ.filter fun C : Configuration (constDeg V d) ↦ C.toSimpleGraph ∈ S) =
        S.biUnion (fun G ↦ Finset.univ.filter fun C ↦ C.toSimpleGraph = G) := by
      ext C; simp
    rw [hbi, Finset.card_biUnion]
    · calc ∑ G ∈ S, #(Finset.univ.filter fun C : Configuration (constDeg V d) ↦
              C.toSimpleGraph = G)
          = ∑ _G ∈ S, (Nat.factorial d) ^ Fintype.card V :=
            Finset.sum_congr rfl fun G hG ↦
              card_regularConfigFiber ((mem_regularGraphFinset V d).mp (hS hG))
        _ = S.card * (Nat.factorial d) ^ Fintype.card V := by simp
    · intro G₁ _ G₂ _ hne
      exact Finset.disjoint_left.mpr fun C h₁ h₂ ↦
        hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
  have h0_eq : (Finset.univ.filter fun C : Configuration (constDeg V d) ↦
      C.erasedEdgeLoss = 0) =
      Finset.univ.filter (fun C ↦ C.toSimpleGraph ∈ Ω) := by
    ext C
    rw [Finset.mem_filter, Finset.mem_filter, erasedEdgeLoss_eq_zero_iff_isRegularOfDegree,
      ← mem_regularGraphFinset V d]
  have hE_eq : (Finset.univ.filter fun C : Configuration (constDeg V d) ↦
      C.erasedEdgeLoss = 0 ∧ C.toSimpleGraph ∈ E) =
      Finset.univ.filter (fun C ↦ C.toSimpleGraph ∈ ΩE) := by
    ext C
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_inter, Set.Finite.mem_toFinset,
      erasedEdgeLoss_eq_zero_iff_isRegularOfDegree, ← mem_regularGraphFinset V d]
  have hrw : (uniformRegularMeasure V d).real E = (ΩE.card : ℝ) / (Ω.card : ℝ) := by
    rw [uniformRegularMeasure_real_apply]
  rw [hrw, configProb_def, configProb_def]
  have hc0 : #(Finset.univ.filter fun C : Configuration (constDeg V d) ↦
      C.erasedEdgeLoss = 0) = Ω.card * (Nat.factorial d) ^ Fintype.card V := by
    rw [h0_eq, hpart Ω Finset.Subset.rfl]
  have hcE : #(Finset.univ.filter fun C : Configuration (constDeg V d) ↦
      C.erasedEdgeLoss = 0 ∧ C.toSimpleGraph ∈ E) =
      ΩE.card * (Nat.factorial d) ^ Fintype.card V := by
    rw [hE_eq, hpart ΩE Finset.inter_subset_left]
  rw [hc0, hcE]
  by_cases hΩ0 : Ω.card = 0
  · have hΩE0 : ΩE.card = 0 := Nat.eq_zero_of_le_zero
      ((Finset.card_le_card Finset.inter_subset_left).trans_eq hΩ0)
    simp [hΩ0, hΩE0]
  · have hΩ_ne : (Ω.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hΩ0
    push_cast
    field_simp [hΩ_ne]

end FiberEquivalence

/-! ### 3. Concrete Non-Vacuity Witness -/

section Witness

/-- Concrete `[Nontrivial]` witness on `Fin 4` with $d = 3$: $K_4 \in \Omega_{\mathrm{Fin}\,4, 3}$,
so $\Omega_{\mathrm{Fin}\,4, 3}$ is nonempty and `uniformRegularMeasure (Fin 4) 3` is a probability
measure. -/
private theorem witness_regularGraphFinset_fin_four :
    (⊤ : SimpleGraph (Fin 4)) ∈ regularGraphFinset (Fin 4) 3 ∧
      (regularGraphFinset (Fin 4) 3).Nonempty := by
  have hmem : (⊤ : SimpleGraph (Fin 4)) ∈ regularGraphFinset (Fin 4) 3 := by
    rw [mem_regularGraphFinset]
    intro v
    fin_cases v <;> decide
  exact ⟨hmem, ⟨⊤, hmem⟩⟩

end Witness

end PaperLib.SimpleGraph
