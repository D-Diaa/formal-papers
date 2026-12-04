module

public import Mathlib.Tactic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import PaperLib.Probability.Combinatorics.BollobasWormaldShortCyclesCore1

@[expose] public section

namespace PaperLib.Probability.Combinatorics.BollobasWormaldShortCycles

open scoped Nat BigOperators

/-!
# Short Cycles in the Configuration Model and Poisson Approximation

This module formalizes the configuration model on `d * n` half-edges partitioned into `n` cells
of size `d`, the counts `C_k` of `k`-cycles (`k = 1` loops, `k = 2` parallel double edges,
`k ≥ 3` simple `k`-cycles), and the Poisson parameters `λ_k = (d - 1)^k / (2k)`.

Main results:
1. `tendsto_joint_factorial_moments`: joint factorial moment convergence
   `E[∏_{k=1}^g (C_k)_{r_k}] → ∏_{k=1}^g λ_k^{r_k}` as `n → ∞` with `d * n` even.
2. `tendsto_joint_poisson_of_factorial_moments` and `tendsto_short_cycles_joint_poisson`:
   multivariate Brun's sieve / Bonferroni inclusion-exclusion yielding joint Poisson convergence
   `P(C_1 = c_1, …, C_g = c_g) → ∏_{k=1}^g exp(-λ_k) λ_k^{c_k} / c_k!`.
3. `tendsto_prob_isSimple` and `tendsto_condProb_short_cycles_given_simple`:
   simplicity probability convergence `P(C_1 = 0, C_2 = 0) → exp(-(d^2 - 1) / 4)` and
   joint Poisson convergence of `(C_3, …, C_g)` conditioned on simplicity.
-/

/-! ### Section 1: Perfect Matchings and the Configuration Model -/

/-- Exact count of vertex-disjoint valid cycle tuples via oriented representatives. -/
lemma card_disjointTuples (d n g : ℕ) (r : Fin g → ℕ) :
    (disjointTuples d n g r).card * (∏ i : Fin g, (2 * (i.1 + 1)) ^ r i) =
      n.descFactorial (totalEdges r) * (d * (d - 1)) ^ (totalEdges r) := by
  classical
  let OrientedTuple := ∀ i : Fin g, Fin (r i) → CycleSpec d n (i.1 + 1)
  let proj : OrientedTuple → CycleTuple d n g r :=
    fun O i a => (O i a).edges (Nat.succ_pos i.1)
  let S : Finset OrientedTuple :=
    Finset.univ.filter (fun O => proj O ∈ disjointTuples d n g r)
  have hS_left :
      S.card = (disjointTuples d n g r).card * (∏ i : Fin g, (2 * (i.1 + 1)) ^ r i) := by
    have hpart :
        S.card = ∑ T ∈ disjointTuples d n g r,
          ((Finset.univ : Finset OrientedTuple).filter (fun O => proj O = T)).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := proj) (t := disjointTuples d n g r)]
      · refine Finset.sum_congr rfl (fun T hT => ?_)
        congr 1
        ext O
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ hT, h⟩⟩
      · intro O hO
        simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and] at hO ⊢
        exact hO
    rw [hpart]
    have hfiber : ∀ T ∈ disjointTuples d n g r,
        ((Finset.univ : Finset OrientedTuple).filter (fun O => proj O = T)).card =
          ∏ i : Fin g, (2 * (i.1 + 1)) ^ r i := by
      intro T hT
      simp only [disjointTuples, validTuples, Finset.mem_filter, Finset.mem_univ, true_and] at hT
      let e1 : {O : OrientedTuple // proj O = T} ≃
          ∀ i : Fin g, ∀ a : Fin (r i),
            {c : CycleSpec d n (i.1 + 1) // c.edges (Nat.succ_pos i.1) = T i a} :=
        { toFun := fun ⟨O, hO⟩ i a => ⟨O i a, congrFun (congrFun hO i) a⟩
          invFun := fun f => ⟨fun i a => (f i a).1, funext fun i => funext fun a => (f i a).2⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun _ => rfl }
      rw [← Fintype.card_subtype, Fintype.card_congr e1]
      simp only [Fintype.card_pi]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      have hconst : ∀ a : Fin (r i),
          Fintype.card {c : CycleSpec d n (i.1 + 1) // c.edges (Nat.succ_pos i.1) = T i a} =
            2 * (i.1 + 1) := by
        intro a
        rw [Fintype.card_subtype]
        convert CycleSpec.card_fibers_edges (Nat.succ_pos i.1) ((hT.1 i).1 a)
      simp only [hconst, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]
  let Idx := Σ i : Fin g, Fin (r i) × Fin (i.1 + 1)
  let OffDiag := {p : Fin d × Fin d // p.1 ≠ p.2}
  have hIdx : Fintype.card Idx = totalEdges r := by
    simp only [Idx, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin, totalEdges, mul_comm]
  have hOffDiag : Fintype.card OffDiag = d * (d - 1) := by
    have hcompl : Fintype.card OffDiag =
        Fintype.card (Fin d × Fin d) - Fintype.card {p : Fin d × Fin d // p.1 = p.2} := by
      simpa only [OffDiag] using Fintype.card_subtype_compl (fun p : Fin d × Fin d => p.1 = p.2)
    have hdiag : Fintype.card {p : Fin d × Fin d // p.1 = p.2} = d := by
      let ed : {p : Fin d × Fin d // p.1 = p.2} ≃ Fin d :=
        { toFun := fun p => p.1.1
          invFun := fun x => ⟨(x, x), rfl⟩
          left_inv := fun ⟨⟨x, y⟩, h⟩ => Subtype.ext (Prod.ext rfl (by simpa using h))
          right_inv := fun _ => rfl }
      rw [Fintype.card_congr ed, Fintype.card_fin]
    rw [hcompl, hdiag, Fintype.card_prod, Fintype.card_fin, Nat.mul_sub_left_distrib, mul_one]
  have hmem : ∀ O : OrientedTuple,
      O ∈ S ↔ Function.Injective (fun x : Idx => (O x.1 x.2.1).verts x.2.2) := by
    intro O
    simp only [S, disjointTuples, validTuples, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, hdisj⟩ ⟨i₁, a₁, t₁⟩ ⟨i₂, a₂, t₂⟩ heq
      dsimp only at heq
      by_cases hia : (i₁, a₁.1) = (i₂, a₂.1)
      · have hi : i₁ = i₂ := congrArg Prod.fst hia
        subst hi
        have ha : a₁ = a₂ := Fin.ext (congrArg Prod.snd hia)
        subst ha
        have ht : t₁ = t₂ := (O i₁ a₁).verts_inj heq
        subst ht
        rfl
      · exfalso
        have hd := hdisj i₁ a₁ i₂ a₂ hia
        simp only [proj, ← CycleSpec.vertexSet_eq_edgeVertices] at hd
        have hm1 : (O i₁ a₁).verts t₁ ∈ (O i₁ a₁).vertexSet :=
          Finset.mem_image_of_mem _ (Finset.mem_univ _)
        have hm2 : (O i₁ a₁).verts t₁ ∈ (O i₂ a₂).vertexSet := by
          rw [heq]
          exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        exact Finset.disjoint_left.mp hd hm1 hm2
    · intro hinj
      have hdisj : IsVertexDisjoint (proj O) := by
        intro i₁ a₁ i₂ a₂ hia
        simp only [proj, ← CycleSpec.vertexSet_eq_edgeVertices]
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        simp only [CycleSpec.vertexSet, Finset.mem_image, Finset.mem_univ, true_and] at hv1 hv2
        rcases hv1 with ⟨t₁, ht₁⟩
        rcases hv2 with ⟨t₂, ht₂⟩
        have heq : (⟨i₁, (a₁, t₁)⟩ : Idx) = ⟨i₂, (a₂, t₂)⟩ :=
          hinj (by dsimp only; rw [ht₁, ht₂])
        cases heq
        exact hia rfl
      refine ⟨fun i => ⟨fun a => ?_, fun a₁ a₂ he => ?_⟩, hdisj⟩
      · exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      · by_contra hne
        have hia : (i, a₁.1) ≠ (i, a₂.1) := fun h => hne (Fin.ext (congrArg Prod.snd h))
        have hd := hdisj i a₁ i a₂ hia
        have hveq : edgeVertices (proj O i a₁) = edgeVertices (proj O i a₂) :=
          congrArg edgeVertices he
        rw [hveq] at hd
        simp only [proj, ← CycleSpec.vertexSet_eq_edgeVertices] at hd
        have hm : (O i a₂).verts ⟨0, Nat.succ_pos i.1⟩ ∈ (O i a₂).vertexSet :=
          Finset.mem_image_of_mem _ (Finset.mem_univ _)
        exact Finset.disjoint_left.mp hd hm hm
  let e2 : {O : OrientedTuple // O ∈ S} ≃ (Idx ↪ Fin n) × (Idx → OffDiag) :=
    { toFun := fun ⟨O, hO⟩ =>
        (⟨fun x => (O x.1 x.2.1).verts x.2.2, (hmem O).mp hO⟩,
         fun x => ⟨((O x.1 x.2.1).inPort x.2.2, (O x.1 x.2.1).outPort x.2.2),
           (O x.1 x.2.1).port_ne x.2.2⟩)
      invFun := fun ⟨f, p⟩ =>
        ⟨fun i a =>
          { verts := fun t => f ⟨i, (a, t)⟩
            verts_inj := fun t₁ t₂ h => by
              have h' := f.injective h
              exact congrArg (fun z : Fin (r i) × Fin (i.1
                  + 1) => z.2) (eq_of_heq (Sigma.mk.inj h').2)
            inPort := fun t => (p ⟨i, (a, t)⟩).1.1
            outPort := fun t => (p ⟨i, (a, t)⟩).1.2
            port_ne := fun t => (p ⟨i, (a, t)⟩).2 },
         (hmem _).mpr f.injective⟩
      left_inv := fun ⟨O, _⟩ => by
        refine Subtype.ext (funext fun i => funext fun a => ?_)
        exact CycleSpec.ext rfl rfl rfl
      right_inv := fun ⟨f, p⟩ => by
        refine Prod.ext ?_ ?_
        · ext ⟨i, a, t⟩
          rfl
        · funext ⟨i, a, t⟩
          exact Subtype.ext (Prod.ext rfl rfl) }
  have hS_right :
      S.card = n.descFactorial (totalEdges r) * (d * (d - 1)) ^ (totalEdges r) := by
    rw [← Fintype.card_coe, Fintype.card_congr e2, Fintype.card_prod,
      Fintype.card_embedding_eq, Fintype.card_fun, Fintype.card_fin, hIdx, hOffDiag]
  rw [← hS_left, hS_right]

/-- The main term from vertex-disjoint cycle tuples converges to `∏_i λ_{i+1}^{r_i}`. -/
lemma tendsto_disjointTuples_sum (d g : ℕ) (hd : 1 ≤ d) (r : Fin g → ℕ) :
    Filter.Tendsto
      (fun n => ∑ T ∈ disjointTuples d n g r,
        configProb d n (fun M => M.containsSet (tupleEdges T)))
      (evenProdFilter d)
      (nhds (∏ i : Fin g, poissonParam d (i.1 + 1) ^ r i)) := by
  let E : ℕ := totalEdges r
  let D : ℕ := ∏ i : Fin g, (2 * (i.1 + 1)) ^ r i
  let L : ℝ := ∏ i : Fin g, poissonParam d (i.1 + 1) ^ r i
  have hD_pos : (0 : ℝ) < (D : ℝ) := by
    exact_mod_cast Finset.prod_pos fun i _ => pow_pos (by omega) _
  have hD_ne : (D : ℝ) ≠ 0 := ne_of_gt hD_pos
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hd_ne : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
  have hL : L = ((d : ℝ) - 1) ^ E / (D : ℝ) := by
    simp only [L, poissonParam, div_pow, Finset.prod_div_distrib, ← pow_mul,
      Finset.prod_pow_eq_pow_sum, E, totalEdges, D]
    congr 1
    push_cast
    rfl
  let f : ℕ → ℝ := fun n =>
    L * (∏ j ∈ Finset.range E, (1 - (j : ℝ) / (n : ℝ))) *
      (∏ j ∈ Finset.range E, (1 - ((2 * j + 1 : ℕ) : ℝ) / ((d : ℝ) * (n : ℝ)))⁻¹)
  have hf_tendsto : Filter.Tendsto f (evenProdFilter d) (nhds L) := by
    have tendsto_prod_range : ∀ (m : ℕ) (u : ℕ → ℕ → ℝ),
        (∀ j, Filter.Tendsto (fun n => u j n) Filter.atTop (nhds 1)) →
        Filter.Tendsto (fun n => ∏ j ∈ Finset.range m, u j n) Filter.atTop (nhds 1) := by
      intro m u hu
      induction m with
      | zero => simp
      | succ m ih => simpa [Finset.prod_range_succ] using ih.mul (hu m)
    have h_atTop : Filter.Tendsto f Filter.atTop (nhds L) := by
      have h1 : Filter.Tendsto
          (fun n : ℕ => ∏ j ∈ Finset.range E, (1 - (j : ℝ) / (n : ℝ)))
          Filter.atTop (nhds 1) :=
        tendsto_prod_range E (fun j n => 1 - (j : ℝ) / (n : ℝ)) fun j => by
          simpa using tendsto_const_nhds.sub
            ((tendsto_const_nhds (x := (j : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
      have h2 : Filter.Tendsto
          (fun n : ℕ => ∏ j ∈ Finset.range E,
            (1 - ((2 * j + 1 : ℕ) : ℝ) / ((d : ℝ) * (n : ℝ)))⁻¹)
          Filter.atTop (nhds 1) :=
        tendsto_prod_range E
          (fun j n => (1 - ((2 * j + 1 : ℕ) : ℝ) / ((d : ℝ) * (n : ℝ)))⁻¹) fun j => by
          have hsub : Filter.Tendsto
              (fun n : ℕ => 1 - ((2 * j + 1 : ℕ) : ℝ) / ((d : ℝ) * (n : ℝ)))
              Filter.atTop (nhds 1) := by
            simpa using tendsto_const_nhds.sub
              ((tendsto_const_nhds (x := ((2 * j + 1 : ℕ) : ℝ))).div_atTop
                (Filter.Tendsto.const_mul_atTop hd_pos tendsto_natCast_atTop_atTop))
          simpa using hsub.inv₀ one_ne_zero
      simpa [f] using (tendsto_const_nhds.mul h1).mul h2
    exact h_atTop.mono_left inf_le_left
  refine hf_tendsto.congr' ?_
  rw [Filter.EventuallyEq, evenProdFilter, Filter.eventually_inf_principal]
  refine Filter.eventually_atTop.mpr ⟨2 * E + 1, fun n hn heven => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  have h2E_le : 2 * E ≤ d * n := by nlinarith
  have hsum : ∑ T ∈ disjointTuples d n g r,
      configProb d n (fun M => M.containsSet (tupleEdges T)) =
      ((disjointTuples d n g r).card : ℝ) *
        (∏ j ∈ Finset.range E, ((d * n - 2 * j - 1 : ℕ) : ℝ))⁻¹ := by
    have hterm : ∀ T ∈ disjointTuples d n g r,
        configProb d n (fun M => M.containsSet (tupleEdges T)) =
          (∏ j ∈ Finset.range E, ((d * n - 2 * j - 1 : ℕ) : ℝ))⁻¹ := by
      intro T hT
      obtain ⟨hPM, hcard⟩ := disjointTuple_edges_card_and_matching hT
      rw [configProb_containsSet heven hPM, hcard, doubleFactorial_ratio_eq_inv_prod heven h2E_le]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  rw [hsum]
  have hcard_eq : ((disjointTuples d n g r).card : ℝ) =
      ((n.descFactorial E : ℕ) : ℝ) * ((d : ℝ) * ((d : ℝ) - 1)) ^ E / (D : ℝ) := by
    have hnat := card_disjointTuples d n g r
    have hreal : ((disjointTuples d n g r).card : ℝ) * (D : ℝ) =
        ((n.descFactorial E : ℕ) : ℝ) * ((d : ℝ) * ((d : ℝ) - 1)) ^ E := by
      have hcast : (((disjointTuples d n g r).card * D : ℕ) : ℝ) =
          (((n.descFactorial E * (d * (d - 1)) ^ E : ℕ) : ℝ)) := by exact_mod_cast hnat
      push_cast [Nat.cast_sub hd] at hcast
      exact hcast
    exact eq_div_of_mul_eq hD_ne hreal
  have hdesc : ((n.descFactorial E : ℕ) : ℝ) =
      (n : ℝ) ^ E * ∏ j ∈ Finset.range E, (1 - (j : ℝ) / (n : ℝ)) := by
    rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    calc ∏ j ∈ Finset.range E, ((n - j : ℕ) : ℝ)
        = ∏ j ∈ Finset.range E, ((n : ℝ) * (1 - (j : ℝ) / (n : ℝ))) := by
          refine Finset.prod_congr rfl fun j hj => ?_
          rw [Finset.mem_range] at hj
          have hjn : j ≤ n := by omega
          rw [Nat.cast_sub hjn]
          field_simp [hn_ne]
      _ = (n : ℝ) ^ E * ∏ j ∈ Finset.range E, (1 - (j : ℝ) / (n : ℝ)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  have hdenom : (∏ j ∈ Finset.range E, ((d * n - 2 * j - 1 : ℕ) : ℝ))⁻¹ =
      (((d : ℝ) * (n : ℝ)) ^ E)⁻¹ *
        ∏ j ∈ Finset.range E, (1 - ((2 * j + 1 : ℕ) : ℝ) / ((d : ℝ) * (n : ℝ)))⁻¹ := by
    have hprod : ∏ j ∈ Finset.range E, ((d * n - 2 * j - 1 : ℕ) : ℝ) =
        ((d : ℝ) * (n : ℝ)) ^ E *
          ∏ j ∈ Finset.range E, (1 - ((2 * j + 1 : ℕ) : ℝ) / ((d : ℝ) * (n : ℝ))) := by
      calc ∏ j ∈ Finset.range E, ((d * n - 2 * j - 1 : ℕ) : ℝ)
          = ∏ j ∈ Finset.range E,
              (((d : ℝ) * (n : ℝ)) * (1 - ((2 * j + 1 : ℕ) : ℝ) / ((d : ℝ) * (n : ℝ)))) := by
            refine Finset.prod_congr rfl fun j hj => ?_
            rw [Finset.mem_range] at hj
            have hle : 2 * j + 1 ≤ d * n := by omega
            have hsub_eq : d * n - 2 * j - 1 = d * n - (2 * j + 1) := by omega
            rw [hsub_eq, Nat.cast_sub hle, Nat.cast_mul]
            field_simp [hd_ne, hn_ne]
        _ = ((d : ℝ) * (n : ℝ)) ^ E *
              ∏ j ∈ Finset.range E, (1 - ((2 * j + 1 : ℕ) : ℝ) / ((d : ℝ) * (n : ℝ))) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    rw [hprod, mul_inv, Finset.prod_inv_distrib]
  rw [hcard_eq, hdesc, hdenom]
  dsimp only [f]
  rw [hL, mul_pow, mul_pow]
  field_simp [hd_ne, hn_ne, hD_ne]

/-- Any realizable overlapping cycle tuple has strictly more edges than vertices, and at most
`totalEdges r` edges. -/
lemma overlapTuple_vertices_lt_edges {d n g : ℕ} {r : Fin g → ℕ}
    {T : CycleTuple d n g r} (hT : T ∈ overlapTuples d n g r)
    (hm : IsPartialMatching (tupleEdges T)) :
    (tupleVertices T).card < (tupleEdges T).card ∧ (tupleEdges T).card ≤ totalEdges r := by
  rw [overlapTuples, Finset.mem_filter] at hT
  rcases hT with ⟨hval, hnotdisj⟩
  rw [validTuples, Finset.mem_filter] at hval
  have hvalid : IsValidTuple T := hval.2
  have hcard_cycle : ∀ (i : Fin g) (a : Fin (r i)), (T i a).card = i.1 + 1 := by
    intro i a
    have hmem := (hvalid i).1 a
    rw [PotentialCycle, Finset.mem_image] at hmem
    rcases hmem with ⟨c, _, hc⟩
    rw [← hc, CycleSpec.card_edges]
  have hle_total : (tupleEdges T).card ≤ totalEdges r := by
    calc (tupleEdges T).card
        ≤ ∑ i : Fin g, (Finset.univ.biUnion (fun a : Fin (r i) => T i a)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ i : Fin g, ∑ a : Fin (r i), (T i a).card :=
          Finset.sum_le_sum (fun i _ => Finset.card_biUnion_le)
      _ = ∑ i : Fin g, (i.1 + 1) * r i := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          simp [hcard_cycle, mul_comm]
      _ = totalEdges r := rfl
  refine ⟨?_, hle_total⟩
  have usedPoints_mono : ∀ {S₁ S₂ : Finset (Sym2 (HalfEdge d n))},
      S₁ ⊆ S₂ → usedPoints S₁ ⊆ usedPoints S₂ := by
    intro S₁ S₂ hsub x hx
    simp only [usedPoints, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rcases hx with ⟨p, hp, hxp⟩
    exact ⟨p, hsub hp, hxp⟩
  have hdeg_cycle : ∀ {k : ℕ} (hk : 0 < k) (c : CycleSpec d n k) (u : Fin n),
      u ∈ edgeVertices (c.edges hk) →
      2 ≤ ((usedPoints (c.edges hk)).filter (fun x => x.1 = u)).card := by
    intro k hk c u hu
    rw [← c.vertexSet_eq_edgeVertices hk, CycleSpec.vertexSet, Finset.mem_image] at hu
    rcases hu with ⟨t, _, rfl⟩
    have hsub : ({(c.verts t, c.inPort t), (c.verts t, c.outPort t)} : Finset (HalfEdge d n)) ⊆
        (usedPoints (c.edges hk)).filter (fun x => x.1 = c.verts t) := by
      intro x hx
      rw [Finset.mem_filter, c.usedPoints_edges hk]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      refine ⟨Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, ?_⟩, ?_⟩
      · rcases hx with rfl | rfl <;> simp
      · rcases hx with rfl | rfl <;> rfl
    have hne : (c.verts t, c.inPort t) ≠ (c.verts t, c.outPort t) := by
      intro h
      exact c.port_ne t (congrArg Prod.snd h)
    calc 2 = ({(c.verts t, c.inPort t), (c.verts t, c.outPort t)} : Finset (HalfEdge d n)).card :=
          (Finset.card_pair hne).symm
      _ ≤ ((usedPoints (c.edges hk)).filter (fun x => x.1 = c.verts t)).card :=
          Finset.card_le_card hsub
  have hsub_tuple : ∀ (i : Fin g) (a : Fin (r i)), T i a ⊆ tupleEdges T := by
    intro i a p hp
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
      Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, hp⟩⟩
  have hdeg_ge_two : ∀ u ∈ tupleVertices T,
      2 ≤ ((usedPoints (tupleEdges T)).filter (fun x => x.1 = u)).card := by
    intro u hu
    rw [tupleVertices, edgeVertices, Finset.mem_image] at hu
    rcases hu with ⟨x, hx, rfl⟩
    simp only [usedPoints, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rcases hx with ⟨p, hp, hxp⟩
    rw [tupleEdges, Finset.mem_biUnion] at hp
    rcases hp with ⟨i, _, hp⟩
    rw [Finset.mem_biUnion] at hp
    rcases hp with ⟨a, _, hp⟩
    have hmem := (hvalid i).1 a
    rw [PotentialCycle, Finset.mem_image] at hmem
    rcases hmem with ⟨c, _, hc⟩
    have hu_cycle : x.1 ∈ edgeVertices (c.edges (Nat.succ_pos i.1)) := by
      rw [hc, edgeVertices]
      exact Finset.mem_image_of_mem Prod.fst (by
        simp only [usedPoints, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨p, hp, hxp⟩)
    calc 2 ≤ ((usedPoints (c.edges (Nat.succ_pos i.1))).filter (fun y => y.1 = x.1)).card :=
          hdeg_cycle (Nat.succ_pos i.1) c x.1 hu_cycle
      _ = ((usedPoints (T i a)).filter (fun y => y.1 = x.1)).card := by rw [hc]
      _ ≤ ((usedPoints (tupleEdges T)).filter (fun y => y.1 = x.1)).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ (usedPoints_mono (hsub_tuple i a)))
  by_contra hnotlt
  push Not at hnotlt
  have hsum_deg : ∑ u ∈ tupleVertices T,
      ((usedPoints (tupleEdges T)).filter (fun x => x.1 = u)).card =
      2 * (tupleEdges T).card := by
    rw [← card_usedPoints_of_isPartialMatching hm]
    exact (Finset.card_eq_sum_card_fiberwise (f := Prod.fst)
      (fun x hx => Finset.mem_image_of_mem Prod.fst hx)).symm
  have hsum_eq : ∑ u ∈ tupleVertices T, 2 =
      ∑ u ∈ tupleVertices T,
        ((usedPoints (tupleEdges T)).filter (fun x => x.1 = u)).card := by
    have hle1 : ∑ u ∈ tupleVertices T, 2 ≤
        ∑ u ∈ tupleVertices T,
          ((usedPoints (tupleEdges T)).filter (fun x => x.1 = u)).card :=
      Finset.sum_le_sum (fun u hu => hdeg_ge_two u hu)
    have hle2 : ∑ u ∈ tupleVertices T,
        ((usedPoints (tupleEdges T)).filter (fun x => x.1 = u)).card ≤
        ∑ u ∈ tupleVertices T, 2 := by
      rw [hsum_deg, Finset.sum_const, smul_eq_mul, mul_comm]
      omega
    exact le_antisymm hle1 hle2
  have hdeg_eq_two : ∀ u ∈ tupleVertices T,
      ((usedPoints (tupleEdges T)).filter (fun x => x.1 = u)).card = 2 := by
    intro u hu
    have h := (Finset.sum_eq_sum_iff_of_le (fun v hv => hdeg_ge_two v hv)).mp hsum_eq u hu
    exact h.symm
  have hcycNext_iter : ∀ {k : ℕ} (hk : 0 < k) (t₀ : Fin k) (m : ℕ),
      ((cycNext hk)^[m] t₀).1 = (t₀.1 + m) % k := by
    intro k hk t₀ m
    induction m with
    | zero =>
      simp [Nat.mod_eq_of_lt t₀.2]
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      change (((cycNext hk)^[m] t₀).1 + 1) % k = (t₀.1 + (m + 1)) % k
      rw [ih, Nat.mod_add_mod, add_assoc]
  have hcycle_subset : ∀ {k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
      (c₁ : CycleSpec d n k₁) (c₂ : CycleSpec d n k₂),
      c₁.edges hk₁ ⊆ tupleEdges T →
      c₂.edges hk₂ ⊆ tupleEdges T →
      (∃ u, u ∈ edgeVertices (c₁.edges hk₁) ∧ u ∈ edgeVertices (c₂.edges hk₂)) →
      c₂.edges hk₂ ⊆ c₁.edges hk₁ := by
    intro k₁ k₂ hk₁ hk₂ c₁ c₂ hsub₁ hsub₂ ⟨u₀, hu₀₁, hu₀₂⟩
    have hfilter_eq : ∀ u ∈ edgeVertices (c₁.edges hk₁),
        (usedPoints (c₁.edges hk₁)).filter (fun x => x.1 = u) =
        (usedPoints (tupleEdges T)).filter (fun x => x.1 = u) := by
      intro u hu
      have huV : u ∈ tupleVertices T := by
        rw [tupleVertices, edgeVertices]
        rw [edgeVertices, Finset.mem_image] at hu
        rcases hu with ⟨x, hx, rfl⟩
        exact Finset.mem_image_of_mem Prod.fst (usedPoints_mono hsub₁ hx)
      refine Finset.eq_of_subset_of_card_le
        (Finset.filter_subset_filter _ (usedPoints_mono hsub₁)) ?_
      rw [hdeg_eq_two u huV]
      exact hdeg_cycle hk₁ c₁ u hu
    have hstep : ∀ t : Fin k₂, c₂.verts t ∈ edgeVertices (c₁.edges hk₁) →
        c₂.edge hk₂ t ∈ c₁.edges hk₁ ∧ c₂.verts (cycNext hk₂ t) ∈ edgeVertices (c₁.edges hk₁) := by
      intro t ht
      have hp_mem₂ : c₂.edge hk₂ t ∈ c₂.edges hk₂ :=
        Finset.mem_image_of_mem _ (Finset.mem_univ t)
      have hp_memE : c₂.edge hk₂ t ∈ tupleEdges T := hsub₂ hp_mem₂
      have hx_mem_p : (c₂.verts t, c₂.outPort t) ∈ c₂.edge hk₂ t := by
        simp [CycleSpec.edge]
      have hx_memE : (c₂.verts t, c₂.outPort t) ∈
          (usedPoints (tupleEdges T)).filter (fun x => x.1 = c₂.verts t) := by
        simp only [Finset.mem_filter, usedPoints, Finset.mem_univ, true_and]
        exact ⟨⟨c₂.edge hk₂ t, hp_memE, hx_mem_p⟩, trivial⟩
      rw [← hfilter_eq (c₂.verts t) ht] at hx_memE
      simp only [Finset.mem_filter, usedPoints, Finset.mem_univ, true_and] at hx_memE
      rcases hx_memE.1 with ⟨q, hq_mem₁, hxq⟩
      have hp_eq_q : c₂.edge hk₂ t = q := by
        by_contra hne
        exact hm.2 (c₂.edge hk₂ t) hp_memE q (hsub₁ hq_mem₁) hne _ ⟨hx_mem_p, hxq⟩
      have hp_mem₁ : c₂.edge hk₂ t ∈ c₁.edges hk₁ := hp_eq_q ▸ hq_mem₁
      refine ⟨hp_mem₁, ?_⟩
      have hy_mem_p : (c₂.verts (cycNext hk₂ t), c₂.inPort (cycNext hk₂ t)) ∈ c₂.edge hk₂ t := by
        simp [CycleSpec.edge]
      rw [edgeVertices]
      refine Finset.mem_image.mpr ⟨(c₂.verts (cycNext hk₂ t), c₂.inPort (cycNext hk₂ t)), ?_, rfl⟩
      simp only [usedPoints, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨c₂.edge hk₂ t, hp_mem₁, hy_mem_p⟩
    rw [← c₂.vertexSet_eq_edgeVertices hk₂, CycleSpec.vertexSet, Finset.mem_image] at hu₀₂
    rcases hu₀₂ with ⟨t₀, _, ht₀⟩
    have hall_iter : ∀ m : ℕ, c₂.verts ((cycNext hk₂)^[m] t₀) ∈ edgeVertices (c₁.edges hk₁) := by
      intro m
      induction m with
      | zero => simpa [ht₀] using hu₀₁
      | succ m ih =>
        rw [Function.iterate_succ_apply']
        exact (hstep _ ih).2
    intro p hp
    rw [CycleSpec.edges, Finset.mem_image] at hp
    rcases hp with ⟨t, _, rfl⟩
    have hm_hit : (cycNext hk₂)^[t.1 + k₂ - t₀.1] t₀ = t := by
      apply Fin.ext
      rw [hcycNext_iter hk₂ t₀ (t.1 + k₂ - t₀.1)]
      have hle : t₀.1 ≤ t.1 + k₂ := by omega
      rw [Nat.add_sub_cancel' hle, Nat.add_mod_right, Nat.mod_eq_of_lt t.2]
    have ht_mem : c₂.verts t ∈ edgeVertices (c₁.edges hk₁) := by
      rw [← hm_hit]
      exact hall_iter (t.1 + k₂ - t₀.1)
    exact (hstep t ht_mem).1
  unfold IsVertexDisjoint at hnotdisj
  push Not at hnotdisj
  rcases hnotdisj with ⟨i₁, a₁, i₂, a₂, hne_idx, hnotdisj_v⟩
  rw [Finset.not_disjoint_iff] at hnotdisj_v
  rcases hnotdisj_v with ⟨u₀, hu₀₁, hu₀₂⟩
  have hC_ne : T i₁ a₁ ≠ T i₂ a₂ := by
    intro heq
    by_cases hi : i₁ = i₂
    · subst hi
      have ha : a₁ = a₂ := (hvalid i₁).2 heq
      exact hne_idx (by simp [ha])
    · have hc1 := hcard_cycle i₁ a₁
      have hc2 := hcard_cycle i₂ a₂
      rw [heq] at hc1
      have : i₁.1 = i₂.1 := by omega
      exact hi (Fin.ext this)
  have hmem₁ := (hvalid i₁).1 a₁
  rw [PotentialCycle, Finset.mem_image] at hmem₁
  rcases hmem₁ with ⟨c₁, _, hc₁⟩
  have hmem₂ := (hvalid i₂).1 a₂
  rw [PotentialCycle, Finset.mem_image] at hmem₂
  rcases hmem₂ with ⟨c₂, _, hc₂⟩
  have hsub₁₂ : T i₂ a₂ ⊆ T i₁ a₁ := by
    rw [← hc₁, ← hc₂]
    exact hcycle_subset (Nat.succ_pos i₁.1) (Nat.succ_pos i₂.1) c₁ c₂
      (hc₁.symm ▸ hsub_tuple i₁ a₁) (hc₂.symm ▸ hsub_tuple i₂ a₂)
      ⟨u₀, hc₁.symm ▸ hu₀₁, hc₂.symm ▸ hu₀₂⟩
  have hsub₂₁ : T i₁ a₁ ⊆ T i₂ a₂ := by
    rw [← hc₁, ← hc₂]
    exact hcycle_subset (Nat.succ_pos i₂.1) (Nat.succ_pos i₁.1) c₂ c₁
      (hc₂.symm ▸ hsub_tuple i₂ a₂) (hc₁.symm ▸ hsub_tuple i₁ a₁)
      ⟨u₀, hc₂.symm ▸ hu₀₂, hc₁.symm ▸ hu₀₁⟩
  exact hC_ne (Finset.Subset.antisymm hsub₂₁ hsub₁₂)

/-- Upper bound on the number of valid cycle tuples whose vertices all lie in `V`. -/
lemma card_validTuples_in_subset (d n g : ℕ) (r : Fin g → ℕ) (V : Finset (Fin n)) :
    ((validTuples d n g r).filter (fun T => tupleVertices T ⊆ V)).card ≤
      (V.card * d * d) ^ (totalEdges r) := by
  let B : Fin g → Finset (Finset (Sym2 (HalfEdge d n))) := fun i =>
    ((Finset.univ : Finset (CycleSpec d n (i.1 + 1))).filter (fun c => c.vertexSet ⊆ V)).image
      (CycleSpec.edges (Nat.succ_pos i.1))
  have hsub : (validTuples d n g r).filter (fun T => tupleVertices T ⊆ V) ⊆
      Fintype.piFinset (fun i => Fintype.piFinset (fun _ : Fin (r i) => B i)) := by
    intro T hT
    rw [Finset.mem_filter, validTuples, Finset.mem_filter] at hT
    rcases hT with ⟨⟨_, hvalid⟩, hV⟩
    rw [Fintype.mem_piFinset]
    intro i
    rw [Fintype.mem_piFinset]
    intro a
    have hmem := (hvalid i).1 a
    rw [PotentialCycle, Finset.mem_image] at hmem
    rcases hmem with ⟨c, _, hc⟩
    refine Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, ?_⟩, hc⟩
    rw [c.vertexSet_eq_edgeVertices (Nat.succ_pos i.1), hc]
    intro v hv
    apply hV
    rw [edgeVertices, Finset.mem_image] at hv
    rcases hv with ⟨x, hx, rfl⟩
    rw [usedPoints, Finset.mem_filter] at hx
    rcases hx with ⟨_, p, hp, hxp⟩
    rw [tupleVertices, edgeVertices, Finset.mem_image]
    refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, p, ?_, hxp⟩, rfl⟩
    rw [tupleEdges, Finset.mem_biUnion]
    exact ⟨i, Finset.mem_univ i, Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, hp⟩⟩
  calc
    ((validTuples d n g r).filter (fun T => tupleVertices T ⊆ V)).card
        ≤ (Fintype.piFinset (fun i => Fintype.piFinset (fun _ : Fin (r i) => B i))).card :=
          Finset.card_le_card hsub
    _ = ∏ i : Fin g, (B i).card ^ r i := by
          simp [Fintype.card_piFinset]
    _ ≤ ∏ i : Fin g, ((V.card * d * d) ^ (i.1 + 1)) ^ r i := by
          refine Finset.prod_le_prod fun i _ => Nat.pow_le_pow_left ?_ (r i)
          exact Finset.card_image_le.trans (card_cycleSpec_in_subset V)
    _ = (V.card * d * d) ^ (totalEdges r) := by
          simp only [← pow_mul, Finset.prod_pow_eq_pow_sum, totalEdges]

/-- Quantitative `O(1/n)` bound on the contribution of overlapping cycle tuples. -/
lemma overlapTuples_sum_le_const_div_n (d g : ℕ) (hd : 1 ≤ d) (r : Fin g → ℕ) :
    ∃ K : ℝ, ∀ n : ℕ, Even (d * n) → 1 ≤ n → 2 ≤ d * n → 4 * totalEdges r ≤ d * n →
      ∑ T ∈ overlapTuples d n g r,
        configProb d n (fun M => M.containsSet (tupleEdges T)) ≤ K / (n : ℝ) := by
  classical
  set L := totalEdges r
  refine ⟨∑ v ∈ Finset.range L, ((v * d * d : ℕ) : ℝ) ^ L * 2 ^ (v + 1), ?_⟩
  intro n heven hn hdn hL
  set S_real := (overlapTuples d n g r).filter (fun T => IsPartialMatching (tupleEdges T))
  have hsum_eq :
      ∑ T ∈ overlapTuples d n g r,
        configProb d n (fun M => M.containsSet (tupleEdges T)) =
      ∑ T ∈ S_real,
        configProb d n (fun M => M.containsSet (tupleEdges T)) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) (fun T hT hnot => ?_)
    have hnm : ¬ IsPartialMatching (tupleEdges T) := by
      intro hm
      exact hnot (Finset.mem_filter.mpr ⟨hT, hm⟩)
    simp only [configProb, finiteProb]
    have hempty :
        (Finset.univ.filter (fun M : Configuration d n => M.containsSet (tupleEdges T))) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro M _ hM
      exact hnm (isPartialMatching_of_containsSet hM)
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
  rw [hsum_eq]
  have hterm : ∀ T ∈ S_real,
      configProb d n (fun M => M.containsSet (tupleEdges T)) ≤
        (2 / (n : ℝ)) ^ ((tupleVertices T).card + 1) := by
    intro T hT
    simp only [S_real, Finset.mem_filter] at hT
    obtain ⟨hTov, hm⟩ := hT
    obtain ⟨hv_lt, he_le⟩ := overlapTuple_vertices_lt_edges hTov hm
    rw [configProb_containsSet heven hm,
      doubleFactorial_ratio_eq_inv_prod heven (by omega)]
    have h1 : (∏ j ∈ Finset.range (tupleEdges T).card,
          ((d * n - 2 * j - 1 : ℕ) : ℝ))⁻¹ ≤
        (2 / ((d * n : ℕ) : ℝ)) ^ (tupleEdges T).card := by
      rw [← Finset.prod_inv_distrib]
      calc ∏ j ∈ Finset.range (tupleEdges T).card, ((d * n - 2 * j - 1 : ℕ) : ℝ)⁻¹
          ≤ ∏ _j ∈ Finset.range (tupleEdges T).card, (2 / ((d * n : ℕ) : ℝ)) := by
            refine Finset.prod_le_prod₀ (fun j _ => by positivity) (fun j hj => ?_)
            rw [Finset.mem_range] at hj
            have h2j : d * n ≤ 2 * (d * n - 2 * j - 1) := by omega
            have hpos : 0 < d * n - 2 * j - 1 := by omega
            have h2jR : ((d * n : ℕ) : ℝ) ≤ 2 * ((d * n - 2 * j - 1 : ℕ) : ℝ) := by
              exact_mod_cast h2j
            rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
            linarith
        _ = (2 / ((d * n : ℕ) : ℝ)) ^ (tupleEdges T).card := by
            rw [Finset.prod_const, Finset.card_range]
    have h2 : (2 / ((d * n : ℕ) : ℝ)) ^ (tupleEdges T).card ≤
        (2 / ((d * n : ℕ) : ℝ)) ^ ((tupleVertices T).card + 1) := by
      refine pow_le_pow_of_le_one (by positivity) ?_ (by omega)
      rw [div_le_one (by positivity)]
      exact_mod_cast hdn
    have h3 : (2 / ((d * n : ℕ) : ℝ)) ^ ((tupleVertices T).card + 1) ≤
        (2 / (n : ℝ)) ^ ((tupleVertices T).card + 1) := by
      refine pow_le_pow_left₀ (by positivity) ?_ _
      have hnd : (n : ℝ) ≤ ((d * n : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_mul_of_pos_left n (by omega)
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hnd
    exact h1.trans (h2.trans h3)
  have hmaps : ∀ T ∈ S_real, (tupleVertices T).card ∈ Finset.range L := by
    intro T hT
    simp only [S_real, Finset.mem_filter] at hT
    obtain ⟨hv_lt, he_le⟩ := overlapTuple_vertices_lt_edges hT.1 hT.2
    exact Finset.mem_range.mpr (by omega)
  calc ∑ T ∈ S_real, configProb d n (fun M => M.containsSet (tupleEdges T))
      ≤ ∑ T ∈ S_real, (2 / (n : ℝ)) ^ ((tupleVertices T).card + 1) :=
        Finset.sum_le_sum hterm
    _ = ∑ v ∈ Finset.range L,
          ∑ T ∈ S_real.filter (fun T => (tupleVertices T).card = v),
            (2 / (n : ℝ)) ^ ((tupleVertices T).card + 1) :=
        (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ = ∑ v ∈ Finset.range L,
          ((S_real.filter (fun T => (tupleVertices T).card = v)).card : ℝ) *
            (2 / (n : ℝ)) ^ (v + 1) := by
        refine Finset.sum_congr rfl (fun v _ => ?_)
        have hcongr :
            ∑ T ∈ S_real.filter (fun T => (tupleVertices T).card = v),
              (2 / (n : ℝ)) ^ ((tupleVertices T).card + 1) =
            ∑ _T ∈ S_real.filter (fun T => (tupleVertices T).card = v),
              (2 / (n : ℝ)) ^ (v + 1) := by
          refine Finset.sum_congr rfl (fun T hT => ?_)
          rw [(Finset.mem_filter.mp hT).2]
        rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ v ∈ Finset.range L,
          (((v * d * d : ℕ) : ℝ) ^ L * 2 ^ (v + 1)) / (n : ℝ) := by
        refine Finset.sum_le_sum (fun v _ => ?_)
        have hsub : S_real.filter (fun T => (tupleVertices T).card = v) ⊆
            (Finset.powersetCard v (Finset.univ : Finset (Fin n))).biUnion
              (fun V => (validTuples d n g r).filter (fun T => tupleVertices T ⊆ V)) := by
          intro T hT
          simp only [Finset.mem_filter, S_real, overlapTuples] at hT
          rw [Finset.mem_biUnion]
          refine ⟨tupleVertices T, ?_, ?_⟩
          · rw [Finset.mem_powersetCard]
            exact ⟨Finset.subset_univ _, hT.2⟩
          · exact Finset.mem_filter.mpr ⟨hT.1.1.1, Finset.Subset.rfl⟩
        have hcard_nat :
            (S_real.filter (fun T => (tupleVertices T).card = v)).card ≤
              n ^ v * (v * d * d) ^ L := by
          calc (S_real.filter (fun T => (tupleVertices T).card = v)).card
              ≤ ((Finset.powersetCard v (Finset.univ : Finset (Fin n))).biUnion
                  (fun V => (validTuples d n g r).filter (fun T => tupleVertices T ⊆ V))).card :=
                Finset.card_le_card hsub
            _ ≤ ∑ V ∈ Finset.powersetCard v (Finset.univ : Finset (Fin n)),
                  ((validTuples d n g r).filter (fun T => tupleVertices T ⊆ V)).card :=
                Finset.card_biUnion_le
            _ ≤ ∑ _V ∈ Finset.powersetCard v (Finset.univ : Finset (Fin n)),
                  (v * d * d) ^ L := by
                refine Finset.sum_le_sum (fun V hV => ?_)
                have hVcard : V.card = v := (Finset.mem_powersetCard.mp hV).2
                have hle := card_validTuples_in_subset d n g r V
                rwa [hVcard] at hle
            _ = n.choose v * (v * d * d) ^ L := by
                rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
                  Fintype.card_fin, smul_eq_mul]
            _ ≤ n ^ v * (v * d * d) ^ L :=
                Nat.mul_le_mul_right _ (Nat.choose_le_pow n v)
        have hcard_real :
            ((S_real.filter (fun T => (tupleVertices T).card = v)).card : ℝ) ≤
              (n : ℝ) ^ v * ((v * d * d : ℕ) : ℝ) ^ L := by
          exact_mod_cast hcard_nat
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        calc ((S_real.filter (fun T => (tupleVertices T).card = v)).card : ℝ) *
              (2 / (n : ℝ)) ^ (v + 1)
            ≤ ((n : ℝ) ^ v * ((v * d * d : ℕ) : ℝ) ^ L) * (2 / (n : ℝ)) ^ (v + 1) := by
              exact mul_le_mul_of_nonneg_right hcard_real (by positivity)
          _ = (((v * d * d : ℕ) : ℝ) ^ L * 2 ^ (v + 1)) / (n : ℝ) := by
              rw [div_pow, pow_succ]
              field_simp [hn_pos.ne']
              ring
    _ = (∑ v ∈ Finset.range L, ((v * d * d : ℕ) : ℝ) ^ L * 2 ^ (v + 1)) / (n : ℝ) := by
        rw [Finset.sum_div]

/-- The error term from overlapping cycle tuples vanishes as `n → ∞`. -/
lemma tendsto_overlapTuples_sum (d g : ℕ) (hd : 1 ≤ d) (r : Fin g → ℕ) :
    Filter.Tendsto
      (fun n => ∑ T ∈ overlapTuples d n g r,
        configProb d n (fun M => M.containsSet (tupleEdges T)))
      (evenProdFilter d) (nhds 0) := by
  rcases overlapTuples_sum_le_const_div_n d g hd r with ⟨K, hK⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds
    ((tendsto_const_div_atTop_nhds_zero_nat K).mono_left inf_le_left)
    (Filter.Eventually.of_forall fun n =>
      Finset.sum_nonneg fun T _ => by
        simp only [configProb, finiteProb]
        positivity)
    ?_
  rw [evenProdFilter, Filter.eventually_inf_principal]
  refine Filter.eventually_atTop.2 ⟨max 2 (4 * totalEdges r), fun n hn heven => ?_⟩
  refine hK n heven (by omega) ?_ ?_
  · calc 2 ≤ 1 * n := by omega
      _ ≤ d * n := Nat.mul_le_mul_right n hd
  · calc 4 * totalEdges r ≤ 1 * n := by omega
      _ ≤ d * n := Nat.mul_le_mul_right n hd

/-- Joint factorial moment convergence for short cycle counts in the configuration model:
for fixed `d ≥ 1`, `g ≥ 0`, and nonnegative integers `r_1, …, r_g`,
`E[∏_{k=1}^g (C_k)_{r_k}] → ∏_{k=1}^g λ_k^{r_k}` as `n → ∞` with `d * n` even. -/
theorem tendsto_joint_factorial_moments (d g : ℕ) (hd : 1 ≤ d) (r : Fin g → ℕ) :
    Filter.Tendsto
      (fun n => configExpect d n (fun M =>
        ∏ i : Fin g,
          ((cycleCount d n (i.1 + 1) (Nat.succ_pos i.1) M).descFactorial (r i) : ℝ)))
      (evenProdFilter d)
      (nhds (∏ i : Fin g, poissonParam d (i.1 + 1) ^ r i)) := by
  have h := (tendsto_disjointTuples_sum d g hd r).add (tendsto_overlapTuples_sum d g hd r)
  rw [add_zero] at h
  refine h.congr (fun n => ?_)
  rw [expect_prod_descFactorial_eq_sum, disjointTuples, overlapTuples,
    Finset.sum_filter_add_sum_filter_not]

/-! ### Section 5: Multivariate Brun's Sieve (Method-of-Moments Poisson Limit) -/

/-- The finite set of multi-indices `m : Fin g → ℕ` with total degree `∑ j, m j = k`. -/
def multiIndex (g k : ℕ) : Finset (Fin g → ℕ) :=
  (Fintype.piFinset (fun _ : Fin g => Finset.range (k + 1))).filter
    (fun m => ∑ j : Fin g, m j = k)

lemma mem_multiIndex {g k : ℕ} {m : Fin g → ℕ} :
    m ∈ multiIndex g k ↔ ∑ j : Fin g, m j = k := by
  simp only [multiIndex, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro h j
  have hle : m j ≤ ∑ i : Fin g, m i :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  omega

/-- Falling factorial divided by factorials equals a product of binomial coefficients. -/
lemma descFactorial_div_factorial_eq_choose_mul (a c m : ℕ) :
    ((a.descFactorial (c + m) : ℕ) : ℝ) / ((c.factorial : ℝ) * (m.factorial : ℝ)) =
      if c ≤ a then ((a.choose c * (a - c).choose m : ℕ) : ℝ) else 0 := by
  split_ifs with hca
  · have hpos : (c.factorial : ℝ) * (m.factorial : ℝ) ≠ 0 := by positivity
    rw [div_eq_iff hpos]
    norm_cast
    have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right c m)
    rw [Nat.add_sub_cancel_left] at h1
    have h2 : a.choose (c + m) * (c + m).choose c = a.choose c * (a - c).choose (c + m - c) :=
      Nat.choose_mul (Nat.le_add_right c m)
    rw [Nat.add_sub_cancel_left] at h2
    rw [Nat.descFactorial_eq_factorial_mul_choose, ← h1]
    calc
      (c + m).choose c * c ! * m ! * a.choose (c + m) =
          a.choose (c + m) * (c + m).choose c * (c ! * m !) := by ring
      _ = a.choose c * (a - c).choose m * (c ! * m !) := by rw [h2]
  · have hlt : a < c + m := by omega
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt]
    simp

/-- Multivariate Vandermonde identity over multi-indices of total degree `k`. -/
lemma sum_multiIndex_prod_choose (g k : ℕ) (d : Fin g → ℕ) :
    ∑ m ∈ multiIndex g k, ∏ j : Fin g, (d j).choose (m j) = (∑ j : Fin g, d j).choose k := by
  induction g generalizing k with
  | zero =>
    cases k with
    | zero =>
      have hset : multiIndex 0 0 = {Fin.elim0} := by
        ext m
        simp only [mem_multiIndex, Finset.univ_eq_empty, Finset.sum_empty, Finset.mem_singleton,
          true_iff]
        ext j
        exact Fin.elim0 j
      rw [hset]
      simp
    | succ k =>
      have hset : multiIndex 0 (k + 1) = ∅ := by
        ext m
        simp [mem_multiIndex]
      rw [hset]
      simp
  | succ g ih =>
    rw [Fin.sum_univ_succ, Nat.add_choose_eq]
    have hrhs :
        ∑ p ∈ Finset.antidiagonal k, (d 0).choose p.1 * (∑ j : Fin g, d j.succ).choose p.2 =
          ∑ x ∈ (Finset.antidiagonal k).sigma (fun p => multiIndex g p.2),
            (d 0).choose x.1.1 * ∏ j : Fin g, (d j.succ).choose (x.2 j) := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      rw [← ih p.2 (fun j => d j.succ), Finset.mul_sum]
    rw [hrhs]
    refine Finset.sum_bij
      (fun m _ => (⟨(m 0, ∑ j : Fin g, m j.succ), fun j => m j.succ⟩ : Σ _ : ℕ × ℕ, Fin g → ℕ))
      ?_ ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_sigma, Finset.mem_antidiagonal, mem_multiIndex]
      rw [mem_multiIndex, Fin.sum_univ_succ] at hm
      exact ⟨hm, rfl⟩
    · intro m₁ _ m₂ _ h
      have h1 : m₁ 0 = m₂ 0 := by
        have := congrArg (fun x => x.1.1) h
        exact this
      have h2 : (fun j : Fin g => m₁ j.succ) = (fun j : Fin g => m₂ j.succ) := by
        have := congrArg Sigma.snd h
        simpa using this
      funext j
      refine Fin.cases h1 (fun i => congrFun h2 i) j
    · intro x hx
      rcases x with ⟨⟨a, b⟩, m'⟩
      rw [Finset.mem_sigma, Finset.mem_antidiagonal, mem_multiIndex] at hx
      refine ⟨Fin.cons a m', ?_, ?_⟩
      · rw [mem_multiIndex, Fin.sum_univ_succ]
        simp [hx.1, hx.2]
      · ext
        · simp
        · simp [hx.2]
        · simp
    · intro m _
      exact Fin.prod_univ_succ (fun j => (d j).choose (m j))

/-- Alternating partial sum of binomial coefficients for `D ≥ 1`. -/
lemma sum_alternating_choose {D : ℕ} (hD : 1 ≤ D) (M : ℕ) :
    ∑ k ∈ Finset.range (M + 1), (-1 : ℝ) ^ k * (D.choose k : ℝ) =
      (-1 : ℝ) ^ M * ((D - 1).choose M : ℝ) := by
  cases D with
  | zero => omega
  | succ d =>
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ]
      push_cast
      ring

/-- The `k`-th multivariate Bonferroni inclusion-exclusion term at point `x` and target `c`. -/
noncomputable def bonfTerm (g : ℕ) (x c : Fin g → ℕ) (k : ℕ) : ℝ :=
  ∑ m ∈ multiIndex g k,
    ∏ j : Fin g, ((x j).descFactorial (c j + m j) : ℝ) /
      (((c j).factorial : ℝ) * ((m j).factorial : ℝ))

/-- Pointwise multivariate Bonferroni inequalities bracketing the indicator `1_{x = c}`. -/
lemma bonferroni_bounds_indicator (g : ℕ) (x c : Fin g → ℕ) (K : ℕ) :
    (∑ k ∈ Finset.range (2 * K + 2), (-1 : ℝ) ^ k * bonfTerm g x c k ≤
      if x = c then (1 : ℝ) else 0) ∧
    ((if x = c then (1 : ℝ) else 0) ≤
      ∑ k ∈ Finset.range (2 * K + 1), (-1 : ℝ) ^ k * bonfTerm g x c k) := by
  by_cases hcx : ∀ j : Fin g, c j ≤ x j
  · let D : ℕ := ∑ j : Fin g, (x j - c j)
    let C : ℝ := ∏ j : Fin g, ((x j).choose (c j) : ℝ)
    have hbonf : ∀ k, bonfTerm g x c k = C * (D.choose k : ℝ) := by
      intro k
      simp only [bonfTerm]
      have h1 : ∀ m ∈ multiIndex g k,
          ∏ j : Fin g, ((x j).descFactorial (c j + m j) : ℝ) /
            (((c j).factorial : ℝ) * ((m j).factorial : ℝ)) =
          C * ∏ j : Fin g, ((x j - c j).choose (m j) : ℝ) := by
        intro m _
        calc ∏ j : Fin g, ((x j).descFactorial (c j + m j) : ℝ) /
              (((c j).factorial : ℝ) * ((m j).factorial : ℝ))
            = ∏ j : Fin g, (((x j).choose (c j) : ℝ) * ((x j - c j).choose (m j) : ℝ)) := by
              refine Finset.prod_congr rfl fun j _ => ?_
              rw [descFactorial_div_factorial_eq_choose_mul, ite_eq_left (hcx j), Nat.cast_mul]
          _ = C * ∏ j : Fin g, ((x j - c j).choose (m j) : ℝ) := Finset.prod_mul_distrib
      rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
      congr 1
      have h2 := sum_multiIndex_prod_choose g k (fun j => x j - c j)
      exact_mod_cast h2
    by_cases hD : D = 0
    · have hxc : x = c := by
        ext j
        have hle : x j - c j ≤ D :=
          Finset.single_le_sum (f
              := fun i => x i - c i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        have := hcx j
        omega
      have hC : C = 1 := by
        simp [C, hxc]
      have hsum : ∀ M, ∑ k ∈ Finset.range (M + 1), (-1 : ℝ) ^ k * bonfTerm g x c k = 1 := by
        intro M
        rw [Finset.sum_eq_single 0]
        · simp [hbonf, hC, hD]
        · intro k _ hk
          simp [hbonf, hD, Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hk)]
        · simp
      rw [ite_eq_left hxc, hsum (2 * K + 1), hsum (2 * K)]
      exact ⟨le_rfl, le_rfl⟩
    · have hDpos : 1 ≤ D := Nat.pos_of_ne_zero hD
      have hxne : x ≠ c := by
        intro h
        apply hD
        simp [D, h]
      have hCnonneg : 0 ≤ C := Finset.prod_nonneg fun j _ => Nat.cast_nonneg _
      have hsum : ∀ M, ∑ k ∈ Finset.range (M + 1), (-1 : ℝ) ^ k * bonfTerm g x c k =
          C * ((-1 : ℝ) ^ M * ((D - 1).choose M : ℝ)) := by
        intro M
        calc ∑ k ∈ Finset.range (M + 1), (-1 : ℝ) ^ k * bonfTerm g x c k
            = ∑ k ∈ Finset.range (M + 1), C * ((-1 : ℝ) ^ k * (D.choose k : ℝ)) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [hbonf k]; ring
          _ = C * ∑ k ∈ Finset.range (M + 1), (-1 : ℝ) ^ k * (D.choose k : ℝ) := by
              rw [← Finset.mul_sum]
          _ = C * ((-1 : ℝ) ^ M * ((D - 1).choose M : ℝ)) := by
              rw [sum_alternating_choose hDpos M]
      rw [ite_eq_right hxne, hsum (2 * K + 1), hsum (2 * K)]
      have hodd : (-1 : ℝ) ^ (2 * K + 1) = -1 := by
        rw [pow_succ, pow_mul]; norm_num
      have heven : (-1 : ℝ) ^ (2 * K) = 1 := by
        rw [pow_mul]; norm_num
      rw [hodd, heven]
      constructor
      · have hpos : 0 ≤ C * ((D - 1).choose (2 * K + 1) : ℝ) :=
          mul_nonneg hCnonneg (Nat.cast_nonneg _)
        linarith
      · have hpos : 0 ≤ C * ((D - 1).choose (2 * K) : ℝ) :=
          mul_nonneg hCnonneg (Nat.cast_nonneg _)
        linarith
  · push Not at hcx
    rcases hcx with ⟨j₀, hj₀⟩
    have hxne : x ≠ c := fun h => by subst h; omega
    have hzero : ∀ k, bonfTerm g x c k = 0 := by
      intro k
      simp only [bonfTerm]
      apply Finset.sum_eq_zero
      intro m _
      apply Finset.prod_eq_zero (Finset.mem_univ j₀)
      rw [descFactorial_div_factorial_eq_choose_mul, ite_eq_right (by omega)]
    simp only [hxne, ↓reduceIte, hzero, mul_zero, Finset.sum_const_zero, le_refl, and_self]

/-- Multinomial identity in exponential-generating-function form. -/
lemma sum_multiIndex_prod_pow_div_factorial (g k : ℕ) (μ : Fin g → ℝ) :
    ∑ m ∈ multiIndex g k, ∏ j : Fin g, (μ j ^ m j / ((m j).factorial : ℝ)) =
      (∑ j : Fin g, μ j) ^ k / (k.factorial : ℝ) := by
  induction g generalizing k with
  | zero =>
    cases k with
    | zero =>
      have h : multiIndex 0 0 = Finset.univ := by
        ext m
        simp only [mem_multiIndex, Finset.mem_univ, iff_true]
        simp
      simp [h]
    | succ k =>
      have h : multiIndex 0 (k + 1) = ∅ := by
        ext m
        simp [mem_multiIndex]
      simp [h]
  | succ g ih =>
    have hbij :
        ∑ p ∈ (Finset.range (k + 1)).sigma (fun a => multiIndex g (k - a)),
          (μ 0 ^ p.1 / ((p.1).factorial : ℝ)) *
            ∏ j : Fin g, (μ j.succ ^ p.2 j / ((p.2 j).factorial : ℝ)) =
        ∑ m ∈ multiIndex (g + 1) k,
          ∏ j : Fin (g + 1), (μ j ^ m j / ((m j).factorial : ℝ)) := by
      refine Finset.sum_bij (fun p _ => Fin.cons p.1 p.2) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_sigma, Finset.mem_range, mem_multiIndex] at hp ⊢
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        omega
      · intro p₁ _ p₂ _ h
        rcases p₁ with ⟨a₁, m₁⟩
        rcases p₂ with ⟨a₂, m₂⟩
        have ha : a₁ = a₂ := by simpa using congrFun h 0
        have hm : m₁ = m₂ := by
          ext j
          simpa using congrFun h j.succ
        subst ha
        subst hm
        rfl
      · intro m hm
        rw [mem_multiIndex, Fin.sum_univ_succ] at hm
        refine ⟨⟨m 0, Fin.tail m⟩, ?_, Fin.cons_self_tail m⟩
        simp only [Finset.mem_sigma, Finset.mem_range, mem_multiIndex, Fin.tail]
        omega
      · intro p _
        rw [Fin.prod_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
    rw [← hbij, Finset.sum_sigma]
    simp_rw [← Finset.mul_sum, ih]
    rw [Fin.sum_univ_succ, add_pow, Finset.sum_div]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hak : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have hchoose : (k.choose a : ℝ) * (a.factorial : ℝ) * ((k - a).factorial : ℝ) =
        (k.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hak
    have ha_ne : (a.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
    have hka_ne : ((k - a).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - a))
    have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    field_simp
    rw [← hchoose]
    ring

/-- Partial sums of the exponential series converge to `Real.exp y`. -/
lemma tendsto_exp_partial_sum (y : ℝ) :
    Filter.Tendsto (fun M => ∑ k ∈ Finset.range (M + 1), y ^ k / (k.factorial : ℝ))
      Filter.atTop (nhds (Real.exp y)) := by
  have h := NormedSpace.expSeries_div_hasSum_exp y
  rw [← Real.exp_eq_exp_ℝ] at h
  exact h.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)

/-- Sandwich lemma: if a net `f` is eventually bracketed by sequences `low K` and `high K`
whose limits `a K` and `b K` both converge to `L` as `K → ∞`, then `f → L`. -/
lemma tendsto_of_sandwich_sequences {ι : Type*} {l : Filter ι} {f : ι → ℝ} {L : ℝ}
    {low high : ℕ → ι → ℝ} {a b : ℕ → ℝ}
    (hbound : ∀ K, ∀ᶠ i in l, low K i ≤ f i ∧ f i ≤ high K i)
    (hlow : ∀ K, Filter.Tendsto (low K) l (nhds (a K)))
    (hhigh : ∀ K, Filter.Tendsto (high K) l (nhds (b K)))
    (ha : Filter.Tendsto a Filter.atTop (nhds L))
    (hb : Filter.Tendsto b Filter.atTop (nhds L)) :
    Filter.Tendsto f l (nhds L) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  have ha' : ∀ᶠ K in Filter.atTop, dist (a K) L < ε / 2 :=
    Metric.tendsto_nhds.mp ha (ε / 2) hε2
  have hb' : ∀ᶠ K in Filter.atTop, dist (b K) L < ε / 2 :=
    Metric.tendsto_nhds.mp hb (ε / 2) hε2
  obtain ⟨K, haK, hbK⟩ := (ha'.and hb').exists
  have hlowK : ∀ᶠ i in l, dist (low K i) (a K) < ε / 2 :=
    Metric.tendsto_nhds.mp (hlow K) (ε / 2) hε2
  have hhighK : ∀ᶠ i in l, dist (high K i) (b K) < ε / 2 :=
    Metric.tendsto_nhds.mp (hhigh K) (ε / 2) hε2
  filter_upwards [hbound K, hlowK, hhighK] with i ⟨h1, h2⟩ h3 h4
  rw [Real.dist_eq] at haK hbK h3 h4 ⊢
  rw [abs_lt] at haK hbK h3 h4 ⊢
  constructor <;> linarith

/-- General method-of-moments joint Poisson limit theorem (multivariate Brun's sieve):
if all joint factorial moments of `ℕ^g`-valued random vectors converge to `∏_j μ_j^{r_j}`,
then the joint point probabilities converge to independent `Poisson(μ_j)` probabilities. -/
theorem tendsto_joint_poisson_of_factorial_moments {ι : Type*} {l : Filter ι}
    {g : ℕ} (μ : Fin g → ℝ) (Ω : ι → Type*) [∀ i, Fintype (Ω i)]
    (X : ∀ i, Ω i → Fin g → ℕ)
    (_hΩ : ∀ᶠ i in l, 0 < Fintype.card (Ω i))
    (hmom : ∀ r : Fin g → ℕ,
      Filter.Tendsto
        (fun i => finiteExpect (Ω i) (fun ω =>
          ∏ j : Fin g, ((X i ω j).descFactorial (r j) : ℝ)))
        l (nhds (∏ j : Fin g, μ j ^ r j)))
    (c : Fin g → ℕ) :
    Filter.Tendsto
      (fun i => finiteProb (Ω i) (fun ω => X i ω = c))
      l (nhds (∏ j : Fin g, Real.exp (-μ j) * μ j ^ c j / ((c j).factorial : ℝ))) := by
  let C : ℝ := ∏ j : Fin g, μ j ^ c j / ((c j).factorial : ℝ)
  let S : ℝ := ∑ j : Fin g, μ j
  let E : ℕ → ι → ℝ := fun M i =>
    finiteExpect (Ω i) (fun ω =>
      ∑ k ∈ Finset.range (M + 1), (-1 : ℝ) ^ k * bonfTerm g (X i ω) c k)
  let a : ℕ → ℝ := fun K => C * ∑ k ∈ Finset.range (2 * K + 1 + 1), (-S) ^ k / (k.factorial : ℝ)
  let b : ℕ → ℝ := fun K => C * ∑ k ∈ Finset.range (2 * K + 1), (-S) ^ k / (k.factorial : ℝ)
  have htendsto_sum : ∀ {α : Type} (s : Finset α) (f : α → ι → ℝ) (L : α → ℝ),
      (∀ x ∈ s, Filter.Tendsto (f x) l (nhds (L x))) →
      Filter.Tendsto (fun i => ∑ x ∈ s, f x i) l (nhds (∑ x ∈ s, L x)) := by
    intro α s f L h
    classical
    induction s using Finset.induction_on with
    | empty =>
      simpa using tendsto_const_nhds
    | @insert x s hx ih =>
      simp only [Finset.sum_insert hx]
      exact (h x (Finset.mem_insert_self x s)).add
        (ih (fun y hy => h y (Finset.mem_insert_of_mem hy)))
  have hL : (∏ j : Fin g, Real.exp (-μ j) * μ j ^ c j / ((c j).factorial : ℝ)) =
      C * Real.exp (-S) := by
    have h1 : (∏ j : Fin g, Real.exp (-μ j) * μ j ^ c j / ((c j).factorial : ℝ)) =
        (∏ j : Fin g, Real.exp (-μ j)) * C := by
      simp_rw [mul_div_assoc]
      exact Finset.prod_mul_distrib
    rw [h1, ← Real.exp_sum, Finset.sum_neg_distrib, mul_comm]
  have hprob_eq : ∀ i,
      finiteProb (Ω i) (fun ω => X i ω = c) =
        finiteExpect (Ω i) (fun ω => if X i ω = c then (1 : ℝ) else 0) := by
    intro i
    simp only [finiteProb, finiteExpect, Finset.sum_boole]
  have hE_eq : ∀ M i,
      E M i = ∑ k ∈ Finset.range (M + 1), (-1 : ℝ) ^ k *
        ∑ m ∈ multiIndex g k,
          finiteExpect (Ω i) (fun ω =>
            ∏ j : Fin g, ((X i ω j).descFactorial (c j + m j) : ℝ)) /
          (∏ j : Fin g, ((c j).factorial : ℝ) * ((m j).factorial : ℝ)) := by
    intro M i
    simp only [E, finiteExpect, bonfTerm]
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_sum, mul_div_assoc]
    congr 1
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp_rw [Finset.prod_div_distrib]
    rw [← Finset.sum_div, div_right_comm]
  have hE_lim : ∀ M, Filter.Tendsto (E M) l
      (nhds (C * ∑ k ∈ Finset.range (M + 1), (-S) ^ k / (k.factorial : ℝ))) := by
    intro M
    have hlim_eq :
        (∑ k ∈ Finset.range (M + 1), (-1 : ℝ) ^ k *
          ∑ m ∈ multiIndex g k,
            (∏ j : Fin g, μ j ^ (c j + m j)) /
              (∏ j : Fin g, ((c j).factorial : ℝ) * ((m j).factorial : ℝ))) =
        C * ∑ k ∈ Finset.range (M + 1), (-S) ^ k / (k.factorial : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hm : ∀ m ∈ multiIndex g k,
          (∏ j : Fin g, μ j ^ (c j + m j)) /
            (∏ j : Fin g, ((c j).factorial : ℝ) * ((m j).factorial : ℝ)) =
          C * ∏ j : Fin g, μ j ^ m j / ((m j).factorial : ℝ) := by
        intro m _
        rw [← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [pow_add]
        ring
      rw [Finset.sum_congr rfl hm, ← Finset.mul_sum, sum_multiIndex_prod_pow_div_factorial]
      rw [neg_eq_neg_one_mul, mul_pow]
      ring
    rw [← hlim_eq]
    change Filter.Tendsto (fun i => E M i) l _
    simp_rw [hE_eq M]
    refine htendsto_sum (Finset.range (M + 1)) _ _ fun k _ => ?_
    refine Filter.Tendsto.const_mul _ ?_
    refine htendsto_sum (multiIndex g k) _ _ fun m _ => ?_
    exact (hmom (fun j => c j + m j)).div_const _
  have hbound : ∀ K, ∀ᶠ i in l,
      E (2 * K + 1) i ≤ finiteProb (Ω i) (fun ω => X i ω = c) ∧
      finiteProb (Ω i) (fun ω => X i ω = c) ≤ E (2 * K) i := by
    intro K
    refine Filter.Eventually.of_forall fun i => ?_
    rw [hprob_eq i]
    constructor
    · refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ => ?_) (Nat.cast_nonneg _)
      exact (bonferroni_bounds_indicator g (X i ω) c K).1
    · refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ => ?_) (Nat.cast_nonneg _)
      exact (bonferroni_bounds_indicator g (X i ω) c K).2
  have ha : Filter.Tendsto a Filter.atTop (nhds (C * Real.exp (-S))) := by
    have hsub : Filter.Tendsto (fun K : ℕ => 2 * K + 1) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.2 fun N => ⟨N, fun K hK => by omega⟩
    exact ((tendsto_exp_partial_sum (-S)).comp hsub).const_mul C
  have hb : Filter.Tendsto b Filter.atTop (nhds (C * Real.exp (-S))) := by
    have hsub : Filter.Tendsto (fun K : ℕ => 2 * K) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.2 fun N => ⟨N, fun K hK => by omega⟩
    exact ((tendsto_exp_partial_sum (-S)).comp hsub).const_mul C
  rw [hL]
  exact tendsto_of_sandwich_sequences hbound
    (fun K => hE_lim (2 * K + 1)) (fun K => hE_lim (2 * K)) ha hb

/-- Joint Poisson limit theorem for short cycle counts in the configuration model:
`P(C_1 = c_1, …, C_g = c_g) → ∏_{k=1}^g exp(-λ_k) λ_k^{c_k} / c_k!`. -/
theorem tendsto_short_cycles_joint_poisson (d g : ℕ) (hd : 1 ≤ d) (c : Fin g → ℕ) :
    Filter.Tendsto
      (fun n => configProb d n (fun M =>
        ∀ i : Fin g, cycleCount d n (i.1 + 1) (Nat.succ_pos i.1) M = c i))
      (evenProdFilter d)
      (nhds (∏ i : Fin g,
        Real.exp (-poissonParam d (i.1 + 1)) * poissonParam d (i.1 + 1) ^ c i /
          ((c i).factorial : ℝ))) := by
  have hdf_pos : ∀ m : ℕ, 0 < m‼ := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      match m with
      | 0 => simp
      | 1 => simp
      | k + 2 =>
        rw [Nat.doubleFactorial_add_two]
        exact Nat.mul_pos (Nat.succ_pos _) (ih k (by omega))
  have hΩ : ∀ᶠ n in evenProdFilter d, 0 < Fintype.card (Configuration d n) := by
    have hev : ∀ᶠ n in evenProdFilter d, Even (d * n) :=
      Filter.mem_inf_of_right (Filter.mem_principal_self _)
    filter_upwards [hev] with n hn
    have hcard : Fintype.card (HalfEdge d n) = d * n := by
      simp only [HalfEdge, Fintype.card_prod, Fintype.card_fin, mul_comm]
    rw [card_perfectMatching_even (hcard ▸ hn)]
    exact hdf_pos _
  have h := tendsto_joint_poisson_of_factorial_moments
    (l := evenProdFilter d)
    (fun i : Fin g => poissonParam d (i.1 + 1))
    (fun n => Configuration d n)
    (fun n M i => cycleCount d n (i.1 + 1) (Nat.succ_pos i.1) M)
    hΩ
    (fun r => tendsto_joint_factorial_moments d g hd r)
    c
  refine h.congr (fun n => ?_)
  have hfilt :
      Finset.univ.filter (fun M : Configuration d n =>
        (fun i : Fin g => cycleCount d n (i.1 + 1) (Nat.succ_pos i.1) M) = c) =
      Finset.univ.filter (fun M : Configuration d n =>
        ∀ i : Fin g, cycleCount d n (i.1 + 1) (Nat.succ_pos i.1) M = c i) := by
    ext M
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, funext_iff]
  simp only [configProb, finiteProb, hfilt]

/-! ### Section 6: Corollaries — Simplicity Probability and Conditioned Short Cycles -/

lemma poissonParam_one_add_two (d : ℕ) :
    poissonParam d 1 + poissonParam d 2 = ((d : ℝ) ^ 2 - 1) / 4 := by
  simp only [poissonParam, Nat.cast_one, Nat.cast_ofNat, pow_one]
  ring

/-- The probability that a random configuration is a simple `d`-regular graph converges to
`exp(-(d^2 - 1) / 4)`. -/
theorem tendsto_prob_isSimple (d : ℕ) (hd : 1 ≤ d) :
    Filter.Tendsto
      (fun n => configProb d n (fun M => isSimple M))
      (evenProdFilter d)
      (nhds (Real.exp (-(((d : ℝ) ^ 2 - 1) / 4)))) := by
  have h := tendsto_short_cycles_joint_poisson d 2 hd (fun _ => 0)
  have hfun : (fun n => configProb d n (fun M =>
      ∀ i : Fin 2, cycleCount d n (i.1 + 1) (Nat.succ_pos i.1) M = 0)) =
      (fun n => configProb d n (fun M => isSimple M)) := by
    funext n
    simp only [configProb, finiteProb]
    have hfilt : Finset.univ.filter (fun M : Configuration d n =>
        ∀ i : Fin 2, cycleCount d n (i.1 + 1) (Nat.succ_pos i.1) M = 0) =
        Finset.univ.filter (fun M : Configuration d n => isSimple M) := by
      ext M
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.forall_fin_two,
        isSimple_iff_cycleCount_zero]
      rfl
    rw [hfilt]
  have hlim : (∏ i : Fin 2,
      Real.exp (-poissonParam d (i.1 + 1)) * poissonParam d (i.1 + 1) ^ (0 : ℕ) /
        ((0 : ℕ).factorial : ℝ)) =
      Real.exp (-(((d : ℝ) ^ 2 - 1) / 4)) := by
    simp only [Fin.prod_univ_two, Fin.val_zero, Fin.val_one, Nat.zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, mul_one, div_one, ← Real.exp_add]
    rw [← neg_add, poissonParam_one_add_two]
  rw [hfun, hlim] at h
  exact h

end PaperLib.Probability.Combinatorics.BollobasWormaldShortCycles
