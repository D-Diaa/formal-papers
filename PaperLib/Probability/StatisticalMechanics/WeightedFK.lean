module

public import PaperLib.Probability.StatisticalMechanics.IsingModel
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import PaperLib.Probability.StatisticalMechanics.FortuinKasteleyn

/-!
# Edge-Weighted Multigraph Fortuin–Kasteleyn Measures, Conditioning, and Edwards–Sokal Identity

Edge-weighted Fortuin–Kasteleyn (FK) random-cluster measures on finite multigraphs `(V, E, ends)`
with edge parameters `p : E → ℝ`: multigraph open subgraphs and component counts, single-edge-flip
jumps and lattice supermodularity, Holley/FKG monotonicity, monotone boundary conditioning, exact
deletion and vertex-contraction identities, the Edwards–Sokal multi-spin and two-point correlation
identities at $q = 2$, $p_e = 1 - e^{-2 J_e}$, and concrete `Fin 2` witnesses.

## Main declarations
- `ProbabilityTheory.multiOpenGraph`, `ProbabilityTheory.multiComponentCount`,
  `ProbabilityTheory.multiComponentCount_setCoord_false_le_true_add_one`,
  `ProbabilityTheory.multiComponentCount_add_le_sup_add_inf`.
- `ProbabilityTheory.weightedFKWeight`, `ProbabilityTheory.weightedFKPartition`,
  `ProbabilityTheory.weightedFKMeasure`, `ProbabilityTheory.holleyDominates_weightedFKWeight`,
  `ProbabilityTheory.isLogSupermodular_weightedFKWeight`,
  `ProbabilityTheory.holley_integral_weightedFKMeasure`,
  `ProbabilityTheory.fkg_integral_weightedFKMeasure`,
  `ProbabilityTheory.fkg_weightedFKMeasure_real_inter_isUpperSet`,
  `ProbabilityTheory.weightedFKMeasure_real_cond_allOpen_ge`,
  `ProbabilityTheory.weightedFKMeasure_real_cond_allClosed_le`,
  `ProbabilityTheory.weightedFKMeasure_cond_allClosed_eq_delete`,
  `ProbabilityTheory.weightedFKMeasure_cond_allOpen_eq_contract`.
- `ProbabilityTheory.fkIsingEdgeProb`, `ProbabilityTheory.fkEvenComponentEvent`,
  `ProbabilityTheory.fkEdgeSpinProd`, `ProbabilityTheory.fkMultiBoltzmannWeight`,
  `ProbabilityTheory.fkMultiIsingExpect`,
  `ProbabilityTheory.sum_isingSpinProd_mul_fkMultiBoltzmannWeight_eq_fk`,
  `ProbabilityTheory.fkMultiIsingExpect_isingSpinProd_eq_weightedFKMeasure_evenComponent`,
  `ProbabilityTheory.fkMultiIsingExpect_twoPoint_eq_weightedFKMeasure_reachable`.
-/

@[expose] public section

namespace ProbabilityTheory

open Finset MeasureTheory SimpleGraph
open scoped ENNReal

/-! ### Multigraph open subgraphs and connected-component counts -/

section MultiOpenGraph

variable {V E : Type*}

/-- Open simple graph on `V` induced by a multigraph bond configuration `ω : E → Bool` with
endpoint map `ends : E → Sym2 V`: distinct `u ≠ v` are adjacent iff some open edge joins them. -/
def multiOpenGraph (ends : E → Sym2 V) (ω : E → Bool) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ e : E, ends e = s(u, v) ∧ ω e = true
  symm := ⟨fun _ _ ⟨hne, e, he, hω⟩ ↦ ⟨hne.symm, e, by rwa [Sym2.eq_swap], hω⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩

/-- Definitional unfolding of `multiOpenGraph`. -/
theorem multiOpenGraph_def (ends : E → Sym2 V) (ω : E → Bool) :
    multiOpenGraph ends ω =
      { Adj := fun u v ↦ u ≠ v ∧ ∃ e : E, ends e = s(u, v) ∧ ω e = true
        symm := ⟨fun _ _ ⟨hne, e, he, hω⟩ ↦ ⟨hne.symm, e, by rwa [Sym2.eq_swap], hω⟩⟩
        loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩ } := rfl

@[simp, grind =] theorem multiOpenGraph_adj (ends : E → Sym2 V) (ω : E → Bool) (u v : V) :
    (multiOpenGraph ends ω).Adj u v ↔ u ≠ v ∧ ∃ e : E, ends e = s(u, v) ∧ ω e = true := Iff.rfl

/-- Opening more edges can only add adjacencies in `multiOpenGraph`. -/
theorem multiOpenGraph_mono (ends : E → Sym2 V) : Monotone (multiOpenGraph ends) :=
  fun _ _ hle _ _ ⟨hne, e, he, hω⟩ ↦ ⟨hne, e, he, Bool.le_iff_imp.mp (hle e) hω⟩

@[simp, grind =] theorem multiOpenGraph_false (ends : E → Sym2 V) :
    multiOpenGraph ends (fun _ ↦ false) = ⊥ := by ext u v; simp

/-- The open graph of a pointwise join `ω ⊔ ω'` equals the graph join. -/
theorem multiOpenGraph_sup (ends : E → Sym2 V) (ω ω' : E → Bool) :
    multiOpenGraph ends (ω ⊔ ω') = multiOpenGraph ends ω ⊔ multiOpenGraph ends ω' := by
  ext u v; simp only [multiOpenGraph_adj, sup_adj, Pi.sup_apply]
  refine ⟨fun ⟨hne, e, he, hω⟩ ↦ ?_, fun h ↦ by
    rcases h with ⟨hne, e, he, hω⟩ | ⟨hne, e, he, hω⟩ <;> exact ⟨hne, e, he, by simp [hω]⟩⟩
  cases h1 : ω e
  · exact Or.inr ⟨hne, e, he, by simpa [h1] using hω⟩
  · exact Or.inl ⟨hne, e, he, h1⟩

/-- The open graph of `ω ⊓ ω'` is contained in the graph meet (strict for parallel edges). -/
theorem multiOpenGraph_inf_le (ends : E → Sym2 V) (ω ω' : E → Bool) :
    multiOpenGraph ends (ω ⊓ ω') ≤ multiOpenGraph ends ω ⊓ multiOpenGraph ends ω' :=
  le_inf (multiOpenGraph_mono ends inf_le_left) (multiOpenGraph_mono ends inf_le_right)

/-- Number of connected components $k(\omega)$ of `multiOpenGraph ends ω`. -/
noncomputable def multiComponentCount (ends : E → Sym2 V) (ω : E → Bool) : ℕ :=
  Nat.card (multiOpenGraph ends ω).ConnectedComponent

/-- Definitional unfolding of `multiComponentCount`. -/
theorem multiComponentCount_def (ends : E → Sym2 V) (ω : E → Bool) :
    multiComponentCount ends ω = Nat.card (multiOpenGraph ends ω).ConnectedComponent := rfl

@[simp, grind =] theorem multiComponentCount_false [Fintype V] (ends : E → Sym2 V) :
    multiComponentCount ends (fun _ ↦ false) = Fintype.card V := by
  rw [multiComponentCount_def, multiOpenGraph_false]
  let e : V ≃ (⊥ : SimpleGraph V).ConnectedComponent :=
    Equiv.ofBijective (⊥ : SimpleGraph V).connectedComponentMk
      ⟨fun _ _ h ↦ by simpa [ConnectedComponent.eq, reachable_bot] using h, fun c ↦ c.exists_rep⟩
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card]

/-- On any nonempty finite vertex set, every bond configuration has at least one component. -/
theorem multiComponentCount_pos [Finite V] [Nonempty V] (ends : E → Sym2 V) (ω : E → Bool) :
    0 < multiComponentCount ends ω := Nat.card_pos

/-- On any finite vertex set, `multiComponentCount` is at most `Fintype.card V`. -/
theorem multiComponentCount_le_card [Fintype V] (ends : E → Sym2 V) (ω : E → Bool) :
    multiComponentCount ends ω ≤ Fintype.card V :=
  (Nat.card_le_card_of_surjective (multiOpenGraph ends ω).connectedComponentMk
    Quot.mk_surjective).trans_eq (Nat.card_eq_fintype_card (α := V))

private lemma card_connectedComponent_anti [Finite V] {H₁ H₂ : SimpleGraph V} (hle : H₁ ≤ H₂) :
    Nat.card H₂.ConnectedComponent ≤ Nat.card H₁.ConnectedComponent :=
  Nat.card_le_card_of_surjective (ConnectedComponent.map (Hom.ofLE hle))
    (ConnectedComponent.surjective_map_ofLE hle)

/-- Opening more edges cannot increase `multiComponentCount`. -/
theorem multiComponentCount_anti [Finite V] (ends : E → Sym2 V) :
    Antitone (multiComponentCount ends) :=
  fun _ _ hle ↦ card_connectedComponent_anti (multiOpenGraph_mono ends hle)

private noncomputable def encodeSimpleGraph (H : SimpleGraph V) :
    (⊤ : SimpleGraph V).edgeSet → Bool := by
  classical exact fun e ↦ decide (e.1 ∈ H.edgeSet)

private lemma bondOpenGraph_top_encodeSimpleGraph (H : SimpleGraph V) :
    (⊤ : SimpleGraph V).bondOpenGraph (encodeSimpleGraph H) = H := by
  classical
  ext u v; simp only [bondOpenGraph_adj, top_adj, encodeSimpleGraph, decide_eq_true_eq, mem_edgeSet]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨H.ne_of_adj h, h⟩⟩

/-- Closing a single edge increases `multiComponentCount` by at most $1$. -/
theorem multiComponentCount_setCoord_false_le_true_add_one [Finite V] (ends : E → Sym2 V)
    (ω : E → Bool) (e : E) :
    multiComponentCount ends (setCoord ω e false) ≤
      multiComponentCount ends (setCoord ω e true) + 1 := by
  classical
  obtain ⟨u, v, he⟩ : ∃ u v, ends e = s(u, v) := Sym2.ind (fun u v ↦ ⟨u, v, rfl⟩) (ends e)
  set H := multiOpenGraph ends (setCoord ω e false)
  have hsup : multiOpenGraph ends (setCoord ω e true) = H ⊔ edge u v := by
    ext x y; simp only [multiOpenGraph_adj, sup_adj, edge_adj, H]
    refine ⟨fun ⟨hxy, e', he', hω⟩ ↦ ?_, ?_⟩
    · by_cases hee : e' = e
      · subst hee; exact Or.inr ⟨Sym2.eq_iff.mp (he'.symm.trans he), hxy⟩
      · rw [setCoord_of_ne _ true hee] at hω
        exact Or.inl ⟨hxy, e', he', by rwa [setCoord_of_ne _ false hee]⟩
    · rintro (⟨hxy, e', he', hω⟩ | ⟨hp, hxy⟩)
      · by_cases hee : e' = e
        · subst hee; rw [setCoord_same] at hω; cases hω
        · rw [setCoord_of_ne _ false hee] at hω
          exact ⟨hxy, e', he', by rwa [setCoord_of_ne _ true hee]⟩
      · exact ⟨hxy, e, he.trans (Sym2.eq_iff.mpr hp).symm, setCoord_same _ _ _⟩
  rw [multiComponentCount_def, multiComponentCount_def, hsup]
  change Nat.card H.ConnectedComponent ≤ Nat.card (H ⊔ edge u v).ConnectedComponent + 1
  by_cases huv : u = v
  · subst huv; simp
  · by_cases hadj : H.Adj u v
    · rw [sup_eq_left.mpr fun x y h ↦ by
        rcases (by simpa [edge_adj] using h : (x = u ∧ y = v ∨ x = v ∧ y = u) ∧ x ≠ y).1 with
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hadj; exact hadj.symm]]; omega
    · have hf : setCoord (encodeSimpleGraph H) ⟨s(u, v), huv⟩ false = encodeSimpleGraph H := by
        ext ⟨e', he'⟩; by_cases h : (⟨e', he'⟩ : (⊤ : SimpleGraph V).edgeSet) = ⟨s(u, v), huv⟩
        · rw [h, setCoord_same]; simp [encodeSimpleGraph, hadj]
        · rw [setCoord_of_ne _ _ h]
      have ht : (⊤ : SimpleGraph V).bondOpenGraph
          (setCoord (encodeSimpleGraph H) ⟨s(u, v), huv⟩ true) = H ⊔ edge u v := by
        ext x y; simp only [bondOpenGraph_adj, top_adj, sup_adj, edge_adj]
        by_cases hxy : x = y
        · subst hxy; simp
        · by_cases hp : s(x, y) = s(u, v)
          · have h1 : (⟨s(x, y), hxy⟩ : (⊤ : SimpleGraph V).edgeSet) = ⟨s(u, v), huv⟩ :=
              Subtype.ext hp
            simp [h1, setCoord_same, Sym2.eq_iff.mp hp, hxy]
          · have hne : (⟨s(x, y), hxy⟩ : (⊤ : SimpleGraph V).edgeSet) ≠ ⟨s(u, v), huv⟩ :=
              fun h ↦ hp (congrArg Subtype.val h)
            simp [setCoord_of_ne _ _ hne, encodeSimpleGraph, hxy,
              show ¬(x = u ∧ y = v ∨ x = v ∧ y = u) from fun h ↦ hp (Sym2.eq_iff.mpr h)]
      have hstep := (⊤ : SimpleGraph V).openComponentCount_setCoord_false_le_true_add_one
        (encodeSimpleGraph H) ⟨s(u, v), huv⟩
      simpa only [openComponentCount_def, hf, bondOpenGraph_top_encodeSimpleGraph, ht] using hstep

/-- **Lattice supermodularity of `multiComponentCount`** on arbitrary finite multigraphs:
$k(\omega) + k(\omega') \le k(\omega \vee \omega') + k(\omega \wedge \omega')$. -/
theorem multiComponentCount_add_le_sup_add_inf [Finite V] (ends : E → Sym2 V) (ω ω' : E → Bool) :
    multiComponentCount ends ω + multiComponentCount ends ω' ≤
      multiComponentCount ends (ω ⊔ ω') + multiComponentCount ends (ω ⊓ ω') := by
  classical
  set H₁ := multiOpenGraph ends ω; set H₂ := multiOpenGraph ends ω'
  have hsup : encodeSimpleGraph H₁ ⊔ encodeSimpleGraph H₂ = encodeSimpleGraph (H₁ ⊔ H₂) := by
    ext ⟨e, _⟩; induction e using Sym2.ind with | _ u v => simp [encodeSimpleGraph, Pi.sup_apply]
  have hinf : encodeSimpleGraph H₁ ⊓ encodeSimpleGraph H₂ = encodeSimpleGraph (H₁ ⊓ H₂) := by
    ext ⟨e, _⟩; induction e using Sym2.ind with | _ u v => simp [encodeSimpleGraph, Pi.inf_apply]
  have hsuper := (⊤ : SimpleGraph V).openComponentCount_add_le_sup_add_inf
    (encodeSimpleGraph H₁) (encodeSimpleGraph H₂)
  rw [hsup, hinf] at hsuper
  simp only [openComponentCount_def, bondOpenGraph_top_encodeSimpleGraph] at hsuper
  have h1 : multiComponentCount ends ω = Nat.card H₁.ConnectedComponent := rfl
  have h2 : multiComponentCount ends ω' = Nat.card H₂.ConnectedComponent := rfl
  have h3 : multiComponentCount ends (ω ⊔ ω') = Nat.card (H₁ ⊔ H₂).ConnectedComponent := by
    rw [multiComponentCount_def, multiOpenGraph_sup]
  have h4 := card_connectedComponent_anti (multiOpenGraph_inf_le ends ω ω')
  rw [h1, h2, h3]; exact hsuper.trans (Nat.add_le_add_left h4 _)

end MultiOpenGraph

/-! ### Edge-weighted FK weights, partition function, measure, and Holley/FKG monotonicity -/

section WeightedFKWeight

variable {V E : Type*} [Fintype E]

/-- Unnormalized edge-weighted Fortuin–Kasteleyn weight
$W_{G, q, p}(\omega) = \bigl(\prod_{e \in E} p_e^{\omega_e} (1 - p_e)^{1 - \omega_e}\bigr)
q^{k(\omega)}$. -/
noncomputable def weightedFKWeight (ends : E → Sym2 V) (q : ℝ) (p : E → ℝ) (ω : E → Bool) : ℝ :=
  (∏ e : E, if ω e then p e else 1 - p e) * q ^ multiComponentCount ends ω

/-- Definitional unfolding of `weightedFKWeight`. -/
theorem weightedFKWeight_def (ends : E → Sym2 V) (q : ℝ) (p : E → ℝ) (ω : E → Bool) :
    weightedFKWeight ends q p ω =
      (∏ e : E, if ω e then p e else 1 - p e) * q ^ multiComponentCount ends ω := rfl

/-- When $q \ge 0$ and $p_e \in [0, 1]$ for all $e$, every `weightedFKWeight` is nonnegative. -/
theorem weightedFKWeight_nonneg (ends : E → Sym2 V) {q : ℝ} {p : E → ℝ} (hq : 0 ≤ q)
    (hp : ∀ e, p e ∈ Set.Icc 0 1) (ω : E → Bool) : 0 ≤ weightedFKWeight ends q p ω :=
  mul_nonneg (Finset.prod_nonneg fun e _ ↦ by
    cases ω e <;> [exact sub_nonneg.mpr (hp e).2; exact (hp e).1]) (pow_nonneg hq _)

/-- When $q > 0$ and $p_e \in (0, 1)$ for all $e$, every `weightedFKWeight` is strictly positive. -/
theorem weightedFKWeight_pos (ends : E → Sym2 V) {q : ℝ} {p : E → ℝ} (hq : 0 < q)
    (hp : ∀ e, p e ∈ Set.Ioo 0 1) (ω : E → Bool) : 0 < weightedFKWeight ends q p ω :=
  mul_pos (Finset.prod_pos fun e _ ↦ by
    cases ω e <;> [exact sub_pos.mpr (hp e).2; exact (hp e).1]) (pow_pos hq _)

/-- **Holley domination for edge-weighted FK weights**: if $1 \le q_1$, $0 \le q_2 \le q_1$, and
$0 \le p_1(e) \le p_2(e) \le 1$ for all $e$, then
`HolleyDominates (weightedFKWeight ends q₁ p₁) (weightedFKWeight ends q₂ p₂)`. -/
theorem holleyDominates_weightedFKWeight [Finite V] (ends : E → Sym2 V)
    {q₁ q₂ : ℝ} {p₁ p₂ : E → ℝ} (hq₁ : 1 ≤ q₁) (hq₂ : 0 ≤ q₂) (hq : q₂ ≤ q₁)
    (hp₁ : ∀ e, p₁ e ∈ Set.Icc 0 1) (hp₂ : ∀ e, p₂ e ∈ Set.Icc 0 1) (hp : ∀ e, p₁ e ≤ p₂ e) :
    HolleyDominates (weightedFKWeight ends q₁ p₁) (weightedFKWeight ends q₂ p₂) := by
  have hq₁_nn := zero_le_one.trans hq₁
  refine ⟨weightedFKWeight_nonneg ends hq₁_nn hp₁, weightedFKWeight_nonneg ends hq₂ hp₂,
    fun ω ω' ↦ ?_⟩
  simp only [weightedFKWeight_def]
  have hk_inf := multiComponentCount_anti ends (inf_le_left : ω ⊓ ω' ≤ ω)
  have hk_sup := multiComponentCount_anti ends (le_sup_right : ω' ≤ ω ⊔ ω')
  have hk_super := multiComponentCount_add_le_sup_add_inf ends ω ω'
  set d₁ := multiComponentCount ends (ω ⊓ ω') - multiComponentCount ends ω
  set d₂ := multiComponentCount ends ω' - multiComponentCount ends (ω ⊔ ω')
  have hq_ineq : q₁ ^ multiComponentCount ends ω * q₂ ^ multiComponentCount ends ω' ≤
      q₂ ^ multiComponentCount ends (ω ⊔ ω') * q₁ ^ multiComponentCount ends (ω ⊓ ω') := by
    rw [show multiComponentCount ends (ω ⊓ ω') = multiComponentCount ends ω + d₁ by omega,
      show multiComponentCount ends ω' = multiComponentCount ends (ω ⊔ ω') + d₂ by omega,
      pow_add, pow_add]
    have := (pow_le_pow_left₀ hq₂ hq d₂).trans (pow_le_pow_right₀ hq₁ (by omega : d₂ ≤ d₁))
    nlinarith [mul_nonneg (pow_nonneg hq₁_nn (multiComponentCount ends ω))
      (pow_nonneg hq₂ (multiComponentCount ends (ω ⊔ ω')))]
  have hp_ineq :
      (∏ e : E, if ω e then p₁ e else 1 - p₁ e) * (∏ e : E, if ω' e then p₂ e else 1 - p₂ e) ≤
        (∏ e : E, if (ω ⊔ ω') e then p₂ e else 1 - p₂ e) *
          (∏ e : E, if (ω ⊓ ω') e then p₁ e else 1 - p₁ e) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun e _ ↦ mul_nonneg
      (by cases ω e <;> [exact sub_nonneg.mpr (hp₁ e).2; exact (hp₁ e).1])
      (by cases ω' e <;> [exact sub_nonneg.mpr (hp₂ e).2; exact (hp₂ e).1])) fun e _ ↦ ?_
    simp only [Pi.sup_apply, Pi.inf_apply]
    rcases Bool.eq_false_or_eq_true (ω e) with h1 | h1 <;>
      rcases Bool.eq_false_or_eq_true (ω' e) with h2 | h2 <;> simp [h1, h2] <;> linarith [hp e]
  have hmul := mul_le_mul hp_ineq hq_ineq (mul_nonneg (pow_nonneg hq₁_nn _) (pow_nonneg hq₂ _))
    (mul_nonneg (Finset.prod_nonneg fun e _ ↦ by
        cases (ω ⊔ ω') e <;> [exact sub_nonneg.mpr (hp₂ e).2; exact (hp₂ e).1])
      (Finset.prod_nonneg fun e _ ↦ by
        cases (ω ⊓ ω') e <;> [exact sub_nonneg.mpr (hp₁ e).2; exact (hp₁ e).1]))
  linarith

/-- **Log-supermodularity of edge-weighted FK weights** for $q \ge 1$ and $p_e \in [0, 1]$. -/
theorem isLogSupermodular_weightedFKWeight [Finite V] (ends : E → Sym2 V) {q : ℝ} {p : E → ℝ}
    (hq : 1 ≤ q) (hp : ∀ e, p e ∈ Set.Icc 0 1) : IsLogSupermodular (weightedFKWeight ends q p) :=
  isLogSupermodular_iff_holleyDominates.mpr
    (holleyDominates_weightedFKWeight ends hq (zero_le_one.trans hq) le_rfl hp hp fun _ ↦ le_rfl)

end WeightedFKWeight

section WeightedFKMeasure

variable {V E : Type*} [Fintype E] [DecidableEq E]

/-- Edge-weighted Fortuin–Kasteleyn partition function
$Z_{G, q, p} = \sum_{\omega \in \{0, 1\}^E} W_{G, q, p}(\omega)$. -/
noncomputable def weightedFKPartition (ends : E → Sym2 V) (q : ℝ) (p : E → ℝ) : ℝ :=
  ∑ ω : E → Bool, weightedFKWeight ends q p ω

/-- Definitional unfolding of `weightedFKPartition`. -/
theorem weightedFKPartition_def (ends : E → Sym2 V) (q : ℝ) (p : E → ℝ) :
    weightedFKPartition ends q p = ∑ ω : E → Bool, weightedFKWeight ends q p ω := rfl

/-- When $q > 0$ and $p_e \in [0, 1]$ for all $e$, `weightedFKPartition` is strictly positive. -/
theorem weightedFKPartition_pos (ends : E → Sym2 V) {q : ℝ} {p : E → ℝ} (hq : 0 < q)
    (hp : ∀ e, p e ∈ Set.Icc 0 1) : 0 < weightedFKPartition ends q p := by
  classical
  let ω₀ : E → Bool := fun e ↦ decide (0 < p e)
  refine Finset.sum_pos' (fun ω _ ↦ weightedFKWeight_nonneg ends hq.le hp ω)
    ⟨ω₀, Finset.mem_univ _, mul_pos (Finset.prod_pos fun e _ ↦ ?_) (pow_pos hq _)⟩
  by_cases hpe : 0 < p e
  · simp [ω₀, hpe]
  · simp [ω₀, le_antisymm (not_lt.mp hpe) (hp e).1]

/-- Edge-weighted Fortuin–Kasteleyn probability measure $\phi_{G, q, p}$ on `E → Bool`, defined
via `latticeGibbsMeasure` of `weightedFKWeight`. -/
noncomputable def weightedFKMeasure (ends : E → Sym2 V) (q : ℝ) (p : E → ℝ) : Measure (E → Bool) :=
  latticeGibbsMeasure (weightedFKWeight ends q p)

/-- Definitional unfolding of `weightedFKMeasure`. -/
theorem weightedFKMeasure_def (ends : E → Sym2 V) (q : ℝ) (p : E → ℝ) :
    weightedFKMeasure ends q p = latticeGibbsMeasure (weightedFKWeight ends q p) := rfl

/-- When $q > 0$ and $p_e \in [0, 1]$ for all $e$, `weightedFKMeasure` is a probability measure. -/
theorem isProbabilityMeasure_weightedFKMeasure (ends : E → Sym2 V) {q : ℝ} {p : E → ℝ}
    (hq : 0 < q) (hp : ∀ e, p e ∈ Set.Icc 0 1) :
    IsProbabilityMeasure (weightedFKMeasure ends q p) :=
  isProbabilityMeasure_latticeGibbsMeasure (weightedFKWeight_nonneg ends hq.le hp)
    (weightedFKPartition_pos ends hq hp)

/-- Real-valued probability of an event under `weightedFKMeasure`. -/
theorem weightedFKMeasure_real_apply (ends : E → Sym2 V) {q : ℝ} {p : E → ℝ} (hq : 0 ≤ q)
    (hp : ∀ e, p e ∈ Set.Icc 0 1) (s : Set (E → Bool)) :
    (weightedFKMeasure ends q p).real s =
      (∑ ω, s.indicator (weightedFKWeight ends q p) ω) / weightedFKPartition ends q p := by
  rw [weightedFKMeasure_def, latticeGibbsMeasure_real_apply (weightedFKWeight_nonneg ends hq hp),
    weightedFKPartition_def]

/-- Bochner expectation under `weightedFKMeasure`. -/
theorem integral_weightedFKMeasure (ends : E → Sym2 V) {q : ℝ} {p : E → ℝ} (hq : 0 ≤ q)
    (hp : ∀ e, p e ∈ Set.Icc 0 1) (f : (E → Bool) → ℝ) :
    ∫ ω, f ω ∂weightedFKMeasure ends q p =
      (∑ ω, weightedFKWeight ends q p ω * f ω) / weightedFKPartition ends q p := by
  rw [weightedFKMeasure_def, integral_latticeGibbsMeasure (weightedFKWeight_nonneg ends hq hp),
    weightedFKPartition_def]

/-- **Holley stochastic comparison** for edge-weighted FK measures: increasing $p$ or decreasing
$q$ (with $1 \le q_1$, $0 < q_2 \le q_1$, $0 \le p_1 \le p_2 \le 1$) increases expectations of
monotone observables. -/
theorem holley_integral_weightedFKMeasure [Finite V] (ends : E → Sym2 V)
    {q₁ q₂ : ℝ} {p₁ p₂ : E → ℝ} (hq₁ : 1 ≤ q₁) (hq₂ : 0 < q₂) (hq : q₂ ≤ q₁)
    (hp₁ : ∀ e, p₁ e ∈ Set.Icc 0 1) (hp₂ : ∀ e, p₂ e ∈ Set.Icc 0 1) (hp : ∀ e, p₁ e ≤ p₂ e)
    {f : (E → Bool) → ℝ} (hf : Monotone f) :
    ∫ ω, f ω ∂weightedFKMeasure ends q₁ p₁ ≤ ∫ ω, f ω ∂weightedFKMeasure ends q₂ p₂ :=
  holley_integral_latticeGibbsMeasure
    (holleyDominates_weightedFKWeight ends hq₁ hq₂.le hq hp₁ hp₂ hp)
    (weightedFKPartition_pos ends (zero_lt_one.trans_le hq₁) hp₁)
    (weightedFKPartition_pos ends hq₂ hp₂) hf

/-- **FKG expectation inequality** for edge-weighted FK measures ($q \ge 1$). -/
theorem fkg_integral_weightedFKMeasure [Finite V] (ends : E → Sym2 V) {q : ℝ} {p : E → ℝ}
    (hq : 1 ≤ q) (hp : ∀ e, p e ∈ Set.Icc 0 1) {f g : (E → Bool) → ℝ} (hf : Monotone f)
    (hg : Monotone g) :
    (∫ ω, f ω ∂weightedFKMeasure ends q p) * (∫ ω, g ω ∂weightedFKMeasure ends q p) ≤
      ∫ ω, f ω * g ω ∂weightedFKMeasure ends q p :=
  fkg_integral_latticeGibbsMeasure (isLogSupermodular_weightedFKWeight ends hq hp)
    (weightedFKPartition_pos ends (zero_lt_one.trans_le hq) hp) hf hg

/-- **FKG positive correlation for increasing events** under `weightedFKMeasure` ($q \ge 1$). -/
theorem fkg_weightedFKMeasure_real_inter_isUpperSet [Finite V] (ends : E → Sym2 V)
    {q : ℝ} {p : E → ℝ} (hq : 1 ≤ q) (hp : ∀ e, p e ∈ Set.Icc 0 1)
    {U W : Set (E → Bool)} (hU : IsUpperSet U) (hW : IsUpperSet W) :
    (weightedFKMeasure ends q p).real U * (weightedFKMeasure ends q p).real W ≤
      (weightedFKMeasure ends q p).real (U ∩ W) :=
  fkg_latticeGibbsMeasure_real_inter_isUpperSet (isLogSupermodular_weightedFKWeight ends hq hp)
    (weightedFKPartition_pos ends (zero_lt_one.trans_le hq) hp) hU hW

end WeightedFKMeasure

/-! ### Monotone conditioning, edge deletion, and vertex contraction -/

section ConditioningDeleteContract

private lemma cond_real_apply_pi_bool {E : Type*} [Finite E] {μ : Measure (E → Bool)}
    (B A : Set (E → Bool)) :
    (μ[|B]).real A = μ.real (B ∩ A) / μ.real B := by
  have hmB : MeasurableSet B := (measurableSpace_pi_bool_eq_top (ι := E)).symm ▸ trivial
  rw [measureReal_def, cond_apply hmB, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ← measureReal_def, ← measureReal_def, div_eq_inv_mul]

private lemma measure_eq_of_singleton_finite {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ ν : Measure α} (h : ∀ x : α, μ {x} = ν {x}) : μ = ν := by
  classical
  let _ : Fintype α := Fintype.ofFinite α; ext s _
  have hsum (ρ : Measure α) : ρ s = ∑ x ∈ s.toFinset, ρ {x} := by
    conv_lhs => rw [show s = ⋃ x ∈ s.toFinset, ({x} : Set α) by ext x; simp]
    exact measure_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
      (fun x _ ↦ measurableSet_singleton x)
  rw [hsum μ, hsum ν]; exact Finset.sum_congr rfl fun x _ ↦ h x

variable {V E : Type*} [Fintype E] [DecidableEq E]

private lemma weightedFKMeasure_real_pos_of_witness (ends : E → Sym2 V) {q : ℝ} {p : E → ℝ}
    (hq : 0 < q) (hp : ∀ e, p e ∈ Set.Icc 0 1) {B : Set (E → Bool)} {ω₀ : E → Bool}
    (hω₀B : ω₀ ∈ B) (hω₀pos : ∀ e, 0 < if ω₀ e then p e else 1 - p e) :
    0 < (weightedFKMeasure ends q p).real B := by
  rw [weightedFKMeasure_real_apply ends hq.le hp]
  refine div_pos (Finset.sum_pos' (fun ω _ ↦ Set.indicator_nonneg
      (fun _ _ ↦ weightedFKWeight_nonneg ends hq.le hp _) _)
    ⟨ω₀, Finset.mem_univ _, by
      rw [Set.indicator_of_mem hω₀B, weightedFKWeight_def]
      exact mul_pos (Finset.prod_pos fun e _ ↦ hω₀pos e) (pow_pos hq _)⟩)
    (weightedFKPartition_pos ends hq hp)

/-- Conditioning an edge-weighted FK measure ($q \ge 1$) on all edges in `S` being open increases
the probability of every increasing event `A`. -/
theorem weightedFKMeasure_real_cond_allOpen_ge [Finite V] (ends : E → Sym2 V) {q : ℝ} {p : E → ℝ}
    (hq : 1 ≤ q) (hp : ∀ e, p e ∈ Set.Icc 0 1) (S : Finset E) (hpS : ∀ e ∈ S, 0 < p e)
    {A : Set (E → Bool)} (hA : IsUpperSet A) :
    (weightedFKMeasure ends q p).real A ≤
      ((weightedFKMeasure ends q p)[|{ω | ∀ e ∈ S, ω e = true}]).real A := by
  classical
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  let _ : IsProbabilityMeasure (weightedFKMeasure ends q p) :=
    isProbabilityMeasure_weightedFKMeasure ends hq_pos hp
  set B : Set (E → Bool) := {ω | ∀ e ∈ S, ω e = true}
  have hB_up : IsUpperSet B := fun _ _ hle hω₁ e he ↦ Bool.le_iff_imp.mp (hle e) (hω₁ e he)
  have hB_pos : 0 < (weightedFKMeasure ends q p).real B :=
    weightedFKMeasure_real_pos_of_witness ends hq_pos hp (ω₀ := fun e ↦ decide (e ∈ S ∨ 0 < p e))
      (fun e he ↦ by simp [he]) fun e ↦ by
        by_cases he : e ∈ S ∨ 0 < p e
        · rcases he with heS | hpe <;> [simp [heS, hpS e heS]; simp [hpe]]
        · push Not at he; simp [he.1, le_antisymm he.2 (hp e).1]
  rw [cond_real_apply_pi_bool, le_div_iff₀ hB_pos, Set.inter_comm]
  exact fkg_weightedFKMeasure_real_inter_isUpperSet ends hq hp hA hB_up

/-- Conditioning an edge-weighted FK measure ($q \ge 1$) on all edges in `S` being closed decreases
the probability of every increasing event `A`. -/
theorem weightedFKMeasure_real_cond_allClosed_le [Finite V] (ends : E → Sym2 V) {q : ℝ} {p : E → ℝ}
    (hq : 1 ≤ q) (hp : ∀ e, p e ∈ Set.Icc 0 1) (S : Finset E) (hpS : ∀ e ∈ S, p e < 1)
    {A : Set (E → Bool)} (hA : IsUpperSet A) :
    ((weightedFKMeasure ends q p)[|{ω | ∀ e ∈ S, ω e = false}]).real A ≤
      (weightedFKMeasure ends q p).real A := by
  classical
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  let _ : IsProbabilityMeasure (weightedFKMeasure ends q p) :=
    isProbabilityMeasure_weightedFKMeasure ends hq_pos hp
  set B : Set (E → Bool) := {ω | ∀ e ∈ S, ω e = false}
  have hBc_up : IsUpperSet Bᶜ := fun ω₁ ω₂ hle hω₁ hω₂ ↦ hω₁ fun e he ↦ by
    cases h1 : ω₁ e
    · rfl
    · cases (Bool.le_iff_imp.mp (hle e) h1).symm.trans (hω₂ e he)
  have hB_pos : 0 < (weightedFKMeasure ends q p).real B :=
    weightedFKMeasure_real_pos_of_witness ends hq_pos hp (ω₀ := fun e ↦ decide (e ∉ S ∧ 0 < p e))
      (fun e he ↦ by simp [he]) fun e ↦ by
        by_cases he : e ∉ S ∧ 0 < p e
        · simp [he.1, he.2]
        · by_cases heS : e ∈ S
          · simp [heS, sub_pos.mpr (hpS e heS)]
          · simp [heS, le_antisymm (not_lt.mp fun h ↦ he ⟨heS, h⟩) (hp e).1]
  have hmB : MeasurableSet B := (measurableSpace_pi_bool_eq_top (ι := E)).symm ▸ trivial
  have hmA : MeasurableSet A := (measurableSpace_pi_bool_eq_top (ι := E)).symm ▸ trivial
  have hfkg := fkg_weightedFKMeasure_real_inter_isUpperSet ends hq hp hA hBc_up
  rw [probReal_compl_eq_one_sub hmB] at hfkg
  have hsplit : (weightedFKMeasure ends q p).real (A ∩ B) +
      (weightedFKMeasure ends q p).real (A ∩ Bᶜ) = (weightedFKMeasure ends q p).real A := by
    rw [← measureReal_union (Set.disjoint_of_subset_right Set.inter_subset_right
        (Set.disjoint_of_subset_left Set.inter_subset_right disjoint_compl_right))
        (hmA.inter hmB.compl),
      ← Set.inter_union_distrib_left, Set.union_compl_self, Set.inter_univ]
  rw [cond_real_apply_pi_bool, div_le_iff₀ hB_pos, Set.inter_comm]; linarith

private lemma weightedFKMeasure_map_cond_const {V' : Type*} {S : Finset E}
    (ends : E → Sym2 V) (ends' : {e : E // e ∉ S} → Sym2 V') (b : Bool)
    {q : ℝ} {p : E → ℝ} (hq : 0 < q) (hp : ∀ e, p e ∈ Set.Icc 0 1)
    (hpb : ∀ e ∈ S, 0 < if b then p e else 1 - p e)
    (hcard : ∀ η : {e : E // e ∉ S} → Bool,
      multiComponentCount ends (fun e ↦ if h : e ∈ S then b else η ⟨e, h⟩) =
        multiComponentCount ends' η) :
    Measure.map (fun (ω : E → Bool) (e : {e : E // e ∉ S}) ↦ ω e.1)
        ((weightedFKMeasure ends q p)[|{ω | ∀ e ∈ S, ω e = b}]) =
      weightedFKMeasure ends' q (fun e ↦ p e.1) := by
  let B : Set (E → Bool) := {ω | ∀ e ∈ S, ω e = b}
  let res : (E → Bool) → ({e : E // e ∉ S} → Bool) := fun ω e ↦ ω e.1
  let extB : ({e : E // e ∉ S} → Bool) → (E → Bool) := fun η e ↦ if h : e ∈ S then b else η ⟨e, h⟩
  let c : ℝ := ∏ e ∈ S, if b then p e else 1 - p e
  have hc : 0 < c := Finset.prod_pos hpb
  have hext_mem : ∀ η, extB η ∈ B := fun η e he ↦ by simp [extB, he]
  have hext_res : ∀ η (e : {e : E // e ∉ S}), extB η e.1 = η e := fun η e ↦ by simp [extB, e.2]
  have hext_uniq : ∀ ω ∈ B, extB (res ω) = ω := fun ω hω ↦ funext fun e ↦ by
    by_cases h : e ∈ S <;> [simp [extB, h, hω e h]; simp [extB, res, h]]
  have hwt (η : {e : E // e ∉ S} → Bool) :
      weightedFKWeight ends q p (extB η) = c * weightedFKWeight ends' q (fun e ↦ p e.1) η := by
    rw [weightedFKWeight_def, weightedFKWeight_def, ← Finset.prod_filter_mul_prod_filter_not
      Finset.univ (· ∈ S), Finset.filter_mem_eq_inter, Finset.univ_inter, mul_assoc, hcard η]
    congr 1
    · exact Finset.prod_congr rfl fun e he ↦ by simp [extB, he]
    · congr 1
      exact Finset.prod_bij (fun e he ↦ ⟨e, (Finset.mem_filter.mp he).2⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun e _ ↦ ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩, rfl⟩)
        (fun e he ↦ by simp [extB, (Finset.mem_filter.mp he).2])
  let μ := weightedFKMeasure ends q p; let μ' := weightedFKMeasure ends' q (fun e ↦ p e.1)
  have hres_meas : Measurable res := measurable_of_finite res
  have hp' : ∀ e : {e : E // e ∉ S}, p e.1 ∈ Set.Icc 0 1 := fun e ↦ hp e.1
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_weightedFKMeasure ends hq hp
  let _ : IsProbabilityMeasure μ' := isProbabilityMeasure_weightedFKMeasure ends' hq hp'
  have hZ_pos := weightedFKPartition_pos ends hq hp
  have hZ'_pos := weightedFKPartition_pos ends' hq hp'
  have hsumB : (∑ ω, B.indicator (weightedFKWeight ends q p) ω) =
      c * weightedFKPartition ends' q (fun e ↦ p e.1) := by
    classical
    rw [weightedFKPartition_def, Finset.mul_sum,
      show (∑ ω, B.indicator (weightedFKWeight ends q p) ω) =
        ∑ ω ∈ Finset.univ.filter (· ∈ B), weightedFKWeight ends q p ω by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun ω _ ↦ by by_cases h : ω ∈ B <;> simp [h]]
    exact (Finset.sum_bij (fun η _ ↦ extB η)
      (fun η _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hext_mem η⟩)
      (fun η₁ _ η₂ _ h ↦ funext fun e ↦ by rw [← hext_res η₁ e, ← hext_res η₂ e, h])
      (fun ω hω ↦ ⟨res ω, Finset.mem_univ _, hext_uniq ω (Finset.mem_filter.mp hω).2⟩)
      (fun η _ ↦ (hwt η).symm)).symm
  refine measure_eq_of_singleton_finite fun η ↦ ?_
  have hpre : B ∩ res ⁻¹' {η} = {extB η} := by
    ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun ⟨hωB, hres⟩ ↦ by rw [← hext_uniq ω hωB, hres],
      fun h ↦ h ▸ ⟨hext_mem η, funext (hext_res η)⟩⟩
  have hreal_eq : (Measure.map res (μ[|B])).real {η} = μ'.real {η} := by
    rw [measureReal_def, Measure.map_apply hres_meas (measurableSet_singleton η),
      ← measureReal_def, cond_real_apply_pi_bool, hpre, weightedFKMeasure_real_apply ends hq.le hp,
      weightedFKMeasure_real_apply ends hq.le hp, weightedFKMeasure_real_apply ends' hq.le hp',
      hsumB]
    simp only [Set.indicator_apply, Set.mem_singleton_iff, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, hwt η]
    field_simp [hc.ne', hZ_pos.ne', hZ'_pos.ne']
  have h1 : Measure.map res (μ[|B]) {η} ≠ ⊤ := by
    rw [Measure.map_apply hres_meas (measurableSet_singleton η)]; exact measure_ne_top _ _
  rw [← ENNReal.ofReal_toReal h1, ← ENNReal.ofReal_toReal (measure_ne_top μ' {η}),
    ← measureReal_def, ← measureReal_def, hreal_eq]

/-- **Deletion identity**: conditioning an edge-weighted FK measure on all edges in `S` being
closed (with `p e < 1` on `S`) pushes forward under restriction to `{e // e ∉ S}` to the
edge-weighted FK measure on the edge-deleted multigraph. -/
theorem weightedFKMeasure_cond_allClosed_eq_delete (ends : E → Sym2 V) {q : ℝ} {p : E → ℝ}
    (hq : 0 < q) (hp : ∀ e, p e ∈ Set.Icc 0 1) (S : Finset E) (hpS : ∀ e ∈ S, p e < 1) :
    Measure.map (fun (ω : E → Bool) (e : {e : E // e ∉ S}) ↦ ω e.1)
        ((weightedFKMeasure ends q p)[|{ω | ∀ e ∈ S, ω e = false}]) =
      weightedFKMeasure (fun e : {e : E // e ∉ S} ↦ ends e.1) q (fun e ↦ p e.1) := by
  refine weightedFKMeasure_map_cond_const ends (fun e : {e : E // e ∉ S} ↦ ends e.1) false hq hp
    (fun e he ↦ by simpa using sub_pos.mpr (hpS e he)) fun η ↦ ?_
  rw [multiComponentCount_def, multiComponentCount_def]
  congr 2; ext u v; simp only [multiOpenGraph_adj]
  refine ⟨fun ⟨hne, e, he, hω⟩ ↦ ?_, fun ⟨hne, ⟨e, hS⟩, he, hω⟩ ↦
    ⟨hne, e, he, by simpa [hS] using hω⟩⟩
  by_cases hS : e ∈ S
  · simp [hS] at hω
  · exact ⟨hne, ⟨e, hS⟩, he, by simpa [hS] using hω⟩

/-- **Contraction identity**: conditioning an edge-weighted FK measure on all edges in `S` being
open (with `0 < p e` on `S`) pushes forward under restriction to `{e // e ∉ S}` to the
edge-weighted FK measure on the vertex-contracted multigraph whose vertex set is
`(multiOpenGraph ends (fun e ↦ decide (e ∈ S))).ConnectedComponent`. -/
theorem weightedFKMeasure_cond_allOpen_eq_contract (ends : E → Sym2 V) {q : ℝ} {p : E → ℝ}
    (hq : 0 < q) (hp : ∀ e, p e ∈ Set.Icc 0 1) (S : Finset E) (hpS : ∀ e ∈ S, 0 < p e) :
    Measure.map (fun (ω : E → Bool) (e : {e : E // e ∉ S}) ↦ ω e.1)
        ((weightedFKMeasure ends q p)[|{ω | ∀ e ∈ S, ω e = true}]) =
      weightedFKMeasure (fun e : {e : E // e ∉ S} ↦ Sym2.map
        (multiOpenGraph ends (fun e' ↦ decide (e' ∈ S))).connectedComponentMk (ends e.1))
        q (fun e ↦ p e.1) := by
  let H_S := multiOpenGraph ends (fun e' ↦ decide (e' ∈ S))
  let q_S : V → H_S.ConnectedComponent := H_S.connectedComponentMk
  let endsC : {e : E // e ∉ S} → Sym2 H_S.ConnectedComponent := fun e ↦ Sym2.map q_S (ends e.1)
  refine weightedFKMeasure_map_cond_const ends endsC true hq hp (fun e he ↦ by simpa using hpS e he)
    fun η ↦ ?_
  let extO : E → Bool := fun e ↦ if h : e ∈ S then true else η ⟨e, h⟩
  let G_full := multiOpenGraph ends extO; let G_con := multiOpenGraph endsC η
  have hHS_le : H_S ≤ G_full := multiOpenGraph_mono ends fun e ↦ by
    by_cases hS : e ∈ S <;> simp [extO, hS]
  have hfwd : ∀ {u v : V}, G_full.Reachable u v → G_con.Reachable (q_S u) (q_S v) := by
    intro u v hreach; rw [reachable_iff_reflTransGen] at hreach
    induction hreach with
    | refl => exact Reachable.refl _
    | @tail a b _ hadj ih =>
      refine ih.trans ?_; rcases hadj with ⟨hne, e, he, hω⟩
      by_cases hS : e ∈ S
      · rw [show q_S a = q_S b from
          ConnectedComponent.sound (show H_S.Adj a b from ⟨hne, e, he, by simp [hS]⟩).reachable]
      · by_cases hqeq : q_S a = q_S b
        · rw [hqeq]
        · exact (show G_con.Adj (q_S a) (q_S b) from ⟨hqeq, ⟨e, hS⟩, by simp [endsC, he],
            by simpa [extO, hS] using hω⟩).reachable
  let ψ₀ : H_S.ConnectedComponent → G_full.ConnectedComponent :=
    ConnectedComponent.map (Hom.ofLE hHS_le)
  have hbwd : ∀ {c₁ c₂ : H_S.ConnectedComponent}, G_con.Reachable c₁ c₂ → ψ₀ c₁ = ψ₀ c₂ := by
    intro c₁ c₂ hreach; rw [reachable_iff_reflTransGen] at hreach
    induction hreach with
    | refl => rfl
    | @tail a b _ hadj ih =>
      refine ih.trans ?_; rcases hadj with ⟨hne, ⟨e, hS⟩, he, hω⟩
      obtain ⟨u, v, huv⟩ : ∃ u v, ends e = s(u, v) := Sym2.ind (fun u v ↦ ⟨u, v, rfl⟩) (ends e)
      have he' : s(q_S u, q_S v) = s(a, b) := by rw [← he]; simp only [endsC, huv]; rfl
      rw [Sym2.eq_iff] at he'
      have huv_ne : u ≠ v := by
        rintro rfl; rcases he' with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hne (h1.symm.trans h2)
        · exact hne (h2.symm.trans h1)
      have hψuv : ψ₀ (q_S u) = ψ₀ (q_S v) := ConnectedComponent.sound
        (show G_full.Adj u v from ⟨huv_ne, e, huv, by simpa [extO, hS] using hω⟩).reachable
      rcases he' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [rw [← h1, ← h2, hψuv]; rw [← h1, ← h2, hψuv.symm]]
  exact Nat.card_congr
    { toFun := Quot.lift (fun v ↦ G_con.connectedComponentMk (q_S v))
        (fun _ _ hr ↦ ConnectedComponent.sound (hfwd hr))
      invFun := Quot.lift ψ₀ (fun _ _ hr ↦ hbwd hr)
      left_inv := fun c ↦ c.ind fun _ ↦ rfl
      right_inv := fun d ↦ d.ind fun c ↦ c.ind fun _ ↦ rfl }

end ConditioningDeleteContract

/-! ### Edwards–Sokal multi-spin correlation identity -/

section EdwardsSokal

variable {V E : Type*}

/-- FK–Ising edge probability $p_e = 1 - e^{-2 J_e}$ associated with $J : E \to \mathbb{R}$. -/
noncomputable def fkIsingEdgeProb (J : E → ℝ) (e : E) : ℝ := 1 - Real.exp (-2 * J e)

/-- Definitional unfolding of `fkIsingEdgeProb`. -/
theorem fkIsingEdgeProb_def (J : E → ℝ) (e : E) :
    fkIsingEdgeProb J e = 1 - Real.exp (-2 * J e) := rfl

/-- For ferromagnetic coupling $J_e \ge 0$, $p_e = 1 - e^{-2 J_e} \in [0, 1]$. -/
theorem fkIsingEdgeProb_mem_Icc {J : E → ℝ} {e : E} (hJ : 0 ≤ J e) :
    fkIsingEdgeProb J e ∈ Set.Icc 0 1 :=
  ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)), sub_le_self _ (Real.exp_pos _).le⟩

/-- For strictly ferromagnetic coupling $J_e > 0$, $p_e = 1 - e^{-2 J_e} \in (0, 1)$. -/
theorem fkIsingEdgeProb_mem_Ioo {J : E → ℝ} {e : E} (hJ : 0 < J e) :
    fkIsingEdgeProb J e ∈ Set.Ioo 0 1 :=
  ⟨sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)), sub_lt_self _ (Real.exp_pos _)⟩

/-- The even-component event $\mathcal{F}_A$: bond configurations $\omega : E \to \mathrm{Bool}$
such that every connected component of `multiOpenGraph ends ω` intersects $A$ evenly. -/
def fkEvenComponentEvent (ends : E → Sym2 V) (A : Finset V) : Set (E → Bool) :=
  {ω | ∀ c : (multiOpenGraph ends ω).ConnectedComponent, Even ((A : Set V) ∩ c.supp).ncard}

/-- Definitional unfolding of `fkEvenComponentEvent`. -/
theorem fkEvenComponentEvent_def (ends : E → Sym2 V) (A : Finset V) :
    fkEvenComponentEvent ends A =
      {ω | ∀ c : (multiOpenGraph ends ω).ConnectedComponent,
        Even ((A : Set V) ∩ c.supp).ncard} := rfl

@[simp, grind =] theorem mem_fkEvenComponentEvent (ends : E → Sym2 V) (A : Finset V)
    (ω : E → Bool) :
    ω ∈ fkEvenComponentEvent ends A ↔
      ∀ c : (multiOpenGraph ends ω).ConnectedComponent, Even ((A : Set V) ∩ c.supp).ncard :=
  Iff.rfl

@[simp, grind =] theorem fkEvenComponentEvent_empty (ends : E → Sym2 V) :
    fkEvenComponentEvent ends (∅ : Finset V) = Set.univ := by ext ω; simp

@[simp, grind =] theorem fkEvenComponentEvent_singleton (ends : E → Sym2 V) (x : V) :
    fkEvenComponentEvent ends ({x} : Finset V) = ∅ := by
  ext ω; simp only [mem_fkEvenComponentEvent, Set.mem_empty_iff_false, iff_false, not_forall]
  refine ⟨(multiOpenGraph ends ω).connectedComponentMk x, ?_⟩
  rw [Finset.coe_singleton, Set.singleton_inter_of_mem rfl, Set.ncard_singleton]; decide

/-- For distinct vertices $x \ne y$, $\mathcal{F}_{\{x, y\}}$ equals $\{x \leftrightarrow y\}$. -/
theorem fkEvenComponentEvent_pair_eq [DecidableEq V] (ends : E → Sym2 V) {x y : V} (hxy : x ≠ y) :
    fkEvenComponentEvent ends {x, y} = {ω | (multiOpenGraph ends ω).Reachable x y} := by
  ext ω; simp only [mem_fkEvenComponentEvent, Set.mem_ofPred_eq, Finset.coe_pair]
  set H := multiOpenGraph ends ω
  constructor
  · intro h; by_contra hnr
    have hspec := h (H.connectedComponentMk x)
    have hinter : ({x, y} : Set V) ∩ (H.connectedComponentMk x).supp = {x} := by
      ext v; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
        ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
      refine ⟨fun h1 ↦ ?_, by rintro rfl; exact ⟨Or.inl rfl, Reachable.refl _⟩⟩
      rcases h1 with ⟨rfl | rfl, hv⟩ <;> [rfl; exact (hnr hv.symm).elim]
    rw [hinter, Set.ncard_singleton] at hspec; exact (by decide : ¬Even 1) hspec
  · intro hxy_r c
    have hmk : H.connectedComponentMk x = H.connectedComponentMk y := ConnectedComponent.sound hxy_r
    by_cases hc : H.connectedComponentMk x = c
    · rw [show ({x, y} : Set V) ∩ c.supp = {x, y} by
        ext v; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
          ConnectedComponent.mem_supp_iff]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by rcases h with rfl | rfl <;> simp [← hmk, hc]⟩⟩,
        Set.ncard_pair hxy]; exact even_two
    · rw [show ({x, y} : Set V) ∩ c.supp = ∅ by
        ext v; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
          ConnectedComponent.mem_supp_iff, Set.mem_empty_iff_false, iff_false, not_and]
        rintro (rfl | rfl) hv <;> [exact hc hv; exact hc (hmk.trans hv)],
        Set.ncard_empty]; exact Even.zero

/-- Pairwise Ising spin product $\sigma_u \sigma_v \in \{-1, +1\}$ on $s(u, v)$. -/
def fkEdgeSpinProd (σ : V → Bool) (e : Sym2 V) : ℝ :=
  Sym2.lift ⟨fun u v ↦ isingSpin (σ u) * isingSpin (σ v), fun _ _ ↦ mul_comm _ _⟩ e

/-- Definitional unfolding of `fkEdgeSpinProd`. -/
theorem fkEdgeSpinProd_def (σ : V → Bool) (e : Sym2 V) :
    fkEdgeSpinProd σ e =
      Sym2.lift ⟨fun u v ↦ isingSpin (σ u) * isingSpin (σ v), fun _ _ ↦ mul_comm _ _⟩ e := rfl

@[simp, grind =] theorem fkEdgeSpinProd_mk (σ : V → Bool) (u v : V) :
    fkEdgeSpinProd σ s(u, v) = isingSpin (σ u) * isingSpin (σ v) := rfl

/-- Multigraph zero-field Ising Boltzmann weight
$w_{G, J}(\sigma) = \exp\bigl(\sum_{e \in E} J_e \sigma_{u_e} \sigma_{v_e}\bigr)$. -/
noncomputable def fkMultiBoltzmannWeight [Fintype E] (ends : E → Sym2 V) (J : E → ℝ)
    (σ : V → Bool) : ℝ := Real.exp (∑ e : E, J e * fkEdgeSpinProd σ (ends e))

/-- Definitional unfolding of `fkMultiBoltzmannWeight`. -/
theorem fkMultiBoltzmannWeight_def [Fintype E] (ends : E → Sym2 V) (J : E → ℝ) (σ : V → Bool) :
    fkMultiBoltzmannWeight ends J σ = Real.exp (∑ e : E, J e * fkEdgeSpinProd σ (ends e)) := rfl

/-- Every multigraph Ising Boltzmann weight is strictly positive. -/
theorem fkMultiBoltzmannWeight_pos [Fintype E] (ends : E → Sym2 V) (J : E → ℝ) (σ : V → Bool) :
    0 < fkMultiBoltzmannWeight ends J σ := Real.exp_pos _

/-- Multigraph zero-field Ising expectation
$\langle f \rangle_{G, J} = \bigl(\sum_\sigma w_{G, J}(\sigma) f(\sigma)\bigr) /
\bigl(\sum_\sigma w_{G, J}(\sigma)\bigr)$. -/
noncomputable def fkMultiIsingExpect [Fintype V] [DecidableEq V] [Fintype E] (ends : E → Sym2 V)
    (J : E → ℝ) (f : (V → Bool) → ℝ) : ℝ :=
  (∑ σ : V → Bool, fkMultiBoltzmannWeight ends J σ * f σ) /
    ∑ σ : V → Bool, fkMultiBoltzmannWeight ends J σ

/-- Definitional unfolding of `fkMultiIsingExpect`. -/
theorem fkMultiIsingExpect_def [Fintype V] [DecidableEq V] [Fintype E] (ends : E → Sym2 V)
    (J : E → ℝ) (f : (V → Bool) → ℝ) :
    fkMultiIsingExpect ends J f =
      (∑ σ : V → Bool, fkMultiBoltzmannWeight ends J σ * f σ) /
        ∑ σ : V → Bool, fkMultiBoltzmannWeight ends J σ := rfl

private lemma edge_boltzmann_expand (σ : V → Bool) (e : Sym2 V) (j : ℝ) :
    Real.exp (j * (fkEdgeSpinProd σ e - 1)) =
      ∑ b : Bool, if b then (if fkEdgeSpinProd σ e = 1 then 1 - Real.exp (-2 * j) else 0)
        else Real.exp (-2 * j) := by
  induction e using Sym2.ind with
  | _ u v =>
    simp only [fkEdgeSpinProd_mk, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    rcases Bool.eq_false_or_eq_true (σ u) with h1 | h1 <;>
      rcases Bool.eq_false_or_eq_true (σ v) with h2 | h2 <;>
        simp [h1, h2] <;> norm_num <;> ring_nf

private lemma sum_isingSpinProd_compatible [Fintype V] [DecidableEq V] (ends : E → Sym2 V)
    (A : Finset V) (ω : E → Bool) :
    (∑ σ : V → Bool, ({σ : V → Bool |
        ∀ e : E, ω e = true → fkEdgeSpinProd σ (ends e) = 1}).indicator (isingSpinProd A) σ) =
      (fkEvenComponentEvent ends A).indicator (fun ω ↦ (2 : ℝ) ^ multiComponentCount ends ω) ω := by
  classical
  set H := multiOpenGraph ends ω
  let P (σ : V → Bool) : Prop := ∀ e : E, ω e = true → fkEdgeSpinProd σ (ends e) = 1
  have hconst : ∀ {σ}, P σ → ∀ {u v}, H.Reachable u v → σ u = σ v := by
    intro σ hσ u v hreach; rw [reachable_iff_reflTransGen] at hreach
    induction hreach with
    | refl => rfl
    | @tail a b _ hadj ih =>
      rcases hadj with ⟨_, e, he, hω⟩
      have h1 := hσ e hω; rw [he, fkEdgeSpinProd_mk] at h1
      exact ih.trans (by
        rcases Bool.eq_false_or_eq_true (σ a) with ha | ha <;>
          rcases Bool.eq_false_or_eq_true (σ b) with hb | hb <;>
            simp [ha, hb] at h1 ⊢ <;> norm_num at h1)
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite H.ConnectedComponent
  let φ : {σ : V → Bool // P σ} ≃ (H.ConnectedComponent → Bool) :=
    { toFun := fun ⟨σ, hσ⟩ ↦ Quot.lift σ fun _ _ hr ↦ hconst hσ hr
      invFun := fun f ↦ ⟨fun v ↦ f (H.connectedComponentMk v), fun e hω ↦ by
        obtain ⟨u, v, huv⟩ : ∃ u v, ends e = s(u, v) := Sym2.ind (fun u v ↦ ⟨u, v, rfl⟩) (ends e)
        rw [huv, fkEdgeSpinProd_mk]
        by_cases hne : u = v
        · subst hne; rw [← sq]; exact isingSpin_sq _
        · rw [ConnectedComponent.sound (show H.Adj u v from ⟨hne, e, huv, hω⟩).reachable, ← sq]
          exact isingSpin_sq _⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun f ↦ funext fun c ↦ c.ind fun _ ↦ rfl }
  have hsum_eq : (∑ σ : V → Bool, ({σ | P σ}).indicator (isingSpinProd A) σ) =
      ∑ f : H.ConnectedComponent → Bool,
        isingSpinProd A (fun v ↦ f (H.connectedComponentMk v)) := by
    rw [show (∑ σ : V → Bool, ({σ | P σ}).indicator (isingSpinProd A) σ) =
        ∑ σ ∈ Finset.univ.filter P, isingSpinProd A σ by
      rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun σ _ ↦ by
        simp only [Set.indicator_apply, Set.mem_ofPred_eq]; split_ifs <;> rfl]
    exact Finset.sum_bij (fun σ hσ ↦ φ ⟨σ, (Finset.mem_filter.mp hσ).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val (φ.injective h))
      (fun f _ ↦ ⟨(φ.symm f).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (φ.symm f).2⟩,
        φ.apply_symm_apply f⟩) (fun _ _ ↦ rfl)
  have hprod_split (f : H.ConnectedComponent → Bool) :
      isingSpinProd A (fun v ↦ f (H.connectedComponentMk v)) =
        ∏ c : H.ConnectedComponent,
          isingSpin (f c) ^ (A.filter fun v ↦ H.connectedComponentMk v = c).card := by
    rw [isingSpinProd_def, ← Finset.prod_fiberwise_of_maps_to (g := H.connectedComponentMk)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun c _ ↦ ?_
    rw [← Finset.prod_const]
    exact Finset.prod_congr rfl fun v hv ↦ by rw [(Finset.mem_filter.mp hv).2]
  have hncard (c : H.ConnectedComponent) :
      ((A : Set V) ∩ c.supp).ncard = (A.filter fun v ↦ H.connectedComponentMk v = c).card := by
    rw [show ((A : Set V) ∩ c.supp) = ((A.filter fun v ↦ H.connectedComponentMk v = c) : Set V) by
      ext v; simp only [Set.mem_inter_iff, Finset.mem_coe, ConnectedComponent.mem_supp_iff,
        Finset.mem_filter], Set.ncard_coe_finset]
  rw [hsum_eq]; simp_rw [hprod_split]
  rw [← Fintype.prod_sum (fun (c : H.ConnectedComponent) (b : Bool) ↦
    isingSpin b ^ (A.filter fun v ↦ H.connectedComponentMk v = c).card)]
  by_cases hω : ω ∈ fkEvenComponentEvent ends A
  · rw [Set.indicator_of_mem hω, multiComponentCount_def]
    change (∏ c : H.ConnectedComponent, _) = (2 : ℝ) ^ Nat.card H.ConnectedComponent
    rw [Nat.card_eq_fintype_card]
    have hfac (c : H.ConnectedComponent) :
        (∑ b : Bool, isingSpin b ^ (A.filter fun v ↦ H.connectedComponentMk v = c).card) = 2 := by
      have hev : Even (A.filter fun v ↦ H.connectedComponentMk v = c).card := hncard c ▸ hω c
      simp [hev.neg_one_pow]; norm_num
    simp_rw [hfac, Finset.prod_const, Finset.card_univ]
  · rw [Set.indicator_of_notMem hω]
    simp only [mem_fkEvenComponentEvent, not_forall] at hω; obtain ⟨c, hodd⟩ := hω
    refine Finset.prod_eq_zero (Finset.mem_univ c) ?_
    have hodd' : Odd (A.filter fun v ↦ H.connectedComponentMk v = c).card :=
      Nat.not_even_iff_odd.mp (by rwa [← hncard c])
    simp [hodd'.neg_one_pow]

/-- **Unnormalized Edwards–Sokal multi-spin identity**: for every finite multigraph `(V, E, ends)`,
coupling function `J : E → ℝ`, and vertex subset `A : Finset V`,
$\sum_\sigma \sigma_A\, w_{G, J}(\sigma) =
e^{\sum_e J_e} \sum_{\omega \in \mathcal{F}_A} W_{G, 2, p}(\omega)$ at $p_e = 1 - e^{-2 J_e}$. -/
theorem sum_isingSpinProd_mul_fkMultiBoltzmannWeight_eq_fk [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (ends : E → Sym2 V) (J : E → ℝ) (A : Finset V) :
    (∑ σ : V → Bool, isingSpinProd A σ * fkMultiBoltzmannWeight ends J σ) =
      Real.exp (∑ e : E, J e) *
        ∑ ω : E → Bool, (fkEvenComponentEvent ends A).indicator
          (weightedFKWeight ends 2 (fkIsingEdgeProb J)) ω := by
  classical
  have hfactor (σ : V → Bool) :
      fkMultiBoltzmannWeight ends J σ =
        Real.exp (∑ e : E, J e) * ∑ ω : E → Bool, ∏ e : E,
          if ω e then (if fkEdgeSpinProd σ (ends e) = 1 then 1 - Real.exp (-2 * J e) else 0)
            else Real.exp (-2 * J e) := by
    rw [fkMultiBoltzmannWeight_def, ← Fintype.prod_sum (fun (e : E) (b : Bool) ↦
      if b then (if fkEdgeSpinProd σ (ends e) = 1 then 1 - Real.exp (-2 * J e) else 0)
        else Real.exp (-2 * J e)),
      ← Finset.prod_congr rfl fun e _ ↦ edge_boltzmann_expand σ (ends e) (J e),
      ← Real.exp_sum, ← Real.exp_add, ← Finset.sum_add_distrib]
    congr 1; exact Finset.sum_congr rfl fun e _ ↦ by ring
  simp_rw [hfactor, ← mul_assoc, mul_comm (isingSpinProd A _) (Real.exp _), mul_assoc,
    ← Finset.mul_sum]
  congr 1; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  have hterm (σ : V → Bool) :
      isingSpinProd A σ * (∏ e : E, if ω e then
        (if fkEdgeSpinProd σ (ends e) = 1 then 1 - Real.exp (-2 * J e) else 0)
          else Real.exp (-2 * J e)) =
        ({σ : V → Bool | ∀ e : E, ω e = true → fkEdgeSpinProd σ (ends e) = 1}).indicator
          (isingSpinProd A) σ *
            ∏ e : E, if ω e then fkIsingEdgeProb J e else 1 - fkIsingEdgeProb J e := by
    by_cases hcomp : ∀ e : E, ω e = true → fkEdgeSpinProd σ (ends e) = 1
    · rw [Set.indicator_of_mem hcomp]; congr 1
      exact Finset.prod_congr rfl fun e _ ↦ by
        cases hω : ω e <;> simp [fkIsingEdgeProb_def, hcomp e, hω]
    · rw [Set.indicator_of_notMem hcomp, zero_mul]
      push Not at hcomp; obtain ⟨e, hω, hne⟩ := hcomp
      rw [Finset.prod_eq_zero (Finset.mem_univ e) (by simp [hω, hne]), mul_zero]
  simp_rw [hterm, ← Finset.sum_mul, sum_isingSpinProd_compatible ends A ω]
  by_cases hω : ω ∈ fkEvenComponentEvent ends A
  · simp [Set.indicator_of_mem hω, weightedFKWeight_def, mul_comm]
  · simp [Set.indicator_of_notMem hω]

/-- **Edwards–Sokal multi-spin correlation identity**: for every ferromagnetic multigraph Ising
model ($J_e \ge 0$) and vertex subset $A \subseteq V$,
$\langle \sigma_A \rangle_{G, J} = \phi_{G, 2, p}(\mathcal{F}_A)$ at $p_e = 1 - e^{-2 J_e}$. -/
theorem fkMultiIsingExpect_isingSpinProd_eq_weightedFKMeasure_evenComponent [Fintype V]
    [DecidableEq V] [Fintype E] [DecidableEq E] (ends : E → Sym2 V) {J : E → ℝ}
    (hJ : ∀ e, 0 ≤ J e) (A : Finset V) :
    fkMultiIsingExpect ends J (isingSpinProd A) =
      (weightedFKMeasure ends 2 (fkIsingEdgeProb J)).real (fkEvenComponentEvent ends A) := by
  have hp : ∀ e, fkIsingEdgeProb J e ∈ Set.Icc 0 1 := fun e ↦ fkIsingEdgeProb_mem_Icc (hJ e)
  have hnum := sum_isingSpinProd_mul_fkMultiBoltzmannWeight_eq_fk ends J A
  have hden := sum_isingSpinProd_mul_fkMultiBoltzmannWeight_eq_fk ends J ∅
  simp only [isingSpinProd_empty, one_mul, fkEvenComponentEvent_empty, Set.indicator_univ,
    ← weightedFKPartition_def] at hden
  rw [fkMultiIsingExpect_def, show (∑ σ : V → Bool, fkMultiBoltzmannWeight ends J σ *
      isingSpinProd A σ) = ∑ σ : V → Bool, isingSpinProd A σ * fkMultiBoltzmannWeight ends J σ from
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _, hnum, hden,
    mul_div_mul_left _ _ (Real.exp_pos _).ne',
    weightedFKMeasure_real_apply ends zero_le_two hp]

/-- **Edwards–Sokal two-point correlation identity**: for every ferromagnetic multigraph Ising
model ($J_e \ge 0$) and arbitrary vertices $x, y \in V$,
$\langle \sigma_x \sigma_y \rangle_{G, J} = \phi_{G, 2, p}(x \leftrightarrow y)$ at
$p_e = 1 - e^{-2 J_e}$. -/
theorem fkMultiIsingExpect_twoPoint_eq_weightedFKMeasure_reachable [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (ends : E → Sym2 V) {J : E → ℝ} (hJ : ∀ e, 0 ≤ J e) (x y : V) :
    fkMultiIsingExpect ends J (fun σ ↦ isingSpin (σ x) * isingSpin (σ y)) =
      (weightedFKMeasure ends 2 (fkIsingEdgeProb J)).real
        {ω | (multiOpenGraph ends ω).Reachable x y} := by
  have hp : ∀ e, fkIsingEdgeProb J e ∈ Set.Icc 0 1 := fun e ↦ fkIsingEdgeProb_mem_Icc (hJ e)
  by_cases hxy : x = y
  · subst hxy
    have hZ : 0 < ∑ σ : V → Bool, fkMultiBoltzmannWeight ends J σ :=
      Finset.sum_pos (fun σ _ ↦ fkMultiBoltzmannWeight_pos ends J σ) Finset.univ_nonempty
    let _ : IsProbabilityMeasure (weightedFKMeasure ends 2 (fkIsingEdgeProb J)) :=
      isProbabilityMeasure_weightedFKMeasure ends zero_lt_two hp
    rw [fkMultiIsingExpect_def,
      show {ω : E → Bool | (multiOpenGraph ends ω).Reachable x x} = Set.univ by ext ω; simp,
      probReal_univ]
    simp_rw [← sq, isingSpin_sq, mul_one, div_self hZ.ne']
  · have hfn : (fun σ : V → Bool ↦ isingSpin (σ x) * isingSpin (σ y)) = isingSpinProd {x, y} := by
      ext σ; rw [isingSpinProd_def, Finset.prod_pair hxy]
    rw [hfn, fkMultiIsingExpect_isingSpinProd_eq_weightedFKMeasure_evenComponent ends hJ {x, y},
      fkEvenComponentEvent_pair_eq ends hxy]

end EdwardsSokal

/-! ### Concrete `[Nontrivial]` witnesses -/

section ConcreteWitnesses

/-- Concrete two-vertex witness: on a single edge joining $0, 1 \in \mathrm{Fin}\ 2$ with coupling
$j \in \mathbb{R}$, the multigraph Ising two-point correlation equals $\tanh(j)$. -/
theorem fkMultiIsingExpect_twoPoint_finTwo_eq_tanh (j : ℝ) :
    fkMultiIsingExpect (fun _ : Unit ↦ s((0 : Fin 2), (1 : Fin 2))) (fun _ ↦ j)
      (fun σ ↦ isingSpin (σ 0) * isingSpin (σ 1)) = Real.tanh j := by
  let eqv : Bool × Bool ≃ (Fin 2 → Bool) :=
    { toFun := fun ⟨a, b⟩ i ↦ if i = 0 then a else b, invFun := fun σ ↦ (σ 0, σ 1),
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun σ ↦ funext fun i ↦ by fin_cases i <;> rfl }
  rw [fkMultiIsingExpect_def, ← Equiv.sum_comp eqv, ← Equiv.sum_comp eqv]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, fkMultiBoltzmannWeight_def,
    Fintype.sum_unique, fkEdgeSpinProd_mk, eqv, Equiv.coe_fn_mk, Fin.isValue, ↓reduceIte,
    one_ne_zero, isingSpin_true, isingSpin_false, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq,
    Real.cosh_eq]
  have hden : 0 < Real.exp j + Real.exp (-j) := add_pos (Real.exp_pos _) (Real.exp_pos _)
  field_simp [hden.ne']; ring

/-- Concrete two-vertex FK–Ising witness: on a single edge joining $0, 1 \in \mathrm{Fin}\ 2$ with
coupling $j \ge 0$, the FK connection probability equals $\tanh(j)$. -/
theorem weightedFKMeasure_reachable_finTwo_eq_tanh {j : ℝ} (hj : 0 ≤ j) :
    (weightedFKMeasure (fun _ : Unit ↦ s((0 : Fin 2), (1 : Fin 2))) 2
        (fkIsingEdgeProb (fun _ ↦ j))).real
      {ω | (multiOpenGraph (fun _ : Unit ↦ s((0 : Fin 2), (1 : Fin 2))) ω).Reachable 0 1} =
        Real.tanh j := by
  rw [← fkMultiIsingExpect_twoPoint_eq_weightedFKMeasure_reachable _ (fun _ ↦ hj) 0 1,
    fkMultiIsingExpect_twoPoint_finTwo_eq_tanh]

/-- Nontrivial positive witness for `fkEvenComponentEvent`: on `Fin 2` with a single edge
connecting `0` and `1`, the all-open configuration belongs to $\mathcal{F}_{\{0, 1\}}$. -/
theorem exists_nontrivial_fkEvenComponentEvent :
    ∃ (ω : Unit → Bool),
      ω ∈ fkEvenComponentEvent (fun _ : Unit ↦ s((0 : Fin 2), (1 : Fin 2))) {0, 1} := by
  refine ⟨fun _ ↦ true, ?_⟩
  rw [fkEvenComponentEvent_pair_eq _ (by decide : (0 : Fin 2) ≠ 1)]
  exact (show (multiOpenGraph (fun _ : Unit ↦ s((0 : Fin 2), (1 : Fin 2))) (fun _ ↦ true)).Adj 0 1
    from ⟨by decide, (), rfl, rfl⟩).reachable

/-- Nontrivial negative witness for `fkEvenComponentEvent`: on `Fin 2` with a single edge
connecting `0` and `1`, the all-closed configuration fails $\mathcal{F}_{\{0, 1\}}$. -/
theorem exists_nontrivial_not_fkEvenComponentEvent :
    ∃ (ω : Unit → Bool),
      ω ∉ fkEvenComponentEvent (fun _ : Unit ↦ s((0 : Fin 2), (1 : Fin 2))) {0, 1} := by
  refine ⟨fun _ ↦ false, ?_⟩
  rw [fkEvenComponentEvent_pair_eq _ (by decide : (0 : Fin 2) ≠ 1)]
  simp [reachable_bot]

end ConcreteWitnesses

end ProbabilityTheory
