module

public import PaperLib.Order.Partition.Coarsening
public import PaperLib.Probability.Percolation.BernoulliProduct

/-!
# Partial-Coupling Powerset Convolution and Partition Product Monotonicity

This module develops the Dubey–Sahi–Wang partial-coupling convolution on finite subsets
$\mathcal{P}(H)$ equipped with an inhomogeneous Bernoulli product law `finsetBernoulliMeasure p`:

1. **Finite-subset Bernoulli weights and measure**: `ProbabilityTheory.bernoulliSubsetWeight`, the
   pushforward probability measure `ProbabilityTheory.finsetBernoulliMeasure` on `Finset H`, and
   its expectation functional `ProbabilityTheory.finsetBernoulliExpect`.
2. **Partial-coupling measure and convolution**: `ProbabilityTheory.partialCouplingWeight`, the
   two-regime coin-tossing coupling `ProbabilityTheory.partialCouplingMeasure` on
   `Finset H × Finset H` (coupled on $S$ and independent on $H \setminus S$) with exact marginal
   identifications, and the convolution `ProbabilityTheory.partialCouplingConv` ($f \star_p g$)
   interpolating between $\mathbb{E}[f]\mathbb{E}[g]$ at $\emptyset$ and $\mathbb{E}[fg]$ at
   $H$.
3. **Monotonicity, Harris inequality, and partition coarsening**: the singleton algebraic formula
   `ProbabilityTheory.partialCouplingConv_singleton_sub_empty`, global monotonicity
   `ProbabilityTheory.partialCouplingConv_monotone` without nonnegativity assumptions, the finite
   Harris inequality `ProbabilityTheory.finsetBernoulliExpect_mul_ge_of_monotone`, the
   partition-product coarsening inequality
   `ProbabilityTheory.prod_finsetBernoulliExpect_mono_finpartition`, and nontrivial positive and
   sharpness witnesses on `Fin 2` and `Fin 3`.

## Main declarations

- `ProbabilityTheory.bernoulliSubsetWeight`, `ProbabilityTheory.finsetBernoulliMeasure`,
  `ProbabilityTheory.finsetBernoulliExpect`: finite-subset Bernoulli cylinder weights, probability
  measure, and expectation.
- `ProbabilityTheory.partialCouplingWeight`, `ProbabilityTheory.partialCouplingMeasure`,
  `ProbabilityTheory.map_fst_partialCouplingMeasure`,
  `ProbabilityTheory.map_snd_partialCouplingMeasure`,
  `ProbabilityTheory.partialCouplingConv`: partial-coupling probability measure on
  `Finset H × Finset H`, marginal laws, and partial-coupling convolution.
- `ProbabilityTheory.partialCouplingConv_singleton_sub_empty`,
  `ProbabilityTheory.partialCouplingConv_monotone`,
  `ProbabilityTheory.finsetBernoulliExpect_mul_ge_of_monotone`,
  `ProbabilityTheory.prod_finsetBernoulliExpect_mono_finpartition`: singleton variance-like
  identity, convolution monotonicity, Harris inequality, and partition coarsening inequality.
- `ProbabilityTheory.exists_nontrivial_strict_partialCouplingConv`,
  `ProbabilityTheory.exists_nontrivial_nonmonotone_partialCouplingConv`,
  `ProbabilityTheory.exists_nontrivial_prod_finpartition_neg_witness`: concrete `Fin 2`/`Fin 3`
  witnesses.
-/

@[expose] public section

namespace ProbabilityTheory

open Finset MeasureTheory unitInterval

/-! ### 1. Finite-subset Bernoulli weights, measure, and expectation -/

section FinsetBernoulliWeights

variable {H : Type*} [DecidableEq H]

/-- Bernoulli cylinder weight $P_p(X, Y) = \prod_{h \in X \cap Y} p_h
\prod_{h \in X \setminus Y} (1 - p_h)$ for finite subsets $X, Y \subseteq H$. -/
def bernoulliSubsetWeight (p : H → unitInterval) (X Y : Finset H) : ℝ :=
  (∏ h ∈ X ∩ Y, (p h : ℝ)) * ∏ h ∈ X \ Y, (1 - (p h : ℝ))

/-- Definitional expansion of `bernoulliSubsetWeight`. -/
theorem bernoulliSubsetWeight_def (p : H → unitInterval) (X Y : Finset H) :
    bernoulliSubsetWeight p X Y =
      (∏ h ∈ X ∩ Y, (p h : ℝ)) * ∏ h ∈ X \ Y, (1 - (p h : ℝ)) :=
  rfl

/-- Every Bernoulli subset weight is nonnegative. -/
theorem bernoulliSubsetWeight_nonneg (p : H → unitInterval) (X Y : Finset H) :
    0 ≤ bernoulliSubsetWeight p X Y := by
  rw [bernoulliSubsetWeight_def]
  exact mul_nonneg (prod_nonneg fun h _ ↦ (p h).2.1)
    (prod_nonneg fun h _ ↦ sub_nonneg.mpr (p h).2.2)

/-- At $X = \emptyset$, the Bernoulli subset weight equals $1$. -/
@[simp, grind =]
theorem bernoulliSubsetWeight_empty_left (p : H → unitInterval) (Y : Finset H) :
    bernoulliSubsetWeight p ∅ Y = 1 := by
  simp [bernoulliSubsetWeight_def]

/-- Restriction property $P_p(X, X \cap Y) = P_p(X, Y)$. -/
@[simp]
theorem bernoulliSubsetWeight_inter_self (p : H → unitInterval) (X Y : Finset H) :
    bernoulliSubsetWeight p X (X ∩ Y) = bernoulliSubsetWeight p X Y := by
  rw [bernoulliSubsetWeight_def, bernoulliSubsetWeight_def, ← inter_assoc, inter_self]
  congr 1
  have hs : X \ (X ∩ Y) = X \ Y := by
    ext h
    simp only [mem_sdiff, mem_inter]
    tauto
  rw [hs]

/-- Multiplicativity of $P_p(X, Y)$ over disjoint finite unions in the first argument. -/
theorem bernoulliSubsetWeight_union_left (p : H → unitInterval) {X₁ X₂ : Finset H}
    (hdisj : Disjoint X₁ X₂) (Y : Finset H) :
    bernoulliSubsetWeight p (X₁ ∪ X₂) Y =
      bernoulliSubsetWeight p X₁ Y * bernoulliSubsetWeight p X₂ Y := by
  simp only [bernoulliSubsetWeight_def, union_inter_distrib_right, union_sdiff_distrib]
  rw [prod_union (hdisj.mono inter_subset_left inter_subset_left),
    prod_union (hdisj.mono sdiff_subset sdiff_subset)]
  ring

/-- Product expansion of `bernoulliSubsetWeight p X Y` as a single product over `X`. -/
theorem bernoulliSubsetWeight_eq_prod (p : H → unitInterval) (X Y : Finset H) :
    bernoulliSubsetWeight p X Y = ∏ h ∈ X, if h ∈ Y then (p h : ℝ) else 1 - (p h : ℝ) := by
  rw [bernoulliSubsetWeight_def, prod_ite]
  congr 1
  congr 1
  ext h
  simp [mem_filter]

/-- Total probability over subsets of $X$: $\sum_{Y \subseteq X} P_p(X, Y) = 1$. -/
@[simp]
theorem sum_powerset_bernoulliSubsetWeight (p : H → unitInterval) (X : Finset H) :
    ∑ Y ∈ X.powerset, bernoulliSubsetWeight p X Y = 1 := by
  induction X using Finset.induction with
  | empty => simp
  | insert a X ha ih =>
    rw [powerset_insert, sum_union]
    · rw [sum_image (by
        intro Y₁ hY₁ Y₂ hY₂ heq
        have h1 : a ∉ Y₁ := fun h ↦ ha (mem_powerset.mp hY₁ h)
        have h2 : a ∉ Y₂ := fun h ↦ ha (mem_powerset.mp hY₂ h)
        simpa [erase_insert h1, erase_insert h2] using congrArg (·.erase a) heq)]
      have hnot : ∑ Y ∈ X.powerset, bernoulliSubsetWeight p (insert a X) Y =
          (1 - (p a : ℝ)) * ∑ Y ∈ X.powerset, bernoulliSubsetWeight p X Y := by
        rw [mul_sum]
        refine sum_congr rfl fun Y hY ↦ ?_
        have haY : a ∉ Y := fun h ↦ ha (mem_powerset.mp hY h)
        rw [bernoulliSubsetWeight_eq_prod, bernoulliSubsetWeight_eq_prod, prod_insert ha,
          ite_eq_right]
        intro h
        exact absurd h haY
      have hmem : ∑ Y ∈ X.powerset, bernoulliSubsetWeight p (insert a X) (insert a Y) =
          (p a : ℝ) * ∑ Y ∈ X.powerset, bernoulliSubsetWeight p X Y := by
        rw [mul_sum]
        refine sum_congr rfl fun Y _ ↦ ?_
        rw [bernoulliSubsetWeight_eq_prod, bernoulliSubsetWeight_eq_prod, prod_insert ha]
        simp only [mem_insert_self, ↓reduceIte]
        refine congrArg _ (prod_congr rfl fun b hb ↦ ?_)
        have hba : b ≠ a := fun h ↦ ha (h ▸ hb)
        simp [hba]
      rw [hnot, hmem, ih]
      ring
    · rw [disjoint_left]
      intro Y hY1 hY2
      obtain ⟨Y', _, rfl⟩ := mem_image.mp hY2
      exact ha (mem_powerset.mp hY1 (mem_insert_self a Y'))

end FinsetBernoulliWeights

section FinsetBernoulliMeasure

variable {H : Type*}

/-- Characteristic subset map sending $\omega : H \to \mathrm{Bool}$ to
$\{h \in H \mid \omega_h = \mathrm{true}\}$. -/
noncomputable def boolFunToFinset [Finite H] (ω : H → Bool) : Finset H :=
  Set.Finite.toFinset (Set.toFinite {h : H | ω h = true})

/-- Definitional expansion of `boolFunToFinset`. -/
theorem boolFunToFinset_def [Finite H] (ω : H → Bool) :
    boolFunToFinset ω = Set.Finite.toFinset (Set.toFinite {h : H | ω h = true}) :=
  rfl

/-- Membership characterization for `boolFunToFinset`. -/
@[simp, grind =]
theorem mem_boolFunToFinset [Finite H] {ω : H → Bool} {h : H} :
    h ∈ boolFunToFinset ω ↔ ω h = true := by
  rw [boolFunToFinset_def, Set.Finite.mem_toFinset]
  rfl

/-- Measurability of `boolFunToFinset`. -/
@[fun_prop]
theorem measurable_boolFunToFinset [Finite H] : Measurable (boolFunToFinset (H := H)) := by
  refine measurable_finset_iff.mpr fun h ↦ ?_
  have heq : (fun ω : H → Bool ↦ h ∈ boolFunToFinset ω) = fun ω ↦ ω h = true := by
    ext ω; simp
  rw [heq]
  exact (measurable_of_countable (· = true)).comp (measurable_pi_apply h)

/-- Canonical equivalence between Boolean configurations $H \to \mathrm{Bool}$ and `Finset H`. -/
noncomputable def boolFunEquivFinset [Finite H] : (H → Bool) ≃ Finset H where
  toFun := boolFunToFinset
  invFun S h := @decide (h ∈ S) (Classical.propDecidable _)
  left_inv ω := funext fun h ↦ by
    cases hω : ω h <;> simp [hω]
  right_inv S := by
    ext h; simp

/-- Pushforward Bernoulli probability measure $\mu_p$ on `Finset H` obtained by sampling
coordinates independently from `bernoulliProdMeasure p`. -/
noncomputable def finsetBernoulliMeasure [Finite H] (p : H → unitInterval) : Measure (Finset H) :=
  (bernoulliProdMeasure p).map boolFunToFinset

/-- Definitional expansion of `finsetBernoulliMeasure`. -/
theorem finsetBernoulliMeasure_def [Finite H] (p : H → unitInterval) :
    finsetBernoulliMeasure p = (bernoulliProdMeasure p).map boolFunToFinset :=
  rfl

/-- `finsetBernoulliMeasure p` is a probability measure. -/
instance instIsProbabilityMeasureFinsetBernoulliMeasure [Finite H] (p : H → unitInterval) :
    IsProbabilityMeasure (finsetBernoulliMeasure p) := by
  rw [finsetBernoulliMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff measurable_boolFunToFinset.aemeasurable).mpr
    inferInstance

/-- Singleton real probability under `finsetBernoulliMeasure p` equals
`bernoulliSubsetWeight p Finset.univ S`. -/
@[simp, grind =]
theorem finsetBernoulliMeasure_real_singleton [Fintype H] [DecidableEq H]
    (p : H → unitInterval) (S : Finset H) :
    (finsetBernoulliMeasure p).real {S} = bernoulliSubsetWeight p univ S := by
  rw [finsetBernoulliMeasure_def, map_measureReal_apply measurable_boolFunToFinset
    (measurableSet_singleton S)]
  have hpre : boolFunToFinset ⁻¹' ({S} : Set (Finset H)) = {boolFunEquivFinset.symm S} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    change boolFunEquivFinset ω = S ↔ ω = boolFunEquivFinset.symm S
    exact (Equiv.eq_symm_apply boolFunEquivFinset).symm
  rw [hpre, bernoulliProdMeasure_real_singleton, bernoulliSubsetWeight_eq_prod]
  refine prod_congr rfl fun h _ ↦ ?_
  by_cases hh : h ∈ S
  · have ht : boolFunEquivFinset.symm S h = true := by
      simp [boolFunEquivFinset, hh]
    simp [hh, ht]
  · have hf : boolFunEquivFinset.symm S h = false := by
      simp [boolFunEquivFinset, hh]
    simp [hh, hf]

/-- Expectation functional $\mathbb{E}_p[f] = \int f(S)\, d\mu_p(S)$ on `Finset H`. -/
noncomputable def finsetBernoulliExpect [Finite H] (p : H → unitInterval) (f : Finset H → ℝ) :
    ℝ :=
  ∫ S, f S ∂finsetBernoulliMeasure p

/-- Definitional expansion of `finsetBernoulliExpect`. -/
theorem finsetBernoulliExpect_def [Finite H] (p : H → unitInterval) (f : Finset H → ℝ) :
    finsetBernoulliExpect p f = ∫ S, f S ∂finsetBernoulliMeasure p :=
  rfl

/-- Finite-sum formula $\mathbb{E}_p[f] = \sum_{S \subseteq H} P_p(H, S) f(S)$. -/
theorem finsetBernoulliExpect_eq_sum [Fintype H] [DecidableEq H]
    (p : H → unitInterval) (f : Finset H → ℝ) :
    finsetBernoulliExpect p f = ∑ S : Finset H, bernoulliSubsetWeight p univ S * f S := by
  rw [finsetBernoulliExpect_def, integral_countable Integrable.of_finite, tsum_fintype]
  refine sum_congr rfl fun S _ ↦ ?_
  rw [smul_eq_mul, finsetBernoulliMeasure_real_singleton]

/-- Integral representation of `finsetBernoulliExpect` on Boolean configurations. -/
theorem finsetBernoulliExpect_eq_integral_bool [Finite H]
    (p : H → unitInterval) (f : Finset H → ℝ) :
    finsetBernoulliExpect p f = ∫ ω, f (boolFunToFinset ω) ∂bernoulliProdMeasure p := by
  rw [finsetBernoulliExpect_def, finsetBernoulliMeasure_def,
    integral_map measurable_boolFunToFinset.aemeasurable Integrable.of_finite.aestronglyMeasurable]

/-- Nonnegativity of `finsetBernoulliExpect` for nonnegative observables. -/
theorem finsetBernoulliExpect_nonneg [Finite H] (p : H → unitInterval) {f : Finset H → ℝ}
    (hf : ∀ S, 0 ≤ f S) : 0 ≤ finsetBernoulliExpect p f :=
  integral_nonneg hf

/-- Monotonicity of `finsetBernoulliExpect` under pointwise dominance. -/
theorem finsetBernoulliExpect_mono [Finite H] (p : H → unitInterval) {f g : Finset H → ℝ}
    (hfg : ∀ S, f S ≤ g S) : finsetBernoulliExpect p f ≤ finsetBernoulliExpect p g :=
  integral_mono Integrable.of_finite Integrable.of_finite hfg

/-- Constant evaluation $\mathbb{E}_p[c] = c$. -/
@[simp]
theorem finsetBernoulliExpect_const [Finite H] (p : H → unitInterval) (c : ℝ) :
    finsetBernoulliExpect p (fun _ ↦ c) = c := by
  simp [finsetBernoulliExpect_def]

end FinsetBernoulliMeasure

/-! ### 2. Partial-coupling measure and convolution -/

section PartialCouplingCore

variable {H : Type*}

/-- Explicit pair weight $\mu_{p,S}(S_1, S_2)$: zero if $S \cap S_1 \ne S \cap S_2$, and otherwise
$P_p(S, S_1) P_p(H \setminus S, S_1) P_p(H \setminus S, S_2)$. -/
def partialCouplingWeight [Fintype H] [DecidableEq H]
    (p : H → unitInterval) (S S₁ S₂ : Finset H) : ℝ :=
  if S ∩ S₁ = S ∩ S₂ then
    bernoulliSubsetWeight p S S₁ * bernoulliSubsetWeight p Sᶜ S₁ * bernoulliSubsetWeight p Sᶜ S₂
  else 0

/-- Definitional expansion of `partialCouplingWeight`. -/
theorem partialCouplingWeight_def [Fintype H] [DecidableEq H]
    (p : H → unitInterval) (S S₁ S₂ : Finset H) :
    partialCouplingWeight p S S₁ S₂ =
      if S ∩ S₁ = S ∩ S₂ then
        bernoulliSubsetWeight p S S₁ * bernoulliSubsetWeight p Sᶜ S₁ *
          bernoulliSubsetWeight p Sᶜ S₂
      else 0 :=
  rfl

/-- Every partial-coupling pair weight is nonnegative. -/
theorem partialCouplingWeight_nonneg [Fintype H] [DecidableEq H]
    (p : H → unitInterval) (S S₁ S₂ : Finset H) :
    0 ≤ partialCouplingWeight p S S₁ S₂ := by
  rw [partialCouplingWeight_def]
  split_ifs
  · exact mul_nonneg
      (mul_nonneg (bernoulliSubsetWeight_nonneg p S S₁) (bernoulliSubsetWeight_nonneg p Sᶜ S₁))
      (bernoulliSubsetWeight_nonneg p Sᶜ S₂)
  · exact le_rfl

/-- Symmetry of `partialCouplingWeight` in the two output subsets `(S₁, S₂)`. -/
theorem partialCouplingWeight_comm [Fintype H] [DecidableEq H]
    (p : H → unitInterval) (S S₁ S₂ : Finset H) :
    partialCouplingWeight p S S₁ S₂ = partialCouplingWeight p S S₂ S₁ := by
  simp only [partialCouplingWeight_def, eq_comm]
  split_ifs with hcap
  · have hw : bernoulliSubsetWeight p S S₁ = bernoulliSubsetWeight p S S₂ := by
      rw [← bernoulliSubsetWeight_inter_self p S S₁, hcap, bernoulliSubsetWeight_inter_self]
    rw [hw]
    ring
  · rfl

/-- Coin-tossing configuration map sending three independent Boolean draws `(zS, z₁, z₂)` to
`(S₁, S₂)`, coupling elements in $S$ via `zS` and drawing elements in $H \setminus S$
independently via `z₁` and `z₂`. -/
noncomputable def partialCouplingMap [Finite H] (S : Finset H) :
    (H → Bool) × (H → Bool) × (H → Bool) → Finset H × Finset H := by
  classical
  exact fun z ↦
    (boolFunToFinset (fun h ↦ if h ∈ S then z.1 h else z.2.1 h),
     boolFunToFinset (fun h ↦ if h ∈ S then z.1 h else z.2.2 h))

/-- Membership characterization for the first coordinate of `partialCouplingMap`. -/
@[simp]
theorem mem_partialCouplingMap_fst [Finite H] {S : Finset H}
    {z : (H → Bool) × (H → Bool) × (H → Bool)} {h : H} :
    h ∈ (partialCouplingMap S z).1 ↔
      (by classical exact if h ∈ S then z.1 h else z.2.1 h) = true := by
  classical
  simp [partialCouplingMap]

/-- Membership characterization for the second coordinate of `partialCouplingMap`. -/
@[simp]
theorem mem_partialCouplingMap_snd [Finite H] {S : Finset H}
    {z : (H → Bool) × (H → Bool) × (H → Bool)} {h : H} :
    h ∈ (partialCouplingMap S z).2 ↔
      (by classical exact if h ∈ S then z.1 h else z.2.2 h) = true := by
  classical
  simp [partialCouplingMap]

/-- Measurability of `partialCouplingMap`. -/
@[fun_prop]
theorem measurable_partialCouplingMap [Finite H] (S : Finset H) :
    Measurable (partialCouplingMap S) := by
  classical
  refine Measurable.prodMk ?_ ?_ <;> refine measurable_finset_iff.mpr fun h ↦ ?_
  · have hfn : (fun z : (H → Bool) × (H → Bool) × (H → Bool) ↦
        h ∈ (partialCouplingMap S z).1) =
        fun z ↦ if h ∈ S then z.1 h = true else z.2.1 h = true := by
      ext z
      rw [mem_partialCouplingMap_fst]
      split_ifs <;> rfl
    change Measurable fun z ↦ h ∈ (partialCouplingMap S z).1
    rw [hfn]
    by_cases hs : h ∈ S
    · simp only [hs, ↓reduceIte]
      exact (measurable_of_countable (· = true)).comp
        ((measurable_pi_apply h).comp measurable_fst)
    · simp only [hs, ↓reduceIte]
      exact (measurable_of_countable (· = true)).comp
        ((measurable_pi_apply h).comp (measurable_fst.comp measurable_snd))
  · have hfn : (fun z : (H → Bool) × (H → Bool) × (H → Bool) ↦
        h ∈ (partialCouplingMap S z).2) =
        fun z ↦ if h ∈ S then z.1 h = true else z.2.2 h = true := by
      ext z
      rw [mem_partialCouplingMap_snd]
      split_ifs <;> rfl
    change Measurable fun z ↦ h ∈ (partialCouplingMap S z).2
    rw [hfn]
    by_cases hs : h ∈ S
    · simp only [hs, ↓reduceIte]
      exact (measurable_of_countable (· = true)).comp
        ((measurable_pi_apply h).comp measurable_fst)
    · simp only [hs, ↓reduceIte]
      exact (measurable_of_countable (· = true)).comp
        ((measurable_pi_apply h).comp (measurable_snd.comp measurable_snd))

/-- Partial-coupling joint probability measure $\mu_{p,S}$ on `Finset H × Finset H`, constructed
as the pushforward of the three-coin independent Bernoulli product space along
`partialCouplingMap S`. -/
noncomputable def partialCouplingMeasure [Finite H] (p : H → unitInterval) (S : Finset H) :
    Measure (Finset H × Finset H) :=
  ((bernoulliProdMeasure p).prod ((bernoulliProdMeasure p).prod (bernoulliProdMeasure p))).map
    (partialCouplingMap S)

/-- `partialCouplingMeasure p S` is a probability measure. -/
instance instIsProbabilityMeasurePartialCouplingMeasure [Finite H]
    (p : H → unitInterval) (S : Finset H) :
    IsProbabilityMeasure (partialCouplingMeasure p S) := by
  rw [partialCouplingMeasure]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_partialCouplingMap S).aemeasurable).mpr
    inferInstance

private lemma bernoulliProdMeasure_real_eqOn_finset [DecidableEq H]
    (p : H → unitInterval) (X Y : Finset H) :
    (bernoulliProdMeasure p).real {ω : H → Bool | ∀ h ∈ X, ω h = decide (h ∈ Y)} =
      bernoulliSubsetWeight p X Y := by
  have heq : {ω : H → Bool | ∀ h ∈ X, ω h = decide (h ∈ Y)} =
      (X : Set H).pi (fun h ↦ {decide (h ∈ Y)}) := by
    ext ω
    simp [Set.mem_pi]
  rw [measureReal_def, heq, bernoulliProdMeasure_def,
    Measure.infinitePi_pi _ (fun _ _ ↦ measurableSet_singleton _), ENNReal.toReal_prod,
    bernoulliSubsetWeight_eq_prod]
  refine prod_congr rfl fun h _ ↦ ?_
  by_cases hy : h ∈ Y <;> simp [hy]

/-- Singleton real probability of `(S₁, S₂)` under `partialCouplingMeasure p S` coincides with
`partialCouplingWeight p S S₁ S₂`. -/
@[simp, grind =]
theorem partialCouplingMeasure_real_singleton [Fintype H] [DecidableEq H]
    (p : H → unitInterval) (S S₁ S₂ : Finset H) :
    (partialCouplingMeasure p S).real {(S₁, S₂)} = partialCouplingWeight p S S₁ S₂ := by
  rw [partialCouplingMeasure, map_measureReal_apply (measurable_partialCouplingMap S)
    (measurableSet_singleton (S₁, S₂)), partialCouplingWeight_def]
  by_cases hcap : S ∩ S₁ = S ∩ S₂
  · simp only [hcap, ↓reduceIte]
    let E₁ : Set (H → Bool) := {u | ∀ h ∈ S, u h = decide (h ∈ S₁)}
    let E₂₁ : Set (H → Bool) := {v | ∀ h ∈ Sᶜ, v h = decide (h ∈ S₁)}
    let E₂₂ : Set (H → Bool) := {w | ∀ h ∈ Sᶜ, w h = decide (h ∈ S₂)}
    have hpre : partialCouplingMap S ⁻¹' {(S₁, S₂)} = E₁ ×ˢ (E₂₁ ×ˢ E₂₂) := by
      ext z
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod, E₁, E₂₁, E₂₂,
        Set.mem_ofPred_eq]
      constructor
      · intro hpair
        have h1 := Finset.ext_iff.mp (congrArg Prod.fst hpair)
        have h2 := Finset.ext_iff.mp (congrArg Prod.snd hpair)
        refine ⟨fun h hs ↦ ?_, fun h hs ↦ ?_, fun h hs ↦ ?_⟩
        · have hh := h1 h
          simp only [mem_partialCouplingMap_fst, hs, ↓reduceIte] at hh
          cases hz : z.1 h <;> simp_all
        · have hh := h1 h
          have hns : h ∉ S := mem_compl.mp hs
          simp only [mem_partialCouplingMap_fst, hns, ↓reduceIte] at hh
          cases hz : z.2.1 h <;> simp_all
        · have hh := h2 h
          have hns : h ∉ S := mem_compl.mp hs
          simp only [mem_partialCouplingMap_snd, hns, ↓reduceIte] at hh
          cases hz : z.2.2 h <;> simp_all
      · rintro ⟨hz1, hz21, hz22⟩
        refine Prod.ext (Finset.ext fun h ↦ ?_) (Finset.ext fun h ↦ ?_)
        · simp only [mem_partialCouplingMap_fst]
          by_cases hs : h ∈ S
          · simp [hs, hz1 h hs]
          · simp [hs, hz21 h (mem_compl.mpr hs)]
        · simp only [mem_partialCouplingMap_snd]
          by_cases hs : h ∈ S
          · have hmem : h ∈ S₁ ↔ h ∈ S₂ := by
              have hc := Finset.ext_iff.mp hcap h
              simpa [mem_inter, hs] using hc
            simp [hs, hz1 h hs, hmem]
          · simp [hs, hz22 h (mem_compl.mpr hs)]
    rw [hpre, measureReal_def, Measure.prod_prod, Measure.prod_prod, ENNReal.toReal_mul,
      ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, ← measureReal_def,
      bernoulliProdMeasure_real_eqOn_finset, bernoulliProdMeasure_real_eqOn_finset,
      bernoulliProdMeasure_real_eqOn_finset, mul_assoc]
  · simp only [hcap, ↓reduceIte]
    have hempty : partialCouplingMap S ⁻¹' {(S₁, S₂)} = ∅ := by
      ext z
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      intro hpair
      have h1 : (partialCouplingMap S z).1 = S₁ := congrArg Prod.fst hpair
      have h2 : (partialCouplingMap S z).2 = S₂ := congrArg Prod.snd hpair
      apply hcap
      ext h
      simp only [mem_inter]
      constructor
      · rintro ⟨hs, hs1⟩
        refine ⟨hs, ?_⟩
        have hh2 := (Finset.ext_iff.mp h2 h).mp
        have hh1 := (Finset.ext_iff.mp h1 h).mpr hs1
        simp only [mem_partialCouplingMap_fst, hs, ↓reduceIte] at hh1
        simp only [mem_partialCouplingMap_snd, hs, ↓reduceIte] at hh2
        exact hh2 hh1
      · rintro ⟨hs, hs2⟩
        refine ⟨hs, ?_⟩
        have hh1 := (Finset.ext_iff.mp h1 h).mp
        have hh2 := (Finset.ext_iff.mp h2 h).mpr hs2
        simp only [mem_partialCouplingMap_snd, hs, ↓reduceIte] at hh2
        simp only [mem_partialCouplingMap_fst, hs, ↓reduceIte] at hh1
        exact hh1 hh2
    rw [hempty, measureReal_empty]

/-- Total mass of `partialCouplingWeight`: $\sum_{S_1, S_2 \subseteq H} \mu_{p,S}(S_1, S_2) = 1$. -/
@[simp]
theorem sum_partialCouplingWeight [Fintype H] [DecidableEq H]
    (p : H → unitInterval) (S : Finset H) :
    ∑ S₁ : Finset H, ∑ S₂ : Finset H, partialCouplingWeight p S S₁ S₂ = 1 := by
  have huniv : (partialCouplingMeasure p S).real Set.univ = 1 := probReal_univ
  have hsum : (partialCouplingMeasure p S).real Set.univ =
      ∑ z : Finset H × Finset H, (partialCouplingMeasure p S).real {z} := by
    have hset : (Set.univ : Set (Finset H × Finset H)) = ⋃ z ∈ (univ : Finset _), {z} := by
      ext z; simp
    rw [hset, measureReal_biUnion_finset (fun z₁ _ z₂ _ hne ↦ Set.disjoint_singleton.mpr hne)
      (fun z _ ↦ measurableSet_singleton z)]
  rw [hsum, Fintype.sum_prod_type] at huniv
  simpa [partialCouplingMeasure_real_singleton] using huniv

/-- Marginal sum over the second coordinate recovers the finite-subset Bernoulli weight. -/
theorem sum_partialCouplingWeight_right [Fintype H] [DecidableEq H]
    (p : H → unitInterval) (S S₁ : Finset H) :
    ∑ S₂ : Finset H, partialCouplingWeight p S S₁ S₂ = bernoulliSubsetWeight p univ S₁ := by
  have hsplit : (univ : Finset (Finset H)) =
      (Sᶜ).powerset.image (fun Y ↦ (S ∩ S₁) ∪ Y) ∪
        univ.filter (fun S₂ ↦ S ∩ S₁ ≠ S ∩ S₂) := by
    ext S₂
    simp only [mem_univ, mem_union, mem_image, mem_powerset, mem_filter, true_and, true_iff]
    by_cases hcap : S ∩ S₁ = S ∩ S₂
    · refine Or.inl ⟨Sᶜ ∩ S₂, inter_subset_left, ?_⟩
      ext x
      simp only [mem_union, mem_inter, mem_compl]
      have hx := Finset.ext_iff.mp hcap x
      simp only [mem_inter] at hx
      tauto
    · exact Or.inr hcap
  have hdisj : Disjoint ((Sᶜ).powerset.image (fun Y ↦ (S ∩ S₁) ∪ Y))
      (univ.filter (fun S₂ ↦ S ∩ S₁ ≠ S ∩ S₂)) := by
    rw [disjoint_left]
    rintro S₂ h1 h2
    obtain ⟨Y, hY, rfl⟩ := mem_image.mp h1
    have hmem := (mem_filter.mp h2).2
    apply hmem
    ext h
    simp only [mem_inter, mem_union]
    constructor
    · rintro ⟨hs, hs1⟩
      exact ⟨hs, Or.inl ⟨hs, hs1⟩⟩
    · rintro ⟨hs, ⟨_, hs1⟩ | hy⟩
      · exact ⟨hs, hs1⟩
      · exact absurd hs (mem_compl.mp (mem_powerset.mp hY hy))
  have hinj : Set.InjOn (fun Y ↦ (S ∩ S₁) ∪ Y) ((Sᶜ).powerset : Set (Finset H)) := by
    intro Y₁ hY₁ Y₂ hY₂ heq
    have h1 := congrArg (· ∩ Sᶜ) heq
    dsimp only at h1
    rw [union_inter_distrib_right, union_inter_distrib_right] at h1
    have hcompl1 : (S ∩ S₁) ∩ Sᶜ = ∅ := by
      ext h
      simp only [mem_inter, mem_compl, notMem_empty, iff_false]
      rintro ⟨⟨hhS, _⟩, hhnS⟩
      exact hhnS hhS
    rw [hcompl1, empty_union, empty_union, inter_eq_left.mpr (mem_powerset.mp hY₁),
      inter_eq_left.mpr (mem_powerset.mp hY₂)] at h1
    exact h1
  conv_lhs => rw [show (univ : Finset (Finset H)) = _ from hsplit, sum_union hdisj]
  have hzero : ∑ S₂ ∈ univ.filter (fun S₂ ↦ S ∩ S₁ ≠ S ∩ S₂),
      partialCouplingWeight p S S₁ S₂ = 0 := by
    refine sum_eq_zero fun S₂ hS₂ ↦ ?_
    simp [partialCouplingWeight_def, (mem_filter.mp hS₂).2]
  rw [hzero, add_zero, sum_image hinj]
  have hterm : ∀ Y ∈ (Sᶜ).powerset,
      partialCouplingWeight p S S₁ ((S ∩ S₁) ∪ Y) =
        bernoulliSubsetWeight p S S₁ * bernoulliSubsetWeight p Sᶜ S₁ *
          bernoulliSubsetWeight p Sᶜ Y := by
    intro Y hY
    have hcap : S ∩ ((S ∩ S₁) ∪ Y) = S ∩ S₁ := by
      ext h
      simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨hs, ⟨_, hs1⟩ | hy⟩
        · exact ⟨hs, hs1⟩
        · exact absurd hs (mem_compl.mp (mem_powerset.mp hY hy))
      · rintro ⟨hs, hs1⟩
        exact ⟨hs, Or.inl ⟨hs, hs1⟩⟩
    rw [partialCouplingWeight_def]
    simp only [hcap, ↓reduceIte]
    have hw : bernoulliSubsetWeight p Sᶜ ((S ∩ S₁) ∪ Y) = bernoulliSubsetWeight p Sᶜ Y := by
      rw [← bernoulliSubsetWeight_inter_self p Sᶜ ((S ∩ S₁) ∪ Y), inter_union_distrib_left]
      have hd : Sᶜ ∩ (S ∩ S₁) = ∅ := by
        ext h
        simp only [mem_inter, mem_compl, notMem_empty, iff_false]
        rintro ⟨hhnS, hhS, _⟩
        exact hhnS hhS
      rw [hd, empty_union, bernoulliSubsetWeight_inter_self]
    rw [hw]
  rw [sum_congr rfl hterm, ← mul_sum, sum_powerset_bernoulliSubsetWeight, mul_one,
    ← bernoulliSubsetWeight_union_left p disjoint_compl_right S₁, union_compl]

/-- Marginal sum over the first coordinate recovers the finite-subset Bernoulli weight. -/
theorem sum_partialCouplingWeight_left [Fintype H] [DecidableEq H]
    (p : H → unitInterval) (S S₂ : Finset H) :
    ∑ S₁ : Finset H, partialCouplingWeight p S S₁ S₂ = bernoulliSubsetWeight p univ S₂ := by
  simp_rw [partialCouplingWeight_comm p S _ S₂]
  exact sum_partialCouplingWeight_right p S S₂

private lemma measure_eq_of_real_singleton {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ ν : Measure α} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h : ∀ x : α, μ.real {x} = ν.real {x}) : μ = ν := by
  classical
  have := Fintype.ofFinite α
  ext s _
  have hs : s = ⋃ x ∈ s.toFinset, {x} := by ext x; simp
  rw [hs, measure_biUnion_finset (fun x _ y _ hne ↦ Set.disjoint_singleton.mpr hne)
    (fun _ _ ↦ measurableSet_singleton _),
    measure_biUnion_finset (fun x _ y _ hne ↦ Set.disjoint_singleton.mpr hne)
    (fun _ _ ↦ measurableSet_singleton _)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hmx := h x
  rw [measureReal_def, measureReal_def] at hmx
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ {x}) (measure_ne_top ν {x})).mp hmx

/-- The first marginal of `partialCouplingMeasure p S` is `finsetBernoulliMeasure p`. -/
@[simp]
theorem map_fst_partialCouplingMeasure [Finite H] (p : H → unitInterval) (S : Finset H) :
    (partialCouplingMeasure p S).map Prod.fst = finsetBernoulliMeasure p := by
  classical
  have := Fintype.ofFinite H
  refine measure_eq_of_real_singleton fun S₁ ↦ ?_
  rw [map_measureReal_apply measurable_fst (measurableSet_singleton S₁),
    finsetBernoulliMeasure_real_singleton]
  have hpre : Prod.fst ⁻¹' ({S₁} : Set (Finset H)) =
      ⋃ S₂ ∈ (univ : Finset (Finset H)), {(S₁, S₂)} := by
    ext ⟨A, B⟩; simp [eq_comm]
  rw [hpre, measureReal_biUnion_finset
    (fun a _ b _ hne ↦ Set.disjoint_singleton.mpr (by simp [hne]))
    (fun _ _ ↦ measurableSet_singleton _)]
  simp_rw [partialCouplingMeasure_real_singleton]
  exact sum_partialCouplingWeight_right p S S₁

/-- The second marginal of `partialCouplingMeasure p S` is `finsetBernoulliMeasure p`. -/
@[simp]
theorem map_snd_partialCouplingMeasure [Finite H] (p : H → unitInterval) (S : Finset H) :
    (partialCouplingMeasure p S).map Prod.snd = finsetBernoulliMeasure p := by
  classical
  have := Fintype.ofFinite H
  refine measure_eq_of_real_singleton fun S₂ ↦ ?_
  rw [map_measureReal_apply measurable_snd (measurableSet_singleton S₂),
    finsetBernoulliMeasure_real_singleton]
  have hpre : Prod.snd ⁻¹' ({S₂} : Set (Finset H)) =
      ⋃ S₁ ∈ (univ : Finset (Finset H)), {(S₁, S₂)} := by
    ext ⟨A, B⟩; simp [eq_comm]
  rw [hpre, measureReal_biUnion_finset
    (fun a _ b _ hne ↦ Set.disjoint_singleton.mpr (by simp [hne]))
    (fun _ _ ↦ measurableSet_singleton _)]
  simp_rw [partialCouplingMeasure_real_singleton]
  exact sum_partialCouplingWeight_left p S S₂

/-- Partial-coupling convolution $(f \star_p g)(S) = \int f(S_1) g(S_2)\, d\mu_{p,S}(S_1, S_2)$
for real-valued functions $f, g : \mathcal{P}(H) \to \mathbb{R}$. -/
noncomputable def partialCouplingConv [Finite H] (p : H → unitInterval) (f g : Finset H → ℝ)
    (S : Finset H) : ℝ :=
  ∫ z, f z.1 * g z.2 ∂partialCouplingMeasure p S

/-- Definitional expansion of `partialCouplingConv`. -/
theorem partialCouplingConv_def [Finite H] (p : H → unitInterval) (f g : Finset H → ℝ)
    (S : Finset H) :
    partialCouplingConv p f g S = ∫ z, f z.1 * g z.2 ∂partialCouplingMeasure p S :=
  rfl

/-- Finite-sum expansion $(f \star_p g)(S) = \sum_{S_1, S_2} \mu_{p,S}(S_1, S_2) f(S_1) g(S_2)$.
-/
theorem partialCouplingConv_eq_sum [Fintype H] [DecidableEq H]
    (p : H → unitInterval) (f g : Finset H → ℝ) (S : Finset H) :
    partialCouplingConv p f g S =
      ∑ S₁ : Finset H, ∑ S₂ : Finset H, partialCouplingWeight p S S₁ S₂ * (f S₁ * g S₂) := by
  rw [partialCouplingConv_def, integral_countable Integrable.of_finite, tsum_fintype,
    Fintype.sum_prod_type]
  refine sum_congr rfl fun S₁ _ ↦ sum_congr rfl fun S₂ _ ↦ ?_
  rw [smul_eq_mul, partialCouplingMeasure_real_singleton]

/-- At $S = \emptyset$, convolution factors into $\mathbb{E}_p[f]\mathbb{E}_p[g]$. -/
@[simp]
theorem partialCouplingConv_empty [Finite H] (p : H → unitInterval) (f g : Finset H → ℝ) :
    partialCouplingConv p f g ∅ = finsetBernoulliExpect p f * finsetBernoulliExpect p g := by
  classical
  have := Fintype.ofFinite H
  rw [partialCouplingConv_eq_sum, finsetBernoulliExpect_eq_sum, finsetBernoulliExpect_eq_sum,
    sum_mul_sum]
  refine sum_congr rfl fun S₁ _ ↦ sum_congr rfl fun S₂ _ ↦ ?_
  simp only [partialCouplingWeight_def, empty_inter, ↓reduceIte, compl_empty,
    bernoulliSubsetWeight_empty_left, one_mul]
  ring

/-- At $S = \mathrm{univ}$, the partial-coupling convolution evaluates to $\mathbb{E}_p[fg]$. -/
@[simp]
theorem partialCouplingConv_univ [Fintype H] (p : H → unitInterval) (f g : Finset H → ℝ) :
    partialCouplingConv p f g univ = finsetBernoulliExpect p (fun S ↦ f S * g S) := by
  classical
  rw [partialCouplingConv_eq_sum, finsetBernoulliExpect_eq_sum]
  refine sum_congr rfl fun S₁ _ ↦ ?_
  have hcol : ∑ S₂ : Finset H, partialCouplingWeight p univ S₁ S₂ * (f S₁ * g S₂) =
      partialCouplingWeight p univ S₁ S₁ * (f S₁ * g S₁) := by
    refine sum_eq_single S₁ (fun S₂ _ hne ↦ ?_) (fun h ↦ absurd (mem_univ S₁) h)
    have hcap : univ ∩ S₁ ≠ univ ∩ S₂ := by simpa using hne.symm
    simp only [partialCouplingWeight_def, hcap, ↓reduceIte, zero_mul]
  rw [hcol, partialCouplingWeight_def]
  simp only [↓reduceIte, compl_univ, bernoulliSubsetWeight_empty_left, mul_one]

/-- Commutativity of `partialCouplingConv`: $(f \star_p g)(S) = (g \star_p f)(S)$. -/
theorem partialCouplingConv_comm [Finite H] (p : H → unitInterval) (f g : Finset H → ℝ)
    (S : Finset H) :
    partialCouplingConv p f g S = partialCouplingConv p g f S := by
  classical
  have := Fintype.ofFinite H
  rw [partialCouplingConv_eq_sum, partialCouplingConv_eq_sum, sum_comm]
  refine sum_congr rfl fun S₁ _ ↦ sum_congr rfl fun S₂ _ ↦ ?_
  rw [partialCouplingWeight_comm, mul_comm (f S₂) (g S₁)]

/-- Negating both inputs leaves `partialCouplingConv` unchanged. -/
@[simp]
theorem partialCouplingConv_neg_neg [Finite H] (p : H → unitInterval) (f g : Finset H → ℝ)
    (S : Finset H) :
    partialCouplingConv p (fun T ↦ -f T) (fun T ↦ -g T) S = partialCouplingConv p f g S := by
  simp [partialCouplingConv_def]

/-- Complementary identity $(1 - f) \star_p (1 - g) = (f - 1) \star_p (g - 1)$. -/
theorem partialCouplingConv_one_sub [Finite H] (p : H → unitInterval) (f g : Finset H → ℝ)
    (S : Finset H) :
    partialCouplingConv p (fun T ↦ 1 - f T) (fun T ↦ 1 - g T) S =
      partialCouplingConv p (fun T ↦ f T - 1) (fun T ↦ g T - 1) S := by
  simp only [partialCouplingConv_def]
  refine integral_congr_ae (ae_of_all _ fun z ↦ by ring)

end PartialCouplingCore

/-! ### 3. Monotonicity, Harris inequality, and partition coarsening -/

section MonotonicityAndHarris

variable {H : Type*}

/-- Two-point covariance identity underlying the singleton case of `partialCouplingConv`:
$[(1 - q)ab + q a'b'] - [(1 - q)a + q a'][(1 - q)b + q b'] = q(1 - q)(a' - a)(b' - b)$. -/
private lemma twoPoint_coupling_diff (q a a' b b' : ℝ) :
    ((1 - q) * (a * b) + q * (a' * b')) -
      ((1 - q) * a + q * a') * ((1 - q) * b + q * b') =
      q * (1 - q) * (a' - a) * (b' - b) := by
  ring

/-- Singleton algebraic formula: when $H$ has a single element,
$(f \star_p g)(H) - (f \star_p g)(\emptyset) =
p(1 - p)(f(H) - f(\emptyset))(g(H) - g(\emptyset))$. -/
theorem partialCouplingConv_singleton_sub_empty [Fintype H] [Unique H] (p : H → unitInterval)
    (f g : Finset H → ℝ) :
    partialCouplingConv p f g univ - partialCouplingConv p f g ∅ =
      (p default : ℝ) * (1 - (p default : ℝ)) * (f univ - f ∅) * (g univ - g ∅) := by
  classical
  have huniv_eq : (univ : Finset (Finset H)) = {∅, univ} := by
    ext S
    simp only [mem_univ, mem_insert, mem_singleton, true_iff]
    by_cases h : default ∈ S
    · right; ext x; rw [Unique.eq_default x]; simp [h]
    · left; ext x; rw [Unique.eq_default x]; simp [h]
  have hne : (∅ : Finset H) ≠ univ := by
    intro h
    have hmem : default ∈ (∅ : Finset H) := h ▸ mem_univ default
    exact notMem_empty default hmem
  have huniv_sing : (univ : Finset H) = {default} := by
    ext x; simp [Unique.eq_default x]
  have hwt_empty : bernoulliSubsetWeight p (univ : Finset H) ∅ = 1 - (p default : ℝ) := by
    rw [bernoulliSubsetWeight_def, inter_empty, prod_empty, sdiff_empty, one_mul,
      huniv_sing, prod_singleton]
  have hwt_univ : bernoulliSubsetWeight p (univ : Finset H) univ = (p default : ℝ) := by
    rw [bernoulliSubsetWeight_def, inter_self, sdiff_self, huniv_sing]
    simp
  have hpair_sum : ∀ φ : Finset H → ℝ, ∑ S : Finset H, φ S = φ ∅ + φ univ := by
    intro φ
    rw [huniv_eq, sum_pair hne]
  rw [partialCouplingConv_univ, partialCouplingConv_empty,
    finsetBernoulliExpect_eq_sum, finsetBernoulliExpect_eq_sum, finsetBernoulliExpect_eq_sum,
    hpair_sum, hpair_sum, hpair_sum, hwt_empty, hwt_univ]
  exact twoPoint_coupling_diff (p default : ℝ) (f ∅) (f univ) (g ∅) (g univ)

/-- Equivalence splitting `Finset H` at a distinguished element $h \in H$. -/
private def splitFinsetAt [DecidableEq H] (h : H) : Finset H ≃ Finset {x : H // x ≠ h} × Bool where
  toFun A := (A.subtype (· ≠ h), decide (h ∈ A))
  invFun z := if z.2 then insert h (z.1.map (Function.Embedding.subtype _))
    else z.1.map (Function.Embedding.subtype _)
  left_inv A := by
    ext x
    by_cases hx : x = h
    · subst hx
      by_cases hmem : x ∈ A <;> simp [hmem]
    · by_cases hmem : h ∈ A <;> simp [hmem, hx]
  right_inv z := by
    rcases z with ⟨T, b⟩
    ext1
    · ext x
      cases b <;> simp [x.2]
    · cases b <;> simp

private lemma partialCouplingWeight_splitAt [Fintype H] [DecidableEq H]
    {h : H} {T : Finset H} (hhT : h ∉ T)
    (p : H → unitInterval) (T₁ T₂ : Finset {x : H // x ≠ h}) (b₁ b₂ : Bool) :
    let A := (splitFinsetAt h).symm (T₁, b₁)
    let B := (splitFinsetAt h).symm (T₂, b₂)
    let T' : Finset {x : H // x ≠ h} := T.subtype (· ≠ h)
    let p' : {x : H // x ≠ h} → unitInterval := fun x ↦ p x.1
    partialCouplingWeight p T A B =
      partialCouplingWeight p' T' T₁ T₂ *
        ((if b₁ then (p h : ℝ) else 1 - (p h : ℝ)) *
          (if b₂ then (p h : ℝ) else 1 - (p h : ℝ))) ∧
    partialCouplingWeight p (insert h T) A B =
      partialCouplingWeight p' T' T₁ T₂ *
        (if b₁ = b₂ then (if b₁ then (p h : ℝ) else 1 - (p h : ℝ)) else 0) := by
  intro A B T' p'
  have hmemA : h ∈ A ↔ b₁ = true := by
    cases b₁ <;> simp [A, splitFinsetAt]
  have hmemB : h ∈ B ↔ b₂ = true := by
    cases b₂ <;> simp [B, splitFinsetAt]
  have hwT : ∀ (U : Finset {x : H // x ≠ h}) (b : Bool),
      bernoulliSubsetWeight p T ((splitFinsetAt h).symm (U, b)) =
        bernoulliSubsetWeight p' T' U := by
    intro U b
    rw [bernoulliSubsetWeight_eq_prod, bernoulliSubsetWeight_eq_prod]
    refine prod_bij (fun x hx ↦ ⟨x, fun hxh ↦ hhT (hxh ▸ hx)⟩) ?_ ?_ ?_ ?_
    · intro x hx; simpa [T'] using hx
    · intro x₁ _ x₂ _ heq; simpa using congrArg Subtype.val heq
    · intro x hx; exact ⟨x.1, mem_subtype.mp hx, rfl⟩
    · intro x hx
      have hxne : x ≠ h := fun hxh ↦ hhT (hxh ▸ hx)
      cases b <;> simp [splitFinsetAt, p', hxne]
  have hwTc : ∀ (U : Finset {x : H // x ≠ h}) (b : Bool),
      bernoulliSubsetWeight p Tᶜ ((splitFinsetAt h).symm (U, b)) =
        bernoulliSubsetWeight p' T'ᶜ U * (if b then (p h : ℝ) else 1 - (p h : ℝ)) := by
    intro U b
    let w : H → ℝ := fun x ↦
      if x ∈ (splitFinsetAt h).symm (U, b) then (p x : ℝ) else 1 - (p x : ℝ)
    rw [bernoulliSubsetWeight_eq_prod, ← mul_prod_erase Tᶜ w (mem_compl.mpr hhT),
      mul_comm (w h)]
    congr 1
    · rw [bernoulliSubsetWeight_eq_prod]
      refine prod_bij (fun x hx ↦ ⟨x, (mem_erase.mp hx).1⟩) ?_ ?_ ?_ ?_
      · intro x hx
        have h1 := mem_compl.mp (mem_erase.mp hx).2
        simp [T', h1]
      · intro x₁ _ x₂ _ heq; simpa using congrArg Subtype.val heq
      · intro x hx
        refine ⟨x.1, mem_erase.mpr ⟨x.2, mem_compl.mpr ?_⟩, rfl⟩
        simpa [T'] using hx
      · intro x hx
        have hxne : x ≠ h := (mem_erase.mp hx).1
        cases b <;> simp [w, splitFinsetAt, p', hxne]
    · cases b <;> simp [w, splitFinsetAt]
  have hcap_iff : T ∩ A = T ∩ B ↔ T' ∩ T₁ = T' ∩ T₂ := by
    simp only [Finset.ext_iff, mem_inter]
    constructor
    · intro heq x
      have hx := heq x.1
      have hxT : x.1 ∈ T ↔ x ∈ T' := by simp [T']
      have hxA : x.1 ∈ A ↔ x ∈ T₁ := by cases b₁ <;> simp [A, splitFinsetAt, x.2]
      have hxB : x.1 ∈ B ↔ x ∈ T₂ := by cases b₂ <;> simp [B, splitFinsetAt, x.2]
      rwa [hxT, hxA, hxB] at hx
    · intro heq x
      by_cases hxh : x = h
      · subst hxh; simp [hhT]
      · have hxT : x ∈ T ↔ (⟨x, hxh⟩ : {y : H // y ≠ h}) ∈ T' := by simp [T']
        have hxA : x ∈ A ↔ (⟨x, hxh⟩ : {y : H // y ≠ h}) ∈ T₁ := by
          cases b₁ <;> simp [A, splitFinsetAt, hxh]
        have hxB : x ∈ B ↔ (⟨x, hxh⟩ : {y : H // y ≠ h}) ∈ T₂ := by
          cases b₂ <;> simp [B, splitFinsetAt, hxh]
        rw [hxT, hxA, hxB]
        exact heq ⟨x, hxh⟩
  have hcapIns_iff : (insert h T) ∩ A = (insert h T) ∩ B ↔ (T' ∩ T₁ = T' ∩ T₂ ∧ b₁ = b₂) := by
    rw [← hcap_iff]
    constructor
    · intro heq
      have hh : h ∈ (insert h T) ∩ A ↔ h ∈ (insert h T) ∩ B := Finset.ext_iff.mp heq h
      have hbb : b₁ = b₂ := by
        simp only [mem_inter, mem_insert_self, true_and, hmemA, hmemB] at hh
        cases b₁ <;> cases b₂ <;> simp_all
      refine ⟨?_, hbb⟩
      ext x
      have hx := Finset.ext_iff.mp heq x
      by_cases hxh : x = h
      · subst hxh; simp [hhT]
      · simpa only [mem_inter, mem_insert, hxh, false_or] using hx
    · rintro ⟨hTA, hbb⟩
      ext x
      by_cases hxh : x = h
      · subst hxh; simp [hmemA, hmemB, hbb]
      · have hx := Finset.ext_iff.mp hTA x
        simpa [mem_inter, mem_insert, hxh] using hx
  constructor
  · rw [partialCouplingWeight_def, partialCouplingWeight_def]
    by_cases hcap : T' ∩ T₁ = T' ∩ T₂
    · simp only [hcap_iff.mpr hcap, ↓reduceIte, hcap]
      rw [hwT T₁ b₁, hwTc T₁ b₁, hwTc T₂ b₂]
      ring
    · simp only [mt hcap_iff.mp hcap, ↓reduceIte, hcap, zero_mul]
  · rw [partialCouplingWeight_def, partialCouplingWeight_def]
    have hwIns : ∀ (U : Finset {x : H // x ≠ h}) (b : Bool),
        bernoulliSubsetWeight p (insert h T) ((splitFinsetAt h).symm (U, b)) =
          bernoulliSubsetWeight p' T' U * (if b then (p h : ℝ) else 1 - (p h : ℝ)) := by
      intro U b
      let w : H → ℝ := fun x ↦
        if x ∈ (splitFinsetAt h).symm (U, b) then (p x : ℝ) else 1 - (p x : ℝ)
      rw [bernoulliSubsetWeight_eq_prod, prod_insert (s := T) (f := w) hhT, mul_comm (w h)]
      congr 1
      · rw [bernoulliSubsetWeight_eq_prod]
        refine prod_bij (fun x hx ↦ ⟨x, fun hxh ↦ hhT (hxh ▸ hx)⟩) ?_ ?_ ?_ ?_
        · intro x hx; simpa [T'] using hx
        · intro x₁ _ x₂ _ heq; simpa using congrArg Subtype.val heq
        · intro x hx; exact ⟨x.1, mem_subtype.mp hx, rfl⟩
        · intro x hx
          have hxne : x ≠ h := fun hxh ↦ hhT (hxh ▸ hx)
          cases b <;> simp [w, splitFinsetAt, p', hxne]
      · cases b <;> simp [w, splitFinsetAt]
    have hwInsC : ∀ (U : Finset {x : H // x ≠ h}) (b : Bool),
        bernoulliSubsetWeight p (insert h T)ᶜ ((splitFinsetAt h).symm (U, b)) =
          bernoulliSubsetWeight p' T'ᶜ U := by
      intro U b
      rw [bernoulliSubsetWeight_eq_prod, bernoulliSubsetWeight_eq_prod]
      refine prod_bij (fun x hx ↦ ⟨x, fun hxh ↦ (mem_compl.mp hx) (hxh ▸ mem_insert_self h T)⟩)
        ?_ ?_ ?_ ?_
      · intro x hx
        have hxc := mem_compl.mp hx
        have hxT : x ∉ T := fun hxt ↦ hxc (mem_insert_of_mem hxt)
        simp [T', hxT]
      · intro x₁ _ x₂ _ heq; simpa using congrArg Subtype.val heq
      · intro x hx
        refine ⟨x.1, mem_compl.mpr fun hmem ↦ ?_, rfl⟩
        rcases mem_insert.mp hmem with hxh | hxT
        · exact x.2 hxh
        · exact mem_compl.mp hx (by simp [T', hxT])
      · intro x hx
        have hxne : x ≠ h := fun hxh ↦ (mem_compl.mp hx) (hxh ▸ mem_insert_self h T)
        cases b <;> simp [splitFinsetAt, p', hxne]
    by_cases hcap : T' ∩ T₁ = T' ∩ T₂
    · by_cases hbb : b₁ = b₂
      · subst hbb
        simp only [hcapIns_iff.mpr ⟨hcap, rfl⟩, ↓reduceIte, hcap]
        rw [hwIns T₁ b₁, hwInsC T₁ b₁, hwInsC T₂ b₁]
        ring
      · have hnot : ¬ (insert h T) ∩ A = (insert h T) ∩ B := fun hm ↦ hbb (hcapIns_iff.mp hm).2
        simp only [hnot, ↓reduceIte, hcap, hbb, mul_zero]
    · have hnot : ¬ (insert h T) ∩ A = (insert h T) ∩ B := fun hm ↦ hcap (hcapIns_iff.mp hm).1
      simp only [hnot, ↓reduceIte, hcap, zero_mul]

private lemma partialCouplingConv_le_insert [Finite H] [DecidableEq H]
    {T : Finset H} {h : H} (hhT : h ∉ T)
    (p : H → unitInterval) {f g : Finset H → ℝ} (hf : Monotone f) (hg : Monotone g) :
    partialCouplingConv p f g T ≤ partialCouplingConv p f g (insert h T) := by
  have := Fintype.ofFinite H
  let H' := {x : H // x ≠ h}
  let lift : Finset H' → Finset H := fun U ↦ U.map (Function.Embedding.subtype _)
  let T' : Finset H' := T.subtype (· ≠ h)
  let p' : H' → unitInterval := fun x ↦ p x.1
  let e : Finset H' × Bool ≃ Finset H := (splitFinsetAt h).symm
  rw [partialCouplingConv_eq_sum, partialCouplingConv_eq_sum]
  rw [← Fintype.sum_equiv e (fun z₁ ↦ ∑ S₂ : Finset H,
      partialCouplingWeight p T (e z₁) S₂ * (f (e z₁) * g S₂)) _ (fun _ ↦ rfl)]
  rw [← Fintype.sum_equiv e (fun z₁ ↦ ∑ S₂ : Finset H,
      partialCouplingWeight p (insert h T) (e z₁) S₂ * (f (e z₁) * g S₂)) _ (fun _ ↦ rfl)]
  have hinner : ∀ z₁ : Finset H' × Bool,
      (∑ S₂ : Finset H, partialCouplingWeight p T (e z₁) S₂ * (f (e z₁) * g S₂)) =
        ∑ T₂ : Finset H', ∑ b₂ : Bool,
          partialCouplingWeight p T (e z₁) (e (T₂, b₂)) * (f (e z₁) * g (e (T₂, b₂))) := by
    intro z₁
    rw [← Fintype.sum_equiv e
      (fun z₂ ↦ partialCouplingWeight p T (e z₁) (e z₂) * (f (e z₁) * g (e z₂)))
      _ (fun _ ↦ rfl), Fintype.sum_prod_type]
  have hinner2 : ∀ z₁ : Finset H' × Bool,
      (∑ S₂ : Finset H, partialCouplingWeight p (insert h T) (e z₁) S₂ * (f (e z₁) * g S₂)) =
        ∑ T₂ : Finset H', ∑ b₂ : Bool,
          partialCouplingWeight p (insert h T) (e z₁) (e (T₂, b₂)) *
            (f (e z₁) * g (e (T₂, b₂))) := by
    intro z₁
    rw [← Fintype.sum_equiv e
      (fun z₂ ↦ partialCouplingWeight p (insert h T) (e z₁) (e z₂) * (f (e z₁) * g (e z₂)))
      _ (fun _ ↦ rfl), Fintype.sum_prod_type]
  simp_rw [hinner, hinner2, Fintype.sum_prod_type]
  conv_lhs =>
    arg 2; ext T₁; rw [Fintype.sum_bool]
  conv_rhs =>
    arg 2; ext T₁; rw [Fintype.sum_bool]
  simp_rw [← sum_add_distrib]
  refine sum_le_sum fun T₁ _ ↦ sum_le_sum fun T₂ _ ↦ ?_
  simp only [Fintype.sum_bool]
  have hs_tt := partialCouplingWeight_splitAt hhT p T₁ T₂ true true
  have hs_tf := partialCouplingWeight_splitAt hhT p T₁ T₂ true false
  have hs_ft := partialCouplingWeight_splitAt hhT p T₁ T₂ false true
  have hs_ff := partialCouplingWeight_splitAt hhT p T₁ T₂ false false
  rw [hs_tt.1, hs_tf.1, hs_ft.1, hs_ff.1, hs_tt.2, hs_tf.2, hs_ft.2, hs_ff.2]
  simp only [↓reduceIte, Bool.true_eq_false, Bool.false_eq_true, mul_zero, zero_mul, add_zero,
    zero_add]
  have he_t1 : (splitFinsetAt h).symm (T₁, true) = insert h (lift T₁) := rfl
  have he_f1 : (splitFinsetAt h).symm (T₁, false) = lift T₁ := rfl
  have he_t2 : (splitFinsetAt h).symm (T₂, true) = insert h (lift T₂) := rfl
  have he_f2 : (splitFinsetAt h).symm (T₂, false) = lift T₂ := rfl
  rw [he_t1, he_f1, he_t2, he_f2]
  have hw0 : 0 ≤ partialCouplingWeight p' T' T₁ T₂ :=
    partialCouplingWeight_nonneg p' T' T₁ T₂
  have ha : 0 ≤ f (insert h (lift T₁)) - f (lift T₁) :=
    sub_nonneg.mpr (hf (subset_insert h (lift T₁)))
  have hb : 0 ≤ g (insert h (lift T₂)) - g (lift T₂) :=
    sub_nonneg.mpr (hg (subset_insert h (lift T₂)))
  have hdiff :
      (partialCouplingWeight p' T' T₁ T₂ * (p h : ℝ) *
          (f (insert h (lift T₁)) * g (insert h (lift T₂))) +
        partialCouplingWeight p' T' T₁ T₂ * (1 - (p h : ℝ)) *
          (f (lift T₁) * g (lift T₂))) -
        ((partialCouplingWeight p' T' T₁ T₂ * ((p h : ℝ) * (p h : ℝ)) *
            (f (insert h (lift T₁)) * g (insert h (lift T₂))) +
          partialCouplingWeight p' T' T₁ T₂ * ((p h : ℝ) * (1 - (p h : ℝ))) *
            (f (insert h (lift T₁)) * g (lift T₂))) +
          (partialCouplingWeight p' T' T₁ T₂ * ((1 - (p h : ℝ)) * (p h : ℝ)) *
              (f (lift T₁) * g (insert h (lift T₂))) +
            partialCouplingWeight p' T' T₁ T₂ * ((1 - (p h : ℝ)) * (1 - (p h : ℝ))) *
              (f (lift T₁) * g (lift T₂)))) =
        partialCouplingWeight p' T' T₁ T₂ *
          ((p h : ℝ) * (1 - (p h : ℝ)) * (f (insert h (lift T₁)) - f (lift T₁)) *
            (g (insert h (lift T₂)) - g (lift T₂))) := by
    ring
  have hnonneg : 0 ≤ partialCouplingWeight p' T' T₁ T₂ *
      ((p h : ℝ) * (1 - (p h : ℝ)) * (f (insert h (lift T₁)) - f (lift T₁)) *
        (g (insert h (lift T₂)) - g (lift T₂))) :=
    mul_nonneg hw0 (mul_nonneg (mul_nonneg
      (mul_nonneg (p h).2.1 (sub_nonneg.mpr (p h).2.2)) ha) hb)
  dsimp only [p', T'] at hw0 hdiff hnonneg
  linarith [hdiff, hnonneg]

/-- **Convolution monotonicity theorem** (Dubey–Sahi–Wang): if
$f, g : \mathcal{P}(H) \to \mathbb{R}$ are monotone nondecreasing functions (without any
nonnegativity assumption), then their partial-coupling convolution $f \star_p g$ is also monotone
nondecreasing on $\mathcal{P}(H)$. -/
theorem partialCouplingConv_monotone [Finite H] (p : H → unitInterval) {f g : Finset H → ℝ}
    (hf : Monotone f) (hg : Monotone g) :
    Monotone (partialCouplingConv p f g) := by
  classical
  intro T S hTS
  have haux : ∀ (U : Finset H), Disjoint T U →
      partialCouplingConv p f g T ≤ partialCouplingConv p f g (T ∪ U) := by
    intro U hdisj
    induction U using Finset.induction with
    | empty => simp
    | insert a U ha ih =>
      have hdisjU : Disjoint T U := hdisj.mono_right (subset_insert a U)
      have haT : a ∉ T := fun h ↦ (disjoint_left.mp hdisj h) (mem_insert_self a U)
      have haTU : a ∉ T ∪ U := by simp [haT, ha]
      rw [union_insert]
      exact (ih hdisjU).trans (partialCouplingConv_le_insert haTU p hf hg)
  have hdiff : T ∪ (S \ T) = S := union_sdiff_of_subset hTS
  simpa only [hdiff] using haux (S \ T) disjoint_sdiff_self_right

/-- **Finite Harris correlation inequality**: for any monotone nondecreasing $f, g : \mathcal{P}(H)
\to \mathbb{R}$, $\mathbb{E}_p[f]\,\mathbb{E}_p[g] \le \mathbb{E}_p[fg]$. -/
theorem finsetBernoulliExpect_mul_ge_of_monotone [Finite H] (p : H → unitInterval)
    {f g : Finset H → ℝ} (hf : Monotone f) (hg : Monotone g) :
    finsetBernoulliExpect p f * finsetBernoulliExpect p g ≤
      finsetBernoulliExpect p (fun S ↦ f S * g S) := by
  have := Fintype.ofFinite H
  rw [← partialCouplingConv_empty p f g, ← partialCouplingConv_univ p f g]
  exact partialCouplingConv_monotone p hf hg (empty_subset univ)

private lemma monotone_and_nonneg_prod {ι : Type*} (B : Finset ι) {f : ι → Finset H → ℝ}
    (hf0 : ∀ i ∈ B, ∀ S, 0 ≤ f i S) (hf : ∀ i ∈ B, Monotone (f i)) :
    (∀ S, 0 ≤ ∏ i ∈ B, f i S) ∧ Monotone (fun S ↦ ∏ i ∈ B, f i S) :=
  ⟨fun S ↦ prod_nonneg fun i hi ↦ hf0 i hi S, fun _ _ hST ↦
    prod_le_prod₀ (fun i hi ↦ hf0 i hi _) (fun i hi ↦ hf i hi hST)⟩

private lemma prod_finsetBernoulliExpect_le_biUnion [Finite H] {ι : Type*} [DecidableEq ι]
    (p : H → unitInterval) (f : ι → Finset H → ℝ)
    (hf0 : ∀ i S, 0 ≤ f i S) (hf : ∀ i, Monotone (f i)) (ℬ : Finset (Finset ι))
    (hdisj : (ℬ : Set (Finset ι)).PairwiseDisjoint id) :
    ∏ B ∈ ℬ, finsetBernoulliExpect p (fun S ↦ ∏ i ∈ B, f i S) ≤
      finsetBernoulliExpect p (fun S ↦ ∏ i ∈ ℬ.biUnion id, f i S) := by
  induction ℬ using Finset.induction with
  | empty => simp
  | insert B ℬ hB ih =>
    have hdisj_sub : (ℬ : Set (Finset ι)).PairwiseDisjoint id :=
      hdisj.subset (coe_subset.mpr (subset_insert B ℬ))
    have hdisj_B : Disjoint B (ℬ.biUnion id) := by
      rw [disjoint_biUnion_right]
      intro C hC
      have hne : B ≠ C := fun h ↦ hB (h ▸ hC)
      exact hdisj (mem_coe.mpr (mem_insert_self B ℬ)) (mem_coe.mpr (mem_insert_of_mem hC)) hne
    have hmB := monotone_and_nonneg_prod B (fun i _ ↦ hf0 i) (fun i _ ↦ hf i)
    have hmU := monotone_and_nonneg_prod (ℬ.biUnion id) (fun i _ ↦ hf0 i) (fun i _ ↦ hf i)
    have hexp_B : 0 ≤ finsetBernoulliExpect p (fun S ↦ ∏ i ∈ B, f i S) :=
      finsetBernoulliExpect_nonneg p hmB.1
    rw [prod_insert hB, biUnion_insert, id_eq]
    have hprod_split : (fun S ↦ ∏ i ∈ B ∪ ℬ.biUnion id, f i S) =
        fun S ↦ (∏ i ∈ B, f i S) * (∏ i ∈ ℬ.biUnion id, f i S) := by
      ext S; exact prod_union hdisj_B
    rw [hprod_split]
    exact (mul_le_mul_of_nonneg_left (ih hdisj_sub) hexp_B).trans
      (finsetBernoulliExpect_mul_ge_of_monotone p hmB.2 hmU.2)

/-- **Partition coarsening correlation inequality**: for a finite family of nonnegative monotone
functions $f : \iota \to \mathcal{P}(H) \to \mathbb{R}$ and finite partitions $\pi' \le \pi$ of
$\iota$, $\prod_{B \in \pi'} \mathbb{E}_p[\prod_{i \in B} f_i] \le
\prod_{A \in \pi} \mathbb{E}_p[\prod_{i \in A} f_i]$. -/
theorem prod_finsetBernoulliExpect_mono_finpartition [Finite H] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (p : H → unitInterval) (f : ι → Finset H → ℝ)
    (hf0 : ∀ i S, 0 ≤ f i S) (hf : ∀ i, Monotone (f i))
    {π' π : Finpartition (univ : Finset ι)} (hle : π' ≤ π) :
    ∏ B ∈ π'.parts, finsetBernoulliExpect p (fun S ↦ ∏ i ∈ B, f i S) ≤
      ∏ A ∈ π.parts, finsetBernoulliExpect p (fun S ↦ ∏ i ∈ A, f i S) := by
  have hcover : π.parts.biUnion (fun A ↦ π'.parts.filter (· ⊆ A)) = π'.parts := by
    ext B
    simp only [mem_biUnion, mem_filter]
    exact ⟨fun ⟨_, _, hB, _⟩ ↦ hB, fun hB ↦ let ⟨A, hA, hBA⟩ := hle hB; ⟨A, hA, hB, hBA⟩⟩
  have hdisj : (π.parts : Set (Finset ι)).PairwiseDisjoint (fun A ↦ π'.parts.filter (· ⊆ A)) := by
    intro A₁ hA₁ A₂ hA₂ hne
    rw [Function.onFun, disjoint_left]
    intro B h1 h2
    obtain ⟨hB, hBA₁⟩ := mem_filter.mp h1
    obtain ⟨_, hBA₂⟩ := mem_filter.mp h2
    obtain ⟨x, hx⟩ := π'.nonempty_of_mem_parts hB
    exact hne (π.eq_of_mem_parts hA₁ hA₂ (hBA₁ hx) (hBA₂ hx))
  conv_lhs => rw [← hcover, prod_biUnion hdisj]
  refine prod_le_prod₀ (fun A _ ↦ prod_nonneg fun B _ ↦
    finsetBernoulliExpect_nonneg p fun S ↦ prod_nonneg fun i _ ↦ hf0 i S) fun A hA ↦ ?_
  have hsub := prod_finsetBernoulliExpect_le_biUnion p f hf0 hf (π'.parts.filter (· ⊆ A))
    (π'.supIndep.pairwiseDisjoint.subset (coe_subset.mpr (filter_subset _ _)))
  rwa [Finpartition.le_iff_eq_biUnion.mp hle A hA] at hsub

end MonotonicityAndHarris

/-! ### 4. Nontrivial positive and sharpness witnesses on `Fin 2` and `Fin 3` -/

section Witnesses

private lemma bernoulliSubsetWeight_fin2_half (S : Finset (Fin 2)) :
    bernoulliSubsetWeight (fun _ : Fin 2 ↦ ⟨1 / 2, by norm_num, by norm_num⟩) univ S = 1 / 4 := by
  rw [bernoulliSubsetWeight_eq_prod, Fin.prod_univ_two]
  by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S <;> simp [h0, h1] <;> norm_num

private lemma finsetBernoulliExpect_fin2_half (f : Finset (Fin 2) → ℝ) :
    finsetBernoulliExpect (fun _ : Fin 2 ↦ ⟨1 / 2, by norm_num, by norm_num⟩) f =
      (f ∅ + f {0} + f {1} + f {0, 1}) / 4 := by
  have huniv : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by decide
  rw [finsetBernoulliExpect_eq_sum, huniv]
  simp only [bernoulliSubsetWeight_fin2_half]
  rw [sum_insert (by decide), sum_insert (by decide), sum_pair (by decide)]
  ring

/-- Nontrivial positive witness on `Fin 2`: at uniform density $p = 1/2$, indicator functions of
$\{0, 1\} \subseteq S$ and $0 \in S$ are monotone and yield strict increase
$(f \star_p g)(\emptyset) = 1/8 < 1/4 = (f \star_p g)(\{0, 1\})$. -/
theorem exists_nontrivial_strict_partialCouplingConv :
    ∃ (p : Fin 2 → unitInterval) (f g : Finset (Fin 2) → ℝ),
      Monotone f ∧ Monotone g ∧
        partialCouplingConv p f g ∅ < partialCouplingConv p f g Finset.univ := by
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let p : Fin 2 → unitInterval := fun _ ↦ half
  let f : Finset (Fin 2) → ℝ := fun S ↦ if (0 : Fin 2) ∈ S ∧ (1 : Fin 2) ∈ S then 1 else 0
  let g : Finset (Fin 2) → ℝ := fun S ↦ if (0 : Fin 2) ∈ S then 1 else 0
  refine ⟨p, f, g, ?_, ?_, ?_⟩
  · intro S T hST
    by_cases h0 : (0 : Fin 2) ∈ S ∧ (1 : Fin 2) ∈ S
    · simp [f, h0, hST h0.1, hST h0.2]
    · by_cases h0' : (0 : Fin 2) ∈ T ∧ (1 : Fin 2) ∈ T <;> simp [f, h0, h0']
  · intro S T hST
    by_cases h0 : (0 : Fin 2) ∈ S
    · simp [g, h0, hST h0]
    · by_cases h0' : (0 : Fin 2) ∈ T <;> simp [g, h0, h0']
  · rw [partialCouplingConv_empty, partialCouplingConv_univ]
    simp only [p, half, finsetBernoulliExpect_fin2_half, f, g]
    norm_num

/-- Negative sharpness witness on `Fin 2`: `partialCouplingConv p f g` need not be monotone if one
factor is antitone rather than monotone. -/
theorem exists_nontrivial_nonmonotone_partialCouplingConv :
    ∃ (p : Fin 2 → unitInterval) (f g : Finset (Fin 2) → ℝ),
      Monotone f ∧ Antitone g ∧ ¬ Monotone (partialCouplingConv p f g) := by
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let p : Fin 2 → unitInterval := fun _ ↦ half
  let f : Finset (Fin 2) → ℝ := fun S ↦ if (0 : Fin 2) ∈ S then 1 else 0
  let g : Finset (Fin 2) → ℝ := fun S ↦ if (0 : Fin 2) ∈ S then 0 else 1
  refine ⟨p, f, g, ?_, ?_, fun hmono ↦ ?_⟩
  · intro S T hST
    by_cases h0 : (0 : Fin 2) ∈ S
    · simp [f, h0, hST h0]
    · by_cases h0' : (0 : Fin 2) ∈ T <;> simp [f, h0, h0']
  · intro S T hST
    by_cases h0 : (0 : Fin 2) ∈ T
    · simp only [g, h0, ↓reduceIte]
      by_cases h0' : (0 : Fin 2) ∈ S <;> simp [h0']
    · have h0' : (0 : Fin 2) ∉ S := fun hs ↦ h0 (hST hs)
      simp [g, h0, h0']
  · have hle := hmono (empty_subset (univ : Finset (Fin 2)))
    rw [partialCouplingConv_empty, partialCouplingConv_univ] at hle
    simp only [p, half, finsetBernoulliExpect_fin2_half, f, g] at hle
    norm_num at hle

/-- Negative sharpness witness on `Fin 3` and `Fin 2`: partition coarsening monotonicity fails if
nonnegativity of `f` is dropped (even when every `f i` is monotone). -/
theorem exists_nontrivial_prod_finpartition_neg_witness :
    ∃ (p : Fin 2 → unitInterval) (f : Fin 3 → Finset (Fin 2) → ℝ)
      (π' π : Finpartition (univ : Finset (Fin 3))),
      (∀ i, Monotone (f i)) ∧ π' < π ∧
        ∏ A ∈ π.parts, finsetBernoulliExpect p (fun S ↦ ∏ i ∈ A, f i S) <
          ∏ B ∈ π'.parts, finsetBernoulliExpect p (fun S ↦ ∏ i ∈ B, f i S) := by
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let p : Fin 2 → unitInterval := fun _ ↦ half
  let ind0 : Finset (Fin 2) → ℝ := fun S ↦ if (0 : Fin 2) ∈ S then 1 else 0
  let f : Fin 3 → Finset (Fin 2) → ℝ := fun i S ↦ if i = 2 then -1 else ind0 S
  let π' : Finpartition (univ : Finset (Fin 3)) := ⊥
  have h0 : ({0} : Finset (Fin 3)) ∈ π'.parts :=
    Finpartition.mem_bot_iff.mpr ⟨0, mem_univ 0, rfl⟩
  have h1 : ({1} : Finset (Fin 3)) ∈ π'.parts :=
    Finpartition.mem_bot_iff.mpr ⟨1, mem_univ 1, rfl⟩
  have hne : ({0} : Finset (Fin 3)) ≠ {1} := by decide
  let π := π'.mergeParts h0 h1
  refine ⟨p, f, π', π, fun i S T hST ↦ ?_, π'.lt_mergeParts h0 h1 hne, ?_⟩
  · by_cases hi : i = 2
    · simp [f, hi]
    · by_cases h0S : (0 : Fin 2) ∈ S
      · simp [f, hi, ind0, h0S, hST h0S]
      · by_cases h0T : (0 : Fin 2) ∈ T <;> simp [f, hi, ind0, h0S, h0T]
  · have hex_ind : finsetBernoulliExpect p ind0 = 1 / 2 := by
      simp only [p, half, finsetBernoulliExpect_fin2_half, ind0]
      norm_num
    have hparts_bot : π'.parts = {({0} : Finset (Fin 3)), {1}, {2}} := by decide
    have hparts_pi : π.parts = {({0, 1} : Finset (Fin 3)), {2}} := by
      rw [Finpartition.parts_mergeParts, hparts_bot]
      decide
    have hpi'_prod :
        ∏ B ∈ π'.parts, finsetBernoulliExpect p (fun S ↦ ∏ i ∈ B, f i S) = -1 / 4 := by
      rw [hparts_bot]
      have ha :
          ({0} : Finset (Fin 3)) ∉ ({({1} : Finset (Fin 3)), {2}} : Finset (Finset (Fin 3))) := by
        decide
      have hb : ({1} : Finset (Fin 3)) ≠ ({2} : Finset (Fin 3)) := by decide
      rw [Finset.prod_insert ha, Finset.prod_pair hb]
      have hf0 : finsetBernoulliExpect p (fun S ↦ f 0 S) = 1 / 2 := by
        simpa [f] using hex_ind
      have hf1 : finsetBernoulliExpect p (fun S ↦ f 1 S) = 1 / 2 := by
        simpa [f] using hex_ind
      have hf2 : finsetBernoulliExpect p (fun S ↦ f 2 S) = -1 := by
        simp [f]
      simp only [prod_singleton, hf0, hf1, hf2]
      norm_num
    have hpi_prod :
        ∏ A ∈ π.parts, finsetBernoulliExpect p (fun S ↦ ∏ i ∈ A, f i S) = -1 / 2 := by
      rw [hparts_pi, Finset.prod_pair (by decide : ({0, 1} : Finset (Fin 3)) ≠ {2})]
      have h01 : (fun S ↦ ∏ i ∈ ({0, 1} : Finset (Fin 3)), f i S) = ind0 := by
        ext S
        rw [Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1)]
        by_cases h0S : (0 : Fin 2) ∈ S <;> simp [f, ind0, h0S]
      have h2 : (fun S ↦ ∏ i ∈ ({2} : Finset (Fin 3)), f i S) = fun _ ↦ (-1 : ℝ) := by
        ext S; simp [f]
      rw [h01, h2, hex_ind, finsetBernoulliExpect_const]
      norm_num
    rw [hpi'_prod, hpi_prod]
    norm_num

end Witnesses

end ProbabilityTheory
