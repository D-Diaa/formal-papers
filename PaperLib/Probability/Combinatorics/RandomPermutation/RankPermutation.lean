module

public import PaperLib.Probability.Combinatorics.RandomPermutation.LinearStat
public import PaperLib.Statistics.Nonparametric.EmpiricalCdf
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# Sample Rank Permutations, Relative Rank Uniformity, and Empirical Grade Sums

Nonparametric rank-permutation infrastructure connecting continuous i.i.d. real samples to the
uniform measure `Equiv.Perm.uniformMeasure (Fin n)`:

1. **Sample rank and relative rank permutations (`ProbabilityTheory.sampleRankPerm`,
   `ProbabilityTheory.relRankPerm`)**: definitions via `(Tuple.sort x)⁻¹`, Borel measurability on
   `Fin n → ℝ`, equivariance under right coordinate permutation on injective tuples, and exact
   evaluation of `empiricalCdfOfFintype x (x i)` as `((sampleRankPerm x i : ℕ) + 1) / n`.
2. **Atomless i.i.d. uniformity**: almost-sure injectivity of independent atomless coordinates,
   exact `Equiv.Perm.uniformMeasure (Fin n)` law of `sampleRankPerm`, exact uniformity of the
   bivariate relative rank permutation `relRankPerm` under coordinatewise independence, and
   almost-sure reduction of bivariate empirical-CDF sums to grid sums indexed by `relRankPerm`.

## Main declarations

- `ProbabilityTheory.sampleRankPerm`, `ProbabilityTheory.relRankPerm`,
  `ProbabilityTheory.measurable_sampleRankPerm`, `ProbabilityTheory.measurable_relRankPerm`.
- `ProbabilityTheory.empiricalCdfOfFintype_self_eq_sampleRankPerm`,
  `ProbabilityTheory.sampleRankPerm_comp_perm_of_injective`,
  `ProbabilityTheory.sum_empiricalCdfOfFintype_eq_sum_relRankPerm`.
- `ProbabilityTheory.ae_injective_of_iIndepFun_hasLaw`,
  `ProbabilityTheory.hasLaw_sampleRankPerm`, `ProbabilityTheory.hasLaw_relRankPerm`,
  `ProbabilityTheory.ae_sum_empiricalCdfOfFintype_eq_sum_relRankPerm_of_ae_injective`,
  `ProbabilityTheory.ae_sum_empiricalCdfOfFintype_eq_sum_relRankPerm`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Finset ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. Deterministic Sample Rank and Relative Rank Permutations -/

section DeterministicRanks

/-- The $0$-indexed sample rank permutation $\sigma_x = (\mathrm{Tuple.sort}\,x)^{-1} \in
\mathrm{Perm}(\mathrm{Fin}\,n)$ of a real tuple $x : \mathrm{Fin}\,n \to \mathbb{R}$, sending each
sample index $i$ to the sorted position of $x_i$ (breaking ties stably by index order). -/
def sampleRankPerm {n : ℕ} (x : Fin n → ℝ) : Equiv.Perm (Fin n) :=
  (Tuple.sort x)⁻¹

/-- Definitional unfolding of `ProbabilityTheory.sampleRankPerm`. -/
theorem sampleRankPerm_def {n : ℕ} (x : Fin n → ℝ) :
    sampleRankPerm x = (Tuple.sort x)⁻¹ :=
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.sampleRankPerm`. -/
@[simp, grind =]
theorem sampleRankPerm_apply {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    sampleRankPerm x i = (Tuple.sort x).symm i :=
  rfl

/-- The bivariate relative rank permutation $\pi_{x, y} = \sigma_y \cdot \sigma_x^{-1} \in
\mathrm{Perm}(\mathrm{Fin}\,n)$ sending the $0$-indexed $x$-rank of observation $i$ to its
$0$-indexed $y$-rank. -/
def relRankPerm {n : ℕ} (x y : Fin n → ℝ) : Equiv.Perm (Fin n) :=
  sampleRankPerm y * (sampleRankPerm x)⁻¹

/-- Definitional unfolding of `ProbabilityTheory.relRankPerm`. -/
theorem relRankPerm_def {n : ℕ} (x y : Fin n → ℝ) :
    relRankPerm x y = sampleRankPerm y * (sampleRankPerm x)⁻¹ :=
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.relRankPerm` at rank $r \in \mathrm{Fin}\,n$. -/
@[simp, grind =]
theorem relRankPerm_apply {n : ℕ} (x y : Fin n → ℝ) (r : Fin n) :
    relRankPerm x y r = (Tuple.sort y).symm (Tuple.sort x r) := by
  rw [relRankPerm_def, sampleRankPerm_def, sampleRankPerm_def, inv_inv, Equiv.Perm.mul_apply,
    Equiv.Perm.coe_inv]

/-- Applying `relRankPerm x y` to the $x$-rank `sampleRankPerm x i` recovers the $y$-rank
`sampleRankPerm y i`. -/
theorem relRankPerm_apply_sampleRankPerm {n : ℕ} (x y : Fin n → ℝ) (i : Fin n) :
    relRankPerm x y (sampleRankPerm x i) = sampleRankPerm y i := by
  simp

private lemma measurableSet_preimage_sampleRankPerm_singleton {n : ℕ}
    (σ : Equiv.Perm (Fin n)) :
    MeasurableSet (sampleRankPerm ⁻¹' ({σ} : Set (Equiv.Perm (Fin n)))) := by
  have heq : sampleRankPerm ⁻¹' ({σ} : Set (Equiv.Perm (Fin n))) =
      (⋂ p : Fin n × Fin n,
          {x : Fin n → ℝ | p.1 ≤ p.2 → x (σ.symm p.1) ≤ x (σ.symm p.2)}) ∩
        ⋂ p : Fin n × Fin n,
          ({x : Fin n → ℝ | x p.1 = x p.2}ᶜ ∪
            {x : Fin n → ℝ | p.1 ≤ p.2 ↔ σ p.1 ≤ σ p.2}) := by
    ext x
    have hiff : sampleRankPerm x = σ ↔ Monotone (x ∘ ⇑σ⁻¹) ∧ IsStable x ⇑σ⁻¹ := by
      rw [sampleRankPerm_def, inv_eq_iff_eq_inv, eq_comm, Tuple.eq_sort_iff]
    rw [Set.mem_preimage, Set.mem_singleton_iff, hiff, Tuple.isStable_iff]
    simp only [Equiv.Perm.coe_inv, inv_inv, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff]
    constructor
    · rintro ⟨hmono, hstab⟩
      refine ⟨fun p hp ↦ hmono hp, fun p ↦ ?_⟩
      by_cases hxp : x p.1 = x p.2
      · exact Or.inr (hstab hxp)
      · exact Or.inl hxp
    · rintro ⟨hmono, hstab⟩
      refine ⟨fun i j hij ↦ hmono (i, j) hij, fun i j hxij ↦ ?_⟩
      rcases hstab (i, j) with hne | hord
      · exact absurd hxij hne
      · exact hord
  rw [heq]
  refine MeasurableSet.inter (MeasurableSet.iInter fun p ↦ ?_) (MeasurableSet.iInter fun p ↦ ?_)
  · by_cases hp : p.1 ≤ p.2
    · simp only [hp, true_implies]
      exact measurableSet_le (measurable_pi_apply _) (measurable_pi_apply _)
    · simp [hp]
  · exact (measurableSet_eq_fun (measurable_pi_apply p.1) (measurable_pi_apply p.2)).compl.union
      (MeasurableSet.const _)

/-- Borel measurability of `sampleRankPerm` from `Fin n → ℝ` into `Equiv.Perm (Fin n)`. -/
theorem measurable_sampleRankPerm {n : ℕ} :
    Measurable (sampleRankPerm (n := n)) :=
  measurable_to_countable' measurableSet_preimage_sampleRankPerm_singleton

/-- Borel measurability of `relRankPerm` on `(Fin n → ℝ) × (Fin n → ℝ)` into
`Equiv.Perm (Fin n)`. -/
theorem measurable_relRankPerm {n : ℕ} :
    Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ relRankPerm p.1 p.2) :=
  (measurable_of_finite (fun q : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) ↦ q.1 * q.2⁻¹)).comp
    ((measurable_sampleRankPerm.comp measurable_snd).prodMk
      (measurable_sampleRankPerm.comp measurable_fst))

/-- On an injective sample $x : \mathrm{Fin}\,n \to \mathbb{R}$ ($n \ge 1$), evaluating the
empirical distribution function $\hat{F}_x$ at $x_i$ yields the normalized $1$-indexed rank
$((\sigma_x(i) : \mathbb{N}) + 1) / n$. -/
theorem empiricalCdfOfFintype_self_eq_sampleRankPerm {n : ℕ} [NeZero n]
    {x : Fin n → ℝ} (hinj : Function.Injective x) (i : Fin n) :
    empiricalCdfOfFintype x (x i) = (((sampleRankPerm x i : ℕ) : ℝ) + 1) / (n : ℝ) := by
  rw [empiricalCdfOfFintype_apply, Fintype.card_fin]
  have hsum : (∑ k : Fin n, (Set.Iic (x i)).indicator (1 : ℝ → ℝ) (x k)) =
      (#(Finset.univ.filter fun k : Fin n ↦ x k ≤ x i) : ℝ) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : x k ≤ x i <;> simp [hk]
  have hcard_sort : #(Finset.univ.filter fun k : Fin n ↦ x k ≤ x i) =
      #(Finset.univ.filter fun k : Fin n ↦ (x ∘ Tuple.sort x) k ≤ x i) :=
    Finset.card_equiv (Tuple.sort x).symm fun k ↦ by simp
  set r : Fin n := sampleRankPerm x i
  have hxr : (x ∘ Tuple.sort x) r = x i := by
    simp [r]
  have hstrict : StrictMono (x ∘ Tuple.sort x) :=
    (Tuple.monotone_sort x).strictMono_of_injective (hinj.comp (Tuple.sort x).injective)
  have hfilter : (Finset.univ.filter fun k : Fin n ↦ (x ∘ Tuple.sort x) k ≤ x i) =
      Finset.Iic r := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic, ← hxr]
    exact hstrict.le_iff_le
  rw [hsum, hcard_sort, hfilter, Fin.card_Iic, Nat.cast_add, Nat.cast_one, inv_mul_eq_div]

/-- Right-equivariance of `sampleRankPerm` on injective tuples: permuting the coordinates of an
injective tuple $x : \mathrm{Fin}\,n \to \mathbb{R}$ by $\tau \in \mathrm{Perm}(\mathrm{Fin}\,n)$
right-multiplies `sampleRankPerm x` by $\tau$. -/
theorem sampleRankPerm_comp_perm_of_injective {n : ℕ} {x : Fin n → ℝ}
    (hinj : Function.Injective x) (τ : Equiv.Perm (Fin n)) :
    sampleRankPerm (x ∘ τ) = sampleRankPerm x * τ := by
  have hcomp : x ∘ ⇑(τ * Tuple.sort (x ∘ τ)) = x ∘ ⇑(Tuple.sort x) := by
    simpa only [Equiv.Perm.coe_mul, Function.comp_assoc] using
      Tuple.comp_perm_comp_sort_eq_comp_sort (f := x) (σ := τ)
  have hmul : τ * Tuple.sort (x ∘ τ) = Tuple.sort x :=
    DFunLike.coe_injective (hinj.comp_left hcomp)
  have hsort : Tuple.sort (x ∘ τ) = τ⁻¹ * Tuple.sort x :=
    eq_inv_mul_of_mul_eq hmul
  rw [sampleRankPerm_def, sampleRankPerm_def, hsort, mul_inv_rev, inv_inv]

/-- Deterministic bivariate empirical-grade sum identity: whenever $x, y : \mathrm{Fin}\,n \to
\mathbb{R}$ ($n \ge 1$) are both injective, summing $G(\hat{F}_x(x_i), \hat{F}_y(y_i))$ over
$i \in \mathrm{Fin}\,n$ equals summing $G((r + 1) / n, (\pi_{x, y}(r) + 1) / n)$ over
$r \in \mathrm{Fin}\,n$. -/
theorem sum_empiricalCdfOfFintype_eq_sum_relRankPerm {n : ℕ} [NeZero n]
    {x y : Fin n → ℝ} (hx : Function.Injective x) (hy : Function.Injective y)
    (G : ℝ → ℝ → ℝ) :
    (∑ i : Fin n, G (empiricalCdfOfFintype x (x i)) (empiricalCdfOfFintype y (y i))) =
      ∑ r : Fin n, G ((((r : ℕ) : ℝ) + 1) / (n : ℝ))
        ((((relRankPerm x y r : ℕ) : ℝ) + 1) / (n : ℝ)) := by
  have hterm (i : Fin n) :
      G (empiricalCdfOfFintype x (x i)) (empiricalCdfOfFintype y (y i)) =
        G ((((sampleRankPerm x i : ℕ) : ℝ) + 1) / (n : ℝ))
          ((((relRankPerm x y (sampleRankPerm x i) : ℕ) : ℝ) + 1) / (n : ℝ)) := by
    rw [empiricalCdfOfFintype_self_eq_sampleRankPerm hx i,
      empiricalCdfOfFintype_self_eq_sampleRankPerm hy i, relRankPerm_apply_sampleRankPerm]
  simp_rw [hterm]
  exact Equiv.sum_comp (sampleRankPerm x) fun r : Fin n ↦
    G ((((r : ℕ) : ℝ) + 1) / (n : ℝ)) ((((relRankPerm x y r : ℕ) : ℝ) + 1) / (n : ℝ))

end DeterministicRanks

/-! ### 2. Atomless i.i.d. Uniformity of Sample and Relative Rank Permutations -/

section UniformityLaws

/-- Almost-sure injectivity of an independent real sample drawn from an atomless marginal law: if
$(X_i)_{i \in \mathrm{Fin}\,n}$ are mutually independent with common atomless law $\mu$, then
$i \mapsto X_i(\omega)$ is injective $P$-almost everywhere. -/
theorem ae_injective_of_iIndepFun_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → ℝ} {μ : Measure ℝ} [NullSingletonClass μ]
    (hind : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) μ P) :
    ∀ᵐ ω ∂P, Function.Injective (fun i ↦ X i ω) := by
  have hpair : ∀ p : {q : Fin n × Fin n // q.1 ≠ q.2}, ∀ᵐ ω ∂P, X p.1.1 ω ≠ X p.1.2 ω := by
    rintro ⟨⟨i, j⟩, hij⟩
    have _ : IsProbabilityMeasure μ := (hlaw i).isProbabilityMeasure_iff.mp inferInstance
    have hprod : HasLaw (fun ω ↦ (X i ω, X j ω)) (μ.prod μ) P :=
      (hind.indepFun hij).hasLaw_prod (hlaw i) (hlaw j)
    have hdiag : MeasurableSet {q : ℝ × ℝ | q.1 = q.2} :=
      measurableSet_eq_fun measurable_fst measurable_snd
    rw [ae_iff]
    push Not
    rw [hprod.measure_eq (p := fun q : ℝ × ℝ ↦ q.1 = q.2) hdiag, Measure.prod_apply hdiag]
    simp
  filter_upwards [eventually_all.mpr hpair] with ω hω i j hij
  by_contra hne
  exact hω ⟨⟨i, j⟩, hne⟩ hij

/-- **Uniformity of the sample rank permutation**: if $(X_i)_{i \in \mathrm{Fin}\,n}$ are mutually
independent real random variables on a probability space $(\Omega, P)$ sharing an atomless marginal
law $\mu$, then `sampleRankPerm (fun i ↦ X i ω)` has law `Equiv.Perm.uniformMeasure (Fin n)` under
$P$. -/
theorem hasLaw_sampleRankPerm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ}
    {X : Fin n → Ω → ℝ} {μ : Measure ℝ} [NullSingletonClass μ]
    (hind : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) μ P) :
    HasLaw (fun ω ↦ sampleRankPerm (fun i ↦ X i ω))
      (Equiv.Perm.uniformMeasure (Fin n)) P := by
  let R : Ω → Equiv.Perm (Fin n) := fun ω ↦ sampleRankPerm (fun i ↦ X i ω)
  have hX_ae : AEMeasurable (fun ω i ↦ X i ω) P :=
    AEMeasurable.of_eval fun i ↦ (hlaw i).aemeasurable
  have hR_ae : AEMeasurable R P := measurable_sampleRankPerm.comp_aemeasurable hX_ae
  refine ⟨hR_ae, ?_⟩
  set Q : Measure (Equiv.Perm (Fin n)) := P.map R
  have hQ_inv : ∀ τ : Equiv.Perm (Fin n), Q.map (· * τ) = Q := fun τ ↦ by
    have hpi1 : HasLaw (fun ω i ↦ X i ω) (Measure.pi fun _ : Fin n ↦ μ) P :=
      hind.hasLaw_pi hlaw
    have hpi2 : HasLaw (fun ω i ↦ X (τ i) ω) (Measure.pi fun _ : Fin n ↦ μ) P :=
      (hind.precomp τ.injective).hasLaw_pi fun i ↦ hlaw (τ i)
    have hmap_eq : (P.map fun ω i ↦ X (τ i) ω) = P.map fun ω i ↦ X i ω :=
      hpi2.map_eq.trans hpi1.map_eq.symm
    have hpush := congrArg (fun ν : Measure (Fin n → ℝ) ↦ ν.map sampleRankPerm) hmap_eq
    have hXτ_ae : AEMeasurable (fun ω i ↦ X (τ i) ω) P :=
      AEMeasurable.of_eval fun i ↦ (hlaw (τ i)).aemeasurable
    rw [AEMeasurable.map_map_of_aemeasurable measurable_sampleRankPerm.aemeasurable hXτ_ae,
      AEMeasurable.map_map_of_aemeasurable measurable_sampleRankPerm.aemeasurable hX_ae] at hpush
    have hae_eq : (sampleRankPerm ∘ fun ω i ↦ X (τ i) ω) =ᵐ[P] fun ω ↦ R ω * τ := by
      filter_upwards [ae_injective_of_iIndepFun_hasLaw hind hlaw] with ω hinj
      exact sampleRankPerm_comp_perm_of_injective hinj τ
    have hcomp_eq : (fun ω ↦ R ω * τ) = (· * τ) ∘ R := rfl
    rw [Measure.map_congr hae_eq, hcomp_eq] at hpush
    have hmul_meas : Measurable (· * τ : Equiv.Perm (Fin n) → Equiv.Perm (Fin n)) :=
      measurable_of_finite _
    rw [← AEMeasurable.map_map_of_aemeasurable hmul_meas.aemeasurable hR_ae] at hpush
    exact hpush
  have hQ_const : ∀ σ : Equiv.Perm (Fin n), Q {σ} = Q {1} := fun σ ↦ by
    calc
      Q {σ} = (Q.map (· * σ)) {σ} := by rw [hQ_inv σ]
      _ = Q ((· * σ) ⁻¹' {σ}) :=
            Measure.map_apply (measurable_of_finite _) (measurableSet_singleton σ)
      _ = Q {1} := by congr 1; ext τ; simp
  have hQ_one : Q {1} = (n.factorial : ℝ≥0∞)⁻¹ := by
    have huniv : Q Set.univ = 1 := by
      rw [Measure.map_apply_of_aemeasurable hR_ae MeasurableSet.univ, Set.preimage_univ,
        measure_univ]
    have hsum : Q Set.univ = (n.factorial : ℝ≥0∞) * Q {1} := by
      have hunion : (Set.univ : Set (Equiv.Perm (Fin n))) = ⋃ σ : Equiv.Perm (Fin n), {σ} := by
        ext σ; simp
      have hdisj : Pairwise fun σ₁ σ₂ : Equiv.Perm (Fin n) ↦
          Disjoint ({σ₁} : Set _) ({σ₂} : Set _) :=
        fun _ _ hne ↦ Set.disjoint_singleton.mpr hne
      rw [hunion, measure_iUnion hdisj fun σ ↦ measurableSet_singleton σ, tsum_fintype]
      simp_rw [hQ_const, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        nsmul_eq_mul]
    rw [hsum] at huniv
    have hfac_ne_zero : (n.factorial : ℝ≥0∞) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hfac_ne_top : (n.factorial : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
    calc
      Q {1} = (n.factorial : ℝ≥0∞)⁻¹ * ((n.factorial : ℝ≥0∞) * Q {1}) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hfac_ne_zero hfac_ne_top, one_mul]
      _ = (n.factorial : ℝ≥0∞)⁻¹ := by rw [huniv, mul_one]
  refine Measure.ext_of_singleton fun σ ↦ ?_
  rw [hQ_const σ, hQ_one, Equiv.Perm.uniformMeasure_singleton, Fintype.card_fin]

private lemma prod_uniformMeasure_map_mul_inv (n : ℕ) :
    ((Equiv.Perm.uniformMeasure (Fin n)).prod (Equiv.Perm.uniformMeasure (Fin n))).map
        (fun p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) ↦ p.1 * p.2⁻¹) =
      Equiv.Perm.uniformMeasure (Fin n) := by
  let G := Equiv.Perm (Fin n)
  let μG : Measure G := Equiv.Perm.uniformMeasure (Fin n)
  have hm : Measurable (fun p : G × G ↦ p.1 * p.2⁻¹) := measurable_of_finite _
  refine Measure.ext_of_singleton fun σ ↦ ?_
  rw [Measure.map_apply hm (measurableSet_singleton σ)]
  have hpre : (fun p : G × G ↦ p.1 * p.2⁻¹) ⁻¹' {σ} =
      ⋃ τ : G, ({σ * τ} : Set G) ×ˢ ({τ} : Set G) := by
    ext ⟨g₁, g₂⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, mul_inv_eq_iff_eq_mul, Set.mem_iUnion,
      Set.mem_prod]
    exact ⟨fun h ↦ ⟨g₂, h, rfl⟩, fun ⟨τ, h1, h2⟩ ↦ h1.trans (by rw [h2])⟩
  have hdisj : Pairwise fun τ₁ τ₂ : G ↦
      Disjoint (({σ * τ₁} : Set G) ×ˢ ({τ₁} : Set G))
        (({σ * τ₂} : Set G) ×ˢ ({τ₂} : Set G)) := by
    intro τ₁ τ₂ hne
    refine Set.disjoint_left.mpr fun ⟨g₁, g₂⟩ h1 h2 ↦ hne ?_
    exact (Set.mem_singleton_iff.mp h1.2).symm.trans (Set.mem_singleton_iff.mp h2.2)
  rw [hpre, measure_iUnion hdisj fun τ ↦
    (measurableSet_singleton (σ * τ)).prod (measurableSet_singleton τ), tsum_fintype]
  have hterm (τ : G) : (μG.prod μG) (({σ * τ} : Set G) ×ˢ ({τ} : Set G)) =
      (n.factorial : ℝ≥0∞)⁻¹ * (n.factorial : ℝ≥0∞)⁻¹ := by
    dsimp only [μG]
    rw [Measure.prod_prod, Equiv.Perm.uniformMeasure_singleton,
      Equiv.Perm.uniformMeasure_singleton, Fintype.card_fin]
  rw [Finset.sum_congr rfl fun τ _ ↦ hterm τ, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
      (ENNReal.natCast_ne_top _),
    one_mul, Equiv.Perm.uniformMeasure_singleton, Fintype.card_fin]

/-- **Uniformity of the bivariate relative rank permutation under independence**: if
$((X_i, Y_i))_{i \in \mathrm{Fin}\,n}$ are mutually independent pairs on $(\Omega, P)$ such that
$X_i$ and $Y_i$ are independent for each $i$ with atomless marginal laws $\mu$ and $\nu$, then
`relRankPerm (fun i ↦ X i ω) (fun i ↦ Y i ω)` has law `Equiv.Perm.uniformMeasure (Fin n)` under
$P$. -/
theorem hasLaw_relRankPerm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {X Y : Fin n → Ω → ℝ} {μ ν : Measure ℝ} [NullSingletonClass μ] [NullSingletonClass ν]
    (hXY_ind : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hcoord_ind : ∀ i, IndepFun (X i) (Y i) P)
    (hX : ∀ i, HasLaw (X i) μ P) (hY : ∀ i, HasLaw (Y i) ν P) :
    HasLaw (fun ω ↦ relRankPerm (fun i ↦ X i ω) (fun i ↦ Y i ω))
      (Equiv.Perm.uniformMeasure (Fin n)) P := by
  rcases eq_zero_or_pos n with rfl | hn
  · have hconst : (fun ω : Ω ↦ relRankPerm (fun i : Fin 0 ↦ X i ω) (fun i : Fin 0 ↦ Y i ω)) =
        fun _ ↦ (1 : Equiv.Perm (Fin 0)) :=
      funext fun _ ↦ Subsingleton.elim _ _
    rw [hconst]
    refine ⟨aemeasurable_const, Measure.ext_of_singleton fun σ ↦ ?_⟩
    rw [Measure.map_const, measure_univ, one_smul, Subsingleton.elim σ 1,
      Measure.dirac_apply_of_mem (Set.mem_singleton 1), Equiv.Perm.uniformMeasure_singleton,
      Fintype.card_fin, Nat.factorial_zero, Nat.cast_one, inv_one]
  · let i₀ : Fin n := ⟨0, hn⟩
    have _ : IsProbabilityMeasure μ := (hX i₀).isProbabilityMeasure_iff.mp inferInstance
    have _ : IsProbabilityMeasure ν := (hY i₀).isProbabilityMeasure_iff.mp inferInstance
    have hX_ind : iIndepFun X P := hXY_ind.comp (fun _ ↦ Prod.fst) (fun _ ↦ measurable_fst)
    have hY_ind : iIndepFun Y P := hXY_ind.comp (fun _ ↦ Prod.snd) (fun _ ↦ measurable_snd)
    have hZ_pi : HasLaw (fun ω i ↦ (Y i ω, X i ω)) (Measure.pi fun _ : Fin n ↦ ν.prod μ) P :=
      (hXY_ind.comp (fun _ ↦ Prod.swap) (fun _ ↦ measurable_swap)).hasLaw_pi fun i ↦
        (hcoord_ind i).symm.hasLaw_prod (hY i) (hX i)
    have hYX_prod : HasLaw (fun ω ↦ (fun i ↦ Y i ω, fun i ↦ X i ω))
        ((Measure.pi fun _ : Fin n ↦ ν).prod (Measure.pi fun _ : Fin n ↦ μ)) P :=
      (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)
        (fun _ ↦ ν) (fun _ ↦ μ)).fun_comp_hasLaw hZ_pi
    have hYX_ind : IndepFun (fun ω i ↦ Y i ω) (fun ω i ↦ X i ω) P :=
      (indepFun_iff_hasLaw_prodMk_prod (hY_ind.hasLaw_pi hY) (hX_ind.hasLaw_pi hX)).mpr hYX_prod
    have hσY : HasLaw (fun ω ↦ sampleRankPerm (fun i ↦ Y i ω))
        (Equiv.Perm.uniformMeasure (Fin n)) P :=
      hasLaw_sampleRankPerm hY_ind hY
    have hσX : HasLaw (fun ω ↦ sampleRankPerm (fun i ↦ X i ω))
        (Equiv.Perm.uniformMeasure (Fin n)) P :=
      hasLaw_sampleRankPerm hX_ind hX
    have hσσ_ind : IndepFun (fun ω ↦ sampleRankPerm (fun i ↦ Y i ω))
        (fun ω ↦ sampleRankPerm (fun i ↦ X i ω)) P :=
      hYX_ind.comp measurable_sampleRankPerm measurable_sampleRankPerm
    have hσσ_law : HasLaw
        (fun ω ↦ (sampleRankPerm (fun i ↦ Y i ω), sampleRankPerm (fun i ↦ X i ω)))
        ((Equiv.Perm.uniformMeasure (Fin n)).prod (Equiv.Perm.uniformMeasure (Fin n))) P :=
      hσσ_ind.hasLaw_prod hσY hσX
    have hmul_mp : MeasurePreserving
        (fun p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) ↦ p.1 * p.2⁻¹)
        ((Equiv.Perm.uniformMeasure (Fin n)).prod (Equiv.Perm.uniformMeasure (Fin n)))
        (Equiv.Perm.uniformMeasure (Fin n)) :=
      ⟨measurable_of_finite _, prod_uniformMeasure_map_mul_inv n⟩
    exact hmul_mp.fun_comp_hasLaw hσσ_law

/-- Almost-sure bivariate empirical-grade sum reduction under almost-sure coordinate injectivity. -/
theorem ae_sum_empiricalCdfOfFintype_eq_sum_relRankPerm_of_ae_injective
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ} [NeZero n]
    {X Y : Fin n → Ω → ℝ}
    (hX : ∀ᵐ ω ∂P, Function.Injective (fun i ↦ X i ω))
    (hY : ∀ᵐ ω ∂P, Function.Injective (fun i ↦ Y i ω)) (G : ℝ → ℝ → ℝ) :
    ∀ᵐ ω ∂P,
      (∑ i : Fin n, G (empiricalCdfOfFintype (fun k ↦ X k ω) (X i ω))
          (empiricalCdfOfFintype (fun k ↦ Y k ω) (Y i ω))) =
        ∑ r : Fin n, G ((((r : ℕ) : ℝ) + 1) / (n : ℝ))
          ((((relRankPerm (fun k ↦ X k ω) (fun k ↦ Y k ω) r : ℕ) : ℝ) + 1) / (n : ℝ)) := by
  filter_upwards [hX, hY] with ω hx hy
  exact sum_empiricalCdfOfFintype_eq_sum_relRankPerm hx hy G

/-- Almost-sure bivariate empirical-grade sum reduction for samples with mutually independent
atomless marginal coordinates (applicable both under independence and under general bivariate
dependence with continuous marginals). -/
theorem ae_sum_empiricalCdfOfFintype_eq_sum_relRankPerm
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} [NeZero n] {X Y : Fin n → Ω → ℝ} {μ ν : Measure ℝ}
    [NullSingletonClass μ] [NullSingletonClass ν]
    (hX_ind : iIndepFun X P) (hY_ind : iIndepFun Y P)
    (hX : ∀ i, HasLaw (X i) μ P) (hY : ∀ i, HasLaw (Y i) ν P) (G : ℝ → ℝ → ℝ) :
    ∀ᵐ ω ∂P,
      (∑ i : Fin n, G (empiricalCdfOfFintype (fun k ↦ X k ω) (X i ω))
          (empiricalCdfOfFintype (fun k ↦ Y k ω) (Y i ω))) =
        ∑ r : Fin n, G ((((r : ℕ) : ℝ) + 1) / (n : ℝ))
          ((((relRankPerm (fun k ↦ X k ω) (fun k ↦ Y k ω) r : ℕ) : ℝ) + 1) / (n : ℝ)) :=
  ae_sum_empiricalCdfOfFintype_eq_sum_relRankPerm_of_ae_injective
    (ae_injective_of_iIndepFun_hasLaw hX_ind hX)
    (ae_injective_of_iIndepFun_hasLaw hY_ind hY) G

end UniformityLaws

end ProbabilityTheory
