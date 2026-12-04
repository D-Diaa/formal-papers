module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Branching Transition and Product-Measure Moment Identities

This module provides product-measure moment identities for independent mean-zero coordinates up to
fourth order, together with the exact two-point nonnegative branching transition `branchStep` on
`unif01` and the symmetric Rademacher product law `radPi`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal

namespace ProbabilityTheory

/-! ### 1. Product-Measure Moment Identities -/

section ProductMoments

lemma integral_pi_mul_coord {ι : Type*} [Fintype ι]
    {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsProbabilityMeasure ν]
    (a : ι) (g : α → ℝ) (h : (ι → α) → ℝ)
    (hh_indep : ∀ u v : ι → α, (∀ i ≠ a, u i = v i) → h u = h v) :
    ∫ u, g (u a) * h u ∂(Measure.pi fun _ : ι ↦ ν) =
      (∫ x, g x ∂ν) * (∫ u, h u ∂(Measure.pi fun _ : ι ↦ ν)) := by
  classical
  let p : ι → Prop := fun x ↦ x = a
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ α) p
  have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : ι ↦ ν) p
  let huniq : Unique (Subtype p) :=
    { default := ⟨a, rfl⟩, uniq := fun ⟨_, hi⟩ ↦ Subtype.ext hi }
  have hmp₁ : MeasurePreserving
      (@MeasurableEquiv.funUnique (Subtype p) α huniq _)
      (Measure.pi fun _ : Subtype p ↦ ν) ν := by
    convert @measurePreserving_funUnique α _ ν (Subtype p) huniq
  have hnonempty : Nonempty α := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have h0 : ν Set.univ = 0 := by rw [Set.univ_eq_empty_iff.mpr hne, measure_empty]
    exact one_ne_zero (by rw [← measure_univ (μ := ν), h0])
  let a₀ : α := Classical.choice hnonempty
  let g₁ : (Subtype p → α) → ℝ := fun f ↦ g (f ⟨a, rfl⟩)
  let h₂ : ({i : ι // ¬ p i} → α) → ℝ := fun q ↦ h (e.symm (fun _ ↦ a₀, q))
  have he_symm_a : ∀ f q, (e.symm (f, q)) a = f ⟨a, rfl⟩ := fun f q ↦ by
    simp [e, p]
  have he_symm_h : ∀ f q, h (e.symm (f, q)) = h₂ q := fun f q ↦ by
    apply hh_indep
    intro i hi
    simp [e, p, hi]
  rw [← hmp.symm.integral_comp' (fun u : ι → α ↦ g (u a) * h u)]
  have hfg : (fun pq : (Subtype p → α) × ({i : ι // ¬ p i} → α) ↦
      g ((e.symm pq) a) * h (e.symm pq)) = fun pq ↦ g₁ pq.1 * h₂ pq.2 := by
    ext ⟨f, q⟩
    exact congrArg₂ (· * ·) (congrArg g (he_symm_a f q)) (he_symm_h f q)
  rw [show (fun x ↦ g ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ ↦ α) p).symm x a) *
      h ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ ↦ α) p).symm x)) =
      fun pq ↦ g₁ pq.1 * h₂ pq.2 from hfg, integral_prod_mul g₁ h₂]
  congr 1
  · have heq : g₁ = g ∘ (@MeasurableEquiv.funUnique (Subtype p) α huniq _) := by
      ext f; rfl
    rw [heq]
    have hpi : @Measure.pi (Subtype p) (fun _ ↦ α) (Subtype.fintype p) (fun _ ↦ ‹_›)
          (fun _ ↦ ν) =
        @Measure.pi (Subtype p) (fun _ ↦ α) (Fintype.subtypeEq a) (fun _ ↦ ‹_›)
          (fun _ ↦ ν) := by
      congr 1
      exact Subsingleton.elim _ _
    rw [← hmp₁.integral_comp' g]
    exact congrArg
      (fun m ↦ ∫ x, g ((@MeasurableEquiv.funUnique (Subtype p) α huniq _) x) ∂m) hpi
  · rw [← hmp.symm.integral_comp' h]
    have hh2 : (fun x : (Subtype p → α) × ({i : ι // ¬ p i} → α) ↦
        h ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ ↦ α) p).symm x)) =
        fun pq ↦ (1 : ℝ) * h₂ pq.2 := by
      ext ⟨f, q⟩
      rw [one_mul]
      exact he_symm_h f q
    rw [hh2, integral_prod_mul (fun _ ↦ (1 : ℝ)) h₂, integral_const, probReal_univ,
      smul_eq_mul, mul_one, one_mul]

lemma integral_pi_coord {ι : Type*} [Fintype ι]
    {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsProbabilityMeasure ν]
    (a : ι) (g : α → ℝ) :
    ∫ u, g (u a) ∂(Measure.pi fun _ : ι ↦ ν) = ∫ x, g x ∂ν := by
  have h := integral_pi_mul_coord (ι := ι) (ν := ν) a g (fun _ ↦ (1 : ℝ)) (fun _ _ _ ↦ rfl)
  simpa [probReal_univ] using h

lemma integral_pi_mul_two_coords {ι : Type*} [Fintype ι]
    {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsProbabilityMeasure ν]
    {a b : ι} (hab : a ≠ b) (g₁ g₂ : α → ℝ) :
    ∫ u, g₁ (u a) * g₂ (u b) ∂(Measure.pi fun _ : ι ↦ ν) =
      (∫ x, g₁ x ∂ν) * (∫ x, g₂ x ∂ν) := by
  rw [integral_pi_mul_coord a g₁ (fun u ↦ g₂ (u b))
    (fun u v huv ↦ by rw [huv b hab.symm]), integral_pi_coord b g₂]

lemma integrable_pi_sum_pow {ι : Type*} [Fintype ι]
    {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsProbabilityMeasure ν]
    (X : ι → α → ℝ) (hX_meas : ∀ i, Measurable (X i))
    (hX_bdd : ∀ i, ∃ C, ∀ x, |X i x| ≤ C) (t : Finset ι) (k : ℕ) :
    Integrable (fun u : ι → α ↦ (∑ i ∈ t, X i (u i)) ^ k)
      (Measure.pi fun _ : ι ↦ ν) := by
  choose C hC using hX_bdd
  have hmeas : Measurable (fun u : ι → α ↦ (∑ i ∈ t, X i (u i)) ^ k) :=
    (Finset.measurable_sum t (f := fun i (u : ι → α) ↦ X i (u i))
      fun i _ ↦ (hX_meas i).comp (measurable_pi_apply i)).pow_const k
  refine Integrable.of_bound hmeas.aestronglyMeasurable
    ((∑ i ∈ t, max (C i) 0) ^ k) (ae_of_all _ fun u ↦ ?_)
  rw [Real.norm_eq_abs, abs_pow]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ k
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ ↦ (hC i (u i)).trans (le_max_left _ _))

lemma integral_pi_sum_sq {ι : Type*} [Fintype ι]
    {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsProbabilityMeasure ν]
    (X : ι → α → ℝ) (hX_meas : ∀ i, Measurable (X i))
    (hX_bdd : ∀ i, ∃ C, ∀ x, |X i x| ≤ C)
    (hX_mean : ∀ i, ∫ x, X i x ∂ν = 0) (s : Finset ι) :
    ∫ u, (∑ i ∈ s, X i (u i)) ^ 2 ∂(Measure.pi fun _ : ι ↦ ν) =
      ∑ i ∈ s, ∫ x, (X i x) ^ 2 ∂ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha, add_sq]
    have h1 : Integrable (fun u : ι → α ↦ (X a (u a)) ^ 2)
        (Measure.pi fun _ : ι ↦ ν) := by
      simpa using integrable_pi_sum_pow (ν := ν) X hX_meas hX_bdd {a} 2
    have h2 : Integrable (fun u : ι → α ↦ 2 * X a (u a) * ∑ i ∈ t, X i (u i))
        (Measure.pi fun _ : ι ↦ ν) := by
      obtain ⟨Ca, hCa⟩ := hX_bdd a
      choose C hC using hX_bdd
      have hm2 : Measurable (fun u : ι → α ↦ 2 * X a (u a) * ∑ i ∈ t, X i (u i)) :=
        (((hX_meas a).comp (measurable_pi_apply a)).const_mul 2).mul
          (Finset.measurable_sum t (f := fun i (u : ι → α) ↦ X i (u i))
            fun i _ ↦ (hX_meas i).comp (measurable_pi_apply i))
      refine Integrable.of_bound hm2.aestronglyMeasurable
        (2 * max Ca 0 * ∑ i ∈ t, max (C i) 0) (ae_of_all _ fun u ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos two_pos]
      have hs : |∑ i ∈ t, X i (u i)| ≤ ∑ i ∈ t, max (C i) 0 :=
        (Finset.abs_sum_le_sum_abs (fun i ↦ X i (u i)) t).trans
          (Finset.sum_le_sum fun i _ ↦ (hC i (u i)).trans (le_max_left (C i) 0))
      exact mul_le_mul (mul_le_mul_of_nonneg_left ((hCa _).trans (le_max_left _ _)) two_pos.le)
        hs (abs_nonneg _) (by positivity)
    have h12 : Integrable
        (fun u : ι → α ↦ (X a (u a)) ^ 2 + 2 * X a (u a) * ∑ i ∈ t, X i (u i))
        (Measure.pi fun _ : ι ↦ ν) := h1.add h2
    have h3 : Integrable (fun u : ι → α ↦ (∑ i ∈ t, X i (u i)) ^ 2)
        (Measure.pi fun _ : ι ↦ ν) :=
      integrable_pi_sum_pow (ν := ν) X hX_meas hX_bdd t 2
    rw [integral_add h12 h3, integral_add h1 h2]
    have hfirst : ∫ u, (X a (u a)) ^ 2 ∂(Measure.pi fun _ : ι ↦ ν) =
        ∫ x, (X a x) ^ 2 ∂ν :=
      integral_pi_coord a (fun x ↦ (X a x) ^ 2)
    have hcross :
        ∫ u, 2 * X a (u a) * ∑ i ∈ t, X i (u i) ∂(Measure.pi fun _ : ι ↦ ν) = 0 := by
      have heq : (fun u : ι → α ↦ 2 * X a (u a) * ∑ i ∈ t, X i (u i)) =
          fun u ↦ (2 * X a (u a)) * (∑ i ∈ t, X i (u i)) := by ext u; ring
      rw [heq, integral_pi_mul_coord a (fun x ↦ 2 * X a x) (fun u ↦ ∑ i ∈ t, X i (u i))
        (fun u v huv ↦ Finset.sum_congr rfl fun i hi ↦ by
          rw [huv i (ne_of_mem_of_not_mem hi ha)])]
      rw [integral_const_mul, hX_mean a, mul_zero, zero_mul]
    rw [hfirst, hcross, add_zero, ih]

lemma integral_pi_sum_four_le {ι : Type*} [Fintype ι]
    {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsProbabilityMeasure ν]
    (X : ι → α → ℝ) (hX_meas : ∀ i, Measurable (X i))
    (hX_bdd : ∀ i, ∃ C, ∀ x, |X i x| ≤ C)
    (hX_mean : ∀ i, ∫ x, X i x ∂ν = 0) (s : Finset ι) :
    ∫ u, (∑ i ∈ s, X i (u i)) ^ 4 ∂(Measure.pi fun _ : ι ↦ ν) ≤
      (∑ i ∈ s, ∫ x, (X i x) ^ 4 ∂ν) +
        3 * (∑ i ∈ s, ∫ x, (X i x) ^ 2 ∂ν) ^ 2 := by
  classical
  have hint_prod : ∀ (a : ι) (t : Finset ι) (p q : ℕ),
      Integrable (fun u : ι → α ↦ (X a (u a)) ^ p * (∑ i ∈ t, X i (u i)) ^ q)
        (Measure.pi fun _ : ι ↦ ν) := by
    intro a t p q
    obtain ⟨Ca, hCa⟩ := hX_bdd a
    choose C hC using hX_bdd
    have hmp : Measurable (fun u : ι → α ↦ (X a (u a)) ^ p * (∑ i ∈ t, X i (u i)) ^ q) :=
      (((hX_meas a).comp (measurable_pi_apply a)).pow_const p).mul
        ((Finset.measurable_sum t (f := fun i (u : ι → α) ↦ X i (u i))
          fun i _ ↦ (hX_meas i).comp (measurable_pi_apply i)).pow_const q)
    refine Integrable.of_bound hmp.aestronglyMeasurable
      ((max Ca 0) ^ p * (∑ i ∈ t, max (C i) 0) ^ q) (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_pow]
    have hs : |∑ i ∈ t, X i (u i)| ≤ ∑ i ∈ t, max (C i) 0 :=
      (Finset.abs_sum_le_sum_abs (fun i ↦ X i (u i)) t).trans
        (Finset.sum_le_sum fun i _ ↦ (hC i (u i)).trans (le_max_left (C i) 0))
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) ((hCa _).trans (le_max_left _ _)) p)
      (pow_le_pow_left₀ (abs_nonneg _) hs q) (by positivity) (by positivity)
  have hmean_sum : ∀ t : Finset ι,
      ∫ u, (∑ i ∈ t, X i (u i)) ∂(Measure.pi fun _ : ι ↦ ν) = 0 := fun t ↦ by
    rw [integral_finsetSum t fun i _ ↦ by
      simpa using integrable_pi_sum_pow (ν := ν) X hX_meas hX_bdd {i} 1]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [integral_pi_coord i (X i), hX_mean i]
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have hexp : ∀ u : ι → α, (∑ i ∈ insert a t, X i (u i)) ^ 4 =
        ((X a (u a)) ^ 4 + 4 * ((X a (u a)) ^ 3 * (∑ i ∈ t, X i (u i))) +
          6 * ((X a (u a)) ^ 2 * (∑ i ∈ t, X i (u i)) ^ 2) +
          4 * (X a (u a) * (∑ i ∈ t, X i (u i)) ^ 3)) +
          (∑ i ∈ t, X i (u i)) ^ 4 := fun u ↦ by
      rw [Finset.sum_insert ha]; ring
    simp_rw [hexp]
    have i40 : Integrable (fun u : ι → α ↦ (X a (u a)) ^ 4)
        (Measure.pi fun _ : ι ↦ ν) := by
      simpa using integrable_pi_sum_pow (ν := ν) X hX_meas hX_bdd {a} 4
    have i31 : Integrable (fun u : ι → α ↦ 4 * ((X a (u a)) ^ 3 * (∑ i ∈ t, X i (u i))))
        (Measure.pi fun _ : ι ↦ ν) := by
      simpa using (hint_prod a t 3 1).const_mul 4
    have i22 : Integrable
        (fun u : ι → α ↦ 6 * ((X a (u a)) ^ 2 * (∑ i ∈ t, X i (u i)) ^ 2))
        (Measure.pi fun _ : ι ↦ ν) :=
      (hint_prod a t 2 2).const_mul 6
    have i13 : Integrable (fun u : ι → α ↦ 4 * (X a (u a) * (∑ i ∈ t, X i (u i)) ^ 3))
        (Measure.pi fun _ : ι ↦ ν) := by
      simpa using (hint_prod a t 1 3).const_mul 4
    have i04 : Integrable (fun u : ι → α ↦ (∑ i ∈ t, X i (u i)) ^ 4)
        (Measure.pi fun _ : ι ↦ ν) :=
      integrable_pi_sum_pow (ν := ν) X hX_meas hX_bdd t 4
    have i40_31 : Integrable (fun u : ι → α ↦ (X a (u a)) ^ 4 +
        4 * ((X a (u a)) ^ 3 * (∑ i ∈ t, X i (u i)))) (Measure.pi fun _ : ι ↦ ν) :=
      i40.add i31
    have i_3 : Integrable (fun u : ι → α ↦ (X a (u a)) ^ 4 +
        4 * ((X a (u a)) ^ 3 * (∑ i ∈ t, X i (u i))) +
        6 * ((X a (u a)) ^ 2 * (∑ i ∈ t, X i (u i)) ^ 2)) (Measure.pi fun _ : ι ↦ ν) :=
      i40_31.add i22
    have i_4 : Integrable (fun u : ι → α ↦ (X a (u a)) ^ 4 +
        4 * ((X a (u a)) ^ 3 * (∑ i ∈ t, X i (u i))) +
        6 * ((X a (u a)) ^ 2 * (∑ i ∈ t, X i (u i)) ^ 2) +
        4 * (X a (u a) * (∑ i ∈ t, X i (u i)) ^ 3)) (Measure.pi fun _ : ι ↦ ν) :=
      i_3.add i13
    rw [integral_add i_4 i04, integral_add i_3 i13, integral_add i40_31 i22,
      integral_add i40 i31, integral_const_mul, integral_const_mul, integral_const_mul]
    have h40 : ∫ u, (X a (u a)) ^ 4 ∂(Measure.pi fun _ : ι ↦ ν) =
        ∫ x, (X a x) ^ 4 ∂ν :=
      integral_pi_coord a (fun x ↦ (X a x) ^ 4)
    have h31 : ∫ u, (X a (u a)) ^ 3 * (∑ i ∈ t, X i (u i))
        ∂(Measure.pi fun _ : ι ↦ ν) = 0 := by
      rw [integral_pi_mul_coord a (fun x ↦ (X a x) ^ 3) (fun u ↦ ∑ i ∈ t, X i (u i))
        (fun u v huv ↦ Finset.sum_congr rfl fun i hi ↦ by
          rw [huv i (ne_of_mem_of_not_mem hi ha)]),
        hmean_sum t, mul_zero]
    have h13 : ∫ u, X a (u a) * (∑ i ∈ t, X i (u i)) ^ 3
        ∂(Measure.pi fun _ : ι ↦ ν) = 0 := by
      rw [integral_pi_mul_coord a (X a) (fun u ↦ (∑ i ∈ t, X i (u i)) ^ 3)
        (fun u v huv ↦ by
          congr 1
          exact Finset.sum_congr rfl fun i hi ↦ by rw [huv i (ne_of_mem_of_not_mem hi ha)]),
        hX_mean a, zero_mul]
    have h22 : ∫ u, (X a (u a)) ^ 2 * (∑ i ∈ t, X i (u i)) ^ 2
        ∂(Measure.pi fun _ : ι ↦ ν) =
        (∫ x, (X a x) ^ 2 ∂ν) * (∑ i ∈ t, ∫ x, (X i x) ^ 2 ∂ν) := by
      rw [integral_pi_mul_coord a (fun x ↦ (X a x) ^ 2) (fun u ↦ (∑ i ∈ t, X i (u i)) ^ 2)
        (fun u v huv ↦ by
          congr 1
          exact Finset.sum_congr rfl fun i hi ↦ by rw [huv i (ne_of_mem_of_not_mem hi ha)]),
        integral_pi_sum_sq X hX_meas hX_bdd hX_mean t]
    rw [h40, h31, h13, h22, mul_zero, add_zero, add_zero,
      Finset.sum_insert ha, Finset.sum_insert ha]
    nlinarith [sq_nonneg (∫ x, (X a x) ^ 2 ∂ν)]

end ProductMoments

/-! ### 2. Uniform Law, Rademacher Law, and Two-Point Branching Step -/

section SingleStepDist

/-- Uniform probability measure on `[0, 1]`. -/
noncomputable def unif01 : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)

instance instIsProbabilityMeasureUnif01 : IsProbabilityMeasure unif01 := by
  constructor
  rw [unif01, Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num

/-- Symmetric Rademacher probability measure on `Bool`. -/
noncomputable def radLaw : Measure Bool :=
  (1 / 2 : ENNReal) • Measure.dirac true + (1 / 2 : ENNReal) • Measure.dirac false

instance instIsProbabilityMeasureRadLaw : IsProbabilityMeasure radLaw := by
  constructor
  simp only [radLaw, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
  exact ENNReal.add_halves 1

/-- Sign `±1` associated with a Boolean Rademacher variable. -/
def radSign (b : Bool) : ℝ := if b then 1 else -1

@[simp]
lemma radSign_sq (b : Bool) : (radSign b) ^ 2 = 1 := by
  cases b <;> norm_num [radSign]

lemma abs_radSign (b : Bool) : |radSign b| = 1 := by
  cases b <;> norm_num [radSign]

lemma integral_radLaw (φ : Bool → ℝ) :
    ∫ b, φ b ∂radLaw = (φ true + φ false) / 2 := by
  have h1 : Integrable φ ((1 / 2 : ENNReal) • Measure.dirac true) :=
    Integrable.smul_measure (integrable_dirac (by norm_num)) (by norm_num)
  have h2 : Integrable φ ((1 / 2 : ENNReal) • Measure.dirac false) :=
    Integrable.smul_measure (integrable_dirac (by norm_num)) (by norm_num)
  rw [radLaw, integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat,
    smul_eq_mul, smul_eq_mul]
  ring

@[simp]
lemma integral_radSign : ∫ b, radSign b ∂radLaw = 0 := by
  rw [integral_radLaw]; norm_num [radSign]

lemma integral_radSign_sq : ∫ b, (radSign b) ^ 2 ∂radLaw = 1 := by
  rw [integral_radLaw]; norm_num [radSign]

/-- Product Rademacher measure on `Fin (n + 1) → Bool`. -/
noncomputable def radPi (n : ℕ) : Measure (Fin (n + 1) → Bool) :=
  Measure.pi fun _ : Fin (n + 1) ↦ radLaw

instance instIsProbabilityMeasureRadPi (n : ℕ) : IsProbabilityMeasure (radPi n) := by
  unfold radPi; infer_instance

lemma integral_radPi_sum_zero {n : ℕ} (a : Fin (n + 1) → ℝ) :
    ∫ σ, (∑ j : Fin (n + 1), radSign (σ j) * a j) ∂radPi n = 0 := by
  rw [integral_finsetSum Finset.univ fun j _ ↦ Integrable.of_finite]
  exact Finset.sum_eq_zero fun j _ ↦ by
    have h := integral_pi_coord (ι := Fin (n + 1)) (ν := radLaw) j
      (fun b ↦ radSign b * a j)
    rw [radPi, h, integral_mul_const, integral_radSign, zero_mul]

lemma integral_radPi_sum_sq {n : ℕ} (a : Fin (n + 1) → ℝ) :
    ∫ σ, (∑ j : Fin (n + 1), radSign (σ j) * a j) ^ 2 ∂radPi n =
      ∑ j : Fin (n + 1), (a j) ^ 2 := by
  have h := integral_pi_sum_sq (ι := Fin (n + 1)) (ν := radLaw)
    (fun j b ↦ radSign b * a j)
    (fun j ↦ measurable_of_countable _)
    (fun j ↦ ⟨|a j|, fun b ↦ by rw [abs_mul, abs_radSign, one_mul]⟩)
    (fun j ↦ by rw [integral_mul_const, integral_radSign, zero_mul]) Finset.univ
  rw [radPi, h]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp_rw [mul_pow, radSign_sq, one_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]

lemma integral_radPi_sum_four_le {n : ℕ} (a : Fin (n + 1) → ℝ) :
    ∫ σ, (∑ j : Fin (n + 1), radSign (σ j) * a j) ^ 4 ∂radPi n ≤
      4 * (∑ j : Fin (n + 1), (a j) ^ 2) ^ 2 := by
  have h := integral_pi_sum_four_le (ι := Fin (n + 1)) (ν := radLaw)
    (fun j b ↦ radSign b * a j)
    (fun j ↦ measurable_of_countable _)
    (fun j ↦ ⟨|a j|, fun b ↦ by rw [abs_mul, abs_radSign, one_mul]⟩)
    (fun j ↦ by rw [integral_mul_const, integral_radSign, zero_mul]) Finset.univ
  rw [radPi]
  refine h.trans ?_
  have h4 : ∑ j : Fin (n + 1), ∫ b, (radSign b * a j) ^ 4 ∂radLaw =
      ∑ j : Fin (n + 1), ((a j) ^ 2) ^ 2 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have heq : ∀ b, (radSign b * a j) ^ 4 = ((a j) ^ 2) ^ 2 := fun b ↦ by
      have : (radSign b) ^ 4 = 1 := by cases b <;> norm_num [radSign]
      rw [mul_pow, this, one_mul]; ring
    simp_rw [heq, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have h2 : ∑ j : Fin (n + 1), ∫ b, (radSign b * a j) ^ 2 ∂radLaw =
      ∑ j : Fin (n + 1), (a j) ^ 2 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [mul_pow, radSign_sq, one_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
  rw [h4, h2]
  have hsum_le : ∑ j : Fin (n + 1), ((a j) ^ 2) ^ 2 ≤ (∑ j : Fin (n + 1), (a j) ^ 2) ^ 2 :=
    Finset.sum_sq_le_sq_sum_of_nonneg (fun j _ ↦ sq_nonneg _)
  linarith

lemma integral_if_lt_unif01 {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (a b : ℝ) :
    ∫ u, (if u < p then a else b) ∂unif01 = p * a + (1 - p) * b := by
  have hfun : (fun u : ℝ ↦ if u < p then a else b) =
      fun u ↦ Set.indicator (Set.Iio p) (fun _ ↦ a) u +
        Set.indicator (Set.Iio p)ᶜ (fun _ ↦ b) u := by
    ext u
    by_cases hu : u < p <;> simp [Set.indicator, hu]
  have hm : MeasurableSet (Set.Iio p) := measurableSet_Iio
  have hi1 : Integrable (Set.indicator (Set.Iio p) (fun _ ↦ a)) unif01 :=
    (integrable_const a).indicator hm
  have hi2 : Integrable (Set.indicator (Set.Iio p)ᶜ (fun _ ↦ b)) unif01 :=
    (integrable_const b).indicator hm.compl
  rw [hfun, integral_add hi1 hi2, integral_indicator_const _ hm,
    integral_indicator_const _ hm.compl, smul_eq_mul, smul_eq_mul,
    Measure.real_def, Measure.real_def]
  have hm1 : unif01 (Set.Iio p) = ENNReal.ofReal p := by
    rw [unif01, Measure.restrict_apply hm]
    have hset : Set.Iio p ∩ Set.Icc (0 : ℝ) 1 = Set.Ico 0 p := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩,
        fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.le.trans hp1⟩⟩
    rw [hset, Real.volume_Ico, sub_zero]
  have hm2 : unif01 (Set.Iio p)ᶜ = ENNReal.ofReal (1 - p) := by
    rw [unif01, Measure.restrict_apply hm.compl]
    have hset : (Set.Iio p)ᶜ ∩ Set.Icc (0 : ℝ) 1 = Set.Icc p 1 := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_Iio, not_lt, Set.mem_Icc]
      exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩,
        fun ⟨h1, h2⟩ ↦ ⟨h1, hp0.trans h1, h2⟩⟩
    rw [hset, Real.volume_Icc]
  rw [hm1, hm2, ENNReal.toReal_ofReal hp0, ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)]

/-- Exact 2-point branching transition with mean `y`, variance `δ * y`, and nonnegativity. -/
noncomputable def branchStep (δ y u : ℝ) : ℝ :=
  if y ≤ 0 then 0
  else if δ ≤ y then
    if u < 1 / 2 then y + Real.sqrt (δ * y) else y - Real.sqrt (δ * y)
  else
    if u < y / (y + δ) then y + δ else 0

@[simp]
lemma branchStep_zero (δ u : ℝ) : branchStep δ 0 u = 0 := by
  simp [branchStep]

lemma measurable_branchStep (δ : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ branchStep δ p.1 p.2) := by
  unfold branchStep
  have hm1 : MeasurableSet {p : ℝ × ℝ | p.1 ≤ 0} :=
    measurableSet_le measurable_fst measurable_const
  have hm2 : MeasurableSet {p : ℝ × ℝ | δ ≤ p.1} :=
    measurableSet_le measurable_const measurable_fst
  have hm3 : MeasurableSet {p : ℝ × ℝ | p.2 < 1 / 2} :=
    measurableSet_lt measurable_snd measurable_const
  have hm4 : MeasurableSet {p : ℝ × ℝ | p.2 < p.1 / (p.1 + δ)} :=
    measurableSet_lt measurable_snd (measurable_fst.div (measurable_fst.add measurable_const))
  refine Measurable.ite hm1 measurable_const (Measurable.ite hm2 ?_ ?_)
  · exact Measurable.ite hm3
      (measurable_fst.add (Real.continuous_sqrt.measurable.comp
        (measurable_const.mul measurable_fst)))
      (measurable_fst.sub (Real.continuous_sqrt.measurable.comp
        (measurable_const.mul measurable_fst)))
  · exact Measurable.ite hm4 (measurable_fst.add measurable_const) measurable_const

lemma branchStep_nonneg {δ y : ℝ} (hδ : 0 < δ) (u : ℝ) : 0 ≤ branchStep δ y u := by
  unfold branchStep
  split_ifs with h1 h2 h3 h4
  · exact le_rfl
  · have hy_pos : 0 < y := not_le.mp h1
    positivity
  · have hy_pos : 0 < y := not_le.mp h1
    have hsq : δ * y ≤ y ^ 2 := by nlinarith
    have hle : Real.sqrt (δ * y) ≤ y := by
      calc Real.sqrt (δ * y) ≤ Real.sqrt (y ^ 2) := Real.sqrt_le_sqrt hsq
        _ = y := Real.sqrt_sq hy_pos.le
    linarith
  · linarith
  · exact le_rfl

lemma branchStep_le {δ y : ℝ} (hδ : 0 < δ) (hy : 0 ≤ y) (u : ℝ) :
    branchStep δ y u ≤ 2 * y + δ := by
  unfold branchStep
  split_ifs with h1 h2 h3 h4
  · linarith
  · have hsq : δ * y ≤ y ^ 2 := by nlinarith
    have hle : Real.sqrt (δ * y) ≤ y := by
      calc Real.sqrt (δ * y) ≤ Real.sqrt (y ^ 2) := Real.sqrt_le_sqrt hsq
        _ = y := Real.sqrt_sq hy
    linarith
  · linarith [Real.sqrt_nonneg (δ * y)]
  · linarith
  · linarith

lemma abs_branchStep_sub_le {δ y : ℝ} (hδ : 0 < δ) (hy : 0 ≤ y) (r : ℝ) :
    |branchStep δ y r - y| ≤ 3 * y + δ := by
  have h0 := branchStep_nonneg hδ (y := y) r
  have h1 := branchStep_le hδ hy r
  rw [abs_le]; constructor <;> linarith

lemma integrable_branchStep_unif {δ y : ℝ} (hδ : 0 < δ) (hy : 0 ≤ y) :
    Integrable (fun r ↦ branchStep δ y r) unif01 :=
  Integrable.of_bound
    ((measurable_branchStep _).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (2 * y + δ) (ae_of_all _ fun r ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (branchStep_nonneg hδ r)]
      exact branchStep_le hδ hy r)

lemma integral_branchStep {δ y : ℝ} (hδ : 0 < δ) (hy : 0 ≤ y) :
    ∫ u, branchStep δ y u ∂unif01 = y := by
  by_cases h1 : y ≤ 0
  · have hy0 : y = 0 := le_antisymm h1 hy
    subst hy0; simp
  · push Not at h1
    by_cases h2 : δ ≤ y
    · have heq : (fun u ↦ branchStep δ y u) =
          fun u ↦ if u < 1 / 2 then y + Real.sqrt (δ * y) else y - Real.sqrt (δ * y) := by
        ext u; simp [branchStep, not_le.mpr h1, h2]
      rw [heq, integral_if_lt_unif01 (by norm_num) (by norm_num)]
      ring
    · have heq : (fun u ↦ branchStep δ y u) =
          fun u ↦ if u < y / (y + δ) then y + δ else 0 := by
        ext u; simp [branchStep, not_le.mpr h1, h2]
      have hp0 : 0 ≤ y / (y + δ) := by positivity
      have hp1 : y / (y + δ) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      rw [heq, integral_if_lt_unif01 hp0 hp1]
      have hne : y + δ ≠ 0 := by positivity
      field_simp [hne]; ring

lemma integral_branchStep_sub_sq {δ y : ℝ} (hδ : 0 < δ) (hy : 0 ≤ y) :
    ∫ u, (branchStep δ y u - y) ^ 2 ∂unif01 = δ * y := by
  by_cases h1 : y ≤ 0
  · have hy0 : y = 0 := le_antisymm h1 hy
    subst hy0; simp
  · push Not at h1
    by_cases h2 : δ ≤ y
    · have heq : (fun u ↦ (branchStep δ y u - y) ^ 2) =
          fun u ↦ if u < 1 / 2 then (Real.sqrt (δ * y)) ^ 2 else (-Real.sqrt (δ * y)) ^ 2 := by
        ext u
        simp only [branchStep, not_le.mpr h1, ↓reduceIte, h2]
        split_ifs <;> ring
      rw [heq, integral_if_lt_unif01 (by norm_num) (by norm_num), neg_sq,
        Real.sq_sqrt (by positivity)]
      ring
    · have heq : (fun u ↦ (branchStep δ y u - y) ^ 2) =
          fun u ↦ if u < y / (y + δ) then δ ^ 2 else y ^ 2 := by
        ext u
        simp only [branchStep, not_le.mpr h1, ↓reduceIte, h2]
        split_ifs <;> ring
      have hp0 : 0 ≤ y / (y + δ) := by positivity
      have hp1 : y / (y + δ) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      rw [heq, integral_if_lt_unif01 hp0 hp1]
      have hne : y + δ ≠ 0 := by positivity
      field_simp [hne]; ring

lemma integral_branchStep_sub_four_le {δ y : ℝ} (hδ : 0 < δ) (hy : 0 ≤ y) :
    ∫ u, (branchStep δ y u - y) ^ 4 ∂unif01 ≤ δ ^ 2 * y ^ 2 + δ ^ 3 * y := by
  by_cases h1 : y ≤ 0
  · have hy0 : y = 0 := le_antisymm h1 hy
    subst hy0; simp
  · push Not at h1
    by_cases h2 : δ ≤ y
    · have heq : (fun u ↦ (branchStep δ y u - y) ^ 4) =
          fun u ↦ if u < 1 / 2 then (Real.sqrt (δ * y)) ^ 4 else (-Real.sqrt (δ * y)) ^ 4 := by
        ext u
        simp only [branchStep, not_le.mpr h1, ↓reduceIte, h2]
        split_ifs <;> ring
      rw [heq, integral_if_lt_unif01 (by norm_num) (by norm_num)]
      have h4 : (Real.sqrt (δ * y)) ^ 4 = (δ * y) ^ 2 := by
        calc (Real.sqrt (δ * y)) ^ 4 = ((Real.sqrt (δ * y)) ^ 2) ^ 2 := by ring
          _ = (δ * y) ^ 2 := by rw [Real.sq_sqrt (by positivity)]
      have hn4 : (-Real.sqrt (δ * y)) ^ 4 = (δ * y) ^ 2 := by
        rw [neg_pow, show (-1 : ℝ) ^ 4 = 1 by norm_num, one_mul, h4]
      rw [h4, hn4]
      nlinarith [pow_nonneg hδ.le 3]
    · push Not at h2
      have heq : (fun u ↦ (branchStep δ y u - y) ^ 4) =
          fun u ↦ if u < y / (y + δ) then δ ^ 4 else y ^ 4 := by
        ext u
        simp only [branchStep, not_le.mpr h1, ↓reduceIte, not_le.mpr h2]
        split_ifs <;> ring
      have hp0 : 0 ≤ y / (y + δ) := by positivity
      have hp1 : y / (y + δ) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      rw [heq, integral_if_lt_unif01 hp0 hp1]
      have hne : y + δ ≠ 0 := by positivity
      have hsimp : y / (y + δ) * δ ^ 4 + (1 - y / (y + δ)) * y ^ 4 =
          δ * y * (δ ^ 2 - δ * y + y ^ 2) := by
        field_simp [hne]; ring
      rw [hsimp]
      have hquad : δ ^ 2 - δ * y + y ^ 2 ≤ δ ^ 2 := by nlinarith
      nlinarith [sq_nonneg (δ * y)]

end SingleStepDist

end ProbabilityTheory
