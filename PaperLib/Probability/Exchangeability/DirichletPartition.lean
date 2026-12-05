module

public import PaperLib.Probability.Exchangeability.ChineseRestaurant
public import Mathlib.Probability.UniformOn
public import TauCeti.Probability.Distributions.Dirichlet.Basic

import Mathlib.Data.Fintype.CardEmbedding
import TauCeti.Probability.Distributions.Dirichlet.MixedMoments

/-!
# Symmetric Dirichlet Partition Representation and Uniform Limit

This module formalizes the symmetric Dirichlet--multinomial representation of the Pitman--Yor
exchangeable partition probability function in the negative-discount regime ($\alpha < 0$,
$\theta = -m\alpha$) and proves convergence to the discrete uniform partition law as
$\alpha \to -\infty$.

## Main definitions

- `PaperLib.ProbabilityTheory.categoricalMeasure`: discrete categorical probability measure on
  `Fin m` for a simplex weight vector.
- `PaperLib.ProbabilityTheory.symmDirichletPartitionLaw`: exchangeable partition law on `Fin n`
  induced by i.i.d. sampling from a symmetric $\mathrm{Dirichlet}(a, \dots, a)$ law on `Fin m`.
- `PaperLib.ProbabilityTheory.uniformPartitionLaw`: discrete uniform partition law on `Fin n`
  induced by $n$ i.i.d. uniform draws from `Fin m`.

## Main results

- `PaperLib.ProbabilityTheory.isProbabilityMeasure_symmDirichletPartitionLaw`,
  `PaperLib.ProbabilityTheory.symmDirichletPartitionLaw_eq_finPartitionMeasureOfEPPF`: probability
  normalization and exact identification of the symmetric Dirichlet partition law with the
  negative-discount Pitman--Yor EPPF.
- `PaperLib.ProbabilityTheory.uniformPartitionLaw_singleton`,
  `PaperLib.ProbabilityTheory.isExchangeableFinPartition_uniformPartitionLaw`,
  `PaperLib.ProbabilityTheory.finPartitionEPPF_uniformPartitionLaw`: singleton mass,
  exchangeability, and exact EPPF of the discrete uniform partition law.
- `PaperLib.ProbabilityTheory.tendsto_pitmanYorEPPF_atBot`,
  `PaperLib.ProbabilityTheory.tendsto_symmDirichletPartitionLaw_real_singleton`,
  `PaperLib.ProbabilityTheory.tendsto_symmDirichletPartitionLaw_singleton`: convergence of the
  negative-discount Pitman--Yor EPPF and symmetric Dirichlet partition law to the discrete uniform
  partition law as $\alpha \to -\infty$.

## References

- W. J. Ewens, *The sampling theory of selectively neutral alleles*, Theoret. Population Biology 3
  (1972), 87–112. DOI: 10.1016/0040-5809(72)90035-4.
- C. E. Antoniak, *Mixtures of Dirichlet Processes with Applications to Bayesian Nonparametric
  Problems*, Ann. Statist. 2 (1974), 1152–1174. DOI: 10.1214/aos/1176342871.
- J. Pitman and M. Yor, *The two-parameter Poisson–Dirichlet distribution derived from a stable
  subordinator*, Ann. Probab. 25 (1997), 855–900. DOI: 10.1214/aop/1024404422.
- J. Pitman, *Combinatorial Stochastic Processes*, Lecture Notes in Mathematics 1875, Springer,
  Berlin, 2006. DOI: 10.1007/b11601500.
- O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Probability Theory and Stochastic
  Modelling 99, Springer, Cham, 2021. DOI: 10.1007/978-3-030-61871-1.
-/

public section

open _root_.ProbabilityTheory Filter MeasureTheory

open scoped BigOperators ENNReal PaperLib.Finpartition Finset Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Categorical law and symmetric Dirichlet representation -/

/-- Discrete probability measure on `Fin m` with weights given by a nonnegative, unit-sum
vector `x : EuclideanSpace ℝ (Fin m)`, defaulting to the Dirac mass at `0` (when `0 < m`)
or `0` (when `m = 0`) outside the probability simplex. -/
noncomputable def categoricalMeasure (m : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    Measure (Fin m) :=
  if _ : (∀ i : Fin m, 0 ≤ x i) ∧ ∑ i : Fin m, x i = 1 then
    Measure.sum fun i : Fin m ↦ ENNReal.ofReal (x i) • Measure.dirac i
  else
    if hm : 0 < m then Measure.dirac ⟨0, hm⟩ else 0

/-- On `Fin 0`, `PaperLib.ProbabilityTheory.categoricalMeasure` is the zero measure. -/
@[simp]
theorem categoricalMeasure_zero (x : EuclideanSpace ℝ (Fin 0)) :
    categoricalMeasure 0 x = 0 := by
  exact Measure.eq_zero_of_isEmpty _

private lemma measurable_categoricalMeasure (m : ℕ) : Measurable (categoricalMeasure m) := by
  refine Measure.measurable_of_measurable_coe _ fun s _ ↦ ?_
  have hcoord : ∀ i : Fin m, Measurable (fun x : EuclideanSpace ℝ (Fin m) ↦ x i) :=
    fun i ↦ (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i).measurable
  have hset : MeasurableSet {x : EuclideanSpace ℝ (Fin m) |
      (∀ i : Fin m, 0 ≤ x i) ∧ ∑ i : Fin m, x i = 1} := by
    have heq_set : {x : EuclideanSpace ℝ (Fin m) |
        (∀ i : Fin m, 0 ≤ x i) ∧ ∑ i : Fin m, x i = 1} =
        (⋂ i : Fin m, {x | 0 ≤ x i}) ∩
          (fun x : EuclideanSpace ℝ (Fin m) ↦ ∑ i : Fin m, x i) ⁻¹' {1} := by
      ext x; simp
    rw [heq_set]
    exact (MeasurableSet.iInter fun i ↦ measurableSet_le measurable_const (hcoord i)).inter
      ((measurableSet_singleton (1 : ℝ)).preimage (Finset.measurable_sum _ fun i _ ↦ hcoord i))
  have heval : (fun x : EuclideanSpace ℝ (Fin m) ↦ categoricalMeasure m x s) =
      fun x ↦ if (∀ i : Fin m, 0 ≤ x i) ∧ ∑ i : Fin m, x i = 1 then
        ∑ i : Fin m, ENNReal.ofReal (x i) * Measure.dirac i s
      else (if hm : 0 < m then Measure.dirac ⟨0, hm⟩ s else 0) := by
    ext x; dsimp only [categoricalMeasure]
    split_ifs
    · simp only [Measure.sum_apply _ (Set.toFinite s).measurableSet, tsum_fintype,
        smul_apply, smul_eq_mul]
    · rfl
    · rfl
  rw [heval]
  exact Measurable.ite hset (Finset.measurable_sum _ fun i _ ↦
    (ENNReal.continuous_ofReal.measurable.comp (hcoord i)).mul measurable_const) measurable_const

/-- `PaperLib.ProbabilityTheory.categoricalMeasure m x` is always a finite measure. -/
instance isFiniteMeasure_categoricalMeasure (m : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    IsFiniteMeasure (categoricalMeasure m x) := by
  refine ⟨?_⟩; dsimp only [categoricalMeasure]
  split_ifs with hx hm0
  · simp only [Measure.sum_apply _ .univ, tsum_fintype, smul_apply,
      Measure.dirac_apply' _ .univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hx.1 i), hx.2, ENNReal.ofReal_one]
    exact ENNReal.one_lt_top
  · simp
  · simp

private lemma categoricalMeasure_singleton_of_mem {m : ℕ} {x : EuclideanSpace ℝ (Fin m)}
    (hx0 : ∀ i : Fin m, 0 ≤ x i) (hx1 : ∑ i : Fin m, x i = 1) (j : Fin m) :
    categoricalMeasure m x {j} = ENNReal.ofReal (x j) := by
  have hx : (∀ i : Fin m, 0 ≤ x i) ∧ ∑ i : Fin m, x i = 1 := ⟨hx0, hx1⟩
  dsimp only [categoricalMeasure]
  split_ifs with h'
  swap; · exact absurd hx h'
  simp only [Measure.sum_apply _ (measurableSet_singleton j), tsum_fintype, smul_apply,
    Measure.dirac_apply' _ (measurableSet_singleton j), Set.indicator_singleton, Pi.one_apply,
    smul_eq_mul]
  rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [hij]) (fun hj ↦ absurd (Finset.mem_univ j) hj)]
  simp

private lemma measurable_funToFinpartition (m n : ℕ) :
    Measurable fun f : Fin n → Fin m ↦ (finpartitionUnivEquivSetoid n).symm (Setoid.ker f) :=
  fun _ _ ↦ (Set.toFinite _).measurableSet

private lemma measurable_pi_categoricalMeasure (m n : ℕ) :
    Measurable fun x : EuclideanSpace ℝ (Fin m) ↦
      Measure.pi fun _ : Fin n ↦ categoricalMeasure m x := by
  refine Measure.measurable_of_measurable_coe _ fun s _ ↦ ?_
  have heq : (fun x : EuclideanSpace ℝ (Fin m) ↦
      (Measure.pi fun _ : Fin n ↦ categoricalMeasure m x) s) =
      fun x ↦ ∑ f : Fin n → Fin m,
        s.indicator (fun f ↦ ∏ j : Fin n, categoricalMeasure m x {f j}) f := by
    ext x
    rw [← (Measure.pi fun _ : Fin n ↦ categoricalMeasure m x).tsum_indicator_apply_singleton s
      (Set.toFinite s).measurableSet, tsum_fintype]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    by_cases hf : f ∈ s
    · rw [Set.indicator_of_mem hf, Set.indicator_of_mem hf, Measure.pi_singleton]
    · simp only [Set.indicator_of_notMem hf]
  rw [heq]
  refine Finset.measurable_sum _ fun f _ ↦ ?_
  by_cases hf : f ∈ s
  · simp only [Set.indicator_of_mem hf]
    exact Finset.measurable_prod _ fun j _ ↦
      (Measure.measurable_coe (measurableSet_singleton (f j))).comp
        (measurable_categoricalMeasure m)
  · simp [hf]

/-- Mixture partition law on `Finpartition (Finset.univ : Finset (Fin n))` obtained by sampling
i.i.d. categories in `Fin m` according to a symmetric `Dirichlet(a, ..., a)` probability vector. -/
noncomputable def symmDirichletPartitionLaw (m n : ℕ) (a : ℝ) :
    Measure (Finpartition (Finset.univ : Finset (Fin n))) :=
  ((TauCeti.Probability.dirichletMeasure (fun _ : Fin m ↦ a)).bind fun x ↦
    Measure.pi fun _ : Fin n ↦ categoricalMeasure m x).map
      fun f : Fin n → Fin m ↦ (finpartitionUnivEquivSetoid n).symm (Setoid.ker f)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.symmDirichletPartitionLaw`. -/
theorem symmDirichletPartitionLaw_def (m n : ℕ) (a : ℝ) :
    symmDirichletPartitionLaw m n a =
      ((TauCeti.Probability.dirichletMeasure (fun _ : Fin m ↦ a)).bind fun x ↦
        Measure.pi fun _ : Fin n ↦ categoricalMeasure m x).map
          fun f : Fin n → Fin m ↦ (finpartitionUnivEquivSetoid n).symm (Setoid.ker f) := by
  rfl

/-- For `m = 0` categories, `PaperLib.ProbabilityTheory.symmDirichletPartitionLaw` is the zero
measure. -/
@[simp]
theorem symmDirichletPartitionLaw_zero_left (n : ℕ) (a : ℝ) :
    symmDirichletPartitionLaw 0 n a = 0 := by
  rw [symmDirichletPartitionLaw_def, TauCeti.Probability.dirichletMeasure_eq_zero_of_invalid
    (fun h ↦ False.elim (Fin.elim0 h.1.some)), Measure.bind_zero_left, Measure.map_zero]

/-- For `1 ≤ m` and `0 < a`, `PaperLib.ProbabilityTheory.symmDirichletPartitionLaw m n a` is a
probability measure. -/
theorem isProbabilityMeasure_symmDirichletPartitionLaw {m : ℕ} (n : ℕ) {a : ℝ}
    (hm : 1 ≤ m) (ha : 0 < a) :
    IsProbabilityMeasure (symmDirichletPartitionLaw m n a) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have : IsProbabilityMeasure (TauCeti.Probability.dirichletMeasure (fun _ : Fin m ↦ a)) :=
    TauCeti.Probability.isProbabilityMeasure_dirichletMeasure (fun _ ↦ ha)
  have hcat_prob : ∀ x : EuclideanSpace ℝ (Fin m),
      IsProbabilityMeasure (categoricalMeasure m x) := fun x ↦ ⟨by
    dsimp only [categoricalMeasure]
    split_ifs with hx h0
    · simp only [Measure.sum_apply _ .univ, tsum_fintype, smul_apply,
        Measure.dirac_apply' _ .univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hx.1 i), hx.2, ENNReal.ofReal_one]
    · simp
    · omega⟩
  have : ∀ x : EuclideanSpace ℝ (Fin m),
      IsProbabilityMeasure (Measure.pi fun _ : Fin n ↦ categoricalMeasure m x) := fun x ↦
    ⟨by rw [Measure.pi_univ]; simp only [(hcat_prob x).measure_univ, Finset.prod_const_one]⟩
  rw [symmDirichletPartitionLaw_def]
  exact ⟨by rw [Measure.map_apply (measurable_funToFinpartition m n) .univ, Set.preimage_univ,
    Measure.bind_apply .univ (measurable_pi_categoricalMeasure m n).aemeasurable]; simp⟩

private noncomputable def finpartitionKerEquivEmbedding {m n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    {f : Fin n → Fin m | (finpartitionUnivEquivSetoid n).symm (Setoid.ker f) = P} ≃
      (P.parts ↪ Fin m) :=
  { toFun := fun ⟨f, hf⟩ ↦
      { toFun := fun C ↦ f (P.nonempty_of_mem_parts C.2).choose
        inj' := fun C₁ C₂ hEq ↦ by
          have hker : Setoid.ker f = Setoid.ker P.part := by
            simpa [finpartitionUnivEquivSetoid_apply] using
              ((finpartitionUnivEquivSetoid n).symm_apply_eq.mp hf)
          have hrel : (Setoid.ker f).r (P.nonempty_of_mem_parts C₁.2).choose
              (P.nonempty_of_mem_parts C₂.2).choose := hEq
          rw [hker, Setoid.ker_def] at hrel
          have h₁ := P.part_eq_of_mem C₁.2 (P.nonempty_of_mem_parts C₁.2).choose_spec
          have h₂ := P.part_eq_of_mem C₂.2 (P.nonempty_of_mem_parts C₂.2).choose_spec
          exact Subtype.ext (h₁.symm.trans (hrel.trans h₂)) }
    invFun := fun g ↦
      ⟨fun i ↦ g ⟨P.part i, P.part_mem.mpr (Finset.mem_univ i)⟩, by
        change (finpartitionUnivEquivSetoid n).symm _ = P
        rw [Equiv.symm_apply_eq, finpartitionUnivEquivSetoid_apply]
        ext i j; simp only [Setoid.ker_def, g.injective.eq_iff, Subtype.mk.injEq]⟩
    left_inv := fun ⟨f, hf⟩ ↦ Subtype.ext (funext fun i ↦ by
      have hker : Setoid.ker f = Setoid.ker P.part := by
        simpa [finpartitionUnivEquivSetoid_apply] using
          ((finpartitionUnivEquivSetoid n).symm_apply_eq.mp hf)
      have hrel : (Setoid.ker f).r (P.nonempty_of_mem_parts
          (P.part_mem.mpr (Finset.mem_univ i))).choose i := by
        rw [hker, Setoid.ker_def, P.part_eq_of_mem (P.part_mem.mpr (Finset.mem_univ i))
          (P.nonempty_of_mem_parts (P.part_mem.mpr (Finset.mem_univ i))).choose_spec]
      exact hrel)
    right_inv := fun g ↦ by
      ext C : 1
      exact congrArg g (Subtype.ext
        (P.part_eq_of_mem C.2 (P.nonempty_of_mem_parts C.2).choose_spec)) }

private lemma card_filter_ker_eq_descFactorial {m n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    #{f : Fin n → Fin m | (finpartitionUnivEquivSetoid n).symm (Setoid.ker f) = P} =
      m.descFactorial #P.parts := by
  classical
  let S := Finset.univ.filter fun f : Fin n → Fin m ↦
    (finpartitionUnivEquivSetoid n).symm (Setoid.ker f) = P
  let e1 : S ≃ {f : Fin n → Fin m | (finpartitionUnivEquivSetoid n).symm (Setoid.ker f) = P} :=
    { toFun := fun u ↦ ⟨u.1, (Finset.mem_filter.mp u.2).2⟩
      invFun := fun u ↦ ⟨u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hcongr := Fintype.card_congr (e1.trans (finpartitionKerEquivEmbedding P))
  simpa only [S, Fintype.card_coe, Fintype.card_embedding_eq, Fintype.card_fin] using hcongr

private lemma Gamma_add_nat_div_Gamma {x : ℝ} (hx : 0 < x) (n : ℕ) :
    Real.Gamma (x + (n : ℝ)) / Real.Gamma x = ∏ j ∈ Finset.range n, (x + (j : ℝ)) := by
  induction n with
  | zero => simp [(Real.Gamma_pos_of_pos hx).ne']
  | succ n ih =>
    rw [Finset.prod_range_succ, ← ih, Nat.cast_add, Nat.cast_one, ← add_assoc,
      Real.Gamma_add_one (by linarith)]
    field_simp [(Real.Gamma_pos_of_pos hx).ne']

private lemma prod_Ico_add_mul_neg {α : ℝ} {m k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) :
    (m.descFactorial k : ℝ) * (-α) ^ k =
      (-(m : ℝ) * α) * ∏ i ∈ Finset.Ico 1 k, (-(m : ℝ) * α + (i : ℝ) * α) := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hbij : ∏ i ∈ Finset.range k', ((m - (i + 1) : ℕ) : ℝ) =
      ∏ i ∈ Finset.Ico 1 (k' + 1), ((m : ℝ) - (i : ℝ)) :=
    Finset.prod_bij (fun i _ ↦ i + 1)
      (fun i hi ↦ Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hi; omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun i hi ↦ ⟨i - 1, Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hi; omega),
        by have := (Finset.mem_Ico.mp hi).1; omega⟩)
      (fun i hi ↦ by
        have hi' := Finset.mem_range.mp hi
        rw [Nat.cast_sub (by omega : i + 1 ≤ m)])
  have hdesc : (m.descFactorial (k' + 1) : ℝ) =
      (m : ℝ) * ∏ i ∈ Finset.Ico 1 (k' + 1), ((m : ℝ) - (i : ℝ)) := by
    rw [Nat.descFactorial_eq_prod_range, Finset.prod_range_succ', Nat.sub_zero,
      Nat.cast_mul, Nat.cast_prod, hbij, mul_comm]
  rw [hdesc, pow_succ', show (-α) ^ k' = ∏ _ ∈ Finset.Ico 1 (k' + 1), (-α) by
    rw [Finset.prod_const, Nat.card_Ico, Nat.add_sub_cancel], mul_mul_mul_comm,
    ← Finset.prod_mul_distrib]
  exact congrArg₂ (· * ·) (by ring) (Finset.prod_congr rfl fun i _ ↦ by ring)

private lemma lintegral_dirichlet_ker_term {α θ : ℝ} {m n : ℕ}
    (ha : 0 < -α) (hm : 1 ≤ m) (hθ : θ = -(m : ℝ) * α)
    (P : Finpartition (Finset.univ : Finset (Fin n)))
    {f : Fin n → Fin m} (hf : (finpartitionUnivEquivSetoid n).symm (Setoid.ker f) = P) :
    ∫⁻ x, ENNReal.ofReal (∏ j : Fin n, x (f j))
        ∂TauCeti.Probability.dirichletMeasure (fun _ : Fin m ↦ -α) =
      ENNReal.ofReal
        ((Real.Gamma θ / Real.Gamma (θ + (n : ℝ))) *
          ((-α) ^ #P.parts *
            ((Finpartition.toNatPartition P).parts.map fun s ↦
              ∏ r ∈ Finset.range (s - 1), (1 - α + (r : ℝ))).prod)) := by
  classical
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let g : P.parts ↪ Fin m := finpartitionKerEquivEmbedding P ⟨f, hf⟩
  have hf_eq : ∀ j : Fin n, f j = g ⟨P.part j, P.part_mem.mpr (Finset.mem_univ j)⟩ := fun j ↦
    (congrArg (fun u : {f : Fin n → Fin m | _} ↦ u.1 j)
      ((finpartitionKerEquivEmbedding P).left_inv ⟨f, hf⟩)).symm
  let q : Fin m → ℕ := fun i ↦ if h : ∃ C : P.parts, g C = i then #h.choose.1 else 0
  have hq_g : ∀ C : P.parts, q (g C) = #C.1 := fun C ↦ by
    have hEx : ∃ D : P.parts, g D = g C := ⟨C, rfl⟩
    dsimp only [q]; rw [dite_eq_left_of_eq_true (eq_true hEx), g.injective hEx.choose_spec]
  have hq_out : ∀ i : Fin m, i ∉ Finset.univ.image g → q i = 0 := fun i hi ↦ by
    have hno : ¬ ∃ C : P.parts, g C = i := by
      rintro ⟨C, rfl⟩; exact hi (Finset.mem_image_of_mem g (Finset.mem_univ C))
    dsimp only [q]; rw [dite_eq_right (fun hEx ↦ absurd hEx hno)]
  have him :
      Finset.univ.filter (fun i : Fin m ↦ i ∈ Finset.univ.image g) = Finset.univ.image g := by
    ext i; simp
  have hprod_eq : ∀ x : EuclideanSpace ℝ (Fin m),
      ∏ j : Fin n, x (f j) = ∏ i : Fin m, x i ^ (q i : ℝ) := fun x ↦ by
    have h1 : ∏ j : Fin n, x (f j) = ∏ C : P.parts, x (g C) ^ (#C.1) := by
      rw [← Finset.prod_fiberwise_of_maps_to (s := Finset.univ)
        (t := (Finset.univ : Finset P.parts))
        (g := fun j : Fin n ↦ (⟨P.part j, P.part_mem.mpr (Finset.mem_univ j)⟩ : P.parts))
        (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.prod_congr rfl fun C _ ↦ ?_
      have hfilt : (Finset.univ.filter fun j : Fin n ↦
          (⟨P.part j, P.part_mem.mpr (Finset.mem_univ j)⟩ : P.parts) = C) = C.1 := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Subtype.ext_iff]
        exact P.part_eq_iff_mem C.2
      have hterm_C : ∀ j ∈ C.1, x (f j) = x (g C) := fun j hj ↦ by
        rw [hf_eq j]
        exact congrArg (fun u ↦ x (g u)) (Subtype.ext ((P.part_eq_iff_mem C.2).mpr hj))
      rw [hfilt, Finset.prod_congr rfl hterm_C, Finset.prod_const]
    have hnot_prod : (∏ i ∈ Finset.univ with i ∉ Finset.univ.image g, x i ^ (q i : ℝ)) = 1 :=
      Finset.prod_eq_one fun i hi ↦ by rw [hq_out i (Finset.mem_filter.mp hi).2]; simp
    have h2 : ∏ i : Fin m, x i ^ (q i : ℝ) = ∏ C : P.parts, x (g C) ^ (#C.1) := by
      rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin m))
        (fun i ↦ i ∈ Finset.univ.image g), hnot_prod, mul_one, him,
        Finset.prod_image (fun _ _ _ _ h ↦ g.injective h)]
      exact Finset.prod_congr rfl fun C _ ↦ by rw [hq_g C, Real.rpow_natCast]
    exact h1.trans h2.symm
  simp_rw [hprod_eq]
  rw [TauCeti.Probability.lintegral_prod_rpow_dirichletMeasure (fun _ ↦ ha)
    (fun i ↦ add_pos_of_pos_of_nonneg ha (Nat.cast_nonneg _))]
  have hsum_a : ∑ _ : Fin m, (-α) = θ := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hθ]; ring
  have hnot_sum : ∑ i ∈ Finset.univ with i ∉ Finset.univ.image g, (q i : ℝ) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by rw [hq_out i (Finset.mem_filter.mp hi).2, Nat.cast_zero]
  have hsum_q : ∑ i : Fin m, (q i : ℝ) = (n : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin m))
      (fun i ↦ i ∈ Finset.univ.image g), hnot_sum, add_zero, him,
      Finset.sum_image (fun _ _ _ _ h ↦ g.injective h)]
    simp_rw [hq_g]
    rw [← Nat.cast_sum, Finset.sum_coe_sort P.parts Finset.card, P.sum_card_parts,
      Finset.card_univ, Fintype.card_fin]
  have hnot_gam : ∏ i ∈ Finset.univ with i ∉ Finset.univ.image g,
      Real.Gamma (-α + (q i : ℝ)) / Real.Gamma (-α) = 1 :=
    Finset.prod_eq_one fun i hi ↦ by
      rw [hq_out i (Finset.mem_filter.mp hi).2, Nat.cast_zero, add_zero,
        div_self (Real.Gamma_pos_of_pos ha).ne']
  have hprod_gamma : (∏ i : Fin m, Real.Gamma (-α + (q i : ℝ)) / Real.Gamma (-α)) =
      (-α) ^ #P.parts * ((Finpartition.toNatPartition P).parts.map fun s ↦
        ∏ r ∈ Finset.range (s - 1), (1 - α + (r : ℝ))).prod := by
    rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin m))
      (fun i ↦ i ∈ Finset.univ.image g), hnot_gam, mul_one, him,
      Finset.prod_image (fun _ _ _ _ h ↦ g.injective h)]
    have hC_term : ∀ C : P.parts, Real.Gamma (-α + (q (g C) : ℝ)) / Real.Gamma (-α) =
        (-α) * ∏ r ∈ Finset.range (#C.1 - 1), (1 - α + (r : ℝ)) := fun C ↦ by
      rw [hq_g C, Gamma_add_nat_div_Gamma ha]
      have hCpos : 1 ≤ #C.1 := (P.nonempty_of_mem_parts C.2).card_pos
      rw [show #C.1 = (#C.1 - 1) + 1 by omega, Finset.prod_range_succ', Nat.cast_zero, add_zero,
        mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      push_cast; ring
    simp_rw [hC_term, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_coe]
    congr 1
    rw [Finpartition.parts_toNatPartition, Finset.prod_coe_sort P.parts
      (fun C ↦ ∏ r ∈ Finset.range (#C - 1), (1 - α + (r : ℝ))),
      Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl
  rw [hsum_a, Finset.sum_add_distrib, hsum_a, hsum_q, hprod_gamma]

/-- **Symmetric Dirichlet representation of the negative-discount Pitman--Yor EPPF**: for
$\alpha < 0$, $1 \le m$, $\theta = -m\alpha$, and $1 \le n$, sampling i.i.d. categories in
`Fin m` from a symmetric $\mathrm{Dirichlet}(-\alpha, \dots, -\alpha)$ law induces the finite
exchangeable partition law `finPartitionMeasureOfEPPF (fun p ↦ pitmanYorEPPF α θ p.parts)`. -/
theorem symmDirichletPartitionLaw_eq_finPartitionMeasureOfEPPF {α θ : ℝ} {m n : ℕ}
    (hα : α < 0) (hm : 1 ≤ m) (hθ : θ = -(m : ℝ) * α) (hn : 1 ≤ n) :
    symmDirichletPartitionLaw m n (-α) =
      finPartitionMeasureOfEPPF (fun p ↦ pitmanYorEPPF α θ p.parts) := by
  classical
  have ha : 0 < -α := neg_pos.mpr hα
  have hPY : IsPitmanYorParams α θ := isPitmanYorParams_iff.mpr (Or.inr ⟨hα, m, hm, hθ⟩)
  have hden_ne : (∏ t ∈ Finset.Ico 1 n, (θ + (t : ℝ))) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun t ht ↦ ?_
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp ht).1
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    rw [hθ]; nlinarith
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have : IsProbabilityMeasure (TauCeti.Probability.dirichletMeasure (fun _ : Fin m ↦ -α)) :=
    TauCeti.Probability.isProbabilityMeasure_dirichletMeasure (fun _ ↦ ha)
  refine Measure.ext_of_singleton fun P ↦ ?_
  rw [symmDirichletPartitionLaw_def,
    Measure.map_apply (measurable_funToFinpartition m n) MeasurableSet.of_discrete,
    Measure.bind_apply ((Set.toFinite _).measurableSet)
      (measurable_pi_categoricalMeasure m n).aemeasurable,
    finPartitionMeasureOfEPPF_singleton]
  let S : Finset (Fin n → Fin m) :=
    Finset.univ.filter fun f ↦ (finpartitionUnivEquivSetoid n).symm (Setoid.ker f) = P
  have hS_coe : (S : Set (Fin n → Fin m)) =
      (fun f : Fin n → Fin m ↦ (finpartitionUnivEquivSetoid n).symm (Setoid.ker f)) ⁻¹' {P} := by
    ext f; simp [S]
  rw [← hS_coe]
  have hae :
      (fun x : EuclideanSpace ℝ (Fin m) ↦
          (Measure.pi fun _ : Fin n ↦ categoricalMeasure m x) (S : Set (Fin n → Fin m))) =ᵐ[
          TauCeti.Probability.dirichletMeasure (fun _ : Fin m ↦ -α)]
        fun x ↦ ∑ f ∈ S, ENNReal.ofReal (∏ j : Fin n, x (f j)) := by
    filter_upwards [TauCeti.Probability.ae_pos_dirichletMeasure (a := fun _ : Fin m ↦ -α),
      TauCeti.Probability.ae_sum_eq_one_dirichletMeasure (a := fun _ : Fin m ↦ -α)]
      with x hpos hsum
    rw [← (Measure.pi fun _ : Fin n ↦ categoricalMeasure m x).tsum_indicator_apply_singleton
      (S : Set (Fin n → Fin m)) (Set.toFinite _).measurableSet, tsum_fintype]
    simp only [Set.indicator_apply, Finset.mem_coe, ← Finset.sum_filter,
      show (Finset.univ.filter (· ∈ S)) = S by ext f; simp]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [Measure.pi_singleton]
    have hcat : ∀ j : Fin n, categoricalMeasure m x {f j} = ENNReal.ofReal (x (f j)) :=
      fun j ↦ categoricalMeasure_singleton_of_mem (fun i ↦ (hpos i).le) hsum (f j)
    simp_rw [hcat, ← ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ (hpos (f j)).le)]
  rw [lintegral_congr_ae hae, lintegral_finsetSum _ (fun f _ ↦ by fun_prop)]
  by_cases hkm : #P.parts ≤ m
  · have hterm : ∀ f ∈ S, ∫⁻ x, ENNReal.ofReal (∏ j : Fin n, x (f j))
        ∂TauCeti.Probability.dirichletMeasure (fun _ : Fin m ↦ -α) = _ :=
      fun f hf ↦ lintegral_dirichlet_ker_term ha hm hθ P (Finset.mem_filter.mp hf).2
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
      card_filter_ker_eq_descFactorial P, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    have hθ_pos : 0 < θ := by
      have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      rw [hθ]; nlinarith
    have hGamma_ratio : Real.Gamma θ / Real.Gamma (θ + (n : ℝ)) =
        1 / (θ * ∏ t ∈ Finset.Ico 1 n, (θ + (t : ℝ))) := by
      obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      have hgam := Gamma_add_nat_div_Gamma hθ_pos (n' + 1)
      rw [Finset.prod_range_succ', Nat.cast_zero, add_zero] at hgam
      have hprod : ∏ j ∈ Finset.range n', (θ + ((j + 1 : ℕ) : ℝ)) =
          ∏ t ∈ Finset.Ico 1 (n' + 1), (θ + (t : ℝ)) :=
        Finset.prod_bij (fun j _ ↦ j + 1)
          (fun j hj ↦ Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩)
          (fun _ _ _ _ h ↦ by omega)
          (fun t ht ↦ ⟨t - 1, Finset.mem_range.mpr (by have := Finset.mem_Ico.mp ht; omega),
            by have := (Finset.mem_Ico.mp ht).1; omega⟩)
          (fun _ _ ↦ rfl)
      rw [hprod] at hgam
      let D' := ∏ t ∈ Finset.Ico 1 (n' + 1), (θ + (t : ℝ))
      have hgam_eq : Real.Gamma (θ + ((n' + 1 : ℕ) : ℝ)) / Real.Gamma θ = D' * θ := hgam
      have hgam' : Real.Gamma (θ + ((n' + 1 : ℕ) : ℝ)) = Real.Gamma θ * (θ * D') := by
        linear_combination (div_eq_iff (Real.Gamma_pos_of_pos hθ_pos).ne').mp hgam_eq
      change Real.Gamma θ / Real.Gamma (θ + ((n' + 1 : ℕ) : ℝ)) = 1 / (θ * D')
      have hD'_ne : D' ≠ 0 := hden_ne
      rw [hgam']
      field_simp [(Real.Gamma_pos_of_pos hθ_pos).ne', hθ_pos.ne', hD'_ne]
    have hk_pos : 1 ≤ #P.parts := Finset.card_pos.mpr
      ⟨P.part ⟨0, by omega⟩, P.part_mem.mpr (Finset.mem_univ _)⟩
    have hmul_num := prod_Ico_add_mul_neg (α := α) hk_pos hkm
    rw [← hθ] at hmul_num
    rw [hGamma_ratio, pitmanYorEPPF_def, Finpartition.card_parts_toNatPartition,
      (Finpartition.toNatPartition P).parts_sum]
    congr 1
    let A := ∏ i ∈ Finset.Ico 1 #P.parts, (θ + (i : ℝ) * α)
    let R := ((Finpartition.toNatPartition P).parts.map fun s ↦
      ∏ r ∈ Finset.range (s - 1), (1 - α + (r : ℝ))).prod
    let D := ∏ t ∈ Finset.Ico 1 n, (θ + (t : ℝ))
    change (m.descFactorial #P.parts : ℝ) * (1 / (θ * D) * ((-α) ^ #P.parts * R)) = A * R / D
    have hmul_num' : (m.descFactorial #P.parts : ℝ) * (-α) ^ #P.parts = θ * A := hmul_num
    calc (m.descFactorial #P.parts : ℝ) * (1 / (θ * D) * ((-α) ^ #P.parts * R))
        = (m.descFactorial #P.parts : ℝ) * (-α) ^ #P.parts * R / (θ * D) := by ring
      _ = (θ * A) * R / (θ * D) := by rw [hmul_num']
      _ = A * R / D := by field_simp [hθ_pos.ne', hden_ne]
  · have hS_emp : S = ∅ := Finset.eq_empty_of_forall_notMem fun f hf ↦ by
      have hemb := finpartitionKerEquivEmbedding P ⟨f, (Finset.mem_filter.mp hf).2⟩
      have hle := Fintype.card_le_of_injective _ hemb.injective
      simp only [Fintype.card_coe, Fintype.card_fin] at hle; omega
    rw [hS_emp, Finset.sum_empty, pitmanYorEPPF_eq_zero_of_lt hm hθ
      (by simpa [Finpartition.card_parts_toNatPartition] using not_le.mp hkm), ENNReal.ofReal_zero]

/-! ### 2. Uniform partition law and asymptotic limit as α → -∞ -/

/-- Discrete uniform partition law on `Finpartition (Finset.univ : Finset (Fin n))` induced by
$n$ i.i.d. uniform draws from `Fin m`. -/
noncomputable def uniformPartitionLaw (m n : ℕ) :
    Measure (Finpartition (Finset.univ : Finset (Fin n))) :=
  (Measure.pi fun _ : Fin n ↦ uniformOn (Set.univ : Set (Fin m))).map
    fun f : Fin n → Fin m ↦ (finpartitionUnivEquivSetoid n).symm (Setoid.ker f)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.uniformPartitionLaw`. -/
theorem uniformPartitionLaw_def (m n : ℕ) :
    uniformPartitionLaw m n =
      (Measure.pi fun _ : Fin n ↦ uniformOn (Set.univ : Set (Fin m))).map
        fun f : Fin n → Fin m ↦ (finpartitionUnivEquivSetoid n).symm (Setoid.ker f) := by
  rfl

/-- For `1 ≤ m`, `PaperLib.ProbabilityTheory.uniformPartitionLaw m n` is a probability measure. -/
instance isProbabilityMeasure_uniformPartitionLaw (m n : ℕ) [NeZero m] :
    IsProbabilityMeasure (uniformPartitionLaw m n) := by
  have : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩⟩
  rw [uniformPartitionLaw_def]
  exact ⟨by rw [Measure.map_apply (measurable_funToFinpartition m n) .univ, Set.preimage_univ,
    measure_univ]⟩

/-- Exact singleton mass of `PaperLib.ProbabilityTheory.uniformPartitionLaw m n` for `1 ≤ m`:
`(m.descFactorial #P.parts) / m ^ n` when `#P.parts ≤ m` and `0` otherwise. -/
theorem uniformPartitionLaw_singleton {m n : ℕ} (hm : 1 ≤ m)
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    uniformPartitionLaw m n {P} =
      ENNReal.ofReal
        (if #P.parts ≤ m then (m.descFactorial #P.parts : ℝ) / (m : ℝ) ^ n else 0) := by
  classical
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  rw [uniformPartitionLaw_def,
    Measure.map_apply (measurable_funToFinpartition m n) MeasurableSet.of_discrete]
  let S : Finset (Fin n → Fin m) :=
    Finset.univ.filter fun f ↦ (finpartitionUnivEquivSetoid n).symm (Setoid.ker f) = P
  have hS_coe : (S : Set (Fin n → Fin m)) =
      (fun f : Fin n → Fin m ↦ (finpartitionUnivEquivSetoid n).symm (Setoid.ker f)) ⁻¹' {P} := by
    ext f; simp [S]
  rw [← hS_coe, ← (Measure.pi fun _ : Fin n ↦
      uniformOn (Set.univ : Set (Fin m))).tsum_indicator_apply_singleton
      (S : Set (Fin n → Fin m)) (Set.toFinite _).measurableSet, tsum_fintype]
  simp only [Set.indicator_apply, Finset.mem_coe, ← Finset.sum_filter]
  have hfilt : (Finset.univ.filter (· ∈ S)) = S := by ext f; simp
  have hterm : ∀ f ∈ S,
      (Measure.pi fun _ : Fin n ↦ uniformOn (Set.univ : Set (Fin m))) {f} =
        ((m : ℝ≥0∞) ^ n)⁻¹ := fun f _ ↦ by
    rw [Measure.pi_singleton]
    have hsing : ∀ i : Fin m, uniformOn (Set.univ : Set (Fin m)) {i} = (m : ℝ≥0∞)⁻¹ := fun i ↦ by
      rw [uniformOn_univ, Measure.count_singleton, Fintype.card_fin, one_div]
    simp_rw [hsing]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.inv_pow]
  rw [hfilt, Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
    card_filter_ker_eq_descFactorial P]
  by_cases hkm : #P.parts ≤ m
  · rw [ite_eq_left hkm, div_eq_mul_inv,
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      ENNReal.ofReal_inv_of_pos (pow_pos (by exact_mod_cast hm) _),
      ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  · rw [ite_eq_right hkm, Nat.descFactorial_eq_zero_iff_lt.mpr (not_le.mp hkm),
      Nat.cast_zero, zero_mul, ENNReal.ofReal_zero]

/-- Exchangeability of `PaperLib.ProbabilityTheory.uniformPartitionLaw m n` for `1 ≤ m`. -/
theorem isExchangeableFinPartition_uniformPartitionLaw {m n : ℕ} (hm : 1 ≤ m) :
    IsExchangeableFinPartition n (uniformPartitionLaw m n) := by
  rw [isExchangeableFinPartition_iff_forall_toNatPartition_eq]
  intro P Q hPQ
  have hcard : #P.parts = #Q.parts := by
    rw [← Finpartition.card_parts_toNatPartition, ← Finpartition.card_parts_toNatPartition, hPQ]
  rw [uniformPartitionLaw_singleton hm P, uniformPartitionLaw_singleton hm Q, hcard]

/-- **Exact EPPF of the discrete uniform partition law**: for `1 ≤ m` and `p : Nat.Partition n`,
`finPartitionEPPF (uniformPartitionLaw m n) p` equals
`if p.parts.card ≤ m then (m.descFactorial p.parts.card : ℝ) / (m : ℝ) ^ n else 0`. -/
theorem finPartitionEPPF_uniformPartitionLaw {m n : ℕ} (hm : 1 ≤ m) (p : Nat.Partition n) :
    finPartitionEPPF (uniformPartitionLaw m n) p =
      if p.parts.card ≤ m then (m.descFactorial p.parts.card : ℝ) / (m : ℝ) ^ n else 0 := by
  obtain ⟨P, rfl⟩ := Finpartition.exists_toNatPartition_eq p
  have : NeZero m := ⟨by omega⟩
  rw [← measureReal_singleton_eq_finPartitionEPPF
      (isExchangeableFinPartition_uniformPartitionLaw hm) P,
    measureReal_def, uniformPartitionLaw_singleton hm P, Finpartition.card_parts_toNatPartition,
    ENNReal.toReal_ofReal]
  split_ifs <;> positivity

private lemma finset_prod_tendsto {α ι : Type*} {L : Filter α} (s : Finset ι) {g : ι → α → ℝ}
    {l : ι → ℝ} (hg : ∀ i ∈ s, Tendsto (g i) L (𝓝 (l i))) :
    Tendsto (fun a ↦ ∏ i ∈ s, g i a) L (𝓝 (∏ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hg i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

private lemma multiset_prod_tendsto_one {ι : Type*} {L : Filter ι} (s : Multiset ℕ)
    {g : ℕ → ι → ℝ} (hg : ∀ x ∈ s, Tendsto (g x) L (𝓝 1)) :
    Tendsto (fun a ↦ (s.map fun x ↦ g x a).prod) L (𝓝 1) := by
  induction s using Multiset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @cons a m ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    simpa only [one_mul] using
      (hg a (Multiset.mem_cons_self a m)).mul (ih fun x hx ↦ hg x (Multiset.mem_cons_of_mem hx))

private lemma multiset_card_le_sum_pos (l : Multiset ℕ) (hl : ∀ s ∈ l, 1 ≤ s) :
    l.card ≤ l.sum := by
  induction l using Multiset.induction_on with
  | empty => simp
  | @cons a q ih =>
    have := hl a (Multiset.mem_cons_self a q)
    have := ih fun s hs ↦ hl s (Multiset.mem_cons_of_mem hs)
    rw [Multiset.card_cons, Multiset.sum_cons]; omega

/-- **Uniform limit of the Pitman--Yor EPPF**: for fixed `1 ≤ m`, `1 ≤ n`, and
`p : Nat.Partition n`, as $\alpha \to -\infty$, `pitmanYorEPPF α (-m * α) p.parts` converges to
the uniform EPPF
`if p.parts.card ≤ m then (m.descFactorial p.parts.card : ℝ) / (m : ℝ) ^ n else 0`. -/
theorem tendsto_pitmanYorEPPF_atBot {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (p : Nat.Partition n) :
    Tendsto (fun α : ℝ ↦ pitmanYorEPPF α (-(m : ℝ) * α) p.parts) atBot
      (𝓝 (if p.parts.card ≤ m then (m.descFactorial p.parts.card : ℝ) / (m : ℝ) ^ n else 0)) := by
  by_cases hkm : p.parts.card ≤ m
  · simp only [hkm, ite_true]
    have hk1 : 1 ≤ p.parts.card := by
      by_contra! hk0
      have hsum0 := p.parts_sum
      rw [Multiset.card_eq_zero.mp (Nat.lt_one_iff.mp hk0), Multiset.sum_zero] at hsum0; omega
    have hkn : p.parts.card ≤ n := by
      have hp := p.parts_sum
      have := multiset_card_le_sum_pos p.parts (fun _ ↦ p.parts_pos); omega
    have hsum_sub : (p.parts.map fun s ↦ s - 1).sum + p.parts.card = n := by
      have h : ∀ l : Multiset ℕ, (∀ s ∈ l, 1 ≤ s) → (l.map fun s ↦ s - 1).sum + l.card = l.sum := by
        intro l hl
        induction l using Multiset.induction_on with
        | empty => simp
        | @cons a q ihq =>
          have ha1 := hl a (Multiset.mem_cons_self a q)
          have := ihq fun s hs ↦ hl s (Multiset.mem_cons_of_mem hs)
          rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Multiset.sum_cons]; omega
      rw [h p.parts (fun s hs ↦ p.parts_pos hs), p.parts_sum]
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hev : (fun α : ℝ ↦ pitmanYorEPPF α (-(m : ℝ) * α) p.parts) =ᶠ[atBot]
        fun α : ℝ ↦
          (((m.descFactorial p.parts.card : ℝ) / (m : ℝ)) *
              (p.parts.map fun s ↦
                ∏ r ∈ Finset.range (s - 1), (1 + (1 + (r : ℝ)) / (-α))).prod) /
            (∏ t ∈ Finset.Ico 1 n, ((m : ℝ) + (t : ℝ) / (-α))) := by
      filter_upwards [Iio_mem_atBot (0 : ℝ)] with α (hα : α < 0)
      have hc_ne : -α ≠ 0 := (neg_pos.mpr hα).ne'
      have hα_ne : α ≠ 0 := hα.ne
      have hnum1 : ∏ i ∈ Finset.Ico 1 p.parts.card, (-(m : ℝ) * α + (i : ℝ) * α) =
            (-α) ^ (p.parts.card - 1) * ((m.descFactorial p.parts.card : ℝ) / (m : ℝ)) := by
        have h1 := prod_Ico_add_mul_neg (α := α) hk1 hkm
        rw [show (-α) ^ p.parts.card = (-α) * (-α) ^ (p.parts.card - 1) by
          conv_lhs => rw [show p.parts.card = (p.parts.card - 1) + 1 by omega, pow_succ']] at h1
        have hmul : (m : ℝ) * ∏ i ∈ Finset.Ico 1 p.parts.card, (-(m : ℝ) * α + (i : ℝ) * α) =
            (-α) ^ (p.parts.card - 1) * (m.descFactorial p.parts.card : ℝ) :=
          mul_left_cancel₀ hc_ne (by linear_combination -h1)
        calc ∏ i ∈ Finset.Ico 1 p.parts.card, (-(m : ℝ) * α + (i : ℝ) * α)
            = ((m : ℝ) * ∏ i ∈ Finset.Ico 1 p.parts.card,
                (-(m : ℝ) * α + (i : ℝ) * α)) / (m : ℝ) :=
              (mul_div_cancel_left₀ _ hm_ne).symm
          _ = (-α) ^ (p.parts.card - 1) * ((m.descFactorial p.parts.card : ℝ) / (m : ℝ)) := by
              rw [hmul, mul_div_assoc]
      have hnum2 : (p.parts.map fun s ↦ ∏ r ∈ Finset.range (s - 1), (1 - α + (r : ℝ))).prod =
            (-α) ^ (n - p.parts.card) * (p.parts.map fun s ↦
              ∏ r ∈ Finset.range (s - 1), (1 + (1 + (r : ℝ)) / (-α))).prod := by
        have hfact : ∀ s ∈ p.parts,
            (∏ r ∈ Finset.range (s - 1), (1 - α + (r : ℝ))) =
              (-α) ^ (s - 1) *
                (∏ r ∈ Finset.range (s - 1), (1 + (1 + (r : ℝ)) / (-α))) := fun s _ ↦ by
          rw [show (-α) ^ (s - 1) = ∏ _ ∈ Finset.range (s - 1), (-α) by
            rw [Finset.prod_const, Finset.card_range], ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun r _ ↦ ?_
          field_simp [hα_ne]; ring
        have hsplit : ∀ l : Multiset ℕ,
            (l.map fun s ↦ (-α) ^ (s - 1) *
              ∏ r ∈ Finset.range (s - 1), (1 + (1 + (r : ℝ)) / (-α))).prod =
              (-α) ^ (l.map fun s ↦ s - 1).sum *
                (l.map fun s ↦ ∏ r ∈ Finset.range (s - 1), (1 + (1 + (r : ℝ)) / (-α))).prod :=
          fun l ↦ by
            induction l using Multiset.induction_on with
            | empty => simp
            | @cons a q ihq =>
              rw [Multiset.map_cons, Multiset.prod_cons, ihq, Multiset.map_cons,
                Multiset.sum_cons, Multiset.map_cons, Multiset.prod_cons, pow_add]; ring
        rw [Multiset.map_congr rfl hfact, hsplit p.parts,
          show (p.parts.map fun s ↦ s - 1).sum = n - p.parts.card by omega]
      have hden : (∏ t ∈ Finset.Ico 1 n, (-(m : ℝ) * α + (t : ℝ))) =
            (-α) ^ (n - 1) * ∏ t ∈ Finset.Ico 1 n, ((m : ℝ) + (t : ℝ) / (-α)) := by
        rw [show (-α) ^ (n - 1) = ∏ _ ∈ Finset.Ico 1 n, (-α) by
          rw [Finset.prod_const, Nat.card_Ico], ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun t _ ↦ ?_
        field_simp [hα_ne]; ring
      have hpow_comb : (-α) ^ (p.parts.card - 1) * (-α) ^ (n - p.parts.card) = (-α) ^ (n - 1) := by
        rw [← pow_add]; congr 1; omega
      rw [pitmanYorEPPF_def, p.parts_sum, hnum1, hnum2, hden,
        show (-α) ^ (p.parts.card - 1) * ((m.descFactorial p.parts.card : ℝ) / (m : ℝ)) *
            ((-α) ^ (n - p.parts.card) * (p.parts.map fun s ↦
              ∏ r ∈ Finset.range (s - 1), (1 + (1 + (r : ℝ)) / (-α))).prod) =
            (-α) ^ (n - 1) * (((m.descFactorial p.parts.card : ℝ) / (m : ℝ)) *
              (p.parts.map fun s ↦
                ∏ r ∈ Finset.range (s - 1), (1 + (1 + (r : ℝ)) / (-α))).prod) by
          rw [← hpow_comb]; ring,
        mul_div_mul_left _ _ (pow_ne_zero _ hc_ne)]
    refine Tendsto.congr' hev.symm ?_
    have hnum_tend :
        Tendsto (fun α : ℝ ↦ ((m.descFactorial p.parts.card : ℝ) / (m : ℝ)) *
            (p.parts.map fun s ↦
              ∏ r ∈ Finset.range (s - 1), (1 + (1 + (r : ℝ)) / (-α))).prod)
          atBot (𝓝 (((m.descFactorial p.parts.card : ℝ) / (m : ℝ)) * 1)) := by
      refine tendsto_const_nhds.mul (multiset_prod_tendsto_one p.parts fun s _ ↦ ?_)
      have h1_prod : (1 : ℝ) = ∏ _ ∈ Finset.range (s - 1), (1 : ℝ) := by simp
      rw [h1_prod]
      refine finset_prod_tendsto (Finset.range (s - 1)) fun r _ ↦ ?_
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := (1 + (r : ℝ)))).div_atTop tendsto_neg_atBot_atTop)
    have hden_tend :
        Tendsto (fun α : ℝ ↦ ∏ t ∈ Finset.Ico 1 n, ((m : ℝ) + (t : ℝ) / (-α)))
          atBot (𝓝 (∏ _ ∈ Finset.Ico 1 n, (m : ℝ))) :=
      finset_prod_tendsto (Finset.Ico 1 n) fun t _ ↦ by
        simpa using (tendsto_const_nhds (x := (m : ℝ))).add
          ((tendsto_const_nhds (x := (t : ℝ))).div_atTop tendsto_neg_atBot_atTop)
    have hden_lim : ∏ _ ∈ Finset.Ico 1 n, (m : ℝ) = (m : ℝ) ^ (n - 1) := by
      rw [Finset.prod_const, Nat.card_Ico]
    have hres := hnum_tend.div (hden_lim ▸ hden_tend) (pow_ne_zero _ hm_ne)
    have heq_lim : ((m.descFactorial p.parts.card : ℝ) / (m : ℝ) * 1) / (m : ℝ) ^ (n - 1) =
        (m.descFactorial p.parts.card : ℝ) / (m : ℝ) ^ n := by
      rw [show (m : ℝ) ^ n = (m : ℝ) ^ (n - 1) * (m : ℝ) by
        rw [← pow_succ, show n - 1 + 1 = n by omega]]
      field_simp [hm_ne]
    exact heq_lim ▸ hres
  · simp only [hkm, ite_false]
    have hev : (fun α : ℝ ↦ pitmanYorEPPF α (-(m : ℝ) * α) p.parts) =ᶠ[atBot] fun _ ↦ 0 := by
      filter_upwards [Iio_mem_atBot (0 : ℝ)] with α _
      exact pitmanYorEPPF_eq_zero_of_lt hm rfl (not_le.mp hkm)
    exact tendsto_const_nhds.congr' hev.symm

/-- Real singleton-mass convergence of
`PaperLib.ProbabilityTheory.symmDirichletPartitionLaw m n (-α)` to
`PaperLib.ProbabilityTheory.uniformPartitionLaw m n` as $\alpha \to -\infty$ for fixed
$1 \le m, 1 \le n$. -/
theorem tendsto_symmDirichletPartitionLaw_real_singleton {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    Tendsto (fun α : ℝ ↦ (symmDirichletPartitionLaw m n (-α)).real {P}) atBot
      (𝓝 ((uniformPartitionLaw m n).real {P})) := by
  have hev : (fun α : ℝ ↦ (symmDirichletPartitionLaw m n (-α)).real {P}) =ᶠ[atBot]
      fun α : ℝ ↦ pitmanYorEPPF α (-(m : ℝ) * α) (Finpartition.toNatPartition P).parts := by
    filter_upwards [Iio_mem_atBot (0 : ℝ)] with α (hα : α < 0)
    have hPY : IsPitmanYorParams α (-(m : ℝ) * α) :=
      isPitmanYorParams_iff.mpr (Or.inr ⟨hα, m, hm, rfl⟩)
    rw [symmDirichletPartitionLaw_eq_finPartitionMeasureOfEPPF hα hm rfl hn, measureReal_def,
      finPartitionMeasureOfEPPF_singleton, ENNReal.toReal_ofReal (pitmanYorEPPF_nonneg hPY _)]
  have hlim : (uniformPartitionLaw m n).real {P} =
      if (Finpartition.toNatPartition P).parts.card ≤ m then
        (m.descFactorial (Finpartition.toNatPartition P).parts.card : ℝ) / (m : ℝ) ^ n else 0 := by
    rw [measureReal_def, uniformPartitionLaw_singleton hm P, Finpartition.card_parts_toNatPartition,
      ENNReal.toReal_ofReal (by split_ifs <;> positivity)]
  rw [hlim]
  exact (tendsto_pitmanYorEPPF_atBot hm hn (Finpartition.toNatPartition P)).congr' hev.symm

/-- Extended-nonnegative singleton-mass convergence of
`PaperLib.ProbabilityTheory.symmDirichletPartitionLaw m n (-α)` to
`PaperLib.ProbabilityTheory.uniformPartitionLaw m n` as $\alpha \to -\infty$ for fixed
$1 \le m, 1 \le n$. -/
theorem tendsto_symmDirichletPartitionLaw_singleton {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    Tendsto (fun α : ℝ ↦ symmDirichletPartitionLaw m n (-α) {P}) atBot
      (𝓝 (uniformPartitionLaw m n {P})) := by
  have : NeZero m := ⟨by omega⟩
  have hfin : (uniformPartitionLaw m n {P}) ≠ ⊤ := measure_ne_top _ _
  have hreal := tendsto_symmDirichletPartitionLaw_real_singleton hm hn P
  have hev : (fun α : ℝ ↦ symmDirichletPartitionLaw m n (-α) {P}) =ᶠ[atBot]
      fun α : ℝ ↦ ENNReal.ofReal ((symmDirichletPartitionLaw m n (-α)).real {P}) := by
    filter_upwards [Iio_mem_atBot (0 : ℝ)] with α (hα : α < 0)
    have : IsProbabilityMeasure (symmDirichletPartitionLaw m n (-α)) :=
      isProbabilityMeasure_symmDirichletPartitionLaw n hm (neg_pos.mpr hα)
    exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  rw [← ENNReal.ofReal_toReal hfin]
  exact (ENNReal.continuous_ofReal.tendsto _ |>.comp hreal).congr' hev.symm

/-! ### 3. Non-vacuity and sharpness witnesses -/

/-- Non-vacuity witness 1: Ewens sampling model ($\alpha = 0, \theta = 1$) on `Fin 3`, verifying
parameter validity, exchangeability of the infinite CRP partition, agreement of the `Fin 3`
projection with `finPartitionMeasureOfEPPF`, and exact cluster-count probabilities
$(1/3, 1/2, 1/6)$. -/
private theorem ewens_zero_one_fin3_witness :
    IsPitmanYorParams 0 1 ∧
      IsExchangeablePartition (chineseRestaurantMeasure 0 1) id ∧
      ((chineseRestaurantMeasure 0 1).map
          ((finpartitionUnivEquivSetoid 3).symm ∘ (fun r : Setoid ℕ ↦ r.comap Fin.val)) =
        finPartitionMeasureOfEPPF (fun p ↦ pitmanYorEPPF 0 1 p.parts)) ∧
      ((chineseRestaurantMeasure 0 1).map
          ((finpartitionUnivEquivSetoid 3).symm ∘ (fun r : Setoid ℕ ↦ r.comap Fin.val))).real
          {P : Finpartition (Finset.univ : Finset (Fin 3)) | #P.parts = 1} = 1 / 3 ∧
      ((chineseRestaurantMeasure 0 1).map
          ((finpartitionUnivEquivSetoid 3).symm ∘ (fun r : Setoid ℕ ↦ r.comap Fin.val))).real
          {P : Finpartition (Finset.univ : Finset (Fin 3)) | #P.parts = 2} = 1 / 2 ∧
      ((chineseRestaurantMeasure 0 1).map
          ((finpartitionUnivEquivSetoid 3).symm ∘ (fun r : Setoid ℕ ↦ r.comap Fin.val))).real
          {P : Finpartition (Finset.univ : Finset (Fin 3)) | #P.parts = 3} = 1 / 6 := by
  have hPY : IsPitmanYorParams 0 1 :=
    isPitmanYorParams_iff.mpr (Or.inl ⟨le_rfl, zero_lt_one, by norm_num⟩)
  obtain ⟨h1, h2, h3⟩ := chineseRestaurantMeasure_card_parts_three hPY
  refine ⟨hPY, isExchangeablePartition_chineseRestaurantMeasure hPY,
    map_chineseRestaurantMeasure_eq_finPartitionMeasureOfEPPF hPY (by omega), ?_, ?_, ?_⟩
  · rw [h1]; norm_num
  · rw [h2]; norm_num
  · rw [h3]; norm_num

private def p3_21_dir : Nat.Partition 3 := Nat.Partition.ofSums 3 {2, 1} rfl

private lemma p3_21_dir_parts : p3_21_dir.parts = {2, 1} := by
  simp [p3_21_dir, Multiset.filter_eq_self]

/-- Non-vacuity witness 2: exceptional parameters $\alpha = -1, m = 2, \theta = 2$ on `Fin 3`,
verifying parameter validity, exact equality between `symmDirichletPartitionLaw 2 3 1`, the
Pitman--Yor EPPF measure, and the `Fin 3` restriction of `chineseRestaurantMeasure (-1) 2`, and
exact cluster-count probabilities $(1/2, 1/2, 0)$ (compared to $1/4$ in the uniform limit at
type $(2, 1)$). -/
private theorem exceptional_dirichlet_fin3_witness :
    IsPitmanYorParams (-1) 2 ∧
      symmDirichletPartitionLaw 2 3 1 =
        finPartitionMeasureOfEPPF (fun p ↦ pitmanYorEPPF (-1) 2 p.parts) ∧
      symmDirichletPartitionLaw 2 3 1 =
        (chineseRestaurantMeasure (-1) 2).map
          ((finpartitionUnivEquivSetoid 3).symm ∘ (fun r : Setoid ℕ ↦ r.comap Fin.val)) ∧
      (symmDirichletPartitionLaw 2 3 1).real
          {P : Finpartition (Finset.univ : Finset (Fin 3)) | #P.parts = 1} = 1 / 2 ∧
      (symmDirichletPartitionLaw 2 3 1).real
          {P : Finpartition (Finset.univ : Finset (Fin 3)) | #P.parts = 2} = 1 / 2 ∧
      (symmDirichletPartitionLaw 2 3 1).real
          {P : Finpartition (Finset.univ : Finset (Fin 3)) | #P.parts = 3} = 0 ∧
      finPartitionEPPF (uniformPartitionLaw 2 3) (Nat.Partition.ofSums 3 {2, 1} rfl) = 1 / 4 := by
  have hPY : IsPitmanYorParams (-1) 2 :=
    isPitmanYorParams_iff.mpr (Or.inr ⟨by norm_num, 2, by omega, by norm_num⟩)
  have hdir : symmDirichletPartitionLaw 2 3 1 =
      finPartitionMeasureOfEPPF (fun p ↦ pitmanYorEPPF (-1) 2 p.parts) := by
    simpa using symmDirichletPartitionLaw_eq_finPartitionMeasureOfEPPF
      (α := -1) (θ := 2) (m := 2) (n := 3) (by norm_num) (by omega) (by norm_num) (by omega)
  have hcrp :
      (chineseRestaurantMeasure (-1) 2).map
          ((finpartitionUnivEquivSetoid 3).symm ∘ (fun r : Setoid ℕ ↦ r.comap Fin.val)) =
        finPartitionMeasureOfEPPF (fun p ↦ pitmanYorEPPF (-1) 2 p.parts) :=
    map_chineseRestaurantMeasure_eq_finPartitionMeasureOfEPPF hPY (by omega)
  obtain ⟨h1, h2, h3⟩ := chineseRestaurantMeasure_card_parts_three hPY
  rw [hdir, ← hcrp]
  refine ⟨hPY, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · rw [h1]; norm_num
  · rw [h2]; norm_num
  · rw [h3]; norm_num
  · change finPartitionEPPF (uniformPartitionLaw 2 3) p3_21_dir = 1 / 4
    rw [finPartitionEPPF_uniformPartitionLaw (by omega) p3_21_dir, p3_21_dir_parts,
      show ({2, 1} : Multiset ℕ).card = 2 by decide]
    simp; norm_num

/-- Sharpness witness for `PaperLib.ProbabilityTheory.IsPitmanYorParams`: excludes boundary
$\alpha = 1$, $\alpha = 0, \theta = 0$, and non-integral $\theta / (-\alpha)$ for $\alpha < 0$. -/
private theorem not_isPitmanYorParams_witness :
    ¬ IsPitmanYorParams 1 1 ∧ ¬ IsPitmanYorParams 0 0 ∧ ¬ IsPitmanYorParams (-1) (3 / 2) := by
  simp only [isPitmanYorParams_iff]
  refine ⟨?_, ?_, ?_⟩
  · rintro (⟨_, h, _⟩ | ⟨h, _⟩) <;> linarith
  · rintro (⟨_, _, h⟩ | ⟨h, _⟩) <;> linarith
  · rintro (⟨h, _⟩ | ⟨_, m, _, hm⟩)
    · linarith
    · have h2 : (m : ℝ) = 3 / 2 := by linarith
      rcases le_or_gt m 1 with hle | hgt
      · have hm' : m = 1 := by omega
        rw [hm'] at h2; norm_num at h2
      · have hge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hgt
        linarith

end PaperLib.ProbabilityTheory
