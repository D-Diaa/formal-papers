module

public import PaperLib.Combinatorics.ExtremalGraphTheory.Multigraphon.Sampling

import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Combinatorics.DenseGraphLimits.StepGraphon.Approximation
import TauCeti.Data.Fintype.Card.Embedding
import TauCeti.Probability.Moments.Pi
import TauCeti.Probability.Process.EmpiricalMeasure

/-!
# Second Sampling Lemma, Separation, and Random Multiplex Convergence

This module completes the limit theory of random multiplexes and consistent multigraphons across
arbitrary probability carriers:

1. **Simultaneous point sampling and the multigraphon second sampling lemma**:
   - `sampleMultiplex_multigraphonCutDist_tendsto_inProbability`: the empirical step multigraphon
     `finiteMultiplexMultigraphon G_n` of `G_n ~ sampleMultiplex K n` converges in probability in
     joint coupling cut distance `multigraphonCutDist` to `K.toMultigraphon` as `n → ∞`, over any
     probability carrier.
2. **Separation of consistent multigraphons by edge-colored homomorphism densities**:
   - `multigraphonCutDist_eq_zero_of_forall_multiplexHomDensity_eq` and
     `multigraphonCutDist_eq_zero_iff_forall_multiplexHomDensity_eq`: two consistent multigraphons
     `U, W` on arbitrary probability carriers satisfy `multigraphonCutDist U W = 0` if and only if
     `multiplexHomDensity H c U = multiplexHomDensity H c W` for every finite simple graph `H` and
     edge coloring `c : Sym2 V → {A : Finset S // A.Nonempty}`.
3. **Random multiplex convergence in probability from expected homomorphism densities**:
   - `tendsto_measureReal_multigraphonCutDist_of_forall_integral_multiplexHomDensity_tendsto` and
     `tendstoInMeasure_finiteMultiplexMultigraphon_of_forall_integral_multiplexHomDensity_tendsto`:
     if `𝔼_n[t(H, c; W^{G_n})] → t(H, c; W)` for every finite edge-colored simple graph `(H, c)` and
     a deterministic consistent multigraphon `W`, then `δ_{□, S}(W^{G_n}, W) → 0` in probability
     (and `[W^{G_n}] → toMultigraphonSpaceI [W]` in measure on `MultigraphonSpaceI S`).
   - `tendsto_measureReal_multigraphonCutDist_of_forall_integral_multiplexInjHomDensity_tendsto` and
    `tendstoInMeasure_finiteMultiplexMultigraphon_of_forall_integral_multiplexInjHomDensity_tendsto`
     (injective homomorphism density counterparts for growing vertex counts `m_n → ∞`).

## Main declarations

Declarations reside in namespace `PaperLib.DenseGraphLimits`:

- `sampleMultiplex_multigraphonCutDist_tendsto_inProbability`.
- `multigraphonCutDist_eq_zero_of_forall_multiplexHomDensity_eq`,
  `multigraphonCutDist_eq_zero_iff_forall_multiplexHomDensity_eq`.
- `tendsto_measureReal_multigraphonCutDist_of_forall_integral_multiplexHomDensity_tendsto`,
  `tendstoInMeasure_finiteMultiplexMultigraphon_of_forall_integral_multiplexHomDensity_tendsto`.
- `tendsto_measureReal_multigraphonCutDist_of_forall_integral_multiplexInjHomDensity_tendsto`,
  `tendstoInMeasure_finiteMultiplexMultigraphon_of_forall_integral_multiplexInjHomDensity_tendsto`.

## References

- R. Abraham, J.-F. Delmas, and J. Weibel, *Probability-graphons: Limits of large dense weighted
  graphs*, Innovations in Graph Theory 2 (2025), 25–117, `doi:10.5802/igt.7`.
- L. Lovász, *Large Networks and Graph Limits*, AMS Colloquium Publications 60 (2012),
  `doi:10.1090/coll/060`.
- C. Borgs, J. T. Chayes, L. Lovász, V. T. Sós, and K. Vesztergombi, *Convergent sequences of
  dense graphs I* (Adv. Math. 219, 2008, `doi:10.1016/j.aim.2008.07.008`) & *II* (Ann. Math.
  176, 2012, `doi:10.4007/annals.2012.176.1.2`).
-/

public section

noncomputable section

open Filter Finset Function MeasureTheory ProbabilityTheory Set SimpleGraph TauCeti.Probability
open scoped ENNReal NNReal Topology unitInterval

namespace PaperLib.DenseGraphLimits

open TauCeti.DenseGraphLimits

/-! ### 1. Simultaneous point sampling and the multigraphon second sampling lemma -/

section SecondSampling

variable {S : Type*} [Fintype S]
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem tendsto_two_mul_four_pow_mul_exp {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ ↦ 2 * 4 ^ n * Real.exp (-(a * n - 1) ^ 2 / 2)) atTop (𝓝 0) := by
  have hexp : ∀ n : ℕ, 2 * 4 ^ n * Real.exp (-(a * n - 1) ^ 2 / 2) =
      2 * Real.exp (n * (Real.log 4 + a - a ^ 2 / 2 * n) + -(1 / 2)) := fun n ↦ by
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 4), ← Real.exp_nat_mul, mul_assoc,
      ← Real.exp_add, Real.log_exp]; ring_nf
  simp_rw [hexp]
  have hlin : Tendsto (fun n : ℕ ↦ Real.log 4 + a - a ^ 2 / 2 * n) atTop atBot :=
    (tendsto_atBot_add_const_left atTop (Real.log 4 + a) (tendsto_neg_atTop_atBot.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity : 0 < a ^ 2 / 2)))).congr
      fun n ↦ by simp only [Function.comp_apply]; ring
  have hexpo := tendsto_atBot_add_const_right atTop (-(1 / 2))
    (tendsto_natCast_atTop_atTop.atTop_mul_atBot₀ hlin)
  simpa using (Real.tendsto_exp_atBot.comp hexpo).const_mul 2

private theorem cutNorm_comap_sub_le_avg_abs {n : ℕ} [NeZero n] (U W : Graphon Ω μ)
    (y : Fin n → Ω) :
    cutNorm (uniformOn Set.univ)
        ((U.comap y (measurable_of_finite y) (uniformOn Set.univ)).toSymmKernel -
          (W.comap y (measurable_of_finite y) (uniformOn Set.univ)).toSymmKernel) ≤
      (∑ a, ∑ b, |U (y a) (y b) - W (y a) (y b)|) / (n : ℝ) ^ 2 := by
  classical
  set K := (U.comap y (measurable_of_finite y) (uniformOn Set.univ)).toSymmKernel -
    (W.comap y (measurable_of_finite y) (uniformOn Set.univ)).toSymmKernel
  let AK : SymmKernel (Fin n) (uniformOn Set.univ) :=
    ⟨fun a b ↦ |K a b|, fun a b ↦ by rw [K.symm], continuous_abs.measurable.comp K.measurable,
      by obtain ⟨C, hC⟩ := K.exists_bound
         exact ⟨C, fun a b ↦ by simpa only [abs_abs] using hC a b⟩⟩
  refine (cutNorm_le_integral_abs _ K).trans ?_
  have hsum := SymmKernel.rectIntegral_uniformOn_univ AK Finset.univ Finset.univ
  exact le_of_eq (by simpa [SymmKernel.rectIntegral_univ_univ, AK, K] using hsum)

private theorem integral_sum_abs_sub_div_le_mg {n : ℕ} [NeZero n] (U W : Graphon Ω μ) :
    ∫ y, (∑ a : Fin n, ∑ b, |U (y a) (y b) - W (y a) (y b)|) / (n : ℝ) ^ 2
        ∂(Measure.pi fun _ ↦ μ) ≤ ∫ p, |U p.1 p.2 - W p.1 p.2| ∂(μ.prod μ) + 1 / n := by
  set L := ∫ p, |U p.1 p.2 - W p.1 p.2| ∂(μ.prod μ)
  have hL : 0 ≤ L := integral_nonneg fun _ ↦ abs_nonneg _
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hf : Measurable fun p : Ω × Ω ↦ |U p.1 p.2 - W p.1 p.2| :=
    continuous_abs.measurable.comp (U.measurable.sub W.measurable)
  have hbound : ∀ x x' : Ω, |U x x' - W x x'| ≤ 1 := fun x x' ↦
    abs_sub_le_iff.2 ⟨by linarith [U.le_one x x', W.nonneg x x'],
      by linarith [W.le_one x x', U.nonneg x x']⟩
  have hint : ∀ a b : Fin n, Integrable (fun y : Fin n → Ω ↦ |U (y a) (y b) - W (y a) (y b)|)
      (Measure.pi fun _ ↦ μ) := fun a b ↦
    (integrable_const (1 : ℝ)).mono'
      (hf.comp (f := fun y : Fin n → Ω ↦ (y a, y b))
        ((measurable_pi_apply a).prodMk (measurable_pi_apply b))).aestronglyMeasurable
      (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs, abs_abs]; exact hbound _ _)
  have hterm : ∀ a b : Fin n,
      ∫ y, |U (y a) (y b) - W (y a) (y b)| ∂(Measure.pi fun _ ↦ μ) ≤
        L + if a = b then 1 else 0 := fun a b ↦ by
    by_cases hab : a = b
    · subst hab
      have h1 : ∫ y, |U (y a) (y a) - W (y a) (y a)| ∂(Measure.pi fun _ ↦ μ) ≤ 1 :=
        (integral_mono (hint a a) (integrable_const 1) fun y ↦ hbound _ _).trans_eq (by simp)
      simp only [ite_true]; linarith
    · have hmap : (Measure.pi fun _ : Fin n ↦ μ).map (fun y ↦ (y a, y b)) = μ.prod μ := by
        rw [← Measure.infinitePi_eq_pi]; exact Measure.infinitePi_map_eval_prod hab
      have h := integral_map (μ := Measure.pi fun _ : Fin n ↦ μ)
        (φ := fun y : Fin n → Ω ↦ (y a, y b)) (by fun_prop)
        (f := fun p : Ω × Ω ↦ |U p.1 p.2 - W p.1 p.2|) (by rw [hmap]; exact hf.aestronglyMeasurable)
      rw [hmap] at h; simp only [hab, ite_false, add_zero]; exact h.symm.le
  have hdiag : ∑ a : Fin n, ∑ b : Fin n, (L + if a = b then (1 : ℝ) else 0) = n ^ 2 * L + n := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, nsmul_eq_mul]; ring
  rw [integral_div, integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hint a b]
  simp_rw [integral_finsetSum _ fun b _ ↦ hint _ b]
  calc (∑ a : Fin n, ∑ b, ∫ y, |U (y a) (y b) - W (y a) (y b)| ∂(Measure.pi fun _ ↦ μ)) /
        (n : ℝ) ^ 2
      ≤ (n ^ 2 * L + n) / (n : ℝ) ^ 2 := by rw [← hdiag]; gcongr with a _ b _; exact hterm a b
    _ = L + 1 / n := by field_simp

private theorem multigraphonCutDist_comap_le_of_step {κ : Type*} [Fintype κ] [MeasurableSpace κ]
    [MeasurableSingletonClass κ] {n : ℕ} [NeZero n] (U : Multigraphon S Ω μ) {g : Ω → κ}
    (hg : Measurable g)
    (hfac : ∀ A x x' z z', g x = g z → g x' = g z' → U A x x' = U A z z') (y : Fin n → Ω) :
    multigraphonCutDist (U.comap y (measurable_of_finite y) (uniformOn Set.univ)) U ≤
      (Fintype.card {A : Finset S // A.Nonempty} : ℝ) *
        (2 * ∑ k, |((uniformOn Set.univ : Measure (Fin n)).map (g ∘ y)).real {k} -
          (μ.map g).real {k}|) := by
  set ν : Measure κ := (uniformOn Set.univ : Measure (Fin n)).map (g ∘ y)
  choose b hb hU using fun A ↦
    exists_ofMatrix_eq_comap_of_factorsThrough (ν := μ.map g) (U A) hg (hfac A)
  have hmp₁ : MeasurePreserving (g ∘ y) (uniformOn Set.univ) ν := ⟨measurable_of_finite _, rfl⟩
  have hmp₂ : MeasurePreserving g μ (μ.map g) := ⟨hg, rfl⟩
  have hU_eq : U = (Multigraphon.ofMatrix (μ.map g) b hb).comap g hmp₂.measurable μ :=
    Multigraphon.ext_apply fun A x x' ↦ by simp [hU A]
  have hsample : U.comap y (measurable_of_finite y) (uniformOn Set.univ) =
      (Multigraphon.ofMatrix ν b hb).comap (g ∘ y) hmp₁.measurable (uniformOn Set.univ) :=
    Multigraphon.ext_apply fun A a c ↦ by simp [hU A]
  calc multigraphonCutDist (U.comap y (measurable_of_finite y) (uniformOn Set.univ)) U
      = multigraphonCutDist
          ((Multigraphon.ofMatrix ν b hb).comap (g ∘ y) hmp₁.measurable (uniformOn Set.univ))
          ((Multigraphon.ofMatrix (μ.map g) b hb).comap g hmp₂.measurable μ) := by
        rw [hsample]; conv_lhs => rw [hU_eq]
    _ = multigraphonCutDist (Multigraphon.ofMatrix ν b hb)
          (Multigraphon.ofMatrix (μ.map g) b hb) := by
        rw [multigraphonCutDist_comap_right _ _ hmp₂, multigraphonCutDist_comm,
          multigraphonCutDist_comap_right _ _ hmp₁, multigraphonCutDist_comm]
    _ ≤ _ := multigraphonCutDist_ofMatrix_le_two_mul_sum_abs b hb

private theorem measureReal_le_multigraphonCutDist_comap_step {κ : Type*} [Fintype κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ] {n : ℕ} [NeZero n] (U : Multigraphon S Ω μ)
    {g : Ω → κ} (hg : Measurable g)
    (hfac : ∀ A x x' z z', g x = g z → g x' = g z' → U A x x' = U A z z')
    (hM : 0 < Fintype.card {A : Finset S // A.Nonempty}) {η : ℝ} (hη : 0 < η) :
    (Measure.pi fun _ : Fin n ↦ μ).real {y | η ≤ multigraphonCutDist
        (U.comap y (measurable_of_finite y) (uniformOn Set.univ)) U} ≤
      (Fintype.card {A : Finset S // A.Nonempty} : ℝ) ^ 2 *
        (Fintype.card κ : ℝ) ^ 3 / (n * η ^ 2) := by
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure μ
  have : Nonempty κ := ⟨g x₀⟩
  set M : ℝ := (Fintype.card {A : Finset S // A.Nonempty} : ℝ)
  set c : ℝ := (Fintype.card κ : ℝ)
  have hMp : 0 < M := Nat.cast_pos.2 hM
  have hc : 0 < c := Nat.cast_pos.2 Fintype.card_pos
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  set f : κ → Ω → ℝ := fun k x ↦ ({k} : Set κ).indicator 1 (g x)
  have hfm : ∀ k, Measurable (f k) := fun k ↦
    (measurable_of_countable (({k} : Set κ).indicator (1 : κ → ℝ))).comp hg
  have hf01 : ∀ k x, f k x ∈ Set.Icc (0 : ℝ) 1 := fun k x ↦ by
    by_cases hx : g x = k <;> simp [f, hx]
  have hfreq : ∀ (y : Fin n → Ω) k,
      ((uniformOn Set.univ : Measure (Fin n)).map (g ∘ y)).real {k} =
        (∑ i, f k (y i)) / Fintype.card (Fin n) := fun y k ↦ by
    rw [← integral_indicator_one (measurableSet_singleton k),
      ← empiricalMeasureOfFintype_eq_map_uniformOn,
      integral_empiricalMeasureOfFintype (measurable_of_countable _).stronglyMeasurable,
      smul_eq_mul, inv_mul_eq_div]; simp only [f, Function.comp_apply]
  have hmean : ∀ k, (μ.map g).real {k} = ∫ x, f k x ∂μ := fun k ↦ by
    rw [← integral_indicator_one (measurableSet_singleton k),
      integral_map hg.aemeasurable (measurable_of_countable _).aestronglyMeasurable]
  have hsub : {y : Fin n → Ω | η ≤ multigraphonCutDist
      (U.comap y (measurable_of_finite y) (uniformOn Set.univ)) U} ⊆
      ⋃ k, {y | η / (2 * M * c) ≤ |(∑ i, f k (y i)) / Fintype.card (Fin n) - ∫ x, f k x ∂μ|} := by
    intro y hy; by_contra hnot
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hnot hy
    have hlt : ∑ k, |((uniformOn Set.univ : Measure (Fin n)).map (g ∘ y)).real {k} -
        (μ.map g).real {k}| < ∑ _k : κ, η / (2 * M * c) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ ↦ by
        rw [hfreq, hmean]; exact hnot k
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hlt
    have hstep : multigraphonCutDist
        (U.comap y (measurable_of_finite y) (uniformOn Set.univ)) U ≤
        M * (2 * ∑ k, |((uniformOn Set.univ : Measure (Fin n)).map (g ∘ y)).real {k} -
          (μ.map g).real {k}|) := multigraphonCutDist_comap_le_of_step U hg hfac y
    have hMc : M * (2 * (c * (η / (2 * M * c)))) = η := by field_simp
    nlinarith
  have hdev : ∀ k, (Measure.pi fun _ : Fin n ↦ μ).real {y | η / (2 * M * c) ≤
      |(∑ i, f k (y i)) / Fintype.card (Fin n) - ∫ x, f k x ∂μ|} ≤
      M ^ 2 * c ^ 2 / (n * η ^ 2) := fun k ↦
    (TauCeti.measureReal_pi_deviation_le (ν := μ) (ι := Fin n) (hfm k).aemeasurable
      (ae_of_all μ (hf01 k)) (by positivity)).trans_eq (by rw [Fintype.card_fin]; field_simp; ring)
  calc (Measure.pi fun _ : Fin n ↦ μ).real _
      ≤ ∑ k, (Measure.pi fun _ : Fin n ↦ μ).real {y | η / (2 * M * c) ≤
          |(∑ i, f k (y i)) / Fintype.card (Fin n) - ∫ x, f k x ∂μ|} :=
        (measureReal_mono hsub).trans (measureReal_iUnion_fintype_le _)
    _ ≤ ∑ _k : κ, M ^ 2 * c ^ 2 / (n * η ^ 2) := Finset.sum_le_sum fun k _ ↦ hdev k
    _ = M ^ 2 * c ^ 3 / (n * η ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

private theorem multigraphonCutDist_comap_step_bound {κ : Type*} [Fintype κ] [MeasurableSpace κ]
    [MeasurableSingletonClass κ] {n : ℕ} [NeZero n] (W U : Multigraphon S Ω μ) {g : Ω → κ}
    (hg : Measurable g)
    (hfac : ∀ A x x' z z', g x = g z → g x' = g z' → U A x x' = U A z z')
    (hM : 0 < Fintype.card {A : Finset S // A.Nonempty}) {ε : ℝ} (hε : 0 < ε)
    (hL_lt : (∑ A : {A : Finset S // A.Nonempty},
      ∫ p, |U A p.1 p.2 - W A p.1 p.2| ∂(μ.prod μ)) < ε / 3) :
    (Measure.pi fun _ : Fin n ↦ μ).real {y | ε ≤ multigraphonCutDist
        (W.comap y (measurable_of_finite y) (uniformOn Set.univ)) W} ≤
      3 * ((∑ A : {A : Finset S // A.Nonempty},
          ∫ p, |U A p.1 p.2 - W A p.1 p.2| ∂(μ.prod μ)) +
        (Fintype.card {A : Finset S // A.Nonempty} : ℝ) / n) / ε +
      9 * (Fintype.card {A : Finset S // A.Nonempty} : ℝ) ^ 2 *
        (Fintype.card κ : ℝ) ^ 3 / (n * ε ^ 2) := by
  set M : ℝ := (Fintype.card {A : Finset S // A.Nonempty} : ℝ)
  set L : ℝ := ∑ A : {A : Finset S // A.Nonempty}, ∫ p, |U A p.1 p.2 - W A p.1 p.2| ∂(μ.prod μ)
  set D : (Fin n → Ω) → ℝ := fun y ↦ ∑ A : {A : Finset S // A.Nonempty},
    (∑ a, ∑ b, |U A (y a) (y b) - W A (y a) (y b)|) / (n : ℝ) ^ 2
  have hsub : {y : Fin n → Ω | ε ≤ multigraphonCutDist
      (W.comap y (measurable_of_finite y) (uniformOn Set.univ)) W} ⊆
      {y | ε / 3 ≤ D y} ∪ {y | ε / 3 ≤ multigraphonCutDist
        (U.comap y (measurable_of_finite y) (uniformOn Set.univ)) U} := by
    intro y hy; by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot hy
    have h₁ := multigraphonCutDist_triangle
      (W.comap y (measurable_of_finite y) (uniformOn Set.univ))
      (U.comap y (measurable_of_finite y) (uniformOn Set.univ)) W
    have h₂ := multigraphonCutDist_triangle
      (U.comap y (measurable_of_finite y) (uniformOn Set.univ)) U W
    have h₃ : multigraphonCutDist (W.comap y (measurable_of_finite y) (uniformOn Set.univ))
        (U.comap y (measurable_of_finite y) (uniformOn Set.univ)) ≤ D y :=
      (multigraphonCutDist_le_sum_cutNorm_sub _ _).trans (Finset.sum_le_sum fun A _ ↦ by
        rw [Multigraphon.comap_apply, Multigraphon.comap_apply, cutNorm_sub_rev]
        exact cutNorm_comap_sub_le_avg_abs (U A) (W A) y)
    have h₄ : multigraphonCutDist U W ≤ L :=
      (multigraphonCutDist_le_sum_cutNorm_sub U W).trans (Finset.sum_le_sum fun A _ ↦ by
        simpa only [SymmKernel.coe_sub, Pi.sub_apply, Graphon.coe_toSymmKernel] using
          cutNorm_le_integral_abs μ ((U A).toSymmKernel - (W A).toSymmKernel))
    linarith
  have hintA : ∀ A, Integrable
      (fun y : Fin n → Ω ↦ (∑ a, ∑ b, |U A (y a) (y b) - W A (y a) (y b)|) / (n : ℝ) ^ 2)
      (Measure.pi fun _ ↦ μ) := fun A ↦ by
    refine (integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ ?_).div_const _
    exact (integrable_const (1 : ℝ)).mono'
      ((continuous_abs.measurable.comp ((U A).measurable.sub (W A).measurable)).comp
        (f := fun y : Fin n → Ω ↦ (y a, y b))
        ((measurable_pi_apply a).prodMk (measurable_pi_apply b))).aestronglyMeasurable
      (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_abs]
        exact abs_sub_le_iff.2 ⟨by linarith [(U A).le_one (y a) (y b), (W A).nonneg (y a) (y b)],
          by linarith [(W A).le_one (y a) (y b), (U A).nonneg (y a) (y b)]⟩)
  have hintD : Integrable D (Measure.pi fun _ : Fin n ↦ μ) :=
    integrable_finsetSum _ fun A _ ↦ hintA A
  have hD_nn : ∀ y, 0 ≤ D y := fun y ↦ Finset.sum_nonneg fun _ _ ↦
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (sq_nonneg _)
  have hD : (Measure.pi fun _ : Fin n ↦ μ).real {y | ε / 3 ≤ D y} ≤ 3 * (L + M / n) / ε := by
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hD_nn) hintD (ε / 3)
    have hED : ∫ y, D y ∂(Measure.pi fun _ ↦ μ) ≤ L + M / n := by
      dsimp only [D]; rw [integral_finsetSum _ fun A _ ↦ hintA A]
      refine (Finset.sum_le_sum fun A _ ↦ integral_sum_abs_sub_div_le_mg (U A) (W A)).trans_eq ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    rw [le_div_iff₀ hε]; nlinarith
  calc (Measure.pi fun _ : Fin n ↦ μ).real _
      ≤ (Measure.pi fun _ : Fin n ↦ μ).real {y | ε / 3 ≤ D y} +
          (Measure.pi fun _ : Fin n ↦ μ).real {y | ε / 3 ≤ multigraphonCutDist
            (U.comap y (measurable_of_finite y) (uniformOn Set.univ)) U} :=
        (measureReal_mono hsub).trans (measureReal_union_le _ _)
    _ ≤ 3 * (L + M / n) / ε + M ^ 2 * (Fintype.card κ : ℝ) ^ 3 / (n * (ε / 3) ^ 2) :=
        add_le_add hD (measureReal_le_multigraphonCutDist_comap_step U hg hfac hM (by positivity))
    _ = _ := by ring

private theorem multigraphonCutDist_comap_tendsto_inProbability_cg
    [MeasurableSpace.CountablyGenerated Ω] (W : Multigraphon S Ω μ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin (n + 1) ↦ μ).real
      {y | ε ≤ multigraphonCutDist
        (W.comap y (measurable_of_finite y) (uniformOn Set.univ)) W}) atTop (𝓝 0) := by
  by_cases hM0 : Fintype.card {A : Finset S // A.Nonempty} = 0
  · have : IsEmpty {A : Finset S // A.Nonempty} := Fintype.card_eq_zero_iff.mp hM0
    have hzero : ∀ (n : ℕ) (y : Fin (n + 1) → Ω),
        multigraphonCutDist (W.comap y (measurable_of_finite y) (uniformOn Set.univ)) W = 0 :=
      fun n y ↦ le_antisymm
        ((multigraphonCutDist_le _ _ (TauCeti.isCoupling_prod (uniformOn Set.univ) μ)).trans_eq
          (Finset.sum_of_isEmpty _)) (multigraphonCutDist_nonneg _ _)
    have hempty : ∀ n : ℕ, {y : Fin (n + 1) → Ω | ε ≤ multigraphonCutDist
        (W.comap y (measurable_of_finite y) (uniformOn Set.univ)) W} = ∅ := fun n ↦ by
      ext y; simp [hzero, not_le.2 hε]
    simp [hempty]
  · have hM : 0 < Fintype.card {A : Finset S // A.Nonempty} := Nat.pos_of_ne_zero hM0
    have : Nonempty {A : Finset S // A.Nonempty} := Fintype.card_pos_iff.mp hM
    set M : ℝ := (Fintype.card {A : Finset S // A.Nonempty} : ℝ)
    have hMp : 0 < M := Nat.cast_pos.2 hM
    refine Metric.tendsto_atTop.2 fun δ hδ ↦ ?_
    set τ := min (ε / (3 * M)) (ε * δ / (12 * M))
    have hτ : 0 < τ := lt_min (by positivity) (by positivity)
    have hev : ∀ A : {A : Finset S // A.Nonempty}, ∀ᶠ k in atTop,
        eLpNorm ((fun z : Ω × Ω ↦ countableStepGraphonAvg (W A) k z.1 z.2) -
          fun z : Ω × Ω ↦ W A z.1 z.2) 1 (μ.prod μ) < ENNReal.ofReal τ := fun A ↦
      (tendsto_eLpNorm_countableStepGraphonAvg (W A)).eventually
        (gt_mem_nhds (ENNReal.ofReal_pos.2 hτ))
    obtain ⟨k, hk⟩ := (Filter.eventually_all.2 hev).exists
    let U : Multigraphon S Ω μ := ⟨fun A ↦ countableStepGraphonAvg (W A) k⟩
    have hLA : ∀ A, ∫ p, |U A p.1 p.2 - W A p.1 p.2| ∂(μ.prod μ) < τ := fun A ↦ by
      have h : (eLpNorm ((fun z : Ω × Ω ↦ U A z.1 z.2) - fun z : Ω × Ω ↦ W A z.1 z.2)
          1 (μ.prod μ)).toReal < τ := ENNReal.toReal_lt_of_lt_ofReal (hk A)
      have hmeas : AEStronglyMeasurable
          ((fun z : Ω × Ω ↦ U A z.1 z.2) - fun z : Ω × Ω ↦ W A z.1 z.2) (μ.prod μ) :=
        ((U A).measurable.sub (W A).measurable).aestronglyMeasurable
      rw [eLpNorm_one_eq_lintegral_eNorm hmeas, ← integral_norm_eq_lintegral_eNorm hmeas] at h
      simpa only [Pi.sub_apply, Real.norm_eq_abs] using h
    have hLsum : (∑ A : {A : Finset S // A.Nonempty},
        ∫ p, |U A p.1 p.2 - W A p.1 p.2| ∂(μ.prod μ)) < M * τ :=
      (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun A _ ↦ hLA A).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
    set P := Finpartition.countablePartition Ω k
    have hP : ∀ p ∈ P.parts, MeasurableSet p :=
      fun _ hp ↦ Finpartition.measurableSet_of_mem_countablePartition Ω k hp
    let _ : MeasurableSpace P.parts := ⊤
    have : MeasurableSingletonClass P.parts := ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩
    have hg : Measurable P.indexedPartition.index :=
      Finpartition.measurable_indexedPartition_index P hP
    have hfac : ∀ A x x' z z', P.indexedPartition.index x = P.indexedPartition.index z →
        P.indexedPartition.index x' = P.indexedPartition.index z' → U A x x' = U A z z' := by
      intro A x x' z z' hx hx'
      simp only [U, Multigraphon.coe_mk, countableStepGraphonAvg_apply]
      rw [stepGraphonAvg_apply P hP (W A) (P.indexedPartition.mem_index x)
          (P.indexedPartition.mem_index x'),
        stepGraphonAvg_apply P hP (W A) (P.indexedPartition.mem_index z)
          (P.indexedPartition.mem_index z'), hx, hx']
    set B_const := 3 * M / ε + 9 * M ^ 2 * (Fintype.card P.parts : ℝ) ^ 3 / ε ^ 2 with hBdef
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * B_const / δ)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hn1 : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    have hL3 : (∑ A : {A : Finset S // A.Nonempty},
        ∫ p, |U A p.1 p.2 - W A p.1 p.2| ∂(μ.prod μ)) < ε / 3 :=
      hLsum.trans_le ((mul_le_mul_of_nonneg_left (min_le_left _ _) hMp.le).trans_eq (by field_simp))
    have hbound := multigraphonCutDist_comap_step_bound (n := n + 1) W U hg hfac hM hε hL3
    set L := ∑ A : {A : Finset S // A.Nonempty}, ∫ p, |U A p.1 p.2 - W A p.1 p.2| ∂(μ.prod μ)
    have hsplit : 3 * (L + M / ((n + 1 : ℕ) : ℝ)) / ε +
        9 * M ^ 2 * (Fintype.card P.parts : ℝ) ^ 3 / (((n + 1 : ℕ) : ℝ) * ε ^ 2) =
        3 * L / ε + B_const / ((n + 1 : ℕ) : ℝ) := by rw [hBdef]; field_simp; ring
    have hfirst : 3 * L / ε < δ / 4 := by
      have hMτ : M * τ ≤ ε * δ / 12 :=
        (mul_le_mul_of_nonneg_left (min_le_right _ _) hMp.le).trans_eq (by field_simp)
      rw [div_lt_iff₀ hε]; linarith
    have hsecond : B_const / ((n + 1 : ℕ) : ℝ) < δ / 2 := by
      rw [div_lt_iff₀ hn1]
      have : (N : ℝ) < (n + 1 : ℕ) := by exact_mod_cast Nat.lt_succ_of_le hn
      rw [div_lt_iff₀ hδ] at hN; nlinarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]; linarith

private theorem multigraphonCutDist_comap_tendsto_inProbability (W : Multigraphon S Ω μ)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin (n + 1) ↦ μ).real
      {y | ε ≤ multigraphonCutDist
        (W.comap y (measurable_of_finite y) (uniformOn Set.univ)) W}) atTop (𝓝 0) := by
  obtain ⟨q, hq, V, rfl⟩ := W.exists_comap_natBool
  have hmp : MeasurePreserving q μ (μ.map q) := ⟨hq, rfl⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (multigraphonCutDist_comap_tendsto_inProbability_cg V hε)
    (fun _ ↦ measureReal_nonneg) fun n ↦ ?_
  have hset : {y : Fin (n + 1) → Ω | ε ≤ multigraphonCutDist
      ((V.comap q hq μ).comap y (measurable_of_finite y) (uniformOn Set.univ))
      (V.comap q hq μ)} = (fun y i ↦ q (y i)) ⁻¹'
        {z | ε ≤ multigraphonCutDist
          (V.comap z (measurable_of_finite z) (uniformOn Set.univ)) V} := by
    ext y; simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    rw [multigraphonCutDist_comap_right _ _ hmp]; congr! 2; ext A a b; simp
  have hmeas : Measurable fun (y : Fin (n + 1) → Ω) (i : Fin (n + 1)) ↦ q (y i) :=
    measurable_pi_iff.2 fun i ↦ hq.comp (measurable_pi_apply i)
  have hmap : (Measure.pi fun _ : Fin (n + 1) ↦ μ).map (fun y i ↦ q (y i)) =
      Measure.pi fun _ ↦ μ.map q := Measure.pi_map_pi fun _ ↦ hq.aemeasurable
  rw [hset, measureReal_def, measureReal_def, ← hmap]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (Measure.le_map_apply hmeas.aemeasurable _)

/-- **Multigraphon Second Sampling Lemma.** For any `MultiplexKernel` `K` on an arbitrary
probability carrier `(Ω, μ)` and every `ε > 0`, the `sampleMultiplex K n`-probability that the
empirical multigraphon `finiteMultiplexMultigraphon G` lies at joint coupling cut distance at least
`ε` from `K.toMultigraphon` converges to `0` as `n → ∞`. -/
theorem sampleMultiplex_multigraphonCutDist_tendsto_inProbability (K : MultiplexKernel S Ω μ)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (sampleMultiplex K n).real
      {G | ε ≤ multigraphonCutDist (finiteMultiplexMultigraphon G) K.toMultigraphon})
      atTop (𝓝 0) := by
  by_cases hM0 : Fintype.card {A : Finset S // A.Nonempty} = 0
  · have : IsEmpty {A : Finset S // A.Nonempty} := Fintype.card_eq_zero_iff.mp hM0
    have hempty : ∀ n : ℕ, {G : S → SimpleGraph (Fin n) | ε ≤ multigraphonCutDist
        (finiteMultiplexMultigraphon G) K.toMultigraphon} = ∅ := fun n ↦ by
      ext G
      have h0 : multigraphonCutDist (finiteMultiplexMultigraphon G) K.toMultigraphon = 0 :=
        le_antisymm ((multigraphonCutDist_le _ _ (TauCeti.isCoupling_prod volume μ)).trans_eq
          (Finset.sum_of_isEmpty _)) (multigraphonCutDist_nonneg _ _)
      simp [h0, not_le.2 hε]
    simp [hempty]
  · have hM : 0 < Fintype.card {A : Finset S // A.Nonempty} := Nat.pos_of_ne_zero hM0
    have : Nonempty {A : Finset S // A.Nonempty} := Fintype.card_pos_iff.mp hM
    set M : ℝ := (Fintype.card {A : Finset S // A.Nonempty} : ℝ)
    have hMp : 0 < M := Nat.cast_pos.2 hM
    rw [← tendsto_add_atTop_iff_nat 1]
    have hround : Tendsto (fun n : ℕ ↦ M * (2 * 4 ^ (n + 1) *
        Real.exp (-(ε / (2 * M) * (n + 1 : ℕ) - 1) ^ 2 / 2))) atTop (𝓝 0) := by
      simpa only [mul_zero] using ((tendsto_add_atTop_iff_nat 1).2
        (tendsto_two_mul_four_pow_mul_exp (by positivity : 0 < ε / (2 * M)))).const_mul M
    have hpoint := multigraphonCutDist_comap_tendsto_inProbability K.toMultigraphon (half_pos hε)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [add_zero] using hround.add hpoint)
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [eventually_ge_atTop ⌈2 * M / ε⌉₊] with n hn
    have hn' : 2 * M / ε ≤ ((n + 1 : ℕ) : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hn.trans (Nat.le_succ n))
    have h1 : 1 ≤ ε / (2 * M) * ((n + 1 : ℕ) : ℝ) := by
      rw [div_le_iff₀ hε] at hn'; rw [div_mul_eq_mul_div, one_le_div (by positivity)]; linarith
    rw [← map_exposedMultiplex K,
      map_measureReal_apply (measurable_exposedMultiplex K) MeasurableSet.of_discrete]
    have hincl : exposedMultiplex (n := n + 1) K ⁻¹'
        {G | ε ≤ multigraphonCutDist (finiteMultiplexMultigraphon G) K.toMultigraphon} ⊆
        (⋃ A : {A : Finset S // A.Nonempty}, {x | ε / (2 * M) ≤ cutNorm (uniformOn Set.univ)
          ((Multigraphon.ofFiniteMultiplexOnFin (exposedMultiplex K x) A).toSymmKernel -
            (K.toMultigraphon.comap (fun i ↦ (x i).1) (measurable_of_finite _)
              (uniformOn Set.univ) A).toSymmKernel)}) ∪
        (fun x i ↦ (x i).1) ⁻¹' {y : Fin (n + 1) → Ω | ε / 2 ≤ multigraphonCutDist
          (K.toMultigraphon.comap y (measurable_of_finite y) (uniformOn Set.univ))
          K.toMultigraphon} := by
      intro x hx; by_contra hnot
      simp only [Set.mem_union, Set.mem_iUnion, Set.mem_preimage, Set.mem_ofPred_eq, not_or,
        not_exists, not_le] at hx hnot
      have hcell : multigraphonCutDist (finiteMultiplexMultigraphon (exposedMultiplex K x))
          (Multigraphon.ofFiniteMultiplexOnFin (exposedMultiplex K x)) = 0 := by
        rw [finiteMultiplexMultigraphon_eq_comap, multigraphonCutDist_comm,
          multigraphonCutDist_comap_right _ _
            (TauCeti.unitInterval.measurePreserving_cellFin (m := n + 1)),
          multigraphonCutDist_self]
      have htri1 := multigraphonCutDist_triangle
        (finiteMultiplexMultigraphon (exposedMultiplex K x))
        (Multigraphon.ofFiniteMultiplexOnFin (exposedMultiplex K x)) K.toMultigraphon
      have htri2 := multigraphonCutDist_triangle
        (Multigraphon.ofFiniteMultiplexOnFin (exposedMultiplex K x))
        (K.toMultigraphon.comap (fun i ↦ (x i).1) (measurable_of_finite _) (uniformOn Set.univ))
        K.toMultigraphon
      have hsum_lt : multigraphonCutDist
          (Multigraphon.ofFiniteMultiplexOnFin (exposedMultiplex K x))
          (K.toMultigraphon.comap (fun i ↦ (x i).1) (measurable_of_finite _)
            (uniformOn Set.univ)) < ε / 2 :=
        (multigraphonCutDist_le_sum_cutNorm_sub _ _).trans_lt
          ((Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun A _ ↦ hnot.1 A).trans_eq
            (by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              change M * _ = _; field_simp))
      linarith
    have hpos : Measurable fun (x : Fin (n + 1) → Ω × (Fin (n + 1) → ℝ)) (i : Fin (n + 1)) ↦
        (x i).1 := measurable_pi_iff.2 fun i ↦ measurable_fst.comp (measurable_pi_apply i)
    have hround_le : (exposureMeasure μ (n + 1)).real
        (⋃ A : {A : Finset S // A.Nonempty}, {x | ε / (2 * M) ≤ cutNorm (uniformOn Set.univ)
          ((Multigraphon.ofFiniteMultiplexOnFin (exposedMultiplex K x) A).toSymmKernel -
            (K.toMultigraphon.comap (fun i ↦ (x i).1) (measurable_of_finite _)
              (uniformOn Set.univ) A).toSymmKernel)}) ≤
        M * (2 * 4 ^ (n + 1) * Real.exp (-(ε / (2 * M) * (n + 1 : ℕ) - 1) ^ 2 / 2)) :=
      (measureReal_iUnion_fintype_le _).trans
        ((Finset.sum_le_sum fun A _ ↦
            exposedMultiplex_layer_cutNorm_concentration K A h1).trans_eq
          (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]))
    refine (measureReal_mono hincl).trans
      ((measureReal_union_le _ _).trans (add_le_add hround_le ?_))
    rw [measureReal_def, measureReal_def, ← map_fst_exposureMeasure μ (n + 1)]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (Measure.le_map_apply hpos.aemeasurable _)

end SecondSampling

/-! ### 2. Separation of consistent multigraphons by edge-colored homomorphism densities -/

section Separation

variable {S : Type*} [Fintype S]
variable {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
variable {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]

private theorem exists_multigraphonCutDist_finiteMultiplex_lt
    (K₁ : MultiplexKernel S Ω₁ μ₁) (K₂ : MultiplexKernel S Ω₂ μ₂)
    (h : ∀ n, sampleMultiplex K₁ n = sampleMultiplex K₂ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (G : S → SimpleGraph (Fin n)),
      multigraphonCutDist (finiteMultiplexMultigraphon G) K₁.toMultigraphon < ε ∧
        multigraphonCutDist (finiteMultiplexMultigraphon G) K₂.toMultigraphon < ε := by
  have h1 := (tendsto_order.1
    (sampleMultiplex_multigraphonCutDist_tendsto_inProbability K₁ hε)).2 (1 / 2) (by norm_num)
  have h2 := (tendsto_order.1
    (sampleMultiplex_multigraphonCutDist_tendsto_inProbability K₂ hε)).2 (1 / 2) (by norm_num)
  obtain ⟨n, h1n, h2n⟩ := (h1.and h2).exists
  rw [h n] at h1n
  have hne : {G : S → SimpleGraph (Fin n) |
      ε ≤ multigraphonCutDist (finiteMultiplexMultigraphon G) K₁.toMultigraphon} ∪
      {G | ε ≤ multigraphonCutDist (finiteMultiplexMultigraphon G) K₂.toMultigraphon} ≠
      Set.univ := by
    intro heq
    have hu := measureReal_union_le (μ := sampleMultiplex K₂ n)
      {G : S → SimpleGraph (Fin n) |
        ε ≤ multigraphonCutDist (finiteMultiplexMultigraphon G) K₁.toMultigraphon}
      {G | ε ≤ multigraphonCutDist (finiteMultiplexMultigraphon G) K₂.toMultigraphon}
    rw [heq, probReal_univ] at hu; linarith
  obtain ⟨G, hG⟩ := Set.nonempty_compl.2 hne
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hG
  exact ⟨n, G, hG⟩

/-- **Inverse counting for consistent multigraphons.** Two consistent `S`-indexed multigraphons on
arbitrary probability carriers whose edge-colored homomorphism densities agree on all finite
edge-colored simple graphs on `Fin k` (`k : ℕ`) have joint coupling cut distance zero. -/
theorem multigraphonCutDist_eq_zero_of_forall_multiplexHomDensity_eq
    (U : Multigraphon S Ω₁ μ₁) (W : Multigraphon S Ω₂ μ₂)
    (hU : U.IsConsistent) (hW : W.IsConsistent)
    (h : ∀ (k : ℕ) (H : SimpleGraph (Fin k)) (c : Sym2 (Fin k) → {A : Finset S // A.Nonempty}),
      multiplexHomDensity H c U = multiplexHomDensity H c W) :
    multigraphonCutDist U W = 0 := by
  obtain ⟨K₁, hK₁⟩ := U.isConsistent_iff.1 hU
  obtain ⟨K₂, hK₂⟩ := W.isConsistent_iff.1 hW
  have hK_hom : ∀ (k : ℕ) (H : SimpleGraph (Fin k))
      (c : Sym2 (Fin k) → {A : Finset S // A.Nonempty}),
      multiplexHomDensity H c K₁.toMultigraphon = multiplexHomDensity H c K₂.toMultigraphon :=
    fun k H c ↦ by
      have hb₁ := abs_multiplexHomDensity_sub_le_multigraphonCutDist H c U K₁.toMultigraphon
      have hb₂ := abs_multiplexHomDensity_sub_le_multigraphonCutDist H c W K₂.toMultigraphon
      rw [hK₁, mul_zero, abs_nonpos_iff, sub_eq_zero] at hb₁
      rw [hK₂, mul_zero, abs_nonpos_iff, sub_eq_zero] at hb₂
      rw [← hb₁, ← hb₂, h k H c]
  have hK₁₂ : multigraphonCutDist K₁.toMultigraphon K₂.toMultigraphon = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (multigraphonCutDist_nonneg _ _)
    obtain ⟨n, G, hG₁, hG₂⟩ := exists_multigraphonCutDist_finiteMultiplex_lt K₁ K₂
      (fun n ↦ sampleMultiplex_eq_of_forall_multiplexHomDensity_eq K₁ K₂ n (hK_hom n)) (half_pos hε)
    have htri := multigraphonCutDist_triangle K₁.toMultigraphon (finiteMultiplexMultigraphon G)
      K₂.toMultigraphon
    rw [multigraphonCutDist_comm K₁.toMultigraphon (finiteMultiplexMultigraphon G)] at htri
    linarith
  refine le_antisymm ?_ (multigraphonCutDist_nonneg _ _)
  calc multigraphonCutDist U W
      ≤ multigraphonCutDist U K₁.toMultigraphon + multigraphonCutDist K₁.toMultigraphon W :=
        multigraphonCutDist_triangle _ _ _
    _ ≤ multigraphonCutDist U K₁.toMultigraphon +
          (multigraphonCutDist K₁.toMultigraphon K₂.toMultigraphon +
            multigraphonCutDist K₂.toMultigraphon W) :=
        add_le_add le_rfl (multigraphonCutDist_triangle _ _ _)
    _ = 0 := by rw [hK₁, hK₁₂, multigraphonCutDist_comm K₂.toMultigraphon W, hK₂]; ring

/-- **Separation Theorem for Consistent Multigraphons.** Two consistent `S`-indexed multigraphons
on arbitrary probability carriers lie at joint coupling cut distance zero if and only if they have
the same edge-colored homomorphism density for every finite edge-colored simple graph. -/
theorem multigraphonCutDist_eq_zero_iff_forall_multiplexHomDensity_eq.{u}
    (U : Multigraphon S Ω₁ μ₁) (W : Multigraphon S Ω₂ μ₂)
    (hU : U.IsConsistent) (hW : W.IsConsistent) :
    multigraphonCutDist U W = 0 ↔
      ∀ (V : Type u) [Fintype V] (H : SimpleGraph V) (c : Sym2 V → {A : Finset S // A.Nonempty}),
        multiplexHomDensity H c U = multiplexHomDensity H c W := by
  refine ⟨fun h0 V _ H c ↦ ?_, fun hall ↦
    multigraphonCutDist_eq_zero_of_forall_multiplexHomDensity_eq U W hU hW fun k H c ↦ ?_⟩
  · have hb := abs_multiplexHomDensity_sub_le_multigraphonCutDist H c U W
    rw [h0, mul_zero, abs_nonpos_iff, sub_eq_zero] at hb
    exact hb
  · let e : Fin k ≃ ULift.{u} (Fin k) := Equiv.ulift.symm
    have hEq := hall (ULift.{u} (Fin k)) (H.map e.toEmbedding) (fun d ↦ c (Sym2.map e.symm d))
    rwa [multiplexHomDensity_eq_of_equiv e H c U, multiplexHomDensity_eq_of_equiv e H c W] at hEq

end Separation

/-! ### 3. Random multiplex convergence in probability from expected homomorphism densities -/

section RandomConvergence

section InjBound

variable {S : Type*}

private theorem multiplexInjHomDensity_le_one {V W : Type*} [Fintype V] [Fintype W]
    (H : SimpleGraph V) (c : Sym2 V → {A : Finset S // A.Nonempty}) (G : S → SimpleGraph W) :
    multiplexInjHomDensity H c G ≤ 1 := by
  classical
  rw [multiplexInjHomDensity_def]
  by_cases hd0 : (Fintype.card W).descFactorial (Fintype.card V) = 0
  · simp [hd0]
  · rw [div_le_one (Nat.cast_pos.2 (Nat.pos_of_ne_zero hd0))]
    let emb : {φ : V → W // Function.Injective φ ∧
        ∀ a b, H.Adj a b → (multiplexInter G (c s(a, b)).1).Adj (φ a) (φ b)} →
        {φ : V → W // Function.Injective φ} := fun φ ↦ ⟨φ.1, φ.2.1⟩
    have hemb : Function.Injective emb := fun φ₁ φ₂ h ↦
      Subtype.ext (congrArg (Subtype.val : {φ : V → W // Function.Injective φ} → _) h)
    calc (Nat.card {φ : V → W // Function.Injective φ ∧
            ∀ a b, H.Adj a b → (multiplexInter G (c s(a, b)).1).Adj (φ a) (φ b)} : ℝ)
        ≤ (Fintype.card {φ : V → W // Function.Injective φ} : ℝ) := by
          rw [Nat.card_eq_fintype_card]; exact_mod_cast Fintype.card_le_of_injective emb hemb
      _ = ((Fintype.card W).descFactorial (Fintype.card V) : ℝ) := by
          rw [Fintype.card_subtype_injective]

end InjBound

variable {S : Type*} [Fintype S]
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private abbrev EdgeColoredGraphIdx (S : Type*) :=
  Σ k : ℕ, SimpleGraph (Fin k) × (Sym2 (Fin k) → {A : Finset S // A.Nonempty})

private theorem eq_dirac_of_consistent_and_homDensity_moments
    (W : Multigraphon S Ω μ) (hW : W.IsConsistent)
    (ρ : ProbabilityMeasure (MultigraphonSpaceI S))
    (hρ_cons : (ρ : Measure (MultigraphonSpaceI S))
      {x : MultigraphonSpaceI S | ∃ U : Multigraphon S I (volume : Measure I),
        x = SeparationQuotient.mk U ∧ U.IsConsistent}ᶜ = 0)
    (hρ_mom : ∀ (k : ℕ) (H : SimpleGraph (Fin k))
      (c : Sym2 (Fin k) → {A : Finset S // A.Nonempty}),
      ∫ x, multiplexHomDensityBCF H c x ∂(ρ : Measure (MultigraphonSpaceI S)) =
        multiplexHomDensity H c W) :
    ρ = ⟨Measure.dirac (toMultigraphonSpaceI (SeparationQuotient.mk W)), inferInstance⟩ := by
  classical
  let ν : Measure (MultigraphonSpaceI S) := (ρ : Measure (MultigraphonSpaceI S))
  have : IsProbabilityMeasure ν := ρ.prop
  let w₀ : MultigraphonSpaceI S := toMultigraphonSpaceI (SeparationQuotient.mk W)
  have hw₀ : w₀ = SeparationQuotient.mk W.unitIntervalRepr := toMultigraphonSpaceI_mk W
  have hWI_cons : W.unitIntervalRepr.IsConsistent :=
    hW.of_multigraphonCutDist_eq_zero W.multigraphonCutDist_unitIntervalRepr
  have hρ_hom : ∀ p : EdgeColoredGraphIdx S,
      ∀ᵐ x ∂ν, multiplexHomDensityOnSpace p.2.1 p.2.2 x = multiplexHomDensity p.2.1 p.2.2 W := by
    rintro ⟨k, H, c⟩
    by_cases hS : Nonempty S
    · obtain ⟨s₀⟩ := hS
      let fallback : {A : Finset S // A.Nonempty} := ⟨{s₀}, Finset.singleton_nonempty s₀⟩
      let eSum : Fin k ⊕ Fin k ≃ Fin (k + k) := finSumFinEquiv
      let H2 : SimpleGraph (Fin (k + k)) := (H ⊕g H).map eSum.toEmbedding
      let c2 : Sym2 (Fin (k + k)) → {A : Finset S // A.Nonempty} :=
        fun d ↦ sumEdgeColoring c c fallback (Sym2.map eSum.symm d)
      have hsq : ∀ x : MultigraphonSpaceI S,
          multiplexHomDensityBCF H2 c2 x = (multiplexHomDensityBCF H c x) ^ 2 := fun x ↦ by
        obtain ⟨U, rfl⟩ := SeparationQuotient.surjective_mk x
        simp only [multiplexHomDensityBCF_apply, multiplexHomDensityOnSpace_mk, H2, c2]
        rw [multiplexHomDensity_eq_of_equiv eSum (H ⊕g H) (sumEdgeColoring c c fallback) U,
          multiplexHomDensity_sum, sq]
      have hsqW : multiplexHomDensity H2 c2 W = (multiplexHomDensity H c W) ^ 2 := by
        dsimp only [H2, c2]
        rw [multiplexHomDensity_eq_of_equiv eSum (H ⊕g H) (sumEdgeColoring c c fallback) W,
          multiplexHomDensity_sum, sq]
      let f : MultigraphonSpaceI S → ℝ := fun x ↦ multiplexHomDensityBCF H c x
      let t₀ : ℝ := multiplexHomDensity H c W
      have hf_cont : Continuous f := (multiplexHomDensityBCF H c).continuous
      have hint_f : Integrable f ν :=
        hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
      have hint_f2 : Integrable (fun x ↦ (f x) ^ 2) ν :=
        (hf_cont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hint_diff : Integrable (fun x ↦ (f x - t₀) ^ 2) ν :=
        ((hf_cont.sub continuous_const).pow 2).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hint_sub : Integrable (fun x ↦ (f x) ^ 2 - 2 * t₀ * f x) ν :=
        hint_f2.sub (hint_f.const_mul (2 * t₀))
      have hint_zero : ∫ x, (f x - t₀) ^ 2 ∂ν = 0 := by
        have hexp : (fun x ↦ (f x - t₀) ^ 2) = fun x ↦ (f x) ^ 2 - 2 * t₀ * f x + t₀ ^ 2 := by
          funext x; ring
        have hm2 : ∫ x, (f x) ^ 2 ∂ν = t₀ ^ 2 := by
          have := hρ_mom (k + k) H2 c2
          simp_rw [hsq] at this
          simpa [f, t₀, hsqW] using this
        have hm1 : ∫ x, f x ∂ν = t₀ := hρ_mom k H c
        rw [hexp, integral_add hint_sub (integrable_const (t₀ ^ 2)),
          integral_sub hint_f2 (hint_f.const_mul (2 * t₀)), integral_const_mul,
          integral_const, probReal_univ, smul_eq_mul, one_mul, hm2, hm1]
        ring
      have hae0 := (integral_eq_zero_iff_of_nonneg_ae
        (ae_of_all ν fun x ↦ sq_nonneg (f x - t₀)) hint_diff).1 hint_zero
      exact hae0.mono fun x (hx : (f x - t₀) ^ 2 = 0) ↦ by
        simpa only [f, t₀, multiplexHomDensityBCF_apply] using sub_eq_zero.1 (sq_eq_zero_iff.1 hx)
    · have hH : H = ⊥ := by
        ext a b; simp only [SimpleGraph.bot_adj, iff_false]
        intro _; obtain ⟨s, _⟩ := (c s(a, b)).2; exact hS ⟨s⟩
      subst hH
      refine ae_of_all ν fun x ↦ ?_
      obtain ⟨U, rfl⟩ := SeparationQuotient.surjective_mk x
      simp [multiplexHomDensity_bot]
  have : Countable (EdgeColoredGraphIdx S) := by
    classical exact inferInstance
  have hae_all : ∀ᵐ x ∂ν, ∀ p : EdgeColoredGraphIdx S,
      multiplexHomDensityOnSpace p.2.1 p.2.2 x = multiplexHomDensity p.2.1 p.2.2 W :=
    ae_all_iff.2 hρ_hom
  have hae_cons : ∀ᵐ x ∂ν, ∃ U : Multigraphon S I (volume : Measure I),
      x = SeparationQuotient.mk U ∧ U.IsConsistent := by
    rw [ae_iff]
    exact hρ_cons
  have hae_eq : ∀ᵐ x ∂ν, x = w₀ := by
    filter_upwards [hae_cons, hae_all] with x hx hall
    obtain ⟨U, hxU, hU_cons⟩ := hx
    rw [hxU, hw₀, multigraphonSpace_mk_eq_mk_iff]
    refine multigraphonCutDist_eq_zero_of_forall_multiplexHomDensity_eq U W.unitIntervalRepr
      hU_cons hWI_cons fun k H c ↦ ?_
    have h1 := hall ⟨k, H, c⟩
    rw [hxU, multiplexHomDensityOnSpace_mk] at h1
    rw [h1, multiplexHomDensity_unitIntervalRepr]
  have hsing : ν {w₀} = 1 := by
    have hcompl : ν ({w₀}ᶜ : Set (MultigraphonSpaceI S)) = 0 := by
      have heq : ({w₀}ᶜ : Set (MultigraphonSpaceI S)) = {x | x ≠ w₀} := rfl
      rw [heq]
      exact ae_iff.1 hae_eq
    exact (prob_compl_eq_zero_iff (measurableSet_singleton w₀)).1 hcompl
  ext s hs
  rw [ProbabilityMeasure.coe_mk, Measure.dirac_apply' w₀ hs]
  by_cases hw : w₀ ∈ s
  · have hle1 : ν s ≤ 1 := prob_le_one
    have hge1 : 1 ≤ ν s := hsing ▸ measure_mono (Set.singleton_subset_iff.2 hw)
    simpa [Set.indicator_of_mem hw] using le_antisymm hle1 hge1
  · have hsub : s ⊆ {w₀}ᶜ := fun y hy hwy ↦ hw (hwy ▸ hy)
    have hcompl : ν ({w₀}ᶜ : Set (MultigraphonSpaceI S)) = 0 :=
      (prob_compl_eq_zero_iff (measurableSet_singleton w₀)).2 hsing
    simpa [Set.indicator_of_notMem hw] using measure_mono_null hsub hcompl

/-- **Random Multiplex Convergence in Probability from Expected Homomorphism Densities.**
Let `W` be a deterministic consistent `S`-indexed multigraphon on an arbitrary probability space
`(Ω, μ)`, and let `G n : Θ n → (S → SimpleGraph (Fin (m n)))` be a sequence of random finite
multiplexes on probability spaces `(Θ n, P n)`. If
`𝔼_n[t(H, c; W^{G n})] → t(H, c; W)` as `n → ∞` for every finite edge-colored simple graph `(H, c)`
on `Fin k`, then `P n {θ | ε ≤ δ_{□, S}(W^{G n θ}, W)} → 0` for every `ε > 0`. -/
theorem tendsto_measureReal_multigraphonCutDist_of_forall_integral_multiplexHomDensity_tendsto
    {Θ : ℕ → Type*} [∀ n, MeasurableSpace (Θ n)] (P : ∀ n, Measure (Θ n))
    [∀ n, IsProbabilityMeasure (P n)] {m : ℕ → ℕ}
    (G : ∀ n, Θ n → (S → SimpleGraph (Fin (m n)))) (hG : ∀ n, Measurable (G n))
    (W : Multigraphon S Ω μ) (hW : W.IsConsistent)
    (hmom : ∀ (k : ℕ) (H : SimpleGraph (Fin k)) (c : Sym2 (Fin k) → {A : Finset S // A.Nonempty}),
      Tendsto (fun n ↦ ∫ θ, multiplexHomDensity H c (finiteMultiplexMultigraphon (G n θ)) ∂P n)
        atTop (𝓝 (multiplexHomDensity H c W)))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (P n).real
      {θ | ε ≤ multigraphonCutDist (finiteMultiplexMultigraphon (G n θ)) W}) atTop (𝓝 0) := by
  let embFin : ∀ k, (S → SimpleGraph (Fin k)) → MultigraphonSpaceI S :=
    fun _ H ↦ SeparationQuotient.mk (finiteMultiplexMultigraphon H)
  let X : ∀ n, Θ n → MultigraphonSpaceI S := fun n θ ↦ embFin (m n) (G n θ)
  have hX_meas : ∀ n, Measurable (X n) := fun n ↦
    (measurable_of_finite (embFin (m n))).comp (hG n)
  let ν : ℕ → ProbabilityMeasure (MultigraphonSpaceI S) := fun n ↦
    ⟨(P n).map (X n), (Measure.isProbabilityMeasure_map_iff (hX_meas n).aemeasurable).2
      inferInstance⟩
  let w₀ : MultigraphonSpaceI S := toMultigraphonSpaceI (SeparationQuotient.mk W)
  let δ₀ : ProbabilityMeasure (MultigraphonSpaceI S) := ⟨Measure.dirac w₀, inferInstance⟩
  have hν_tendsto : Tendsto ν atTop (𝓝 δ₀) := by
    refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
    obtain ⟨ρ, φ, hφ, hlim⟩ := exists_subseq_tendsto_probabilityMeasure_multigraphon (ν ∘ ns)
    refine ⟨φ, ?_⟩
    have hρ_eq : ρ = δ₀ := by
      refine eq_dirac_of_consistent_and_homDensity_moments W hW ρ ?_ fun k H c ↦ ?_
      · let Cset : Set (MultigraphonSpaceI S) :=
          {x | ∃ U : Multigraphon S I (volume : Measure I),
            x = SeparationQuotient.mk U ∧ U.IsConsistent}
        have hC_closed : IsClosed Cset := isClosed_setOf_isConsistent_multigraphonSpaceI
        have hsupp : ∀ j, ((ν (ns (φ j)) : Measure (MultigraphonSpaceI S)) Csetᶜ) = 0 := fun j ↦ by
          change (P (ns (φ j))).map (X (ns (φ j))) Csetᶜ = 0
          rw [Measure.map_apply (hX_meas _) hC_closed.isOpen_compl.measurableSet]
          have hempty : X (ns (φ j)) ⁻¹' Csetᶜ = ∅ := by
            ext θ; simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_empty_iff_false,
              iff_false, not_not]
            exact ⟨finiteMultiplexMultigraphon (G _ θ), rfl,
              isConsistent_finiteMultiplexMultigraphon _⟩
          rw [hempty, measure_empty]
        have hopen : IsOpen Csetᶜ := hC_closed.isOpen_compl
        have hport := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim hopen
        have hliminf : liminf (fun j ↦ ((ν ∘ ns ∘ φ) j : Measure (MultigraphonSpaceI S)) Csetᶜ)
            atTop = 0 := by simp [Function.comp_def, hsupp]
        exact le_antisymm (hport.trans_eq hliminf) bot_le
      · have hweak := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlim)
          (multiplexHomDensityBCF H c)
        have hsub_mom : Tendsto (fun j ↦
            ∫ x, multiplexHomDensityBCF H c x ∂((ν ∘ ns ∘ φ) j : Measure (MultigraphonSpaceI S)))
            atTop (𝓝 (multiplexHomDensity H c W)) := by
          refine ((hmom k H c).comp (hns.comp hφ.tendsto_atTop)).congr fun j ↦ ?_
          change _ = ∫ x, multiplexHomDensityBCF H c x ∂((P (ns (φ j))).map (X (ns (φ j))))
          rw [integral_map (hX_meas _).aemeasurable
            (multiplexHomDensityBCF H c).continuous.aestronglyMeasurable]
          simp [X, embFin]
        exact tendsto_nhds_unique hweak hsub_mom
    rw [← hρ_eq]
    exact hlim
  let F : Set (MultigraphonSpaceI S) := {x | ε ≤ dist x w₀}
  have hF_closed : IsClosed F := isClosed_le continuous_const (continuous_id.dist continuous_const)
  have hlimsup := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hν_tendsto hF_closed
  have hδF : (δ₀ : Measure (MultigraphonSpaceI S)) F = 0 := by
    change Measure.dirac w₀ F = 0
    rw [Measure.dirac_apply' w₀ hF_closed.measurableSet]
    have hwF : w₀ ∉ F := by simp [F, dist_self, not_le.2 hε]
    simp [Set.indicator_of_notMem hwF]
  rw [hδF] at hlimsup
  have hENN : Tendsto (fun n ↦ (ν n : Measure (MultigraphonSpaceI S)) F) atTop (𝓝 0) :=
    tendsto_of_le_liminf_of_limsup_le bot_le hlimsup
      ⟨1, eventually_map.2 (Eventually.of_forall fun _ ↦ prob_le_one)⟩
  have hreal : Tendsto (fun n ↦ ((ν n : Measure (MultigraphonSpaceI S)) F).toReal)
      atTop (𝓝 0) :=
    ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hENN).congr fun _ ↦ rfl
  refine hreal.congr fun n ↦ ?_
  change ((P n).map (X n)).real F = _
  rw [map_measureReal_apply (hX_meas n) hF_closed.measurableSet]
  congr 1; ext θ
  simp only [Set.mem_preimage, F, Set.mem_ofPred_eq, X, embFin, w₀, toMultigraphonSpaceI_mk,
    dist_multigraphonSpace_mk_mk, Multigraphon.multigraphonCutDist_unitIntervalRepr_right]

/-- **`TendstoInMeasure` Random Multiplex Convergence from Expected Homomorphism Densities.**
On a common probability space `(Θ, P)`, if `𝔼[t(H, c; W^{G n})] → t(H, c; W)` for every finite
edge-colored simple graph `(H, c)` and a deterministic consistent multigraphon `W`, then the random
elements `[W^{G n}]` in `MultigraphonSpaceI S` converge in measure to
`toMultigraphonSpaceI [W]`. -/
theorem tendstoInMeasure_finiteMultiplexMultigraphon_of_forall_integral_multiplexHomDensity_tendsto
    {Θ : Type*} [MeasurableSpace Θ] (P : Measure Θ) [IsProbabilityMeasure P] {m : ℕ → ℕ}
    (G : ∀ n, Θ → (S → SimpleGraph (Fin (m n)))) (hG : ∀ n, Measurable (G n))
    (W : Multigraphon S Ω μ) (hW : W.IsConsistent)
    (hmom : ∀ (k : ℕ) (H : SimpleGraph (Fin k)) (c : Sym2 (Fin k) → {A : Finset S // A.Nonempty}),
      Tendsto (fun n ↦ ∫ θ, multiplexHomDensity H c (finiteMultiplexMultigraphon (G n θ)) ∂P)
        atTop (𝓝 (multiplexHomDensity H c W))) :
    TendstoInMeasure P
      (fun n θ ↦ (SeparationQuotient.mk (finiteMultiplexMultigraphon (G n θ)) :
        MultigraphonSpaceI S))
      atTop (fun _ ↦ toMultigraphonSpaceI (SeparationQuotient.mk W)) := by
  rw [tendstoInMeasure_iff_measureReal_dist]
  intro ε hε
  refine (tendsto_measureReal_multigraphonCutDist_of_forall_integral_multiplexHomDensity_tendsto
    (fun _ ↦ P) G hG W hW hmom hε).congr fun n ↦ ?_
  congr 1; ext θ
  simp only [Set.mem_ofPred_eq, toMultigraphonSpaceI_mk, dist_multigraphonSpace_mk_mk,
    Multigraphon.multigraphonCutDist_unitIntervalRepr_right]

/-- **Random Multiplex Convergence in Probability from Expected Injective Homomorphism Densities.**
When the vertex counts satisfy `m n → ∞` as `n → ∞`, convergence of expected injective
homomorphism densities `𝔼_n[t_inj(H, c; G n)] → t(H, c; W)` for every finite edge-colored simple
graph `(H, c)` implies `P n {θ | ε ≤ δ_{□, S}(W^{G n θ}, W)} → 0` for every `ε > 0`. -/
theorem tendsto_measureReal_multigraphonCutDist_of_forall_integral_multiplexInjHomDensity_tendsto
    {Θ : ℕ → Type*} [∀ n, MeasurableSpace (Θ n)] (P : ∀ n, Measure (Θ n))
    [∀ n, IsProbabilityMeasure (P n)] {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (G : ∀ n, Θ n → (S → SimpleGraph (Fin (m n)))) (hG : ∀ n, Measurable (G n))
    (W : Multigraphon S Ω μ) (hW : W.IsConsistent)
    (hmom : ∀ (k : ℕ) (H : SimpleGraph (Fin k)) (c : Sym2 (Fin k) → {A : Finset S // A.Nonempty}),
      Tendsto (fun n ↦ ∫ θ, multiplexInjHomDensity H c (G n θ) ∂P n)
        atTop (𝓝 (multiplexHomDensity H c W)))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (P n).real
      {θ | ε ≤ multigraphonCutDist (finiteMultiplexMultigraphon (G n θ)) W}) atTop (𝓝 0) := by
  refine tendsto_measureReal_multigraphonCutDist_of_forall_integral_multiplexHomDensity_tendsto
    P G hG W hW (fun k H c ↦ ?_) hε
  have hdiff_zero : Tendsto (fun n ↦
      (∫ θ, multiplexHomDensity H c (finiteMultiplexMultigraphon (G n θ)) ∂P n) -
        ∫ θ, multiplexInjHomDensity H c (G n θ) ∂P n) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hupper : Tendsto (fun n ↦ ((k.choose 2 : ℕ) : ℝ) / (m n : ℝ)) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hm)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hupper
    filter_upwards [hm.eventually_ge_atTop 1] with n hn
    have hm_pos : 0 < m n := hn
    have hint1 : Integrable (fun θ ↦
        multiplexHomDensity H c (finiteMultiplexMultigraphon (G n θ))) (P n) := by
      have hm1 : Measurable fun θ ↦
          multiplexHomDensity H c (finiteMultiplexMultigraphon (G n θ)) :=
        (measurable_of_finite fun M : S → SimpleGraph (Fin (m n)) ↦
          multiplexHomDensity H c (finiteMultiplexMultigraphon M)).comp (hG n)
      exact (integrable_const (1 : ℝ)).mono' hm1.aestronglyMeasurable (ae_of_all _ fun θ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (multiplexHomDensity_nonneg _ _ _)]
        exact multiplexHomDensity_le_one _ _ _)
    have hint2 : Integrable (fun θ ↦ multiplexInjHomDensity H c (G n θ)) (P n) := by
      have hm2 : Measurable fun θ ↦ multiplexInjHomDensity H c (G n θ) :=
        (measurable_of_finite fun M : S → SimpleGraph (Fin (m n)) ↦
          multiplexInjHomDensity H c M).comp (hG n)
      exact (integrable_const (1 : ℝ)).mono' hm2.aestronglyMeasurable (ae_of_all _ fun θ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (multiplexInjHomDensity_nonneg _ _ _)]
        exact multiplexInjHomDensity_le_one H c (G n θ))
    rw [sub_zero, ← integral_sub hint1 hint2]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (integral_mono (hint1.sub hint2).norm
      (integrable_const (((k.choose 2 : ℕ) : ℝ) / (m n : ℝ))) fun θ ↦ ?_).trans_eq (by simp)
    rw [Real.norm_eq_abs, Pi.sub_apply,
      multiplexHomDensity_finiteMultiplexMultigraphon H c hm_pos (G n θ)]
    simpa [Fintype.card_fin] using
      abs_multiplexHomDensityFin_sub_multiplexInjHomDensity_le H c (G n θ)
  simpa using hdiff_zero.add (hmom k H c)

/-- **`TendstoInMeasure` Random Multiplex Convergence from Expected Injective Homomorphism
Densities.** On a common probability space `(Θ, P)` with growing vertex counts `m n → ∞`, if
`𝔼[t_inj(H, c; G n)] → t(H, c; W)` for every finite edge-colored simple graph `(H, c)` and a
deterministic consistent multigraphon `W`, then `[W^{G n}] → toMultigraphonSpaceI [W]` in measure on
`MultigraphonSpaceI S`. -/
lemma tendstoInMeasure_finiteMultiplexMultigraphon_of_forall_integral_multiplexInjHomDensity_tendsto
    {Θ : Type*} [MeasurableSpace Θ] (P : Measure Θ) [IsProbabilityMeasure P]
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (G : ∀ n, Θ → (S → SimpleGraph (Fin (m n)))) (hG : ∀ n, Measurable (G n))
    (W : Multigraphon S Ω μ) (hW : W.IsConsistent)
    (hmom : ∀ (k : ℕ) (H : SimpleGraph (Fin k)) (c : Sym2 (Fin k) → {A : Finset S // A.Nonempty}),
      Tendsto (fun n ↦ ∫ θ, multiplexInjHomDensity H c (G n θ) ∂P)
        atTop (𝓝 (multiplexHomDensity H c W))) :
    TendstoInMeasure P
      (fun n θ ↦ (SeparationQuotient.mk (finiteMultiplexMultigraphon (G n θ)) :
        MultigraphonSpaceI S))
      atTop (fun _ ↦ toMultigraphonSpaceI (SeparationQuotient.mk W)) := by
  rw [tendstoInMeasure_iff_measureReal_dist]
  intro ε hε
  refine (tendsto_measureReal_multigraphonCutDist_of_forall_integral_multiplexInjHomDensity_tendsto
    (fun _ ↦ P) hm G hG W hW hmom hε).congr fun n ↦ ?_
  congr 1; ext θ
  simp only [Set.mem_ofPred_eq, toMultigraphonSpaceI_mk, dist_multigraphonSpace_mk_mk,
    Multigraphon.multigraphonCutDist_unitIntervalRepr_right]

end RandomConvergence

end PaperLib.DenseGraphLimits
