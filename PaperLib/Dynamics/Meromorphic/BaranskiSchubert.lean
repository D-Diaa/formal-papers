module

public import PaperLib.Dynamics.Meromorphic.LogarithmicCantor

/-!
# The Barański–Schubert Full-Dimension Theorem and Sharpness Witnesses

This module proves the Barański–Schubert / Bergweiler–Kotus full-dimension theorem for the escaping
set of finite-order transcendental meromorphic functions in the Eremenko–Lyubich class
$\mathcal{B}$ admitting $\infty$ as a meromorphic asymptotic value, strictly under standard Lean
axioms, together with universal planar dimension upper bounds, the positive base case
$z \mapsto 2 z$, and hypothesis-sharpness counterexamples showing that neither
`ValueDistribution.IsTranscendental f` nor `Dynamics.IsMeromorphicAsymptoticValue f ∞` can be
dropped:

1. **Universal planar upper bounds**: every planar set $s \subseteq \mathbb{C}$, and in
   particular $\mathcal{I}(f)$, $\mathcal{I}_R(f)$, and $\mathcal{I}(f, U)$, has Hausdorff
   dimension at most $2$ (`Dynamics.dimH_complex_le_two`,
   `Dynamics.dimH_meromorphicEscapingSet_le_two`,
   `Dynamics.dimH_meromorphicEventuallyLargeSet_le_two`,
   `Dynamics.dimH_meromorphicOrbitInSet_le_two`).
2. **Barański–Schubert full-dimension theorem
   (`Dynamics.dimH_meromorphicEscapingSet_eq_two_of_asymptoticValue_infty`)**:
   every transcendental meromorphic function $f \in \mathcal{B}$ of finite Nevanlinna order for
   which $\infty$ is a meromorphic asymptotic value satisfies
   $\dim_{\mathrm{H}}(\mathcal{I}(f)) = 2$ (McMullen 1987; Barański 2008; Schubert 2007;
   Bergweiler–Kotus 2012), deduced by combining `Dynamics.dimH_meromorphicEscapingSet_le_two`
   with `Dynamics.two_le_dimH_meromorphicEscapingSet_of_logarithmicTract`.
3. **Expanding base-case witness and hypothesis-sharpness counterexamples**:
   - For the linear expansion $z \mapsto 2 z$, $\mathcal{I}(z \mapsto 2 z) = \mathbb{C} \setminus
     \{0\}$ and $\dim_{\mathrm{H}}(\mathcal{I}(z \mapsto 2 z)) = 2$
     (`Dynamics.meromorphicEscapingSet_mul_two`, `Dynamics.dimH_meromorphicEscapingSet_mul_two`).
   - *Dropping `IsTranscendental`*: $f(z) = z / 2$ has finite Nevanlinna order, belongs to class
     $\mathcal{B}$, and admits $\infty$ as a meromorphic asymptotic value, yet
     $\mathcal{I}(z \mapsto z / 2) = \emptyset$ and $\dim_{\mathrm{H}}(\mathcal{I}(z \mapsto z / 2))
     = 0$ (`Dynamics.exists_sharpness_drop_isTranscendental`).
   - *Dropping `IsMeromorphicAsymptoticValue f ∞`*: $f(z) = (z - 1)^{-1}$ has finite Nevanlinna
     order and belongs to class $\mathcal{B}$, while $\infty$ is not a meromorphic asymptotic value
     and $\mathcal{I}(z \mapsto (z - 1)^{-1}) = \emptyset$, so
     $\dim_{\mathrm{H}}(\mathcal{I}(z \mapsto (z - 1)^{-1})) = 0$
     (`Dynamics.exists_sharpness_drop_asymptoticValue_infty`).

## Main declarations

* `Dynamics.dimH_complex_le_two`, `Dynamics.dimH_meromorphicEscapingSet_le_two`,
  `Dynamics.dimH_meromorphicEventuallyLargeSet_le_two`,
  `Dynamics.dimH_meromorphicOrbitInSet_le_two`
* `Dynamics.dimH_meromorphicEscapingSet_eq_two_of_asymptoticValue_infty`
* `Dynamics.meromorphicEscapingSet_mul_two`, `Dynamics.dimH_meromorphicEscapingSet_mul_two`
* `Dynamics.isFiniteNevanlinnaOrder_div_two`, `Dynamics.isMeromorphicAsymptoticValue_div_two_infty`,
  `Dynamics.meromorphicEscapingSet_div_two`, `Dynamics.dimH_meromorphicEscapingSet_div_two`,
  `Dynamics.exists_sharpness_drop_isTranscendental`
* `Dynamics.isFiniteNevanlinnaOrder_inv_sub_one`, `Dynamics.meromorphicEscapingSet_inv_sub_one`,
  `Dynamics.dimH_meromorphicEscapingSet_inv_sub_one`,
  `Dynamics.exists_sharpness_drop_asymptoticValue_infty`
-/

public section

namespace Dynamics

open Filter Metric OnePoint Polynomial Real Set Topology ValueDistribution
open scoped ENNReal

/-! ### Section 1: Universal Planar Upper Bounds and Barański–Schubert Theorem -/

section BaranskiSchubertTheorem

/-- Every subset of `ℂ` has Hausdorff dimension at most `2`. -/
theorem dimH_complex_le_two (s : Set ℂ) : dimH s ≤ 2 := by
  calc dimH s ≤ dimH (Set.univ : Set ℂ) := dimH_mono (Set.subset_univ s)
    _ = (Module.finrank ℝ ℂ : ℝ≥0∞) := Real.dimH_univ_eq_finrank ℂ
    _ = 2 := by simp [Complex.finrank_real_complex]

/-- For every `f : ℂ → ℂ`, `dimH (meromorphicEscapingSet f) ≤ 2`. -/
theorem dimH_meromorphicEscapingSet_le_two (f : ℂ → ℂ) :
    dimH (meromorphicEscapingSet f) ≤ 2 :=
  dimH_complex_le_two _

/-- For every `f : ℂ → ℂ` and `R : ℝ`, `dimH (meromorphicEventuallyLargeSet f R) ≤ 2`. -/
theorem dimH_meromorphicEventuallyLargeSet_le_two (f : ℂ → ℂ) (R : ℝ) :
    dimH (meromorphicEventuallyLargeSet f R) ≤ 2 :=
  dimH_complex_le_two _

/-- For every `f : ℂ → ℂ` and `U : Set ℂ`, `dimH (meromorphicOrbitInSet f U) ≤ 2`. -/
theorem dimH_meromorphicOrbitInSet_le_two (f : ℂ → ℂ) (U : Set ℂ) :
    dimH (meromorphicOrbitInSet f U) ≤ 2 :=
  dimH_complex_le_two _

/-- **Barański–Schubert full-dimension theorem for logarithmic tracts in class $\mathcal{B}$.**
Every transcendental meromorphic function `f ∈ B` of finite Nevanlinna order admitting `∞` as a
meromorphic asymptotic value has escaping set of full planar Hausdorff dimension `2`.

References:
* K. Barański (2008), *Hausdorff dimension of hairs and ends for entire maps of finite order*,
  Math. Proc. Cambridge Philos. Soc. **145**(3), 719–737.
* H. Schubert (2007), *Über die Hausdorff-Dimension der Juliamenge von Funktionen endlicher
  Ordnung*, Dissertation, Christian-Albrechts-Universität zu Kiel.
* W. Bergweiler and J. Kotus (2012), *On the Hausdorff dimension of the escaping set of certain
  meromorphic functions*, Trans. Amer. Math. Soc. **364**(10), 5369–5394, Section 1.
* V. Mayer and M. Urbański (2022), *The exact value of Hausdorff dimension of escaping sets of
  class $\mathcal{B}$ meromorphic functions*, Geom. Funct. Anal. **32**(1), 53–80.
-/
theorem dimH_meromorphicEscapingSet_eq_two_of_asymptoticValue_infty (f : ℂ → ℂ)
    (hf_tr : ValueDistribution.IsTranscendental f)
    (hf_ord : ValueDistribution.IsFiniteNevanlinnaOrder f)
    (hfB : InClassB f)
    (hav : IsMeromorphicAsymptoticValue f (∞ : OnePoint ℂ)) :
    dimH (meromorphicEscapingSet f) = 2 :=
  le_antisymm (dimH_meromorphicEscapingSet_le_two f)
    (two_le_dimH_meromorphicEscapingSet_of_logarithmicTract hf_tr hf_ord hfB hav)

end BaranskiSchubertTheorem

/-! ### Section 2: Expanding Base Case and Hypothesis-Sharpness Counterexamples -/

section BaseCaseAndSharpness

private lemma mul_const_iterate (c : ℂ) (n : ℕ) (z : ℂ) :
    (fun w : ℂ ↦ c * w)^[n] z = c ^ n * z := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ', mul_assoc]

/-- Computation of the escaping set of `z ↦ 2 * z`:
`meromorphicEscapingSet (fun z ↦ 2 * z) = {(0 : ℂ)}ᶜ`. -/
@[simp]
theorem meromorphicEscapingSet_mul_two :
    meromorphicEscapingSet (fun z : ℂ ↦ 2 * z) = {(0 : ℂ)}ᶜ := by
  have hd : Differentiable ℂ (fun z : ℂ ↦ 2 * z) := differentiable_id.const_mul (2 : ℂ)
  ext z
  rw [hd.mem_meromorphicEscapingSet_iff, mem_compl_singleton_iff]
  simp_rw [mul_const_iterate (2 : ℂ), norm_mul, norm_pow, Complex.norm_ofNat]
  refine ⟨fun h hz0 ↦ ?_, fun hz0 ↦
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const (norm_pos_iff.mpr hz0)⟩
  rw [hz0, norm_zero] at h
  simp only [mul_zero] at h
  exact not_tendsto_atTop_of_tendsto_nhds tendsto_const_nhds h

/-- Positive witness achieving full escaping Hausdorff dimension `2`:
`dimH (meromorphicEscapingSet (fun z ↦ 2 * z)) = 2`. -/
theorem dimH_meromorphicEscapingSet_mul_two :
    dimH (meromorphicEscapingSet (fun z : ℂ ↦ 2 * z)) = 2 := by
  rw [meromorphicEscapingSet_mul_two]
  have hnhds : ({(0 : ℂ)}ᶜ : Set ℂ) ∈ 𝓝 (1 : ℂ) :=
    isOpen_compl_singleton.mem_nhds one_ne_zero
  rw [Real.dimH_of_mem_nhds hnhds, Complex.finrank_real_complex]
  rfl

/-- The linear contraction `z ↦ z / 2` has finite Nevanlinna order. -/
theorem isFiniteNevanlinnaOrder_div_two :
    ValueDistribution.IsFiniteNevanlinnaOrder (fun z : ℂ ↦ z / 2) := by
  let P : Polynomial ℂ := Polynomial.C ((2 : ℂ)⁻¹) * Polynomial.X
  have heq : (fun z : ℂ ↦ z / 2) = P.eval := by
    ext z
    simp only [P, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, div_eq_mul_inv,
      mul_comm]
  rw [← nevanlinnaOrder_lt_top_iff, heq, nevanlinnaOrder_polynomial_eval]
  exact ENNReal.zero_lt_top

/-- `∞` is a meromorphic asymptotic value of the linear contraction `z ↦ z / 2`. -/
theorem isMeromorphicAsymptoticValue_div_two_infty :
    IsMeromorphicAsymptoticValue (fun z : ℂ ↦ z / 2) (∞ : OnePoint ℂ) := by
  have hd : Differentiable ℂ (fun z : ℂ ↦ z / 2) := differentiable_id.div_const (2 : ℂ)
  rw [isMeromorphicAsymptoticValue_iff]
  refine ⟨inClassB_div_two.meromorphicOn, fun t : ℝ ↦ (2 : ℂ) * (t : ℂ),
    continuous_const.mul Complex.continuous_ofReal, ?_, ?_⟩
  · rw [← tendsto_norm_atTop_iff_cobounded]
    have hnorm : (fun t : ℝ ↦ ‖(2 : ℂ) * (t : ℂ)‖) = fun t : ℝ ↦ 2 * |t| := by
      ext t; simp
    rw [hnorm]
    exact tendsto_const_nhds.pos_mul_atTop two_pos (tendsto_abs_atTop_atTop.comp tendsto_id)
  · have hval : (fun t : ℝ ↦ TauCeti.RiemannSurface.sphereMap (fun z : ℂ ↦ z / 2)
        ((2 : ℂ) * (t : ℂ))) = fun t : ℝ ↦ ((t : ℂ) : OnePoint ℂ) := by
      ext t
      rw [TauCeti.RiemannSurface.sphereMap_of_continuousAt hd.continuous.continuousAt]
      congr 1; ring
    rw [hval]
    refine OnePoint.tendsto_coe_infty.comp ?_
    rw [coclosedCompact_eq_cocompact, Metric.cobounded_eq_cocompact.symm,
      ← tendsto_norm_atTop_iff_cobounded]
    exact (tendsto_abs_atTop_atTop.comp tendsto_id).congr fun t ↦ by simp

/-- The escaping set of `z ↦ z / 2` is empty. -/
@[simp]
theorem meromorphicEscapingSet_div_two :
    meromorphicEscapingSet (fun z : ℂ ↦ z / 2) = ∅ := by
  have hd : Differentiable ℂ (fun z : ℂ ↦ z / 2) := differentiable_id.div_const (2 : ℂ)
  have hrew : (fun z : ℂ ↦ z / 2) = fun z : ℂ ↦ (2 : ℂ)⁻¹ * z := by
    ext z; ring
  ext z
  simp only [hd.mem_meromorphicEscapingSet_iff, mem_empty_iff_false, iff_false]
  intro hinf
  rw [hrew] at hinf
  simp_rw [mul_const_iterate (2 : ℂ)⁻¹, norm_mul, norm_pow, norm_inv, Complex.norm_ofNat] at hinf
  have hlim0 : Tendsto (fun n : ℕ ↦ (2⁻¹ : ℝ) ^ n * ‖z‖) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ))
      (by norm_num) (by norm_num)).mul_const ‖z‖
  exact not_tendsto_atTop_of_tendsto_nhds hlim0 hinf

/-- The escaping set of `z ↦ z / 2` has Hausdorff dimension `0`. -/
theorem dimH_meromorphicEscapingSet_div_two :
    dimH (meromorphicEscapingSet (fun z : ℂ ↦ z / 2)) = 0 := by
  simp

/-- **Sharpness of `ValueDistribution.IsTranscendental` in the Barański–Schubert theorem.** There
exists a map `f : ℂ → ℂ` of finite Nevanlinna order belonging to class $\mathcal{B}$ and admitting
`∞` as a meromorphic asymptotic value whose escaping set has Hausdorff dimension `0 ≠ 2`. -/
theorem exists_sharpness_drop_isTranscendental :
    ∃ f : ℂ → ℂ, ValueDistribution.IsFiniteNevanlinnaOrder f ∧ InClassB f ∧
      IsMeromorphicAsymptoticValue f (∞ : OnePoint ℂ) ∧
      dimH (meromorphicEscapingSet f) = 0 :=
  ⟨fun z ↦ z / 2, isFiniteNevanlinnaOrder_div_two, inClassB_div_two,
    isMeromorphicAsymptoticValue_div_two_infty, dimH_meromorphicEscapingSet_div_two⟩

/-- The Möbius map `z ↦ (z - 1)⁻¹` has finite Nevanlinna order. -/
theorem isFiniteNevanlinnaOrder_inv_sub_one :
    ValueDistribution.IsFiniteNevanlinnaOrder (fun z : ℂ ↦ (z - 1)⁻¹) := by
  have hsub_diff : Differentiable ℂ (fun z : ℂ ↦ z - (1 : ℂ)) :=
    differentiable_id.sub (differentiable_const 1)
  have hsub_mero : Meromorphic (fun z : ℂ ↦ z - (1 : ℂ)) :=
    fun z ↦ (hsub_diff.differentiableOn.analyticAt Filter.univ_mem).meromorphicAt
  let P : Polynomial ℂ := Polynomial.X - Polynomial.C (1 : ℂ)
  have hpoly : (fun z : ℂ ↦ z - (1 : ℂ)) = P.eval := by
    ext z; simp only [P, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  rw [← nevanlinnaOrder_lt_top_iff]
  change ValueDistribution.nevanlinnaOrder (fun z : ℂ ↦ z - (1 : ℂ))⁻¹ < ⊤
  rw [nevanlinnaOrder_inv hsub_mero, hpoly, nevanlinnaOrder_polynomial_eval]
  exact ENNReal.zero_lt_top

/-- The escaping set of `z ↦ (z - 1)⁻¹` is empty. -/
@[simp]
theorem meromorphicEscapingSet_inv_sub_one :
    meromorphicEscapingSet (fun z : ℂ ↦ (z - 1)⁻¹) = ∅ := by
  let g : ℂ → ℂ := fun z ↦ (z - 1)⁻¹
  have hnf : MeromorphicNFOn g Set.univ :=
    meromorphicNFOn_fun_inv.mpr
      ((differentiable_id.sub (differentiable_const (1 : ℂ))).differentiableOn.analyticOnNhd
        isOpen_univ).meromorphicNFOn
  change meromorphicEscapingSet g = ∅
  ext z
  simp only [mem_meromorphicEscapingSet_iff, meroEval_eq_self hnf, mem_empty_iff_false, iff_false]
  rintro ⟨_, hinf⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hinf.eventually_ge_atTop 2)
  let w : ℂ := g^[N] z
  have hw_ge2 : 2 ≤ ‖w‖ := hN N le_rfl
  have hnext_ge2 : 2 ≤ ‖g w‖ := by
    have h := hN (N + 1) (Nat.le_succ N)
    rwa [Function.iterate_succ_apply'] at h
  dsimp [g] at hnext_ge2
  rw [norm_inv] at hnext_ge2
  have htri := norm_sub_norm_le w (1 : ℂ)
  rw [norm_one] at htri
  have hinv_le1 : ‖w - 1‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  linarith

/-- The escaping set of `z ↦ (z - 1)⁻¹` has Hausdorff dimension `0`. -/
theorem dimH_meromorphicEscapingSet_inv_sub_one :
    dimH (meromorphicEscapingSet (fun z : ℂ ↦ (z - 1)⁻¹)) = 0 := by
  simp

/-- **Sharpness of `IsMeromorphicAsymptoticValue f ∞` in the Barański–Schubert theorem.** There
exists a map `f : ℂ → ℂ` of finite Nevanlinna order belonging to class $\mathcal{B}$ without `∞` as
a meromorphic asymptotic value whose escaping set has Hausdorff dimension `0 ≠ 2`. -/
theorem exists_sharpness_drop_asymptoticValue_infty :
    ∃ f : ℂ → ℂ, ValueDistribution.IsFiniteNevanlinnaOrder f ∧ InClassB f ∧
      ¬ IsMeromorphicAsymptoticValue f (∞ : OnePoint ℂ) ∧
      dimH (meromorphicEscapingSet f) = 0 :=
  ⟨fun z ↦ (z - 1)⁻¹, isFiniteNevanlinnaOrder_inv_sub_one, inClassB_inv_sub_one,
    not_isMeromorphicAsymptoticValue_inv_sub_one_infty, dimH_meromorphicEscapingSet_inv_sub_one⟩

end BaseCaseAndSharpness

end Dynamics
