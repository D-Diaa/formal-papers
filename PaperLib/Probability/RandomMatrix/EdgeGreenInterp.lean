module

public import PaperLib.Probability.RandomMatrixUniversality.EdgeObsDeriv

import PaperLib.Probability.RandomMatrixUniversality.EdgeCoordTools
import PaperLib.Probability.RandomMatrixUniversality.EdgeObsBounds

/-!
# Trigonometric Interpolation Tools for Edge Green Function Comparison

Develops product-space measurability, trigonometric pushforward laws, single-coordinate moment
bounds, and weighted good/bad event derivative bounds for real symmetric Wigner ensembles:

## Main results

* `PaperLib.Probability.measurable_iteratedDeriv_of_contDiff` and
  `PaperLib.Probability.measurable_iteratedDeriv_edgeSmoothObs_line`: joint measurability of all
  iterated derivatives `(x, t) ↦ iteratedDeriv m (F x) t` for `C^m` families `F : X → ℝ → E`,
  specialized to smooth edge-counting lines.
* `PaperLib.Probability.measurePreserving_trigInterp` and
  `PaperLib.Probability.trig_coord_moment_props`: exact measure-preserving law and coordinate
  moment/cancellation estimates for `Z(θ) = cos θ • X + sin θ • Y`.
* `PaperLib.Probability.prod_trig_weight_good_bad_bound_of_tail` and
  `PaperLib.Probability.prod_trig_weight_good_bad_bound`: weighted good/bad event integral bounds
  on `(Measure.pi ν₁).prod (Measure.pi ν₂)` for arbitrary tail probabilities and decay exponents.
* `PaperLib.Probability.abs_integral_iteratedDeriv_three_offDiag_le` and
  `PaperLib.Probability.abs_integral_iteratedDeriv_even_zero_le`: parameterized off-diagonal
  third-derivative expectation bounds via Taylor shifting, good-resolvent approximations, and
  skewness cancellation, together with general zero-coordinate derivative expectation bounds.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## References

* Terence Tao and Van Vu, *Random Matrices: Universality of Local Eigenvalue Statistics up to the
  Edge*, Comm. Math. Phys. 298 (2010), 549–572, `DOI:10.1007/s00220-010-1044-5`.
* László Erdős, Horng-Tzer Yau, and Jun Yin, *Bulk universality for generalized Wigner matrices*,
  Probab. Theory Related Fields 154 (2012), 341–407, `DOI:10.1007/s00440-011-0390-3`.
* László Erdős and Horng-Tzer Yau, *A Dynamical Approach to Random Matrix Theory*, Courant Lecture
  Notes in Mathematics 28, AMS, 2017, `DOI:10.1090/cln/028`.
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ContDiff Matrix

namespace PaperLib.Probability

section InterpolationTools

/-- Joint measurability of all iterated derivatives `(x, t) ↦ iteratedDeriv m (F x) t` for a
jointly measurable family of `C^m` functions `F : X → ℝ → E`. -/
theorem measurable_iteratedDeriv_of_contDiff {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {F : X → ℝ → E}
    (hF : Measurable (fun xt : X × ℝ ↦ F xt.1 xt.2))
    (m : ℕ) (hcd : ∀ x, ContDiff ℝ m (F x)) :
    Measurable (fun xt : X × ℝ ↦ iteratedDeriv m (F xt.1) xt.2) := by
  induction m with
  | zero => simpa only [iteratedDeriv_zero] using hF
  | succ m ih =>
    have hcd_m : ∀ x, ContDiff ℝ m (F x) := fun x ↦
      (hcd x).of_le (by exact_mod_cast Nat.le_succ m)
    have ihm := ih hcd_m
    let u : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
    have hu0 : Tendsto u atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hu_ne : ∀ n : ℕ, u n ≠ 0 := fun n ↦ inv_ne_zero (by positivity)
    have hu_nhds : Tendsto u atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu0
        (Eventually.of_forall fun n ↦ Set.mem_compl_singleton_iff.mpr (hu_ne n))
    refine measurable_of_tendsto_metrizable
      (f := fun n (xt : X × ℝ) ↦
        (u n)⁻¹ • (iteratedDeriv m (F xt.1) (xt.2 + u n) - iteratedDeriv m (F xt.1) xt.2))
      (fun n ↦ ?_) (tendsto_pi_nhds.mpr fun xt ↦ ?_)
    · have hsh : Measurable (fun xt : X × ℝ ↦ (xt.1, xt.2 + u n)) :=
        measurable_fst.prodMk (measurable_snd.add_const (u n))
      exact ((ihm.comp hsh).sub ihm).const_smul (u n)⁻¹
    · have hd : HasDerivAt (iteratedDeriv m (F xt.1))
          (iteratedDeriv (m + 1) (F xt.1) xt.2) xt.2 := by
        rw [iteratedDeriv_succ]
        exact ((hcd xt.1).differentiable_iteratedDeriv m
          (by exact_mod_cast Nat.lt_succ_self m)).differentiableAt.hasDerivAt
      exact (hasDerivAt_iff_tendsto_slope_zero.mp hd).comp hu_nhds

/-- Joint measurability of `(x, t) ↦ iteratedDeriv m (s ↦ edgeSmoothObs a b η (update x p s)) t`.
-/
theorem measurable_iteratedDeriv_edgeSmoothObs_line {N k : ℕ} (p : UpperTri N)
    (a : Fin k → ℝ) (b : ℝ) {η : ℝ} (hη : 0 < η) (m : ℕ) :
    Measurable (fun xt : (UpperTri N → ℝ) × ℝ ↦
      iteratedDeriv m (fun s ↦ edgeSmoothObs a b η (Function.update xt.1 p s)) xt.2) := by
  have hupd_cont :
      Continuous (fun xt : (UpperTri N → ℝ) × ℝ ↦ Function.update xt.1 p xt.2) := by
    refine continuous_pi fun q ↦ ?_
    by_cases hq : q = p
    · subst hq; simpa only [Function.update_self] using continuous_snd
    · simpa only [Function.update_of_ne hq] using
        show Continuous (fun xt : (UpperTri N → ℝ) × ℝ ↦ xt.1 q) from
          (continuous_apply q).comp continuous_fst
  exact measurable_iteratedDeriv_of_contDiff
    ((continuous_edgeSmoothObs a b hη).comp hupd_cont).measurable m
    (fun x ↦ (contDiff_edgeSmoothObs_line x p a b hη).of_le (by simp))

/-- Exact measure-preserving property of the trigonometric interpolation
`Z(θ)(x, y) = cos θ • x + sin θ • y` into `Measure.pi (interpEntryLaw ν₁ ν₂ θ)`. -/
theorem measurePreserving_trigInterp {N : ℕ}
    {ν₁ ν₂ : UpperTri N → Measure ℝ} {c₂₁ c₂₂ : ℝ} {μ₁ μ₂ : ℕ → ℝ}
    (h1 : IsStandardRealWignerFamily N ν₁ c₂₁ μ₁)
    (h2 : IsStandardRealWignerFamily N ν₂ c₂₂ μ₂) (θ : ℝ) :
    MeasurePreserving
      (fun xy : (UpperTri N → ℝ) × (UpperTri N → ℝ) ↦
        fun p : UpperTri N ↦ Real.cos θ * xy.1 p + Real.sin θ * xy.2 p)
      ((Measure.pi ν₁).prod (Measure.pi ν₂))
      (Measure.pi (interpEntryLaw ν₁ ν₂ θ)) := by
  let Z : (UpperTri N → ℝ) × (UpperTri N → ℝ) → UpperTri N → ℝ :=
    fun xy p ↦ Real.cos θ * xy.1 p + Real.sin θ * xy.2 p
  have hZ_meas : Measurable Z := Measurable.of_eval fun p ↦
    (((measurable_pi_apply p).comp measurable_fst).const_mul _).add
      (((measurable_pi_apply p).comp measurable_snd).const_mul _)
  refine ⟨hZ_meas, ?_⟩
  let unSymm : Matrix (Fin N) (Fin N) ℂ → UpperTri N → ℝ := fun A p ↦ (A p.1.1 p.1.2).re
  have hun_meas : Measurable unSymm := Measurable.of_eval fun p ↦
    Complex.continuous_re.measurable.comp
      ((Matrix.measurable_iff.mp measurable_id) p.1.1 p.1.2)
  have hleft_inv : unSymm ∘ symmMatrixOfUpper N = id := by
    funext x p
    simp only [Function.comp_apply, id_eq, unSymm, symmMatrixOfUpper_def, upperTriIdx_self,
      Complex.ofReal_re]
  have hmat_eq : (fun xy : (UpperTri N → ℝ) × (UpperTri N → ℝ) ↦
      (Real.cos θ : ℂ) • symmMatrixOfUpper N xy.1 +
        (Real.sin θ : ℂ) • symmMatrixOfUpper N xy.2) = symmMatrixOfUpper N ∘ Z := by
    funext xy
    ext i j
    simp only [Function.comp_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      symmMatrixOfUpper_def, Z, Complex.ofReal_add, Complex.ofReal_mul]
  have hmap := (isStandardRealWignerFamily_interp h1 h2 θ).2
  rw [hmat_eq] at hmap
  have hcomp := congrArg (Measure.map unSymm) hmap
  rw [Measure.map_map hun_meas ((measurable_symmMatrixOfUpper N).comp hZ_meas),
    Measure.map_map hun_meas (measurable_symmMatrixOfUpper N),
    ← Function.comp_assoc, hleft_inv, Function.id_comp, Measure.map_id] at hcomp
  exact hcomp

/-- Mean-zero, off-diagonal covariance cancellation, and uniform moment bounds for a single
paired coordinate `(w, z) = (-sin θ · u + cos θ · v, cos θ · u + sin θ · v)`. -/
theorem trig_coord_moment_props {N : ℕ} (hN : 1 ≤ N)
    {ν₁ ν₂ : UpperTri N → Measure ℝ} {c₂₁ c₂₂ : ℝ} {μ₁ μ₂ : ℕ → ℝ}
    (h1 : IsStandardRealWignerFamily N ν₁ c₂₁ μ₁)
    (h2 : IsStandardRealWignerFamily N ν₂ c₂₂ μ₂) (θ : ℝ) (p : UpperTri N) :
    let Q := (ν₁ p).prod (ν₂ p)
    let w : ℝ × ℝ → ℝ := fun uv ↦ -Real.sin θ * uv.1 + Real.cos θ * uv.2
    let z : ℝ × ℝ → ℝ := fun uv ↦ Real.cos θ * uv.1 + Real.sin θ * uv.2
    (∫ uv, w uv ∂Q = 0) ∧
    (p.1.1 < p.1.2 → ∫ uv, w uv * z uv ∂Q = 0) ∧
    (∀ j : ℕ, Integrable (fun uv ↦ w uv * z uv ^ j) Q ∧
      |∫ uv, w uv * z uv ^ j ∂Q| ≤
        2 ^ (j + 1) * (μ₁ (j + 1) + μ₂ (j + 1)) * (N : ℝ) ^ (-((j + 1 : ℕ) : ℝ) / 2)) := by
  intro Q w z
  rcases (isStandardRealWignerFamily_def N ν₁ c₂₁ μ₁).mp h1 with ⟨hp1, h01, hoff1, _, hmom1⟩
  rcases (isStandardRealWignerFamily_def N ν₂ c₂₂ μ₂).mp h2 with ⟨hp2, h02, hoff2, _, hmom2⟩
  have : IsProbabilityMeasure (ν₁ p) := hp1 p
  have : IsProbabilityMeasure (ν₂ p) := hp2 p
  have hi1_1 : Integrable (fun t : ℝ ↦ t) (ν₁ p) :=
    ((hmom1 1 le_rfl).2 p).1.integrable (by simp)
  have hi2_1 : Integrable (fun t : ℝ ↦ t) (ν₂ p) :=
    ((hmom2 1 le_rfl).2 p).1.integrable (by simp)
  have hi1_2 : Integrable (fun t : ℝ ↦ t ^ 2) (ν₁ p) :=
    ((hmom1 2 (by decide)).2 p).1.integrable_sq
  have hi2_2 : Integrable (fun t : ℝ ↦ t ^ 2) (ν₂ p) :=
    ((hmom2 2 (by decide)).2 p).1.integrable_sq
  have hint_fst : ∀ {f : ℝ → ℝ}, Integrable f (ν₁ p) →
      ∫ uv, f uv.1 ∂Q = ∫ t, f t ∂(ν₁ p) := fun hf ↦ by
    rw [integral_prod _ (hf.comp_fst (ν₂ p))]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hint_snd : ∀ {f : ℝ → ℝ}, Integrable f (ν₂ p) →
      ∫ uv, f uv.2 ∂Q = ∫ t, f t ∂(ν₂ p) := fun hf ↦ by
    rw [integral_prod _ (hf.comp_snd (ν₁ p))]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  refine ⟨?_, ?_, ?_⟩
  · have hfa : Integrable (fun uv : ℝ × ℝ ↦ -Real.sin θ * uv.1) Q :=
      (hi1_1.comp_fst (ν₂ p)).const_mul (-Real.sin θ)
    have hfb : Integrable (fun uv : ℝ × ℝ ↦ Real.cos θ * uv.2) Q :=
      (hi2_1.comp_snd (ν₁ p)).const_mul (Real.cos θ)
    change ∫ uv, (-Real.sin θ * uv.1 + Real.cos θ * uv.2) ∂Q = 0
    rw [integral_add hfa hfb, integral_const_mul, integral_const_mul,
      hint_fst hi1_1, hint_snd hi2_1, h01 p, h02 p]
    ring
  · intro hlt
    have hexp : (fun uv : ℝ × ℝ ↦ w uv * z uv) = fun uv ↦
        ((-Real.sin θ * Real.cos θ) * uv.1 ^ 2 + (Real.cos θ * Real.sin θ) * uv.2 ^ 2) +
          (Real.cos θ ^ 2 - Real.sin θ ^ 2) * (uv.1 * uv.2) := by
      funext uv; dsimp only [w, z]; ring
    have ht1 : Integrable (fun uv : ℝ × ℝ ↦ (-Real.sin θ * Real.cos θ) * uv.1 ^ 2) Q :=
      (hi1_2.comp_fst (ν₂ p)).const_mul _
    have ht2 : Integrable (fun uv : ℝ × ℝ ↦ (Real.cos θ * Real.sin θ) * uv.2 ^ 2) Q :=
      (hi2_2.comp_snd (ν₁ p)).const_mul _
    have ht3 : Integrable (fun uv : ℝ × ℝ ↦
        (Real.cos θ ^ 2 - Real.sin θ ^ 2) * (uv.1 * uv.2)) Q :=
      (hi1_1.mul_prod hi2_1).const_mul _
    have ht12 : Integrable (fun uv : ℝ × ℝ ↦
        (-Real.sin θ * Real.cos θ) * uv.1 ^ 2 +
          (Real.cos θ * Real.sin θ) * uv.2 ^ 2) Q := ht1.add ht2
    rw [hexp, integral_add ht12 ht3, integral_add ht1 ht2,
      integral_const_mul, integral_const_mul, integral_const_mul,
      hint_fst hi1_2, hint_snd hi2_2,
      integral_prod_mul (f := fun t : ℝ ↦ t) (g := fun t : ℝ ↦ t),
      hoff1 p hlt, hoff2 p hlt, h01 p, h02 p]
    ring
  · intro j
    set m : ℕ := j + 1
    have hm1 : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le j)
    have ha1 : Integrable (fun t : ℝ ↦ |t| ^ m) (ν₁ p) := by
      simpa only [Real.norm_eq_abs, id_eq] using ((hmom1 m hm1).2 p).1.integrable_norm_pow
        (by omega)
    have ha2 : Integrable (fun t : ℝ ↦ |t| ^ m) (ν₂ p) := by
      simpa only [Real.norm_eq_abs, id_eq] using ((hmom2 m hm1).2 p).1.integrable_norm_pow
        (by omega)
    have hdom_int : Integrable (fun uv : ℝ × ℝ ↦ 2 ^ m * (|uv.1| ^ m + |uv.2| ^ m)) Q :=
      ((ha1.comp_fst (ν₂ p)).add (ha2.comp_snd (ν₁ p))).const_mul (2 ^ m)
    have hpt : ∀ uv : ℝ × ℝ,
        |w uv * z uv ^ j| ≤ 2 ^ m * (|uv.1| ^ m + |uv.2| ^ m) := fun uv ↦ by
      have hw_le : |w uv| ≤ |uv.1| + |uv.2| := by
        dsimp only [w]
        calc |-Real.sin θ * uv.1 + Real.cos θ * uv.2|
            ≤ |-Real.sin θ * uv.1| + |Real.cos θ * uv.2| := abs_add_le _ _
          _ = |Real.sin θ| * |uv.1| + |Real.cos θ| * |uv.2| := by rw [abs_mul, abs_neg, abs_mul]
          _ ≤ 1 * |uv.1| + 1 * |uv.2| := add_le_add
              (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one θ) (abs_nonneg _))
              (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one θ) (abs_nonneg _))
          _ = |uv.1| + |uv.2| := by ring
      have hz_le : |z uv| ≤ |uv.1| + |uv.2| := by
        dsimp only [z]
        calc |Real.cos θ * uv.1 + Real.sin θ * uv.2|
            ≤ |Real.cos θ * uv.1| + |Real.sin θ * uv.2| := abs_add_le _ _
          _ = |Real.cos θ| * |uv.1| + |Real.sin θ| * |uv.2| := by rw [abs_mul, abs_mul]
          _ ≤ 1 * |uv.1| + 1 * |uv.2| := add_le_add
              (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one θ) (abs_nonneg _))
              (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one θ) (abs_nonneg _))
          _ = |uv.1| + |uv.2| := by ring
      calc |w uv * z uv ^ j| = |w uv| * |z uv| ^ j := by rw [abs_mul, abs_pow]
        _ ≤ (|uv.1| + |uv.2|) * (|uv.1| + |uv.2|) ^ j :=
            mul_le_mul hw_le (pow_le_pow_left₀ (abs_nonneg _) hz_le j) (by positivity)
              (by positivity)
        _ = (|uv.1| + |uv.2|) ^ m := (pow_succ' _ j).symm
        _ = abs (|uv.1| + |uv.2|) ^ m := by
            rw [abs_of_nonneg (add_nonneg (abs_nonneg uv.1) (abs_nonneg uv.2))]
        _ ≤ 2 ^ m * (abs |uv.1| ^ m + abs |uv.2| ^ m) := abs_add_pow_le_two_pow |uv.1| |uv.2| m
        _ = 2 ^ m * (|uv.1| ^ m + |uv.2| ^ m) := by simp only [abs_abs]
    have hcont : Continuous (fun uv : ℝ × ℝ ↦ w uv * z uv ^ j) :=
      ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)).mul
        (((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)).pow j)
    have hint : Integrable (fun uv : ℝ × ℝ ↦ w uv * z uv ^ j) Q :=
      hdom_int.mono' hcont.aestronglyMeasurable
        (ae_of_all _ fun uv ↦ by simpa only [Real.norm_eq_abs] using hpt uv)
    refine ⟨hint, ?_⟩
    have hm_le1 : ∫ t, |t| ^ m ∂(ν₁ p) ≤ μ₁ m * (N : ℝ) ^ (-(m : ℝ) / 2) :=
      (integral_abs_pow_le_of_wignerFamily hN h1 p hm1).2
    have hm_le2 : ∫ t, |t| ^ m ∂(ν₂ p) ≤ μ₂ m * (N : ℝ) ^ (-(m : ℝ) / 2) :=
      (integral_abs_pow_le_of_wignerFamily hN h2 p hm1).2
    calc |∫ uv, w uv * z uv ^ j ∂Q|
        ≤ ∫ uv, |w uv * z uv ^ j| ∂Q := abs_integral_le_integral_abs
      _ ≤ ∫ uv, 2 ^ m * (|uv.1| ^ m + |uv.2| ^ m) ∂Q := integral_mono hint.abs hdom_int hpt
      _ = 2 ^ m * ((∫ t, |t| ^ m ∂(ν₁ p)) + (∫ t, |t| ^ m ∂(ν₂ p))) := by
          rw [integral_const_mul, integral_add (ha1.comp_fst (ν₂ p)) (ha2.comp_snd (ν₁ p)),
            hint_fst ha1, hint_snd ha2]
      _ ≤ 2 ^ m * (μ₁ m * (N : ℝ) ^ (-(m : ℝ) / 2) +
            μ₂ m * (N : ℝ) ^ (-(m : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left (add_le_add hm_le1 hm_le2) (by positivity)
      _ = 2 ^ m * (μ₁ m + μ₂ m) * (N : ℝ) ^ (-(m : ℝ) / 2) := by ring

/-- Weighted good/bad event integral bound on `(Measure.pi ν₁).prod (Measure.pi ν₂)` with weight
`|xy.1 p| ^ d + |xy.2 p| ^ d`, parameterized by an arbitrary tail bound `δ` and Young balancing
parameter `lam > 0`. -/
theorem prod_trig_weight_good_bad_bound_of_tail {N : ℕ} (hN : 1 ≤ N)
    {ν₁ ν₂ : UpperTri N → Measure ℝ} {c₂₁ c₂₂ : ℝ} {μ₁ μ₂ : ℕ → ℝ}
    (h1 : IsStandardRealWignerFamily N ν₁ c₂₁ μ₁)
    (h2 : IsStandardRealWignerFamily N ν₂ c₂₂ μ₂)
    (p : UpperTri N) {d : ℕ} (hd : 1 ≤ d)
    {f : (UpperTri N → ℝ) × (UpperTri N → ℝ) → ℝ}
    (hfm : AEStronglyMeasurable f ((Measure.pi ν₁).prod (Measure.pi ν₂)))
    {Ω : Set ((UpperTri N → ℝ) × (UpperTri N → ℝ))} (hΩ : MeasurableSet Ω)
    {A B δ : ℝ} (lam : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hlam : 0 < lam)
    (hprob : ((Measure.pi ν₁).prod (Measure.pi ν₂)).real Ωᶜ ≤ δ)
    (hgood : ∀ xy ∈ Ω, |f xy| ≤ A * (|xy.1 p| ^ d + |xy.2 p| ^ d))
    (hdet : ∀ xy, |f xy| ≤ B * (|xy.1 p| ^ d + |xy.2 p| ^ d)) :
    Integrable f ((Measure.pi ν₁).prod (Measure.pi ν₂)) ∧
    |∫ xy, f xy ∂((Measure.pi ν₁).prod (Measure.pi ν₂))| ≤
      A * (μ₁ d + μ₂ d) * (N : ℝ) ^ (-(d : ℝ) / 2) +
        B * (lam⁻¹ * (2 * (μ₁ (2 * d) + μ₂ (2 * d))) + lam * δ) := by
  have : ∀ q, IsProbabilityMeasure (ν₁ q) :=
    ((isStandardRealWignerFamily_def N ν₁ c₂₁ μ₁).mp h1).1
  have : ∀ q, IsProbabilityMeasure (ν₂ q) :=
    ((isStandardRealWignerFamily_def N ν₂ c₂₂ μ₂).mp h2).1
  set P₁ := Measure.pi ν₁
  set P₂ := Measure.pi ν₂
  set Q := P₁.prod P₂
  let w : (UpperTri N → ℝ) × (UpperTri N → ℝ) → ℝ :=
    fun xy ↦ |xy.1 p| ^ d + |xy.2 p| ^ d
  have hw_nn : ∀ xy, 0 ≤ w xy := fun xy ↦ by dsimp only [w]; positivity
  have hw_abs : ∀ xy, |w xy| = w xy := fun xy ↦ abs_of_nonneg (hw_nn xy)
  obtain ⟨h1_d, hint1_d⟩ := integrable_eval_abs_pow_of_wignerFamily hN h1 p hd
  obtain ⟨h2_d, hint2_d⟩ := integrable_eval_abs_pow_of_wignerFamily hN h2 p hd
  obtain ⟨h1_2d, hint1_2d⟩ :=
    integrable_eval_abs_pow_of_wignerFamily hN h1 p (by omega : 1 ≤ 2 * d)
  obtain ⟨h2_2d, hint2_2d⟩ :=
    integrable_eval_abs_pow_of_wignerFamily hN h2 p (by omega : 1 ≤ 2 * d)
  have hw1 : Integrable (fun xy ↦ |w xy|) Q := by
    simp_rw [hw_abs]
    exact (h1_d.comp_fst P₂).add (h2_d.comp_snd P₁)
  have hw2_dom : Integrable (fun xy : (UpperTri N → ℝ) × (UpperTri N → ℝ) ↦
      2 * (|xy.1 p| ^ (2 * d) + |xy.2 p| ^ (2 * d))) Q :=
    ((h1_2d.comp_fst P₂).add (h2_2d.comp_snd P₁)).const_mul 2
  have hw2_le : ∀ xy,
      (w xy) ^ 2 ≤ 2 * (|xy.1 p| ^ (2 * d) + |xy.2 p| ^ (2 * d)) := fun xy ↦ by
    dsimp only [w]
    have hpow : ∀ t : ℝ, (|t| ^ d) ^ 2 = |t| ^ (2 * d) := fun t ↦ by
      rw [← pow_mul, mul_comm]
    nlinarith [sq_nonneg (|xy.1 p| ^ d - |xy.2 p| ^ d), hpow (xy.1 p), hpow (xy.2 p)]
  have hw2 : Integrable (fun xy ↦ (w xy) ^ 2) Q := by
    have hcont :
        Continuous (fun xy : (UpperTri N → ℝ) × (UpperTri N → ℝ) ↦ (w xy) ^ 2) :=
      ((continuous_abs.comp ((continuous_apply p).comp continuous_fst)).pow d |>.add
        ((continuous_abs.comp ((continuous_apply p).comp continuous_snd)).pow d)).pow 2
    refine hw2_dom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun xy ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hw2_le xy
  have hf_int : Integrable f Q :=
    (hw1.const_mul B).mono' hfm (ae_of_all _ fun xy ↦ by
      rw [Real.norm_eq_abs, hw_abs]; exact hdet xy)
  refine ⟨hf_int, ?_⟩
  have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hmain := norm_integral_le_of_good_event_weight hf_int hw1 hw2 hΩ hA hB hlam
    (fun xy hxy ↦ by rw [Real.norm_eq_abs, hw_abs]; exact hgood xy hxy)
    (fun xy ↦ by rw [Real.norm_eq_abs, hw_abs]; exact hdet xy)
  rw [Real.norm_eq_abs] at hmain
  have hint_w1 : ∫ xy, |w xy| ∂Q ≤ (μ₁ d + μ₂ d) * (N : ℝ) ^ (-(d : ℝ) / 2) := by
    simp_rw [hw_abs]
    rw [integral_add (h1_d.comp_fst P₂) (h2_d.comp_snd P₁),
      integral_prod _ (h1_d.comp_fst P₂), integral_prod _ (h2_d.comp_snd P₁)]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    linarith
  have hint_w2 : ∫ xy, (w xy) ^ 2 ∂Q ≤ 2 * (μ₁ (2 * d) + μ₂ (2 * d)) := by
    have hexp_np : -((2 * d : ℕ) : ℝ) / 2 ≤ 0 := by
      have h0 : (0 : ℝ) ≤ ((2 * d : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    have hrpow_le1 : (N : ℝ) ^ (-((2 * d : ℕ) : ℝ) / 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hNge1 hexp_np
    have hsum : ∫ xy, (2 * (|xy.1 p| ^ (2 * d) + |xy.2 p| ^ (2 * d))) ∂Q ≤
        2 * (μ₁ (2 * d) + μ₂ (2 * d)) := by
      rw [integral_const_mul, integral_add (h1_2d.comp_fst P₂) (h2_2d.comp_snd P₁),
        integral_prod _ (h1_2d.comp_fst P₂), integral_prod _ (h2_2d.comp_snd P₁)]
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
      have hm1_nn : 0 ≤ μ₁ (2 * d) :=
        (((isStandardRealWignerFamily_def N ν₁ c₂₁ μ₁).mp h1).2.2.2.2 (2 * d) (by omega)).1.le
      have hm2_nn : 0 ≤ μ₂ (2 * d) :=
        (((isStandardRealWignerFamily_def N ν₂ c₂₂ μ₂).mp h2).2.2.2.2 (2 * d) (by omega)).1.le
      have hle1 : ∫ x, |x p| ^ (2 * d) ∂P₁ ≤ μ₁ (2 * d) :=
        hint1_2d.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hrpow_le1 hm1_nn)
      have hle2 : ∫ y, |y p| ^ (2 * d) ∂P₂ ≤ μ₂ (2 * d) :=
        hint2_2d.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hrpow_le1 hm2_nn)
      linarith
    exact (integral_mono hw2 hw2_dom hw2_le).trans hsum
  have h1_le := mul_le_mul_of_nonneg_left hint_w1 hA
  have h2_le : lam⁻¹ * ∫ xy, (w xy) ^ 2 ∂Q ≤
      lam⁻¹ * (2 * (μ₁ (2 * d) + μ₂ (2 * d))) :=
    mul_le_mul_of_nonneg_left hint_w2 (inv_nonneg.mpr hlam.le)
  have h3_le : lam * Q.real Ωᶜ ≤ lam * δ :=
    mul_le_mul_of_nonneg_left hprob hlam.le
  have h4_le := mul_le_mul_of_nonneg_left (add_le_add h2_le h3_le) hB
  linarith

/-- Weighted good/bad event integral bound on `(Measure.pi ν₁).prod (Measure.pi ν₂)` with weight
`|xy.1 p| ^ d + |xy.2 p| ^ d` for a polynomial tail probability bound `C_prob / N ^ (2 * D)`. -/
theorem prod_trig_weight_good_bad_bound {N : ℕ} (hN : 1 ≤ N)
    {ν₁ ν₂ : UpperTri N → Measure ℝ} {c₂₁ c₂₂ : ℝ} {μ₁ μ₂ : ℕ → ℝ}
    (h1 : IsStandardRealWignerFamily N ν₁ c₂₁ μ₁)
    (h2 : IsStandardRealWignerFamily N ν₂ c₂₂ μ₂)
    (p : UpperTri N) {d : ℕ} (hd : 1 ≤ d)
    {f : (UpperTri N → ℝ) × (UpperTri N → ℝ) → ℝ}
    (hfm : AEStronglyMeasurable f ((Measure.pi ν₁).prod (Measure.pi ν₂)))
    {Ω : Set ((UpperTri N → ℝ) × (UpperTri N → ℝ))} (hΩ : MeasurableSet Ω)
    {A B C_prob : ℝ} (D : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hprob : ((Measure.pi ν₁).prod (Measure.pi ν₂)).real Ωᶜ ≤ C_prob / (N : ℝ) ^ (2 * D))
    (hgood : ∀ xy ∈ Ω, |f xy| ≤ A * (|xy.1 p| ^ d + |xy.2 p| ^ d))
    (hdet : ∀ xy, |f xy| ≤ B * (|xy.1 p| ^ d + |xy.2 p| ^ d)) :
    Integrable f ((Measure.pi ν₁).prod (Measure.pi ν₂)) ∧
    |∫ xy, f xy ∂((Measure.pi ν₁).prod (Measure.pi ν₂))| ≤
      A * (μ₁ d + μ₂ d) * (N : ℝ) ^ (-(d : ℝ) / 2) +
        B * (2 * (μ₁ (2 * d) + μ₂ (2 * d)) + C_prob) * (N : ℝ) ^ (-D) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hlam : (0 : ℝ) < (N : ℝ) ^ D := Real.rpow_pos_of_pos hNpos D
  obtain ⟨hf_int, hbd⟩ := prod_trig_weight_good_bad_bound_of_tail hN h1 h2 p hd hfm hΩ
    ((N : ℝ) ^ D) hA hB hlam hprob hgood hdet
  refine ⟨hf_int, hbd.trans_eq ?_⟩
  have hinv : ((N : ℝ) ^ D)⁻¹ = (N : ℝ) ^ (-D) := (Real.rpow_neg hNpos.le D).symm
  have hmul : (N : ℝ) ^ D * (C_prob / (N : ℝ) ^ (2 * D)) = C_prob * (N : ℝ) ^ (-D) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg hNpos.le (2 * D), mul_left_comm,
      ← Real.rpow_add hNpos]
    congr 2
    ring
  rw [hinv, hmul]
  ring

/-- Parameterized `O(N ^ (-α))` off-diagonal third-derivative expectation bound at `t = 0`,
combining a 1-step Taylor shift `g'''(0) - g'''(x p)`, the `IsGoodEdgeResolvent` approximation of
`g'''(x p)` on a spectral window `|E - E₀| ≤ w`, and a skewness cancellation bound at scale `η`. -/
theorem abs_integral_iteratedDeriv_three_offDiag_le (k : ℕ) (μ : ℕ → ℝ)
    (E₀ C_ψ C_prob C_sk γ D β α : ℝ)
    (hCψ : 0 ≤ C_ψ) (hCp : 0 ≤ C_prob) (hCsk : 0 ≤ C_sk)
    (hα_good : α ≤ min (2 * β) (β + 1 / 2))
    (hα_bad₁ : 4 * γ - D ≤ -α) (hα_bad₂ : 3 * γ - 2 * D ≤ -α) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {N : ℕ}, 1 ≤ N →
        ∀ {ν : UpperTri N → Measure ℝ} {c₂ : ℝ},
          IsStandardRealWignerFamily N ν c₂ μ →
          ∀ (p : UpperTri N), p.1.1 < p.1.2 →
            ∀ (a : Fin k → ℝ) (b η ψ w r_ent : ℝ),
              0 < η → η ≤ 1 → η⁻¹ ≤ (N : ℝ) ^ γ →
              0 < ψ → ψ ≤ 1 / 16 → ψ ≤ C_ψ * (N : ℝ) ^ (-β) →
              0 ≤ r_ent →
              (∀ q : Fin k, |a q - E₀| ≤ w) →
              |b - E₀| ≤ w →
              ∀ (Ω : Set (UpperTri N → ℝ)), MeasurableSet Ω →
                (∀ x ∈ Ω, |x p| ≤ r_ent) →
                (∀ x ∈ Ω, ∀ z : ℂ, |z.re - E₀| ≤ w → z.im = η →
                  ∀ (t : ℝ), |t - x p| ≤ r_ent →
                    IsGoodEdgeResolvent
                      ((symmMatrixOfUpper N (Function.update x p t) - z • 1)⁻¹) ψ) →
                (Measure.pi ν).real Ωᶜ ≤ C_prob / (N : ℝ) ^ (2 * D) →
                (∀ (r : Fin k) (E : ℝ), |E - E₀| ≤ w →
                  |∫ x, edgeObsPartial k r
                      (fun q ↦ edgeCountSmooth (symmMatrixOfUpper N x) (a q) b η) *
                      ((symmMatrixOfUpper N x - ((E : ℂ) + (η : ℂ) * I) • 1)⁻¹
                        p.1.1 p.1.2).im ∂Measure.pi ν| ≤ C_sk * (N : ℝ) ^ (-α)) →
                |∫ x, iteratedDeriv 3 (fun s ↦
                    edgeSmoothObs a b η (Function.update x p s)) 0 ∂Measure.pi ν| ≤
                  C * (N : ℝ) ^ (-α) := by
  obtain ⟨C_det, hC_det, hdet_all⟩ := exists_bound_iteratedDeriv_edgeSmoothObs_det k
  obtain ⟨C_off, hC_off, hoff_all⟩ := exists_bound_edgeSmoothObs_good_offDiag k
  obtain ⟨C_Φ, hC_Φ, hΦ_all⟩ := exists_bound_edgeObsPartial
  let M : ℝ := max 1 (max (μ 1) (μ 2))
  have hμ1 : μ 1 ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hμ2 : μ 2 ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C_off * C_ψ * M + C_off * C_ψ ^ 2 + C_det * (M + 2 * C_prob) +
      12 * (k : ℝ) * (C_Φ * C_prob + C_sk), by positivity,
    fun {N} hN {ν c₂} hfam p hlt a b η ψ w r_ent hη_pos hη_le1 hη_inv hψ_pos hψ_hi hψ_le hr_nn
      ha hb Ω hΩ_meas hΩ_ent hΩ_good hprob hskew ↦ ?_⟩
  rcases (isStandardRealWignerFamily_def N ν c₂ μ).mp hfam with ⟨hp, _, _, _, hmom⟩
  have : ∀ q, IsProbabilityMeasure (ν q) := hp
  have hμ1_nn : 0 ≤ μ 1 := (hmom 1 le_rfl).1.le
  have hμ2_nn : 0 ≤ μ 2 := (hmom 2 (by decide)).1.le
  set P := Measure.pi ν
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hη_inv_ge1 : 1 ≤ η⁻¹ := (one_le_inv₀ hη_pos).mpr hη_le1
  have hη_inv_nn : 0 ≤ η⁻¹ := by positivity
  have hza_im : ∀ q : Fin k, ((a q : ℂ) + (η : ℂ) * I).im = η := fun q ↦ by simp
  have hzb_im : ((b : ℂ) + (η : ℂ) * I).im = η := by simp
  have hza_ne : ∀ q : Fin k, ((a q : ℂ) + (η : ℂ) * I).im ≠ 0 := fun q ↦ by
    rw [hza_im]; exact hη_pos.ne'
  have hzb_ne : ((b : ℂ) + (η : ℂ) * I).im ≠ 0 := by rw [hzb_im]; exact hη_pos.ne'
  have hza_re : ∀ q : Fin k, |((a q : ℂ) + (η : ℂ) * I).re - E₀| ≤ w := fun q ↦ by
    simpa using ha q
  have hzb_re : |((b : ℂ) + (η : ℂ) * I).re - E₀| ≤ w := by simpa using hb
  let g3_0 : (UpperTri N → ℝ) → ℝ := fun x ↦
    iteratedDeriv 3 (fun s ↦ edgeSmoothObs a b η (Function.update x p s)) 0
  let g3_x : (UpperTri N → ℝ) → ℝ := fun x ↦
    iteratedDeriv 3 (fun s ↦ edgeSmoothObs a b η (Function.update x p s)) (x p)
  let hvec : (UpperTri N → ℝ) → Fin k → ℝ := fun x q ↦
    edgeCountSmooth (symmMatrixOfUpper N x) (a q) b η
  let Lfn : (UpperTri N → ℝ) → ℝ := fun x ↦
    ∑ r : Fin k, edgeObsPartial k r (hvec x) * ((12 / Real.pi) *
      (((symmMatrixOfUpper N x - ((a r : ℂ) + (η : ℂ) * I) • 1)⁻¹ p.1.1 p.1.2).im -
       ((symmMatrixOfUpper N x - ((b : ℂ) + (η : ℂ) * I) • 1)⁻¹ p.1.1 p.1.2).im))
  have hg3_meas := measurable_iteratedDeriv_edgeSmoothObs_line p a b hη_pos 3
  have hg3_0_int : Integrable g3_0 P :=
    Integrable.of_bound
      (hg3_meas.comp (measurable_id.prodMk
        (measurable_const : Measurable fun _ : UpperTri N → ℝ ↦ (0 : ℝ)))).aestronglyMeasurable
      (C_det * η⁻¹ ^ 3) (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs]; exact hdet_all x p a b η hη_pos hη_le1 0 3 (by omega))
  have hg3_x_int : Integrable g3_x P :=
    Integrable.of_bound
      (hg3_meas.comp (measurable_id.prodMk (measurable_pi_apply p))).aestronglyMeasurable
      (C_det * η⁻¹ ^ 3) (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs]; exact hdet_all x p a b η hη_pos hη_le1 (x p) 3 (by omega))
  have hG_entry_le : ∀ (x : UpperTri N → ℝ) (z : ℂ), z.im = η →
      |((symmMatrixOfUpper N x - z • 1)⁻¹ p.1.1 p.1.2).im| ≤ η⁻¹ := fun x z hzim ↦ by
    have h := Matrix.norm_iteratedDeriv_perturbedResolvent_apply_le
      (isHermitian_symmMatrixOfUpper N x) (Matrix.isHermitian_symmElementary p.1.1 p.1.2)
      (by rw [hzim]; exact hη_pos.ne') 0 0 p.1.1 p.1.2
    simp only [iteratedDeriv_zero, Matrix.perturbedResolvent_def, zero_smul, add_zero,
      Nat.factorial_zero, Nat.cast_one, pow_zero, zero_add, pow_one, mul_one, one_mul, hzim] at h
    rw [abs_of_pos hη_pos] at h
    exact (Complex.abs_im_le_norm _).trans h
  have hhvec_cont : Continuous hvec := continuous_pi fun q ↦
    continuous_edgeCountSmooth_symmMatrixOfUpper N (a q) b hη_pos
  have hterm_int : ∀ r : Fin k,
      Integrable (fun x ↦ edgeObsPartial k r (hvec x) *
        ((symmMatrixOfUpper N x - ((a r : ℂ) + (η : ℂ) * I) • 1)⁻¹ p.1.1 p.1.2).im) P ∧
      Integrable (fun x ↦ edgeObsPartial k r (hvec x) *
        ((symmMatrixOfUpper N x - ((b : ℂ) + (η : ℂ) * I) • 1)⁻¹ p.1.1 p.1.2).im) P := by
    intro r
    have hΦc : Continuous (fun x ↦ edgeObsPartial k r (hvec x)) :=
      (continuous_edgeObsPartial k r).comp hhvec_cont
    have hca : Continuous (fun x ↦
        ((symmMatrixOfUpper N x - ((a r : ℂ) + (η : ℂ) * I) • 1)⁻¹ p.1.1 p.1.2).im) :=
      Complex.continuous_im.comp
        (continuous_inv_sub_smul_one_symmMatrixOfUpper (hza_ne r) p.1.1 p.1.2)
    have hcb : Continuous (fun x ↦
        ((symmMatrixOfUpper N x - ((b : ℂ) + (η : ℂ) * I) • 1)⁻¹ p.1.1 p.1.2).im) :=
      Complex.continuous_im.comp
        (continuous_inv_sub_smul_one_symmMatrixOfUpper hzb_ne p.1.1 p.1.2)
    refine ⟨Integrable.of_bound (hΦc.mul hca).aestronglyMeasurable (C_Φ * η⁻¹)
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hΦ_all k r (hvec x)) (hG_entry_le x _ (hza_im r))
            (abs_nonneg _) hC_Φ),
      Integrable.of_bound (hΦc.mul hcb).aestronglyMeasurable (C_Φ * η⁻¹)
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hΦ_all k r (hvec x)) (hG_entry_le x _ hzb_im)
            (abs_nonneg _) hC_Φ)⟩
  have hL_term_int : ∀ r ∈ (Finset.univ : Finset (Fin k)),
      Integrable (fun x ↦ edgeObsPartial k r (hvec x) * ((12 / Real.pi) *
        (((symmMatrixOfUpper N x - ((a r : ℂ) + (η : ℂ) * I) • 1)⁻¹ p.1.1 p.1.2).im -
          ((symmMatrixOfUpper N x - ((b : ℂ) + (η : ℂ) * I) • 1)⁻¹ p.1.1 p.1.2).im))) P := by
    intro r _
    have hrew : (fun x ↦ edgeObsPartial k r (hvec x) * ((12 / Real.pi) *
        (((symmMatrixOfUpper N x - ((a r : ℂ) + (η : ℂ) * I) • 1)⁻¹ p.1.1 p.1.2).im -
          ((symmMatrixOfUpper N x - ((b : ℂ) + (η : ℂ) * I) • 1)⁻¹ p.1.1 p.1.2).im))) =
        fun x ↦ (12 / Real.pi) * (edgeObsPartial k r (hvec x) *
          ((symmMatrixOfUpper N x - ((a r : ℂ) + (η : ℂ) * I) • 1)⁻¹ p.1.1 p.1.2).im -
          edgeObsPartial k r (hvec x) *
          ((symmMatrixOfUpper N x - ((b : ℂ) + (η : ℂ) * I) • 1)⁻¹ p.1.1 p.1.2).im) := by
      funext x; ring
    rw [hrew]
    exact ((hterm_int r).1.sub (hterm_int r).2).const_mul (12 / Real.pi)
  have hL_int : Integrable Lfn P := integrable_finsetSum Finset.univ hL_term_int
  have h12pi : 12 / Real.pi ≤ 6 := by
    rw [div_le_iff₀ Real.pi_pos]; linarith [Real.two_le_pi]
  have hstepA : |∫ x, (g3_0 x - g3_x x) ∂P| ≤
      (C_off * C_ψ * M + C_det * (M + C_prob)) * (N : ℝ) ^ (-α) := by
    have hbd_taylor : ∀ (x : UpperTri N → ℝ) (B : ℝ),
        (∀ s ∈ Set.uIcc (0 : ℝ) (x p),
          |iteratedDeriv 4 (fun u ↦ edgeSmoothObs a b η (Function.update x p u)) s| ≤ B) →
        |g3_0 x - g3_x x| ≤ B * |x p| := fun x B hB ↦ by
      have hcd0 := contDiff_edgeSmoothObs_line x p a b hη_pos
      have hcd1 := (contDiff_infty_iff_deriv.mp hcd0).2
      have hcd2 := (contDiff_infty_iff_deriv.mp hcd1).2
      have hcd3_d := (contDiff_infty_iff_deriv.mp hcd2).2
      have hcd3 : ContDiff ℝ ∞
          (iteratedDeriv 3 (fun u ↦ edgeSmoothObs a b η (Function.update x p u))) := by
        simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hcd3_d
      have htay := norm_sub_taylor_sum_le hcd3 (x := x p) 1 (M := B) fun s hs ↦ by
        rw [Real.norm_eq_abs, iteratedDeriv_one, ← iteratedDeriv_succ]
        exact hB s hs
      simp only [Finset.sum_range_one, Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero,
        mul_one, iteratedDeriv_zero, one_smul, Nat.factorial_one, div_one, pow_one,
        Real.norm_eq_abs] at htay
      rwa [abs_sub_comm] at htay
    have hgoodA : ∀ x ∈ Ω,
        ‖g3_0 x - g3_x x‖ ≤ (C_off * ψ) * |(fun y : UpperTri N → ℝ ↦ |y p|) x| := fun x hx ↦ by
      rw [Real.norm_eq_abs, abs_abs]
      refine hbd_taylor x (C_off * ψ) fun s hs ↦ ?_
      have hs_dist : |s - x p| ≤ r_ent := by
        have hxp := hΩ_ent x hx
        have h1 : |s - x p| ≤ |x p| := by
          rcases Set.mem_uIcc.mp hs with ⟨h0s, hsx⟩ | ⟨hxs, hs0⟩
          · rw [abs_of_nonpos (sub_nonpos.mpr hsx), abs_of_nonneg (h0s.trans hsx)]; linarith
          · rw [abs_of_nonneg (sub_nonneg.mpr hxs), abs_of_nonpos (hxs.trans hs0)]; linarith
        exact h1.trans hxp
      exact (hoff_all x p hlt.ne a b η s ψ hη_pos hψ_pos hψ_hi
        (fun q ↦ hΩ_good x hx _ (hza_re q) (hza_im q) s hs_dist)
        (hΩ_good x hx _ hzb_re hzb_im s hs_dist)).2.1
    have hdetA : ∀ x,
        ‖g3_0 x - g3_x x‖ ≤ (C_det * η⁻¹ ^ 4) * |(fun y : UpperTri N → ℝ ↦ |y p|) x| :=
      fun x ↦ by
        rw [Real.norm_eq_abs, abs_abs]
        exact hbd_taylor x (C_det * η⁻¹ ^ 4) fun s _ ↦
          hdet_all x p a b η hη_pos hη_le1 s 4 (by omega)
    have hsub_int : Integrable (fun x ↦ g3_0 x - g3_x x) P := hg3_0_int.sub hg3_x_int
    obtain ⟨hw1_i, hw1_le⟩ := integrable_eval_abs_pow_of_wignerFamily hN hfam p le_rfl
    obtain ⟨hw2_i, hw2_le⟩ := integrable_eval_abs_pow_of_wignerFamily hN hfam p (by decide : 1 ≤ 2)
    have hw1 : Integrable (fun x ↦ |(|x p|)|) P := by simpa only [abs_abs, pow_one] using hw1_i
    have hw2 : Integrable (fun x ↦ (|x p|) ^ 2) P := by simpa only [sq_abs] using hw2_i
    have hlam : (0 : ℝ) < (N : ℝ) ^ D := Real.rpow_pos_of_pos hNpos D
    have hwb := norm_integral_le_of_good_event_weight hsub_int hw1 hw2 hΩ_meas
      (by positivity) (by positivity) hlam hgoodA hdetA
    rw [Real.norm_eq_abs] at hwb
    have hint_w1 : ∫ x, |(|x p|)| ∂P ≤ M * (N : ℝ) ^ (-(1 : ℝ) / 2) := by
      simp only [abs_abs]
      calc ∫ x, |x p| ∂P
          = ∫ x, |x p| ^ 1 ∂P := by simp only [pow_one]
        _ ≤ μ 1 * (N : ℝ) ^ (-((1 : ℕ) : ℝ) / 2) := hw1_le
        _ ≤ M * (N : ℝ) ^ (-(1 : ℝ) / 2) := by
            simpa only [Nat.cast_one] using
              mul_le_mul_of_nonneg_right hμ1 (Real.rpow_pos_of_pos hNpos _).le
    have hint_w2 : ∫ x, (|x p|) ^ 2 ∂P ≤ M := by
      have hrp : (N : ℝ) ^ (-((2 : ℕ) : ℝ) / 2) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hNge1 (by norm_num)
      calc ∫ x, (|x p|) ^ 2 ∂P
          ≤ μ 2 * (N : ℝ) ^ (-((2 : ℕ) : ℝ) / 2) := hw2_le
        _ ≤ M * 1 := mul_le_mul hμ2 hrp (Real.rpow_pos_of_pos hNpos _).le (by positivity)
        _ = M := mul_one M
    have ha_pow : ψ * (N : ℝ) ^ (-(1 : ℝ) / 2) ≤ C_ψ * (N : ℝ) ^ (-α) := by
      have hle_exp : -(β + 1 / 2) ≤ -α := by linarith [(le_min_iff.mp hα_good).2]
      calc ψ * (N : ℝ) ^ (-(1 : ℝ) / 2)
          ≤ (C_ψ * (N : ℝ) ^ (-β)) * (N : ℝ) ^ (-(1 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right hψ_le (Real.rpow_pos_of_pos hNpos _).le
        _ = C_ψ * (N : ℝ) ^ (-(β + 1 / 2)) := by
            rw [mul_assoc, ← Real.rpow_add hNpos]; congr 2; ring
        _ ≤ C_ψ * (N : ℝ) ^ (-α) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hNge1 hle_exp) hCψ
    have hη4_le : η⁻¹ ^ 4 ≤ (N : ℝ) ^ (4 * γ) := by
      calc η⁻¹ ^ 4 ≤ ((N : ℝ) ^ γ) ^ 4 := pow_le_pow_left₀ hη_inv_nn hη_inv 4
        _ = ((N : ℝ) ^ γ) ^ (4 : ℝ) := (Real.rpow_natCast _ 4).symm
        _ = (N : ℝ) ^ (4 * γ) := by rw [← Real.rpow_mul hNpos.le]; congr 1; ring
    have hbad_pow : η⁻¹ ^ 4 * (((N : ℝ) ^ D)⁻¹ * ∫ x, (|x p|) ^ 2 ∂P + (N : ℝ) ^ D * P.real Ωᶜ) ≤
        (M + C_prob) * (N : ℝ) ^ (-α) := by
      have h1_bad : ((N : ℝ) ^ D)⁻¹ * ∫ x, (|x p|) ^ 2 ∂P ≤ M * (N : ℝ) ^ (-D) := by
        rw [← Real.rpow_neg hNpos.le D, mul_comm]
        exact mul_le_mul_of_nonneg_right hint_w2 (Real.rpow_pos_of_pos hNpos _).le
      have h2_bad : (N : ℝ) ^ D * P.real Ωᶜ ≤ C_prob * (N : ℝ) ^ (-D) := by
        calc (N : ℝ) ^ D * P.real Ωᶜ
            ≤ (N : ℝ) ^ D * (C_prob / (N : ℝ) ^ (2 * D)) :=
              mul_le_mul_of_nonneg_left hprob hlam.le
          _ = C_prob * ((N : ℝ) ^ D * (N : ℝ) ^ (-(2 * D))) := by
              rw [div_eq_mul_inv, ← Real.rpow_neg hNpos.le (2 * D)]; ring
          _ = C_prob * (N : ℝ) ^ (-D) := by
              rw [← Real.rpow_add hNpos]; congr 2; ring
      have hsum_bad : ((N : ℝ) ^ D)⁻¹ * ∫ x, (|x p|) ^ 2 ∂P + (N : ℝ) ^ D * P.real Ωᶜ ≤
          (M + C_prob) * (N : ℝ) ^ (-D) := by linarith
      calc η⁻¹ ^ 4 * (((N : ℝ) ^ D)⁻¹ * ∫ x, (|x p|) ^ 2 ∂P + (N : ℝ) ^ D * P.real Ωᶜ)
          ≤ (N : ℝ) ^ (4 * γ) * ((M + C_prob) * (N : ℝ) ^ (-D)) :=
            mul_le_mul hη4_le hsum_bad (by positivity) (by positivity)
        _ = (M + C_prob) * (N : ℝ) ^ (4 * γ - D) := by
            rw [mul_left_comm, ← Real.rpow_add hNpos, sub_eq_add_neg]
        _ ≤ (M + C_prob) * (N : ℝ) ^ (-α) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hNge1 hα_bad₁)
              (by positivity)
    have h1_le : C_off * ψ * ∫ x, |(|x p|)| ∂P ≤ C_off * C_ψ * M * (N : ℝ) ^ (-α) := by
      calc C_off * ψ * ∫ x, |(|x p|)| ∂P
          ≤ (C_off * ψ) * (M * (N : ℝ) ^ (-(1 : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left hint_w1 (by positivity)
        _ = C_off * M * (ψ * (N : ℝ) ^ (-(1 : ℝ) / 2)) := by ring
        _ ≤ C_off * M * (C_ψ * (N : ℝ) ^ (-α)) :=
            mul_le_mul_of_nonneg_left ha_pow (by positivity)
        _ = C_off * C_ψ * M * (N : ℝ) ^ (-α) := by ring
    have h2_le := mul_le_mul_of_nonneg_left hbad_pow (by positivity : 0 ≤ C_det)
    linarith
  have hstepB : |∫ x, (g3_x x - Lfn x) ∂P| ≤
      (C_off * C_ψ ^ 2 + (C_det + 12 * (k : ℝ) * C_Φ) * C_prob) * (N : ℝ) ^ (-α) := by
    have hgoodB : ∀ x ∈ Ω, ‖g3_x x - Lfn x‖ ≤ C_off * ψ ^ 2 := fun x hx ↦ by
      rw [Real.norm_eq_abs]
      have h0 : |x p - x p| ≤ r_ent := by rw [sub_self, abs_zero]; exact hr_nn
      have hbd := (hoff_all x p hlt.ne a b η (x p) ψ hη_pos hψ_pos hψ_hi
        (fun q ↦ hΩ_good x hx _ (hza_re q) (hza_im q) (x p) h0)
        (hΩ_good x hx _ hzb_re hzb_im (x p) h0)).1
      simpa only [Function.update_eq_self, g3_x, Lfn, hvec] using hbd
    have hdetB : ∀ x,
        ‖g3_x x - Lfn x‖ ≤ (C_det + 12 * (k : ℝ) * C_Φ) * η⁻¹ ^ 3 := fun x ↦ by
      rw [Real.norm_eq_abs]
      have hg := hdet_all x p a b η hη_pos hη_le1 (x p) 3 (by omega)
      have hL_le : |Lfn x| ≤ 12 * (k : ℝ) * C_Φ * η⁻¹ := by
        dsimp only [Lfn]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ r : Fin k, |edgeObsPartial k r (hvec x) * ((12 / Real.pi) *
                (((symmMatrixOfUpper N x - ((a r : ℂ) + (η : ℂ) * I) • 1)⁻¹
                    p.1.1 p.1.2).im -
                  ((symmMatrixOfUpper N x - ((b : ℂ) + (η : ℂ) * I) • 1)⁻¹
                    p.1.1 p.1.2).im))|
            ≤ ∑ _r : Fin k, (12 * C_Φ * η⁻¹) := by
              refine Finset.sum_le_sum fun r _ ↦ ?_
              rw [abs_mul, abs_mul, abs_of_pos (div_pos (by norm_num) Real.pi_pos)]
              have hsub : |((symmMatrixOfUpper N x - ((a r : ℂ) + (η : ℂ) * I) • 1)⁻¹
                    p.1.1 p.1.2).im -
                  ((symmMatrixOfUpper N x - ((b : ℂ) + (η : ℂ) * I) • 1)⁻¹
                    p.1.1 p.1.2).im| ≤ 2 * η⁻¹ := by
                have := abs_sub_le_add_of_abs_le (hG_entry_le x _ (hza_im r))
                  (hG_entry_le x _ hzb_im)
                linarith
              have hm1 : (12 / Real.pi) * |((symmMatrixOfUpper N x -
                  ((a r : ℂ) + (η : ℂ) * I) • 1)⁻¹ p.1.1 p.1.2).im -
                  ((symmMatrixOfUpper N x - ((b : ℂ) + (η : ℂ) * I) • 1)⁻¹
                    p.1.1 p.1.2).im| ≤ 6 * (2 * η⁻¹) :=
                mul_le_mul h12pi hsub (abs_nonneg _) (by norm_num)
              have hm2 := mul_le_mul (hΦ_all k r (hvec x)) hm1 (by positivity) hC_Φ
              linarith
          _ = 12 * (k : ℝ) * C_Φ * η⁻¹ := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      have hη1_le3 : η⁻¹ ≤ η⁻¹ ^ 3 := by
        calc η⁻¹ = η⁻¹ ^ 1 := (pow_one _).symm
          _ ≤ η⁻¹ ^ 3 := pow_le_pow_right₀ hη_inv_ge1 (by omega)
      have hL3 : |Lfn x| ≤ 12 * (k : ℝ) * C_Φ * η⁻¹ ^ 3 :=
        hL_le.trans (mul_le_mul_of_nonneg_left hη1_le3 (by positivity))
      exact (abs_sub _ _).trans (by linarith)
    have hsub_int : Integrable (fun x ↦ g3_x x - Lfn x) P := hg3_x_int.sub hL_int
    have hnb := norm_integral_le_of_good_event hsub_int hΩ_meas
      (by positivity) hgoodB hdetB
    rw [Real.norm_eq_abs] at hnb
    have hψ2 : ψ ^ 2 ≤ C_ψ ^ 2 * (N : ℝ) ^ (-α) := by
      have hle_exp : -(2 * β) ≤ -α := by linarith [(le_min_iff.mp hα_good).1]
      calc ψ ^ 2 ≤ (C_ψ * (N : ℝ) ^ (-β)) ^ 2 :=
            pow_le_pow_left₀ hψ_pos.le hψ_le 2
        _ = C_ψ ^ 2 * ((N : ℝ) ^ (-β)) ^ (2 : ℝ) := by
            rw [mul_pow]; congr 1; exact (Real.rpow_natCast _ 2).symm
        _ = C_ψ ^ 2 * (N : ℝ) ^ (-(2 * β)) := by
            rw [← Real.rpow_mul hNpos.le]; congr 2; ring
        _ ≤ C_ψ ^ 2 * (N : ℝ) ^ (-α) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hNge1 hle_exp) (sq_nonneg _)
    have hη3_le : η⁻¹ ^ 3 ≤ (N : ℝ) ^ (3 * γ) := by
      calc η⁻¹ ^ 3 ≤ ((N : ℝ) ^ γ) ^ 3 := pow_le_pow_left₀ hη_inv_nn hη_inv 3
        _ = ((N : ℝ) ^ γ) ^ (3 : ℝ) := (Real.rpow_natCast _ 3).symm
        _ = (N : ℝ) ^ (3 * γ) := by rw [← Real.rpow_mul hNpos.le]; congr 1; ring
    have hbad : η⁻¹ ^ 3 * P.real Ωᶜ ≤ C_prob * (N : ℝ) ^ (-α) := by
      calc η⁻¹ ^ 3 * P.real Ωᶜ
          ≤ (N : ℝ) ^ (3 * γ) * (C_prob / (N : ℝ) ^ (2 * D)) :=
            mul_le_mul hη3_le hprob measureReal_nonneg (by positivity)
        _ = C_prob * ((N : ℝ) ^ (3 * γ) * (N : ℝ) ^ (-(2 * D))) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg hNpos.le (2 * D)]; ring
        _ = C_prob * (N : ℝ) ^ (3 * γ - 2 * D) := by
            rw [← Real.rpow_add hNpos, sub_eq_add_neg]
        _ ≤ C_prob * (N : ℝ) ^ (-α) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hNge1 hα_bad₂) hCp
    have h1_le := mul_le_mul_of_nonneg_left hψ2 (by positivity : 0 ≤ C_off)
    have h2_le := mul_le_mul_of_nonneg_left hbad (by positivity : 0 ≤ C_det + 12 * (k : ℝ) * C_Φ)
    linarith
  have hstepC : |∫ x, Lfn x ∂P| ≤ 12 * (k : ℝ) * C_sk * (N : ℝ) ^ (-α) := by
    dsimp only [Lfn]
    rw [integral_finsetSum Finset.univ hL_term_int]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ r : Fin k, |∫ x, edgeObsPartial k r (hvec x) * ((12 / Real.pi) *
            (((symmMatrixOfUpper N x - ((a r : ℂ) + (η : ℂ) * I) • 1)⁻¹ p.1.1 p.1.2).im -
              ((symmMatrixOfUpper N x - ((b : ℂ) + (η : ℂ) * I) • 1)⁻¹ p.1.1 p.1.2).im)) ∂P|
        ≤ ∑ _r : Fin k, (12 * C_sk * (N : ℝ) ^ (-α)) := by
          refine Finset.sum_le_sum fun r _ ↦ ?_
          have hrew : (fun x ↦ edgeObsPartial k r (hvec x) * ((12 / Real.pi) *
              (((symmMatrixOfUpper N x - ((a r : ℂ) + (η : ℂ) * I) • 1)⁻¹
                  p.1.1 p.1.2).im -
                ((symmMatrixOfUpper N x - ((b : ℂ) + (η : ℂ) * I) • 1)⁻¹
                  p.1.1 p.1.2).im))) =
              fun x ↦ (12 / Real.pi) * (edgeObsPartial k r (hvec x) *
                ((symmMatrixOfUpper N x - ((a r : ℂ) + (η : ℂ) * I) • 1)⁻¹
                  p.1.1 p.1.2).im -
                edgeObsPartial k r (hvec x) *
                ((symmMatrixOfUpper N x - ((b : ℂ) + (η : ℂ) * I) • 1)⁻¹
                  p.1.1 p.1.2).im) := by
            funext x; ring
          rw [hrew, integral_const_mul, integral_sub (hterm_int r).1 (hterm_int r).2,
            abs_mul, abs_of_pos (div_pos (by norm_num) Real.pi_pos)]
          have hsk_a := hskew r (a r) (ha r)
          have hsk_b := hskew r b hb
          have hsub := abs_sub_le_add_of_abs_le hsk_a hsk_b
          have hm := mul_le_mul h12pi hsub (abs_nonneg _) (by norm_num)
          linarith
      _ = 12 * (k : ℝ) * C_sk * (N : ℝ) ^ (-α) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hdecomp : ∫ x, g3_0 x ∂P =
      (∫ x, (g3_0 x - g3_x x) ∂P) + (∫ x, (g3_x x - Lfn x) ∂P) + ∫ x, Lfn x ∂P := by
    rw [integral_sub hg3_0_int hg3_x_int, integral_sub hg3_x_int hL_int]; ring
  have htot : |∫ x, g3_0 x ∂P| ≤
      ((C_off * C_ψ * M + C_off * C_ψ ^ 2 + C_det * (M + 2 * C_prob) +
        12 * (k : ℝ) * (C_Φ * C_prob + C_sk))) * (N : ℝ) ^ (-α) := by
    rw [hdecomp]
    exact ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add hstepA hstepB)) hstepC)).trans (by linarith)
  refine htot.trans_eq ?_
  ring

/-- `O(N ^ (-β))` expectation bound for coordinate derivatives `m` evaluated at `t = 0` when an
`O(ψ)` bound (`ψ ≤ C_ψ * N ^ (-β)`) holds on a good event `Ω` of complement probability
`≤ C_prob / N ^ D`, under `η⁻¹ ≤ N ^ γ` and `m * γ - D ≤ -β`. -/
theorem abs_integral_iteratedDeriv_even_zero_le {N k : ℕ} (hN1 : 1 ≤ N)
    {ν : UpperTri N → Measure ℝ} [∀ q, IsProbabilityMeasure (ν q)]
    (p : UpperTri N) (a : Fin k → ℝ) (b η : ℝ) (m : ℕ)
    {Ω : Set (UpperTri N → ℝ)} (hΩ : MeasurableSet Ω)
    (C_good C_det C_prob C_ψ γ D β ψ : ℝ)
    (hCg : 0 ≤ C_good) (hCd : 0 ≤ C_det) (hCp : 0 ≤ C_prob)
    (hη_pos : 0 < η) (hη_inv : η⁻¹ ≤ (N : ℝ) ^ γ)
    (hD : (m : ℝ) * γ - D ≤ -β)
    (hψ_nn : 0 ≤ ψ) (hψ_le : ψ ≤ C_ψ * (N : ℝ) ^ (-β))
    (hprob : (Measure.pi ν).real Ωᶜ ≤ C_prob / (N : ℝ) ^ D)
    (hgood : ∀ x ∈ Ω, |iteratedDeriv m (fun s ↦
      edgeSmoothObs a b η (Function.update x p s)) 0| ≤ C_good * ψ)
    (hdet : ∀ x, |iteratedDeriv m (fun s ↦
      edgeSmoothObs a b η (Function.update x p s)) 0| ≤ C_det * η⁻¹ ^ m) :
    |∫ x, iteratedDeriv m (fun s ↦
        edgeSmoothObs a b η (Function.update x p s)) 0 ∂Measure.pi ν| ≤
      (C_ψ * C_good + C_det * C_prob) * (N : ℝ) ^ (-β) := by
  set P := Measure.pi ν
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hη_inv_nn : 0 ≤ η⁻¹ := inv_nonneg.mpr hη_pos.le
  have hm_meas := (measurable_iteratedDeriv_edgeSmoothObs_line p a b hη_pos m).comp
    (measurable_id.prodMk (measurable_const : Measurable fun _ : UpperTri N → ℝ ↦ (0 : ℝ)))
  have hint : Integrable (fun x ↦ iteratedDeriv m (fun s ↦
      edgeSmoothObs a b η (Function.update x p s)) 0) P :=
    Integrable.of_bound hm_meas.aestronglyMeasurable (C_det * η⁻¹ ^ m)
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hdet x)
  have hnb := norm_integral_le_of_good_event hint hΩ (mul_nonneg hCg hψ_nn)
    (fun x hx ↦ by rw [Real.norm_eq_abs]; exact hgood x hx)
    (fun x ↦ by rw [Real.norm_eq_abs]; exact hdet x)
  rw [Real.norm_eq_abs] at hnb
  have hηm_le : η⁻¹ ^ m ≤ (N : ℝ) ^ ((m : ℝ) * γ) := by
    calc η⁻¹ ^ m ≤ ((N : ℝ) ^ γ) ^ m := pow_le_pow_left₀ hη_inv_nn hη_inv m
      _ = ((N : ℝ) ^ γ) ^ (m : ℝ) := (Real.rpow_natCast _ m).symm
      _ = (N : ℝ) ^ ((m : ℝ) * γ) := by rw [← Real.rpow_mul hNpos.le]; congr 1; ring
  have hbad : η⁻¹ ^ m * P.real Ωᶜ ≤ C_prob * (N : ℝ) ^ (-β) := by
    calc η⁻¹ ^ m * P.real Ωᶜ
        ≤ (N : ℝ) ^ ((m : ℝ) * γ) * (C_prob / (N : ℝ) ^ D) :=
          mul_le_mul hηm_le hprob measureReal_nonneg (by positivity)
      _ = C_prob * ((N : ℝ) ^ ((m : ℝ) * γ) * (N : ℝ) ^ (-D)) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg hNpos.le D]; ring
      _ = C_prob * (N : ℝ) ^ ((m : ℝ) * γ - D) := by
          rw [← Real.rpow_add hNpos, sub_eq_add_neg]
      _ ≤ C_prob * (N : ℝ) ^ (-β) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hNge1 hD) hCp
  have hgood_bd : C_good * ψ ≤ C_ψ * C_good * (N : ℝ) ^ (-β) := by
    calc C_good * ψ ≤ C_good * (C_ψ * (N : ℝ) ^ (-β)) :=
          mul_le_mul_of_nonneg_left hψ_le hCg
      _ = C_ψ * C_good * (N : ℝ) ^ (-β) := by ring
  have hmul_bad := mul_le_mul_of_nonneg_left hbad hCd
  linarith

end InterpolationTools

end PaperLib.Probability
