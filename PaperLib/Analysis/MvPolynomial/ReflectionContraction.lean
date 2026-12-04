module

public import PaperLib.Analysis.MvPolynomial.SchurOrthogonality

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Probability.Distributions.Uniform.Sphere.Circle

/-!
# Reflection Contraction on the Unit Sphere

Building on `PaperLib.Analysis.MvPolynomial.SchurOrthogonality`, we establish the exact
degree-`k` spherical harmonic reflection contraction identity `(d - 2 + k) / (d - 2 + 2k)`, the
direct planar (`d = 2`) exact `1 / 2` reflection contraction via
`TauCeti.Probability.map_circleSphereHomeomorph_haarAddCircle`, and the universal mean-zero `L²`
reflection contraction bound `(d - 1) / d`.

## Main declarations

* `MvPolynomial.integral_sq_norm_reflectionAvg_of_mem_sphericalHarmonicLpSubmodule`,
  `MvPolynomial.integral_sq_norm_reflectionAvg_of_mem_sphericalHarmonicSubmodule`,
  `MvPolynomial.integral_sq_norm_reflectionAvg_le_of_mem_sphericalHarmonicSubmodule`: exact
  degree-`k` reflection contraction identity and `(d - 1) / d` upper bound.
* `MvPolynomial.integral_sq_norm_reflectionAvg_fin_two`: direct planar exact `1 / 2` reflection
  contraction for any mean-zero continuous function on `S¹`.
* `MvPolynomial.integral_sq_norm_reflectionAvgLp_le`,
  `MvPolynomial.integral_sq_norm_reflectionAvg_le`: universal mean-zero `L²` reflection
  contraction bound `((d - 1 : ℝ) / d) * ‖f‖²` for `d ≥ 2`.
* `MvPolynomial.integral_sq_norm_reflectionAvg_witness_fin_two`: nontrivial planar witness showing
  the bound `1 / 2` is attained on `S¹`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set TauCeti TauCeti.Probability
open scoped ENNReal RealInnerProductSpace

namespace MvPolynomial

/-! ### Degree-`k` spherical harmonic reflection contraction -/

section DegreeKContraction

/-- Exact degree-`k` spherical harmonic reflection contraction (`L²` version): for `d ≥ 2`,
`k ≥ 1`, and any `g ∈ sphericalHarmonicLpSubmodule (Fin d) k`,
`∫ u, ‖reflectionAvgLpCLM u.1 g‖² ∂uniformSphereMeasure = ((d - 2 + k) / (d - 2 + 2k)) * ‖g‖²`. -/
theorem integral_sq_norm_reflectionAvg_of_mem_sphericalHarmonicLpSubmodule {d k : ℕ}
    (hd : 2 ≤ d) (hk : 1 ≤ k) {g : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin d)))}
    (hg : g ∈ sphericalHarmonicLpSubmodule (Fin d) k) :
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ‖reflectionAvgLpCLM u.1 g‖ ^ 2
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) =
      (((d - 2 + k : ℕ) : ℝ) / ((d - 2 + 2 * k : ℕ) : ℝ)) * ‖g‖ ^ 2 := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have : NeZero (n + 1) := ⟨Nat.succ_ne_zero n⟩
  let g' : sphericalHarmonicLpSubmodule (Fin (n + 1)) k := ⟨g, hg⟩
  let eLast : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single (Fin.last n) 1
  let b := stdOrthonormalBasis ℝ (sphericalHarmonicReflectionSubmodule (Fin (n + 1)) k eLast)
  have hparseval (ψ : Matrix.orthogonalGroup (Fin (n + 1)) ℝ) :
      ‖reflectionAvgLpCLM (TauCeti.orthogonalGroupLastColumn n ψ).1 g‖ ^ 2 =
        ∑ j, ⟪spherePullbackHarmonicEquiv (orthogonalGroupToLinearIsometryEquiv ψ) k g',
          (b j : sphericalHarmonicLpSubmodule (Fin (n + 1)) k)⟫ ^ 2 := by
    let U := orthogonalGroupToLinearIsometryEquiv ψ
    have hcol : (TauCeti.orthogonalGroupLastColumn n ψ).1 = U eLast :=
      TauCeti.coe_orthogonalGroupLastColumn n ψ
    have hnorm_eq : ‖reflectionAvgLpCLM (U eLast) g‖ ^ 2 =
        ‖reflectionAvgHarmonicCLM (U eLast) k g'‖ ^ 2 := rfl
    calc ‖reflectionAvgLpCLM (TauCeti.orthogonalGroupLastColumn n ψ).1 g‖ ^ 2
        = ‖reflectionAvgLpCLM (U eLast) g‖ ^ 2 :=
            congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) ↦ ‖reflectionAvgLpCLM v g‖ ^ 2) hcol
      _ = ‖reflectionAvgHarmonicCLM (U eLast) k g'‖ ^ 2 := hnorm_eq
      _ = ∑ j, ⟪spherePullbackHarmonicEquiv U k g',
            (b j : sphericalHarmonicLpSubmodule (Fin (n + 1)) k)⟫ ^ 2 :=
          sq_norm_reflectionAvg_eq_sum_orthonormalBasis U eLast k b g'
  obtain ⟨Y, _, hYg⟩ := mem_sphericalHarmonicLpSubmodule_iff.mp hg
  let f_int : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ :=
    fun u ↦ ‖reflectionAvgLpCLM u.1 g‖ ^ 2
  have hcont_u : Continuous f_int := by
    have hfun : f_int = fun u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
        ‖reflectionAvgLpCLM u.1
          (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 1)))) ℝ Y)‖ ^ 2 :=
      funext fun u ↦ by simp [f_int, hYg]
    rw [hfun]
    exact continuous_sq_norm_reflectionAvgLp_toLp Y
  have hmap_int : ∫ u, f_int u ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 1))) =
      ∫ ψ : Matrix.orthogonalGroup (Fin (n + 1)) ℝ,
        f_int (TauCeti.orthogonalGroupLastColumn n ψ) ∂orthogonalGroupProbMeasure (n + 1) := by
    rw [← map_orthogonalGroupLastColumn_orthogonalGroupProbMeasure n,
      integral_map (TauCeti.continuous_orthogonalGroupLastColumn n).measurable.aemeasurable
        hcont_u.aestronglyMeasurable]
  change ∫ u, f_int u ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 1))) = _
  rw [hmap_int]
  simp_rw [f_int, hparseval]
  have hsum := MeasureTheory.integral_finsetSum Finset.univ
    (μ := orthogonalGroupProbMeasure (n + 1))
    (f := fun j (ψ : Matrix.orthogonalGroup (Fin (n + 1)) ℝ) ↦
      ⟪spherePullbackHarmonicEquiv (orthogonalGroupToLinearIsometryEquiv ψ) k g',
        (b j : sphericalHarmonicLpSubmodule (Fin (n + 1)) k)⟫ ^ 2)
    fun j _ ↦ ((continuous_inner_spherePullbackHarmonicEquiv g' (b j).1).pow
      2).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [hsum]
  have hdim_pos : (0 : ℝ) < Module.finrank ℝ (sphericalHarmonicSubmodule (Fin (n + 1)) k) := by
    rw [finrank_sphericalHarmonicSubmodule_eq (σ := Fin (n + 1)) (by simpa using hd) hk]
    have hchoose_pos : 0 < (Fintype.card (Fin (n + 1)) + k - 2).choose
        (Fintype.card (Fin (n + 1)) - 2) := Nat.choose_pos (by simp; omega)
    have h1 : 0 < Fintype.card (Fin (n + 1)) - 2 + 2 * k := by simp; omega
    have h2 : 0 < Fintype.card (Fin (n + 1)) - 2 + k := by simp; omega
    positivity
  have hterm (j) : ∫ ψ : Matrix.orthogonalGroup (Fin (n + 1)) ℝ,
      ⟪spherePullbackHarmonicEquiv (orthogonalGroupToLinearIsometryEquiv ψ) k g',
        (b j : sphericalHarmonicLpSubmodule (Fin (n + 1)) k)⟫ ^ 2
        ∂orthogonalGroupProbMeasure (n + 1) =
      ‖g‖ ^ 2 / (Module.finrank ℝ (sphericalHarmonicSubmodule (Fin (n + 1)) k) : ℝ) := by
    let bj : sphericalHarmonicLpSubmodule (Fin (n + 1)) k := (b j).1
    have hschur := integral_sq_inner_orthogonalGroupProbMeasure k g' bj
    have hbj_norm : ‖bj‖ = 1 := b.orthonormal.1 j
    have hg'_norm : ‖g'‖ = ‖g‖ := rfl
    have hschur' : (Module.finrank ℝ (sphericalHarmonicSubmodule (Fin (n + 1)) k) : ℝ) *
        ∫ ψ : Matrix.orthogonalGroup (Fin (n + 1)) ℝ,
          ⟪spherePullbackHarmonicEquiv (orthogonalGroupToLinearIsometryEquiv ψ) k g', bj⟫ ^ 2
            ∂orthogonalGroupProbMeasure (n + 1) = ‖g‖ ^ 2 := by
      calc (Module.finrank ℝ (sphericalHarmonicSubmodule (Fin (n + 1)) k) : ℝ) *
            ∫ ψ : Matrix.orthogonalGroup (Fin (n + 1)) ℝ,
              ⟪spherePullbackHarmonicEquiv (orthogonalGroupToLinearIsometryEquiv ψ) k g', bj⟫ ^ 2
                ∂orthogonalGroupProbMeasure (n + 1)
          = ‖g'‖ ^ 2 * ‖bj‖ ^ 2 := hschur
        _ = ‖g‖ ^ 2 * 1 ^ 2 := by rw [hg'_norm, hbj_norm]
        _ = ‖g‖ ^ 2 := by ring
    rw [eq_div_iff hdim_pos.ne', mul_comm]
    exact hschur'
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_assoc', ← div_mul_eq_mul_div]
  congr 1
  simpa [Fintype.card_fin] using
    finrank_sphericalHarmonicReflectionSubmodule_div_eq (σ := Fin (n + 1)) (Fin.last n)
      (by simpa using hd) hk

/-- Exact degree-`k` spherical harmonic reflection contraction (continuous version): for `d ≥ 2`,
`k ≥ 1`, and any `g ∈ sphericalHarmonicSubmodule (Fin d) k`,
`∫ u, ‖toLp (reflectionAvg u.1 g)‖² ∂σ_d = ((d - 2 + k) / (d - 2 + 2k)) * ‖toLp g‖²`. -/
theorem integral_sq_norm_reflectionAvg_of_mem_sphericalHarmonicSubmodule {d k : ℕ}
    (hd : 2 ≤ d) (hk : 1 ≤ k) {g : C(sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ)}
    (hg : g ∈ sphericalHarmonicSubmodule (Fin d) k) :
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ‖ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) ℝ
          (reflectionAvg u.1 g)‖ ^ 2 ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) =
      (((d - 2 + k : ℕ) : ℝ) / ((d - 2 + 2 * k : ℕ) : ℝ)) *
        ‖ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) ℝ g‖ ^ 2 := by
  simp_rw [← reflectionAvgLpCLM_toLp]
  exact integral_sq_norm_reflectionAvg_of_mem_sphericalHarmonicLpSubmodule hd hk
    (mem_sphericalHarmonicLpSubmodule_iff.mpr ⟨g, hg, rfl⟩)

/-- Degree-`k` spherical harmonic reflection contraction upper bound: for `d ≥ 2`, `k ≥ 1`, and
any `g ∈ sphericalHarmonicSubmodule (Fin d) k`, the spherical average of
`‖toLp (reflectionAvg u.1 g)‖²` is at most `((d - 1) / d) * ‖toLp g‖²`. -/
theorem integral_sq_norm_reflectionAvg_le_of_mem_sphericalHarmonicSubmodule {d k : ℕ}
    (hd : 2 ≤ d) (hk : 1 ≤ k) {g : C(sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ)}
    (hg : g ∈ sphericalHarmonicSubmodule (Fin d) k) :
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ‖ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) ℝ
          (reflectionAvg u.1 g)‖ ^ 2 ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) ≤
      (((d : ℝ) - 1) / (d : ℝ)) *
        ‖ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) ℝ g‖ ^ 2 := by
  rw [integral_sq_norm_reflectionAvg_of_mem_sphericalHarmonicSubmodule hd hk hg]
  exact mul_le_mul_of_nonneg_right (sphericalHarmonicContractionRatio_le hd hk) (sq_nonneg _)

end DegreeKContraction

/-! ### Direct planar (`d = 2`) exact `1 / 2` reflection contraction -/

section PlanarContraction

local instance factTwoPiPosReflectionContraction : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

private lemma sphereReflectionEquiv_circleSphereHomeomorph (α β : AddCircle (2 * Real.pi)) :
    sphereReflectionEquiv (TauCeti.circleSphereHomeomorph α).1
      (TauCeti.circleSphereHomeomorph β) =
      TauCeti.circleSphereHomeomorph ((2 • α - β) + (Real.pi : AddCircle (2 * Real.pi))) := by
  induction α using QuotientAddGroup.induction_on with | H α =>
  induction β using QuotientAddGroup.induction_on with | H β =>
  have hcast : ((2 • (α : AddCircle (2 * Real.pi)) - (β : AddCircle (2 * Real.pi))) +
      (Real.pi : AddCircle (2 * Real.pi))) =
      ((2 * α - β + Real.pi : ℝ) : AddCircle (2 * Real.pi)) := by
    rw [two_nsmul, ← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_add]
    congr 1; ring
  rw [hcast]
  have hvec : (sphereReflectionEquiv (TauCeti.circleSphereHomeomorph
      (α : AddCircle (2 * Real.pi))).1
      (TauCeti.circleSphereHomeomorph (β : AddCircle (2 * Real.pi))) :
      EuclideanSpace ℝ (Fin 2)) =
      (TauCeti.circleSphereHomeomorph (β : AddCircle (2 * Real.pi)) : EuclideanSpace ℝ (Fin 2)) -
        (2 * Real.cos (β - α)) •
          (TauCeti.circleSphereHomeomorph (α : AddCircle (2 * Real.pi)) :
            EuclideanSpace ℝ (Fin 2)) := by
    rw [coe_sphereReflectionEquiv_apply, Submodule.reflection_orthogonal_apply,
      Submodule.reflection_singleton_apply, norm_eq_of_mem_sphere]
    have hinner : ⟪(TauCeti.circleSphereHomeomorph (α : AddCircle (2 * Real.pi)) :
        EuclideanSpace ℝ (Fin 2)),
        (TauCeti.circleSphereHomeomorph (β : AddCircle (2 * Real.pi)) :
        EuclideanSpace ℝ (Fin 2))⟫ = Real.cos (β - α) := by
      rw [TauCeti.inner_circleSphereHomeomorph, ← AddCircle.coe_sub, Function.Periodic.lift_coe]
    rw [hinner]
    simp only [neg_sub, two_smul, ← add_smul]
    congr 2; push_cast; ring
  ext j
  change (sphereReflectionEquiv (TauCeti.circleSphereHomeomorph (α : AddCircle (2 * Real.pi))).1
    (TauCeti.circleSphereHomeomorph (β : AddCircle (2 * Real.pi))) :
    EuclideanSpace ℝ (Fin 2)) j = _
  rw [hvec]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, TauCeti.circleSphereHomeomorph_coe]
  have hpyth := Real.sin_sq_add_cos_sq α
  fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    rw [Real.cos_add_pi, show 2 * α - β = α - (β - α) by ring, Real.cos_sub, Real.cos_sub,
      Real.cos_sub, Real.sin_sub]
    linear_combination (Real.cos β * (-1)) * hpyth
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [Real.sin_add_pi, show 2 * α - β = α - (β - α) by ring, Real.sin_sub, Real.cos_sub,
      Real.sin_sub]
    linear_combination (Real.sin β * (-1)) * hpyth

private lemma measurePreserving_two_nsmul_haarAddCircle :
    MeasurePreserving (fun α : AddCircle (2 * Real.pi) ↦ 2 • α)
      (AddCircle.haarAddCircle : Measure (AddCircle (2 * Real.pi)))
      (AddCircle.haarAddCircle : Measure (AddCircle (2 * Real.pi))) := by
  let μ0 : Measure (AddCircle (2 * Real.pi)) := AddCircle.haarAddCircle
  let φ : AddCircle (2 * Real.pi) →+ AddCircle (2 * Real.pi) :=
    { toFun := fun α ↦ 2 • α
      map_zero' := by simp
      map_add' := fun a b ↦ by simp [two_nsmul] }
  have hcont : Continuous φ := by
    change Continuous fun α : AddCircle (2 * Real.pi) ↦ 2 • α
    simp_rw [two_nsmul]
    exact continuous_id.add continuous_id
  have hsurj : Function.Surjective φ := fun y ↦ by
    induction y using QuotientAddGroup.induction_on with | H y =>
    refine ⟨((y / 2 : ℝ) : AddCircle (2 * Real.pi)), ?_⟩
    change 2 • ((y / 2 : ℝ) : AddCircle (2 * Real.pi)) = _
    rw [two_nsmul, ← QuotientAddGroup.mk_add]
    congr 1; ring
  have : IsProbabilityMeasure (μ0.map φ) :=
    ⟨by rw [Measure.map_apply hcont.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hinv : (μ0.map φ).IsAddLeftInvariant := ⟨fun b ↦ by
    obtain ⟨a, rfl⟩ := hsurj b
    have hcomm : (φ a + ·) ∘ φ = φ ∘ (a + ·) := funext fun x ↦ (map_add φ a x).symm
    rw [Measure.map_map (measurable_const_add (φ a)) hcont.measurable, hcomm,
      ← Measure.map_map hcont.measurable (measurable_const_add a),
      MeasureTheory.map_add_left_eq_self]⟩
  have : (μ0.map φ).IsAddHaarMeasure :=
    Measure.isAddHaarMeasure_of_isCompact_nonempty_interior _ Set.univ isCompact_univ
      (by simp) (by simp) (by simp)
  exact ⟨hcont.measurable, Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure _ _⟩

/-- Direct planar (`d = 2`) exact `1 / 2` reflection contraction: for any continuous function
`f : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, ℝ)` with mean zero,
`∫ u, ‖toLp (reflectionAvg u.1 f)‖² ∂uniformSphereMeasure = (1 / 2) * ‖toLp f‖²`. -/
theorem integral_sq_norm_reflectionAvg_fin_two
    (f : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, ℝ))
    (hf : ∫ θ, f θ ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) = 0) :
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ‖ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))) ℝ
          (reflectionAvg u.1 f)‖ ^ 2 ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) =
      (1 / 2 : ℝ) *
        ‖ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))) ℝ f‖ ^ 2 := by
  let σ₂ := uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))
  have hexpand (u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
      ‖ContinuousMap.toLp 2 σ₂ ℝ (reflectionAvg u.1 f)‖ ^ 2 =
        (1 / 2 : ℝ) * ‖ContinuousMap.toLp 2 σ₂ ℝ f‖ ^ 2 +
        (1 / 2 : ℝ) * ∫ θ, f θ * f (sphereReflectionEquiv u.1 θ) ∂σ₂ := by
    rw [← reflectionAvgLpCLM_toLp, reflectionAvgLpCLM_apply, norm_smul,
      Real.norm_of_nonneg (by positivity), mul_pow, norm_add_sq_real,
      (spherePullbackLp (ℝ ∙ u.1)ᗮ.reflection).norm_map]
    have hcross : ⟪ContinuousMap.toLp 2 σ₂ ℝ f,
        spherePullbackLp (ℝ ∙ u.1)ᗮ.reflection (ContinuousMap.toLp 2 σ₂ ℝ f)⟫ =
        ∫ θ, f θ * f (sphereReflectionEquiv u.1 θ) ∂σ₂ := by
      rw [spherePullbackLp_toLp, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [f.coeFn_toLp (p := 2) (𝕜 := ℝ) σ₂,
        (spherePullback (ℝ ∙ u.1)ᗮ.reflection f).coeFn_toLp (p := 2) (𝕜 := ℝ) σ₂] with θ h1 h2
      rw [h1, h2, spherePullback_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
        mul_comm]
      have hθ : (ℝ ∙ u.1)ᗮ.reflection.unitSphereEquiv θ = sphereReflectionEquiv u.1 θ := by
        ext; simp
      rw [hθ]
    rw [hcross]; ring
  have hinner_zero (θ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
      ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, f (sphereReflectionEquiv u.1 θ) ∂σ₂ = 0 := by
    obtain ⟨β, rfl⟩ := TauCeti.circleSphereHomeomorph.surjective θ
    dsimp only [σ₂]
    let θ0 : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := TauCeti.circleSphereHomeomorph β
    have hcont_ref : Continuous fun u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        sphereReflectionEquiv u.1 θ0 := by
      rw [continuous_induced_rng]
      have hform : (Subtype.val ∘ fun u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
          sphereReflectionEquiv u.1 θ0) =
          fun u ↦ θ0.1 - (2 * ⟪u.1, θ0.1⟫) • u.1 := funext fun u ↦ by
        change (sphereReflectionEquiv u.1 θ0 : EuclideanSpace ℝ (Fin 2)) = _
        rw [coe_sphereReflectionEquiv_apply, Submodule.reflection_orthogonal_apply,
          Submodule.reflection_singleton_apply, norm_eq_of_mem_sphere u]
        simp only [neg_sub, two_smul, ← add_smul]
        congr 2; push_cast; ring
      rw [hform]
      have hval : Continuous fun u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ u.1 :=
        continuous_subtype_val
      have hsc : Continuous fun u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ 2 * ⟪u.1, θ0.1⟫ :=
        continuous_const.mul (hval.inner continuous_const)
      exact continuous_const.sub (hsc.smul hval)
    have hcont_fref : Continuous fun u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        f (sphereReflectionEquiv u.1 θ0) :=
      f.continuous.comp hcont_ref
    have hmap1 : ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        f (sphereReflectionEquiv u.1 θ0) ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) =
        ∫ α : AddCircle (2 * Real.pi),
          f (sphereReflectionEquiv (TauCeti.circleSphereHomeomorph α).1 θ0)
            ∂AddCircle.haarAddCircle := by
      rw [← TauCeti.Probability.map_circleSphereHomeomorph_haarAddCircle,
        integral_map TauCeti.circleSphereHomeomorph.continuous.measurable.aemeasurable
          hcont_fref.aestronglyMeasurable]
    change ∫ u, f (sphereReflectionEquiv u.1 θ0)
      ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) = 0
    rw [hmap1]
    let g : AddCircle (2 * Real.pi) → ℝ := fun t ↦
      f (TauCeti.circleSphereHomeomorph ((t - β) + (Real.pi : AddCircle (2 * Real.pi))))
    have hg_cont : Continuous g :=
      f.continuous.comp (TauCeti.circleSphereHomeomorph.continuous.comp
        ((continuous_id.sub continuous_const).add continuous_const))
    have hfun : (fun α : AddCircle (2 * Real.pi) ↦
        f (sphereReflectionEquiv (TauCeti.circleSphereHomeomorph α).1 θ0)) =
        fun α ↦ g (2 • α) :=
      funext fun α ↦ congrArg f (sphereReflectionEquiv_circleSphereHomeomorph α β)
    have hmul2 : ∫ α : AddCircle (2 * Real.pi), g (2 • α) ∂AddCircle.haarAddCircle =
        ∫ t : AddCircle (2 * Real.pi), g t ∂AddCircle.haarAddCircle := by
      rw [← integral_map measurePreserving_two_nsmul_haarAddCircle.measurable.aemeasurable
        hg_cont.aestronglyMeasurable, measurePreserving_two_nsmul_haarAddCircle.map_eq]
    rw [hfun, hmul2]
    have hshift1 : ∫ t : AddCircle (2 * Real.pi),
        f (TauCeti.circleSphereHomeomorph ((t - β) + (Real.pi : AddCircle (2 * Real.pi))))
          ∂AddCircle.haarAddCircle =
        ∫ t : AddCircle (2 * Real.pi), f (TauCeti.circleSphereHomeomorph t)
          ∂AddCircle.haarAddCircle := by
      let h0 : AddCircle (2 * Real.pi) → ℝ := fun t ↦ f (TauCeti.circleSphereHomeomorph t)
      have heq : (fun t : AddCircle (2 * Real.pi) ↦
          f (TauCeti.circleSphereHomeomorph ((t - β) + (Real.pi : AddCircle (2 * Real.pi))))) =
          fun t ↦ h0 (((Real.pi : AddCircle (2 * Real.pi)) - β) + t) := by
        funext t; dsimp only [h0]; congr 2; abel
      rw [heq]
      exact MeasureTheory.integral_add_left_eq_self h0 ((Real.pi : AddCircle (2 * Real.pi)) - β)
    rw [show (∫ t, g t ∂AddCircle.haarAddCircle) =
        ∫ t, f (TauCeti.circleSphereHomeomorph t) ∂AddCircle.haarAddCircle from hshift1,
      ← integral_map TauCeti.circleSphereHomeomorph.continuous.measurable.aemeasurable
        f.continuous.aestronglyMeasurable,
      TauCeti.Probability.map_circleSphereHomeomorph_haarAddCircle]
    exact hf
  have hjoint_cont : Continuous fun p : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
      sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ f p.2 * f (sphereReflectionEquiv p.1.1 p.2) :=
    (f.continuous.comp continuous_snd).mul
      (f.continuous.comp continuous_sphereReflectionEquiv_uncurry)
  have hint_prod : Integrable (Function.uncurry fun u θ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
      f θ * f (sphereReflectionEquiv u.1 θ)) (σ₂.prod σ₂) :=
    hjoint_cont.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hint_inner : Integrable (fun u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
      (1 / 2 : ℝ) * ∫ θ, f θ * f (sphereReflectionEquiv u.1 θ) ∂σ₂) σ₂ :=
    hint_prod.integral_prod_left.const_mul (1 / 2 : ℝ)
  have hcross_zero : ∫ u, (∫ θ, f θ * f (sphereReflectionEquiv u.1 θ) ∂σ₂) ∂σ₂ = 0 := by
    rw [integral_integral_swap hint_prod]
    simp_rw [integral_const_mul, hinner_zero, mul_zero, integral_zero]
  change ∫ u, ‖ContinuousMap.toLp 2 σ₂ ℝ (reflectionAvg u.1 f)‖ ^ 2 ∂σ₂ =
    (1 / 2 : ℝ) * ‖ContinuousMap.toLp 2 σ₂ ℝ f‖ ^ 2
  simp_rw [hexpand]
  rw [integral_add (integrable_const _) hint_inner,
    integral_const, probReal_univ, one_smul, integral_const_mul, hcross_zero, mul_zero, add_zero]

end PlanarContraction

/-! ### Universal mean-zero `L²` reflection contraction -/

section UniversalContraction

private lemma aestronglyMeasurable_sq_norm_reflectionAvgLp {d : ℕ} (hd : 1 ≤ d)
    (f : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin d)))) :
    AEStronglyMeasurable (fun u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      ‖reflectionAvgLpCLM u.1 f‖ ^ 2) (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) := by
  have : NeZero d := ⟨by omega⟩
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  let term (k : ℕ) (u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) : ℝ :=
    ‖reflectionAvgLpCLM u.1 ((sphericalHarmonicLpSubmodule (Fin d) k).starProjection f)‖ ^ 2
  have hcont_k (k : ℕ) : Continuous (term k) := by
    obtain ⟨Y, _, hY⟩ := mem_sphericalHarmonicLpSubmodule_iff.mp
      (Submodule.starProjection_apply_mem (sphericalHarmonicLpSubmodule (Fin d) k) f)
    have hfun : term k = fun u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        ‖reflectionAvgLpCLM u.1
          (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) ℝ Y)‖ ^ 2 := by
      funext u; simp [term, hY]
    rw [hfun]
    exact continuous_sq_norm_reflectionAvgLp_toLp Y
  have hcont_sum (N : ℕ) : Continuous fun u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      ∑ k ∈ Finset.range N, term k u := by
    induction N with
    | zero => simpa using continuous_const
    | succ N ih =>
      have heq : (fun u ↦ ∑ k ∈ Finset.range (N + 1), term k u) =
          fun u ↦ (∑ k ∈ Finset.range N, term k u) + term N u :=
        funext fun u ↦ Finset.sum_range_succ (fun k ↦ term k u) N
      rw [heq]
      exact ih.add (hcont_k N)
  refine aestronglyMeasurable_of_tendsto_ae Filter.atTop
    (f := fun N u ↦ ∑ k ∈ Finset.range N, term k u)
    (fun N ↦ (hcont_sum N).aestronglyMeasurable)
    (ae_of_all _ fun u ↦ ?_)
  rw [sq_norm_Lp_reflectionAvg_eq_tsum_sphericalHarmonic u.1 f]
  exact (summable_sq_norm_Lp_reflectionAvg_sphericalHarmonic u.1 f).hasSum.tendsto_sum_nat

/-- Universal mean-zero `L²` reflection contraction: for `d ≥ 2` and any mean-zero
`f : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin d)))`,
`∫ u, ‖reflectionAvgLpCLM u.1 f‖² ∂uniformSphereMeasure ≤ ((d - 1) / d) * ‖f‖²`. -/
theorem integral_sq_norm_reflectionAvgLp_le {d : ℕ} (hd : 2 ≤ d)
    (f : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))))
    (hf : ∫ θ, f θ ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) = 0) :
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ‖reflectionAvgLpCLM u.1 f‖ ^ 2
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) ≤
      (((d : ℝ) - 1) / (d : ℝ)) * ‖f‖ ^ 2 := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  let σd := uniformSphereMeasure (EuclideanSpace ℝ (Fin d))
  let F : ℕ → sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ := fun k u ↦
    ‖reflectionAvgLpCLM u.1 ((sphericalHarmonicLpSubmodule (Fin d) k).starProjection f)‖ ^ 2
  have hF_int (k : ℕ) : Integrable (F k) σd := by
    refine Integrable.of_bound
      (aestronglyMeasurable_sq_norm_reflectionAvgLp (by omega) _)
      (‖(sphericalHarmonicLpSubmodule (Fin d) k).starProjection f‖ ^ 2)
      (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_reflectionAvgLpCLM_le u.1 _) 2
  have hF_le (k : ℕ) : ∫ u, ‖F k u‖ ∂σd ≤
      ‖(sphericalHarmonicLpSubmodule (Fin d) k).starProjection f‖ ^ 2 := by
    have hpt (u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
        ‖F k u‖ ≤ ‖(sphericalHarmonicLpSubmodule (Fin d) k).starProjection f‖ ^ 2 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_reflectionAvgLpCLM_le u.1 _) 2
    calc ∫ u, ‖F k u‖ ∂σd
        ≤ ∫ _u, ‖(sphericalHarmonicLpSubmodule (Fin d) k).starProjection f‖ ^ 2 ∂σd :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const _)
            (ae_of_all _ hpt)
      _ = ‖(sphericalHarmonicLpSubmodule (Fin d) k).starProjection f‖ ^ 2 := by
          rw [integral_const, probReal_univ, one_smul]
  have hF_sum : Summable fun k ↦ ∫ u, ‖F k u‖ ∂σd :=
    (hasSum_sq_norm_starProjection_sphericalHarmonic f).summable.of_nonneg_of_le
      (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _) hF_le
  have hswap : ∫ u, ‖reflectionAvgLpCLM u.1 f‖ ^ 2 ∂σd = ∑' k : ℕ, ∫ u, F k u ∂σd := by
    simp_rw [sq_norm_Lp_reflectionAvg_eq_tsum_sphericalHarmonic _ f]
    exact (integral_tsum_of_summable_integral_norm hF_int hF_sum).symm
  rw [hswap]
  have hterm_le (k : ℕ) : ∫ u, F k u ∂σd ≤
      (((d : ℝ) - 1) / (d : ℝ)) *
        ‖(sphericalHarmonicLpSubmodule (Fin d) k).starProjection f‖ ^ 2 := by
    cases k with
    | zero =>
      simp only [F, starProjection_sphericalHarmonic_zero_eq_zero hf, map_zero, norm_zero,
        zero_pow (by norm_num : 2 ≠ 0), integral_zero, mul_zero, le_rfl]
    | succ k' =>
      dsimp only [F]
      rw [integral_sq_norm_reflectionAvg_of_mem_sphericalHarmonicLpSubmodule hd (Nat.succ_pos k')
        (Submodule.starProjection_apply_mem _ _)]
      exact mul_le_mul_of_nonneg_right (sphericalHarmonicContractionRatio_le hd (Nat.succ_pos k'))
        (sq_nonneg _)
  have hsum_F : Summable fun k : ℕ ↦ ∫ u, F k u ∂σd :=
    hF_sum.of_nonneg_of_le (fun k ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (fun k ↦ integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) (hF_int k).norm
        (ae_of_all _ fun u ↦ le_abs_self _))
  have hsum_rhs : Summable fun k : ℕ ↦ (((d : ℝ) - 1) / (d : ℝ)) *
      ‖(sphericalHarmonicLpSubmodule (Fin d) k).starProjection f‖ ^ 2 :=
    (hasSum_sq_norm_starProjection_sphericalHarmonic f).summable.mul_left _
  calc ∑' k : ℕ, ∫ u, F k u ∂σd
      ≤ ∑' k : ℕ, (((d : ℝ) - 1) / (d : ℝ)) *
          ‖(sphericalHarmonicLpSubmodule (Fin d) k).starProjection f‖ ^ 2 :=
        hsum_F.tsum_le_tsum hterm_le hsum_rhs
    _ = (((d : ℝ) - 1) / (d : ℝ)) *
          ∑' k : ℕ, ‖(sphericalHarmonicLpSubmodule (Fin d) k).starProjection f‖ ^ 2 := tsum_mul_left
    _ = (((d : ℝ) - 1) / (d : ℝ)) * ‖f‖ ^ 2 := by
        rw [(hasSum_sq_norm_starProjection_sphericalHarmonic f).tsum_eq]

/-- Universal mean-zero reflection contraction for continuous functions: for `d ≥ 2` and any
mean-zero `f : C(sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ)`,
`∫ u, ‖toLp (reflectionAvg u.1 f)‖² ∂uniformSphereMeasure ≤ ((d - 1) / d) * ‖toLp f‖²`. -/
theorem integral_sq_norm_reflectionAvg_le {d : ℕ} (hd : 2 ≤ d)
    (f : C(sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ))
    (hf : ∫ θ, f θ ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) = 0) :
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ‖ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) ℝ
          (reflectionAvg u.1 f)‖ ^ 2 ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) ≤
      (((d : ℝ) - 1) / (d : ℝ)) *
        ‖ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) ℝ f‖ ^ 2 := by
  simp_rw [← reflectionAvgLpCLM_toLp]
  refine integral_sq_norm_reflectionAvgLp_le hd _ ?_
  rw [integral_congr_ae (f.coeFn_toLp (p := 2) (𝕜 := ℝ) _)]
  exact hf

/-- Sharpness witness for universal mean-zero reflection contraction in `d = 2`:
`sphereEval (X 0)` is nonzero, has mean zero, and achieves equality `= (1 / 2) * ‖toLp f‖²`. -/
theorem integral_sq_norm_reflectionAvg_witness_fin_two :
    let f : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, ℝ) :=
      sphereEval (X 0 : MvPolynomial (Fin 2) ℝ)
    (∫ θ, f θ ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) = 0) ∧
    (0 < ‖ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))) ℝ f‖ ^ 2) ∧
    (∫ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ‖ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))) ℝ
          (reflectionAvg u.1 f)‖ ^ 2 ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) =
      (1 / 2 : ℝ) *
        ‖ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))) ℝ f‖ ^ 2) := by
  intro f
  have hf_mean : ∫ θ, f θ ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) = 0 := by
    have h0 := integral_sphereEval_mul_uniformSphereMeasure_eq_zero_of_ne
      (mem_harmonicSubmodule_iff.mpr ⟨isHomogeneous_X ℝ 0, laplacian_X 0⟩)
      (mem_harmonicSubmodule_iff.mpr
        ⟨isHomogeneous_one (Fin 2) ℝ, by simpa using laplacian_C (σ := Fin 2) (1 : ℝ)⟩)
      (by norm_num : (1 : ℕ) ≠ 0)
    simpa [f] using h0
  have hf_ne : f ≠ 0 := fun h ↦ by
    have hev := congrArg (fun g : C(_, ℝ) ↦ g ⟨EuclideanSpace.single 0 1, by simp⟩) h
    simp [f] at hev
  have hnorm_pos :
      0 < ‖ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))) ℝ f‖ ^ 2 := by
    refine sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ hf_ne ?_)
    exact ContinuousMap.toLp_injective (p := 2) (𝕜 := ℝ)
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))) (by simpa using h0)
  exact ⟨hf_mean, hnorm_pos, integral_sq_norm_reflectionAvg_fin_two f hf_mean⟩

end UniversalContraction

end MvPolynomial
