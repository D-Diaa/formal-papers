module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Tactic
public import PaperLib.Analysis.HarmonicAnalysis.SphericalLebesgue.BesselDirichlet
public import PaperLib.Analysis.HarmonicAnalysis.SphericalLebesgue.BesselDirichletCore1
public import PaperLib.Analysis.HarmonicAnalysis.SphericalLebesgue.BesselDirichletCore2
public import PaperLib.Analysis.HarmonicAnalysis.SphericalLebesgue.LatticePointL1
public import PaperLib.Analysis.HarmonicAnalysis.SphericalLebesgue.LatticePointL1Core1
public import PaperLib.Analysis.HarmonicAnalysis.SphericalLebesgue.LatticePointL1Core2

@[expose] public section

/-!
# Sharp Two-Sided Babenko Bounds for Spherical Lebesgue Constants on Compact Abelian Groups

This module formalizes Babenko's sharp two-sided asymptotic bounds
`c_d R^{(d-1)/2} ≤ L_R(𝕋^d) ≤ C_d R^{(d-1)/2}` for the spherical Lebesgue constants of
multiple Fourier series on the `d`-dimensional torus `𝕋^d` (`d ≥ 2`), identifies `L_R(𝕋^d)`
with the operator norm of the spherical partial sum operator on `C(𝕋^d, ℂ)`, and transfers
the sharp two-sided bounds to finite-dimensional compact abelian groups isomorphic to
`𝕋^d × F` (with `F` finite discrete) and in particular to `d`-dimensional polytori.
-/

namespace PaperLib.Analysis.HarmonicAnalysis.SphericalLebesgue.BabenkoBounds

open scoped BigOperators ENNReal
open MeasureTheory Filter Topology
open PaperLib.Analysis.HarmonicAnalysis.SphericalLebesgue.BesselDirichlet
open PaperLib.Analysis.HarmonicAnalysis.SphericalLebesgue.LatticePointL1

/-! ### Section 1: Toroidal Model and Haar Probability Measure -/

/-- The `d`-dimensional unit additive torus `𝕋^d = (ℝ / ℤ)^d`. -/
abbrev Torus (d : ℕ) : Type := UnitAddTorus (Fin d)

/-- The canonical normalized Haar probability measure on `𝕋^d`. -/
noncomputable def torusMeasure (d : ℕ) : Measure (Torus d) :=
  Measure.pi fun _ : Fin d => AddCircle.haarAddCircle

instance torusMeasure_isProbabilityMeasure (d : ℕ) :
    IsProbabilityMeasure (torusMeasure d) := by
  unfold torusMeasure
  infer_instance

instance torusMeasure_isAddHaarMeasure (d : ℕ) :
    (torusMeasure d).IsAddHaarMeasure := by
  unfold torusMeasure
  infer_instance

/-- The canonical quotient homomorphism `ℝ^d →+ 𝕋^d`. -/
def torusProj (d : ℕ) : EuclideanSpace ℝ (Fin d) →+ Torus d where
  toFun x i := (x i : AddCircle (1 : ℝ))
  map_zero' := by
    ext i
    simp
  map_add' x y := by
    ext i
    simp [QuotientAddGroup.mk_add]

lemma continuous_torusProj (d : ℕ) : Continuous (torusProj d) := by
  exact continuous_pi fun i =>
    QuotientAddGroup.continuous_mk.comp (EuclideanSpace.proj i).continuous

/-- The quotient projection from the unit cube `[-1/2, 1/2]^d` to `𝕋^d` is measure-preserving. -/
lemma measurePreserving_torusProj (d : ℕ) :
    MeasurePreserving (torusProj d) (volume.restrict (unitCube d)) (torusMeasure d) := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let e : EuclideanSpace ℝ (Fin d) ≃ᵐ (Fin d → ℝ) := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have he : MeasurePreserving e volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  let s : Set (Fin d → ℝ) := Set.univ.pi fun _ : Fin d => Set.Icc (-1 / 2 : ℝ) (1 / 2)
  have hcube : unitCube d = e ⁻¹' s := by
    ext x
    simp [unitCube, s, e, Pi.le_def, forall_and]
  have h1 : MeasurePreserving e (volume.restrict (unitCube d)) (volume.restrict s) := by
    rw [hcube]
    exact he.restrict_preimage_emb e.measurableEmbedding s
  have h2 : (volume : Measure (Fin d → ℝ)).restrict s =
      Measure.pi fun _ : Fin d => volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2)) := by
    change (Measure.pi fun _ : Fin d => (volume : Measure ℝ)).restrict s = _
    rw [Measure.restrict_pi_pi]
    congr 1
    funext _
    exact Measure.restrict_congr_set MeasureTheory.Ioc_ae_eq_Icc.symm
  rw [h2] at h1
  have hmk : MeasurePreserving (fun x : ℝ => (x : AddCircle (1 : ℝ)))
      (volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))) AddCircle.haarAddCircle := by
    have h := AddCircle.measurePreserving_mk (1 : ℝ) (-1 / 2 : ℝ)
    have hadd : (-1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
    rw [hadd, AddCircle.volume_eq_smul_haarAddCircle] at h
    simpa using h
  have hpi : MeasurePreserving (fun (f : Fin d → ℝ) (i : Fin d) => (f i : AddCircle (1 : ℝ)))
      (Measure.pi fun _ : Fin d => volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2)))
      (torusMeasure d) := by
    refine ⟨measurable_pi_iff.2 fun i => hmk.measurable.comp (measurable_pi_apply i), ?_⟩
    rw [Measure.pi_map_pi (fun _ => hmk.measurable.aemeasurable)]
    simp only [torusMeasure, hmk.map_eq]
  exact hpi.comp h1

/-- Integrating a continuous function on `𝕋^d` against Haar measure equals integrating its
pullback over the fundamental unit cube in `ℝ^d`. -/
lemma integral_torusMeasure_eq_unitCube (d : ℕ) (f : C(Torus d, ℝ)) :
    ∫ t, f t ∂(torusMeasure d) = ∫ x in unitCube d, f (torusProj d x) := by
  rw [← (measurePreserving_torusProj d).map_eq,
    integral_map (continuous_torusProj d).measurable.aemeasurable
      f.continuous.aestronglyMeasurable]

/-! ### Section 2: Toroidal Spherical Dirichlet Kernel and Lebesgue Constant -/

/-- The Fourier character `e_k(t) = ∏_i exp(2πi k_i t_i)` on `𝕋^d`. -/
noncomputable def torusChar (d : ℕ) (k : Fin d → ℤ) : C(Torus d, ℂ) :=
  ∏ i : Fin d, (fourier (T := (1 : ℝ)) (k i)).comp (ContinuousMap.eval i)

lemma torusChar_comp_torusProj (d : ℕ) (k : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    torusChar d k (torusProj d x) = (Real.fourierChar (inner ℝ (latticePoint k) x) : ℂ) := by
  have h1 : torusChar d k (torusProj d x) =
      ∏ i : Fin d, Complex.exp (2 * Real.pi * Complex.I * (k i : ℂ) * (x i : ℂ)) := by
    simp [torusChar, torusProj]
  rw [h1, ← Complex.exp_sum, Real.fourierChar_apply]
  congr 1
  have h2 : inner ℝ (latticePoint k) x = ∑ i : Fin d, x i * (k i : ℝ) := by
    simp [PiLp.inner_apply, latticePoint]
  rw [h2]
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- The spherical Dirichlet kernel of radius `R` on `𝕋^d`. -/
noncomputable def torusDirichletKernel (d : ℕ) (R : ℝ) : C(Torus d, ℂ) :=
  ∑ k ∈ latticeBall d R, torusChar d k

lemma torusDirichletKernel_comp_torusProj (d : ℕ) (R : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    torusDirichletKernel d R (torusProj d x) = sphericalDirichletKernel d R x := by
  simp [torusDirichletKernel, sphericalDirichletKernel, torusChar_comp_torusProj]

lemma torusDirichletKernel_im_eq_zero (d : ℕ) (R : ℝ) (t : Torus d) :
    (torusDirichletKernel d R t).im = 0 := by
  have hsurj : ∀ i : Fin d, ∃ r : ℝ, (r : AddCircle (1 : ℝ)) = t i := fun i =>
    Quotient.exists_rep (t i)
  choose r hr using hsurj
  let x : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 r
  have hx : torusProj d x = t := by
    ext i
    exact hr i
  rw [← hx, torusDirichletKernel_comp_torusProj]
  exact sphericalDirichletKernel_im_eq_zero d R x

lemma torusDirichletKernel_neg (d : ℕ) (R : ℝ) (t : Torus d) :
    torusDirichletKernel d R (-t) = torusDirichletKernel d R t := by
  have hx : ∃ x : EuclideanSpace ℝ (Fin d), torusProj d x = t :=
    ⟨WithLp.toLp 2 fun i => Quotient.out (t i), by
      ext i
      exact Quotient.out_eq (t i)⟩
  obtain ⟨x, rfl⟩ := hx
  rw [← map_neg, torusDirichletKernel_comp_torusProj, torusDirichletKernel_comp_torusProj,
    sphericalDirichletKernel_neg]

/-- The spherical Lebesgue constant `L_R(𝕋^d)` defined as the `L¹(𝕋^d)` norm of the
toroidal spherical Dirichlet kernel. -/
noncomputable def torusLebesgueConstant (d : ℕ) (R : ℝ) : ℝ :=
  ∫ t, ‖torusDirichletKernel d R t‖ ∂(torusMeasure d)

lemma torusLebesgueConstant_nonneg (d : ℕ) (R : ℝ) :
    0 ≤ torusLebesgueConstant d R :=
  integral_nonneg fun _ => norm_nonneg _

/-- The toroidal spherical Lebesgue constant coincides with the Euclidean cube integral
`sphericalLebesgueConstant d R`. -/
lemma torusLebesgueConstant_eq_sphericalLebesgueConstant (d : ℕ) (R : ℝ) :
    torusLebesgueConstant d R = sphericalLebesgueConstant d R := by
  let f : C(Torus d, ℝ) :=
    ⟨fun t => ‖torusDirichletKernel d R t‖, (torusDirichletKernel d R).continuous.norm⟩
  have h := integral_torusMeasure_eq_unitCube d f
  simpa [torusLebesgueConstant, sphericalLebesgueConstant, f,
    torusDirichletKernel_comp_torusProj] using h

/-! ### Section 3: Spherical Partial Sum Operator on `C(𝕋^d, ℂ)` and Babenko's Bounds -/

/-- Pointwise convolution formula for the spherical partial sum of `f ∈ C(𝕋^d, ℂ)`. -/
noncomputable def sphericalPartialSumFun (d : ℕ) (R : ℝ) (f : C(Torus d, ℂ)) (t : Torus d) : ℂ :=
  ∫ s, torusDirichletKernel d R (t - s) * f s ∂(torusMeasure d)

lemma continuous_sphericalPartialSumFun (d : ℕ) (R : ℝ) (f : C(Torus d, ℂ)) :
    Continuous (sphericalPartialSumFun d R f) := by
  refine continuous_of_dominated
    (bound := fun _ => ‖torusDirichletKernel d R‖ * ‖f‖) ?_ ?_ (integrable_const _) ?_
  · intro t
    exact (((torusDirichletKernel d R).continuous.comp
      (continuous_const.sub continuous_id)).mul f.continuous).aestronglyMeasurable
  · intro t
    refine Filter.Eventually.of_forall fun s => ?_
    rw [norm_mul]
    exact mul_le_mul (ContinuousMap.norm_coe_le_norm _ _)
      (ContinuousMap.norm_coe_le_norm _ _) (norm_nonneg _) (norm_nonneg _)
  · refine Filter.Eventually.of_forall fun s => ?_
    exact ((torusDirichletKernel d R).continuous.comp
      (continuous_id.sub continuous_const)).mul continuous_const

lemma norm_sphericalPartialSumFun_le (d : ℕ) (R : ℝ) (f : C(Torus d, ℂ)) (t : Torus d) :
    ‖sphericalPartialSumFun d R f t‖ ≤ torusLebesgueConstant d R * ‖f‖ := by
  unfold sphericalPartialSumFun torusLebesgueConstant
  calc
    ‖∫ s, torusDirichletKernel d R (t - s) * f s ∂(torusMeasure d)‖
      ≤ ∫ s, ‖torusDirichletKernel d R (t - s) * f s‖ ∂(torusMeasure d) :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ s, ‖torusDirichletKernel d R (t - s)‖ * ‖f‖ ∂(torusMeasure d) := by
        refine integral_mono ?_ ?_ fun s => ?_
        · exact Continuous.integrable_of_hasCompactSupport (by fun_prop)
            (HasCompactSupport.of_compactSpace _)
        · exact Continuous.integrable_of_hasCompactSupport (by fun_prop)
            (HasCompactSupport.of_compactSpace _)
        · rw [norm_mul]
          gcongr
          exact ContinuousMap.norm_coe_le_norm f s
    _ = (∫ s, ‖torusDirichletKernel d R (t - s)‖ ∂(torusMeasure d)) * ‖f‖ :=
        integral_mul_const _ _
    _ = (∫ s, ‖torusDirichletKernel d R s‖ ∂(torusMeasure d)) * ‖f‖ := by
        have h_eq : ∀ s, ‖torusDirichletKernel d R (t - s)‖ =
            ‖torusDirichletKernel d R (-t + s)‖ := fun s => by
          have h : -(t - s) = -t + s := by abel
          rw [← torusDirichletKernel_neg d R (t - s), h]
        simp_rw [h_eq]
        rw [integral_add_left_eq_self (fun s => ‖torusDirichletKernel d R s‖) (-t)]

lemma sphericalPartialSumFun_add (d : ℕ) (R : ℝ) (f g : C(Torus d, ℂ)) (t : Torus d) :
    sphericalPartialSumFun d R (f + g) t =
      sphericalPartialSumFun d R f t + sphericalPartialSumFun d R g t := by
  unfold sphericalPartialSumFun
  simp_rw [ContinuousMap.add_apply, mul_add]
  refine integral_add ?_ ?_
  · exact (((torusDirichletKernel d R).continuous.comp (continuous_const.sub continuous_id)).mul
      f.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · exact (((torusDirichletKernel d R).continuous.comp (continuous_const.sub continuous_id)).mul
      g.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma sphericalPartialSumFun_smul (d : ℕ) (R : ℝ) (c : ℂ) (f : C(Torus d, ℂ)) (t : Torus d) :
    sphericalPartialSumFun d R (c • f) t = c * sphericalPartialSumFun d R f t := by
  unfold sphericalPartialSumFun
  have h : (fun s => torusDirichletKernel d R (t - s) * (c • f) s) =
      (fun s => c * (torusDirichletKernel d R (t - s) * f s)) := by
    ext s
    simp only [ContinuousMap.smul_apply, smul_eq_mul]
    ring
  rw [h, integral_const_mul]

/-- The spherical partial sum operator `S_R : C(𝕋^d, ℂ) →L[ℂ] C(𝕋^d, ℂ)`. -/
noncomputable def sphericalPartialSum (d : ℕ) (R : ℝ) : C(Torus d, ℂ) →L[ℂ] C(Torus d, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨sphericalPartialSumFun d R f, continuous_sphericalPartialSumFun d R f⟩
      map_add' := fun f g => by
        ext t
        exact sphericalPartialSumFun_add d R f g t
      map_smul' := fun c f => by
        ext t
        exact sphericalPartialSumFun_smul d R c f t }
    (torusLebesgueConstant d R)
    (fun f => by
      rw [ContinuousMap.norm_le _ (mul_nonneg (torusLebesgueConstant_nonneg d R) (norm_nonneg f))]
      intro t
      exact norm_sphericalPartialSumFun_le d R f t)

/-- The convolution operator `sphericalPartialSum d R` agrees with the spherical Fourier
partial sum `∑_{‖k‖ ≤ R} f̂(k) e_k`. -/
lemma sphericalPartialSum_eq_fourierSum (d : ℕ) (R : ℝ) (f : C(Torus d, ℂ)) (t : Torus d) :
    sphericalPartialSum d R f t =
      ∑ k ∈ latticeBall d R,
        (∫ s, star (torusChar d k s) * f s ∂(torusMeasure d)) * torusChar d k t := by
  change sphericalPartialSumFun d R f t = _
  unfold sphericalPartialSumFun
  simp only [torusDirichletKernel, ContinuousMap.coe_sum, Finset.sum_apply, Finset.sum_mul]
  have hint : ∀ k : Fin d → ℤ,
      Integrable (fun s => torusChar d k (t - s) * f s) (torusMeasure d) := fun k =>
    (((torusChar d k).continuous.comp (continuous_const.sub continuous_id)).mul
      f.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_sum : ∀ (S : Finset (Fin d → ℤ)),
      Integrable (fun s => ∑ k ∈ S, torusChar d k (t - s) * f s) (torusMeasure d) := by
    intro S
    induction S using Finset.cons_induction with
    | empty => simp
    | cons a S ha ih =>
      simp only [Finset.sum_cons]
      exact (hint a).add ih
  have hsum : ∀ (S : Finset (Fin d → ℤ)),
      ∫ s, (∑ k ∈ S, torusChar d k (t - s) * f s) ∂(torusMeasure d) =
        ∑ k ∈ S, ∫ s, torusChar d k (t - s) * f s ∂(torusMeasure d) := by
    intro S
    induction S using Finset.cons_induction with
    | empty => simp
    | cons a S ha ih =>
      simp only [Finset.sum_cons]
      rw [integral_add (hint a) (hint_sum S), ih]
  rw [hsum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hchar : ∀ s : Torus d,
      torusChar d k (t - s) = star (torusChar d k s) * torusChar d k t := by
    intro s
    simp only [torusChar, ContinuousMap.coe_prod, Finset.prod_apply, ContinuousMap.comp_apply,
      ContinuousMap.eval_apply, star_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    change fourier (T := (1 : ℝ)) (k i) (t i - s i) =
      star (fourier (T := (1 : ℝ)) (k i) (s i)) * fourier (T := (1 : ℝ)) (k i) (t i)
    generalize t i = a
    generalize s i = b
    induction a using QuotientAddGroup.induction_on with
    | H x =>
      induction b using QuotientAddGroup.induction_on with
      | H y =>
        rw [← QuotientAddGroup.mk_sub, fourier_coe_apply, fourier_coe_apply, fourier_coe_apply,
          Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
        congr 1
        simp [map_ofNat]
        ring
  simp_rw [hchar, mul_right_comm _ (torusChar d k t) (f _)]
  rw [integral_mul_const]

/-- Sharp lower bound `L_R(𝕋^d) ≤ ‖S_R‖` via smooth sign approximation of the Dirichlet kernel. -/
lemma torusLebesgueConstant_le_opNorm_sphericalPartialSum (d : ℕ) (R : ℝ) :
    torusLebesgueConstant d R ≤ ‖sphericalPartialSum d R‖ := by
  apply le_of_forall_pos_le_add
  intro ε hε
  have hcont_re : Continuous (fun s => (torusDirichletKernel d R s).re) :=
    Complex.continuous_re.comp (torusDirichletKernel d R).continuous
  have hden_pos : ∀ s, 0 < Real.sqrt ((torusDirichletKernel d R s).re ^ 2 + ε ^ 2) := fun s =>
    Real.sqrt_pos.mpr (by positivity)
  let g : Torus d → ℝ := fun s =>
    (torusDirichletKernel d R s).re / Real.sqrt ((torusDirichletKernel d R s).re ^ 2 + ε ^ 2)
  have hcont_g : Continuous g :=
    hcont_re.div (Real.continuous_sqrt.comp ((hcont_re.pow 2).add continuous_const))
      (fun s => (hden_pos s).ne')
  let f : C(Torus d, ℂ) := ⟨fun s => (g s : ℂ), Complex.continuous_ofReal.comp hcont_g⟩
  have hf_norm : ‖f‖ ≤ 1 := by
    rw [ContinuousMap.norm_le _ zero_le_one]
    intro s
    simp only [f, ContinuousMap.coe_mk, Complex.norm_real, Real.norm_eq_abs, g]
    rw [abs_div, abs_of_pos (hden_pos s), div_le_one (hden_pos s)]
    calc |(torusDirichletKernel d R s).re|
        = Real.sqrt ((torusDirichletKernel d R s).re ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt ((torusDirichletKernel d R s).re ^ 2 + ε ^ 2) :=
          Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
  have hD_eq : ∀ s, torusDirichletKernel d R s = ((torusDirichletKernel d R s).re : ℂ)
      := fun s => by
    apply Complex.ext
    · simp
    · simp [torusDirichletKernel_im_eq_zero d R s]
  let h : Torus d → ℝ := fun s =>
    (torusDirichletKernel d R s).re ^ 2 / Real.sqrt ((torusDirichletKernel d R s).re ^ 2 + ε ^ 2)
  have h_int_h : Integrable h (torusMeasure d) :=
    ((hcont_re.pow 2).div (Real.continuous_sqrt.comp ((hcont_re.pow 2).add continuous_const))
      (fun s => (hden_pos s).ne')).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hval : sphericalPartialSum d R f 0 = ((∫ s, h s ∂(torusMeasure d) : ℝ) : ℂ) := by
    change ∫ s, torusDirichletKernel d R (0 - s) * f s ∂(torusMeasure d) = _
    have h_eq : (fun s => torusDirichletKernel d R (0 - s) * f s) = fun s => (h s : ℂ) := by
      funext s
      rw [zero_sub, torusDirichletKernel_neg, hD_eq s]
      simp only [f, ContinuousMap.coe_mk, g, h]
      push_cast
      ring
    rw [h_eq]
    simpa using Complex.ofRealCLM.integral_comp_comm h_int_h
  have h_int_nonneg : 0 ≤ ∫ s, h s ∂(torusMeasure d) :=
    integral_nonneg fun s => div_nonneg (sq_nonneg _) (hden_pos s).le
  have h_le_op : ∫ s, h s ∂(torusMeasure d) ≤ ‖sphericalPartialSum d R‖ := by
    calc ∫ s, h s ∂(torusMeasure d)
        = ‖((∫ s, h s ∂(torusMeasure d) : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h_int_nonneg]
      _ = ‖sphericalPartialSum d R f 0‖ := by rw [hval]
      _ ≤ ‖sphericalPartialSum d R f‖ := ContinuousMap.norm_coe_le_norm _ 0
      _ ≤ ‖sphericalPartialSum d R‖ * ‖f‖ := (sphericalPartialSum d R).le_opNorm f
      _ ≤ ‖sphericalPartialSum d R‖ * 1 := mul_le_mul_of_nonneg_left hf_norm (norm_nonneg _)
      _ = ‖sphericalPartialSum d R‖ := mul_one _
  have h_ptwise : ∀ s, ‖torusDirichletKernel d R s‖ - ε ≤ h s := by
    intro s
    set r := (torusDirichletKernel d R s).re
    have hnorm_eq : ‖torusDirichletKernel d R s‖ = |r| := by
      conv_lhs => rw [hD_eq s]
      simp [r]
    rw [hnorm_eq]
    change |r| - ε ≤ r ^ 2 / Real.sqrt (r ^ 2 + ε ^ 2)
    by_cases hle : |r| ≤ ε
    · exact le_trans (sub_nonpos.mpr hle) (div_nonneg (sq_nonneg r) (hden_pos s).le)
    · push Not at hle
      rw [le_div_iff₀ (hden_pos s)]
      have hsqrt_le : Real.sqrt (r ^ 2 + ε ^ 2) ≤ |r| + ε := by
        rw [Real.sqrt_le_iff]
        refine ⟨by positivity, ?_⟩
        nlinarith [sq_abs r, abs_nonneg r]
      calc (|r| - ε) * Real.sqrt (r ^ 2 + ε ^ 2)
          ≤ (|r| - ε) * (|r| + ε) :=
            mul_le_mul_of_nonneg_left hsqrt_le (sub_nonneg.mpr hle.le)
        _ = |r| ^ 2 - ε ^ 2 := by ring
        _ = r ^ 2 - ε ^ 2 := by rw [sq_abs]
        _ ≤ r ^ 2 := by linarith [sq_nonneg ε]
  have h_int_norm : Integrable (fun s => ‖torusDirichletKernel d R s‖) (torusMeasure d) :=
    (torusDirichletKernel d R).continuous.norm.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h_int_le :
      ∫ s, (‖torusDirichletKernel d R s‖ - ε) ∂(torusMeasure d) ≤
        ∫ s, h s ∂(torusMeasure d) :=
    integral_mono (h_int_norm.sub (integrable_const ε)) h_int_h h_ptwise
  rw [integral_sub h_int_norm (integrable_const ε), integral_const] at h_int_le
  simp only [probReal_univ, one_smul] at h_int_le
  unfold torusLebesgueConstant
  linarith

/-- The operator norm of the spherical partial sum operator `S_R` on `C(𝕋^d, ℂ)` equals the
spherical Lebesgue constant `L_R(𝕋^d)`. -/
theorem opNorm_sphericalPartialSum (d : ℕ) (R : ℝ) :
    ‖sphericalPartialSum d R‖ = sphericalLebesgueConstant d R := by
  rw [← torusLebesgueConstant_eq_sphericalLebesgueConstant]
  refine le_antisymm ?_ (torusLebesgueConstant_le_opNorm_sphericalPartialSum d R)
  exact LinearMap.mkContinuous_norm_le _ (torusLebesgueConstant_nonneg d R) _

/-- Babenko's sharp two-sided asymptotic bounds for the operator norm of the spherical
partial sum operator on `C(𝕋^d, ℂ)` for all dimensions `d ≥ 2`. -/
theorem babenko_bounds_torus (d : ℕ) (hd : 2 ≤ d) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ R : ℝ, 1 ≤ R →
      c * R ^ (((d : ℝ) - 1) / 2) ≤ ‖sphericalPartialSum d R‖ ∧
      ‖sphericalPartialSum d R‖ ≤ C * R ^ (((d : ℝ) - 1) / 2) := by
  simpa only [opNorm_sphericalPartialSum] using sphericalLebesgueConstant_asymp d hd

/-- The operator norms of the spherical partial sum operators on `C(𝕋^d, ℂ)` (`d ≥ 2`)
diverge to `+∞` as `R → ∞`. -/
theorem tendsto_opNorm_sphericalPartialSum_atTop (d : ℕ) (hd : 2 ≤ d) :
    Tendsto (fun R => ‖sphericalPartialSum d R‖) atTop atTop := by
  simpa only [opNorm_sphericalPartialSum] using tendsto_sphericalLebesgueConstant_atTop d hd

/-! ### Section 4: Transfer to Finite-Dimensional Compact Abelian Groups and Polytori -/

/-- The normalized counting probability measure on a finite group `F`. -/
noncomputable def uniformProbMeasure (F : Type*) [Fintype F] [MeasurableSpace F] : Measure F :=
  (Fintype.card F : ℝ≥0∞)⁻¹ • Measure.count

/-- The spherical Dirichlet kernel on `𝕋^d × F`, obtained by summing over all characters
whose torsion-free frequency lies in the Euclidean ball of radius `R`. -/
noncomputable def prodDirichletKernel (d : ℕ) (F : Type*) [AddCommGroup F] [Fintype F]
    [DecidableEq F] (R : ℝ) (x : Torus d × F) : ℂ :=
  if x.2 = 0 then (Fintype.card F : ℂ) * torusDirichletKernel d R x.1 else 0

/-- Pushforward of a normalized Haar measure on a compact abelian group `G ≃ₜ+ 𝕋^d × F`
equals the product of the Haar measure on `𝕋^d` and the uniform probability measure on `F`. -/
lemma map_haar_eq_prodMeasure {G F : Type*} {d : ℕ}
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    [AddCommGroup F] [Fintype F] [TopologicalSpace F] [DiscreteTopology F] [IsTopologicalAddGroup F]
    [MeasurableSpace F] [BorelSpace F]
    (ψ : G ≃ₜ+ Torus d × F) (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure] :
    Measure.map ψ μ = (torusMeasure d).prod (uniformProbMeasure F) := by
  have hcard_ne : (Fintype.card F : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hcard_top : (Fintype.card F : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have : IsProbabilityMeasure (uniformProbMeasure F) := by
    constructor
    simp [uniformProbMeasure, ENat.card_eq_coe_fintype_card,
      ENNReal.inv_mul_cancel hcard_ne hcard_top]
  have : (Measure.count : Measure F).IsAddLeftInvariant :=
    ⟨fun x => by
      ext s hs
      rw [Measure.map_apply (measurable_const_add x) hs, Measure.count_apply hs,
        Measure.count_apply ((measurable_const_add x) hs)]
      exact congr_arg ENat.toENNReal
        (Set.encard_preimage_of_bijective (Equiv.addLeft x).bijective s)⟩
  have : (Measure.count : Measure F).IsOpenPosMeasure :=
    ⟨fun U _ hU => by
      obtain ⟨x, hx⟩ := hU
      exact ne_of_gt (lt_of_lt_of_le (by simp)
        (measure_mono (Set.singleton_subset_iff.mpr hx)))⟩
  have : (Measure.count : Measure F).IsAddHaarMeasure := ⟨⟩
  have : (uniformProbMeasure F).IsAddHaarMeasure := by
    unfold uniformProbMeasure
    exact Measure.IsAddHaarMeasure.smul Measure.count
      (ENNReal.inv_ne_zero.mpr hcard_top) (ENNReal.inv_ne_top.mpr hcard_ne)
  have : IsProbabilityMeasure (Measure.map ψ μ) :=
    ⟨by simp⟩
  have : (Measure.map ψ μ).IsAddHaarMeasure :=
    Measure.isAddHaarMeasure_map μ ψ.toAddMonoidHom ψ.continuous ψ.surjective
      (by rw [Filter.cocompact_eq_bot]; exact tendsto_bot)
  have hc := Measure.isAddLeftInvariant_eq_smul (Measure.map ψ μ)
    ((torusMeasure d).prod (uniformProbMeasure F))
  have hc1 : Measure.addHaarScalarFactor (Measure.map ψ μ)
      ((torusMeasure d).prod (uniformProbMeasure F)) = 1 := by
    have h_univ := congr_arg (fun m => m Set.univ) hc
    simp only [smul_apply, measure_univ, ENNReal.smul_def, smul_eq_mul, mul_one] at h_univ
    exact_mod_cast h_univ.symm
  rw [hc, hc1, one_smul]

/-- Pointwise Haar convolution formula for the spherical partial sum on `G ≃ₜ+ 𝕋^d × F`. -/
noncomputable def compactAbelianPartialSumFun {G F : Type*} {d : ℕ}
    [AddCommGroup G] [TopologicalSpace G] [MeasurableSpace G]
    [AddCommGroup F] [Fintype F] [DecidableEq F] [TopologicalSpace F]
    (ψ : G ≃ₜ+ Torus d × F) (μ : Measure G) (R : ℝ) (f : C(G, ℂ)) (x : G) : ℂ :=
  ∫ y, prodDirichletKernel d F R (ψ (x - y)) * f y ∂μ

/-- Haar convolution on `G ≃ₜ+ 𝕋^d × F` acts fiberwise as the toroidal spherical partial sum
on each coset of the identity component `𝕋^d`. -/
lemma compactAbelianPartialSumFun_eq_fiberwise {G F : Type*} {d : ℕ}
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    [AddCommGroup F] [Fintype F] [DecidableEq F] [TopologicalSpace F] [DiscreteTopology F]
    [IsTopologicalAddGroup F] [MeasurableSpace F] [BorelSpace F]
    (ψ : G ≃ₜ+ Torus d × F) (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure]
    (R : ℝ) (f : C(G, ℂ)) (x : G) :
    compactAbelianPartialSumFun ψ μ R f x =
      sphericalPartialSumFun d R
        ⟨fun s => f (ψ.symm (s, (ψ x).2)),
          f.continuous.comp (ψ.symm.continuous.comp (continuous_id.prodMk continuous_const))⟩
        (ψ x).1 := by
  let g : Torus d × F → ℂ := fun z =>
    prodDirichletKernel d F R (ψ x - z) * f (ψ.symm z)
  have hg_cont : Continuous g := by
    rw [continuous_prod_of_discrete_right]
    intro b
    dsimp only [g, prodDirichletKernel]
    by_cases hb : (ψ x).2 - b = 0
    · simp only [Prod.snd_sub, Prod.fst_sub, hb, ↓reduceIte]
      exact (continuous_const.mul
        ((torusDirichletKernel d R).continuous.comp (continuous_const.sub continuous_id))).mul
        (f.continuous.comp (ψ.symm.continuous.comp (continuous_id.prodMk continuous_const)))
    · simp only [Prod.snd_sub, hb, ↓reduceIte, zero_mul]
      exact continuous_const
  have hcard_ne : (Fintype.card F : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have : IsFiniteMeasure (uniformProbMeasure F) := by
    unfold uniformProbMeasure
    constructor
    simp [smul_eq_mul, ENNReal.inv_mul_cancel hcard_ne (ENNReal.natCast_ne_top _)]
  have hg_int : Integrable g ((torusMeasure d).prod (uniformProbMeasure F)) :=
    hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hψ_meas : AEMeasurable ψ μ := ψ.continuous.measurable.aemeasurable
  unfold compactAbelianPartialSumFun sphericalPartialSumFun
  dsimp only [ContinuousMap.coe_mk]
  have hrew : (fun y => prodDirichletKernel d F R (ψ (x - y)) * f y) = fun y => g (ψ y) := by
    ext y
    simp [g, map_sub]
  rw [hrew, ← integral_map hψ_meas hg_cont.aestronglyMeasurable,
    map_haar_eq_prodMeasure ψ μ, integral_prod g hg_int]
  congr 1
  ext s
  rw [integral_fintype Integrable.of_finite, Finset.sum_eq_single (ψ x).2]
  · simp only [g, prodDirichletKernel, Prod.snd_sub, Prod.fst_sub, sub_self, ↓reduceIte,
      Measure.real_def, uniformProbMeasure, smul_apply, Measure.count_singleton,
      smul_eq_mul, mul_one, ENNReal.toReal_inv, ENNReal.toReal_natCast, Complex.real_smul,
      Complex.ofReal_inv, Complex.ofReal_natCast]
    have hcard : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hcard, one_mul]
  · intro b _ hb
    simp [g, prodDirichletKernel, sub_eq_zero, Ne.symm hb]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma continuous_compactAbelianPartialSumFun {G F : Type*} {d : ℕ}
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    [AddCommGroup F] [Fintype F] [DecidableEq F] [TopologicalSpace F] [DiscreteTopology F]
    [IsTopologicalAddGroup F] [MeasurableSpace F] [BorelSpace F]
    (ψ : G ≃ₜ+ Torus d × F) (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure]
    (R : ℝ) (f : C(G, ℂ)) :
    Continuous (compactAbelianPartialSumFun ψ μ R f) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  let g : C(Torus d, ℂ) :=
    ⟨fun s => f (ψ.symm (s, (ψ x₀).2)),
      f.continuous.comp (ψ.symm.continuous.comp (continuous_id.prodMk continuous_const))⟩
  have hcont : Continuous (fun x : G => sphericalPartialSumFun d R g (ψ x).1) :=
    (continuous_sphericalPartialSumFun d R g).comp (continuous_fst.comp ψ.continuous)
  have hU : (fun x : G => (ψ x).2) ⁻¹' {(ψ x₀).2} ∈ 𝓝 x₀ :=
    ((isOpen_discrete {(ψ x₀).2}).preimage (continuous_snd.comp ψ.continuous)).mem_nhds rfl
  refine hcont.continuousAt.congr (Filter.eventually_of_mem hU fun x hx => ?_)
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx
  rw [compactAbelianPartialSumFun_eq_fiberwise]
  refine congrArg (fun h => sphericalPartialSumFun d R h (ψ x).1) ?_
  ext s
  simp [g, hx]

lemma norm_compactAbelianPartialSumFun_le {G F : Type*} {d : ℕ}
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    [AddCommGroup F] [Fintype F] [DecidableEq F] [TopologicalSpace F] [DiscreteTopology F]
    [IsTopologicalAddGroup F] [MeasurableSpace F] [BorelSpace F]
    (ψ : G ≃ₜ+ Torus d × F) (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure]
    (R : ℝ) (f : C(G, ℂ)) (x : G) :
    ‖compactAbelianPartialSumFun ψ μ R f x‖ ≤ torusLebesgueConstant d R * ‖f‖ := by
  rw [compactAbelianPartialSumFun_eq_fiberwise]
  let g : C(Torus d, ℂ) :=
    ⟨fun s => f (ψ.symm (s, (ψ x).2)),
      f.continuous.comp (ψ.symm.continuous.comp (continuous_id.prodMk continuous_const))⟩
  refine (norm_sphericalPartialSumFun_le d R g (ψ x).1).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (torusLebesgueConstant_nonneg d R)
  rw [ContinuousMap.norm_le _ (norm_nonneg f)]
  intro s
  exact ContinuousMap.norm_coe_le_norm f (ψ.symm (s, (ψ x).2))

/-- The spherical partial sum operator on `C(G, ℂ)` for a compact abelian group
`G ≃ₜ+ 𝕋^d × F`. -/
noncomputable def compactAbelianPartialSum {G F : Type*} {d : ℕ}
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    [AddCommGroup F] [Fintype F] [DecidableEq F] [TopologicalSpace F] [DiscreteTopology F]
    [IsTopologicalAddGroup F] [MeasurableSpace F] [BorelSpace F]
    (ψ : G ≃ₜ+ Torus d × F) (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure]
    (R : ℝ) : C(G, ℂ) →L[ℂ] C(G, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun f =>
        ⟨compactAbelianPartialSumFun ψ μ R f, continuous_compactAbelianPartialSumFun ψ μ R f⟩
      map_add' := fun f g => by
        ext x
        rw [ContinuousMap.coe_mk, ContinuousMap.add_apply, ContinuousMap.coe_mk,
          ContinuousMap.coe_mk, compactAbelianPartialSumFun_eq_fiberwise,
          compactAbelianPartialSumFun_eq_fiberwise, compactAbelianPartialSumFun_eq_fiberwise]
        let sf : C(Torus d, ℂ) :=
          ⟨fun s => f (ψ.symm (s, (ψ x).2)),
            f.continuous.comp (ψ.symm.continuous.comp (continuous_id.prodMk continuous_const))⟩
        let sg : C(Torus d, ℂ) :=
          ⟨fun s => g (ψ.symm (s, (ψ x).2)),
            g.continuous.comp (ψ.symm.continuous.comp (continuous_id.prodMk continuous_const))⟩
        exact sphericalPartialSumFun_add d R sf sg (ψ x).1
      map_smul' := fun c f => by
        ext x
        rw [ContinuousMap.coe_mk, RingHom.id_apply, ContinuousMap.smul_apply,
          ContinuousMap.coe_mk, smul_eq_mul, compactAbelianPartialSumFun_eq_fiberwise,
          compactAbelianPartialSumFun_eq_fiberwise]
        let sf : C(Torus d, ℂ) :=
          ⟨fun s => f (ψ.symm (s, (ψ x).2)),
            f.continuous.comp (ψ.symm.continuous.comp (continuous_id.prodMk continuous_const))⟩
        exact sphericalPartialSumFun_smul d R c sf (ψ x).1 }
    (torusLebesgueConstant d R)
    (fun f => by
      rw [ContinuousMap.norm_le _ (mul_nonneg (torusLebesgueConstant_nonneg d R) (norm_nonneg f))]
      intro x
      exact norm_compactAbelianPartialSumFun_le ψ μ R f x)

/-- The `L¹(μ)` norm of the spherical Dirichlet kernel on `G ≃ₜ+ 𝕋^d × F` equals the
toroidal spherical Lebesgue constant `L_R(𝕋^d)`. -/
lemma groupLebesgueConstant_eq_sphericalLebesgueConstant {G F : Type*} {d : ℕ}
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    [AddCommGroup F] [Fintype F] [DecidableEq F] [TopologicalSpace F] [DiscreteTopology F]
    [IsTopologicalAddGroup F] [MeasurableSpace F] [BorelSpace F]
    (ψ : G ≃ₜ+ Torus d × F) (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure]
    (R : ℝ) :
    ∫ g, ‖prodDirichletKernel d F R (ψ g)‖ ∂μ = sphericalLebesgueConstant d R := by
  rw [← torusLebesgueConstant_eq_sphericalLebesgueConstant]
  have hcont : Continuous (fun x : Torus d × F => ‖prodDirichletKernel d F R x‖) := by
    refine Continuous.norm ?_
    refine Continuous.if ?_
      (continuous_const.mul ((torusDirichletKernel d R).continuous.comp continuous_fst))
      continuous_const
    intro a ha
    have hclopen : IsClopen {x : Torus d × F | x.2 = 0} :=
      (isClopen_discrete ({0} : Set F)).preimage continuous_snd
    rw [hclopen.frontier_eq] at ha
    exact False.elim ha
  have : IsFiniteMeasure (uniformProbMeasure F) := by
    constructor
    rw [uniformProbMeasure, smul_apply, smul_eq_mul,
      Measure.count_apply_finite Set.univ Set.finite_univ]
    exact ENNReal.mul_lt_top
      (ENNReal.inv_lt_top.mpr (Nat.cast_pos.mpr Fintype.card_pos)) (ENNReal.natCast_lt_top _)
  have hmap : ∫ g, ‖prodDirichletKernel d F R (ψ g)‖ ∂μ =
      ∫ x, ‖prodDirichletKernel d F R x‖ ∂((torusMeasure d).prod (uniformProbMeasure F)) := by
    rw [← map_haar_eq_prodMeasure ψ μ,
      integral_map (show Continuous ψ from ψ.continuous).measurable.aemeasurable
        hcont.aestronglyMeasurable]
  rw [hmap,
    integral_prod _ (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  have hinner : ∀ t : Torus d,
      ∫ y, ‖prodDirichletKernel d F R (t, y)‖ ∂(uniformProbMeasure F) =
        ‖torusDirichletKernel d R t‖ := by
    intro t
    rw [integral_fintype .of_finite]
    have hcard : (Fintype.card F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [Measure.real, uniformProbMeasure, smul_apply, smul_eq_mul,
      Measure.count_singleton, mul_one, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      prodDirichletKernel, apply_ite norm, norm_mul, Complex.norm_natCast, norm_zero,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [← mul_assoc, inv_mul_cancel₀ hcard, one_mul]
  simp_rw [hinner]
  rfl

/-- The operator norm of the spherical partial sum operator on `C(G, ℂ)` for `G ≃ₜ+ 𝕋^d × F`
equals the `d`-dimensional toroidal spherical Lebesgue constant `L_R(𝕋^d)`. -/
theorem opNorm_compactAbelianPartialSum {G F : Type*} {d : ℕ}
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    [AddCommGroup F] [Fintype F] [DecidableEq F] [TopologicalSpace F] [DiscreteTopology F]
    [IsTopologicalAddGroup F] [MeasurableSpace F] [BorelSpace F]
    (ψ : G ≃ₜ+ Torus d × F) (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure]
    (R : ℝ) :
    ‖compactAbelianPartialSum ψ μ R‖ = sphericalLebesgueConstant d R := by
  refine le_antisymm ?_ ?_
  · rw [← torusLebesgueConstant_eq_sphericalLebesgueConstant]
    exact LinearMap.mkContinuous_norm_le _ (torusLebesgueConstant_nonneg d R) _
  · rw [← opNorm_sphericalPartialSum d R]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f => ?_
    let g : C(G, ℂ) := ⟨fun x => f (ψ x).1, f.continuous.comp (continuous_fst.comp ψ.continuous)⟩
    have hg : ‖g‖ ≤ ‖f‖ := by
      rw [ContinuousMap.norm_le _ (norm_nonneg f)]
      intro x
      exact ContinuousMap.norm_coe_le_norm f (ψ x).1
    have hle : ‖sphericalPartialSum d R f‖ ≤ ‖compactAbelianPartialSum ψ μ R g‖ := by
      rw [ContinuousMap.norm_le _ (norm_nonneg _)]
      intro t
      let x : G := ψ.symm (t, 0)
      have hx : compactAbelianPartialSum ψ μ R g x = sphericalPartialSum d R f t := by
        change compactAbelianPartialSumFun ψ μ R g x = sphericalPartialSumFun d R f t
        rw [compactAbelianPartialSumFun_eq_fiberwise]
        have hsf : (⟨fun s => g (ψ.symm (s, (ψ x).2)),
            g.continuous.comp (ψ.symm.continuous.comp (continuous_id.prodMk continuous_const))⟩ :
            C(Torus d, ℂ)) = f := by
          ext s
          simp [g]
        rw [hsf]
        simp [x]
      rw [← hx]
      exact ContinuousMap.norm_coe_le_norm (compactAbelianPartialSum ψ μ R g) x
    exact hle.trans
      ((ContinuousLinearMap.le_opNorm _ g).trans (mul_le_mul_of_nonneg_left hg (norm_nonneg _)))

/-- Babenko's sharp two-sided asymptotic bounds for finite-dimensional compact abelian groups
`G ≃ₜ+ 𝕋^d × F` of dimension `d ≥ 2`. -/
theorem babenko_bounds_compactAbelian {G F : Type*} {d : ℕ} (hd : 2 ≤ d)
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    [AddCommGroup F] [Fintype F] [DecidableEq F] [TopologicalSpace F] [DiscreteTopology F]
    [IsTopologicalAddGroup F] [MeasurableSpace F] [BorelSpace F]
    (ψ : G ≃ₜ+ Torus d × F) (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure] :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ R : ℝ, 1 ≤ R →
      c * R ^ (((d : ℝ) - 1) / 2) ≤ ‖compactAbelianPartialSum ψ μ R‖ ∧
      ‖compactAbelianPartialSum ψ μ R‖ ≤ C * R ^ (((d : ℝ) - 1) / 2) := by
  simpa only [opNorm_compactAbelianPartialSum ψ μ] using sphericalLebesgueConstant_asymp d hd

/-- Transfer of Babenko's sharp two-sided asymptotic bounds to any `d`-dimensional polytorus
`G ≃ₜ+ 𝕋^d` (`d ≥ 2`). -/
theorem babenko_bounds_polytorus {G : Type*} {d : ℕ} (hd : 2 ≤ d)
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    (φ : G ≃ₜ+ Torus d) (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure] :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ R : ℝ, 1 ≤ R →
      c * R ^ (((d : ℝ) - 1) / 2) ≤
        ∫ g, ‖torusDirichletKernel d R (φ g)‖ ∂μ ∧
      ∫ g, ‖torusDirichletKernel d R (φ g)‖ ∂μ ≤
        C * R ^ (((d : ℝ) - 1) / 2) := by
  let ψ : G ≃ₜ+ Torus d × Unit :=
    φ.trans
      { toFun := fun t => (t, 0)
        invFun := Prod.fst
        left_inv := fun _ => rfl
        right_inv := fun ⟨_, _⟩ => Prod.ext rfl (Subsingleton.elim _ _)
        map_add' := fun _ _ => by simp
        continuous_toFun := continuous_id.prodMk continuous_const
        continuous_invFun := continuous_fst }
  have hEq : ∀ R : ℝ,
      ∫ g, ‖torusDirichletKernel d R (φ g)‖ ∂μ = sphericalLebesgueConstant d R := by
    intro R
    rw [← groupLebesgueConstant_eq_sphericalLebesgueConstant ψ μ R]
    congr 1
    ext g
    simp [prodDirichletKernel, ψ]
  simpa only [hEq] using sphericalLebesgueConstant_asymp d hd

end PaperLib.Analysis.HarmonicAnalysis.SphericalLebesgue.BabenkoBounds
