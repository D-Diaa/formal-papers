module

public import PaperLib.Geometry.ComplexGeometricAnalysis.SzegoKernel
public import PaperLib.Geometry.CRHypersurface.LeviForm
public import PaperLib.Geometry.Complex.BergmanKobayashi
public import PaperLib.Geometry.Contact.CRTanakaWebster
public import PaperLib.Geometry.Complex.NevanlinnaTheory
public import PaperLib.Geometry.Complex.PseudoconvexDbar
public import PaperLib.Geometry.Contact.SasakianParacontact

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Pseudoconvex Boundary CR Geometry, Kohn–Szegő Projections, and Bergman Boundary Sharpness

This module establishes the cross-domain bridges uniting several complex variables and boundary
Levi geometry (`PaperLib.Geometry.Complex.PseudoconvexDbar`), Bergman and Cauchy–Szegő
reproducing kernels and invariant metrics (`PaperLib.Geometry.Complex.BergmanKobayashi`),
intrinsic CR and Tanaka–Webster pseudohermitian geometry
(`PaperLib.Geometry.Contact.CRTanakaWebster`, `PaperLib.Geometry.Contact.SasakianParacontact`),
Hilbert-space Gaffney–Kohn complexes (`PaperLib.Geometry.ComplexGeometricAnalysis.SzegoKernel`),
and Nevanlinna–Cartan value distribution (`PaperLib.Geometry.Complex.NevanlinnaTheory`), proved
under standard Lean axioms:

1. **Defining-Function Invariance, CR Hypersurfaces, and Induced Boundary Pseudohermitian
   Structures**: positive proportionality of boundary defining differentials and restricted Levi
   forms on any complex normed space `E`, coincidence of `TauCeti.crHypersurfaceTangent` with
   `PaperLib.Complex.boundaryComplexTangent`, Levi-nondegenerate real-analytic boundaries, Tanaka's
   osculating Lie–Rinehart algebra `PaperLib.CRGeometry.BoundaryTangentCR` with induced
   pseudohermitian and Tanaka–Webster structure, strict pseudoconvexity equivalence, and
   Cayley–Heisenberg–Szegő phase transformation.
2. **Kohn Tangential $\bar{\partial}_b$-Laplacian, Minimal-Norm Solutions, and Sphere CR Hardy
   Projection**: degree-zero tangential Kohn Laplacian `PaperLib.LinearPMap.kohnBoxBZero`, CR Hardy
   kernel characterization, minimal-$L^2$-norm solution via
   `PaperLib.LinearPMap.kohnSzegoProjection`, and the concrete $L^2(S^{2n-1})$ CR Hardy subspace
   `PaperLib.Complex.unitSphereHardySpace` with exact Cauchy–Szegő kernel projection identity
   `PaperLib.Complex.integral_unitBallSzegoKernel_szegoProjection`.
3. **Exact Unit-Ball Bergman Formula and Bidisc Boundary Sharpness**: exact logarithm-free
   unit-ball Bergman kernel scaling `PaperLib.Complex.bergmanKernel_unitBall_fefferman_eq` and
   bidisc diagonal blow-up sharpness
   `PaperLib.Complex.tendsto_bidisc_bergmanKernel_fefferman_ratio_atTop`.
4. **Hyperbolicity, Picard's Little Theorem, and Brody–Cartan Characteristic Vanishing**:
   Carathéodory and Brody hyperbolicity of strictly pseudoconvex domains, Picard's Little Theorem
   proved under standard Lean axioms from Nevanlinna's defect relation, the sharp two-point Brody
   hyperbolicity threshold on `ℂ`, and Cartan curve characteristic vanishing.

## Main declarations

* `PaperLib.Complex.boundaryComplexTangent_eq_ker_extendRCLike`,
  `PaperLib.Complex.crHypersurfaceTangent_eq_boundaryComplexTangent`,
  `PaperLib.Complex.exists_pos_smul_fderiv_of_isDefiningFunctionAt`,
  `PaperLib.Complex.boundaryComplexTangent_eq_of_isDefiningFunctionAt`,
  `PaperLib.Complex.exists_pos_mul_re_leviForm_of_isDefiningFunctionAt`,
  `PaperLib.Complex.isLeviPseudoconvexAt_iff_of_isDefiningFunctionAt`,
  `PaperLib.Complex.isStrictlyPseudoconvexAt_iff_of_isDefiningFunctionAt`,
  `PaperLib.Complex.isRealAnalyticCRHypersurface_frontier`,
  `PaperLib.Complex.crLeviDegenerateLocus_frontier_eq_empty`.
* `PaperLib.CRGeometry.BoundaryTangentCR`, `PaperLib.CRGeometry.boundaryPseudohermitian`,
  `PaperLib.CRGeometry.boundaryWebsterConn`,
  `PaperLib.CRGeometry.isWebsterConnection_boundaryWebsterConn`,
  `PaperLib.CRGeometry.isIntegrable_boundaryPseudohermitian`,
  `PaperLib.CRGeometry.boundaryCRStructure`,
  `PaperLib.CRGeometry.isStrictlyPseudoconvex_boundaryPseudohermitian_iff`,
  `PaperLib.CRGeometry.isStrictlyPseudoconvex_boundaryPseudohermitian_ball`,
  `PaperLib.CRGeometry.not_isStrictlyPseudoconvex_boundaryPseudohermitian_shell`,
  `PaperLib.CRGeometry.snocEuclidean`, `PaperLib.CRGeometry.one_sub_inner_cayleyToSphere_eq`.
* `PaperLib.LinearPMap.kohnBoxBZero`, `PaperLib.LinearPMap.crHardySubspace`,
  `PaperLib.LinearPMap.kohnSzegoProjection`, `PaperLib.LinearPMap.crHardySubspace_eq_ker`,
  `PaperLib.LinearPMap.kohn_minimal_norm_dbarB_solution`,
  `PaperLib.Complex.unitSphereHardySpace`, `PaperLib.Complex.unitSphereSzegoProjection`,
  `PaperLib.Complex.integral_norm_sq_unitBallSzegoKernel_eq`,
  `PaperLib.Complex.integral_unitBallSzegoKernel_szegoProjection`.
* `PaperLib.Complex.bergmanKernel_unitBall_fefferman_eq`,
  `PaperLib.Complex.tendsto_bidisc_bergmanKernel_fefferman_ratio_atTop`.
* `PaperLib.Complex.IsStrictlyPseudoconvexDomain.isCaratheodoryHyperbolicOn`,
  `PaperLib.Complex.IsStrictlyPseudoconvexDomain.isBrodyHyperbolicOn`,
  `PaperLib.Complex.little_picard`, `PaperLib.Complex.isBrodyHyperbolicOn_compl_pair`,
  `PaperLib.Complex.not_isBrodyHyperbolicOn_compl_singleton`,
  `PaperLib.ValueDistribution.curveCharacteristic_liftEntireCurve_eq_zero_of_isBrodyHyperbolicOn`.
-/

public section

noncomputable section

open Filter Function LieRinehartAlgebra MeasureTheory Metric PaperLib.Complex Set TauCeti
open scoped ComplexConjugate ContDiff ENNReal InnerProductSpace LinearPMap Topology

/-! ### 1. Defining-Function Invariance, CR Hypersurfaces, and Boundary Pseudohermitian Bridge -/

namespace PaperLib.Complex

open _root_.Complex

section DefiningFunctionInvariance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- `PaperLib.Complex.boundaryComplexTangent r p` coincides with the kernel of the complexified
$(1, 0)$ differential `StrongDual.extendRCLike (fderiv ℝ r p)`. -/
theorem boundaryComplexTangent_eq_ker_extendRCLike (r : E → ℝ) (p : E) :
    boundaryComplexTangent r p =
      LinearMap.ker (StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ r p)).toLinearMap := by
  ext v
  rw [mem_boundaryComplexTangent_iff, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    StrongDual.extendRCLike_apply]
  change (fderiv ℝ r p v = 0 ∧ fderiv ℝ r p (I • v) = 0) ↔
    (fderiv ℝ r p v : ℂ) - I * (fderiv ℝ r p (I • v) : ℂ) = 0
  exact ⟨fun ⟨hv, hiv⟩ ↦ by simp [hv, hiv],
    fun h0 ↦ ⟨by simpa using congrArg Complex.re h0, by simpa using congrArg Complex.im h0⟩⟩

/-- At any regular point `p ∈ M` of a local real-analytic defining function `ρ` of
`M ⊆ (Fin n → ℂ) × ℂ`, `TauCeti.crHypersurfaceTangent n M p` equals
`PaperLib.Complex.boundaryComplexTangent ρ p`. -/
theorem crHypersurfaceTangent_eq_boundaryComplexTangent {n : ℕ}
    {M V : Set ((Fin n → ℂ) × ℂ)} {ρ : (Fin n → ℂ) × ℂ → ℝ} {p : (Fin n → ℂ) × ℂ}
    (hVo : IsOpen V) (hpV : p ∈ V) (hρ : AnalyticOnNhd ℝ ρ V)
    (hset : M ∩ V = {y ∈ V | ρ y = 0}) (hρp : ρ p = 0) (hfd : fderiv ℝ ρ p ≠ 0) :
    TauCeti.crHypersurfaceTangent n M p = boundaryComplexTangent ρ p :=
  (TauCeti.crHypersurfaceTangent_eq_ker_extendRCLike hVo hpV hρ hset hρp hfd).trans
    (boundaryComplexTangent_eq_ker_extendRCLike ρ p).symm

private lemma fderiv_nonpos_of_fderiv_lt_zero {Ω U₁ U₂ : Set E} {p u : E} {r₁ r₂ : E → ℝ}
    (h₁ : IsDefiningFunctionAt Ω p U₁ r₁) (h₂ : IsDefiningFunctionAt Ω p U₂ r₂)
    (hu : fderiv ℝ r₂ p u < 0) : fderiv ℝ r₁ p u ≤ 0 := by
  let ray : ℝ → E := fun t ↦ p + t • u
  have hray_cont : Continuous ray := continuous_const.add (continuous_id.smul continuous_const)
  have h0_eq : ray 0 = p := by simp [ray]
  have hray_d : HasDerivAt ray u 0 := by
    simpa [ray] using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add p
  have hd₂ : HasDerivAt (r₂ ∘ ray) (fderiv ℝ r₂ p u) 0 :=
    HasFDerivAt.comp_hasDerivAt 0 (h0_eq.symm ▸ h₂.differentiableAt.hasFDerivAt) hray_d
  have hd₁ : HasDerivAt (r₁ ∘ ray) (fderiv ℝ r₁ p u) 0 :=
    HasFDerivAt.comp_hasDerivAt 0 (h0_eq.symm ▸ h₁.differentiableAt.hasFDerivAt) hray_d
  have hnhd : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ray t ∈ U₁ ∩ U₂ :=
    hray_cont.continuousAt.preimage_mem_nhds
      ((h₁.isOpen.inter h₂.isOpen).mem_nhds (by simpa [h0_eq] using ⟨h₁.mem_nhd, h₂.mem_nhd⟩))
  have hsl₂ : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), t ≠ 0 → slope (r₂ ∘ ray) 0 t < 0 := by
    simpa [eventually_nhdsWithin_iff] using
      (hasDerivAt_iff_tendsto_slope.mp hd₂).eventually (Iio_mem_nhds hu)
  have hmax_ici : IsLocalMaxOn (r₁ ∘ ray) (Set.Ici 0) 0 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hnhd,
      nhdsWithin_le_nhds hsl₂] with t ht hmem hsl
    have hr10 : (r₁ ∘ ray) 0 = 0 := by rw [Function.comp_apply, h0_eq, h₁.apply_eq_zero]
    rw [hr10, Function.comp_apply]
    rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | ht_pos
    · rw [h0_eq, h₁.apply_eq_zero]
    · have hlt := hsl ht_pos.ne'
      rw [slope_def_field, Function.comp_apply, Function.comp_apply, h0_eq, h₂.apply_eq_zero,
        sub_zero, sub_zero, div_lt_iff₀ ht_pos, zero_mul] at hlt
      exact ((h₁.mem_inter_iff hmem.1).mp ((h₂.mem_inter_iff hmem.2).mpr hlt)).le
  exact hmax_ici.hasDerivWithinAt_Ici_nonpos hd₁.hasDerivWithinAt

/-- **Positive proportionality of boundary defining differentials**: for any two local $C^2$
defining functions `(U₁, r₁)` and `(U₂, r₂)` of `Ω ⊆ E` at `p ∈ frontier Ω`, there exists `c > 0`
such that `fderiv ℝ r₁ p = c • fderiv ℝ r₂ p`. -/
theorem exists_pos_smul_fderiv_of_isDefiningFunctionAt {Ω U₁ U₂ : Set E} {p : E} {r₁ r₂ : E → ℝ}
    (h₁ : IsDefiningFunctionAt Ω p U₁ r₁) (h₂ : IsDefiningFunctionAt Ω p U₂ r₂) :
    ∃ c : ℝ, 0 < c ∧ fderiv ℝ r₁ p = c • fderiv ℝ r₂ p := by
  obtain ⟨ν, hν⟩ := TauCeti.surjective_of_ne_zero_clm h₂.fderiv_ne_zero 1
  let c : ℝ := fderiv ℝ r₁ p ν
  have hc_nn : 0 ≤ c := by
    have hneg : fderiv ℝ r₁ p (-ν) ≤ 0 :=
      fderiv_nonpos_of_fderiv_lt_zero h₁ h₂ (by rw [map_neg, hν]; norm_num)
    rw [map_neg] at hneg; linarith
  have hker : ∀ v : E, fderiv ℝ r₂ p v = 0 → fderiv ℝ r₁ p v = 0 := fun v hv ↦ by
    have hle : ∀ w : E, fderiv ℝ r₂ p w = 0 → fderiv ℝ r₁ p w ≤ 0 := fun w hw ↦ by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add]
      let δ : ℝ := ε / (c + 1)
      have hδ : 0 < δ := div_pos hε (by linarith)
      have hsub : fderiv ℝ r₁ p (w - δ • ν) ≤ 0 :=
        fderiv_nonpos_of_fderiv_lt_zero h₁ h₂ (by rw [map_sub, hw, map_smul, hν]; simp [hδ])
      rw [map_sub, map_smul, smul_eq_mul] at hsub
      have hmul : δ * c ≤ ε :=
        (mul_le_mul_of_nonneg_left (by linarith : c ≤ c + 1) hδ.le).trans_eq
          (div_mul_cancel₀ ε (by linarith))
      linarith
    have hneg_v : fderiv ℝ r₁ p (-v) ≤ 0 := hle (-v) (by rw [map_neg, hv, neg_zero])
    rw [map_neg] at hneg_v
    exact le_antisymm (hle v hv) (by linarith)
  have heq : fderiv ℝ r₁ p = c • fderiv ℝ r₂ p := by
    ext x
    have hx0 : fderiv ℝ r₂ p (x - fderiv ℝ r₂ p x • ν) = 0 := by
      rw [map_sub, map_smul, hν, smul_eq_mul, mul_one, sub_self]
    have hx1 := hker _ hx0
    rw [map_sub, map_smul, smul_eq_mul] at hx1
    simp only [smul_apply, smul_eq_mul]; dsimp [c] at hx1 ⊢; linarith
  have hc_ne : c ≠ 0 := fun hc0 ↦ h₁.fderiv_ne_zero (by rw [heq, hc0, zero_smul])
  exact ⟨c, lt_of_le_of_ne hc_nn hc_ne.symm, heq⟩

/-- **Defining-function invariance of `PaperLib.Complex.boundaryComplexTangent`**: any two local
$C^2$ defining functions of `Ω` at `p` determine the same complex tangent hyperplane. -/
theorem boundaryComplexTangent_eq_of_isDefiningFunctionAt {Ω U₁ U₂ : Set E} {p : E}
    {r₁ r₂ : E → ℝ} (h₁ : IsDefiningFunctionAt Ω p U₁ r₁) (h₂ : IsDefiningFunctionAt Ω p U₂ r₂) :
    boundaryComplexTangent r₁ p = boundaryComplexTangent r₂ p := by
  obtain ⟨c, hc_pos, hfd⟩ := exists_pos_smul_fderiv_of_isDefiningFunctionAt h₁ h₂
  ext v; simp [mem_boundaryComplexTangent_iff, hfd, hc_pos.ne']

private lemma parabola_second_deriv_eq {r : E → ℝ} {p w u : E} (hr : ContDiffAt ℝ 2 r p) :
    let γ : ℝ → E := fun t ↦ p + t • w + (t ^ 2 / 2) • u
    Continuous γ ∧ γ 0 = p ∧ deriv (r ∘ γ) 0 = fderiv ℝ r p w ∧
      deriv (deriv (r ∘ γ)) 0 = fderiv ℝ (fderiv ℝ r) p w w + fderiv ℝ r p u := by
  intro γ
  have hγ_cont : Continuous γ :=
    (continuous_const.add (continuous_id.smul continuous_const)).add
      (((continuous_id.pow 2).div_const 2).smul continuous_const)
  have hγ0 : γ 0 = p := by simp [γ]
  have hγ_d : ∀ t : ℝ, HasDerivAt γ (w + t • u) t := fun t ↦ by
    have hq : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
      convert (hasDerivAt_pow 2 t).div_const 2 using 1; ring
    exact (((hasDerivAt_id t).smul_const w).const_add p |>.congr_deriv (by simp)).add
      (hq.smul_const u)
  have hdγ0 : HasDerivAt γ w 0 := by simpa using hγ_d 0
  have hr_diff_nhd : ∀ᶠ x : E in 𝓝 p, DifferentiableAt ℝ r x :=
    (hr.eventually (by simp)).mono fun _ hx ↦ hx.differentiableAt (by norm_num)
  have hd_ev : deriv (r ∘ γ) =ᶠ[𝓝 0] fun t ↦ fderiv ℝ r (γ t) (w + t • u) := by
    filter_upwards [hγ_cont.continuousAt.preimage_mem_nhds (hγ0.symm ▸ hr_diff_nhd)] with t ht
    exact (HasFDerivAt.comp_hasDerivAt t ht.hasFDerivAt (hγ_d t)).deriv
  have hd1_zero : deriv (r ∘ γ) 0 = fderiv ℝ r p w := by simpa [hγ0] using hd_ev.self_of_nhds
  have hd_fd : HasDerivAt (fun t : ℝ ↦ fderiv ℝ r (γ t)) (fderiv ℝ (fderiv ℝ r) p w) 0 :=
    HasFDerivAt.comp_hasDerivAt 0 (hγ0.symm ▸ hr.hasFDerivAt_fderiv le_rfl) hdγ0
  have hd_vec : HasDerivAt (fun t : ℝ ↦ w + t • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add w
  have hd_prod : HasDerivAt (fun t : ℝ ↦ fderiv ℝ r (γ t) (w + t • u))
      (fderiv ℝ (fderiv ℝ r) p w w + fderiv ℝ r p u) 0 := by
    simpa [hγ0] using hd_fd.clm_apply hd_vec
  exact ⟨hγ_cont, hγ0, hd1_zero, (hd_prod.congr_of_eventuallyEq hd_ev).deriv⟩

private lemma hessian_le_mul_of_ker {Ω U₁ U₂ : Set E} {p ν w : E} {r₁ r₂ : E → ℝ} {c : ℝ}
    (h₁ : IsDefiningFunctionAt Ω p U₁ r₁) (h₂ : IsDefiningFunctionAt Ω p U₂ r₂)
    (hν₂ : fderiv ℝ r₂ p ν = 1) (hfd : fderiv ℝ r₁ p = c • fderiv ℝ r₂ p)
    (hw₂ : fderiv ℝ r₂ p w = 0) :
    fderiv ℝ (fderiv ℝ r₁) p w w ≤ c * fderiv ℝ (fderiv ℝ r₂) p w w := by
  have hr₁_c2 : ContDiffAt ℝ 2 r₁ p := h₁.contDiffOn.contDiffAt (h₁.isOpen.mem_nhds h₁.mem_nhd)
  have hr₂_c2 : ContDiffAt ℝ 2 r₂ p := h₂.contDiffOn.contDiffAt (h₂.isOpen.mem_nhds h₂.mem_nhd)
  have hν₁ : fderiv ℝ r₁ p ν = c := by simp [hfd, hν₂]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let α : ℝ := -fderiv ℝ (fderiv ℝ r₂) p w w - ε / (|c| + 1)
  have hα_neg : fderiv ℝ (fderiv ℝ r₂) p w w + α < 0 := by
    dsimp [α]; linarith [div_pos hε (by positivity : (0 : ℝ) < |c| + 1)]
  let γ : ℝ → E := fun t ↦ p + t • w + (t ^ 2 / 2) • (α • ν)
  obtain ⟨hγ_cont, hγ0, hd1_2, hd2_2⟩ := parabola_second_deriv_eq (w := w) (u := α • ν) hr₂_c2
  obtain ⟨_, _, _, hd2_1⟩ := parabola_second_deriv_eq (w := w) (u := α • ν) hr₁_c2
  change Continuous γ at hγ_cont; change γ 0 = p at hγ0
  change deriv (r₂ ∘ γ) 0 = _ at hd1_2; change deriv (deriv (r₂ ∘ γ)) 0 = _ at hd2_2
  change deriv (deriv (r₁ ∘ γ)) 0 = _ at hd2_1
  rw [hw₂] at hd1_2; rw [map_smul, hν₂, smul_eq_mul, mul_one] at hd2_2
  rw [map_smul, hν₁, smul_eq_mul] at hd2_1
  have hcont₂ : ContinuousAt (r₂ ∘ γ) 0 :=
    ContinuousAt.comp (by rw [hγ0]; exact hr₂_c2.continuousAt) hγ_cont.continuousAt
  have hcont₁ : ContinuousAt (r₁ ∘ γ) 0 :=
    ContinuousAt.comp (by rw [hγ0]; exact hr₁_c2.continuousAt) hγ_cont.continuousAt
  have hgt₂ : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), t ≠ 0 → (r₂ ∘ γ) t < (r₂ ∘ γ) 0 := by
    simpa [eventually_nhdsWithin_iff] using
      TauCeti.eventually_gt_of_deriv_deriv_neg (hd2_2.trans_lt hα_neg) hd1_2 hcont₂
  have hnhd : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), γ t ∈ U₁ ∩ U₂ :=
    hγ_cont.continuousAt.preimage_mem_nhds
      ((h₁.isOpen.inter h₂.isOpen).mem_nhds (by simpa [hγ0] using ⟨h₁.mem_nhd, h₂.mem_nhd⟩))
  have hmax₁ : IsLocalMax (r₁ ∘ γ) 0 := by
    filter_upwards [hnhd, hgt₂] with t hmem hlt
    have hr10 : (r₁ ∘ γ) 0 = 0 := by rw [Function.comp_apply, hγ0, h₁.apply_eq_zero]
    have hr20 : r₂ (γ 0) = 0 := by rw [hγ0, h₂.apply_eq_zero]
    rw [hr10, Function.comp_apply]
    by_cases ht0 : t = 0
    · rw [ht0, hγ0, h₁.apply_eq_zero]
    · have hlt' : r₂ (γ t) < 0 := by
        have h := hlt ht0; rwa [Function.comp_apply, Function.comp_apply, hr20] at h
      exact ((h₁.mem_inter_iff hmem.1).mp ((h₂.mem_inter_iff hmem.2).mpr hlt')).le
  have hdd_le : deriv (deriv (r₁ ∘ γ)) 0 ≤ 0 :=
    TauCeti.deriv_deriv_nonpos_of_isLocalMax hcont₁ hmax₁
  rw [hd2_1] at hdd_le
  have hbound : -α * c ≤ c * fderiv ℝ (fderiv ℝ r₂) p w w + ε := by
    have hmul : (ε / (|c| + 1)) * c ≤ ε :=
      (mul_le_mul_of_nonneg_left ((le_abs_self c).trans (by linarith))
        (div_pos hε (by positivity)).le).trans_eq (div_mul_cancel₀ ε (by positivity))
    dsimp [α]; linarith
  linarith

/-- **Defining-function covariance of the restricted Levi form**: for any two local $C^2$ defining
functions `(U₁, r₁)` and `(U₂, r₂)` of `Ω ⊆ E` at `p ∈ frontier Ω`, there exists `c > 0` such that
`fderiv ℝ r₁ p = c • fderiv ℝ r₂ p` and
`(TauCeti.leviForm r₁ p v v).re = c * (TauCeti.leviForm r₂ p v v).re` for every
`v ∈ boundaryComplexTangent r₂ p`. -/
theorem exists_pos_mul_re_leviForm_of_isDefiningFunctionAt {Ω U₁ U₂ : Set E} {p : E}
    {r₁ r₂ : E → ℝ} (h₁ : IsDefiningFunctionAt Ω p U₁ r₁) (h₂ : IsDefiningFunctionAt Ω p U₂ r₂) :
    ∃ c : ℝ, 0 < c ∧ fderiv ℝ r₁ p = c • fderiv ℝ r₂ p ∧
      ∀ v ∈ boundaryComplexTangent r₂ p,
        (TauCeti.leviForm r₁ p v v).re = c * (TauCeti.leviForm r₂ p v v).re := by
  obtain ⟨c, hc_pos, hfd⟩ := exists_pos_smul_fderiv_of_isDefiningFunctionAt h₁ h₂
  obtain ⟨ν, hν⟩ := TauCeti.surjective_of_ne_zero_clm h₂.fderiv_ne_zero 1
  have hν₁ : fderiv ℝ r₁ p (c⁻¹ • ν) = 1 := by
    rw [map_smul, hfd, smul_apply, hν, smul_eq_mul, smul_eq_mul, mul_one,
      inv_mul_cancel₀ hc_pos.ne']
  have hfd_inv : fderiv ℝ r₂ p = c⁻¹ • fderiv ℝ r₁ p := by
    rw [hfd, smul_smul, inv_mul_cancel₀ hc_pos.ne', one_smul]
  have hhess_eq : ∀ w : E, fderiv ℝ r₂ p w = 0 →
      fderiv ℝ (fderiv ℝ r₁) p w w = c * fderiv ℝ (fderiv ℝ r₂) p w w := fun w hw₂ ↦ by
    have hle₁ := hessian_le_mul_of_ker h₁ h₂ hν hfd hw₂
    have hle₂ := hessian_le_mul_of_ker h₂ h₁ hν₁ hfd_inv (by rw [hfd, smul_apply, hw₂, smul_zero])
    have hm := mul_le_mul_of_nonneg_left hle₂ hc_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul] at hm
    exact le_antisymm hle₁ hm
  refine ⟨c, hc_pos, hfd, fun v hv ↦ ?_⟩
  rcases mem_boundaryComplexTangent_iff.mp hv with ⟨hv0, hiv0⟩
  rw [TauCeti.re_leviForm_apply, TauCeti.re_leviForm_apply, hhess_eq v hv0, hhess_eq (I • v) hiv0]
  ring

/-- **Defining-function independence of Levi pseudoconvexity**: for *any* local $C^2$ defining
function `(U, r)` of `Ω` at `p`, `IsLeviPseudoconvexAt Ω p` holds iff the Levi form of `r` is
positive semidefinite on `boundaryComplexTangent r p`. -/
theorem isLeviPseudoconvexAt_iff_of_isDefiningFunctionAt {Ω U : Set E} {p : E} {r : E → ℝ}
    (hdef : IsDefiningFunctionAt Ω p U r) :
    IsLeviPseudoconvexAt Ω p ↔
      ∀ v ∈ boundaryComplexTangent r p, 0 ≤ (TauCeti.leviForm r p v v).re := by
  rw [isLeviPseudoconvexAt_iff]
  refine ⟨fun ⟨U₀, r₀, hdef₀, hlevi₀⟩ v hv ↦ ?_, fun h ↦ ⟨U, r, hdef, h⟩⟩
  obtain ⟨c, hc_pos, _, hrel⟩ := exists_pos_mul_re_leviForm_of_isDefiningFunctionAt hdef hdef₀
  have hv₀ : v ∈ boundaryComplexTangent r₀ p :=
    boundaryComplexTangent_eq_of_isDefiningFunctionAt hdef hdef₀ ▸ hv
  rw [hrel v hv₀]; exact mul_nonneg hc_pos.le (hlevi₀ v hv₀)

/-- **Defining-function independence of strict Levi pseudoconvexity**: for *any* local $C^2$
defining function `(U, r)` of `Ω` at `p`, `IsStrictlyPseudoconvexAt Ω p` holds iff the Levi form of
`r` is strictly positive on `boundaryComplexTangent r p \ {0}`. -/
theorem isStrictlyPseudoconvexAt_iff_of_isDefiningFunctionAt {Ω U : Set E} {p : E} {r : E → ℝ}
    (hdef : IsDefiningFunctionAt Ω p U r) :
    IsStrictlyPseudoconvexAt Ω p ↔
      ∀ v ∈ boundaryComplexTangent r p, v ≠ 0 → 0 < (TauCeti.leviForm r p v v).re := by
  rw [isStrictlyPseudoconvexAt_iff]
  refine ⟨fun ⟨U₀, r₀, hdef₀, hpos₀⟩ v hv hv0 ↦ ?_, fun h ↦ ⟨U, r, hdef, h⟩⟩
  obtain ⟨c, hc_pos, _, hrel⟩ := exists_pos_mul_re_leviForm_of_isDefiningFunctionAt hdef hdef₀
  have hv₀ : v ∈ boundaryComplexTangent r₀ p :=
    boundaryComplexTangent_eq_of_isDefiningFunctionAt hdef hdef₀ ▸ hv
  rw [hrel v hv₀]; exact mul_pos hc_pos (hpos₀ v hv₀ hv0)

private lemma frontier_inter_eq_zero_of_analytic_defining {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {Ω U : Set F} {r : F → ℝ} (hΩ : IsOpen Ω) (hUo : IsOpen U)
    (hr_an : AnalyticOnNhd ℝ r U) (hsub : Ω ∩ U = {z ∈ U | r z < 0}) :
    let U' : Set F := {z ∈ U | fderiv ℝ r z ≠ 0}
    IsOpen U' ∧ frontier Ω ∩ U' = {z ∈ U' | r z = 0} := by
  intro U'
  have hcont_fd : ContinuousOn (fun z ↦ fderiv ℝ r z) U :=
    fun z hz ↦ (hr_an z hz).fderiv.continuousAt.continuousWithinAt
  refine ⟨hcont_fd.isOpen_inter_preimage hUo isOpen_ne, ?_⟩
  ext z; simp only [mem_inter_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hz_cl, hz_not_int⟩, hzU, hfd⟩
    rw [hΩ.interior_eq] at hz_not_int
    have hle : r z ≤ 0 := by
      by_contra hgt; push Not at hgt
      have hpos_nhd : ∀ᶠ w in 𝓝 z, 0 < r w :=
        (hr_an z hzU).continuousAt.eventually (Ioi_mem_nhds hgt)
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem (hUo.mem_nhds hzU) hpos_nhd)
      obtain ⟨w, hwΩ, hw_dist⟩ := Metric.mem_closure_iff.mp hz_cl ε hε
      obtain ⟨hwU, hpos_w⟩ := hball (by simpa [dist_comm] using hw_dist)
      have hlt_w : r w < 0 := (show w ∈ {y ∈ U | r y < 0} from hsub ▸ ⟨hwΩ, hwU⟩).2
      change 0 < r w at hpos_w; linarith
    have hge : 0 ≤ r z := by
      by_contra hlt; push Not at hlt
      exact hz_not_int (show z ∈ Ω ∩ U from hsub.symm ▸ ⟨hzU, hlt⟩).1
    exact ⟨⟨hzU, hfd⟩, le_antisymm hle hge⟩
  · rintro ⟨⟨hzU, hfd⟩, hrz0⟩
    refine ⟨⟨?_, ?_⟩, hzU, hfd⟩
    · rw [Metric.mem_closure_iff]; intro ε hε
      obtain ⟨u, hu1⟩ := TauCeti.surjective_of_ne_zero_clm hfd (-1)
      let ray : ℝ → F := fun t ↦ z + t • u
      have h0_eq : ray 0 = z := by simp [ray]
      have hl : HasDerivAt ray u 0 := by
        simpa [ray] using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add z
      have hd : HasDerivAt (r ∘ ray) (-1) 0 := by
        have hc := HasFDerivAt.comp_hasDerivAt 0
          (h0_eq.symm ▸ (hr_an z hzU).differentiableAt.hasFDerivAt) hl
        rwa [h0_eq, hu1] at hc
      have hsl : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), slope (r ∘ ray) 0 t < 0 :=
        ((hasDerivAt_iff_tendsto_slope.mp hd).mono_left
          (nhdsWithin_mono 0 fun x hx ↦ (mem_Ioi.mp hx).ne')).eventually
          (Iio_mem_nhds (by norm_num : (-1 : ℝ) < 0))
      have hray_cont : Continuous ray := continuous_const.add (continuous_id.smul continuous_const)
      have hmemU : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ray t ∈ U :=
        nhdsWithin_le_nhds <|
          hray_cont.continuousAt.preimage_mem_nhds (h0_eq.symm ▸ hUo.mem_nhds hzU)
      have hball : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), dist z (ray t) < ε := by
        have ht0 : Tendsto (fun t : ℝ ↦ dist z (ray t)) (𝓝 (0 : ℝ)) (𝓝 0) := by
          simpa [h0_eq] using (tendsto_const_nhds (x := z)).dist (hray_cont.tendsto 0)
        exact nhdsWithin_le_nhds (ht0.eventually (Iio_mem_nhds hε))
      obtain ⟨t, ht_pos, hlt_sl, htU, ht_dist⟩ :=
        (eventually_mem_nhdsWithin.and (hsl.and (hmemU.and hball))).exists
      rw [mem_Ioi] at ht_pos
      rw [slope_def_field, Function.comp_apply, Function.comp_apply, h0_eq, hrz0, sub_zero,
        sub_zero, div_lt_iff₀ ht_pos, zero_mul] at hlt_sl
      exact ⟨ray t, (show ray t ∈ Ω ∩ U from hsub.symm ▸ ⟨htU, hlt_sl⟩).1, ht_dist⟩
    · rw [hΩ.interior_eq]; intro hzΩ
      have hlt : r z < 0 := (show z ∈ {y ∈ U | r y < 0} from hsub ▸ ⟨hzΩ, hzU⟩).2
      linarith

/-- **Real-analytic domain boundaries are CR hypersurfaces**: for every open subset
`Ω ⊆ (Fin n → ℂ) × ℂ` satisfying `HasRealAnalyticBoundary Ω` with `(frontier Ω).Nonempty`,
`frontier Ω` is a $(2n + 1)$-dimensional smooth real-analytic CR hypersurface. -/
theorem isRealAnalyticCRHypersurface_frontier {n : ℕ} {Ω : Set ((Fin n → ℂ) × ℂ)}
    (hΩ : HasRealAnalyticBoundary Ω) (hne : (frontier Ω).Nonempty) :
    TauCeti.IsRealAnalyticCRHypersurface n (frontier Ω) := by
  rw [TauCeti.isRealAnalyticCRHypersurface_iff_exists_definingFun]
  refine ⟨hne, fun p hp ↦ ?_⟩
  obtain ⟨U, r, hUo, hpU, hr_an, hfd, hsub⟩ := hΩ.2 p hp
  obtain ⟨hU'o, hfront⟩ := frontier_inter_eq_zero_of_analytic_defining hΩ.1 hUo hr_an hsub
  exact ⟨{z ∈ U | fderiv ℝ r z ≠ 0}, r, hU'o, ⟨hpU, hfd⟩, hr_an.mono fun _ hz ↦ hz.1, hfront, hfd⟩

/-- **Strict pseudoconvexity eliminates the CR Levi-degenerate locus**: if `Ω ⊆ (Fin n → ℂ) × ℂ`
has real-analytic boundary and is strictly Levi pseudoconvex at every boundary point, then
`PaperLib.crLeviDegenerateLocus (frontier Ω) = ∅`. -/
theorem crLeviDegenerateLocus_frontier_eq_empty {n : ℕ} {Ω : Set ((Fin n → ℂ) × ℂ)}
    (hΩ_an : HasRealAnalyticBoundary Ω) (hpsc : ∀ p ∈ frontier Ω, IsStrictlyPseudoconvexAt Ω p) :
    PaperLib.crLeviDegenerateLocus (frontier Ω) = ∅ := by
  ext p
  simp only [PaperLib.mem_crLeviDegenerateLocus_iff, mem_empty_iff_false, iff_false, not_and,
    Classical.not_not]
  intro hp
  obtain ⟨U, r, hUo, hpU, hr_an, hfd, hsub⟩ := hΩ_an.2 p hp
  obtain ⟨hU'o, hfront⟩ := frontier_inter_eq_zero_of_analytic_defining hΩ_an.1 hUo hr_an hsub
  let U' : Set ((Fin n → ℂ) × ℂ) := {z ∈ U | fderiv ℝ r z ≠ 0}
  have hpU' : p ∈ U' := ⟨hpU, hfd⟩
  have hr_c2 : ContDiffOn ℝ 2 r U' := fun z hz ↦
    ((hr_an z hz.1).contDiffAt.of_le le_top).contDiffWithinAt
  have hsub' : Ω ∩ U' = {z ∈ U' | r z < 0} := by
    ext z; have hz := Set.ext_iff.mp hsub z
    simp only [mem_inter_iff, mem_ofPred_eq, U'] at hz ⊢
    exact ⟨fun ⟨hzΩ, hzU, hfdz⟩ ↦ ⟨⟨hzU, hfdz⟩, (hz.mp ⟨hzΩ, hzU⟩).2⟩,
      fun ⟨⟨hzU, hfdz⟩, hrz⟩ ↦ ⟨(hz.mpr ⟨hzU, hrz⟩).1, hzU, hfdz⟩⟩
  have hdef : IsDefiningFunctionAt Ω p U' r := ⟨hU'o, hp, hpU', hr_c2, hsub', hfront, hfd⟩
  have hrp : r p = 0 := hdef.apply_eq_zero
  have hpos := (isStrictlyPseudoconvexAt_iff_of_isDefiningFunctionAt hdef).mp (hpsc p hp)
  refine ⟨U', r, hU'o, hpU', hr_an.mono fun _ hz ↦ hz.1, hfront, hrp, hfd, ?_⟩
  rw [← boundaryComplexTangent_eq_ker_extendRCLike r p]; intro v hv hall; by_contra hv0
  have hpos_v := hpos v hv hv0
  rw [hall v hv, zero_re] at hpos_v; exact lt_irrefl 0 hpos_v

end DefiningFunctionInvariance

end PaperLib.Complex

namespace PaperLib.CRGeometry

section BoundaryPseudohermitian

/-- **Tanaka Osculating Boundary CR Lie–Rinehart Algebra** `H_p ⊕ ℝ ζ_p` attached to `r : E → ℝ` at
`p : E` on a complex normed space `E`. -/
@[ext (iff := false)]
structure BoundaryTangentCR {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (r : E → ℝ) (p : E) where
  /-- Horizontal tangent component in `PaperLib.Complex.boundaryComplexTangent r p`. -/
  horiz : Complex.boundaryComplexTangent r p
  /-- Characteristic Reeb scalar component in `ℝ`. -/
  reeb : ℝ

namespace BoundaryTangentCR
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {r : E → ℝ} {p : E}

/-- Zero element of `BoundaryTangentCR r p`. -/
instance instZero : Zero (BoundaryTangentCR r p) := ⟨⟨0, 0⟩⟩

/-- Componentwise addition on `BoundaryTangentCR r p`. -/
instance instAdd : Add (BoundaryTangentCR r p) := ⟨fun u v ↦ ⟨u.horiz + v.horiz, u.reeb + v.reeb⟩⟩

/-- Componentwise negation on `BoundaryTangentCR r p`. -/
instance instNeg : Neg (BoundaryTangentCR r p) := ⟨fun u ↦ ⟨-u.horiz, -u.reeb⟩⟩

/-- Componentwise subtraction on `BoundaryTangentCR r p`. -/
instance instSub : Sub (BoundaryTangentCR r p) := ⟨fun u v ↦ ⟨u.horiz - v.horiz, u.reeb - v.reeb⟩⟩

/-- Real scalar multiplication on `BoundaryTangentCR r p`. -/
instance instSMulReal : SMul ℝ (BoundaryTangentCR r p) := ⟨fun c u ↦ ⟨c • u.horiz, c * u.reeb⟩⟩

@[simp, grind =] theorem zero_horiz : (0 : BoundaryTangentCR r p).horiz = 0 := rfl

@[simp, grind =] theorem zero_reeb : (0 : BoundaryTangentCR r p).reeb = 0 := rfl

@[simp, grind =] theorem add_horiz (u v : BoundaryTangentCR r p) :
    (u + v).horiz = u.horiz + v.horiz := rfl

@[simp, grind =] theorem add_reeb (u v : BoundaryTangentCR r p) :
    (u + v).reeb = u.reeb + v.reeb := rfl

@[simp, grind =] theorem neg_horiz (u : BoundaryTangentCR r p) : (-u).horiz = -u.horiz := rfl

@[simp, grind =] theorem neg_reeb (u : BoundaryTangentCR r p) : (-u).reeb = -u.reeb := rfl

@[simp, grind =] theorem sub_horiz (u v : BoundaryTangentCR r p) :
    (u - v).horiz = u.horiz - v.horiz := rfl

@[simp, grind =] theorem sub_reeb (u v : BoundaryTangentCR r p) :
    (u - v).reeb = u.reeb - v.reeb := rfl

@[simp, grind =] theorem smul_horiz (c : ℝ) (u : BoundaryTangentCR r p) :
    (c • u).horiz = c • u.horiz := rfl

@[simp, grind =] theorem smul_reeb (c : ℝ) (u : BoundaryTangentCR r p) :
    (c • u).reeb = c * u.reeb := rfl

/-- Additive commutative group structure on `BoundaryTangentCR r p`. -/
instance instAddCommGroup : AddCommGroup (BoundaryTangentCR r p) where
  add_assoc _ _ _ := BoundaryTangentCR.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := BoundaryTangentCR.ext (zero_add _) (zero_add _)
  add_zero _ := BoundaryTangentCR.ext (add_zero _) (add_zero _)
  nsmul := nsmulRec; zsmul := zsmulRec
  neg_add_cancel _ := BoundaryTangentCR.ext (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg _ _ := BoundaryTangentCR.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  add_comm _ _ := BoundaryTangentCR.ext (add_comm _ _) (add_comm _ _)

/-- Real vector-space structure on `BoundaryTangentCR r p`. -/
instance instModuleReal : Module ℝ (BoundaryTangentCR r p) where
  one_smul _ := BoundaryTangentCR.ext (one_smul ℝ _) (one_mul _)
  mul_smul _ _ _ := BoundaryTangentCR.ext (mul_smul _ _ _) (mul_assoc _ _ _)
  smul_zero _ := BoundaryTangentCR.ext (smul_zero _) (mul_zero _)
  smul_add _ _ _ := BoundaryTangentCR.ext (smul_add _ _ _) (mul_add _ _ _)
  add_smul _ _ _ := BoundaryTangentCR.ext (add_smul _ _ _) (right_distrib _ _ _)
  zero_smul _ := BoundaryTangentCR.ext (zero_smul ℝ _) (zero_mul _)

/-- Two-step nilpotent CR Lie bracket on `BoundaryTangentCR r p`. -/
instance instBracket : Bracket (BoundaryTangentCR r p) (BoundaryTangentCR r p) where
  bracket u v := ⟨0, -((TauCeti.leviForm r p (u.horiz : E) (v.horiz : E)).im -
    (TauCeti.leviForm r p (v.horiz : E) (u.horiz : E)).im)⟩

@[simp, grind =] theorem bracket_horiz (u v : BoundaryTangentCR r p) : ⁅u, v⁆.horiz = 0 := rfl

@[simp, grind =] theorem bracket_reeb (u v : BoundaryTangentCR r p) : ⁅u, v⁆.reeb =
    -((TauCeti.leviForm r p (u.horiz : E) (v.horiz : E)).im -
      (TauCeti.leviForm r p (v.horiz : E) (u.horiz : E)).im) := rfl

private lemma leviForm_real_smul_re_im (c : ℝ) (x y : E) :
    ((TauCeti.leviForm r p (c • x) y).re = c * (TauCeti.leviForm r p x y).re ∧
     (TauCeti.leviForm r p x (c • y)).re = c * (TauCeti.leviForm r p x y).re) ∧
    ((TauCeti.leviForm r p (c • x) y).im = c * (TauCeti.leviForm r p x y).im ∧
     (TauCeti.leviForm r p x (c • y)).im = c * (TauCeti.leviForm r p x y).im) := by
  rw [← Complex.coe_smul c x, ← Complex.coe_smul c y, map_smulₛₗ, LinearMap.smul_apply, map_smul]
  simp [smul_eq_mul]

private lemma leviForm_I_I_eq (x y : E) :
    TauCeti.leviForm r p (Complex.I • x) (Complex.I • y) = TauCeti.leviForm r p x y := by
  rw [map_smul, map_smulₛₗ, LinearMap.smul_apply]; simp [smul_eq_mul, ← mul_assoc]

private lemma leviForm_I_left_re (x y : E) :
    (TauCeti.leviForm r p (Complex.I • x) y).re = (TauCeti.leviForm r p x y).im := by
  rw [map_smulₛₗ, LinearMap.smul_apply]; simp [smul_eq_mul]

/-- Two-step nilpotent `LieRing` instance on `BoundaryTangentCR r p`. -/
instance instLieRing : LieRing (BoundaryTangentCR r p) where
  add_lie _ _ _ := BoundaryTangentCR.ext (by simp) (by
    simp only [add_reeb, bracket_reeb, add_horiz, Submodule.coe_add, map_add, LinearMap.add_apply,
      Complex.add_im]; ring)
  lie_add _ _ _ := BoundaryTangentCR.ext (by simp) (by
    simp only [add_reeb, bracket_reeb, add_horiz, Submodule.coe_add, map_add, LinearMap.add_apply,
      Complex.add_im]; ring)
  lie_self _ := BoundaryTangentCR.ext (by simp) (by simp)
  leibniz_lie _ _ _ := BoundaryTangentCR.ext (by simp) (by simp)

/-- Real `LieAlgebra` instance on `BoundaryTangentCR r p`. -/
instance instLieAlgebra : LieAlgebra ℝ (BoundaryTangentCR r p) where
  lie_smul c u v := BoundaryTangentCR.ext (by simp) (by
    simp only [bracket_reeb, smul_horiz, Submodule.coe_smul_of_tower, smul_reeb,
      (leviForm_real_smul_re_im c (u.horiz : E) (v.horiz : E)).2.2,
      (leviForm_real_smul_re_im c (v.horiz : E) (u.horiz : E)).2.1]; ring)

/-- Trivial `LieRingModule` action of `BoundaryTangentCR r p` on `ℝ`. -/
instance instLieRingModuleReal : LieRingModule (BoundaryTangentCR r p) ℝ where
  bracket _ _ := 0; add_lie _ _ _ := (add_zero 0).symm
  lie_add _ _ _ := (add_zero 0).symm; leibniz_lie _ _ _ := (add_zero 0).symm

@[simp] theorem bracket_real (u : BoundaryTangentCR r p) (c : ℝ) : ⁅u, c⁆ = 0 := rfl

/-- Trivial `LieModule` action of `BoundaryTangentCR r p` on `ℝ`. -/
instance instLieModuleReal : LieModule ℝ (BoundaryTangentCR r p) ℝ where
  smul_lie _ _ _ := by simp
  lie_smul _ _ _ := by simp

/-- `LieRinehartRing` instance on `(ℝ, BoundaryTangentCR r p)`. -/
instance instLieRinehartRing : LieRinehartRing ℝ (BoundaryTangentCR r p) where
  lie_smul_eq_mul' _ _ _ := by simp
  leibniz_mul_right' _ _ _ := by simp
  leibniz_smul_right' _ _ _ := BoundaryTangentCR.ext (by simp) (by simp)

/-- `LieRinehartAlgebra ℝ ℝ` instance on `BoundaryTangentCR r p`. -/
instance instLieRinehartAlgebra : LieRinehartAlgebra ℝ ℝ (BoundaryTangentCR r p) where
end BoundaryTangentCR
end BoundaryPseudohermitian

section InducedStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **Induced Boundary Pseudohermitian Structure**: at any point `p : E` where `r : E → ℝ` is
$C^2$, `Complex.I` on `PaperLib.Complex.boundaryComplexTangent r p` and `TauCeti.leviForm r p`
induce a canonical `TauCeti.Pseudohermitian` structure on `BoundaryTangentCR r p`. -/
def boundaryPseudohermitian {r : E → ℝ} {p : E} (hr : ContDiffAt ℝ 2 r p) :
    Pseudohermitian ℝ ℝ (BoundaryTangentCR r p) where
  θ := { toFun := BoundaryTangentCR.reeb, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  ζ := ⟨0, 1⟩
  J :=
    { toFun := fun u ↦ ⟨Complex.I • u.horiz, 0⟩
      map_add' := fun u v ↦ BoundaryTangentCR.ext (smul_add Complex.I u.horiz v.horiz) (by simp)
      map_smul' := fun c u ↦ BoundaryTangentCR.ext
        (by
          change Complex.I • (c • u.horiz) = c • (Complex.I • u.horiz)
          ext; simp only [Submodule.coe_smul_of_tower]
          rw [← Complex.coe_smul c, ← Complex.coe_smul c, smul_comm])
        (by simp) }
  g := LinearMap.mk₂ ℝ
    (fun u v ↦ (TauCeti.leviForm r p (u.horiz : E) (v.horiz : E)).re + u.reeb * v.reeb)
    (fun _ _ _ ↦ by
      simp only [BoundaryTangentCR.add_horiz, BoundaryTangentCR.add_reeb, Submodule.coe_add,
        map_add, LinearMap.add_apply, Complex.add_re]; ring)
    (fun c u v ↦ by
      simp only [BoundaryTangentCR.smul_horiz, BoundaryTangentCR.smul_reeb,
        Submodule.coe_smul_of_tower,
        (BoundaryTangentCR.leviForm_real_smul_re_im c (u.horiz : E) (v.horiz : E)).1.1]; ring)
    (fun _ _ _ ↦ by
      simp only [BoundaryTangentCR.add_horiz, BoundaryTangentCR.add_reeb, Submodule.coe_add,
        map_add, Complex.add_re]; ring)
    (fun c u v ↦ by
      simp only [BoundaryTangentCR.smul_horiz, BoundaryTangentCR.smul_reeb,
        Submodule.coe_smul_of_tower,
        (BoundaryTangentCR.leviForm_real_smul_re_im c (u.horiz : E) (v.horiz : E)).1.2]; ring)
  θ_ζ := rfl
  J_ζ := BoundaryTangentCR.ext (smul_zero Complex.I) rfl
  J_apply_J _ := BoundaryTangentCR.ext (by simp [smul_smul]) (by simp)
  g_symm u v := by
    dsimp only [LinearMap.mk₂_apply]
    have hre : (TauCeti.leviForm r p (v.horiz : E) (u.horiz : E)).re =
        (TauCeti.leviForm r p (u.horiz : E) (v.horiz : E)).re := by
      simpa using (congrArg Complex.re ((TauCeti.isSymm_leviForm hr).eq _ _)).symm
    rw [hre]; ring
  g_ζ _ := by simp
  g_J_J u v := by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.mk₂_apply]
    change (TauCeti.leviForm r p (Complex.I • (u.horiz : E)) (Complex.I • (v.horiz : E))).re +
      0 * 0 = (TauCeti.leviForm r p (u.horiz : E) (v.horiz : E)).re + u.reeb * v.reeb -
        u.reeb * v.reeb
    rw [BoundaryTangentCR.leviForm_I_I_eq]; ring
  dθ_eq u v := by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.mk₂_apply]
    rw [BoundaryTangentCR.bracket_real, BoundaryTangentCR.bracket_real, sub_self, zero_sub,
      BoundaryTangentCR.bracket_reeb, neg_neg]
    have him : (TauCeti.leviForm r p (v.horiz : E) (u.horiz : E)).im =
        -(TauCeti.leviForm r p (u.horiz : E) (v.horiz : E)).im := by
      simpa using (congrArg Complex.im ((TauCeti.isSymm_leviForm hr).eq _ _)).symm
    change _ = 2 * ((TauCeti.leviForm r p (Complex.I • (u.horiz : E)) (v.horiz : E)).re +
      0 * v.reeb)
    rw [him, BoundaryTangentCR.leviForm_I_left_re]; ring

@[simp, grind =] theorem boundaryPseudohermitian_θ {r : E → ℝ} {p : E} (hr : ContDiffAt ℝ 2 r p)
    (u : BoundaryTangentCR r p) : (boundaryPseudohermitian hr).θ u = u.reeb := by rfl

@[simp, grind =] theorem boundaryPseudohermitian_ζ {r : E → ℝ} {p : E} (hr : ContDiffAt ℝ 2 r p) :
    (boundaryPseudohermitian hr).ζ = ⟨0, 1⟩ := by rfl

@[simp, grind =] theorem boundaryPseudohermitian_J {r : E → ℝ} {p : E} (hr : ContDiffAt ℝ 2 r p)
    (u : BoundaryTangentCR r p) :
    (boundaryPseudohermitian hr).J u = ⟨Complex.I • u.horiz, 0⟩ := by rfl

@[simp, grind =] theorem boundaryPseudohermitian_g {r : E → ℝ} {p : E} (hr : ContDiffAt ℝ 2 r p)
    (u v : BoundaryTangentCR r p) : (boundaryPseudohermitian hr).g u v =
      (TauCeti.leviForm r p (u.horiz : E) (v.horiz : E)).re + u.reeb * v.reeb := by rfl

/-- Canonical flat Tanaka–Webster connection on `BoundaryTangentCR r p`. -/
def boundaryWebsterConn (r : E → ℝ) (p : E) :
    Connection ℝ ℝ (BoundaryTangentCR r p) (BoundaryTangentCR r p) where
  toLinearMap := 0; map_smul_left' c _ _ := (smul_zero c).symm; leibniz' _ _ _ := by simp

@[simp, grind =] theorem boundaryWebsterConn_apply (r : E → ℝ) (p : E)
    (u v : BoundaryTangentCR r p) : boundaryWebsterConn r p u v = 0 := by rfl

private lemma torsion_boundaryWebsterConn_ζ {r : E → ℝ} {p : E} (hr : ContDiffAt ℝ 2 r p)
    (X : BoundaryTangentCR r p) :
    TauCeti.torsion (boundaryWebsterConn r p) (boundaryPseudohermitian hr).ζ X = 0 :=
  BoundaryTangentCR.ext (by simp [TauCeti.torsion_apply]) (by simp [TauCeti.torsion_apply])

/-- `boundaryWebsterConn r p` satisfies the Tanaka–Webster axioms for `boundaryPseudohermitian hr`.
-/
theorem isWebsterConnection_boundaryWebsterConn {r : E → ℝ} {p : E} (hr : ContDiffAt ℝ 2 r p) :
    (boundaryPseudohermitian hr).IsWebsterConnection (boundaryWebsterConn r p) where
  covDeriv_ζ _ := rfl; covDeriv_J _ _ := (map_zero _).symm; covDeriv_θ _ _ := rfl
  covDeriv_g _ _ _ := by simp
  torsion_horiz u v _ _ := by
    have him : (TauCeti.leviForm r p (v.horiz : E) (u.horiz : E)).im =
        -(TauCeti.leviForm r p (u.horiz : E) (v.horiz : E)).im := by
      simpa using (congrArg Complex.im ((TauCeti.isSymm_leviForm hr).eq _ _)).symm
    apply BoundaryTangentCR.ext
    · simp [TauCeti.torsion_apply, Pseudohermitian.Ω_apply]
    · simp only [TauCeti.torsion_apply, boundaryWebsterConn_apply, sub_zero, zero_sub,
        BoundaryTangentCR.neg_reeb, BoundaryTangentCR.bracket_reeb, Pseudohermitian.Ω_apply,
        boundaryPseudohermitian_J, boundaryPseudohermitian_g, boundaryPseudohermitian_ζ,
        BoundaryTangentCR.smul_reeb, mul_one, zero_mul, add_zero]
      change - -((TauCeti.leviForm r p (u.horiz : E) (v.horiz : E)).im -
        (TauCeti.leviForm r p (v.horiz : E) (u.horiz : E)).im) =
        2 * (TauCeti.leviForm r p (Complex.I • (u.horiz : E)) (v.horiz : E)).re
      rw [him, BoundaryTangentCR.leviForm_I_left_re]; ring
  torsion_ζ_horiz _ _ := by rw [torsion_boundaryWebsterConn_ζ, map_zero]
  torsion_ζ_symm _ _ _ _ := by
    rw [torsion_boundaryWebsterConn_ζ, torsion_boundaryWebsterConn_ζ]; simp
  torsion_ζ_antiJ _ _ _ _ := by
    rw [torsion_boundaryWebsterConn_ζ, torsion_boundaryWebsterConn_ζ]; simp

/-- Every induced boundary pseudohermitian structure `boundaryPseudohermitian hr` is formally
CR-integrable. -/
theorem isIntegrable_boundaryPseudohermitian {r : E → ℝ} {p : E} (hr : ContDiffAt ℝ 2 r p) :
    (boundaryPseudohermitian hr).IsIntegrable :=
  isIntegrable_of_isWebsterConnection (isWebsterConnection_boundaryWebsterConn hr)

/-- Canonical intrinsic `CRStructure` extracted from `boundaryPseudohermitian hr`. -/
@[expose] def boundaryCRStructure {r : E → ℝ} {p : E} (hr : ContDiffAt ℝ 2 r p) :
    CRStructure ℝ ℝ (BoundaryTangentCR r p) :=
  CRStructure.ofPseudohermitian (boundaryPseudohermitian hr)
    (isIntegrable_boundaryPseudohermitian hr)

/-- **Cross-Shard Strict Pseudoconvexity Equivalence**: for any local $C^2$ defining function
`(U, r)` of `Ω ⊆ E` at `p ∈ frontier Ω`, `PaperLib.CRGeometry.IsStrictlyPseudoconvex` on
`boundaryPseudohermitian hr` is equivalent to `PaperLib.Complex.IsStrictlyPseudoconvexAt Ω p`. -/
theorem isStrictlyPseudoconvex_boundaryPseudohermitian_iff {Ω U : Set E} {p : E} {r : E → ℝ}
    (hdef : Complex.IsDefiningFunctionAt Ω p U r)
    (hr : ContDiffAt ℝ 2 r p := hdef.contDiffOn.contDiffAt (hdef.isOpen.mem_nhds hdef.mem_nhd)) :
    IsStrictlyPseudoconvex (boundaryPseudohermitian hr) ↔ Complex.IsStrictlyPseudoconvexAt Ω p := by
  rw [isStrictlyPseudoconvex_iff, Complex.isStrictlyPseudoconvexAt_iff_of_isDefiningFunctionAt hdef]
  constructor
  · intro hcr v hv hv0
    let u : BoundaryTangentCR r p := ⟨⟨v, hv⟩, 0⟩
    have hu0 : u ≠ 0 := fun h0 ↦ hv0 (congrArg (fun x : BoundaryTangentCR r p ↦ (x.horiz : E)) h0)
    simpa [u] using hcr u rfl hu0
  · rintro hdom ⟨⟨v, hv⟩, t⟩ ht hne
    rw [boundaryPseudohermitian_θ] at ht; subst ht
    have hv0 : v ≠ 0 := fun h0 ↦ hne (by subst h0; rfl)
    simpa using hdom v hv hv0

end InducedStructure
section BallAndShellWitnesses

/-- Underlying real inner product space induced by a complex inner product space. -/
local instance instRealInnerProductSpace {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] : InnerProductSpace ℝ F := InnerProductSpace.rclikeToReal ℂ F

/-- **Positive Boundary CR Witness on Hilbert Balls**: at every boundary point
`p ∈ Metric.sphere c R` (`0 < R`), `z ↦ ‖z - c‖ ^ 2 - R ^ 2` induces a strictly pseudoconvex
pseudohermitian structure on `BoundaryTangentCR`. -/
theorem isStrictlyPseudoconvex_boundaryPseudohermitian_ball {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (c : E) {R : ℝ} (hR : 0 < R) {p : E} (hp : p ∈ Metric.sphere c R)
    (hr : ContDiffAt ℝ 2 (fun z : E ↦ ‖z - c‖ ^ 2 - R ^ 2) p :=
      (((contDiff_norm_sq ℝ (E := E)).comp (contDiff_id.sub contDiff_const)).sub
        contDiff_const).contDiffAt.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))) :
    IsStrictlyPseudoconvex (boundaryPseudohermitian hr) := by
  let r : E → ℝ := fun z ↦ ‖z - c‖ ^ 2 - R ^ 2
  have hr_smooth : ContDiff ℝ (⊤ : ℕ∞) r :=
    ((contDiff_norm_sq ℝ (E := E)).comp (contDiff_id.sub contDiff_const)).sub contDiff_const
  have hfront : frontier (Metric.ball c R) = Metric.sphere c R := frontier_ball c hR.ne'
  have hp_front : p ∈ frontier (Metric.ball c R) := hfront.symm ▸ hp
  have hp_norm : ‖p - c‖ = R := by simpa [mem_sphere_iff_norm] using hp
  have hdef : Complex.IsDefiningFunctionAt (Metric.ball c R) p Set.univ r := by
    refine ⟨isOpen_univ, hp_front, mem_univ p,
      hr_smooth.contDiffOn.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞)), ?_, ?_, ?_⟩
    · ext z
      simp only [inter_univ, mem_ball, dist_eq_norm, Set.mem_ofPred_eq, mem_univ, true_and, r,
        sub_lt_zero]
      exact (sq_lt_sq₀ (norm_nonneg _) hR.le).symm
    · ext z; rw [hfront]
      simp only [inter_univ, mem_sphere_iff_norm, Set.mem_ofPred_eq, mem_univ, true_and, r,
        sub_eq_zero]
      exact (sq_eq_sq₀ (norm_nonneg _) hR.le).symm
    · intro h0
      have hd : HasFDerivAt r _ p :=
        (((hasFDerivAt_id p (𝕜 := ℝ)).sub_const c).norm_sq).sub_const (R ^ 2)
      have hself : fderiv ℝ r p (p - c) = 2 * ‖p - c‖ ^ 2 := by
        rw [hd.fderiv]
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, id_eq,
          smul_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq, nsmul_eq_mul,
          Nat.cast_ofNat]
      rw [h0, zero_apply, hp_norm] at hself; nlinarith
  exact (isStrictlyPseudoconvex_boundaryPseudohermitian_iff hdef hr).mpr
    ((Complex.isStrictlyPseudoconvexDomain_iff.mp
      (Complex.isStrictlyPseudoconvexDomain_ball c hR)).2.2.2 p hp_front)

/-- **Negative Boundary CR Witness on Hartogs Spherical Shells**: for `2 ≤ Module.finrank ℂ E` and
`0 < r₀ < R`, no local $C^2$ defining function of `Metric.ball 0 R \ Metric.closedBall 0 r₀` at an
inner boundary point `p ∈ Metric.sphere 0 r₀` induces a strictly pseudoconvex structure. -/
theorem not_isStrictlyPseudoconvex_boundaryPseudohermitian_shell {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (hdim : 2 ≤ Module.finrank ℂ E)
    {r₀ R : ℝ} (hr₀ : 0 < r₀) (hrR : r₀ < R) {p : E} (hp : p ∈ Metric.sphere (0 : E) r₀)
    {U : Set E} {ρ : E → ℝ}
    (hdef : Complex.IsDefiningFunctionAt (Metric.ball (0 : E) R \ Metric.closedBall (0 : E) r₀)
      p U ρ)
    (hρ : ContDiffAt ℝ 2 ρ p := hdef.contDiffOn.contDiffAt (hdef.isOpen.mem_nhds hdef.mem_nhd)) :
    ¬ IsStrictlyPseudoconvex (boundaryPseudohermitian hρ) := fun hcr ↦
  Complex.not_isLeviPseudoconvexAt_sphericalShell_inner hdim hr₀ hrR hp
    ((isStrictlyPseudoconvex_boundaryPseudohermitian_iff hdef hρ).mp hcr).isLeviPseudoconvexAt

end BallAndShellWitnesses

section CayleySzegoBridge

/-- Packing `(Z, W) ∈ (Fin n → ℂ) × ℂ` into `EuclideanSpace ℂ (Fin (n + 1))` via `Fin.snoc`. -/
@[expose] def snocEuclidean (n : ℕ) (q : (Fin n → ℂ) × ℂ) : EuclideanSpace ℂ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.snoc q.1 q.2)

@[simp, grind =]
theorem norm_sq_snocEuclidean {n : ℕ} (q : (Fin n → ℂ) × ℂ) :
    ‖snocEuclidean n q‖ ^ 2 = (∑ j : Fin n, ‖q.1 j‖ ^ 2) + ‖q.2‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]; simp [snocEuclidean]

/-- **Cayley–Heisenberg–Szegő Transformation Identity**: for `p, q ∈ heisenbergPseudosphere n 0`,
`1 - ⟪cayleyToSphere n q, cayleyToSphere n p⟫` transforms into
`-2 * I * heisenbergSzegoPhase (fun _ ↦ 2) (p.1, -p.2.re) (q.1, -q.2.re)` divided by
`(p.2 + I) * (conj q.2 - I)`. -/
theorem one_sub_inner_cayleyToSphere_eq {n : ℕ} {p q : (Fin n → ℂ) × ℂ}
    (hp : p ∈ heisenbergPseudosphere n 0) (hq : q ∈ heisenbergPseudosphere n 0) :
    1 - inner ℂ (snocEuclidean n (cayleyToSphere n q)) (snocEuclidean n (cayleyToSphere n p)) =
      -2 * Complex.I * Complex.heisenbergSzegoPhase (fun _ : Fin n ↦ (2 : ℝ))
        (p.1, -p.2.re) (q.1, -q.2.re) / ((p.2 + Complex.I) * (conj q.2 - Complex.I)) := by
  have hp_den : p.2 + Complex.I ≠ 0 := add_I_ne_zero_of_mem_heisenbergPseudosphere hp
  have hq_den : q.2 + Complex.I ≠ 0 := add_I_ne_zero_of_mem_heisenbergPseudosphere hq
  have hqc_den : conj q.2 - Complex.I ≠ 0 := by
    have h : conj (q.2 + Complex.I) = conj q.2 - Complex.I := by
      simp only [map_add, Complex.conj_I, sub_eq_add_neg]
    rw [← h]; exact (map_ne_zero _).mpr hq_den
  have him_eq : ∀ {r : (Fin n → ℂ) × ℂ}, r ∈ heisenbergPseudosphere n 0 →
      r.2.im = ∑ j : Fin n, ‖r.1 j‖ ^ 2 := fun {r} hr ↦ by
    rw [mem_heisenbergPseudosphere_iff] at hr
    have him0 := congrArg Complex.im hr
    have hsum : (∑ j : Fin n, heisenbergSign 0 j * r.1 j * star (r.1 j)) =
        (((∑ j : Fin n, ‖r.1 j‖ ^ 2 : ℝ)) : ℂ) := by
      push_cast; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [heisenbergSign_zero, one_mul, Complex.star_def, Complex.mul_conj']
    rw [hsum] at him0
    simp only [Complex.add_im, Complex.star_def, Complex.conj_im, Complex.mul_im,
      Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im] at him0
    linarith
  have hp_im := him_eq hp; have hq_im := him_eq hq
  have hc1 : ∀ r : (Fin n → ℂ) × ℂ, ∀ j : Fin n,
      (cayleyToSphere n r).1 j = 2 * Complex.I * r.1 j / (r.2 + Complex.I) := fun _ _ ↦ rfl
  have hc2 : ∀ r : (Fin n → ℂ) × ℂ,
      (cayleyToSphere n r).2 = (r.2 - Complex.I) / (r.2 + Complex.I) := fun _ ↦ rfl
  have hinner : inner ℂ (snocEuclidean n (cayleyToSphere n q))
      (snocEuclidean n (cayleyToSphere n p)) =
      ((4 * ∑ j : Fin n, conj (q.1 j) * p.1 j) + (conj q.2 + Complex.I) * (p.2 - Complex.I)) /
        ((p.2 + Complex.I) * (conj q.2 - Complex.I)) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_castSucc]
    simp only [snocEuclidean, WithLp.ofLp_toLp, Pi.star_apply, Fin.snoc_castSucc, Fin.snoc_last,
      hc1, hc2, Complex.star_def]
    have hsum_eq : (∑ i : Fin n, (2 * Complex.I * p.1 i / (p.2 + Complex.I)) *
        conj (2 * Complex.I * q.1 i / (q.2 + Complex.I))) =
        (4 * ∑ i : Fin n, conj (q.1 i) * p.1 i) / ((p.2 + Complex.I) * (conj q.2 - Complex.I)) := by
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [map_div₀, map_mul, map_add, Complex.conj_I, map_ofNat, ← sub_eq_add_neg]
      rw [div_mul_div_comm]; congr 1
      calc (2 * Complex.I * p.1 j) * (2 * -Complex.I * conj (q.1 j))
          = -4 * (Complex.I * Complex.I) * (conj (q.1 j) * p.1 j) := by ring
        _ = 4 * (conj (q.1 j) * p.1 j) := by simp
    have hlast_eq : ((p.2 - Complex.I) / (p.2 + Complex.I)) *
        conj ((q.2 - Complex.I) / (q.2 + Complex.I)) =
        ((conj q.2 + Complex.I) * (p.2 - Complex.I)) /
          ((p.2 + Complex.I) * (conj q.2 - Complex.I)) := by
      simp only [map_div₀, map_sub, map_add, Complex.conj_I, sub_neg_eq_add, ← sub_eq_add_neg]
      rw [div_mul_div_comm]; congr 1; ring
    rw [hsum_eq, hlast_eq, add_div]
  rw [hinner, one_sub_div (mul_ne_zero hp_den hqc_den)]
  congr 1
  have hphase : Complex.heisenbergSzegoPhase (fun _ : Fin n ↦ (2 : ℝ))
      (p.1, -p.2.re) (q.1, -q.2.re) =
      p.2 - conj q.2 - 2 * Complex.I * ∑ j : Fin n, conj (q.1 j) * p.1 j := by
    apply Complex.ext
    · rw [Complex.re_heisenbergSzegoPhase]
      dsimp only
      have hsum_im : (∑ j : Fin n, (2 : ℝ) * (p.1 j * conj (q.1 j)).im) =
          2 * ∑ j : Fin n, (conj (q.1 j) * p.1 j).im := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm (p.1 j)]
      rw [hsum_im]
      simp only [Complex.sub_re, Complex.conj_re, Complex.mul_re, Complex.mul_im,
        Complex.re_ofNat, Complex.im_ofNat, Complex.I_re, Complex.I_im, Complex.im_sum]
      ring
    · rw [Complex.im_heisenbergSzegoPhase]
      dsimp only
      have hnorm_sum : (∑ j : Fin n, (2 : ℝ) * ‖p.1 j - q.1 j‖ ^ 2) =
          2 * ((∑ j : Fin n, ‖p.1 j‖ ^ 2) + (∑ j : Fin n, ‖q.1 j‖ ^ 2) -
            2 * ∑ j : Fin n, (conj (q.1 j) * p.1 j).re) := by
        rw [← Finset.mul_sum]; congr 1
        rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_sub,
          Complex.normSq_apply, Complex.normSq_apply]
        simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
      rw [hnorm_sum]
      simp only [Complex.sub_im, Complex.conj_im, hp_im, hq_im, Complex.mul_im,
        Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.I_re, Complex.I_im,
        Complex.re_sum]
      ring
  rw [hphase]
  have hII : (-2 * Complex.I) * (-2 * Complex.I) = (-4 : ℂ) := by
    calc (-2 * Complex.I) * (-2 * Complex.I) = 4 * (Complex.I * Complex.I) := by ring
      _ = -4 := by simp
  linear_combination -(∑ j : Fin n, conj (q.1 j) * p.1 j) * hII

end CayleySzegoBridge

end PaperLib.CRGeometry

/-! ### 2. Kohn Tangential $\bar{\partial}_b$-Complex, Minimal-Norm Solutions, and Sphere Szegő -/

namespace PaperLib.LinearPMap

open _root_.LinearPMap

section KohnDbarB

variable {H₀ H₁ : Type*}
  [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]

/-- **Degree-Zero Kohn Tangential Box-b Laplacian** `□_b^{(0)} := dbarB† ∘ dbarB`. -/
def kohnBoxBZero (dbarB : H₀ →ₗ.[ℂ] H₁) : H₀ →ₗ.[ℂ] H₀ :=
  gaffneyLaplacian (0 : H₀ →ₗ.[ℂ] H₀) dbarB

/-- Definitional unfolding of `PaperLib.LinearPMap.kohnBoxBZero`. -/
theorem kohnBoxBZero_def (dbarB : H₀ →ₗ.[ℂ] H₁) :
    kohnBoxBZero dbarB = gaffneyLaplacian (0 : H₀ →ₗ.[ℂ] H₀) dbarB := by rfl

/-- **CR Hardy Subspace** `𝓗²_b := closure (ker □_b^{(0)})` of `dbarB`. -/
def crHardySubspace (dbarB : H₀ →ₗ.[ℂ] H₁) : Submodule ℂ H₀ :=
  harmonicSubspace (0 : H₀ →ₗ.[ℂ] H₀) dbarB

/-- Definitional unfolding of `PaperLib.LinearPMap.crHardySubspace`. -/
theorem crHardySubspace_def (dbarB : H₀ →ₗ.[ℂ] H₁) :
    crHardySubspace dbarB = harmonicSubspace (0 : H₀ →ₗ.[ℂ] H₀) dbarB := by rfl

/-- **Orthogonal Kohn–Szegő Projection** `S_b : H₀ →L[ℂ] H₀` onto `crHardySubspace dbarB`. -/
def kohnSzegoProjection (dbarB : H₀ →ₗ.[ℂ] H₁) : H₀ →L[ℂ] H₀ :=
  szegoProjection (0 : H₀ →ₗ.[ℂ] H₀) dbarB

/-- Definitional unfolding of `PaperLib.LinearPMap.kohnSzegoProjection`. -/
theorem kohnSzegoProjection_def (dbarB : H₀ →ₗ.[ℂ] H₁) :
    kohnSzegoProjection dbarB = szegoProjection (0 : H₀ →ₗ.[ℂ] H₀) dbarB := by rfl

omit [CompleteSpace H₀] in
private lemma isClosed_zero_pmap : (0 : H₀ →ₗ.[ℂ] H₀).IsClosed := by
  have heq : ((0 : H₀ →ₗ.[ℂ] H₀).graph : Set (H₀ × H₀)) = {p | p.2 = 0} := by
    ext ⟨x, y⟩; simp [mem_graph_iff, eq_comm]
  rw [LinearPMap.IsClosed, heq]; exact isClosed_eq continuous_snd continuous_const

/-- For any closed densely defined tangential operator `dbarB`, `crHardySubspace dbarB` coincides
with `dbarB.ker`. -/
theorem crHardySubspace_eq_ker {dbarB : H₀ →ₗ.[ℂ] H₁} (hd : Dense (dbarB.domain : Set H₀))
    (hc : dbarB.IsClosed) : crHardySubspace dbarB = dbarB.ker := by
  rw [crHardySubspace_def, harmonicSubspace_eq_ker dense_univ hd isClosed_zero_pmap hc,
    gaffneyLaplacian_ker_eq_inf dense_univ hd]
  have hker0 : (0 : H₀ →ₗ.[ℂ] H₀).ker = ⊤ := by ext u; simp
  rw [hker0, top_inf_eq]

/-- **Kohn Canonical Minimal-Norm $\bar{\partial}_b$-Solution**: subtracting
`kohnSzegoProjection dbarB v` produces the canonical element in
`dbarB.domain ⊓ (crHardySubspace dbarB)ᗮ` solving `dbarB u₀ = dbarB v` with minimal Hilbert norm. -/
theorem kohn_minimal_norm_dbarB_solution {dbarB : H₀ →ₗ.[ℂ] H₁}
    (hd : Dense (dbarB.domain : Set H₀)) (hc : dbarB.IsClosed) (v : dbarB.domain) :
    let u₀ : H₀ := (v : H₀) - kohnSzegoProjection dbarB v
    u₀ ∈ (crHardySubspace dbarB)ᗮ ∧ ∃ hu₀ : u₀ ∈ dbarB.domain,
      dbarB ⟨u₀, hu₀⟩ = dbarB v ∧ ∀ w : dbarB.domain, dbarB w = dbarB v → ‖u₀‖ ≤ ‖(w : H₀)‖ := by
  intro u₀
  have horth : u₀ ∈ (crHardySubspace dbarB)ᗮ :=
    sub_szegoProjection_mem_orthogonal (0 : H₀ →ₗ.[ℂ] H₀) dbarB v
  have hSv_ker : kohnSzegoProjection dbarB v ∈ dbarB.ker := by
    rw [← crHardySubspace_eq_ker hd hc, crHardySubspace_def, kohnSzegoProjection_def]
    exact szegoProjection_apply_mem _ _ _
  rcases mem_ker_iff.mp hSv_ker with ⟨z, hz_eq, hz_val⟩
  have hu₀_dom : u₀ ∈ dbarB.domain := by
    change (v : H₀) - kohnSzegoProjection dbarB v ∈ dbarB.domain
    rw [hz_eq]; exact dbarB.domain.sub_mem v.2 z.2
  have hu₀_eq : dbarB ⟨u₀, hu₀_dom⟩ = dbarB v := by
    have hsub : (⟨u₀, hu₀_dom⟩ : dbarB.domain) = v - z := Subtype.ext (by simp [u₀, hz_eq])
    rw [hsub, LinearPMap.map_sub, hz_val, sub_zero]
  refine ⟨horth, hu₀_dom, hu₀_eq, fun w hw ↦ ?_⟩
  have hdiff_ker : (w : H₀) - u₀ ∈ crHardySubspace dbarB := by
    rw [crHardySubspace_eq_ker hd hc, mem_ker_iff]
    exact ⟨w - ⟨u₀, hu₀_dom⟩, rfl, by rw [LinearPMap.map_sub, hw, hu₀_eq, sub_self]⟩
  have hinner0 : ⟪(w : H₀) - u₀, u₀⟫_ℂ = 0 := (Submodule.mem_orthogonal _ _).mp horth _ hdiff_ker
  have hpyth : ‖(w : H₀)‖ ^ 2 = ‖(w : H₀) - u₀‖ ^ 2 + ‖u₀‖ ^ 2 := by
    conv_lhs => rw [show (w : H₀) = ((w : H₀) - u₀) + u₀ by abel]
    rw [norm_add_sq (𝕜 := ℂ), hinner0]; simp
  nlinarith [sq_nonneg ‖(w : H₀) - u₀‖, norm_nonneg u₀, norm_nonneg (w : H₀)]
end KohnDbarB
end PaperLib.LinearPMap

namespace PaperLib.Complex

open _root_.Complex

section UnitSphereSzego

/-- **Unit-Sphere CR Hardy Subspace** `H²(S^{2n-1}, σ)` inside
`Lp ℂ 2 (uniformSphereMeasure (EuclideanSpace ℂ (Fin n)))`. -/
@[expose]
def unitSphereHardySpace (n : ℕ) :
    Submodule ℂ (Lp ℂ 2 (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin n)))) :=
  let σ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin n))
  Submodule.topologicalClosure
    { carrier := {u : Lp ℂ 2 σ | ∃ f : EuclideanSpace ℂ (Fin n) → ℂ,
        ContinuousOn f (Metric.closedBall 0 1) ∧ DifferentiableOn ℂ f (Metric.ball 0 1) ∧
        (u : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → ℂ) =ᵐ[σ] fun η ↦ f η}
      zero_mem' := ⟨0, continuousOn_const, differentiableOn_const 0, Lp.coeFn_zero ℂ 2 σ⟩
      add_mem' := fun {u v} ⟨f, hfc, hfh, hfu⟩ ⟨g, hgc, hgh, hgv⟩ ↦
        ⟨f + g, hfc.add hgc, hfh.add hgh, (Lp.coeFn_add u v).trans (hfu.add hgv)⟩
      smul_mem' := fun c {u} ⟨f, hfc, hfh, hfu⟩ ↦
        ⟨c • f, hfc.const_smul c, hfh.const_smul c, (Lp.coeFn_smul c u).trans (hfu.const_smul c)⟩ }

/-- Definitional unfolding of `PaperLib.Complex.unitSphereHardySpace`. -/
theorem unitSphereHardySpace_def (n : ℕ) : unitSphereHardySpace n =
    (let σ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin n))
     Submodule.topologicalClosure
      { carrier := {u : Lp ℂ 2 σ | ∃ f : EuclideanSpace ℂ (Fin n) → ℂ,
          ContinuousOn f (Metric.closedBall 0 1) ∧ DifferentiableOn ℂ f (Metric.ball 0 1) ∧
          (u : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → ℂ) =ᵐ[σ] fun η ↦ f η}
        zero_mem' := ⟨0, continuousOn_const, differentiableOn_const 0, Lp.coeFn_zero ℂ 2 σ⟩
        add_mem' := fun {u v} ⟨f, hfc, hfh, hfu⟩ ⟨g, hgc, hgh, hgv⟩ ↦
          ⟨f + g, hfc.add hgc, hfh.add hgh, (Lp.coeFn_add u v).trans (hfu.add hgv)⟩
        smul_mem' := fun c {u} ⟨f, hfc, hfh, hfu⟩ ↦ ⟨c • f, hfc.const_smul c, hfh.const_smul c,
          (Lp.coeFn_smul c u).trans (hfu.const_smul c)⟩ }) := by rfl

/-- **Unit-Sphere Orthogonal Cauchy–Szegő Projection** onto
`PaperLib.Complex.unitSphereHardySpace n`. -/
def unitSphereSzegoProjection (n : ℕ) :
    Lp ℂ 2 (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin n))) →L[ℂ]
      Lp ℂ 2 (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin n))) :=
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨one_le_two⟩
  have : CompleteSpace (unitSphereHardySpace n) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  (unitSphereHardySpace n).starProjection

/-- Definitional unfolding of `PaperLib.Complex.unitSphereSzegoProjection`. -/
theorem unitSphereSzegoProjection_def (n : ℕ) : unitSphereSzegoProjection n =
    (have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨one_le_two⟩
     have : CompleteSpace (unitSphereHardySpace n) :=
       (Submodule.isClosed_topologicalClosure _).completeSpace_coe
     (unitSphereHardySpace n).starProjection) := by rfl

/-- Every function `f` continuous on `Metric.closedBall 0 1` and holomorphic on `Metric.ball 0 1`
has $L^2$ sphere boundary trace belonging to `unitSphereHardySpace n`. -/
theorem mem_unitSphereHardySpace_of_diffCont {n : ℕ} {f : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf_cont : ContinuousOn f (Metric.closedBall 0 1))
    (hf_holo : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hm : MemLp (fun η : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦ f η) 2
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin n)))) :
    hm.toLp _ ∈ unitSphereHardySpace n := by
  rw [unitSphereHardySpace_def]
  exact Submodule.le_topologicalClosure _ ⟨f, hf_cont, hf_holo, hm.coeFn_toLp⟩

private lemma differentiable_unitBallSzegoKernel_closedBall {n : ℕ}
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Metric.ball 0 1) :
    DifferentiableOn ℂ (fun w ↦ unitBallSzegoKernel n w z) (Metric.closedBall 0 1) := by
  simp only [unitBallSzegoKernel_def]
  intro w hw
  have hden_ne : 1 - inner ℂ z w ≠ 0 := one_sub_inner_ne_zero_of_mem_ball_closedBall hz hw
  have hd : DifferentiableAt ℂ (fun x : EuclideanSpace ℂ (Fin n) ↦ 1 - innerSL ℂ z x) w :=
    (differentiableAt_const (1 : ℂ)).sub (innerSL ℂ z).differentiableAt
  exact ((hd.inv hden_ne).pow n).differentiableWithinAt

/-- For every interior point `z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1`, the Cauchy–Szegő
kernel section `η ↦ unitBallSzegoKernel n η z` belongs to `unitSphereHardySpace n`. -/
theorem unitBallSzegoKernel_mem_unitSphereHardySpace {n : ℕ}
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Metric.ball 0 1)
    (hm : MemLp (fun η : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
      unitBallSzegoKernel n η z) 2
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin n)))) :
    hm.toLp _ ∈ unitSphereHardySpace n :=
  mem_unitSphereHardySpace_of_diffCont
    (differentiable_unitBallSzegoKernel_closedBall hz).continuousOn
    ((differentiable_unitBallSzegoKernel_closedBall hz).mono ball_subset_closedBall) hm

/-- **Exact $L^2(S^{2n-1}, \sigma)$-Norm of the Cauchy–Szegő Kernel**: for `n ≥ 1` and every
`z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1`,
`∫ η, ‖unitBallSzegoKernel n η z‖ ^ 2 ∂σ = (1 - ‖z‖ ^ 2)⁻¹ ^ n`. -/
theorem integral_norm_sq_unitBallSzegoKernel_eq {n : ℕ} [NeZero n]
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Metric.ball 0 1) :
    ∫ η : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      ‖unitBallSzegoKernel n (η : EuclideanSpace ℂ (Fin n)) z‖ ^ 2
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) =
      (1 - ‖z‖ ^ 2)⁻¹ ^ n := by
  let E := EuclideanSpace ℂ (Fin n)
  let σ := TauCeti.Probability.uniformSphereMeasure E
  have hz1 : 0 < 1 - ‖z‖ ^ 2 := by rw [mem_ball_zero_iff] at hz; nlinarith [norm_nonneg z]
  have hdiag : (unitBallSzegoKernel n z z).re = (1 - ‖z‖ ^ 2)⁻¹ ^ n := by
    rw [unitBallSzegoKernel_def, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
      ← ofReal_pow, ← ofReal_one, ← ofReal_sub, ← ofReal_inv, ← ofReal_pow, ofReal_re]
  have hdiag_pos : 0 < (unitBallSzegoKernel n z z).re := by rw [hdiag]; positivity
  have hre_ps := congrArg Complex.re <| integral_poissonSzegoKernel_smul_eq
    (f := fun _ : E ↦ (1 : ℂ)) continuousOn_const (differentiableOn_const 1) hz
  have hcont_ps : Continuous (fun η : Metric.sphere (0 : E) 1 ↦
      poissonSzegoKernel z (η : E) • (1 : ℂ)) := by
    have h1 : Continuous (fun η : Metric.sphere (0 : E) 1 ↦
        ((1 - ‖z‖ ^ 2) / ‖1 - inner ℂ z (η : E)‖ ^ 2) ^ n) :=
      (continuous_const.div
        ((continuous_const.sub ((innerSL ℂ z).continuous.comp continuous_subtype_val)).norm.pow 2)
        fun η ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr
          (one_sub_inner_ne_zero_of_mem_ball_closedBall hz (sphere_subset_closedBall η.2)))).pow n
    have h2 : Continuous (fun η : Metric.sphere (0 : E) 1 ↦ poissonSzegoKernel z (η : E)) := by
      simpa only [← poissonSzegoKernel_symm_inner] using h1
    exact h2.smul continuous_const
  have hint_ps : Integrable (fun η : Metric.sphere (0 : E) 1 ↦
      poissonSzegoKernel z (η : E) • (1 : ℂ)) σ :=
    hcont_ps.integrable_of_hasCompactSupport (.of_compactSpace _)
  change Complex.reCLM (∫ η : Metric.sphere (0 : E) 1,
    poissonSzegoKernel z (η : E) • (1 : ℂ) ∂σ) = 1 at hre_ps
  rw [← Complex.reCLM.integral_comp_comm hint_ps] at hre_ps
  have hpt : ∀ η : Metric.sphere (0 : E) 1,
      Complex.reCLM (poissonSzegoKernel z (η : E) • (1 : ℂ)) =
        ((unitBallSzegoKernel n z z).re)⁻¹ * ‖unitBallSzegoKernel n (η : E) z‖ ^ 2 := fun η ↦ by
    have hnorm_symm : ‖unitBallSzegoKernel n z (η : E)‖ = ‖unitBallSzegoKernel n (η : E) z‖ := by
      rw [← unitBallSzegoKernel_conj_symm n z η, norm_conj]
    simp only [Complex.reCLM_apply, Complex.real_smul, mul_one, ofReal_re,
      poissonSzegoKernel_eq_unitBallSzegoKernel hz, hnorm_symm, div_eq_inv_mul]
  simp_rw [hpt] at hre_ps
  rw [integral_const_mul] at hre_ps
  exact ((inv_mul_eq_one₀ hdiag_pos.ne').mp hre_ps).symm.trans hdiag

/-- **Cauchy–Szegő Integral Kernel Identity for `unitSphereSzegoProjection`**: for every `n : ℕ`,
`u ∈ Lp ℂ 2 σ`, and `z ∈ Metric.ball 0 1`, the Cauchy–Szegő boundary integral of
`unitSphereSzegoProjection n u` coincides with that of `u`. -/
theorem integral_unitBallSzegoKernel_szegoProjection {n : ℕ}
    (u : Lp ℂ 2 (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin n))))
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Metric.ball 0 1) :
    ∫ η : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      unitBallSzegoKernel n z η * unitSphereSzegoProjection n u η
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) =
    ∫ η : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      unitBallSzegoKernel n z η * u η
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) := by
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨one_le_two⟩
  have : CompleteSpace (unitSphereHardySpace n) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let E := EuclideanSpace ℂ (Fin n)
  let σ := TauCeti.Probability.uniformSphereMeasure E
  have hcont_k : Continuous (fun η : Metric.sphere (0 : E) 1 ↦ unitBallSzegoKernel n η z) :=
    (differentiable_unitBallSzegoKernel_closedBall hz).continuousOn.comp_continuous
      continuous_subtype_val fun η ↦ sphere_subset_closedBall η.2
  have hm_k : MemLp (fun η : Metric.sphere (0 : E) 1 ↦ unitBallSzegoKernel n η z) 2 σ :=
    hcont_k.memLp_of_hasCompactSupport (.of_compactSpace _)
  let kz : Lp ℂ 2 σ := hm_k.toLp _
  have hkz_mem : kz ∈ unitSphereHardySpace n := unitBallSzegoKernel_mem_unitSphereHardySpace hz hm_k
  have horth : u - unitSphereSzegoProjection n u ∈ (unitSphereHardySpace n)ᗮ := by
    rw [unitSphereSzegoProjection_def]; exact Submodule.sub_starProjection_mem_orthogonal u
  have hinner0 : ⟪kz, u - unitSphereSzegoProjection n u⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal _ _).mp horth kz hkz_mem
  have hint_fn : ∀ v : Lp ℂ 2 σ, ⟪kz, v⟫_ℂ =
      ∫ η : Metric.sphere (0 : E) 1, unitBallSzegoKernel n z η * v η ∂σ := fun v ↦ by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hm_k.coeFn_toLp] with η hη
    rw [hη, RCLike.inner_apply, unitBallSzegoKernel_conj_symm, mul_comm]
  rw [inner_sub_right, sub_eq_zero, hint_fn, hint_fn] at hinner0
  exact hinner0.symm

end UnitSphereSzego
end PaperLib.Complex

/-! ### 3. Exact Unit-Ball Bergman Formula and Bidisc Boundary Sharpness -/

namespace PaperLib.Complex

open _root_.Complex

section FeffermanAsymptotic

/-- **Exact Logarithm-Free Fefferman Expansion on `Metric.ball 0 1`** (proved under standard Lean
axioms): `(bergmanKernel μ (Metric.ball 0 1) z z).re =
(μ.real (Metric.ball 0 1))⁻¹ * ((-(‖z‖ ^ 2 - 1)) ^ (n + 1))⁻¹`. -/
theorem bergmanKernel_unitBall_fefferman_eq {n : ℕ} [NeZero n]
    (μ : Measure (EuclideanSpace ℂ (Fin n))) [μ.IsAddHaarMeasure]
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Metric.ball 0 1) :
    (bergmanKernel μ (Metric.ball 0 1) z z).re =
      (μ.real (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1))⁻¹ *
        ((-(‖z‖ ^ 2 - 1)) ^ (n + 1))⁻¹ := by
  let E := EuclideanSpace ℂ (Fin n)
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (NeZero.pos n)
  let D := unitBallHarishChandraDomain E
  have hD_dom : D.domain = Metric.ball (0 : E) 1 := unitBallHarishChandraDomain_domain E
  have hzD : z ∈ D.domain := hD_dom.symm ▸ hz
  have hker := D.bergmanKernel_eq μ hzD hzD
  have hgenus : D.genus = n + 1 := by
    rw [unitBallHarishChandraDomain_genus E, finrank_euclideanSpace_fin]
  have hgen : D.genericNorm z z = ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) := by
    simp [D, unitBallHarishChandraDomain_genericNorm, unitBallGenericNorm_def,
      inner_self_eq_norm_sq_to_K]
  rw [hD_dom, hgenus, hgen] at hker
  rw [hker, show (1 - ‖z‖ ^ 2 : ℝ) = -(‖z‖ ^ 2 - 1) by ring, ← ofReal_pow, ← ofReal_inv,
    ← ofReal_inv, ← ofReal_mul, ofReal_re]

/-- **Sharpness of Smooth Strict Pseudoconvexity on the Bidisc** (proved under standard Lean
axioms): on the bidisc `Ω = {x : PiLp 2 (fun _ : Fin 2 ↦ ℂ) | ∀ i, x i ∈ Metric.ball 0 1}`
(`n = 2`), along the diagonal `t ↦ (t, t)` (`t → 1⁻`),
`(1 - t ^ 2) ^ 3 * (bergmanKernel μ Ω z(t) z(t)).re → +∞`. -/
theorem tendsto_bidisc_bergmanKernel_fefferman_ratio_atTop :
    let E₂ := PiLp 2 (fun _ : Fin 2 ↦ ℂ)
    let μ₂ : Measure E₂ := piLpMeasure (fun _ : Fin 2 ↦ (volume : Measure ℂ))
    let Ω₂ : Set E₂ := {x : E₂ | ∀ i : Fin 2, x i ∈ Metric.ball (0 : ℂ) 1}
    Tendsto (fun t : ℝ ↦ (1 - t ^ 2) ^ 3 *
      (bergmanKernel μ₂ Ω₂ (WithLp.toLp 2 (fun _ : Fin 2 ↦ (t : ℂ)))
        (WithLp.toLp 2 (fun _ : Fin 2 ↦ (t : ℂ)))).re) (𝓝[<] 1) atTop := by
  intro E₂ μ₂ Ω₂
  let v₁ : ℝ := (volume : Measure ℂ).real (Metric.ball (0 : ℂ) 1)
  have hv₁ : 0 < v₁ := Metric.measureReal_ball_pos volume 0 zero_lt_one
  have hdisc : ∀ {t : ℝ}, t ∈ Ioo (0 : ℝ) 1 →
      bergmanKernel (volume : Measure ℂ) (Metric.ball (0 : ℂ) 1) (t : ℂ) (t : ℂ) =
        ((v₁⁻¹ * ((1 - t ^ 2) ^ 2)⁻¹ : ℝ) : ℂ) := fun {t} ht ↦ by
    have ht_ball : (t : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg ht.1.le]; exact ht.2
    have ht_dom : (t : ℂ) ∈ unitDiskHarishChandraDomain.domain := by
      rwa [unitDiskHarishChandraDomain_domain]
    have hk := unitDiskHarishChandraDomain.bergmanKernel_eq (volume : Measure ℂ) ht_dom ht_dom
    have hgn : unitDiskHarishChandraDomain.genericNorm (t : ℂ) (t : ℂ) = ((1 - t ^ 2 : ℝ) : ℂ) := by
      simp [unitDiskHarishChandraDomain_genericNorm, unitBallGenericNorm_def,
        inner_self_eq_norm_sq_to_K, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
    rw [unitDiskHarishChandraDomain_domain, unitDiskHarishChandraDomain_genus, hgn] at hk
    rw [hk, ← ofReal_pow, ← ofReal_inv, ← ofReal_inv, ← ofReal_mul]
  have hsub_pos : Tendsto (fun t : ℝ ↦ 1 - t ^ 2) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous (fun t : ℝ ↦ 1 - t ^ 2) := continuous_const.sub (continuous_id.pow 2)
      exact (hc.tendsto' 1 0 (by norm_num)).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
      exact mem_Ioi.mpr (by nlinarith [ht.1, ht.2])
  have hlim : Tendsto (fun t : ℝ ↦ v₁⁻¹ ^ 2 * (1 - t ^ 2)⁻¹) (𝓝[<] 1) atTop :=
    Filter.Tendsto.const_mul_atTop (pow_pos (inv_pos.mpr hv₁) 2)
      (tendsto_inv_nhdsGT_zero.comp hsub_pos)
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
  have ht_mem : ∀ i : Fin 2, (WithLp.toLp 2 (fun _ : Fin 2 ↦ (t : ℂ)) : E₂) i ∈
      Metric.ball (0 : ℂ) 1 := fun _ ↦ by
    rw [mem_ball_zero_iff, WithLp.ofLp_toLp, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
    exact ht.2
  have hprod := bergmanKernel_piLp (fun _ : Fin 2 ↦ (volume : Measure ℂ))
    (fun _ ↦ isOpen_ball) ht_mem ht_mem
  rw [Fin.prod_univ_two] at hprod
  change v₁⁻¹ ^ 2 * (1 - t ^ 2)⁻¹ = _
  rw [hprod]; simp only [hdisc ht, ← ofReal_mul, ofReal_re]
  have h1t : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
  field_simp [h1t]
end FeffermanAsymptotic
end PaperLib.Complex

/-! ### 4. Strictly Pseudoconvex Hyperbolicity, Little Picard, and Brody–Cartan Vanishing -/

namespace PaperLib.Complex

open _root_.Complex

section PicardAndHyperbolicity

/-- Every bounded strictly pseudoconvex domain in a complex normed space is Carathéodory
hyperbolic. -/
theorem IsStrictlyPseudoconvexDomain.isCaratheodoryHyperbolicOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {Ω : Set E}
    (hΩ : IsStrictlyPseudoconvexDomain Ω) : IsCaratheodoryHyperbolicOn Ω :=
  isCaratheodoryHyperbolicOn_of_isBounded (isStrictlyPseudoconvexDomain_iff.mp hΩ).2.2.1

/-- Every bounded strictly pseudoconvex domain in a complex normed space is Brody hyperbolic. -/
theorem IsStrictlyPseudoconvexDomain.isBrodyHyperbolicOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {Ω : Set E}
    (hΩ : IsStrictlyPseudoconvexDomain Ω) : IsBrodyHyperbolicOn Ω :=
  isBrodyHyperbolicOn_of_isBounded (isStrictlyPseudoconvexDomain_iff.mp hΩ).2.2.1

/-- **Picard's Little Theorem** (proved unconditionally under standard Lean axioms from
Nevanlinna's Second Main Theorem and the Fundamental Theorem of Algebra): every entire holomorphic
function `f : ℂ → ℂ` omitting two distinct complex values `a₁ ≠ a₂` is constant. -/
theorem little_picard {f : ℂ → ℂ} (hf : Differentiable ℂ f) {a₁ a₂ : ℂ} (ha : a₁ ≠ a₂)
    (h₁ : ∀ z : ℂ, f z ≠ a₁) (h₂ : ∀ z : ℂ, f z ≠ a₂) : ∀ z w : ℂ, f z = f w := by
  by_cases hp : ∃ p : Polynomial ℂ, f = p.eval
  · rcases hp with ⟨p, rfl⟩
    by_cases hdeg : 0 < (p - Polynomial.C a₁).degree
    · obtain ⟨z₀, hz₀⟩ := Complex.exists_root hdeg
      rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero] at hz₀
      exact False.elim (h₁ z₀ hz₀)
    · push Not at hdeg
      have hp_deg : p.degree ≤ 0 := by
        by_contra hgt; push Not at hgt
        exact not_lt_of_ge (Polynomial.degree_sub_C (a := a₁) hgt ▸ hdeg) hgt
      rw [Polynomial.eq_C_of_degree_le_zero hp_deg]; intro z w; simp
  · push Not at hp
    have ht : ValueDistribution.IsTranscendental f :=
      (isTranscendentalEntire_iff.mpr ⟨hf, hp⟩).isTranscendental
    have htop := (ValueDistribution.nevanlinnaDefect_eq_one_of_differentiable_top hf ht).2
    have hd1 := (ValueDistribution.nevanlinnaDefect_eq_one_of_differentiable_ne hf ht h₁).2
    have hd2 := (ValueDistribution.nevanlinnaDefect_eq_one_of_differentiable_ne hf ht h₂).2
    classical
    let S₀ : Finset (WithTop ℂ) := {⊤, (a₁ : WithTop ℂ), (a₂ : WithTop ℂ)}
    have hle2 := ValueDistribution.sum_truncatedDefect_le_two ht S₀
    have ha_coe : (a₁ : WithTop ℂ) ≠ (a₂ : WithTop ℂ) := fun h ↦ ha (WithTop.coe_inj.mp h)
    have hsum3 : ∑ b ∈ S₀, ValueDistribution.truncatedDefect f b = 3 := by
      dsimp only [S₀]
      rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp [ha_coe]),
        Finset.sum_singleton, htop, hd1, hd2]; norm_num
    linarith

/-- **Brody Hyperbolicity of the Doubly Punctured Complex Plane**: for `a₁ ≠ a₂` in `ℂ`,
`{a₁, a₂}ᶜ` is Brody hyperbolic. -/
theorem isBrodyHyperbolicOn_compl_pair {a₁ a₂ : ℂ} (ha : a₁ ≠ a₂) :
    IsBrodyHyperbolicOn ({a₁, a₂}ᶜ : Set ℂ) := by
  rw [isBrodyHyperbolicOn_iff]; intro f hf hmaps z w
  exact little_picard hf ha (fun u hu ↦ hmaps (mem_univ u) (Or.inl hu))
    (fun u hu ↦ hmaps (mem_univ u) (Or.inr hu)) z w

/-- **Sharpness of Two Punctures**: `{a₀}ᶜ` is *not* Brody hyperbolic for any `a₀ : ℂ`. -/
theorem not_isBrodyHyperbolicOn_compl_singleton (a₀ : ℂ) :
    ¬ IsBrodyHyperbolicOn ({a₀}ᶜ : Set ℂ) := by
  rw [isBrodyHyperbolicOn_iff]; intro hbrody
  let f : ℂ → ℂ := fun z ↦ a₀ + Complex.exp z
  have hf_diff : Differentiable ℂ f := (differentiable_const a₀).add Complex.differentiable_exp
  have hf_maps : MapsTo f Set.univ ({a₀}ᶜ : Set ℂ) := fun z _ hz ↦ by
    simp only [mem_singleton_iff, f, add_eq_left] at hz; exact Complex.exp_ne_zero z hz
  have heq := hbrody f hf_diff hf_maps 1 0
  dsimp [f] at heq; rw [Complex.exp_zero] at heq
  have hexp1 : Complex.exp (1 : ℂ) = 1 := add_left_cancel heq
  have hgt : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have hre := congrArg Complex.re hexp1
  rw [← Complex.ofReal_one, Complex.exp_ofReal_re, Complex.ofReal_re] at hre; linarith
end PicardAndHyperbolicity
end PaperLib.Complex

namespace PaperLib.ValueDistribution

open _root_.ValueDistribution

/-- **Brody–Cartan Projective Characteristic Vanishing**: for every Brody hyperbolic subset
`Ω ⊆ ℂ`, every entire holomorphic `g : ℂ → ℂ` mapping `Set.univ` into `Ω`, and every `r : ℝ`,
`curveCharacteristic (liftEntireCurve g) r = 0`. -/
theorem curveCharacteristic_liftEntireCurve_eq_zero_of_isBrodyHyperbolicOn {Ω : Set ℂ}
    (hΩ : Complex.IsBrodyHyperbolicOn Ω) {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hmaps : MapsTo g Set.univ Ω) (r : ℝ) :
    curveCharacteristic (liftEntireCurve g) r = 0 := by
  have hbrody := Complex.isBrodyHyperbolicOn_iff.mp hΩ
  have hg_eq : g = fun _ ↦ g 0 := funext fun z ↦ hbrody g hg hmaps z 0
  rw [hg_eq]
  let c : EuclideanSpace ℂ (Fin 2) := liftEntireCurve (fun _ ↦ g 0) 0
  have hconst : liftEntireCurve (fun _ ↦ g 0) = fun _ ↦ c := rfl
  rw [hconst]
  change Real.circleAverage (fun _ : ℂ ↦ Real.log ‖c‖) 0 r - Real.log ‖c‖ = 0
  rw [Real.circleAverage_const, sub_self]
end PaperLib.ValueDistribution
