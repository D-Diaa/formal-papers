/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.PseudoRiemannian.LorentzianSpacetime.EinsteinBlackHoles
public import PaperLib.Geometry.PseudoRiemannian.LorentzianSpacetime.NullHypersurfacesTrapped
public import PaperLib.Geometry.PseudoRiemannian.SubmanifoldCurvature

import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.LinearAlgebra.QuadraticForm.Real
import PaperLib.Geometry.PseudoRiemannian.BilinearDivergence
import PaperLib.Geometry.PseudoRiemannian.LorentzianSpacetime.SignatureSplitting
import PaperLib.Geometry.PseudoRiemannian.Submanifold
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Codimension-One Pseudo-Riemannian Hypersurface Geometry and Constraint Equations

This module develops the codimension-one extrinsic curvature calculus and the traced Gauss
(Hamiltonian constraint) and traced Gauss--Codazzi (momentum constraint) identities for smooth
nondegenerate hypersurfaces in a smooth pseudo-Riemannian manifold of arbitrary signature,
formalized under standard Lean axioms without `[RiemannianBundle]` positivity assumptions.

## Main definitions

- `PaperLib.PseudoRiemannian.extendBasisWithUnitNormal`,
  `PaperLib.PseudoRiemannian.extendDualWithUnitNormal`: dual-basis extension from a tangential
  basis of `T_x M` by a unit normal vector `ν`.
- `PaperLib.PseudoRiemannian.scalarSecondFundForm`: scalar second fundamental form
  `K_ν(x)(u, v) = -g_N(f x)(σ_x(u, v), ν)`.
- `PaperLib.PseudoRiemannian.scalarMeanCurvature`: unnormalized scalar mean curvature
  `H_ν(x) = tr_{g_M}(K_ν(x))`.
- `PaperLib.PseudoRiemannian.tracelessSecondFundForm`: traceless second fundamental form
  `K_ν°(x) = K_ν(x) - (H_ν(x) / m) g_M(x)`.
- `PaperLib.PseudoRiemannian.momentumTensor`: momentum constraint tensor
  `P_ν(x) = K_ν(x) - H_ν(x) g_M(x)`.

## Main results

- `PaperLib.PseudoRiemannian.codimOne_normal_splitting`,
  `PaperLib.PseudoRiemannian.exists_unit_normal`,
  `PaperLib.PseudoRiemannian.eq_smul_unit_normal_of_isNormalAt`,
  `PaperLib.PseudoRiemannian.dualBasis_extendBasisWithUnitNormal_eq`,
  `PaperLib.PseudoRiemannian.lorentzian_hypersurface_dichotomy`:
  codimension-one orthogonal splitting, unit normal existence, dual basis extension, and
  Lorentzian spacelike/timelike dichotomy.
- `PaperLib.PseudoRiemannian.secondFundForm_eq_smul_unit_normal`,
  `PaperLib.PseudoRiemannian.gN_secondFundForm_secondFundForm`,
  `PaperLib.PseudoRiemannian.scalarMeanCurvature_eq_sum_dualBasis`,
  `PaperLib.PseudoRiemannian.frobeniusNormSq_scalarSecondFundForm_eq_sum_dualBasis`,
  `PaperLib.PseudoRiemannian.frobeniusNormSq_scalarSecondFundForm_eq_traceless_add`:
  codimension-one factorization, basis expansions, and Pythagorean trace decomposition.
- `PaperLib.PseudoRiemannian.ricciTensor_normal_normal_eq_sum`,
  `PaperLib.PseudoRiemannian.scalarCurvature_ambient_eq_ricci_add_tangential`,
  `PaperLib.PseudoRiemannian.scalarCurvature_traced_gauss`,
  `PaperLib.PseudoRiemannian.hamiltonian_constraint`,
  `PaperLib.PseudoRiemannian.hamiltonian_constraint_lorentzian_spacelike`,
  `PaperLib.PseudoRiemannian.hamiltonian_constraint_lorentzian_timelike`:
  traced Gauss identity and Hamiltonian constraint in arbitrary and Lorentzian signatures.
- `PaperLib.PseudoRiemannian.normalConn_unit_normal_eq_zero`,
  `PaperLib.PseudoRiemannian.derivBilinearTensor_scalarSecondFundForm`,
  `PaperLib.PseudoRiemannian.scalar_codazzi`,
  `PaperLib.PseudoRiemannian.momentum_constraint`:
  vanishing normal derivative of a unit normal section, scalar Codazzi equation, and traced
  Codazzi momentum constraint.

## References

- R. M. Wald, *General Relativity*, University of Chicago Press, 1984, Chapter 10.
- B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press, 1983,
  Chapter 4.
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Module Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace PaperLib.PseudoRiemannian

open TauCeti.Manifold

/-! ### 1. Algebraic Trace and Frobenius Helpers -/

section AlgebraicHelpers

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
/-- Dual-basis expansion `v = ∑ k, g (d k) v • b k` for `d = g.dualBasis hnd b`. -/
private theorem eq_sum_apply_dualBasis_smul {g : _root_.LinearMap.BilinForm ℝ V}
    (hnd : g.Nondegenerate) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ V) (v : V) :
    ∑ k, g (g.dualBasis hnd b k) v • b k = v := by
  let d := g.dualBasis hnd b
  have hdb : ∀ k r, g (d k) (b r) = if r = k then 1 else 0 :=
    ((g.dualBasis_eq_iff hnd b d).1 rfl)
  have hcoeff : ∀ k, g (g.dualBasis hnd b k) v = b.repr v k := fun k ↦ by
    change g (d k) v = b.repr v k
    conv_lhs => rw [← b.sum_repr v]
    simp only [map_sum, map_smul, smul_eq_mul, hdb, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp_rw [hcoeff]
  exact b.sum_repr v

/-- Dual-basis formula for the metric Frobenius inner product `⟨B₁, B₂⟩_g = tr(B₁♯ ∘ (B₂ᵀ)♯)`:
`bilinInner g hnd B₁ B₂.flip = ∑ i, ∑ j, B₁ (b i) (d j) * B₂ (d i) (b j)` where
`d = g.dualBasis hnd b` for any symmetric nondegenerate bilinear form `g`. -/
theorem bilinInner_flip_eq_sum_dualBasis {g : _root_.LinearMap.BilinForm ℝ V}
    (hg : g.IsSymm) (hnd : g.Nondegenerate)
    (B₁ B₂ : _root_.LinearMap.BilinForm ℝ V) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ V) :
    let d := g.dualBasis hnd b
    TauCeti.Manifold.bilinInner g hnd B₁ B₂.flip = ∑ i, ∑ j, B₁ (b i) (d j) * B₂ (d i) (b j) := by
  intro d
  have hdd : g.dualBasis hnd d = b := g.dualBasis_dualBasis hnd hg b
  have hop : ∀ j, g.metricOp hnd B₂.flip (b j) = ∑ k, B₂ (d k) (b j) • b k := by
    intro j
    rw [← eq_sum_apply_dualBasis_smul hnd b (g.metricOp hnd B₂.flip (b j))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hg.eq (d k), g.apply_metricOp_apply, _root_.LinearMap.BilinForm.flip_apply]
  rw [TauCeti.Manifold.bilinInner_def,
    ← g.metricTrace_compLeft hnd ((g.metricOp hnd B₁).comp (g.metricOp hnd B₂.flip)),
    g.metricTrace_eq_sum_dualBasis hnd _ d, hdd]
  simp only [_root_.LinearMap.BilinForm.compLeft_apply, LinearMap.comp_apply]
  have hterm : ∀ j, g (g.metricOp hnd B₁ (g.metricOp hnd B₂.flip (b j))) (d j) =
      ∑ i, B₁ (b i) (d j) * B₂ (d i) (b j) := by
    intro j
    rw [g.apply_metricOp_apply, hop j, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_comm]
  simp_rw [hterm]
  rw [Finset.sum_comm]

/-- Dual-basis formula for `frobeniusNormSq`:
`|B|_g² = ∑ i, ∑ j, B (b i) (d j) * B (d i) (b j)` where `d = g.dualBasis hnd b`. -/
theorem frobeniusNormSq_eq_sum_dualBasis {g : _root_.LinearMap.BilinForm ℝ V}
    (hg : g.IsSymm) (hnd : g.Nondegenerate) (B : _root_.LinearMap.BilinForm ℝ V)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ V) :
    let d := g.dualBasis hnd b
    PaperLib.LinearMap.BilinForm.frobeniusNormSq g hnd B =
      ∑ i, ∑ j, B (b i) (d j) * B (d i) (b j) := by
  rw [PaperLib.LinearMap.BilinForm.frobeniusNormSq_def]
  exact bilinInner_flip_eq_sum_dualBasis hg hnd B B b

/-- For symmetric `B` and symmetric `g`,
`frobeniusNormSq g hnd B = ∑ i, ∑ j, B (d i) (b j) * B (d j) (b i)`. -/
theorem frobeniusNormSq_eq_sum_dualBasis_symm {g : _root_.LinearMap.BilinForm ℝ V}
    (hg : g.IsSymm) (hnd : g.Nondegenerate) {B : _root_.LinearMap.BilinForm ℝ V}
    (hB : B.IsSymm) {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ V) :
    let d := g.dualBasis hnd b
    PaperLib.LinearMap.BilinForm.frobeniusNormSq g hnd B =
      ∑ i, ∑ j, B (d i) (b j) * B (d j) (b i) := by
  intro d
  rw [frobeniusNormSq_eq_sum_dualBasis hg hnd B b]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hB.eq (b i) (d j), mul_comm (B (d j) (b i))]

/-- Pseudo-orthonormal basis formula for `frobeniusNormSq` of a symmetric bilinear form `B`:
`|B|_g² = ∑ i, ∑ j, ε i * ε j * B (b i) (b j) ^ 2`. -/
theorem frobeniusNormSq_eq_sum_pseudoOrthonormal_symm {g : _root_.LinearMap.BilinForm ℝ V}
    (hg : g.IsSymm) (hnd : g.Nondegenerate) {B : _root_.LinearMap.BilinForm ℝ V}
    (hB : B.IsSymm) {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ V)
    (ε : ι → ℝ) (hε : ∀ i, ε i ^ 2 = 1)
    (hb : ∀ i j, g (b i) (b j) = if i = j then ε i else 0) :
    PaperLib.LinearMap.BilinForm.frobeniusNormSq g hnd B =
      ∑ i, ∑ j, ε i * ε j * B (b i) (b j) ^ 2 := by
  have hd : ∀ i, g.dualBasis hnd b i = ε i • b i := by
    have hfn : (g.dualBasis hnd b : ι → V) = fun i ↦ ε i • b i := by
      refine (g.dualBasis_eq_iff hnd b _).2 fun i j ↦ ?_
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hb i j]
      by_cases hij : i = j
      · subst hij; simp [← sq, hε i]
      · have hji : j ≠ i := Ne.symm hij; simp [hij, hji]
    exact congrFun hfn
  rw [frobeniusNormSq_eq_sum_dualBasis_symm hg hnd hB b]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [hd, map_smul, LinearMap.smul_apply, smul_eq_mul, hB.eq (b j) (b i)]
  ring

end AlgebraicHelpers

/-! ### 2. Codimension-One Normal Space, Unit Normals, and Dual Basis Extension -/

section CodimOneSplitting

variable {EM HM M EN HN N : Type*}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
  [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M]
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN}
  [TopologicalSpace N] [ChartedSpace HN N] [IsManifold J ∞ N]
  (gM : ContMDiffNondegenerateMetric (I := I) (M := M))
  (gN : ContMDiffNondegenerateMetric (I := J) (M := N)) (f : C^∞⟮I, M; J, N⟯)

omit [FiniteDimensional ℝ EM] [IsManifold I ∞ M] [FiniteDimensional ℝ EN] in
/-- A vector `w ∈ T_{f x} N` lies in the `gN`-orthogonal complement of `range (df_x)` if and only
if `IsNormalAt gN f x w`. -/
theorem mem_orthogonal_range_mfderiv_iff (x : M) (w : TangentSpace J (f x)) :
    w ∈ (gN (f x)).toBilinForm.orthogonal
        (LinearMap.range (mfderiv I J f x).toLinearMap) ↔
      IsNormalAt gN f x w := by
  rw [_root_.LinearMap.BilinForm.mem_orthogonal_iff, isNormalAt_iff]
  constructor
  · intro hw v
    rw [gN.apply_comm]
    exact hw (mfderiv I J f x v) ⟨v, rfl⟩
  · rintro hw z ⟨v, rfl⟩
    change gN (f x) (mfderiv I J f x v) w = 0
    rw [gN.apply_comm]
    exact hw v

omit [FiniteDimensional ℝ EM] in
/-- For a codimension-one pseudo-Riemannian isometric immersion, the image `W_x = df_x(T_x M)` is
an `m`-dimensional nondegenerate subspace, its orthogonal complement `W_x^⊥` is `1`-dimensional and
nondegenerate, and `T_{f x} N = W_x ⊕ W_x^⊥`. -/
theorem codimOne_normal_splitting (hf : IsPseudoIsometricImmersion gM gN f)
    (hcodim : Module.finrank ℝ EN = Module.finrank ℝ EM + 1) (x : M) :
    let W := LinearMap.range (mfderiv I J f x).toLinearMap
    let Wp := (gN (f x)).toBilinForm.orthogonal W
    Function.Injective (mfderiv I J f x) ∧
      Module.finrank ℝ W = Module.finrank ℝ EM ∧
      ((gN (f x)).toBilinForm.restrict W).Nondegenerate ∧
      Module.finrank ℝ Wp = 1 ∧
      ((gN (f x)).toBilinForm.restrict Wp).Nondegenerate ∧
      IsCompl W Wp := by
  intro W Wp
  have hinj : Function.Injective (mfderiv I J f x) := hf.injective_mfderiv x
  have hIso := _root_.LinearMap.BilinForm.nondegenerate_restrict_range_of_isometry
    (B_U := (gM x).toBilinForm) (B_V := (gN (f x)).toBilinForm)
    (gM.nondegenerate x) (mfderiv I J f x).toLinearMap fun u₁ u₂ ↦
      (isPseudoIsometricImmersion_iff gM gN f).mp hf x u₁ u₂
  have hW_nd : ((gN (f x)).toBilinForm.restrict W).Nondegenerate := hIso.2
  have hdimW : Module.finrank ℝ W = Module.finrank ℝ EM := LinearMap.finrank_range_of_inj hinj
  have hcompl : IsCompl W Wp :=
    (PaperLib.LinearMap.BilinForm.nondegenerate_restrict_iff_isCompl_orthogonal
      (gN.symm (f x)) W).mp hW_nd
  have hWp_nd : ((gN (f x)).toBilinForm.restrict Wp).Nondegenerate :=
    _root_.LinearMap.BilinForm.nondegenerate_restrict_orthogonal
      (gN.symm (f x)) (gN.nondegenerate (f x)) W hW_nd
  have hsum : Module.finrank ℝ W + Module.finrank ℝ Wp = Module.finrank ℝ EN :=
    Submodule.finrank_add_eq_of_isCompl hcompl
  exact ⟨hinj, hdimW, hW_nd, by omega, hWp_nd, hcompl⟩

omit [FiniteDimensional ℝ EM] in
/-- Every point `x : M` on a codimension-one pseudo-Riemannian hypersurface admits a unit normal
vector `ν ∈ (df_x(T_x M))^⊥` with `gN(f x)(ν, ν) = ε ∈ {+1, -1}`. -/
theorem exists_unit_normal (hf : IsPseudoIsometricImmersion gM gN f)
    (hcodim : Module.finrank ℝ EN = Module.finrank ℝ EM + 1) (x : M) :
    ∃ (ν : TangentSpace J (f x)) (ε : ℝ),
      IsNormalAt gN f x ν ∧ (ε = 1 ∨ ε = -1) ∧ gN (f x) ν ν = ε := by
  have hsplit := codimOne_normal_splitting gM gN f hf hcodim x
  set W := LinearMap.range (mfderiv I J f x).toLinearMap
  set Wp := (gN (f x)).toBilinForm.orthogonal W
  have hdimWp : Module.finrank ℝ Wp = 1 := hsplit.2.2.2.1
  have hWp_nd : ((gN (f x)).toBilinForm.restrict Wp).Nondegenerate := hsplit.2.2.2.2.1
  have : Nontrivial Wp := Module.finrank_pos_iff.mp (by omega : 0 < Module.finrank ℝ Wp)
  obtain ⟨ξ, hξ_ne⟩ := exists_ne (0 : Wp)
  have hξ_sq_ne : gN (f x) (ξ : TangentSpace J (f x)) (ξ : TangentSpace J (f x)) ≠ 0 := by
    intro hzero
    have horth : ∀ ζ : Wp, ((gN (f x)).toBilinForm.restrict Wp) ξ ζ = 0 := by
      intro ζ
      obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' ξ hξ_ne).mp hdimWp ζ
      rw [← hc, map_smul, smul_eq_mul, _root_.LinearMap.BilinForm.restrict_apply]
      change c * gN (f x) (ξ : TangentSpace J (f x)) (ξ : TangentSpace J (f x)) = 0
      rw [hzero, mul_zero]
    exact hξ_ne (hWp_nd.1 ξ horth)
  let q : ℝ := gN (f x) (ξ : TangentSpace J (f x)) (ξ : TangentSpace J (f x))
  let c : ℝ := (Real.sqrt |q|)⁻¹
  refine ⟨c • (ξ : TangentSpace J (f x)), if 0 < q then 1 else -1, ?_, ?_, ?_⟩
  · exact isNormalAt_smul gN f c ((mem_orthogonal_range_mfderiv_iff gN f x ξ).mp ξ.2)
  · split_ifs <;> simp
  · have hcsq : c ^ 2 * q = if 0 < q then 1 else -1 := by
      dsimp only [c, q]
      rw [inv_pow, Real.sq_sqrt (abs_nonneg _)]
      rcases lt_or_gt_of_ne hξ_sq_ne with hneg | hpos
      · simp only [hneg.not_gt, ↓reduceIte, abs_of_neg hneg]; field_simp
      · simp only [hpos, ↓reduceIte, abs_of_pos hpos]; field_simp
    calc
      gN (f x) (c • (ξ : TangentSpace J (f x))) (c • (ξ : TangentSpace J (f x)))
          = c ^ 2 * q := by simp only [map_smul, smul_apply, smul_eq_mul, q]; ring
      _ = if 0 < q then 1 else -1 := hcsq

omit [FiniteDimensional ℝ EM] in
/-- Every vector normal at `x` is a scalar multiple of a given unit normal `ν`:
`w = (ε * gN (f x) w ν) • ν`. -/
theorem eq_smul_unit_normal_of_isNormalAt (hf : IsPseudoIsometricImmersion gM gN f)
    (hcodim : Module.finrank ℝ EN = Module.finrank ℝ EM + 1) (x : M)
    {ν : TangentSpace J (f x)} {ε : ℝ} (hν : IsNormalAt gN f x ν) (hε : ε ^ 2 = 1)
    (hgν : gN (f x) ν ν = ε) {w : TangentSpace J (f x)} (hw : IsNormalAt gN f x w) :
    w = (ε * gN (f x) w ν) • ν := by
  have hsplit := codimOne_normal_splitting gM gN f hf hcodim x
  set W := LinearMap.range (mfderiv I J f x).toLinearMap
  set Wp := (gN (f x)).toBilinForm.orthogonal W
  have hdimWp : Module.finrank ℝ Wp = 1 := hsplit.2.2.2.1
  have hε_ne : ε ≠ 0 := fun h ↦ by rw [h] at hε; norm_num at hε
  have hν_ne : ν ≠ 0 := fun h ↦ by rw [h] at hgν; simp at hgν; exact hε_ne hgν.symm
  let νsub : Wp := ⟨ν, (mem_orthogonal_range_mfderiv_iff gN f x ν).mpr hν⟩
  let wsub : Wp := ⟨w, (mem_orthogonal_range_mfderiv_iff gN f x w).mpr hw⟩
  have hνsub_ne : νsub ≠ 0 := fun h ↦ hν_ne (congrArg Subtype.val h)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' νsub hνsub_ne).mp hdimWp wsub
  have hw_eq : w = c • ν := (congrArg Subtype.val hc).symm
  have hpair : gN (f x) w ν = c * ε := by
    rw [hw_eq, map_smul, smul_apply, smul_eq_mul, hgν]
  have hc_eq : c = ε * gN (f x) w ν := by
    calc c = c * ε ^ 2 := by rw [hε, mul_one]
    _ = ε * (c * ε) := by ring
    _ = ε * gN (f x) w ν := by rw [hpair]
  exact hw_eq.trans (congrArg (· • ν) hc_eq)

/-- Extending a basis `b : ι → T_x M` by a unit normal `ν` gives the `Option ι`-indexed basis
`(ν, df_x (b i))` of `T_{f x} N`. -/
def extendBasisWithUnitNormal (hf : IsPseudoIsometricImmersion gM gN f)
    (hcodim : Module.finrank ℝ EN = Module.finrank ℝ EM + 1) (x : M)
    (ν : TangentSpace J (f x)) (ε : ℝ) (hν : IsNormalAt gN f x ν) (hε : ε ^ 2 = 1)
    (hgν : gN (f x) ν ν = ε) {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ (TangentSpace I x)) :
    Module.Basis (Option ι) ℝ (TangentSpace J (f x)) :=
  let vfam : Option ι → TangentSpace J (f x) := fun
    | none => ν
    | some i => mfderiv I J f x (b i)
  basisOfLinearIndependentOfCardEqFinrank
    (Fintype.linearIndependent_iff.2 fun c hc ↦ by
      have hc0 : c none = 0 := by
        have hpair : gN (f x) (∑ α : Option ι, c α • vfam α) ν = 0 := by
          rw [hc, map_zero, zero_apply]
        rw [Fintype.sum_option, map_add, add_apply, map_smul, smul_apply, smul_eq_mul] at hpair
        have hnone : vfam none = ν := rfl
        have hsome (i : ι) : vfam (some i) = mfderiv I J f x (b i) := rfl
        rw [hnone, hgν] at hpair
        have hsum0 : gN (f x) (∑ i : ι, c (some i) • vfam (some i)) ν = 0 := by
          rw [map_sum, sum_apply]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          rw [hsome i, map_smul, smul_apply, smul_eq_mul, gN.apply_comm,
            (isNormalAt_iff gN f x ν).mp hν (b i), mul_zero]
        rw [hsum0, add_zero] at hpair
        have hε_ne : ε ≠ 0 := fun h ↦ by rw [h] at hε; norm_num at hε
        exact (mul_eq_zero.mp hpair).resolve_right hε_ne
      have htan : mfderiv I J f x (∑ i : ι, c (some i) • b i) = 0 := by
        rw [Fintype.sum_option, hc0, zero_smul, zero_add] at hc
        simpa only [vfam, map_sum, map_smul] using hc
      have hci := (Fintype.linearIndependent_iff.mp b.linearIndependent) (fun i ↦ c (some i))
        ((hf.injective_mfderiv x) (by simpa using htan))
      rintro (_ | i); exacts [hc0, hci i])
    (by
      have hdimM : Fintype.card ι = Module.finrank ℝ EM := (Module.finrank_eq_card_basis b).symm
      have hdimN : Module.finrank ℝ (TangentSpace J (f x)) = Module.finrank ℝ EN := rfl
      rw [Fintype.card_option, hdimM, ← hcodim, hdimN])

omit [FiniteDimensional ℝ EM] [FiniteDimensional ℝ EN] in
@[simp]
theorem extendBasisWithUnitNormal_none (hf : IsPseudoIsometricImmersion gM gN f)
    (hcodim : Module.finrank ℝ EN = Module.finrank ℝ EM + 1) (x : M)
    (ν : TangentSpace J (f x)) (ε : ℝ) (hν : IsNormalAt gN f x ν) (hε : ε ^ 2 = 1)
    (hgν : gN (f x) ν ν = ε) {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ (TangentSpace I x)) :
    extendBasisWithUnitNormal gM gN f hf hcodim x ν ε hν hε hgν b none = ν := by
  simp [extendBasisWithUnitNormal]

omit [FiniteDimensional ℝ EM] [FiniteDimensional ℝ EN] in
@[simp]
theorem extendBasisWithUnitNormal_some (hf : IsPseudoIsometricImmersion gM gN f)
    (hcodim : Module.finrank ℝ EN = Module.finrank ℝ EM + 1) (x : M)
    (ν : TangentSpace J (f x)) (ε : ℝ) (hν : IsNormalAt gN f x ν) (hε : ε ^ 2 = 1)
    (hgν : gN (f x) ν ν = ε) {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ (TangentSpace I x)) (i : ι) :
    extendBasisWithUnitNormal gM gN f hf hcodim x ν ε hν hε hgν b (some i) =
      mfderiv I J f x (b i) := by
  simp [extendBasisWithUnitNormal]

/-- The explicit `gN (f x)`-dual family `(ε ν, df_x e^i)` associated with `b` and a unit
normal `ν`. -/
def extendDualWithUnitNormal (x : M) (ν : TangentSpace J (f x)) (ε : ℝ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ (TangentSpace I x)) :
    Option ι → TangentSpace J (f x) := fun
  | none => ε • ν
  | some i => mfderiv I J f x ((gM x).toBilinForm.dualBasis (gM.nondegenerate x) b i)

omit [FiniteDimensional ℝ EM] [FiniteDimensional ℝ EN] [IsManifold J ∞ N] in
@[simp]
theorem extendDualWithUnitNormal_none (x : M) (ν : TangentSpace J (f x)) (ε : ℝ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ (TangentSpace I x)) :
    extendDualWithUnitNormal gM f x ν ε b none = ε • ν := by rfl

omit [FiniteDimensional ℝ EM] [FiniteDimensional ℝ EN] [IsManifold J ∞ N] in
@[simp]
theorem extendDualWithUnitNormal_some (x : M) (ν : TangentSpace J (f x)) (ε : ℝ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ (TangentSpace I x)) (i : ι) :
    extendDualWithUnitNormal gM f x ν ε b (some i) =
      mfderiv I J f x ((gM x).toBilinForm.dualBasis (gM.nondegenerate x) b i) := by rfl

omit [FiniteDimensional ℝ EM] [FiniteDimensional ℝ EN] in
/-- The `gN (f x)`-dual basis of `(ν, df_x e_i)` is `(ε ν, df_x e^i)`. -/
theorem dualBasis_extendBasisWithUnitNormal_eq (hf : IsPseudoIsometricImmersion gM gN f)
    (hcodim : Module.finrank ℝ EN = Module.finrank ℝ EM + 1) (x : M)
    (ν : TangentSpace J (f x)) (ε : ℝ) (hν : IsNormalAt gN f x ν) (hε : ε ^ 2 = 1)
    (hgν : gN (f x) ν ν = ε) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x)) :
    ((gN (f x)).toBilinForm.dualBasis (gN.nondegenerate (f x))
        (extendBasisWithUnitNormal gM gN f hf hcodim x ν ε hν hε hgν b) :
      Option ι → TangentSpace J (f x)) =
      extendDualWithUnitNormal gM f x ν ε b := by
  refine ((gN (f x)).toBilinForm.dualBasis_eq_iff (gN.nondegenerate (f x)) _ _).2 fun α β ↦ ?_
  cases α with
  | none =>
    cases β with
    | none =>
      rw [extendDualWithUnitNormal_none, extendBasisWithUnitNormal_none]
      simp [ContinuousLinearMap.toBilinForm_apply, hgν, ← sq, hε]
    | some j =>
      rw [extendDualWithUnitNormal_none, extendBasisWithUnitNormal_some]
      simp [ContinuousLinearMap.toBilinForm_apply, (isNormalAt_iff gN f x ν).mp hν (b j)]
  | some i =>
    cases β with
    | none =>
      rw [extendDualWithUnitNormal_some, extendBasisWithUnitNormal_none]
      simp [ContinuousLinearMap.toBilinForm_apply, gN.apply_comm, (isNormalAt_iff gN f x ν).mp hν]
    | some j =>
      rw [extendDualWithUnitNormal_some, extendBasisWithUnitNormal_some]
      simp only [ContinuousLinearMap.toBilinForm_apply,
        (isPseudoIsometricImmersion_iff gM gN f).mp hf x, Option.some.injEq]
      exact ((gM x).toBilinForm.dualBasis_eq_iff (gM.nondegenerate x) b _).1 rfl i j

omit [FiniteDimensional ℝ EM] in
/-- **Lorentzian spacelike/timelike dichotomy.** If `(N, g_N)` has Lorentzian signature `(m, 1)` at
`f x` and `ν` is a unit normal at `x` with `gN(f x)(ν, ν) = ε ∈ {+1, -1}`, then either `(g_M)_x`
is positive definite (`ε = -1`, spacelike hypersurface) or `1 ≤ m` and `(g_M)_x` has Lorentzian
signature `(m - 1, 1)` (`ε = +1`, timelike hypersurface). -/
theorem lorentzian_hypersurface_dichotomy (hf : IsPseudoIsometricImmersion gM gN f)
    (hcodim : Module.finrank ℝ EN = Module.finrank ℝ EM + 1) (x : M)
    (hLor : gN.signature (f x) = (Module.finrank ℝ EM, 1))
    {ν : TangentSpace J (f x)} {ε : ℝ} (hν : IsNormalAt gN f x ν)
    (hε : ε = 1 ∨ ε = -1) (hgν : gN (f x) ν ν = ε) :
    (ε = -1 ∧ ((gM x).toBilinForm).toQuadraticMap.PosDef) ∨
      (1 ≤ Module.finrank ℝ EM ∧ ε = 1 ∧ gM.signature x = (Module.finrank ℝ EM - 1, 1)) := by
  have hsplit := codimOne_normal_splitting gM gN f hf hcodim x
  set W := LinearMap.range (mfderiv I J f x).toLinearMap
  have hsigN : _root_.sigNeg (gN (f x)).toBilinForm.toQuadraticMap = 1 := by
    have := congrArg Prod.snd hLor; rwa [gN.signature_snd (f x)] at this
  let eW : TangentSpace I x ≃ₗ[ℝ] W :=
    LinearEquiv.ofInjective (mfderiv I J f x).toLinearMap hsplit.1
  have heqW : ((gN (f x)).toBilinForm.restrict W).toQuadraticMap.Equivalent
      (gM x).toBilinForm.toQuadraticMap := by
    refine ⟨eW.symm, fun w ↦ ?_⟩
    obtain ⟨u, hu⟩ := eW.surjective w
    have hu' : eW.symm w = u := by rw [← hu]; exact eW.symm_apply_apply u
    have hw' : (w : TangentSpace J (f x)) = mfderiv I J f x u := by rw [← hu]; rfl
    change (gM x).toBilinForm (eW.symm w) (eW.symm w) = (gN (f x)).toBilinForm w w
    rw [hu']
    change gM x u u = gN (f x) (w : TangentSpace J (f x)) (w : TangentSpace J (f x))
    rw [hw', (isPseudoIsometricImmersion_iff gM gN f).mp hf x u u]
  have hW_eq_orth : W = (gN (f x)).toBilinForm.orthogonal (ℝ ∙ ν) := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro z ⟨u, rfl⟩
      rw [_root_.LinearMap.BilinForm.mem_orthogonal_iff]
      intro y hy
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
      simp only [ContinuousLinearMap.coe_coe, map_smul, LinearMap.smul_apply, smul_eq_mul,
        ContinuousLinearMap.toBilinForm_apply]
      rw [(isNormalAt_iff gN f x ν).mp hν u, mul_zero]
    · have hdimW : Module.finrank ℝ W = Module.finrank ℝ EM := hsplit.2.1
      have hν_ne : ν ≠ 0 := fun h0 ↦ by
        rw [h0] at hgν; simp at hgν; rcases hε with rfl | rfl <;> norm_num at hgν
      have hspan_nd : ((gN (f x)).toBilinForm.restrict (ℝ ∙ ν)).Nondegenerate := by
        have hker : ∀ a : (ℝ ∙ ν), (∀ b : (ℝ ∙ ν),
            ((gN (f x)).toBilinForm.restrict (ℝ ∙ ν)) a b = 0) → a = 0 := by
          intro a ha
          obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp a.2
          have ha1 : gN (f x) (c • ν) ν = 0 := by
            have h0 := ha ⟨ν, Submodule.mem_span_singleton_self ν⟩
            rwa [_root_.LinearMap.BilinForm.restrict_apply, ← hc] at h0
          rw [map_smul, smul_apply, smul_eq_mul, hgν] at ha1
          have hc0 : c = 0 := by rcases hε with h1 | h1 <;> rw [h1] at ha1 <;> linarith
          exact Subtype.ext (by simp [← hc, hc0])
        exact ⟨hker, fun b hb ↦ hker b fun a ↦ by
          change gN (f x) (b : TangentSpace J (f x)) a = 0
          rw [gN.apply_comm]; exact hb a⟩
      have hcompl_ν := (PaperLib.LinearMap.BilinForm.nondegenerate_restrict_iff_isCompl_orthogonal
        (gN.symm (f x)) (ℝ ∙ ν)).mp hspan_nd
      have hsum_ν := Submodule.finrank_add_eq_of_isCompl hcompl_ν
      have hdim_span : Module.finrank ℝ (ℝ ∙ ν) = 1 := finrank_span_singleton hν_ne
      have hdim_amb : Module.finrank ℝ (TangentSpace J (f x)) = Module.finrank ℝ EN := rfl
      omega
  rcases hε with rfl | rfl
  · right
    have hsig_orth : _root_.sigNeg ((gN (f x)).toBilinForm.restrict
        ((gN (f x)).toBilinForm.orthogonal (ℝ ∙ ν))).toQuadraticMap = 1 :=
      PaperLib.LinearMap.BilinForm.sigNeg_orthogonal_spacelike_eq (gN.symm (f x)) hsigN
        (by rw [ContinuousLinearMap.toBilinForm_apply, hgν]; norm_num)
    rw [← hW_eq_orth, heqW.sigNeg_eq] at hsig_orth
    have hsigNegM : (gM.signature x).snd = 1 := by rwa [gM.signature_snd x]
    have hQnd : (gM x).toBilinForm.toQuadraticMap.Nondegenerate :=
      _root_.LinearMap.BilinForm.Nondegenerate.toQuadraticMap (gM.nondegenerate x)
        (LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ (gM.symm x).eq v u)
    have hsumSig : (gM.signature x).fst + (gM.signature x).snd = Module.finrank ℝ EM := by
      rw [gM.signature_fst x, gM.signature_snd x,
        _root_.QuadraticForm.sigPos_add_sigNeg_of_nondegenerate _ hQnd]
      rfl
    refine ⟨by omega, rfl, Prod.ext (by omega) hsigNegM⟩
  · left
    refine ⟨rfl, ?_⟩
    have hpos_orth : ((gN (f x)).toBilinForm.restrict
        ((gN (f x)).toBilinForm.orthogonal (ℝ ∙ ν))).toQuadraticMap.PosDef :=
      PaperLib.LinearMap.BilinForm.posDef_orthogonal_of_timelike (gN.symm (f x))
        (gN.nondegenerate (f x)) hsigN
        (by rw [ContinuousLinearMap.toBilinForm_apply, hgν]; norm_num)
    rw [← hW_eq_orth] at hpos_orth
    intro u hu
    have hne : eW u ≠ 0 := fun h ↦ hu (eW.injective (by simpa using h))
    have hpos : 0 < gN (f x) (mfderiv I J f x u) (mfderiv I J f x u) := hpos_orth (eW u) hne
    rwa [(isPseudoIsometricImmersion_iff gM gN f).mp hf x u u] at hpos

end CodimOneSplitting

/-! ### 3. Scalar Second Fundamental Form, Factorization, and Mean Curvature -/

section ScalarSFF

variable {EM HM M EN HN N : Type*}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
  [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M]
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN}
  [TopologicalSpace N] [ChartedSpace HN N] [IsManifold J ∞ N]
  (cov : CovariantDerivative J EN (TangentSpace J : N → Type _))
  (gM : ContMDiffNondegenerateMetric (I := I) (M := M))
  (gN : ContMDiffNondegenerateMetric (I := J) (M := N)) (f : C^∞⟮I, M; J, N⟯)
  (hf : IsPseudoIsometricImmersion gM gN f)

/-- The **scalar second fundamental form** `K_ν(x)(u, v) = -(g_N)_{f x}(σ_x(u, v), ν)` relative to
`ν ∈ T_{f x} N`. -/
def scalarSecondFundForm (x : M) (ν : TangentSpace J (f x)) :
    _root_.LinearMap.BilinForm ℝ (TangentSpace I x) :=
  LinearMap.mk₂ ℝ (fun u v ↦ -(gN (f x) (secondFundForm cov gM gN f x u v) ν))
    (fun u₁ u₂ v ↦ by rw [secondFundForm_add_left, map_add, add_apply]; ring)
    (fun c u v ↦ by rw [secondFundForm_smul_left, map_smul, smul_apply, smul_eq_mul]; ring)
    (fun u v₁ v₂ ↦ by rw [secondFundForm_add_right cov gM gN f hf, map_add, add_apply]; ring)
    (fun c u v ↦ by
      rw [secondFundForm_smul_right cov gM gN f hf, map_smul, smul_apply, smul_eq_mul]; ring)

theorem scalarSecondFundForm_def (x : M) (ν : TangentSpace J (f x)) :
    scalarSecondFundForm cov gM gN f hf x ν =
      LinearMap.mk₂ ℝ (fun u v ↦ -(gN (f x) (secondFundForm cov gM gN f x u v) ν))
        (fun u₁ u₂ v ↦ by rw [secondFundForm_add_left, map_add, add_apply]; ring)
        (fun c u v ↦ by rw [secondFundForm_smul_left, map_smul, smul_apply, smul_eq_mul]; ring)
        (fun u v₁ v₂ ↦ by rw [secondFundForm_add_right cov gM gN f hf, map_add, add_apply]; ring)
        (fun c u v ↦ by
          rw [secondFundForm_smul_right cov gM gN f hf, map_smul, smul_apply,
            smul_eq_mul]; ring) := by rfl

@[simp, grind =]
theorem scalarSecondFundForm_apply (x : M) (ν : TangentSpace J (f x))
    (u v : TangentSpace I x) :
    scalarSecondFundForm cov gM gN f hf x ν u v =
      -(gN (f x) (secondFundForm cov gM gN f x u v) ν) := by rfl

/-- The **unnormalized scalar mean curvature** `H_ν(x) = tr_{g_M}(K_ν(x))`. -/
def scalarMeanCurvature (x : M) (ν : TangentSpace J (f x)) : ℝ :=
  (gM x).toBilinForm.metricTrace (gM.nondegenerate x) (scalarSecondFundForm cov gM gN f hf x ν)

theorem scalarMeanCurvature_def (x : M) (ν : TangentSpace J (f x)) :
    scalarMeanCurvature cov gM gN f hf x ν =
      (gM x).toBilinForm.metricTrace (gM.nondegenerate x)
        (scalarSecondFundForm cov gM gN f hf x ν) := by rfl

/-- The **traceless second fundamental form** `K_ν°(x) = K_ν(x) - (H_ν(x) / m) (g_M)_x`. -/
def tracelessSecondFundForm (x : M) (ν : TangentSpace J (f x)) :
    _root_.LinearMap.BilinForm ℝ (TangentSpace I x) :=
  TauCeti.Manifold.traceFreeShear (gM x).toBilinForm (gM.nondegenerate x)
    (scalarSecondFundForm cov gM gN f hf x ν)

theorem tracelessSecondFundForm_def (x : M) (ν : TangentSpace J (f x)) :
    tracelessSecondFundForm cov gM gN f hf x ν =
      TauCeti.Manifold.traceFreeShear (gM x).toBilinForm (gM.nondegenerate x)
        (scalarSecondFundForm cov gM gN f hf x ν) := by rfl

@[simp, grind =]
theorem tracelessSecondFundForm_apply (x : M) (ν : TangentSpace J (f x))
    (u v : TangentSpace I x) :
    tracelessSecondFundForm cov gM gN f hf x ν u v =
      scalarSecondFundForm cov gM gN f hf x ν u v -
        (scalarMeanCurvature cov gM gN f hf x ν /
          (Module.finrank ℝ (TangentSpace I x) : ℝ)) * gM x u v := by rfl

/-- The **momentum constraint tensor** `P_ν(x) = K_ν(x) - H_ν(x) (g_M)_x`. -/
def momentumTensor (x : M) (ν : TangentSpace J (f x)) :
    _root_.LinearMap.BilinForm ℝ (TangentSpace I x) :=
  scalarSecondFundForm cov gM gN f hf x ν -
    scalarMeanCurvature cov gM gN f hf x ν • (gM x).toBilinForm

theorem momentumTensor_def (x : M) (ν : TangentSpace J (f x)) :
    momentumTensor cov gM gN f hf x ν =
      scalarSecondFundForm cov gM gN f hf x ν -
        scalarMeanCurvature cov gM gN f hf x ν • (gM x).toBilinForm := by rfl

@[simp, grind =]
theorem momentumTensor_apply (x : M) (ν : TangentSpace J (f x))
    (u v : TangentSpace I x) :
    momentumTensor cov gM gN f hf x ν u v =
      scalarSecondFundForm cov gM gN f hf x ν u v -
        scalarMeanCurvature cov gM gN f hf x ν * gM x u v := by rfl

/-- When `cov` is torsion-free, `scalarSecondFundForm` is symmetric. -/
theorem isSymm_scalarSecondFundForm (ht : cov.torsion = 0) (x : M)
    (ν : TangentSpace J (f x)) :
    (scalarSecondFundForm cov gM gN f hf x ν).IsSymm :=
  ⟨fun u v ↦ by
    simp only [scalarSecondFundForm_apply,
      secondFundForm_comm_of_torsion_eq_zero cov gM gN f ht hf x u v]⟩

/-- Shape-operator duality: `K_ν(x)(u, v) = -(g_M)_x(A_ν u, v)`. -/
theorem scalarSecondFundForm_eq_neg_gM_submanifoldShapeOp (x : M)
    (ν : TangentSpace J (f x)) (u v : TangentSpace I x) :
    scalarSecondFundForm cov gM gN f hf x ν u v =
      -(gM x (TauCeti.Manifold.submanifoldShapeOp cov gM gN f hf x ν u) v) := by
  rw [scalarSecondFundForm_apply,
    TauCeti.Manifold.gM_submanifoldShapeOp_eq_gN_secondFundForm cov gM gN f hf x ν u v]

/-- Metric-op correspondence: `K_ν♯ = -A_ν` as linear endomorphisms of `T_x M`. -/
theorem metricOp_scalarSecondFundForm (x : M) (ν : TangentSpace J (f x)) :
    (gM x).toBilinForm.metricOp (gM.nondegenerate x)
        (scalarSecondFundForm cov gM gN f hf x ν) =
      -({ toFun := TauCeti.Manifold.submanifoldShapeOp cov gM gN f hf x ν
          map_add' := submanifoldShapeOp_add_right cov gM gN f hf x ν
          map_smul' := fun c u ↦ submanifoldShapeOp_smul_right cov gM gN f hf x c ν u } :
          TangentSpace I x →ₗ[ℝ] TangentSpace I x) := by
  rw [eq_comm, _root_.LinearMap.BilinForm.eq_metricOp_iff (gM.nondegenerate x)]
  intro u v
  simp only [LinearMap.neg_apply, LinearMap.coe_mk, AddHom.coe_mk, map_neg,
    ContinuousLinearMap.toBilinForm_apply]
  exact (scalarSecondFundForm_eq_neg_gM_submanifoldShapeOp cov gM gN f hf x ν u v).symm

/-- Trace identity: `H_ν(x) = -tr(A_ν)`. -/
theorem scalarMeanCurvature_eq_neg_trace_submanifoldShapeOp (x : M)
    (ν : TangentSpace J (f x)) :
    scalarMeanCurvature cov gM gN f hf x ν =
      -(LinearMap.trace ℝ (TangentSpace I x)
        { toFun := TauCeti.Manifold.submanifoldShapeOp cov gM gN f hf x ν
          map_add' := submanifoldShapeOp_add_right cov gM gN f hf x ν
          map_smul' := fun c u ↦ submanifoldShapeOp_smul_right cov gM gN f hf x c ν u }) := by
  rw [scalarMeanCurvature_def, _root_.LinearMap.BilinForm.metricTrace_def,
    metricOp_scalarSecondFundForm, map_neg]

/-- **Codimension-one factorization of the second fundamental form**: relative to a unit normal `ν`
with `gN(f x)(ν, ν) = ε` (`ε² = 1`), `σ_x(u, v) = -ε K_ν(x)(u, v) ν`. -/
theorem secondFundForm_eq_smul_unit_normal
    (hcodim : Module.finrank ℝ EN = Module.finrank ℝ EM + 1) (x : M)
    {ν : TangentSpace J (f x)} {ε : ℝ} (hν : IsNormalAt gN f x ν) (hε : ε ^ 2 = 1)
    (hgν : gN (f x) ν ν = ε) (u v : TangentSpace I x) :
    secondFundForm cov gM gN f x u v =
      (-(ε * scalarSecondFundForm cov gM gN f hf x ν u v)) • ν := by
  have h := eq_smul_unit_normal_of_isNormalAt gM gN f hf hcodim x hν hε hgν
    (isNormalAt_secondFundForm cov gM gN f hf x u v)
  rw [h, scalarSecondFundForm_apply]
  congr 1; ring

/-- Pairing two values of `secondFundForm` relative to a unit normal `ν` with `gN(f x)(ν, ν) = ε`:
`gN(f x)(σ_x(u, v), σ_x(w, z)) = ε K_ν(x)(u, v) K_ν(x)(w, z)`. -/
theorem gN_secondFundForm_secondFundForm
    (hcodim : Module.finrank ℝ EN = Module.finrank ℝ EM + 1) (x : M)
    {ν : TangentSpace J (f x)} {ε : ℝ} (hν : IsNormalAt gN f x ν) (hε : ε ^ 2 = 1)
    (hgν : gN (f x) ν ν = ε) (u v w z : TangentSpace I x) :
    gN (f x) (secondFundForm cov gM gN f x u v) (secondFundForm cov gM gN f x w z) =
      ε * scalarSecondFundForm cov gM gN f hf x ν u v *
        scalarSecondFundForm cov gM gN f hf x ν w z := by
  rw [secondFundForm_eq_smul_unit_normal cov gM gN f hf hcodim x hν hε hgν u v,
    secondFundForm_eq_smul_unit_normal cov gM gN f hf hcodim x hν hε hgν w z]
  simp only [map_smul, smul_apply, smul_eq_mul, hgν]
  linear_combination (scalarSecondFundForm cov gM gN f hf x ν u v *
    scalarSecondFundForm cov gM gN f hf x ν w z * ε) * hε

/-- Mean curvature vector in codimension one:
`meanCurvature = (-ε * H_ν / m) • ν`. -/
theorem meanCurvature_eq_smul_unit_normal
    (hcodim : Module.finrank ℝ EN = Module.finrank ℝ EM + 1) (x : M)
    {ν : TangentSpace J (f x)} {ε : ℝ} (hν : IsNormalAt gN f x ν) (hε : ε ^ 2 = 1)
    (hgν : gN (f x) ν ν = ε) :
    TauCeti.Manifold.meanCurvature cov gM gN f hf x =
      ((-(ε * scalarMeanCurvature cov gM gN f hf x ν)) / (Module.finrank ℝ EM : ℝ)) • ν := by
  let b := Module.finBasis ℝ (TangentSpace I x)
  let d := (gM x).toBilinForm.dualBasis (gM.nondegenerate x) b
  rw [TauCeti.Manifold.meanCurvature_def,
    _root_.LinearMap.BilinForm.metricContract_eq_sum_dualBasis _ (gM.nondegenerate x) _ b]
  simp only [secondFundFormBilin_apply,
    secondFundForm_eq_smul_unit_normal cov gM gN f hf hcodim x hν hε hgν]
  rw [← Finset.sum_smul, smul_smul]
  congr 1
  have hsum : ∑ i, -(ε * scalarSecondFundForm cov gM gN f hf x ν (d i) (b i)) =
      -(ε * scalarMeanCurvature cov gM gN f hf x ν) := by
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum,
      ← _root_.LinearMap.BilinForm.metricTrace_eq_sum_dualBasis _ (gM.nondegenerate x) _ b,
      ← scalarMeanCurvature_def]
  rw [hsum]; ring

/-- Dual-basis formula for `scalarMeanCurvature`: `H_ν(x) = ∑ i, K_ν(x)(e^i, e_i)`. -/
theorem scalarMeanCurvature_eq_sum_dualBasis (x : M) (ν : TangentSpace J (f x))
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ (TangentSpace I x)) :
    let d := (gM x).toBilinForm.dualBasis (gM.nondegenerate x) b
    scalarMeanCurvature cov gM gN f hf x ν =
      ∑ i, scalarSecondFundForm cov gM gN f hf x ν (d i) (b i) :=
  (gM x).toBilinForm.metricTrace_eq_sum_dualBasis (gM.nondegenerate x) _ b

/-- Dual-basis formula for `frobeniusNormSq (scalarSecondFundForm ...)`:
`|K_ν(x)|_{g_M}² = ∑ i, ∑ j, K_ν(x)(e^i, e_j) * K_ν(x)(e^j, e_i)` when `cov` is torsion-free. -/
theorem frobeniusNormSq_scalarSecondFundForm_eq_sum_dualBasis (ht : cov.torsion = 0)
    (x : M) (ν : TangentSpace J (f x)) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x)) :
    let d := (gM x).toBilinForm.dualBasis (gM.nondegenerate x) b
    PaperLib.LinearMap.BilinForm.frobeniusNormSq (gM x).toBilinForm (gM.nondegenerate x)
        (scalarSecondFundForm cov gM gN f hf x ν) =
      ∑ i, ∑ j, scalarSecondFundForm cov gM gN f hf x ν (d i) (b j) *
        scalarSecondFundForm cov gM gN f hf x ν (d j) (b i) :=
  frobeniusNormSq_eq_sum_dualBasis_symm (gM.symm x) (gM.nondegenerate x)
    (isSymm_scalarSecondFundForm cov gM gN f hf ht x ν) b

/-- Pseudo-orthonormal basis formula for `scalarMeanCurvature`:
`H_ν(x) = ∑ i, ε_i K_ν(x)(e_i, e_i)`. -/
theorem scalarMeanCurvature_eq_sum_pseudoOrthonormal (x : M) (ν : TangentSpace J (f x))
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ (TangentSpace I x))
    (ε : ι → ℝ) (hε : ∀ i, ε i ^ 2 = 1)
    (hb : ∀ i j, gM x (b i) (b j) = if i = j then ε i else 0) :
    scalarMeanCurvature cov gM gN f hf x ν =
      ∑ i, ε i * scalarSecondFundForm cov gM gN f hf x ν (b i) (b i) :=
  (gM x).toBilinForm.metricTrace_eq_sum_pseudoOrthonormal (gM.nondegenerate x) _ b ε hε hb

/-- Pseudo-orthonormal basis formula for `frobeniusNormSq (scalarSecondFundForm ...)`:
`|K_ν(x)|_{g_M}² = ∑ i, ∑ j, ε_i ε_j K_ν(x)(e_i, e_j)²` when `cov` is torsion-free. -/
theorem frobeniusNormSq_scalarSecondFundForm_eq_sum_pseudoOrthonormal (ht : cov.torsion = 0)
    (x : M) (ν : TangentSpace J (f x)) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x)) (ε : ι → ℝ) (hε : ∀ i, ε i ^ 2 = 1)
    (hb : ∀ i j, gM x (b i) (b j) = if i = j then ε i else 0) :
    PaperLib.LinearMap.BilinForm.frobeniusNormSq (gM x).toBilinForm (gM.nondegenerate x)
        (scalarSecondFundForm cov gM gN f hf x ν) =
      ∑ i, ∑ j, ε i * ε j * scalarSecondFundForm cov gM gN f hf x ν (b i) (b j) ^ 2 :=
  frobeniusNormSq_eq_sum_pseudoOrthonormal_symm (gM.symm x) (gM.nondegenerate x)
    (isSymm_scalarSecondFundForm cov gM gN f hf ht x ν) b ε hε hb

/-- **Pythagorean trace decomposition** of the scalar second fundamental form: whenever `m ≥ 1` and
`cov` is torsion-free, `|K_ν(x)|_{g_M}² = |K_ν°(x)|_{g_M}² + H_ν(x)² / m`. -/
theorem frobeniusNormSq_scalarSecondFundForm_eq_traceless_add (ht : cov.torsion = 0)
    (hm : 0 < Module.finrank ℝ EM) (x : M) (ν : TangentSpace J (f x)) :
    PaperLib.LinearMap.BilinForm.frobeniusNormSq (gM x).toBilinForm (gM.nondegenerate x)
        (scalarSecondFundForm cov gM gN f hf x ν) =
      PaperLib.LinearMap.BilinForm.frobeniusNormSq (gM x).toBilinForm (gM.nondegenerate x)
          (tracelessSecondFundForm cov gM gN f hf x ν) +
        scalarMeanCurvature cov gM gN f hf x ν ^ 2 / (Module.finrank ℝ EM : ℝ) := by
  have hsymK := isSymm_scalarSecondFundForm cov gM gN f hf ht x ν
  have hsymK0 := TauCeti.Manifold.isSymm_traceFreeShear (gM.symm x) (gM.nondegenerate x) hsymK
  have hdim_ne : Module.finrank ℝ (TangentSpace I x) ≠ 0 := hm.ne'
  simp_rw [tracelessSecondFundForm_def]
  rw [PaperLib.LinearMap.BilinForm.frobeniusNormSq_eq_bilinNormSq_of_isSymm (gM.nondegenerate x)
      hsymK,
    PaperLib.LinearMap.BilinForm.frobeniusNormSq_eq_bilinNormSq_of_isSymm (gM.nondegenerate x)
      hsymK0,
    TauCeti.Manifold.bilinNormSq_eq_traceFreeShear_add (gM x).toBilinForm (gM.nondegenerate x)
      hdim_ne (scalarSecondFundForm cov gM gN f hf x ν)]
  rfl

end ScalarSFF

/-! ### 4. Traced Gauss Equation and Hamiltonian Constraint -/

section HamiltonianConstraint

variable {EM HM M EN HN N : Type*}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
  [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M] [T2Space M]
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN}
  [TopologicalSpace N] [ChartedSpace HN N] [IsManifold J ∞ N] [T2Space N]
  (gM : ContMDiffNondegenerateMetric (I := I) (M := M))
  (gN : ContMDiffNondegenerateMetric (I := J) (M := N))
  (covN : CovariantDerivative J EN (TangentSpace J : N → Type _))
  [ContMDiffCovariantDerivative covN ∞]
  (f : C^∞⟮I, M; J, N⟯)

/-- Curvature tensors of any two smooth Levi-Civita connections of `gM` coincide pointwise. -/
private theorem curvatureTensor_eq_of_isLeviCivitaConnection
    {cov₁ cov₂ : CovariantDerivative I EM (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov₁ ∞] [ContMDiffCovariantDerivative cov₂ ∞]
    (h₁ : gM.IsLeviCivitaConnection cov₁) (h₂ : gM.IsLeviCivitaConnection cov₂)
    (x : M) (u v w : TangentSpace I x) :
    cov₁.curvatureTensor x u v w = cov₂.curvatureTensor x u v w := by
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I EM ∞ u
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I EM ∞ v
  obtain ⟨Z, hZ, rfl⟩ := exists_contMDiff_section_eq I EM ∞ w
  rw [cov₁.curvatureTensor_apply x hX hY hZ, cov₂.curvatureTensor_apply x hX hY hZ,
    cov₁.curvatureOperator_apply, cov₂.curvatureOperator_apply]
  have heq {W : Π z : M, TangentSpace I z} (hW : CMDiff ∞ (T% W)) {z : M}
      (u' : TangentSpace I z) :
      cov₁ W z u' = cov₂ W z u' :=
    h₁.uniqueness h₂ (hW.mdifferentiable (by simp) z) u'
  have hYZ : (fun z ↦ cov₁ Z z (Y z)) = fun z ↦ cov₂ Z z (Y z) := funext fun z ↦ heq hZ (Y z)
  have hXZ : (fun z ↦ cov₁ Z z (X z)) = fun z ↦ cov₂ Z z (X z) := funext fun z ↦ heq hZ (X z)
  rw [hYZ, hXZ, heq (cov₂.contMDiff_apply hY hZ), heq (cov₂.contMDiff_apply hX hZ), heq hZ]

/-- Antisymmetry of `curvatureTensor` in its first two arguments. -/
private theorem curvatureTensor_comm_first
    (cov : CovariantDerivative J EN (TangentSpace J : N → Type _))
    [ContMDiffCovariantDerivative cov ∞] (y : N) (a b : TangentSpace J y) :
    cov.curvatureTensor y a b = -cov.curvatureTensor y b a := by
  have h := cov.curvatureTensor_self y (a + b)
  simp only [map_add, LinearMap.add_apply, cov.curvatureTensor_self, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

omit [FiniteDimensional ℝ EM] [T2Space M] in
/-- **Ambient normal Ricci contraction** in a tangential dual basis `(e_i, e^i)`:
`Ric_{g_N}(ν, ν) = ∑ i, g_N(R^N(df e^i, ν)ν, df e_i) = ∑ i, g_N(R^N(ν, df e^i) df e_i, ν)`. -/
theorem ricciTensor_normal_normal_eq_sum (hf : IsPseudoIsometricImmersion gM gN f)
    (hcodim : Module.finrank ℝ EN = Module.finrank ℝ EM + 1)
    (hcovN : gN.IsLeviCivitaConnection covN) (x : M) {ν : TangentSpace J (f x)} {ε : ℝ}
    (hν : IsNormalAt gN f x ν) (hε : ε ^ 2 = 1) (hgν : gN (f x) ν ν = ε)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ (TangentSpace I x)) :
    let d := (gM x).toBilinForm.dualBasis (gM.nondegenerate x) b
    (covN.ricciTensor (f x) ν ν =
        ∑ i, gN (f x) (covN.curvatureTensor (f x) (mfderiv I J f x (d i)) ν ν)
          (mfderiv I J f x (b i))) ∧
      (covN.ricciTensor (f x) ν ν =
        ∑ i, gN (f x) (covN.curvatureTensor (f x) ν (mfderiv I J f x (d i))
          (mfderiv I J f x (b i))) ν) := by
  intro d
  let E := extendBasisWithUnitNormal gM gN f hf hcodim x ν ε hν hε hgν b
  let Ed := (gN (f x)).toBilinForm.dualBasis (gN.nondegenerate (f x)) E
  have hEd := dualBasis_extendBasisWithUnitNormal_eq gM gN f hf hcodim x ν ε hν hε hgν b
  have hEd_none : Ed none = ε • ν := by rw [congrFun hEd none, extendDualWithUnitNormal_none]
  have hE_none : E none = ν := extendBasisWithUnitNormal_none gM gN f hf hcodim x ν ε hν hε hgν b
  have hEd_some : ∀ i, Ed (some i) = mfderiv I J f x (d i) := fun i ↦ by
    rw [congrFun hEd (some i), extendDualWithUnitNormal_some]
  have hE_some : ∀ i, E (some i) = mfderiv I J f x (b i) := fun i ↦
    extendBasisWithUnitNormal_some gM gN f hf hcodim x ν ε hν hε hgν b i
  have hRic : covN.ricciTensor (f x) ν ν =
      ∑ α : Option ι, gN (f x) (covN.curvatureTensor (f x) (Ed α) ν ν) (E α) := by
    rw [gN.ricciTensor_eq_metricTrace covN (f x) ν ν,
      _root_.LinearMap.BilinForm.metricTrace_eq_sum_dualBasis _ (gN.nondegenerate (f x)) _ E]
    rfl
  rw [Fintype.sum_option] at hRic
  have hzero : gN (f x) (covN.curvatureTensor (f x) (Ed none) ν ν) (E none) = 0 := by
    simp only [hEd_none, hE_none, map_smul, LinearMap.smul_apply, covN.curvatureTensor_self,
      smul_zero, LinearMap.zero_apply, zero_apply, map_zero]
  have hfirst : covN.ricciTensor (f x) ν ν =
      ∑ i, gN (f x) (covN.curvatureTensor (f x) (mfderiv I J f x (d i)) ν ν)
        (mfderiv I J f x (b i)) := by
    rw [hRic, hzero, zero_add]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hEd_some i, hE_some i]
  refine ⟨hfirst, ?_⟩
  rw [hfirst]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [curvatureTensor_comm_first covN (f x) ν _, LinearMap.neg_apply, map_neg, neg_apply,
    hcovN.apply_curvatureTensor_eq_neg, gN.apply_comm]

omit [FiniteDimensional ℝ EM] [T2Space M] in
/-- **Ambient scalar curvature splitting**:
`Scal_{g_N}(f x) = 2 ε Ric_{g_N}(ν, ν) + ∑ i, ∑ j, g_N(R^N(df e^i, df e^j) df e_j, df e_i)`. -/
theorem scalarCurvature_ambient_eq_ricci_add_tangential
    (hf : IsPseudoIsometricImmersion gM gN f)
    (hcodim : Module.finrank ℝ EN = Module.finrank ℝ EM + 1)
    (hcovN : gN.IsLeviCivitaConnection covN) (x : M) {ν : TangentSpace J (f x)} {ε : ℝ}
    (hν : IsNormalAt gN f x ν) (hε : ε ^ 2 = 1) (hgν : gN (f x) ν ν = ε)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ (TangentSpace I x)) :
    let d := (gM x).toBilinForm.dualBasis (gM.nondegenerate x) b
    gN.scalarCurvature covN (f x) = 2 * ε * covN.ricciTensor (f x) ν ν +
      ∑ i, ∑ j, gN (f x) (covN.curvatureTensor (f x) (mfderiv I J f x (d i))
        (mfderiv I J f x (d j)) (mfderiv I J f x (b j))) (mfderiv I J f x (b i)) := by
  intro d
  let E := extendBasisWithUnitNormal gM gN f hf hcodim x ν ε hν hε hgν b
  let Ed := (gN (f x)).toBilinForm.dualBasis (gN.nondegenerate (f x)) E
  have hEd := dualBasis_extendBasisWithUnitNormal_eq gM gN f hf hcodim x ν ε hν hε hgν b
  have hEd_none : Ed none = ε • ν := by rw [congrFun hEd none, extendDualWithUnitNormal_none]
  have hE_none : E none = ν := extendBasisWithUnitNormal_none gM gN f hf hcodim x ν ε hν hε hgν b
  have hEd_some : ∀ i, Ed (some i) = mfderiv I J f x (d i) := fun i ↦ by
    rw [congrFun hEd (some i), extendDualWithUnitNormal_some]
  have hE_some : ∀ i, E (some i) = mfderiv I J f x (b i) := fun i ↦
    extendBasisWithUnitNormal_some gM gN f hf hcodim x ν ε hν hε hgν b i
  have hScal : gN.scalarCurvature covN (f x) = ε * covN.ricciTensor (f x) ν ν +
      ∑ j : ι, covN.ricciTensor (f x) (mfderiv I J f x (d j)) (mfderiv I J f x (b j)) := by
    rw [gN.scalarCurvature_def,
      _root_.LinearMap.BilinForm.metricTrace_eq_sum_dualBasis _ (gN.nondegenerate (f x)) _ E,
      Fintype.sum_option, hEd_none, hE_none, map_smul, LinearMap.smul_apply, smul_eq_mul]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [hEd_some j, hE_some j]
  have hRic_tan : ∀ j : ι,
      covN.ricciTensor (f x) (mfderiv I J f x (d j)) (mfderiv I J f x (b j)) =
        ε * gN (f x) (covN.curvatureTensor (f x) ν (mfderiv I J f x (d j))
          (mfderiv I J f x (b j))) ν +
          ∑ i : ι, gN (f x) (covN.curvatureTensor (f x) (mfderiv I J f x (d i))
            (mfderiv I J f x (d j)) (mfderiv I J f x (b j))) (mfderiv I J f x (b i)) := by
    intro j
    rw [gN.ricciTensor_eq_metricTrace covN (f x) _ _,
      _root_.LinearMap.BilinForm.metricTrace_eq_sum_dualBasis _ (gN.nondegenerate (f x)) _ E,
      Fintype.sum_option]
    congr 1
    · change gN (f x) (covN.curvatureTensor (f x) (Ed none) (mfderiv I J f x (d j))
        (mfderiv I J f x (b j))) (E none) = _
      simp only [hEd_none, hE_none, map_smul, LinearMap.smul_apply, smul_apply, smul_eq_mul]
    · exact Finset.sum_congr rfl fun i _ ↦ by
        change gN (f x) (covN.curvatureTensor (f x) (Ed (some i)) (mfderiv I J f x (d j))
          (mfderiv I J f x (b j))) (E (some i)) = _
        rw [hEd_some i, hE_some i]
  simp_rw [hRic_tan] at hScal
  rw [Finset.sum_add_distrib, ← Finset.mul_sum,
    ← (ricciTensor_normal_normal_eq_sum gM gN covN f hf hcodim hcovN x hν hε hgν b).2] at hScal
  rw [hScal, Finset.sum_comm]; ring

/-- **Traced Gauss scalar curvature identity**:
`Scal_{g_M}(x) = Scal_{g_N}(f x) - 2 ε Ric_{g_N}(ν, ν) + ε (H_ν(x)² - |K_ν(x)|_{g_M}²)`. -/
theorem scalarCurvature_traced_gauss (hf : IsPseudoIsometricImmersion gM gN f)
    (hcodim : Module.finrank ℝ EN = Module.finrank ℝ EM + 1)
    (hcovN : gN.IsLeviCivitaConnection covN) (x : M) {ν : TangentSpace J (f x)} {ε : ℝ}
    (hν : IsNormalAt gN f x ν) (hε : ε ^ 2 = 1) (hgν : gN (f x) ν ν = ε) :
    gM.scalarCurvature gM.leviCivitaConnection x =
      gN.scalarCurvature covN (f x) - 2 * ε * covN.ricciTensor (f x) ν ν +
        ε * (scalarMeanCurvature covN gM gN f hf x ν ^ 2 -
          PaperLib.LinearMap.BilinForm.frobeniusNormSq (gM x).toBilinForm (gM.nondegenerate x)
            (scalarSecondFundForm covN gM gN f hf x ν)) := by
  let b := Module.finBasis ℝ (TangentSpace I x)
  let d := (gM x).toBilinForm.dualBasis (gM.nondegenerate x) b
  have hcurv : ∀ u v w z : TangentSpace I x,
      gM x (gM.leviCivitaConnection.curvatureTensor x u v w) z =
        gN (f x) (covN.curvatureTensor (f x) (mfderiv I J f x u) (mfderiv I J f x v)
          (mfderiv I J f x w)) (mfderiv I J f x z) +
          ε * scalarSecondFundForm covN gM gN f hf x ν u z *
            scalarSecondFundForm covN gM gN f hf x ν v w -
          ε * scalarSecondFundForm covN gM gN f hf x ν v z *
            scalarSecondFundForm covN gM gN f hf x ν u w := by
    intro u v w z
    have hind_lc : gM.IsLeviCivitaConnection (inducedConn covN gM gN f hf) :=
      ⟨inducedConn_isMetricCompatible covN gM gN f hcovN.isMetricCompatible hf,
        inducedConn_torsion_eq_zero covN gM gN f hcovN.torsion hf⟩
    have hcurv_eq := curvatureTensor_eq_of_isLeviCivitaConnection gM hind_lc
      gM.isLeviCivitaConnection_leviCivitaConnection x u v w
    have hpair := congrArg (fun t ↦ gM x t z)
      (tanPull_curvatureTensor_eq covN gM gN f hf hcovN.isMetricCompatible x u v w)
    simp only [gM_tanPull, map_add, map_sub, add_apply, sub_apply,
      TauCeti.Manifold.gM_submanifoldShapeOp_eq_gN_secondFundForm, hcurv_eq] at hpair
    have h1 := gN_secondFundForm_secondFundForm covN gM gN f hf hcodim x hν hε hgν u z v w
    have h2 := gN_secondFundForm_secondFundForm covN gM gN f hf hcodim x hν hε hgν v z u w
    linarith
  have hScalM : gM.scalarCurvature gM.leviCivitaConnection x =
      ∑ i, ∑ j, gM x (gM.leviCivitaConnection.curvatureTensor x (d i) (d j) (b j)) (b i) := by
    rw [gM.scalarCurvature_def,
      _root_.LinearMap.BilinForm.metricTrace_eq_sum_dualBasis _ (gM.nondegenerate x) _ b]
    have hRic : ∀ j, gM.leviCivitaConnection.ricciTensor x (d j) (b j) =
        ∑ i, gM x (gM.leviCivitaConnection.curvatureTensor x (d i) (d j) (b j)) (b i) := fun j ↦ by
      rw [gM.ricciTensor_eq_metricTrace gM.leviCivitaConnection x _ _,
        _root_.LinearMap.BilinForm.metricTrace_eq_sum_dualBasis _ (gM.nondegenerate x) _ b]; rfl
    change ∑ j, gM.leviCivitaConnection.ricciTensor x (d j) (b j) = _
    simp_rw [hRic]; exact Finset.sum_comm
  rw [hScalM]; simp_rw [hcurv, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hAmb := scalarCurvature_ambient_eq_ricci_add_tangential gM gN covN f hf hcodim hcovN x hν hε
    hgν b
  have hamb_sum : ∑ i, ∑ j, gN (f x) (covN.curvatureTensor (f x) (mfderiv I J f x (d i))
        (mfderiv I J f x (d j)) (mfderiv I J f x (b j))) (mfderiv I J f x (b i)) =
      gN.scalarCurvature covN (f x) - 2 * ε * covN.ricciTensor (f x) ν ν := by linarith
  have hH_sq : ∑ i, ∑ j, ε * scalarSecondFundForm covN gM gN f hf x ν (d i) (b i) *
        scalarSecondFundForm covN gM gN f hf x ν (d j) (b j) =
      ε * scalarMeanCurvature covN gM gN f hf x ν ^ 2 := by
    have hH := scalarMeanCurvature_eq_sum_dualBasis covN gM gN f hf x ν b
    calc ∑ i, ∑ j, ε * scalarSecondFundForm covN gM gN f hf x ν (d i) (b i) *
          scalarSecondFundForm covN gM gN f hf x ν (d j) (b j)
        = ∑ i, ε * scalarSecondFundForm covN gM gN f hf x ν (d i) (b i) *
            (∑ j, scalarSecondFundForm covN gM gN f hf x ν (d j) (b j)) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.mul_sum]
      _ = ε * scalarMeanCurvature covN gM gN f hf x ν ^ 2 := by
          rw [← hH, ← Finset.sum_mul, ← Finset.mul_sum, ← hH]; ring
  have hK_sq : ∑ i, ∑ j, ε * scalarSecondFundForm covN gM gN f hf x ν (d j) (b i) *
        scalarSecondFundForm covN gM gN f hf x ν (d i) (b j) =
      ε * PaperLib.LinearMap.BilinForm.frobeniusNormSq (gM x).toBilinForm (gM.nondegenerate x)
        (scalarSecondFundForm covN gM gN f hf x ν) := by
    rw [frobeniusNormSq_scalarSecondFundForm_eq_sum_dualBasis covN gM gN f hf hcovN.torsion x ν b,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hamb_sum, hH_sq, hK_sq]; ring

/-- **General pseudo-Riemannian Hamiltonian constraint in Einstein-tensor form**:
`|K_ν(x)|_{g_M}² - H_ν(x)² + ε Scal_{g_M}(x) = -2 G_{g_N}(ν, ν) =`
`ε Scal_{g_N}(f x) - 2 Ric_{g_N}(ν, ν)`. -/
theorem hamiltonian_constraint (hf : IsPseudoIsometricImmersion gM gN f)
    (hcodim : Module.finrank ℝ EN = Module.finrank ℝ EM + 1)
    (hcovN : gN.IsLeviCivitaConnection covN) (x : M) {ν : TangentSpace J (f x)} {ε : ℝ}
    (hν : IsNormalAt gN f x ν) (hε : ε ^ 2 = 1) (hgν : gN (f x) ν ν = ε) :
    (PaperLib.LinearMap.BilinForm.frobeniusNormSq (gM x).toBilinForm (gM.nondegenerate x)
          (scalarSecondFundForm covN gM gN f hf x ν) -
        scalarMeanCurvature covN gM gN f hf x ν ^ 2 +
        ε * gM.scalarCurvature gM.leviCivitaConnection x =
      -2 * PaperLib.PseudoRiemannian.einsteinTensor gN covN (f x) ν ν) ∧
    (-2 * PaperLib.PseudoRiemannian.einsteinTensor gN covN (f x) ν ν =
      ε * gN.scalarCurvature covN (f x) - 2 * covN.ricciTensor (f x) ν ν) ∧
    (2 * ε * PaperLib.PseudoRiemannian.einsteinTensor gN covN (f x) ν ν =
      ε * (scalarMeanCurvature covN gM gN f hf x ν ^ 2 -
          PaperLib.LinearMap.BilinForm.frobeniusNormSq (gM x).toBilinForm (gM.nondegenerate x)
            (scalarSecondFundForm covN gM gN f hf x ν)) -
        gM.scalarCurvature gM.leviCivitaConnection x) := by
  have hG : PaperLib.PseudoRiemannian.einsteinTensor gN covN (f x) ν ν =
      covN.ricciTensor (f x) ν ν - gN.scalarCurvature covN (f x) / 2 * ε := by
    rw [PaperLib.PseudoRiemannian.einsteinTensor_apply, hgν]
  have hgauss := scalarCurvature_traced_gauss gM gN covN f hf hcodim hcovN x hν hε hgν
  refine ⟨(by
    rw [hG, hgauss]
    linear_combination (scalarMeanCurvature covN gM gN f hf x ν ^ 2 -
      PaperLib.LinearMap.BilinForm.frobeniusNormSq (gM x).toBilinForm (gM.nondegenerate x)
        (scalarSecondFundForm covN gM gN f hf x ν) - 2 * covN.ricciTensor (f x) ν ν) * hε),
    by rw [hG]; ring,
    (by rw [hG, hgauss]; linear_combination -gN.scalarCurvature covN (f x) * hε)⟩

/-- **Lorentzian spacelike Hamiltonian constraint** (`ε = -1`, timelike unit normal `ν`):
`Scal_{g_M}(x) + H_ν(x)² - |K_ν(x)|_{g_M}² = 2 G_{g_N}(ν, ν) =`
`Scal_{g_N}(f x) + 2 Ric_{g_N}(ν, ν)`. -/
theorem hamiltonian_constraint_lorentzian_spacelike (hf : IsPseudoIsometricImmersion gM gN f)
    (hcodim : Module.finrank ℝ EN = Module.finrank ℝ EM + 1)
    (hcovN : gN.IsLeviCivitaConnection covN) (x : M) {ν : TangentSpace J (f x)}
    (hν : IsNormalAt gN f x ν) (hgν : gN (f x) ν ν = -1) :
    (gM.scalarCurvature gM.leviCivitaConnection x +
        scalarMeanCurvature covN gM gN f hf x ν ^ 2 -
        PaperLib.LinearMap.BilinForm.frobeniusNormSq (gM x).toBilinForm (gM.nondegenerate x)
          (scalarSecondFundForm covN gM gN f hf x ν) =
      2 * PaperLib.PseudoRiemannian.einsteinTensor gN covN (f x) ν ν) ∧
    (2 * PaperLib.PseudoRiemannian.einsteinTensor gN covN (f x) ν ν =
      gN.scalarCurvature covN (f x) + 2 * covN.ricciTensor (f x) ν ν) := by
  have hc := hamiltonian_constraint gM gN covN f hf hcodim hcovN x hν
    (by norm_num : (-1 : ℝ) ^ 2 = 1) hgν
  exact ⟨by linarith [hc.1], by linarith [hc.2.1]⟩

/-- **Lorentzian timelike Hamiltonian constraint** (`ε = +1`, spacelike unit normal `ν`):
`Scal_{g_M}(x) - H_ν(x)² + |K_ν(x)|_{g_M}² = -2 G_{g_N}(ν, ν) =`
`Scal_{g_N}(f x) - 2 Ric_{g_N}(ν, ν)`. -/
theorem hamiltonian_constraint_lorentzian_timelike (hf : IsPseudoIsometricImmersion gM gN f)
    (hcodim : Module.finrank ℝ EN = Module.finrank ℝ EM + 1)
    (hcovN : gN.IsLeviCivitaConnection covN) (x : M) {ν : TangentSpace J (f x)}
    (hν : IsNormalAt gN f x ν) (hgν : gN (f x) ν ν = 1) :
    (gM.scalarCurvature gM.leviCivitaConnection x -
        scalarMeanCurvature covN gM gN f hf x ν ^ 2 +
        PaperLib.LinearMap.BilinForm.frobeniusNormSq (gM x).toBilinForm (gM.nondegenerate x)
          (scalarSecondFundForm covN gM gN f hf x ν) =
      -2 * PaperLib.PseudoRiemannian.einsteinTensor gN covN (f x) ν ν) ∧
    (-2 * PaperLib.PseudoRiemannian.einsteinTensor gN covN (f x) ν ν =
      gN.scalarCurvature covN (f x) - 2 * covN.ricciTensor (f x) ν ν) := by
  have hc := hamiltonian_constraint gM gN covN f hf hcodim hcovN x hν
    (by norm_num : (1 : ℝ) ^ 2 = 1) hgν
  exact ⟨by linarith [hc.1], by linarith [hc.2.1]⟩

end HamiltonianConstraint

/-! ### 5. Traced Gauss--Codazzi Equation and Momentum Constraint -/

section MomentumConstraint

variable {EM HM M EN HN N : Type*}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
  [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M] [T2Space M]
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN}
  [TopologicalSpace N] [ChartedSpace HN N] [IsManifold J ∞ N] [T2Space N]
  (gM : ContMDiffNondegenerateMetric (I := I) (M := M))
  (gN : ContMDiffNondegenerateMetric (I := J) (M := N))
  (covN : CovariantDerivative J EN (TangentSpace J : N → Type _))
  [ContMDiffCovariantDerivative covN ∞]
  (f : C^∞⟮I, M; J, N⟯)

omit [FiniteDimensional ℝ EM] [IsManifold I ∞ M] [T2Space M] [T2Space N] in
/-- Differentiability of `y ↦ gN (f y) (V y) (W y)` for differentiable sections `V, W` of
`f *ᵖ TN`. -/
private theorem mdifferentiableAt_gN_pullback_apply
    {V W : Π y : M, TangentSpace J (f y)} {x : M}
    (hV : MDifferentiableAt I (I.prod 𝓘(ℝ, EN))
      (fun y ↦ TotalSpace.mk' EN (E := (f : M → N) *ᵖ (TangentSpace J)) y (V y)) x)
    (hW : MDifferentiableAt I (I.prod 𝓘(ℝ, EN))
      (fun y ↦ TotalSpace.mk' EN (E := (f : M → N) *ᵖ (TangentSpace J)) y (W y)) x) :
    MDiffAt (fun y ↦ gN (f y) (V y) (W y)) x := by
  let b := Module.finBasis ℝ EN
  let e := trivializationAt EN (TangentSpace J : N → Type _) (f x)
  have hx : f x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt EN (TangentSpace J) (f x)
  have hnb : ∀ᶠ y in 𝓝 x, f y ∈ e.baseSet :=
    f.contMDiff.continuous.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds hx)
  have hfrN (i : Fin (Module.finrank ℝ EN)) : MDiffAt (T% (e.localFrame b i)) (f x) :=
    ((e.contMDiffOn_localFrame_baseSet 1 b i).mdifferentiableOn one_ne_zero).mdifferentiableAt
      (e.open_baseSet.mem_nhds hx)
  let coord (S : Π y : M, TangentSpace J (f y)) (i : Fin (Module.finrank ℝ EN)) (y : M) : ℝ :=
    b.coord i (e.continuousLinearMapAt ℝ (f y) (S y))
  have hcoord (S : Π y : M, TangentSpace J (f y))
      (hS : MDifferentiableAt I (I.prod 𝓘(ℝ, EN))
        (fun y ↦ TotalSpace.mk' EN (E := (f : M → N) *ᵖ (TangentSpace J)) y (S y)) x)
      (i : Fin (Module.finrank ℝ EN)) : MDiffAt (coord S i) x := by
    have hS0 : MDiffAt (fun y ↦ e.continuousLinearMapAt ℝ (f y) (S y)) x :=
      ((mdifferentiableAt_section (IB := I) (F := EN)
        (E := (f : M → N) *ᵖ (TangentSpace J)) (s := S)).mp hS).congr_of_eventuallyEq
        (hnb.mono fun y hy ↦ e.continuousLinearMapAt_apply_of_mem ℝ hy (S y))
    exact (LinearMap.toContinuousLinearMap (b.coord i)).mdifferentiableAt.comp x hS0
  have hrep (S : Π y : M, TangentSpace J (f y)) : ∀ᶠ y in 𝓝 x,
      S y = ∑ i, coord S i y • e.localFrame b i (f y) :=
    hnb.mono fun y hy ↦ b.eq_sum_repr_continuousLinearMapAt_smul_localFrame (e := e) hy (S y)
  have hpair_ev : (fun y ↦ gN (f y) (V y) (W y)) =ᶠ[𝓝 x]
      fun y ↦ ∑ i, ∑ j, coord V i y * coord W j y *
        gN (f y) (e.localFrame b i (f y)) (e.localFrame b j (f y)) := by
    filter_upwards [hrep V, hrep W] with y hVy hWy
    rw [hVy, hWy, map_sum]
    simp only [map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hpair_ev.mdifferentiableAt_iff]
  have hterm : ∀ i j, MDiffAt (fun y ↦ coord V i y * coord W j y *
      gN (f y) (e.localFrame b i (f y)) (e.localFrame b j (f y))) x := fun i j ↦
    ((hcoord V hV i).mul (hcoord W hW j)).mul
      ((gN.mdifferentiableAt_apply (hfrN i) (hfrN j)).comp x
        (f.contMDiff.mdifferentiable (by simp) x))
  rw [show (fun y ↦ ∑ i, ∑ j, coord V i y * coord W j y *
        gN (f y) (e.localFrame b i (f y)) (e.localFrame b j (f y))) =
      ∑ i, ∑ j, fun y ↦ coord V i y * coord W j y *
        gN (f y) (e.localFrame b i (f y)) (e.localFrame b j (f y)) from by
    funext y; simp only [Finset.sum_apply]]
  exact MDifferentiableAt.sum (t := Finset.univ) fun i _ ↦
    MDifferentiableAt.sum (t := Finset.univ) fun j _ ↦ hterm i j

/-- Symmetry of `derivBilinearTensor` in its two tensor slots when `B` is symmetric. -/
private theorem derivBilinearTensor_comm
    (cov : CovariantDerivative I EM (TangentSpace I : M → Type _))
    {B : (y : M) → TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ}
    (hBsym : ∀ y a b, B y a b = B y b a) {x : M}
    (hB : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ B y (σ y) (τ y)) x)
    (v w u : TangentSpace I x) :
    cov.derivBilinearTensor B x v w u = cov.derivBilinearTensor B x w v u := by
  obtain ⟨Y, hY_sm, hYx⟩ := exists_contMDiff_section_eq I EM ∞ v
  obtain ⟨Z, hZ_sm, hZx⟩ := exists_contMDiff_section_eq I EM ∞ w
  have hY : MDiffAt (T% Y) x := hY_sm.mdifferentiable (by simp) x
  have hZ : MDiffAt (T% Z) x := hZ_sm.mdifferentiable (by simp) x
  rw [← hYx, ← hZx, cov.derivBilinearTensor_apply hB hY hZ u,
    cov.derivBilinearTensor_apply hB hZ hY u, hYx, hZx,
    show (fun y ↦ B y (Y y) (Z y)) = fun y ↦ B y (Z y) (Y y) from
      funext fun y ↦ hBsym y (Y y) (Z y),
    hBsym x (cov Z x u) v, hBsym x (cov Y x u) w]
  ring

omit [T2Space M] [T2Space N] [ContMDiffCovariantDerivative covN ∞] in
/-- Vanishing normal derivative of a local differentiable unit normal section: if `ν` is a section
of `f *ᵖ TN` differentiable at `x` and satisfying `IsNormalAt gN f y (ν y)` and
`gN (f y) (ν y) (ν y) = ε` on an open neighborhood `U` of `x`, then
`normalConn covN gM gN f ν x u = 0` for every `u : T_x M`. -/
theorem normalConn_unit_normal_eq_zero (hf : IsPseudoIsometricImmersion gM gN f)
    (hcodim : Module.finrank ℝ EN = Module.finrank ℝ EM + 1)
    (hcovN : gN.IsMetricCompatible covN) {U : Set M} (hU : IsOpen U) {x : M} (hxU : x ∈ U)
    {ε : ℝ} (hε : ε ^ 2 = 1)
    {ν : Π y : M, TangentSpace J (f y)}
    (hν_diff : MDifferentiableAt I (I.prod 𝓘(ℝ, EN))
      (fun y ↦ TotalSpace.mk' EN (E := (f : M → N) *ᵖ (TangentSpace J)) y (ν y)) x)
    (hν_nor : ∀ y ∈ U, IsNormalAt gN f y (ν y))
    (hν_unit : ∀ y ∈ U, gN (f y) (ν y) (ν y) = ε) (u : TangentSpace I x) :
    normalConn covN gM gN f ν x u = 0 := by
  have hev : (fun y ↦ gN (f y) (ν y) (ν y)) =ᶠ[𝓝 x] fun _ ↦ ε :=
    Filter.eventually_of_mem (hU.mem_nhds hxU) hν_unit
  have hderiv0 : mvfderiv I (fun y ↦ gN (f y) (ν y) (ν y)) x u = 0 := by
    rw [hev.mvfderiv_eq, mvfderiv_const, zero_apply]
  let νpb : Π y : M, ((f : M → N) *ᵖ (TangentSpace J)) y := ν
  have hprod := mvfderiv_gN_pullback_eq hcovN f hν_diff hν_diff u
  let w : TangentSpace J (f x) := (covN.pullback I f) νpb x u
  have hsplit : w = tanProj gM gN f x w + norProj gM gN f x w :=
    (tanProj_add_norProj gM gN f x w).symm
  have htan0 : gN (f x) (tanProj gM gN f x w) (ν x) = 0 := by
    rw [tanProj_def, gN.apply_comm]
    exact (isNormalAt_iff gN f x (ν x)).mp (hν_nor x hxU) _
  have hnorm0 : gN (f x) (normalConn covN gM gN f ν x u) (ν x) = 0 := by
    have hsum : gN (f x) w (ν x) = gN (f x) (normalConn covN gM gN f ν x u) (ν x) := by
      rw [normalConn_apply]
      change gN (f x) w (ν x) = gN (f x) (norProj gM gN f x w) (ν x)
      conv_lhs => rw [hsplit]
      rw [map_add, add_apply, htan0, zero_add]
    have h2 : 2 * gN (f x) w (ν x) = 0 := by
      have hcomm := gN.apply_comm (f x) (ν x) w
      linarith [hderiv0, hprod, hcomm]
    linarith [hsum, h2]
  have hsmul := eq_smul_unit_normal_of_isNormalAt gM gN f hf hcodim x (hν_nor x hxU) hε
    (hν_unit x hxU) (isNormalAt_normalConn covN gM gN f hf ν x u)
  rw [hsmul, hnorm0, mul_zero, zero_smul]

/-- Pointwise differentiability of the scalar second fundamental form `K_ν` on vector fields
differentiable at `x`. -/
theorem mdifferentiableAt_scalarSecondFundForm_apply (hf : IsPseudoIsometricImmersion gM gN f)
    {x : M} {ν : Π y : M, TangentSpace J (f y)}
    (hν_diff : MDifferentiableAt I (I.prod 𝓘(ℝ, EN))
      (fun y ↦ TotalSpace.mk' EN (E := (f : M → N) *ᵖ (TangentSpace J)) y (ν y)) x)
    ⦃Y Z : Π y : M, TangentSpace I y⦄ (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) :
    MDiffAt (fun y ↦ scalarSecondFundForm covN gM gN f hf y (ν y) (Y y) (Z y)) x := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  let tr := trivializationAt EM (TangentSpace I : M → Type _) x
  have hxa : x ∈ tr.baseSet := by
    rw [TangentBundle.trivializationAt_baseSet x]; exact mem_chart_source HM x
  let b := Module.finBasis ℝ EM
  obtain ⟨χ, hχ_supp, -⟩ :=
    (SmoothBumpFunction.nhds_basis_support (I := I) (tr.open_baseSet.mem_nhds hxa)).mem_iff.mp
      (tr.open_baseSet.mem_nhds hxa)
  let fr (i : Fin (Module.finrank ℝ EM)) (y : M) : TangentSpace I y :=
    Riemannian.Tensor.chartLocalFrame (I := I) x i y
  let frExt (i : Fin (Module.finrank ℝ EM)) (y : M) : TangentSpace I y := (χ y) • fr i y
  have hfrExt_sm : ∀ i, CMDiff ∞ (T% (frExt i)) := fun i ↦
    χ.contMDiff.contMDiffOn.smul_section_of_tsupport tr.open_baseSet hχ_supp
      (Riemannian.Tensor.contMDiffOn_chartLocalFrame (I := I) x i)
  have hfr_ev : ∀ i, frExt i =ᶠ[𝓝 x] fr i := fun i ↦
    χ.eventuallyEq_one.mono fun y hy ↦ by
      dsimp only [frExt]; rw [show (χ : M → ℝ) y = 1 from hy, one_smul]
  let coord (S : Π y : M, TangentSpace I y) (i : Fin (Module.finrank ℝ EM)) (y : M) : ℝ :=
    b.coord i (tr.continuousLinearMapAt ℝ y (S y))
  have hcoord : ∀ {S : Π y : M, TangentSpace I y}, MDiffAt (T% S) x →
      ∀ i, MDiffAt (coord S i) x := fun {S} hS i ↦
    (LinearMap.toContinuousLinearMap (b.coord i)).mdifferentiableAt.comp x
      (((mdifferentiableAt_section (IB := I) (F := EM) (s := S)).mp hS).congr_of_eventuallyEq
        ((Filter.eventually_of_mem (tr.open_baseSet.mem_nhds hxa) fun _ h ↦ h).mono fun y hy ↦
          tr.continuousLinearMapAt_apply_of_mem ℝ hy (S y)))
  have hrep : ∀ (S : Π y : M, TangentSpace I y), ∀ᶠ y in 𝓝 x,
      S y = ∑ i, coord S i y • fr i y := fun S ↦
    Filter.eventually_of_mem (tr.open_baseSet.mem_nhds hxa) fun y hy ↦ by
      simp only [fr, Riemannian.Tensor.chartLocalFrame_def]
      exact b.eq_sum_repr_continuousLinearMapAt_smul_localFrame hy (S y)
  have hsff_diff : ∀ i j, MDifferentiableAt I (I.prod 𝓘(ℝ, EN))
      (fun y ↦ TotalSpace.mk' EN (E := (f : M → N) *ᵖ (TangentSpace J)) y
        (secondFundForm covN gM gN f y (frExt i y) (frExt j y))) x := fun i j ↦
    (contMDiff_secondFundForm_apply covN gM gN f hf (hfrExt_sm i) (hfrExt_sm j)).mdifferentiable
      (by simp) x
  have hpair_diff : ∀ i j, MDiffAt
      (fun y ↦ gN (f y) (secondFundForm covN gM gN f y (frExt i y) (frExt j y)) (ν y)) x :=
    fun i j ↦ mdifferentiableAt_gN_pullback_apply gN f (hsff_diff i j) hν_diff
  have hev : (fun y ↦ scalarSecondFundForm covN gM gN f hf y (ν y) (Y y) (Z y)) =ᶠ[𝓝 x]
      fun y ↦ -∑ i, ∑ j, coord Y i y * coord Z j y *
        gN (f y) (secondFundForm covN gM gN f y (frExt i y) (frExt j y)) (ν y) := by
    filter_upwards [hrep Y, hrep Z, Filter.eventually_all.mpr hfr_ev] with y hYy hZy hfr_y
    have hYy' : Y y = ∑ i, coord Y i y • frExt i y := by
      simpa only [hfr_y] using hYy
    have hZy' : Z y = ∑ j, coord Z j y • frExt j y := by
      simpa only [hfr_y] using hZy
    change scalarSecondFundForm covN gM gN f hf y (ν y) (Y y) (Z y) = _
    rw [scalarSecondFundForm_apply, hYy', hZy', ← secondFundFormBilin_apply covN gM gN f hf y]
    simp only [map_sum, LinearMap.sum_apply, sum_apply, map_smul, LinearMap.smul_apply, smul_apply,
      smul_eq_mul, secondFundFormBilin_apply, Finset.mul_sum, neg_inj]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hev.mdifferentiableAt_iff]
  have hterm : ∀ i j, MDiffAt (fun y ↦ coord Y i y * coord Z j y *
      gN (f y) (secondFundForm covN gM gN f y (frExt i y) (frExt j y)) (ν y)) x :=
    fun i j ↦ ((hcoord hY i).mul (hcoord hZ j)).mul (hpair_diff i j)
  rw [show (fun y ↦ -∑ i, ∑ j, coord Y i y * coord Z j y *
        gN (f y) (secondFundForm covN gM gN f y (frExt i y) (frExt j y)) (ν y)) =
      -∑ i, ∑ j, fun y ↦ coord Y i y * coord Z j y *
        gN (f y) (secondFundForm covN gM gN f y (frExt i y) (frExt j y)) (ν y) from by
    funext y; simp only [Pi.neg_apply, Finset.sum_apply]]
  exact (MDifferentiableAt.sum (t := Finset.univ) fun i _ ↦
    MDifferentiableAt.sum (t := Finset.univ) fun j _ ↦ hterm i j).neg

/-- **Covariant derivative of the scalar second fundamental form** along a local differentiable
unit normal section `ν`:
`(∇_u K_ν)_x(v, w) = -g_N(f x)((∇̃_u σ)_x(v, w), ν_x)`. -/
theorem derivBilinearTensor_scalarSecondFundForm (hf : IsPseudoIsometricImmersion gM gN f)
    (hcodim : Module.finrank ℝ EN = Module.finrank ℝ EM + 1)
    (hcovN : gN.IsLeviCivitaConnection covN) {U : Set M} (hU : IsOpen U) {x : M} (hxU : x ∈ U)
    {ε : ℝ} (hε : ε ^ 2 = 1)
    {ν : Π y : M, TangentSpace J (f y)}
    (hν_diff : MDifferentiableAt I (I.prod 𝓘(ℝ, EN))
      (fun y ↦ TotalSpace.mk' EN (E := (f : M → N) *ᵖ (TangentSpace J)) y (ν y)) x)
    (hν_nor : ∀ y ∈ U, IsNormalAt gN f y (ν y))
    (hν_unit : ∀ y ∈ U, gN (f y) (ν y) (ν y) = ε) (u v w : TangentSpace I x) :
    gM.leviCivitaConnection.derivBilinearTensor
        (fun y ↦ (scalarSecondFundForm covN gM gN f hf y (ν y)).toContinuousBilinearMap) x v w u =
      -(gN (f x) (covDerivSFF covN gM gN f hf x u v w) (ν x)) := by
  let B : (y : M) → TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ :=
    fun y ↦ (scalarSecondFundForm covN gM gN f hf y (ν y)).toContinuousBilinearMap
  have hB : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ B y (σ y) (τ y)) x := fun σ τ hσ hτ ↦ by
    simpa only [B, LinearMap.toContinuousBilinearMap_apply] using
      mdifferentiableAt_scalarSecondFundForm_apply gM gN covN f hf hν_diff hσ hτ
  obtain ⟨Y, hY_sm, hYx⟩ := exists_contMDiff_section_eq I EM ∞ v
  obtain ⟨Z, hZ_sm, hZx⟩ := exists_contMDiff_section_eq I EM ∞ w
  have hY : MDiffAt (T% Y) x := hY_sm.mdifferentiable (by simp) x
  have hZ : MDiffAt (T% Z) x := hZ_sm.mdifferentiable (by simp) x
  change gM.leviCivitaConnection.derivBilinearTensor B x v w u = _
  rw [← hYx, ← hZx, gM.leviCivitaConnection.derivBilinearTensor_apply hB hY hZ u]
  let sffY : Π y : M, ((f : M → N) *ᵖ (TangentSpace J)) y :=
    fun y ↦ secondFundForm covN gM gN f y (Y y) (Z y)
  let νpb : Π y : M, ((f : M → N) *ᵖ (TangentSpace J)) y := ν
  have hsff_diff : MDifferentiableAt I (I.prod 𝓘(ℝ, EN))
      (fun y ↦ TotalSpace.mk' EN (E := (f : M → N) *ᵖ (TangentSpace J)) y (sffY y)) x :=
    (contMDiff_secondFundForm_apply covN gM gN f hf hY_sm hZ_sm).mdifferentiable (by simp) x
  have hprod := mvfderiv_gN_pullback_eq hcovN.isMetricCompatible f hsff_diff hν_diff u
  have hfun : (fun y ↦ B y (Y y) (Z y)) = fun y ↦ -(gN (f y) (sffY y) (ν y)) :=
    funext fun y ↦ by
      simp only [B, LinearMap.toContinuousBilinearMap_apply, scalarSecondFundForm_apply, sffY]
  rw [hfun, mvfderiv_fun_neg, neg_apply, hprod]
  let w₁ : TangentSpace J (f x) := covN.pullback I f sffY x u
  let w₂ : TangentSpace J (f x) := covN.pullback I f νpb x u
  have htan1 : gN (f x) (tanProj gM gN f x w₁) (ν x) = 0 := by
    rw [tanProj_def, gN.apply_comm]; exact (isNormalAt_iff gN f x (ν x)).mp (hν_nor x hxU) _
  have htan2 : gN (f x) (sffY x) (tanProj gM gN f x w₂) = 0 := by
    rw [tanProj_def]
    exact (isNormalAt_iff gN f x (sffY x)).mp
      (isNormalAt_secondFundForm covN gM gN f hf x (Y x) (Z x)) _
  have hnc0 : norProj gM gN f x w₂ = 0 := by
    simpa only [normalConn_apply] using
      normalConn_unit_normal_eq_zero gM gN covN f hf hcodim hcovN.isMetricCompatible
        hU hxU hε hν_diff hν_nor hν_unit u
  have hpair1 : gN (f x) w₁ (ν x) = gN (f x) (normalConn covN gM gN f sffY x u) (ν x) := by
    rw [normalConn_apply]
    change gN (f x) w₁ (ν x) = gN (f x) (norProj gM gN f x w₁) (ν x)
    conv_lhs => rw [← tanProj_add_norProj gM gN f x w₁]
    rw [map_add, add_apply, htan1, zero_add]
  have hpair2 : gN (f x) (sffY x) w₂ = 0 := by
    rw [← tanProj_add_norProj gM gN f x w₂, hnc0, add_zero, htan2]
  rw [show ((covN.pullback I f sffY x u : TangentSpace J (f x))) = w₁ from rfl,
    show ((covN.pullback I f νpb x u : TangentSpace J (f x))) = w₂ from rfl,
    hpair1, hpair2, add_zero]
  have hind_lc : gM.IsLeviCivitaConnection (inducedConn covN gM gN f hf) :=
    ⟨inducedConn_isMetricCompatible covN gM gN f hcovN.isMetricCompatible hf,
      inducedConn_torsion_eq_zero covN gM gN f hcovN.torsion hf⟩
  have hindY := gM.isLeviCivitaConnection_leviCivitaConnection.uniqueness hind_lc hY u
  have hindZ := gM.isLeviCivitaConnection_leviCivitaConnection.uniqueness hind_lc hZ u
  rw [covDerivSFF_apply covN gM gN f hf hY_sm hZ_sm x u, ← hindY, ← hindZ]
  simp only [B, LinearMap.toContinuousBilinearMap_apply, scalarSecondFundForm_apply, sffY,
    map_sub, sub_apply]
  ring

/-- **Scalar Codazzi equation**:
`g_N(f x)(R^N(df u, df v) df w, ν_x) = (∇_v K_ν)_x(u, w) - (∇_u K_ν)_x(v, w)`. -/
theorem scalar_codazzi (hf : IsPseudoIsometricImmersion gM gN f)
    (hcodim : Module.finrank ℝ EN = Module.finrank ℝ EM + 1)
    (hcovN : gN.IsLeviCivitaConnection covN) {U : Set M} (hU : IsOpen U) {x : M} (hxU : x ∈ U)
    {ε : ℝ} (hε : ε ^ 2 = 1)
    {ν : Π y : M, TangentSpace J (f y)}
    (hν_diff : MDifferentiableAt I (I.prod 𝓘(ℝ, EN))
      (fun y ↦ TotalSpace.mk' EN (E := (f : M → N) *ᵖ (TangentSpace J)) y (ν y)) x)
    (hν_nor : ∀ y ∈ U, IsNormalAt gN f y (ν y))
    (hν_unit : ∀ y ∈ U, gN (f y) (ν y) (ν y) = ε) (u v w : TangentSpace I x) :
    gN (f x) (covN.curvatureTensor (f x) (mfderiv I J f x u) (mfderiv I J f x v)
        (mfderiv I J f x w)) (ν x) =
      gM.leviCivitaConnection.derivBilinearTensor
          (fun y ↦ (scalarSecondFundForm covN gM gN f hf y (ν y)).toContinuousBilinearMap) x u w v -
        gM.leviCivitaConnection.derivBilinearTensor
          (fun y ↦ (scalarSecondFundForm covN gM gN f hf y (ν y)).toContinuousBilinearMap)
          x v w u := by
  have hnor : gN (f x)
      (norProj gM gN f x (covN.curvatureTensor (f x) (mfderiv I J f x u) (mfderiv I J f x v)
        (mfderiv I J f x w))) (ν x) =
      gN (f x) (covN.curvatureTensor (f x) (mfderiv I J f x u) (mfderiv I J f x v)
        (mfderiv I J f x w)) (ν x) := by
    rw [norProj_def, tanProj_def, map_sub, sub_apply]
    have ht0 : gN (f x) (mfderiv I J f x (tanPull gM gN f x (covN.curvatureTensor (f x)
        (mfderiv I J f x u) (mfderiv I J f x v) (mfderiv I J f x w)))) (ν x) = 0 := by
      rw [gN.apply_comm]; exact (isNormalAt_iff gN f x (ν x)).mp (hν_nor x hxU) _
    rw [ht0, sub_zero]
  have htM := inducedConn_torsion_eq_zero covN gM gN f hcovN.torsion hf
  have hcod := norProj_curvatureTensor_eq_covDerivSFF_sub covN gM gN f hf
    hcovN.isMetricCompatible htM x u v w
  rw [← hnor, hcod, map_sub, sub_apply,
    derivBilinearTensor_scalarSecondFundForm gM gN covN f hf hcodim hcovN hU hxU hε hν_diff hν_nor
      hν_unit v u w,
    derivBilinearTensor_scalarSecondFundForm gM gN covN f hf hcodim hcovN hU hxU hε hν_diff hν_nor
      hν_unit u v w]
  ring

/-- **Pseudo-Riemannian traced Codazzi equation and momentum constraint**: along a local
differentiable unit normal section `ν`, `H_ν` is differentiable at `x`, `P_ν = K_ν - H_ν g_M` pairs
vector fields differentiable at `x` to functions differentiable at `x`, and for all `v : T_x M`,
`div_{g_M}(P_ν)_x(v) = div_{g_M}(K_ν)_x(v) - dH_ν(x)(v) = Ric_{g_N}(ν_x, df_x v) =`
`G_{g_N}(ν_x, df_x v)`. -/
theorem momentum_constraint (hf : IsPseudoIsometricImmersion gM gN f)
    (hcodim : Module.finrank ℝ EN = Module.finrank ℝ EM + 1)
    (hcovN : gN.IsLeviCivitaConnection covN) {U : Set M} (hU : IsOpen U) {x : M} (hxU : x ∈ U)
    {ε : ℝ} (hε : ε ^ 2 = 1)
    {ν : Π y : M, TangentSpace J (f y)}
    (hν_diff : MDifferentiableAt I (I.prod 𝓘(ℝ, EN))
      (fun y ↦ TotalSpace.mk' EN (E := (f : M → N) *ᵖ (TangentSpace J)) y (ν y)) x)
    (hν_nor : ∀ y ∈ U, IsNormalAt gN f y (ν y))
    (hν_unit : ∀ y ∈ U, gN (f y) (ν y) (ν y) = ε) :
    MDiffAt (fun y ↦ scalarMeanCurvature covN gM gN f hf y (ν y)) x ∧
      (∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
        MDiffAt (fun y ↦ momentumTensor covN gM gN f hf y (ν y) (σ y) (τ y)) x) ∧
      ∀ v : TangentSpace I x,
        let Kclm : (y : M) → TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ :=
          fun y ↦ (scalarSecondFundForm covN gM gN f hf y (ν y)).toContinuousBilinearMap
        let Pclm : (y : M) → TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ :=
          fun y ↦ (momentumTensor covN gM gN f hf y (ν y)).toContinuousBilinearMap
        gM.divBilin gM.leviCivitaConnection Pclm x v =
          gM.divBilin gM.leviCivitaConnection Kclm x v -
            mvfderiv I (fun y ↦ scalarMeanCurvature covN gM gN f hf y (ν y)) x v ∧
        gM.divBilin gM.leviCivitaConnection Kclm x v -
            mvfderiv I (fun y ↦ scalarMeanCurvature covN gM gN f hf y (ν y)) x v =
          covN.ricciTensor (f x) (ν x) (mfderiv I J f x v) ∧
        covN.ricciTensor (f x) (ν x) (mfderiv I J f x v) =
          PaperLib.PseudoRiemannian.einsteinTensor gN covN (f x) (ν x) (mfderiv I J f x v) := by
  let Kclm : (y : M) → TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ :=
    fun y ↦ (scalarSecondFundForm covN gM gN f hf y (ν y)).toContinuousBilinearMap
  let Pclm : (y : M) → TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ :=
    fun y ↦ (momentumTensor covN gM gN f hf y (ν y)).toContinuousBilinearMap
  have hKdiff : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ Kclm y (σ y) (τ y)) x := fun σ τ hσ hτ ↦ by
    simpa only [Kclm, LinearMap.toContinuousBilinearMap_apply] using
      mdifferentiableAt_scalarSecondFundForm_apply gM gN covN f hf hν_diff hσ hτ
  have hHdiff : MDiffAt (fun y ↦ scalarMeanCurvature covN gM gN f hf y (ν y)) x := by
    simpa only [scalarMeanCurvature_def, Kclm,
      _root_.LinearMap.BilinForm.toBilinForm_toContinuousBilinearMap] using
      _root_.PseudoRiemannian.mdifferentiableAt_metricTrace gM hKdiff
  have hPdiff : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ momentumTensor covN gM gN f hf y (ν y) (σ y) (τ y)) x := fun σ τ hσ hτ ↦ by
    change MDiffAt (fun y ↦ Kclm y (σ y) (τ y) -
        scalarMeanCurvature covN gM gN f hf y (ν y) * gM y (σ y) (τ y)) x
    exact (hKdiff hσ hτ).sub (hHdiff.mul (gM.mdifferentiableAt_apply hσ hτ))
  refine ⟨hHdiff, hPdiff, fun v ↦ ?_⟩
  have hdivHg := _root_.PseudoRiemannian.divBilin_smul_metric
    (gM.isLeviCivitaConnection_leviCivitaConnection).isMetricCompatible hHdiff v
  have hdivSub : gM.divBilin gM.leviCivitaConnection Pclm x v =
      gM.divBilin gM.leviCivitaConnection Kclm x v -
        mvfderiv I (fun y ↦ scalarMeanCurvature covN gM gN f hf y (ν y)) x v := by
    have hPeq : Pclm = fun y ↦ Kclm y - scalarMeanCurvature covN gM gN f hf y (ν y) • gM y := by
      funext y; ext a b; rfl
    have hHg_diff : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x →
        MDiffAt (T% τ) x →
        MDiffAt (fun y ↦ (scalarMeanCurvature covN gM gN f hf y (ν y) • gM y) (σ y) (τ y)) x :=
      fun σ τ hσ hτ ↦ hHdiff.mul (gM.mdifferentiableAt_apply hσ hτ)
    rw [hPeq, _root_.PseudoRiemannian.divBilin_sub gM gM.leviCivitaConnection hKdiff hHg_diff v,
      hdivHg]
  let b := Module.finBasis ℝ (TangentSpace I x)
  let d := (gM x).toBilinForm.dualBasis (gM.nondegenerate x) b
  have hdH : mvfderiv I (fun y ↦ scalarMeanCurvature covN gM gN f hf y (ν y)) x v =
      ∑ i, gM.leviCivitaConnection.derivBilinearTensor Kclm x (d i) (b i) v := by
    have hm := _root_.PseudoRiemannian.mvfderiv_metricTrace_eq_metricTrace_derivBilinearTensor
      (gM.isLeviCivitaConnection_leviCivitaConnection).isMetricCompatible hKdiff v
    simp only [scalarMeanCurvature_def, Kclm,
      _root_.LinearMap.BilinForm.toBilinForm_toContinuousBilinearMap] at hm ⊢
    rw [hm, _root_.LinearMap.BilinForm.metricTrace_eq_sum_dualBasis _ (gM.nondegenerate x) _ b]
    rfl
  have hdivK : gM.divBilin gM.leviCivitaConnection Kclm x v =
      ∑ i, gM.leviCivitaConnection.derivBilinearTensor Kclm x (d i) v (b i) := by
    rw [gM.divBilin_eq_sum_dualBasis gM.leviCivitaConnection Kclm x d v,
      (gM x).toBilinForm.dualBasis_dualBasis (gM.nondegenerate x) (gM.symm x) b]
  have hKsym : ∀ y a c, Kclm y a c = Kclm y c a := fun y a c ↦
    (isSymm_scalarSecondFundForm covN gM gN f hf hcovN.torsion y (ν y)).eq a c
  have hRic : covN.ricciTensor (f x) (ν x) (mfderiv I J f x v) =
      gM.divBilin gM.leviCivitaConnection Kclm x v -
        mvfderiv I (fun y ↦ scalarMeanCurvature covN gM gN f hf y (ν y)) x v := by
    let E := extendBasisWithUnitNormal gM gN f hf hcodim x (ν x) ε (hν_nor x hxU) hε
      (hν_unit x hxU) b
    let Ed := (gN (f x)).toBilinForm.dualBasis (gN.nondegenerate (f x)) E
    have hEd := dualBasis_extendBasisWithUnitNormal_eq gM gN f hf hcodim x (ν x) ε (hν_nor x hxU)
      hε (hν_unit x hxU) b
    have hEd_none : Ed none = ε • ν x := by rw [congrFun hEd none, extendDualWithUnitNormal_none]
    have hE_none : E none = ν x :=
      extendBasisWithUnitNormal_none gM gN f hf hcodim x (ν x) ε (hν_nor x hxU) hε (hν_unit x hxU) b
    have hEd_some (i : _) : Ed (some i) = mfderiv I J f x (d i) := by
      rw [congrFun hEd (some i), extendDualWithUnitNormal_some]
    have hE_some (i : _) : E (some i) = mfderiv I J f x (b i) :=
      extendBasisWithUnitNormal_some gM gN f hf hcodim x (ν x) ε (hν_nor x hxU) hε
        (hν_unit x hxU) b i
    rw [gN.ricciTensor_eq_metricTrace covN (f x) (ν x) (mfderiv I J f x v),
      _root_.LinearMap.BilinForm.metricTrace_eq_sum_dualBasis _ (gN.nondegenerate (f x)) _ E,
      Fintype.sum_option]
    have hzero : (gN (f x)).toBilinForm.compLeft (((covN.curvatureTensor (f x)).flip (ν x)).flip
        (mfderiv I J f x v)) (Ed none) (E none) = 0 := by
      simp only [_root_.LinearMap.BilinForm.compLeft_apply, LinearMap.flip_apply,
        hEd_none, map_smul, LinearMap.smul_apply, covN.curvatureTensor_self, smul_zero,
        LinearMap.zero_apply, map_zero]
    have hsum_ric : ∀ i,
        (gN (f x)).toBilinForm.compLeft (((covN.curvatureTensor (f x)).flip (ν x)).flip
          (mfderiv I J f x v)) (Ed (some i)) (E (some i)) =
        -(gN (f x) (covN.curvatureTensor (f x) (mfderiv I J f x (b i)) (mfderiv I J f x v)
          (mfderiv I J f x (d i))) (ν x)) := fun i ↦ by
      simp only [_root_.LinearMap.BilinForm.compLeft_apply, LinearMap.flip_apply,
        ContinuousLinearMap.toBilinForm_apply]
      rw [hEd_some i, hE_some i, hcovN.apply_curvatureTensor_swap_pairs,
        curvatureTensor_comm_first covN (f x) (mfderiv I J f x v) _, LinearMap.neg_apply,
        map_neg, neg_apply]
    rw [hzero, zero_add, Finset.sum_congr rfl fun i _ ↦ hsum_ric i]
    have hcod_i : ∀ i,
        -(gN (f x) (covN.curvatureTensor (f x) (mfderiv I J f x (b i)) (mfderiv I J f x v)
          (mfderiv I J f x (d i))) (ν x)) =
        gM.leviCivitaConnection.derivBilinearTensor Kclm x (d i) v (b i) -
          gM.leviCivitaConnection.derivBilinearTensor Kclm x (d i) (b i) v := fun i ↦ by
      have hsc := scalar_codazzi gM gN covN f hf hcodim hcovN hU hxU hε hν_diff hν_nor hν_unit
        (b i) v (d i)
      have h1 := derivBilinearTensor_comm gM.leviCivitaConnection hKsym hKdiff v (d i) (b i)
      have h2 := derivBilinearTensor_comm gM.leviCivitaConnection hKsym hKdiff (b i) (d i) v
      linarith
    rw [Finset.sum_congr rfl fun i _ ↦ hcod_i i, Finset.sum_sub_distrib, ← hdivK, ← hdH]
  have hEin : covN.ricciTensor (f x) (ν x) (mfderiv I J f x v) =
      PaperLib.PseudoRiemannian.einsteinTensor gN covN (f x) (ν x) (mfderiv I J f x v) := by
    rw [PaperLib.PseudoRiemannian.einsteinTensor_apply,
      (isNormalAt_iff gN f x (ν x)).mp (hν_nor x hxU) v, mul_zero, sub_zero]
  exact ⟨hdivSub, hRic.symm, hEin⟩

end MomentumConstraint
end PaperLib.PseudoRiemannian
