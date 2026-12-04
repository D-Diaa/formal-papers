/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Manifold.PoincareHopf.VectorFieldIndex
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType
public import TauCeti.Geometry.Manifold.Instances.Projectivization
public import TauCeti.Geometry.Manifold.Morse.CWModel
public import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Basic

import PaperLib.Topology.Surface.EulerGenus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Covering
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Sphere
import TauCeti.AlgebraicTopology.UniversalCover.RealProjective.Projectivization
import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.ModelTransport.Diffeomorph
import TauCeti.Geometry.Manifold.Morse.EulerCharacteristic
import TauCeti.Geometry.Manifold.Morse.Generic.Basic
import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Existence
import TauCeti.Topology.CWComplex.Classical.RealProjective

/-!
# The Poincaré–Hopf Theorem and Vanishing Obstructions

Establishes the identification of the tangent bundle Euler number with the Euler characteristic,
the Poincaré–Hopf index theorem on arbitrary closed smooth manifolds (orientable or
non-orientable), and its vanishing consequences including the Hairy Ball Theorem for even spheres
and even real projective spaces, non-triviality of tangent bundles of even spheres, and smooth
nowhere-vanishing tangent vector fields on odd spheres.

## Main declarations

- `PaperLib.PoincareHopf.vectorFieldIndex_neg_isAdaptedPseudoGradient`: at every critical point `z`
  of a Morse function `f` with adapted pseudo-gradient `X`, the negated field `-X` has intrinsic
  local index `(-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f z`.
- `PaperLib.PoincareHopf.evalFundamentalClass_eulerClass_tangentBundle_neg`,
  `PaperLib.PoincareHopf.evalFundamentalClass_eulerClass_tangentBundle_eq_eulerChar`: orientation
  independence of the tangent Euler number and its equality with `TauCeti.eulerChar M`.
- `PaperLib.PoincareHopf.sum_vectorFieldIndex_eq_eulerChar_of_orientation`,
  `PaperLib.PoincareHopf.sum_vectorFieldIndex_eq_eulerChar`,
  `PaperLib.PoincareHopf.sum_vectorFieldIndex_eq_eulerChar_of_subset`,
  `PaperLib.PoincareHopf.finite_zeroSet_of_isolated`,
  `PaperLib.PoincareHopf.sum_vectorFieldIndex_eq_eulerChar_of_isolated`: the Poincaré–Hopf theorem
  for oriented and general (possibly non-orientable) closed smooth manifolds of dimension
  `n + 1 ≥ 1`.
- `PaperLib.PoincareHopf.eulerChar_eq_zero_of_forall_ne_zero`,
  `PaperLib.PoincareHopf.exists_eq_zero_of_eulerChar_ne_zero`: Euler characteristic obstruction to
  nowhere-vanishing continuous tangent vector fields (for any finite-dimensional real normed model).
- `PaperLib.PoincareHopf.exists_eq_zero_sphere_even`,
  `PaperLib.PoincareHopf.exists_eq_zero_realProjectiveSpace_even`,
  `PaperLib.PoincareHopf.not_exists_trivialization_tangentBundle_sphere_even`,
  `PaperLib.PoincareHopf.exists_smooth_vectorField_ne_zero_sphere_odd`: Hairy Ball theorems for
  even spheres and even real projective spaces, non-triviality of `TS^{2m}`, and smooth
  nowhere-vanishing fields on odd spheres `S^{2m+1}`.
-/

public section

noncomputable section

open Bundle CategoryTheory Filter Metric Module Set TauCeti TauCeti.Manifold Topology
open scoped ContDiff Manifold Topology LinearAlgebra.Projectivization

namespace PaperLib.PoincareHopf

/-! ### Section 1: Morse pseudo-gradient index and the tangent Euler number -/

section MorseAndEulerNumber

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ} {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M]

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- The product of the `±1` diagonal weights of a Morse chart is `(-1) ^ λ`. -/
private theorem prod_weight_morseChart {f : M → ℝ} {z : M} (φ : MorseChart E f z) :
    ∏ i, φ.weight i = (-1 : ℝ) ^ manifoldMorseIndex 𝓘(ℝ, E) f z := by
  classical
  let s : Finset (Fin (finrank ℝ E)) := Finset.univ.filter fun i ↦ φ.weight i < 0
  have hcard : s.card = manifoldMorseIndex 𝓘(ℝ, E) f z := by
    rw [← φ.ncard_weight_neg]
    simpa [s, Set.ncard_coe_finset] using (Set.ncard_coe_finset s).symm
  rw [← hcard, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i ↦ φ.weight i < 0)]
  have hneg : ∏ i ∈ s, φ.weight i = (-1 : ℝ) ^ s.card := by
    calc
      ∏ i ∈ s, φ.weight i = ∏ _i ∈ s, (-1 : ℝ) := Finset.prod_congr rfl fun i hi ↦ by
        rcases φ.weight_eq_neg_one_or_eq_one i with h | h
        · exact h
        · exfalso; have := (Finset.mem_filter.1 hi).2; linarith
      _ = (-1 : ℝ) ^ s.card := Finset.prod_const (-1 : ℝ)
  have hpos : ∏ i ∈ Finset.univ.filter (fun i ↦ ¬φ.weight i < 0), φ.weight i = 1 :=
    Finset.prod_eq_one fun i hi ↦ by
      rcases φ.weight_eq_neg_one_or_eq_one i with h | h
      · exfalso; have := (Finset.mem_filter.1 hi).2; linarith
      · exact h
  rw [show Finset.univ.filter (fun i ↦ φ.weight i < 0) = s from rfl, hneg, hpos, mul_one]

/-- The sign of `(-1 : ℝ) ^ k` is `(-1 : ℤ) ^ k`. -/
private theorem sign_neg_one_pow (k : ℕ) : (SignType.sign ((-1 : ℝ) ^ k) : ℤ) = (-1 : ℤ) ^ k := by
  rw [sign_pow, sign_neg (by norm_num : (-1 : ℝ) < 0)]
  induction k with
  | zero => simp
  | succ k ih => simp [pow_succ, ih]

/-- **Local index of a reversed Morse pseudo-gradient field.** Let `f : M → ℝ` be a function on a
smooth boundaryless manifold `M` of dimension `n + 1` and let `X` be an adapted pseudo-gradient
field for `f`. At every critical point `z` of `f`, the reversed field `-X` has intrinsic local
index `(-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f z`. -/
theorem vectorFieldIndex_neg_isAdaptedPseudoGradient (hE : finrank ℝ E = n + 1) {f : M → ℝ}
    {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} (hX : IsAdaptedPseudoGradient f X)
    {z : M} (hz : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f z = 0) :
    vectorFieldIndex hE (v := fun x ↦ -X x)
        ((ContMDiff.neg_section hX.contMDiff).continuous) z =
      (-1 : ℤ) ^ manifoldMorseIndex 𝓘(ℝ, E) f z := by
  obtain ⟨φ, hφ⟩ := hX.exists_morseChart z hz
  let D : (Fin (finrank ℝ E) → ℝ) →ₗ[ℝ] (Fin (finrank ℝ E) → ℝ) :=
    Matrix.toLin' (Matrix.diagonal φ.weight)
  let A : E →L[ℝ] E :=
    φ.coordL.symm.toContinuousLinearMap.comp
      (D.toContinuousLinearMap.comp φ.coordL.toContinuousLinearMap)
  have hA_apply (u : E) : A u = φ.coord.symm (fun i ↦ φ.weight i * φ.coord u i) := by
    simp only [A, D, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      MorseChart.coordL_apply, MorseChart.coordL_symm_apply, LinearMap.coe_toContinuousLinearMap']
    congr 1
    ext i
    simp [Matrix.toLin'_apply, Matrix.mulVec_diagonal]
  have hlin : (fun y ↦ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart (φ.toChart.symm y)
      (-X (φ.toChart.symm y))) =ᶠ[𝓝 (φ.toChart z)] (fun y ↦ A y) := by
    filter_upwards [φ.toChart.open_target.mem_nhds (φ.toChart.map_source φ.mem_source)] with y hy
    have hsrc : φ.toChart.symm y ∈ φ.toChart.source := φ.toChart.map_target hy
    apply φ.coord.injective
    have hmap : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart (φ.toChart.symm y) (-X (φ.toChart.symm y)) =
        -(mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart (φ.toChart.symm y) (X (φ.toChart.symm y))) :=
      map_neg _ _
    rw [hmap]
    refine (φ.coord.map_neg _).trans ((congrArg Neg.neg (hφ _ hsrc)).trans ?_)
    rw [φ.toChart.right_inv hy, hA_apply, LinearEquiv.apply_symm_apply]
    ext i
    simp
  have hA_det : A.det = (-1 : ℝ) ^ manifoldMorseIndex 𝓘(ℝ, E) f z := by
    have hconj : A.toLinearMap =
        (φ.coord.symm : (Fin (finrank ℝ E) → ℝ) →ₗ[ℝ] E).comp
          (D.comp (φ.coord.symm.symm : E →ₗ[ℝ] (Fin (finrank ℝ E) → ℝ))) := by
      ext u
      simp [A]
    rw [ContinuousLinearMap.det, hconj, LinearMap.det_conj, LinearMap.det_toLin',
      Matrix.det_diagonal, prod_weight_morseChart φ]
  have hdet_ne : A.det ≠ 0 := by
    rw [hA_det]
    exact pow_ne_zero _ (by norm_num)
  have hzero : (-X z : TangentSpace 𝓘(ℝ, E) z) = 0 := by
    rw [neg_eq_zero]
    exact hX.eq_zero_of_mfderiv_eq_zero hz
  rw [vectorFieldIndex_eq_sign_det_of_hasFDerivAt hE
      (v := fun x ↦ -X x) (ContMDiff.neg_section hX.contMDiff).continuous hzero φ.toChart
      φ.mem_maximalAtlas_one φ.mem_source (A.hasFDerivAt.congr_of_eventuallyEq hlin) hdet_ne,
    hA_det, sign_neg_one_pow]

/-- **Orientation independence of the tangent Euler number.** Reversing the orientation of a
compact oriented boundaryless `C¹` manifold leaves `⟨e(TM, o), [M]_o⟩` unchanged. -/
theorem evalFundamentalClass_eulerClass_tangentBundle_neg [CompactSpace M]
    (hE : finrank ℝ E = n + 1) (o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (n + 1))) :
    (((-o).toHomologicalOrientation hE).evalFundamentalClass hE
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id M)
        ((-o).toVectorBundleOrientation.eulerClass hE)).down =
      ((o.toHomologicalOrientation hE).evalFundamentalClass hE
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id M)
        (o.toVectorBundleOrientation.eulerClass hE)).down := by
  rw [Manifold.Orientation.toHomologicalOrientation_neg,
    Manifold.Orientation.toVectorBundleOrientation_neg,
    VectorBundleOrientation.eulerClass_neg,
    HomologicalOrientation.evalFundamentalClass_apply,
    HomologicalOrientation.evalFundamentalClass_apply,
    HomologicalOrientation.mapFundamentalClass_neg, map_neg, map_neg,
    ModuleCat.hom_neg, LinearMap.neg_apply, neg_neg]

/-- **The tangent Euler number equals the topological Euler characteristic.** For any compact
oriented smooth boundaryless manifold `M` of dimension `n + 1`, evaluating the Euler class of its
tangent bundle on its fundamental class gives `TauCeti.eulerChar M`. -/
theorem evalFundamentalClass_eulerClass_tangentBundle_eq_eulerChar [CompactSpace M]
    (hE : finrank ℝ E = n + 1) (o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (n + 1))) :
    have : FiniteCWType M := FiniteCWType.of_isManifold (I := 𝓘(ℝ, E)) M
    ((o.toHomologicalOrientation hE).evalFundamentalClass hE
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id M)
        (o.toVectorBundleOrientation.eulerClass hE)).down =
      eulerChar M := by
  dsimp only
  have : FiniteCWType M := FiniteCWType.of_isManifold (I := 𝓘(ℝ, E)) M
  obtain ⟨f, hf⟩ := exists_isMorse (I := 𝓘(ℝ, E)) (M := M)
  obtain ⟨X, hX⟩ := hf.exists_isAdaptedPseudoGradient
  let Y : (x : M) → TangentSpace 𝓘(ℝ, E) x := fun x ↦ -X x
  have hY_cont : Continuous fun x ↦ TotalSpace.mk' E x (Y x) :=
    (ContMDiff.neg_section hX.contMDiff).continuous
  have hZeq : {x : M | Y x = 0} = criticalPoints 𝓘(ℝ, E) f := by
    ext x
    simp only [Y, mem_ofPred_eq, neg_eq_zero, hX.eq_zero_iff,
      mem_criticalPoints_iff_mfderiv_eq_zero]
  have hZfin : {x : M | Y x = 0}.Finite := hZeq ▸ hf.finite_criticalPoints
  have heval := o.toVectorBundleOrientation.evalFundamentalClass_eulerClass_eq_sum_sectionIndex
    hE (o.toHomologicalOrientation hE) hY_cont hE hZfin
  have hfin_eq : hZfin.toFinset = hf.finite_criticalPoints.toFinset := by
    ext x; simp [hZeq]
  rw [heval, hfin_eq, ← hf.sum_range_neg_one_pow_mul_toNat_criticalCount_eq_eulerChar,
    sum_range_neg_one_pow_mul_toNat_criticalCount_eq_sum hf.finite_criticalPoints le_rfl]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  rw [← vectorFieldIndex_eq_sectionIndex hE o hY_cont z]
  have hcrit : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f z = 0 :=
    mem_criticalPoints_iff_mfderiv_eq_zero.1 (hf.finite_criticalPoints.mem_toFinset.1 hz)
  exact vectorFieldIndex_neg_isAdaptedPseudoGradient hE hX hcrit

end MorseAndEulerNumber

/-! ### Section 2: Oriented and general Poincaré–Hopf theorems -/

section PoincareHopfTheorem

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ} {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M]

/-- **Poincaré–Hopf Theorem for oriented manifolds.** On a compact oriented smooth boundaryless
manifold `M` of dimension `n + 1`, the sum of the intrinsic local indices of a continuous tangent
vector field with finitely many zeros equals `TauCeti.eulerChar M`. -/
theorem sum_vectorFieldIndex_eq_eulerChar_of_orientation (hE : finrank ℝ E = n + 1)
    (o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (n + 1)))
    {v : (x : M) → TangentSpace 𝓘(ℝ, E) x}
    (hv : Continuous fun x ↦ TotalSpace.mk' E x (v x)) (hZ : {x | v x = 0}.Finite) :
    have : FiniteCWType M := FiniteCWType.of_isManifold (I := 𝓘(ℝ, E)) M
    ∑ z ∈ hZ.toFinset, vectorFieldIndex hE hv z = eulerChar M := by
  dsimp only
  have : FiniteCWType M := FiniteCWType.of_isManifold (I := 𝓘(ℝ, E)) M
  rw [← evalFundamentalClass_eulerClass_tangentBundle_eq_eulerChar hE o,
    o.toVectorBundleOrientation.evalFundamentalClass_eulerClass_eq_sum_sectionIndex
      hE (o.toHomologicalOrientation hE) hv hE hZ]
  exact Finset.sum_congr rfl fun z _ ↦ vectorFieldIndex_eq_sectionIndex hE o hv z

omit [T2Space M] [CompactSpace M] in
/-- Each fibre of the orientation double cover has cardinality `2` (the two opposite orientations
of `E` at `x`). -/
private theorem natCard_fiber_orientationCover (x : M) :
    Nat.card ↥((VectorBundleOrientationCover.proj : OrientationCover 𝓘(ℝ, E) M → M) ⁻¹' {x}) =
      2 := by
  classical
  let p₀ : OrientationCover 𝓘(ℝ, E) M := ⟨x, (Module.finBasis ℝ E).orientation⟩
  have hne : p₀ ≠ VectorBundleOrientationCover.deck p₀ := fun h ↦ by
    have ho := VectorBundleOrientationCover.mk_eq_mk_iff.1
      (h.trans (VectorBundleOrientationCover.deck_apply p₀))
    exact Module.Ray.ne_neg_self _ ho
  let e : Bool ≃ ↥((VectorBundleOrientationCover.proj : OrientationCover 𝓘(ℝ, E) M → M) ⁻¹'
      {x}) :=
    { toFun := fun b ↦ if b then ⟨p₀, rfl⟩ else
        ⟨VectorBundleOrientationCover.deck p₀, VectorBundleOrientationCover.proj_deck p₀⟩
      invFun := fun p ↦ decide (p.1 = p₀)
      left_inv := fun b ↦ by
        cases b <;> simp [hne.symm]
      right_inv := fun ⟨p, hp⟩ ↦ by
        have hproj : p.proj = x := hp
        obtain ⟨y, ori⟩ := p
        dsimp at hproj
        subst hproj
        rcases _root_.Orientation.eq_or_eq_neg ori (Module.finBasis ℝ E).orientation (by simp) with
          rfl | rfl
        · simp [p₀]
        · have hne' : (⟨y, -(Module.finBasis ℝ E).orientation⟩ : OrientationCover 𝓘(ℝ, E) M) ≠ p₀ :=
            fun h ↦ Module.Ray.ne_neg_self (Module.finBasis ℝ E).orientation
              (VectorBundleOrientationCover.mk_eq_mk_iff.1 h).symm
          apply Subtype.ext
          have hcond : ¬(decide
              ((⟨y, -(Module.finBasis ℝ E).orientation⟩ : OrientationCover 𝓘(ℝ, E) M) = p₀) =
              true) := by simpa using hne'
          change (if decide
              ((⟨y, -(Module.finBasis ℝ E).orientation⟩ : OrientationCover 𝓘(ℝ, E) M) = p₀) = true
              then (⟨p₀, rfl⟩ : ↥((VectorBundleOrientationCover.proj :
                OrientationCover 𝓘(ℝ, E) M → M) ⁻¹' {y}))
              else ⟨VectorBundleOrientationCover.deck p₀,
                VectorBundleOrientationCover.proj_deck p₀⟩).1 = _
          rw [ite_eq_right hcond]
          exact VectorBundleOrientationCover.deck_apply p₀ }
  rw [← Nat.card_congr e]
  simp

omit [T2Space M] in
/-- The orientation double cover of a compact smooth boundaryless manifold is compact. -/
private theorem compactSpace_orientationCover : CompactSpace (OrientationCover 𝓘(ℝ, E) M) :=
  isCompact_univ_iff.1 <| by
    simpa only [preimage_univ] using
      (OrientationCover.isProperMap_proj 𝓘(ℝ, E) M).isCompact_preimage isCompact_univ

/-- **Poincaré–Hopf Theorem (general case, orientable or non-orientable).** For any compact smooth
boundaryless manifold `M` of dimension `n + 1 ≥ 1` and any continuous tangent vector field `v` on
`M` with finitely many zeros, the sum of the intrinsic local indices of `v` at its zeros equals
`TauCeti.eulerChar M`. -/
theorem sum_vectorFieldIndex_eq_eulerChar (hE : finrank ℝ E = n + 1)
    {v : (x : M) → TangentSpace 𝓘(ℝ, E) x}
    (hv : Continuous fun x ↦ TotalSpace.mk' E x (v x)) (hZ : {x | v x = 0}.Finite) :
    have : FiniteCWType M := FiniteCWType.of_isManifold (I := 𝓘(ℝ, E)) M
    ∑ z ∈ hZ.toFinset, vectorFieldIndex hE hv z = eulerChar M := by
  classical
  dsimp only
  have : FiniteCWType M := FiniteCWType.of_isManifold (I := 𝓘(ℝ, E)) M
  have : CompactSpace (OrientationCover 𝓘(ℝ, E) M) := compactSpace_orientationCover
  let pr : OrientationCover 𝓘(ℝ, E) M → M := VectorBundleOrientationCover.proj
  let oCov : Manifold.Orientation 𝓘(ℝ, E) (OrientationCover 𝓘(ℝ, E) M) (Fin (n + 1)) :=
    (OrientationCover.canonicalOrientation (I := 𝓘(ℝ, E)) (M := M)).reindex (finCongr hE)
  let vCov := orientationCoverPullbackVectorField (I := 𝓘(ℝ, E)) v
  have hvCov := continuous_orientationCoverPullbackVectorField (I := 𝓘(ℝ, E)) hv
  have hfib_fin (x : M) : Finite ↥(pr ⁻¹' {x}) :=
    Nat.finite_of_card_ne_zero (by rw [natCard_fiber_orientationCover x]; decide)
  have hZcov_eq : {p : OrientationCover 𝓘(ℝ, E) M | vCov p = 0} = pr ⁻¹' {x | v x = 0} := by
    ext p
    exact orientationCoverPullbackVectorField_eq_zero_iff v p
  have hZcov : {p : OrientationCover 𝓘(ℝ, E) M | vCov p = 0}.Finite := by
    rw [hZcov_eq]
    exact hZ.preimage' fun x _ ↦ Set.toFinite (pr ⁻¹' {x})
  have hsum_cov := sum_vectorFieldIndex_eq_eulerChar_of_orientation hE oCov hvCov hZcov
  dsimp only at hsum_cov
  have heuler_cov := eulerChar_eq_mul_of_isCoveringMap (OrientationCover.isCoveringMap_proj
    𝓘(ℝ, E) M) hfib_fin (d := 2) (fun x ↦ natCard_fiber_orientationCover x)
  -- Group the sum over `hZcov.toFinset` by fibres of `pr`, each of cardinality `2`.
  have hsum_eq : ∑ p ∈ hZcov.toFinset, vectorFieldIndex hE hvCov p =
      2 * ∑ z ∈ hZ.toFinset, vectorFieldIndex hE hv z := by
    have hmap : ∀ p ∈ hZcov.toFinset, pr p ∈ hZ.toFinset := fun p hp ↦
      hZ.mem_toFinset.2 ((orientationCoverPullbackVectorField_eq_zero_iff v p).1
        (hZcov.mem_toFinset.1 hp))
    rw [← Finset.sum_fiberwise_of_maps_to hmap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    let p₀ : OrientationCover 𝓘(ℝ, E) M := ⟨z, (Module.finBasis ℝ E).orientation⟩
    let p₁ : OrientationCover 𝓘(ℝ, E) M := VectorBundleOrientationCover.deck p₀
    have hne : p₀ ≠ p₁ := fun h ↦
      Module.Ray.ne_neg_self _ (VectorBundleOrientationCover.mk_eq_mk_iff.1
        (h.trans (VectorBundleOrientationCover.deck_apply p₀)))
    have hfib_set : hZcov.toFinset.filter (fun p ↦ pr p = z) = {p₀, p₁} := by
      ext p
      simp only [Finset.mem_filter, hZcov.mem_toFinset, mem_ofPred_eq,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hpz⟩
        obtain ⟨y, ori⟩ := p
        dsimp [pr] at hpz
        subst hpz
        rcases _root_.Orientation.eq_or_eq_neg ori (Module.finBasis ℝ E).orientation (by simp) with
          rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (VectorBundleOrientationCover.deck_apply p₀).symm
      · rintro (rfl | rfl)
        · exact ⟨(orientationCoverPullbackVectorField_eq_zero_iff v p₀).2 (hZ.mem_toFinset.1 hz),
            rfl⟩
        · exact ⟨(orientationCoverPullbackVectorField_eq_zero_iff v p₁).2
            (by rw [VectorBundleOrientationCover.proj_deck p₀]; exact hZ.mem_toFinset.1 hz),
            VectorBundleOrientationCover.proj_deck p₀⟩
    rw [hfib_set, Finset.sum_pair hne]
    have hidx (q : OrientationCover 𝓘(ℝ, E) M) (hq : pr q = z) :
        vectorFieldIndex hE hvCov q = vectorFieldIndex hE hv z := by
      rw [vectorFieldIndex_eq_sectionIndex hE oCov hvCov q,
        ← vectorFieldIndex_eq_sectionIndex_orientationCover hE hv q]
      exact congrArg (vectorFieldIndex hE hv) hq
    rw [hidx p₀ rfl, hidx p₁ (VectorBundleOrientationCover.proj_deck p₀), two_mul]
  rw [hsum_eq, heuler_cov] at hsum_cov
  omega

/-- **Poincaré–Hopf Theorem over any finite superset of the zeros.** If `Z : Finset M` contains
all zeros of a continuous tangent vector field `v`, then `∑ z ∈ Z, vectorFieldIndex hE hv z`
equals `TauCeti.eulerChar M`. -/
theorem sum_vectorFieldIndex_eq_eulerChar_of_subset (hE : finrank ℝ E = n + 1)
    {v : (x : M) → TangentSpace 𝓘(ℝ, E) x}
    (hv : Continuous fun x ↦ TotalSpace.mk' E x (v x)) {Z : Finset M}
    (hZ : ∀ x, v x = 0 → x ∈ Z) :
    have : FiniteCWType M := FiniteCWType.of_isManifold (I := 𝓘(ℝ, E)) M
    ∑ z ∈ Z, vectorFieldIndex hE hv z = eulerChar M := by
  dsimp only
  have : FiniteCWType M := FiniteCWType.of_isManifold (I := 𝓘(ℝ, E)) M
  have hfin : {x | v x = 0}.Finite := Z.finite_toSet.subset fun x hx ↦ hZ x hx
  rw [← sum_vectorFieldIndex_eq_eulerChar hE hv hfin]
  symm
  refine Finset.sum_subset (fun x hx ↦ hZ x (hfin.mem_toFinset.1 hx)) fun x _ hx ↦ ?_
  exact vectorFieldIndex_of_ne_zero hE hv (by simpa [hfin.mem_toFinset] using hx)

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- A continuous tangent vector field on a compact Hausdorff manifold whose zeros are all isolated
has only finitely many zeros. -/
theorem finite_zeroSet_of_isolated {v : (x : M) → TangentSpace 𝓘(ℝ, E) x}
    (hv : Continuous fun x ↦ TotalSpace.mk' E x (v x))
    (hiso : ∀ z, v z = 0 → ∃ U, IsOpen U ∧ z ∈ U ∧ ∀ x ∈ U, v x = 0 → x = z) :
    {x | v x = 0}.Finite := by
  have hclosed : IsClosed {x : M | v x = 0} := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro x hx
    set e := trivializationAt E (TangentSpace 𝓘(ℝ, E)) x
    have hxe : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
    have hcont : ContinuousOn (fun y ↦ (e (TotalSpace.mk' E y (v y))).2) e.baseSet :=
      continuous_snd.comp_continuousOn (e.continuousOn.comp hv.continuousOn fun y hy ↦
        e.mem_source.2 hy)
    have hopen : IsOpen (e.baseSet ∩ (fun y ↦ (e (TotalSpace.mk' E y (v y))).2) ⁻¹' {0}ᶜ) :=
      hcont.isOpen_inter_preimage e.open_baseSet isOpen_compl_singleton
    refine ⟨e.baseSet ∩ (fun y ↦ (e (TotalSpace.mk' E y (v y))).2) ⁻¹' {0}ᶜ,
      fun y hy hvy ↦ hy.2 ?_, hopen, ⟨hxe, ?_⟩⟩
    · change (e (TotalSpace.mk' E y (v y))).2 = 0
      exact not_ne_iff.1 ((e.snd_apply_ne_zero_iff ℝ hy.1).not.2 (not_not.2 hvy))
    · change (e (TotalSpace.mk' E x (v x))).2 ≠ 0
      exact (e.snd_apply_ne_zero_iff ℝ hxe).2 hx
  refine hclosed.isCompact.finite ?_
  rw [isDiscrete_iff_nhdsNE]
  intro z hz
  obtain ⟨U, hUo, hzU, hUz⟩ := hiso z hz
  rw [Filter.inf_principal_eq_bot]
  exact Filter.mem_of_superset (Filter.inter_mem (nhdsWithin_le_nhds (hUo.mem_nhds hzU))
    self_mem_nhdsWithin) fun x hx hxz ↦ hx.2 (hUz x hx.1 hxz)

/-- **Poincaré–Hopf Theorem for isolated zeros.** If every zero of a continuous tangent vector
field `v` on a compact smooth boundaryless manifold `M` is isolated, then `{x | v x = 0}` is
finite and the sum of intrinsic local indices over it equals `TauCeti.eulerChar M`. -/
theorem sum_vectorFieldIndex_eq_eulerChar_of_isolated (hE : finrank ℝ E = n + 1)
    {v : (x : M) → TangentSpace 𝓘(ℝ, E) x}
    (hv : Continuous fun x ↦ TotalSpace.mk' E x (v x))
    (hiso : ∀ z, v z = 0 → ∃ U, IsOpen U ∧ z ∈ U ∧ ∀ x ∈ U, v x = 0 → x = z) :
    have : FiniteCWType M := FiniteCWType.of_isManifold (I := 𝓘(ℝ, E)) M
    ∑ z ∈ (finite_zeroSet_of_isolated hv hiso).toFinset, vectorFieldIndex hE hv z = eulerChar M :=
  sum_vectorFieldIndex_eq_eulerChar hE hv (finite_zeroSet_of_isolated hv hiso)

end PoincareHopfTheorem

/-! ### Section 3: Vanishing obstructions, Hairy Ball, and odd spheres -/

section VanishingObstructions

/-- Auxiliary type synonym to transport a manifold's `ChartedSpace` along a model diffeomorphism
without conflicting with existing `ChartedSpace` instances on `M`. -/
private def ModelTransported (M : Type) : Type := M

private instance {M : Type} [TopologicalSpace M] : TopologicalSpace (ModelTransported M) :=
  inferInstanceAs (TopologicalSpace M)

private instance {M : Type} [TopologicalSpace M] [T2Space M] : T2Space (ModelTransported M) :=
  inferInstanceAs (T2Space M)

private instance {M : Type} [TopologicalSpace M] [CompactSpace M] :
    CompactSpace (ModelTransported M) :=
  inferInstanceAs (CompactSpace M)

/-- **Euler characteristic obstruction to nowhere-vanishing tangent vector fields.** If a compact
smooth boundaryless manifold `M` of dimension `n + 1 ≥ 1` (modelled on any finite-dimensional real
normed space `E`) admits a continuous nowhere-vanishing tangent vector field, then
`TauCeti.eulerChar M = 0`. -/
theorem eulerChar_eq_zero_of_forall_ne_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ} (hE : finrank ℝ E = n + 1)
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [CompactSpace M] {v : (x : M) → TangentSpace 𝓘(ℝ, E) x}
    (hv : Continuous fun x ↦ TotalSpace.mk' E x (v x)) (hne : ∀ x, v x ≠ 0) :
    have : FiniteCWType M := FiniteCWType.of_isManifold (I := 𝓘(ℝ, E)) M
    eulerChar M = 0 := by
  have : FiniteCWType M := FiniteCWType.of_isManifold (I := 𝓘(ℝ, E)) M
  let F := EuclideanSpace ℝ (Fin (n + 1))
  let L : E ≃L[ℝ] F :=
    ((Module.finBasisOfFinrankEq ℝ E hE).equivFun.trans
      (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm.toLinearEquiv).toContinuousLinearEquiv
  let Φ : E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ F := L.toDiffeomorph
  let _ : ChartedSpace F E := Φ.toHomeomorph.toOpenPartialHomeomorph.singletonChartedSpace (by simp)
  let _ : ChartedSpace F (ModelTransported M) := ChartedSpace.comp F E M
  have _ : IsManifold 𝓘(ℝ, F) ∞ (ModelTransported M) := Φ.isManifold_chartedSpaceComp M
  let fDiffeo : ModelTransported M ≃ₘ^1⟮𝓘(ℝ, F), 𝓘(ℝ, E)⟯ M :=
    { toFun := id
      invFun := id
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      contMDiff_toFun := fun x ↦ by
        let xM : M := x
        rw [contMDiffAt_iff, ModelWithCorners.range_eq_univ]
        refine ⟨continuousAt_id, ?_⟩
        have hev : (extChartAt 𝓘(ℝ, E) xM ∘ (id : ModelTransported M → M) ∘
            (extChartAt 𝓘(ℝ, F) x).symm) =ᶠ[𝓝 (extChartAt 𝓘(ℝ, F) x x)] Φ.symm := by
          filter_upwards [(isOpen_extChartAt_target (I := 𝓘(ℝ, F)) x).mem_nhds
              (mem_extChartAt_target (I := 𝓘(ℝ, F)) x)] with y hy
          change chartAt E xM ((chartAt E xM).symm (Φ.symm y)) = Φ.symm y
          have hy' : Φ.symm y ∈ (chartAt E xM).target := by
            simp only [extChartAt, OpenPartialHomeomorph.extend_target,
              modelWithCornersSelf_coe_symm, preimage_id, ModelWithCorners.range_eq_univ,
              inter_univ] at hy
            change y ∈ ((chartAt E xM).trans Φ.toHomeomorph.toOpenPartialHomeomorph).target at hy
            rw [OpenPartialHomeomorph.trans_target] at hy
            exact hy.2
          exact (chartAt E xM).right_inv hy'
        have hΦ : ContDiffAt ℝ 1 Φ.symm (extChartAt 𝓘(ℝ, F) x x) :=
          (Φ.symm.contMDiff.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).contMDiffAt.contDiffAt
        exact (hΦ.contDiffWithinAt (s := univ)).congr_of_eventuallyEq (nhdsWithin_le_nhds hev)
          (by
            change chartAt E xM ((chartAt E xM).symm (Φ.symm (Φ (chartAt E xM xM)))) =
              Φ.symm (Φ (chartAt E xM xM))
            rw [Diffeomorph.symm_apply_apply, (chartAt E xM).right_inv (mem_chart_target E xM)])
      contMDiff_invFun := fun x ↦ by
        let xF : ModelTransported M := x
        rw [contMDiffAt_iff, ModelWithCorners.range_eq_univ]
        refine ⟨continuousAt_id, ?_⟩
        have hev : (extChartAt 𝓘(ℝ, F) xF ∘ (id : M → ModelTransported M) ∘
            (extChartAt 𝓘(ℝ, E) x).symm) =ᶠ[𝓝 (extChartAt 𝓘(ℝ, E) x x)] Φ := by
          filter_upwards [(isOpen_extChartAt_target (I := 𝓘(ℝ, E)) x).mem_nhds
              (mem_extChartAt_target (I := 𝓘(ℝ, E)) x)] with y hy
          change Φ (chartAt E x ((chartAt E x).symm y)) = Φ y
          have hy' : y ∈ (chartAt E x).target := by simpa [extChartAt] using hy
          rw [(chartAt E x).right_inv hy']
        have hΦ : ContDiffAt ℝ 1 Φ (extChartAt 𝓘(ℝ, E) x x) :=
          (Φ.contMDiff.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).contMDiffAt.contDiffAt
        exact (hΦ.contDiffWithinAt (s := univ)).congr_of_eventuallyEq (nhdsWithin_le_nhds hev)
          (by
            change Φ (chartAt E x ((chartAt E x).symm (chartAt E x x))) = Φ (chartAt E x x)
            rw [(chartAt E x).right_inv (mem_chart_target E x)]) }
  have hf : IsLocalDiffeomorph 𝓘(ℝ, F) 𝓘(ℝ, E) 1 fDiffeo := fDiffeo.isLocalDiffeomorph
  let vF := pullbackVectorField hf v
  have hvF := continuous_pullbackVectorField hf hv
  have hZ : {x : ModelTransported M | vF x = 0} = ∅ := by
    ext x
    simp only [vF, mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rw [pullbackVectorField_eq_zero_iff]
    exact hne x
  have hsum := sum_vectorFieldIndex_eq_eulerChar
    (E := F) (M := ModelTransported M) (finrank_euclideanSpace_fin (𝕜 := ℝ)) hvF
    (hZ ▸ finite_empty)
  dsimp only at hsum
  have htoFinset : (hZ ▸ finite_empty : {x : ModelTransported M | vF x = 0}.Finite).toFinset =
      ∅ := by
    ext x
    simp [hZ]
  rw [htoFinset, Finset.sum_empty] at hsum
  exact hsum.symm

/-- **Existence of a zero whenever `χ(M) ≠ 0`.** On a compact smooth boundaryless manifold `M` of
dimension `n + 1 ≥ 1` with `TauCeti.eulerChar M ≠ 0`, every continuous tangent vector field
vanishes at some point. -/
theorem exists_eq_zero_of_eulerChar_ne_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ} (hE : finrank ℝ E = n + 1)
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [CompactSpace M] (hχ : have : FiniteCWType M := FiniteCWType.of_isManifold (I := 𝓘(ℝ, E)) M
      eulerChar M ≠ 0)
    {v : (x : M) → TangentSpace 𝓘(ℝ, E) x}
    (hv : Continuous fun x ↦ TotalSpace.mk' E x (v x)) :
    ∃ x : M, v x = 0 := by
  by_contra h
  push Not at h
  exact hχ (eulerChar_eq_zero_of_forall_ne_zero hE hv h)

/-- **Hairy Ball Theorem for even-dimensional spheres.** For every `m ≥ 1`, every continuous
tangent vector field on `S^{2m} = Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 1))) 1`
vanishes at some point. -/
theorem exists_eq_zero_sphere_even (m : ℕ) (hm : 1 ≤ m)
    {v : (x : sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 1))) 1) → TangentSpace (𝓡 (2 * m)) x}
    (hv : Continuous fun x ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin (2 * m))) x (v x)) :
    ∃ x, v x = 0 := by
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin (2 * m))) = (2 * m - 1) + 1 := by
    rw [finrank_euclideanSpace_fin]
    omega
  refine exists_eq_zero_of_eulerChar_ne_zero hE ?_ hv
  dsimp only
  have hχ : eulerChar (sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 1))) 1) = 2 := by
    rw [eulerChar_sphere (n := 2 * m) (finrank_euclideanSpace_fin (𝕜 := ℝ)), pow_mul, neg_one_sq,
      one_pow]
    norm_num
  rw [hχ]
  norm_num

/-- **Hairy Ball Theorem for even-dimensional real projective spaces.** For every `m ≥ 1`, every
continuous tangent vector field on `ℝP^{2m} = ℙ ℝ (Fin (2 * m + 1) → ℝ)` vanishes at some point. -/
theorem exists_eq_zero_realProjectiveSpace_even (m : ℕ) (hm : 1 ≤ m)
    {v : (x : ℙ ℝ (Fin (2 * m + 1) → ℝ)) → TangentSpace 𝓘(ℝ, Fin (2 * m) → ℝ) x}
    (hv : Continuous fun x ↦ TotalSpace.mk' (Fin (2 * m) → ℝ) x (v x)) :
    ∃ x, v x = 0 := by
  have hE : finrank ℝ (Fin (2 * m) → ℝ) = (2 * m - 1) + 1 := by
    rw [Module.finrank_fin_fun]
    omega
  refine exists_eq_zero_of_eulerChar_ne_zero hE ?_ hv
  dsimp only
  have : FiniteCWType (ℙ ℝ (Fin (2 * m + 1) → ℝ)) :=
    FiniteCWType.of_isManifold (I := 𝓘(ℝ, Fin (2 * m) → ℝ)) (ℙ ℝ (Fin (2 * m + 1) → ℝ))
  have hχ : eulerChar (ℙ ℝ (Fin (2 * m + 1) → ℝ)) = 1 := by
    rw [← (RealProjectiveSpace.homeomorphProjectivization (2 * m)).eulerChar_eq,
      RealProjectiveSpace.eulerChar_two_mul m]
  rw [hχ]
  norm_num

/-- **Non-triviality of tangent bundles of even spheres.** For every `m ≥ 1`, the tangent bundle of
the even sphere `S^{2m}` admits no global continuous linear trivialization. -/
theorem not_exists_trivialization_tangentBundle_sphere_even (m : ℕ) (hm : 1 ≤ m) :
    ¬ ∃ (e : Trivialization (EuclideanSpace ℝ (Fin (2 * m)))
          (π (EuclideanSpace ℝ (Fin (2 * m)))
            (TangentSpace (𝓡 (2 * m)) :
              sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 1))) 1 → Type))),
        e.IsLinear ℝ ∧ e.baseSet = univ := by
  rintro ⟨e, he, huniv⟩
  let u₀ : EuclideanSpace ℝ (Fin (2 * m)) := EuclideanSpace.single ⟨0, by omega⟩ 1
  have hu₀ : u₀ ≠ 0 := by
    intro h
    have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin (2 * m)) ↦ w ⟨0, by omega⟩) h
    simp [u₀] at h0
  let s : (x : sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 1))) 1) →
      TangentSpace (𝓡 (2 * m)) x := fun x ↦ e.symm x u₀
  have hs_cont : Continuous fun x ↦
      TotalSpace.mk' (EuclideanSpace ℝ (Fin (2 * m))) x (s x) := by
    have hinv : Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 1))) 1 ↦
        e.invFun (x, u₀) :=
      e.toOpenPartialHomeomorph.continuousOn_invFun.comp_continuous
        (continuous_id.prodMk continuous_const) fun x ↦ e.mem_target.2 (by simp [huniv])
    refine hinv.congr fun x ↦ ?_
    have hbase : x ∈ e.baseSet := by simp [huniv]
    have hfst : (e.invFun (x, u₀)).1 = x := e.proj_symm_apply' hbase
    exact TotalSpace.ext hfst (by simp [s, Trivialization.symm_apply, hbase])
  obtain ⟨x, hx⟩ := exists_eq_zero_sphere_even m hm hs_cont
  have hbase : x ∈ e.baseSet := by simp [huniv]
  have h0 : (e.linearEquivAt ℝ x hbase).symm u₀ = 0 := by
    simpa [s, Trivialization.linearEquivAt_symm_apply] using hx
  exact hu₀ ((e.linearEquivAt ℝ x hbase).symm.map_eq_zero_iff.1 h0)

/-- The canonical complex-structure isometry `J` on `ℝ^{2(m+1)}` pairing coordinates `2k` and
`2k + 1` as `(a, b) ↦ (-b, a)`. -/
private def oddSphereComplexStructure (m : ℕ) :
    EuclideanSpace ℝ (Fin (2 * m + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (2 * m + 2)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 fun i : Fin (2 * m + 2) ↦
        if h : i.1 % 2 = 0 then -x ⟨i.1 + 1, by omega⟩ else x ⟨i.1 - 1, by omega⟩
      map_add' := fun x y ↦ by
        ext i
        change (if h : i.1 % 2 = 0 then -(x + y) ⟨i.1 + 1, by omega⟩
            else (x + y) ⟨i.1 - 1, by omega⟩) =
          (if h : i.1 % 2 = 0 then -x ⟨i.1 + 1, by omega⟩ else x ⟨i.1 - 1, by omega⟩) +
          (if h : i.1 % 2 = 0 then -y ⟨i.1 + 1, by omega⟩ else y ⟨i.1 - 1, by omega⟩)
        split_ifs
        · change -(x _ + y _) = -x _ + -y _; ring
        · rfl
      map_smul' := fun c x ↦ by
        ext i
        change (if h : i.1 % 2 = 0 then -(c • x) ⟨i.1 + 1, by omega⟩
            else (c • x) ⟨i.1 - 1, by omega⟩) =
          c * (if h : i.1 % 2 = 0 then -x ⟨i.1 + 1, by omega⟩ else x ⟨i.1 - 1, by omega⟩)
        split_ifs
        · change -(c * x _) = c * -x _; ring
        · rfl }

/-- `oddSphereComplexStructure m` is orthogonal to the identity: `⟪x, J x⟫ = 0`. -/
private theorem inner_oddSphereComplexStructure (m : ℕ) (x : EuclideanSpace ℝ (Fin (2 * m + 2))) :
    inner ℝ x (oddSphereComplexStructure m x) = 0 := by
  rw [PiLp.inner_apply]
  have hpair : ∀ k : Fin (m + 1),
      (oddSphereComplexStructure m x ⟨2 * k.1, by omega⟩ * x ⟨2 * k.1, by omega⟩) +
      (oddSphereComplexStructure m x ⟨2 * k.1 + 1, by omega⟩ * x ⟨2 * k.1 + 1, by omega⟩) = 0 := by
    intro k
    have h0 : (2 * k.1) % 2 = 0 := by omega
    simp [oddSphereComplexStructure, h0]
    ring
  have hsum : (∑ i : Fin (2 * m + 2), oddSphereComplexStructure m x i * x i) =
      ∑ k : Fin (m + 1),
        ((oddSphereComplexStructure m x ⟨2 * k.1, by omega⟩ * x ⟨2 * k.1, by omega⟩) +
         (oddSphereComplexStructure m x ⟨2 * k.1 + 1, by omega⟩ * x ⟨2 * k.1 + 1, by omega⟩)) := by
    let e : Fin (m + 1) × Fin 2 ≃ Fin (2 * m + 2) :=
      { toFun := fun ⟨k, j⟩ ↦ ⟨2 * k.1 + j.1, by omega⟩
        invFun := fun i ↦ (⟨i.1 / 2, by omega⟩, ⟨i.1 % 2, Nat.mod_lt _ (by decide)⟩)
        left_inv := fun ⟨k, j⟩ ↦ by ext <;> dsimp <;> omega
        right_inv := fun i ↦ by ext; dsimp; omega }
    rw [← e.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [Fin.sum_univ_two, e]
  simpa only [RCLike.inner_apply, conj_trivial] using
    hsum.trans (Finset.sum_eq_zero fun k _ ↦ hpair k)

/-- `oddSphereComplexStructure m` preserves the Euclidean norm: `‖J x‖ = ‖x‖`. -/
private theorem norm_oddSphereComplexStructure (m : ℕ) (x : EuclideanSpace ℝ (Fin (2 * m + 2))) :
    ‖oddSphereComplexStructure m x‖ = ‖x‖ := by
  have hsq : ‖oddSphereComplexStructure m x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    let σ : Equiv.Perm (Fin (2 * m + 2)) :=
      { toFun := fun i ↦ if h : i.1 % 2 = 0 then ⟨i.1 + 1, by omega⟩ else ⟨i.1 - 1, by omega⟩
        invFun := fun i ↦ if h : i.1 % 2 = 0 then ⟨i.1 + 1, by omega⟩ else ⟨i.1 - 1, by omega⟩
        left_inv := fun i ↦ by
          by_cases h : i.1 % 2 = 0
          · have h1 : (i.1 + 1) % 2 ≠ 0 := by omega
            ext; simp [h, h1]
          · have h1 : (i.1 - 1) % 2 = 0 := by omega
            ext; simp [h, h1]; omega
        right_inv := fun i ↦ by
          by_cases h : i.1 % 2 = 0
          · have h1 : (i.1 + 1) % 2 ≠ 0 := by omega
            ext; simp [h, h1]
          · have h1 : (i.1 - 1) % 2 = 0 := by omega
            ext; simp [h, h1]; omega }
    rw [← Equiv.sum_comp σ (fun i : Fin (2 * m + 2) ↦ ‖x i‖ ^ 2)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : i.1 % 2 = 0
    · simp [oddSphereComplexStructure, σ, h]
    · simp [oddSphereComplexStructure, σ, h]
  nlinarith [norm_nonneg (oddSphereComplexStructure m x), norm_nonneg x]

/-- **Nowhere-vanishing smooth tangent vector fields on odd-dimensional spheres.** For every
`m : ℕ`, the odd sphere `S^{2m+1} = Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 2))) 1`
admits a smooth nowhere-vanishing tangent vector field. -/
theorem exists_smooth_vectorField_ne_zero_sphere_odd (m : ℕ) :
    ∃ v : (x : sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 2))) 1) →
        TangentSpace (𝓡 (2 * m + 1)) x,
      ContMDiff (𝓡 (2 * m + 1)) (𝓡 (2 * m + 1)).tangent ∞
        (fun x ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin (2 * m + 1))) x (v x)) ∧
      ∀ x, v x ≠ 0 := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (2 * m + 2))) = 2 * m + 1 + 1) :=
    ⟨finrank_euclideanSpace_fin (𝕜 := ℝ)⟩
  let S := sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 2))) 1
  let J := oddSphereComplexStructure m
  have hmem (x : S) (t : ℝ) : Real.cos t • x.1 + Real.sin t • J x.1 ∈
      sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 2))) 1 := by
    rw [mem_sphere_zero_iff_norm]
    have hx1 : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.1 x.2
    have hJ1 : ‖J x.1‖ = 1 := (norm_oddSphereComplexStructure m x.1).trans hx1
    have hsq : ‖Real.cos t • x.1 + Real.sin t • J x.1‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hx1, hJ1,
        mul_one, mul_one, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right,
        inner_oddSphereComplexStructure, mul_zero, mul_zero, mul_zero, add_zero,
        Real.cos_sq_add_sin_sq]
    nlinarith [norm_nonneg (Real.cos t • x.1 + Real.sin t • J x.1)]
  let F : S × ℝ → S := fun p ↦ ⟨Real.cos p.2 • p.1.1 + Real.sin p.2 • J p.1.1, hmem p.1 p.2⟩
  have hF_smooth : ContMDiff ((𝓡 (2 * m + 1)).prod 𝓘(ℝ)) (𝓡 (2 * m + 1)) ∞ F := by
    refine ContMDiff.codRestrict_sphere ?_ _
    have h1 : ContMDiff ((𝓡 (2 * m + 1)).prod 𝓘(ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * m + 2))) ∞
        (fun p : S × ℝ ↦ p.1.1) :=
      (contMDiff_coe_sphere (n := 2 * m + 1)).comp contMDiff_fst
    have h2 : ContMDiff ((𝓡 (2 * m + 1)).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun p : S × ℝ ↦ p.2) := contMDiff_snd
    exact ((Real.contDiff_cos.contMDiff.comp h2).smul h1).add
      ((Real.contDiff_sin.contMDiff.comp h2).smul (J.contDiff.contMDiff.comp h1))
  have hF0 (x : S) : F (x, 0) = x := by
    ext : 1; simp [F]
  let e1 : TangentSpace 𝓘(ℝ) (0 : ℝ) := (1 : ℝ)
  let v : (x : S) → TangentSpace (𝓡 (2 * m + 1)) x := fun x ↦
    cast (congrArg (TangentSpace (𝓡 (2 * m + 1))) (hF0 x))
      (mfderiv 𝓘(ℝ) (𝓡 (2 * m + 1)) (fun t ↦ F (x, t)) 0 e1)
  have hpair_mdiff (x : S) : MDifferentiable 𝓘(ℝ) ((𝓡 (2 * m + 1)).prod 𝓘(ℝ))
      (fun t : ℝ ↦ (x, t)) :=
    (contMDiff_const.prodMk contMDiff_id :
      ContMDiff 𝓘(ℝ) ((𝓡 (2 * m + 1)).prod 𝓘(ℝ)) ∞ _).mdifferentiable (by simp)
  refine ⟨v, ?_, fun x hvx ↦ ?_⟩
  · let ι : S → TangentBundle ((𝓡 (2 * m + 1)).prod 𝓘(ℝ)) (S × ℝ) := fun x ↦
      (equivTangentBundleProd (𝓡 (2 * m + 1)) S 𝓘(ℝ) ℝ).symm
        (TotalSpace.mk' (EuclideanSpace ℝ (Fin (2 * m + 1))) x
            (0 : TangentSpace (𝓡 (2 * m + 1)) x),
          TotalSpace.mk' ℝ (0 : ℝ) e1)
    have hι : ContMDiff (𝓡 (2 * m + 1)) ((𝓡 (2 * m + 1)).prod 𝓘(ℝ)).tangent ∞ ι :=
      (contMDiff_equivTangentBundleProd_symm (I := 𝓡 (2 * m + 1)) (M := S)
        (I' := 𝓘(ℝ)) (M' := ℝ)).comp
        ((Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 (2 * m + 1)) : S → Type)).prodMk
          contMDiff_const)
    have htg : ContMDiff (𝓡 (2 * m + 1)) (𝓡 (2 * m + 1)).tangent ∞
        (fun x : S ↦ tangentMap ((𝓡 (2 * m + 1)).prod 𝓘(ℝ)) (𝓡 (2 * m + 1)) F (ι x)) :=
      (hF_smooth.contMDiff_tangentMap (by simp)).comp hι
    refine htg.congr fun x ↦ ?_
    have hcomp := mfderiv_comp (I := 𝓘(ℝ)) (I' := (𝓡 (2 * m + 1)).prod 𝓘(ℝ))
      (I'' := 𝓡 (2 * m + 1)) (0 : ℝ)
      (hF_smooth.mdifferentiable (by simp) (x, 0)) (hpair_mdiff x 0)
    have hpair : mfderiv 𝓘(ℝ) ((𝓡 (2 * m + 1)).prod 𝓘(ℝ)) (fun t : ℝ ↦ (x, t)) 0 e1 =
        (ι x).2 := by
      have hm := mfderiv_prodMk (I := 𝓘(ℝ)) (I' := 𝓡 (2 * m + 1)) (I'' := 𝓘(ℝ))
        (f := fun _ : ℝ ↦ x) (g := id) (x := (0 : ℝ))
        mdifferentiableAt_const mdifferentiableAt_id
      have h1 := congrArg (fun L ↦ L e1) hm
      rw [mfderiv_const, mfderiv_id] at h1
      exact h1
    have hval := congrArg (fun L ↦ L e1) hcomp
    simp only [ContinuousLinearMap.comp_apply, hpair] at hval
    refine TotalSpace.ext (hF0 x).symm ?_
    change HEq (v x) (mfderiv ((𝓡 (2 * m + 1)).prod 𝓘(ℝ)) (𝓡 (2 * m + 1)) F (x, 0) (ι x).2)
    rw [← hval]
    exact cast_heq _ _
  · have hv0 : mfderiv 𝓘(ℝ) (𝓡 (2 * m + 1)) (fun t ↦ F (x, t)) 0 e1 = 0 := by
      have h1 := congrArg (cast (congrArg (TangentSpace (𝓡 (2 * m + 1))) (hF0 x).symm)) hvx
      simp only [v, cast_cast, cast_eq] at h1
      have hcast0 : ∀ {a b : S} (hab : a = b),
          cast (congrArg (TangentSpace (𝓡 (2 * m + 1))) hab)
            (0 : TangentSpace (𝓡 (2 * m + 1)) a) = 0 := by
        rintro a _ rfl; rfl
      exact h1.trans (hcast0 (hF0 x).symm)
    have hcomp := mfderiv_comp (I := 𝓘(ℝ)) (I' := 𝓡 (2 * m + 1))
      (I'' := 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * m + 2)))) (0 : ℝ)
      ((contMDiff_coe_sphere (n := 2 * m + 1) : ContMDiff _ _ ∞ _).mdifferentiable (by simp)
        (F (x, 0)))
      ((hF_smooth.mdifferentiable (by simp) (x, 0)).comp 0 (hpair_mdiff x 0))
    have hzero_push : mfderiv 𝓘(ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * m + 2)))
        (fun t : ℝ ↦ Real.cos t • x.1 + Real.sin t • J x.1) 0 e1 = 0 := by
      have h1 := congrArg (fun L ↦ L e1) hcomp
      simp only [ContinuousLinearMap.comp_apply] at h1
      change mfderiv 𝓘(ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * m + 2)))
        (Subtype.val ∘ F ∘ Prod.mk x) 0 e1 = 0
      rw [h1, show (F ∘ Prod.mk x) = (fun t ↦ F (x, t)) from rfl, hv0, map_zero]
    have hderiv : HasDerivAt (fun t : ℝ ↦ Real.cos t • x.1 + Real.sin t • J x.1) (J x.1) 0 := by
      have hc := (Real.hasDerivAt_cos 0).smul_const x.1
      have hs := (Real.hasDerivAt_sin 0).smul_const (J x.1)
      have hadd := hc.add hs
      simp only [Real.sin_zero, Real.cos_zero, neg_zero, zero_smul, one_smul, zero_add] at hadd
      exact hadd
    have hJx0 : J x.1 = 0 := by
      have hf := hderiv.hasFDerivAt.fderiv
      have hval := congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 * m + 2)) ↦ L 1) hf
      have hmf : (fderiv ℝ (fun t : ℝ ↦ Real.cos t • x.1 + Real.sin t • J x.1) 0) 1 = 0 := by
        rw [mfderiv_eq_fderiv] at hzero_push
        exact hzero_push
      rw [hmf] at hval
      simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using hval.symm
    have hnorm := (norm_oddSphereComplexStructure m x.1).trans (mem_sphere_zero_iff_norm.1 x.2)
    rw [hJx0, norm_zero] at hnorm
    norm_num at hnorm

end VanishingObstructions

end PaperLib.PoincareHopf
