module

public import PaperLib.Analysis.NonlinearParabolicRegularity.HeatResolventMatrix
public import TauCeti.Analysis.Sobolev.Wkp.Restriction

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Half-Space Anisotropic Parabolic Neumann Resolvent

Constructs the homogeneous Neumann parabolic resolvent on the upper half-space
`H = {x ∈ ℝ^N | x₀ > 0}` (`1 ≤ N`) for any symmetric positive-definite constant-coefficient
elliptic operator `tr((e ∘ e†) D²)` whose coefficient matrix `A = e ∘ e†` commutes with
reflection across `{x₀ = 0}` (equivalently `A e₀ = c • e₀`, zero cross terms).

By even reflection `E_even f := E_0 f + R* (E_0 f)` and the whole-space anisotropic resolvent
`conjResolvent*` from `HeatResolventMatrix`, we obtain:
1. Bounded cylinder, time-derivative, Bochner `W^{1,p}`, and spatial `L^p(0, T; W^{2,p}(H))`
   resolvent operators with uniform-in-`(e, T, λ)` bounds (`λ⁻¹`, `λ^{-1/2}`, `1` scaling).
2. Zero initial trace and the exact strong parabolic PDE
   `∂_t U_tm + λ U_tm - tr(A D² U_sp) = f` on `H × (0, T)`.
3. Reflection invariance of the whole-space lift `conjResolventSp e (evenExtCylL f)`.
-/

public section
noncomputable section
open Filter MeasureTheory Metric Set TauCeti Real TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient NNReal InnerProductSpace Topology

namespace TauCeti.PDE

private abbrev Euc (N : ℕ) := EuclideanSpace ℝ (Fin N)

/-! ### Section 1: Upper Half-Space and Coordinate-0 Reflection -/

section HalfSpaceGeometry

/-- The `0`-th standard basis vector `e₀ ∈ ℝ^N` for `1 ≤ N`. -/
def e0Vec (N : ℕ) (hN : 1 ≤ N) : EuclideanSpace ℝ (Fin N) :=
  EuclideanSpace.single ⟨0, hN⟩ 1

@[simp]
theorem norm_e0Vec (N : ℕ) (hN : 1 ≤ N) : ‖e0Vec N hN‖ = 1 := by
  simp [e0Vec, PiLp.norm_single]

@[simp]
theorem inner_e0Vec (N : ℕ) (hN : 1 ≤ N) (x : EuclideanSpace ℝ (Fin N)) :
    ⟪x, e0Vec N hN⟫_ℝ = x ⟨0, hN⟩ := by
  simp [e0Vec, EuclideanSpace.inner_single_right]

@[simp]
theorem e0Vec_apply_zero (N : ℕ) (hN : 1 ≤ N) : e0Vec N hN ⟨0, hN⟩ = 1 := by
  simp [e0Vec]

/-- Open upper half-space `H = {x ∈ ℝ^N | 0 < x₀}` for `1 ≤ N`. -/
def upperHalfSpaceOpen (N : ℕ) (hN : 1 ≤ N) : Opens (EuclideanSpace ℝ (Fin N)) :=
  ⟨{x : Euc N | 0 < x ⟨0, hN⟩},
    isOpen_lt continuous_const (EuclideanSpace.proj (⟨0, hN⟩ : Fin N)).continuous⟩

@[simp]
theorem mem_upperHalfSpaceOpen {N : ℕ} (hN : 1 ≤ N) (x : EuclideanSpace ℝ (Fin N)) :
    x ∈ upperHalfSpaceOpen N hN ↔ 0 < x ⟨0, hN⟩ :=
  Iff.rfl

/-- Open lower half-space `{x ∈ ℝ^N | x₀ < 0}` for `1 ≤ N`. -/
def lowerHalfSpaceOpen (N : ℕ) (hN : 1 ≤ N) : Opens (EuclideanSpace ℝ (Fin N)) :=
  ⟨{x : Euc N | x ⟨0, hN⟩ < 0},
    isOpen_lt (EuclideanSpace.proj (⟨0, hN⟩ : Fin N)).continuous continuous_const⟩

@[simp]
theorem mem_lowerHalfSpaceOpen {N : ℕ} (hN : 1 ≤ N) (x : EuclideanSpace ℝ (Fin N)) :
    x ∈ lowerHalfSpaceOpen N hN ↔ x ⟨0, hN⟩ < 0 :=
  Iff.rfl

/-- Orthogonal reflection `x ↦ x - 2 x₀ e₀` across the boundary hyperplane `{x₀ = 0}`. -/
def lsuRefl0 (N : ℕ) (hN : 1 ≤ N) :
    EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N) :=
  let f : Euc N →ₗ[ℝ] Euc N :=
    { toFun := fun x => x - (2 * ⟪x, e0Vec N hN⟫_ℝ) • e0Vec N hN
      map_add' := fun x y => by
        rw [inner_add_left, mul_add, add_smul]
        abel
      map_smul' := fun c x => by
        simp only [RingHom.id_apply, inner_smul_left, RCLike.conj_to_real]
        rw [smul_sub, smul_smul]
        congr 2
        ring }
  have hf : ∀ y, f y = y - (2 * ⟪y, e0Vec N hN⟫_ℝ) • e0Vec N hN := fun _ => rfl
  have hinv : ∀ x, f (f x) = x := fun x => by
    have h0 : ⟪f x, e0Vec N hN⟫_ℝ = -⟪x, e0Vec N hN⟫_ℝ := by
      rw [hf x, inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
        norm_e0Vec]
      ring
    rw [hf (f x), h0, hf x]
    simp only [mul_neg, neg_smul, sub_neg_eq_add, sub_add_cancel]
  { LinearEquiv.ofInvolutive f hinv with
    norm_map' := fun x => by
      have hsq : ‖f x‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [hf x, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_sub_left,
          inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
          inner_smul_left, inner_smul_right, RCLike.conj_to_real,
          real_inner_self_eq_norm_sq (e0Vec N hN), norm_e0Vec,
          real_inner_comm (e0Vec N hN) x]
        ring
      change ‖f x‖ = ‖x‖
      nlinarith [norm_nonneg (f x), norm_nonneg x] }

theorem reflect0_apply {N : ℕ} (hN : 1 ≤ N) (x : EuclideanSpace ℝ (Fin N)) :
    lsuRefl0 N hN x = x - (2 * x ⟨0, hN⟩) • e0Vec N hN := by
  change x - (2 * ⟪x, e0Vec N hN⟫_ℝ) • e0Vec N hN = _
  rw [inner_e0Vec]

@[simp]
theorem reflect0_apply_zero {N : ℕ} (hN : 1 ≤ N) (x : EuclideanSpace ℝ (Fin N)) :
    lsuRefl0 N hN x ⟨0, hN⟩ = -x ⟨0, hN⟩ := by
  rw [reflect0_apply]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, e0Vec_apply_zero, mul_one]
  ring

@[simp]
theorem reflect0_involutive {N : ℕ} (hN : 1 ≤ N) (x : EuclideanSpace ℝ (Fin N)) :
    lsuRefl0 N hN (lsuRefl0 N hN x) = x := by
  rw [reflect0_apply, reflect0_apply_zero, reflect0_apply]
  simp only [mul_neg, neg_smul, sub_neg_eq_add, sub_add_cancel]

@[simp]
theorem reflect0_symm {N : ℕ} (hN : 1 ≤ N) : (lsuRefl0 N hN).symm = lsuRefl0 N hN :=
  LinearIsometryEquiv.ext fun x => (lsuRefl0 N hN).symm_apply_eq.2 (reflect0_involutive hN x).symm

theorem reflect0_adjoint {N : ℕ} (hN : 1 ≤ N) :
    (lsuRefl0 N hN).toLinearIsometry.toContinuousLinearMap.adjoint =
      (lsuRefl0 N hN).toLinearIsometry.toContinuousLinearMap := by
  refine ContinuousLinearMap.ext fun x => ext_inner_right ℝ fun y => ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  change ⟪x, lsuRefl0 N hN y⟫_ℝ = ⟪lsuRefl0 N hN x, y⟫_ℝ
  calc ⟪x, lsuRefl0 N hN y⟫_ℝ
      = ⟪lsuRefl0 N hN x, lsuRefl0 N hN (lsuRefl0 N hN y)⟫_ℝ :=
        ((lsuRefl0 N hN).inner_map_map _ _).symm
    _ = ⟪lsuRefl0 N hN x, y⟫_ℝ := by rw [reflect0_involutive]

/-- Any symmetric linear map `A` with `A e₀ = c • e₀` commutes with `lsuRefl0`. -/
theorem comm_reflect0_of_apply_e0 {N : ℕ} (hN : 1 ≤ N)
    (A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (hSym : (A : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)).IsSymmetric)
    {c : ℝ} (hAe0 : A (e0Vec N hN) = c • e0Vec N hN) :
    (lsuRefl0 N hN).toLinearIsometry.toContinuousLinearMap ∘L A =
      A ∘L (lsuRefl0 N hN).toLinearIsometry.toContinuousLinearMap := by
  refine ContinuousLinearMap.ext fun x => ?_
  change lsuRefl0 N hN (A x) = A (lsuRefl0 N hN x)
  rw [reflect0_apply, reflect0_apply, map_sub, map_smul, hAe0, ← inner_e0Vec N hN (A x),
    ← inner_e0Vec N hN x]
  have h1 : ⟪A x, e0Vec N hN⟫_ℝ = c * ⟪x, e0Vec N hN⟫_ℝ := by
    calc ⟪A x, e0Vec N hN⟫_ℝ
        = ⟪x, A (e0Vec N hN)⟫_ℝ := hSym x (e0Vec N hN)
      _ = c * ⟪x, e0Vec N hN⟫_ℝ := by rw [hAe0, inner_smul_right]
  rw [h1, smul_smul]
  congr 2
  ring

/-- The boundary hyperplane `{x ∈ ℝ^N | x₀ = 0}` has Lebesgue measure zero. -/
theorem volume_hyperplane0_eq_zero {N : ℕ} (hN : 1 ≤ N) :
    (volume : Measure (EuclideanSpace ℝ (Fin N))) {x | x ⟨0, hN⟩ = 0} = 0 := by
  let S : Submodule ℝ (Euc N) :=
    LinearMap.ker (EuclideanSpace.proj (⟨0, hN⟩ : Fin N)).toLinearMap
  have hS : S ≠ ⊤ := by
    intro htop
    have hmem : e0Vec N hN ∈ S := htop ▸ Submodule.mem_top
    have h0 : e0Vec N hN ⟨0, hN⟩ = 0 := hmem
    rw [e0Vec_apply_zero] at h0
    exact one_ne_zero h0
  exact Measure.addHaar_submodule volume S hS

end HalfSpaceGeometry

/-! ### Section 2: General Open-Set Trace Operator, Restrictions, and Even Extension -/

section OpenOperators

/-- Pointwise trace operator `u ↦ tr(A ∘ D² u)` from `W^{2,p}(U)` to `L^p(U)` for any open set
`U ⊆ ℝ^N` and any `A : ℝ^N →L[ℝ] ℝ^N`. -/
def wkpTraceOperatorL {N : ℕ} (U : Opens (EuclideanSpace ℝ (Fin N)))
    (A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    TauCeti.Wkp volume U p 2 →L[ℝ]
      Lp ℝ p (volume.restrict (U : Set (EuclideanSpace ℝ (Fin N)))) :=
  (((TauCeti.traceCLM ℝ (Euc N)).comp
      (ContinuousLinearMap.compL ℝ (Euc N) (Euc N) (Euc N) A)).compLpL p
    (volume.restrict (U : Set (Euc N)))).comp (wkp2HessL U p)

theorem coeFn_wkpTraceOperatorL {N : ℕ} (U : Opens (EuclideanSpace ℝ (Fin N)))
    (A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : TauCeti.Wkp volume U p 2) :
    (wkpTraceOperatorL U A p u : EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[volume.restrict (U : Set (EuclideanSpace ℝ (Fin N)))]
      fun x => LinearMap.trace ℝ (EuclideanSpace ℝ (Fin N))
        (A ∘L TauCeti.Wkp.iteratedGradient 1 u x) := by
  change ((((TauCeti.traceCLM ℝ (Euc N)).comp
      (ContinuousLinearMap.compL ℝ (Euc N) (Euc N) (Euc N) A)).compLpL p
    (volume.restrict (U : Set (Euc N))) (wkp2HessL U p u) :
      Lp ℝ p (volume.restrict (U : Set (Euc N)))) : Euc N → ℝ)
    =ᵐ[volume.restrict (U : Set (Euc N))] _
  filter_upwards [((TauCeti.traceCLM ℝ (Euc N)).comp
    (ContinuousLinearMap.compL ℝ (Euc N) (Euc N) (Euc N) A)).coeFn_compLpL (wkp2HessL U p u)]
    with x hx
  rw [hx, ContinuousLinearMap.comp_apply, TauCeti.traceCLM_apply, wkp2HessL_apply]
  rfl

/-- Spatial restriction `L^p(ℝ^N) →L[ℝ] L^p(U)` with operator norm `≤ 1`. -/
def restrictSpaceL {N : ℕ} (U : Opens (EuclideanSpace ℝ (Fin N)))
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp ℝ p (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin N)))) →L[ℝ]
      Lp ℝ p (volume.restrict (U : Set (EuclideanSpace ℝ (Fin N)))) :=
  Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp)
    (by simpa only [one_smul] using Measure.restrict_mono (Set.subset_univ _) le_rfl)

theorem coeFn_restrictSpaceL {N : ℕ} (U : Opens (EuclideanSpace ℝ (Fin N)))
    (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (g : Lp ℝ p (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin N))))) :
    (restrictSpaceL U p g : EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[volume.restrict (U : Set (EuclideanSpace ℝ (Fin N)))] (g : _ → ℝ) :=
  Lp.coeFn_LpToLpOfMeasureLeSMul (c := 1) (by simp)
    (by simpa only [one_smul] using Measure.restrict_mono (Set.subset_univ _) le_rfl) g

theorem norm_restrictSpaceL_le {N : ℕ} (U : Opens (EuclideanSpace ℝ (Fin N)))
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ‖restrictSpaceL U p‖ ≤ 1 := by
  have hle : volume.restrict (U : Set (Euc N)) ≤
      (1 : ℝ≥0∞) • volume.restrict (Set.univ : Set (Euc N)) := by
    rw [one_smul]
    exact Measure.restrict_mono (Set.subset_univ (U : Set (Euc N))) le_rfl
  simpa only [restrictSpaceL, ENNReal.toReal_one, Real.one_rpow] using
    Lp.norm_LpToLpOfMeasureLeSMul_le (E := ℝ) (p := p) (c := 1) (by simp) hle

/-- Cylinder restriction `L^p(ℝ^N × (0, T)) →L[ℝ] L^p(U × (0, T))` with norm `≤ 1`. -/
def restrictCylOpenL {N : ℕ} (U : Opens (EuclideanSpace ℝ (Fin N)))
    (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp ℝ p (parabolicCylinderMeasure (Set.univ : Set (EuclideanSpace ℝ (Fin N))) T) →L[ℝ]
      Lp ℝ p (parabolicCylinderMeasure (U : Set (EuclideanSpace ℝ (Fin N))) T) :=
  Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp) (by
    rw [one_smul, parabolicCylinderMeasure_def, parabolicCylinderMeasure_def]
    exact Measure.prod_mono (Measure.restrict_mono (Set.subset_univ _) le_rfl) le_rfl)

theorem coeFn_restrictCylOpenL {N : ℕ} (U : Opens (EuclideanSpace ℝ (Fin N)))
    (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : Lp ℝ p (parabolicCylinderMeasure (Set.univ : Set (EuclideanSpace ℝ (Fin N))) T)) :
    (restrictCylOpenL U T p f : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
      =ᵐ[parabolicCylinderMeasure (U : Set (EuclideanSpace ℝ (Fin N))) T] (f : _ → ℝ) :=
  Lp.coeFn_LpToLpOfMeasureLeSMul (c := 1) (by simp) (by
    rw [one_smul, parabolicCylinderMeasure_def, parabolicCylinderMeasure_def]
    exact Measure.prod_mono (Measure.restrict_mono (Set.subset_univ _) le_rfl) le_rfl) f

theorem norm_restrictCylOpenL_le {N : ℕ} (U : Opens (EuclideanSpace ℝ (Fin N)))
    (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ‖restrictCylOpenL U T p‖ ≤ 1 := by
  simpa only [restrictCylOpenL, ENNReal.toReal_one, Real.one_rpow] using
    Lp.norm_LpToLpOfMeasureLeSMul_le (E := ℝ) (p := p) (c := 1) (by simp) (by
      rw [one_smul, parabolicCylinderMeasure_def, parabolicCylinderMeasure_def]
      exact Measure.prod_mono (Measure.restrict_mono (Set.subset_univ (U : Set (Euc N))) le_rfl)
        le_rfl)

private lemma parabolicCylinderMeasure_eq_restrict {N : ℕ} (U : Opens (Euc N)) (T : ℝ) :
    parabolicCylinderMeasure (U : Set (Euc N)) T =
      (parabolicCylinderMeasure (Set.univ : Set (Euc N)) T).restrict
        ((U : Set (Euc N)) ×ˢ Set.univ) := by
  rw [parabolicCylinderMeasure_def, parabolicCylinderMeasure_def,
    Measure.restrict_prod_eq_prod_univ, Measure.restrict_univ]

private lemma memLp_indicator_cyl {N : ℕ} (U : Opens (Euc N)) (T : ℝ) {p : ℝ≥0∞}
    (f : Lp ℝ p (parabolicCylinderMeasure (U : Set (Euc N)) T)) :
    MemLp (((U : Set (Euc N)) ×ˢ Set.univ).indicator (f : Euc N × ℝ → ℝ)) p
      (parabolicCylinderMeasure (Set.univ : Set (Euc N)) T) := by
  have hm : MeasurableSet ((U : Set (Euc N)) ×ˢ (Set.univ : Set ℝ)) :=
    U.isOpen.measurableSet.prod MeasurableSet.univ
  rw [memLp_indicator_iff_restrict hm.nullMeasurableSet, ← parabolicCylinderMeasure_eq_restrict]
  exact Lp.memLp f

/-- Zero extension `L^p(U × (0, T)) →L[ℝ] L^p(ℝ^N × (0, T))` with operator norm `≤ 1`. -/
def extZeroCylOpenL {N : ℕ} (U : Opens (EuclideanSpace ℝ (Fin N)))
    (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp ℝ p (parabolicCylinderMeasure (U : Set (EuclideanSpace ℝ (Fin N))) T) →L[ℝ]
      Lp ℝ p (parabolicCylinderMeasure (Set.univ : Set (EuclideanSpace ℝ (Fin N))) T) :=
  LinearMap.mkContinuous
    { toFun := fun f => (memLp_indicator_cyl U T f).toLp _
      map_add' := fun f g => by
        refine Lp.ext ?_
        filter_upwards [(memLp_indicator_cyl U T (f + g)).coeFn_toLp,
          Lp.coeFn_add ((memLp_indicator_cyl U T f).toLp _) ((memLp_indicator_cyl U T g).toLp _),
          (memLp_indicator_cyl U T f).coeFn_toLp, (memLp_indicator_cyl U T g).coeFn_toLp,
          (ae_restrict_iff' (U.isOpen.measurableSet.prod MeasurableSet.univ)).1
            (by rw [← parabolicCylinderMeasure_eq_restrict]; exact Lp.coeFn_add f g)]
          with z hz1 hz2 hz3 hz4 hadd
        rw [hz1, hz2, Pi.add_apply, hz3, hz4]
        by_cases hmem : z ∈ (U : Set (Euc N)) ×ˢ (Set.univ : Set ℝ)
        · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, Set.indicator_of_mem hmem,
            hadd hmem, Pi.add_apply]
        · simp [Set.indicator_of_notMem hmem]
      map_smul' := fun c f => by
        refine Lp.ext ?_
        filter_upwards [(memLp_indicator_cyl U T (c • f)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_indicator_cyl U T f).toLp _),
          (memLp_indicator_cyl U T f).coeFn_toLp,
          (ae_restrict_iff' (U.isOpen.measurableSet.prod MeasurableSet.univ)).1
            (by rw [← parabolicCylinderMeasure_eq_restrict]; exact Lp.coeFn_smul c f)]
          with z hz1 hz2 hz3 hsm
        rw [RingHom.id_apply, hz1, hz2, Pi.smul_apply, hz3]
        by_cases hmem : z ∈ (U : Set (Euc N)) ×ˢ (Set.univ : Set ℝ)
        · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, hsm hmem, Pi.smul_apply]
        · simp [Set.indicator_of_notMem hmem] }
    1 (fun f => by
      have hm : MeasurableSet ((U : Set (Euc N)) ×ˢ (Set.univ : Set ℝ)) :=
        U.isOpen.measurableSet.prod MeasurableSet.univ
      change ‖(memLp_indicator_cyl U T f).toLp _‖ ≤ 1 * ‖f‖
      rw [one_mul, Lp.norm_toLp, Lp.norm_def,
        eLpNorm_indicator_eq_eLpNorm_restrict hm.nullMeasurableSet,
        ← parabolicCylinderMeasure_eq_restrict])

theorem coeFn_extZeroCylOpenL {N : ℕ} (U : Opens (EuclideanSpace ℝ (Fin N)))
    (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : Lp ℝ p (parabolicCylinderMeasure (U : Set (EuclideanSpace ℝ (Fin N))) T)) :
    (extZeroCylOpenL U T p f : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
      =ᵐ[parabolicCylinderMeasure (Set.univ : Set (EuclideanSpace ℝ (Fin N))) T]
      ((U : Set (EuclideanSpace ℝ (Fin N))) ×ˢ Set.univ).indicator (f : _ → ℝ) :=
  (memLp_indicator_cyl U T f).coeFn_toLp

theorem norm_extZeroCylOpenL_le {N : ℕ} (U : Opens (EuclideanSpace ℝ (Fin N)))
    (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ‖extZeroCylOpenL U T p‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Even extension `f ↦ E₀ f + R* (E₀ f)` from `H × (0, T)` to `ℝ^N × (0, T)`. -/
def evenExtCylL {N : ℕ} (hN : 1 ≤ N) (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp ℝ p (parabolicCylinderMeasure
        (upperHalfSpaceOpen N hN : Set (EuclideanSpace ℝ (Fin N))) T) →L[ℝ]
      Lp ℝ p (parabolicCylinderMeasure (Set.univ : Set (EuclideanSpace ℝ (Fin N))) T) :=
  extZeroCylOpenL (upperHalfSpaceOpen N hN) T p +
    (compIsoCylL (lsuRefl0 N hN) T p).comp (extZeroCylOpenL (upperHalfSpaceOpen N hN) T p)

private lemma measurePreserving_reflect0_prod {N : ℕ} (hN : 1 ≤ N) (T : ℝ) :
    MeasurePreserving (fun z : Euc N × ℝ => (lsuRefl0 N hN z.1, z.2))
      (parabolicCylinderMeasure (Set.univ : Set (Euc N)) T)
      (parabolicCylinderMeasure (Set.univ : Set (Euc N)) T) := by
  rw [parabolicCylinderMeasure_def, Measure.restrict_univ]
  exact (lsuRefl0 N hN).measurePreserving.prod (MeasurePreserving.id _)

theorem norm_evenExtCylL_le {N : ℕ} (hN : 1 ≤ N) (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : Lp ℝ p (parabolicCylinderMeasure
      (upperHalfSpaceOpen N hN : Set (EuclideanSpace ℝ (Fin N))) T)) :
    ‖evenExtCylL hN T p f‖ ≤ 2 * ‖f‖ := by
  have h1 : ‖extZeroCylOpenL (upperHalfSpaceOpen N hN) T p f‖ ≤ ‖f‖ := by
    simpa only [one_mul] using
      (extZeroCylOpenL (upperHalfSpaceOpen N hN) T p).le_of_opNorm_le
        (norm_extZeroCylOpenL_le _ T p) f
  have h2 : ‖compIsoCylL (lsuRefl0 N hN) T p
      (extZeroCylOpenL (upperHalfSpaceOpen N hN) T p f)‖ ≤ ‖f‖ := by
    have hiso : ‖compIsoCylL (lsuRefl0 N hN) T p
        (extZeroCylOpenL (upperHalfSpaceOpen N hN) T p f)‖ =
        ‖extZeroCylOpenL (upperHalfSpaceOpen N hN) T p f‖ := by
      rw [Lp.norm_def, Lp.norm_def,
        eLpNorm_congr_ae (coeFn_compIsoCylL (lsuRefl0 N hN) T p _)]
      exact congrArg ENNReal.toReal
        (eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable _)
          (measurePreserving_reflect0_prod hN T))
    exact hiso.le.trans h1
  calc ‖evenExtCylL hN T p f‖
      ≤ ‖extZeroCylOpenL (upperHalfSpaceOpen N hN) T p f‖ +
          ‖compIsoCylL (lsuRefl0 N hN) T p (extZeroCylOpenL (upperHalfSpaceOpen N hN) T p f)‖ :=
        norm_add_le _ _
    _ ≤ ‖f‖ + ‖f‖ := add_le_add h1 h2
    _ = 2 * ‖f‖ := (two_mul _).symm

private lemma compIsoCylL_reflect0_involutive {N : ℕ} (hN : 1 ≤ N) (T : ℝ)
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (g : Lp ℝ p (parabolicCylinderMeasure (Set.univ : Set (Euc N)) T)) :
    compIsoCylL (lsuRefl0 N hN) T p (compIsoCylL (lsuRefl0 N hN) T p g) = g := by
  refine Lp.ext ?_
  filter_upwards [coeFn_compIsoCylL (lsuRefl0 N hN) T p _,
    (measurePreserving_reflect0_prod hN T).quasiMeasurePreserving.ae_eq_comp
      (coeFn_compIsoCylL (lsuRefl0 N hN) T p g)] with z h1 h2
  simp only [Function.comp_apply] at h2
  rw [h1, h2]
  simp only [reflect0_involutive]

/-- `evenExtCylL` is reflection-invariant: `R* (evenExtCylL f) = evenExtCylL f`. -/
theorem compIsoCylL_evenExtCylL {N : ℕ} (hN : 1 ≤ N) (T : ℝ) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : Lp ℝ p (parabolicCylinderMeasure
      (upperHalfSpaceOpen N hN : Set (EuclideanSpace ℝ (Fin N))) T)) :
    compIsoCylL (lsuRefl0 N hN) T p (evenExtCylL hN T p f) = evenExtCylL hN T p f := by
  have hdef : evenExtCylL hN T p f =
      extZeroCylOpenL (upperHalfSpaceOpen N hN) T p f +
        compIsoCylL (lsuRefl0 N hN) T p (extZeroCylOpenL (upperHalfSpaceOpen N hN) T p f) := rfl
  rw [hdef, map_add, compIsoCylL_reflect0_involutive hN T, add_comm]

/-- Restricting `evenExtCylL f` back to the upper half-space recovers `f`. -/
@[simp]
theorem restrictCylOpenL_evenExtCylL {N : ℕ} (hN : 1 ≤ N) (T : ℝ) {p : ℝ≥0∞}
    [Fact (1 ≤ p)]
    (f : Lp ℝ p (parabolicCylinderMeasure
      (upperHalfSpaceOpen N hN : Set (EuclideanSpace ℝ (Fin N))) T)) :
    restrictCylOpenL (upperHalfSpaceOpen N hN) T p (evenExtCylL hN T p f) = f := by
  refine Lp.ext ?_
  have hmp := measurePreserving_reflect0_prod hN T
  have hle : parabolicCylinderMeasure (upperHalfSpaceOpen N hN : Set (Euc N)) T ≤
      parabolicCylinderMeasure (Set.univ : Set (Euc N)) T := by
    rw [parabolicCylinderMeasure_eq_restrict]
    exact Measure.restrict_le_self
  have hae_add := ae_mono hle (Lp.coeFn_add (extZeroCylOpenL (upperHalfSpaceOpen N hN) T p f)
    (compIsoCylL (lsuRefl0 N hN) T p (extZeroCylOpenL (upperHalfSpaceOpen N hN) T p f)))
  have hae_e0 := ae_mono hle (coeFn_extZeroCylOpenL (upperHalfSpaceOpen N hN) T p f)
  have hae_r0 := ae_mono hle ((coeFn_compIsoCylL (lsuRefl0 N hN) T p _).trans
    (hmp.quasiMeasurePreserving.ae_eq_comp
      (coeFn_extZeroCylOpenL (upperHalfSpaceOpen N hN) T p f)))
  have hmemH : ∀ᵐ z ∂parabolicCylinderMeasure (upperHalfSpaceOpen N hN : Set (Euc N)) T,
      z ∈ (upperHalfSpaceOpen N hN : Set (Euc N)) ×ˢ (Set.univ : Set ℝ) := by
    rw [parabolicCylinderMeasure_eq_restrict]
    exact ae_restrict_mem ((upperHalfSpaceOpen N hN).isOpen.measurableSet.prod MeasurableSet.univ)
  filter_upwards [coeFn_restrictCylOpenL (upperHalfSpaceOpen N hN) T p _, hae_add, hae_e0,
    hae_r0, hmemH] with z hres hadd he0 hr0 hmem
  have hdef : evenExtCylL hN T p f =
      extZeroCylOpenL (upperHalfSpaceOpen N hN) T p f +
        compIsoCylL (lsuRefl0 N hN) T p (extZeroCylOpenL (upperHalfSpaceOpen N hN) T p f) := rfl
  simp only [Function.comp_apply] at hr0
  rw [hres, hdef, hadd, Pi.add_apply, he0, hr0, Set.indicator_of_mem hmem]
  have hnot : (lsuRefl0 N hN z.1, z.2) ∉
      (upperHalfSpaceOpen N hN : Set (Euc N)) ×ˢ (Set.univ : Set ℝ) := by
    simp only [Set.mem_prod, SetLike.mem_coe, mem_upperHalfSpaceOpen, reflect0_apply_zero,
      Set.mem_univ, and_true, not_lt]
    have hz : 0 < z.1 ⟨0, hN⟩ := hmem.1
    linarith
  rw [Set.indicator_of_notMem hnot, add_zero]

end OpenOperators

/-! ### Section 3: Half-Space Anisotropic Neumann Resolvent Operators -/

section HalfSpaceOperators

/-- Half-space anisotropic parabolic resolvent on `L^p(H × (0, T))`. -/
def halfSpaceResolventCyl {N : ℕ} (hN : 1 ≤ N)
    (e : EuclideanSpace ℝ (Fin N) ≃L[ℝ] EuclideanSpace ℝ (Fin N))
    (T lam : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hpt : p ≠ ⊤) :
    Lp ℝ p (parabolicCylinderMeasure
        (upperHalfSpaceOpen N hN : Set (EuclideanSpace ℝ (Fin N))) T) →L[ℝ]
      Lp ℝ p (parabolicCylinderMeasure
        (upperHalfSpaceOpen N hN : Set (EuclideanSpace ℝ (Fin N))) T) :=
  (restrictCylOpenL (upperHalfSpaceOpen N hN) T p).comp
    ((conjResolventCyl e T lam p hpt).comp (evenExtCylL hN T p))

@[simp]
theorem halfSpaceResolventCyl_apply {N : ℕ} (hN : 1 ≤ N)
    (e : EuclideanSpace ℝ (Fin N) ≃L[ℝ] EuclideanSpace ℝ (Fin N))
    (T lam : ℝ) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤)
    (f : Lp ℝ p (parabolicCylinderMeasure
      (upperHalfSpaceOpen N hN : Set (EuclideanSpace ℝ (Fin N))) T)) :
    halfSpaceResolventCyl hN e T lam p hpt f =
      restrictCylOpenL (upperHalfSpaceOpen N hN) T p
        (conjResolventCyl e T lam p hpt (evenExtCylL hN T p f)) := by
  rw [halfSpaceResolventCyl]
  rfl

/-- Half-space anisotropic parabolic resolvent time derivative `∂_t u` on `L^p(H × (0, T))`. -/
def halfSpaceResolventDt {N : ℕ} (hN : 1 ≤ N)
    (e : EuclideanSpace ℝ (Fin N) ≃L[ℝ] EuclideanSpace ℝ (Fin N))
    (T lam : ℝ) (hlam : 0 < lam) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hpt : p ≠ ⊤) :
    Lp ℝ p (parabolicCylinderMeasure
        (upperHalfSpaceOpen N hN : Set (EuclideanSpace ℝ (Fin N))) T) →L[ℝ]
      Lp ℝ p (parabolicCylinderMeasure
        (upperHalfSpaceOpen N hN : Set (EuclideanSpace ℝ (Fin N))) T) :=
  (restrictCylOpenL (upperHalfSpaceOpen N hN) T p).comp
    ((conjResolventDt e T lam hlam p hpt).comp (evenExtCylL hN T p))

@[simp]
theorem halfSpaceResolventDt_apply {N : ℕ} (hN : 1 ≤ N)
    (e : EuclideanSpace ℝ (Fin N) ≃L[ℝ] EuclideanSpace ℝ (Fin N))
    (T lam : ℝ) (hlam : 0 < lam) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤)
    (f : Lp ℝ p (parabolicCylinderMeasure
      (upperHalfSpaceOpen N hN : Set (EuclideanSpace ℝ (Fin N))) T)) :
    halfSpaceResolventDt hN e T lam hlam p hpt f =
      restrictCylOpenL (upperHalfSpaceOpen N hN) T p
        (conjResolventDt e T lam hlam p hpt (evenExtCylL hN T p f)) := by
  rw [halfSpaceResolventDt]
  rfl

/-- Half-space anisotropic parabolic resolvent Bochner `W^{1,p}(0, T; L^p(H))` operator. -/
def halfSpaceResolventTm {N : ℕ} (hN : 1 ≤ N)
    (e : EuclideanSpace ℝ (Fin N) ≃L[ℝ] EuclideanSpace ℝ (Fin N))
    (T lam : ℝ) (hlam : 0 < lam) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hpt : p ≠ ⊤) :
    Lp ℝ p (parabolicCylinderMeasure
        (upperHalfSpaceOpen N hN : Set (EuclideanSpace ℝ (Fin N))) T) →L[ℝ]
      BochnerW1p T p
        (Lp ℝ p (volume.restrict (upperHalfSpaceOpen N hN : Set (EuclideanSpace ℝ (Fin N))))) :=
  (bochnerW1pMapL T p (restrictSpaceL (upperHalfSpaceOpen N hN) p)).comp
    ((conjResolventTm e T lam hlam p hpt).comp (evenExtCylL hN T p))

private lemma hs_clm_comp_comp_apply {X Y Z W : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : Z →L[ℝ] W) (M : Y →L[ℝ] Z) (N : X →L[ℝ] Y) (x : X) :
    (L.comp (M.comp N)) x = L (M (N x)) := rfl

theorem halfSpaceResolventTm_apply {N : ℕ} (hN : 1 ≤ N)
    (e : EuclideanSpace ℝ (Fin N) ≃L[ℝ] EuclideanSpace ℝ (Fin N))
    (T lam : ℝ) (hlam : 0 < lam) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤)
    (f : Lp ℝ p (parabolicCylinderMeasure
      (upperHalfSpaceOpen N hN : Set (EuclideanSpace ℝ (Fin N))) T)) :
    halfSpaceResolventTm hN e T lam hlam p hpt f =
      bochnerW1pMapL T p (restrictSpaceL (upperHalfSpaceOpen N hN) p)
        (conjResolventTm e T lam hlam p hpt (evenExtCylL hN T p f)) :=
  hs_clm_comp_comp_apply (bochnerW1pMapL T p (restrictSpaceL (upperHalfSpaceOpen N hN) p))
    (conjResolventTm e T lam hlam p hpt) (evenExtCylL hN T p) f

/-- Half-space anisotropic parabolic resolvent spatial `L^p(0, T; W^{2,p}(H))` operator. -/
def halfSpaceResolventSp {N : ℕ} (hN : 1 ≤ N)
    (e : EuclideanSpace ℝ (Fin N) ≃L[ℝ] EuclideanSpace ℝ (Fin N))
    (T lam : ℝ) (hlam : 0 < lam) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hpt : p ≠ ⊤) :
    Lp ℝ p (parabolicCylinderMeasure
        (upperHalfSpaceOpen N hN : Set (EuclideanSpace ℝ (Fin N))) T) →L[ℝ]
      Lp (TauCeti.Wkp volume (upperHalfSpaceOpen N hN) p 2) p
        (volume.restrict (Ioo (0 : ℝ) T)) :=
  ((TauCeti.Wkp.restrictL (le_top : upperHalfSpaceOpen N hN ≤ ⊤) 2).compLpL p
      (volume.restrict (Ioo (0 : ℝ) T))).comp
    ((conjResolventSp e T lam hlam p hpt).comp (evenExtCylL hN T p))

theorem halfSpaceResolventSp_ae {N : ℕ} (hN : 1 ≤ N)
    (e : EuclideanSpace ℝ (Fin N) ≃L[ℝ] EuclideanSpace ℝ (Fin N))
    (T lam : ℝ) (hlam : 0 < lam) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤)
    (f : Lp ℝ p (parabolicCylinderMeasure
      (upperHalfSpaceOpen N hN : Set (EuclideanSpace ℝ (Fin N))) T)) :
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      halfSpaceResolventSp hN e T lam hlam p hpt f t =
        TauCeti.Wkp.restrictL (le_top : upperHalfSpaceOpen N hN ≤ ⊤) 2
          (conjResolventSp e T lam hlam p hpt (evenExtCylL hN T p f) t) := by
  have heq := hs_clm_comp_comp_apply
    ((TauCeti.Wkp.restrictL (le_top : upperHalfSpaceOpen N hN ≤ ⊤) 2).compLpL p
      (volume.restrict (Ioo (0 : ℝ) T)))
    (conjResolventSp e T lam hlam p hpt) (evenExtCylL hN T p) f
  have hcoe := (TauCeti.Wkp.restrictL (le_top : upperHalfSpaceOpen N hN ≤ ⊤) 2).coeFn_compLpL
    (conjResolventSp e T lam hlam p hpt (evenExtCylL hN T p f))
  exact (EventuallyEq.of_eq (congrArg (fun g : Lp _ p _ => (g : ℝ → _)) heq)).trans hcoe

/-- Sharp `λ⁻¹` cylinder bound on the half-space (uniform in `e, T, λ`). -/
theorem norm_halfSpaceResolventCyl_le {N : ℕ} (hN : 1 ≤ N)
    (e : EuclideanSpace ℝ (Fin N) ≃L[ℝ] EuclideanSpace ℝ (Fin N))
    {T lam : ℝ} (hlam : 0 < lam) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤)
    (f : Lp ℝ p (parabolicCylinderMeasure
      (upperHalfSpaceOpen N hN : Set (EuclideanSpace ℝ (Fin N))) T)) :
    ‖halfSpaceResolventCyl hN e T lam p hpt f‖ ≤ 2 * lam⁻¹ * ‖f‖ := by
  rw [halfSpaceResolventCyl_apply]
  have h1 := (restrictCylOpenL (upperHalfSpaceOpen N hN) T p).le_of_opNorm_le
    (norm_restrictCylOpenL_le _ T p) (conjResolventCyl e T lam p hpt (evenExtCylL hN T p f))
  rw [one_mul] at h1
  calc ‖restrictCylOpenL (upperHalfSpaceOpen N hN) T p
          (conjResolventCyl e T lam p hpt (evenExtCylL hN T p f))‖
      ≤ lam⁻¹ * ‖evenExtCylL hN T p f‖ := h1.trans (norm_conjResolventCyl_le e hlam hpt _)
    _ ≤ lam⁻¹ * (2 * ‖f‖) :=
        mul_le_mul_of_nonneg_left (norm_evenExtCylL_le hN T p f) (inv_nonneg.2 hlam.le)
    _ = 2 * lam⁻¹ * ‖f‖ := by ring

/-- Uniform-in-`(e, T, λ)` maximal `L^p` time-derivative bound on the half-space. -/
theorem exists_norm_halfSpaceResolventDt_le (N : ℕ) (hN : 1 ≤ N) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp1 : 1 < p) (hpt : p < ⊤) :
    ∃ C : ℝ, 0 < C ∧ ∀ (e : EuclideanSpace ℝ (Fin N) ≃L[ℝ] EuclideanSpace ℝ (Fin N))
      {T lam : ℝ} (hlam : 0 < lam)
      (f : Lp ℝ p (parabolicCylinderMeasure
        (upperHalfSpaceOpen N hN : Set (EuclideanSpace ℝ (Fin N))) T)),
      ‖halfSpaceResolventDt hN e T lam hlam p hpt.ne f‖ ≤ C * ‖f‖ := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_conjResolventDt_le N hp1 hpt
  refine ⟨2 * C, by positivity, fun e {T lam} hlam f => ?_⟩
  rw [halfSpaceResolventDt_apply]
  have h1 := (restrictCylOpenL (upperHalfSpaceOpen N hN) T p).le_of_opNorm_le
    (norm_restrictCylOpenL_le _ T p) (conjResolventDt e T lam hlam p hpt.ne (evenExtCylL hN T p f))
  rw [one_mul] at h1
  calc ‖restrictCylOpenL (upperHalfSpaceOpen N hN) T p
          (conjResolventDt e T lam hlam p hpt.ne (evenExtCylL hN T p f))‖
      ≤ C * ‖evenExtCylL hN T p f‖ := h1.trans (hC e hlam _)
    _ ≤ C * (2 * ‖f‖) := mul_le_mul_of_nonneg_left (norm_evenExtCylL_le hN T p f) hC0.le
    _ = 2 * C * ‖f‖ := by ring

private lemma norm_grad_restrictL_le {N : ℕ} (U : Opens (Euc N)) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : TauCeti.Wkp volume (⊤ : Opens (Euc N)) p 2) :
    ‖wkp2GradL U p (TauCeti.Wkp.restrictL (le_top : U ≤ ⊤) 2 u)‖ ≤
      ‖wkp2GradL (⊤ : Opens (Euc N)) p u‖ := by
  rw [wkp2GradL_apply, wkp2GradL_apply, Lp.norm_def, Lp.norm_def]
  refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) ?_
  have h1 : TauCeti.Wkp.firstOrder 1 (TauCeti.Wkp.restrictL (le_top : U ≤ ⊤) 2 u) =
      TauCeti.W1p.restrictL (le_top : U ≤ ⊤) (TauCeti.Wkp.firstOrder 1 u) := by
    refine TauCeti.W1p.ext_value (Lp.ext ?_)
    have hv1 : (TauCeti.W1p.value (TauCeti.Wkp.firstOrder 1
        (TauCeti.Wkp.restrictL (le_top : U ≤ ⊤) 2 u)) : Euc N → ℝ) =
        (TauCeti.Wkp.value 2 (TauCeti.Wkp.restrictL (le_top : U ≤ ⊤) 2 u) : Euc N → ℝ) :=
      congrArg (fun g : Lp ℝ p _ => (g : Euc N → ℝ)) (TauCeti.Wkp.value_firstOrder 1 _)
    have hv2 : (TauCeti.W1p.value (TauCeti.Wkp.firstOrder 1 u) : Euc N → ℝ) =
        (TauCeti.Wkp.value 2 u : Euc N → ℝ) :=
      congrArg (fun g : Lp ℝ p _ => (g : Euc N → ℝ)) (TauCeti.Wkp.value_firstOrder 1 u)
    rw [hv1]
    have hres := TauCeti.W1p.value_restrictL_ae (le_top : U ≤ ⊤) (TauCeti.Wkp.firstOrder 1 u)
    rw [hv2] at hres
    exact (TauCeti.Wkp.value_restrictL_ae (le_top : U ≤ ⊤) 2 u).trans hres.symm
  rw [h1]
  calc eLpNorm (TauCeti.W1p.gradient (TauCeti.W1p.restrictL (le_top : U ≤ ⊤)
          (TauCeti.Wkp.firstOrder 1 u))) p (volume.restrict (U : Set (Euc N)))
      = eLpNorm (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u)) p
          (volume.restrict (U : Set (Euc N))) :=
        eLpNorm_congr_ae (TauCeti.W1p.gradient_restrictL_ae (le_top : U ≤ ⊤) _)
    _ ≤ eLpNorm (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u)) p
          (volume.restrict ((⊤ : Opens (Euc N)) : Set (Euc N))) :=
        eLpNorm_mono_measure _ (Measure.restrict_mono (Set.subset_univ _) le_rfl)

private lemma norm_hess_restrictL_le {N : ℕ} (U : Opens (Euc N)) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : TauCeti.Wkp volume (⊤ : Opens (Euc N)) p 2) :
    ‖wkp2HessL U p (TauCeti.Wkp.restrictL (le_top : U ≤ ⊤) 2 u)‖ ≤
      ‖wkp2HessL (⊤ : Opens (Euc N)) p u‖ := by
  rw [wkp2HessL_apply, wkp2HessL_apply, Lp.norm_def, Lp.norm_def]
  refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) ?_
  calc eLpNorm (TauCeti.Wkp.iteratedGradient 1 (TauCeti.Wkp.restrictL (le_top : U ≤ ⊤) 2 u)) p
          (volume.restrict (U : Set (Euc N)))
      = eLpNorm (TauCeti.Wkp.iteratedGradient 1 u) p (volume.restrict (U : Set (Euc N))) :=
        eLpNorm_congr_ae (TauCeti.Wkp.iteratedGradient_restrictL_ae (le_top : U ≤ ⊤) 1 u)
    _ ≤ eLpNorm (TauCeti.Wkp.iteratedGradient 1 u) p
          (volume.restrict ((⊤ : Opens (Euc N)) : Set (Euc N))) :=
        eLpNorm_mono_measure _ (Measure.restrict_mono (Set.subset_univ _) le_rfl)

private lemma hs_norm_compLpL_comp_le {α X Y Z W : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L₁ : Y →L[ℝ] W) (R : X →L[ℝ] Y) (L₂ : X →L[ℝ] Z)
    (h : ∀ x, ‖L₁ (R x)‖ ≤ ‖L₂ x‖) {u : Lp X p μ} {v : Lp Y p μ}
    (hv : v = R.compLpL p μ u) :
    ‖L₁.compLpL p μ v‖ ≤ ‖L₂.compLpL p μ u‖ := by
  subst hv
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [L₁.coeFn_compLpL (R.compLpL p μ u), R.coeFn_compLpL u,
    L₂.coeFn_compLpL u] with t h1 h2 h3
  rw [h1, h2, h3]
  exact h (u t)

/-- Sharp uniform-in-`(e, T, λ)` spatial gradient bound on the half-space:
`‖∇ u‖_p ≤ C ‖e⁻¹‖ λ^{-1/2} ‖f‖_p`. -/
theorem exists_norm_grad_halfSpaceResolventSp_le (N : ℕ) (hN : 1 ≤ N) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp1 : 1 < p) (hpt : p < ⊤) :
    ∃ C : ℝ, 0 < C ∧ ∀ (e : EuclideanSpace ℝ (Fin N) ≃L[ℝ] EuclideanSpace ℝ (Fin N))
      {T lam : ℝ} (hlam : 0 < lam)
      (f : Lp ℝ p (parabolicCylinderMeasure
        (upperHalfSpaceOpen N hN : Set (EuclideanSpace ℝ (Fin N))) T)),
      ‖(wkp2GradL (upperHalfSpaceOpen N hN) p).compLpL p (volume.restrict (Ioo (0 : ℝ) T))
          (halfSpaceResolventSp hN e T lam hlam p hpt.ne f)‖ ≤
        C * ‖(e.symm : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))‖ *
          lam ^ (-1 / 2 : ℝ) * ‖f‖ := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_grad_conjResolventSp_le N hp1 hpt
  refine ⟨2 * C, by positivity, fun e {T lam} hlam f => ?_⟩
  have hres := hs_norm_compLpL_comp_le (wkp2GradL (upperHalfSpaceOpen N hN) p)
    (TauCeti.Wkp.restrictL (le_top : upperHalfSpaceOpen N hN ≤ ⊤) 2)
    (wkp2GradL (⊤ : Opens (Euc N)) p)
    (norm_grad_restrictL_le (upperHalfSpaceOpen N hN))
    (hs_clm_comp_comp_apply
      ((TauCeti.Wkp.restrictL (le_top : upperHalfSpaceOpen N hN ≤ ⊤) 2).compLpL p
        (volume.restrict (Ioo (0 : ℝ) T)))
      (conjResolventSp e T lam hlam p hpt.ne) (evenExtCylL hN T p) f)
  have hpow : 0 ≤ C * ‖(e.symm : Euc N →L[ℝ] Euc N)‖ * lam ^ (-1 / 2 : ℝ) :=
    mul_nonneg (mul_nonneg hC0.le (norm_nonneg _)) (Real.rpow_nonneg hlam.le _)
  exact (hres.trans (hC e hlam (evenExtCylL hN T p f))).trans
    ((mul_le_mul_of_nonneg_left (norm_evenExtCylL_le hN T p f) hpow).trans_eq (by ring))

/-- Sharp uniform-in-`(e, T, λ)` spatial Hessian bound on the half-space:
`‖D² u‖_p ≤ C ‖e⁻¹‖² ‖f‖_p`. -/
theorem exists_norm_hess_halfSpaceResolventSp_le (N : ℕ) (hN : 1 ≤ N) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp1 : 1 < p) (hpt : p < ⊤) :
    ∃ C : ℝ, 0 < C ∧ ∀ (e : EuclideanSpace ℝ (Fin N) ≃L[ℝ] EuclideanSpace ℝ (Fin N))
      {T lam : ℝ} (hlam : 0 < lam)
      (f : Lp ℝ p (parabolicCylinderMeasure
        (upperHalfSpaceOpen N hN : Set (EuclideanSpace ℝ (Fin N))) T)),
      ‖(wkp2HessL (upperHalfSpaceOpen N hN) p).compLpL p (volume.restrict (Ioo (0 : ℝ) T))
          (halfSpaceResolventSp hN e T lam hlam p hpt.ne f)‖ ≤
        C * ‖(e.symm : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))‖ ^ 2 *
          ‖f‖ := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_hess_conjResolventSp_le N hp1 hpt
  refine ⟨2 * C, by positivity, fun e {T lam} hlam f => ?_⟩
  have hres := hs_norm_compLpL_comp_le (wkp2HessL (upperHalfSpaceOpen N hN) p)
    (TauCeti.Wkp.restrictL (le_top : upperHalfSpaceOpen N hN ≤ ⊤) 2)
    (wkp2HessL (⊤ : Opens (Euc N)) p)
    (norm_hess_restrictL_le (upperHalfSpaceOpen N hN))
    (hs_clm_comp_comp_apply
      ((TauCeti.Wkp.restrictL (le_top : upperHalfSpaceOpen N hN ≤ ⊤) 2).compLpL p
        (volume.restrict (Ioo (0 : ℝ) T)))
      (conjResolventSp e T lam hlam p hpt.ne) (evenExtCylL hN T p) f)
  have hpow : 0 ≤ C * ‖(e.symm : Euc N →L[ℝ] Euc N)‖ ^ 2 :=
    mul_nonneg hC0.le (sq_nonneg _)
  exact (hres.trans (hC e hlam (evenExtCylL hN T p f))).trans
    ((mul_le_mul_of_nonneg_left (norm_evenExtCylL_le hN T p f) hpow).trans_eq (by ring))

/-- Zero initial trace of the half-space resolvent. -/
theorem bochnerW1pHasTraceZero_halfSpaceResolventTm {N : ℕ} (hN : 1 ≤ N)
    (e : EuclideanSpace ℝ (Fin N) ≃L[ℝ] EuclideanSpace ℝ (Fin N))
    {T lam : ℝ} (hT : 0 < T) (hlam : 0 < lam) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hpt : p < ⊤)
    (f : Lp ℝ p (parabolicCylinderMeasure
      (upperHalfSpaceOpen N hN : Set (EuclideanSpace ℝ (Fin N))) T)) :
    bochnerW1pHasTraceZero (halfSpaceResolventTm hN e T lam hlam p hpt.ne f) 0 := by
  simpa only [halfSpaceResolventTm_apply, map_zero] using
    bochnerW1pHasTraceZero_bochnerW1pMapL (restrictSpaceL (upperHalfSpaceOpen N hN) p)
      (bochnerW1pHasTraceZero_conjResolventTm e hT hlam hp1 hpt (evenExtCylL hN T p f))

private lemma hs_clm_map_pde_eq {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (S : X →L[ℝ] Y) {a b c d : X} {lam : ℝ}
    (h : a + lam • b - c = d) : S a + lam • S b - S c = S d := by
  rw [← map_smul, ← map_add, ← map_sub, h]

private lemma hs_eq_pde_of_eq {Y : Type*} [AddCommGroup Y] [Module ℝ Y] {lam : ℝ}
    {a a' b b' c c' d : Y} (ha : a = a') (hb : b = b') (hc : c = c')
    (h : a' + lam • b' - c' = d) : a + lam • b - c = d := by
  rw [ha, hb, hc]; exact h

private lemma hs_ae_eq_pde_slice {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ≥0∞} [NormedAddCommGroup E] [NormedSpace ℝ E] {lam : ℝ}
    {a b c d : Lp E p μ} (heq : a + lam • b - c = d) :
    ∀ᵐ t ∂μ, a t + lam • b t - c t = d t := by
  have hsub := Lp.coeFn_sub (a + lam • b) c
  rw [heq] at hsub
  filter_upwards [hsub, Lp.coeFn_add a (lam • b), Lp.coeFn_smul lam b] with t h1 h2 h3
  change d t = (a + lam • b) t - c t at h1
  change (a + lam • b) t = a t + (lam • b) t at h2
  change (lam • b) t = lam • b t at h3
  rw [h1, h2, h3]

private lemma hs_pde_combine {E : Type*} [AddCommGroup E] [Module ℝ E] {lam : ℝ}
    {a b c c' d d' : E} (h1 : c' = c) (h2 : a + lam • b - c' = d') (h3 : d' = d) :
    a + lam • b - c = d := by
  rw [← h1, h2, h3]

private lemma hs_compLpL_comp_eq_of_forall {α X Y Z W : Type*} [MeasurableSpace α]
    {μ : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L₁ : Y →L[ℝ] W) (R₁ : X →L[ℝ] Y) (L₂ : Z →L[ℝ] W) (R₂ : X →L[ℝ] Z)
    (h : ∀ x, L₁ (R₁ x) = L₂ (R₂ x)) (u : Lp X p μ) :
    L₁.compLpL p μ (R₁.compLpL p μ u) = L₂.compLpL p μ (R₂.compLpL p μ u) := by
  refine Lp.ext ?_
  filter_upwards [L₁.coeFn_compLpL (R₁.compLpL p μ u), R₁.coeFn_compLpL u,
    L₂.coeFn_compLpL (R₂.compLpL p μ u), R₂.coeFn_compLpL u] with t h1 h2 h3 h4
  rw [h1, h2, h3, h4, h]

private lemma wkpTraceOperatorL_restrictL {N : ℕ} (U : Opens (Euc N)) (A : Euc N →L[ℝ] Euc N)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : TauCeti.Wkp volume (⊤ : Opens (Euc N)) p 2) :
    wkpTraceOperatorL U A p (TauCeti.Wkp.restrictL (le_top : U ≤ ⊤) 2 u) =
      restrictSpaceL U p (wkpTraceOperatorUnivL A p u) := by
  refine Lp.ext ?_
  have hae_univ := ae_restrict_of_ae_restrict_of_subset (Set.subset_univ (U : Set (Euc N)))
    (coeFn_wkpTraceOperatorUnivL A u)
  filter_upwards [coeFn_wkpTraceOperatorL U A (TauCeti.Wkp.restrictL (le_top : U ≤ ⊤) 2 u),
    coeFn_restrictSpaceL U p (wkpTraceOperatorUnivL A p u), hae_univ,
    TauCeti.Wkp.iteratedGradient_restrictL_ae (le_top : U ≤ ⊤) 1 u] with x hx1 hx2 hx3 hx4
  rw [hx1, hx2, hx3, hx4, TauCeti.traceCLM_apply]

theorem value_halfSpaceResolventSp_ae {N : ℕ} (hN : 1 ≤ N)
    (e : EuclideanSpace ℝ (Fin N) ≃L[ℝ] EuclideanSpace ℝ (Fin N))
    {T lam : ℝ} (hlam : 0 < lam) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hpt : p < ⊤)
    (f : Lp ℝ p (parabolicCylinderMeasure
      (upperHalfSpaceOpen N hN : Set (EuclideanSpace ℝ (Fin N))) T)) :
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      (TauCeti.Wkp.value 2 (halfSpaceResolventSp hN e T lam hlam p hpt.ne f t) :
        EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[volume.restrict (upperHalfSpaceOpen N hN : Set (EuclideanSpace ℝ (Fin N)))]
        fun x => (halfSpaceResolventCyl hN e T lam p hpt.ne f : _ → ℝ) (x, t) := by
  have hval := valueL_compLpL_conjResolventSp e hlam hp1 hpt (evenExtCylL hN T p f)
  have hsp_ae := (wkp2ValL (⊤ : Opens (Euc N)) p).coeFn_compLpL
    (conjResolventSp e T lam hlam p hpt.ne (evenExtCylL hN T p f))
  rw [hval] at hsp_ae
  have hres_slice := slice_ae_of_ae_eq_parabolicCylinderMeasure
    (coeFn_restrictCylOpenL (upperHalfSpaceOpen N hN) T p
      (conjResolventCyl e T lam p hpt.ne (evenExtCylL hN T p f)))
  filter_upwards [halfSpaceResolventSp_ae hN e T lam hlam hpt.ne f,
    hsp_ae, coeFn_curryCylL hpt.ne (conjResolventCyl e T lam p hpt.ne (evenExtCylL hN T p f)),
    hres_slice] with t h1 h2 h3 h4
  rw [h1]
  rw [wkp2ValL_apply] at h2
  have hcur : (TauCeti.Wkp.value 2 (conjResolventSp e T lam hlam p hpt.ne
      (evenExtCylL hN T p f) t) : Euc N → ℝ)
    =ᵐ[volume.restrict (upperHalfSpaceOpen N hN : Set (Euc N))]
      fun x => (conjResolventCyl e T lam p hpt.ne (evenExtCylL hN T p f) : _ → ℝ) (x, t) :=
    ae_restrict_of_ae_restrict_of_subset (Set.subset_univ _) (by rw [← h2]; exact h3)
  exact (TauCeti.Wkp.value_restrictL_ae (le_top : upperHalfSpaceOpen N hN ≤ ⊤) 2 _).trans
    (hcur.trans h4.symm)

theorem bochnerW1pValue_halfSpaceResolventTm_ae {N : ℕ} (hN : 1 ≤ N)
    (e : EuclideanSpace ℝ (Fin N) ≃L[ℝ] EuclideanSpace ℝ (Fin N))
    {T lam : ℝ} (hlam : 0 < lam) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hpt : p < ⊤)
    (f : Lp ℝ p (parabolicCylinderMeasure
      (upperHalfSpaceOpen N hN : Set (EuclideanSpace ℝ (Fin N))) T)) :
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      ((bochnerW1pValue (halfSpaceResolventTm hN e T lam hlam p hpt.ne f) t :
        Lp ℝ p (volume.restrict (upperHalfSpaceOpen N hN : Set (EuclideanSpace ℝ (Fin N))))) :
        EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[volume.restrict (upperHalfSpaceOpen N hN : Set (EuclideanSpace ℝ (Fin N)))]
        fun x => (halfSpaceResolventCyl hN e T lam p hpt.ne f : _ → ℝ) (x, t) := by
  have hval : bochnerW1pValue (halfSpaceResolventTm hN e T lam hlam p hpt.ne f) =
      (restrictSpaceL (upperHalfSpaceOpen N hN) p).compLpL p (volume.restrict (Ioo (0 : ℝ) T))
        (curryCylL N T p (conjResolventCyl e T lam p hpt.ne (evenExtCylL hN T p f))) :=
    (congrArg bochnerW1pValue (halfSpaceResolventTm_apply hN e T lam hlam hpt.ne f)).trans
      ((bochnerW1pValue_bochnerW1pMapL (restrictSpaceL (upperHalfSpaceOpen N hN) p) _).trans
        (congrArg ((restrictSpaceL (upperHalfSpaceOpen N hN) p).compLpL p
            (volume.restrict (Ioo (0 : ℝ) T)))
          (bochnerW1pValue_conjResolventTm e hlam hp1 hpt (evenExtCylL hN T p f))))
  rw [hval]
  have hres_slice := slice_ae_of_ae_eq_parabolicCylinderMeasure
    (coeFn_restrictCylOpenL (upperHalfSpaceOpen N hN) T p
      (conjResolventCyl e T lam p hpt.ne (evenExtCylL hN T p f)))
  filter_upwards [(restrictSpaceL (upperHalfSpaceOpen N hN) p).coeFn_compLpL
      (curryCylL N T p (conjResolventCyl e T lam p hpt.ne (evenExtCylL hN T p f))),
    coeFn_curryCylL hpt.ne (conjResolventCyl e T lam p hpt.ne (evenExtCylL hN T p f)),
    hres_slice] with t h1 h2 h3
  rw [h1]
  have h2' : ((curryCylL N T p (conjResolventCyl e T lam p hpt.ne
      (evenExtCylL hN T p f)) t : Lp ℝ p _) : Euc N → ℝ)
    =ᵐ[volume.restrict (upperHalfSpaceOpen N hN : Set (Euc N))]
      fun x => (conjResolventCyl e T lam p hpt.ne (evenExtCylL hN T p f) : _ → ℝ) (x, t) :=
    ae_restrict_of_ae_restrict_of_subset (Set.subset_univ _) h2
  exact (coeFn_restrictSpaceL (upperHalfSpaceOpen N hN) p _).trans (h2'.trans h3.symm)

theorem bochnerW1pDeriv_halfSpaceResolventTm_ae {N : ℕ} (hN : 1 ≤ N)
    (e : EuclideanSpace ℝ (Fin N) ≃L[ℝ] EuclideanSpace ℝ (Fin N))
    {T lam : ℝ} (hlam : 0 < lam) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hpt : p < ⊤)
    (f : Lp ℝ p (parabolicCylinderMeasure
      (upperHalfSpaceOpen N hN : Set (EuclideanSpace ℝ (Fin N))) T)) :
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      ((bochnerW1pDeriv (halfSpaceResolventTm hN e T lam hlam p hpt.ne f) t :
        Lp ℝ p (volume.restrict (upperHalfSpaceOpen N hN : Set (EuclideanSpace ℝ (Fin N))))) :
        EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[volume.restrict (upperHalfSpaceOpen N hN : Set (EuclideanSpace ℝ (Fin N)))]
        fun x => (halfSpaceResolventDt hN e T lam hlam p hpt.ne f : _ → ℝ) (x, t) := by
  have hder : bochnerW1pDeriv (halfSpaceResolventTm hN e T lam hlam p hpt.ne f) =
      (restrictSpaceL (upperHalfSpaceOpen N hN) p).compLpL p (volume.restrict (Ioo (0 : ℝ) T))
        (curryCylL N T p (conjResolventDt e T lam hlam p hpt.ne (evenExtCylL hN T p f))) :=
    (congrArg bochnerW1pDeriv (halfSpaceResolventTm_apply hN e T lam hlam hpt.ne f)).trans
      ((bochnerW1pDeriv_bochnerW1pMapL (restrictSpaceL (upperHalfSpaceOpen N hN) p) _).trans
        (congrArg ((restrictSpaceL (upperHalfSpaceOpen N hN) p).compLpL p
            (volume.restrict (Ioo (0 : ℝ) T)))
          (bochnerW1pDeriv_conjResolventTm e hlam hp1 hpt (evenExtCylL hN T p f))))
  rw [hder]
  have hres_slice := slice_ae_of_ae_eq_parabolicCylinderMeasure
    (coeFn_restrictCylOpenL (upperHalfSpaceOpen N hN) T p
      (conjResolventDt e T lam hlam p hpt.ne (evenExtCylL hN T p f)))
  filter_upwards [(restrictSpaceL (upperHalfSpaceOpen N hN) p).coeFn_compLpL
      (curryCylL N T p (conjResolventDt e T lam hlam p hpt.ne (evenExtCylL hN T p f))),
    coeFn_curryCylL hpt.ne (conjResolventDt e T lam hlam p hpt.ne (evenExtCylL hN T p f)),
    hres_slice] with t h1 h2 h3
  rw [h1]
  have h2' : ((curryCylL N T p (conjResolventDt e T lam hlam p hpt.ne
      (evenExtCylL hN T p f)) t : Lp ℝ p _) : Euc N → ℝ)
    =ᵐ[volume.restrict (upperHalfSpaceOpen N hN : Set (Euc N))]
      fun x => (conjResolventDt e T lam hlam p hpt.ne (evenExtCylL hN T p f) : _ → ℝ) (x, t) :=
    ae_restrict_of_ae_restrict_of_subset (Set.subset_univ _) h2
  exact (coeFn_restrictSpaceL (upperHalfSpaceOpen N hN) p _).trans (h2'.trans h3.symm)

/-- Exact strong half-space parabolic PDE `∂_t U_tm + λ U_tm - tr((e ∘ e†) D² U_sp) = f`. -/
theorem halfSpaceResolvent_pde {N : ℕ} (hN : 1 ≤ N)
    (e : EuclideanSpace ℝ (Fin N) ≃L[ℝ] EuclideanSpace ℝ (Fin N))
    {T lam : ℝ} (hlam : 0 < lam) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hpt : p < ⊤)
    (f : Lp ℝ p (parabolicCylinderMeasure
      (upperHalfSpaceOpen N hN : Set (EuclideanSpace ℝ (Fin N))) T)) :
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      (((bochnerW1pDeriv (halfSpaceResolventTm hN e T lam hlam p hpt.ne f) t +
          lam • bochnerW1pValue (halfSpaceResolventTm hN e T lam hlam p hpt.ne f) t -
          wkpTraceOperatorL (upperHalfSpaceOpen N hN)
            ((e : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) ∘L
              (e : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)).adjoint) p
            (halfSpaceResolventSp hN e T lam hlam p hpt.ne f t)) :
        Lp ℝ p (volume.restrict (upperHalfSpaceOpen N hN : Set (EuclideanSpace ℝ (Fin N))))) :
        EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[volume.restrict (upperHalfSpaceOpen N hN : Set (EuclideanSpace ℝ (Fin N)))]
        fun x => (f : _ → ℝ) (x, t) := by
  let H := upperHalfSpaceOpen N hN
  let A : Euc N →L[ℝ] Euc N :=
    (e : Euc N →L[ℝ] Euc N) ∘L (e : Euc N →L[ℝ] Euc N).adjoint
  let S := (restrictSpaceL H p).compLpL p (volume.restrict (Ioo (0 : ℝ) T))
  have hpde := hs_clm_map_pde_eq S (conjResolvent_pde e hlam hp1 hpt (evenExtCylL hN T p f))
  have h1 : bochnerW1pDeriv (halfSpaceResolventTm hN e T lam hlam p hpt.ne f) =
      S (bochnerW1pDeriv (conjResolventTm e T lam hlam p hpt.ne (evenExtCylL hN T p f))) :=
    (congrArg bochnerW1pDeriv (halfSpaceResolventTm_apply hN e T lam hlam hpt.ne f)).trans
      (bochnerW1pDeriv_bochnerW1pMapL (restrictSpaceL H p) _)
  have h2 : bochnerW1pValue (halfSpaceResolventTm hN e T lam hlam p hpt.ne f) =
      S (bochnerW1pValue (conjResolventTm e T lam hlam p hpt.ne (evenExtCylL hN T p f))) :=
    (congrArg bochnerW1pValue (halfSpaceResolventTm_apply hN e T lam hlam hpt.ne f)).trans
      (bochnerW1pValue_bochnerW1pMapL (restrictSpaceL H p) _)
  have h3 : (wkpTraceOperatorL H A p).compLpL p (volume.restrict (Ioo (0 : ℝ) T))
        (halfSpaceResolventSp hN e T lam hlam p hpt.ne f) =
      S ((wkpTraceOperatorUnivL A p).compLpL p (volume.restrict (Ioo (0 : ℝ) T))
        (conjResolventSp e T lam hlam p hpt.ne (evenExtCylL hN T p f))) :=
    (congrArg ((wkpTraceOperatorL H A p).compLpL p (volume.restrict (Ioo (0 : ℝ) T)))
        (hs_clm_comp_comp_apply
          ((TauCeti.Wkp.restrictL (le_top : H ≤ ⊤) 2).compLpL p
            (volume.restrict (Ioo (0 : ℝ) T)))
          (conjResolventSp e T lam hlam p hpt.ne) (evenExtCylL hN T p) f)).trans
      (hs_compLpL_comp_eq_of_forall (wkpTraceOperatorL H A p)
        (TauCeti.Wkp.restrictL (le_top : H ≤ ⊤) 2) (restrictSpaceL H p)
        (wkpTraceOperatorUnivL A p) (wkpTraceOperatorL_restrictL H A)
        (conjResolventSp e T lam hlam p hpt.ne (evenExtCylL hN T p f)))
  have heq : bochnerW1pDeriv (halfSpaceResolventTm hN e T lam hlam p hpt.ne f) +
      lam • bochnerW1pValue (halfSpaceResolventTm hN e T lam hlam p hpt.ne f) -
      (wkpTraceOperatorL H A p).compLpL p (volume.restrict (Ioo (0 : ℝ) T))
        (halfSpaceResolventSp hN e T lam hlam p hpt.ne f) =
      S (curryCylL N T p (evenExtCylL hN T p f)) :=
    hs_eq_pde_of_eq h1 h2 h3 hpde
  have hf_cyl : (f : Euc N × ℝ → ℝ) =ᵐ[parabolicCylinderMeasure (H : Set (Euc N)) T]
      (evenExtCylL hN T p f : Euc N × ℝ → ℝ) := by
    have h0 := coeFn_restrictCylOpenL (upperHalfSpaceOpen N hN) T p (evenExtCylL hN T p f)
    rw [restrictCylOpenL_evenExtCylL] at h0
    exact h0
  have hf_slice := slice_ae_of_ae_eq_parabolicCylinderMeasure hf_cyl
  filter_upwards [hs_ae_eq_pde_slice heq,
    (wkpTraceOperatorL H A p).coeFn_compLpL (halfSpaceResolventSp hN e T lam hlam p hpt.ne f),
    (restrictSpaceL H p).coeFn_compLpL (curryCylL N T p (evenExtCylL hN T p f)),
    coeFn_curryCylL hpt.ne (evenExtCylL hN T p f), hf_slice] with
    t ht_pde ht_tr ht_S ht_cur ht_f
  have ht_eq := hs_pde_combine ht_tr ht_pde ht_S
  have ht_cur' : ((curryCylL N T p (evenExtCylL hN T p f) t : Lp ℝ p _) : Euc N → ℝ)
    =ᵐ[volume.restrict (H : Set (Euc N))]
      fun x => (evenExtCylL hN T p f : _ → ℝ) (x, t) :=
    ae_restrict_of_ae_restrict_of_subset (Set.subset_univ _) ht_cur
  exact (EventuallyEq.of_eq (congrArg (fun g : Lp ℝ p _ => (g : Euc N → ℝ)) ht_eq)).trans
    ((coeFn_restrictSpaceL H p _).trans (ht_cur'.trans ht_f.symm))

/-- When `e ∘ e†` commutes with `lsuRefl0`, the whole-space lift
`conjResolventSp e (evenExtCylL f)` is reflection-invariant a.e. in `t ∈ (0, T)`. -/
theorem compCLEWkp2L_reflect0_conjResolventSp_even {N : ℕ} (hN : 1 ≤ N)
    (e : EuclideanSpace ℝ (Fin N) ≃L[ℝ] EuclideanSpace ℝ (Fin N))
    (hcomm : (lsuRefl0 N hN).toLinearIsometry.toContinuousLinearMap ∘L
        ((e : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) ∘L
          (e : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)).adjoint) =
      ((e : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) ∘L
        (e : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)).adjoint) ∘L
        (lsuRefl0 N hN).toLinearIsometry.toContinuousLinearMap)
    {T lam : ℝ} (hlam : 0 < lam) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hpt : p < ⊤)
    (f : Lp ℝ p (parabolicCylinderMeasure
      (upperHalfSpaceOpen N hN : Set (EuclideanSpace ℝ (Fin N))) T)) :
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      compCLEWkp2L (lsuRefl0 N hN).toContinuousLinearEquiv p hpt.ne
        (conjResolventSp e T lam hlam p hpt.ne (evenExtCylL hN T p f) t) =
        conjResolventSp e T lam hlam p hpt.ne (evenExtCylL hN T p f) t := by
  have heven_cyl : compIsoCylL (lsuRefl0 N hN) T p
      (conjResolventCyl e T lam p hpt.ne (evenExtCylL hN T p f)) =
      conjResolventCyl e T lam p hpt.ne (evenExtCylL hN T p f) := by
    rw [← conjResolventCyl_compIsoCylL e (lsuRefl0 N hN) hcomm hlam hpt.ne,
      compIsoCylL_evenExtCylL hN T]
  have hcyl_slice : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      (fun x => (conjResolventCyl e T lam p hpt.ne (evenExtCylL hN T p f) : _ → ℝ)
        (lsuRefl0 N hN x, t))
      =ᵐ[volume.restrict (Set.univ : Set (Euc N))]
        fun x => (conjResolventCyl e T lam p hpt.ne (evenExtCylL hN T p f) : _ → ℝ) (x, t) := by
    have h1 := coeFn_compIsoCylL (lsuRefl0 N hN) T p
      (conjResolventCyl e T lam p hpt.ne (evenExtCylL hN T p f))
    rw [heven_cyl] at h1
    exact slice_ae_of_ae_eq_parabolicCylinderMeasure h1.symm
  have hsp_val := valueL_compLpL_conjResolventSp e hlam hp1 hpt (evenExtCylL hN T p f)
  have hsp_ae := (wkp2ValL (⊤ : Opens (Euc N)) p).coeFn_compLpL
    (conjResolventSp e T lam hlam p hpt.ne (evenExtCylL hN T p f))
  rw [hsp_val] at hsp_ae
  have hmp : MeasurePreserving (lsuRefl0 N hN : Euc N → Euc N)
      (volume.restrict (Set.univ : Set (Euc N))) (volume.restrict (Set.univ : Set (Euc N))) := by
    rw [Measure.restrict_univ]
    exact (lsuRefl0 N hN).measurePreserving
  filter_upwards [hsp_ae,
    coeFn_curryCylL hpt.ne (conjResolventCyl e T lam p hpt.ne (evenExtCylL hN T p f)),
    hcyl_slice] with t ht1 ht2 ht3
  rw [wkp2ValL_apply] at ht1
  have hval : (TauCeti.Wkp.value 2 (conjResolventSp e T lam hlam p hpt.ne
      (evenExtCylL hN T p f) t) : Euc N → ℝ)
    =ᵐ[volume.restrict (Set.univ : Set (Euc N))]
      fun x => (conjResolventCyl e T lam p hpt.ne (evenExtCylL hN T p f) : _ → ℝ) (x, t) := by
    rw [← ht1]; exact ht2
  refine TauCeti.Wkp.ext 2 (Lp.ext ?_)
  exact (value_compCLEWkp2L_ae (lsuRefl0 N hN).toContinuousLinearEquiv hpt.ne _).trans
    ((hmp.quasiMeasurePreserving.ae_eq_comp hval).trans (ht3.trans hval.symm))

end HalfSpaceOperators

end TauCeti.PDE
