module

public import PaperLib.Dynamics.Flow.BowenPotential.Witnesses
public import PaperLib.Dynamics.HyperbolicMarkovCoding.BowenCodingBridge
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.MFDeriv.Opens

-- `InducesRiemannianDistance` is unexposed in `TauCeti.Geometry.Manifold.Riemannian.Basic`;
-- expose its body privately to prove `puncturedPlaneMetric_inducesRiemannianDistance`.
import all TauCeti.Geometry.Manifold.Riemannian.Basic

/-!
# Flow Markov Coding Witnesses, Smooth Spiral Limit Cycle, and Sharpness Counterexamples

Base cases (under standard Lean axioms) and hypothesis-sharpness counterexamples for Bowen–Ruelle
hyperbolic flow
Markov codings and equilibrium states: (1) constant-roof Bowen coding of `unitCircleRotFlow` on
`UnitAddCircle` and swap refutation over `SwapRel`; (2) open Riemannian submanifold
`puncturedPlane` with restricted Euclidean metric `puncturedPlaneMetric`, $C^\infty$ unit-period
spiral flow `unitPeriodSpiralFlow`, and verifications of `IsCrFlow`, `IsHyperbolicFlowBasicSet`,
`IsAxiomAFlowBasicSet`, `IsBowenMarkovCoding`, and the variational principle; (3) sharpness
counterexamples for `trivialIdFlow` on `puncturedPlane`.

## Main declarations
- Unit-circle rotation coding: `Dynamics.unitCircleCodingProj`,
  `Dynamics.isBowenMarkovCoding_unitCircleRotFlow`,
  `Dynamics.not_isBowenMarkovCoding_swapUnitCircle`.
- Smooth planar spiral limit cycle: `Dynamics.puncturedPlaneOpen`, `Dynamics.puncturedPlane`,
  `Dynamics.puncturedPlaneMetric`, `Dynamics.puncturedPlaneMetric_inducesRiemannianDistance`,
  `Dynamics.unitCircleCycle`, `Dynamics.puncturedPlaneBasept`, `Dynamics.unitPeriodSpiralFlow`,
  `Dynamics.unitPeriodSpiralVecField`, `Dynamics.unitCircleCycleCodingProj`,
  `Dynamics.isCrFlow_unitPeriodSpiralFlow`,
  `Dynamics.isHyperbolicFlowBasicSet_unitPeriodSpiralFlow`,
  `Dynamics.isAxiomAFlowBasicSet_unitPeriodSpiralFlow`,
  `Dynamics.isBowenMarkovCoding_unitPeriodSpiralFlow`,
  `Dynamics.flowTopologicalPressure_eq_flowMeasureVarPressure_unitPeriodSpiralFlow`.
- Trivial-flow sharpness counterexamples:
  `Dynamics.not_isHyperbolicFlowBasicSet_trivialIdFlow_unitCircleCycle`,
  `Dynamics.not_isAxiomAFlowBasicSet_trivialIdFlow_unitCircleCycle`,
  `Dynamics.not_existsUnique_equilibrium_trivialIdFlow_unitCircleCycle`.
-/

public section

open Bundle Filter Manifold MeasureTheory Set TopologicalSpace
open PaperLib.Dynamics
open scoped ContDiff ENNReal Manifold NNReal RealInnerProductSpace TauCeti Topology

namespace Dynamics

/-! ### Base Case 1: Constant-Roof Bowen Coding on `UnitAddCircle` and Swap Refutation -/

/-- Coding projection `(w, s) ↦ (s : UnitAddCircle)` from the singleton suspension space onto
`UnitAddCircle`. -/
@[expose] noncomputable def unitCircleCodingProj :
    TwoSidedMarkovSpace (FullRel (Fin 1)) × ℝ → UnitAddCircle := fun p ↦ (p.2 : UnitAddCircle)

lemma unitCircleCodingProj_def : unitCircleCodingProj = fun p ↦ (p.2 : UnitAddCircle) := rfl

@[simp, grind =] lemma unitCircleCodingProj_apply (p : TwoSidedMarkovSpace (FullRel (Fin 1)) × ℝ) :
    unitCircleCodingProj p = (p.2 : UnitAddCircle) := rfl

private lemma eq_constTwoSidedFull_fin1 (u : TwoSidedMarkovSpace (FullRel (Fin 1))) :
    u = constTwoSidedFull (0 : Fin 1) := Subtype.ext (funext fun k ↦ Subsingleton.elim (u.1 k) 0)

private lemma eq_volume_of_mp_rotFlow {μ : Measure UnitAddCircle} [IsProbabilityMeasure μ]
    (hμ : ∀ t : ℝ, MeasurePreserving (unitCircleRotFlow t) μ μ) :
    μ = (volume : Measure UnitAddCircle) := by
  have : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩
  have : μ.IsAddLeftInvariant := ⟨fun a ↦ by
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective a; exact (hμ t).map_eq⟩
  have hsmul := Measure.isAddLeftInvariant_eq_smul μ (volume : Measure UnitAddCircle)
  have hu := congrArg (fun ν : Measure UnitAddCircle ↦ ν Set.univ) hsmul
  rw [measure_univ, smul_apply, measure_univ, ENNReal.smul_def, smul_eq_mul, mul_one] at hu
  simpa [ENNReal.coe_eq_one.mp hu.symm] using hsmul

/-- Constant-roof Bowen Markov suspension coding of `Dynamics.unitCircleRotFlow` on `UnitAddCircle`
over the singleton full shift `FullRel (Fin 1)`. -/
theorem isBowenMarkovCoding_unitCircleRotFlow :
    IsBowenMarkovCoding (fun t x ↦ unitCircleRotFlow t x) Set.univ (FullRel (Fin 1))
      (fun _ ↦ 1) 1 1 (1 / 2) 1 1 1 unitCircleCodingProj := by
  refine {
    isPrimitive := isPrimitive_transitionMatrix_fullRel
    nonempty := ⟨constTwoSidedFull 0⟩
    τMin_pos := zero_lt_one
    τMin_le_τMax := le_rfl
    roof_bounds := fun _ ↦ ⟨le_rfl, le_rfl⟩
    ρ₀_pos := by norm_num
    ρ₀_lt_one := by norm_num
    isTwoSidedHolder_roof := isTwoSidedHolder_const (by norm_num) 1
    continuous_flow := fun _ ↦ unitCircleRotFlow.continuous continuous_const continuous_id
    flow_zero := unitCircleRotFlow.map_zero'
    flow_add := unitCircleRotFlow.map_add'
    continuous_proj := (AddCircle.continuous_mk' 1).comp continuous_snd
    image_specialPhaseSpace := by
      ext y; obtain ⟨s, hs, rfl⟩ := AddCircle.eq_coe_Ico y
      exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨(constTwoSidedFull 0, s), by simpa using hs, rfl⟩⟩
    K_pos := Nat.one_pos
    fiber_encard_le := fun y _ ↦ by
      obtain ⟨s₀, hs₀, rfl⟩ := AddCircle.eq_coe_Ico y
      refine (Set.encard_le_encard (t := {(constTwoSidedFull 0, s₀)})
        fun ⟨u, s⟩ ⟨⟨hlo, hhi⟩, heq⟩ ↦
          mem_singleton_iff.mpr (Prod.ext (eq_constTwoSidedFull_fin1 u)
            ((AddCircle.coe_eq_coe_iff_of_mem_Ico (a := (0 : ℝ))
              (by simpa using And.intro hlo hhi) (by simpa using hs₀)).mp heq))).trans
        (by simp)
    semiconj_specialSemiflow := fun t _ p _ ↦ by
      simp only [unitCircleCodingProj_apply, specialSemiflow_snd]
      let m := lapCount (twoSidedMarkovShift (FullRel (Fin 1)))
        (fun _ ↦ (1 : ℝ)) p.1 (p.2 + t)
      rw [birkhoffSum_apply_of_comp_eq (φ := fun _ ↦ (1 : ℝ)) rfl m p.1, QuotientAddGroup.mk_sub,
        QuotientAddGroup.mk_add, QuotientAddGroup.mk_nsmul, AddCircle.coe_period (1 : ℝ),
        nsmul_zero, sub_zero, add_comm (p.2 : UnitAddCircle), unitCircleRotFlow_apply]
    proj_eq_flow := fun _ _ _ ↦ by simp [unitCircleRotFlow_apply]
    Cπ_pos := zero_lt_one
    dist_proj_zero_le := fun _ _ _ _ ↦ by simp
    Lf_pos := zero_lt_one
    dist_flow_le := fun _ _ _ _ _ _ ↦ by simp [unitCircleRotFlow_apply]
  }

/-- The non-primitive period-$2$ relation `Dynamics.SwapRel` cannot define a Bowen Markov coding of
`Dynamics.unitCircleRotFlow` on `UnitAddCircle`. -/
theorem not_isBowenMarkovCoding_swapUnitCircle :
    ¬ IsBowenMarkovCoding (fun t x ↦ unitCircleRotFlow t x) Set.univ SwapRel
      (fun _ ↦ 1) 1 1 (1 / 2) 1 1 1 (fun p ↦ (p.2 : UnitAddCircle)) :=
  fun h ↦ not_isPrimitive_transitionMatrix_swapRel h.isPrimitive

/-! ### Base Case 2: Punctured Plane, Induced Riemannian Distance, and Unit-Period Spiral Flow -/

private abbrev Plane2 : Type := EuclideanSpace ℝ (Fin 2)

/-- Open subset $\mathbb{R}^2 \setminus \{0\}$ of `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def puncturedPlaneOpen : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨{(0 : EuclideanSpace ℝ (Fin 2))}ᶜ, isClosed_singleton.isOpen_compl⟩

lemma puncturedPlaneOpen_def :
    puncturedPlaneOpen = ⟨{(0 : EuclideanSpace ℝ (Fin 2))}ᶜ, isClosed_singleton.isOpen_compl⟩ := rfl

@[simp, grind =] lemma mem_puncturedPlaneOpen_iff (z : EuclideanSpace ℝ (Fin 2)) :
    z ∈ puncturedPlaneOpen ↔ z ≠ 0 := Iff.rfl

/-- Smooth open submanifold $\mathbb{R}^2 \setminus \{0\}$ of `EuclideanSpace ℝ (Fin 2)`. -/
abbrev puncturedPlane : Type := puncturedPlaneOpen

/-- Restricted Euclidean smooth Riemannian metric on `Dynamics.puncturedPlane`. -/
@[expose] noncomputable def puncturedPlaneMetric :
    Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun y : puncturedPlane ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) y) :=
  Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle

lemma puncturedPlaneMetric_def :
    puncturedPlaneMetric = Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle := rfl

private noncomputable def tangentEquiv (x : puncturedPlane) :
    TangentSpace 𝓘(ℝ, Plane2) x ≃L[ℝ] Plane2 where
  toFun v := v; invFun v := v; map_add' _ _ := rfl; map_smul' _ _ := rfl
  continuous_toFun := continuous_id; continuous_invFun := continuous_id

private lemma riemannianNorm_puncturedPlaneMetric (x : puncturedPlane)
    (v : TangentSpace 𝓘(ℝ, Plane2) x) :
    riemannianNorm puncturedPlaneMetric x v = ‖tangentEquiv x v‖ := by
  have h := TauCeti.Manifold.norm_tangentSpace_open puncturedPlaneOpen x v
  rw [riemannianNorm_def, puncturedPlaneMetric_def,
    Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner,
    show RiemannianBundle.g.inner x v v = ⟪v, v⟫ from rfl, ← norm_eq_sqrt_real_inner, h,
    norm_tangentSpace_vectorSpace, TauCeti.Manifold.tangentSpaceOpenEquiv_apply]; rfl

private noncomputable def planarQuarterTurn : Plane2 →L[ℝ] Plane2 :=
  LinearMap.toContinuousLinearMap
    ⟨⟨fun z ↦ WithLp.toLp 2 ![-z 1, z 0], fun _ _ ↦ by ext i; fin_cases i <;> simp [add_comm]⟩,
      fun _ _ ↦ by ext i; fin_cases i <;> simp [mul_neg]⟩

private lemma planarQuarterTurn_zero (z : Plane2) : planarQuarterTurn z 0 = -z 1 := rfl

private lemma planarQuarterTurn_one (z : Plane2) : planarQuarterTurn z 1 = z 0 := rfl

private lemma planarQuarterTurn_sq (z : Plane2) : planarQuarterTurn (planarQuarterTurn z) = -z := by
  ext i; fin_cases i <;> simp [planarQuarterTurn_zero, planarQuarterTurn_one]

private lemma norm_planarQuarterTurn (z : Plane2) : ‖planarQuarterTurn z‖ = ‖z‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs,
      planarQuarterTurn_zero, planarQuarterTurn_one, neg_sq]; ring)

private lemma inner_self_planarQuarterTurn (z : Plane2) : ⟪z, planarQuarterTurn z⟫ = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp only [star_trivial, planarQuarterTurn_zero, planarQuarterTurn_one]; ring

/-- The restricted Euclidean Riemannian metric `Dynamics.puncturedPlaneMetric` induces the ambient
Euclidean distance on `Dynamics.puncturedPlane`. -/
theorem puncturedPlaneMetric_inducesRiemannianDistance :
    puncturedPlaneMetric.InducesRiemannianDistance := by
  refine ⟨fun x y ↦ le_antisymm ?_ ?_⟩
  · have h := puncturedPlaneOpen.riemannianEDist_le_riemannianEDist_subtype (I := 𝓘(ℝ, Plane2)) x y
    rwa [← IsRiemannianManifold.out (I := 𝓘(ℝ, Plane2)) (x : Plane2) (y : Plane2)] at h
  · rcases eq_or_ne x y with rfl | hxy
    · exact (Manifold.riemannianEDist_self (I := 𝓘(ℝ, Plane2)) (x := x)).trans_le zero_le
    let u : Plane2 := y.1 - x.1
    have hu : 0 < ‖u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hxy (Subtype.ext h.symm))
    let sgn : ℝ := if 0 ≤ ⟪x.1, planarQuarterTurn u⟫ then 1 else -1
    let v : Plane2 := (sgn * (‖u‖)⁻¹) • planarQuarterTurn u
    have hvn : ‖v‖ = 1 := by
      rw [norm_smul, norm_planarQuarterTurn, Real.norm_eq_abs, abs_mul,
        show |sgn| = 1 by by_cases h : 0 ≤ ⟪x.1, planarQuarterTurn u⟫ <;> simp [sgn, h],
        one_mul, abs_of_pos (inv_pos.mpr hu), inv_mul_cancel₀ hu.ne']
    have hvu : ⟪u, v⟫ = 0 := by rw [inner_smul_right, inner_self_planarQuarterTurn, mul_zero]
    have hvx : 0 ≤ ⟪x.1, v⟫ := by
      rw [inner_smul_right]; by_cases h : 0 ≤ ⟪x.1, planarQuarterTurn u⟫
      · simpa [sgn, h] using mul_nonneg (inv_nonneg.mpr hu.le) h
      · simp only [sgn, h, ↓reduceIte, neg_mul, one_mul]; nlinarith [inv_pos.mpr hu]
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    let δ : ℝ := (ε : ℝ) / Real.pi; have hδ : 0 < δ := div_pos (NNReal.coe_pos.mpr hε) Real.pi_pos
    let c : ℝ → Plane2 := fun t ↦ x.1 + t • u + (δ * Real.sin (Real.pi * t)) • v
    have hc_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, c t ≠ 0 := fun t ht ↦ by
      rcases ht.1.eq_or_lt with rfl | ht0; · simpa [c] using (mem_puncturedPlaneOpen_iff x.1).mp x.2
      rcases ht.2.eq_or_lt with rfl | ht1
      · simpa [c, u, Real.sin_pi] using (mem_puncturedPlaneOpen_iff y.1).mp y.2
      intro hc0
      have hi : ⟪c t, v⟫ = ⟪x.1, v⟫ + δ * Real.sin (Real.pi * t) := by
        simp [c, inner_add_left, inner_smul_left, hvu, hvn]
      rw [hc0, inner_zero_left] at hi; linarith [mul_pos hδ (Real.sin_pos_of_pos_of_lt_pi
        (mul_pos Real.pi_pos ht0) (by nlinarith [Real.pi_pos, ht1]))]
    classical
    let γ : ℝ → puncturedPlane := fun t ↦ if ht : t ∈ Set.Icc 0 1 then ⟨c t, hc_ne t ht⟩ else x
    have hval : Set.EqOn (Subtype.val ∘ γ) c (Set.Icc 0 1) := fun t ht ↦ by
      dsimp only [Function.comp_apply, γ]; split_ifs; rfl
    have hγ_sm : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Plane2) 1 γ (Set.Icc 0 1) :=
      (TauCeti.ContMDiffOn.subtypeVal_comp_iff puncturedPlaneOpen γ (Set.Icc 0 1)).mp
        ((contMDiffOn_iff_contDiffOn.mpr ((contDiff_const.add (contDiff_id.smul contDiff_const)).add
          ((contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))).smul
            contDiff_const)).contDiffOn).congr hval)
    have hdc : ∀ t : ℝ, HasDerivAt c (u + (δ * (Real.cos (Real.pi * t) * Real.pi)) • v) t :=
      fun t ↦ (show HasDerivAt (fun s : ℝ ↦ x.1 + s • u) u t by
        simpa using ((hasDerivAt_id t).smul_const u).const_add x.1).add
        ((((Real.hasDerivAt_sin (Real.pi * t)).comp t (((hasDerivAt_id t).const_mul
          Real.pi).congr_deriv (mul_one _))).const_mul δ).smul_const v)
    calc Manifold.riemannianEDist 𝓘(ℝ, Plane2) x y
        ≤ Manifold.pathELength 𝓘(ℝ, Plane2) γ 0 1 :=
          Manifold.riemannianEDist_le_pathELength hγ_sm (Subtype.ext (by simp [γ, c]))
            (Subtype.ext (by simp [γ, c, u, Real.sin_pi])) zero_le_one
      _ = ∫⁻ t in Set.Ioo (0 : ℝ) 1, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Plane2) c t (1 : ℝ)‖ₑ :=
          (TauCeti.Manifold.pathELength_subtypeVal_comp.trans
            (Manifold.pathELength_congr hval)).trans Manifold.pathELength_eq_lintegral_mfderiv_Ioo
      _ ≤ ∫⁻ _ in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (‖u‖ + δ * Real.pi) :=
          MeasureTheory.setLIntegral_mono' measurableSet_Ioo fun t _ ↦ by
            rw [eNorm_tangentSpace_vectorSpace, mfderiv_eq_fderiv, (hdc t).hasFDerivAt.fderiv]
            change ‖(1 : ℝ) • (u + (δ * (Real.cos (Real.pi * t) * Real.pi)) • v)‖ₑ ≤ _
            rw [one_smul, ← ofReal_norm]
            refine ENNReal.ofReal_le_ofReal ((norm_add_le _ _).trans (add_le_add_right ?_ _))
            rw [norm_smul, hvn, mul_one, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hδ,
              abs_of_pos Real.pi_pos]
            nlinarith [Real.abs_cos_le_one (Real.pi * t), mul_pos hδ Real.pi_pos]
      _ = edist x y + ε := by
          simp only [MeasureTheory.setLIntegral_const, Real.volume_Ioo, sub_zero,
            ENNReal.ofReal_one, mul_one]
          rw [ENNReal.ofReal_add (norm_nonneg _) (mul_nonneg hδ.le Real.pi_pos.le),
            show δ * Real.pi = (ε : ℝ) from div_mul_cancel₀ _ Real.pi_pos.ne',
            ENNReal.ofReal_coe_nnreal, Subtype.edist_eq, eDist_eq_eNorm_sub, norm_sub_rev,
            ofReal_norm]

/-- Unit-circle limit cycle `unitCircleCycle = {x ∈ puncturedPlane | ‖x‖ = 1}`. -/
@[expose] def unitCircleCycle : Set puncturedPlane := {x | ‖x.1‖ = 1}

lemma unitCircleCycle_def : unitCircleCycle = {x : puncturedPlane | ‖x.1‖ = 1} := rfl

@[simp, grind =] lemma mem_unitCircleCycle_iff {x : puncturedPlane} :
    x ∈ unitCircleCycle ↔ ‖x.1‖ = 1 := Iff.rfl

/-- Canonical basepoint `(1, 0)` on `Dynamics.unitCircleCycle` inside `Dynamics.puncturedPlane`. -/
@[expose] noncomputable def puncturedPlaneBasept : puncturedPlane :=
  ⟨WithLp.toLp 2 ![1, 0], fun h ↦ by have h0 := congrArg (fun v : Plane2 ↦ v 0) h; simp at h0⟩

lemma puncturedPlaneBasept_def :
    puncturedPlaneBasept = ⟨WithLp.toLp 2 ![1, 0], puncturedPlaneBasept.2⟩ := rfl

@[simp, grind =] lemma puncturedPlaneBasept_val_zero : puncturedPlaneBasept.1 0 = 1 := rfl

@[simp, grind =] lemma puncturedPlaneBasept_val_one : puncturedPlaneBasept.1 1 = 0 := rfl

private lemma basept_mem_cycle : puncturedPlaneBasept ∈ unitCircleCycle :=
  (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two])

private lemma unitCircleCycle_sq_coords {x : puncturedPlane} (hx : x ∈ unitCircleCycle) :
    x.1 0 ^ 2 + x.1 1 ^ 2 = 1 := by
  have h := congrArg (· ^ 2) (mem_unitCircleCycle_iff.mp hx)
  simpa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using h

private lemma isCompact_unitCircleCycle : IsCompact unitCircleCycle := by
  rw [show unitCircleCycle = Subtype.val ⁻¹' Metric.sphere (0 : Plane2) 1 by ext x; simp]
  exact (Topology.IsInducing.subtypeVal.isCompact_preimage_iff fun z hz ↦ by
    rw [Subtype.range_coe_subtype]; intro h0; simp [Set.mem_singleton_iff.mp h0] at hz).mpr
    (isCompact_sphere (0 : Plane2) 1)

/-! ### Unit-Period Planar Spiral Limit-Cycle Flow -/

private noncomputable def planarRotation (θ : ℝ) : Plane2 →L[ℝ] Plane2 :=
  Real.cos θ • ContinuousLinearMap.id ℝ Plane2 + Real.sin θ • planarQuarterTurn

private lemma planarRotation_apply (θ : ℝ) (z : Plane2) :
    planarRotation θ z = Real.cos θ • z + Real.sin θ • planarQuarterTurn z := rfl

private lemma planarRotation_apply_zero (θ : ℝ) (z : Plane2) :
    planarRotation θ z 0 = Real.cos θ * z 0 - Real.sin θ * z 1 := by
  simp [planarRotation_apply, planarQuarterTurn_zero, sub_eq_add_neg]

private lemma planarRotation_apply_one (θ : ℝ) (z : Plane2) :
    planarRotation θ z 1 = Real.sin θ * z 0 + Real.cos θ * z 1 := by
  simp [planarRotation_apply, planarQuarterTurn_one, add_comm]

private lemma planarRotation_add (θ₁ θ₂ : ℝ) (z : Plane2) :
    planarRotation (θ₁ + θ₂) z = planarRotation θ₁ (planarRotation θ₂ z) := by
  simp only [planarRotation_apply, map_add, map_smul, planarQuarterTurn_sq, Real.cos_add,
    Real.sin_add]; module

private lemma norm_planarRotation (θ : ℝ) (z : Plane2) : ‖planarRotation θ z‖ = ‖z‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs,
      planarRotation_apply_zero, planarRotation_apply_one]
    nlinarith [Real.cos_sq_add_sin_sq θ, sq_nonneg (z 0), sq_nonneg (z 1)])

private lemma hasDerivAt_planarRotation (z : Plane2) (θ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ planarRotation s z) (planarQuarterTurn (planarRotation θ z)) θ :=
  (((Real.hasDerivAt_cos θ).smul_const z).add
    ((Real.hasDerivAt_sin θ).smul_const (planarQuarterTurn z))).congr_deriv (by
      simp only [planarRotation_apply, map_add, map_smul, planarQuarterTurn_sq]; module)

private noncomputable def radialScale (s : ℝ) (z : Plane2) : ℝ :=
  Real.exp (((Real.exp (-s) - 1) / 2) * Real.log (‖z‖ ^ 2))

private noncomputable def spiralRaw (s : ℝ) (z : Plane2) : Plane2 :=
  radialScale s z • planarRotation s z

private lemma spiralRaw_zero (z : Plane2) : spiralRaw 0 z = z := by
  simp [spiralRaw, radialScale, planarRotation_apply]

private lemma norm_sq_spiralRaw (s : ℝ) {z : Plane2} (hz : z ≠ 0) :
    ‖spiralRaw s z‖ ^ 2 = Real.exp (Real.exp (-s) * Real.log (‖z‖ ^ 2)) := by
  rw [spiralRaw, norm_smul, norm_planarRotation, radialScale,
    Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, ← Real.exp_nat_mul]
  conv_lhs => arg 2; rw [← Real.exp_log (sq_pos_of_pos (norm_pos_iff.mpr hz))]
  rw [← Real.exp_add]; congr 1; push_cast; ring

private lemma spiralRaw_ne_zero (s : ℝ) {z : Plane2} (hz : z ≠ 0) : spiralRaw s z ≠ 0 := fun h0 ↦ by
  have h := norm_sq_spiralRaw s hz; rw [h0, norm_zero, zero_pow two_ne_zero] at h
  exact (Real.exp_pos _).ne h

private lemma spiralRaw_add (s₁ s₂ : ℝ) {z : Plane2} (hz : z ≠ 0) :
    spiralRaw (s₁ + s₂) z = spiralRaw s₁ (spiralRaw s₂ z) := by
  conv_lhs => rw [spiralRaw]
  conv_rhs => rw [spiralRaw]; arg 2; rw [spiralRaw]
  rw [map_smul, smul_smul, ← planarRotation_add]; congr 1
  rw [radialScale, radialScale, radialScale, norm_sq_spiralRaw s₂ hz, Real.log_exp, ← Real.exp_add]
  congr 1; rw [neg_add, Real.exp_add]; ring

private lemma contDiff_norm_sq_plane : ContDiff ℝ ∞ (fun z : Plane2 ↦ ‖z‖ ^ 2) := by
  rw [show (fun z : Plane2 ↦ ‖z‖ ^ 2) = fun z ↦ ⟪z, z⟫ from
    funext fun z ↦ (real_inner_self_eq_norm_sq z).symm]
  exact ContDiff.inner ℝ contDiff_id contDiff_id

private noncomputable def spiralVecFieldRaw (z : Plane2) : Plane2 :=
  (2 * Real.pi) • ((-(1 / 2 * Real.log (‖z‖ ^ 2))) • z + planarQuarterTurn z)

private lemma contMDiff_unitPeriodSpiralRaw : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Plane2)) 𝓘(ℝ, Plane2) ∞
    (fun p : ℝ × puncturedPlane ↦ spiralRaw (2 * Real.pi * p.1) p.2.1) :=
  (((((((Real.contDiff_exp.comp contDiff_fst.neg).sub contDiff_const).div_const 2).contDiffOn).mul
    ((contDiff_norm_sq_plane.comp contDiff_snd).contDiffOn.log
      fun (p : ℝ × Plane2) (hp : p ∈ Set.univ ×ˢ {(0 : Plane2)}ᶜ) ↦
        (sq_pos_of_pos (norm_pos_iff.mpr hp.2)).ne')).exp).smul
    (((Real.contDiff_cos.comp contDiff_fst).smul contDiff_snd).add
      ((Real.contDiff_sin.comp contDiff_fst).smul
        (planarQuarterTurn.contDiff.comp contDiff_snd))).contDiffOn).contMDiffOn.comp_contMDiff
    ((((contDiff_const.mul contDiff_id).contMDiff.comp contMDiff_fst).prodMk_space
      (contMDiff_subtype_val.comp contMDiff_snd))) fun p ↦ ⟨trivial, p.2.2⟩

private lemma contMDiff_spiralSlice (t : ℝ) : ContMDiff 𝓘(ℝ, Plane2) 𝓘(ℝ, Plane2) ∞
    (fun x : puncturedPlane ↦ (⟨spiralRaw (2 * Real.pi * t) x.1, spiralRaw_ne_zero _ x.2⟩ :
      puncturedPlane)) :=
  (TauCeti.ContMDiff.subtypeVal_comp_iff puncturedPlaneOpen _).mp
    (contMDiff_unitPeriodSpiralRaw.comp ((contMDiff_const (c := t)).prodMk contMDiff_id))

/-- Unit-period $C^\infty$ planar spiral limit-cycle flow
$\varphi^t(x) = \|x\|^{\exp(-2\pi t) - 1} R_{2\pi t}(x)$ on `Dynamics.puncturedPlane`,
exponentially contracting radial rays onto `Dynamics.unitCircleCycle` while rotating the limit
cycle with period $1$. -/
noncomputable def unitPeriodSpiralFlow (t : ℝ) :
    puncturedPlane ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ puncturedPlane where
  toFun x := ⟨spiralRaw (2 * Real.pi * t) x.1, spiralRaw_ne_zero _ x.2⟩
  invFun x := ⟨spiralRaw (2 * Real.pi * (-t)) x.1, spiralRaw_ne_zero _ x.2⟩
  left_inv x := Subtype.ext <| by
    dsimp only; rw [← spiralRaw_add _ _ x.2, ← mul_add, neg_add_cancel, mul_zero, spiralRaw_zero]
  right_inv x := Subtype.ext <| by
    dsimp only; rw [← spiralRaw_add _ _ x.2, ← mul_add, add_neg_cancel, mul_zero, spiralRaw_zero]
  contMDiff_toFun := contMDiff_spiralSlice t; contMDiff_invFun := contMDiff_spiralSlice (-t)

private lemma spiralFlow_val (t : ℝ) (x : puncturedPlane) :
    (unitPeriodSpiralFlow t x).1 = spiralRaw (2 * Real.pi * t) x.1 := rfl

private lemma spiralFlow_val_mem (t : ℝ) {x : puncturedPlane} (hx : x ∈ unitCircleCycle) :
    (unitPeriodSpiralFlow t x).1 = planarRotation (2 * Real.pi * t) x.1 := by
  simp [spiralFlow_val, spiralRaw, radialScale, mem_unitCircleCycle_iff.mp hx]

private lemma spiralFlow_mem_cycle (t : ℝ) {x : puncturedPlane} (hx : x ∈ unitCircleCycle) :
    unitPeriodSpiralFlow t x ∈ unitCircleCycle := by
  rw [mem_unitCircleCycle_iff, spiralFlow_val_mem t hx, norm_planarRotation,
    mem_unitCircleCycle_iff.mp hx]

private lemma spiralFlow_one_mem {x : puncturedPlane} (hx : x ∈ unitCircleCycle) :
    unitPeriodSpiralFlow 1 x = x := Subtype.ext <| by
  rw [spiralFlow_val_mem 1 hx, mul_one, planarRotation_apply]; simp

private lemma dist_spiralFlow_mem (t : ℝ) {x y : puncturedPlane}
    (hx : x ∈ unitCircleCycle) (hy : y ∈ unitCircleCycle) :
    dist (unitPeriodSpiralFlow t x) (unitPeriodSpiralFlow t y) = dist x y := by
  rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm,
    spiralFlow_val_mem t hx, spiralFlow_val_mem t hy, ← map_sub, norm_planarRotation]

/-- Coordinate-$0$ evaluation of `Dynamics.unitPeriodSpiralFlow`. -/
lemma unitPeriodSpiralFlow_val_zero (t : ℝ) (x : puncturedPlane) :
    (unitPeriodSpiralFlow t x).1 0 =
      Real.exp (((Real.exp (-(2 * Real.pi * t)) - 1) / 2) * Real.log (‖x.1‖ ^ 2)) *
        (Real.cos (2 * Real.pi * t) * x.1 0 - Real.sin (2 * Real.pi * t) * x.1 1) := by
  simp [spiralFlow_val, spiralRaw, radialScale, planarRotation_apply_zero]

/-- Coordinate-$1$ evaluation of `Dynamics.unitPeriodSpiralFlow`. -/
lemma unitPeriodSpiralFlow_val_one (t : ℝ) (x : puncturedPlane) :
    (unitPeriodSpiralFlow t x).1 1 =
      Real.exp (((Real.exp (-(2 * Real.pi * t)) - 1) / 2) * Real.log (‖x.1‖ ^ 2)) *
        (Real.sin (2 * Real.pi * t) * x.1 0 + Real.cos (2 * Real.pi * t) * x.1 1) := by
  simp [spiralFlow_val, spiralRaw, radialScale, planarRotation_apply_one]

/-- On `Dynamics.unitCircleCycle`, `Dynamics.unitPeriodSpiralFlow` preserves the cycle. -/
lemma unitPeriodSpiralFlow_mem_unitCircleCycle (t : ℝ) {x : puncturedPlane}
    (hx : x ∈ unitCircleCycle) : unitPeriodSpiralFlow t x ∈ unitCircleCycle :=
  spiralFlow_mem_cycle t hx

/-- Every point of `Dynamics.unitCircleCycle` is fixed by the time-$1$ spiral flow. -/
lemma unitPeriodSpiralFlow_one_of_mem_unitCircleCycle {x : puncturedPlane}
    (hx : x ∈ unitCircleCycle) : unitPeriodSpiralFlow 1 x = x :=
  spiralFlow_one_mem hx

/-- Radial norm evolution under `Dynamics.unitPeriodSpiralFlow`. -/
lemma norm_sq_unitPeriodSpiralFlow (t : ℝ) (x : puncturedPlane) :
    ‖(unitPeriodSpiralFlow t x).1‖ ^ 2 =
      Real.exp (Real.exp (-(2 * Real.pi * t)) * Real.log (‖x.1‖ ^ 2)) :=
  norm_sq_spiralRaw (2 * Real.pi * t) x.2

/-- Generating smooth tangent vector field of `Dynamics.unitPeriodSpiralFlow` on
`Dynamics.puncturedPlane`. -/
noncomputable def unitPeriodSpiralVecField (x : puncturedPlane) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x := (tangentEquiv x).symm (spiralVecFieldRaw x.1)

private lemma spiralVecField_mem {x : puncturedPlane} (hx : x ∈ unitCircleCycle) :
    tangentEquiv x (unitPeriodSpiralVecField x) = (2 * Real.pi) • planarQuarterTurn x.1 := by
  simp [unitPeriodSpiralVecField, spiralVecFieldRaw, mem_unitCircleCycle_iff.mp hx]

/-- Explicit formula for `Dynamics.unitPeriodSpiralVecField` in ambient Euclidean tangent
coordinates via `TauCeti.Manifold.tangentSpaceOpenEquiv`. -/
lemma tangentSpaceOpenEquiv_unitPeriodSpiralVecField (x : puncturedPlane) :
    TauCeti.Manifold.tangentSpaceOpenEquiv x (unitPeriodSpiralVecField x) =
      ((2 * Real.pi) • ((-(1 / 2 * Real.log (‖x.1‖ ^ 2))) • x.1 +
        WithLp.toLp 2 ![-x.1 1, x.1 0]) : EuclideanSpace ℝ (Fin 2)) := by
  rw [TauCeti.Manifold.tangentSpaceOpenEquiv_apply]; rfl

/-- Constant speed `2 * π` of `Dynamics.unitPeriodSpiralVecField` along
`Dynamics.unitCircleCycle`. -/
lemma riemannianNorm_unitPeriodSpiralVecField_of_mem_unitCircleCycle {x : puncturedPlane}
    (hx : x ∈ unitCircleCycle) :
    riemannianNorm puncturedPlaneMetric x (unitPeriodSpiralVecField x) = 2 * Real.pi := by
  rw [riemannianNorm_puncturedPlaneMetric, spiralVecField_mem hx, norm_smul, norm_planarQuarterTurn,
    mem_unitCircleCycle_iff.mp hx, mul_one, Real.norm_of_nonneg Real.two_pi_pos.le]

/-- `Dynamics.unitPeriodSpiralFlow` is a $C^\infty$ flow on `Dynamics.puncturedPlane` generated by
`Dynamics.unitPeriodSpiralVecField`. -/
theorem isCrFlow_unitPeriodSpiralFlow :
    IsCrFlow ∞ unitPeriodSpiralFlow unitPeriodSpiralVecField := by
  refine ⟨WithTop.coe_le_coe.mpr le_top,
    fun x ↦ Subtype.ext (by rw [spiralFlow_val, mul_zero, spiralRaw_zero]),
    fun s t x ↦ Subtype.ext (by
      rw [spiralFlow_val, spiralFlow_val, spiralFlow_val, mul_add, spiralRaw_add _ _ x.2]),
    (TauCeti.ContMDiff.subtypeVal_comp_iff puncturedPlaneOpen _).mp contMDiff_unitPeriodSpiralRaw,
    ?_, fun x ↦ ?_⟩
  · have hcont_raw : Continuous (fun x : puncturedPlane ↦ spiralVecFieldRaw x.1) :=
      (((((contDiffOn_const.mul (contDiff_norm_sq_plane.contDiffOn.log fun y hy ↦
        (sq_pos_of_pos (norm_pos_iff.mpr hy)).ne')).neg.smul contDiffOn_id).add
          planarQuarterTurn.contDiff.contDiffOn).const_smul (2 * Real.pi)).continuousOn
      ).comp_continuous continuous_subtype_val fun x ↦ x.2
    let e := trivializationAt Plane2 (TangentSpace 𝓘(ℝ, Plane2)) puncturedPlaneBasept
    have hmem : ∀ x : puncturedPlane, x ∈ e.baseSet := fun x ↦ by
      change x ∈ (chartAt Plane2 puncturedPlaneBasept).source; simp [Opens.chartAt_eq]
    refine (e.continuousOn_symm.comp_continuous (continuous_id.prodMk hcont_raw)
      fun x ↦ ⟨hmem x, mem_univ _⟩).congr fun x ↦ TotalSpace.ext rfl (heq_of_eq ?_)
    dsimp only [Function.comp_apply, id_eq]; rw [← e.symmL_apply (R := ℝ) (hmem x),
      TangentBundle.symmL_trivializationAt_eq_core (hmem x), tangentBundleCore_coordChange_achart]
    have hchart_id : ((↑(chartAt Plane2 x) ∘ ↑(chartAt Plane2 puncturedPlaneBasept).symm) :
        Plane2 → Plane2) =ᶠ[𝓝 x.1] id :=
      Filter.eventually_of_mem (puncturedPlaneOpen.isOpen.mem_nhds x.2) fun y hy ↦ by
        simpa [Opens.chartAt_eq] using
          ((OpenPartialHomeomorph.refl Plane2).subtypeRestr ⟨puncturedPlaneBasept⟩).right_inv
            ⟨trivial, by simpa [Opens.openPartialHomeomorphSubtypeCoe_target] using hy⟩
    exact DFunLike.congr_fun (show fderivWithin ℝ
        (↑(chartAt Plane2 x) ∘ ↑(chartAt Plane2 puncturedPlaneBasept).symm)
        (Set.range (𝓘(ℝ, Plane2))) (chartAt Plane2 puncturedPlaneBasept x) =
        ContinuousLinearMap.id ℝ Plane2 by
      rw [show chartAt Plane2 puncturedPlaneBasept x = x.1 by simp [Opens.chartAt_eq],
        (𝓘(ℝ, Plane2)).range_eq_univ, fderivWithin_univ, hchart_id.fderiv_eq, fderiv_id]) _
  · have hrad : HasDerivAt (fun s : ℝ ↦ radialScale s x.1) (-(1 / 2 * Real.log (‖x.1‖ ^ 2))) 0 :=
      ((((((by simpa using (hasDerivAt_neg (0 : ℝ)).exp :
        HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-1) 0).sub_const 1).div_const 2).mul_const
        (Real.log (‖x.1‖ ^ 2)))).exp).congr_deriv (by simp; ring)
    have hraw0 : HasDerivAt (fun s : ℝ ↦ spiralRaw s x.1)
        ((-(1 / 2 * Real.log (‖x.1‖ ^ 2))) • x.1 + planarQuarterTurn x.1)
        (2 * Real.pi * (0 : ℝ)) := by
      rw [mul_zero]; exact (hrad.smul (hasDerivAt_planarRotation x.1 0)).congr_deriv
        (by simp [radialScale, planarRotation_apply, add_comm])
    have hmf_val : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Plane2)
        (Subtype.val ∘ fun t : ℝ ↦ unitPeriodSpiralFlow t x) 0
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (spiralVecFieldRaw x.1)) :=
      hasMFDerivAt_iff_hasFDerivAt.mpr (((hraw0.scomp (0 : ℝ) (((hasDerivAt_id (0 : ℝ)).const_mul
        (2 * Real.pi)).congr_deriv (mul_one _))).congr_deriv rfl).hasFDerivAt.congr_fderiv
          (ContinuousLinearMap.ext fun _ ↦ rfl))
    refine ((TauCeti.Manifold.mdifferentiableAt_subtype_val_comp_iff
      (U := puncturedPlaneOpen)).mp hmf_val.mdifferentiableAt).hasMFDerivAt.congr_mfderiv
      (ContinuousLinearMap.ext fun r ↦ ?_)
    rw [← TauCeti.Manifold.mfderiv_subtype_val_comp_apply (I := 𝓘(ℝ, Plane2)) (J := 𝓘(ℝ, ℝ))
      (U := puncturedPlaneOpen) (f := fun t : ℝ ↦ unitPeriodSpiralFlow t x) (x := (0 : ℝ)) r,
      hmf_val.mfderiv]; rfl

private noncomputable def radialSubbundle (x : puncturedPlane) :
    Submodule ℝ (TangentSpace 𝓘(ℝ, Plane2) x) := Submodule.span ℝ {(tangentEquiv x).symm x.1}

private lemma mfderiv_spiralFlow_radial (t : ℝ) {x : puncturedPlane}
    (hx : x ∈ unitCircleCycle) (c : ℝ) :
    tangentEquiv (unitPeriodSpiralFlow t x) (mfderiv 𝓘(ℝ, Plane2) 𝓘(ℝ, Plane2)
        (unitPeriodSpiralFlow t) x (c • (tangentEquiv x).symm x.1)) =
      (c * Real.exp (-(2 * Real.pi * t))) • (unitPeriodSpiralFlow t x).1 := by
  let s := 2 * Real.pi * t; have hx1 : ‖x.1‖ = 1 := mem_unitCircleCycle_iff.mp hx
  have hlog : HasFDerivAt (fun w : Plane2 ↦ Real.log (‖w‖ ^ 2)) ((2 : ℝ) • innerSL ℝ x.1) x.1 := by
    simpa [hx1] using (((HasFDerivAt.inner ℝ (hasFDerivAt_id x.1) (hasFDerivAt_id x.1)).congr_fderiv
      (by ext w; simp [innerSL_apply_apply, real_inner_comm, two_mul])).congr_of_eventuallyEq
        (Eventually.of_forall fun w ↦ (real_inner_self_eq_norm_sq w).symm)).log (by simp [hx1])
  have hrad : HasFDerivAt (radialScale s) ((Real.exp (-s) - 1) • innerSL ℝ x.1) x.1 := by
    have h2 := ((hlog.const_mul ((Real.exp (-s) - 1) / 2)).congr_fderiv
      (show ((Real.exp (-s) - 1) / 2) • (2 : ℝ) • innerSL ℝ x.1 =
          (Real.exp (-s) - 1) • innerSL ℝ x.1 by
        ext w; simp [innerSL_apply_apply]; ring)).exp
    rwa [hx1, one_pow, Real.log_one, mul_zero, Real.exp_zero, one_smul] at h2
  have hraw : HasFDerivAt (spiralRaw s) (planarRotation s +
      ((Real.exp (-s) - 1) • innerSL ℝ x.1).smulRight (planarRotation s x.1)) x.1 :=
    (hrad.smul (planarRotation s).hasFDerivAt).congr_fderiv (by simp [radialScale, hx1])
  let v : TangentSpace 𝓘(ℝ, Plane2) x := c • (tangentEquiv x).symm x.1
  change (mfderiv 𝓘(ℝ, Plane2) 𝓘(ℝ, Plane2) (unitPeriodSpiralFlow t) x v : Plane2) = _
  rw [← TauCeti.Manifold.mfderiv_subtype_val_comp_apply (I := 𝓘(ℝ, Plane2)) (J := 𝓘(ℝ, Plane2))
      (U := puncturedPlaneOpen) (f := (unitPeriodSpiralFlow t : puncturedPlane → puncturedPlane))
      (x := x) v,
    show (Subtype.val ∘ (unitPeriodSpiralFlow t : puncturedPlane → puncturedPlane)) =
      spiralRaw s ∘ Subtype.val from funext fun _ ↦ rfl,
    TauCeti.Manifold.mfderiv_comp_subtype_val_apply (N := Plane2) (M := Plane2) (I := 𝓘(ℝ, Plane2))
      (J := 𝓘(ℝ, Plane2)) (U := puncturedPlaneOpen) (f := spiralRaw s) (x := x) v,
    mfderiv_eq_fderiv, hraw.fderiv, spiralFlow_val_mem t hx]
  change (planarRotation s +
      ((Real.exp (-s) - 1) • innerSL ℝ x.1).smulRight (planarRotation s x.1)) (c • x.1) = _
  simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq,
    hx1, one_pow, mul_one, map_smul, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, s]; module

private lemma isUniformlyHyperbolicFlowSet_unitPeriodSpiralFlow :
    IsUniformlyHyperbolicFlowSet unitPeriodSpiralFlow unitPeriodSpiralVecField
      puncturedPlaneMetric unitCircleCycle := by
  have hcr := isCrFlow_unitPeriodSpiralFlow
  refine ⟨radialSubbundle, fun _ ↦ ⊥, 1, 2 * Real.pi, hcr, isCompact_unitCircleCycle,
    ⟨puncturedPlaneBasept, basept_mem_cycle⟩, fun t ↦ Set.ext fun y ↦
      ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ spiralFlow_mem_cycle t hx, fun hy ↦
        ⟨unitPeriodSpiralFlow (-t) y, spiralFlow_mem_cycle (-t) hy,
          by dsimp only; rw [← hcr.add_apply, add_neg_cancel, hcr.zero_apply]⟩⟩,
    fun x hx h0 ↦ by
      have h := congrArg (fun v ↦ ‖tangentEquiv x v‖) h0
      simp [spiralVecField_mem hx, norm_smul, Real.norm_of_nonneg Real.two_pi_pos.le,
        norm_planarQuarterTurn, mem_unitCircleCycle_iff.mp hx, Real.two_pi_pos.ne'] at h,
    le_rfl, Real.two_pi_pos, fun _ _ ↦ by simp, ?_, ?_, ?_, fun _ _ _ ↦ Submodule.map_bot _,
    fun x hx t _ v hv ↦ by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
      rw [riemannianNorm_puncturedPlaneMetric, riemannianNorm_puncturedPlaneMetric,
        mfderiv_spiralFlow_radial t hx c, map_smul, ContinuousLinearEquiv.apply_symm_apply,
        norm_smul, norm_smul, mem_unitCircleCycle_iff.mp (spiralFlow_mem_cycle t hx),
        mem_unitCircleCycle_iff.mp hx, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_mul, abs_of_pos (Real.exp_pos _), one_mul, neg_mul, mul_comm],
    fun _ _ _ _ _ hw ↦ by
      rw [(Submodule.mem_bot ℝ).mp hw, map_zero, riemannianNorm_zero, riemannianNorm_zero,
        mul_zero]⟩
  · intro x hx; rw [sup_bot_eq, eq_bot_iff]; rintro v ⟨hvE, hvX⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hvE
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hvX
    have hbeq : a • x.1 = (b * (2 * Real.pi)) • planarQuarterTurn x.1 := by
      have h := congrArg (tangentEquiv x) hb.symm
      rwa [map_smul, map_smul, ContinuousLinearEquiv.apply_symm_apply,
        spiralVecField_mem hx, smul_smul] at h
    have hi : ⟪a • x.1, x.1⟫ = 0 := by
      rw [hbeq, inner_smul_left, real_inner_comm, inner_self_planarQuarterTurn, mul_zero]
    simp [inner_smul_left, mem_unitCircleCycle_iff.mp hx] at hi
    simp [hi]
  · intro x hx; rw [sup_bot_eq, eq_top_iff]; intro w _
    have hxsq := unitCircleCycle_sq_coords hx
    refine Submodule.mem_sup.mpr ⟨⟪tangentEquiv x w, x.1⟫ • (tangentEquiv x).symm x.1,
      Submodule.smul_mem _ _ (Submodule.subset_span (mem_singleton _)),
      (⟪tangentEquiv x w, planarQuarterTurn x.1⟫ / (2 * Real.pi)) • unitPeriodSpiralVecField x,
      Submodule.smul_mem _ _ (Submodule.subset_span (mem_singleton _)),
      (tangentEquiv x).injective ?_⟩
    rw [map_add, map_smul, map_smul, ContinuousLinearEquiv.apply_symm_apply,
      spiralVecField_mem hx, smul_smul, div_mul_cancel₀ _ Real.two_pi_pos.ne']
    ext i; fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fin.sum_univ_two, star_trivial, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        planarQuarterTurn_zero, planarQuarterTurn_one]
    · linear_combination (tangentEquiv x w 0) * hxsq
    · linear_combination (tangentEquiv x w 1) * hxsq
  · intro t x hx; ext w; rw [Submodule.mem_map]
    simp only [ContinuousLinearMap.coe_coe, radialSubbundle, Submodule.mem_span_singleton]
    exact ⟨fun ⟨_, ⟨c, rfl⟩, hw⟩ ↦ ⟨c * Real.exp (-(2 * Real.pi * t)), (tangentEquiv _).injective
        (by rw [← hw, map_smul, ContinuousLinearEquiv.apply_symm_apply,
          mfderiv_spiralFlow_radial t hx])⟩,
      fun ⟨d, hw⟩ ↦ ⟨(d * Real.exp (2 * Real.pi * t)) • (tangentEquiv x).symm x.1,
        ⟨d * Real.exp (2 * Real.pi * t), rfl⟩, (tangentEquiv _).injective (by
          rw [← hw, mfderiv_spiralFlow_radial t hx, map_smul,
            ContinuousLinearEquiv.apply_symm_apply, mul_assoc, ← Real.exp_add, add_neg_cancel,
            Real.exp_zero, mul_one])⟩⟩

private noncomputable def radialLogAbs (y : puncturedPlane) : ℝ := |Real.log (‖y.1‖ ^ 2)|

private lemma continuous_radialLogAbs : Continuous radialLogAbs :=
  continuous_abs.comp <| ((continuous_norm.comp continuous_subtype_val).pow 2).log fun y ↦
    (sq_pos_of_pos (norm_pos_iff.mpr y.2)).ne'

private lemma radialLogAbs_pos_of_notMem {x : puncturedPlane} (hx : x ∉ unitCircleCycle) :
    0 < radialLogAbs x := abs_pos.mpr fun h0 ↦ hx <| by
  have hp : 0 < ‖x.1‖ := norm_pos_iff.mpr x.2
  have he := congrArg Real.exp h0; rw [Real.exp_log (sq_pos_of_pos hp), Real.exp_zero] at he
  exact (sq_eq_sq₀ hp.le zero_le_one).mp (by simpa using he)

private lemma radialLogAbs_flow (t : ℝ) (y : puncturedPlane) :
    radialLogAbs (unitPeriodSpiralFlow t y) = Real.exp (-(2 * Real.pi * t)) * radialLogAbs y := by
  dsimp only [radialLogAbs]
  rw [spiralFlow_val, norm_sq_spiralRaw _ y.2, Real.log_exp, abs_mul, abs_of_pos (Real.exp_pos _)]

private lemma orbit_surj_unitCircleCycle {x : puncturedPlane} (hx : x ∈ unitCircleCycle) :
    ∃ s : ℝ, unitPeriodSpiralFlow s puncturedPlaneBasept = x := by
  let z : ℂ := ⟨x.1 0, x.1 1⟩
  have hzn : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_mk]
    simpa [sq] using congrArg Real.sqrt (unitCircleCycle_sq_coords hx)
  refine ⟨z.arg / (2 * Real.pi), Subtype.ext ?_⟩
  rw [spiralFlow_val_mem _ basept_mem_cycle, mul_div_cancel₀ _ Real.two_pi_pos.ne']
  have hc : Real.cos z.arg = x.1 0 := by
    rw [Complex.cos_arg (by rintro h0; simp [h0] at hzn), hzn, div_one]
  ext i; fin_cases i <;>
    simp [planarRotation_apply_zero, planarRotation_apply_one, hc, Complex.sin_arg, hzn, z]

private lemma cycle_subset_periodic :
    unitCircleCycle ⊆ flowPeriodicPts (fun t x ↦ unitPeriodSpiralFlow t x) :=
  fun _ hx ↦ ⟨1, zero_lt_one, spiralFlow_one_mem hx⟩

/-- `Dynamics.unitCircleCycle` is a hyperbolic flow basic set (`IsHyperbolicFlowBasicSet`) for
`Dynamics.unitPeriodSpiralFlow` on `(puncturedPlane, puncturedPlaneMetric)`. -/
theorem isHyperbolicFlowBasicSet_unitPeriodSpiralFlow :
    IsHyperbolicFlowBasicSet unitPeriodSpiralFlow unitPeriodSpiralVecField
      puncturedPlaneMetric unitCircleCycle := by
  have hcr := isCrFlow_unitPeriodSpiralFlow
  refine ⟨isUniformlyHyperbolicFlowSet_unitPeriodSpiralFlow, ?_,
    ⟨⟨puncturedPlaneBasept, basept_mem_cycle⟩, fun U V _ _ ⟨x, hxU, hxΛ⟩ ⟨y, hyV, hyΛ⟩ ↦ by
      obtain ⟨s₁, rfl⟩ := orbit_surj_unitCircleCycle hxΛ
      obtain ⟨s₂, rfl⟩ := orbit_surj_unitCircleCycle hyΛ
      exact ⟨s₂ - s₁, unitPeriodSpiralFlow s₂ puncturedPlaneBasept,
        ⟨unitPeriodSpiralFlow s₁ puncturedPlaneBasept, ⟨hxU, hxΛ⟩,
          by dsimp only; rw [← hcr.add_apply, sub_add_cancel]⟩, hyV, hyΛ⟩⟩,
    fun x hx ↦ subset_closure ⟨cycle_subset_periodic hx, hx⟩⟩
  let U : Set puncturedPlane := {y | radialLogAbs y < 1}
  have hsub : unitCircleCycle ⊆ U := fun x hx ↦ by
    simp [U, radialLogAbs, mem_unitCircleCycle_iff.mp hx]
  have hcl : closure U ⊆ {y | radialLogAbs y ≤ 1} := closure_minimal
    (fun _ (hy : radialLogAbs _ < 1) ↦ hy.le) (isClosed_le continuous_radialLogAbs continuous_const)
  refine ⟨U, isOpen_lt continuous_radialLogAbs continuous_const, hsub, Subset.antisymm ?_
    fun x hx ↦ mem_iInter.mpr fun t ↦ ⟨unitPeriodSpiralFlow (-t) x,
      subset_closure (hsub (spiralFlow_mem_cycle (-t) hx)),
      by dsimp only; rw [← hcr.add_apply, add_neg_cancel, hcr.zero_apply]⟩⟩
  intro x hx; rw [mem_iInter] at hx; by_contra hne
  have hfx := radialLogAbs_pos_of_notMem hne
  let t₀ : ℝ := -Real.log (2 / radialLogAbs x) / (2 * Real.pi)
  obtain ⟨y, hy_cl, hy_eq⟩ := hx (-t₀)
  have hfy : radialLogAbs y = 2 := by
    rw [show y = unitPeriodSpiralFlow t₀ x by
        simpa [← hcr.add_apply, hcr.zero_apply] using congrArg (unitPeriodSpiralFlow t₀) hy_eq,
      radialLogAbs_flow, show -(2 * Real.pi * t₀) = Real.log (2 / radialLogAbs x) by
        dsimp only [t₀]; field_simp [Real.two_pi_pos.ne'],
      Real.exp_log (div_pos zero_lt_two hfx), div_mul_cancel₀ 2 hfx.ne']
  have hy1 : radialLogAbs y ≤ 1 := hcl hy_cl; linarith

private lemma flowNonwanderingSet_unitPeriodSpiralFlow :
    flowNonwanderingSet (fun t x ↦ unitPeriodSpiralFlow t x) = unitCircleCycle := by
  have hcr := isCrFlow_unitPeriodSpiralFlow
  refine Subset.antisymm ?_ (cycle_subset_periodic.trans
    (flowPeriodicPts_subset_flowNonwanderingSet hcr.zero_apply hcr.add_apply))
  intro x hx; by_contra hne
  have hfx := radialLogAbs_pos_of_notMem hne
  obtain ⟨t, ht, _, ⟨y, hyU, rfl⟩, htyU⟩ := hx
    {y | radialLogAbs x / 2 < radialLogAbs y ∧ radialLogAbs y < 3 * radialLogAbs x / 2}
    ((isOpen_lt continuous_const continuous_radialLogAbs).inter
      (isOpen_lt continuous_radialLogAbs continuous_const))
    ⟨by linarith, by linarith⟩ (Real.log 4 / (2 * Real.pi))
  have hexp : Real.exp (-(2 * Real.pi * t)) ≤ (1 / 4 : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left ht Real.two_pi_pos.le
    rw [mul_div_cancel₀ _ Real.two_pi_pos.ne'] at h1
    exact (Real.exp_le_exp.mpr (by linarith : -(2 * Real.pi * t) ≤ -Real.log 4)).trans_eq
      (by rw [Real.exp_neg, Real.exp_log (by norm_num), one_div])
  have hle : radialLogAbs (unitPeriodSpiralFlow t y) ≤ (1 / 4) * (3 * radialLogAbs x / 2) := by
    rw [radialLogAbs_flow]; exact mul_le_mul hexp hyU.2.le (abs_nonneg _) (by norm_num)
  linarith [htyU.1]

/-- `Dynamics.unitCircleCycle` is an Axiom A flow basic set (`IsAxiomAFlowBasicSet`) for
`Dynamics.unitPeriodSpiralFlow` on `(puncturedPlane, puncturedPlaneMetric)`. -/
theorem isAxiomAFlowBasicSet_unitPeriodSpiralFlow :
    IsAxiomAFlowBasicSet unitPeriodSpiralFlow unitPeriodSpiralVecField
      puncturedPlaneMetric unitCircleCycle :=
  ⟨⟨flowNonwanderingSet_unitPeriodSpiralFlow ▸ isUniformlyHyperbolicFlowSet_unitPeriodSpiralFlow,
    flowNonwanderingSet_unitPeriodSpiralFlow ▸ cycle_subset_periodic.trans subset_closure⟩,
    isHyperbolicFlowBasicSet_unitPeriodSpiralFlow⟩

/-! ### Bowen Markov Coding and Variational Principle for `unitPeriodSpiralFlow` -/

private lemma periodic_spiralFlow_basept :
    Function.Periodic (fun s : ℝ ↦ unitPeriodSpiralFlow s puncturedPlaneBasept) 1 := fun s ↦ by
  dsimp only; rw [isCrFlow_unitPeriodSpiralFlow.add_apply, spiralFlow_one_mem basept_mem_cycle]

private noncomputable def unitCircleToCycle : UnitAddCircle → puncturedPlane :=
  periodic_spiralFlow_basept.lift

private lemma unitCircleToCycle_coe (s : ℝ) :
    unitCircleToCycle (s : UnitAddCircle) = unitPeriodSpiralFlow s puncturedPlaneBasept :=
  periodic_spiralFlow_basept.lift_coe s

private lemma continuous_unitCircleToCycle : Continuous unitCircleToCycle :=
  continuous_coinduced_dom.mpr <| (isCrFlow_unitPeriodSpiralFlow.contMDiff.continuous.comp
    (continuous_id.prodMk (continuous_const (y := puncturedPlaneBasept)))).congr
      fun s ↦ (unitCircleToCycle_coe s).symm

private lemma injective_unitCircleToCycle : Function.Injective unitCircleToCycle := by
  intro z₁ z₂ heq
  obtain ⟨s₁, hs₁, rfl⟩ := AddCircle.eq_coe_Ico z₁; obtain ⟨s₂, hs₂, rfl⟩ := AddCircle.eq_coe_Ico z₂
  have hs₁' : s₁ ∈ Set.Ico (0 : ℝ) 1 := by simpa using hs₁
  have hs₂' : s₂ ∈ Set.Ico (0 : ℝ) 1 := by simpa using hs₂
  rw [unitCircleToCycle_coe, unitCircleToCycle_coe] at heq
  have h := congrArg (unitPeriodSpiralFlow (-s₂)) heq
  rw [← isCrFlow_unitPeriodSpiralFlow.add_apply, ← isCrFlow_unitPeriodSpiralFlow.add_apply,
    neg_add_cancel, isCrFlow_unitPeriodSpiralFlow.zero_apply, show -s₂ + s₁ = s₁ - s₂ by ring] at h
  have hc : Real.cos (2 * Real.pi * (s₁ - s₂)) = 1 := by
    simpa [spiralFlow_val_mem _ basept_mem_cycle, planarRotation_apply_zero] using
      congrArg (fun x : puncturedPlane ↦ x.1 0) h
  have h0 := (Real.cos_eq_one_iff_of_lt_of_lt (by nlinarith [Real.two_pi_pos, hs₁'.1, hs₂'.2])
    (by nlinarith [Real.two_pi_pos, hs₁'.2, hs₂'.1])).mp hc
  rw [sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left Real.two_pi_pos.ne')]

private lemma range_unitCircleToCycle : Set.range unitCircleToCycle = unitCircleCycle := by
  ext x; refine ⟨fun ⟨z, hz⟩ ↦ hz ▸ ?_, fun hx ↦ ?_⟩
  · obtain ⟨s, _, rfl⟩ := AddCircle.eq_coe_Ico z
    rw [unitCircleToCycle_coe]; exact spiralFlow_mem_cycle s basept_mem_cycle
  · obtain ⟨s, rfl⟩ := orbit_surj_unitCircleCycle hx
    exact ⟨(s : UnitAddCircle), unitCircleToCycle_coe s⟩

private lemma spiralFlow_unitCircleToCycle (t : ℝ) (z : UnitAddCircle) :
    unitPeriodSpiralFlow t (unitCircleToCycle z) = unitCircleToCycle (unitCircleRotFlow t z) := by
  obtain ⟨s, _, rfl⟩ := AddCircle.eq_coe_Ico z
  rw [unitCircleRotFlow_apply, ← QuotientAddGroup.mk_add, unitCircleToCycle_coe,
    unitCircleToCycle_coe, isCrFlow_unitPeriodSpiralFlow.add_apply]

private noncomputable def cycleHaarMeasure : Measure puncturedPlane :=
  Measure.map unitCircleToCycle (volume : Measure UnitAddCircle)

private lemma isProbabilityMeasure_cycleHaarMeasure : IsProbabilityMeasure cycleHaarMeasure :=
  ⟨by rw [cycleHaarMeasure, Measure.map_apply continuous_unitCircleToCycle.measurable
    MeasurableSet.univ, preimage_univ, UnitAddCircle.measure_univ]⟩

private lemma measurable_unitCircleRotFlow (t : ℝ) : Measurable (unitCircleRotFlow t) :=
  ((AddCircle.continuous_mk' 1).measurable.comp measurable_const).add measurable_id

private lemma mp_spiralFlow_cycleHaarMeasure (t : ℝ) :
    MeasurePreserving (unitPeriodSpiralFlow t) cycleHaarMeasure cycleHaarMeasure :=
  ⟨(unitPeriodSpiralFlow t).continuous.measurable, by
    rw [cycleHaarMeasure, Measure.map_map (unitPeriodSpiralFlow t).continuous.measurable
        continuous_unitCircleToCycle.measurable,
      show (unitPeriodSpiralFlow t : puncturedPlane → puncturedPlane) ∘ unitCircleToCycle =
        unitCircleToCycle ∘ unitCircleRotFlow t from funext (spiralFlow_unitCircleToCycle t),
      ← Measure.map_map continuous_unitCircleToCycle.measurable (measurable_unitCircleRotFlow t),
      show unitCircleRotFlow t = fun x : UnitAddCircle ↦ (t : UnitAddCircle) + x from
        funext (unitCircleRotFlow_apply t),
      (measurePreserving_add_left (volume : Measure UnitAddCircle) (t : UnitAddCircle)).map_eq]⟩

private lemma cycleHaarMeasure_compl_eq_zero : cycleHaarMeasure unitCircleCycleᶜ = 0 := by
  rw [cycleHaarMeasure, Measure.map_apply continuous_unitCircleToCycle.measurable
    isCompact_unitCircleCycle.isClosed.measurableSet.compl,
    show unitCircleToCycle ⁻¹' unitCircleCycleᶜ = ∅ by rw [← range_unitCircleToCycle]; ext z; simp,
    measure_empty]

private lemma ae_spiralFlow_one_eq_id : ∀ᵐ x ∂cycleHaarMeasure, unitPeriodSpiralFlow 1 x = x :=
  (ae_iff.mpr cycleHaarMeasure_compl_eq_zero).mono fun _ hx ↦ spiralFlow_one_mem hx

private lemma eq_cycleHaarMeasure_of_mp {μ : Measure puncturedPlane} [IsProbabilityMeasure μ]
    (hμ : ∀ t : ℝ, MeasurePreserving (unitPeriodSpiralFlow t) μ μ)
    (hsupp : μ unitCircleCycleᶜ = 0) : μ = cycleHaarMeasure := by
  have hemb : MeasurableEmbedding unitCircleToCycle :=
    (continuous_unitCircleToCycle.isClosedEmbedding injective_unitCircleToCycle).measurableEmbedding
  let ν : Measure UnitAddCircle := Measure.comap unitCircleToCycle μ
  have hmap_ν : Measure.map unitCircleToCycle ν = μ := by
    rw [hemb.map_comap, range_unitCircleToCycle,
      Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hsupp)]
  have : IsProbabilityMeasure ν := ⟨by
    rw [hemb.comap_apply, image_univ, range_unitCircleToCycle]
    have hadd := measure_add_measure_compl (μ := μ) isCompact_unitCircleCycle.isClosed.measurableSet
    rwa [hsupp, add_zero, measure_univ] at hadd⟩
  rw [← hmap_ν, eq_volume_of_mp_rotFlow (μ := ν) fun t ↦ ⟨measurable_unitCircleRotFlow t,
    hemb.map_injective <| by
      rw [Measure.map_map continuous_unitCircleToCycle.measurable (measurable_unitCircleRotFlow t),
        show unitCircleToCycle ∘ unitCircleRotFlow t =
          (unitPeriodSpiralFlow t : puncturedPlane → puncturedPlane) ∘ unitCircleToCycle from
          funext fun z ↦ (spiralFlow_unitCircleToCycle t z).symm,
        ← Measure.map_map (unitPeriodSpiralFlow t).continuous.measurable
          continuous_unitCircleToCycle.measurable, hmap_ν, (hμ t).map_eq]⟩]; rfl

/-- Coding projection `(w, s) ↦ unitPeriodSpiralFlow s puncturedPlaneBasept` from the singleton
suspension space onto `Dynamics.unitCircleCycle` inside `Dynamics.puncturedPlane`. -/
@[expose] noncomputable def unitCircleCycleCodingProj :
    TwoSidedMarkovSpace (FullRel (Fin 1)) × ℝ → puncturedPlane :=
  fun p ↦ unitPeriodSpiralFlow p.2 puncturedPlaneBasept

lemma unitCircleCycleCodingProj_def :
    unitCircleCycleCodingProj = fun p ↦ unitPeriodSpiralFlow p.2 puncturedPlaneBasept := rfl

@[simp, grind =] lemma unitCircleCycleCodingProj_apply
    (p : TwoSidedMarkovSpace (FullRel (Fin 1)) × ℝ) :
    unitCircleCycleCodingProj p = unitPeriodSpiralFlow p.2 puncturedPlaneBasept := rfl

/-- Constant-roof Bowen Markov suspension coding of `(unitPeriodSpiralFlow, unitCircleCycle)` over
`FullRel (Fin 1)`. -/
theorem isBowenMarkovCoding_unitPeriodSpiralFlow :
    IsBowenMarkovCoding (fun t x ↦ unitPeriodSpiralFlow t x) unitCircleCycle (FullRel (Fin 1))
      (fun _ ↦ 1) 1 1 (1 / 2) 1 1 1 unitCircleCycleCodingProj := by
  have hrot := isBowenMarkovCoding_unitCircleRotFlow
  have hcomp : unitCircleCycleCodingProj = unitCircleToCycle ∘ unitCircleCodingProj :=
    funext fun p ↦ (unitCircleToCycle_coe p.2).symm
  refine {
    isPrimitive := isPrimitive_transitionMatrix_fullRel
    nonempty := ⟨constTwoSidedFull 0⟩
    τMin_pos := zero_lt_one
    τMin_le_τMax := le_rfl
    roof_bounds := fun _ ↦ ⟨le_rfl, le_rfl⟩
    ρ₀_pos := by norm_num
    ρ₀_lt_one := by norm_num
    isTwoSidedHolder_roof := isTwoSidedHolder_const (by norm_num) 1
    continuous_flow := fun t ↦ (unitPeriodSpiralFlow t).continuous
    flow_zero := isCrFlow_unitPeriodSpiralFlow.zero_apply
    flow_add := isCrFlow_unitPeriodSpiralFlow.add_apply
    continuous_proj := hcomp ▸ continuous_unitCircleToCycle.comp hrot.continuous_proj
    image_specialPhaseSpace := by
      rw [hcomp, image_comp, hrot.image_specialPhaseSpace, image_univ, range_unitCircleToCycle]
    K_pos := Nat.one_pos
    fiber_encard_le := fun y hy ↦ by
      rw [← range_unitCircleToCycle] at hy; rcases hy with ⟨z, rfl⟩
      rw [show {p : TwoSidedMarkovSpace (FullRel (Fin 1)) × ℝ |
          p ∈ specialPhaseSpace (fun _ ↦ (1 : ℝ)) ∧
            unitCircleCycleCodingProj p = unitCircleToCycle z} =
          {p | p ∈ specialPhaseSpace (fun _ ↦ (1 : ℝ)) ∧ unitCircleCodingProj p = z} by
        ext p; simp [hcomp, injective_unitCircleToCycle.eq_iff]]
      exact hrot.fiber_encard_le z (mem_univ z)
    semiconj_specialSemiflow := fun t ht p hp ↦ by
      rw [hcomp, Function.comp_apply, hrot.semiconj_specialSemiflow t ht p hp,
        ← spiralFlow_unitCircleToCycle]; rfl
    proj_eq_flow := fun _ _ _ ↦ by simp [isCrFlow_unitPeriodSpiralFlow.zero_apply]
    Cπ_pos := zero_lt_one
    dist_proj_zero_le := fun _ _ _ _ ↦ by simp
    Lf_pos := zero_lt_one
    dist_flow_le := fun s _ _ hx _ hy ↦ by rw [one_mul, dist_spiralFlow_mem s hx hy]
  }

private lemma flowPressureAt_unitPeriodSpiralFlow {ϕ : puncturedPlane → ℝ} {I B δ : ℝ}
    (hB0 : 0 ≤ B) (hδ : 0 < δ)
    (hbirk : ∀ T : ℝ, ∀ v ∈ unitCircleCycle,
      |flowBirkhoffIntegral (fun t x ↦ unitPeriodSpiralFlow t x) ϕ T v - T * I| ≤ 2 * B) :
    flowPressureAt (fun t x ↦ unitPeriodSpiralFlow t x) unitCircleCycle ϕ δ = I := by
  let g := fun t (x : puncturedPlane) ↦ unitPeriodSpiralFlow t x
  obtain ⟨F, hF⟩ := isCompact_unitCircleCycle.elim_finite_subcover
    (fun c : puncturedPlane ↦ Metric.ball c (δ / 2)) (fun _ ↦ Metric.isOpen_ball)
    fun x _ ↦ mem_iUnion.mpr ⟨x, Metric.mem_ball_self (half_pos hδ)⟩
  have hFpos : (1 : ℝ) ≤ F.card := by
    rcases mem_iUnion₂.mp (hF basept_mem_cycle) with ⟨c, hc, _⟩
    exact_mod_cast Finset.one_le_card.mpr ⟨c, hc⟩
  set C := Real.log (F.card : ℝ) + 2 * B
  have hC0 : 0 ≤ C := add_nonneg (Real.log_nonneg hFpos) (by linarith)
  let f : ℝ → ℝ := fun T ↦ Real.log (flowPartitionSup g unitCircleCycle ϕ T δ) / T
  have hf_bd : ∀ T : ℝ, 0 < T → I - 2 * B / T ≤ f T ∧ f T ≤ I + C / T := fun T hT ↦ by
    have hub : ∀ E : Finset puncturedPlane, (E : Set puncturedPlane) ⊆ unitCircleCycle →
        IsFlowSeparated g T δ E →
        flowFinitePartitionSum g ϕ T E ≤ (F.card : ℝ) * Real.exp (T * I + 2 * B) := fun E hE hs ↦ by
      have hcard : E.card ≤ F.card := by
        choose φ hφF hφB using fun v : E ↦ mem_iUnion₂.mp (hF (hE v.2))
        have hinj : Function.Injective (fun v : E ↦ (⟨φ v, hφF v⟩ : F)) := fun v w hvw ↦ by
          by_contra hne
          have hbd : flowBowenDist g T v w = dist (v : puncturedPlane) w := by
            rw [flowBowenDist_def, max_eq_left hT.le,
              show (fun t : ℝ ↦ dist (g t v) (g t w)) = fun _ ↦ dist (v : puncturedPlane) w from
                funext fun t ↦ dist_spiralFlow_mem t (hE v.2) (hE w.2),
              (nonempty_Icc.mpr hT.le).image_const, csSup_singleton]
          have hφeq : φ v = φ w := congrArg Subtype.val hvw
          linarith [hs v.2 w.2 (fun h ↦ hne (Subtype.ext h)),
            dist_triangle_right (v : puncturedPlane) w (φ v), Metric.mem_ball.mp (hφB v),
            hφeq ▸ Metric.mem_ball.mp (hφB w)]
        simpa using Fintype.card_le_of_injective _ hinj
      calc flowFinitePartitionSum g ϕ T E
          ≤ ∑ _ ∈ E, Real.exp (T * I + 2 * B) := Finset.sum_le_sum fun v hv ↦
            Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hbirk T v (hE hv))).2])
        _ = (E.card : ℝ) * Real.exp (T * I + 2 * B) := by simp
        _ ≤ (F.card : ℝ) * Real.exp (T * I + 2 * B) := by gcongr
    have hlo : Real.exp (T * I - 2 * B) ≤ flowPartitionSup g unitCircleCycle ϕ T δ :=
      (Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hbirk T _ basept_mem_cycle)).1])).trans
        ((flowFinitePartitionSum_singleton g ϕ T _).symm.trans_le
          (le_csSup ⟨_, fun _ ⟨E, ⟨hE, hs⟩, hEq⟩ ↦ hEq ▸ hub E hE hs⟩
            ⟨{puncturedPlaneBasept}, ⟨by simpa using basept_mem_cycle, by simp⟩, rfl⟩))
    have hhi : flowPartitionSup g unitCircleCycle ϕ T δ ≤ (F.card : ℝ) * Real.exp (T * I + 2 * B) :=
      csSup_le ⟨_, ⟨∅, ⟨by simp, by simp⟩, rfl⟩⟩ fun _ ⟨E, ⟨hE, hs⟩, hEq⟩ ↦ hEq ▸ hub E hE hs
    exact ⟨by
      rw [show I - 2 * B / T = (T * I - 2 * B) / T by field_simp [hT.ne']]
      exact div_le_div_of_nonneg_right
        ((Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) hlo)) hT.le, by
      rw [show I + C / T = (Real.log (F.card : ℝ) + (T * I + 2 * B)) / T by
        dsimp only [C]; field_simp [hT.ne']; ring]
      exact div_le_div_of_nonneg_right ((Real.log_le_log ((Real.exp_pos _).trans_le hlo) hhi).trans
        (by rw [Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp])) hT.le⟩
  let S : ℝ → ℝ := fun T₀ ↦ sSup (f '' Ici T₀)
  have hS_bd : ∀ T₀ : ℝ, 0 < T₀ → I ≤ S T₀ ∧ S T₀ ≤ I + C / T₀ := fun T₀ hT₀ ↦ by
    have hS_ub : ∀ r ∈ f '' Ici T₀, r ≤ I + C / T₀ := fun _ ⟨T, hT, hEq⟩ ↦
      hEq ▸ (hf_bd T (hT₀.trans_le hT)).2.trans
        (add_le_add_right (div_le_div_of_nonneg_left hC0 hT₀ hT) I)
    refine ⟨le_of_forall_pos_le_add fun ε hε ↦ ?_, csSup_le ⟨f T₀, T₀, le_rfl, rfl⟩ hS_ub⟩
    let T := max T₀ ((2 * B + 1) / ε); have hTpos : 0 < T := hT₀.trans_le (le_max_left _ _)
    have h2B : 2 * B / T ≤ ε := (div_le_iff₀ hTpos).mpr <| by
      nlinarith [le_max_right T₀ ((2 * B + 1) / ε), mul_div_cancel₀ (2 * B + 1) hε.ne']
    linarith [(hf_bd T hTpos).1, le_csSup ⟨I + C / T₀, hS_ub⟩ ⟨T, le_max_left _ _, rfl⟩]
  rw [flowPressureAt_def]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    (le_csInf ⟨S 1, 1, zero_lt_one, rfl⟩ fun _ ⟨T₀, hT₀, hEq⟩ ↦ hEq ▸ (hS_bd T₀ hT₀).1)
  let T₀ := (C + 1) / ε; have hT₀ : 0 < T₀ := div_pos (by linarith) hε
  have hle : sInf (S '' Ioi 0) ≤ S T₀ :=
    csInf_le ⟨I, fun _ ⟨t, ht, hEq⟩ ↦ hEq ▸ (hS_bd t ht).1⟩ ⟨T₀, hT₀, rfl⟩
  have hCε : C / T₀ ≤ ε := (div_le_iff₀ hT₀).mpr (by dsimp only [T₀]; field_simp [hε.ne']; linarith)
  change sInf (S '' Ioi 0) ≤ I + ε; linarith [(hS_bd T₀ hT₀).2]

/-- **Variational Principle on the Smooth Spiral Limit Cycle**: for every `α : ℝ` and every
observable `ϕ : puncturedPlane → ℝ` satisfying `IsMetricHolderOn α unitCircleCycle ϕ`, the Bowen
topological pressure of `unitPeriodSpiralFlow` on `unitCircleCycle` coincides with its
measure-theoretic variational pressure. -/
theorem flowTopologicalPressure_eq_flowMeasureVarPressure_unitPeriodSpiralFlow
    {α : ℝ} {ϕ : puncturedPlane → ℝ} (hϕ : IsMetricHolderOn α unitCircleCycle ϕ) :
    flowTopologicalPressure (fun t x ↦ unitPeriodSpiralFlow t x) unitCircleCycle ϕ =
      flowMeasureVarPressure (fun t x ↦ unitPeriodSpiralFlow t x) unitCircleCycle ϕ := by
  let g := fun t (x : puncturedPlane) ↦ unitPeriodSpiralFlow t x
  let ψ : UnitAddCircle → ℝ := ϕ ∘ unitCircleToCycle; let I : ℝ := ∫ z : UnitAddCircle, ψ z
  have : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩
  have : IsProbabilityMeasure cycleHaarMeasure := isProbabilityMeasure_cycleHaarMeasure
  have hΛ : MeasurableSet unitCircleCycle := isCompact_unitCircleCycle.isClosed.measurableSet
  have hψ_cont : Continuous ψ := hϕ.continuousOn.comp_continuous continuous_unitCircleToCycle
    fun z ↦ by rw [← range_unitCircleToCycle]; exact ⟨z, rfl⟩
  have hvar_eq : flowMeasureVarPressure g unitCircleCycle ϕ = I := by
    rw [flowMeasureVarPressure_eq_of_unique_measure
        ⟨inferInstance, mp_spiralFlow_cycleHaarMeasure, cycleHaarMeasure_compl_eq_zero,
          integrable_of_isMetricHolderOn hΛ hϕ cycleHaarMeasure_compl_eq_zero⟩
        (fun μ ⟨_, hinv, hsupp, _⟩ ↦ eq_cycleHaarMeasure_of_mp hinv hsupp),
      measureFreeEnergy_eq_integral_of_ae_eq_id ae_spiralFlow_one_eq_id,
      integral_congr_ae (ae_eq_indicator_of_measure_compl_eq_zero cycleHaarMeasure_compl_eq_zero ϕ),
      cycleHaarMeasure, integral_map continuous_unitCircleToCycle.measurable.aemeasurable
        (measurable_indicator_of_continuousOn hΛ hϕ.continuousOn).aestronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall fun z ↦
      Set.indicator_of_mem (by rw [← range_unitCircleToCycle]; exact ⟨z, rfl⟩) ϕ)
  obtain ⟨M_b, hM_b⟩ := isCompact_univ.exists_bound_of_continuousOn hψ_cont.continuousOn
  have hpres : ∀ δ : ℝ, 0 < δ → flowPressureAt g unitCircleCycle ϕ δ = I := fun δ hδ ↦
    flowPressureAt_unitPeriodSpiralFlow (le_max_right M_b 0) hδ fun T v hv ↦ by
      rw [← range_unitCircleToCycle] at hv; rcases hv with ⟨z, rfl⟩
      rw [show flowBirkhoffIntegral g ϕ T (unitCircleToCycle z) =
          flowBirkhoffIntegral unitCircleRotFlow ψ T z from intervalIntegral.integral_congr
            fun t _ ↦ congrArg ϕ (spiralFlow_unitCircleToCycle t z)]
      exact abs_flowBirkhoffIntegral_unitCircleRotFlow_sub_le hψ_cont
        (fun w ↦ (Real.norm_eq_abs (ψ w) ▸ hM_b w (mem_univ w)).trans (le_max_left M_b 0)) T z
  rw [hvar_eq, flowTopologicalPressure_def,
    show (flowPressureAt g unitCircleCycle ϕ) '' Ioi 0 = {I} by
      ext r; simp only [Set.mem_image, Set.mem_singleton_iff]
      exact ⟨fun ⟨δ, hδ, hr⟩ ↦ hr ▸ hpres δ hδ,
        fun hr ↦ ⟨1, zero_lt_one, (hpres 1 zero_lt_one).trans hr.symm⟩⟩, csSup_singleton]

/-! ### Sharpness Counterexamples for `trivialIdFlow` on `puncturedPlane` -/

/-- On `Dynamics.puncturedPlane`, the identity flow `trivialIdFlow` does not admit
`Dynamics.unitCircleCycle` as a hyperbolic flow basic set. -/
theorem not_isHyperbolicFlowBasicSet_trivialIdFlow_unitCircleCycle :
    ¬ IsHyperbolicFlowBasicSet
      (trivialIdFlow (E := EuclideanSpace ℝ (Fin 2)) (M := puncturedPlane))
      (fun _ ↦ 0) puncturedPlaneMetric unitCircleCycle :=
  not_isHyperbolicFlowBasicSet_trivialIdFlow puncturedPlaneMetric unitCircleCycle

/-- On `Dynamics.puncturedPlane`, the identity flow `trivialIdFlow` does not admit
`Dynamics.unitCircleCycle` as an Axiom A flow basic set. -/
theorem not_isAxiomAFlowBasicSet_trivialIdFlow_unitCircleCycle :
    ¬ IsAxiomAFlowBasicSet
      (trivialIdFlow (E := EuclideanSpace ℝ (Fin 2)) (M := puncturedPlane))
      (fun _ ↦ 0) puncturedPlaneMetric unitCircleCycle :=
  not_isAxiomAFlowBasicSet_trivialIdFlow puncturedPlaneMetric unitCircleCycle

/-- **Equilibrium-State Uniqueness Sharpness Counterexample**: dropping uniform hyperbolicity by
taking `trivialIdFlow` on `unitCircleCycle ⊂ puncturedPlane` with zero potential destroys
uniqueness of equilibrium states (both antipodal Dirac masses at `(1, 0)` and `(-1, 0)` attain
`flowMeasureVarPressure = 0`). -/
theorem not_existsUnique_equilibrium_trivialIdFlow_unitCircleCycle :
    ¬ ∃! μ : Measure puncturedPlane,
      μ ∈ flowInvariantProbMeasures
        (fun t x ↦ trivialIdFlow (E := EuclideanSpace ℝ (Fin 2)) (M := puncturedPlane) t x)
        unitCircleCycle 0 ∧
      measureFreeEnergy
        (trivialIdFlow (E := EuclideanSpace ℝ (Fin 2)) (M := puncturedPlane) 1) 0 μ =
        flowMeasureVarPressure
          (fun t x ↦ trivialIdFlow (E := EuclideanSpace ℝ (Fin 2)) (M := puncturedPlane) t x)
          unitCircleCycle 0 := by
  let g := fun t (x : puncturedPlane) ↦
    trivialIdFlow (E := EuclideanSpace ℝ (Fin 2)) (M := puncturedPlane) t x
  let q₀ : puncturedPlane := ⟨-puncturedPlaneBasept.1, neg_ne_zero.mpr puncturedPlaneBasept.2⟩
  have hq₀ : q₀ ∈ unitCircleCycle := by
    rw [mem_unitCircleCycle_iff]; simpa [q₀] using mem_unitCircleCycle_iff.mp basept_mem_cycle
  have hpq : puncturedPlaneBasept ≠ q₀ := fun h ↦ by
    have h0 := congrArg (fun x : puncturedPlane ↦ x.1 0) h
    simp only [q₀, PiLp.neg_apply, puncturedPlaneBasept_val_zero] at h0; norm_num at h0
  have hfe : ∀ μ ∈ flowInvariantProbMeasures g unitCircleCycle 0,
      measureFreeEnergy (g 1) 0 μ = 0 := fun μ ⟨_, _, _, _⟩ ↦ by
    simp [measureFreeEnergy_eq_integral_of_ae_eq_id (f := g 1) (Eventually.of_forall fun _ ↦ rfl)]
  have hdm : ∀ x ∈ unitCircleCycle,
      Measure.dirac x ∈ flowInvariantProbMeasures g unitCircleCycle 0 := fun x hx ↦
    ⟨inferInstance, fun _ ↦ MeasurePreserving.id _, by simp [hx], integrable_zero _ _ _⟩
  have hv0 : flowMeasureVarPressure g unitCircleCycle 0 = 0 := by
    rw [flowMeasureVarPressure_def,
      show (measureFreeEnergy (g 1) 0) '' flowInvariantProbMeasures g unitCircleCycle 0 = {0} by
        ext r; simp only [Set.mem_image, Set.mem_singleton_iff]
        exact ⟨fun ⟨μ, hμ, hr⟩ ↦ hr ▸ hfe μ hμ, fun hr ↦
          ⟨Measure.dirac puncturedPlaneBasept, hdm _ basept_mem_cycle,
            (hfe _ (hdm _ basept_mem_cycle)).trans hr.symm⟩⟩, csSup_singleton]
  rintro ⟨μ, -, huniq⟩
  have h10 := congrArg (fun ν : Measure puncturedPlane ↦ ν {puncturedPlaneBasept})
    ((huniq (Measure.dirac puncturedPlaneBasept)
      ⟨hdm _ basept_mem_cycle, hv0.symm ▸ hfe _ (hdm _ basept_mem_cycle)⟩).trans
      (huniq (Measure.dirac q₀) ⟨hdm q₀ hq₀, hv0.symm ▸ hfe _ (hdm q₀ hq₀)⟩).symm)
  simp [Measure.dirac_apply' _ (measurableSet_singleton _), hpq.symm] at h10

end Dynamics
