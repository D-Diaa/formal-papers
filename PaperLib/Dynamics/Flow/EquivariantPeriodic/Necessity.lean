module

public import PaperLib.Dynamics.Flow.EquivariantPeriodic.Basic

import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Complex.PlaneSeparation.Area
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Analysis.Contour.Winding.Number.Degree
import TauCeti.Analysis.Contour.Winding.UnboundedComponent
import TauCeti.Topology.JordanCurve.Interval

/-!
# Equivariant Periodic Solutions: Necessity of the $H/K$ Conditions

This module proves the necessity direction of the Golubitsky--Stewart $H/K$ theorem for
equivariant autonomous ODEs with finite symmetry groups over finite-dimensional real vector spaces,
formalized under standard Lean axioms.

## Main declarations
* `PaperLib.Dynamics.eq_of_hasDerivAt_locallyLipschitz`: global uniqueness of solutions to locally
  Lipschitz autonomous ODEs sharing an initial condition.
* `PaperLib.Dynamics.exists_minimal_period_pos`: existence of a minimal positive period for a
  non-constant continuous periodic function.
* `PaperLib.Dynamics.mem_spatialSymmetry_iff_apply_eq`: characterization of spatial symmetries by
  pointwise stabilization at any single time along a locally Lipschitz equivariant ODE solution.
* `PaperLib.Dynamics.mem_spatioTemporalSymmetry_iff_mem_range`,
  `PaperLib.Dynamics.mem_spatioTemporalSymmetry_iff_image_range_eq`: characterization of
  spatio-temporal symmetries by orbit invariance or hitting the orbit at $t = 0$.
* `PaperLib.Dynamics.hkConditions_iff_of_continuousLinearEquiv`,
  `PaperLib.Dynamics.EquivariantInnerSpace.hkConditions_iff`: equivariant invariance of
  `HKConditions`.
* `PaperLib.Dynamics.hkConditions_of_isPeriodicODESol`,
  `PaperLib.Dynamics.HasLocLipEquivariantPeriodicSolution.hkConditions`,
  `PaperLib.Dynamics.HasEquivariantPeriodicSolution.hkConditions`: necessity of `HKConditions` for
  locally Lipschitz and smooth equivariant periodic solutions.
-/

public section

namespace PaperLib.Dynamics

open scoped ComplexConjugate ENNReal Real

section UniquenessAndPeriod

/-- Two global solutions of an autonomous locally Lipschitz ODE agreeing at one time agree
everywhere. -/
theorem eq_of_hasDerivAt_locallyLipschitz {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : V → V} (hf : LocallyLipschitz f) {u v : ℝ → V}
    (hu : ∀ t : ℝ, HasDerivAt u (f (u t)) t) (hv : ∀ t : ℝ, HasDerivAt v (f (v t)) t)
    {t₀ : ℝ} (ht₀ : u t₀ = v t₀) : u = v := by
  let S : Set ℝ := {t : ℝ | u t = v t}
  have hu_cont : Continuous u := Differentiable.continuous fun t ↦ (hu t).differentiableAt
  have hv_cont : Continuous v := Differentiable.continuous fun t ↦ (hv t).differentiableAt
  have hS_closed : IsClosed S := isClosed_eq hu_cont hv_cont
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro t₁ ht₁
    obtain ⟨K, s, hs, hLip⟩ := hf (u t₁)
    have hev : u =ᶠ[nhds t₁] v := ODE_solution_unique_of_eventually
      (v := fun _ : ℝ ↦ f) (s := fun _ : ℝ ↦ s) (K := K)
      (Filter.Eventually.of_forall fun _ ↦ hLip)
      ((Filter.Eventually.of_forall hu).and (hu_cont.continuousAt.preimage_mem_nhds hs))
      ((Filter.Eventually.of_forall hv).and
        (hv_cont.continuousAt.preimage_mem_nhds (by rwa [← ht₁])))
      ht₁
    exact hev
  have hS_clopen : IsClopen S := ⟨hS_closed, hS_open⟩
  have hS_univ : S = Set.univ := hS_clopen.eq_univ ⟨t₀, ht₀⟩
  exact funext fun t ↦ Set.eq_univ_iff_forall.mp hS_univ t

/-- A non-constant continuous periodic function on `ℝ` admits a minimal positive period `T₀ > 0`
dividing every period. -/
theorem exists_minimal_period_pos {V : Type*} [TopologicalSpace V] [T2Space V]
    {x : ℝ → V} (hx : Continuous x) {T : ℝ} (hT : 0 < T) (hper : Function.Periodic x T)
    (hnc : ¬ ∀ t : ℝ, x t = x 0) :
    ∃ T₀ > 0, Function.Periodic x T₀ ∧ ∀ p : ℝ, Function.Periodic x p → ∃ q : ℤ, p = q * T₀ := by
  let P : Set ℝ := {p : ℝ | 0 < p ∧ Function.Periodic x p}
  have hPT : T ∈ P := ⟨hT, hper⟩
  have hP_ne : P.Nonempty := ⟨T, hPT⟩
  have hP_bdd : BddBelow P := ⟨0, fun _ hp ↦ hp.1.le⟩
  let T₀ : ℝ := sInf P
  have hT₀_nonneg : 0 ≤ T₀ := le_csInf hP_ne fun _ hp ↦ hp.1.le
  have hinv_tendsto : Filter.Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) Filter.atTop (nhds 0) := by
    have h0 := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp
      (Filter.tendsto_add_atTop_nat 1)
    simpa [Function.comp_def] using h0
  have hT₀_pos : 0 < T₀ := by
    by_contra hle
    have hT₀_zero : T₀ = 0 := le_antisymm (not_lt.mp hle) hT₀_nonneg
    have hex_seq : ∀ n : ℕ, ∃ p ∈ P, p < 1 / ((n : ℝ) + 1) := fun n ↦ by
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      exact exists_lt_of_csInf_lt hP_ne (by rw [show sInf P = T₀ from rfl, hT₀_zero]; exact hpos)
    choose p hpP hp_lt using hex_seq
    have hconst : ∀ t : ℝ, x t = x 0 := by
      intro t
      let k : ℕ → ℤ := fun n ↦ ⌊t / p n⌋
      let r : ℕ → ℝ := fun n ↦ t - (k n : ℝ) * p n
      have hr_nonneg : ∀ n : ℕ, 0 ≤ r n := fun n ↦ by
        have hpn : 0 < p n := (hpP n).1
        have hfloor : (k n : ℝ) ≤ t / p n := Int.floor_le (t / p n)
        have hmul : (k n : ℝ) * p n ≤ t := (le_div_iff₀ hpn).mp hfloor
        dsimp only [r]
        linarith
      have hr_lt : ∀ n : ℕ, r n < 1 / ((n : ℝ) + 1) := fun n ↦ by
        have hpn : 0 < p n := (hpP n).1
        have hfloor : t / p n < (k n : ℝ) + 1 := Int.lt_floor_add_one (t / p n)
        have hmul : t < ((k n : ℝ) + 1) * p n := (div_lt_iff₀ hpn).mp hfloor
        have hr_lt_p : r n < p n := by
          dsimp only [r]
          linarith
        exact hr_lt_p.trans (hp_lt n)
      have hr_tendsto : Filter.Tendsto r Filter.atTop (nhds 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv_tendsto
          hr_nonneg fun n ↦ (hr_lt n).le
      have hxr_tendsto : Filter.Tendsto (fun n ↦ x (r n)) Filter.atTop (nhds (x 0)) :=
        (hx.tendsto 0).comp hr_tendsto
      have hxr_eq : ∀ n : ℕ, x (r n) = x t := fun n ↦ by
        dsimp only [r]
        exact (hpP n).2.sub_int_mul_eq (k n)
      simp_rw [hxr_eq] at hxr_tendsto
      exact tendsto_const_nhds_iff.mp hxr_tendsto
    exact hnc hconst
  have hT₀_per : Function.Periodic x T₀ := by
    have hex_seq : ∀ n : ℕ, ∃ p ∈ P, p < T₀ + 1 / ((n : ℝ) + 1) := fun n ↦ by
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      exact exists_lt_of_csInf_lt hP_ne (by linarith)
    choose p hpP hp_lt using hex_seq
    have hp_ge : ∀ n : ℕ, T₀ ≤ p n := fun n ↦ csInf_le hP_bdd (hpP n)
    have hp_tendsto : Filter.Tendsto p Filter.atTop (nhds T₀) := by
      have h0 : Filter.Tendsto (fun n : ℕ ↦ T₀ + 1 / ((n : ℝ) + 1)) Filter.atTop (nhds T₀) := by
        simpa using tendsto_const_nhds.add hinv_tendsto
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 hp_ge
        fun n ↦ (hp_lt n).le
    intro t
    have h1 : Filter.Tendsto (fun n ↦ x (t + p n)) Filter.atTop (nhds (x (t + T₀))) :=
      (hx.tendsto (t + T₀)).comp (tendsto_const_nhds.add hp_tendsto)
    have h2 : ∀ n : ℕ, x (t + p n) = x t := fun n ↦ (hpP n).2 t
    simp_rw [h2] at h1
    exact (tendsto_const_nhds_iff.mp h1).symm
  refine ⟨T₀, hT₀_pos, hT₀_per, fun p hp ↦ ?_⟩
  let q : ℤ := ⌊p / T₀⌋
  let r : ℝ := p - (q : ℝ) * T₀
  have hr_nonneg : 0 ≤ r := by
    have hmul : (q : ℝ) * T₀ ≤ p := (le_div_iff₀ hT₀_pos).mp (Int.floor_le (p / T₀))
    dsimp only [r]
    linarith
  have hr_lt : r < T₀ := by
    have hmul : p < ((q : ℝ) + 1) * T₀ := (div_lt_iff₀ hT₀_pos).mp (Int.lt_floor_add_one (p / T₀))
    dsimp only [r]
    linarith
  have hr_per : Function.Periodic x r := hp.sub_period (hT₀_per.int_mul q)
  have hr_zero : r = 0 := by
    by_contra hr_ne
    have hr_pos : 0 < r := lt_of_le_of_ne hr_nonneg (Ne.symm hr_ne)
    have hle : T₀ ≤ r := csInf_le hP_bdd ⟨hr_pos, hr_per⟩
    linarith
  refine ⟨q, ?_⟩
  dsimp only [r] at hr_zero
  linarith

end UniquenessAndPeriod

section SymmetriesCharacterization

/-- Along a trajectory of a locally Lipschitz `ρ`-equivariant ODE, `γ` fixes `x t₀` at a single
time `t₀` if and only if `γ` belongs to the spatial symmetry group `spatialSymmetry ρ x`. -/
theorem mem_spatialSymmetry_iff_apply_eq {Γ V : Type*} [Group Γ]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {ρ : Representation ℝ Γ V} {f : V → V} (hf : LocallyLipschitz f) (heq : IsRepEquivariant ρ f)
    {x : ℝ → V} (hx : ∀ t : ℝ, HasDerivAt x (f (x t)) t) (γ : Γ) (t₀ : ℝ) :
    ρ γ (x t₀) = x t₀ ↔ γ ∈ spatialSymmetry ρ x := by
  constructor
  · intro hfix
    have hderiv : ∀ t : ℝ, HasDerivAt (fun s ↦ ρ γ (x s)) (f (ρ γ (x t))) t := fun t ↦ by
      have h1 := (LinearMap.toContinuousLinearMap (ρ γ)).hasFDerivAt.comp_hasDerivAt t (hx t)
      change HasDerivAt (fun s ↦ ρ γ (x s)) (ρ γ (f (x t))) t at h1
      rwa [← (isRepEquivariant_iff ρ f).mp heq γ (x t)] at h1
    have hfun := eq_of_hasDerivAt_locallyLipschitz hf hderiv hx hfix
    exact (mem_spatialSymmetry_iff ρ x γ).mpr fun t ↦ congrFun hfun t
  · intro hγ
    exact (mem_spatialSymmetry_iff ρ x γ).mp hγ t₀

/-- Along a trajectory of a locally Lipschitz `ρ`-equivariant ODE, `γ` is a spatio-temporal
symmetry if and only if `ρ γ (x t₀)` lies in `Set.range x` for any `t₀`. -/
theorem mem_spatioTemporalSymmetry_iff_mem_range_at {Γ V : Type*} [Group Γ]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {ρ : Representation ℝ Γ V} {f : V → V} (hf : LocallyLipschitz f) (heq : IsRepEquivariant ρ f)
    {x : ℝ → V} (hx : ∀ t : ℝ, HasDerivAt x (f (x t)) t) (γ : Γ) (t₀ : ℝ) :
    γ ∈ spatioTemporalSymmetry ρ x ↔ ρ γ (x t₀) ∈ Set.range x := by
  constructor
  · intro hγ
    obtain ⟨θ, hθ⟩ := (mem_spatioTemporalSymmetry_iff ρ x γ).mp hγ
    exact ⟨t₀ + θ, (hθ t₀).symm⟩
  · rintro ⟨t₁, ht₁⟩
    let θ : ℝ := t₁ - t₀
    have hderiv₁ : ∀ t : ℝ, HasDerivAt (fun s ↦ ρ γ (x s)) (f (ρ γ (x t))) t := fun t ↦ by
      have h1 := (LinearMap.toContinuousLinearMap (ρ γ)).hasFDerivAt.comp_hasDerivAt t (hx t)
      change HasDerivAt (fun s ↦ ρ γ (x s)) (ρ γ (f (x t))) t at h1
      rwa [← (isRepEquivariant_iff ρ f).mp heq γ (x t)] at h1
    have hderiv₂ : ∀ t : ℝ, HasDerivAt (fun s ↦ x (s + θ)) (f (x (t + θ))) t := fun t ↦ by
      have hadd : HasDerivAt (fun s : ℝ ↦ s + θ) 1 t := (hasDerivAt_id t).add_const θ
      simpa [Function.comp_def] using HasDerivAt.scomp t (hx (t + θ)) hadd
    have hinit : ρ γ (x t₀) = x (t₀ + θ) := by
      rw [← ht₁]
      congr 1
      dsimp only [θ]
      ring
    have hfun := eq_of_hasDerivAt_locallyLipschitz hf hderiv₁ hderiv₂ hinit
    exact (mem_spatioTemporalSymmetry_iff ρ x γ).mpr ⟨θ, fun t ↦ congrFun hfun t⟩

/-- Along a trajectory of a locally Lipschitz `ρ`-equivariant ODE, `γ` is a spatio-temporal
symmetry if and only if `ρ γ (x 0) ∈ Set.range x`. -/
theorem mem_spatioTemporalSymmetry_iff_mem_range {Γ V : Type*} [Group Γ]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {ρ : Representation ℝ Γ V} {f : V → V} (hf : LocallyLipschitz f) (heq : IsRepEquivariant ρ f)
    {x : ℝ → V} (hx : ∀ t : ℝ, HasDerivAt x (f (x t)) t) (γ : Γ) :
    γ ∈ spatioTemporalSymmetry ρ x ↔ ρ γ (x 0) ∈ Set.range x :=
  mem_spatioTemporalSymmetry_iff_mem_range_at hf heq hx γ 0

/-- Along a trajectory of a locally Lipschitz `ρ`-equivariant ODE, `γ` is a spatio-temporal
symmetry if and only if `ρ γ` preserves `Set.range x` setwise. -/
theorem mem_spatioTemporalSymmetry_iff_image_range_eq {Γ V : Type*} [Group Γ]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {ρ : Representation ℝ Γ V} {f : V → V} (hf : LocallyLipschitz f) (heq : IsRepEquivariant ρ f)
    {x : ℝ → V} (hx : ∀ t : ℝ, HasDerivAt x (f (x t)) t) (γ : Γ) :
    γ ∈ spatioTemporalSymmetry ρ x ↔ (fun v ↦ ρ γ v) '' Set.range x = Set.range x := by
  constructor
  · intro hγ
    obtain ⟨θ, hθ⟩ := (mem_spatioTemporalSymmetry_iff ρ x γ).mp hγ
    ext v
    constructor
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      exact ⟨t + θ, (hθ t).symm⟩
    · rintro ⟨t, rfl⟩
      refine ⟨x (t - θ), ⟨t - θ, rfl⟩, ?_⟩
      dsimp only
      rw [hθ (t - θ), sub_add_cancel]
  · intro himg
    refine (mem_spatioTemporalSymmetry_iff_mem_range hf heq hx γ).mpr ?_
    rw [← himg]
    exact Set.mem_image_of_mem _ ⟨0, rfl⟩

end SymmetriesCharacterization

section HKTransport

private lemma hkConditions_of_continuousLinearEquiv {Γ V W : Type*} [Group Γ]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {ρ : Representation ℝ Γ V} {ρ' : Representation ℝ Γ W} (e : V ≃L[ℝ] W)
    (he : ∀ (γ : Γ) (x : V), e (ρ γ x) = ρ' γ (e x)) {K H : Subgroup Γ}
    (h : HKConditions ρ K H) : HKConditions ρ' K H := by
  have he_symm : ∀ (γ : Γ) (y : W), e.symm (ρ' γ y) = ρ γ (e.symm y) := fun γ y ↦ by
    apply e.injective
    simp [he]
  rcases (hkConditions_iff ρ K H).mp h with ⟨hKH, hcyc, hiso, hdim2, hdim2_eq, x₀, hx₀, hfix_cc⟩
  have eFix : fixedSubspace ρ K ≃ₗ[ℝ] fixedSubspace ρ' K :=
    { toFun := fun v ↦ ⟨e v.1, (mem_fixedSubspace_iff ρ' K (e v.1)).mpr fun γ hγ ↦ by
        rw [← he, (mem_fixedSubspace_iff ρ K v.1).mp v.2 γ hγ]⟩
      invFun := fun w ↦ ⟨e.symm w.1, (mem_fixedSubspace_iff ρ K (e.symm w.1)).mpr fun γ hγ ↦ by
        rw [← he_symm, (mem_fixedSubspace_iff ρ' K w.1).mp w.2 γ hγ]⟩
      map_add' := fun _ _ ↦ Subtype.ext (e.map_add _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (e.map_smul _ _)
      left_inv := fun v ↦ Subtype.ext (e.symm_apply_apply v.1)
      right_inv := fun w ↦ Subtype.ext (e.apply_symm_apply w.1) }
  refine (hkConditions_iff ρ' K H).mpr ⟨hKH, hcyc, ?_, ?_, ?_, e x₀, ?_, ?_⟩
  · rw [isIsotropySubgroup_def] at hiso ⊢
    obtain ⟨x, hx⟩ := hiso
    refine ⟨e x, fun γ ↦ ?_⟩
    rw [← he, e.injective.eq_iff, hx γ]
  · rw [← eFix.finrank_eq]
    exact hdim2
  · intro hσdim
    exact hdim2_eq (eFix.finrank_eq.trans hσdim)
  · refine ⟨(mem_fixedSubspaceSet_iff ρ' K (e x₀)).mpr fun γ hγ ↦ ?_, ?_⟩
    · rw [← he, (mem_fixedSubspaceSet_iff ρ K x₀).mp hx₀.1 γ hγ]
    · intro hs
      rw [mem_singularSet_iff] at hs
      apply hx₀.2
      rw [mem_singularSet_iff]
      refine ⟨(mem_fixedSubspaceSet_iff ρ K x₀).mp hx₀.1, ?_⟩
      obtain ⟨_, γ, hγK, hγfix⟩ := hs
      rw [← he, e.injective.eq_iff] at hγfix
      exact ⟨γ, hγK, hγfix⟩
  · intro h hh
    have himg_reg : (e.toHomeomorph) '' (fixedSubspaceSet ρ K \ singularSet ρ K) =
        fixedSubspaceSet ρ' K \ singularSet ρ' K := by
      ext y
      constructor
      · rintro ⟨x, ⟨hxfix, hxns⟩, rfl⟩
        refine ⟨(mem_fixedSubspaceSet_iff ρ' K (e x)).mpr fun γ hγ ↦ ?_, fun hs ↦ hxns ?_⟩
        · rw [← he, (mem_fixedSubspaceSet_iff ρ K x).mp hxfix γ hγ]
        · rw [mem_singularSet_iff] at hs ⊢
          refine ⟨(mem_fixedSubspaceSet_iff ρ K x).mp hxfix, ?_⟩
          obtain ⟨_, γ, hγK, hγfix⟩ := hs
          change ρ' γ (e x) = e x at hγfix
          rw [← he, e.injective.eq_iff] at hγfix
          exact ⟨γ, hγK, hγfix⟩
      · rintro ⟨hyfix, hyns⟩
        refine ⟨e.symm y, ⟨(mem_fixedSubspaceSet_iff ρ K (e.symm y)).mpr fun γ hγ ↦ ?_,
          fun hs ↦ hyns ?_⟩, e.apply_symm_apply y⟩
        · rw [← he_symm, (mem_fixedSubspaceSet_iff ρ' K y).mp hyfix γ hγ]
        · rw [mem_singularSet_iff] at hs ⊢
          refine ⟨(mem_fixedSubspaceSet_iff ρ' K y).mp hyfix, ?_⟩
          obtain ⟨_, γ, hγK, hγfix⟩ := hs
          refine ⟨γ, hγK, e.symm.injective ?_⟩
          rw [he_symm]
          exact hγfix
    have hcc := e.toHomeomorph.image_connectedComponentIn hx₀
    change (e.toHomeomorph) '' connectedComponentIn (fixedSubspaceSet ρ K \ singularSet ρ K) x₀ =
      connectedComponentIn
        ((e.toHomeomorph) '' (fixedSubspaceSet ρ K \ singularSet ρ K)) (e x₀) at hcc
    rw [himg_reg] at hcc
    rw [← hcc]
    have hcomm : (fun y ↦ ρ' h y) '' ((e.toHomeomorph) ''
        connectedComponentIn (fixedSubspaceSet ρ K \ singularSet ρ K) x₀) =
        (e.toHomeomorph) '' ((fun y ↦ ρ h y) ''
          connectedComponentIn (fixedSubspaceSet ρ K \ singularSet ρ K) x₀) := by
      ext y
      simp only [Set.mem_image, ContinuousLinearEquiv.coe_toHomeomorph]
      constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        exact ⟨ρ h z, ⟨z, hz, rfl⟩, he h z⟩
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        exact ⟨e z, ⟨z, hz, rfl⟩, (he h z).symm⟩
    rw [hcomm, hfix_cc h hh]

/-- Invariance of `HKConditions` across an intertwining continuous linear equivalence. -/
theorem hkConditions_iff_of_continuousLinearEquiv {Γ V W : Type*} [Group Γ]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {ρ : Representation ℝ Γ V} {ρ' : Representation ℝ Γ W} (e : V ≃L[ℝ] W)
    (he : ∀ (γ : Γ) (x : V), e (ρ γ x) = ρ' γ (e x)) (K H : Subgroup Γ) :
    HKConditions ρ K H ↔ HKConditions ρ' K H :=
  ⟨hkConditions_of_continuousLinearEquiv e he,
    hkConditions_of_continuousLinearEquiv e.symm fun γ y ↦ by
      apply e.injective
      simp [he]⟩

/-- Transfer of `HKConditions` between `V` and an `EquivariantInnerSpace`. -/
theorem EquivariantInnerSpace.hkConditions_iff {Γ V : Type*} [Group Γ]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {ρ : Representation ℝ Γ V}
    (m : EquivariantInnerSpace ρ) (K H : Subgroup Γ) :
    HKConditions ρ K H ↔ HKConditions m.rep K H :=
  hkConditions_iff_of_continuousLinearEquiv m.equiv m.equiv_apply K H

end HKTransport

section NecessityProof

private lemma normalizer_of_subgroupOf_normal {Γ : Type*} [Group Γ] {K H : Subgroup Γ}
    (hKH : K ≤ H) [hn : (K.subgroupOf H).Normal] {h : Γ} (hh : h ∈ H) :
    h ∈ Subgroup.normalizer (K : Set Γ) := by
  rw [Subgroup.mem_normalizer_iff]
  intro k
  constructor
  · intro hk
    have hkH : k ∈ H := hKH hk
    have hmem : (⟨h, hh⟩ : H) * ⟨k, hkH⟩ * (⟨h, hh⟩ : H)⁻¹ ∈ K.subgroupOf H :=
      hn.conj_mem ⟨k, hkH⟩ hk ⟨h, hh⟩
    exact hmem
  · intro hk
    have hkH : h * k * h⁻¹ ∈ H := hKH hk
    have hmem : (⟨h, hh⟩ : H)⁻¹ * ⟨h * k * h⁻¹, hkH⟩ * ((⟨h, hh⟩ : H)⁻¹)⁻¹ ∈ K.subgroupOf H :=
      hn.conj_mem ⟨h * k * h⁻¹, hkH⟩ hk ((⟨h, hh⟩ : H)⁻¹)
    rw [inv_inv] at hmem
    change (h⁻¹ * (h * k * h⁻¹) * h) ∈ K at hmem
    rwa [show h⁻¹ * (h * k * h⁻¹) * h = k by group] at hmem

private lemma isCyclic_of_phase_hom {Γ V : Type*} [Group Γ] [Finite Γ]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ρ : Representation ℝ Γ V} {x : ℝ → V} {T₀ : ℝ} (hT₀ : 0 < T₀)
    (hT₀_per : Function.Periodic x T₀)
    (hT₀_min : ∀ p : ℝ, Function.Periodic x p → ∃ q : ℤ, p = q * T₀) :
    ∃ _ : ((spatialSymmetry ρ x).subgroupOf (spatioTemporalSymmetry ρ x)).Normal,
      IsCyclic ((spatioTemporalSymmetry ρ x) ⧸
        (spatialSymmetry ρ x).subgroupOf (spatioTemporalSymmetry ρ x)) := by
  classical
  let K := spatialSymmetry ρ x
  let H := spatioTemporalSymmetry ρ x
  have hper_diff : ∀ (γ : Γ) (θ₁ θ₂ : ℝ),
      (∀ t : ℝ, ρ γ (x t) = x (t + θ₁)) → (∀ t : ℝ, ρ γ (x t) = x (t + θ₂)) →
        Circle.exp (2 * π * θ₁ / T₀) = Circle.exp (2 * π * θ₂ / T₀) := by
    intro γ θ₁ θ₂ h₁ h₂
    have hper : Function.Periodic x (θ₁ - θ₂) := fun t ↦ by
      have ht := (h₁ (t - θ₂)).symm.trans (h₂ (t - θ₂))
      rw [sub_add_cancel] at ht
      rwa [show t - θ₂ + θ₁ = t + (θ₁ - θ₂) by ring] at ht
    obtain ⟨q, hq⟩ := hT₀_min (θ₁ - θ₂) hper
    rw [Circle.exp_eq_exp]
    refine ⟨q, ?_⟩
    have hθ₁ : θ₁ = θ₂ + q * T₀ := by linarith
    rw [hθ₁]
    field_simp [hT₀.ne']
  let θ_of : H → ℝ := fun h ↦ Classical.choose ((mem_spatioTemporalSymmetry_iff ρ x h.1).mp h.2)
  have hθ_of : ∀ h : H, ∀ t : ℝ, ρ h.1 (x t) = x (t + θ_of h) :=
    fun h ↦ Classical.choose_spec ((mem_spatioTemporalSymmetry_iff ρ x h.1).mp h.2)
  let Θ : H →* Circle :=
    { toFun := fun h ↦ Circle.exp (2 * π * θ_of h / T₀)
      map_one' := by
        have h0 : ∀ t : ℝ, ρ (1 : H).1 (x t) = x (t + 0) := fun t ↦ by simp
        rw [hper_diff (1 : H).1 (θ_of 1) 0 (hθ_of 1) h0]
        simp
      map_mul' := fun h₁ h₂ ↦ by
        have hsum : ∀ t : ℝ, ρ (h₁ * h₂).1 (x t) = x (t + (θ_of h₁ + θ_of h₂)) := fun t ↦ by
          change ρ (h₁.1 * h₂.1) (x t) = x (t + (θ_of h₁ + θ_of h₂))
          rw [map_mul, mul_apply_eq_comp, hθ_of h₂ t, hθ_of h₁ (t + θ_of h₂), add_assoc,
            add_comm (θ_of h₂) (θ_of h₁)]
        rw [hper_diff (h₁ * h₂).1 (θ_of (h₁ * h₂)) (θ_of h₁ + θ_of h₂) (hθ_of (h₁ * h₂)) hsum]
        rw [← Circle.exp_add]
        congr 1
        ring }
  have hker : K.subgroupOf H = MonoidHom.ker Θ := by
    ext h
    rw [Subgroup.mem_subgroupOf, MonoidHom.mem_ker]
    constructor
    · intro hhK
      have h0 : ∀ t : ℝ, ρ h.1 (x t) = x (t + 0) := fun t ↦ by
        simpa using (mem_spatialSymmetry_iff ρ x h.1).mp hhK t
      change Circle.exp (2 * π * θ_of h / T₀) = 1
      rw [hper_diff h.1 (θ_of h) 0 (hθ_of h) h0]
      simp
    · intro hmem
      change Circle.exp (2 * π * θ_of h / T₀) = 1 at hmem
      obtain ⟨q, hq⟩ := Circle.exp_eq_one.mp hmem
      have hmul : 2 * π * θ_of h = q * (2 * π) * T₀ := (div_eq_iff hT₀.ne').mp hq
      have h2pi : (2 * π : ℝ) ≠ 0 := by positivity
      have hq' : θ_of h = q * T₀ := mul_left_cancel₀ h2pi (by linear_combination hmul)
      refine (mem_spatialSymmetry_iff ρ x h.1).mpr fun t ↦ ?_
      rw [hθ_of h t, hq']
      exact hT₀_per.int_mul q t
  have hnorm : (K.subgroupOf H).Normal := by
    rw [hker]
    infer_instance
  refine ⟨hnorm, ?_⟩
  let iso : H ⧸ K.subgroupOf H ≃* H ⧸ MonoidHom.ker Θ :=
    QuotientGroup.quotientMulEquivOfEq hker
  let toComplex : Circle →* ℂ :=
    { toFun := Subtype.val
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  let injHom : H ⧸ K.subgroupOf H →* ℂ :=
    (toComplex.comp (QuotientGroup.kerLift Θ)).comp iso.toMonoidHom
  have hinj : Function.Injective injHom :=
    (Subtype.val_injective.comp (QuotientGroup.kerLift_injective Θ)).comp iso.injective
  exact isCyclic_of_injective_ringHom injHom hinj

private lemma finrank_fixedSubspace_ge_two {Γ V : Type*} [Group Γ]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {ρ : Representation ℝ Γ V} {f : V → V} {x : ℝ → V} {T₀ : ℝ}
    (hf : LocallyLipschitz f) (hderiv : ∀ t : ℝ, HasDerivAt x (f (x t)) t)
    (hT₀ : 0 < T₀) (hT₀_per : Function.Periodic x T₀) (hnc : ¬ ∀ t : ℝ, x t = x 0)
    (hx_fix : ∀ t : ℝ, x t ∈ fixedSubspace ρ (spatialSymmetry ρ x)) :
    2 ≤ Module.finrank ℝ (fixedSubspace ρ (spatialSymmetry ρ x)) := by
  by_contra hlt
  have hle1 : Module.finrank ℝ (fixedSubspace ρ (spatialSymmetry ρ x)) ≤ 1 := by omega
  rcases Nat.lt_or_eq_of_le hle1 with h0 | h1
  · have hrank0 : Module.finrank ℝ (fixedSubspace ρ (spatialSymmetry ρ x)) = 0 := by omega
    have hbot : fixedSubspace ρ (spatialSymmetry ρ x) = ⊥ := Submodule.finrank_eq_zero.mp hrank0
    have hx0 : ∀ t : ℝ, x t = 0 := fun t ↦ by
      have ht := hx_fix t
      rwa [hbot, Submodule.mem_bot] at ht
    exact hnc fun t ↦ by rw [hx0 t, hx0 0]
  · obtain ⟨e₀, he₀_ne, he₀_span⟩ := finrank_eq_one_iff'.mp h1
    let e : V := e₀.1
    have he_ne : e ≠ 0 := fun he0 ↦ he₀_ne (Subtype.ext he0)
    let ℓ : V →L[ℝ] ℝ := (1 / ‖e‖ ^ 2) • innerSL ℝ e
    have hℓ_smul : ∀ v ∈ fixedSubspace ρ (spatialSymmetry ρ x), ℓ v • e = v := by
      intro v hv
      obtain ⟨c, hc⟩ := he₀_span ⟨v, hv⟩
      have hcv : c • e = v := congrArg Subtype.val hc
      have hesq : (‖e‖ ^ 2 : ℝ) ≠ 0 := by positivity
      have hℓv : ℓ v = c := by
        dsimp only [ℓ]
        rw [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, ← hcv,
          inner_smul_right, real_inner_self_eq_norm_sq, smul_eq_mul]
        field_simp
      rw [hℓv, hcv]
    let u : ℝ → ℝ := fun t ↦ ℓ (x t)
    let φ : ℝ → ℝ := fun s ↦ ℓ (f (s • e))
    have hu_cont : Continuous u := ℓ.continuous.comp (Differentiable.continuous fun t ↦
      (hderiv t).differentiableAt)
    have hu_deriv : ∀ t : ℝ, HasDerivAt u (φ (u t)) t := fun t ↦ by
      have h1 := ℓ.hasFDerivAt.comp_hasDerivAt t (hderiv t)
      change HasDerivAt u (ℓ (f (x t))) t at h1
      rwa [← hℓ_smul (x t) (hx_fix t)] at h1
    have hφ_lip : LocallyLipschitz φ := by
      have hsmul : LocallyLipschitz (fun s : ℝ ↦ s • e) :=
        (ContinuousLinearMap.toSpanSingleton ℝ e).lipschitzWith.locallyLipschitz
      exact (ℓ.lipschitzWith.locallyLipschitz).comp (hf.comp hsmul)
    have hu_eq : u 0 = u T₀ := by
      dsimp only [u]
      rw [hT₀_per.eq]
    obtain ⟨tstar, -, htstar⟩ := exists_hasDerivAt_eq_zero hT₀ hu_cont.continuousOn hu_eq
      fun t _ ↦ hu_deriv t
    let v : ℝ → ℝ := fun _ ↦ u tstar
    have hv_deriv : ∀ t : ℝ, HasDerivAt v (φ (v t)) t := fun t ↦ by
      have h0 : HasDerivAt v 0 t := hasDerivAt_const t (u tstar)
      rwa [show (0 : ℝ) = φ (v t) from htstar.symm] at h0
    have huv : u = v := eq_of_hasDerivAt_locallyLipschitz hφ_lip hu_deriv hv_deriv rfl
    exact hnc fun t ↦ by
      rw [← hℓ_smul (x t) (hx_fix t), ← hℓ_smul (x 0) (hx_fix 0)]
      have ht := congrFun huv t
      have h0 := congrFun huv 0
      dsimp only [u, v] at ht h0
      rw [ht, h0]

private lemma line_eq_ker_inner_I_mul {w₀ : ℂ} (hw₀ : w₀ ≠ 0) (z : ℂ) :
    inner ℝ (Complex.I * w₀) z = 0 ↔ ∃ r : ℝ, z = (r : ℂ) * w₀ := by
  have hnorm_pos : (0 : ℝ) < w₀.re ^ 2 + w₀.im ^ 2 := by
    rw [sq, sq, ← Complex.normSq_apply]
    exact Complex.normSq_pos.mpr hw₀
  have hinner : inner ℝ (Complex.I * w₀) z = w₀.re * z.im - w₀.im * z.re := by
    simp only [Complex.inner, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.I_re, Complex.I_im]
    ring
  rw [hinner]
  constructor
  · intro him
    refine ⟨(w₀.re * z.re + w₀.im * z.im) / (w₀.re ^ 2 + w₀.im ^ 2), ?_⟩
    apply Complex.ext <;> simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    · field_simp [hnorm_pos.ne']
      linear_combination -w₀.im * him
    · field_simp [hnorm_pos.ne']
      linear_combination w₀.re * him
  · rintro ⟨r, rfl⟩
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, add_zero]
    ring

private lemma volume_sdiff_lt_of_subset_filledHull_sdiff {A B : Set ℂ}
    (hA : TauCeti.IsJordanCurve A) (hB : TauCeti.IsJordanCurve B)
    (hAB : A ⊆ TauCeti.filledHull B \ B) :
    MeasureTheory.volume (TauCeti.filledHull A \ A) <
      MeasureTheory.volume (TauCeti.filledHull B \ B) := by
  have hrank : (1 : Cardinal) < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    exact Cardinal.one_lt_two
  have hcompl_conn : IsConnected (TauCeti.filledHull B)ᶜ :=
    TauCeti.isConnected_compl_filledHull hrank hB.isCompact.isBounded
  have hcompl_unbdd : ¬ Bornology.IsBounded (TauCeti.filledHull B)ᶜ := fun hb ↦
    NormedSpace.unbounded_univ ℝ ℂ
      (by simpa using hb.union (TauCeti.isBounded_filledHull.mpr hB.isCompact.isBounded))
  have hcompl_disj : Disjoint (TauCeti.filledHull B)ᶜ A := by
    rw [Set.disjoint_left]
    intro z hz hzA
    exact hz (hAB hzA).1
  have hcompl_sub : (TauCeti.filledHull B)ᶜ ⊆ (TauCeti.filledHull A)ᶜ := by
    intro z hz hzA
    have hsub := hcompl_conn.isPreconnected.subset_filledHull hcompl_disj ⟨z, hz, hzA⟩
    exact hcompl_unbdd ((TauCeti.isBounded_filledHull.mpr hA.isCompact.isBounded).subset hsub)
  have hhull_sub : TauCeti.filledHull A ⊆ TauCeti.filledHull B :=
    Set.compl_subset_compl.mp hcompl_sub
  have hA_open : IsOpen (TauCeti.filledHull A \ A) := hA.isClosed.isOpen_filledHull_sdiff
  have hdisj_B : Disjoint (TauCeti.filledHull A \ A) B :=
    hB.disjoint_of_isOpen_of_subset_filledHull hA_open (Set.sdiff_subset.trans hhull_sub)
  have hsdiff_sub : TauCeti.filledHull A \ A ⊆ TauCeti.filledHull B \ B :=
    fun z hz ↦ ⟨hhull_sub hz.1, Set.disjoint_left.mp hdisj_B hz⟩
  let U : Set ℂ := (TauCeti.filledHull B \ B) ∩ (TauCeti.filledHull A)ᶜ
  have hU_open : IsOpen U :=
    hB.isClosed.isOpen_filledHull_sdiff.inter hA.isClosed.isClosed_filledHull.isOpen_compl
  have hU_ne : U.Nonempty := by
    obtain ⟨q, hqA⟩ := hA.nonempty
    have hq_fr : q ∈ frontier (TauCeti.filledHull A) := by
      rwa [hA.frontier_filledHull]
    have hq_cl : q ∈ closure (TauCeti.filledHull A)ᶜ :=
      (frontier_eq_closure_inter_closure.subset hq_fr).2
    rw [mem_closure_iff] at hq_cl
    obtain ⟨u, huB, huA⟩ := hq_cl (TauCeti.filledHull B \ B)
      hB.isClosed.isOpen_filledHull_sdiff (hAB hqA)
    exact ⟨u, huB, huA⟩
  have hU_pos : 0 < MeasureTheory.volume U := hU_open.measure_pos MeasureTheory.volume hU_ne
  have hU_disj : Disjoint (TauCeti.filledHull A \ A) U := by
    rw [Set.disjoint_left]
    intro z hzA hzU
    exact hzU.2 hzA.1
  have hunion_sub : (TauCeti.filledHull A \ A) ∪ U ⊆ TauCeti.filledHull B \ B :=
    Set.union_subset hsdiff_sub Set.inter_subset_left
  have hle : MeasureTheory.volume (TauCeti.filledHull A \ A) + MeasureTheory.volume U ≤
      MeasureTheory.volume (TauCeti.filledHull B \ B) := by
    calc
      MeasureTheory.volume (TauCeti.filledHull A \ A) + MeasureTheory.volume U
          = MeasureTheory.volume ((TauCeti.filledHull A \ A) ∪ U) :=
        (MeasureTheory.measure_union hU_disj hU_open.measurableSet).symm
      _ ≤ MeasureTheory.volume (TauCeti.filledHull B \ B) :=
        MeasureTheory.measure_mono hunion_sub
  have hlt_top : MeasureTheory.volume (TauCeti.filledHull B \ B) < ⊤ :=
    hB.measure_filledHull_sdiff_lt_top
  have hA_lt_top : MeasureTheory.volume (TauCeti.filledHull A \ A) < ⊤ :=
    (MeasureTheory.measure_mono hsdiff_sub).trans_lt hlt_top
  exact (ENNReal.lt_add_right hA_lt_top.ne hU_pos.ne').trans_le hle

private lemma dim_two_normalizer_eq {Γ V : Type*} [Group Γ] [Finite Γ]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {ρ : Representation ℝ Γ V} (hisom : ∀ γ : Γ, Isometry (ρ γ))
    {f : V → V} (hf : LocallyLipschitz f) (heq : IsRepEquivariant ρ f)
    {x : ℝ → V} (hderiv : ∀ t : ℝ, HasDerivAt x (f (x t)) t)
    {T₀ : ℝ} (hT₀ : 0 < T₀) (hT₀_per : Function.Periodic x T₀)
    (hT₀_min : ∀ p : ℝ, Function.Periodic x p → ∃ q : ℤ, p = q * T₀)
    (hx_reg : ∀ t : ℝ, x t ∈ fixedSubspaceSet ρ (spatialSymmetry ρ x) \
      singularSet ρ (spatialSymmetry ρ x))
    (hnorm_sub : spatioTemporalSymmetry ρ x ≤
      Subgroup.normalizer ((spatialSymmetry ρ x : Subgroup Γ) : Set Γ))
    (hdim : Module.finrank ℝ (fixedSubspace ρ (spatialSymmetry ρ x)) = 2) :
    spatioTemporalSymmetry ρ x = spatialSymmetry ρ x ∨
      spatioTemporalSymmetry ρ x =
        Subgroup.normalizer ((spatialSymmetry ρ x : Subgroup Γ) : Set Γ) := by
  classical
  let K := spatialSymmetry ρ x
  let H := spatioTemporalSymmetry ρ x
  by_cases hHK : H = K
  · exact Or.inl hHK
  right
  have hKH : K ≤ H := spatialSymmetry_le_spatioTemporalSymmetry ρ x
  have hex_h : ∃ h ∈ H, h ∉ K := by
    by_contra hno
    push Not at hno
    exact hHK (le_antisymm hno hKH)
  obtain ⟨h, hhH, hhnK⟩ := hex_h
  let W : Submodule ℝ V := fixedSubspace ρ K
  have hW_dim : Module.finrank ℝ W = 2 := hdim
  let b : OrthonormalBasis (Fin 2) ℝ W :=
    (stdOrthonormalBasis ℝ W).reindex (finCongr hW_dim)
  let Φ : ℂ ≃ₗᵢ[ℝ] W := Complex.isometryOfOrthonormal b
  have hx_fix : ∀ t : ℝ, x t ∈ W := fun t ↦
    (mem_fixedSubspace_iff ρ K (x t)).mpr ((mem_fixedSubspaceSet_iff ρ K (x t)).mp (hx_reg t).1)
  let ψ : V →L[ℝ] ℂ := Φ.symm.toContinuousLinearMap.comp W.orthogonalProjectionOnto
  have hproj_mem : ∀ (v : V) (hv : v ∈ W), W.orthogonalProjectionOnto v = ⟨v, hv⟩ := by
    intro v hv
    apply Subtype.ext
    change W.starProjection v = v
    exact Submodule.eq_starProjection_of_mem_of_inner_eq_zero hv fun w _ ↦ by simp
  have hψ_apply : ∀ (v : V) (hv : v ∈ W), ψ v = Φ.symm ⟨v, hv⟩ := fun v hv ↦ by
    simp [ψ, hproj_mem v hv]
  let z : ℝ → ℂ := fun t ↦ ψ (x t)
  have hz_eq : ∀ t : ℝ, z t = Φ.symm ⟨x t, hx_fix t⟩ := fun t ↦ hψ_apply (x t) (hx_fix t)
  have hz_cont : Continuous z :=
    ψ.continuous.comp (Differentiable.continuous fun t ↦ (hderiv t).differentiableAt)
  have hz_per : Function.Periodic z T₀ := fun t ↦ by
    dsimp only [z]
    rw [hT₀_per t]
  have hz_C1 : ContDiff ℝ 1 z := by
    rw [contDiff_one_iff_deriv]
    have hdz : ∀ t : ℝ, HasDerivAt z (ψ (f (x t))) t :=
      fun t ↦ ψ.hasFDerivAt.comp_hasDerivAt t (hderiv t)
    refine ⟨fun t ↦ (hdz t).differentiableAt, ?_⟩
    have hderiv_eq : deriv z = fun t ↦ ψ (f (x t)) := funext fun t ↦ (hdz t).deriv
    rw [hderiv_eq]
    exact ψ.continuous.comp (hf.continuous.comp
      (Differentiable.continuous fun t ↦ (hderiv t).differentiableAt))
  let actW : ∀ g : Γ, g ∈ Subgroup.normalizer (K : Set Γ) → (W ≃ₗᵢ[ℝ] W) := fun g hg ↦
    let eLin : W ≃ₗ[ℝ] W :=
      { toFun := fun v ↦ ⟨ρ g v.1, (mem_fixedSubspace_iff ρ K _).mpr
          ((mem_fixedSubspaceSet_iff ρ K _).mp
            (rho_mem_fixedSubspaceSet_of_mem_normalizer ρ hg
              ((mem_fixedSubspaceSet_iff ρ K v.1).mpr ((mem_fixedSubspace_iff ρ K v.1).mp v.2))))⟩
        invFun := fun v ↦ ⟨ρ g⁻¹ v.1, (mem_fixedSubspace_iff ρ K _).mpr
          ((mem_fixedSubspaceSet_iff ρ K _).mp
            (rho_mem_fixedSubspaceSet_of_mem_normalizer ρ
              ((Subgroup.normalizer (K : Set Γ)).inv_mem hg)
              ((mem_fixedSubspaceSet_iff ρ K v.1).mpr ((mem_fixedSubspace_iff ρ K v.1).mp v.2))))⟩
        map_add' := fun u v ↦ Subtype.ext ((ρ g).map_add u.1 v.1)
        map_smul' := fun r u ↦ Subtype.ext ((ρ g).map_smul r u.1)
        left_inv := fun v ↦ Subtype.ext (by
          change ρ g⁻¹ (ρ g v.1) = v.1
          rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self])
        right_inv := fun v ↦ Subtype.ext (by
          change ρ g (ρ g⁻¹ v.1) = v.1
          rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]) }
    { eLin with
      norm_map' := fun v ↦ by
        change ‖ρ g v.1‖ = ‖v.1‖
        have h0 := (hisom g).dist_eq v.1 0
        simpa [dist_zero_right] using h0 }
  let actC : ∀ g : Γ, g ∈ Subgroup.normalizer (K : Set Γ) → (ℂ ≃ₗᵢ[ℝ] ℂ) :=
    fun g hg ↦ (Φ.trans (actW g hg)).trans Φ.symm
  have hactC_apply : ∀ (g : Γ) (hg : g ∈ Subgroup.normalizer (K : Set Γ)) (u : ℂ),
      (Φ (actC g hg u) : V) = ρ g (Φ u : V) := fun g hg u ↦ by
    simp [actC, actW]
  have hactC_z : ∀ (g : Γ) (hg : g ∈ Subgroup.normalizer (K : Set Γ)) (t : ℝ),
      actC g hg (z t) = ψ (ρ g (x t)) := fun g hg t ↦ by
    have hmem : ρ g (x t) ∈ W := (mem_fixedSubspace_iff ρ K _).mpr
      ((mem_fixedSubspaceSet_iff ρ K _).mp (rho_mem_fixedSubspaceSet_of_mem_normalizer ρ hg
        (hx_reg t).1))
    rw [hz_eq t, hψ_apply (ρ g (x t)) hmem]
    simp [actC, actW]
  have hnorm_h : h ∈ Subgroup.normalizer (K : Set Γ) := hnorm_sub hhH
  obtain ⟨θ, hθ⟩ := (mem_spatioTemporalSymmetry_iff ρ x h).mp hhH
  obtain ⟨a, ha_rot | ha_refl⟩ := linear_isometry_complex (actC h hnorm_h)
  · have ha_ne_one : a ≠ 1 := by
      intro ha1
      rw [ha1, map_one] at ha_rot
      have hfix0 : ρ h (x 0) = x 0 := by
        have h1 : actC h hnorm_h (z 0) = z 0 := by rw [ha_rot]; rfl
        rw [hactC_z h hnorm_h 0] at h1
        have hmem : ρ h (x 0) ∈ W := (mem_fixedSubspace_iff ρ K _).mpr
          ((mem_fixedSubspaceSet_iff ρ K _).mp
            (rho_mem_fixedSubspaceSet_of_mem_normalizer ρ hnorm_h (hx_reg 0).1))
        rw [hψ_apply (ρ h (x 0)) hmem, hz_eq 0] at h1
        exact congrArg Subtype.val (Φ.symm.injective h1)
      exact hhnK ((mem_spatialSymmetry_iff_apply_eq hf heq hderiv h 0).mp hfix0)
    let bary : ℂ := T₀⁻¹ • ∫ t in (0 : ℝ)..T₀, z t
    have hbary_fix : actC h hnorm_h bary = bary := by
      have hz_int : IntervalIntegrable z MeasureTheory.volume 0 T₀ :=
        hz_cont.intervalIntegrable 0 T₀
      let L : ℂ →L[ℝ] ℂ := (actC h hnorm_h).toContinuousLinearEquiv.toContinuousLinearMap
      have hcomm := L.intervalIntegral_comp_comm hz_int
      have hshift : ∫ t in (0 : ℝ)..T₀, L (z t) = ∫ t in (0 : ℝ)..T₀, z t := by
        have hintegrand : ∀ t : ℝ, L (z t) = z (t + θ) := fun t ↦ by
          change actC h hnorm_h (z t) = z (t + θ)
          rw [hactC_z h hnorm_h t, hθ t]
        simp_rw [hintegrand]
        rw [intervalIntegral.integral_comp_add_right z θ, zero_add, add_comm T₀ θ]
        simpa [zero_add] using hz_per.intervalIntegral_add_eq θ 0
      dsimp only [bary]
      change L (T₀⁻¹ • ∫ t in (0 : ℝ)..T₀, z t) = T₀⁻¹ • ∫ t in (0 : ℝ)..T₀, z t
      rw [map_smul, ← hcomm, hshift]
    have hbary_zero : bary = 0 := by
      rw [ha_rot, rotation_apply] at hbary_fix
      have hsub : ((a : ℂ) - 1) * bary = 0 := by linear_combination hbary_fix
      have ha1 : (a : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (Subtype.coe_injective.ne ha_ne_one)
      exact (mul_eq_zero.mp hsub).resolve_left ha1
    have hsing_zero : ∀ v ∈ singularSet ρ K, v = 0 := by
      intro v hv
      by_contra hv_ne
      rw [mem_singularSet_iff] at hv
      obtain ⟨hv_fix, γ, hγK, hγfix⟩ := hv
      let w : ℂ := Φ.symm ⟨v, (mem_fixedSubspace_iff ρ K v).mpr hv_fix⟩
      have hw_ne : w ≠ 0 := fun hw0 ↦ by
        apply hv_ne
        have := congrArg (fun u ↦ (Φ u : V)) hw0
        simpa [w] using this
      let ℓ : ℂ →L[ℝ] ℝ := innerSL ℝ (Complex.I * w)
      have hz_nmem : ∀ t : ℝ, z t ∉ (LinearMap.ker ℓ.toLinearMap : Set ℂ) := by
        intro t ht
        change inner ℝ (Complex.I * w) (z t) = 0 at ht
        obtain ⟨r, hr⟩ := (line_eq_ker_inner_I_mul hw_ne (z t)).mp ht
        have hxt_eq : x t = r • v := by
          have h1 := congrArg (fun u : ℂ ↦ (Φ u : V)) hr
          have h2 : (Φ (z t) : V) = x t := by rw [hz_eq t]; simp
          have h3 : (Φ ((r : ℂ) * w) : V) = r • (Φ w : V) := by
            rw [show (r : ℂ) * w = r • w from Complex.real_smul, Φ.map_smul]
            rfl
          rw [h2, h3] at h1
          simpa [w] using h1
        apply (hx_reg t).2
        rw [hxt_eq, mem_singularSet_iff]
        refine ⟨fun k hk ↦ by rw [map_smul, hv_fix k hk], γ, hγK, ?_⟩
        rw [map_smul, hγfix]
      have hrange_sub : Set.range z ⊆
          connectedComponentIn (LinearMap.ker ℓ.toLinearMap : Set ℂ)ᶜ (z 0) :=
        (isConnected_range hz_cont).isPreconnected.subset_connectedComponentIn ⟨0, rfl⟩
          (Set.range_subset_iff.mpr hz_nmem)
      have hℓ_zero : ℓ (∫ t in (0 : ℝ)..T₀, z t) = 0 := by
        have hint : ∫ t in (0 : ℝ)..T₀, z t = T₀ • bary := by
          dsimp only [bary]
          rw [smul_smul, mul_inv_cancel₀ hT₀.ne', one_smul]
        rw [hint, hbary_zero, smul_zero, map_zero]
      rcases connectedComponentIn_compl_ker_eq_pos_or_neg ℓ (hz_nmem 0) with hpos | hneg
      · have hzt_pos : ∀ t : ℝ, 0 < ℓ (z t) := fun t ↦ by
          have ht := hrange_sub ⟨t, rfl⟩
          rwa [hpos] at ht
        have hint_pos : 0 < ∫ t in (0 : ℝ)..T₀, ℓ (z t) :=
          intervalIntegral.integral_pos hT₀ (ℓ.continuous.comp hz_cont).continuousOn
            (fun t _ ↦ (hzt_pos t).le) ⟨0, Set.left_mem_Icc.mpr hT₀.le, hzt_pos 0⟩
        rw [ℓ.intervalIntegral_comp_comm (hz_cont.intervalIntegrable 0 T₀), hℓ_zero] at hint_pos
        exact lt_irrefl 0 hint_pos
      · have hzt_neg : ∀ t : ℝ, ℓ (z t) < 0 := fun t ↦ by
          have ht := hrange_sub ⟨t, rfl⟩
          rwa [hneg] at ht
        have hint_pos : 0 < ∫ t in (0 : ℝ)..T₀, (-ℓ) (z t) :=
          intervalIntegral.integral_pos hT₀ ((-ℓ).continuous.comp hz_cont).continuousOn
            (fun t _ ↦ by simpa using (hzt_neg t).le)
            ⟨0, Set.left_mem_Icc.mpr hT₀.le, by simpa using hzt_neg 0⟩
        rw [(-ℓ).intervalIntegral_comp_comm (hz_cont.intervalIntegrable 0 T₀)] at hint_pos
        simp [hℓ_zero] at hint_pos
    have hz_ne_zero : ∀ t : ℝ, z t ≠ 0 := fun t hzt ↦ by
      have hx0 : x t = 0 := by
        have h1 := congrArg (fun u : ℂ ↦ (Φ u : V)) hzt
        rw [hz_eq t] at h1
        simpa using h1
      have h0_sing : (0 : V) ∈ singularSet ρ K := by
        rw [mem_singularSet_iff]
        exact ⟨fun k _ ↦ map_zero (ρ k), h, hhnK, map_zero (ρ h)⟩
      exact (hx_reg t).2 (hx0 ▸ h0_sing)
    have hz_inj : Set.InjOn z (Set.Ico 0 T₀) := by
      intro t₁ ht₁ t₂ ht₂ hz12
      by_contra hne
      have hx12 : x t₁ = x t₂ := by
        have h1 := congrArg (fun u : ℂ ↦ (Φ u : V)) hz12
        rw [hz_eq t₁, hz_eq t₂] at h1
        simpa using h1
      have hdiff_per : ∀ a b : ℝ, a < b → a ∈ Set.Ico 0 T₀ → b ∈ Set.Ico 0 T₀ →
          x a = x b → False := fun s₁ s₂ hs hs₁ hs₂ hxs ↦ by
        have hp_pos : 0 < s₂ - s₁ := sub_pos.mpr hs
        have hp_lt : s₂ - s₁ < T₀ := by linarith [hs₁.1, hs₂.2]
        have hderiv_shift : ∀ t : ℝ,
            HasDerivAt (fun s ↦ x (s + (s₂ - s₁))) (f (x (t + (s₂ - s₁)))) t := fun t ↦ by
          have hadd : HasDerivAt (fun s : ℝ ↦ s + (s₂ - s₁)) 1 t :=
            (hasDerivAt_id t).add_const (s₂ - s₁)
          simpa [Function.comp_def] using HasDerivAt.scomp t (hderiv (t + (s₂ - s₁))) hadd
        have hinit : x (s₁ + (s₂ - s₁)) = x s₁ := by
          rw [add_sub_cancel, hxs]
        have hfun := eq_of_hasDerivAt_locallyLipschitz hf hderiv_shift hderiv hinit
        have hper_p : Function.Periodic x (s₂ - s₁) := fun t ↦ congrFun hfun t
        obtain ⟨q, hq⟩ := hT₀_min (s₂ - s₁) hper_p
        have hq_pos : 0 < q := by
          by_contra hle
          push Not at hle
          have hle0 : (q : ℝ) * T₀ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr hle)
            hT₀.le
          linarith
        have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_pos
        nlinarith
      rcases lt_trichotomy t₁ t₂ with hlt | heq' | hgt
      · exact hdiff_per t₁ t₂ hlt ht₁ ht₂ hx12
      · exact hne heq'
      · exact hdiff_per t₂ t₁ hgt ht₂ ht₁ hx12.symm
    let J : Set ℂ := Set.range z
    have hJ_eq_Icc : J = z '' Set.Icc 0 T₀ := by
      ext w
      constructor
      · rintro ⟨t, rfl⟩
        let q : ℤ := ⌊t / T₀⌋
        let r : ℝ := t - (q : ℝ) * T₀
        have hr_mem : r ∈ Set.Icc 0 T₀ := by
          have h1 : (q : ℝ) * T₀ ≤ t := (le_div_iff₀ hT₀).mp (Int.floor_le (t / T₀))
          have h2 : t < ((q : ℝ) + 1) * T₀ := (div_lt_iff₀ hT₀).mp (Int.lt_floor_add_one (t / T₀))
          exact ⟨by dsimp only [r]; linarith, by dsimp only [r]; linarith⟩
        refine ⟨r, hr_mem, ?_⟩
        dsimp only [r]
        exact (hz_per.int_mul q).sub_eq t
      · rintro ⟨t, -, rfl⟩
        exact ⟨t, rfl⟩
    have hJ : TauCeti.IsJordanCurve J := by
      rw [hJ_eq_Icc]
      exact TauCeti.isJordanCurve_image_Icc hT₀ hz_cont.continuousOn hz_per.eq.symm hz_inj
    have h0_in : (0 : ℂ) ∈ TauCeti.filledHull J \ J := by
      have h0_not_J : (0 : ℂ) ∉ J := by
        rintro ⟨t, ht⟩
        exact hz_ne_zero t ht
      refine ⟨?_, h0_not_J⟩
      let γ : Path (z 0) (z 0) :=
        { toFun := fun s ↦ z ((s : ℝ) * T₀)
          continuous_toFun := hz_cont.comp (continuous_subtype_val.mul continuous_const)
          source' := by simp
          target' := by simp [hz_per.eq] }
      let u : ℝ → Circle := fun t ↦
        ⟨z t / ‖z t‖, mem_sphere_zero_iff_norm.mpr (by
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
            div_self (norm_ne_zero_iff.mpr (hz_ne_zero t))])⟩
      have hu_cont : Continuous u := by
        refine Continuous.subtype_mk (hz_cont.div (Complex.continuous_ofReal.comp hz_cont.norm)
          fun t ↦ Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hz_ne_zero t))) _
      have hu_per : Function.Periodic u T₀ := fun t ↦ by
        apply Subtype.ext
        dsimp only [u]
        rw [hz_per t]
      let p : Path (u 0) (u 0) :=
        { toFun := fun s ↦ u ((s : ℝ) * T₀)
          continuous_toFun := hu_cont.comp (continuous_subtype_val.mul continuous_const)
          source' := by simp
          target' := by simp [hu_per.eq] }
      have hγ_pw : TauCeti.IsPiecewiseC1On γ.extend 0 1 := by
        let γ_raw : ℝ → ℂ := fun s ↦ z (s * T₀)
        have hraw : TauCeti.IsPiecewiseC1On γ_raw 0 1 :=
          TauCeti.IsPiecewiseC1On.of_contDiffOn
            (hz_C1.comp (contDiff_id.mul contDiff_const)).contDiffOn
        refine hraw.congr fun s hs ↦ ?_
        have hsI : s ∈ Set.Icc (0 : ℝ) 1 := by simpa [Set.uIcc_of_le zero_le_one] using hs
        simpa [γ, γ_raw] using Path.extend_apply γ hsI
      have hdeg_ne : Circle.degree p ≠ 0 := by
        intro hdeg
        obtain ⟨θ₀, hθ₀⟩ := Circle.exists_lift p
        have hθ₀_eq : θ₀ 1 = θ₀ 0 := by
          have hsub := Circle.sub_eq_degree_mul p θ₀.continuous hθ₀
          rw [hdeg, Int.cast_zero, zero_mul] at hsub
          linarith
        let θ_fun : ℝ → ℝ := fun s ↦ θ₀ (Set.projIcc 0 1 zero_le_one s)
        have hθ_fun_eq : θ_fun 0 = θ_fun (0 + 1) := by
          dsimp only [θ_fun]
          rw [zero_add, Set.projIcc_left, Set.projIcc_right]
          exact hθ₀_eq.symm
        let ϑ₀ : AddCircle (1 : ℝ) → ℝ := AddCircle.liftIco 1 0 θ_fun
        have hϑ₀_cont : Continuous ϑ₀ :=
          AddCircle.liftIco_continuous hθ_fun_eq
            (θ₀.continuous.comp continuous_projIcc).continuousOn
        let ϑ : ℝ → ℝ := fun t ↦ ϑ₀ (t / T₀ : AddCircle (1 : ℝ))
        have hϑ_cont : Continuous ϑ :=
          hϑ₀_cont.comp ((AddCircle.continuous_mk' 1).comp (continuous_id.div_const T₀))
        have hϑ_per : Function.Periodic ϑ T₀ := fun t ↦ by
          dsimp only [ϑ]
          have heq_add : (((t + T₀) / T₀ : ℝ) : AddCircle (1 : ℝ)) =
              ((t / T₀ : ℝ) : AddCircle (1 : ℝ)) := by
            rw [add_div, div_self hT₀.ne', AddCircle.coe_add_period]
          rw [heq_add]
        have hϑ_exp : ∀ t : ℝ, Circle.exp (ϑ t) = u t := fun t ↦ by
          let s : ℝ := AddCircle.equivIco 1 0 (t / T₀ : AddCircle (1 : ℝ))
          have hs_mem : s ∈ Set.Ico (0 : ℝ) 1 := by
            have h := (AddCircle.equivIco (1 : ℝ) 0 (t / T₀ : AddCircle (1 : ℝ))).coe_prop
            exact ⟨h.1, by linarith [h.2]⟩
          have hs_coe : (s : AddCircle (1 : ℝ)) = (t / T₀ : AddCircle (1 : ℝ)) :=
            AddCircle.coe_equivIco
          have hϑ_s : ϑ t = θ₀ ⟨s, Set.Ico_subset_Icc_self hs_mem⟩ := by
            dsimp only [ϑ, ϑ₀]
            rw [← hs_coe, AddCircle.liftIco_coe_apply (by simpa using hs_mem)]
            dsimp only [θ_fun]
            rw [Set.projIcc_of_mem zero_le_one (Set.Ico_subset_Icc_self hs_mem)]
          have hdiff_z : ∃ q : ℤ, t / T₀ - s = q := by
            have hq := QuotientAddGroup.eq.mp hs_coe.symm
            rw [AddSubgroup.mem_zmultiples_iff] at hq
            obtain ⟨q, hq⟩ := hq
            refine ⟨-q, ?_⟩
            simp only [zsmul_eq_mul, Int.cast_neg] at hq ⊢
            linarith
          obtain ⟨q, hq⟩ := hdiff_z
          have ht_eq : t = s * T₀ + q * T₀ := by
            have h1 : t / T₀ = s + q := by linarith
            calc
              t = (t / T₀) * T₀ := (div_mul_cancel₀ t hT₀.ne').symm
              _ = (s + q) * T₀ := by rw [h1]
              _ = s * T₀ + q * T₀ := by ring
          rw [hϑ_s, hθ₀ ⟨s, Set.Ico_subset_Icc_self hs_mem⟩]
          change u (s * T₀) = u t
          rw [ht_eq]
          exact (hu_per.int_mul q (s * T₀)).symm
        have hu_shift : ∀ t : ℝ, u (t + θ) = a * u t := fun t ↦ by
          apply Subtype.ext
          have hz_shift : z (t + θ) = (a : ℂ) * z t := by
            have h1 := hactC_z h hnorm_h t
            rw [hθ t, ha_rot, rotation_apply] at h1
            exact h1.symm
          have hnorm_shift : ‖z (t + θ)‖ = ‖z t‖ := by
            rw [hz_shift, norm_mul, Circle.norm_coe, one_mul]
          change z (t + θ) / (‖z (t + θ)‖ : ℂ) = (a : ℂ) * (z t / (‖z t‖ : ℂ))
          rw [hnorm_shift, hz_shift, mul_div_assoc]
        let α : ℝ := Complex.arg a
        have hα : Circle.exp α = a := Circle.exp_arg a
        have hexp_eq : ∀ t : ℝ, Circle.exp (ϑ (t + θ)) = Circle.exp (ϑ t + α) := fun t ↦ by
          rw [hϑ_exp (t + θ), hu_shift t, Circle.exp_add, hϑ_exp t, hα, mul_comm]
        obtain ⟨k, hk⟩ := Circle.exists_int_forall_eq_add_of_exp_eq
          (hϑ_cont.comp (continuous_id.add continuous_const)) (hϑ_cont.add continuous_const) hexp_eq
        let δ : ℝ := α + k * (2 * π)
        have hδ_step : ∀ t : ℝ, ϑ (t + θ) = ϑ t + δ := fun t ↦ by
          have := hk t
          simp only [Function.comp_def, Pi.add_apply, id_eq] at this
          dsimp only [δ]
          linarith
        have hδ_ne : δ ≠ 0 := by
          intro hδ0
          have ha1 : a = 1 := by
            rw [← hα, show α = -((k : ℝ) * (2 * π)) from by dsimp only [δ] at hδ0; linarith]
            rw [Circle.exp_eq_one]
            exact ⟨-k, by push_cast; ring⟩
          exact ha_ne_one ha1
        have hϑ_iter : ∀ (j : ℕ) (t : ℝ), ϑ (t + j * θ) = ϑ t + j * δ := by
          intro j
          induction j with
          | zero => intro t; simp
          | succ j ih =>
            intro t
            rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, hδ_step (t + j * θ), ih t]
            ring
        have hx_iter : ∀ (j : ℕ) (t : ℝ), x (t + j * θ) = ρ (h ^ j) (x t) := by
          intro j
          induction j with
          | zero => intro t; simp
          | succ j ih =>
            intro t
            rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, ← hθ (t + j * θ), ih t,
              pow_succ', map_mul, mul_apply_eq_comp]
        let n : ℕ := orderOf h
        have hn_pos : 0 < n := orderOf_pos h
        have hper_n : Function.Periodic x ((n : ℝ) * θ) := fun t ↦ by
          rw [hx_iter n t, pow_orderOf_eq_one h, map_one, one_apply_eq_self]
        obtain ⟨q, hq⟩ := hT₀_min ((n : ℝ) * θ) hper_n
        have hϑ_q : ϑ (0 + (n : ℝ) * θ) = ϑ 0 := by
          rw [hq]
          exact hϑ_per.int_mul q 0
        rw [hϑ_iter n 0] at hϑ_q
        have hnδ : (n : ℝ) * δ = 0 := by linarith
        exact (mul_ne_zero (Nat.cast_ne_zero.mpr hn_pos.ne') hδ_ne) hnδ
      have hw_eq : TauCeti.Contour.windingNumber γ.extend 0 1 0 = (Circle.degree p : ℂ) := by
        refine TauCeti.Contour.windingNumber_eq_degree_of_eq_div_norm γ p hγ_pw ?_ ?_
        · intro s
          exact hz_ne_zero ((s : ℝ) * T₀)
        · intro s
          change (u ((s : ℝ) * T₀) : ℂ) = (z ((s : ℝ) * T₀) - 0) / (‖z ((s : ℝ) * T₀) - 0‖ : ℂ)
          simp [u]
      have hγ_img : γ.extend '' Set.uIcc 0 1 = J := by
        rw [Set.uIcc_of_le zero_le_one, hJ_eq_Icc]
        ext w
        constructor
        · rintro ⟨s, hs, rfl⟩
          rw [Path.extend_apply γ hs]
          exact ⟨s * T₀, ⟨mul_nonneg hs.1 hT₀.le, mul_le_of_le_one_left hT₀.le hs.2⟩, rfl⟩
        · rintro ⟨t, ht, rfl⟩
          have hs_mem : t / T₀ ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨div_nonneg ht.1 hT₀.le, (div_le_one hT₀).mpr ht.2⟩
          refine ⟨t / T₀, hs_mem, ?_⟩
          rw [Path.extend_apply γ hs_mem]
          change z ((t / T₀) * T₀) = z t
          rw [div_mul_cancel₀ t hT₀.ne']
      by_contra h0_not_hull
      have hunbdd :
          ¬ Bornology.IsBounded (connectedComponentIn ((γ.extend '' Set.uIcc 0 1)ᶜ) 0) := by
        rwa [hγ_img, ← TauCeti.mem_filledHull_iff]
      have hw0 := hγ_pw.windingNumber_eq_zero_of_unbounded_component (by simp [γ]) hunbdd
      rw [hw_eq] at hw0
      exact hdeg_ne (by simpa using hw0)
    refine le_antisymm hnorm_sub ?_
    intro g hg
    let T_g : ℂ ≃ₗᵢ[ℝ] ℂ := actC g hg
    let J_g : Set ℂ := T_g '' J
    have hJ_g : TauCeti.IsJordanCurve J_g := hJ.image_homeomorph T_g.toHomeomorph
    have hfilled_img : TauCeti.filledHull J_g = T_g '' TauCeti.filledHull J := by
      have hmem_iff : ∀ w : ℂ, T_g w ∈ TauCeti.filledHull J_g ↔ w ∈ TauCeti.filledHull J := by
        intro w
        by_cases hwJ : w ∈ J
        · have hwJg : T_g w ∈ J_g := Set.mem_image_of_mem T_g hwJ
          exact ⟨fun _ ↦ TauCeti.subset_filledHull hwJ, fun _ ↦ TauCeti.subset_filledHull hwJg⟩
        · have hwJg : T_g w ∉ J_g := fun ⟨u, huJ, hu⟩ ↦ hwJ (T_g.injective hu ▸ huJ)
          have hcc := T_g.toHomeomorph.image_connectedComponentIn (s := Jᶜ) hwJ
          have himg_compl : (T_g.toHomeomorph) '' Jᶜ = J_gᶜ :=
            T_g.toEquiv.image_compl J
          change (T_g.toHomeomorph) '' connectedComponentIn Jᶜ w =
            connectedComponentIn ((T_g.toHomeomorph) '' Jᶜ) (T_g w) at hcc
          rw [himg_compl] at hcc
          rw [TauCeti.mem_filledHull_iff, TauCeti.mem_filledHull_iff, ← hcc]
          constructor
          · intro hb
            have hsub : connectedComponentIn Jᶜ w =
                T_g.symm '' (T_g.toHomeomorph '' connectedComponentIn Jᶜ w) := by
              ext u
              simp
            rw [hsub]
            exact T_g.symm.isometry.lipschitzWith.isBounded_image hb
          · intro hb
            exact T_g.isometry.lipschitzWith.isBounded_image hb
      ext u
      constructor
      · intro hu
        refine ⟨T_g.symm u, ?_, T_g.apply_symm_apply u⟩
        rw [← hmem_iff (T_g.symm u), T_g.apply_symm_apply u]
        exact hu
      · rintro ⟨w, hw, rfl⟩
        exact (hmem_iff w).mpr hw
    have h0_in_g : (0 : ℂ) ∈ TauCeti.filledHull J_g \ J_g := by
      have h0_img : (0 : ℂ) = T_g 0 := (map_zero T_g).symm
      rw [h0_img, hfilled_img]
      refine ⟨Set.mem_image_of_mem T_g h0_in.1, ?_⟩
      rintro ⟨w, hw, hw0⟩
      exact h0_in.2 ((T_g.injective hw0.symm) ▸ hw)
    have hsdiff_img : TauCeti.filledHull J_g \ J_g = T_g '' (TauCeti.filledHull J \ J) := by
      rw [hfilled_img, Set.image_sdiff T_g.injective]
    have hvol_eq : MeasureTheory.volume (TauCeti.filledHull J_g \ J_g) =
        MeasureTheory.volume (TauCeti.filledHull J \ J) := by
      have hpre : T_g.symm ⁻¹' (TauCeti.filledHull J \ J) = TauCeti.filledHull J_g \ J_g := by
        rw [hsdiff_img]
        ext u
        constructor
        · intro hu
          exact ⟨T_g.symm u, hu, T_g.apply_symm_apply u⟩
        · rintro ⟨w, hw, rfl⟩
          simpa using hw
      rw [← hpre]
      exact T_g.symm.measurePreserving.measure_preimage
        hJ.isClosed.isOpen_filledHull_sdiff.measurableSet.nullMeasurableSet
    have hinter_ne : (J ∩ J_g).Nonempty := by
      by_contra hinter_empty
      rw [Set.not_nonempty_iff_eq_empty] at hinter_empty
      have hdisj_gJ : Disjoint J_g J := Set.disjoint_iff_inter_eq_empty.mpr (by
        rw [Set.inter_comm, hinter_empty])
      have hdisj_Jg : Disjoint J J_g := Set.disjoint_iff_inter_eq_empty.mpr hinter_empty
      obtain ⟨p, hp⟩ := hJ_g.nonempty
      by_cases hp_hull : p ∈ TauCeti.filledHull J
      · have hsub : J_g ⊆ TauCeti.filledHull J :=
          hJ_g.isConnected.isPreconnected.subset_filledHull hdisj_gJ ⟨p, hp, hp_hull⟩
        have hsub_sdiff : J_g ⊆ TauCeti.filledHull J \ J :=
          fun q hq ↦ ⟨hsub hq, Set.disjoint_left.mp hdisj_gJ hq⟩
        have hlt := volume_sdiff_lt_of_subset_filledHull_sdiff hJ_g hJ hsub_sdiff
        exact hlt.ne hvol_eq
      · have hdisj_hull : Disjoint (TauCeti.filledHull J) J_g := by
          rw [Set.disjoint_left]
          intro q hq_hull hq_g
          have hsub : J_g ⊆ TauCeti.filledHull J :=
            hJ_g.isConnected.isPreconnected.subset_filledHull hdisj_gJ ⟨q, hq_g, hq_hull⟩
          exact hp_hull (hsub hp)
        have hhull_conn : IsPreconnected (TauCeti.filledHull J) := by
          rw [← hJ.closure_filledHull_sdiff]
          exact hJ.isConnected_filledHull_sdiff.isPreconnected.closure
        have hsub : TauCeti.filledHull J ⊆ TauCeti.filledHull J_g :=
          hhull_conn.subset_filledHull hdisj_hull ⟨0, h0_in.1, h0_in_g.1⟩
        have hsub_sdiff : J ⊆ TauCeti.filledHull J_g \ J_g :=
          fun q hq ↦ ⟨hsub (TauCeti.subset_filledHull hq), Set.disjoint_left.mp hdisj_Jg hq⟩
        have hlt := volume_sdiff_lt_of_subset_filledHull_sdiff hJ hJ_g hsub_sdiff
        exact hlt.ne' hvol_eq
    obtain ⟨w, hwJ, hwJg⟩ := hinter_ne
    obtain ⟨t₂, ht₂⟩ := hwJ
    obtain ⟨_, ⟨t₁, rfl⟩, ht₁⟩ := hwJg
    have hgx : ρ g (x t₁) = x t₂ := by
      have h1 : (Φ (T_g (z t₁)) : V) = (Φ (z t₂) : V) := by rw [ht₁, ht₂]
      rw [hactC_apply g hg (z t₁), hz_eq t₁, hz_eq t₂] at h1
      simpa using h1
    exact (mem_spatioTemporalSymmetry_iff_mem_range_at hf heq hderiv g t₁).mpr ⟨t₂, hgx.symm⟩
  · -- Reflection case
    let w₀ : ℂ := if (a : ℂ) = -1 then Complex.I else 1 + (a : ℂ)
    have hw₀_ne : w₀ ≠ 0 := by
      dsimp only [w₀]
      split_ifs with ha
      · exact Complex.I_ne_zero
      · intro h0
        apply ha
        linear_combination h0
    have hw₀_fix : actC h hnorm_h w₀ = w₀ := by
      rw [ha_refl]
      dsimp only [w₀]
      split_ifs with ha
      · simp [LinearIsometryEquiv.trans_apply, Complex.conjLIE_apply, Complex.conj_I, ha]
      · have hnorm_a : Complex.normSq (a : ℂ) = 1 := by
          rw [Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow]
        have hmul_conj : (a : ℂ) * conj (a : ℂ) = 1 := by
          rw [Complex.mul_conj, hnorm_a, Complex.ofReal_one]
        rw [LinearIsometryEquiv.trans_apply, Complex.conjLIE_apply, rotation_apply, map_add,
          map_one, mul_add, mul_one, hmul_conj, add_comm]
    let v : ℂ := Complex.I * w₀
    have hv_neg : actC h hnorm_h v = -v := by
      have hw₀_eq : (a : ℂ) * conj w₀ = w₀ := by
        have h1 := hw₀_fix
        rw [ha_refl, LinearIsometryEquiv.trans_apply, Complex.conjLIE_apply, rotation_apply] at h1
        exact h1
      rw [ha_refl, LinearIsometryEquiv.trans_apply, Complex.conjLIE_apply, rotation_apply]
      dsimp only [v]
      rw [map_mul, Complex.conj_I]
      calc
        (a : ℂ) * (-Complex.I * conj w₀) = -(Complex.I * ((a : ℂ) * conj w₀)) := by ring
        _ = -(Complex.I * w₀) := by rw [hw₀_eq]
    let ℓ : ℂ →L[ℝ] ℝ := innerSL ℝ v
    have hℓ_neg : ∀ u : ℂ, ℓ (actC h hnorm_h u) = -ℓ u := fun u ↦ by
      dsimp only [ℓ]
      rw [innerSL_apply_apply, innerSL_apply_apply]
      calc
        inner ℝ v (actC h hnorm_h u) = inner ℝ (-(actC h hnorm_h v)) (actC h hnorm_h u) := by
          rw [hv_neg, neg_neg]
        _ = -inner ℝ (actC h hnorm_h v) (actC h hnorm_h u) := inner_neg_left _ _
        _ = -inner ℝ v u := by rw [(actC h hnorm_h).inner_map_map]
    have hz_nmem : ∀ t : ℝ, z t ∉ (LinearMap.ker ℓ.toLinearMap : Set ℂ) := by
      intro t ht
      change inner ℝ (Complex.I * w₀) (z t) = 0 at ht
      obtain ⟨r, hr⟩ := (line_eq_ker_inner_I_mul hw₀_ne (z t)).mp ht
      have hΦw₀ : (Φ w₀ : V) ∈ W := (Φ w₀).2
      have hfix_w₀ : ρ h (Φ w₀ : V) = (Φ w₀ : V) := by
        rw [← hactC_apply h hnorm_h w₀, hw₀_fix]
      have hxt_eq : x t = r • (Φ w₀ : V) := by
        have h1 := congrArg (fun u : ℂ ↦ (Φ u : V)) hr
        have h2 : (Φ (z t) : V) = x t := by rw [hz_eq t]; simp
        have h3 : (Φ ((r : ℂ) * w₀) : V) = r • (Φ w₀ : V) := by
          rw [show (r : ℂ) * w₀ = r • w₀ from Complex.real_smul, Φ.map_smul]
          rfl
        rwa [h2, h3] at h1
      apply (hx_reg t).2
      rw [hxt_eq, mem_singularSet_iff]
      refine ⟨fun k hk ↦ ?_, h, hhnK, ?_⟩
      · rw [map_smul, (mem_fixedSubspace_iff ρ K _).mp hΦw₀ k hk]
      · rw [map_smul, hfix_w₀]
    have hrange_sub : Set.range z ⊆
        connectedComponentIn (LinearMap.ker ℓ.toLinearMap : Set ℂ)ᶜ (z 0) :=
      (isConnected_range hz_cont).isPreconnected.subset_connectedComponentIn ⟨0, rfl⟩
        (Set.range_subset_iff.mpr hz_nmem)
    have hmem_img : actC h hnorm_h (z 0) ∈
        connectedComponentIn (LinearMap.ker ℓ.toLinearMap : Set ℂ)ᶜ (z 0) := by
      have heq_θ : actC h hnorm_h (z 0) = z θ := by
        rw [hactC_z h hnorm_h 0, hθ 0, zero_add]
      rw [heq_θ]
      exact hrange_sub ⟨θ, rfl⟩
    have hz0_mem : z 0 ∈ connectedComponentIn (LinearMap.ker ℓ.toLinearMap : Set ℂ)ᶜ (z 0) :=
      mem_connectedComponentIn (hz_nmem 0)
    rcases connectedComponentIn_compl_ker_eq_pos_or_neg ℓ (hz_nmem 0) with hpos | hneg
    · rw [hpos] at hz0_mem hmem_img
      have h0p : 0 < ℓ (z 0) := hz0_mem
      have h1p : 0 < ℓ (actC h hnorm_h (z 0)) := hmem_img
      rw [hℓ_neg (z 0)] at h1p
      linarith
    · rw [hneg] at hz0_mem hmem_img
      have h0n : ℓ (z 0) < 0 := hz0_mem
      have h1n : ℓ (actC h hnorm_h (z 0)) < 0 := hmem_img
      rw [hℓ_neg (z 0)] at h1n
      linarith

private lemma hkConditions_of_isPeriodicODESol_isometry {Γ V : Type*} [Group Γ] [Finite Γ]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {ρ : Representation ℝ Γ V} (hisom : ∀ γ : Γ, Isometry (ρ γ))
    {f : V → V} {x : ℝ → V} {T : ℝ}
    (hf : LocallyLipschitz f) (heq : IsRepEquivariant ρ f) (hsol : IsPeriodicODESol f x T) :
    HKConditions ρ (spatialSymmetry ρ x) (spatioTemporalSymmetry ρ x) := by
  rcases (isPeriodicODESol_iff f x T).mp hsol with ⟨hT, hderiv, hper, hnc⟩
  have hx_cont : Continuous x := hsol.continuous
  obtain ⟨T₀, hT₀, hT₀_per, hT₀_min⟩ := exists_minimal_period_pos hx_cont hT hper hnc
  let K := spatialSymmetry ρ x
  let H := spatioTemporalSymmetry ρ x
  have hKH : K ≤ H := spatialSymmetry_le_spatioTemporalSymmetry ρ x
  have hcyc : ∃ _ : (K.subgroupOf H).Normal, IsCyclic (H ⧸ K.subgroupOf H) :=
    isCyclic_of_phase_hom hT₀ hT₀_per hT₀_min
  have hnorm : (K.subgroupOf H).Normal := hcyc.1
  have hnorm_sub : H ≤ Subgroup.normalizer (K : Set Γ) :=
    fun _ hh ↦ normalizer_of_subgroupOf_normal hKH hh
  have hx_reg : ∀ t : ℝ, x t ∈ fixedSubspaceSet ρ K \ singularSet ρ K := by
    intro t
    refine ⟨(mem_fixedSubspaceSet_iff ρ K (x t)).mpr fun k hk ↦
      (mem_spatialSymmetry_iff ρ x k).mp hk t, fun hs ↦ ?_⟩
    rw [mem_singularSet_iff] at hs
    obtain ⟨_, γ, hγK, hγfix⟩ := hs
    exact hγK ((mem_spatialSymmetry_iff_apply_eq hf heq hderiv γ t).mp hγfix)
  have hx_fix : ∀ t : ℝ, x t ∈ fixedSubspace ρ K := fun t ↦
    (mem_fixedSubspace_iff ρ K (x t)).mpr ((mem_fixedSubspaceSet_iff ρ K (x t)).mp (hx_reg t).1)
  have hiso : IsIsotropySubgroup ρ K :=
    (isIsotropySubgroup_iff ρ K).mpr ⟨x 0, hx_reg 0⟩
  have hdim2 : 2 ≤ Module.finrank ℝ (fixedSubspace ρ K) :=
    finrank_fixedSubspace_ge_two hf hderiv hT₀ hT₀_per hnc hx_fix
  have hdim2_eq : Module.finrank ℝ (fixedSubspace ρ K) = 2 →
      H = K ∨ H = Subgroup.normalizer (K : Set Γ) :=
    dim_two_normalizer_eq hisom hf heq hderiv hT₀ hT₀_per hT₀_min hx_reg hnorm_sub
  have hfix_cc : ∃ x₀ ∈ fixedSubspaceSet ρ K \ singularSet ρ K,
      ∀ h ∈ H, (fun y ↦ ρ h y) ''
        connectedComponentIn (fixedSubspaceSet ρ K \ singularSet ρ K) x₀ =
          connectedComponentIn (fixedSubspaceSet ρ K \ singularSet ρ K) x₀ := by
    refine ⟨x 0, hx_reg 0, fun h hh ↦ ?_⟩
    rw [fixes_connectedComponentIn_iff ρ K (hnorm_sub hh) (hx_reg 0)]
    obtain ⟨θ, hθ⟩ := (mem_spatioTemporalSymmetry_iff ρ x h).mp hh
    have hrange_sub : Set.range x ⊆
        connectedComponentIn (fixedSubspaceSet ρ K \ singularSet ρ K) (x 0) :=
      (isConnected_range hx_cont).isPreconnected.subset_connectedComponentIn ⟨0, rfl⟩
        (Set.range_subset_iff.mpr hx_reg)
    rw [hθ 0, zero_add]
    exact hrange_sub ⟨θ, rfl⟩
  exact (hkConditions_iff ρ K H).mpr ⟨hKH, hcyc, hiso, hdim2, hdim2_eq, hfix_cc⟩

/-- Necessity of the $H/K$ conditions for a non-constant periodic solution of a locally Lipschitz
$\Gamma$-equivariant autonomous ODE. -/
theorem hkConditions_of_isPeriodicODESol {Γ V : Type*} [Group Γ] [Finite Γ]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {ρ : Representation ℝ Γ V} {f : V → V} {x : ℝ → V} {T : ℝ}
    (hf : LocallyLipschitz f) (heq : IsRepEquivariant ρ f) (hsol : IsPeriodicODESol f x T) :
    HKConditions ρ (spatialSymmetry ρ x) (spatioTemporalSymmetry ρ x) := by
  obtain ⟨m⟩ := exists_equivariantInnerSpace ρ
  have hloc : HasLocLipEquivariantPeriodicSolution ρ
      (spatialSymmetry ρ x) (spatioTemporalSymmetry ρ x) :=
    (hasLocLipEquivariantPeriodicSolution_iff ρ _ _).mpr ⟨f, x, T, hf, heq, hsol, rfl, rfl⟩
  have hloc_m : HasLocLipEquivariantPeriodicSolution m.rep
      (spatialSymmetry ρ x) (spatioTemporalSymmetry ρ x) :=
    (m.hasLocLipEquivariantPeriodicSolution_iff _ _).mp hloc
  obtain ⟨g, y, T', hg, heqg, hsolg, hK, hH⟩ :=
    (hasLocLipEquivariantPeriodicSolution_iff m.rep _ _).mp hloc_m
  have hm : HKConditions m.rep (spatialSymmetry ρ x) (spatioTemporalSymmetry ρ x) := by
    rw [← hK, ← hH]
    exact hkConditions_of_isPeriodicODESol_isometry m.isometry hg heqg hsolg
  exact (m.hkConditions_iff _ _).mpr hm

/-- Necessity of the $H/K$ conditions for `HasLocLipEquivariantPeriodicSolution`. -/
theorem HasLocLipEquivariantPeriodicSolution.hkConditions {Γ V : Type*} [Group Γ] [Finite Γ]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {ρ : Representation ℝ Γ V} {K H : Subgroup Γ}
    (h : HasLocLipEquivariantPeriodicSolution ρ K H) : HKConditions ρ K H := by
  obtain ⟨f, x, T, hf, heq, hsol, rfl, rfl⟩ :=
    (hasLocLipEquivariantPeriodicSolution_iff ρ K H).mp h
  exact hkConditions_of_isPeriodicODESol hf heq hsol

/-- Necessity of the $H/K$ conditions for `HasEquivariantPeriodicSolution`. -/
theorem HasEquivariantPeriodicSolution.hkConditions {Γ V : Type*} [Group Γ] [Finite Γ]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {ρ : Representation ℝ Γ V} {K H : Subgroup Γ}
    (h : HasEquivariantPeriodicSolution ρ K H) : HKConditions ρ K H :=
  h.toLocLip.hkConditions

end NecessityProof

end PaperLib.Dynamics
