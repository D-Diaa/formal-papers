/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SeveralComplexVariables.ProperBallMap.Basic
public import Mathlib.Topology.Maps.Proper.Basic

import PaperLib.Analysis.SeveralComplexVariables.AdmissibleUnitaryCyclicity
import PaperLib.Analysis.SeveralComplexVariables.AdmissibleUnitarySubgroups
import PaperLib.Analysis.SeveralComplexVariables.BallEigenvalueRatio
import PaperLib.Analysis.SeveralComplexVariables.SphereKernelFactors
import PaperLib.Analysis.SeveralComplexVariables.UnitaryBallInvariance
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.RingTheory.IntegralDomain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# The Lichtblau–D'Angelo Classification of Rational Unitary Invariant Subgroups

This module proves the Lichtblau–D'Angelo classification theorem
(`PaperLib.ProperBallMap.lichtblau_dangelo_unitaryInvariantSubgroup_of_isRationalProperBallMap`)
for rational proper holomorphic mappings between complex Euclidean unit balls, derives its
group-theoretic corollaries (cyclicity, fixed-point-freeness, and finiteness of
`PaperLib.ProperBallMap.unitaryInvariantSubgroup`), and proves five base-case and
hypothesis-sharpness theorems (under standard Lean axioms):

1. **Dimension zero** (`PaperLib.ProperBallMap.isAdmissibleRationalUnitaryGroup_zero`): every
   subgroup of `Matrix.unitaryGroup (Fin 0) ℂ` is unconditionally admissible.
2. **Dimension one** (`PaperLib.ProperBallMap.isAdmissibleRationalUnitaryGroup_of_finite_one` and
   `isAdmissibleRationalUnitaryGroup_unitaryInvariantSubgroup_of_isProperMap_one`):
   every finite subgroup of `Matrix.unitaryGroup (Fin 1) ℂ` is admissible, and for *every* proper
   holomorphic ball map `f : B¹ → Bᴺ` (even without rationality), `unitaryInvariantSubgroup f` is
   finite and admissible.
3. **Sharpness of properness**
   (`PaperLib.ProperBallMap.exists_rational_ball_map_not_isProperMap_not_admissible`): on
   `n = N = 2`, the rational holomorphic ball map `f(z₁, z₂) = (z₁² / 2, z₂² / 2)` is not proper,
   and `unitaryInvariantSubgroup f` is neither cyclic nor fixed-point-free, hence not admissible.
4. **Sharpness within cyclic finite unitary subgroups**
   (`PaperLib.ProperBallMap.coordReflectionUnitary`,
   `PaperLib.ProperBallMap.not_isAdmissibleRationalUnitaryGroup_cyclic_reflection`): on `n = 2`,
   the cyclic order-`2` reflection subgroup `⟨diag(1, -1)⟩ ≤ U(2)` is cyclic and finite, yet not
   fixed-point-free and not admissible.

## Main definitions

* `PaperLib.ProperBallMap.coordReflectionUnitary`: diagonal complex reflection
  $\mathrm{diag}(1, -1) \in \mathrm{U}(2)$.

## Main results

* `PaperLib.ProperBallMap.lichtblau_dangelo_unitaryInvariantSubgroup_of_isRationalProperBallMap`:
  canonical theorem classifying `PaperLib.ProperBallMap.unitaryInvariantSubgroup f` for rational
  proper holomorphic ball maps.
* `PaperLib.ProperBallMap.isCyclic_unitaryInvariantSubgroup_of_isRationalProperBallMap`,
  `PaperLib.ProperBallMap.isFixedPointFree_unitaryInvariantSubgroup_of_isRationalProperBallMap`,
  `PaperLib.ProperBallMap.finite_unitaryInvariantSubgroup_of_isRationalProperBallMap`:
  structural consequences for rational proper holomorphic ball maps.
* `PaperLib.ProperBallMap.isAdmissibleRationalUnitaryGroup_zero`,
  `PaperLib.ProperBallMap.isAdmissibleRationalUnitaryGroup_of_finite_one`,
  `ProperBallMap.isAdmissibleRationalUnitaryGroup_unitaryInvariantSubgroup_of_isProperMap_one`:
  unconditional classification (under standard Lean axioms) in dimensions `0` and `1`.
* `PaperLib.ProperBallMap.exists_rational_ball_map_not_isProperMap_not_admissible`: sharpness
  counterexample when properness is dropped.
* `PaperLib.ProperBallMap.not_isAdmissibleRationalUnitaryGroup_cyclic_reflection`: sharpness
  counterexample showing cyclic finite reflection subgroups are not admissible.
-/

public section

open Filter Function Metric Set
open scoped Matrix Topology

namespace PaperLib.ProperBallMap

/-! ### 1. The Lichtblau–D'Angelo rational classification pillar and corollaries -/

section PillarAndCorollaries

/-- **Lichtblau–D'Angelo Classification of Rational Unitary Invariant Subgroups**: if
`f : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin N)` is complex differentiable on
`Metric.ball 0 1`, maps `Metric.ball 0 1` properly into `Metric.ball 0 1`, and is rational without
poles on `Metric.ball 0 1`, then `unitaryInvariantSubgroup f` is an admissible rational unitary
subgroup of `Matrix.unitaryGroup (Fin n) ℂ`.

References: J. A. Cima and T. J. Suffridge, *Boundary behavior of rational proper maps*, Duke Math.
J. 60 (1990), no. 1, 135–138; D. Lichtblau, *Invariant proper holomorphic maps between balls*,
Indiana Univ. Math. J. 41 (1992), 213–231, Main Theorem; J. P. D'Angelo, *Several Complex Variables
and the Geometry of Real Hypersurfaces*, CRC Press (1992), Chapter 5. -/
theorem lichtblau_dangelo_unitaryInvariantSubgroup_of_isRationalProperBallMap
    {n N : ℕ} {f : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin N)}
    (hf_holo : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hf : Set.MapsTo f (Metric.ball 0 1) (Metric.ball 0 1))
    (hf_prop : IsProperMap (hf.restrict f (Metric.ball 0 1) (Metric.ball 0 1)))
    (hf_rat : IsRationalBallMapOn f (Metric.ball 0 1)) :
    IsAdmissibleRationalUnitaryGroup (unitaryInvariantSubgroup f) := by
  have hfin := open PaperLib.SeveralComplexVariables in
    finite_unitaryInvariantSubgroup_of_isRationalProperBallMap hf_holo hf hf_prop hf_rat
  have hfpf := open PaperLib.SeveralComplexVariables in
    isFixedPointFree_unitaryInvariantSubgroup_of_isRationalProperBallMap
      hf_holo hf hf_prop hf_rat
  refine PaperLib.SeveralComplexVariables.isAdmissibleRationalUnitaryGroup_of_forall_zpowers
    hfin hfpf fun U hU ↦ ?_
  have : Finite (unitaryInvariantSubgroup f) := hfin.to_subtype
  have hU_fin_sub : IsOfFinOrder (⟨U, hU⟩ : unitaryInvariantSubgroup f) := isOfFinOrder_of_finite _
  obtain ⟨k, hk_pos, hUk⟩ := isOfFinOrder_iff_pow_eq_one.mp hU_fin_sub
  have hU_fin : IsOfFinOrder U :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨k, hk_pos, congrArg Subtype.val hUk⟩
  have hm1 : 1 ≤ orderOf U := orderOf_pos_iff.mpr hU_fin
  have hfpf_U : IsFixedPointFreeUnitarySubgroup (Subgroup.zpowers U) := by
    intro V hV
    obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp hV
    exact hfpf (U ^ z) ((unitaryInvariantSubgroup f).zpow_mem hU z)
  exact PaperLib.SeveralComplexVariables.isAdmissibleRationalUnitaryGroup_zpowers_of_pairwise_sq
    hm1 hfpf_U
    (PaperLib.SeveralComplexVariables.odd_and_sq_of_two_eigenvalues_isRationalProperBallMap
      hf_holo hf hf_prop hf_rat hU)

/-- The unitary invariant subgroup of any rational proper holomorphic ball map is cyclic. -/
theorem isCyclic_unitaryInvariantSubgroup_of_isRationalProperBallMap
    {n N : ℕ} {f : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin N)}
    (hf_holo : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hf : Set.MapsTo f (Metric.ball 0 1) (Metric.ball 0 1))
    (hf_prop : IsProperMap (hf.restrict f (Metric.ball 0 1) (Metric.ball 0 1)))
    (hf_rat : IsRationalBallMapOn f (Metric.ball 0 1)) :
    IsCyclic (unitaryInvariantSubgroup f) :=
  (lichtblau_dangelo_unitaryInvariantSubgroup_of_isRationalProperBallMap
    hf_holo hf hf_prop hf_rat).isCyclic

/-- The unitary invariant subgroup of any rational proper holomorphic ball map is
fixed-point-free. -/
theorem isFixedPointFree_unitaryInvariantSubgroup_of_isRationalProperBallMap
    {n N : ℕ} {f : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin N)}
    (hf_holo : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hf : Set.MapsTo f (Metric.ball 0 1) (Metric.ball 0 1))
    (hf_prop : IsProperMap (hf.restrict f (Metric.ball 0 1) (Metric.ball 0 1)))
    (hf_rat : IsRationalBallMapOn f (Metric.ball 0 1)) :
    IsFixedPointFreeUnitarySubgroup (unitaryInvariantSubgroup f) :=
  (lichtblau_dangelo_unitaryInvariantSubgroup_of_isRationalProperBallMap
    hf_holo hf hf_prop hf_rat).isFixedPointFree

/-- The unitary invariant subgroup of any rational proper holomorphic ball map is finite. -/
theorem finite_unitaryInvariantSubgroup_of_isRationalProperBallMap
    {n N : ℕ} {f : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin N)}
    (hf_holo : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hf : Set.MapsTo f (Metric.ball 0 1) (Metric.ball 0 1))
    (hf_prop : IsProperMap (hf.restrict f (Metric.ball 0 1) (Metric.ball 0 1)))
    (hf_rat : IsRationalBallMapOn f (Metric.ball 0 1)) :
    (unitaryInvariantSubgroup f : Set (Matrix.unitaryGroup (Fin n) ℂ)).Finite :=
  (lichtblau_dangelo_unitaryInvariantSubgroup_of_isRationalProperBallMap
    hf_holo hf hf_prop hf_rat).finite

end PillarAndCorollaries

/-! ### 2. unconditional low-dimensional theorems and sharpness counterexamples (under standard Lean
  axioms) -/

section StandardLeanAxiomsWitnesses

/-- **Base Case (under standard Lean axioms) (`n = 0`)**: every subgroup of `Matrix.unitaryGroup
  (Fin 0) ℂ` is an
admissible rational unitary subgroup. -/
theorem isAdmissibleRationalUnitaryGroup_zero
    (G₀ : Subgroup (Matrix.unitaryGroup (Fin 0) ℂ)) :
    IsAdmissibleRationalUnitaryGroup G₀ := by
  refine ⟨1, Or.inl ⟨1, 1, norm_one, le_rfl, IsPrimitiveRoot.one, ?_⟩⟩
  ext U
  have hU1 : U = 1 := by
    ext i
    exact Fin.elim0 i
  subst hU1
  simp

/-- **Base Case (under standard Lean axioms) (`n = 1`, algebraic)**: every finite subgroup of
`Matrix.unitaryGroup (Fin 1) ℂ` is cyclic generated by a scalar primitive root of unity, hence an
admissible rational unitary subgroup. -/
theorem isAdmissibleRationalUnitaryGroup_of_finite_one
    (G₀ : Subgroup (Matrix.unitaryGroup (Fin 1) ℂ))
    (hG₀ : (G₀ : Set (Matrix.unitaryGroup (Fin 1) ℂ)).Finite) :
    IsAdmissibleRationalUnitaryGroup G₀ := by
  have : Finite G₀ := hG₀.to_subtype
  let entryHom : G₀ →* ℂ :=
    { toFun := fun u ↦ u.1.1 0 0
      map_one' := rfl
      map_mul' := fun u v ↦ by
        change (u.1.1 * v.1.1) 0 0 = u.1.1 0 0 * v.1.1 0 0
        simp [Matrix.mul_apply] }
  have hentry_inj : Function.Injective entryHom := by
    intro u v huv
    apply Subtype.ext
    apply Subtype.ext
    ext i j
    fin_cases i
    fin_cases j
    exact huv
  have hcyc : IsCyclic G₀ := isCyclic_of_injective_ringHom entryHom hentry_inj
  obtain ⟨g₀, hg₀⟩ := hcyc.exists_generator
  let η : ℂ := entryHom g₀
  have hη : ‖η‖ = 1 := by
    have hmem : star g₀.1.1 * g₀.1.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp g₀.1.2
    have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ ↦ M 0 0) hmem
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_mul', Matrix.one_apply_eq] at h00
    have hsq : ‖η‖ ^ 2 = 1 := by exact_mod_cast h00
    nlinarith [norm_nonneg η]
  have hg₀_fin : IsOfFinOrder g₀ := isOfFinOrder_of_finite g₀
  obtain ⟨k, hk_pos, hgk⟩ := isOfFinOrder_iff_pow_eq_one.mp hg₀_fin
  have hηk : η ^ k = 1 := by
    rw [← map_pow, hgk, map_one]
  let m : ℕ := orderOf η
  have hm_pos : 0 < m := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨k, hk_pos, hηk⟩)
  have hprim : IsPrimitiveRoot η m := IsPrimitiveRoot.iff_orderOf.mpr rfl
  have hg₀_eq : g₀.1 = scalarRootUnitary 1 η hη := by
    apply Subtype.ext
    ext i j
    fin_cases i
    fin_cases j
    simp only [scalarRootUnitary_val, Matrix.diagonal_apply_eq]
    rfl
  refine ⟨1, Or.inl ⟨m, η, hη, hm_pos, hprim, ?_⟩⟩
  have hmap1 : G₀.map (MulAut.conj 1).toMonoidHom = G₀ := by
    convert Subgroup.map_id G₀
    ext1 X
    simp
  rw [hmap1]
  ext U
  constructor
  · intro hU
    obtain ⟨z, hz⟩ := hg₀ ⟨U, hU⟩
    refine ⟨z, ?_⟩
    have hval := congrArg Subtype.val hz
    simpa [hg₀_eq] using hval
  · rintro ⟨z, rfl⟩
    rw [← hg₀_eq]
    exact Subgroup.zpow_mem G₀ g₀.2 z

/-- **Base Case (under standard Lean axioms) (`n = 1`, analytic)**: for *every* proper holomorphic
  ball map
`f : EuclideanSpace ℂ (Fin 1) → EuclideanSpace ℂ (Fin N)` (without assuming rationality),
`unitaryInvariantSubgroup f` is finite and is an admissible rational unitary subgroup. -/
theorem isAdmissibleRationalUnitaryGroup_unitaryInvariantSubgroup_of_isProperMap_one
    {N : ℕ} {f : EuclideanSpace ℂ (Fin 1) → EuclideanSpace ℂ (Fin N)}
    (hf_holo : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hf : Set.MapsTo f (Metric.ball 0 1) (Metric.ball 0 1))
    (hf_prop : IsProperMap (hf.restrict f (Metric.ball 0 1) (Metric.ball 0 1))) :
    (unitaryInvariantSubgroup f : Set (Matrix.unitaryGroup (Fin 1) ℂ)).Finite ∧
      IsAdmissibleRationalUnitaryGroup (unitaryInvariantSubgroup f) := by
  let e₀ : EuclideanSpace ℂ (Fin 1) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  let ι : ℂ →L[ℂ] EuclideanSpace ℂ (Fin 1) :=
    ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) e₀
  have hι_apply : ∀ w : ℂ, ι w = w • e₀ := fun w ↦ by simp [ι]
  have hι_norm : ∀ w : ℂ, ‖ι w‖ = ‖w‖ := fun w ↦ by rw [hι_apply, norm_smul, he₀_norm, mul_one]
  have hι_surj : ∀ z : EuclideanSpace ℂ (Fin 1), ι (z 0) = z := fun z ↦ by
    ext i
    fin_cases i
    simp [hι_apply, e₀]
  let z₀ : EuclideanSpace ℂ (Fin 1) := ι (1 / 2 : ℂ)
  have hz₀_ball : z₀ ∈ Metric.ball 0 1 := by
    rw [mem_ball_zero_iff, hι_norm]
    norm_num
  let F := hf.restrict f (Metric.ball 0 1) (Metric.ball 0 1)
  let y₀ : ↥(Metric.ball (0 : EuclideanSpace ℂ (Fin N)) 1) := F ⟨z₀, hz₀_ball⟩
  have hK₀_compact : IsCompact (F ⁻¹' {y₀}) := hf_prop.isCompact_preimage isCompact_singleton
  let K : Set (EuclideanSpace ℂ (Fin 1)) := Subtype.val '' (F ⁻¹' {y₀})
  have hK_compact : IsCompact K := hK₀_compact.image continuous_subtype_val
  let K_C : Set ℂ := (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℂ (Fin 1) →L[ℂ] ℂ) '' K
  have hK_C_compact : IsCompact K_C :=
    hK_compact.image (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℂ (Fin 1) →L[ℂ] ℂ).continuous
  have hK_C_sub : K_C ⊆ Metric.ball (0 : ℂ) 1 := by
    rintro _ ⟨z, ⟨x, _, rfl⟩, rfl⟩
    have hxz : ‖x.1‖ < 1 := mem_ball_zero_iff.mp x.2
    have hnorm_eq : ‖x.1 0‖ = ‖x.1‖ := by
      have h1 := hι_norm (x.1 0)
      rw [hι_surj x.1] at h1
      exact h1.symm
    simpa [mem_ball_zero_iff, hnorm_eq] using hxz
  have hK_C_fin : K_C.Finite := by
    by_contra hinf
    have hK_C_inf : K_C.Infinite := hinf
    obtain ⟨a₀, ha₀_mem, hacc⟩ :=
      hK_C_inf.exists_accPt_of_subset_isCompact hK_C_compact Subset.rfl
    have ha₀_ball : a₀ ∈ Metric.ball (0 : ℂ) 1 := hK_C_sub ha₀_mem
    let g : ℂ → EuclideanSpace ℂ (Fin N) := fun w ↦ f (ι w) - f z₀
    have hι_ball : Set.MapsTo ι (Metric.ball 0 1) (Metric.ball 0 1) := fun w hw ↦ by
      simpa [mem_ball_zero_iff, hι_norm] using hw
    have hg_holo : DifferentiableOn ℂ g (Metric.ball 0 1) :=
      (hf_holo.comp ι.differentiable.differentiableOn hι_ball).sub_const _
    have hg_an : AnalyticOnNhd ℂ g (Metric.ball 0 1) :=
      (Complex.analyticOnNhd_iff_differentiableOn isOpen_ball).mpr hg_holo
    have hfreq : ∃ᶠ w in 𝓝[≠] a₀, g w = 0 := by
      rw [frequently_nhdsWithin_iff]
      refine (accPt_iff_frequently.mp hacc).mono fun w ⟨hne, hw⟩ ↦ ⟨?_, hne⟩
      obtain ⟨z, ⟨x, hxF, rfl⟩, rfl⟩ := hw
      have hfx : f x.1 = f z₀ := congrArg Subtype.val hxF
      simp [g, hι_surj, hfx]
    have hg_zero : Set.EqOn g 0 (Metric.ball 0 1) :=
      hg_an.eqOn_zero_of_preconnected_of_frequently_eq_zero (convex_ball 0 1).isPreconnected
        ha₀_ball hfreq
    have hK_eq_ball : K = Metric.ball 0 1 := by
      ext z
      constructor
      · rintro ⟨x, _, rfl⟩
        exact x.2
      · intro hz
        have hz0_ball : z 0 ∈ Metric.ball (0 : ℂ) 1 := by
          have h1 := hι_norm (z 0)
          rw [hι_surj z] at h1
          simpa [mem_ball_zero_iff, ← h1] using hz
        have hfz : f z = f z₀ := by
          have hgz0 : g (z 0) = 0 := hg_zero hz0_ball
          simpa [g, hι_surj] using sub_eq_zero.mp hgz0
        refine ⟨⟨z, hz⟩, ?_, rfl⟩
        exact Subtype.ext hfz
    have _hE1_nontriv : Nontrivial (EuclideanSpace ℂ (Fin 1)) :=
      ⟨e₀, 0, fun h0 ↦ by simp [h0] at he₀_norm⟩
    have hball_closed : IsClosed (Metric.ball (0 : EuclideanSpace ℂ (Fin 1)) 1) :=
      hK_eq_ball ▸ hK_compact.isClosed
    have hcl_eq : closure (Metric.ball (0 : EuclideanSpace ℂ (Fin 1)) 1) =
        Metric.ball (0 : EuclideanSpace ℂ (Fin 1)) 1 := hball_closed.closure_eq
    rw [closure_ball (0 : EuclideanSpace ℂ (Fin 1)) one_ne_zero] at hcl_eq
    have he₀_cb : e₀ ∈ Metric.closedBall 0 1 := by simp [he₀_norm]
    have he₀_ball : e₀ ∈ Metric.ball 0 1 := hcl_eq ▸ he₀_cb
    rw [mem_ball_zero_iff, he₀_norm] at he₀_ball
    exact lt_irrefl _ he₀_ball
  let orbMap : Matrix.unitaryGroup (Fin 1) ℂ → ℂ :=
    fun U ↦ (unitaryLinearIsometryEquiv U z₀) 0
  have horb_inj : Function.Injective orbMap := by
    intro U₁ U₂ h12
    have h00 : U₁.1 0 0 * (1 / 2 : ℂ) = U₂.1 0 0 * (1 / 2 : ℂ) := by
      simpa [orbMap, unitaryLinearIsometryEquiv_apply, Matrix.mulVec, dotProduct, z₀, hι_apply,
        e₀] using h12
    have hentry : U₁.1 0 0 = U₂.1 0 0 := mul_right_cancel₀ (by norm_num) h00
    apply Subtype.ext
    ext i j
    fin_cases i
    fin_cases j
    exact hentry
  have hG_fin : (unitaryInvariantSubgroup f : Set (Matrix.unitaryGroup (Fin 1) ℂ)).Finite := by
    refine (hK_C_fin.preimage horb_inj.injOn).subset ?_
    intro U hU
    rw [mem_preimage]
    have hUz₀_ball : unitaryLinearIsometryEquiv U z₀ ∈ Metric.ball 0 1 :=
      mapsTo_unitaryLinearIsometryEquiv_ball U hz₀_ball
    have hfU : f (unitaryLinearIsometryEquiv U z₀) = f z₀ :=
      mem_unitaryInvariantSubgroup_iff.mp hU z₀ hz₀_ball
    refine ⟨unitaryLinearIsometryEquiv U z₀,
      ⟨⟨unitaryLinearIsometryEquiv U z₀, hUz₀_ball⟩, ?_, rfl⟩, rfl⟩
    exact Subtype.ext hfU
  exact ⟨hG_fin,
    isAdmissibleRationalUnitaryGroup_of_finite_one (unitaryInvariantSubgroup f) hG_fin⟩

/-- The diagonal complex reflection $\mathrm{diag}(1, -1) \in \mathrm{U}(2)$. -/
def coordReflectionUnitary : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨Matrix.diagonal ![1, -1], diagonal_mem_unitaryGroup _ fun i ↦ by
    fin_cases i <;> simp⟩

@[simp]
theorem coordReflectionUnitary_val :
    coordReflectionUnitary.1 = Matrix.diagonal ![(1 : ℂ), -1] := by
  rfl

/-- **Sharpness within cyclic finite unitary subgroups**: on `n = 2`, the cyclic subgroup generated
by `PaperLib.ProperBallMap.coordReflectionUnitary = diag(1, -1)` is cyclic and finite, yet fixes
`(1, 0) ≠ 0` and is therefore neither fixed-point-free nor an admissible rational unitary
subgroup. -/
theorem not_isAdmissibleRationalUnitaryGroup_cyclic_reflection :
    let G₀ : Subgroup (Matrix.unitaryGroup (Fin 2) ℂ) :=
      Subgroup.zpowers coordReflectionUnitary
    IsCyclic G₀ ∧
      (G₀ : Set (Matrix.unitaryGroup (Fin 2) ℂ)).Finite ∧
      ¬ IsFixedPointFreeUnitarySubgroup G₀ ∧
      ¬ IsAdmissibleRationalUnitaryGroup G₀ := by
  intro G₀
  have hR_sq : coordReflectionUnitary ^ 2 = 1 := by
    rw [sq]
    apply Subtype.ext
    change coordReflectionUnitary.1 * coordReflectionUnitary.1 = 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hR_sq_int : coordReflectionUnitary ^ (2 : ℤ) = 1 :=
    zpow_natCast coordReflectionUnitary 2 ▸ hR_sq
  have hfin : (G₀ : Set (Matrix.unitaryGroup (Fin 2) ℂ)).Finite := by
    refine (({1, coordReflectionUnitary} : Set (Matrix.unitaryGroup (Fin 2) ℂ)).toFinite).subset ?_
    intro U hU
    obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp hU
    have hz : coordReflectionUnitary ^ z = coordReflectionUnitary ^ (z % 2) := by
      conv_lhs => rw [← Int.emod_add_mul_ediv z 2]
      rw [zpow_add, zpow_mul, hR_sq_int, one_zpow, mul_one]
    rw [hz]
    rcases Int.emod_two_eq_zero_or_one z with h0 | h1
    · rw [h0]
      simp
    · rw [h1]
      simp
  have hR_ne_one : coordReflectionUnitary ≠ 1 := by
    intro h1
    have h11 := congrArg (fun U : Matrix.unitaryGroup (Fin 2) ℂ ↦ U.1 1 1) h1
    simp at h11
    norm_num at h11
  have hnot_fpf : ¬ IsFixedPointFreeUnitarySubgroup G₀ := by
    intro hfpf
    let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
    have he₀_ne : e₀ ≠ 0 := by
      intro h0
      have hc := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) h0
      simp [e₀] at hc
    refine hfpf coordReflectionUnitary (Subgroup.mem_zpowers _) hR_ne_one e₀ he₀_ne ?_
    ext i
    fin_cases i <;> simp [unitaryLinearIsometryEquiv_apply, Matrix.mulVec_diagonal, e₀]
  exact ⟨inferInstance, hfin, hnot_fpf, fun hadm ↦ hnot_fpf hadm.isFixedPointFree⟩

/-- **Sharpness of properness**: on `n = N = 2`, the map `f(z₁, z₂) = (z₁² / 2, z₂² / 2)` is
complex differentiable on `Metric.ball 0 1`, maps `Metric.ball 0 1` into `Metric.ball 0 1`, and is
rational without poles on `Metric.ball 0 1`, yet its restriction to `Metric.ball 0 1` is not
proper, and `unitaryInvariantSubgroup f` is neither cyclic nor fixed-point-free nor an admissible
rational unitary subgroup. -/
theorem exists_rational_ball_map_not_isProperMap_not_admissible :
    ∃ (f : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2))
      (hf : Set.MapsTo f (Metric.ball 0 1) (Metric.ball 0 1)),
      DifferentiableOn ℂ f (Metric.ball 0 1) ∧
      IsRationalBallMapOn f (Metric.ball 0 1) ∧
      ¬ IsProperMap (hf.restrict f (Metric.ball 0 1) (Metric.ball 0 1)) ∧
      ¬ IsCyclic (unitaryInvariantSubgroup f) ∧
      ¬ IsFixedPointFreeUnitarySubgroup (unitaryInvariantSubgroup f) ∧
      ¬ IsAdmissibleRationalUnitaryGroup (unitaryInvariantSubgroup f) := by
  let f : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2) :=
    fun z ↦ WithLp.toLp 2 ![z 0 ^ 2 / 2, z 1 ^ 2 / 2]
  have hf_norm_sq : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin 2)) 1,
      ‖f z‖ ^ 2 ≤ 1 / 2 := by
    intro z hz
    rw [mem_closedBall_zero_iff] at hz
    have hsum : ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 ≤ 1 := by
      have hsq : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
      rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hsq
    have _hz0 : ‖z 0‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖z 1‖]
    have _hz1 : ‖z 1‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖z 0‖]
    have hz04 : (‖z 0‖ ^ 2) ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖z 0‖]
    have hz14 : (‖z 1‖ ^ 2) ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖z 1‖]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have hc0 : ‖f z 0‖ ^ 2 = (‖z 0‖ ^ 2) ^ 2 / 4 := by
      change ‖z 0 ^ 2 / 2‖ ^ 2 = _
      rw [norm_div, norm_pow, Complex.norm_ofNat]
      ring
    have hc1 : ‖f z 1‖ ^ 2 = (‖z 1‖ ^ 2) ^ 2 / 4 := by
      change ‖z 1 ^ 2 / 2‖ ^ 2 = _
      rw [norm_div, norm_pow, Complex.norm_ofNat]
      ring
    rw [hc0, hc1]
    linarith
  have hf_maps : Set.MapsTo f (Metric.ball 0 1) (Metric.ball 0 1) := by
    intro z hz
    rw [mem_ball_zero_iff]
    have hsq : ‖f z‖ ^ 2 ≤ 1 / 2 := hf_norm_sq z (ball_subset_closedBall hz)
    nlinarith [norm_nonneg (f z)]
  have hf_rat : IsRationalBallMapOn f (Metric.ball 0 1) := by
    refine ⟨![MvPolynomial.X 0 ^ 2, MvPolynomial.X 1 ^ 2], MvPolynomial.C 2,
      fun _ _ ↦ by simp, fun z _ j ↦ ?_⟩
    fin_cases j <;> simp [f]
  have hf_holo : DifferentiableOn ℂ f (Metric.ball 0 1) := hf_rat.differentiableOn
  have hf_not_prop : ¬ IsProperMap (hf_maps.restrict f (Metric.ball 0 1) (Metric.ball 0 1)) := by
    intro hprop
    let B : Set (EuclideanSpace ℂ (Fin 2)) := Metric.ball 0 1
    let K_amb : Set (EuclideanSpace ℂ (Fin 2)) := Metric.closedBall 0 (3 / 4)
    have hK_sub : K_amb ⊆ B := closedBall_subset_ball (by norm_num)
    let K_sub : Set ↥B := Subtype.val ⁻¹' K_amb
    have himg_K : Subtype.val '' K_sub = K_amb := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact hx
      · intro hy
        exact ⟨⟨y, hK_sub hy⟩, hy, rfl⟩
    have hK_sub_compact : IsCompact K_sub :=
      Topology.IsInducing.subtypeVal.isCompact_iff.mpr
        (himg_K ▸ isCompact_closedBall (0 : EuclideanSpace ℂ (Fin 2)) (3 / 4))
    let F := hf_maps.restrict f B B
    have hpre_univ : F ⁻¹' K_sub = Set.univ := by
      ext x
      simp only [mem_preimage, mem_univ, iff_true, K_sub, K_amb, mem_closedBall_zero_iff]
      change ‖f x.1‖ ≤ 3 / 4
      have hsq : ‖f x.1‖ ^ 2 ≤ 1 / 2 := hf_norm_sq x.1 (ball_subset_closedBall x.2)
      nlinarith [norm_nonneg (f x.1)]
    have huniv_compact : IsCompact (Set.univ : Set ↥B) :=
      hpre_univ ▸ hprop.isCompact_preimage hK_sub_compact
    have hB_compact : IsCompact B := by
      have himg : Subtype.val '' (Set.univ : Set ↥B) = B := by
        ext z
        simp [B]
      exact himg ▸ huniv_compact.image continuous_subtype_val
    let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
    have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
    have : Nontrivial (EuclideanSpace ℂ (Fin 2)) := ⟨e₀, 0, fun h0 ↦ by simp [h0] at he₀_norm⟩
    have hcl_eq : closure B = B := hB_compact.isClosed.closure_eq
    rw [closure_ball (0 : EuclideanSpace ℂ (Fin 2)) one_ne_zero] at hcl_eq
    have he₀_cb : e₀ ∈ Metric.closedBall 0 1 := by simp [he₀_norm]
    have he₀_B : e₀ ∈ B := hcl_eq ▸ he₀_cb
    rw [mem_ball_zero_iff, he₀_norm] at he₀_B
    exact lt_irrefl _ he₀_B
  let R₁ : Matrix.unitaryGroup (Fin 2) ℂ :=
    ⟨Matrix.diagonal ![-1, 1], diagonal_mem_unitaryGroup _ fun i ↦ by fin_cases i <;> simp⟩
  let R₂ : Matrix.unitaryGroup (Fin 2) ℂ := coordReflectionUnitary
  have hR₁_mem : R₁ ∈ unitaryInvariantSubgroup f := by
    rw [mem_unitaryInvariantSubgroup_iff]
    intro z _
    ext j
    fin_cases j <;> simp [f, R₁, unitaryLinearIsometryEquiv_apply, Matrix.mulVec_diagonal]
  have hR₂_mem : R₂ ∈ unitaryInvariantSubgroup f := by
    rw [mem_unitaryInvariantSubgroup_iff]
    intro z _
    ext j
    fin_cases j <;> simp [f, R₂, unitaryLinearIsometryEquiv_apply, Matrix.mulVec_diagonal]
  have hR₁_ne_one : R₁ ≠ 1 := by
    intro h1
    have h00 := congrArg (fun U : Matrix.unitaryGroup (Fin 2) ℂ ↦ U.1 0 0) h1
    simp [R₁] at h00
    norm_num at h00
  have hR₂_ne_one : R₂ ≠ 1 := by
    intro h1
    have h11 := congrArg (fun U : Matrix.unitaryGroup (Fin 2) ℂ ↦ U.1 1 1) h1
    simp [R₂] at h11
    norm_num at h11
  have hR₁_ne_R₂ : R₁ ≠ R₂ := by
    intro h12
    have h00 := congrArg (fun U : Matrix.unitaryGroup (Fin 2) ℂ ↦ U.1 0 0) h12
    simp [R₁, R₂] at h00
    norm_num at h00
  have hR₁_sq : R₁ ^ 2 = 1 := by
    rw [sq]
    apply Subtype.ext
    change R₁.1 * R₁.1 = 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [R₁]
  have hR₂_sq : R₂ ^ 2 = 1 := by
    rw [sq]
    apply Subtype.ext
    change R₂.1 * R₂.1 = 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [R₂]
  have hf_not_fpf : ¬ IsFixedPointFreeUnitarySubgroup (unitaryInvariantSubgroup f) := by
    intro hfpf
    let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
    have he₀_ne : e₀ ≠ 0 := by
      intro h0
      have hc := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) h0
      simp [e₀] at hc
    refine hfpf R₂ hR₂_mem hR₂_ne_one e₀ he₀_ne ?_
    ext i
    fin_cases i <;> simp [R₂, unitaryLinearIsometryEquiv_apply, Matrix.mulVec_diagonal, e₀]
  have hf_not_cyc : ¬ IsCyclic (unitaryInvariantSubgroup f) := by
    intro hcyc
    obtain ⟨g, hg⟩ := hcyc.exists_generator
    let r₁ : unitaryInvariantSubgroup f := ⟨R₁, hR₁_mem⟩
    let r₂ : unitaryInvariantSubgroup f := ⟨R₂, hR₂_mem⟩
    have hr₁_ne : r₁ ≠ 1 := fun h ↦ hR₁_ne_one (congrArg Subtype.val h)
    have hr₂_ne : r₂ ≠ 1 := fun h ↦ hR₂_ne_one (congrArg Subtype.val h)
    have hr₁_sq : r₁ ^ 2 = 1 := Subtype.ext hR₁_sq
    have hr₂_sq : r₂ ^ 2 = 1 := Subtype.ext hR₂_sq
    obtain ⟨z₁, hz₁⟩ := Subgroup.mem_zpowers_iff.mp (hg r₁)
    obtain ⟨z₂, hz₂⟩ := Subgroup.mem_zpowers_iff.mp (hg r₂)
    have hz₁_ne0 : z₁ ≠ 0 := by
      rintro rfl
      exact hr₁_ne hz₁.symm
    have hg_zpow_zero : g ^ (2 * z₁) = 1 := by
      rw [mul_comm, zpow_mul, zpow_ofNat, hz₁, hr₁_sq]
    have hg_fin : IsOfFinOrder g := by
      rcases lt_or_gt_of_ne hz₁_ne0 with hneg | hpos
      · refine isOfFinOrder_iff_pow_eq_one.mpr ⟨(2 * (-z₁)).toNat, by omega, ?_⟩
        rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
        have hinv : (g ^ (2 * z₁))⁻¹ = 1 := by rw [hg_zpow_zero, inv_one]
        rwa [← zpow_neg, ← mul_neg] at hinv
      · refine isOfFinOrder_iff_pow_eq_one.mpr ⟨(2 * z₁).toNat, by omega, ?_⟩
        rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
        exact hg_zpow_zero
    let m : ℕ := orderOf g
    have hm_pos : 0 < m := orderOf_pos_iff.mpr hg_fin
    have hm_int_pos : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm_pos
    have hgm_int : g ^ (m : ℤ) = 1 := zpow_natCast g m ▸ pow_orderOf_eq_one g
    have hmod_inv : ∀ (r : unitaryInvariantSubgroup f) (z : ℤ),
        g ^ z = r → r ≠ 1 → r ^ 2 = 1 →
          g ^ (z % (m : ℤ)).toNat = r ∧ 2 * (z % (m : ℤ)).toNat = m := by
      intro r z hz hr1 hrsq
      let a : ℕ := (z % (m : ℤ)).toNat
      have ha0 : 0 ≤ z % (m : ℤ) := Int.emod_nonneg z hm_int_pos.ne'
      have ha_lt : a < m := (Int.toNat_lt ha0).2 (Int.emod_lt_of_pos z hm_int_pos)
      have hga : g ^ a = r := by
        rw [← hz]
        conv_rhs => rw [← Int.emod_add_mul_ediv z (m : ℤ)]
        rw [zpow_add, zpow_mul, hgm_int, one_zpow, mul_one, ← zpow_natCast, Int.toNat_of_nonneg ha0]
      have ha_pos : 0 < a := by
        rcases Nat.eq_zero_or_pos a with ha_eq | hp
        · rw [ha_eq, pow_zero] at hga
          exact False.elim (hr1 hga.symm)
        · exact hp
      have hg2a : g ^ (2 * a) = 1 := by
        rw [mul_comm, pow_mul, hga, hrsq]
      obtain ⟨c, hc⟩ := orderOf_dvd_iff_pow_eq_one.mpr hg2a
      have hc1 : c = 1 := by nlinarith
      rw [hc1, mul_one] at hc
      exact ⟨hga, hc⟩
    obtain ⟨hga1, ha₁⟩ := hmod_inv r₁ z₁ hz₁ hr₁_ne hr₁_sq
    obtain ⟨hga2, ha₂⟩ := hmod_inv r₂ z₂ hz₂ hr₂_ne hr₂_sq
    have ha_eq : (z₁ % (m : ℤ)).toNat = (z₂ % (m : ℤ)).toNat := by omega
    have hr_eq : r₁ = r₂ := hga1.symm.trans (ha_eq ▸ hga2)
    exact hR₁_ne_R₂ (congrArg Subtype.val hr_eq)
  exact ⟨f, hf_maps, hf_holo, hf_rat, hf_not_prop, hf_not_cyc, hf_not_fpf,
    fun hadm ↦ hf_not_fpf hadm.isFixedPointFree⟩

end StandardLeanAxiomsWitnesses

end PaperLib.ProperBallMap
