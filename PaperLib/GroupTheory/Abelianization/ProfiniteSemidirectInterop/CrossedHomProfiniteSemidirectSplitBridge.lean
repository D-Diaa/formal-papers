/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Cohomology.SchurExtension.CrossedHomExtensions
public import PaperLib.GroupTheory.Profinite.SemidirectFactor
public import TauCeti.GroupTheory.GroupExtension.Of.Surjective

import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.GroupTheory.GroupExtension.Basic
import Mathlib.GroupTheory.GroupExtension.Defs
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import TauCeti.Algebra.GroupAction.Trivial
import TauCeti.GroupTheory.GroupExtension.Basic
import TauCeti.GroupTheory.GroupExtension.Cohomology
import TauCeti.GroupTheory.GroupExtension.FactorSetOfSection
import TauCeti.GroupTheory.GroupExtension.Of.FactorSet
import TauCeti.Topology.Algebra.Group.Profinite.EmbeddingProblem.Extension
import TauCeti.Topology.Algebra.Group.Profinite.ProP.Product

/-!
# Crossed Homomorphism Torsors, Semidirect Factors, and Profinite Splitting Bridges

This module bridges low-degree group cohomology (`CrossedHom`, `FirstCohomology`,
`TauCeti.FactorSet`, `SecondCohomology`), group extensions (`GroupExtension.ofSurjective`,
`GroupExtension.ofMulEquivKer`, `AbelianExtension`), and topological/profinite semidirect factors
(`ContinuousMonoidHom.IsSemidirectFactor`, `Subgroup.IsSemidirectFactor`,
`ProfiniteGrp.IsFreeProP`) under standard Lean axioms.

## Main definitions and results

* **Crossed homomorphism torsor on splittings**: `twistSplitting`, `splittingDiff`,
  `splittings_torsor_over_crossedHom`, `crossedHomEquivSplittingOfBasepoint`,
  `isConj_iff_splittingDiff_mem_principal`, `firstCohomologyEquivConjClassesOfSplitting`,
  `firstCohomology_bijects_conjClasses_of_splitting`, and specializations to
  `GroupExtension.ofSurjective` and `GroupExtension.ofMulEquivKer`.
* **Semidirect factors and vanishing of `H²`**: `isSemidirectFactor_of_continuousSplitting`,
  `range_isSemidirectFactor_of_continuousSplitting`,
  `exists_normal_complement_of_continuousSplitting`,
  `continuousSplitting_iff_splitting_of_discrete`, `retraction_iff_splitting_of_commGroup`,
  `isSemidirectFactor_iff_zeroH2Class`, `subgroup_isSemidirectFactor_iff_zeroH2Class`, and
  `abelianExtension_retraction_iff_zeroH2Class`.
* **Projective lifting splits for free pro-`p` quotients**: `freeProP_ofSurjective_splits`,
  `freeProP_ofSurjective_exists_semidirectFactor`, `freeProP_extension_of_proP_kernel_splits`,
  `freeProP_abelianExtension_factorSet_coboundary`,
  `freeProP_ofSurjective_kernel_isProP_splits`, and the positive profinite witness
  `freeProP_padicInt_prod_splits`.
* **Explicit non-splitting witness on `ℤ/2ℤ ↪ ℤ/4ℤ ↠ ℤ/2ℤ`**: `zmodFourToZModTwo`,
  `zmodTwoMulEquivKer`, `zmodFourCanonicalSection`, `zmodTwoCarryFactorSet`,
  `zmodTwoToZModFour_nonsplit_cocycle`, `zmodTwoToZModFour_range_not_isSemidirectFactor`, and
  `zmodTwoToZModFour_not_isFreeProP_obstruction`.
-/

public section

namespace GroupTheory.FactorSetSchreierInterop

open GroupTheory.InverseWreathCohom groupCohomology

universe u v w

/-! ## Section 1: Crossed Homomorphism Torsor on Splittings and `H¹` Conjugacy Classification -/

section SplittingTorsor

variable {A : Type u} {E : Type v} {Q : Type w}
  [CommGroup A] [Group E] [Group Q] [MulDistribMulAction Q A]

/-- Twist a splitting `s : S.Splitting` by a crossed homomorphism `f : CrossedHom Q A`, sending
`q ↦ S.inl (f q) * s q`. -/
def twistSplitting (S : GroupExtension A E Q) (hact : TauCeti.GroupExtension.InducesAction S)
    (f : CrossedHom Q A) (s : S.Splitting) : S.Splitting where
  toFun q := S.inl (f q) * s q
  map_one' := by simp
  map_mul' q₁ q₂ := by
    have hconj : S.inl (q₁ • f q₂) * s q₁ = s q₁ * S.inl (f q₂) := by
      rw [TauCeti.GroupExtension.inl_smul s.toSection hact q₁ (f q₂)]
      change s q₁ * S.inl (f q₂) * (s q₁)⁻¹ * s q₁ = s q₁ * S.inl (f q₂)
      rw [inv_mul_cancel_right]
    rw [f.map_mul, map_mul S.inl, map_mul s]
    calc
      S.inl (f q₁) * S.inl (q₁ • f q₂) * (s q₁ * s q₂)
          = S.inl (f q₁) * (S.inl (q₁ • f q₂) * s q₁) * s q₂ := by group
      _ = S.inl (f q₁) * (s q₁ * S.inl (f q₂)) * s q₂ := by rw [hconj]
      _ = S.inl (f q₁) * s q₁ * (S.inl (f q₂) * s q₂) := by group
  rightInverse_rightHom q := by
    simp [S.rightHom_inl, s.rightHom_splitting]

@[simp] theorem twistSplitting_apply (S : GroupExtension A E Q)
    (hact : TauCeti.GroupExtension.InducesAction S) (f : CrossedHom Q A) (s : S.Splitting)
    (q : Q) :
    twistSplitting S hact f s q = S.inl (f q) * s q := (rfl)

@[simp] theorem twistSplitting_one (S : GroupExtension A E Q)
    (hact : TauCeti.GroupExtension.InducesAction S) (s : S.Splitting) :
    twistSplitting S hact 1 s = s :=
  DFunLike.ext _ _ fun q ↦ by simp

@[simp] theorem twistSplitting_mul (S : GroupExtension A E Q)
    (hact : TauCeti.GroupExtension.InducesAction S) (f₁ f₂ : CrossedHom Q A) (s : S.Splitting) :
    twistSplitting S hact (f₁ * f₂) s =
      twistSplitting S hact f₁ (twistSplitting S hact f₂ s) :=
  DFunLike.ext _ _ fun q ↦ by
    simp only [twistSplitting_apply, CrossedHom.mul_apply, map_mul, mul_assoc]

/-- The crossed homomorphism measuring the difference between two splittings `s₁` and `s₂`,
characterized by `S.inl (splittingDiff S hact s₁ s₂ q) = s₁ q * (s₂ q)⁻¹`. -/
noncomputable def splittingDiff (S : GroupExtension A E Q)
    (hact : TauCeti.GroupExtension.InducesAction S) (s₁ s₂ : S.Splitting) : CrossedHom Q A where
  toFun := TauCeti.GroupExtension.sectionDiff s₁.toSection s₂.toSection
  map_mul' q₁ q₂ := by
    apply S.inl_injective
    rw [TauCeti.GroupExtension.inl_sectionDiff, map_mul S.inl,
      TauCeti.GroupExtension.inl_sectionDiff,
      TauCeti.GroupExtension.inl_smul s₂.toSection hact q₁,
      TauCeti.GroupExtension.inl_sectionDiff]
    change s₁ (q₁ * q₂) * (s₂ (q₁ * q₂))⁻¹ =
      s₁ q₁ * (s₂ q₁)⁻¹ * (s₂ q₁ * (s₁ q₂ * (s₂ q₂)⁻¹) * (s₂ q₁)⁻¹)
    rw [map_mul s₁, map_mul s₂, mul_inv_rev]
    group

@[simp] theorem inl_splittingDiff (S : GroupExtension A E Q)
    (hact : TauCeti.GroupExtension.InducesAction S) (s₁ s₂ : S.Splitting) (q : Q) :
    S.inl (splittingDiff S hact s₁ s₂ q) = s₁ q * (s₂ q)⁻¹ :=
  TauCeti.GroupExtension.inl_sectionDiff s₁.toSection s₂.toSection q

@[simp] theorem splittingDiff_self (S : GroupExtension A E Q)
    (hact : TauCeti.GroupExtension.InducesAction S) (s : S.Splitting) :
    splittingDiff S hact s s = 1 :=
  CrossedHom.ext fun q ↦ S.inl_injective <| by simp

@[simp] theorem twistSplitting_splittingDiff (S : GroupExtension A E Q)
    (hact : TauCeti.GroupExtension.InducesAction S) (s₁ s₂ : S.Splitting) :
    twistSplitting S hact (splittingDiff S hact s₁ s₂) s₂ = s₁ :=
  DFunLike.ext _ _ fun q ↦ by simp

@[simp] theorem splittingDiff_twistSplitting (S : GroupExtension A E Q)
    (hact : TauCeti.GroupExtension.InducesAction S) (f : CrossedHom Q A) (s : S.Splitting) :
    splittingDiff S hact (twistSplitting S hact f s) s = f :=
  CrossedHom.ext fun q ↦ S.inl_injective <| by simp

@[simp] theorem splittingDiff_mul_trans (S : GroupExtension A E Q)
    (hact : TauCeti.GroupExtension.InducesAction S) (s₁ s₂ s₃ : S.Splitting) :
    splittingDiff S hact s₁ s₂ * splittingDiff S hact s₂ s₃ = splittingDiff S hact s₁ s₃ :=
  CrossedHom.ext fun q ↦ S.inl_injective <| by
    simp only [CrossedHom.mul_apply, map_mul, inl_splittingDiff]
    group

private theorem splittingDiff_twistSplitting_twistSplitting (S : GroupExtension A E Q)
    (hact : TauCeti.GroupExtension.InducesAction S) (f₁ f₂ : CrossedHom Q A) (s₀ : S.Splitting) :
    splittingDiff S hact (twistSplitting S hact f₁ s₀) (twistSplitting S hact f₂ s₀) = f₁ / f₂ :=
  CrossedHom.ext fun q ↦ S.inl_injective <| by
    rw [inl_splittingDiff, twistSplitting_apply, twistSplitting_apply, CrossedHom.div_apply,
      map_div, div_eq_mul_inv, mul_inv_rev]
    group

/-- **Crossed homomorphisms act simply transitively on splittings**: for any extension `S` inducing
the given action on its abelian kernel `A`, `CrossedHom Q A` is a torsor on `S.Splitting`. -/
theorem splittings_torsor_over_crossedHom (S : GroupExtension A E Q)
    (hact : TauCeti.GroupExtension.InducesAction S) (s₁ s₂ : S.Splitting) :
    ∃! f : CrossedHom Q A, twistSplitting S hact f s₂ = s₁ :=
  ⟨splittingDiff S hact s₁ s₂, twistSplitting_splittingDiff S hact s₁ s₂, fun f hf ↦ by
    rw [← hf, splittingDiff_twistSplitting]⟩

/-- Given a basepoint splitting `s₀ : S.Splitting`, twisting `s₀` yields an explicit bijection
between `CrossedHom Q A` and `S.Splitting`. -/
noncomputable def crossedHomEquivSplittingOfBasepoint (S : GroupExtension A E Q)
    (hact : TauCeti.GroupExtension.InducesAction S) (s₀ : S.Splitting) :
    CrossedHom Q A ≃ S.Splitting where
  toFun f := twistSplitting S hact f s₀
  invFun s := splittingDiff S hact s s₀
  left_inv f := splittingDiff_twistSplitting S hact f s₀
  right_inv s := twistSplitting_splittingDiff S hact s s₀

@[simp] theorem crossedHomEquivSplittingOfBasepoint_apply (S : GroupExtension A E Q)
    (hact : TauCeti.GroupExtension.InducesAction S) (s₀ : S.Splitting) (f : CrossedHom Q A) :
    crossedHomEquivSplittingOfBasepoint S hact s₀ f = twistSplitting S hact f s₀ := (rfl)

@[simp] theorem crossedHomEquivSplittingOfBasepoint_symm_apply (S : GroupExtension A E Q)
    (hact : TauCeti.GroupExtension.InducesAction S) (s₀ s : S.Splitting) :
    (crossedHomEquivSplittingOfBasepoint S hact s₀).symm s = splittingDiff S hact s s₀ := (rfl)

/-- Two splittings of `S` are `A`-conjugate if and only if their difference crossed homomorphism
is principal (`1`-coboundary). -/
theorem isConj_iff_splittingDiff_mem_principal (S : GroupExtension A E Q)
    (hact : TauCeti.GroupExtension.InducesAction S) (s₁ s₂ : S.Splitting) :
    S.IsConj s₁ s₂ ↔ splittingDiff S hact s₁ s₂ ∈ principalCrossedHomSubgroup Q A := by
  rw [GroupExtension.IsConj, mem_principalCrossedHomSubgroup_iff]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a⁻¹, fun q ↦ S.inl_injective ?_⟩
    have hq : s₁ q = S.inl a * s₂ q * (S.inl a)⁻¹ := congrFun ha q
    have hsm : S.inl (q • a⁻¹) = s₂ q * (S.inl a)⁻¹ * (s₂ q)⁻¹ := by
      rw [TauCeti.GroupExtension.inl_smul s₂.toSection hact q, map_inv]
      rfl
    have hcomm : S.inl (q • a⁻¹) * S.inl a = S.inl a * S.inl (q • a⁻¹) := by
      rw [← map_mul, ← map_mul, mul_comm]
    rw [inl_splittingDiff, map_div, div_eq_mul_inv, map_inv, inv_inv, hcomm, hsm, hq]
    group
  · rintro ⟨a, ha⟩
    refine ⟨a⁻¹, funext fun q ↦ ?_⟩
    have hq := congrArg S.inl (ha q)
    rw [inl_splittingDiff, map_div, div_eq_mul_inv] at hq
    have hsm : S.inl (q • a) = s₂ q * S.inl a * (s₂ q)⁻¹ := by
      rw [TauCeti.GroupExtension.inl_smul s₂.toSection hact q]
      rfl
    have hcomm : S.inl (q • a) * (S.inl a)⁻¹ = (S.inl a)⁻¹ * S.inl (q • a) := by
      rw [← map_inv, ← map_mul, ← map_mul, mul_comm]
    rw [hcomm, hsm] at hq
    calc
      s₁ q = s₁ q * (s₂ q)⁻¹ * s₂ q := by group
      _ = (S.inl a)⁻¹ * (s₂ q * S.inl a * (s₂ q)⁻¹) * s₂ q := by rw [← hq]
      _ = S.inl a⁻¹ * s₂ q * (S.inl a⁻¹)⁻¹ := by rw [map_inv]; group

/-- Explicit bijection between `FirstCohomology Q A` and `S.ConjClasses`, induced by a basepoint
splitting `s₀ : S.Splitting`. -/
noncomputable def firstCohomologyEquivConjClassesOfSplitting (S : GroupExtension A E Q)
    (hact : TauCeti.GroupExtension.InducesAction S) (s₀ : S.Splitting) :
    FirstCohomology Q A ≃ S.ConjClasses where
  toFun := Quotient.lift (fun f ↦ Quotient.mk _ (twistSplitting S hact f s₀)) fun f₁ f₂ h ↦ by
    apply Quotient.sound
    change S.IsConj (twistSplitting S hact f₁ s₀) (twistSplitting S hact f₂ s₀)
    rw [isConj_iff_splittingDiff_mem_principal S hact, splittingDiff_twistSplitting_twistSplitting]
    have hinv := inv_mem (QuotientGroup.leftRel_apply.mp h)
    simpa only [mul_inv_rev, inv_inv, div_eq_mul_inv, mul_comm] using hinv
  invFun := Quotient.lift (fun s ↦ firstCohomologyMk (splittingDiff S hact s s₀))
    fun s₁ s₂ h ↦ by
      rw [firstCohomologyMk_eq_iff]
      have hconj : S.IsConj s₁ s₂ := h
      rw [isConj_iff_splittingDiff_mem_principal S hact] at hconj
      have hdiv : splittingDiff S hact s₁ s₀ / splittingDiff S hact s₂ s₀ =
          splittingDiff S hact s₁ s₂ := by
        rw [div_eq_iff_eq_mul, splittingDiff_mul_trans]
      rwa [hdiv]
  left_inv x := by
    induction x using Quotient.inductionOn with
    | h f =>
      change Quotient.lift _ _ (Quotient.mk _ (twistSplitting S hact f s₀)) = Quotient.mk _ f
      rw [Quotient.lift_mk, splittingDiff_twistSplitting, firstCohomologyMk_eq_mk]
  right_inv c := by
    induction c using Quotient.inductionOn with
    | h s =>
      rw [Quotient.lift_mk, firstCohomologyMk_eq_mk]
      exact congrArg (Quotient.mk _) (twistSplitting_splittingDiff S hact s s₀)

@[simp] theorem firstCohomologyEquivConjClassesOfSplitting_mk (S : GroupExtension A E Q)
    (hact : TauCeti.GroupExtension.InducesAction S) (s₀ : S.Splitting) (f : CrossedHom Q A) :
    firstCohomologyEquivConjClassesOfSplitting S hact s₀ (firstCohomologyMk f) =
      Quotient.mk _ (twistSplitting S hact f s₀) := by
  rw [firstCohomologyMk_eq_mk]
  rfl

/-- **Conjugacy classification of splittings**: for any split extension `S` with abelian kernel
`A` inducing the given action, `FirstCohomology Q A` bijects canonically with `S.ConjClasses`. -/
theorem firstCohomology_bijects_conjClasses_of_splitting (S : GroupExtension A E Q)
    (hact : TauCeti.GroupExtension.InducesAction S) (s₀ : S.Splitting) :
    ∃ e : FirstCohomology Q A ≃ S.ConjClasses,
      ∀ f : CrossedHom Q A, e (firstCohomologyMk f) =
        Quotient.mk _ (twistSplitting S hact f s₀) :=
  ⟨firstCohomologyEquivConjClassesOfSplitting S hact s₀,
    firstCohomologyEquivConjClassesOfSplitting_mk S hact s₀⟩

/-- Specialization of `isConj_iff_splittingDiff_mem_principal` to
`GroupExtension.ofMulEquivKer hπ e`. -/
theorem ofMulEquivKer_isConj_iff_principal {π : E →* Q} (hπ : Function.Surjective π)
    (e : A ≃* π.ker)
    (hact : TauCeti.GroupExtension.InducesAction (GroupExtension.ofMulEquivKer hπ e))
    (s₁ s₂ : (GroupExtension.ofMulEquivKer hπ e).Splitting) :
    (GroupExtension.ofMulEquivKer hπ e).IsConj s₁ s₂ ↔
      splittingDiff (GroupExtension.ofMulEquivKer hπ e) hact s₁ s₂ ∈
        principalCrossedHomSubgroup Q A :=
  isConj_iff_splittingDiff_mem_principal (GroupExtension.ofMulEquivKer hπ e) hact s₁ s₂

/-- Specialization of `firstCohomologyEquivConjClassesOfSplitting` to
`GroupExtension.ofMulEquivKer hπ e`. -/
noncomputable def ofMulEquivKerFirstCohomologyEquivConjClasses {π : E →* Q}
    (hπ : Function.Surjective π) (e : A ≃* π.ker)
    (hact : TauCeti.GroupExtension.InducesAction (GroupExtension.ofMulEquivKer hπ e))
    (s₀ : (GroupExtension.ofMulEquivKer hπ e).Splitting) :
    FirstCohomology Q A ≃ (GroupExtension.ofMulEquivKer hπ e).ConjClasses :=
  firstCohomologyEquivConjClassesOfSplitting (GroupExtension.ofMulEquivKer hπ e) hact s₀

end SplittingTorsor

/-- Specialization of `splittings_torsor_over_crossedHom` to `GroupExtension.ofSurjective hπ`
when `E` is commutative (so `π.ker` is canonically a `CommGroup`). -/
theorem ofSurjective_splittings_torsor {E : Type v} {Q : Type w} [CommGroup E] [Group Q]
    {π : E →* Q} (hπ : Function.Surjective π) [MulDistribMulAction Q π.ker]
    (hact : TauCeti.GroupExtension.InducesAction (GroupExtension.ofSurjective hπ))
    (s₁ s₂ : (GroupExtension.ofSurjective hπ).Splitting) :
    ∃! f : CrossedHom Q π.ker,
      twistSplitting (GroupExtension.ofSurjective hπ) hact f s₂ = s₁ :=
  splittings_torsor_over_crossedHom (GroupExtension.ofSurjective hπ) hact s₁ s₂

/-! ## Section 2: Semidirect Factors and Vanishing of `H²(Q, A)` -/

section SemidirectFactorBridge

section TopologicalBridges

variable {E : Type u} {Q : Type v} [Group E] [TopologicalSpace E] [Group Q] [TopologicalSpace Q]

/-- Any continuous splitting `τ : Q →ₜ* E` of `π : E →ₜ* Q` exhibits `τ` as a topological
semidirect factor. -/
theorem isSemidirectFactor_of_continuousSplitting {π : E →ₜ* Q} {τ : Q →ₜ* E}
    (h : π.comp τ = ContinuousMonoidHom.id Q) :
    τ.IsSemidirectFactor :=
  (ContinuousMonoidHom.isSemidirectFactor_iff τ).2 ⟨π, h⟩

/-- The image of a continuous splitting `τ : Q →ₜ* E` is a semidirect factor subgroup of `E`. -/
theorem range_isSemidirectFactor_of_continuousSplitting {π : E →ₜ* Q} {τ : Q →ₜ* E}
    (h : π.comp τ = ContinuousMonoidHom.id Q) :
    τ.toMonoidHom.range.IsSemidirectFactor :=
  Subgroup.isSemidirectFactor_range (isSemidirectFactor_of_continuousSplitting h)

/-- A continuous splitting `τ : Q →ₜ* E` of `π : E →ₜ* Q` into a topological group `E` yields
an explicit normal complement homeomorphism `π.ker × Q ≃ₜ E` given by `(n, q) ↦ n * τ q`. -/
theorem exists_normal_complement_of_continuousSplitting [IsTopologicalGroup E]
    {π : E →ₜ* Q} {τ : Q →ₜ* E} (h : π.comp τ = ContinuousMonoidHom.id Q) :
    ∃ e : π.toMonoidHom.ker × Q ≃ₜ E, ∀ (n : π.toMonoidHom.ker) (q : Q),
      e (n, q) = (n : E) * τ q := by
  have hπτ : ∀ q : Q, π (τ q) = q := fun q ↦ DFunLike.congr_fun h q
  refine ⟨{
    toFun p := (p.1 : E) * τ p.2
    invFun x :=
      (⟨x * (τ (π x))⁻¹, by
          change π (x * (τ (π x))⁻¹) = 1
          rw [map_mul, map_inv, hπτ, mul_inv_cancel]⟩,
        π x)
    left_inv := fun ⟨n, q⟩ ↦ by
      have hnq : π ((n : E) * τ q) = q := by
        rw [map_mul, show π n = 1 from n.2, one_mul, hπτ]
      ext
      · simp [hnq]
      · exact hnq
    right_inv x := by simp
    continuous_toFun :=
      (continuous_subtype_val.comp continuous_fst).mul (τ.continuous.comp continuous_snd)
    continuous_invFun := by
      refine Continuous.prodMk ?_ π.continuous
      exact Continuous.subtype_mk
        (continuous_id.mul (τ.continuous.comp π.continuous).inv) _
  }, fun _ _ ↦ rfl⟩

/-- Over a discrete quotient `Q`, existence of a continuous splitting of `π : E →ₜ* Q` is
equivalent to existence of an algebraic splitting of `GroupExtension.ofSurjective hπ`. -/
theorem continuousSplitting_iff_splitting_of_discrete [DiscreteTopology Q]
    {π : E →ₜ* Q} (hπ : Function.Surjective π) :
    (∃ τ : Q →ₜ* E, π.comp τ = ContinuousMonoidHom.id Q) ↔
      Nonempty (GroupExtension.ofSurjective (f := π.toMonoidHom) hπ).Splitting := by
  constructor
  · rintro ⟨τ, hτ⟩
    refine ⟨{
      toMonoidHom := τ.toMonoidHom
      rightInverse_rightHom q := by
        rw [GroupExtension.ofSurjective_rightHom]
        exact DFunLike.congr_fun hτ q
    }⟩
  · rintro ⟨s⟩
    refine ⟨⟨s.toMonoidHom, continuous_of_discreteTopology⟩, ContinuousMonoidHom.ext fun q ↦ ?_⟩
    change π.toMonoidHom (s q) = q
    simpa only [GroupExtension.ofSurjective_rightHom] using s.rightHom_splitting q

end TopologicalBridges

section AbelianSplittingCriterion

private theorem retraction_iff_splitting_of_comm {A : Type u} {E : Type v} {Q : Type w}
    [Group A] [Group E] [Group Q] (hcomm : ∀ x y : E, x * y = y * x)
    (S : GroupExtension A E Q) :
    (∃ r : E →* A, r.comp S.inl = MonoidHom.id A) ↔ Nonempty S.Splitting := by
  constructor
  · rintro ⟨r, hr⟩
    have hrinl : ∀ a : A, r (S.inl a) = a := fun a ↦ DFunLike.congr_fun hr a
    let φ : r.ker →* Q := S.rightHom.comp r.ker.subtype
    have hbij : Function.Bijective φ := by
      refine ⟨?_, ?_⟩
      · intro x y hxy
        have hker : x.1 * y.1⁻¹ ∈ S.rightHom.ker := by
          change S.rightHom (x.1 * y.1⁻¹) = 1
          rw [map_mul, map_inv]
          have : S.rightHom x.1 = S.rightHom y.1 := hxy
          rw [this, mul_inv_cancel]
        rw [← S.range_inl_eq_ker_rightHom] at hker
        rcases hker with ⟨a, ha⟩
        have ha1 : a = 1 := by
          have := congrArg r ha
          rw [hrinl, map_mul, map_inv, x.2, y.2, inv_one, mul_one] at this
          exact this
        rw [ha1, map_one] at ha
        exact Subtype.ext (eq_of_mul_inv_eq_one ha.symm)
      · intro q
        obtain ⟨e, he⟩ := S.rightHom_surjective q
        refine ⟨⟨e * (S.inl (r e))⁻¹, by
          change r (e * (S.inl (r e))⁻¹) = 1
          rw [map_mul, map_inv, hrinl, mul_inv_cancel]⟩, ?_⟩
        change S.rightHom (e * (S.inl (r e))⁻¹) = q
        rw [map_mul, map_inv, S.rightHom_inl, inv_one, mul_one, he]
    let ψ : Q ≃* r.ker := (MulEquiv.ofBijective φ hbij).symm
    refine ⟨{
      toMonoidHom := r.ker.subtype.comp ψ.toMonoidHom
      rightInverse_rightHom q := by
        change φ (ψ q) = q
        exact (MulEquiv.ofBijective φ hbij).apply_symm_apply q
    }⟩
  · rintro ⟨s⟩
    have hact : ∀ (q : Q) (a : A), s.conjAct q a = a := by
      intro q a
      apply S.inl_injective
      change S.inl (S.conjAct (s q) a) = S.inl a
      rw [GroupExtension.inl_conjAct_comm, hcomm (s q) (S.inl a), mul_inv_cancel_right]
    let e := s.semidirectProductToGroupExtensionEquiv.toMulEquiv
    refine ⟨{
      toFun x := (e.symm x).left
      map_one' := by simp
      map_mul' x y := by
        rw [map_mul, SemidirectProduct.mul_left, hact]
    }, MonoidHom.ext fun a ↦ ?_⟩
    change (e.symm (S.inl a)).left = a
    have he : e (SemidirectProduct.inl a) = S.inl a :=
      s.semidirectProductToGroupExtensionEquiv.map_inl a
    rw [← he, e.symm_apply_apply]
    rfl

/-- **Abelian splitting lemma**: for any short exact sequence `1 → A → E → Q → 1` of abelian groups,
`S.inl` admits a group retraction `r : E →* A` if and only if `S` admits a splitting `Q →* E`. -/
theorem retraction_iff_splitting_of_commGroup {A : Type u} {E : Type v} {Q : Type w}
    [CommGroup A] [CommGroup E] [CommGroup Q] (S : GroupExtension A E Q) :
    (∃ r : E →* A, r.comp S.inl = MonoidHom.id A) ↔ Nonempty S.Splitting :=
  retraction_iff_splitting_of_comm mul_comm S

private theorem nonempty_splitting_of_groupExtensionEquiv {A : Type u} {E₁ : Type v} {E₂ : Type w}
    {Q : Type*} [Group A] [Group E₁] [Group E₂] [Group Q]
    {S₁ : GroupExtension A E₁ Q} {S₂ : GroupExtension A E₂ Q}
    (e : S₁.Equiv S₂) : Nonempty S₁.Splitting ↔ Nonempty S₂.Splitting := by
  constructor <;> rintro ⟨s⟩
  · exact ⟨{
      toMonoidHom := e.toMulEquiv.toMonoidHom.comp s.toMonoidHom
      rightInverse_rightHom q := by
        change S₂.rightHom (e (s q)) = q
        rw [e.rightHom_map, s.rightHom_splitting]
    }⟩
  · exact ⟨{
      toMonoidHom := e.symm.toMulEquiv.toMonoidHom.comp s.toMonoidHom
      rightInverse_rightHom q := by
        change S₁.rightHom (e.symm (s q)) = q
        rw [e.symm.rightHom_map, s.rightHom_splitting]
    }⟩

/-- **Cohomological semidirect-factor criterion**: for a discrete abelian extension
`1 → A → E → Q → 1` given by `GroupExtension.ofMulEquivKer hπ e`, the continuous embedding
`ι : A →ₜ* E` is a semidirect factor if and only if the `H²(Q, A)` class of any normalized
section's factor set vanishes. -/
theorem isSemidirectFactor_iff_zeroH2Class {A Q : Type} {E : Type u}
    [CommGroup A] [CommGroup E] [CommGroup Q] [MulDistribMulAction Q A]
    [TopologicalSpace A] [TopologicalSpace E] [DiscreteTopology E]
    {π : E →* Q} (hπ : Function.Surjective π) (e : A ≃* π.ker)
    (ι : A →ₜ* E) (hι : ι.toMonoidHom = (GroupExtension.ofMulEquivKer hπ e).inl)
    (hact : TauCeti.GroupExtension.InducesAction (GroupExtension.ofMulEquivKer hπ e))
    (σ : (GroupExtension.ofMulEquivKer hπ e).Section) (hσ : σ 1 = 1) :
    ι.IsSemidirectFactor ↔
      (TauCeti.GroupExtension.factorSet σ hσ hact).cohomologyClass = 0 := by
  rw [ContinuousMonoidHom.isSemidirectFactor_iff]
  have hret : (∃ r : E →ₜ* A, r.comp ι = ContinuousMonoidHom.id A) ↔
      ∃ r : E →* A, r.comp (GroupExtension.ofMulEquivKer hπ e).inl = MonoidHom.id A := by
    constructor
    · rintro ⟨r, hr⟩
      refine ⟨r.toMonoidHom, MonoidHom.ext fun a ↦ ?_⟩
      change r ((GroupExtension.ofMulEquivKer hπ e).inl a) = a
      rw [← hι]
      exact DFunLike.congr_fun hr a
    · rintro ⟨r, hr⟩
      refine ⟨⟨r, continuous_of_discreteTopology⟩, ContinuousMonoidHom.ext fun a ↦ ?_⟩
      change r (ι.toMonoidHom a) = a
      rw [hι]
      exact DFunLike.congr_fun hr a
  rw [hret, retraction_iff_splitting_of_commGroup,
    ← nonempty_splitting_of_groupExtensionEquiv
      (TauCeti.GroupExtension.factorSetToGroupExtensionEquiv σ hσ hact),
    TauCeti.FactorSet.nonempty_splitting_iff_cohomologyClass_eq_zero]

/-- **Subgroup semidirect-factor criterion via `H²`**: for a discrete abelian group `E` and
surjective `π : E →* Q`, the kernel `π.ker` is a semidirect factor subgroup of `E` if and only
if the `H²(Q, π.ker)` class of any normalized section's factor set vanishes. -/
theorem subgroup_isSemidirectFactor_iff_zeroH2Class {E Q : Type}
    [CommGroup E] [CommGroup Q] [TopologicalSpace E] [DiscreteTopology E]
    {π : E →* Q} (hπ : Function.Surjective π) [MulDistribMulAction Q π.ker]
    (hact : TauCeti.GroupExtension.InducesAction (GroupExtension.ofSurjective hπ))
    (σ : (GroupExtension.ofSurjective hπ).Section) (hσ : σ 1 = 1) :
    π.ker.IsSemidirectFactor ↔
      (TauCeti.GroupExtension.factorSet σ hσ hact).cohomologyClass = 0 := by
  rw [Subgroup.isSemidirectFactor_def]
  have hι : (TauCeti.ContinuousMonoidHom.subgroupSubtype π.ker).toMonoidHom =
      (GroupExtension.ofMulEquivKer hπ (MulEquiv.refl π.ker)).inl := by
    ext x
    simp [GroupExtension.ofMulEquivKer_inl]
  have hact' : TauCeti.GroupExtension.InducesAction
      (GroupExtension.ofMulEquivKer hπ (MulEquiv.refl π.ker)) := by
    rw [TauCeti.GroupExtension.inducesAction_iff]
    intro x m
    have hx := congrArg (GroupExtension.ofSurjective hπ).inl
      ((TauCeti.GroupExtension.inducesAction_iff).1 hact x m)
    rw [GroupExtension.inl_conjAct_comm, GroupExtension.ofSurjective_inl,
      GroupExtension.ofSurjective_rightHom] at hx
    apply (GroupExtension.ofMulEquivKer hπ (MulEquiv.refl π.ker)).inl_injective
    rw [GroupExtension.inl_conjAct_comm, GroupExtension.ofMulEquivKer_inl,
      GroupExtension.ofMulEquivKer_rightHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.refl_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.refl_apply]
    exact hx
  let σ' : (GroupExtension.ofMulEquivKer hπ (MulEquiv.refl π.ker)).Section :=
    { toFun := σ
      rightInverse_rightHom q := by
        rw [GroupExtension.ofMulEquivKer_rightHom]
        simpa only [GroupExtension.ofSurjective_rightHom] using σ.rightHom_section q }
  have hσ' : σ' 1 = 1 := hσ
  have hfs : TauCeti.GroupExtension.factorSet σ' hσ' hact' =
      TauCeti.GroupExtension.factorSet σ hσ hact := by
    apply TauCeti.FactorSet.ext
    rintro ⟨g, h⟩
    apply (GroupExtension.ofSurjective hπ).inl_injective
    rw [TauCeti.GroupExtension.inl_factorSet]
    have h1 := TauCeti.GroupExtension.inl_factorSet σ' hσ' hact' g h
    change (GroupExtension.ofMulEquivKer hπ (MulEquiv.refl π.ker)).inl
      (TauCeti.GroupExtension.factorSet σ' hσ' hact' (g, h)) =
      σ g * σ h * (σ (g * h))⁻¹ at h1
    simpa only [GroupExtension.ofMulEquivKer_inl, GroupExtension.ofSurjective_inl,
      MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.refl_apply] using h1
  rw [← hfs]
  exact isSemidirectFactor_iff_zeroH2Class hπ (MulEquiv.refl π.ker)
    (TauCeti.ContinuousMonoidHom.subgroupSubtype π.ker) hι hact' σ' hσ'

/-- For an `AbelianExtension Q A` whose carrier is commutative and discrete, the kernel inclusion
`ι : A →ₜ* X.carrier` is a semidirect factor if and only if the `SecondCohomology Q A` class
of `X` under Schreier's bijection vanishes. -/
theorem abelianExtension_retraction_iff_zeroH2Class {Q A : Type}
    [Group Q] [CommGroup A] [MulDistribMulAction Q A]
    (X : AbelianExtension Q A) [TopologicalSpace A] [TopologicalSpace X.carrier]
    [DiscreteTopology X.carrier] (hcomm : ∀ x y : X.carrier, x * y = y * x)
    (ι : A →ₜ* X.carrier) (hι : ι.toMonoidHom = X.ext.inl) :
    ι.IsSemidirectFactor ↔
      (secondCohomologyEquivAbelianExtensions Q A).symm (Quotient.mk _ X) = 0 := by
  rw [ContinuousMonoidHom.isSemidirectFactor_iff,
    secondCohomologyEquivAbelianExtensions_symm_eq_zero_iff_splitting,
    ← retraction_iff_splitting_of_comm hcomm X.ext]
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r.toMonoidHom, MonoidHom.ext fun a ↦ ?_⟩
    change r (X.ext.inl a) = a
    rw [← hι]
    exact DFunLike.congr_fun hr a
  · rintro ⟨r, hr⟩
    refine ⟨⟨r, continuous_of_discreteTopology⟩, ContinuousMonoidHom.ext fun a ↦ ?_⟩
    change r (ι.toMonoidHom a) = a
    rw [hι]
    exact DFunLike.congr_fun hr a

end AbelianSplittingCriterion

end SemidirectFactorBridge

/-! ## Section 3: Projective Lifting Splits for Free Pro-`p` Quotients -/

section FreeProPSplitting

/-- Every continuous surjection from a profinite pro-`p` group onto a free pro-`p` group admits
a continuous homomorphic splitting. -/
theorem freeProP_ofSurjective_splits {p : ℕ} {E : Type v} {Q : Type u}
    [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E]
    [TotallyDisconnectedSpace E]
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q]
    (π : E →ₜ* Q) (hπ : Function.Surjective π)
    (hE : TauCeti.IsProP p E) (hQ : ProfiniteGrp.IsFreeProP p Q) :
    ∃ τ : Q →ₜ* E, π.comp τ = ContinuousMonoidHom.id Q :=
  hQ.isProjective.exists_continuous_lift hE π hπ (ContinuousMonoidHom.id Q)

/-- A continuous surjection from a profinite pro-`p` group onto a free pro-`p` group admits a
continuous splitting whose morphism and image are semidirect factors and which splits
`GroupExtension.ofSurjective hπ`. -/
theorem freeProP_ofSurjective_exists_semidirectFactor {p : ℕ} {E : Type v} {Q : Type u}
    [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E]
    [TotallyDisconnectedSpace E]
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q]
    (π : E →ₜ* Q) (hπ : Function.Surjective π)
    (hE : TauCeti.IsProP p E) (hQ : ProfiniteGrp.IsFreeProP p Q) :
    ∃ τ : Q →ₜ* E, π.comp τ = ContinuousMonoidHom.id Q ∧
      τ.IsSemidirectFactor ∧ τ.toMonoidHom.range.IsSemidirectFactor ∧
      Nonempty (GroupExtension.ofSurjective (f := π.toMonoidHom) hπ).Splitting := by
  obtain ⟨τ, hτ⟩ := freeProP_ofSurjective_splits π hπ hE hQ
  refine ⟨τ, hτ, isSemidirectFactor_of_continuousSplitting hτ,
    range_isSemidirectFactor_of_continuousSplitting hτ, ⟨{
      toMonoidHom := τ.toMonoidHom
      rightInverse_rightHom q := by
        rw [GroupExtension.ofSurjective_rightHom]
        exact DFunLike.congr_fun hτ q
    }⟩⟩

/-- Every continuous extension `1 → M → E → Q → 1` with profinite total group `E`, pro-`p` kernel
`M`, and free pro-`p` Hausdorff quotient `Q` splits via a continuous semidirect factor. -/
theorem freeProP_extension_of_proP_kernel_splits {p : ℕ} {M : Type w} {E : Type v} {Q : Type u}
    [Group M] [TopologicalSpace M]
    [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E]
    [TotallyDisconnectedSpace E]
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q]
    (S : GroupExtension M E Q) (hinl : Continuous S.inl) (hrh : Continuous S.rightHom)
    (hM : TauCeti.IsProP p M) (hQ : ProfiniteGrp.IsFreeProP p Q) :
    ∃ (s : S.Splitting) (τ : Q →ₜ* E),
      τ.toMonoidHom = s.toMonoidHom ∧
      τ.IsSemidirectFactor ∧
      τ.toMonoidHom.range.IsSemidirectFactor := by
  obtain ⟨s, hs⟩ := S.exists_splitting_continuous_of_isProjective hinl hrh hM hQ.isProP
    hQ.isProjective
  let τ : Q →ₜ* E := ⟨s.toMonoidHom, hs⟩
  have hcomp : (ContinuousMonoidHom.mk S.rightHom hrh).comp τ = ContinuousMonoidHom.id Q := by
    ext q
    exact s.rightHom_splitting q
  exact ⟨s, τ, rfl, isSemidirectFactor_of_continuousSplitting hcomp,
    range_isSemidirectFactor_of_continuousSplitting hcomp⟩

/-- For a continuous extension `1 → M → E → Q → 1` with abelian pro-`p` kernel `M`, profinite `E`,
and free pro-`p` quotient `Q`, the factor set of every normalized section is a multiplicative
`2`-coboundary (universe-polymorphic). -/
theorem freeProP_abelianExtension_factorSet_coboundary {p : ℕ} {M : Type w} {E : Type v}
    {Q : Type u}
    [CommGroup M] [TopologicalSpace M]
    [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E]
    [TotallyDisconnectedSpace E]
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q]
    [MulDistribMulAction Q M]
    (S : GroupExtension M E Q) (hinl : Continuous S.inl) (hrh : Continuous S.rightHom)
    (hM : TauCeti.IsProP p M) (hQ : ProfiniteGrp.IsFreeProP p Q)
    (hact : TauCeti.GroupExtension.InducesAction S)
    (σ : S.Section) (hσ : σ 1 = 1) :
    IsMulCoboundary₂ (⇑(TauCeti.GroupExtension.factorSet σ hσ hact)) := by
  obtain ⟨s, -, -, -, -⟩ := freeProP_extension_of_proP_kernel_splits S hinl hrh hM hQ
  have hs1 : s.toSection 1 = 1 := map_one s
  have hfs_triv : ∀ x : Q × Q, TauCeti.GroupExtension.factorSet s.toSection hs1 hact x = 1 := by
    rintro ⟨g, h⟩
    apply S.inl_injective
    rw [TauCeti.GroupExtension.inl_factorSet, map_one]
    change s g * s h * (s (g * h))⁻¹ = 1
    rw [map_mul, mul_inv_cancel]
  have hdiv := TauCeti.GroupExtension.isMulCoboundary₂_div σ s.toSection hσ hs1 hact
  simpa only [hfs_triv, div_one] using hdiv

/-- At universe level `Type`, every normalized section of a profinite abelian extension over a
free pro-`p` quotient with pro-`p` kernel has vanishing class in `H²(Q, M)`. -/
theorem freeProP_abelianExtension_cohomologyClass_eq_zero {p : ℕ} {M Q : Type} {E : Type v}
    [CommGroup M] [TopologicalSpace M]
    [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E]
    [TotallyDisconnectedSpace E]
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q]
    [MulDistribMulAction Q M]
    (S : GroupExtension M E Q) (hinl : Continuous S.inl) (hrh : Continuous S.rightHom)
    (hM : TauCeti.IsProP p M) (hQ : ProfiniteGrp.IsFreeProP p Q)
    (hact : TauCeti.GroupExtension.InducesAction S)
    (σ : S.Section) (hσ : σ 1 = 1) :
    (TauCeti.GroupExtension.factorSet σ hσ hact).cohomologyClass = 0 :=
  (TauCeti.FactorSet.cohomologyClass_eq_zero_iff _).2
    (freeProP_abelianExtension_factorSet_coboundary S hinl hrh hM hQ hact σ hσ)

/-- Under the hypotheses of `freeProP_abelianExtension_factorSet_coboundary`, splittings of `S`
form a `CrossedHom Q M`-torsor and their `M`-conjugacy classes biject with `FirstCohomology Q M`. -/
theorem freeProP_abelianExtension_splittings_torsor_and_conjClasses {p : ℕ} {M : Type w}
    {E : Type v} {Q : Type u}
    [CommGroup M] [TopologicalSpace M]
    [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E]
    [TotallyDisconnectedSpace E]
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q]
    [MulDistribMulAction Q M]
    (S : GroupExtension M E Q) (hinl : Continuous S.inl) (hrh : Continuous S.rightHom)
    (hM : TauCeti.IsProP p M) (hQ : ProfiniteGrp.IsFreeProP p Q)
    (hact : TauCeti.GroupExtension.InducesAction S) :
    (∀ s₁ s₂ : S.Splitting, ∃! f : CrossedHom Q M, twistSplitting S hact f s₂ = s₁) ∧
      Nonempty (FirstCohomology Q M ≃ S.ConjClasses) := by
  obtain ⟨s₀, -, -, -, -⟩ := freeProP_extension_of_proP_kernel_splits S hinl hrh hM hQ
  exact ⟨splittings_torsor_over_crossedHom S hact,
    ⟨firstCohomologyEquivConjClassesOfSplitting S hact s₀⟩⟩

/-- Specialization to `GroupExtension.ofSurjective hπ`: if `E` is profinite, `π.ker` is pro-`p`,
and `Q` is free pro-`p` and Hausdorff, then `π` admits a continuous splitting. -/
theorem freeProP_ofSurjective_kernel_isProP_splits {p : ℕ} {E : Type v} {Q : Type u}
    [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E]
    [TotallyDisconnectedSpace E]
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q]
    (π : E →ₜ* Q) (hπ : Function.Surjective π)
    (hker : TauCeti.IsProP p π.toMonoidHom.ker) (hQ : ProfiniteGrp.IsFreeProP p Q) :
    ∃ τ : Q →ₜ* E, π.comp τ = ContinuousMonoidHom.id Q ∧
      τ.IsSemidirectFactor ∧ τ.toMonoidHom.range.IsSemidirectFactor := by
  have hinl : Continuous (GroupExtension.ofSurjective (f := π.toMonoidHom) hπ).inl := by
    rw [GroupExtension.ofSurjective_inl]
    exact continuous_subtype_val
  have hrh : Continuous (GroupExtension.ofSurjective (f := π.toMonoidHom) hπ).rightHom := by
    rw [GroupExtension.ofSurjective_rightHom]
    exact π.continuous
  obtain ⟨s, τ, hτeq, hsf, hrange⟩ := freeProP_extension_of_proP_kernel_splits
    (GroupExtension.ofSurjective (f := π.toMonoidHom) hπ) hinl hrh hker hQ
  refine ⟨τ, ContinuousMonoidHom.ext fun q ↦ ?_, hsf, hrange⟩
  change π (τ.toMonoidHom q) = q
  rw [hτeq]
  change π.toMonoidHom (s q) = q
  simpa only [GroupExtension.ofSurjective_rightHom] using s.rightHom_splitting q

/-- Positive profinite witness: the canonical projection
`Multiplicative (ZMod p) × Multiplicative ℤ_[p] →ₜ* Multiplicative ℤ_[p]` splits continuously
via `freeProP_ofSurjective_splits` and `ProfiniteGrp.isFreeProP_padicInt`. -/
theorem freeProP_padicInt_prod_splits (p : ℕ) [Fact p.Prime] :
    ∃ τ : Multiplicative ℤ_[p] →ₜ* Multiplicative (ZMod p) × Multiplicative ℤ_[p],
      (ContinuousMonoidHom.snd (Multiplicative (ZMod p)) (Multiplicative ℤ_[p])).comp τ =
        ContinuousMonoidHom.id (Multiplicative ℤ_[p]) ∧
      τ.IsSemidirectFactor ∧ τ.toMonoidHom.range.IsSemidirectFactor := by
  have hfree : ProfiniteGrp.IsFreeProP p (Multiplicative ℤ_[p]) :=
    ProfiniteGrp.isFreeProP_padicInt p
  have hzmod : TauCeti.IsProP p (Multiplicative (ZMod p)) := by
    have h := TauCeti.isProP_multiplicative_zmod_pow p 1
    rwa [pow_one] at h
  have hprod : TauCeti.IsProP p (Multiplicative (ZMod p) × Multiplicative ℤ_[p]) :=
    hzmod.prod hfree.isProP
  have hsurj : Function.Surjective
      (ContinuousMonoidHom.snd (Multiplicative (ZMod p)) (Multiplicative ℤ_[p])) :=
    fun y ↦ ⟨(1, y), rfl⟩
  obtain ⟨τ, hcomp, hsf, hrange, -⟩ := freeProP_ofSurjective_exists_semidirectFactor
    (ContinuousMonoidHom.snd (Multiplicative (ZMod p)) (Multiplicative ℤ_[p]))
    hsurj hprod hfree
  exact ⟨τ, hcomp, hsf, hrange⟩

end FreeProPSplitting

/-! ## Section 4: Explicit Non-Splitting Witness on `ℤ/2ℤ ↪ ℤ/4ℤ ↠ ℤ/2ℤ` -/

section ZModTwoZModFourWitness

/-- The canonical continuous surjection `Multiplicative (ZMod 4) →ₜ* Multiplicative (ZMod 2)`
induced by reduction modulo `2`. -/
def zmodFourToZModTwo : Multiplicative (ZMod 4) →ₜ* Multiplicative (ZMod 2) :=
  ⟨(ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toMultiplicative, continuous_of_discreteTopology⟩

@[simp] theorem zmodFourToZModTwo_apply (x : Multiplicative (ZMod 4)) :
    zmodFourToZModTwo x = Multiplicative.ofAdd (ZMod.cast (Multiplicative.toAdd x) : ZMod 2) :=
  (rfl)

theorem zmodFourToZModTwo_surjective : Function.Surjective zmodFourToZModTwo := by
  intro y
  fin_cases y
  · exact ⟨Multiplicative.ofAdd (0 : ZMod 4), rfl⟩
  · exact ⟨Multiplicative.ofAdd (1 : ZMod 4), rfl⟩

/-- Multiplicative isomorphism identifying `Multiplicative (ZMod 2)` with the kernel of
`zmodFourToZModTwo`, matching `ContinuousMonoidHom.zmodTwoToZModFour`. -/
noncomputable def zmodTwoMulEquivKer :
    Multiplicative (ZMod 2) ≃* zmodFourToZModTwo.toMonoidHom.ker :=
  let f : Multiplicative (ZMod 2) →* zmodFourToZModTwo.toMonoidHom.ker :=
    { toFun x := ⟨ContinuousMonoidHom.zmodTwoToZModFour x, by
        change zmodFourToZModTwo (ContinuousMonoidHom.zmodTwoToZModFour x) = 1
        fin_cases x <;> rfl⟩
      map_one' := Subtype.ext (map_one ContinuousMonoidHom.zmodTwoToZModFour)
      map_mul' x y := Subtype.ext (map_mul ContinuousMonoidHom.zmodTwoToZModFour x y) }
  MulEquiv.ofBijective f
    ⟨fun x y hxy ↦ ContinuousMonoidHom.zmodTwoToZModFour_injective (congrArg Subtype.val hxy), by
      rintro ⟨x, hx⟩
      change zmodFourToZModTwo x = 1 at hx
      fin_cases x
      · exact ⟨Multiplicative.ofAdd (0 : ZMod 2), Subtype.ext rfl⟩
      · exact absurd hx (by decide)
      · exact ⟨Multiplicative.ofAdd (1 : ZMod 2), Subtype.ext rfl⟩
      · exact absurd hx (by decide)⟩

theorem zmodTwoToZModFour_eq_ofMulEquivKer_inl :
    ContinuousMonoidHom.zmodTwoToZModFour.toMonoidHom =
      (GroupExtension.ofMulEquivKer zmodFourToZModTwo_surjective zmodTwoMulEquivKer).inl :=
  MonoidHom.ext fun x ↦ by
    rw [GroupExtension.ofMulEquivKer_inl]
    rfl

/-- Canonical normalized section of `ℤ/2ℤ ↪ ℤ/4ℤ ↠ ℤ/2ℤ`, sending `0 ↦ 0` and `1 ↦ 1`. -/
def zmodFourCanonicalSection :
    (GroupExtension.ofMulEquivKer zmodFourToZModTwo_surjective zmodTwoMulEquivKer).Section where
  toFun x := Multiplicative.ofAdd ((Multiplicative.toAdd x).val : ZMod 4)
  rightInverse_rightHom x := by
    rw [GroupExtension.ofMulEquivKer_rightHom]
    fin_cases x <;> rfl

@[simp] theorem zmodFourCanonicalSection_apply (x : Multiplicative (ZMod 2)) :
    zmodFourCanonicalSection x = Multiplicative.ofAdd ((Multiplicative.toAdd x).val : ZMod 4) :=
  (rfl)

theorem zmodFourCanonicalSection_one : zmodFourCanonicalSection 1 = 1 := by
  rw [zmodFourCanonicalSection_apply]
  rfl

/-- The carry `2`-cocycle on `ℤ/2ℤ` with trivial `ℤ/2ℤ`-coefficients: `(1, 1) ↦ 1` and all other
pairs map to `0` (written multiplicatively). -/
def zmodTwoCarryFactorSet :
    @TauCeti.FactorSet (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) _ _
      (TauCeti.trivialMulDistribMulAction _ _) :=
  let _ := TauCeti.trivialMulDistribMulAction (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))
  { toFun p :=
      if Multiplicative.toAdd p.1 = 1 ∧ Multiplicative.toAdd p.2 = 1 then
        Multiplicative.ofAdd (1 : ZMod 2)
      else 1
    isMulCocycle₂' g₁ g₂ g₃ := by
      fin_cases g₁ <;> fin_cases g₂ <;> fin_cases g₃ <;> rfl
    map_one_one' := rfl }

@[simp] theorem zmodTwoCarryFactorSet_apply
    (p : Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) :
    zmodTwoCarryFactorSet p =
      if Multiplicative.toAdd p.1 = 1 ∧ Multiplicative.toAdd p.2 = 1 then
        Multiplicative.ofAdd (1 : ZMod 2)
      else 1 := (rfl)

/-- The abelian extension `ℤ/2ℤ ↪ ℤ/4ℤ ↠ ℤ/2ℤ` induces the trivial action on its kernel. -/
theorem zmodFourExtension_inducesAction :
    @TauCeti.GroupExtension.InducesAction _ _ _ _ _ _
      (GroupExtension.ofMulEquivKer zmodFourToZModTwo_surjective zmodTwoMulEquivKer)
      (TauCeti.trivialMulDistribMulAction _ _) := by
  let _ := TauCeti.trivialMulDistribMulAction (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))
  rw [TauCeti.GroupExtension.inducesAction_iff_smul_eq_self]
  · intro _ _
    rfl
  · intro x _
    rw [Subgroup.mem_center_iff]
    intro y
    exact mul_comm y x

/-- The factor set of `zmodFourCanonicalSection` equals the carry cocycle
`zmodTwoCarryFactorSet`. -/
theorem factorSet_zmodFourCanonicalSection_eq :
    @TauCeti.GroupExtension.factorSet _ _ _ _ _ _
      (GroupExtension.ofMulEquivKer zmodFourToZModTwo_surjective zmodTwoMulEquivKer)
      (TauCeti.trivialMulDistribMulAction _ _)
      zmodFourCanonicalSection zmodFourCanonicalSection_one
      zmodFourExtension_inducesAction = zmodTwoCarryFactorSet := by
  let _ := TauCeti.trivialMulDistribMulAction (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))
  apply TauCeti.FactorSet.ext
  rintro ⟨g, h⟩
  apply (GroupExtension.ofMulEquivKer zmodFourToZModTwo_surjective zmodTwoMulEquivKer).inl_injective
  rw [TauCeti.GroupExtension.inl_factorSet, zmodTwoCarryFactorSet_apply,
    ← zmodTwoToZModFour_eq_ofMulEquivKer_inl]
  fin_cases g <;> fin_cases h <;> rfl

/-- The carry `2`-cocycle on `ℤ/2ℤ` is not a multiplicative `2`-coboundary for the trivial
`ℤ/2ℤ`-action. -/
theorem zmodTwoCarryFactorSet_not_isMulCoboundary₂ :
    ¬ @IsMulCoboundary₂ (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) _ _
      (TauCeti.trivialMulDistribMulAction _ _).toSMul (⇑zmodTwoCarryFactorSet) := by
  rintro ⟨d, hd⟩
  have h00 := hd 1 1
  have h11 := hd (Multiplicative.ofAdd (1 : ZMod 2)) (Multiplicative.ofAdd (1 : ZMod 2))
  have hd0 : d 1 = 1 := by
    have hz : zmodTwoCarryFactorSet (1, 1) = 1 := rfl
    have h0 : d 1 / d 1 * d 1 = 1 := by
      simpa only [mul_one, TauCeti.trivialMulDistribMulAction_smul, hz] using h00
    simpa only [div_self', one_mul] using h0
  have hsq : ∀ x : Multiplicative (ZMod 2), x * x = 1 := fun x ↦ by
    fin_cases x <;> rfl
  have hmul : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1 :=
    hsq (Multiplicative.ofAdd 1)
  have hone : zmodTwoCarryFactorSet (Multiplicative.ofAdd 1, Multiplicative.ofAdd 1) =
      Multiplicative.ofAdd (1 : ZMod 2) := rfl
  have h1 : d (Multiplicative.ofAdd 1) / d 1 * d (Multiplicative.ofAdd 1) =
      Multiplicative.ofAdd (1 : ZMod 2) := by
    simpa only [hmul, TauCeti.trivialMulDistribMulAction_smul, hone] using h11
  rw [hd0, div_one, hsq] at h1
  exact (by decide : (1 : Multiplicative (ZMod 2)) ≠ Multiplicative.ofAdd (1 : ZMod 2)) h1

/-- The carry `2`-cocycle defines a nonzero cohomology class in `H²(ℤ/2ℤ, ℤ/2ℤ)`. -/
theorem zmodTwoCarryFactorSet_cohomologyClass_ne_zero :
    @TauCeti.FactorSet.cohomologyClass _ _ _ _ (TauCeti.trivialMulDistribMulAction _ _)
      zmodTwoCarryFactorSet ≠ 0 := by
  let _ := TauCeti.trivialMulDistribMulAction (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))
  rw [ne_eq, TauCeti.FactorSet.cohomologyClass_eq_zero_iff]
  exact zmodTwoCarryFactorSet_not_isMulCoboundary₂

/-- **Explicit non-splitting witness on `ℤ/2ℤ ↪ ℤ/4ℤ ↠ ℤ/2ℤ`**: `zmodTwoToZModFour` is not a
semidirect factor, the carry cocycle has nonzero class in `H²(ℤ/2ℤ, ℤ/2ℤ)`, and its factor-set
extension is equivalent to `ℤ/2ℤ ↪ ℤ/4ℤ ↠ ℤ/2ℤ`. -/
theorem zmodTwoToZModFour_nonsplit_cocycle :
    ¬ ContinuousMonoidHom.zmodTwoToZModFour.IsSemidirectFactor ∧
      @TauCeti.FactorSet.cohomologyClass _ _ _ _ (TauCeti.trivialMulDistribMulAction _ _)
        zmodTwoCarryFactorSet ≠ 0 ∧
      Nonempty ((@TauCeti.FactorSet.groupExtension _ _ _ _
        (TauCeti.trivialMulDistribMulAction _ _) zmodTwoCarryFactorSet).Equiv
        (GroupExtension.ofMulEquivKer zmodFourToZModTwo_surjective zmodTwoMulEquivKer)) := by
  let _ := TauCeti.trivialMulDistribMulAction (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))
  have hne : @TauCeti.FactorSet.cohomologyClass _ _ _ _ (TauCeti.trivialMulDistribMulAction _ _)
      zmodTwoCarryFactorSet ≠ 0 :=
    zmodTwoCarryFactorSet_cohomologyClass_ne_zero
  have hns : ¬ ContinuousMonoidHom.zmodTwoToZModFour.IsSemidirectFactor := by
    rw [isSemidirectFactor_iff_zeroH2Class zmodFourToZModTwo_surjective zmodTwoMulEquivKer
      ContinuousMonoidHom.zmodTwoToZModFour zmodTwoToZModFour_eq_ofMulEquivKer_inl
      zmodFourExtension_inducesAction zmodFourCanonicalSection zmodFourCanonicalSection_one,
      factorSet_zmodFourCanonicalSection_eq]
    exact hne
  have heq : Nonempty ((@TauCeti.FactorSet.groupExtension _ _ _ _
      (TauCeti.trivialMulDistribMulAction _ _) zmodTwoCarryFactorSet).Equiv
      (GroupExtension.ofMulEquivKer zmodFourToZModTwo_surjective zmodTwoMulEquivKer)) := by
    rw [← factorSet_zmodFourCanonicalSection_eq]
    exact ⟨TauCeti.GroupExtension.factorSetToGroupExtensionEquiv zmodFourCanonicalSection
      zmodFourCanonicalSection_one zmodFourExtension_inducesAction⟩
  exact ⟨hns, hne, heq⟩

/-- The image of `zmodTwoToZModFour` inside `Multiplicative (ZMod 4)` is not a semidirect factor
subgroup, deduced via `subgroup_isSemidirectFactor_iff_zeroH2Class`. -/
theorem zmodTwoToZModFour_range_not_isSemidirectFactor :
    ¬ ContinuousMonoidHom.zmodTwoToZModFour.toMonoidHom.range.IsSemidirectFactor := by
  let _ := TauCeti.trivialMulDistribMulAction (Multiplicative (ZMod 2))
    zmodFourToZModTwo.toMonoidHom.ker
  have hrange : ContinuousMonoidHom.zmodTwoToZModFour.toMonoidHom.range =
      zmodFourToZModTwo.toMonoidHom.ker := by
    rw [zmodTwoToZModFour_eq_ofMulEquivKer_inl,
      (GroupExtension.ofMulEquivKer zmodFourToZModTwo_surjective
        zmodTwoMulEquivKer).range_inl_eq_ker_rightHom,
      GroupExtension.ofMulEquivKer_rightHom]
  rw [hrange]
  have hact : TauCeti.GroupExtension.InducesAction
      (GroupExtension.ofSurjective (f := zmodFourToZModTwo.toMonoidHom)
        zmodFourToZModTwo_surjective) := by
    rw [TauCeti.GroupExtension.inducesAction_iff_smul_eq_self]
    · intro _ _; rfl
    · intro x _
      rw [Subgroup.mem_center_iff]
      intro y
      exact mul_comm y x
  let σ : (GroupExtension.ofSurjective (f := zmodFourToZModTwo.toMonoidHom)
      zmodFourToZModTwo_surjective).Section :=
    { toFun := zmodFourCanonicalSection
      rightInverse_rightHom x := by
        rw [GroupExtension.ofSurjective_rightHom]
        simpa only [GroupExtension.ofMulEquivKer_rightHom] using
          zmodFourCanonicalSection.rightHom_section x }
  have hσ : σ 1 = 1 := zmodFourCanonicalSection_one
  rw [subgroup_isSemidirectFactor_iff_zeroH2Class zmodFourToZModTwo_surjective hact σ hσ]
  intro hzero
  have hsp := (TauCeti.FactorSet.nonempty_splitting_iff_cohomologyClass_eq_zero).2 hzero
  have hsp' : Nonempty (GroupExtension.ofSurjective (f := zmodFourToZModTwo.toMonoidHom)
      zmodFourToZModTwo_surjective).Splitting :=
    (nonempty_splitting_of_groupExtensionEquiv
      (TauCeti.GroupExtension.factorSetToGroupExtensionEquiv σ hσ hact)).1 hsp
  rcases hsp' with ⟨s⟩
  have hsp4 : Nonempty (GroupExtension.ofMulEquivKer zmodFourToZModTwo_surjective
      zmodTwoMulEquivKer).Splitting :=
    ⟨{ toMonoidHom := s.toMonoidHom
       rightInverse_rightHom q := by
         rw [GroupExtension.ofMulEquivKer_rightHom]
         change zmodFourToZModTwo.toMonoidHom (s q) = q
         simpa only [GroupExtension.ofSurjective_rightHom] using s.rightHom_splitting q }⟩
  have hret := (retraction_iff_splitting_of_commGroup
    (GroupExtension.ofMulEquivKer zmodFourToZModTwo_surjective zmodTwoMulEquivKer)).2 hsp4
  rcases hret with ⟨r, hr⟩
  have hsf : ContinuousMonoidHom.zmodTwoToZModFour.IsSemidirectFactor := by
    rw [ContinuousMonoidHom.isSemidirectFactor_iff]
    refine ⟨⟨r, continuous_of_discreteTopology⟩, ContinuousMonoidHom.ext fun a ↦ ?_⟩
    change r (ContinuousMonoidHom.zmodTwoToZModFour.toMonoidHom a) = a
    rw [zmodTwoToZModFour_eq_ofMulEquivKer_inl]
    exact DFunLike.congr_fun hr a
  exact zmodTwoToZModFour_nonsplit_cocycle.1 hsf

/-- Cohomological obstruction to freeness: the non-splitting of `ℤ/2ℤ ↪ ℤ/4ℤ ↠ ℤ/2ℤ`
(`zmodTwoToZModFour_nonsplit_cocycle`) together with `freeProP_ofSurjective_splits` proves that
`Multiplicative (ZMod 2)` is not a free pro-`2` group. -/
theorem zmodTwoToZModFour_not_isFreeProP_obstruction :
    ¬ ProfiniteGrp.IsFreeProP 2 (Multiplicative (ZMod 2)) := by
  intro hfree
  have hpro : TauCeti.IsProP 2 (Multiplicative (ZMod 4)) := by
    have h := TauCeti.isProP_multiplicative_zmod_pow 2 2
    rwa [show 2 ^ 2 = 4 from rfl] at h
  obtain ⟨τ, hτ⟩ := freeProP_ofSurjective_splits zmodFourToZModTwo
    zmodFourToZModTwo_surjective hpro hfree
  have hsp : Nonempty (GroupExtension.ofMulEquivKer zmodFourToZModTwo_surjective
      zmodTwoMulEquivKer).Splitting :=
    ⟨{ toMonoidHom := τ.toMonoidHom
       rightInverse_rightHom q := by
         rw [GroupExtension.ofMulEquivKer_rightHom]
         exact DFunLike.congr_fun hτ q }⟩
  obtain ⟨r, hr⟩ := (retraction_iff_splitting_of_commGroup
    (GroupExtension.ofMulEquivKer zmodFourToZModTwo_surjective zmodTwoMulEquivKer)).2 hsp
  have hsf : ContinuousMonoidHom.zmodTwoToZModFour.IsSemidirectFactor := by
    rw [ContinuousMonoidHom.isSemidirectFactor_iff]
    refine ⟨⟨r, continuous_of_discreteTopology⟩, ContinuousMonoidHom.ext fun a ↦ ?_⟩
    change r (ContinuousMonoidHom.zmodTwoToZModFour.toMonoidHom a) = a
    rw [zmodTwoToZModFour_eq_ofMulEquivKer_inl]
    exact DFunLike.congr_fun hr a
  exact zmodTwoToZModFour_nonsplit_cocycle.1 hsf

end ZModTwoZModFourWitness

end GroupTheory.FactorSetSchreierInterop
