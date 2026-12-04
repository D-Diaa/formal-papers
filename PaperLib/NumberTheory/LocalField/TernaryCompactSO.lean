/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.NumberTheory.Padics.RingHoms
public import TauCeti.Topology.Algebra.QuadraticForm.OrthogonalGroup.Compact.SpecialOrthogonal
public import TauCeti.Topology.Algebra.QuadraticForm.OrthogonalGroup.Congr

import Mathlib.LinearAlgebra.Transvection.Basic
import TauCeti.LinearAlgebra.QuadraticForm.SpecialOrthogonal.LowRank
import TauCeti.NumberTheory.LocalField.QuadraticForm.Classification
import TauCeti.NumberTheory.LocalField.QuadraticForm.OddResidue.Padic
import TauCeti.NumberTheory.LocalField.QuadraticForm.PadicTwo
import TauCeti.NumberTheory.LocalField.Topology

/-!
# Compact Special Orthogonal Groups and Ternary Form Uniqueness over Local Fields

This module develops the general local-field theory of compact special orthogonal groups `SO(Q)`
and the uniqueness up to scaling of anisotropic ternary quadratic forms over nonarchimedean local
fields:

* **Radical obstruction to compactness**: over any nontrivially normed field `K`, if `2 ≤ dim V`
  and `Q.radical ≠ ⊥`, transvections along a nonzero radical vector produce an unbounded family in
  `SO(Q)`, so `SO(Q)` is not compact. Combined with `TauCeti`'s compactness criterion when
  `Q.radical = ⊥`, for a finite-dimensional quadratic space of dimension at least two over a
  locally compact nontrivially normed field (with `2` invertible), `SO(Q)` is compact if and only
  if `Q` is both nondegenerate and anisotropic. In dimension one, compactness holds even for the
  zero form (`SO(0) = {1}`).
* **Scaling invariance and isometric topological transport**: scaling `Q` by a unit `c : Rˣ`
  preserves `O(Q)`, `SO(Q)`, anisotropy, and nondegeneracy, and induces a topological group
  isomorphism `SO(c • Q) ≃ₜ* SO(Q)`. Every isometric equivalence `Q₁ ≃ Q₂` induces a topological
  group isomorphism `SO(Q₁) ≃ₜ* SO(Q₂)`.
* **Ternary uniqueness over nonarchimedean local fields**: over `[IsNonarchimedeanLocalField K]`
  with `[Invertible (2 : K)]`, any two anisotropic ternary forms are isometric after scaling by a
  unit `c : Kˣ`, and consequently any two three-dimensional quadratic spaces over `K` with compact
  `SO` have topologically isomorphic special orthogonal groups `SO(Q₁) ≃ₜ* SO(Q₂)`.
* **Concrete `p`-adic witnesses**: `⟨1, 1, 1⟩` over `ℚ_[2]` and `⟨1, -v, p⟩` over `ℚ_[p]` (`p ≠ 2`,
  `v ∈ ℤ_[p]ˣ` nonsquare modulo `p`) are anisotropic with compact `SO`, whereas isotropic
  `⟨1, -1, 1⟩` over `ℚ_[p]` has non-compact `SO`.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `QuadraticMap.IsometryEquiv.specialOrthogonalGroupContinuousMulEquiv`:
  topological group isomorphism `SO(Q₁) ≃ₜ* SO(Q₂)` induced by an isometric equivalence.
* `QuadraticMap.specialOrthogonalGroupSmul`:
  topological group isomorphism identifying `SO(c • Q)` with `SO(Q)` for a unit `c`.

## Main results

* `QuadraticMap.anisotropic_smul_iff`,
  `QuadraticMap.nondegenerate_units_smul_iff`,
  `QuadraticMap.orthogonalGroup_smul`,
  `QuadraticMap.specialOrthogonalGroup_smul`:
  unit-scaling invariance of anisotropy, nondegeneracy, `O(Q)`, and `SO(Q)`.
* `QuadraticMap.not_isCompact_specialOrthogonalGroup_of_radical_ne_bot`,
  `QuadraticMap.isCompact_specialOrthogonalGroup_iff_radical_eq_bot_and_anisotropic`,
  `QuadraticMap.isCompact_specialOrthogonalGroup_iff_nondegenerate_and_anisotropic`,
  `QuadraticMap.isCompact_specialOrthogonalGroup_iff_of_localField`:
  compactness characterization of `SO(Q)` in dimension `≥ 2`.
* `QuadraticForm.exists_nondegenerate_and_anisotropic_fin_three`,
  `QuadraticForm.exists_unit_smul_isometryEquiv_of_anisotropic_of_finrank_eq_three`, and (in
  `QuadraticMap`)
  `nonempty_continuousMulEquiv_specialOrthogonalGroup_of_isCompact_of_finrank_eq_three`:
  existence and uniqueness up to scaling of anisotropic ternary forms and uniqueness of compact
  `SO(Q)` in dimension `3` over nonarchimedean local fields.
* `QuadraticMap.anisotropic_weightedSumSquares_one_one_one_padicTwo`,
  `QuadraticMap.isCompact_specialOrthogonalGroup_weightedSumSquares_one_one_one_padicTwo`,
  `QuadraticMap.anisotropic_weightedSumSquares_odd_padic`,
  `QuadraticMap.isCompact_specialOrthogonalGroup_weightedSumSquares_odd_padic`,
  `QuadraticMap.anisotropic_weightedSumSquares_one_one_self_of_mod_four_eq_three`,
  `PadicInt.exists_unit_not_isSquare_toZMod`,
  `QuadraticMap.nonempty_continuousMulEquiv_specialOrthogonalGroup_padic_two`,
  `QuadraticMap.nonempty_continuousMulEquiv_specialOrthogonalGroup_padic_odd`,
  `QuadraticMap.isCompact_specialOrthogonalGroup_zero_fin_one_padicThree`, and
  `QuadraticMap.not_isCompact_specialOrthogonalGroup_weightedSumSquares_one_neg_one_one_padic`:
  concrete `p`-adic ternary witnesses, uniqueness specializations, and sharpness counterexamples.

## References

* J.-P. Serre, *A Course in Arithmetic*, Graduate Texts in Mathematics 7, Springer, 1973,
  Chapter IV, Theorems 6--7 and Corollary.
* O. T. O'Meara, *Introduction to Quadratic Forms*, Grundlehren der mathematischen
  Wissenschaften 117, Springer, 1963, Chapter VI, §63.
* T. Y. Lam, *Introduction to Quadratic Forms over Fields*, Graduate Studies in Mathematics 67,
  American Mathematical Society, 2005, Chapter VI, §2.
* W. Scharlau, *Quadratic and Hermitian Forms*, Grundlehren der mathematischen Wissenschaften 270,
  Springer, 1985, Chapters 5--6.
-/

public section

namespace QuadraticMap

section Scaling

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- Scaling a quadratic map by a unit preserves anisotropy. -/
theorem anisotropic_smul_iff (c : Rˣ) (Q : QuadraticMap R M N) :
    (c • Q).Anisotropic ↔ Q.Anisotropic := by
  refine ⟨fun h x hx ↦ h x ?_, fun h x hx ↦ h x ?_⟩
  · simp [hx]
  · rw [smul_apply] at hx
    exact (MulAction.injective c) (by simpa using hx)

/-- Scaling a quadratic map by a unit preserves nondegeneracy. -/
theorem nondegenerate_units_smul_iff (c : Rˣ) (Q : QuadraticMap R M N) :
    (c • Q).Nondegenerate ↔ Q.Nondegenerate := by
  have h : c • Q = (c : R) • Q := QuadraticMap.ext fun _ ↦ rfl
  rw [h, QuadraticMap.nondegenerate_smul_iff c.isUnit Q]

end Scaling

namespace IsometryEquiv

open TauCeti.QuadraticMap

variable {R M₁ M₂ N : Type*} [CommRing R] [TopologicalSpace R]
  [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
  [AddCommMonoid N] [Module R N]
  {Q₁ : QuadraticMap R M₁ N} {Q₂ : QuadraticMap R M₂ N}

/-- An isometric equivalence of quadratic maps induces an isomorphism of topological groups
between their special orthogonal groups. -/
@[expose]
noncomputable def specialOrthogonalGroupContinuousMulEquiv (e : Q₁.IsometryEquiv Q₂) :
    specialOrthogonalGroup Q₁ ≃ₜ* specialOrthogonalGroup Q₂ where
  toMulEquiv := e.specialOrthogonalGroupCongr
  continuous_toFun := e.continuous_specialOrthogonalGroupCongr
  continuous_invFun := e.symm.continuous_specialOrthogonalGroupCongr.congr fun g ↦
    congrArg (· g) e.specialOrthogonalGroupCongr_symm.symm

/-- Underlying multiplicative equivalence of `specialOrthogonalGroupContinuousMulEquiv`. -/
theorem specialOrthogonalGroupContinuousMulEquiv_def (e : Q₁.IsometryEquiv Q₂) :
    e.specialOrthogonalGroupContinuousMulEquiv.toMulEquiv = e.specialOrthogonalGroupCongr :=
  rfl

/-- Applying `specialOrthogonalGroupContinuousMulEquiv` conjugates by the underlying isometry. -/
@[simp, grind =]
theorem coe_specialOrthogonalGroupContinuousMulEquiv_apply (e : Q₁.IsometryEquiv Q₂)
    (g : specialOrthogonalGroup Q₁) (m : M₂) :
    (e.specialOrthogonalGroupContinuousMulEquiv g : M₂ ≃ₗ[R] M₂) m =
      e ((g : M₁ ≃ₗ[R] M₁) (e.symm m)) :=
  e.coe_specialOrthogonalGroupCongr_apply g m

/-- Applying the inverse of `specialOrthogonalGroupContinuousMulEquiv` conjugates by `e.symm`. -/
theorem coe_specialOrthogonalGroupContinuousMulEquiv_symm_apply (e : Q₁.IsometryEquiv Q₂)
    (g : specialOrthogonalGroup Q₂) (m : M₁) :
    (e.specialOrthogonalGroupContinuousMulEquiv.symm g : M₁ ≃ₗ[R] M₁) m =
      e.symm ((g : M₂ ≃ₗ[R] M₂) (e m)) :=
  e.coe_specialOrthogonalGroupCongr_symm_apply g m

/-- Inverting `specialOrthogonalGroupContinuousMulEquiv` transports along `e.symm`. -/
@[simp]
theorem specialOrthogonalGroupContinuousMulEquiv_symm (e : Q₁.IsometryEquiv Q₂) :
    e.specialOrthogonalGroupContinuousMulEquiv.symm =
      e.symm.specialOrthogonalGroupContinuousMulEquiv :=
  ContinuousMulEquiv.ext fun g ↦
    congrArg (· g) e.specialOrthogonalGroupCongr_symm

end IsometryEquiv

section ScalingSO

open TauCeti.QuadraticMap

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommMonoid N] [Module R N]

/-- Scaling a quadratic map by a unit preserves its orthogonal group. -/
theorem orthogonalGroup_smul (c : Rˣ) (Q : QuadraticMap R M N) :
    orthogonalGroup (c • Q) = orthogonalGroup Q := by
  ext f
  simp only [mem_orthogonalGroup_iff, smul_apply]
  exact forall_congr' fun _ ↦ (MulAction.injective (β := N) c).eq_iff

/-- Scaling a quadratic map by a unit preserves its special orthogonal group. -/
theorem specialOrthogonalGroup_smul (c : Rˣ) (Q : QuadraticMap R M N) :
    specialOrthogonalGroup (c • Q) = specialOrthogonalGroup Q := by
  ext f
  rw [mem_specialOrthogonalGroup_iff, mem_specialOrthogonalGroup_iff, orthogonalGroup_smul]

/-- Topological group isomorphism identifying `SO(c • Q)` with `SO(Q)` for any unit `c`. -/
@[expose]
noncomputable def specialOrthogonalGroupSmul [TopologicalSpace R] (c : Rˣ)
    (Q : QuadraticMap R M N) :
    specialOrthogonalGroup (c • Q) ≃ₜ* specialOrthogonalGroup Q where
  toMulEquiv := MulEquiv.subgroupCongr (specialOrthogonalGroup_smul c Q)
  continuous_toFun := continuous_induced_rng.mpr continuous_subtype_val
  continuous_invFun := continuous_induced_rng.mpr continuous_subtype_val

/-- Underlying multiplicative equivalence of `specialOrthogonalGroupSmul`. -/
theorem specialOrthogonalGroupSmul_def [TopologicalSpace R] (c : Rˣ)
    (Q : QuadraticMap R M N) :
    (specialOrthogonalGroupSmul c Q).toMulEquiv =
      MulEquiv.subgroupCongr (specialOrthogonalGroup_smul c Q) :=
  rfl

/-- `specialOrthogonalGroupSmul` is the identity on underlying linear automorphisms. -/
@[simp, grind =]
theorem coe_specialOrthogonalGroupSmul_apply [TopologicalSpace R] (c : Rˣ)
    (Q : QuadraticMap R M N) (g : specialOrthogonalGroup (c • Q)) :
    (specialOrthogonalGroupSmul c Q g : M ≃ₗ[R] M) = g :=
  rfl

/-- The inverse of `specialOrthogonalGroupSmul` is the identity on underlying linear
automorphisms. -/
@[simp, grind =]
theorem coe_specialOrthogonalGroupSmul_symm_apply [TopologicalSpace R] (c : Rˣ)
    (Q : QuadraticMap R M N) (g : specialOrthogonalGroup Q) :
    ((specialOrthogonalGroupSmul c Q).symm g : M ≃ₗ[R] M) = g :=
  rfl

end ScalingSO

section Noncompact

open TauCeti.QuadraticMap

variable {K V : Type*} [NontriviallyNormedField K] [AddCommGroup V] [Module K V]
  (Q : QuadraticForm K V)

/-- On a space of dimension at least two over a nontrivially normed field, the special orthogonal
group of a quadratic form with nontrivial radical is not compact. -/
theorem not_isCompact_specialOrthogonalGroup_of_radical_ne_bot
    (hV : 2 ≤ Module.finrank K V) (hrad : Q.radical ≠ ⊥) :
    ¬IsCompact (specialOrthogonalGroup Q : Set (V ≃ₗ[K] V)) := by
  have : FiniteDimensional K V := Module.finite_of_finrank_pos (by omega)
  -- Step 1: Pick a nonzero radical vector `r` and a dual functional `α` with `α r = 1`.
  obtain ⟨r, hr, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hrad
  obtain ⟨α, hα⟩ := Module.Projective.exists_dual_eq_one K hr0
  -- Step 2: Choose `w ∉ span K {r}` and a dual functional `φ` with `φ r = 0` and `φ w = 1`.
  have hspan : Submodule.span K {r} ≠ ⊤ := by
    intro h
    have hle := finrank_span_le_card (R := K) ({r} : Set V)
    rw [h, finrank_top] at hle
    simp only [Set.toFinset_singleton, Finset.card_singleton] at hle
    omega
  obtain ⟨w, hw⟩ : ∃ w : V, w ∉ Submodule.span K {r} := by
    by_contra! h
    exact hspan (eq_top_iff.mpr fun x _ ↦ h x)
  let q : V →ₗ[K] V ⧸ Submodule.span K {r} := (Submodule.span K {r}).mkQ
  have hqw : q w ≠ 0 := by
    simpa [q, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] using hw
  obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_eq_one K hqw
  let φ : Module.Dual K V := ψ.comp q
  have hφr : φ r = 0 := by
    have hqr : q r = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_span_singleton_self r)
    simp [φ, hqr]
  have hφw : φ w = 1 := hψ
  -- Step 3: Transvections along `t • r` lie in `SO(Q)` and give unbounded `α (T w) = α w + t`.
  let F : Module.End K V →ₗ[K] K := α.comp (LinearMap.applyₗ w)
  have hF : Continuous fun g : V ≃ₗ[K] V ↦ F g :=
    (IsModuleTopology.continuous_of_linearMap F).comp TauCeti.continuous_linearEquiv_toLinearMap
  intro hcpt
  obtain ⟨b, hb⟩ := isBounded_iff_forall_norm_le.mp (hcpt.image hF).isBounded
  obtain ⟨t, ht⟩ := NormedField.exists_lt_norm K (max b 0 + ‖α w‖)
  have hφt : φ (t • r) = 0 := by simp [hφr]
  let T : V ≃ₗ[K] V := LinearEquiv.transvection hφt
  have hT : T ∈ specialOrthogonalGroup Q := by
    rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
    refine ⟨fun x ↦ ?_, LinearEquiv.transvection.det_eq_one hφt⟩
    rw [LinearEquiv.transvection.apply]
    have hrad' : φ x • (t • r) ∈ Q.radical :=
      Q.radical.smul_mem _ (Q.radical.smul_mem _ hr)
    simpa [add_comm] using (mem_radical_iff'.mp hrad').2 x
  have hTw : T w = w + t • r := by
    rw [LinearEquiv.transvection.apply, hφw, one_smul]
  have hFT : F (T : Module.End K V) = α w + t := by
    change α (T w) = α w + t
    rw [hTw, map_add, map_smul, hα, smul_eq_mul, mul_one]
  have hbound : ‖F (T : Module.End K V)‖ ≤ b := hb _ ⟨T, hT, rfl⟩
  rw [hFT] at hbound
  have htri : ‖t‖ ≤ ‖α w + t‖ + ‖α w‖ := by
    simpa [add_sub_cancel_left] using norm_sub_le (α w + t) (α w)
  linarith [le_max_left b 0]

end Noncompact

section Compact

open TauCeti.QuadraticMap

variable {K V : Type*} [NontriviallyNormedField K] [WeaklyLocallyCompactSpace K]
  [AddCommGroup V] [Module K V]

/-- On a space of dimension at least two over a locally compact nontrivially normed field,
`SO(Q)` is compact if and only if `Q` has trivial radical and is anisotropic. -/
theorem isCompact_specialOrthogonalGroup_iff_radical_eq_bot_and_anisotropic
    (Q : QuadraticForm K V) (hV : 2 ≤ Module.finrank K V) :
    IsCompact (specialOrthogonalGroup Q : Set (V ≃ₗ[K] V)) ↔
      Q.radical = ⊥ ∧ Q.Anisotropic := by
  have : FiniteDimensional K V := Module.finite_of_finrank_pos (by omega)
  refine ⟨fun hcpt ↦ ?_, fun ⟨_, hani⟩ ↦ isCompact_specialOrthogonalGroup Q hani⟩
  have hrad : Q.radical = ⊥ := by
    by_contra hne
    exact not_isCompact_specialOrthogonalGroup_of_radical_ne_bot Q hV hne hcpt
  exact ⟨hrad, (isCompact_specialOrthogonalGroup_iff Q hrad).mp hcpt⟩

/-- On a space of dimension at least two over a locally compact nontrivially normed field with
`2` invertible, `SO(Q)` is compact if and only if `Q` is nondegenerate and anisotropic. -/
theorem isCompact_specialOrthogonalGroup_iff_nondegenerate_and_anisotropic
    [Invertible (2 : K)] (Q : QuadraticForm K V) (hV : 2 ≤ Module.finrank K V) :
    IsCompact (specialOrthogonalGroup Q : Set (V ≃ₗ[K] V)) ↔
      Q.Nondegenerate ∧ Q.Anisotropic := by
  rw [isCompact_specialOrthogonalGroup_iff_radical_eq_bot_and_anisotropic Q hV,
    nondegenerate_iff_radical_eq_bot]

end Compact

section LocalFieldCompact

open TauCeti.QuadraticMap

variable {K V : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [AddCommGroup V] [Module K V]

/-- Over a nonarchimedean local field in dimension at least two (with `2` invertible), `SO(Q)` is
compact if and only if `Q` is nondegenerate and anisotropic. -/
theorem isCompact_specialOrthogonalGroup_iff_of_localField
    [Invertible (2 : K)] (Q : QuadraticForm K V) (hV : 2 ≤ Module.finrank K V) :
    IsCompact (specialOrthogonalGroup Q : Set (V ≃ₗ[K] V)) ↔
      Q.Nondegenerate ∧ Q.Anisotropic := by
  let normedK := TauCeti.normalizedNontriviallyNormedField K
  have htop_eq : normedK.toUniformSpace.toTopologicalSpace = ‹TopologicalSpace K› :=
    TauCeti.normalizedNormedField_topology_eq K
  have htop_lin :
      @TauCeti.instTopologicalSpaceLinearEquiv K V _ normedK.toUniformSpace.toTopologicalSpace _ _ =
        @TauCeti.instTopologicalSpaceLinearEquiv K V _ ‹TopologicalSpace K› _ _ := by
    rw [htop_eq]
  have hwlc : @WeaklyLocallyCompactSpace K normedK.toUniformSpace.toTopologicalSpace := by
    rw [htop_eq]
    infer_instance
  rw [← htop_lin]
  exact @isCompact_specialOrthogonalGroup_iff_nondegenerate_and_anisotropic
    K V normedK hwlc _ _ _ Q hV

end LocalFieldCompact

end QuadraticMap

namespace QuadraticForm

open TauCeti

/-- Over any nonarchimedean local field in which `2` is invertible, there exists a nondegenerate
anisotropic ternary quadratic form on `Fin 3 → K`. -/
theorem exists_nondegenerate_and_anisotropic_fin_three (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Invertible (2 : K)] :
    ∃ Q : QuadraticForm K (Fin 3 → K), Q.Nondegenerate ∧ Q.Anisotropic := by
  obtain ⟨x, hx, hd, hs⟩ := RegularFormClass.exists_of_realization (K := K) (n := 3) (by norm_num)
    0 (-hilbertSymbol (-1 : Kˣ) (-1)) (fun h ↦ by omega) (fun h ↦ by omega)
  induction x using Quotient.inductionOn with
  | h p =>
    obtain ⟨n, w⟩ := p
    rw [RegularFormClass.rank_mk] at hx
    subst hx
    refine ⟨presentedForm ⟨3, w⟩, nondegenerate_presentedForm ⟨3, w⟩, ?_⟩
    rw [← RegularFormClass.anisotropic_mk]
    by_contra hiso
    rw [RegularFormClass.not_anisotropic_iff_localHasse_eq_of_rank_eq_three
      (RegularFormClass.rank_mk _)] at hiso
    rw [hs, hd, add_zero, hilbertSymbolOnSquareClasses_squareClass] at hiso
    exact Int.units_ne_iff_eq_neg.mpr rfl hiso

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Invertible (2 : K)]

private theorem localHasse_eq_neg_of_anisotropic_of_finrank_eq_three
    {W : Type*} [AddCommGroup W] [Module K W]
    (Q : QuadraticForm K W) (hQ : Q.Anisotropic) (hreg : Q.Nondegenerate)
    (hW : Module.finrank K W = 3) :
    have : FiniteDimensional K W := Module.finite_of_finrank_pos (by omega)
    RegularFormClass.localHasse (formClass Q hreg) =
      -hilbertSymbolOnSquareClasses (squareClass (-1 : Kˣ))
        (squareClass (-1 : Kˣ) + RegularFormClass.discr (formClass Q hreg)) := by
  have : FiniteDimensional K W := Module.finite_of_finrank_pos (by omega)
  refine Int.units_ne_iff_eq_neg.mp ?_
  rw [Ne, ← not_anisotropic_iff_localHasse_eq_of_finrank_eq_three Q hreg hW]
  exact not_not.mpr hQ

variable {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]

/-- Over a nonarchimedean local field in which `2` is invertible, any two anisotropic ternary
quadratic forms are isometric after scaling one of them by a unit of `K`. -/
theorem exists_unit_smul_isometryEquiv_of_anisotropic_of_finrank_eq_three
    (Q₁ : QuadraticForm K V₁) (Q₂ : QuadraticForm K V₂)
    (hQ₁ : Q₁.Anisotropic) (hQ₂ : Q₂.Anisotropic)
    (hV₁ : Module.finrank K V₁ = 3) (hV₂ : Module.finrank K V₂ = 3) :
    ∃ c : Kˣ, Nonempty ((c • Q₁).IsometryEquiv Q₂) := by
  have : FiniteDimensional K V₁ := Module.finite_of_finrank_pos (by omega)
  have : FiniteDimensional K V₂ := Module.finite_of_finrank_pos (by omega)
  have hreg₁ : Q₁.Nondegenerate := hQ₁.nondegenerate
  have hreg₂ : Q₂.Nondegenerate := hQ₂.nondegenerate
  let d₁ := RegularFormClass.discr (formClass Q₁ hreg₁)
  let d₂ := RegularFormClass.discr (formClass Q₂ hreg₂)
  obtain ⟨c, hc⟩ : ∃ c : Kˣ, squareClass c = d₂ - d₁ :=
    ⟨Additive.toMul (Quotient.out (d₂ - d₁)), squareClass_toMul_out (d₂ - d₁)⟩
  have hQ₁'ani : (c • Q₁).Anisotropic := (QuadraticMap.anisotropic_smul_iff c Q₁).mpr hQ₁
  have hreg₁' : (c • Q₁).Nondegenerate := hQ₁'ani.nondegenerate
  have hsmul_eq : c • Q₁ = (c : K) • Q₁ := QuadraticMap.ext fun _ ↦ rfl
  have hfc :
      formClass (c • Q₁) hreg₁' =
        Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ c⟩ * formClass Q₁ hreg₁ := by
    have hreg_coe : ((c : K) • Q₁).Nondegenerate := hsmul_eq ▸ hreg₁'
    calc
      formClass (c • Q₁) hreg₁' = formClass ((c : K) • Q₁) hreg_coe := by
        rw [formClass_eq_iff, hsmul_eq]
      _ = Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ c⟩ * formClass Q₁ hreg₁ :=
        formClass_smul c Q₁ hreg₁
  have hdiscr :
      RegularFormClass.discr (formClass (c • Q₁) hreg₁') = d₂ := by
    rw [hfc, RegularFormClass.discr_mk_rankOne_mul, rank_formClass, hV₁, hc]
    have h2 : (2 : ℕ) • (d₂ - d₁) = 0 :=
      ZModModule.char_nsmul_eq_zero 2 (d₂ - d₁ : SquareClassGroup K)
    rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, h2, zero_add, one_nsmul]
    abel
  have hhasse :
      RegularFormClass.localHasse (formClass (c • Q₁) hreg₁') =
        RegularFormClass.localHasse (formClass Q₂ hreg₂) := by
    rw [localHasse_eq_neg_of_anisotropic_of_finrank_eq_three (c • Q₁) hQ₁'ani hreg₁' hV₁,
      localHasse_eq_neg_of_anisotropic_of_finrank_eq_three Q₂ hQ₂ hreg₂ hV₂, hdiscr]
  refine ⟨c, ?_⟩
  exact (equivalent_iff_finrank_eq_and_discr_eq_and_localHasse_eq
    (c • Q₁) hreg₁' hreg₂).mpr ⟨hV₁.trans hV₂.symm, hdiscr, hhasse⟩

end QuadraticForm

namespace QuadraticMap

open TauCeti.QuadraticMap

/-- **Uniqueness of compact `SO(Q)` in dimension three over a local field.**
Any two three-dimensional quadratic spaces over a nonarchimedean local field (with `2` invertible)
whose special orthogonal groups are compact have topologically isomorphic special orthogonal
groups. -/
theorem nonempty_continuousMulEquiv_specialOrthogonalGroup_of_isCompact_of_finrank_eq_three
    {K V₁ V₂ : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Invertible (2 : K)]
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
    (Q₁ : QuadraticForm K V₁) (Q₂ : QuadraticForm K V₂)
    (hV₁ : Module.finrank K V₁ = 3) (hV₂ : Module.finrank K V₂ = 3)
    (hcpt₁ : IsCompact (specialOrthogonalGroup Q₁ : Set (V₁ ≃ₗ[K] V₁)))
    (hcpt₂ : IsCompact (specialOrthogonalGroup Q₂ : Set (V₂ ≃ₗ[K] V₂))) :
    Nonempty (specialOrthogonalGroup Q₁ ≃ₜ* specialOrthogonalGroup Q₂) := by
  have hQ₁ : Q₁.Anisotropic :=
    ((isCompact_specialOrthogonalGroup_iff_of_localField Q₁ (by omega)).mp hcpt₁).2
  have hQ₂ : Q₂.Anisotropic :=
    ((isCompact_specialOrthogonalGroup_iff_of_localField Q₂ (by omega)).mp hcpt₂).2
  obtain ⟨c, ⟨e⟩⟩ :=
    QuadraticForm.exists_unit_smul_isometryEquiv_of_anisotropic_of_finrank_eq_three
      Q₁ Q₂ hQ₁ hQ₂ hV₁ hV₂
  exact ⟨(specialOrthogonalGroupSmul c Q₁).symm.trans
    e.specialOrthogonalGroupContinuousMulEquiv⟩

open TauCeti

/-- Over `ℚ_[2]`, the standard sum of three squares `⟨1, 1, 1⟩` is anisotropic. -/
theorem anisotropic_weightedSumSquares_one_one_one_padicTwo :
    (weightedSumSquares ℚ_[2] ![(1 : ℚ_[2]), 1, 1]).Anisotropic := by
  have hpres :
      presentedForm ⟨3, (fun _ : Fin 3 ↦ (1 : ℚ_[2]ˣ))⟩ =
        weightedSumSquares ℚ_[2] ![(1 : ℚ_[2]), 1, 1] := by
    rw [presentedForm_eq_weightedSumSquares_coe]
    congr 1
    funext i
    fin_cases i <;> rfl
  rw [← hpres]
  intro x hx
  by_contra hx0
  have hiso : ¬(presentedForm ⟨3, (fun _ : Fin 3 ↦ (1 : ℚ_[2]ˣ))⟩).Anisotropic :=
    fun hani ↦ hx0 (hani x hx)
  rw [not_anisotropic_presentedForm_three_iff] at hiso
  simp only [hilbertSymbol_one_left, mul_one,
    hilbertSymbol_neg_one_neg_one_padicTwo] at hiso
  exact absurd hiso (by decide)

/-- Over `ℚ_[p]` for an odd prime `p`, if `v : ℤ_[p]ˣ` has nonsquare reduction modulo `p`, then
the ternary diagonal form `⟨1, -v, p⟩` is anisotropic. -/
theorem anisotropic_weightedSumSquares_odd_padic {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (v : ℤ_[p]ˣ) (hv : ¬IsSquare (PadicInt.toZMod (v : ℤ_[p]))) :
    (weightedSumSquares ℚ_[p] ![1, -(v : ℚ_[p]), (p : ℚ_[p])]).Anisotropic := by
  let vQ : ℚ_[p]ˣ := Units.mk0 (v : ℚ_[p]) (PadicInt.coe_ne_zero.mpr v.ne_zero)
  let pQ : ℚ_[p]ˣ := Units.mk0 (p : ℚ_[p]) (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  let w : Fin 3 → ℚ_[p]ˣ := ![1, -vQ, pQ]
  have hpres :
      presentedForm ⟨3, w⟩ =
        weightedSumSquares ℚ_[p] ![1, -(v : ℚ_[p]), (p : ℚ_[p])] := by
    rw [presentedForm_eq_weightedSumSquares_coe]
    congr 1
    funext i
    fin_cases i <;> simp [w, vQ, pQ]
  rw [← hpres]
  intro x hx
  by_contra hx0
  have hiso : ¬(presentedForm ⟨3, w⟩).Anisotropic := fun hani ↦ hx0 (hani x hx)
  rw [not_anisotropic_presentedForm_three_iff] at hiso
  have hw0 : w 0 = 1 := rfl
  have hw1 : w 1 = -vQ := rfl
  have hw2 : w 2 = pQ := rfl
  rw [hw0, hw1, hw2, hilbertSymbol_one_left, hilbertSymbol_one_left, one_mul, one_mul,
    one_mul, neg_mul, neg_neg] at hiso
  have h2 : (2 : ℚ_[p]) ≠ 0 := two_ne_zero
  have hnegv : hilbertSymbol (-vQ) pQ = hilbertSymbol (-1) pQ * hilbertSymbol vQ pQ := by
    rw [neg_eq_neg_one_mul vQ, hilbertSymbol_mul_left h2]
  have hrhs : hilbertSymbol (-1) (vQ * pQ) = hilbertSymbol (-1) vQ * hilbertSymbol (-1) pQ :=
    hilbertSymbol_mul_right h2 (-1) vQ pQ
  have h1v : hilbertSymbol (-1) vQ = 1 := by
    rw [TauCeti.Padic.hilbertSymbol_formula_of_ne_two hp (α := 0) (β := 0)
      (u := -1) (v := v) (by simp) (by simp [vQ])]
    simp
  have hvp : hilbertSymbol vQ pQ = -1 := by
    rw [TauCeti.Padic.hilbertSymbol_formula_of_ne_two hp (α := 0) (β := 1)
      (u := v) (v := 1) (by simp [vQ]) (by simp [pQ])]
    simp only [mul_one, zpow_zero, one_mul, zpow_one, map_one]
    apply Units.ext
    rw [MulChar.coe_toUnitHom, Units.coe_map, MonoidHom.coe_ofClass,
      quadraticChar_neg_one_iff_not_isSquare.mpr hv, Units.val_neg, Units.val_one]
  rw [hnegv, hrhs, h1v, hvp, one_mul, mul_neg_one] at hiso
  rcases Int.units_eq_one_or (hilbertSymbol (-1) pQ) with h | h <;> simp [h] at hiso

end QuadraticMap

namespace PadicInt

/-- For every odd prime `p`, there exists a `p`-adic unit whose reduction modulo `p` is a
nonsquare in `ZMod p`. -/
theorem exists_unit_not_isSquare_toZMod {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    ∃ v : ℤ_[p]ˣ, ¬IsSquare (PadicInt.toZMod (v : ℤ_[p])) := by
  have hp_char : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact hp
  obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare hp_char
  obtain ⟨x, hx⟩ := ZMod.ringHom_surjective (PadicInt.toZMod (p := p)) a
  have ha0 : a ≠ 0 := fun h0 ↦ ha (by rw [h0]; exact ⟨0, by simp⟩)
  have hxmem : x ∉ IsLocalRing.maximalIdeal ℤ_[p] := by
    intro hmem
    have hker : x ∈ RingHom.ker (PadicInt.toZMod (p := p)) := by
      rwa [PadicInt.ker_toZMod]
    exact ha0 (hx.symm.trans hker)
  have hxunit : IsUnit x := IsLocalRing.notMem_maximalIdeal.mp hxmem
  exact ⟨hxunit.unit, by simpa [hx] using ha⟩

end PadicInt

namespace QuadraticMap

open TauCeti.QuadraticMap

/-- Over `ℚ_[2]`, the special orthogonal group of `⟨1, 1, 1⟩` is compact. -/
theorem isCompact_specialOrthogonalGroup_weightedSumSquares_one_one_one_padicTwo :
    IsCompact (specialOrthogonalGroup
      (weightedSumSquares ℚ_[2] ![(1 : ℚ_[2]), 1, 1]) :
      Set ((Fin 3 → ℚ_[2]) ≃ₗ[ℚ_[2]] (Fin 3 → ℚ_[2]))) :=
  isCompact_specialOrthogonalGroup _ anisotropic_weightedSumSquares_one_one_one_padicTwo

/-- Over `ℚ_[p]` for an odd prime `p`, if `v : ℤ_[p]ˣ` has nonsquare reduction modulo `p`, then
the special orthogonal group of `⟨1, -v, p⟩` is compact. -/
theorem isCompact_specialOrthogonalGroup_weightedSumSquares_odd_padic {p : ℕ} [Fact p.Prime]
    (hp : p ≠ 2) (v : ℤ_[p]ˣ) (hv : ¬IsSquare (PadicInt.toZMod (v : ℤ_[p]))) :
    IsCompact (specialOrthogonalGroup
      (weightedSumSquares ℚ_[p] ![1, -(v : ℚ_[p]), (p : ℚ_[p])]) :
      Set ((Fin 3 → ℚ_[p]) ≃ₗ[ℚ_[p]] (Fin 3 → ℚ_[p]))) :=
  isCompact_specialOrthogonalGroup _ (anisotropic_weightedSumSquares_odd_padic hp v hv)

/-- Over `ℚ_[p]` for a prime `p ≡ 3 (mod 4)`, the ternary form `⟨1, 1, p⟩` is anisotropic and its
special orthogonal group is compact. -/
theorem anisotropic_weightedSumSquares_one_one_self_of_mod_four_eq_three
    {p : ℕ} [Fact p.Prime] (hp : p % 4 = 3) :
    (weightedSumSquares ℚ_[p] ![1, 1, (p : ℚ_[p])]).Anisotropic ∧
      IsCompact (specialOrthogonalGroup
        (weightedSumSquares ℚ_[p] ![1, 1, (p : ℚ_[p])]) :
        Set ((Fin 3 → ℚ_[p]) ≃ₗ[ℚ_[p]] (Fin 3 → ℚ_[p]))) := by
  have hp2 : p ≠ 2 := by omega
  have hnsq : ¬IsSquare (PadicInt.toZMod ((-1 : ℤ_[p]ˣ) : ℤ_[p])) := by
    rw [Units.val_neg, Units.val_one, map_neg, map_one, FiniteField.isSquare_neg_one_iff,
      ZMod.card]
    exact not_not.mpr hp
  have hani := anisotropic_weightedSumSquares_odd_padic hp2 (-1 : ℤ_[p]ˣ) hnsq
  have hform :
      weightedSumSquares ℚ_[p] ![1, -((-1 : ℤ_[p]ˣ) : ℚ_[p]), (p : ℚ_[p])] =
        weightedSumSquares ℚ_[p] ![1, 1, (p : ℚ_[p])] := by
    ext x
    simp [weightedSumSquares_apply, Fin.sum_univ_three]
  rw [hform] at hani
  exact ⟨hani, isCompact_specialOrthogonalGroup _ hani⟩

/-- Over `ℚ_[2]`, the special orthogonal group of any three-dimensional quadratic space with
compact `SO` is topologically isomorphic to `SO(⟨1, 1, 1⟩)`. -/
theorem nonempty_continuousMulEquiv_specialOrthogonalGroup_padic_two
    {V : Type*} [AddCommGroup V] [Module ℚ_[2] V]
    (Q : QuadraticForm ℚ_[2] V) (hV : Module.finrank ℚ_[2] V = 3)
    (hcpt : IsCompact (specialOrthogonalGroup Q : Set (V ≃ₗ[ℚ_[2]] V))) :
    Nonempty (specialOrthogonalGroup Q ≃ₜ* specialOrthogonalGroup
      (weightedSumSquares ℚ_[2] ![(1 : ℚ_[2]), 1, 1])) :=
  nonempty_continuousMulEquiv_specialOrthogonalGroup_of_isCompact_of_finrank_eq_three Q _ hV
    (by simp) hcpt isCompact_specialOrthogonalGroup_weightedSumSquares_one_one_one_padicTwo

/-- Over `ℚ_[p]` (`p ≠ 2`), the special orthogonal group of any three-dimensional quadratic space
with compact `SO` is topologically isomorphic to `SO(⟨1, -v, p⟩)` for any unit `v ∈ ℤ_[p]ˣ`
with nonsquare reduction modulo `p`. -/
theorem nonempty_continuousMulEquiv_specialOrthogonalGroup_padic_odd
    {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (v : ℤ_[p]ˣ)
    (hv : ¬IsSquare (PadicInt.toZMod (v : ℤ_[p])))
    {V : Type*} [AddCommGroup V] [Module ℚ_[p] V]
    (Q : QuadraticForm ℚ_[p] V) (hV : Module.finrank ℚ_[p] V = 3)
    (hcpt : IsCompact (specialOrthogonalGroup Q : Set (V ≃ₗ[ℚ_[p]] V))) :
    Nonempty (specialOrthogonalGroup Q ≃ₜ* specialOrthogonalGroup
      (weightedSumSquares ℚ_[p] ![1, -(v : ℚ_[p]), (p : ℚ_[p])])) :=
  nonempty_continuousMulEquiv_specialOrthogonalGroup_of_isCompact_of_finrank_eq_three Q _ hV
    (by simp) hcpt (isCompact_specialOrthogonalGroup_weightedSumSquares_odd_padic hp v hv)

section ConcreteWitnesses

local instance instFactPrimeThreeTernarySO : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- **Dimension-one sharpness witness.** On `Fin 1 → ℚ_[3]`, the zero quadratic form has trivial
(hence compact) special orthogonal group `{1}`, even though the form is degenerate with nontrivial
radical. -/
theorem isCompact_specialOrthogonalGroup_zero_fin_one_padicThree :
    let Q : QuadraticForm ℚ_[3] (Fin 1 → ℚ_[3]) := 0
    specialOrthogonalGroup Q = ⊥ ∧
      (specialOrthogonalGroup Q : Set ((Fin 1 → ℚ_[3]) ≃ₗ[ℚ_[3]] (Fin 1 → ℚ_[3]))) = {1} ∧
      IsCompact (specialOrthogonalGroup Q :
        Set ((Fin 1 → ℚ_[3]) ≃ₗ[ℚ_[3]] (Fin 1 → ℚ_[3]))) ∧
      ¬Q.Nondegenerate ∧ Q.radical ≠ ⊥ := by
  intro Q
  have hbot : specialOrthogonalGroup Q = ⊥ :=
    specialOrthogonalGroup_eq_bot_of_finrank_le_one Q (by simp)
  have hset :
      (specialOrthogonalGroup Q : Set ((Fin 1 → ℚ_[3]) ≃ₗ[ℚ_[3]] (Fin 1 → ℚ_[3]))) = {1} := by
    rw [hbot, Subgroup.coe_bot]
  have hcpt :
      IsCompact (specialOrthogonalGroup Q :
        Set ((Fin 1 → ℚ_[3]) ≃ₗ[ℚ_[3]] (Fin 1 → ℚ_[3]))) := by
    rw [hset]
    exact isCompact_singleton
  have hrad : Q.radical ≠ ⊥ := by
    intro h
    have hv : (fun _ : Fin 1 ↦ (1 : ℚ_[3])) ∈ Q.radical := by
      rw [mem_radical_iff']
      simp [Q]
    rw [h, Submodule.mem_bot] at hv
    have h0 := congrFun hv 0
    norm_num at h0
  have hndeg : ¬Q.Nondegenerate := fun h ↦ hrad h.radical_eq_bot
  exact ⟨hbot, hset, hcpt, hndeg, hrad⟩

end ConcreteWitnesses

/-- **Anisotropy sharpness witness.** Over `ℚ_[p]` for every prime `p`, the isotropic ternary form
`⟨1, -1, 1⟩` has non-compact special orthogonal group. -/
theorem not_isCompact_specialOrthogonalGroup_weightedSumSquares_one_neg_one_one_padic
    (p : ℕ) [Fact p.Prime] :
    ¬IsCompact (specialOrthogonalGroup
      (weightedSumSquares ℚ_[p] ![1, (-1 : ℚ_[p]), 1]) :
      Set ((Fin 3 → ℚ_[p]) ≃ₗ[ℚ_[p]] (Fin 3 → ℚ_[p]))) := by
  let Q : QuadraticForm ℚ_[p] (Fin 3 → ℚ_[p]) :=
    weightedSumSquares ℚ_[p] ![1, (-1 : ℚ_[p]), 1]
  have hrad : Q.radical = ⊥ := by
    rw [QuadraticForm.radical_weightedSumSquares, Submodule.eq_bot_iff]
    intro v hv
    rw [Pi.mem_spanSubset_iff] at hv
    funext i
    fin_cases i <;> exact hv _ (by norm_num)
  have hiso : ¬Q.Anisotropic := by
    intro hani
    have hv : ![1, 1, (0 : ℚ_[p])] = 0 := hani ![1, 1, 0] (by
      simp [Q, weightedSumSquares_apply, Fin.sum_univ_three])
    have h0 := congrFun hv 0
    norm_num at h0
  exact not_isCompact_specialOrthogonalGroup Q hrad hiso

end QuadraticMap
