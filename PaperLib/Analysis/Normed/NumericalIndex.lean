/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Normed.Daugavet.Basic
public import PaperLib.Analysis.Normed.IsometricAction
public import PaperLib.Analysis.Normed.NumericalRange

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Alternative Daugavet Property, Bonsall–Duncan Numerical Radius Identity, and Numerical Index

This module develops the operator-theoretic and convex-geometric bridge between the alternative
Daugavet property, spatial numerical ranges, the Banach-space numerical index, and lush spaces:

1. **The alternative Daugavet property** (`PaperLib.Daugavet.HasAltDaugavetProperty`):
   - A seminormed `𝕜`-space `X` (`RCLike 𝕜`) has the *alternative Daugavet property* if every
     rank-at-most-one operator `f.smulRight y` satisfies
     $\sup_{\theta \in S_{\mathbb{K}}} \|\mathrm{Id}_X + \theta T\| = 1 + \|T\|$.
   - Compactness of `NormedSpace.UnitSphereGroup 𝕜` guarantees attainment of the supremum for every
     bounded operator (`PaperLib.NormedSpace.exists_unitSphereGroup_norm_id_add_eq_sSup`,
     `PaperLib.Daugavet.hasAltDaugavetProperty_iff_exists`), yielding automatic nontriviality,
     equivalence with the rank-one equation
     (`PaperLib.Daugavet.hasAltDaugavetProperty_iff_rank_one`), implication from
     `PaperLib.Daugavet.HasDaugavetProperty`, and the finite-dimensional separation witness
     `PaperLib.Daugavet.hasAltDaugavetProperty_self` on `𝕜` itself.
2. **Bonsall–Duncan numerical-range characterization of the Daugavet equation**
   (`PaperLib.NormedSpace.reSpatialMax`,
   `PaperLib.NormedSpace.norm_id_add_eq_one_add_norm_iff_reSpatialMax`,
   `PaperLib.NormedSpace.sSup_norm_id_add_unitSphere_eq_iff_spatialNumericalRadius_eq`):
   - For any bounded operator `T : X →L[𝕜] X` on a nontrivial normed `𝕜`-space,
     $\|\mathrm{Id}_X + T\| = 1 + \|T\|$ holds if and only if
     $\sup_{(x, x^*) \in \Pi(X)} \mathrm{Re}\,x^*(T x) = \|T\|$, and consequently
     $\max_{\theta \in S_{\mathbb{K}}} \|\mathrm{Id}_X + \theta T\| = 1 + \|T\|$ holds if and only
     if the spatial numerical radius satisfies $v(T) = \|T\|$.
3. **Banach-space numerical index and lush spaces**
   (`PaperLib.NormedSpace.numericalIndex`, `PaperLib.NormedSpace.IsLushSpace`):
   - `PaperLib.NormedSpace.numericalIndex 𝕜 X` defines
     $n(X) = \inf \{v(T) : \|T\| = 1\} \in [0, 1]$, proves $n(X) \|T\| \le v(T)$, characterizes
     $n(X) = 1$ via $v(T) = \|T\|$ for all $T$
     (implying `PaperLib.Daugavet.HasAltDaugavetProperty 𝕜 X`), proves $n(\mathbb{K}) = 1$, and
     establishes the Boyko–Kadets–Martín–Werner theorem
     (`PaperLib.NormedSpace.IsLushSpace.numericalIndex_eq_one`) that every lush space has numerical
     index `1`.

## Main definitions

* `PaperLib.Daugavet.HasAltDaugavetProperty`
* `PaperLib.NormedSpace.reSpatialMax`, `PaperLib.NormedSpace.numericalIndex`
* `PaperLib.NormedSpace.IsLushSpace`

## Main results

* `PaperLib.NormedSpace.exists_unitSphereGroup_norm_id_add_eq_sSup`.
* `PaperLib.Daugavet.hasAltDaugavetProperty_def`,
  `PaperLib.Daugavet.hasAltDaugavetProperty_iff_exists`,
  `PaperLib.Daugavet.HasAltDaugavetProperty.nontrivial`,
  `PaperLib.Daugavet.HasDaugavetProperty.hasAltDaugavetProperty`,
  `PaperLib.Daugavet.hasAltDaugavetProperty_iff_rank_one`,
  `PaperLib.Daugavet.hasAltDaugavetProperty_self`.
* `PaperLib.NormedSpace.norm_id_add_eq_one_add_norm_iff_reSpatialMax`,
  `PaperLib.NormedSpace.sSup_norm_id_add_unitSphere_eq_iff_spatialNumericalRadius_eq`.
* `PaperLib.NormedSpace.numericalIndex_nonneg`,
  `PaperLib.NormedSpace.numericalIndex_le_one`,
  `PaperLib.NormedSpace.numericalIndex_mul_norm_le_spatialNumericalRadius`,
  `PaperLib.NormedSpace.numericalIndex_eq_one_iff`,
  `PaperLib.NormedSpace.hasAltDaugavetProperty_of_numericalIndex_eq_one`,
  `PaperLib.NormedSpace.numericalIndex_self`.
* `PaperLib.NormedSpace.IsLushSpace.numericalIndex_eq_one`.

## References

* F. F. Bonsall and J. Duncan, *Numerical Ranges of Operators on Normed Spaces and of Elements of
  Normed Algebras*, Cambridge University Press, 1971. DOI: `10.1017/CBO9781107359895`.
* J. Duncan, C. M. McGregor, J. D. Pryce, and A. J. White, *The numerical index of a normed space*,
  J. London Math. Soc. (2) 2 (1970), 481–488. DOI: `10.1112/jlms/2.Part_3.481`.
* K. Boyko, V. Kadets, M. Martín, and J. Merí, *Properties of lush spaces and applications to
  Banach spaces with numerical index 1*, Studia Math. 190 (2009), 117–133.
  DOI: `10.4064/sm190-2-2`.
-/

public section

noncomputable section

open Metric NormedSpace
open scoped BigOperators Topology

namespace PaperLib

namespace NormedSpace

section UnitSphereMax

variable {𝕜 X : Type*} [RCLike 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma bddAbove_range_norm_id_add_unitSphere (T : X →L[𝕜] X) :
    BddAbove
      (Set.range fun u : UnitSphereGroup 𝕜 ↦ ‖ContinuousLinearMap.id 𝕜 X + (u : 𝕜) • T‖) := by
  refine ⟨‖ContinuousLinearMap.id 𝕜 X‖ + ‖T‖, ?_⟩
  rintro _ ⟨u, rfl⟩
  calc
    ‖ContinuousLinearMap.id 𝕜 X + (u : 𝕜) • T‖
        ≤ ‖ContinuousLinearMap.id 𝕜 X‖ + ‖(u : 𝕜) • T‖ := norm_add_le _ _
    _ = ‖ContinuousLinearMap.id 𝕜 X‖ + ‖T‖ := by rw [norm_smul, u.norm_coe, one_mul]

/-- Because `UnitSphereGroup 𝕜` is compact over `RCLike 𝕜`, the supremum
$\sup_{\theta \in S_{\mathbb{K}}} \|\mathrm{Id}_X + \theta T\|$ is attained for every
`T : X →L[𝕜] X`. -/
theorem exists_unitSphereGroup_norm_id_add_eq_sSup (T : X →L[𝕜] X) :
    ∃ u : UnitSphereGroup 𝕜,
      ‖ContinuousLinearMap.id 𝕜 X + (u : 𝕜) • T‖ =
        sSup (Set.range fun v : UnitSphereGroup 𝕜 ↦
          ‖ContinuousLinearMap.id 𝕜 X + (v : 𝕜) • T‖) := by
  have hcomp : IsCompact (Set.univ : Set (UnitSphereGroup 𝕜)) := isCompact_univ
  have hne : (Set.univ : Set (UnitSphereGroup 𝕜)).Nonempty := ⟨1, trivial⟩
  let φ : UnitSphereGroup 𝕜 → ℝ := fun u ↦ ‖ContinuousLinearMap.id 𝕜 X + (u : 𝕜) • T‖
  have hcont : Continuous φ :=
    (continuous_const.add (UnitSphereGroup.continuous_val.smul continuous_const)).norm
  obtain ⟨u, -, hu_max⟩ := hcomp.exists_isMaxOn hne hcont.continuousOn
  refine ⟨u, le_antisymm ?_ ?_⟩
  · exact le_csSup (bddAbove_range_norm_id_add_unitSphere T) ⟨u, rfl⟩
  · refine csSup_le ⟨φ 1, 1, rfl⟩ ?_
    rintro _ ⟨v, rfl⟩
    exact isMaxOn_iff.mp hu_max v trivial

end UnitSphereMax

end NormedSpace

namespace Daugavet

/-- A seminormed `𝕜`-space `X` (`RCLike 𝕜`) has the **alternative Daugavet property** if every
rank-at-most-one operator `f.smulRight y` (`x ↦ f x • y`) satisfies the alternative Daugavet
norm identity $\sup_{\theta \in S_{\mathbb{K}}} \|\mathrm{Id}_X + \theta T\| = 1 + \|T\|$. -/
class HasAltDaugavetProperty (𝕜 X : Type*) [RCLike 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] : Prop where
  /-- Every rank-at-most-one operator `f.smulRight y` satisfies the alternative Daugavet
  equation over `NormedSpace.UnitSphereGroup 𝕜`. -/
  sSup_norm_id_add_smulRight :
    ∀ (f : StrongDual 𝕜 X) (y : X),
      sSup (Set.range fun u : UnitSphereGroup 𝕜 ↦
        ‖ContinuousLinearMap.id 𝕜 X + (u : 𝕜) • f.smulRight y‖) = 1 + ‖f.smulRight y‖

section AltBasic

variable {𝕜 X : Type*} [RCLike 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Unfolding characterization of `PaperLib.Daugavet.HasAltDaugavetProperty`. -/
theorem hasAltDaugavetProperty_def :
    HasAltDaugavetProperty 𝕜 X ↔
      ∀ (f : StrongDual 𝕜 X) (y : X),
        sSup (Set.range fun u : UnitSphereGroup 𝕜 ↦
          ‖ContinuousLinearMap.id 𝕜 X + (u : 𝕜) • f.smulRight y‖) = 1 + ‖f.smulRight y‖ :=
  ⟨fun h ↦ h.sSup_norm_id_add_smulRight, fun h ↦ ⟨h⟩⟩

/-- Attainment characterization of `PaperLib.Daugavet.HasAltDaugavetProperty`: for every `f` and
`y`, some `u : UnitSphereGroup 𝕜` attains `‖Id + u • f.smulRight y‖ = 1 + ‖f.smulRight y‖`. -/
theorem hasAltDaugavetProperty_iff_exists :
    HasAltDaugavetProperty 𝕜 X ↔
      ∀ (f : StrongDual 𝕜 X) (y : X),
        ∃ u : UnitSphereGroup 𝕜,
          ‖ContinuousLinearMap.id 𝕜 X + (u : 𝕜) • f.smulRight y‖ = 1 + ‖f.smulRight y‖ := by
  rw [hasAltDaugavetProperty_def]
  constructor
  · intro h f y
    obtain ⟨u, hu⟩ := NormedSpace.exists_unitSphereGroup_norm_id_add_eq_sSup (f.smulRight y)
    exact ⟨u, hu.trans (h f y)⟩
  · intro h f y
    obtain ⟨u, hu⟩ := h f y
    have hid_norm : ‖ContinuousLinearMap.id 𝕜 X‖ = 1 := by
      obtain ⟨u₀, hu₀⟩ := h 0 0
      have hz : (0 : StrongDual 𝕜 X).smulRight (0 : X) = 0 := by ext; simp
      simpa [hz] using hu₀
    apply le_antisymm
    · refine csSup_le ⟨_, 1, rfl⟩ ?_
      rintro _ ⟨v, rfl⟩
      calc
        ‖ContinuousLinearMap.id 𝕜 X + (v : 𝕜) • f.smulRight y‖
            ≤ ‖ContinuousLinearMap.id 𝕜 X‖ + ‖(v : 𝕜) • f.smulRight y‖ := norm_add_le _ _
        _ = 1 + ‖f.smulRight y‖ := by rw [hid_norm, norm_smul, v.norm_coe, one_mul]
    · rw [← hu]
      refine le_csSup ?_ ⟨u, rfl⟩
      refine ⟨1 + ‖f.smulRight y‖, ?_⟩
      rintro _ ⟨v, rfl⟩
      calc
        ‖ContinuousLinearMap.id 𝕜 X + (v : 𝕜) • f.smulRight y‖
            ≤ ‖ContinuousLinearMap.id 𝕜 X‖ + ‖(v : 𝕜) • f.smulRight y‖ := norm_add_le _ _
        _ = 1 + ‖f.smulRight y‖ := by rw [hid_norm, norm_smul, v.norm_coe, one_mul]

/-- Every space with the alternative Daugavet property has `‖Id_X‖ = 1`. -/
theorem HasAltDaugavetProperty.norm_id [HasAltDaugavetProperty 𝕜 X] :
    ‖ContinuousLinearMap.id 𝕜 X‖ = 1 := by
  obtain ⟨u, hu⟩ :=
    (hasAltDaugavetProperty_iff_exists.mp ‹HasAltDaugavetProperty 𝕜 X›)
      (0 : StrongDual 𝕜 X) (0 : X)
  have hz : (0 : StrongDual 𝕜 X).smulRight (0 : X) = 0 := by ext; simp
  simpa [hz] using hu

/-- Every space with the alternative Daugavet property is nontrivial. -/
theorem HasAltDaugavetProperty.nontrivial [HasAltDaugavetProperty 𝕜 X] : Nontrivial X := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  have hid : ContinuousLinearMap.id 𝕜 X = 0 := by ext x; exact Subsingleton.elim _ _
  have hnorm := HasAltDaugavetProperty.norm_id (𝕜 := 𝕜) (X := X)
  rw [hid, norm_zero] at hnorm
  norm_num at hnorm

/-- The classical Daugavet property implies the alternative Daugavet property. -/
theorem HasDaugavetProperty.hasAltDaugavetProperty [HasDaugavetProperty 𝕜 X] :
    HasAltDaugavetProperty 𝕜 X := by
  rw [hasAltDaugavetProperty_iff_exists]
  intro f y
  refine ⟨1, ?_⟩
  simpa using HasDaugavetProperty.norm_id_add_smulRight f y

end AltBasic

section AltNormed

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Rank-one characterization of `PaperLib.Daugavet.HasAltDaugavetProperty` over `RCLike 𝕜`. -/
theorem hasAltDaugavetProperty_iff_rank_one :
    HasAltDaugavetProperty 𝕜 X ↔
      Nontrivial X ∧
        ∀ T : X →L[𝕜] X,
          Module.finrank 𝕜 (LinearMap.range T.toLinearMap) = 1 →
            sSup (Set.range fun u : UnitSphereGroup 𝕜 ↦
              ‖ContinuousLinearMap.id 𝕜 X + (u : 𝕜) • T‖) = 1 + ‖T‖ := by
  constructor
  · intro hA
    refine ⟨HasAltDaugavetProperty.nontrivial (𝕜 := 𝕜) (X := X), fun T hrank ↦ ?_⟩
    have hfd : FiniteDimensional 𝕜 (LinearMap.range T.toLinearMap) :=
      FiniteDimensional.of_finrank_pos (by omega)
    let R_T : Submodule 𝕜 X := LinearMap.range T.toLinearMap
    have hm1 : Module.finrank 𝕜 R_T = 1 := hrank
    let b : Module.Basis (Fin 1) 𝕜 R_T :=
      (Module.finBasis 𝕜 R_T).reindex (finCongr hm1)
    let T_cod : X →L[𝕜] R_T := T.codRestrict R_T (fun x ↦ LinearMap.mem_range_self T.toLinearMap x)
    let f : StrongDual 𝕜 X := (b.coord 0).toContinuousLinearMap.comp T_cod
    have hTeq : T = f.smulRight (b 0 : X) := by
      ext x
      have hrepr : T_cod x = ∑ j : Fin 1, b.repr (T_cod x) j • b j := (b.sum_repr (T_cod x)).symm
      have hval : (T_cod x : X) = (b.repr (T_cod x) 0) • (b 0 : X) := by
        conv_lhs => rw [hrepr]
        simp
      exact hval
    rw [hTeq]
    exact hA.sSup_norm_id_add_smulRight f (b 0 : X)
  · rintro ⟨_, hrank1⟩
    refine ⟨fun f y ↦ ?_⟩
    by_cases hf : f = 0
    · subst hf
      have hz : (0 : StrongDual 𝕜 X).smulRight y = 0 := by ext; simp
      simp [hz]
    by_cases hy : y = 0
    · subst hy
      have hz : f.smulRight (0 : X) = 0 := by ext; simp
      simp [hz]
    let T : X →L[𝕜] X := f.smulRight y
    have hrange : LinearMap.range T.toLinearMap = Submodule.span 𝕜 {y} := by
      apply le_antisymm
      · rintro _ ⟨x, rfl⟩
        exact Submodule.smul_mem _ (f x) (Submodule.subset_span (Set.mem_singleton y))
      · rw [Submodule.span_singleton_le_iff_mem]
        have hex : ∃ x₀ : X, f x₀ ≠ 0 := by
          by_contra hall; push Not at hall
          exact hf (ContinuousLinearMap.ext hall)
        obtain ⟨x₀, hx₀⟩ := hex
        refine ⟨(f x₀)⁻¹ • x₀, ?_⟩
        change f ((f x₀)⁻¹ • x₀) • y = y
        rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hx₀, one_smul]
    have hfin : Module.finrank 𝕜 (LinearMap.range T.toLinearMap) = 1 := by
      rw [hrange, finrank_span_singleton hy]
    exact hrank1 T hfin

end AltNormed

/-- The one-dimensional space `𝕜` over `RCLike 𝕜` satisfies `HasAltDaugavetProperty 𝕜 𝕜`
(in sharp contrast to `PaperLib.Daugavet.not_hasDaugavetProperty_self`). -/
theorem hasAltDaugavetProperty_self (𝕜 : Type*) [RCLike 𝕜] : HasAltDaugavetProperty 𝕜 𝕜 := by
  rw [hasAltDaugavetProperty_iff_exists]
  intro f y
  let T : 𝕜 →L[𝕜] 𝕜 := f.smulRight y
  have hT_apply : ∀ x : 𝕜, T x = x * T 1 := fun x ↦ by
    conv_lhs => rw [← mul_one x, ← smul_eq_mul, T.map_smul, smul_eq_mul]
  have hT_norm : ‖T‖ = ‖T 1‖ := by
    apply le_antisymm
    · refine T.opNorm_le_bound (norm_nonneg (T 1)) fun x ↦ ?_
      rw [hT_apply x, norm_mul, mul_comm]
    · simpa using T.le_opNorm (1 : 𝕜)
  by_cases h0 : T 1 = 0
  · refine ⟨1, ?_⟩
    have hTz : T = 0 := ContinuousLinearMap.ext fun x ↦ by simp [hT_apply x, h0]
    change ‖ContinuousLinearMap.id 𝕜 𝕜 + (1 : 𝕜) • T‖ = 1 + ‖T‖
    simp [hTz, ContinuousLinearMap.norm_id]
  · have hpos : 0 < ‖T 1‖ := norm_pos_iff.mpr h0
    let u : UnitSphereGroup 𝕜 :=
      ⟨(‖T 1‖ : 𝕜) / T 1, by rw [norm_div, RCLike.norm_ofReal, abs_of_pos hpos, div_self hpos.ne']⟩
    refine ⟨u, ?_⟩
    apply le_antisymm
    · calc
        ‖ContinuousLinearMap.id 𝕜 𝕜 + (u : 𝕜) • T‖
            ≤ ‖ContinuousLinearMap.id 𝕜 𝕜‖ + ‖(u : 𝕜) • T‖ := norm_add_le _ _
        _ = 1 + ‖T‖ := by rw [ContinuousLinearMap.norm_id, norm_smul, u.norm_coe, one_mul]
    · have heval : (ContinuousLinearMap.id 𝕜 𝕜 + (u : 𝕜) • T) 1 = 1 + (‖T 1‖ : 𝕜) := by
        simp [u, div_mul_cancel₀ _ h0]
      have h1 : ‖(1 : 𝕜) + (‖T 1‖ : 𝕜)‖ = 1 + ‖T 1‖ := by
        have hcast : (1 : 𝕜) + (‖T 1‖ : 𝕜) = ((1 + ‖T 1‖ : ℝ) : 𝕜) := by push_cast; ring
        rw [hcast, RCLike.norm_ofReal, abs_of_pos (by linarith)]
      have hle := (ContinuousLinearMap.id 𝕜 𝕜 + (u : 𝕜) • T).le_opNorm (1 : 𝕜)
      rw [heval, h1, norm_one, mul_one, ← hT_norm] at hle
      exact hle

end Daugavet

namespace NormedSpace

/-! ### Section 2: Bonsall–Duncan Numerical-Range Identity and Numerical Index -/

section BonsallDuncan

variable (𝕜 : Type*) {X : Type*} [RCLike 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- The real-part spatial numerical supremum
$\sup \{ \mathrm{Re}\,f(T x) : \|x\| = 1,\; f \in J(x) \}$ of `T : X →L[𝕜] X`. -/
def reSpatialMax (T : X →L[𝕜] X) : ℝ :=
  sSup {r : ℝ | ∃ x : X, ‖x‖ = 1 ∧ ∃ f ∈ TauCeti.dualitySet 𝕜 x, RCLike.re (f (T x)) = r}

/-- Definitional unfolding of `PaperLib.NormedSpace.reSpatialMax`. -/
theorem reSpatialMax_def (T : X →L[𝕜] X) :
    reSpatialMax 𝕜 T =
      sSup {r : ℝ | ∃ x : X, ‖x‖ = 1 ∧ ∃ f ∈ TauCeti.dualitySet 𝕜 x, RCLike.re (f (T x)) = r} := by
  rfl

variable {𝕜}

private lemma bddAbove_reSpatialSet (T : X →L[𝕜] X) :
    BddAbove
      {r : ℝ | ∃ x : X, ‖x‖ = 1 ∧ ∃ f ∈ TauCeti.dualitySet 𝕜 x, RCLike.re (f (T x)) = r} := by
  refine ⟨‖T‖, ?_⟩
  rintro _ ⟨x, hx, f, hf, rfl⟩
  have hfn : ‖f‖ = 1 := (TauCeti.mem_dualitySet_iff.mp hf).2.trans hx
  calc
    RCLike.re (f (T x)) ≤ ‖f (T x)‖ := RCLike.re_le_norm _
    _ ≤ ‖f‖ * ‖T x‖ := f.le_opNorm (T x)
    _ ≤ 1 * (‖T‖ * 1) := by
        rw [hfn, one_mul]
        simpa [hx] using T.le_opNorm x
    _ = ‖T‖ := by ring

private lemma nonempty_reSpatialSet {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    [Nontrivial Y] (T : Y →L[𝕜] Y) :
    {r : ℝ |
      ∃ x : Y, ‖x‖ = 1 ∧ ∃ f ∈ TauCeti.dualitySet 𝕜 x, RCLike.re (f (T x)) = r}.Nonempty := by
  obtain ⟨v, hv⟩ := exists_ne (0 : Y)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let x : Y := ((‖v‖ : 𝕜)⁻¹) • v
  have hx : ‖x‖ = 1 := by
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hv_pos, inv_mul_cancel₀ hv_pos.ne']
  obtain ⟨f, hf⟩ := TauCeti.dualitySet_nonempty 𝕜 x
  exact ⟨RCLike.re (f (T x)), x, hx, f, hf, rfl⟩

private lemma re_le_reSpatialMax {T : X →L[𝕜] X} {x : X} (hx : ‖x‖ = 1)
    {f : StrongDual 𝕜 X} (hf : f ∈ TauCeti.dualitySet 𝕜 x) :
    RCLike.re (f (T x)) ≤ reSpatialMax 𝕜 T :=
  le_csSup (bddAbove_reSpatialSet T) ⟨x, hx, f, hf, rfl⟩

end BonsallDuncan

section BonsallDuncanNormed

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [Nontrivial X]

/-- **Bonsall–Duncan Daugavet Numerical-Range Theorem.** On a nontrivial normed `𝕜`-space `X`
(`RCLike 𝕜`), a bounded operator `T : X →L[𝕜] X` satisfies `‖Id + T‖ = 1 + ‖T‖` if and only if
`reSpatialMax 𝕜 T = ‖T‖`. -/
theorem norm_id_add_eq_one_add_norm_iff_reSpatialMax (T : X →L[𝕜] X) :
    ‖ContinuousLinearMap.id 𝕜 X + T‖ = 1 + ‖T‖ ↔ reSpatialMax 𝕜 T = ‖T‖ := by
  have hre_le : reSpatialMax 𝕜 T ≤ ‖T‖ := by
    refine csSup_le (nonempty_reSpatialSet T) ?_
    rintro _ ⟨x, hx, f, hf, rfl⟩
    have hfn : ‖f‖ = 1 := (TauCeti.mem_dualitySet_iff.mp hf).2.trans hx
    calc
      RCLike.re (f (T x)) ≤ ‖f (T x)‖ := RCLike.re_le_norm _
      _ ≤ ‖f‖ * ‖T x‖ := f.le_opNorm (T x)
      _ ≤ 1 * ‖T‖ := by rw [hfn, one_mul]; simpa [hx] using T.le_opNorm x
      _ = ‖T‖ := one_mul _
  have hid_le : ‖ContinuousLinearMap.id 𝕜 X + T‖ ≤ 1 + ‖T‖ := by
    calc
      ‖ContinuousLinearMap.id 𝕜 X + T‖ ≤ ‖ContinuousLinearMap.id 𝕜 X‖ + ‖T‖ := norm_add_le _ _
      _ = 1 + ‖T‖ := by rw [ContinuousLinearMap.norm_id]
  constructor
  · intro hIdT
    refine le_antisymm hre_le ?_
    by_contra hlt
    push Not at hlt
    let m : ℝ := reSpatialMax 𝕜 T
    have hlt_m : m < ‖T‖ := hlt
    let D : ℝ := ‖T‖ * (‖T‖ + |m|) + 1
    have hD_pos : 0 < D := by positivity
    let α : ℝ := min (1 / 2) (min (1 / (2 * (|m| + 1))) ((‖T‖ - m) / (2 * D)))
    have hα_pos : 0 < α := by
      refine lt_min (by norm_num) (lt_min ?_ ?_)
      · positivity
      · exact div_pos (by linarith) (by positivity)
    have hα_half : α ≤ 1 / 2 := min_le_left _ _
    have hα_m : α * m < 1 := by
      have hle1 : α ≤ 1 / (2 * (|m| + 1)) := (min_le_right _ _).trans (min_le_left _ _)
      have hm_abs : m ≤ |m| := le_abs_self m
      have hprod : α * (|m| + 1) ≤ 1 / 2 := by
        have hpos_m1 : 0 < |m| + 1 := by positivity
        calc
          α * (|m| + 1) ≤ (1 / (2 * (|m| + 1))) * (|m| + 1) :=
            mul_le_mul_of_nonneg_right hle1 hpos_m1.le
          _ = 1 / 2 := by field_simp [hpos_m1.ne']
      nlinarith [hα_pos]
    have h1_sub_pos : 0 < 1 - α * m := by linarith
    have hlower : ∀ z : X, (1 - α * m) * ‖z‖ ≤ ‖(ContinuousLinearMap.id 𝕜 X - (α : 𝕜) • T) z‖ := by
      intro z
      by_cases hz : z = 0
      · simp [hz]
      have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have hz_cast : (‖z‖ : 𝕜) ≠ 0 := by exact_mod_cast hz_pos.ne'
      let u : X := ((‖z‖ : 𝕜)⁻¹) • z
      have hu : ‖u‖ = 1 := by
        rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hz_pos, inv_mul_cancel₀ hz_pos.ne']
      obtain ⟨f, hf⟩ := TauCeti.dualitySet_nonempty 𝕜 u
      obtain ⟨hfu, hfn⟩ := TauCeti.mem_dualitySet_iff.mp hf
      rw [hu] at hfu hfn
      simp only [RCLike.ofReal_one, one_pow] at hfu
      have hre_u : RCLike.re (f (T u)) ≤ m := re_le_reSpatialMax hu hf
      have hu_bound : 1 - α * m ≤ ‖(ContinuousLinearMap.id 𝕜 X - (α : 𝕜) • T) u‖ := by
        calc
          1 - α * m ≤ 1 - α * RCLike.re (f (T u)) := by nlinarith
          _ = RCLike.re (f ((ContinuousLinearMap.id 𝕜 X - (α : 𝕜) • T) u)) := by
              simp [hfu]
          _ ≤ ‖f ((ContinuousLinearMap.id 𝕜 X - (α : 𝕜) • T) u)‖ := RCLike.re_le_norm _
          _ ≤ ‖f‖ * ‖(ContinuousLinearMap.id 𝕜 X - (α : 𝕜) • T) u‖ := f.le_opNorm _
          _ = ‖(ContinuousLinearMap.id 𝕜 X - (α : 𝕜) • T) u‖ := by rw [hfn, one_mul]
      have hz_u : (‖z‖ : 𝕜) • u = z := by simp [u, smul_smul, mul_inv_cancel₀ hz_cast]
      calc
        (1 - α * m) * ‖z‖ ≤ ‖(ContinuousLinearMap.id 𝕜 X - (α : 𝕜) • T) u‖ * ‖z‖ :=
          mul_le_mul_of_nonneg_right hu_bound hz_pos.le
        _ = ‖(‖z‖ : 𝕜) • (ContinuousLinearMap.id 𝕜 X - (α : 𝕜) • T) u‖ := by
          rw [norm_smul, RCLike.norm_ofReal, abs_of_pos hz_pos, mul_comm]
        _ = ‖(ContinuousLinearMap.id 𝕜 X - (α : 𝕜) • T) z‖ := by
          rw [← map_smul, hz_u]
    have hop_upper :
        (1 - α * m) * ‖ContinuousLinearMap.id 𝕜 X + (α : 𝕜) • T‖ ≤ 1 + α ^ 2 * ‖T‖ ^ 2 := by
      have hbound : ‖ContinuousLinearMap.id 𝕜 X + (α : 𝕜) • T‖ ≤
          (1 + α ^ 2 * ‖T‖ ^ 2) / (1 - α * m) := by
        refine (ContinuousLinearMap.id 𝕜 X + (α : 𝕜) • T).opNorm_le_bound
          (div_nonneg (by positivity) h1_sub_pos.le) fun x ↦ ?_
        rw [div_mul_eq_mul_div, le_div_iff₀ h1_sub_pos, mul_comm]
        have hstep := hlower ((ContinuousLinearMap.id 𝕜 X + (α : 𝕜) • T) x)
        have hprod_x :
            (ContinuousLinearMap.id 𝕜 X - (α : 𝕜) • T)
                ((ContinuousLinearMap.id 𝕜 X + (α : 𝕜) • T) x) =
              x - ((α ^ 2 : ℝ) : 𝕜) • T (T x) := by
          simp only [sub_apply, add_apply, ContinuousLinearMap.id_apply, smul_apply, map_add,
            map_smul]
          push_cast
          module
        rw [hprod_x] at hstep
        have htri : ‖x - ((α ^ 2 : ℝ) : 𝕜) • T (T x)‖ ≤ (1 + α ^ 2 * ‖T‖ ^ 2) * ‖x‖ := by
          calc
            ‖x - ((α ^ 2 : ℝ) : 𝕜) • T (T x)‖
                ≤ ‖x‖ + ‖((α ^ 2 : ℝ) : 𝕜) • T (T x)‖ := norm_sub_le _ _
            _ = ‖x‖ + α ^ 2 * ‖T (T x)‖ := by
                rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (sq_nonneg α)]
            _ ≤ ‖x‖ + α ^ 2 * (‖T‖ * (‖T‖ * ‖x‖)) := by
                gcongr
                exact (T.le_opNorm (T x)).trans
                  (mul_le_mul_of_nonneg_left (T.le_opNorm x) (norm_nonneg T))
            _ = (1 + α ^ 2 * ‖T‖ ^ 2) * ‖x‖ := by ring
        exact hstep.trans htri
      rw [mul_comm]
      exact (le_div_iff₀ h1_sub_pos).mp hbound
    have hop_lower : 1 + α * ‖T‖ ≤ ‖ContinuousLinearMap.id 𝕜 X + (α : 𝕜) • T‖ := by
      have hsplit : ContinuousLinearMap.id 𝕜 X + T =
          (ContinuousLinearMap.id 𝕜 X + (α : 𝕜) • T) + ((1 - α : ℝ) : 𝕜) • T := by
        ext x
        simp only [add_apply, ContinuousLinearMap.id_apply, smul_apply]
        rw [add_assoc, ← add_smul]
        congr 1
        have h1 : (α : 𝕜) + ((1 - α : ℝ) : 𝕜) = 1 := by push_cast; ring
        rw [h1, one_smul]
      have htri : 1 + ‖T‖ ≤ ‖ContinuousLinearMap.id 𝕜 X + (α : 𝕜) • T‖ + (1 - α) * ‖T‖ := by
        rw [← hIdT]
        calc
          ‖ContinuousLinearMap.id 𝕜 X + T‖
              ≤ ‖ContinuousLinearMap.id 𝕜 X + (α : 𝕜) • T‖ + ‖((1 - α : ℝ) : 𝕜) • T‖ := by
                conv_lhs => rw [hsplit]
                exact norm_add_le _ _
          _ = ‖ContinuousLinearMap.id 𝕜 X + (α : 𝕜) • T‖ + (1 - α) * ‖T‖ := by
                rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by linarith)]
      linarith
    have hcomb : (1 - α * m) * (1 + α * ‖T‖) ≤ 1 + α ^ 2 * ‖T‖ ^ 2 :=
      (mul_le_mul_of_nonneg_left hop_lower h1_sub_pos.le).trans hop_upper
    have hdiff : ‖T‖ - m ≤ α * ‖T‖ * (‖T‖ + m) := by nlinarith [hα_pos]
    have hα_D : α ≤ (‖T‖ - m) / (2 * D) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hstep_D : α * D ≤ (‖T‖ - m) / 2 := by
      calc
        α * D ≤ ((‖T‖ - m) / (2 * D)) * D := mul_le_mul_of_nonneg_right hα_D hD_pos.le
        _ = (‖T‖ - m) / 2 := by field_simp [hD_pos.ne']
    have hm_le_abs : m ≤ |m| := le_abs_self m
    have hTD : ‖T‖ * (‖T‖ + m) ≤ D := by
      dsimp [D]
      nlinarith [norm_nonneg T, abs_nonneg m]
    nlinarith [hα_pos]
  · intro hre_eq
    refine le_antisymm hid_le ?_
    by_contra hlt
    push Not at hlt
    let ε : ℝ := 1 + ‖T‖ - ‖ContinuousLinearMap.id 𝕜 X + T‖
    have : 0 < ε := sub_pos.mpr hlt
    have hlt_sup : reSpatialMax 𝕜 T - ε / 2 < reSpatialMax 𝕜 T := by linarith
    obtain ⟨r, ⟨x, hx, f, hf, rfl⟩, hr_gt⟩ :=
      exists_lt_of_lt_csSup (nonempty_reSpatialSet T) hlt_sup
    rw [hre_eq] at hr_gt
    obtain ⟨hfx, hfn⟩ := TauCeti.mem_dualitySet_iff.mp hf
    rw [hx] at hfx hfn
    simp only [RCLike.ofReal_one, one_pow] at hfx
    have heval : 1 + ‖T‖ - ε / 2 < ‖(ContinuousLinearMap.id 𝕜 X + T) x‖ := by
      calc
        1 + ‖T‖ - ε / 2 < 1 + RCLike.re (f (T x)) := by linarith
        _ = RCLike.re (f ((ContinuousLinearMap.id 𝕜 X + T) x)) := by simp [hfx]
        _ ≤ ‖f ((ContinuousLinearMap.id 𝕜 X + T) x)‖ := RCLike.re_le_norm _
        _ ≤ ‖f‖ * ‖(ContinuousLinearMap.id 𝕜 X + T) x‖ := f.le_opNorm _
        _ = ‖(ContinuousLinearMap.id 𝕜 X + T) x‖ := by rw [hfn, one_mul]
    have hle_op : ‖(ContinuousLinearMap.id 𝕜 X + T) x‖ ≤ ‖ContinuousLinearMap.id 𝕜 X + T‖ := by
      simpa [hx] using (ContinuousLinearMap.id 𝕜 X + T).le_opNorm x
    dsimp [ε] at heval
    linarith

/-- **Alternative Daugavet Equation and Spatial Numerical Radius Equivalence.** On a nontrivial
normed `𝕜`-space `X` (`RCLike 𝕜`), `T : X →L[𝕜] X` satisfies
$\sup_{\theta \in S_{\mathbb{K}}} \|\mathrm{Id}_X + \theta T\| = 1 + \|T\|$ if and only if
`spatialNumericalRadius 𝕜 T = ‖T‖`. -/
theorem sSup_norm_id_add_unitSphere_eq_iff_spatialNumericalRadius_eq (T : X →L[𝕜] X) :
    sSup (Set.range fun u : UnitSphereGroup 𝕜 ↦
      ‖ContinuousLinearMap.id 𝕜 X + (u : 𝕜) • T‖) = 1 + ‖T‖ ↔
      spatialNumericalRadius 𝕜 T = ‖T‖ := by
  constructor
  · intro hsup
    obtain ⟨u, hu⟩ := exists_unitSphereGroup_norm_id_add_eq_sSup T
    have hu_eq : ‖ContinuousLinearMap.id 𝕜 X + (u : 𝕜) • T‖ = 1 + ‖(u : 𝕜) • T‖ := by
      rw [norm_smul, u.norm_coe, one_mul, hu, hsup]
    have hre := (norm_id_add_eq_one_add_norm_iff_reSpatialMax ((u : 𝕜) • T)).mp hu_eq
    rw [norm_smul, u.norm_coe, one_mul] at hre
    refine le_antisymm (spatialNumericalRadius_le_norm T) ?_
    rw [← hre]
    refine csSup_le (nonempty_reSpatialSet ((u : 𝕜) • T)) ?_
    rintro _ ⟨x, hx, f, hf, rfl⟩
    calc
      RCLike.re (f (((u : 𝕜) • T) x))
          ≤ ‖f (((u : 𝕜) • T) x)‖ := RCLike.re_le_norm _
      _ = ‖f (T x)‖ := by
          rw [smul_apply, map_smul, smul_eq_mul, norm_mul, u.norm_coe, one_mul]
      _ ≤ spatialNumericalRadius 𝕜 T :=
          norm_le_spatialNumericalRadius ⟨x, hx, f, hf, rfl⟩
  · intro hv
    have hid_le :
        sSup (Set.range fun u : UnitSphereGroup 𝕜 ↦
          ‖ContinuousLinearMap.id 𝕜 X + (u : 𝕜) • T‖) ≤ 1 + ‖T‖ := by
      refine csSup_le ⟨_, 1, rfl⟩ ?_
      rintro _ ⟨u, rfl⟩
      calc
        ‖ContinuousLinearMap.id 𝕜 X + (u : 𝕜) • T‖
            ≤ ‖ContinuousLinearMap.id 𝕜 X‖ + ‖(u : 𝕜) • T‖ := norm_add_le _ _
        _ = 1 + ‖T‖ := by rw [ContinuousLinearMap.norm_id, norm_smul, u.norm_coe, one_mul]
    refine le_antisymm hid_le ?_
    by_cases hT0 : ‖T‖ = 0
    · have hTeq : T = 0 := norm_eq_zero.mp hT0
      subst hTeq
      rw [norm_zero, add_zero]
      have hmem : ‖ContinuousLinearMap.id 𝕜 X + ((1 : UnitSphereGroup 𝕜) : 𝕜) • (0 : X →L[𝕜] X)‖ ≤
          sSup (Set.range fun u : UnitSphereGroup 𝕜 ↦
            ‖ContinuousLinearMap.id 𝕜 X + (u : 𝕜) • (0 : X →L[𝕜] X)‖) :=
        le_csSup (bddAbove_range_norm_id_add_unitSphere 0) ⟨1, rfl⟩
      rw [smul_zero, add_zero, ContinuousLinearMap.norm_id] at hmem
      exact hmem
    have hT_pos : 0 < ‖T‖ := lt_of_le_of_ne (norm_nonneg T) (Ne.symm hT0)
    by_contra hlt
    push Not at hlt
    let ε : ℝ := 1 + ‖T‖ -
      sSup (Set.range fun u : UnitSphereGroup 𝕜 ↦ ‖ContinuousLinearMap.id 𝕜 X + (u : 𝕜) • T‖)
    have hε_pos : 0 < ε := sub_pos.mpr hlt
    have hne_nr : (norm '' spatialNumericalRange 𝕜 T).Nonempty := by
      obtain ⟨v, hv_ne⟩ := exists_ne (0 : X)
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
      let x : X := ((‖v‖ : 𝕜)⁻¹) • v
      have hx : ‖x‖ = 1 := by
        rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hv_pos, inv_mul_cancel₀ hv_pos.ne']
      obtain ⟨f, hf⟩ := TauCeti.dualitySet_nonempty 𝕜 x
      exact ⟨‖f (T x)‖, f (T x), ⟨x, hx, f, hf, rfl⟩, rfl⟩
    have hlt_nr : spatialNumericalRadius 𝕜 T - min (ε / 2) (‖T‖ / 2) <
        spatialNumericalRadius 𝕜 T := by
      linarith [lt_min (half_pos hε_pos) (half_pos hT_pos)]
    obtain ⟨r, ⟨z, ⟨x, hx, f, hf, rfl⟩, rfl⟩, hr_gt⟩ :=
      exists_lt_of_lt_csSup hne_nr hlt_nr
    rw [hv] at hr_gt
    have hz_pos : 0 < ‖f (T x)‖ := by linarith [min_le_right (ε / 2) (‖T‖ / 2)]
    have hz_ne : f (T x) ≠ 0 := norm_ne_zero_iff.mp hz_pos.ne'
    let u : UnitSphereGroup 𝕜 :=
      ⟨(‖f (T x)‖ : 𝕜) / f (T x),
        by rw [norm_div, RCLike.norm_ofReal, abs_of_pos hz_pos, div_self hz_pos.ne']⟩
    obtain ⟨hfx, hfn⟩ := TauCeti.mem_dualitySet_iff.mp hf
    rw [hx] at hfx hfn
    simp only [RCLike.ofReal_one, one_pow] at hfx
    have heval : 1 + ‖T‖ - ε / 2 < ‖(ContinuousLinearMap.id 𝕜 X + (u : 𝕜) • T) x‖ := by
      have heval_f :
          f ((ContinuousLinearMap.id 𝕜 X + (u : 𝕜) • T) x) = 1 + (‖f (T x)‖ : 𝕜) := by
        calc
          f (x + (u : 𝕜) • T x) = f x + (u : 𝕜) * f (T x) := by
            rw [map_add, map_smul, smul_eq_mul]
          _ = 1 + (‖f (T x)‖ : 𝕜) := by
            rw [hfx]
            congr 1
            exact div_mul_cancel₀ _ hz_ne
      calc
        1 + ‖T‖ - ε / 2 < 1 + ‖f (T x)‖ := by linarith [min_le_left (ε / 2) (‖T‖ / 2)]
        _ = RCLike.re (f ((ContinuousLinearMap.id 𝕜 X + (u : 𝕜) • T) x)) := by
            rw [heval_f]; simp
        _ ≤ ‖f ((ContinuousLinearMap.id 𝕜 X + (u : 𝕜) • T) x)‖ := RCLike.re_le_norm _
        _ ≤ ‖f‖ * ‖(ContinuousLinearMap.id 𝕜 X + (u : 𝕜) • T) x‖ := f.le_opNorm _
        _ = ‖(ContinuousLinearMap.id 𝕜 X + (u : 𝕜) • T) x‖ := by rw [hfn, one_mul]
    have hle_op : ‖(ContinuousLinearMap.id 𝕜 X + (u : 𝕜) • T) x‖ ≤
        ‖ContinuousLinearMap.id 𝕜 X + (u : 𝕜) • T‖ := by
      simpa [hx] using (ContinuousLinearMap.id 𝕜 X + (u : 𝕜) • T).le_opNorm x
    have hle_sup : ‖ContinuousLinearMap.id 𝕜 X + (u : 𝕜) • T‖ ≤
        sSup (Set.range fun v : UnitSphereGroup 𝕜 ↦ ‖ContinuousLinearMap.id 𝕜 X + (v : 𝕜) • T‖) :=
      le_csSup (bddAbove_range_norm_id_add_unitSphere T) ⟨u, rfl⟩
    dsimp [ε] at heval
    linarith

end BonsallDuncanNormed

section NumericalIndex

/-- The **numerical index** $n(X) = \inf \{v(T) : T \in \mathcal{L}_{\mathbb{K}}(X),\, \|T\| = 1\}$
of a seminormed `𝕜`-space `X` (`RCLike 𝕜`). -/
def numericalIndex (𝕜 X : Type*) [RCLike 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] : ℝ :=
  sInf {r : ℝ | ∃ T : X →L[𝕜] X, ‖T‖ = 1 ∧ spatialNumericalRadius 𝕜 T = r}

/-- Definitional unfolding of `PaperLib.NormedSpace.numericalIndex`. -/
theorem numericalIndex_def (𝕜 X : Type*) [RCLike 𝕜] [SeminormedAddCommGroup X]
    [NormedSpace 𝕜 X] :
    numericalIndex 𝕜 X =
      sInf {r : ℝ | ∃ T : X →L[𝕜] X, ‖T‖ = 1 ∧ spatialNumericalRadius 𝕜 T = r} := by
  rfl

section Normed

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- The numerical index of any normed space is nonnegative: `0 ≤ numericalIndex 𝕜 X`. -/
theorem numericalIndex_nonneg : 0 ≤ numericalIndex 𝕜 X := by
  rw [numericalIndex_def]
  exact Real.sInf_nonneg fun _ ⟨T, _, hT⟩ ↦ hT ▸ spatialNumericalRadius_nonneg T

/-- For any unit-norm operator `T : X →L[𝕜] X`, we have
`numericalIndex 𝕜 X ≤ spatialNumericalRadius 𝕜 T`. -/
theorem numericalIndex_le_of_norm_eq_one {T : X →L[𝕜] X} (hT : ‖T‖ = 1) :
    numericalIndex 𝕜 X ≤ spatialNumericalRadius 𝕜 T := by
  refine csInf_le ⟨0, fun _ ⟨S, _, hS⟩ ↦ hS ▸ spatialNumericalRadius_nonneg S⟩ ⟨T, hT, rfl⟩

private lemma spatialNumericalRadius_smul (c : 𝕜) (T : X →L[𝕜] X) :
    spatialNumericalRadius 𝕜 (c • T) = ‖c‖ * spatialNumericalRadius 𝕜 T := by
  by_cases hc : c = 0
  · subst hc
    have h0 : spatialNumericalRadius 𝕜 (0 : X →L[𝕜] X) ≤ 0 := by
      simpa using spatialNumericalRadius_le_norm (𝕜 := 𝕜) (0 : X →L[𝕜] X)
    rw [norm_zero, zero_smul, zero_mul]
    exact le_antisymm h0 (spatialNumericalRadius_nonneg 0)
  · have hpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    have hbound : ∀ (a : 𝕜) (S : X →L[𝕜] X),
        spatialNumericalRadius 𝕜 (a • S) ≤ ‖a‖ * spatialNumericalRadius 𝕜 S := fun a S ↦ by
      rw [spatialNumericalRadius_def]
      rcases (spatialNumericalRange 𝕜 (a • S)).eq_empty_or_nonempty with he | hne
      · simp [he, mul_nonneg (norm_nonneg a) (spatialNumericalRadius_nonneg S)]
      · refine csSup_le (hne.image norm) ?_
        rintro _ ⟨_, ⟨x, hx, f, hf, rfl⟩, rfl⟩
        rw [smul_apply, map_smul, smul_eq_mul, norm_mul]
        exact mul_le_mul_of_nonneg_left (norm_le_spatialNumericalRadius ⟨x, hx, f, hf, rfl⟩)
          (norm_nonneg a)
    refine le_antisymm (hbound c T) ?_
    have hinv := hbound c⁻¹ (c • T)
    rw [inv_smul_smul₀ hc, norm_inv] at hinv
    exact (le_inv_mul_iff₀ hpos).mp hinv

/-- Fundamental homogeneity bound: `numericalIndex 𝕜 X * ‖T‖ ≤ spatialNumericalRadius 𝕜 T` for all
bounded operators `T : X →L[𝕜] X`. -/
theorem numericalIndex_mul_norm_le_spatialNumericalRadius (T : X →L[𝕜] X) :
    numericalIndex 𝕜 X * ‖T‖ ≤ spatialNumericalRadius 𝕜 T := by
  by_cases hT0 : ‖T‖ = 0
  · rw [hT0, mul_zero]
    exact spatialNumericalRadius_nonneg T
  · have hT_pos : 0 < ‖T‖ := lt_of_le_of_ne (norm_nonneg T) (Ne.symm hT0)
    let S : X →L[𝕜] X := ((‖T‖ : 𝕜)⁻¹) • T
    have hS : ‖S‖ = 1 := by
      rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hT_pos, inv_mul_cancel₀ hT_pos.ne']
    have hle := numericalIndex_le_of_norm_eq_one hS
    rw [spatialNumericalRadius_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hT_pos] at hle
    rw [mul_comm]
    exact (le_inv_mul_iff₀ hT_pos).mp hle

/-- On any nontrivial normed `𝕜`-space `X`, `numericalIndex 𝕜 X ≤ 1`. -/
theorem numericalIndex_le_one [Nontrivial X] : numericalIndex 𝕜 X ≤ 1 := by
  have hid : ‖ContinuousLinearMap.id 𝕜 X‖ = 1 := ContinuousLinearMap.norm_id
  exact (numericalIndex_le_of_norm_eq_one hid).trans
    ((spatialNumericalRadius_le_norm (ContinuousLinearMap.id 𝕜 X)).trans_eq hid)

/-- Characterization of `numericalIndex 𝕜 X = 1` on a nontrivial normed space: every bounded
operator `T : X →L[𝕜] X` satisfies `spatialNumericalRadius 𝕜 T = ‖T‖`. -/
theorem numericalIndex_eq_one_iff [Nontrivial X] :
    numericalIndex 𝕜 X = 1 ↔ ∀ T : X →L[𝕜] X, spatialNumericalRadius 𝕜 T = ‖T‖ := by
  constructor
  · intro h1 T
    refine le_antisymm (spatialNumericalRadius_le_norm T) ?_
    have hle := numericalIndex_mul_norm_le_spatialNumericalRadius T
    rwa [h1, one_mul] at hle
  · intro hall
    refine le_antisymm numericalIndex_le_one ?_
    refine le_csInf ⟨1, ContinuousLinearMap.id 𝕜 X, ContinuousLinearMap.norm_id,
      (hall _).trans ContinuousLinearMap.norm_id⟩ ?_
    rintro _ ⟨T, hT1, rfl⟩
    rw [hall T, hT1]

/-- Every nontrivial normed space `X` over `RCLike 𝕜` with `numericalIndex 𝕜 X = 1` satisfies
`PaperLib.Daugavet.HasAltDaugavetProperty 𝕜 X`. -/
theorem hasAltDaugavetProperty_of_numericalIndex_eq_one [Nontrivial X]
    (h1 : numericalIndex 𝕜 X = 1) :
    Daugavet.HasAltDaugavetProperty 𝕜 X := by
  refine ⟨fun f y ↦ ?_⟩
  rw [sSup_norm_id_add_unitSphere_eq_iff_spatialNumericalRadius_eq]
  exact (numericalIndex_eq_one_iff.mp h1) (f.smulRight y)

end Normed

/-- The one-dimensional space `𝕜` over `RCLike 𝕜` has numerical index `1`. -/
@[simp]
theorem numericalIndex_self (𝕜 : Type*) [RCLike 𝕜] : numericalIndex 𝕜 𝕜 = 1 := by
  rw [numericalIndex_eq_one_iff]
  intro T
  rw [← sSup_norm_id_add_unitSphere_eq_iff_spatialNumericalRadius_eq]
  have hT_eq : T = ((ContinuousLinearMap.id 𝕜 𝕜).smulRight (T 1)) := by
    apply ContinuousLinearMap.ext
    intro x
    simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply]
    conv_lhs => rw [← mul_one x, ← smul_eq_mul, T.map_smul]
  rw [hT_eq]
  exact (Daugavet.hasAltDaugavetProperty_self 𝕜).sSup_norm_id_add_smulRight _ _

end NumericalIndex

/-! ### Section 3: Lush Normed Spaces and the Boyko–Kadets–Martín–Werner Theorem -/

section Lush

/-- A normed `𝕜`-space `X` (`RCLike 𝕜`, equipped with its underlying real vector space structure
for convex hulls) is **lush** if for all `x, y ∈ S_X` and `ε > 0`, there exists `yStar ∈ S_{X^*}`
such that `1 - ε < RCLike.re (yStar y)` and `x` lies within distance `ε` of
`convexHull ℝ (orbitSet (UnitSphereGroup 𝕜) {w ∈ closedBall 0 1 | 1 - ε < RCLike.re (yStar w)})`. -/
def IsLushSpace (𝕜 X : Type*) [RCLike 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedSpace ℝ X] : Prop :=
  ∀ x ∈ Metric.sphere (0 : X) 1, ∀ y ∈ Metric.sphere (0 : X) 1, ∀ ε : ℝ, 0 < ε →
    ∃ yStar ∈ Metric.sphere (0 : StrongDual 𝕜 X) 1,
      1 - ε < RCLike.re (yStar y) ∧
      ∃ z ∈ convexHull ℝ
        (orbitSet (UnitSphereGroup 𝕜)
          {w ∈ Metric.closedBall (0 : X) 1 | 1 - ε < RCLike.re (yStar w)}),
        ‖x - z‖ < ε

/-- Definitional unfolding of `PaperLib.NormedSpace.IsLushSpace`. -/
theorem isLushSpace_def (𝕜 X : Type*) [RCLike 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedSpace ℝ X] :
    IsLushSpace 𝕜 X =
      (∀ x ∈ Metric.sphere (0 : X) 1, ∀ y ∈ Metric.sphere (0 : X) 1, ∀ ε : ℝ, 0 < ε →
        ∃ yStar ∈ Metric.sphere (0 : StrongDual 𝕜 X) 1,
          1 - ε < RCLike.re (yStar y) ∧
          ∃ z ∈ convexHull ℝ
            (orbitSet (UnitSphereGroup 𝕜)
              {w ∈ Metric.closedBall (0 : X) 1 | 1 - ε < RCLike.re (yStar w)}),
            ‖x - z‖ < ε) := by
  rfl

/-- Equivalence characterization of `PaperLib.NormedSpace.IsLushSpace`. -/
theorem isLushSpace_iff {𝕜 X : Type*} [RCLike 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedSpace ℝ X] :
    IsLushSpace 𝕜 X ↔
      ∀ x ∈ Metric.sphere (0 : X) 1, ∀ y ∈ Metric.sphere (0 : X) 1, ∀ ε : ℝ, 0 < ε →
        ∃ yStar ∈ Metric.sphere (0 : StrongDual 𝕜 X) 1,
          1 - ε < RCLike.re (yStar y) ∧
          ∃ z ∈ convexHull ℝ
            (orbitSet (UnitSphereGroup 𝕜)
              {w ∈ Metric.closedBall (0 : X) 1 | 1 - ε < RCLike.re (yStar w)}),
            ‖x - z‖ < ε := by
  rfl

/-- **Boyko–Kadets–Martín–Werner Lush Numerical-Index Theorem.** Every nontrivial lush normed
`𝕜`-space (`RCLike 𝕜`) has numerical index `1`. -/
theorem IsLushSpace.numericalIndex_eq_one {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X]
    [Nontrivial X] (hlush : IsLushSpace 𝕜 X) :
    numericalIndex 𝕜 X = 1 := by
  rw [numericalIndex_eq_one_iff]
  intro T
  rw [← sSup_norm_id_add_unitSphere_eq_iff_spatialNumericalRadius_eq]
  have hid_le :
      sSup (Set.range fun u : UnitSphereGroup 𝕜 ↦
        ‖ContinuousLinearMap.id 𝕜 X + (u : 𝕜) • T‖) ≤ 1 + ‖T‖ := by
    refine csSup_le ⟨_, 1, rfl⟩ ?_
    rintro _ ⟨u, rfl⟩
    calc
      ‖ContinuousLinearMap.id 𝕜 X + (u : 𝕜) • T‖
          ≤ ‖ContinuousLinearMap.id 𝕜 X‖ + ‖(u : 𝕜) • T‖ := norm_add_le _ _
      _ = 1 + ‖T‖ := by rw [ContinuousLinearMap.norm_id, norm_smul, u.norm_coe, one_mul]
  refine le_antisymm hid_le ?_
  by_cases hT0 : ‖T‖ = 0
  · have hTeq : T = 0 := norm_eq_zero.mp hT0
    subst hTeq
    rw [norm_zero, add_zero]
    have hmem : ‖ContinuousLinearMap.id 𝕜 X + ((1 : UnitSphereGroup 𝕜) : 𝕜) • (0 : X →L[𝕜] X)‖ ≤
        sSup (Set.range fun u : UnitSphereGroup 𝕜 ↦
          ‖ContinuousLinearMap.id 𝕜 X + (u : 𝕜) • (0 : X →L[𝕜] X)‖) :=
      le_csSup (bddAbove_range_norm_id_add_unitSphere 0) ⟨1, rfl⟩
    rw [smul_zero, add_zero, ContinuousLinearMap.norm_id] at hmem
    exact hmem
  have hT_pos : 0 < ‖T‖ := lt_of_le_of_ne (norm_nonneg T) (Ne.symm hT0)
  by_contra hlt
  push Not at hlt
  let S₀ : X →L[𝕜] X := ((‖T‖ : 𝕜)⁻¹) • T
  have hS₀_norm : ‖S₀‖ = 1 := by
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hT_pos, inv_mul_cancel₀ hT_pos.ne']
  let η : ℝ := 1 + ‖T‖ -
    sSup (Set.range fun u : UnitSphereGroup 𝕜 ↦ ‖ContinuousLinearMap.id 𝕜 X + (u : 𝕜) • T‖)
  have hη_pos : 0 < η := sub_pos.mpr hlt
  let M : ℝ := max 1 ‖T‖
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖T‖)
  let ε : ℝ := min (1 / 4) (η / (10 * M))
  have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos hη_pos (by positivity))
  have hε_lt_half : ε < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have h1_sub_ε_pos : 0 < 1 - ε := by linarith
  have hex_x₀ : ∃ x₀ : X, ‖x₀‖ = 1 ∧ 1 - ε < ‖S₀ x₀‖ := by
    by_contra hall; push Not at hall
    have hle : ‖S₀‖ ≤ 1 - ε := by
      refine S₀.opNorm_le_bound h1_sub_ε_pos.le fun x ↦ ?_
      by_cases hx : x = 0
      · simp [hx]
      have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hx_cast : (‖x‖ : 𝕜) ≠ 0 := by exact_mod_cast hx_pos.ne'
      let u : X := ((‖x‖ : 𝕜)⁻¹) • x
      have hu : ‖u‖ = 1 := by
        rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hx_pos, inv_mul_cancel₀ hx_pos.ne']
      have hSu : ‖S₀ u‖ ≤ 1 - ε := hall u hu
      have hx_eq : x = (‖x‖ : 𝕜) • u := by simp [u, smul_smul, mul_inv_cancel₀ hx_cast]
      calc
        ‖S₀ x‖ = ‖x‖ * ‖S₀ u‖ := by
          conv_lhs => rw [hx_eq]
          rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos hx_pos]
        _ ≤ (1 - ε) * ‖x‖ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hSu hx_pos.le
    linarith [hS₀_norm]
  obtain ⟨x₀, hx₀, hS₀x₀⟩ := hex_x₀
  have hS₀x₀_pos : 0 < ‖S₀ x₀‖ := lt_trans h1_sub_ε_pos hS₀x₀
  let y₀ : X := ((‖S₀ x₀‖ : 𝕜)⁻¹) • S₀ x₀
  have hy₀ : ‖y₀‖ = 1 := by
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hS₀x₀_pos,
      inv_mul_cancel₀ hS₀x₀_pos.ne']
  obtain ⟨yStar, hyStar_sph, hyStar_y₀, z, hz_conv, hxz⟩ :=
    hlush x₀ (mem_sphere_zero_iff_norm.mpr hx₀) y₀ (mem_sphere_zero_iff_norm.mpr hy₀) ε hε_pos
  have hyStar_norm : ‖yStar‖ = 1 := mem_sphere_zero_iff_norm.mp hyStar_sph
  have hy₀_S₀x₀ : ‖y₀ - S₀ x₀‖ < ε := by
    have hS₀_le : ‖S₀ x₀‖ ≤ 1 := by simpa [hS₀_norm, hx₀] using S₀.le_opNorm x₀
    have hdiff : y₀ - S₀ x₀ = (((1 - ‖S₀ x₀‖ : ℝ) : 𝕜)) • y₀ := by
      have hcast : (‖S₀ x₀‖ : 𝕜) ≠ 0 := by exact_mod_cast hS₀x₀_pos.ne'
      have h1 : (‖S₀ x₀‖ : 𝕜) • y₀ = S₀ x₀ := by simp [y₀, smul_smul, mul_inv_cancel₀ hcast]
      calc
        y₀ - S₀ x₀ = (1 : 𝕜) • y₀ - (‖S₀ x₀‖ : 𝕜) • y₀ := by rw [one_smul, h1]
        _ = ((1 - ‖S₀ x₀‖ : ℝ) : 𝕜) • y₀ := by
          rw [← sub_smul]
          congr 1; push_cast; ring
    rw [hdiff, norm_smul, RCLike.norm_ofReal, hy₀, mul_one, abs_of_nonneg (by linarith)]
    linarith
  have hS₀z_close : ‖y₀ - S₀ z‖ < 2 * ε := by
    calc
      ‖y₀ - S₀ z‖ ≤ ‖y₀ - S₀ x₀‖ + ‖S₀ (x₀ - z)‖ := by
        rw [map_sub]; exact norm_sub_le_norm_sub_add_norm_sub y₀ (S₀ x₀) (S₀ z)
      _ ≤ ‖y₀ - S₀ x₀‖ + ‖S₀‖ * ‖x₀ - z‖ := add_le_add_right (S₀.le_opNorm _) _
      _ < ε + 1 * ε := by rw [hS₀_norm]; linarith
      _ = 2 * ε := by ring
  have hre_z : 1 - 3 * ε < RCLike.re (yStar (S₀ z)) := by
    have hdiff : ‖yStar (y₀ - S₀ z)‖ < 2 * ε := by
      calc
        ‖yStar (y₀ - S₀ z)‖ ≤ ‖yStar‖ * ‖y₀ - S₀ z‖ := yStar.le_opNorm _
        _ = ‖y₀ - S₀ z‖ := by rw [hyStar_norm, one_mul]
        _ < 2 * ε := hS₀z_close
    have hre_diff : RCLike.re (yStar y₀) - RCLike.re (yStar (S₀ z)) ≤ ‖yStar (y₀ - S₀ z)‖ := by
      rw [← map_sub, ← map_sub]
      exact RCLike.re_le_norm _
    linarith
  let K_orb : Set X :=
    orbitSet (UnitSphereGroup 𝕜)
      {w ∈ Metric.closedBall (0 : X) 1 | 1 - ε < RCLike.re (yStar w)}
  have hex_orb : ∃ q ∈ K_orb, 1 - 3 * ε < RCLike.re (yStar (S₀ q)) := by
    by_contra hall_le
    push Not at hall_le
    let φR : X →ₗ[ℝ] ℝ :=
      { toFun := fun v ↦ RCLike.re (yStar (S₀ v))
        map_add' := fun a b ↦ by simp
        map_smul' := fun r v ↦ by
          change RCLike.re (yStar (S₀ (r • v))) = r * RCLike.re (yStar (S₀ v))
          rw [← algebraMap_smul 𝕜 r v, S₀.map_smul, yStar.map_smul]
          exact RCLike.re_ofReal_mul r (yStar (S₀ v)) }
    have hconv_le : K_orb ⊆ {v : X | φR v ≤ 1 - 3 * ε} := fun q hq ↦ hall_le q hq
    have hhalf_conv : Convex ℝ {v : X | φR v ≤ 1 - 3 * ε} :=
      (convex_Iic (1 - 3 * ε)).linear_preimage φR
    have hz_le : φR z ≤ 1 - 3 * ε := convexHull_min hconv_le hhalf_conv hz_conv
    change RCLike.re (yStar (S₀ z)) ≤ 1 - 3 * ε at hz_le
    linarith
  obtain ⟨q, ⟨u, w, ⟨hw_ball, hw_re⟩, rfl⟩, hq_re⟩ := hex_orb
  rw [mem_closedBall_zero_iff] at hw_ball
  have hsum_w : 2 - 4 * ε < ‖w + (u : 𝕜) • S₀ w‖ := by
    have hlin : (u : 𝕜) • S₀ w = S₀ (u • w) := by
      rw [UnitSphereGroup.smul_def, map_smul]
    rw [hlin]
    calc
      2 - 4 * ε < RCLike.re (yStar w) + RCLike.re (yStar (S₀ (u • w))) := by linarith
      _ = RCLike.re (yStar (w + S₀ (u • w))) := by simp
      _ ≤ ‖yStar (w + S₀ (u • w))‖ := RCLike.re_le_norm _
      _ ≤ ‖yStar‖ * ‖w + S₀ (u • w)‖ := yStar.le_opNorm _
      _ = ‖w + S₀ (u • w)‖ := by rw [hyStar_norm, one_mul]
  have hTS₀ : (‖T‖ : 𝕜) • S₀ w = T w := by
    have hcast : (‖T‖ : 𝕜) ≠ 0 := by exact_mod_cast hT_pos.ne'
    dsimp [S₀]
    rw [smul_apply, smul_smul, mul_inv_cancel₀ hcast, one_smul]
  have hray : 1 + ‖T‖ - 4 * M * ε ≤ ‖w + (u : 𝕜) • T w‖ := by
    have hS₀w_le : ‖(u : 𝕜) • S₀ w‖ ≤ 1 := by
      rw [norm_smul, u.norm_coe, one_mul]
      calc
        ‖S₀ w‖ ≤ ‖S₀‖ * ‖w‖ := S₀.le_opNorm w
        _ ≤ 1 * 1 := by rw [hS₀_norm]; linarith
        _ = 1 := one_mul 1
    rcases le_total ‖T‖ 1 with hT1 | hT1
    · have hM1 : M = 1 := max_eq_left hT1
      have hsplit : w + (u : 𝕜) • S₀ w =
          (w + (u : 𝕜) • T w) + ((1 - ‖T‖ : ℝ) : 𝕜) • ((u : 𝕜) • S₀ w) := by
        rw [← hTS₀]
        have hc : ((1 - ‖T‖ : ℝ) : 𝕜) = 1 - (‖T‖ : 𝕜) := by push_cast; ring
        rw [hc]
        module
      have htri : ‖w + (u : 𝕜) • S₀ w‖ ≤ ‖w + (u : 𝕜) • T w‖ + (1 - ‖T‖) := by
        calc
          ‖w + (u : 𝕜) • S₀ w‖
              ≤ ‖w + (u : 𝕜) • T w‖ + ‖((1 - ‖T‖ : ℝ) : 𝕜) • ((u : 𝕜) • S₀ w)‖ := by
                conv_lhs => rw [hsplit]
                exact norm_add_le _ _
          _ = ‖w + (u : 𝕜) • T w‖ + (1 - ‖T‖) * ‖(u : 𝕜) • S₀ w‖ := by
                rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by linarith)]
          _ ≤ ‖w + (u : 𝕜) • T w‖ + (1 - ‖T‖) := by nlinarith
      rw [hM1]; linarith
    · have hMT : M = ‖T‖ := max_eq_right hT1
      have hsplit : (‖T‖ : 𝕜) • (w + (u : 𝕜) • S₀ w) =
          (((‖T‖ - 1 : ℝ) : 𝕜) • w) + (w + (u : 𝕜) • T w) := by
        rw [← hTS₀]
        have hc : ((‖T‖ - 1 : ℝ) : 𝕜) = (‖T‖ : 𝕜) - 1 := by push_cast; ring
        rw [hc]
        module
      have htri : ‖T‖ * ‖w + (u : 𝕜) • S₀ w‖ ≤ (‖T‖ - 1) + ‖w + (u : 𝕜) • T w‖ := by
        calc
          ‖T‖ * ‖w + (u : 𝕜) • S₀ w‖ = ‖(‖T‖ : 𝕜) • (w + (u : 𝕜) • S₀ w)‖ := by
            rw [norm_smul, RCLike.norm_ofReal, abs_of_pos hT_pos]
          _ ≤ ‖((‖T‖ - 1 : ℝ) : 𝕜) • w‖ + ‖w + (u : 𝕜) • T w‖ := by
            conv_lhs => rw [hsplit]
            exact norm_add_le _ _
          _ = (‖T‖ - 1) * ‖w‖ + ‖w + (u : 𝕜) • T w‖ := by
            rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by linarith)]
          _ ≤ (‖T‖ - 1) + ‖w + (u : 𝕜) • T w‖ := by nlinarith
      have hmul : ‖T‖ * (2 - 4 * ε) < ‖T‖ * ‖w + (u : 𝕜) • S₀ w‖ :=
        mul_lt_mul_of_pos_left hsum_w hT_pos
      rw [hMT]; linarith
  have h4Mε : 4 * M * ε ≤ (2 / 5 : ℝ) * η := by
    have hε_le : ε ≤ η / (10 * M) := min_le_right _ _
    calc
      4 * M * ε ≤ 4 * M * (η / (10 * M)) :=
        mul_le_mul_of_nonneg_left hε_le (by positivity)
      _ = (2 / 5 : ℝ) * η := by field_simp [hM_pos.ne']; ring
  have hop_u : ‖w + (u : 𝕜) • T w‖ ≤ ‖ContinuousLinearMap.id 𝕜 X + (u : 𝕜) • T‖ := by
    calc
      ‖(ContinuousLinearMap.id 𝕜 X + (u : 𝕜) • T) w‖
          ≤ ‖ContinuousLinearMap.id 𝕜 X + (u : 𝕜) • T‖ * ‖w‖ :=
            (ContinuousLinearMap.id 𝕜 X + (u : 𝕜) • T).le_opNorm w
      _ ≤ ‖ContinuousLinearMap.id 𝕜 X + (u : 𝕜) • T‖ * 1 :=
            mul_le_mul_of_nonneg_left hw_ball (norm_nonneg _)
      _ = ‖ContinuousLinearMap.id 𝕜 X + (u : 𝕜) • T‖ := mul_one _
  have hle_sup : ‖ContinuousLinearMap.id 𝕜 X + (u : 𝕜) • T‖ ≤
      sSup (Set.range fun v : UnitSphereGroup 𝕜 ↦ ‖ContinuousLinearMap.id 𝕜 X + (v : 𝕜) • T‖) :=
    le_csSup (bddAbove_range_norm_id_add_unitSphere T) ⟨u, rfl⟩
  dsimp [η] at h4Mε
  linarith

end Lush

end NormedSpace

end PaperLib
