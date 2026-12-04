module

public import PaperLib.RepresentationTheory.ProjectiveRepresentation.RegularElement
public import PaperLib.RepresentationTheory.ProjectiveRepresentation.Submodule
public import Mathlib.LinearAlgebra.Trace

import PaperLib.RepresentationTheory.ProjectiveRepresentation.Abelian

/-!
# Projective Characters, Non-Regular Vanishing, and Schur's Determinant Bound

Building on `PaperLib.RepresentationTheory.ProjectiveRepresentation.Submodule` and
`PaperLib.RepresentationTheory.ProjectiveRepresentation.RegularElement`, this module develops
the character theory and determinant cohomology bounds for projective representations on finite
free modules.

1. **Projective characters and algebraic identities**:
   `ProjectiveRepresentation.projectiveCharacter` evaluates `LinearMap.trace k V` at
   `ρ g : V →ₗ[k] V`. We establish identity evaluation
   `TauCeti.IsProjectiveRep.projectiveCharacter_one`, similarity invariance
   `ProjectiveRepresentation.projectiveCharacter_eq_of_projectiveLinearEquiv` and
   `ProjectiveRepresentation.projectiveCharacter_eq_of_isLinearlyProjectiveEquiv`, unit-scalar
   rescaling `ProjectiveRepresentation.projectiveCharacter_rescale`, direct-sum additivity
   `ProjectiveRepresentation.projectiveCharacter_prod`, Kronecker tensor-product multiplicativity
   `ProjectiveRepresentation.projectiveCharacter_tensorProduct`, and contragredient dual trace
   formulas `ProjectiveRepresentation.projectiveCharacter_dualProjectiveRep` and
   `TauCeti.IsProjectiveRep.projectiveCharacter_dualProjectiveRep`.
2. **Twisted conjugation law and non-regular vanishing**:
   for a group `G`, `TauCeti.IsProjectiveRep.conj_eq_twistedConjScalar_smul` proves
   `(ρ x).conj (ρ g) = twistedConjScalar α x g • ρ (x * g * x⁻¹)` over any commutative semiring,
   yielding `TauCeti.IsProjectiveRep.twistedConjScalar_mul_projectiveCharacter_conj` and vanishing
   on non-$\alpha$-regular elements
   `TauCeti.IsProjectiveRep.projectiveCharacter_eq_zero_of_not_isAlphaRegular` over integral
   domains.
3. **Schur's determinant bound and coprime-rank linearizability**:
   `TauCeti.IsProjectiveRep.det_one` and `TauCeti.IsProjectiveRep.det_mul` show that
   `g ↦ (ρ g).det` exhibits `α ^ Module.finrank k V` as a multiplicative `2`-coboundary.
   Consequently, `TauCeti.IsProjectiveRep.finrank_nsmul_cohomologyClass_eq_zero` annihilates
   `hρ.cohomologyClass` by `Module.finrank k V` in `schurMultiplier k G`, implying order
   divisibility `TauCeti.IsProjectiveRep.addOrderOf_cohomologyClass_dvd_finrank`, rank-`1`
   triviality, coprime torsion triviality (both `ℤ` and `ℕ`), finite-group torsion
   `ProjectiveRepresentation.card_nsmul_schurMultiplier_eq_zero`, coprime-rank linearizability
   `TauCeti.IsProjectiveRep.exists_monoidHom_of_coprime_card`, and unimodular root-of-unity
   rescaling `TauCeti.IsProjectiveRep.exists_rescale_det_eq_one` over algebraically closed fields.
4. **Concrete examples**: projective representations on `ℚ × ℚ` demonstrating nonzero identity
   character alongside non-$\alpha$-regular vanishing on the Klein four-group, paired with
   coprime-rank linearizability on `Multiplicative (ZMod 3)` versus nontrivial `2`-torsion in
   rank `2` on the Klein four-group.

## Main declarations

* `ProjectiveRepresentation.projectiveCharacter`,
  `ProjectiveRepresentation.projectiveCharacter_def`,
  `ProjectiveRepresentation.projectiveCharacter_trivial_monoidHom_one`,
  `ProjectiveRepresentation.projectiveCharacter_rescale`,
  `ProjectiveRepresentation.projectiveCharacter_eq_of_projectiveLinearEquiv`,
  `ProjectiveRepresentation.projectiveCharacter_eq_of_isLinearlyProjectiveEquiv`,
  `TauCeti.IsProjectiveRep.projectiveCharacter_one`,
  `ProjectiveRepresentation.projectiveCharacter_prod`,
  `ProjectiveRepresentation.projectiveCharacter_tensorProduct`,
  `ProjectiveRepresentation.projectiveCharacter_dualProjectiveRep`,
  `TauCeti.IsProjectiveRep.projectiveCharacter_dualProjectiveRep`.
* `TauCeti.IsProjectiveRep.conj_eq_twistedConjScalar_smul`,
  `TauCeti.IsProjectiveRep.twistedConjScalar_mul_projectiveCharacter_conj`,
  `TauCeti.IsProjectiveRep.projectiveCharacter_eq_zero_of_not_isAlphaRegular`.
* `TauCeti.IsProjectiveRep.det_one`, `TauCeti.IsProjectiveRep.det_toLinearMap_one`,
  `TauCeti.IsProjectiveRep.det_mul`, `TauCeti.IsProjectiveRep.det_toLinearMap_mul`,
  `ProjectiveRepresentation.card_nsmul_schurMultiplier_eq_zero`,
  `TauCeti.IsProjectiveRep.finrank_nsmul_cohomologyClass_eq_zero`,
  `TauCeti.IsProjectiveRep.addOrderOf_cohomologyClass_dvd_finrank`,
  `TauCeti.IsProjectiveRep.addOrderOf_cohomologyClass_ne_zero`,
  `TauCeti.IsProjectiveRep.cohomologyClass_eq_zero_of_finrank_eq_one`,
  `TauCeti.IsProjectiveRep.exists_monoidHom_of_finrank_eq_one`,
  `TauCeti.IsProjectiveRep.cohomologyClass_eq_zero_of_zsmul_eq_zero`,
  `TauCeti.IsProjectiveRep.exists_monoidHom_of_zsmul_eq_zero`,
  `TauCeti.IsProjectiveRep.cohomologyClass_eq_zero_of_nsmul_eq_zero`,
  `TauCeti.IsProjectiveRep.exists_monoidHom_of_nsmul_eq_zero`,
  `TauCeti.IsProjectiveRep.cohomologyClass_eq_zero_of_coprime_card`,
  `TauCeti.IsProjectiveRep.exists_monoidHom_of_coprime_card`,
  `TauCeti.IsProjectiveRep.exists_rescale_det_eq_one`.
* `ProjectiveRepresentation.exists_nontrivial_projectiveCharacter_vanishing`,
  `ProjectiveRepresentation.exists_nontrivial_coprime_linearizable_and_rank_two_torsion`.
-/

public section

/-! ### 1. Projective Characters and Algebraic Character Identities -/

namespace ProjectiveRepresentation

open TauCeti

section ProjectiveCharacterDef

variable {k G V V₁ V₂ : Type*} [CommSemiring k] [AddCommMonoid V] [Module k V]
  [AddCommMonoid V₁] [Module k V₁] [AddCommMonoid V₂] [Module k V₂]

/-- The **projective character** `χ_ρ : G → k` of a projective lift `ρ : G → V ≃ₗ[k] V`, sending
each element `g : G` to the `k`-linear trace `LinearMap.trace k V (ρ g : V →ₗ[k] V)`. -/
noncomputable def projectiveCharacter (ρ : G → V ≃ₗ[k] V) (g : G) : k :=
  LinearMap.trace k V (ρ g : V →ₗ[k] V)

/-- Definitional unfolding of `ProjectiveRepresentation.projectiveCharacter`. -/
theorem projectiveCharacter_def (ρ : G → V ≃ₗ[k] V) (g : G) :
    projectiveCharacter ρ g = LinearMap.trace k V (ρ g : V →ₗ[k] V) := (rfl)

/-- Rescaling a projective lift `ρ` by units `c : G → kˣ` multiplies its projective character at
`g` by `(c g : k)`. -/
@[simp]
theorem projectiveCharacter_rescale (ρ : G → V ≃ₗ[k] V) (c : G → kˣ) (g : G) :
    projectiveCharacter (fun h ↦ (ρ h).trans (LinearEquiv.smulOfUnit (c h))) g =
      (c g : k) * projectiveCharacter ρ g := by
  have hmap : (((ρ g).trans (LinearEquiv.smulOfUnit (c g)) : V ≃ₗ[k] V) : V →ₗ[k] V) =
      (c g : k) • (ρ g : V →ₗ[k] V) := by
    ext v; simp [LinearEquiv.smulOfUnit_apply]
  rw [projectiveCharacter_def, hmap, map_smul, smul_eq_mul, ← projectiveCharacter_def]

private theorem trace_conj_commSemiring (e : V₁ ≃ₗ[k] V₂) (f : V₁ →ₗ[k] V₁) :
    LinearMap.trace k V₂ (e.conj f) = LinearMap.trace k V₁ f := by
  classical
  by_cases hV₁ : ∃ s : Finset V₁, Nonempty (Module.Basis s k V₁)
  · obtain ⟨s, ⟨b⟩⟩ := hV₁
    let b₂ : Module.Basis s k V₂ := b.map e
    rw [LinearMap.trace_eq_matrix_trace k b, LinearMap.trace_eq_matrix_trace k b₂]
    have hmat : LinearMap.toMatrix b₂ b₂ (e.conj f) = LinearMap.toMatrix b b f := by
      ext i j
      simp [b₂, LinearMap.toMatrix_apply, LinearEquiv.conj_apply]
    rw [hmat]
  · have hV₂ : ¬ ∃ t : Finset V₂, Nonempty (Module.Basis t k V₂) := by
      rintro ⟨t, ⟨b⟩⟩
      exact hV₁ ⟨t.image e.symm, ⟨(b.map e.symm).reindex
        ((e.symm.toEquiv.image t).trans (Set.equivOfEq Finset.coe_image.symm))⟩⟩
    rw [LinearMap.trace, LinearMap.trace, dite_eq_right hV₂, dite_eq_right hV₁,
      LinearMap.zero_apply, LinearMap.zero_apply]

/-- A `k`-linear intertwining isomorphism `ProjectiveLinearEquiv ρ₁ ρ₂` preserves the projective
character at every element `g : G` over any commutative semiring `k`. -/
theorem projectiveCharacter_eq_of_projectiveLinearEquiv {ρ₁ : G → V₁ ≃ₗ[k] V₁}
    {ρ₂ : G → V₂ ≃ₗ[k] V₂} (e : ProjectiveLinearEquiv ρ₁ ρ₂) (g : G) :
    projectiveCharacter ρ₁ g = projectiveCharacter ρ₂ g := by
  have hconj : e.toLinearEquiv.conj (ρ₁ g : V₁ →ₗ[k] V₁) = (ρ₂ g : V₂ →ₗ[k] V₂) := by
    ext y
    rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.coe_coe, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
      ← ProjectiveLinearEquiv.toLinearEquiv_symm, ProjectiveLinearEquiv.coe_toLinearEquiv,
      ProjectiveLinearEquiv.coe_toLinearEquiv, e.map_apply, e.apply_symm_apply]
  rw [projectiveCharacter_def, projectiveCharacter_def, ← hconj, trace_conj_commSemiring]

/-- Linearly equivalent projective lifts `IsLinearlyProjectiveEquiv ρ₁ ρ₂` have identical projective
character functions `G → k` over any commutative semiring `k`. -/
theorem projectiveCharacter_eq_of_isLinearlyProjectiveEquiv {ρ₁ : G → V₁ ≃ₗ[k] V₁}
    {ρ₂ : G → V₂ ≃ₗ[k] V₂} (h : IsLinearlyProjectiveEquiv ρ₁ ρ₂) :
    projectiveCharacter ρ₁ = projectiveCharacter ρ₂ :=
  let ⟨e⟩ := isLinearlyProjectiveEquiv_iff.mp h
  funext (projectiveCharacter_eq_of_projectiveLinearEquiv e)

end ProjectiveCharacterDef

section ProjectiveCharacterCommRing

variable {k G V V₁ V₂ : Type*} [CommRing k]
  [AddCommGroup V] [Module k V] [Module.Free k V] [Module.Finite k V]
  [AddCommGroup V₁] [Module k V₁] [Module.Free k V₁] [Module.Finite k V₁]
  [AddCommGroup V₂] [Module k V₂] [Module.Free k V₂] [Module.Finite k V₂]

/-- Direct-sum (product) additivity of projective characters on finite free `k`-modules. -/
@[simp]
theorem projectiveCharacter_prod (ρ₁ : G → V₁ ≃ₗ[k] V₁) (ρ₂ : G → V₂ ≃ₗ[k] V₂) (g : G) :
    projectiveCharacter (fun h ↦ LinearEquiv.prodCongr (ρ₁ h) (ρ₂ h)) g =
      projectiveCharacter ρ₁ g + projectiveCharacter ρ₂ g := by
  have hmap : ((LinearEquiv.prodCongr (ρ₁ g) (ρ₂ g) : (V₁ × V₂) ≃ₗ[k] (V₁ × V₂)) :
      (V₁ × V₂) →ₗ[k] (V₁ × V₂)) = LinearMap.prodMap (ρ₁ g : V₁ →ₗ[k] V₁) (ρ₂ g : V₂ →ₗ[k] V₂) :=
    rfl
  rw [projectiveCharacter_def, hmap, LinearMap.trace_prodMap', ← projectiveCharacter_def,
    ← projectiveCharacter_def]

/-- Tensor-product multiplicativity of projective characters on finite free `k`-modules. -/
@[simp]
theorem projectiveCharacter_tensorProduct (ρ₁ : G → V₁ ≃ₗ[k] V₁) (ρ₂ : G → V₂ ≃ₗ[k] V₂)
    (g : G) :
    projectiveCharacter (fun h ↦ TensorProduct.congr (ρ₁ h) (ρ₂ h)) g =
      projectiveCharacter ρ₁ g * projectiveCharacter ρ₂ g := by
  rw [projectiveCharacter_def, TensorProduct.toLinearMap_congr, LinearMap.trace_tensorProduct',
    ← projectiveCharacter_def, ← projectiveCharacter_def]

/-- On a finite free `k`-module `V`, the projective character of the contragredient dual lift
`dualProjectiveRep ρ` at `g` equals the trace of `(ρ g).symm`. -/
@[simp]
theorem projectiveCharacter_dualProjectiveRep (ρ : G → V ≃ₗ[k] V) (g : G) :
    projectiveCharacter (dualProjectiveRep ρ) g =
      LinearMap.trace k V ((ρ g).symm : V →ₗ[k] V) := by
  have hmap : ((dualProjectiveRep ρ g : Module.Dual k V ≃ₗ[k] Module.Dual k V) :
      Module.Dual k V →ₗ[k] Module.Dual k V) =
      Module.Dual.transpose (R := k) ((ρ g).symm : V →ₗ[k] V) := by
    ext φ v
    rw [LinearEquiv.coe_coe, dualProjectiveRep_apply, Module.Dual.transpose_apply,
      LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [projectiveCharacter_def, hmap, LinearMap.trace_transpose']

end ProjectiveCharacterCommRing

end ProjectiveRepresentation

namespace TauCeti.IsProjectiveRep

open TauCeti ProjectiveRepresentation

section ProjectiveCharacterCommRing

variable {k G V : Type*} [CommRing k]
  [AddCommGroup V] [Module k V] [Module.Free k V] [Module.Finite k V]

/-- On a finite free `k`-module `V` over a commutative ring `k`, the projective character of a
projective representation `ρ` of a monoid `G` evaluates at `1` to `(Module.finrank k V : k)`. -/
theorem projectiveCharacter_one [Monoid G] {ρ : G → V ≃ₗ[k] V}
    {α : G → G → kˣ} (hρ : IsProjectiveRep ρ α) :
    projectiveCharacter ρ 1 = (Module.finrank k V : k) := by
  rw [projectiveCharacter_def, hρ.map_one, LinearEquiv.one_eq_refl, LinearEquiv.refl_toLinearMap,
    LinearMap.trace_id]

/-- For a projective representation of a group `G` on a finite free `k`-module `V`, the projective
character of `dualProjectiveRep ρ` at `g` equals `(α g⁻¹ g)⁻¹ * projectiveCharacter ρ g⁻¹`. -/
theorem projectiveCharacter_dualProjectiveRep [Group G] {ρ : G → V ≃ₗ[k] V}
    {α : G → G → kˣ} (hρ : IsProjectiveRep ρ α) (g : G) :
    projectiveCharacter (dualProjectiveRep ρ) g =
      (((α g⁻¹ g)⁻¹ : kˣ) : k) * projectiveCharacter ρ g⁻¹ := by
  have hsymm : ((ρ g).symm : V →ₗ[k] V) = (((α g⁻¹ g)⁻¹ : kˣ) : k) • (ρ g⁻¹ : V →ₗ[k] V) :=
    LinearMap.ext (hρ.symm_apply g)
  rw [ProjectiveRepresentation.projectiveCharacter_dualProjectiveRep, hsymm, map_smul, smul_eq_mul,
    ← projectiveCharacter_def]

end ProjectiveCharacterCommRing

end TauCeti.IsProjectiveRep

namespace ProjectiveRepresentation

open TauCeti

/-- For an ordinary linear representation `π : G →* (V ≃ₗ[k] V)` on a finite free `k`-module `V`,
its projective character at `1` equals `(Module.finrank k V : k)`. -/
@[simp]
theorem projectiveCharacter_trivial_monoidHom_one {k G V : Type*} [CommRing k] [Monoid G]
    [AddCommGroup V] [Module k V] [Module.Free k V] [Module.Finite k V]
    (π : G →* (V ≃ₗ[k] V)) :
    projectiveCharacter (⇑π) 1 = (Module.finrank k V : k) :=
  (IsProjectiveRep.of_monoidHom π).projectiveCharacter_one

end ProjectiveRepresentation

/-! ### 2. Twisted Conjugation Law and Vanishing on Non-$\alpha$-Regular Elements -/

namespace TauCeti.IsProjectiveRep

open TauCeti ProjectiveRepresentation

section TwistedConjugationCharacter

variable {k G V : Type*} [CommSemiring k] [Group G] [AddCommMonoid V] [Module k V]
  {ρ : G → V ≃ₗ[k] V} {α : G → G → kˣ}

/-- **Operator twisted conjugation law.** For a projective representation `ρ` of a group `G` with
factor set `α`, conjugating `ρ g` by `ρ x` scales `ρ (x * g * x⁻¹)` by `twistedConjScalar α x g`. -/
theorem conj_eq_twistedConjScalar_smul (hρ : IsProjectiveRep ρ α) (x g : G) :
    (ρ x).conj (ρ g : V →ₗ[k] V) =
      (twistedConjScalar α x g : k) • (ρ (x * g * x⁻¹) : V →ₗ[k] V) := by
  let := hρ.isFactorSet
  have hunit := congrArg hρ.toAlgHom
    (TwistedMonoidAlgebra.ofUnit_conj_of (k := k) (α := α) x g)
  rw [map_mul, map_mul, map_smul, TwistedMonoidAlgebra.val_ofUnit,
    TwistedMonoidAlgebra.val_inv_ofUnit, map_smul, hρ.toAlgHom_of, hρ.toAlgHom_of,
    hρ.toAlgHom_of, hρ.toAlgHom_of] at hunit
  have hsymm : ((ρ x).symm : V →ₗ[k] V) = (((α x x⁻¹)⁻¹ : kˣ) : k) • (ρ x⁻¹ : V →ₗ[k] V) :=
    LinearMap.ext fun v ↦ by
      rw [LinearEquiv.coe_coe, hρ.symm_apply, IsFactorSet.apply_inv_eq_inv_apply α x]
      rfl
  rw [LinearEquiv.conj_apply, hsymm, ← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp]
  exact hunit

/-- **Twisted conjugation law for projective characters.** For any projective representation `ρ` of
a group `G` with factor set `α` over a commutative semiring `k`,
`(twistedConjScalar α x g : k) * projectiveCharacter ρ (x * g * x⁻¹) = projectiveCharacter ρ g`. -/
theorem twistedConjScalar_mul_projectiveCharacter_conj (hρ : IsProjectiveRep ρ α)
    (x g : G) :
    (twistedConjScalar α x g : k) * projectiveCharacter ρ (x * g * x⁻¹) =
      projectiveCharacter ρ g := by
  have htr := congrArg (LinearMap.trace k V) (hρ.conj_eq_twistedConjScalar_smul x g)
  rw [trace_conj_commSemiring, map_smul, smul_eq_mul, ← projectiveCharacter_def,
    ← projectiveCharacter_def] at htr
  exact htr.symm

end TwistedConjugationCharacter

section NonRegularVanishing

variable {k G V : Type*} [CommRing k] [IsDomain k] [Group G] [AddCommMonoid V] [Module k V]
  {ρ : G → V ≃ₗ[k] V} {α : G → G → kˣ}

/-- **Character vanishing on non-$\alpha$-regular elements.** Over an integral domain `k`, the
projective character of any projective representation of a group `G` with factor set `α` vanishes
at every element `g : G` that is not $\alpha$-regular. -/
theorem projectiveCharacter_eq_zero_of_not_isAlphaRegular
    (hρ : IsProjectiveRep ρ α) {g : G} (hg : ¬ IsAlphaRegular α g) :
    projectiveCharacter ρ g = 0 := by
  let := hρ.isFactorSet
  rw [isAlphaRegular_iff_twistedConjScalar_eq_one] at hg
  push Not at hg
  obtain ⟨x, hx, hscalar⟩ := hg
  have hxg : x * g * x⁻¹ = g := by
    rw [Subgroup.mem_centralizer_singleton_iff.mp hx, mul_inv_cancel_right]
  have hconj := hρ.twistedConjScalar_mul_projectiveCharacter_conj x g
  rw [hxg] at hconj
  have hsub : ((twistedConjScalar α x g : k) - 1) * projectiveCharacter ρ g = 0 := by
    rw [sub_mul, one_mul, hconj, sub_self]
  refine (mul_eq_zero.mp hsub).resolve_left fun hzero ↦ hscalar (Units.ext ?_)
  exact sub_eq_zero.mp hzero

end NonRegularVanishing

/-! ### 3. Schur's Determinant Bound, Coprime-Rank Linearizability, and Unimodular Rescaling -/

section DeterminantOne

variable {k G V : Type*} [CommRing k] [Monoid G] [AddCommGroup V] [Module k V]
  {ρ : G → V ≃ₗ[k] V} {α : G → G → kˣ}

/-- The unit determinant `(ρ 1).det : kˣ` of a projective representation at `1 : G` equals `1`. -/
theorem det_one (hρ : IsProjectiveRep ρ α) : (ρ 1).det = 1 := by
  rw [hρ.map_one, LinearEquiv.one_eq_refl, LinearEquiv.det_refl]

/-- The `k`-valued determinant `LinearMap.det (ρ 1 : V →ₗ[k] V)` of a projective representation at
`1 : G` equals `1`. -/
theorem det_toLinearMap_one (hρ : IsProjectiveRep ρ α) :
    LinearMap.det (ρ 1 : V →ₗ[k] V) = 1 := by
  rw [← LinearEquiv.coe_det, hρ.det_one, Units.val_one]

end DeterminantOne

section DeterminantCoboundary

variable {k G V : Type*} [CommRing k] [Monoid G] [AddCommGroup V] [Module k V]
  [Module.Free k V] [Module.Finite k V] {ρ : G → V ≃ₗ[k] V} {α : G → G → kˣ}

/-- **Determinant cocycle coboundary law in `k`.** On a finite free `k`-module `V` of rank
`d = Module.finrank k V`, `det(ρ(g₁)) * det(ρ(g₂)) = α(g₁, g₂)^d * det(ρ(g₁ * g₂))` in `k`. -/
theorem det_toLinearMap_mul (hρ : IsProjectiveRep ρ α) (g₁ g₂ : G) :
    LinearMap.det (ρ g₁ : V →ₗ[k] V) * LinearMap.det (ρ g₂ : V →ₗ[k] V) =
      (α g₁ g₂ : k) ^ Module.finrank k V * LinearMap.det (ρ (g₁ * g₂) : V →ₗ[k] V) := by
  classical
  nontriviality k
  let b := Module.finBasis k V
  have hmat := congrArg (fun f : V →ₗ[k] V ↦ Matrix.det (LinearMap.toMatrix b b f))
    (hρ.toLinearMap_mul g₁ g₂)
  simpa only [Module.End.mul_eq_comp, LinearMap.toMatrix_comp, Matrix.det_mul,
    LinearMap.det_toMatrix, LinearMap.det_comp, map_smul, Matrix.det_smul,
    Fintype.card_fin] using hmat

/-- **Determinant cocycle coboundary law in `kˣ`.** On a finite free `k`-module `V` of rank
`d = Module.finrank k V`, `(ρ g₁).det * (ρ g₂).det = α g₁ g₂ ^ d * (ρ (g₁ * g₂)).det` in `kˣ`. -/
theorem det_mul (hρ : IsProjectiveRep ρ α) (g₁ g₂ : G) :
    (ρ g₁).det * (ρ g₂).det = α g₁ g₂ ^ Module.finrank k V * (ρ (g₁ * g₂)).det := by
  apply Units.ext
  simpa only [Units.val_mul, Units.val_pow_eq_pow_val, LinearEquiv.coe_det] using
    hρ.det_toLinearMap_mul g₁ g₂

end DeterminantCoboundary

end TauCeti.IsProjectiveRep

namespace ProjectiveRepresentation

open TauCeti

section FiniteGroupSchurTorsion

attribute [local instance] trivialMulDistribMulAction

/-- **Finite-group exponent bound on `schurMultiplier k G`.** For any finite group `G` and any
commutative semiring `k`, every class `ξ : schurMultiplier k G` satisfies `Nat.card G • ξ = 0`. -/
theorem card_nsmul_schurMultiplier_eq_zero {k G : Type} [CommSemiring k] [Group G] [Finite G]
    (ξ : schurMultiplier k G) : Nat.card G • ξ = 0 := by
  classical
  cases nonempty_fintype G
  obtain ⟨γ, rfl⟩ := FactorSet.exists_cohomologyClass_eq (G := G) (M := kˣ) ξ
  let α : G → G → kˣ := Function.curry ⇑γ
  let : IsFactorSet α := γ.isFactorSet_curry trivialMulDistribMulAction_smul
  refine (γ.nsmul_cohomologyClass_eq_zero_iff (Nat.card G)).2 ?_
  refine ⟨fun g ↦ ∏ t : G, α g t, fun g h ↦ ?_⟩
  have hc := congrArg (fun f : G → kˣ ↦ ∏ t : G, f t)
    (funext (IsFactorSet.cocycle (α := α) g h))
  have hshift : (∏ t : G, α g (h * t)) = ∏ t : G, α g t :=
    Equiv.prod_comp (Equiv.mulLeft h) (α g)
  have hprod : (∏ t : G, α (g * h) t) * α g h ^ Nat.card G =
      (∏ t : G, α h t) * ∏ t : G, α g t := by
    rw [Nat.card_eq_fintype_card]
    simpa only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hshift] using hc
  simp only [trivialMulDistribMulAction_smul]
  rw [div_mul_eq_mul_div, div_eq_iff_eq_mul, ← hprod]
  change (∏ t : G, α (g * h) t) * α g h ^ Nat.card G =
    γ (g, h) ^ Nat.card G * ∏ t : G, α (g * h) t
  rw [mul_comm]
  rfl

end FiniteGroupSchurTorsion

end ProjectiveRepresentation

namespace TauCeti.IsProjectiveRep

open TauCeti ProjectiveRepresentation

section SchurRankTorsion

attribute [local instance] trivialMulDistribMulAction

variable {k G : Type} [CommRing k] [Group G] {V : Type*} [AddCommGroup V] [Module k V]
  [Module.Free k V] [Module.Finite k V] {ρ : G → V ≃ₗ[k] V} {α : G → G → kˣ}

/-- **Schur's rank torsion bound.** For any projective representation `ρ` of a group `G` on a
finite free `k`-module `V`, `Module.finrank k V` annihilates `hρ.cohomologyClass` in
`schurMultiplier k G`. -/
theorem finrank_nsmul_cohomologyClass_eq_zero (hρ : IsProjectiveRep ρ α) :
    Module.finrank k V • hρ.cohomologyClass = 0 := by
  rw [cohomologyClass_def]
  refine (hρ.factorSet.nsmul_cohomologyClass_eq_zero_iff (Module.finrank k V)).2 ?_
  refine ⟨fun g ↦ (ρ g).det, fun g₁ g₂ ↦ ?_⟩
  simp only [trivialMulDistribMulAction_smul, factorSet_apply]
  rw [div_mul_eq_mul_div, div_eq_iff_eq_mul, mul_comm ((ρ g₂).det) ((ρ g₁).det), hρ.det_mul]

/-- The additive order `addOrderOf hρ.cohomologyClass` in `schurMultiplier k G` divides the rank
`Module.finrank k V` of the finite free `k`-module `V`. -/
theorem addOrderOf_cohomologyClass_dvd_finrank (hρ : IsProjectiveRep ρ α) :
    addOrderOf hρ.cohomologyClass ∣ Module.finrank k V :=
  addOrderOf_dvd_of_nsmul_eq_zero hρ.finrank_nsmul_cohomologyClass_eq_zero

/-- Whenever `0 < Module.finrank k V`, the Schur-multiplier class `hρ.cohomologyClass` has finite
additive order (`addOrderOf hρ.cohomologyClass ≠ 0`). -/
theorem addOrderOf_cohomologyClass_ne_zero (hρ : IsProjectiveRep ρ α)
    (hd : 0 < Module.finrank k V) : addOrderOf hρ.cohomologyClass ≠ 0 := by
  intro h0
  exact hd.ne' (Nat.eq_zero_of_zero_dvd (h0 ▸ hρ.addOrderOf_cohomologyClass_dvd_finrank))

/-- Every projective representation on a rank-`1` finite free `k`-module has vanishing cohomology
class in `schurMultiplier k G`. -/
theorem cohomologyClass_eq_zero_of_finrank_eq_one (hρ : IsProjectiveRep ρ α)
    (hd : Module.finrank k V = 1) : hρ.cohomologyClass = 0 := by
  simpa only [hd, one_smul] using hρ.finrank_nsmul_cohomologyClass_eq_zero

/-- Every projective representation on a rank-`1` finite free `k`-module is a normalized unit-scalar
rescaling of an ordinary group homomorphism `G →* (V ≃ₗ[k] V)`. -/
theorem exists_monoidHom_of_finrank_eq_one (hρ : IsProjectiveRep ρ α)
    (hd : Module.finrank k V = 1) :
    ∃ (c : G → kˣ) (σ : G →* (V ≃ₗ[k] V)),
      c 1 = 1 ∧ ∀ g, ρ g = (σ g).trans (LinearEquiv.smulOfUnit (c g)) :=
  hρ.exists_monoidHom_of_cohomologyClass_eq_zero (hρ.cohomologyClass_eq_zero_of_finrank_eq_one hd)

/-- **Integer coprime-torsion triviality.** If `n • hρ.cohomologyClass = 0` for an integer `n : ℤ`
coprime to `(Module.finrank k V : ℤ)`, then `hρ.cohomologyClass = 0`. -/
theorem cohomologyClass_eq_zero_of_zsmul_eq_zero (hρ : IsProjectiveRep ρ α)
    {n : ℤ} (hn : n • hρ.cohomologyClass = 0)
    (hcop : IsCoprime (Module.finrank k V : ℤ) n) : hρ.cohomologyClass = 0 := by
  obtain ⟨r, s, hrs⟩ := hcop
  have hd : (Module.finrank k V : ℤ) • hρ.cohomologyClass = 0 := by
    rw [natCast_zsmul]
    exact hρ.finrank_nsmul_cohomologyClass_eq_zero
  calc
    hρ.cohomologyClass = (1 : ℤ) • hρ.cohomologyClass := (one_zsmul _).symm
    _ = (r * (Module.finrank k V : ℤ) + s * n) • hρ.cohomologyClass := by rw [hrs]
    _ = r • ((Module.finrank k V : ℤ) • hρ.cohomologyClass) + s • (n • hρ.cohomologyClass) := by
      rw [add_zsmul, mul_zsmul, mul_zsmul]
    _ = 0 := by rw [hd, hn, zsmul_zero, zsmul_zero, add_zero]

/-- If `n • hρ.cohomologyClass = 0` for an integer `n : ℤ` coprime to `(Module.finrank k V : ℤ)`,
then `ρ` is a normalized unit-scalar rescaling of an ordinary homomorphism `G →* (V ≃ₗ[k] V)`. -/
theorem exists_monoidHom_of_zsmul_eq_zero (hρ : IsProjectiveRep ρ α)
    {n : ℤ} (hn : n • hρ.cohomologyClass = 0)
    (hcop : IsCoprime (Module.finrank k V : ℤ) n) :
    ∃ (c : G → kˣ) (σ : G →* (V ≃ₗ[k] V)),
      c 1 = 1 ∧ ∀ g, ρ g = (σ g).trans (LinearEquiv.smulOfUnit (c g)) :=
  hρ.exists_monoidHom_of_cohomologyClass_eq_zero
    (hρ.cohomologyClass_eq_zero_of_zsmul_eq_zero hn hcop)

/-- **Natural-number coprime-torsion triviality.** If `n • hρ.cohomologyClass = 0` for `n : ℕ`
with `Nat.Coprime (Module.finrank k V) n`, then `hρ.cohomologyClass = 0`. -/
theorem cohomologyClass_eq_zero_of_nsmul_eq_zero (hρ : IsProjectiveRep ρ α)
    {n : ℕ} (hn : n • hρ.cohomologyClass = 0)
    (hcop : Nat.Coprime (Module.finrank k V) n) : hρ.cohomologyClass = 0 :=
  hρ.cohomologyClass_eq_zero_of_zsmul_eq_zero (by rwa [natCast_zsmul]) hcop.isCoprime

/-- If `n • hρ.cohomologyClass = 0` for `n : ℕ` with `Nat.Coprime (Module.finrank k V) n`, then
`ρ` is a normalized unit-scalar rescaling of an ordinary homomorphism `G →* (V ≃ₗ[k] V)`. -/
theorem exists_monoidHom_of_nsmul_eq_zero (hρ : IsProjectiveRep ρ α)
    {n : ℕ} (hn : n • hρ.cohomologyClass = 0)
    (hcop : Nat.Coprime (Module.finrank k V) n) :
    ∃ (c : G → kˣ) (σ : G →* (V ≃ₗ[k] V)),
      c 1 = 1 ∧ ∀ g, ρ g = (σ g).trans (LinearEquiv.smulOfUnit (c g)) :=
  hρ.exists_monoidHom_of_cohomologyClass_eq_zero
    (hρ.cohomologyClass_eq_zero_of_nsmul_eq_zero hn hcop)

/-- **Coprime-rank cohomology vanishing for finite groups.** For a finite group `G` and a
projective representation `ρ` on a finite free `k`-module `V` whose rank is coprime to
`Nat.card G`, the Schur-multiplier class `hρ.cohomologyClass` vanishes. -/
theorem cohomologyClass_eq_zero_of_coprime_card [Finite G]
    (hρ : IsProjectiveRep ρ α) (hcop : Nat.Coprime (Module.finrank k V) (Nat.card G)) :
    hρ.cohomologyClass = 0 :=
  hρ.cohomologyClass_eq_zero_of_nsmul_eq_zero
    (card_nsmul_schurMultiplier_eq_zero hρ.cohomologyClass) hcop

/-- **Coprime-rank linearizability for finite groups.** For a finite group `G` and a projective
representation `ρ` on a finite free `k`-module `V` with
`Nat.Coprime (Module.finrank k V) (Nat.card G)`, `ρ` is a normalized unit-scalar rescaling of an
ordinary group homomorphism `σ : G →* (V ≃ₗ[k] V)`. -/
theorem exists_monoidHom_of_coprime_card [Finite G]
    (hρ : IsProjectiveRep ρ α) (hcop : Nat.Coprime (Module.finrank k V) (Nat.card G)) :
    ∃ (c : G → kˣ) (σ : G →* (V ≃ₗ[k] V)),
      c 1 = 1 ∧ ∀ g, ρ g = (σ g).trans (LinearEquiv.smulOfUnit (c g)) :=
  hρ.exists_monoidHom_of_cohomologyClass_eq_zero
    (hρ.cohomologyClass_eq_zero_of_coprime_card hcop)

end SchurRankTorsion

section UnimodularRescaling

variable {k G V : Type*} [Field k] [IsAlgClosed k] [Monoid G] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V] {ρ : G → V ≃ₗ[k] V} {α : G → G → kˣ}

/-- **Unimodular rescaling over an algebraically closed field.** For any projective representation
`ρ` of a monoid `G` on a finite-dimensional `k`-vector space `V` of positive dimension
`d = Module.finrank k V > 0` over an algebraically closed field `k`, there exists a normalized
scalar map `b : G → kˣ` (`b 1 = 1`) such that the rescaled representation `b • ρ` has determinant
`1` everywhere and its rescaled factor set `(δ b) * α` takes values in the `d`-th roots of unity. -/
theorem exists_rescale_det_eq_one (hρ : IsProjectiveRep ρ α)
    (hd : 0 < Module.finrank k V) :
    ∃ b : G → kˣ, b 1 = 1 ∧
      (∀ g, ((ρ g).trans (LinearEquiv.smulOfUnit (b g))).det = 1) ∧
      (∀ g, LinearMap.det (((ρ g).trans (LinearEquiv.smulOfUnit (b g)) : V ≃ₗ[k] V) :
        V →ₗ[k] V) = 1) ∧
      ∀ g₁ g₂, (b g₁ * b g₂ * (b (g₁ * g₂))⁻¹ * α g₁ g₂) ^ Module.finrank k V = 1 := by
  classical
  let basis := Module.finBasis k V
  have hroot (g : G) : ∃ z : kˣ, z ^ Module.finrank k V = ((ρ g).det)⁻¹ := by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (((ρ g).det)⁻¹ : kˣ).val hd
    have hz₀ : z ≠ 0 := fun h ↦
      Units.ne_zero ((ρ g).det)⁻¹ (by simpa only [h, zero_pow hd.ne'] using hz.symm)
    exact ⟨Units.mk0 z hz₀, Units.ext hz⟩
  choose e he using hroot
  let b : G → kˣ := fun g ↦ if g = 1 then 1 else e g
  have hb1 : b 1 = 1 := by simp [b]
  have hb_pow (g : G) : b g ^ Module.finrank k V = ((ρ g).det)⁻¹ := by
    by_cases hg : g = 1
    · subst hg; simp [b, hρ.det_one]
    · simp [b, hg, he]
  have hdet_lin (g : G) :
      LinearMap.det (((ρ g).trans (LinearEquiv.smulOfUnit (b g)) : V ≃ₗ[k] V) :
        V →ₗ[k] V) = 1 := by
    have hsmul : (((ρ g).trans (LinearEquiv.smulOfUnit (b g)) : V ≃ₗ[k] V) : V →ₗ[k] V) =
        (b g : k) • (ρ g : V →ₗ[k] V) := by
      ext v; simp [LinearEquiv.smulOfUnit_apply]
    rw [hsmul, ← LinearMap.det_toMatrix basis, map_smul, Matrix.det_smul, Fintype.card_fin,
      LinearMap.det_toMatrix basis, ← LinearEquiv.coe_det, ← Units.val_pow_eq_pow_val, hb_pow,
      ← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hdet_unit (g : G) : ((ρ g).trans (LinearEquiv.smulOfUnit (b g))).det = 1 :=
    Units.ext (by rw [LinearEquiv.coe_det, Units.val_one, hdet_lin])
  have hρ' := hρ.rescale b hb1
  refine ⟨b, hb1, hdet_unit, hdet_lin, fun g₁ g₂ ↦ ?_⟩
  have hmul := hρ'.det_mul g₁ g₂
  rw [hdet_unit, hdet_unit, hdet_unit, mul_one, mul_one] at hmul
  exact hmul.symm

end UnimodularRescaling

end TauCeti.IsProjectiveRep

/-! ### 4. Concrete Examples -/

namespace ProjectiveRepresentation

open TauCeti

section Examples

attribute [local instance] trivialMulDistribMulAction

private def threeScaleZModThree (g : Multiplicative (ZMod 3)) : ℚˣ :=
  if g = 1 then 1 else Units.mk0 2 (by norm_num)

private def scaledZModThreeRatProdRep (g : Multiplicative (ZMod 3)) :
    (ℚ × ℚ) ≃ₗ[ℚ] (ℚ × ℚ) :=
  (LinearEquiv.refl ℚ (ℚ × ℚ)).trans (LinearEquiv.smulOfUnit (threeScaleZModThree g))

private theorem isProjectiveRep_scaledZModThreeRatProdRep :
    IsProjectiveRep scaledZModThreeRatProdRep
      (fun g₁ g₂ ↦ threeScaleZModThree g₁ * threeScaleZModThree g₂ *
        (threeScaleZModThree (g₁ * g₂))⁻¹ *
        (1 : Multiplicative (ZMod 3) → Multiplicative (ZMod 3) → ℚˣ) g₁ g₂) :=
  (IsProjectiveRep.of_monoidHom
    (1 : Multiplicative (ZMod 3) →* ((ℚ × ℚ) ≃ₗ[ℚ] (ℚ × ℚ)))).rescale
    threeScaleZModThree (by simp [threeScaleZModThree])

/-- A projective representation of `Multiplicative (ZMod 2 × ZMod 2)` on `ℚ × ℚ` whose projective
character equals `2 ≠ 0` at `1` and vanishes on a non-identity non-$\alpha$-regular element
`g ≠ 1`. -/
theorem exists_nontrivial_projectiveCharacter_vanishing :
    let G := Multiplicative (ZMod 2 × ZMod 2)
    ∃ (ρ : G → ((ℚ × ℚ) ≃ₗ[ℚ] (ℚ × ℚ))) (α : G → G → ℚˣ),
      Nontrivial (ℚ × ℚ) ∧ IsProjectiveRep ρ α ∧
      projectiveCharacter ρ 1 = 2 ∧ projectiveCharacter ρ 1 ≠ 0 ∧
      ∃ g : G, g ≠ 1 ∧ ¬ IsAlphaRegular α g ∧ projectiveCharacter ρ g = 0 := by
  have hchar1 : projectiveCharacter (kleinPauliRep ℚ) 1 = 2 := by
    rw [(isProjectiveRep_kleinPauliRep ℚ).projectiveCharacter_one]
    simp
  have hg_ne : (Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 2)) : KleinFour) ≠ 1 := by
    decide
  have hnot_reg : ¬ IsAlphaRegular (kleinFourCocycle ℚ) (Multiplicative.ofAdd (1, 0)) := by
    rw [← mem_skewPairingRadical_iff_isAlphaRegular,
      skewPairingRadical_kleinFourCocycle (by simp), Subgroup.mem_bot]
    exact hg_ne
  refine ⟨kleinPauliRep ℚ, kleinFourCocycle ℚ, inferInstance, isProjectiveRep_kleinPauliRep ℚ,
    hchar1, by rw [hchar1]; norm_num,
    ⟨Multiplicative.ofAdd (1, 0), hg_ne, hnot_reg,
      (isProjectiveRep_kleinPauliRep ℚ).projectiveCharacter_eq_zero_of_not_isAlphaRegular
        hnot_reg⟩⟩

/-- Rank-`2` projective representations on `ℚ × ℚ` contrasting coprime-rank linearizability
(`Module.finrank ℚ (ℚ × ℚ) = 2` vs `Nat.card (Multiplicative (ZMod 3)) = 3` with nontrivial factor
set `α ≠ 1`) against a non-linearizable `2`-torsion Schur-multiplier class in rank `2` on
`Multiplicative (ZMod 2 × ZMod 2)` (`2 • [ρ] = 0` while `[ρ] ≠ 0`). -/
theorem exists_nontrivial_coprime_linearizable_and_rank_two_torsion :
    (let G₃ := Multiplicative (ZMod 3)
      ∃ (ρ : G₃ → ((ℚ × ℚ) ≃ₗ[ℚ] (ℚ × ℚ))) (α : G₃ → G₃ → ℚˣ)
        (hρ : IsProjectiveRep ρ α),
        Nontrivial (ℚ × ℚ) ∧ α ≠ 1 ∧
        Nat.Coprime (Module.finrank ℚ (ℚ × ℚ)) (Nat.card G₃) ∧
        hρ.cohomologyClass = 0 ∧
        ∃ (c : G₃ → ℚˣ) (σ : G₃ →* ((ℚ × ℚ) ≃ₗ[ℚ] (ℚ × ℚ))),
          c 1 = 1 ∧ ∀ g, ρ g = (σ g).trans (LinearEquiv.smulOfUnit (c g))) ∧
    (let G₄ := Multiplicative (ZMod 2 × ZMod 2)
      ∃ (ρ : G₄ → ((ℚ × ℚ) ≃ₗ[ℚ] (ℚ × ℚ))) (α : G₄ → G₄ → ℚˣ)
        (hρ : IsProjectiveRep ρ α),
        Nontrivial (ℚ × ℚ) ∧ Module.finrank ℚ (ℚ × ℚ) = 2 ∧
        2 • hρ.cohomologyClass = 0 ∧ hρ.cohomologyClass ≠ 0) := by
  have hfin : Module.finrank ℚ (ℚ × ℚ) = 2 := by simp
  have hcop : Nat.Coprime (Module.finrank ℚ (ℚ × ℚ)) (Nat.card (Multiplicative (ZMod 3))) := by
    have hcard : Nat.card (Multiplicative (ZMod 3)) = 3 := by
      rw [Nat.card_eq_fintype_card]; decide
    rw [hfin, hcard]
    decide
  have hα_ne : (fun g₁ g₂ ↦ threeScaleZModThree g₁ * threeScaleZModThree g₂ *
      (threeScaleZModThree (g₁ * g₂))⁻¹ *
      (1 : Multiplicative (ZMod 3) → Multiplicative (ZMod 3) → ℚˣ) g₁ g₂) ≠ 1 := by
    intro h1
    have heval := congrArg Units.val
      (congrFun (congrFun h1 (Multiplicative.ofAdd 1)) (Multiplicative.ofAdd 1))
    have hne1 : (Multiplicative.ofAdd (1 : ZMod 3)) ≠ 1 := by decide
    have hne2 : (Multiplicative.ofAdd (1 : ZMod 3) * Multiplicative.ofAdd 1) ≠ 1 := by decide
    simp [threeScaleZModThree, hne1, hne2] at heval
  refine ⟨⟨scaledZModThreeRatProdRep, _, isProjectiveRep_scaledZModThreeRatProdRep, inferInstance,
      hα_ne, hcop,
      isProjectiveRep_scaledZModThreeRatProdRep.cohomologyClass_eq_zero_of_coprime_card hcop,
      isProjectiveRep_scaledZModThreeRatProdRep.exists_monoidHom_of_coprime_card hcop⟩,
    ⟨kleinPauliRep ℚ, kleinFourCocycle ℚ, isProjectiveRep_kleinPauliRep ℚ, inferInstance, hfin,
      by simpa only [hfin] using
        (isProjectiveRep_kleinPauliRep ℚ).finrank_nsmul_cohomologyClass_eq_zero,
      cohomologyClass_kleinPauliRep_ne_zero (by simp)⟩⟩

end Examples

end ProjectiveRepresentation

end
