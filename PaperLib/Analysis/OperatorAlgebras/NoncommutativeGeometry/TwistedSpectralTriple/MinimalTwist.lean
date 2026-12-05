module

public import PaperLib.Analysis.OperatorAlgebras.NoncommutativeGeometry.TwistedSpectralTriple.Basic
public import PaperLib.Analysis.OperatorAlgebras.NoncommutativeGeometry.TwistedSpectralTriple.RealStructure
public import PaperLib.Analysis.OperatorAlgebras.NoncommutativeGeometry.TwistedSpectralTriple.TwistingOperator

import PaperLib.Analysis.OperatorAlgebras.NoncommutativeGeometry.TorusDirac.Basic

/-!
# Minimal Twists of Spectral Triples by Gradings and Real Structures

Minimal twists of spectral triples by doubling `A` to `A × A` with the flip `⋆`-automorphism
`(a, a') ↦ (a', a)` and splitting the representation along a twisting operator or `ℤ/2`-grading
`γ`, following Landi and Martinetti (2016, 2018). Covers `IsMinimalTwist`, classification via
`doubledStarAlgHom`, `twistByOperator`, `EvenTwistedSpectralTriple.twistByGrading E`, lifting of
even real structures `(ε, ε', ε'')` for both `ε'' = 1` and `ε'' = -1`, bounded anticommuting
perturbation transparency, the commuting-grading obstruction, and non-degenerate sharpness
witnesses.

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `NoncommutativeGeometry.diagNonUnitalStarAlgHom`,
  `NoncommutativeGeometry.doubledStarAlgHom_comp_diag`,
  `NoncommutativeGeometry.TwistedSpectralTriple.IsMinimalTwist`,
  `NoncommutativeGeometry.TwistedSpectralTriple.isMinimalTwist_iff_exists_doubledStarAlgHom`,
  `NoncommutativeGeometry.TwistedSpectralTriple.twistByOperator`
* `NoncommutativeGeometry.EvenTwistedSpectralTriple.twistByGrading`,
  `NoncommutativeGeometry.EvenTwistedSpectralTriple.isCompact_twistByGrading_iff`,
  `NoncommutativeGeometry.EvenTwistedSpectralTriple.twistByGrading_twistedCommutator`,
  `NoncommutativeGeometry.EvenTwistedSpectralTriple.twistByGrading_twistedCommutator_diag`
* `NoncommutativeGeometry.EvenTwistedSpectralTriple.TwistedRealStructure.twistByGrading`,
  `TwistedRealStructure.twistByGrading_oppRep`,
  `TwistedRealStructure.twistByGrading_oppTwistRep`,
  `TwistedRealStructure.twistByGrading_twistedFirstOrder`
* `NoncommutativeGeometry.EvenTwistedSpectralTriple.twistByGrading_anticommute_commutator`,
  `NoncommutativeGeometry.EvenTwistedSpectralTriple.perturb_twistByGrading_twistedCommutator`
* `NoncommutativeGeometry.not_isTwistedOperatorLipschitz_of_commute_dirac_of_hasCompactResolvent`,
  `NoncommutativeGeometry.exists_evenTwistedSpectralTriple_twistByGrading`,
  `NoncommutativeGeometry.exists_commute_dirac_not_twistByGrading`
-/

public section
noncomputable section
open Complex
open scoped ENNReal Topology InnerProductSpace ComplexStarModule lp

namespace NoncommutativeGeometry

section MinimalTwistPredicate
variable (𝕜 A : Type*) [CommSemiring 𝕜] [NonUnitalNonAssocSemiring A] [Module 𝕜 A] [Star A]

/-- Diagonal `⋆`-algebra embedding `a ↦ (a, a)` of `A` into `A × A`. -/
def diagNonUnitalStarAlgHom : A →⋆ₙₐ[𝕜] A × A where
  toFun a := (a, a)
  map_smul' _ _ := rfl; map_zero' := rfl; map_add' _ _ := rfl
  map_mul' _ _ := rfl; map_star' _ := rfl

/-- Definitional coercion formula for `diagNonUnitalStarAlgHom 𝕜 A`. -/
theorem diagNonUnitalStarAlgHom_def :
    (diagNonUnitalStarAlgHom 𝕜 A : A → A × A) = fun a ↦ (a, a) := by rfl

/-- Evaluation of `diagNonUnitalStarAlgHom 𝕜 A` at `a : A` is `(a, a)`. -/
@[simp, grind =] theorem diagNonUnitalStarAlgHom_apply (a : A) :
    diagNonUnitalStarAlgHom 𝕜 A a = (a, a) := by rfl

/-- The flip `⋆`-automorphism fixes every diagonal element `(a, a)`. -/
theorem flipStarAlgEquiv_diag (a : A) : flipStarAlgEquiv 𝕜 A (a, a) = (a, a) := by simp

variable {𝕜 A}

/-- Composing `doubledStarAlgHom γ π ...` with the diagonal embedding `a ↦ (a, a)` recovers
`π`. -/
theorem doubledStarAlgHom_comp_diag {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [SMul 𝕜 ℂ] [Module 𝕜 (H →L[ℂ] H)] [IsScalarTower 𝕜 ℂ (H →L[ℂ] H)]
    (γ : H →L[ℂ] H) (π : A →⋆ₙₐ[𝕜] H →L[ℂ] H) (hγ2 : γ * γ = 1) (hγsa : IsSelfAdjoint γ)
    (hcomm : ∀ a, Commute γ (π a)) :
    (doubledStarAlgHom γ π hγ2 hγsa hcomm).comp (diagNonUnitalStarAlgHom 𝕜 A) = π := by
  ext a : 1; exact doubledStarAlgHom_diag γ π hγ2 hγsa hcomm a

end MinimalTwistPredicate

namespace TwistedSpectralTriple
section MinimalTwistDef
variable {𝕜 A H : Type*} [CommSemiring 𝕜] [NonUnitalNonAssocSemiring A] [Module 𝕜 A] [Star A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Module 𝕜 (H →L[ℂ] H)]

/-- A twisted spectral triple `T` on `A × A` is a **minimal twist** of `(π, D)` when
`T.dirac = D`, `T.twist = flipStarAlgEquiv 𝕜 A`, and `T.rep (a, a) = π a`. -/
def IsMinimalTwist (T : TwistedSpectralTriple 𝕜 (A × A) H) (π : A →⋆ₙₐ[𝕜] H →L[ℂ] H)
    (D : H →ₗ.[ℂ] H) : Prop :=
  T.dirac = D ∧ T.twist = flipStarAlgEquiv 𝕜 A ∧ ∀ a : A, T.rep (a, a) = π a

/-- Definitional formula for `T.IsMinimalTwist π D`. -/
theorem isMinimalTwist_def (T : TwistedSpectralTriple 𝕜 (A × A) H) (π : A →⋆ₙₐ[𝕜] H →L[ℂ] H)
    (D : H →ₗ.[ℂ] H) :
    T.IsMinimalTwist π D =
      (T.dirac = D ∧ T.twist = flipStarAlgEquiv 𝕜 A ∧ ∀ a : A, T.rep (a, a) = π a) := by rfl

/-- Characterization of `T.IsMinimalTwist π D`. -/
@[simp, grind =] theorem isMinimalTwist_iff (T : TwistedSpectralTriple 𝕜 (A × A) H)
    (π : A →⋆ₙₐ[𝕜] H →L[ℂ] H) (D : H →ₗ.[ℂ] H) :
    T.IsMinimalTwist π D ↔
      T.dirac = D ∧ T.twist = flipStarAlgEquiv 𝕜 A ∧ ∀ a : A, T.rep (a, a) = π a := Iff.rfl

/-- Reformulation of `T.IsMinimalTwist π D` via composition with `diagNonUnitalStarAlgHom 𝕜 A`. -/
theorem isMinimalTwist_iff_comp_diag (T : TwistedSpectralTriple 𝕜 (A × A) H)
    (π : A →⋆ₙₐ[𝕜] H →L[ℂ] H) (D : H →ₗ.[ℂ] H) :
    T.IsMinimalTwist π D ↔
      T.dirac = D ∧ T.twist = flipStarAlgEquiv 𝕜 A ∧
        T.rep.comp (diagNonUnitalStarAlgHom 𝕜 A) = π := by
  rw [isMinimalTwist_iff, NonUnitalStarAlgHom.ext_iff]; rfl

private theorem twistingOperator_of_isMinimalTwist [SMul 𝕜 ℂ]
    [IsScalarTower 𝕜 ℂ (H →L[ℂ] H)] {A' : Type*} [NonAssocSemiring A'] [Module 𝕜 A'] [StarRing A']
    (T : TwistedSpectralTriple 𝕜 (A' × A') H) (π : A' →⋆ₙₐ[𝕜] H →L[ℂ] H)
    (hdiag : ∀ a : A', T.rep (a, a) = π a) (hπ1 : π 1 = 1) :
    let γ := T.rep (1, 0) - T.rep (0, 1)
    ∃ (hγ2 : γ * γ = 1) (hγsa : IsSelfAdjoint γ) (hcomm : ∀ a : A', Commute γ (π a)),
      T.rep = doubledStarAlgHom γ π hγ2 hγsa hcomm := by
  intro γ
  have hsum : T.rep (1, 0) + T.rep (0, 1) = 1 := by
    rw [← map_add T.rep, show ((1, 0) + (0, 1) : A' × A') = (1, 1) by simp, hdiag 1, hπ1]
  have hp01 : T.rep (1, 0) * T.rep (0, 1) = 0 := by
    rw [← map_mul T.rep, Prod.mk_mul_mk, mul_zero, zero_mul]; exact map_zero T.rep
  have hp10 : T.rep (0, 1) * T.rep (1, 0) = 0 := by
    rw [← map_mul T.rep, Prod.mk_mul_mk, zero_mul, mul_zero]; exact map_zero T.rep
  have hp11 : T.rep (1, 0) * T.rep (1, 0) = T.rep (1, 0) := by
    rw [← map_mul T.rep, Prod.mk_mul_mk, mul_one, mul_zero]
  have hp00 : T.rep (0, 1) * T.rep (0, 1) = T.rep (0, 1) := by
    rw [← map_mul T.rep, Prod.mk_mul_mk, zero_mul, mul_one]
  have hγ2 : γ * γ = 1 := by
    dsimp only [γ]
    rw [mul_sub, sub_mul, sub_mul, hp11, hp01, hp10, hp00, sub_zero, zero_sub, sub_neg_eq_add]
    exact hsum
  have hγsa : IsSelfAdjoint γ := by
    rw [IsSelfAdjoint]; dsimp only [γ]
    rw [star_sub, ← map_star T.rep, ← map_star T.rep,
      show star ((1 : A'), (0 : A')) = (1, 0) by simp [Prod.star_def],
      show star ((0 : A'), (1 : A')) = (0, 1) by simp [Prod.star_def]]
  have hcomm (a : A') : Commute γ (π a) := by
    rw [commute_iff_eq, ← hdiag a]; dsimp only [γ]
    rw [sub_mul, mul_sub, ← map_mul T.rep, ← map_mul T.rep, ← map_mul T.rep, ← map_mul T.rep]
    simp
  have hcpos : chiralProjPos γ = T.rep (1, 0) := by
    rw [chiralProjPos_def]; dsimp only [γ]
    rw [← hsum, show T.rep (1, 0) + T.rep (0, 1) + (T.rep (1, 0) - T.rep (0, 1)) =
        (2 : ℂ) • T.rep (1, 0) by rw [two_smul]; abel, inv_smul_smul₀ two_ne_zero]
  have hcneg : chiralProjNeg γ = T.rep (0, 1) := by
    rw [chiralProjNeg_def]; dsimp only [γ]
    rw [← hsum, show T.rep (1, 0) + T.rep (0, 1) - (T.rep (1, 0) - T.rep (0, 1)) =
        (2 : ℂ) • T.rep (0, 1) by rw [two_smul]; abel, inv_smul_smul₀ two_ne_zero]
  refine ⟨hγ2, hγsa, hcomm, ?_⟩
  ext ⟨a, a'⟩ : 1
  rw [doubledStarAlgHom_apply, doubledRepMap_def, twistingRepPosMap_def, twistingRepNegMap_def,
    hcpos, hcneg, ← hdiag a, ← hdiag a', ← map_mul T.rep, ← map_mul T.rep, ← map_add T.rep]
  simp

/-- **Landi--Martinetti minimal-twist characterization**: for unital `A` with `π 1 = 1`, `T` is a
minimal twist of `(π, D)` iff `T.dirac = D`, `T.twist = flipStarAlgEquiv 𝕜 A`, and
`T.rep = doubledStarAlgHom γ π ...` for some self-adjoint involution `γ` commuting with `π`. -/
theorem isMinimalTwist_iff_exists_doubledStarAlgHom [SMul 𝕜 ℂ] [IsScalarTower 𝕜 ℂ (H →L[ℂ] H)]
    {A' : Type*} [NonAssocSemiring A'] [Module 𝕜 A'] [StarRing A']
    (T : TwistedSpectralTriple 𝕜 (A' × A') H) (π : A' →⋆ₙₐ[𝕜] H →L[ℂ] H) (D : H →ₗ.[ℂ] H)
    (hπ1 : π 1 = 1) :
    T.IsMinimalTwist π D ↔
      T.dirac = D ∧ T.twist = flipStarAlgEquiv 𝕜 A' ∧
        ∃ (γ : H →L[ℂ] H) (hγ2 : γ * γ = 1) (hγsa : IsSelfAdjoint γ)
          (hcomm : ∀ a : A', Commute γ (π a)),
          T.rep = doubledStarAlgHom γ π hγ2 hγsa hcomm := by
  refine ⟨fun ⟨hD, htw, hdiag⟩ ↦ ?_, fun ⟨hD, htw, γ, hγ2, hγsa, hcomm, hrep⟩ ↦
      ⟨hD, htw, fun a ↦ by rw [hrep]; exact doubledStarAlgHom_diag γ π hγ2 hγsa hcomm a⟩⟩
  obtain ⟨hγ2, hγsa, hcomm, hrep⟩ := twistingOperator_of_isMinimalTwist T π hdiag hπ1
  exact ⟨hD, htw, _, hγ2, hγsa, hcomm, hrep⟩

/-- **Uniqueness of the twisting operator**: whenever `T.rep = doubledStarAlgHom γ π ...` and
`π 1 = 1`, `γ` is uniquely recovered as `T.rep (1, 0) - T.rep (0, 1)`. -/
theorem twistingOperator_eq_of_eq_doubledStarAlgHom [SMul 𝕜 ℂ] [IsScalarTower 𝕜 ℂ (H →L[ℂ] H)]
    {A' : Type*} [NonAssocSemiring A'] [Module 𝕜 A'] [StarRing A']
    (T : TwistedSpectralTriple 𝕜 (A' × A') H) (π : A' →⋆ₙₐ[𝕜] H →L[ℂ] H) (hπ1 : π 1 = 1)
    {γ : H →L[ℂ] H} {hγ2 : γ * γ = 1} {hγsa : IsSelfAdjoint γ}
    {hcomm : ∀ a : A', Commute γ (π a)}
    (hrep : T.rep = doubledStarAlgHom γ π hγ2 hγsa hcomm) :
    γ = T.rep (1, 0) - T.rep (0, 1) := by
  rw [hrep, doubledStarAlgHom_apply, doubledStarAlgHom_apply, doubledRepMap_def,
    doubledRepMap_def]
  dsimp only
  rw [twistingRepPosMap_zero, twistingRepNegMap_zero, twistingRepPosMap_def,
    twistingRepNegMap_def, hπ1, mul_one, mul_one, add_zero, zero_add,
    chiralProjPos_sub_chiralProjNeg]

end MinimalTwistDef

section TwistByOperator
variable {A H : Type*} [NonUnitalNonAssocSemiring A] [Module ℂ A] [Star A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **General minimal twist by a twisting operator**: if `γ` is a self-adjoint involution
commuting with `S.rep` such that `(chiralProjPos γ, chiralProjNeg γ)` is twisted
`S.dirac`-Lipschitz, then `S` twists to a `TwistedSpectralTriple ℂ (A × A) H` with the flip
automorphism. -/
@[expose] def twistByOperator (S : TauCeti.SpectralTriple A H) (γ : H →L[ℂ] H)
    (hγ2 : γ * γ = 1) (hγsa : IsSelfAdjoint γ) (hcomm : ∀ a : A, Commute γ (S.rep a))
    (hP : S.dirac.IsTwistedOperatorLipschitz (chiralProjPos γ) (chiralProjNeg γ)) :
    TwistedSpectralTriple ℂ (A × A) H where
  rep := doubledStarAlgHom γ S.rep hγ2 hγsa hcomm
  twist := flipStarAlgEquiv ℂ A
  dirac := S.dirac
  isSelfAdjoint_dirac := S.isSelfAdjoint_dirac
  isTwistedOperatorLipschitz_rep p := by
    have hPneg : S.dirac.IsTwistedOperatorLipschitz (chiralProjNeg γ) (chiralProjPos γ) := by
      have h1 : (1 : H →L[ℂ] H) - chiralProjPos γ = chiralProjNeg γ := by
        rw [← chiralProjPos_add_chiralProjNeg γ, add_sub_cancel_left]
      have h2 : (1 : H →L[ℂ] H) - chiralProjNeg γ = chiralProjPos γ := by
        rw [← chiralProjPos_add_chiralProjNeg γ, add_sub_cancel_right]
      simpa only [h1, h2] using (LinearPMap.IsTwistedOperatorLipschitz.one S.dirac).sub hP
    have h1 := hP.mul
      (LinearPMap.isTwistedOperatorLipschitz_self_iff.mpr (S.isOperatorLipschitz_rep p.1))
    have h2 := hPneg.mul
      (LinearPMap.isTwistedOperatorLipschitz_self_iff.mpr (S.isOperatorLipschitz_rep p.2))
    simpa only [doubledStarAlgHom_apply, doubledRepMap_def, twistingRepPosMap_def,
      twistingRepNegMap_def, flipStarAlgEquiv_apply, Prod.fst_swap, Prod.snd_swap,
      add_comm (chiralProjNeg γ * S.rep p.1)] using h1.add h2
  isCompactOperator_rep_mul_resolvent p {z} hz := by
    rw [doubledStarAlgHom_apply, doubledRepMap_def, twistingRepPosMap_def, twistingRepNegMap_def,
      add_mul, mul_assoc, mul_assoc, FunLike.coe_add]
    exact ((S.isCompactOperator_rep_mul_resolvent p.1 hz).clm_comp (chiralProjPos γ)).add
      ((S.isCompactOperator_rep_mul_resolvent p.2 hz).clm_comp (chiralProjNeg γ))

/-- The representation of `twistByOperator` is `doubledStarAlgHom γ S.rep ...`. -/
@[simp, grind =] theorem twistByOperator_rep (S : TauCeti.SpectralTriple A H) (γ : H →L[ℂ] H)
    (hγ2 hγsa hcomm hP) :
    (twistByOperator S γ hγ2 hγsa hcomm hP).rep =
      doubledStarAlgHom γ S.rep hγ2 hγsa hcomm := rfl

/-- The twist of `twistByOperator` is `flipStarAlgEquiv ℂ A`. -/
@[simp, grind =] theorem twistByOperator_twist (S : TauCeti.SpectralTriple A H) (γ : H →L[ℂ] H)
    (hγ2 hγsa hcomm hP) :
    (twistByOperator S γ hγ2 hγsa hcomm hP).twist = flipStarAlgEquiv ℂ A := rfl

/-- The Dirac operator of `twistByOperator` is `S.dirac`. -/
@[simp, grind =] theorem twistByOperator_dirac (S : TauCeti.SpectralTriple A H) (γ : H →L[ℂ] H)
    (hγ2 hγsa hcomm hP) :
    (twistByOperator S γ hγ2 hγsa hcomm hP).dirac = S.dirac := rfl

/-- `twistByOperator` satisfies `IsMinimalTwist S.rep S.dirac`. -/
theorem isMinimalTwist_twistByOperator (S : TauCeti.SpectralTriple A H) (γ : H →L[ℂ] H)
    (hγ2 hγsa hcomm hP) :
    (twistByOperator S γ hγ2 hγsa hcomm hP).IsMinimalTwist S.rep S.dirac :=
  ⟨rfl, rfl, fun a ↦ doubledStarAlgHom_diag γ S.rep hγ2 hγsa hcomm a⟩

/-- Compactness preservation for `twistByOperator`. -/
@[grind =] theorem isCompact_twistByOperator_iff (S : TauCeti.SpectralTriple A H) (γ : H →L[ℂ] H)
    (hγ2 hγsa hcomm hP) :
    (twistByOperator S γ hγ2 hγsa hcomm hP).IsCompact ↔ S.IsCompact := Iff.rfl

end TwistByOperator
end TwistedSpectralTriple

namespace EvenTwistedSpectralTriple
section TwistByGrading
variable {A H : Type*} [NonUnitalNonAssocSemiring A] [Module ℂ A] [Star A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Minimal twist of an even spectral triple by its grading**: given
`E : TauCeti.EvenSpectralTriple A H`, doubles `A` to `A × A` with the flip `⋆`-automorphism,
twists `E.rep` via `doubledStarAlgHom E.grading E.rep ...`, and preserves `E.dirac` and
`E.grading`. -/
@[expose] def twistByGrading (E : TauCeti.EvenSpectralTriple A H) :
    EvenTwistedSpectralTriple ℂ (A × A) H where
  rep := doubledStarAlgHom E.grading E.rep E.grading_mul_grading E.isSelfAdjoint_grading
    E.commute_grading_rep
  twist := flipStarAlgEquiv ℂ A
  dirac := E.dirac
  isSelfAdjoint_dirac := E.isSelfAdjoint_dirac
  isTwistedOperatorLipschitz_rep p := by
    rw [doubledStarAlgHom_apply, flipStarAlgEquiv_apply, doubledStarAlgHom_apply]
    exact isTwistedOperatorLipschitz_doubledRepMap E.grading_mem_domain E.dirac_grading
      (E.isOperatorLipschitz_rep p.1) (E.isOperatorLipschitz_rep p.2)
  isCompactOperator_rep_mul_resolvent p {z} hz := by
    rw [doubledStarAlgHom_apply, doubledRepMap_def, twistingRepPosMap_def, twistingRepNegMap_def,
      add_mul, mul_assoc, mul_assoc, FunLike.coe_add]
    exact ((E.isCompactOperator_rep_mul_resolvent p.1 hz).clm_comp (chiralProjPos E.grading)).add
      ((E.isCompactOperator_rep_mul_resolvent p.2 hz).clm_comp (chiralProjNeg E.grading))
  grading := E.grading
  isSelfAdjoint_grading := E.isSelfAdjoint_grading
  grading_mul_grading := E.grading_mul_grading
  commute_grading_rep p := by
    rw [doubledStarAlgHom_apply, doubledRepMap_def, twistingRepPosMap_def, twistingRepNegMap_def]
    exact ((commute_chiralProjPos_self E.grading).mul_right (E.commute_grading_rep p.1)).add_right
      ((commute_chiralProjNeg_self E.grading).mul_right (E.commute_grading_rep p.2))
  grading_mem_domain := E.grading_mem_domain
  dirac_grading := E.dirac_grading

/-- The representation of `twistByGrading E` is `doubledStarAlgHom E.grading E.rep ...`. -/
@[simp, grind =] theorem twistByGrading_rep (E : TauCeti.EvenSpectralTriple A H) :
    (twistByGrading E).rep = doubledStarAlgHom E.grading E.rep E.grading_mul_grading
      E.isSelfAdjoint_grading E.commute_grading_rep := rfl

/-- The twist of `twistByGrading E` is `flipStarAlgEquiv ℂ A`. -/
@[simp, grind =] theorem twistByGrading_twist (E : TauCeti.EvenSpectralTriple A H) :
    (twistByGrading E).twist = flipStarAlgEquiv ℂ A := rfl

/-- The Dirac operator of `twistByGrading E` is `E.dirac`. -/
@[simp, grind =] theorem twistByGrading_dirac (E : TauCeti.EvenSpectralTriple A H) :
    (twistByGrading E).dirac = E.dirac := rfl

/-- The grading operator of `twistByGrading E` is `E.grading`. -/
@[simp, grind =] theorem twistByGrading_grading (E : TauCeti.EvenSpectralTriple A H) :
    (twistByGrading E).grading = E.grading := rfl

/-- `(twistByGrading E).toTwistedSpectralTriple` is a minimal twist of `(E.rep, E.dirac)`. -/
theorem isMinimalTwist_twistByGrading (E : TauCeti.EvenSpectralTriple A H) :
    (twistByGrading E).toTwistedSpectralTriple.IsMinimalTwist E.rep E.dirac :=
  ⟨rfl, rfl, fun a ↦ doubledStarAlgHom_diag E.grading E.rep E.grading_mul_grading
    E.isSelfAdjoint_grading E.commute_grading_rep a⟩

/-- Compactness: `twistByGrading E` is compact iff `E.toSpectralTriple` is compact. -/
@[grind =] theorem isCompact_twistByGrading_iff (E : TauCeti.EvenSpectralTriple A H) :
    (twistByGrading E).IsCompact ↔ E.toSpectralTriple.IsCompact := Iff.rfl

/-- Diagonal limit of the representation: `(twistByGrading E).rep (a, a) = E.rep a`. -/
theorem twistByGrading_rep_diag (E : TauCeti.EvenSpectralTriple A H) (a : A) :
    (twistByGrading E).rep (a, a) = E.rep a :=
  doubledStarAlgHom_diag E.grading E.rep E.grading_mul_grading E.isSelfAdjoint_grading
    E.commute_grading_rep a

/-- **Exact twisted commutator formula** for `twistByGrading E`:
`[D, (a, a')]_ρ = P_-(γ) [D, a] + P_+(γ) [D, a']`. -/
theorem twistByGrading_twistedCommutator (E : TauCeti.EvenSpectralTriple A H) (a a' : A) :
    (twistByGrading E).twistedCommutator (a, a') =
      chiralProjNeg E.grading * E.commutator a +
        chiralProjPos E.grading * E.commutator a' := by
  have h1 := E.isOperatorLipschitz_rep a
  have h2 := E.isOperatorLipschitz_rep a'
  have h := isTwistedOperatorLipschitz_doubledRepMap (p := (a, a'))
    E.grading_mem_domain E.dirac_grading h1 h2
  rw [TwistedSpectralTriple.twistedCommutator_def]
  refine (LinearPMap.twistedCommutatorCLM_congr E.dense_domain
    ((twistByGrading E).isTwistedOperatorLipschitz_rep (a, a')) h (by simp) (by simp)).trans ?_
  rw [twistedCommutatorCLM_doubledRepMap E.dense_domain E.grading_mem_domain E.dirac_grading
    h1 h2 h, E.commutator_def a, E.commutator_def a']

/-- First-component twisted commutator:
`(twistByGrading E).twistedCommutator (a, 0) = chiralProjNeg E.grading * E.commutator a`. -/
theorem twistByGrading_twistedCommutator_fst_zero (E : TauCeti.EvenSpectralTriple A H) (a : A) :
    (twistByGrading E).twistedCommutator (a, 0) = chiralProjNeg E.grading * E.commutator a := by
  rw [twistByGrading_twistedCommutator, E.commutator_zero, mul_zero, add_zero]

/-- Second-component twisted commutator:
`(twistByGrading E).twistedCommutator (0, a') = chiralProjPos E.grading * E.commutator a'`. -/
theorem twistByGrading_twistedCommutator_zero_snd (E : TauCeti.EvenSpectralTriple A H) (a' : A) :
    (twistByGrading E).twistedCommutator (0, a') = chiralProjPos E.grading * E.commutator a' := by
  rw [twistByGrading_twistedCommutator, E.commutator_zero, mul_zero, zero_add]

/-- **Diagonal untwisted commutator limit**:
`(twistByGrading E).twistedCommutator (a, a) = E.commutator a`. -/
theorem twistByGrading_twistedCommutator_diag (E : TauCeti.EvenSpectralTriple A H) (a : A) :
    (twistByGrading E).twistedCommutator (a, a) = E.commutator a := by
  rw [twistByGrading_twistedCommutator, ← add_mul, chiralProjNeg_add_chiralProjPos, one_mul]

/-- The untwisted commutator `E.commutator a` anticommutes with `E.grading`. -/
theorem grading_mul_commutator (E : TauCeti.EvenSpectralTriple A H) (a : A) :
    E.grading * E.commutator a = -(E.commutator a * E.grading) := by
  refine ContinuousLinearMap.ext (congrFun (E.dense_domain.denseRange_val.equalizer
    (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _) (funext fun xd ↦ ?_)))
  let yd : E.dirac.domain := ⟨E.grading (xd : H), E.grading_mem_domain xd⟩
  have hdom_eq : (⟨E.rep a (yd : H), E.rep_mem_domain a yd⟩ : E.dirac.domain) =
      ⟨E.grading (E.rep a (xd : H)),
        E.grading_mem_domain ⟨E.rep a (xd : H), E.rep_mem_domain a xd⟩⟩ :=
    Subtype.ext (congrArg (fun L : H →L[ℂ] H ↦ L (xd : H)) (E.commute_grading_rep a).eq.symm)
  have hrep_d : E.rep a (E.grading (E.dirac xd)) = E.grading (E.rep a (E.dirac xd)) :=
    congrArg (fun L : H →L[ℂ] H ↦ L (E.dirac xd)) (E.commute_grading_rep a).eq.symm
  calc (E.grading * E.commutator a) (xd : H)
      = E.grading (E.dirac ⟨E.rep a xd, E.rep_mem_domain a xd⟩ - E.rep a (E.dirac xd)) := by
          rw [mul_apply_eq_comp, E.apply_commutator_domain a xd]
    _ = -(E.dirac ⟨E.rep a (yd : H), E.rep_mem_domain a yd⟩ - E.rep a (E.dirac yd)) := by
          rw [hdom_eq, E.dirac_grading ⟨E.rep a (xd : H), E.rep_mem_domain a xd⟩,
            E.dirac_grading xd, E.grading.map_sub, map_neg, hrep_d]; abel
    _ = -(E.commutator a * E.grading) (xd : H) := by
          rw [mul_apply_eq_comp, ← E.apply_commutator_domain a yd]

end TwistByGrading
end EvenTwistedSpectralTriple

section AntiunitaryChiral
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Antiunitary conjugation commutes with `chiralProjPos`: `J P_+(γ) J⁻¹ = P_+(J γ J⁻¹)`. -/
theorem antiunitaryConjCLM_chiralProjPos (J : H ≃ₗᵢ⋆[ℂ] H) (γ : H →L[ℂ] H) :
    TauCeti.SpectralTriple.antiunitaryConjCLM J (chiralProjPos γ) =
      chiralProjPos (TauCeti.SpectralTriple.antiunitaryConjCLM J γ) := by
  ext x
  rw [TauCeti.SpectralTriple.antiunitaryConjCLM_apply, chiralProjPos_apply, chiralProjPos_apply,
    map_smulₛₗ, map_add, J.apply_symm_apply, TauCeti.SpectralTriple.antiunitaryConjCLM_apply]
  simp only [map_inv₀, map_ofNat]

/-- Antiunitary conjugation commutes with `chiralProjNeg`: `J P_-(γ) J⁻¹ = P_-(J γ J⁻¹)`. -/
theorem antiunitaryConjCLM_chiralProjNeg (J : H ≃ₗᵢ⋆[ℂ] H) (γ : H →L[ℂ] H) :
    TauCeti.SpectralTriple.antiunitaryConjCLM J (chiralProjNeg γ) =
      chiralProjNeg (TauCeti.SpectralTriple.antiunitaryConjCLM J γ) := by
  ext x
  rw [TauCeti.SpectralTriple.antiunitaryConjCLM_apply, chiralProjNeg_apply, chiralProjNeg_apply,
    map_smulₛₗ, map_sub, J.apply_symm_apply, TauCeti.SpectralTriple.antiunitaryConjCLM_apply]
  simp only [map_inv₀, map_ofNat]

private theorem antiunitaryConjCLM_grading_of_rel {J : H ≃ₗᵢ⋆[ℂ] H} {γ : H →L[ℂ] H} {ε'' : ℤ}
    (hγJ : ∀ x : H, J (γ x) = ε'' • γ (J x)) :
    TauCeti.SpectralTriple.antiunitaryConjCLM J γ = ε'' • γ := by
  ext x
  rw [TauCeti.SpectralTriple.antiunitaryConjCLM_apply, hγJ, J.apply_symm_apply, _root_.smul_apply]

end AntiunitaryChiral

namespace EvenTwistedSpectralTriple
namespace TwistedRealStructure
section TwistByGradingReal
variable {A H : Type*} [NonUnitalNonAssocSemiring A] [Module ℂ A] [Star A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem oppRep_commute_grading {E : TauCeti.EvenSpectralTriple A H} {ε ε' ε'' : ℤ}
    (R : E.toSpectralTriple.RealStructure ε ε') (hε'' : ε'' ^ 2 = 1)
    (hγJ : ∀ x : H, R.conj (E.grading x) = ε'' • E.grading (R.conj x)) (b : A) :
    Commute E.grading (R.oppRep b) := by
  have hconj := congrArg (TauCeti.SpectralTriple.antiunitaryConjCLM R.conj)
    (E.commute_grading_rep (star b)).eq
  rw [TauCeti.SpectralTriple.antiunitaryConjCLM_mul,
    TauCeti.SpectralTriple.antiunitaryConjCLM_mul,
    antiunitaryConjCLM_grading_of_rel hγJ, smul_mul_assoc, mul_smul_comm] at hconj
  have hconj' := congrArg (fun L : H →L[ℂ] H ↦ ε'' • L) hconj
  rwa [smul_smul, smul_smul, ← sq, hε'', one_smul, one_smul] at hconj'

private theorem twistByGrading_oppRep_calc {E : TauCeti.EvenSpectralTriple A H} {ε ε' ε'' : ℤ}
    (R : E.toSpectralTriple.RealStructure ε ε')
    (hγJ : ∀ x : H, R.conj (E.grading x) = ε'' • E.grading (R.conj x)) (b b' : A) :
    TauCeti.SpectralTriple.antiunitaryConjCLM R.conj
        ((EvenTwistedSpectralTriple.twistByGrading E).rep (star (b, b'))) =
      chiralProjPos (ε'' • E.grading) * R.oppRep b +
        chiralProjNeg (ε'' • E.grading) * R.oppRep b' := by
  rw [twistByGrading_rep, doubledStarAlgHom_apply, doubledRepMap_def, twistingRepPosMap_def,
    twistingRepNegMap_def]
  dsimp only [Prod.fst_star, Prod.snd_star]
  have hadd (S₁ S₂ : H →L[ℂ] H) :
      TauCeti.SpectralTriple.antiunitaryConjCLM R.conj (S₁ + S₂) =
        TauCeti.SpectralTriple.antiunitaryConjCLM R.conj S₁ +
          TauCeti.SpectralTriple.antiunitaryConjCLM R.conj S₂ := by ext x; simp
  rw [hadd, TauCeti.SpectralTriple.antiunitaryConjCLM_mul,
    TauCeti.SpectralTriple.antiunitaryConjCLM_mul, antiunitaryConjCLM_chiralProjPos,
    antiunitaryConjCLM_chiralProjNeg, antiunitaryConjCLM_grading_of_rel hγJ,
    ← R.oppRep_def b, ← R.oppRep_def b']

omit [CompleteSpace H] in
private theorem chiral_twisted_firstOrder_aux {P₁ P₂ C₁ C₂ B₁ B₂ : H →L[ℂ] H}
    (h11 : P₁ * P₁ = P₁) (h22 : P₂ * P₂ = P₂) (h12 : P₁ * P₂ = 0) (h21 : P₂ * P₁ = 0)
    (hC1 : P₂ * C₁ = C₁ * P₁) (hC2 : P₁ * C₂ = C₂ * P₂)
    (hB1P : Commute P₁ B₁) (hB1N : Commute P₂ B₁)
    (hB2P : Commute P₁ B₂) (hB2N : Commute P₂ B₂)
    (hCB1 : C₁ * B₁ = B₁ * C₁) (hCB2 : C₂ * B₂ = B₂ * C₂) :
    (P₂ * C₁ + P₁ * C₂) * (P₁ * B₁ + P₂ * B₂) =
      (P₁ * B₂ + P₂ * B₁) * (P₂ * C₁ + P₁ * C₂) := by
  have mul_assoc_comm {Q₁ Q₂ B C : H →L[ℂ] H} (h : Commute Q₂ B) :
      (Q₁ * B) * (Q₂ * C) = (Q₁ * Q₂) * (B * C) := by
    rw [mul_assoc, ← mul_assoc B Q₂, h.symm.eq, mul_assoc, ← mul_assoc Q₁ Q₂]
  have t1 : (P₂ * C₁) * (P₁ * B₁) = P₂ * C₁ * B₁ := by
    rw [hC1, mul_assoc, ← mul_assoc P₁ P₁, h11, ← mul_assoc, ← hC1]
  have t2 : (P₂ * C₁) * (P₂ * B₂) = 0 := by
    rw [hC1, mul_assoc, ← mul_assoc P₁ P₂, h12, zero_mul, mul_zero]
  have t3 : (P₁ * C₂) * (P₁ * B₁) = 0 := by
    rw [hC2, mul_assoc, ← mul_assoc P₂ P₁, h21, zero_mul, mul_zero]
  have t4 : (P₁ * C₂) * (P₂ * B₂) = P₁ * C₂ * B₂ := by
    rw [hC2, mul_assoc, ← mul_assoc P₂ P₂, h22, ← mul_assoc, ← hC2]
  have s1 : (P₁ * B₂) * (P₂ * C₁) = 0 := by rw [mul_assoc_comm hB2N, h12, zero_mul]
  have s2 : (P₁ * B₂) * (P₁ * C₂) = P₁ * B₂ * C₂ := by
    rw [mul_assoc_comm hB2P, h11, mul_assoc]
  have s3 : (P₂ * B₁) * (P₂ * C₁) = P₂ * B₁ * C₁ := by
    rw [mul_assoc_comm hB1N, h22, mul_assoc]
  have s4 : (P₂ * B₁) * (P₁ * C₂) = 0 := by rw [mul_assoc_comm hB1P, h21, zero_mul]
  rw [add_mul, mul_add, mul_add, t1, t2, t3, t4, add_zero, zero_add,
    add_mul, mul_add, mul_add, s1, s2, s3, s4, add_zero, zero_add, add_comm (P₁ * B₂ * C₂),
    mul_assoc P₂ C₁, hCB1, mul_assoc P₁ C₂, hCB2, mul_assoc, mul_assoc]

/-- **Minimal-twist real structure lifting**: given an even spectral triple `E`, a real structure
`R` of KO-dimension signs `(ε, ε')`, and a grading-conjugation sign `ε''` with `(ε'')² = 1` and
`J (γ x) = ε'' • γ (J x)`, `twistByGrading E` inherits an even twisted real structure of signs
`(ε, ε', ε'')` satisfying both order-zero commutation and the twisted first-order condition for
both `ε'' = 1` and `ε'' = -1`. -/
@[expose] def twistByGrading (E : TauCeti.EvenSpectralTriple A H) {ε ε' ε'' : ℤ}
    (R : E.toSpectralTriple.RealStructure ε ε') (hε'' : ε'' ^ 2 = 1)
    (hγJ : ∀ x : H, R.conj (E.grading x) = ε'' • E.grading (R.conj x)) :
    (EvenTwistedSpectralTriple.twistByGrading E).TwistedRealStructure ε ε' ε'' where
  conj := R.conj
  eps_sq := R.eps_sq
  epsPrime_sq := R.epsPrime_sq
  conj_conj := R.conj_conj
  conj_mem_domain := R.conj_mem_domain
  dirac_conj := R.dirac_conj
  commute_rep_oppRep a b := by
    rw [twistByGrading_oppRep_calc R hγJ b.1 b.2, twistByGrading_rep, doubledStarAlgHom_apply,
      doubledRepMap_def, twistingRepPosMap_def, twistingRepNegMap_def]
    have hγc := (Commute.refl E.grading).smul_right ε''
    have hEP (x : A) :=
      commute_chiralProjPos_right ((E.commute_grading_rep x).symm.smul_right ε'')
    have hEN (x : A) :=
      commute_chiralProjNeg_right ((E.commute_grading_rep x).symm.smul_right ε'')
    have hOP (y : A) := commute_chiralProjPos_left (oppRep_commute_grading R hε'' hγJ y)
    have hON (y : A) := commute_chiralProjNeg_left (oppRep_commute_grading R hε'' hγJ y)
    refine (((commute_chiralProjPos_left (commute_chiralProjPos_right hγc)).mul_left
        (hEP a.1)).mul_right ((hOP b.1).mul_left (R.commute_rep_oppRep a.1 b.1))).add_right
      (((commute_chiralProjPos_left (commute_chiralProjNeg_right hγc)).mul_left
        (hEN a.1)).mul_right ((hOP b.2).mul_left (R.commute_rep_oppRep a.1 b.2))) |>.add_left
      ((((commute_chiralProjNeg_left (commute_chiralProjPos_right hγc)).mul_left
        (hEP a.2)).mul_right ((hON b.1).mul_left (R.commute_rep_oppRep a.2 b.1))).add_right
      (((commute_chiralProjNeg_left (commute_chiralProjNeg_right hγc)).mul_left
        (hEN a.2)).mul_right ((hON b.2).mul_left (R.commute_rep_oppRep a.2 b.2))))
  twistedFirstOrder a b := by
    rcases a with ⟨a₁, a₂⟩; rcases b with ⟨b₁, b₂⟩
    rw [twistByGrading_oppRep_calc R hγJ b₁ b₂, twistByGrading_twist, flipStarAlgEquiv_apply,
      Prod.swap_prod_mk, twistByGrading_oppRep_calc R hγJ b₂ b₁,
      twistByGrading_twistedCommutator E a₁ a₂]
    have hγ2 := E.grading_mul_grading
    have hPs1 := chiralProjNeg_mul_of_anticommute
      (EvenTwistedSpectralTriple.grading_mul_commutator E a₁)
    have hPs2 := chiralProjPos_mul_of_anticommute
      (EvenTwistedSpectralTriple.grading_mul_commutator E a₂)
    have hPP := chiralProjPos_mul_self_iff.mpr hγ2
    have hNN := chiralProjNeg_mul_self_iff.mpr hγ2
    have hPN := chiralProjPos_mul_chiralProjNeg_eq_zero_iff.mpr hγ2
    have hNP := chiralProjNeg_mul_chiralProjPos_eq_zero_iff.mpr hγ2
    have hOppP (y : A) := commute_chiralProjPos_left (oppRep_commute_grading R hε'' hγJ y)
    have hOppN (y : A) := commute_chiralProjNeg_left (oppRep_commute_grading R hε'' hγJ y)
    rcases sq_eq_one_iff.mp hε'' with rfl | rfl
    · simp only [one_smul]
      exact chiral_twisted_firstOrder_aux hPP hNN hPN hNP hPs1 hPs2
        (hOppP b₁) (hOppN b₁) (hOppP b₂) (hOppN b₂)
        (R.commute_commutator_oppRep a₁ b₁).eq (R.commute_commutator_oppRep a₂ b₂).eq
    · simp only [neg_one_zsmul, chiralProjPos_neg, chiralProjNeg_neg]
      rw [add_comm (chiralProjNeg E.grading * E.commutator a₁)]
      exact chiral_twisted_firstOrder_aux hNN hPP hNP hPN hPs2 hPs1
        (hOppN b₁) (hOppP b₁) (hOppN b₂) (hOppP b₂)
        (R.commute_commutator_oppRep a₂ b₁).eq (R.commute_commutator_oppRep a₁ b₂).eq
  epsDoublePrime_sq := hε''
  conj_grading := hγJ

/-- Charge conjugation of `TwistedRealStructure.twistByGrading E R hε'' hγJ` is `R.conj`. -/
@[simp, grind =] theorem twistByGrading_conj (E : TauCeti.EvenSpectralTriple A H) {ε ε' ε'' : ℤ}
    (R : E.toSpectralTriple.RealStructure ε ε') (hε'' : ε'' ^ 2 = 1)
    (hγJ : ∀ x : H, R.conj (E.grading x) = ε'' • E.grading (R.conj x)) :
    (twistByGrading E R hε'' hγJ).conj = R.conj := rfl

/-- Exact opposite-representation formula:
`(b, b')° = P_+(ε'' γ) b° + P_-(ε'' γ) (b')°`. -/
theorem twistByGrading_oppRep (E : TauCeti.EvenSpectralTriple A H) {ε ε' ε'' : ℤ}
    (R : E.toSpectralTriple.RealStructure ε ε') (hε'' : ε'' ^ 2 = 1)
    (hγJ : ∀ x : H, R.conj (E.grading x) = ε'' • E.grading (R.conj x)) (b b' : A) :
    (twistByGrading E R hε'' hγJ).oppRep (b, b') =
      chiralProjPos (ε'' • E.grading) * R.oppRep b +
        chiralProjNeg (ε'' • E.grading) * R.oppRep b' := by
  rw [TwistedSpectralTriple.WeakTwistedRealStructure.oppRep_def, twistByGrading_conj]
  exact twistByGrading_oppRep_calc R hγJ b b'

/-- Exact opposite twisted-representation formula:
`ρ°((b, b')°) = P_+(ε'' γ) (b')° + P_-(ε'' γ) b°`. -/
theorem twistByGrading_oppTwistRep (E : TauCeti.EvenSpectralTriple A H) {ε ε' ε'' : ℤ}
    (R : E.toSpectralTriple.RealStructure ε ε') (hε'' : ε'' ^ 2 = 1)
    (hγJ : ∀ x : H, R.conj (E.grading x) = ε'' • E.grading (R.conj x)) (b b' : A) :
    (twistByGrading E R hε'' hγJ).oppTwistRep (b, b') =
      chiralProjPos (ε'' • E.grading) * R.oppRep b' +
        chiralProjNeg (ε'' • E.grading) * R.oppRep b := by
  rw [TwistedSpectralTriple.WeakTwistedRealStructure.oppTwistRep_def, twistByGrading_twist,
    flipStarAlgEquiv_apply, Prod.swap_prod_mk]
  exact twistByGrading_oppRep E R hε'' hγJ b' b

/-- Specialization of `twistByGrading_oppRep` for `ε'' = 1`. -/
theorem twistByGrading_oppRep_of_epsDoublePrime_eq_one (E : TauCeti.EvenSpectralTriple A H)
    {ε ε' ε'' : ℤ} (R : E.toSpectralTriple.RealStructure ε ε') (hε'' : ε'' ^ 2 = 1)
    (hγJ : ∀ x : H, R.conj (E.grading x) = ε'' • E.grading (R.conj x))
    (h1 : ε'' = 1) (b b' : A) :
    (twistByGrading E R hε'' hγJ).oppRep (b, b') =
      chiralProjPos E.grading * R.oppRep b + chiralProjNeg E.grading * R.oppRep b' := by
  rw [twistByGrading_oppRep, h1, one_smul]

/-- Specialization of `twistByGrading_oppRep` for `ε'' = -1`. -/
theorem twistByGrading_oppRep_of_epsDoublePrime_eq_neg_one (E : TauCeti.EvenSpectralTriple A H)
    {ε ε' ε'' : ℤ} (R : E.toSpectralTriple.RealStructure ε ε') (hε'' : ε'' ^ 2 = 1)
    (hγJ : ∀ x : H, R.conj (E.grading x) = ε'' • E.grading (R.conj x))
    (hm1 : ε'' = -1) (b b' : A) :
    (twistByGrading E R hε'' hγJ).oppRep (b, b') =
      chiralProjNeg E.grading * R.oppRep b + chiralProjPos E.grading * R.oppRep b' := by
  rw [twistByGrading_oppRep, hm1, neg_one_zsmul, chiralProjPos_neg, chiralProjNeg_neg]

/-- Diagonal limit of `oppRep`: `(b, b)° = R.oppRep b`. -/
theorem twistByGrading_oppRep_diag (E : TauCeti.EvenSpectralTriple A H) {ε ε' ε'' : ℤ}
    (R : E.toSpectralTriple.RealStructure ε ε') (hε'' : ε'' ^ 2 = 1)
    (hγJ : ∀ x : H, R.conj (E.grading x) = ε'' • E.grading (R.conj x)) (b : A) :
    (twistByGrading E R hε'' hγJ).oppRep (b, b) = R.oppRep b := by
  rw [twistByGrading_oppRep, ← add_mul, chiralProjPos_add_chiralProjNeg, one_mul]

/-- Diagonal limit of `oppTwistRep`: `ρ°((b, b)°) = R.oppRep b`. -/
theorem twistByGrading_oppTwistRep_diag (E : TauCeti.EvenSpectralTriple A H) {ε ε' ε'' : ℤ}
    (R : E.toSpectralTriple.RealStructure ε ε') (hε'' : ε'' ^ 2 = 1)
    (hγJ : ∀ x : H, R.conj (E.grading x) = ε'' • E.grading (R.conj x)) (b : A) :
    (twistByGrading E R hε'' hγJ).oppTwistRep (b, b) = R.oppRep b := by
  rw [twistByGrading_oppTwistRep, ← add_mul, chiralProjPos_add_chiralProjNeg, one_mul]

/-- Order-zero commutation for `TwistedRealStructure.twistByGrading`. -/
theorem twistByGrading_commute_rep_oppRep (E : TauCeti.EvenSpectralTriple A H) {ε ε' ε'' : ℤ}
    (R : E.toSpectralTriple.RealStructure ε ε') (hε'' : ε'' ^ 2 = 1)
    (hγJ : ∀ x : H, R.conj (E.grading x) = ε'' • E.grading (R.conj x)) (a a' b b' : A) :
    Commute ((EvenTwistedSpectralTriple.twistByGrading E).rep (a, a'))
      ((twistByGrading E R hε'' hγJ).oppRep (b, b')) :=
  (twistByGrading E R hε'' hγJ).commute_rep_oppRep' (a, a') (b, b')

/-- Twisted first-order condition `[[D, (a, a')]_ρ, (b, b')°]_{ρ°} = 0` for
`TwistedRealStructure.twistByGrading`, valid for both `ε'' = 1` and `ε'' = -1`. -/
theorem twistByGrading_twistedFirstOrder (E : TauCeti.EvenSpectralTriple A H) {ε ε' ε'' : ℤ}
    (R : E.toSpectralTriple.RealStructure ε ε') (hε'' : ε'' ^ 2 = 1)
    (hγJ : ∀ x : H, R.conj (E.grading x) = ε'' • E.grading (R.conj x)) (a a' b b' : A) :
    (EvenTwistedSpectralTriple.twistByGrading E).twistedCommutator (a, a') *
        (twistByGrading E R hε'' hγJ).oppRep (b, b') =
      (twistByGrading E R hε'' hγJ).oppTwistRep (b, b') *
        (EvenTwistedSpectralTriple.twistByGrading E).twistedCommutator (a, a') :=
  (twistByGrading E R hε'' hγJ).twistedCommutator_mul_oppRep (a, a') (b, b')

end TwistByGradingReal
end TwistedRealStructure
end EvenTwistedSpectralTriple

section AnticommutingTransparency
variable {A H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- Bounded anticommuting commutator identity on `twistingRepPosMap`:
`M * π_+(a) - π_-(a) * M = P_-(γ) * (M * π(a) - π(a) * M)`. -/
theorem mul_twistingRepPosMap_sub_twistingRepNegMap_of_anticommute {γ M : H →L[ℂ] H}
    (π : A → H →L[ℂ] H) (hγM : γ * M = -(M * γ)) (a : A) :
    M * twistingRepPosMap γ π a - twistingRepNegMap γ π a * M =
      chiralProjNeg γ * (M * π a - π a * M) := by
  rw [mul_twistingRepPosMap_of_anticommute π hγM a]; abel

/-- Bounded anticommuting commutator identity on `twistingRepNegMap`:
`M * π_-(a) - π_+(a) * M = P_+(γ) * (M * π(a) - π(a) * M)`. -/
theorem mul_twistingRepNegMap_sub_twistingRepPosMap_of_anticommute {γ M : H →L[ℂ] H}
    (π : A → H →L[ℂ] H) (hγM : γ * M = -(M * γ)) (a : A) :
    M * twistingRepNegMap γ π a - twistingRepPosMap γ π a * M =
      chiralProjPos γ * (M * π a - π a * M) := by
  rw [mul_twistingRepNegMap_of_anticommute π hγM a]; abel

end AnticommutingTransparency

namespace EvenTwistedSpectralTriple
section AnticommutingPerturbation
variable {A H : Type*} [NonUnitalNonAssocSemiring A] [Module ℂ A] [Star A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Explicit flip-twisted commutator of an anticommuting operator `M` with
`(twistByGrading E).rep`. -/
theorem twistByGrading_anticommute_commutator_eq (E : TauCeti.EvenSpectralTriple A H)
    {M : H →L[ℂ] H} (hγM : E.grading * M = -(M * E.grading)) (a a' : A) :
    M * (twistByGrading E).rep (a, a') -
        (twistByGrading E).rep ((twistByGrading E).twist (a, a')) * M =
      chiralProjNeg E.grading * (M * E.rep a - E.rep a * M) +
        chiralProjPos E.grading * (M * E.rep a' - E.rep a' * M) := by
  rw [twistByGrading_rep, doubledStarAlgHom_apply, twistByGrading_twist, flipStarAlgEquiv_apply,
    doubledStarAlgHom_apply]
  exact twistedCommutator_doubledRepMap_of_anticommute E.rep hγM (a, a')

/-- **Anticommuting bounded perturbation transparency**: if `M` anticommutes with `E.grading` and
commutes with `E.rep x` for all `x : A`, then `M` has vanishing flip-twisted commutator with
`(twistByGrading E).rep`. -/
theorem twistByGrading_anticommute_commutator (E : TauCeti.EvenSpectralTriple A H)
    {M : H →L[ℂ] H} (hγM : E.grading * M = -(M * E.grading))
    (hMπ : ∀ x : A, Commute M (E.rep x)) (a a' : A) :
    M * (twistByGrading E).rep (a, a') -
        (twistByGrading E).rep ((twistByGrading E).twist (a, a')) * M = 0 := by
  rw [twistByGrading_anticommute_commutator_eq E hγM a a',
    sub_eq_zero.mpr (hMπ a).eq, sub_eq_zero.mpr (hMπ a').eq, mul_zero, mul_zero, add_zero]

/-- Twisted commutator of a bounded odd self-adjoint perturbation of `twistByGrading E`:
`[D + M, (a, a')]_ρ = [D, (a, a')]_ρ + P_-(γ) [M, a] + P_+(γ) [M, a']`. -/
theorem perturb_twistByGrading_twistedCommutator (E : TauCeti.EvenSpectralTriple A H)
    (M : H →L[ℂ] H) (hM : IsSelfAdjoint M)
    (hγM : (twistByGrading E).grading * M = -(M * (twistByGrading E).grading))
    (a a' : A) :
    ((twistByGrading E).perturb M hM hγM).twistedCommutator (a, a') =
      (twistByGrading E).twistedCommutator (a, a') +
        (chiralProjNeg E.grading * (M * E.rep a - E.rep a * M) +
          chiralProjPos E.grading * (M * E.rep a' - E.rep a' * M)) := by
  have h := ((twistByGrading E).toTwistedSpectralTriple.perturb_twistedCommutator M hM (a, a'))
  change ((twistByGrading E).perturb M hM hγM).twistedCommutator (a, a') = _ at h
  rw [h, twistByGrading_anticommute_commutator_eq E hγM a a']

/-- **Transparency under `E.rep`-commuting odd perturbations**: if `M` is self-adjoint,
anticommutes with `E.grading`, and commutes with `E.rep`, then perturbing `twistByGrading E` by
`M` leaves every twisted commutator unchanged. -/
theorem perturb_twistByGrading_twistedCommutator_of_commute (E : TauCeti.EvenSpectralTriple A H)
    (M : H →L[ℂ] H) (hM : IsSelfAdjoint M)
    (hγM : (twistByGrading E).grading * M = -(M * (twistByGrading E).grading))
    (hMπ : ∀ x : A, Commute M (E.rep x)) (a a' : A) :
    ((twistByGrading E).perturb M hM hγM).twistedCommutator (a, a') =
      (twistByGrading E).twistedCommutator (a, a') := by
  rw [perturb_twistByGrading_twistedCommutator E M hM hγM a a',
    sub_eq_zero.mpr (hMπ a).eq, sub_eq_zero.mpr (hMπ a').eq, mul_zero, mul_zero, add_zero,
    add_zero]

end AnticommutingPerturbation
end EvenTwistedSpectralTriple

section CommutingGradingObstruction
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Commuting-grading obstruction**: when `γ` is an involution commuting with `D` on `D.domain`
and `T` is `D`-Lipschitz, `(P_+(γ) T, P_-(γ) T)` is twisted `D`-Lipschitz if and only if
`x ↦ T (D x)` is bounded on `D.domain`. -/
theorem isTwistedOperatorLipschitz_doubledRepMap_left_iff_of_commute_dirac {D : H →ₗ.[ℂ] H}
    {γ T : H →L[ℂ] H} (hd : Dense (D.domain : Set H)) (hγ2 : γ * γ = 1)
    (hγdom : ∀ x : D.domain, γ x ∈ D.domain)
    (hDγ : ∀ x : D.domain, D ⟨γ x, hγdom x⟩ = γ (D x))
    (hT : D.IsOperatorLipschitz T) :
    D.IsTwistedOperatorLipschitz (chiralProjPos γ * T) (chiralProjNeg γ * T) ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x : D.domain, ‖T (D x)‖ ≤ C * ‖(x : H)‖ := by
  have hPdom (x : D.domain) : (chiralProjPos γ * T) x ∈ D.domain := by
    have hTx : T x ∈ D.domain := hT.map_mem_domain x
    rw [mul_apply_eq_comp, chiralProjPos_apply]
    exact D.domain.smul_mem (2⁻¹ : ℂ) (D.domain.add_mem hTx (hγdom ⟨T x, hTx⟩))
  have hPeq (x : D.domain) :
      D ⟨(chiralProjPos γ * T) x, hPdom x⟩ - (chiralProjNeg γ * T) (D x) =
        chiralProjPos γ (D.commutatorCLM hd hT (x : H)) + γ (T (D x)) := by
    have hTx : T x ∈ D.domain := hT.map_mem_domain x
    have hsub : (⟨(chiralProjPos γ * T) x, hPdom x⟩ : D.domain) =
        (2⁻¹ : ℂ) • (⟨T x, hTx⟩ + ⟨γ (T x), hγdom ⟨T x, hTx⟩⟩) :=
      Subtype.ext (by simp [mul_apply_eq_comp])
    rw [hsub, D.map_smul, D.map_add, hDγ ⟨T x, hTx⟩, D.commutatorCLM_apply_coe hd hT x,
      mul_apply_eq_comp, chiralProjPos_apply, chiralProjNeg_apply, map_sub]
    module
  refine ⟨fun hlip ↦ ?_, fun ⟨C, hC0, hC⟩ ↦ ?_⟩
  · obtain ⟨C₁, hC₁0, hC₁⟩ := hlip.exists_norm_sub_le
    refine ⟨‖γ‖ * (C₁ + ‖chiralProjPos γ * D.commutatorCLM hd hT‖),
      mul_nonneg (norm_nonneg _) (add_nonneg hC₁0 (norm_nonneg _)), fun x ↦ ?_⟩
    have heq : γ (T (D x)) =
        (D ⟨(chiralProjPos γ * T) x, hPdom x⟩ - (chiralProjNeg γ * T) (D x)) -
          (chiralProjPos γ * D.commutatorCLM hd hT) (x : H) := by
      rw [hPeq x, mul_apply_eq_comp]; abel
    have hγle : ‖γ (T (D x))‖ ≤ (C₁ + ‖chiralProjPos γ * D.commutatorCLM hd hT‖) * ‖(x : H)‖ := by
      rw [heq]
      calc ‖_ - _‖
          ≤ ‖D ⟨(chiralProjPos γ * T) x, hPdom x⟩ - (chiralProjNeg γ * T) (D x)‖ +
              ‖(chiralProjPos γ * D.commutatorCLM hd hT) (x : H)‖ := norm_sub_le _ _
        _ ≤ C₁ * ‖(x : H)‖ + ‖chiralProjPos γ * D.commutatorCLM hd hT‖ * ‖(x : H)‖ :=
              add_le_add (by simpa using hC₁ x)
                ((chiralProjPos γ * D.commutatorCLM hd hT).le_opNorm (x : H))
        _ = (C₁ + ‖chiralProjPos γ * D.commutatorCLM hd hT‖) * ‖(x : H)‖ := by ring
    have h1 : T (D x) = γ (γ (T (D x))) := by
      simpa [mul_apply_eq_comp] using (congrArg (fun L : H →L[ℂ] H ↦ L (T (D x))) hγ2).symm
    calc ‖T (D x)‖ = ‖γ (γ (T (D x)))‖ := by conv_lhs => rw [h1]
      _ ≤ ‖γ‖ * ‖γ (T (D x))‖ := γ.le_opNorm _
      _ ≤ ‖γ‖ * ((C₁ + ‖chiralProjPos γ * D.commutatorCLM hd hT‖) * ‖(x : H)‖) :=
            mul_le_mul_of_nonneg_left hγle (norm_nonneg γ)
      _ = ‖γ‖ * (C₁ + ‖chiralProjPos γ * D.commutatorCLM hd hT‖) * ‖(x : H)‖ := by ring
  · refine ⟨hPdom, ‖chiralProjPos γ * D.commutatorCLM hd hT‖ + ‖γ‖ * C,
      add_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) hC0), fun x ↦ ?_⟩
    rw [hPeq x]
    have h1 : ‖chiralProjPos γ (D.commutatorCLM hd hT (x : H))‖ ≤
        ‖chiralProjPos γ * D.commutatorCLM hd hT‖ * ‖(x : H)‖ := by
      simpa [mul_apply_eq_comp] using (chiralProjPos γ * D.commutatorCLM hd hT).le_opNorm (x : H)
    have h2 : ‖γ (T (D x))‖ ≤ ‖γ‖ * C * ‖(x : H)‖ :=
      (γ.le_opNorm _).trans ((mul_le_mul_of_nonneg_left (hC x) (norm_nonneg γ)).trans_eq
        (mul_assoc _ _ _).symm)
    exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

/-- Specialization of the commuting-grading obstruction to `T = 1`: when `γ` commutes with `D`,
`(chiralProjPos γ, chiralProjNeg γ)` is twisted `D`-Lipschitz iff `D` is bounded on `D.domain`. -/
theorem isTwistedOperatorLipschitz_chiralProjPos_neg_iff_of_commute_dirac {D : H →ₗ.[ℂ] H}
    {γ : H →L[ℂ] H} (hd : Dense (D.domain : Set H)) (hγ2 : γ * γ = 1)
    (hγdom : ∀ x : D.domain, γ x ∈ D.domain)
    (hDγ : ∀ x : D.domain, D ⟨γ x, hγdom x⟩ = γ (D x)) :
    D.IsTwistedOperatorLipschitz (chiralProjPos γ) (chiralProjNeg γ) ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x : D.domain, ‖D x‖ ≤ C * ‖(x : H)‖ := by
  simpa only [mul_one, one_apply_eq_self] using
    isTwistedOperatorLipschitz_doubledRepMap_left_iff_of_commute_dirac
      hd hγ2 hγdom hDγ (LinearPMap.IsOperatorLipschitz.one D)

/-- **Infinite-dimensional compact-resolvent obstruction**: on an infinite-dimensional Hilbert
space, if `D` is self-adjoint with compact resolvent and `γ` is an involution commuting with `D`,
then `(chiralProjPos γ, chiralProjNeg γ)` cannot be twisted `D`-Lipschitz. -/
theorem not_isTwistedOperatorLipschitz_of_commute_dirac_of_hasCompactResolvent
    {D : H →ₗ.[ℂ] H} {γ : H →L[ℂ] H} (hDsa : IsSelfAdjoint D) (hc : D.HasCompactResolvent)
    (hinf : ¬ FiniteDimensional ℂ H) (hγ2 : γ * γ = 1)
    (hγdom : ∀ x : D.domain, γ x ∈ D.domain)
    (hDγ : ∀ x : D.domain, D ⟨γ x, hγdom x⟩ = γ (D x)) :
    ¬ D.IsTwistedOperatorLipschitz (chiralProjPos γ) (chiralProjNeg γ) := by
  rw [isTwistedOperatorLipschitz_chiralProjPos_neg_iff_of_commute_dirac
    hDsa.dense_domain hγ2 hγdom hDγ]
  rintro ⟨C, hC0, hC⟩
  let D₀ : H →L[ℂ] H := (D.toFun.mkContinuous C hC).extend (Submodule.subtypeL D.domain)
  have hD₀_apply (x : D.domain) : D₀ (x : H) = D x :=
    ContinuousLinearMap.extend_eq _ hDsa.dense_domain.denseRange_val
      isUniformEmbedding_subtype_val.isUniformInducing x
  have hres_id : (I • (1 : H →L[ℂ] H) - D₀) * D.resolvent I = 1 := by
    ext y
    let ry : D.domain := ⟨D.resolvent I y, D.resolvent_mem_domain hDsa.I_mem_resolventSet y⟩
    rw [mul_apply_eq_comp, one_apply_eq_self, _root_.sub_apply, _root_.smul_apply,
      one_apply_eq_self, hD₀_apply ry, D.apply_resolvent hDsa.I_mem_resolventSet y]
    abel
  have hid_comp : IsCompactOperator (id : H → H) := by
    have hmul := (hc.isCompactOperator_resolvent hDsa.I_mem_resolventSet).clm_comp
      (I • (1 : H →L[ℂ] H) - D₀)
    change IsCompactOperator ⇑((I • (1 : H →L[ℂ] H) - D₀) * D.resolvent I) at hmul
    rwa [hres_id] at hmul
  exact hinf (FiniteDimensional.of_isCompactOperator_id hid_comp)

end CommutingGradingObstruction

section Witnesses
private abbrev E22 := EuclideanSpace ℂ (Fin 2 × Fin 2)

private def fin2Flip : Fin 2 → Fin 2
  | 0 => 1
  | 1 => 0

private def fin2Sign : Fin 2 → ℂ
  | 0 => 1
  | 1 => -1

private def pairCoord (p : ℂ × ℂ) (k : Fin 2) : ℂ := if k = 0 then p.1 else p.2

private def diagCLM (f : Fin 2 × Fin 2 → ℂ) : E22 →L[ℂ] E22 :=
  LinearMap.toContinuousLinearMap
    { toFun ψ := WithLp.toLp 2 fun ij ↦ f ij * ψ.ofLp ij
      map_add' x y := by ext ij; simp [mul_add]
      map_smul' c x := by ext ij; simp [mul_left_comm] }

@[simp] private theorem diagCLM_apply (f : Fin 2 × Fin 2 → ℂ) (ψ : E22) (ij : Fin 2 × Fin 2) :
    (diagCLM f ψ).ofLp ij = f ij * ψ.ofLp ij := rfl

private theorem isSelfAdjoint_diagCLM {f : Fin 2 × Fin 2 → ℂ}
    (hf : ∀ ij, starRingEnd ℂ (f ij) = f ij) : IsSelfAdjoint (diagCLM f) := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
  refine ContinuousLinearMap.ext fun η ↦ ext_inner_left ℂ fun ξ ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  simp only [diagCLM_apply, RCLike.inner_apply, map_mul, hf]; ring

private def permCLM (σ : (Fin 2 × Fin 2) ≃ (Fin 2 × Fin 2)) : E22 →L[ℂ] E22 :=
  LinearMap.toContinuousLinearMap
    { toFun ψ := WithLp.toLp 2 fun ij ↦ ψ.ofLp (σ ij)
      map_add' x y := by ext ij; simp
      map_smul' c x := by ext ij; simp }

@[simp] private theorem permCLM_apply (σ : (Fin 2 × Fin 2) ≃ (Fin 2 × Fin 2)) (ψ : E22)
    (ij : Fin 2 × Fin 2) : (permCLM σ ψ).ofLp ij = ψ.ofLp (σ ij) := rfl

private theorem isSelfAdjoint_permCLM (σ : (Fin 2 × Fin 2) ≃ (Fin 2 × Fin 2))
    (hσ : ∀ ij, σ (σ ij) = ij) : IsSelfAdjoint (permCLM σ) := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
  refine ContinuousLinearMap.ext fun η ↦ ext_inner_left ℂ fun ξ ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply, PiLp.inner_apply]
  simp only [permCLM_apply, RCLike.inner_apply]
  calc ∑ i, η.ofLp i * starRingEnd ℂ (ξ.ofLp (σ i))
      = ∑ i, η.ofLp (σ (σ i)) * starRingEnd ℂ (ξ.ofLp (σ i)) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hσ i]
    _ = ∑ j, η.ofLp (σ j) * starRingEnd ℂ (ξ.ofLp j) :=
          Equiv.sum_comp σ fun j ↦ η.ofLp (σ j) * starRingEnd ℂ (ξ.ofLp j)

private def permConj (σ : (Fin 2 × Fin 2) ≃ (Fin 2 × Fin 2)) : E22 ≃ₗᵢ⋆[ℂ] E22 where
  toFun ψ := WithLp.toLp 2 fun ij ↦ starRingEnd ℂ (ψ.ofLp (σ ij))
  invFun ψ := WithLp.toLp 2 fun ij ↦ starRingEnd ℂ (ψ.ofLp (σ.symm ij))
  left_inv ψ := by ext ij; simp
  right_inv ψ := by ext ij; simp
  map_add' x y := by ext ij; simp
  map_smul' c x := by ext ij; simp
  norm_map' ψ := by
    simp only [PiLp.norm_eq_of_L2]; congr 1
    exact (Finset.sum_congr rfl fun ij _ ↦ by simp).trans
      (Equiv.sum_comp σ fun ij ↦ ‖ψ.ofLp ij‖ ^ 2)

@[simp] private theorem permConj_apply (σ : (Fin 2 × Fin 2) ≃ (Fin 2 × Fin 2)) (ψ : E22)
    (ij : Fin 2 × Fin 2) : (permConj σ ψ).ofLp ij = starRingEnd ℂ (ψ.ofLp (σ ij)) := rfl

@[simp] private theorem permConj_symm_apply (σ : (Fin 2 × Fin 2) ≃ (Fin 2 × Fin 2)) (ψ : E22)
    (ij : Fin 2 × Fin 2) :
    ((permConj σ).symm ψ).ofLp ij = starRingEnd ℂ (ψ.ofLp (σ.symm ij)) := rfl

private def pairRep (c : Fin 2 × Fin 2 → Fin 2) : (ℂ × ℂ) →⋆ₙₐ[ℂ] E22 →L[ℂ] E22 where
  toFun p := diagCLM fun ij ↦ pairCoord p (c ij)
  map_smul' c' p := by ext ψ ij; by_cases hc : c ij = 0 <;> simp [pairCoord, hc, mul_assoc]
  map_zero' := by ext ψ ij; simp [pairCoord]
  map_add' p q := by ext ψ ij; by_cases hc : c ij = 0 <;> simp [pairCoord, hc, add_mul]
  map_mul' p q := by ext ψ ij; by_cases hc : c ij = 0 <;> simp [pairCoord, hc, mul_assoc]
  map_star' p := by
    refine ContinuousLinearMap.ext fun η ↦ ext_inner_left ℂ fun ξ ↦ ?_
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      PiLp.inner_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    by_cases hc : c ij = 0 <;> (simp [pairCoord, hc]; ring)

@[simp] private theorem pairRep_apply (c : Fin 2 × Fin 2 → Fin 2) (p : ℂ × ℂ) (ψ : E22)
    (ij : Fin 2 × Fin 2) : (pairRep c p ψ).ofLp ij = pairCoord p (c ij) * ψ.ofLp ij := rfl

private theorem antiunitaryConjCLM_permConj_pairRep (σ : (Fin 2 × Fin 2) ≃ (Fin 2 × Fin 2))
    (c : Fin 2 × Fin 2 → Fin 2) (b : ℂ × ℂ) (ψ : E22) (ij : Fin 2 × Fin 2) :
    (TauCeti.SpectralTriple.antiunitaryConjCLM (permConj σ) (pairRep c (star b)) ψ).ofLp ij =
      pairCoord b (c (σ ij)) * ψ.ofLp ij := by
  rw [TauCeti.SpectralTriple.antiunitaryConjCLM_apply, permConj_apply, pairRep_apply,
    permConj_symm_apply, σ.symm_apply_apply, map_mul, RCLike.conj_conj]
  by_cases hc : c (σ ij) = 0 <;> simp [pairCoord, hc]

private theorem commutator_ofFiniteDimensional {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace ℂ H'] [CompleteSpace H'] [FiniteDimensional ℂ H']
    (π : (ℂ × ℂ) →⋆ₙₐ[ℂ] H' →L[ℂ] H') (D₀ : H' →L[ℂ] H') (hD₀ : IsSelfAdjoint D₀)
    (γ : H' →L[ℂ] H') (hγ : IsSelfAdjoint γ) (hγγ : γ * γ = 1) (hγπ : ∀ a, Commute γ (π a))
    (hγD : γ * D₀ = -(D₀ * γ)) (a : ℂ × ℂ) :
    (TauCeti.EvenSpectralTriple.ofFiniteDimensional π D₀ hD₀ γ hγ hγγ hγπ hγD).commutator a =
      D₀ * π a - π a * D₀ := by
  let E := TauCeti.EvenSpectralTriple.ofFiniteDimensional π D₀ hD₀ γ hγ hγγ hγπ hγD
  rw [E.commutator_def a]
  exact E.dirac.commutatorCLM_unique E.dense_domain (E.isOperatorLipschitz_rep a) fun _ ↦ rfl

private theorem chiralProjPos_diagCLM_apply (g : Fin 2 × Fin 2 → ℂ) (ψ : E22)
    (ij : Fin 2 × Fin 2) :
    (chiralProjPos (diagCLM g) ψ).ofLp ij = 2⁻¹ * (1 + g ij) * ψ.ofLp ij := by
  rw [chiralProjPos_apply]; simp; ring

private theorem chiralProjNeg_diagCLM_apply (g : Fin 2 × Fin 2 → ℂ) (ψ : E22)
    (ij : Fin 2 × Fin 2) :
    (chiralProjNeg (diagCLM g) ψ).ofLp ij = 2⁻¹ * (1 - g ij) * ψ.ofLp ij := by
  rw [chiralProjNeg_apply]; simp; ring

private def σFst : (Fin 2 × Fin 2) ≃ (Fin 2 × Fin 2) where
  toFun ij := (fin2Flip ij.1, ij.2); invFun ij := (fin2Flip ij.1, ij.2)
  left_inv := fun ⟨i, _⟩ ↦ by fin_cases i <;> rfl
  right_inv := fun ⟨i, _⟩ ↦ by fin_cases i <;> rfl

private def σSnd : (Fin 2 × Fin 2) ≃ (Fin 2 × Fin 2) where
  toFun ij := (ij.1, fin2Flip ij.2); invFun ij := (ij.1, fin2Flip ij.2)
  left_inv := fun ⟨_, j⟩ ↦ by fin_cases j <;> rfl
  right_inv := fun ⟨_, j⟩ ↦ by fin_cases j <;> rfl

private def σBoth : (Fin 2 × Fin 2) ≃ (Fin 2 × Fin 2) where
  toFun ij := (fin2Flip ij.1, fin2Flip ij.2); invFun ij := (fin2Flip ij.1, fin2Flip ij.2)
  left_inv := fun ⟨i, j⟩ ↦ by fin_cases i <;> fin_cases j <;> rfl
  right_inv := fun ⟨i, j⟩ ↦ by fin_cases i <;> fin_cases j <;> rfl

private def wCoord1 : Fin 2 × Fin 2 → Fin 2 := Prod.fst

private def wCoord2 : Fin 2 × Fin 2 → Fin 2 := fun ij ↦ if ij = (1, 1) then 1 else 0

private def wGrad1 : Fin 2 × Fin 2 → ℂ := fun ij ↦ fin2Sign ij.1 * fin2Sign ij.2

private def wGrad2 : Fin 2 × Fin 2 → ℂ := fun ij ↦ fin2Sign ij.2

private def wDirac1 : E22 →L[ℂ] E22 := permCLM σFst + permCLM σSnd

private def wDirac2 : E22 →L[ℂ] E22 := permCLM σBoth

private theorem isSelfAdjoint_wDirac1 : IsSelfAdjoint wDirac1 :=
  (isSelfAdjoint_permCLM σFst σFst.left_inv).add (isSelfAdjoint_permCLM σSnd σSnd.left_inv)

private theorem isSelfAdjoint_wDirac2 : IsSelfAdjoint wDirac2 :=
  isSelfAdjoint_permCLM σBoth σBoth.left_inv

private def wEven1 : TauCeti.EvenSpectralTriple (ℂ × ℂ) E22 :=
  TauCeti.EvenSpectralTriple.ofFiniteDimensional (pairRep wCoord1) wDirac1
    isSelfAdjoint_wDirac1 (diagCLM wGrad1) (isSelfAdjoint_diagCLM fun ⟨i, j⟩ ↦ by
      fin_cases i <;> fin_cases j <;> simp [wGrad1, fin2Sign])
    (by ext ψ ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [wGrad1, fin2Sign])
    (fun p ↦ by ext ψ ij; simp [mul_left_comm])
    (by ext ψ ⟨i, j⟩; fin_cases i <;> fin_cases j <;>
      simp [wDirac1, wGrad1, σFst, σSnd, fin2Flip, fin2Sign] <;> ring)

private def wEven2 : TauCeti.EvenSpectralTriple (ℂ × ℂ) E22 :=
  TauCeti.EvenSpectralTriple.ofFiniteDimensional (pairRep wCoord2) wDirac2
    isSelfAdjoint_wDirac2 (diagCLM wGrad2)
    (isSelfAdjoint_diagCLM fun ⟨_, j⟩ ↦ by fin_cases j <;> simp [wGrad2, fin2Sign])
    (by ext ψ ⟨_, j⟩; fin_cases j <;> simp [wGrad2, fin2Sign])
    (fun p ↦ by ext ψ ij; simp [mul_left_comm])
    (by ext ψ ⟨i, j⟩; fin_cases i <;> fin_cases j <;>
      simp [wDirac2, wGrad2, σBoth, fin2Flip, fin2Sign])

@[simp] private theorem wEven1_rep : wEven1.rep = pairRep wCoord1 := rfl

@[simp] private theorem wEven1_grading : wEven1.grading = diagCLM wGrad1 := rfl

@[simp] private theorem wEven2_rep : wEven2.rep = pairRep wCoord2 := rfl

@[simp] private theorem wEven2_grading : wEven2.grading = diagCLM wGrad2 := rfl

private theorem wEven1_commutator (a : ℂ × ℂ) :
    wEven1.commutator a = wDirac1 * pairRep wCoord1 a - pairRep wCoord1 a * wDirac1 :=
  commutator_ofFiniteDimensional ..

private theorem wEven2_commutator (a : ℂ × ℂ) :
    wEven2.commutator a = wDirac2 * pairRep wCoord2 a - pairRep wCoord2 a * wDirac2 :=
  commutator_ofFiniteDimensional ..

private def wReal1 : wEven1.toSpectralTriple.RealStructure 1 1 where
  conj := permConj (Equiv.prodComm (Fin 2) (Fin 2))
  eps_sq := by norm_num
  epsPrime_sq := by norm_num
  conj_conj ψ := by ext ⟨i, j⟩; simp
  conj_mem_domain _ := Submodule.mem_top
  dirac_conj := fun ⟨ψ, _⟩ ↦ by
    ext ⟨i, j⟩; rw [one_smul]
    change (wDirac1 (permConj (Equiv.prodComm (Fin 2) (Fin 2)) ψ)).ofLp (i, j) =
      starRingEnd ℂ ((wDirac1 ψ).ofLp (j, i))
    simp [wDirac1, σFst, σSnd, add_comm]
  commute_rep_oppRep a b := by
    ext ψ ij; simp only [mul_apply_eq_comp, wEven1_rep, pairRep_apply,
      antiunitaryConjCLM_permConj_pairRep]; ring
  commute_commutator_oppRep a b := by
    ext ψ ⟨i, j⟩
    rw [wEven1_commutator, wEven1_rep]; simp only [_root_.sub_apply, mul_apply_eq_comp]
    have hv : TauCeti.SpectralTriple.antiunitaryConjCLM
          (permConj (Equiv.prodComm (Fin 2) (Fin 2))) (pairRep wCoord1 (star b)) ψ =
        WithLp.toLp 2 fun kl ↦ pairCoord b (wCoord1 kl.swap) * ψ.ofLp kl := by
      ext kl; exact antiunitaryConjCLM_permConj_pairRep _ wCoord1 b ψ kl
    rw [antiunitaryConjCLM_permConj_pairRep, hv]
    fin_cases i <;> fin_cases j <;>
      simp [wDirac1, σFst, σSnd, wCoord1, fin2Flip, pairCoord] <;> ring

private def wReal2 : wEven2.toSpectralTriple.RealStructure 1 1 where
  conj := permConj σSnd
  eps_sq := by norm_num
  epsPrime_sq := by norm_num
  conj_conj ψ := by ext ⟨i, j⟩; fin_cases j <;> simp [σSnd, fin2Flip]
  conj_mem_domain _ := Submodule.mem_top
  dirac_conj := fun ⟨ψ, _⟩ ↦ by
    ext ⟨i, j⟩; rw [one_smul]
    change (wDirac2 (permConj σSnd ψ)).ofLp (i, j) =
      starRingEnd ℂ ((wDirac2 ψ).ofLp (σSnd (i, j)))
    dsimp [wDirac2, σBoth, σSnd]
  commute_rep_oppRep a b := by
    ext ψ ij; simp only [mul_apply_eq_comp, wEven2_rep, pairRep_apply,
      antiunitaryConjCLM_permConj_pairRep]; ring
  commute_commutator_oppRep a b := by
    ext ψ ⟨i, j⟩
    rw [wEven2_commutator, wEven2_rep]; simp only [_root_.sub_apply, mul_apply_eq_comp]
    have hv : TauCeti.SpectralTriple.antiunitaryConjCLM (permConj σSnd)
          (pairRep wCoord2 (star b)) ψ =
        WithLp.toLp 2 fun kl ↦ pairCoord b (wCoord2 (σSnd kl)) * ψ.ofLp kl := by
      ext kl; exact antiunitaryConjCLM_permConj_pairRep σSnd wCoord2 b ψ kl
    rw [antiunitaryConjCLM_permConj_pairRep, hv]
    fin_cases i <;> fin_cases j <;>
      simp [wDirac2, σBoth, σSnd, wCoord2, fin2Flip, pairCoord] <;> ring

open EvenTwistedSpectralTriple in
/-- **Non-degenerate minimal-twist real-structure witnesses (`ε'' = 1` and `ε'' = -1`)**:
`EuclideanSpace ℂ (Fin 2 × Fin 2)` carries compact even spectral triples `E₁, E₂` over `ℂ × ℂ`
with real structures `R₁, R₂` of signs `ε'' = 1` and `ε'' = -1` such that `twistByGrading E₁`
and `twistByGrading E₂` are compact, have nontrivial grading and non-identity flip twist, preserve
the twisted first-order condition, and fail untwisted commutation between `twistedCommutator` and
`oppRep`. -/
theorem exists_evenTwistedSpectralTriple_twistByGrading :
    ∃ (E₁ : TauCeti.EvenSpectralTriple (ℂ × ℂ) (EuclideanSpace ℂ (Fin 2 × Fin 2)))
      (R₁ : E₁.toSpectralTriple.RealStructure 1 1)
      (hγ₁ : ∀ x, R₁.conj (E₁.grading x) = (1 : ℤ) • E₁.grading (R₁.conj x))
      (E₂ : TauCeti.EvenSpectralTriple (ℂ × ℂ) (EuclideanSpace ℂ (Fin 2 × Fin 2)))
      (R₂ : E₂.toSpectralTriple.RealStructure 1 1)
      (hγ₂ : ∀ x, R₂.conj (E₂.grading x) = (-1 : ℤ) • E₂.grading (R₂.conj x)),
      let T₁ := EvenTwistedSpectralTriple.twistByGrading E₁
      let RT₁ := EvenTwistedSpectralTriple.TwistedRealStructure.twistByGrading E₁ R₁
        (ε'' := 1) (by norm_num) hγ₁
      let T₂ := EvenTwistedSpectralTriple.twistByGrading E₂
      let RT₂ := EvenTwistedSpectralTriple.TwistedRealStructure.twistByGrading E₂ R₂
        (ε'' := -1) (by norm_num) hγ₂
      T₁.IsCompact ∧ T₁.grading ≠ 1 ∧ T₁.twist ≠ StarAlgEquiv.refl ℂ _ ∧
        (∃ a b, ¬ Commute (T₁.twistedCommutator a) (RT₁.oppRep b)) ∧
        T₂.IsCompact ∧ T₂.grading ≠ 1 ∧ T₂.twist ≠ StarAlgEquiv.refl ℂ _ ∧
        (∃ a b, ¬ Commute (T₂.twistedCommutator a) (RT₂.oppRep b)) := by
  have hγ₁ : ∀ x : E22,
      wReal1.conj (wEven1.grading x) = (1 : ℤ) • wEven1.grading (wReal1.conj x) := by
    intro ψ; ext ⟨i, j⟩; rw [one_smul]
    change (permConj (Equiv.prodComm (Fin 2) (Fin 2)) (diagCLM wGrad1 ψ)).ofLp (i, j) =
      (diagCLM wGrad1 (permConj (Equiv.prodComm (Fin 2) (Fin 2)) ψ)).ofLp (i, j)
    fin_cases i <;> fin_cases j <;> simp [wGrad1, fin2Sign]
  have hγ₂ : ∀ x : E22,
      wReal2.conj (wEven2.grading x) = (-1 : ℤ) • wEven2.grading (wReal2.conj x) := by
    intro ψ; ext ⟨i, j⟩; rw [neg_one_zsmul]
    change (permConj σSnd (diagCLM wGrad2 ψ)).ofLp (i, j) =
      -(diagCLM wGrad2 (permConj σSnd ψ)).ofLp (i, j)
    fin_cases j <;> simp [wGrad2, σSnd, fin2Flip, fin2Sign]
  let T₁ := EvenTwistedSpectralTriple.twistByGrading wEven1
  let RT₁ := EvenTwistedSpectralTriple.TwistedRealStructure.twistByGrading wEven1 wReal1
    (ε'' := 1) (by norm_num) hγ₁
  let T₂ := EvenTwistedSpectralTriple.twistByGrading wEven2
  let RT₂ := EvenTwistedSpectralTriple.TwistedRealStructure.twistByGrading wEven2 wReal2
    (ε'' := -1) (by norm_num) hγ₂
  let e01 : E22 := WithLp.toLp 2 fun ij ↦ if ij = (0, 1) then (1 : ℂ) else 0
  let e00 : E22 := WithLp.toLp 2 fun ij ↦ if ij = (0, 0) then (1 : ℂ) else 0
  have hgr1 : T₁.grading ≠ 1 := fun hg ↦ by
    have hev := congrArg (fun L : E22 →L[ℂ] E22 ↦ (L e01).ofLp (0, 1)) hg
    change (diagCLM wGrad1 e01).ofLp (0, 1) = e01.ofLp (0, 1) at hev
    simp [wGrad1, fin2Sign, e01] at hev; norm_num at hev
  have hgr2 : T₂.grading ≠ 1 := fun hg ↦ by
    have hev := congrArg (fun L : E22 →L[ℂ] E22 ↦ (L e01).ofLp (0, 1)) hg
    change (diagCLM wGrad2 e01).ofLp (0, 1) = e01.ofLp (0, 1) at hev
    simp [wGrad2, fin2Sign, e01] at hev; norm_num at hev
  have htw1 : T₁.twist ≠ StarAlgEquiv.refl ℂ _ := fun hρ ↦ by
    have hev := congrArg (fun φ ↦ (φ ((1, 0), (0, 0))).1.1) hρ; simp [T₁] at hev
  have htw2 : T₂.twist ≠ StarAlgEquiv.refl ℂ _ := fun hρ ↦ by
    have hev := congrArg (fun φ ↦ (φ ((1, 0), (0, 0))).1.1) hρ; simp [T₂] at hev
  have hfail1 : ¬ Commute (T₁.twistedCommutator ((1, 0), 0)) (RT₁.oppRep ((1, 0), 0)) := by
    intro hcomm
    have hev := congrArg (fun L : E22 →L[ℂ] E22 ↦ (L e00).ofLp (1, 0)) hcomm.eq
    rw [twistByGrading_twistedCommutator_fst_zero,
      TwistedRealStructure.twistByGrading_oppRep_of_epsDoublePrime_eq_one
        wEven1 wReal1 (by norm_num) hγ₁ rfl] at hev
    simp only [wReal1.oppRep_zero, mul_zero, add_zero, mul_apply_eq_comp, wEven1_grading,
      wEven1_commutator] at hev
    have ho1 : wReal1.oppRep (1, 0) e00 = e00 := by
      ext ⟨i, j⟩; rw [wReal1.oppRep_def]
      change (TauCeti.SpectralTriple.antiunitaryConjCLM
        (permConj (Equiv.prodComm (Fin 2) (Fin 2))) (pairRep wCoord1 (star (1, 0))) e00).ofLp
          (i, j) = e00.ofLp (i, j)
      rw [antiunitaryConjCLM_permConj_pairRep]
      fin_cases i <;> fin_cases j <;> simp [wCoord1, pairCoord, e00]
    have hp1 : chiralProjPos (diagCLM wGrad1) e00 = e00 := by
      ext ⟨i, j⟩; rw [chiralProjPos_diagCLM_apply]
      fin_cases i <;> fin_cases j <;> simp [wGrad1, fin2Sign, e00]; norm_num
    have hlhs : (chiralProjNeg (diagCLM wGrad1) ((wDirac1 * pairRep wCoord1 (1, 0) -
        pairRep wCoord1 (1, 0) * wDirac1) e00)).ofLp (1, 0) = 1 := by
      rw [chiralProjNeg_diagCLM_apply]
      simp [wGrad1, wDirac1, σFst, σSnd, wCoord1, fin2Flip, fin2Sign, pairCoord, e00]; norm_num
    have hrhs : (chiralProjPos (diagCLM wGrad1) (wReal1.oppRep (1, 0)
        (chiralProjNeg (diagCLM wGrad1) ((wDirac1 * pairRep wCoord1 (1, 0) -
          pairRep wCoord1 (1, 0) * wDirac1) e00)))).ofLp (1, 0) = 0 := by
      rw [chiralProjPos_diagCLM_apply]; simp [wGrad1, fin2Sign]
    rw [ho1, hp1, hlhs, hrhs] at hev; norm_num at hev
  have hfail2 : ¬ Commute (T₂.twistedCommutator ((1, 0), 0)) (RT₂.oppRep ((1, 0), 0)) := by
    intro hcomm
    have hev := congrArg (fun L : E22 →L[ℂ] E22 ↦ (L e00).ofLp (1, 1)) hcomm.eq
    rw [twistByGrading_twistedCommutator_fst_zero,
      TwistedRealStructure.twistByGrading_oppRep_of_epsDoublePrime_eq_neg_one
        wEven2 wReal2 (by norm_num) hγ₂ rfl] at hev
    simp only [wReal2.oppRep_zero, mul_zero, add_zero, mul_apply_eq_comp, wEven2_grading,
      wEven2_commutator] at hev
    have hm0 : chiralProjNeg (diagCLM wGrad2) (wReal2.oppRep (1, 0) e00) = 0 := by
      ext ⟨i, j⟩; rw [chiralProjNeg_diagCLM_apply, wReal2.oppRep_def]
      change 2⁻¹ * (1 - wGrad2 (i, j)) * (TauCeti.SpectralTriple.antiunitaryConjCLM
        (permConj σSnd) (pairRep wCoord2 (star (1, 0))) e00).ofLp (i, j) = 0
      rw [antiunitaryConjCLM_permConj_pairRep]
      fin_cases i <;> fin_cases j <;> simp [wGrad2, σSnd, wCoord2, fin2Flip, fin2Sign, pairCoord,
        e00]
    have hpe11 : chiralProjNeg (diagCLM wGrad2) ((wDirac2 * pairRep wCoord2 (1, 0) -
        pairRep wCoord2 (1, 0) * wDirac2) e00) =
        WithLp.toLp 2 fun ij ↦ if ij = (1, 1) then (1 : ℂ) else 0 := by
      ext ⟨i, j⟩; rw [chiralProjNeg_diagCLM_apply]
      fin_cases i <;> fin_cases j <;>
        simp [wGrad2, wDirac2, σBoth, wCoord2, fin2Flip, fin2Sign, pairCoord, e00]; norm_num
    have hrhs : (chiralProjNeg (diagCLM wGrad2) (wReal2.oppRep (1, 0)
        (WithLp.toLp 2 fun ij ↦ if ij = (1, 1) then (1 : ℂ) else 0))).ofLp (1, 1) = 1 := by
      rw [chiralProjNeg_diagCLM_apply, wReal2.oppRep_def]
      change 2⁻¹ * (1 - wGrad2 (1, 1)) * (TauCeti.SpectralTriple.antiunitaryConjCLM
        (permConj σSnd) (pairRep wCoord2 (star (1, 0))) _).ofLp (1, 1) = 1
      rw [antiunitaryConjCLM_permConj_pairRep]
      simp [wGrad2, σSnd, wCoord2, fin2Flip, fin2Sign, pairCoord]; norm_num
    rw [hm0, map_zero, hpe11, hrhs] at hev; simp at hev
  exact ⟨wEven1, wReal1, hγ₁, wEven2, wReal2, hγ₂,
    (EvenTwistedSpectralTriple.isCompact_twistByGrading_iff _).mpr
      (TauCeti.SpectralTriple.isCompact_ofFiniteDimensional _ wDirac1 isSelfAdjoint_wDirac1),
    hgr1, htw1, ⟨((1, 0), 0), ((1, 0), 0), hfail1⟩,
    (EvenTwistedSpectralTriple.isCompact_twistByGrading_iff _).mpr
      (TauCeti.SpectralTriple.isCompact_ofFiniteDimensional _ wDirac2 isSelfAdjoint_wDirac2),
    hgr2, htw2, ⟨((1, 0), 0), ((1, 0), 0), hfail2⟩⟩

section SpinorSharpness
open TauCeti.SmoothNoncommutativeTorus

private def zeroModeSignSeq : ℓ^∞(ℤ × ℤ, ℂ) :=
  ⟨fun x : ℤ × ℤ ↦ if x = (0, 0) then 1 else -1, memℓp_infty ⟨1, by
    rintro _ ⟨x, rfl⟩; by_cases hx : x = (0, 0) <;> simp [hx]⟩⟩

private def zeroModeGrading : SpinorHilbert →L[ℂ] SpinorHilbert :=
  spinorDiagCLM (lp.diagonalCLM zeroModeSignSeq)

private lemma zeroModeGrading_fst (ξ : SpinorHilbert) (x : ℤ × ℤ) :
    (zeroModeGrading ξ).fst x = (if x = (0, 0) then 1 else -1) * ξ.fst x := by
  simp [zeroModeGrading, lp.diagonalCLM_apply, zeroModeSignSeq]

private lemma zeroModeGrading_snd (ξ : SpinorHilbert) (x : ℤ × ℤ) :
    (zeroModeGrading ξ).snd x = (if x = (0, 0) then 1 else -1) * ξ.snd x := by
  simp [zeroModeGrading, lp.diagonalCLM_apply, zeroModeSignSeq]

private lemma not_finiteDimensional_spinorHilbert : ¬ FiniteDimensional ℂ SpinorHilbert := by
  intro hfin
  let mode : ℕ → SpinorHilbert := fun n ↦
    WithLp.toLp 2 (lp.single (E := fun _ : ℤ × ℤ ↦ ℂ) 2 ((n : ℤ), (0 : ℤ)) (1 : ℂ), 0)
  have hli : LinearIndependent ℂ mode := by
    refine linearIndependent_iff'.2 fun s g hsum n hn ↦ ?_
    have h0 := congr_arg (fun ξ : SpinorHilbert ↦ ξ.fst ((n : ℤ), (0 : ℤ))) hsum
    rw [WithLp.zero_fst, lp.coeFn_zero, Pi.zero_apply] at h0
    have hsum_eval : (∑ k ∈ s, g k • mode k).fst ((n : ℤ), (0 : ℤ)) = g n := by
      change ((WithLp.fstL 2 ℂ ℓ^2(ℤ × ℤ, ℂ) ℓ^2(ℤ × ℤ, ℂ))
          (∑ k ∈ s, g k • mode k)) ((n : ℤ), (0 : ℤ)) = g n
      rw [map_sum, lp.coeFn_sum, Finset.sum_apply, Finset.sum_eq_single n]
      · simp [mode]
      · intro k _ hk
        have hne : ((n : ℤ), (0 : ℤ)) ≠ ((k : ℤ), (0 : ℤ)) := fun h ↦
          hk (Int.natCast_inj.mp (congrArg Prod.fst h)).symm
        simp [mode, hne]
      · intro hn'; exact False.elim (hn' hn)
    exact hsum_eval ▸ h0
  exact Module.Finite.not_linearIndependent_of_infinite _ hli

/-- **Sharpness of Dirac-anticommutation**: there exists an infinite-dimensional compact spectral
triple `S` over `ℂ` (with `S.rep 1 = 1` and `∀ a, S.commutator a = 0`) and a nontrivial
self-adjoint involution `γ` (`γ * γ = 1`, `γ ≠ 1`, `γ ≠ -1`, commuting with `S.rep`) that
**commutes** with `S.dirac` on `S.dirac.domain`; consequently,
`(doubledStarAlgHom γ S.rep ... (1, 0), doubledStarAlgHom γ S.rep ... (0, 1))` fails to be
twisted `S.dirac`-Lipschitz, and no minimal twist exists with representation
`doubledStarAlgHom γ S.rep ...`. -/
theorem exists_commute_dirac_not_twistByGrading :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (S : TauCeti.SpectralTriple ℂ H) (γ : H →L[ℂ] H)
      (hγ2 : γ * γ = 1) (hγsa : IsSelfAdjoint γ) (hcomm : ∀ a, Commute γ (S.rep a))
      (hγdom : ∀ x : S.dirac.domain, γ x ∈ S.dirac.domain),
      ¬ FiniteDimensional ℂ H ∧ S.IsCompact ∧ S.rep 1 = 1 ∧ (∀ a, S.commutator a = 0) ∧
        γ ≠ 1 ∧ γ ≠ -1 ∧
        (∀ x : S.dirac.domain, S.dirac ⟨γ x, hγdom x⟩ = γ (S.dirac x)) ∧
        ¬ S.dirac.IsTwistedOperatorLipschitz
            (doubledStarAlgHom γ S.rep hγ2 hγsa hcomm (1, 0))
            (doubledStarAlgHom γ S.rep hγ2 hγsa hcomm (0, 1)) ∧
        ¬ ∃ T : TwistedSpectralTriple ℂ (ℂ × ℂ) H,
            T.IsMinimalTwist S.rep S.dirac ∧
              T.rep = doubledStarAlgHom γ S.rep hγ2 hγsa hcomm := by
  let π : ℂ →⋆ₙₐ[ℂ] SpinorHilbert →L[ℂ] SpinorHilbert :=
    (StarAlgHom.ofId ℂ (SpinorHilbert →L[ℂ] SpinorHilbert)).toNonUnitalStarAlgHom
  let S : TauCeti.SpectralTriple ℂ SpinorHilbert :=
    TauCeti.SpectralTriple.ofHasCompactResolvent π flatDirac isSelfAdjoint_flatDirac
      (fun a ↦ by
        rw [show π a = a • (1 : SpinorHilbert →L[ℂ] SpinorHilbert) from
          Algebra.algebraMap_eq_smul_one a]
        exact (LinearPMap.IsOperatorLipschitz.one flatDirac).smul a)
      hasCompactResolvent_flatDirac
  have hγ2 : zeroModeGrading * zeroModeGrading = 1 := by
    ext ξ; refine spinor_ext ?_ ?_ <;> ext x <;>
      simp only [mul_apply_eq_comp, zeroModeGrading_fst, zeroModeGrading_snd] <;>
      by_cases hx : x = (0, 0) <;> simp [hx]
  have hγsa : IsSelfAdjoint zeroModeGrading := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff']
    refine ContinuousLinearMap.ext fun ξ ↦ ext_inner_left ℂ fun η ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right, WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, lp.inner_eq_tsum]
    congr 1 <;> refine tsum_congr fun x ↦ ?_ <;>
      by_cases hx : x = (0, 0) <;> simp [zeroModeGrading_fst, zeroModeGrading_snd, hx]
  have hcomm (a : ℂ) : Commute zeroModeGrading (S.rep a) :=
    (Algebra.commutes a zeroModeGrading).symm
  have hγdom (x : S.dirac.domain) : zeroModeGrading (x : SpinorHilbert) ∈ S.dirac.domain := by
    change zeroModeGrading (x : SpinorHilbert) ∈ flatDirac.domain
    rw [mem_flatDirac_domain_iff]
    refine (mem_flatDirac_domain_iff.mp x.2).congr fun p ↦ ?_
    dsimp only; rw [zeroModeGrading_fst, zeroModeGrading_snd]
    by_cases hp : p = (0, 0) <;> simp [hp]
  have hDγ (x : S.dirac.domain) :
      S.dirac ⟨zeroModeGrading (x : SpinorHilbert), hγdom x⟩ = zeroModeGrading (S.dirac x) := by
    let xf : flatDirac.domain := ⟨x.1, x.2⟩
    change flatDirac ⟨zeroModeGrading (xf : SpinorHilbert), hγdom x⟩ =
      zeroModeGrading (flatDirac xf)
    refine spinor_ext ?_ ?_ <;> ext p
    · simp only [flatDirac_apply_fst, zeroModeGrading_fst, zeroModeGrading_snd]; ring
    · simp only [flatDirac_apply_snd, zeroModeGrading_fst, zeroModeGrading_snd]; ring
  have hS1 : S.rep 1 = 1 := map_one (StarAlgHom.ofId ℂ (SpinorHilbert →L[ℂ] SpinorHilbert))
  have hScomm (a : ℂ) : S.commutator a = 0 := by
    rw [S.commutator_def a]
    have hsm := (LinearPMap.IsOperatorLipschitz.one S.dirac).smul a
    refine (LinearPMap.commutatorCLM_congr S.dense_domain (S.isOperatorLipschitz_rep a) hsm
      (Algebra.algebraMap_eq_smul_one a)).trans ?_
    rw [S.dirac.commutatorCLM_smul S.dense_domain a (.one S.dirac),
      S.dirac.commutatorCLM_one S.dense_domain, smul_zero]
  have hne1 : zeroModeGrading ≠ 1 := fun h1 ↦ by
    let e10 : SpinorHilbert :=
      WithLp.toLp 2 (lp.single (E := fun _ : ℤ × ℤ ↦ ℂ) 2 ((1 : ℤ), (0 : ℤ)) (1 : ℂ), 0)
    have hev := congrArg (fun L : SpinorHilbert →L[ℂ] SpinorHilbert ↦
      (L e10).fst ((1 : ℤ), (0 : ℤ))) h1
    rw [zeroModeGrading_fst] at hev; simp [e10] at hev; norm_num at hev
  have hne_neg1 : zeroModeGrading ≠ -1 := fun hm1 ↦ by
    let e00 : SpinorHilbert :=
      WithLp.toLp 2 (lp.single (E := fun _ : ℤ × ℤ ↦ ℂ) 2 ((0 : ℤ), (0 : ℤ)) (1 : ℂ), 0)
    have hev := congrArg (fun L : SpinorHilbert →L[ℂ] SpinorHilbert ↦
      (L e00).fst ((0 : ℤ), (0 : ℤ))) hm1
    rw [zeroModeGrading_fst] at hev; simp [e00] at hev; norm_num at hev
  have hnot_lip : ¬ S.dirac.IsTwistedOperatorLipschitz
      (doubledStarAlgHom zeroModeGrading S.rep hγ2 hγsa hcomm (1, 0))
      (doubledStarAlgHom zeroModeGrading S.rep hγ2 hγsa hcomm (0, 1)) := by
    have hl : doubledStarAlgHom zeroModeGrading S.rep hγ2 hγsa hcomm (1, 0) =
        chiralProjPos zeroModeGrading := by
      rw [doubledStarAlgHom_apply, doubledRepMap_def, twistingRepPosMap_def,
        twistingRepNegMap_def]
      dsimp only; rw [hS1, map_zero, mul_one, mul_zero, add_zero]
    have hr : doubledStarAlgHom zeroModeGrading S.rep hγ2 hγsa hcomm (0, 1) =
        chiralProjNeg zeroModeGrading := by
      rw [doubledStarAlgHom_apply, doubledRepMap_def, twistingRepPosMap_def,
        twistingRepNegMap_def]
      dsimp only; rw [hS1, map_zero, mul_zero, zero_add, mul_one]
    rw [hl, hr]
    exact not_isTwistedOperatorLipschitz_of_commute_dirac_of_hasCompactResolvent
      isSelfAdjoint_flatDirac hasCompactResolvent_flatDirac not_finiteDimensional_spinorHilbert
      hγ2 hγdom hDγ
  refine ⟨SpinorHilbert, inferInstance, inferInstance, inferInstance, S, zeroModeGrading, hγ2,
    hγsa, hcomm, hγdom, not_finiteDimensional_spinorHilbert, hasCompactResolvent_flatDirac, hS1,
    hScomm, hne1, hne_neg1, hDγ, hnot_lip, fun ⟨T, hmin, hrep⟩ ↦ ?_⟩
  rcases hmin with ⟨hD, htw, _⟩
  have hlip := T.isTwistedOperatorLipschitz_rep (1, 0)
  rw [hD, htw, flipStarAlgEquiv_apply, Prod.swap_prod_mk, hrep] at hlip
  exact hnot_lip hlip

end SpinorSharpness
end Witnesses

end NoncommutativeGeometry
end
