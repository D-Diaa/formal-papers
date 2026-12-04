module

public import PaperLib.Algebra.LieRinehartAlgebra.Basic.Action
public import PaperLib.Algebra.LieRinehartAlgebra.Basic.Equiv
public import PaperLib.Algebra.LieRinehartAlgebra.Basic.Ideal
public import PaperLib.Geometry.Manifold.CourantAlgebroid.Dorfman
public import PaperLib.Geometry.Manifold.PoissonManifold.CotangentAlgebroid
public import PaperLib.Geometry.Manifold.PoissonManifold.Symplectic

/-!
# Lie–Rinehart Dirac Subalgebras, Graph Dirac Theorems, and Euclidean Witnesses

Building on `PaperLib.Geometry.Manifold.CourantAlgebroid.Dorfman` and
`PaperLib.Geometry.Manifold.PoissonManifold`, this module develops the Lie–Rinehart algebra
structure on Dirac subalgebras, graph criteria for two-forms and Poisson bivectors, and separation
witnesses on Euclidean spaces:

1. **Lie–Rinehart Dirac subalgebras**: `TauCeti.TwistedDiracSections` and `TauCeti.DiracSections`,
   endowed with their induced `LieAlgebra ℝ` and `LieRinehartAlgebra ℝ C^∞⟮I, M; ℝ⟯` structures
   along `courantAnchor`.
2. **Two-form and Poisson bivector graph Dirac theorems**:
   `TauCeti.isTwistedDiracSubalgebra_twoFormGraph_iff`,
   `TauCeti.isTwistedDiracSubalgebra_twoFormGraph_iff_mextDerivₗ_eq_neg`,
   `TauCeti.isDiracSubalgebra_twoFormGraph_iff_isClosed`, `TauCeti.bivectorGraph`,
   `TauCeti.dorfmanBracket_bivectorGraph_apply`, `TauCeti.isDiracSubalgebra_bivectorGraph`, and
   the Lie and Lie–Rinehart isomorphisms `TauCeti.cotangentSectionsToBivectorDiracLieEquiv` and
   `TauCeti.cotangentSectionsToBivectorDiracLieRinehartEquiv` onto
   `hB.cotangentLieAlgebroid.Sections`.
3. **Euclidean non-vacuity and separation witnesses**:
   `EuclideanSpace.isDiracSubalgebra_darboux_and_not_isCourantIsotropic_top` on `ℝ²` and
   `EuclideanSpace.exists_twoFormGraph_isotropic_and_not_isDiracSubalgebra` on `ℝ³`.

## Main declarations

- `TauCeti.IsCourantIsotropic.twistedDorfmanBracket_self_eq_zero`,
  `TauCeti.IsCourantIsotropic.twistedDorfmanBracket_swap`.
- `TauCeti.TwistedDiracSections`, `TauCeti.DiracSections`,
  `TauCeti.TwistedDiracSections.instLieRinehartAlgebra`.
- `TauCeti.isTwistedDiracSubalgebra_twoFormGraph_iff`,
  `TauCeti.isTwistedDiracSubalgebra_twoFormGraph_iff_mextDerivₗ_eq_neg`,
  `TauCeti.isDiracSubalgebra_twoFormGraph_iff_isClosed`.
- `TauCeti.bivectorGraphMap`, `TauCeti.bivectorGraph`, `TauCeti.isCourantIsotropic_bivectorGraph`,
  `TauCeti.dorfmanBracket_bivectorGraph_apply`, `TauCeti.isDiracSubalgebra_bivectorGraph`,
  `TauCeti.cotangentSectionsToBivectorDiracLinearEquiv`,
  `TauCeti.cotangentSectionsToBivectorDiracLieEquiv`,
  `TauCeti.cotangentSectionsToBivectorDiracLieRinehartEquiv`.
- `EuclideanSpace.isDiracSubalgebra_darboux_and_not_isCourantIsotropic_top`,
  `EuclideanSpace.exists_twoFormGraph_isotropic_and_not_isDiracSubalgebra`.
-/

public section

noncomputable section

open Bundle Filter Manifold VectorField TauCeti
open scoped ContDiff LieRinehartAlgebra Manifold Topology

/-! ### Lie–Rinehart structure of Dirac subalgebras and graph Dirac theorems -/

namespace TauCeti

section DiracAndGraphs
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- On an isotropic submodule `L`, `twistedDorfmanBracket H_flux` restricts to an alternating
bracket: `⟦e, e⟧_H = 0` for all `e ∈ L`. -/
theorem IsCourantIsotropic.twistedDorfmanBracket_self_eq_zero
    {L : Submodule C^∞⟮I, M; ℝ⟯ (GeneralizedTangentSection I M)} (hL : IsCourantIsotropic L)
    (H_flux : SmoothForm I M ℝ 3) {e : GeneralizedTangentSection I M} (he : e ∈ L) :
    twistedDorfmanBracket H_flux e e = 0 := by
  rw [twistedDorfmanBracket_self, (isCourantIsotropic_iff L).mp hL e he e he, map_zero, smul_zero]

/-- On an isotropic submodule `L`, `twistedDorfmanBracket H_flux` is skew-symmetric:
`⟦e₁, e₂⟧_H = -⟦e₂, e₁⟧_H` for all `e₁, e₂ ∈ L`. -/
theorem IsCourantIsotropic.twistedDorfmanBracket_swap
    {L : Submodule C^∞⟮I, M; ℝ⟯ (GeneralizedTangentSection I M)} (hL : IsCourantIsotropic L)
    (H_flux : SmoothForm I M ℝ 3) {e₁ e₂ : GeneralizedTangentSection I M}
    (he₁ : e₁ ∈ L) (he₂ : e₂ ∈ L) :
    twistedDorfmanBracket H_flux e₁ e₂ = -twistedDorfmanBracket H_flux e₂ e₁ := by
  have h := twistedDorfmanBracket_add_swap H_flux e₁ e₂
  rw [(isCourantIsotropic_iff L).mp hL e₁ he₁ e₂ he₂, map_zero] at h
  exact eq_neg_of_add_eq_zero_left h

/-- Bundled section carrier of an `H`-twisted Dirac subalgebra `L ⊆ Γ(𝕋M)` when `H_flux` is closed
(`dH = 0`), endowed with its induced `LieAlgebra ℝ` and `LieRinehartAlgebra ℝ C^∞⟮I, M; ℝ⟯`
structures via `courantAnchor`. -/
def TwistedDiracSections {H_flux : SmoothForm I M ℝ 3} (_hH : H_flux.IsClosed)
    {L : Submodule C^∞⟮I, M; ℝ⟯ (GeneralizedTangentSection I M)}
    (_hL : IsTwistedDiracSubalgebra H_flux L) : Type _ := ↥L

/-- Bundled section carrier of an untwisted Dirac subalgebra `L ⊆ Γ(𝕋M)`. -/
abbrev DiracSections {L : Submodule C^∞⟮I, M; ℝ⟯ (GeneralizedTangentSection I M)}
    (hL : IsDiracSubalgebra L) : Type _ :=
  TwistedDiracSections SmoothForm.isClosed_zero hL.isTwistedDiracSubalgebra

namespace TwistedDiracSections
variable {H_flux : SmoothForm I M ℝ 3} {hH : H_flux.IsClosed}
  {L : Submodule C^∞⟮I, M; ℝ⟯ (GeneralizedTangentSection I M)}
  {hL : IsTwistedDiracSubalgebra H_flux L}

/-- Additive group structure on `TwistedDiracSections hH hL` inherited from `L`. -/
instance instAddCommGroup : AddCommGroup (TwistedDiracSections hH hL) :=
  inferInstanceAs (AddCommGroup ↥L)

/-- Real module structure on `TwistedDiracSections hH hL` inherited from `L`. -/
instance instModule : Module ℝ (TwistedDiracSections hH hL) := inferInstanceAs (Module ℝ ↥L)

/-- `C^∞(M, ℝ)`-module structure on `TwistedDiracSections hH hL` inherited from `L`. -/
instance instModuleContMDiffMap : Module C^∞⟮I, M; ℝ⟯ (TwistedDiracSections hH hL) :=
  inferInstanceAs (Module C^∞⟮I, M; ℝ⟯ ↥L)

/-- Scalar tower instance on `TwistedDiracSections hH hL` inherited from `L`. -/
instance instIsScalarTower : IsScalarTower ℝ C^∞⟮I, M; ℝ⟯ (TwistedDiracSections hH hL) :=
  inferInstanceAs (IsScalarTower ℝ C^∞⟮I, M; ℝ⟯ ↥L)

/-- Commuting scalar actions on `TwistedDiracSections hH hL` inherited from `L`. -/
instance instSMulCommClass : SMulCommClass ℝ C^∞⟮I, M; ℝ⟯ (TwistedDiracSections hH hL) :=
  inferInstanceAs (SMulCommClass ℝ C^∞⟮I, M; ℝ⟯ ↥L)

/-- `C^∞(M, ℝ)`-linear identification of `TwistedDiracSections hH hL` with the underlying
submodule `L`. -/
def sectionsEquiv : TwistedDiracSections hH hL ≃ₗ[C^∞⟮I, M; ℝ⟯] ↥L := LinearEquiv.refl _ _

/-- Induced Lie ring structure on `TwistedDiracSections hH hL` via `twistedDorfmanBracket H_flux`.
-/
instance instLieRing : LieRing (TwistedDiracSections hH hL) where
  bracket s t := sectionsEquiv.symm
    ⟨twistedDorfmanBracket H_flux (sectionsEquiv s).1 (sectionsEquiv t).1,
      hL.mem_twistedDorfmanBracket (sectionsEquiv s).2 (sectionsEquiv t).2⟩
  add_lie _ _ _ := sectionsEquiv.injective <| Subtype.ext <| by simp [LinearMap.add_apply]
  lie_add _ _ _ := sectionsEquiv.injective <| Subtype.ext <| by simp
  lie_self s := sectionsEquiv.injective <| Subtype.ext <| by
    simp only [LinearEquiv.apply_symm_apply, map_zero, Submodule.coe_zero]
    exact hL.isCourantIsotropic.twistedDorfmanBracket_self_eq_zero H_flux (sectionsEquiv s).2
  leibniz_lie s t u := sectionsEquiv.injective <| Subtype.ext <| by
    simp only [map_add, LinearEquiv.apply_symm_apply, Submodule.coe_add]
    exact twistedDorfmanBracket_leibniz_of_isClosed hH (sectionsEquiv s).1 (sectionsEquiv t).1
      (sectionsEquiv u).1

/-- The Lie bracket on `TwistedDiracSections hH hL` agrees with `twistedDorfmanBracket H_flux` on
underlying generalized tangent sections. -/
@[simp, grind =] theorem coe_sectionsEquiv_lie (s t : TwistedDiracSections hH hL) :
    ((sectionsEquiv ⁅s, t⁆ : ↥L) : GeneralizedTangentSection I M) =
      twistedDorfmanBracket H_flux (sectionsEquiv s).1 (sectionsEquiv t).1 :=
  congrArg Subtype.val (sectionsEquiv.apply_symm_apply _)

/-- Induced real Lie algebra structure on `TwistedDiracSections hH hL`. -/
instance instLieAlgebra : LieAlgebra ℝ (TwistedDiracSections hH hL) where
  lie_smul c s t := sectionsEquiv.injective <| Subtype.ext <| by
    rw [coe_sectionsEquiv_lie, LinearMapClass.map_smul_of_tower sectionsEquiv c,
      LinearMapClass.map_smul_of_tower sectionsEquiv c, Submodule.coe_smul_of_tower,
      Submodule.coe_smul_of_tower, coe_sectionsEquiv_lie, map_smul]

/-- Action of `TwistedDiracSections hH hL` on smooth functions along `courantAnchor`. -/
instance instLieRingModule : LieRingModule (TwistedDiracSections hH hL) C^∞⟮I, M; ℝ⟯ where
  bracket s f := vectorFieldDerivation (courantAnchor (sectionsEquiv s).1) f
  add_lie _ _ _ := by simp only [map_add, Submodule.coe_add, add_apply]
  lie_add _ f g := map_add _ f g
  leibniz_lie s t f := by
    ext x
    have h2 : minSmoothness ℝ 2 ≤ ∞ := by simp
    have : IsManifold I (minSmoothness ℝ 2) M := .of_le h2
    have hvf : ∀ u : TwistedDiracSections hH hL,
        ⇑(vectorFieldDerivation (sectionsEquiv u).1.1 f) =
          fun y ↦ mvfderiv I f y ((sectionsEquiv u).1.1 y) :=
      fun u ↦ funext (ContMDiffSection.vectorFieldDerivation_apply_apply _ f)
    change vectorFieldDerivation (courantAnchor (sectionsEquiv s).1)
        (vectorFieldDerivation (courantAnchor (sectionsEquiv t).1) f) x =
      (vectorFieldDerivation (courantAnchor (sectionsEquiv ⁅s, t⁆).1) f +
        vectorFieldDerivation (courantAnchor (sectionsEquiv t).1)
          (vectorFieldDerivation (courantAnchor (sectionsEquiv s).1) f)) x
    rw [ContMDiffMap.coe_add, Pi.add_apply, ContMDiffSection.vectorFieldDerivation_apply_apply,
      ContMDiffSection.vectorFieldDerivation_apply_apply,
      ContMDiffSection.vectorFieldDerivation_apply_apply, courantAnchor_apply, courantAnchor_apply,
      courantAnchor_apply, coe_sectionsEquiv_lie, twistedDorfmanBracket_fst,
      LieAlgebroid.tangent_bracket_apply, hvf t, hvf s,
      _root_.mvfderiv_mlieBracket f.contMDiff.contMDiffAt h2
        ((sectionsEquiv s).1.1.contMDiff.mdifferentiableAt (by simp))
        ((sectionsEquiv t).1.1.contMDiff.mdifferentiableAt (by simp))]; ring

/-- Definitional formula for the anchor action `⁅s, f⁆` of `TwistedDiracSections hH hL` on
`C^∞⟮I, M; ℝ⟯`. -/
theorem lie_def (s : TwistedDiracSections hH hL) (f : C^∞⟮I, M; ℝ⟯) :
    ⁅s, f⁆ = vectorFieldDerivation (courantAnchor (sectionsEquiv s).1) f := rfl

/-- Pointwise evaluation formula `⁅s, f⁆ x = df_x(pr₁(s)(x))` for the anchor action. -/
@[simp, grind =] theorem lie_apply (s : TwistedDiracSections hH hL) (f : C^∞⟮I, M; ℝ⟯) (x : M) :
    ⁅s, f⁆ x = mvfderiv I f x ((sectionsEquiv s).1.1 x) := by
  rw [lie_def, ContMDiffSection.vectorFieldDerivation_apply_apply, courantAnchor_apply]

/-- Real Lie module action of `TwistedDiracSections hH hL` on `C^∞(M, ℝ)`. -/
instance instLieModule : LieModule ℝ (TwistedDiracSections hH hL) C^∞⟮I, M; ℝ⟯ where
  smul_lie c s f := ContMDiffMap.ext fun x ↦ by
    rw [lie_apply, ContMDiffMap.coe_smul, Pi.smul_apply, lie_apply,
      LinearMapClass.map_smul_of_tower sectionsEquiv c, Submodule.coe_smul_of_tower,
      Prod.smul_fst, ContMDiffSection.coe_smul, Pi.smul_apply, map_smul]
  lie_smul c _ f := Derivation.map_smul _ c f

/-- `TwistedDiracSections hH hL` forms a `LieRinehartRing` over `C^∞⟮I, M; ℝ⟯`. -/
instance instLieRinehartRing : LieRinehartRing C^∞⟮I, M; ℝ⟯ (TwistedDiracSections hH hL) where
  lie_smul_eq_mul' f g s := ContMDiffMap.ext fun x ↦ by
    rw [lie_apply, map_smul, SetLike.val_smul, Prod.smul_fst, ContMDiffSection.smul_apply,
      map_smul, ContMDiffMap.coe_mul, Pi.mul_apply, lie_apply, smul_eq_mul]
  leibniz_mul_right' s f g := ContMDiffMap.ext fun x ↦ by
    rw [lie_def, lie_def, lie_def, Derivation.leibniz, ContMDiffMap.coe_add, Pi.add_apply,
      ContMDiffMap.coe_add, Pi.add_apply, ContMDiffMap.coe_mul, Pi.mul_apply, smul_eq_mul,
      smul_eq_mul, ContMDiffMap.coe_mul, ContMDiffMap.coe_mul, Pi.mul_apply, Pi.mul_apply]; ring
  leibniz_smul_right' s t f := sectionsEquiv.injective <| Subtype.ext <| by
    rw [coe_sectionsEquiv_lie, map_smul, SetLike.val_smul, twistedDorfmanBracket_smul_right,
      map_add, Submodule.coe_add, map_smul, map_smul, SetLike.val_smul, SetLike.val_smul,
      coe_sectionsEquiv_lie, lie_def]

/-- **Lie–Rinehart algebra structure of an `H`-twisted Dirac subalgebra** over `C^∞(M, ℝ)`. -/
instance instLieRinehartAlgebra :
    LieRinehartAlgebra ℝ C^∞⟮I, M; ℝ⟯ (TwistedDiracSections hH hL) where

end TwistedDiracSections

/-- **Two-form graph twisted Dirac criterion**: `twoFormGraph σ` is an `H`-twisted Dirac subalgebra
if and only if `ι_Y ι_X(H + dσ) = 0` for all smooth vector fields `X, Y`. -/
theorem isTwistedDiracSubalgebra_twoFormGraph_iff (H_flux : SmoothForm I M ℝ 3)
    (σ : SmoothForm I M ℝ 2) : IsTwistedDiracSubalgebra H_flux (twoFormGraph σ) ↔
      ∀ X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯,
        ((H_flux + mextDerivₗ I 2 σ).interior X).interior Y = 0 := by
  have hbr : ∀ X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯,
      twistedDorfmanBracket H_flux (X, σ.interior X) (Y, σ.interior Y) =
        ((LieAlgebroid.tangent I M).bracket X Y,
          σ.interior ((LieAlgebroid.tangent I M).bracket X Y) +
            ((H_flux + mextDerivₗ I 2 σ).interior X).interior Y) := fun X Y ↦ by
    have hg := congrArg Prod.snd (twistedDorfmanBracket_bFieldGauge H_flux σ (X, 0) (Y, 0))
    simp only [bFieldGauge_def, zero_add, twistedDorfmanBracket_fst, twistedDorfmanBracket_snd,
      map_zero, SmoothForm.interior_zero, sub_zero] at hg
    exact Prod.ext (by simp) (by rw [twistedDorfmanBracket_snd]; exact hg.trans (add_comm _ _))
  rw [isTwistedDiracSubalgebra_iff]
  refine ⟨fun ⟨_, hcl⟩ X Y ↦ ?_,
    fun h ↦ ⟨fun e₁ he₁ e₂ he₂ ↦
      (isCourantIsotropic_iff _).mp (isCourantIsotropic_twoFormGraph σ) e₁ he₁ e₂ he₂, ?_⟩⟩
  · have hm := hcl _ ((mem_twoFormGraph_iff σ (X, σ.interior X)).mpr rfl)
      _ ((mem_twoFormGraph_iff σ (Y, σ.interior Y)).mpr rfl)
    rw [hbr, mem_twoFormGraph_iff] at hm; dsimp only at hm
    exact add_left_cancel
      (hm.trans (add_zero (σ.interior ((LieAlgebroid.tangent I M).bracket X Y))).symm)
  · rintro ⟨X, α⟩ he₁ ⟨Y, β⟩ he₂
    rw [mem_twoFormGraph_iff] at he₁ he₂ ⊢; dsimp only at he₁ he₂
    rw [he₁, he₂, hbr X Y, h X Y, add_zero]

/-- **Hausdorff two-form graph twisted Dirac criterion**: on a Hausdorff manifold,
`twoFormGraph σ` is an `H`-twisted Dirac subalgebra if and only if `dσ = -H`. -/
theorem isTwistedDiracSubalgebra_twoFormGraph_iff_mextDerivₗ_eq_neg [T2Space M]
    (H_flux : SmoothForm I M ℝ 3) (σ : SmoothForm I M ℝ 2) :
    IsTwistedDiracSubalgebra H_flux (twoFormGraph σ) ↔ mextDerivₗ I 2 σ = -H_flux := by
  rw [isTwistedDiracSubalgebra_twoFormGraph_iff]
  have h0 : (∀ X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯,
      ((H_flux + mextDerivₗ I 2 σ).interior X).interior Y = 0) ↔
      H_flux + mextDerivₗ I 2 σ = 0 := by
    refine ⟨fun h ↦ ?_, fun h X Y ↦ by rw [h, SmoothForm.interior_zero, SmoothForm.interior_zero]⟩
    apply smoothForm_eq_zero_of_forall_interior_eq_zero; intro X
    apply smoothForm_eq_zero_of_forall_interior_eq_zero; intro Y
    exact h X Y
  rw [h0, add_comm, add_eq_zero_iff_eq_neg]

/-- **Untwisted two-form graph Dirac criterion**: on a Hausdorff manifold, `twoFormGraph σ` is an
untwisted Dirac subalgebra if and only if `σ` is closed (`dσ = 0`). -/
theorem isDiracSubalgebra_twoFormGraph_iff_isClosed [T2Space M] (σ : SmoothForm I M ℝ 2) :
    IsDiracSubalgebra (twoFormGraph σ) ↔ σ.IsClosed := by
  rw [isDiracSubalgebra_def, isTwistedDiracSubalgebra_twoFormGraph_iff_mextDerivₗ_eq_neg,
    neg_zero, SmoothForm.isClosed_iff_mextDerivₗ_eq_zero]

section PoissonBivectorGraph
variable [T2Space M] [BoundarylessManifold I M]
  {B : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯}

/-- `C^∞(M, ℝ)`-linear graph embedding `α ↦ (π♯(α), α)` of smooth one-forms into `Γ(𝕋M)`
associated to a Poisson bracket `hB`. -/
def bivectorGraphMap (hB : B.IsPoissonBracket) :
    SmoothForm I M ℝ 1 →ₗ[C^∞⟮I, M; ℝ⟯] GeneralizedTangentSection I M :=
  hB.oneFormField.prod LinearMap.id

/-- Evaluation formula `bivectorGraphMap hB α = (π♯(α), α)`. -/
@[simp, grind =] theorem bivectorGraphMap_apply (hB : B.IsPoissonBracket)
    (α : SmoothForm I M ℝ 1) : bivectorGraphMap hB α = (hB.oneFormField α, α) := by rfl

/-- Graph `L_π = {(π♯(α), α) | α ∈ Ω¹(M)}` of the Poisson sharp map inside `Γ(𝕋M)`. -/
def bivectorGraph (hB : B.IsPoissonBracket) :
    Submodule C^∞⟮I, M; ℝ⟯ (GeneralizedTangentSection I M) := LinearMap.range (bivectorGraphMap hB)

/-- Membership criterion for `bivectorGraph hB`: `(X, α) ∈ L_π` iff `X = π♯(α)`. -/
@[simp, grind =] theorem mem_bivectorGraph_iff (hB : B.IsPoissonBracket)
    (e : GeneralizedTangentSection I M) : e ∈ bivectorGraph hB ↔ e.1 = hB.oneFormField e.2 := by
  rw [bivectorGraph, LinearMap.mem_range]
  exact ⟨by rintro ⟨α, rfl⟩; simp, fun h ↦ ⟨e.2, Prod.ext (by simpa using h.symm) rfl⟩⟩

/-- The Poisson bivector graph `bivectorGraph hB` is isotropic under `courantPairing`. -/
theorem isCourantIsotropic_bivectorGraph (hB : B.IsPoissonBracket) :
    IsCourantIsotropic (bivectorGraph hB) := by
  rw [isCourantIsotropic_iff]
  rintro ⟨X, α⟩ he₁ ⟨Y, β⟩ he₂
  rw [mem_bivectorGraph_iff] at he₁ he₂; dsimp only at he₁ he₂; rw [he₁, he₂]
  ext x; rw [courantPairing_apply]; dsimp only
  rw [← SmoothForm.degreeOneEquiv_apply_apply_vec, ← SmoothForm.degreeOneEquiv_apply_apply_vec,
    ← hB.oneFormPairing_apply, ← hB.oneFormPairing_apply, hB.oneFormPairing_skew β α,
    ContMDiffMap.coe_neg, Pi.neg_apply, neg_add_cancel, ContMDiffMap.coe_zero, Pi.zero_apply]

/-- **Dorfman–Koszul graph identity**:
`⟦(π♯(α), α), (π♯(β), β)⟧ = (π♯([α, β]_π), [α, β]_π)` for all smooth one-forms `α, β`. -/
theorem dorfmanBracket_bivectorGraph_apply (hB : B.IsPoissonBracket)
    (α β : SmoothForm I M ℝ 1) : dorfmanBracket (hB.oneFormField α, α) (hB.oneFormField β, β) =
      (hB.oneFormField (hB.oneFormKoszulBracket α β), hB.oneFormKoszulBracket α β) := by
  refine Prod.ext (ContMDiffSection.ext fun x ↦ by
    rw [dorfmanBracket_fst, LieAlgebroid.tangent_bracket_apply,
      hB.oneFormField_oneFormKoszulBracket]) ?_
  dsimp only; rw [dorfmanBracket_snd]; apply Subtype.ext; rw [Submodule.coe_sub]
  change (SmoothForm.lieDeriv (hB.oneFormField α) β : RoughForm I M ℝ 1) -
      ((mextDerivₗ I 1 α).interior (hB.oneFormField β) : RoughForm I M ℝ 1) =
    (hB.oneFormKoszulBracket α β).1
  rw [SmoothForm.coe_lieDeriv, SmoothForm.coe_interior, mextDerivₗ_apply,
    hB.oneFormKoszulBracket_eq_mlieDerivForm_sub_interior]

/-- **Poisson bivector graph Dirac theorem**: the graph `bivectorGraph hB` of any Poisson bracket
`hB` is an untwisted Dirac subalgebra of `Γ(𝕋M)`. -/
theorem isDiracSubalgebra_bivectorGraph (hB : B.IsPoissonBracket) :
    IsDiracSubalgebra (bivectorGraph hB) := by
  rw [isDiracSubalgebra_iff]
  refine ⟨fun e₁ he₁ e₂ he₂ ↦
    (isCourantIsotropic_iff _).mp (isCourantIsotropic_bivectorGraph hB) e₁ he₁ e₂ he₂, ?_⟩
  rintro ⟨X, α⟩ he₁ ⟨Y, β⟩ he₂
  rw [mem_bivectorGraph_iff] at he₁ he₂ ⊢; dsimp only at he₁ he₂
  rw [he₁, he₂, dorfmanBracket_bivectorGraph_apply]

private def bivectorGraphLinearEquiv (hB : B.IsPoissonBracket) :
    SmoothForm I M ℝ 1 ≃ₗ[C^∞⟮I, M; ℝ⟯] ↥(bivectorGraph hB) where
  toFun α := ⟨bivectorGraphMap hB α, ⟨α, rfl⟩⟩
  invFun e := e.1.2
  map_add' α β := Subtype.ext (map_add (bivectorGraphMap hB) α β)
  map_smul' f α := Subtype.ext (map_smul (bivectorGraphMap hB) f α)
  left_inv _ := rfl
  right_inv e := Subtype.ext <| Prod.ext ((mem_bivectorGraph_iff hB e.1).mp e.2).symm rfl

/-- `C^∞(M, ℝ)`-linear equivalence between sections of the cotangent Lie algebroid
`hB.cotangentLieAlgebroid` and `DiracSections (isDiracSubalgebra_bivectorGraph hB)`. -/
def cotangentSectionsToBivectorDiracLinearEquiv (hB : B.IsPoissonBracket) :
    hB.cotangentLieAlgebroid.Sections ≃ₗ[C^∞⟮I, M; ℝ⟯]
      DiracSections (isDiracSubalgebra_bivectorGraph hB) :=
  (hB.cotangentLieAlgebroid.sectionsEquiv.trans
    SmoothForm.degreeOneContMDiffLinearEquiv.symm).trans <|
    (bivectorGraphLinearEquiv hB).trans TwistedDiracSections.sectionsEquiv.symm

/-- Underlying generalized tangent section of `cotangentSectionsToBivectorDiracLinearEquiv hB s`. -/
@[simp, grind =] theorem coe_sectionsEquiv_cotangentSectionsToBivectorDiracLinearEquiv
    (hB : B.IsPoissonBracket) (s : hB.cotangentLieAlgebroid.Sections) :
    ((TwistedDiracSections.sectionsEquiv
      (cotangentSectionsToBivectorDiracLinearEquiv hB s) : ↥(bivectorGraph hB)) :
        GeneralizedTangentSection I M) =
      (hB.oneFormField (SmoothForm.degreeOneEquiv.symm (hB.cotangentLieAlgebroid.sectionsEquiv s)),
        SmoothForm.degreeOneEquiv.symm (hB.cotangentLieAlgebroid.sectionsEquiv s)) := by
  simp only [cotangentSectionsToBivectorDiracLinearEquiv, LinearEquiv.trans_apply,
    TwistedDiracSections.sectionsEquiv.apply_symm_apply,
    SmoothForm.degreeOneContMDiffLinearEquiv_symm_apply]
  rfl

/-- **Lie algebra isomorphism** identifying `hB.cotangentLieAlgebroid.Sections` (the Koszul bracket
on `Ω¹(M)`) with the Dirac subalgebra `bivectorGraph hB`. -/
def cotangentSectionsToBivectorDiracLieEquiv (hB : B.IsPoissonBracket) :
    hB.cotangentLieAlgebroid.Sections ≃ₗ⁅ℝ⁆
      DiracSections (isDiracSubalgebra_bivectorGraph hB) :=
  { (cotangentSectionsToBivectorDiracLinearEquiv hB).restrictScalars ℝ with
    map_lie' := fun {s t} ↦ TwistedDiracSections.sectionsEquiv.injective <| Subtype.ext <| by
      let α := SmoothForm.degreeOneEquiv.symm (hB.cotangentLieAlgebroid.sectionsEquiv s)
      let β := SmoothForm.degreeOneEquiv.symm (hB.cotangentLieAlgebroid.sectionsEquiv t)
      have hlie : SmoothForm.degreeOneEquiv.symm (hB.cotangentLieAlgebroid.sectionsEquiv ⁅s, t⁆) =
          hB.oneFormKoszulBracket α β := SmoothForm.degreeOneEquiv.injective <| by
        rw [SmoothForm.degreeOneEquiv.apply_symm_apply, hB.cotangentLieAlgebroid.sectionsEquiv_lie,
          ← hB.cotangentLieAlgebroid_bracket_degreeOneEquiv α β,
          SmoothForm.degreeOneEquiv.apply_symm_apply, SmoothForm.degreeOneEquiv.apply_symm_apply]
      change ((TwistedDiracSections.sectionsEquiv
          (cotangentSectionsToBivectorDiracLinearEquiv hB ⁅s, t⁆) : ↥(bivectorGraph hB)) :
            GeneralizedTangentSection I M) =
        ((TwistedDiracSections.sectionsEquiv
          ⁅cotangentSectionsToBivectorDiracLinearEquiv hB s,
            cotangentSectionsToBivectorDiracLinearEquiv hB t⁆ : ↥(bivectorGraph hB)) :
            GeneralizedTangentSection I M)
      rw [coe_sectionsEquiv_cotangentSectionsToBivectorDiracLinearEquiv,
        TwistedDiracSections.coe_sectionsEquiv_lie,
        coe_sectionsEquiv_cotangentSectionsToBivectorDiracLinearEquiv,
        coe_sectionsEquiv_cotangentSectionsToBivectorDiracLinearEquiv, hlie,
        ← dorfmanBracket_def, dorfmanBracket_bivectorGraph_apply] }

/-- **Lie–Rinehart algebra isomorphism** identifying `hB.cotangentLieAlgebroid.Sections` (the Koszul
bracket on `Ω¹(M)`) with the Dirac subalgebra `bivectorGraph hB`. -/
def cotangentSectionsToBivectorDiracLieRinehartEquiv (hB : B.IsPoissonBracket) :
    hB.cotangentLieAlgebroid.Sections ≃ₗ⁅(AlgEquiv.refl : C^∞⟮I, M; ℝ⟯ ≃ₐ[ℝ] C^∞⟮I, M; ℝ⟯)⁆
      DiracSections (isDiracSubalgebra_bivectorGraph hB) where
  toLieEquiv := cotangentSectionsToBivectorDiracLieEquiv hB
  map_smul_apply' := (cotangentSectionsToBivectorDiracLinearEquiv hB).map_smul
  apply_lie' f s := ContMDiffMap.ext fun x ↦ by
    simp only [AlgEquiv.coe_refl, id_eq, LieAlgebroid.Sections.lie_apply,
      TwistedDiracSections.lie_apply]
    have hfst :=
      congrArg Prod.fst (coe_sectionsEquiv_cotangentSectionsToBivectorDiracLinearEquiv hB s)
    change mvfderiv I f x (hB.cotangentLieAlgebroid.anchor x
        (hB.cotangentLieAlgebroid.sectionsEquiv s x)) =
      mvfderiv I f x (((TwistedDiracSections.sectionsEquiv
        (cotangentSectionsToBivectorDiracLinearEquiv hB s) : ↥(bivectorGraph hB)) :
          GeneralizedTangentSection I M).1 x)
    rw [hfst, hB.cotangentLieAlgebroid_anchor, hB.sharpSection_apply, hB.oneFormField_apply,
      SmoothForm.degreeOneEquiv.apply_symm_apply]

/-- Evaluation of `cotangentSectionsToBivectorDiracLieRinehartEquiv hB` agrees with
`cotangentSectionsToBivectorDiracLieEquiv hB`. -/
@[simp, grind =] theorem cotangentSectionsToBivectorDiracLieRinehartEquiv_apply
    (hB : B.IsPoissonBracket) (s : hB.cotangentLieAlgebroid.Sections) :
    cotangentSectionsToBivectorDiracLieRinehartEquiv hB s =
      cotangentSectionsToBivectorDiracLieEquiv hB s := by rfl

end PoissonBivectorGraph
end DiracAndGraphs
end TauCeti

/-! ### Non-vacuity and separation witnesses on `EuclideanSpace` -/

namespace EuclideanSpace

section SeparationWitnesses

private def euclideanCoordField (d : ℕ) (i : Fin d) :
    Cₛ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin d)); EuclideanSpace ℝ (Fin d),
      (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) → Type _)⟯ :=
  ⟨fun _ ↦ (EuclideanSpace.basisFun (Fin d) ℝ).toBasis i,
    contMDiff_vectorSpace_iff_contDiff.2 contDiff_const⟩

private lemma mvfderiv_euclideanCoordField (d : ℕ) (i : Fin d)
    (f : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin d)), EuclideanSpace ℝ (Fin d); ℝ⟯)
    (x : EuclideanSpace ℝ (Fin d)) :
    mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) f x (euclideanCoordField d i x) =
      lineDerivation ℝ ((EuclideanSpace.basisFun (Fin d) ℝ).toBasis i) f x :=
  (mvfderiv_eq_fderiv_apply f x ((EuclideanSpace.basisFun (Fin d) ℝ).toBasis i)).trans
    (lineDerivation_apply_apply _ f x).symm

private def space3NonClosedTwoForm :
    SmoothForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) ℝ 2 :=
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  b.smoothCoord 0 • SmoothForm.wedge
    (mextDerivₗ 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 0 (SmoothForm.ofFunction (b.smoothCoord 1)))
    (mextDerivₗ 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 0 (SmoothForm.ofFunction (b.smoothCoord 2)))

/-- On `EuclideanSpace ℝ (Fin 2)`, `twoFormGraph 0` and `bivectorGraph` of
`darbouxPoissonBracket` are untwisted Dirac subalgebras, while `⊤` is not isotropic. -/
theorem isDiracSubalgebra_darboux_and_not_isCourantIsotropic_top : TauCeti.IsDiracSubalgebra
        (TauCeti.twoFormGraph
          (0 : SmoothForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) ℝ 2)) ∧
      TauCeti.IsDiracSubalgebra (TauCeti.bivectorGraph isPoissonBracket_darbouxPoissonBracket) ∧
      ¬ TauCeti.IsCourantIsotropic
        (⊤ : Submodule C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), EuclideanSpace ℝ (Fin 2); ℝ⟯
          (TauCeti.GeneralizedTangentSection 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
            (EuclideanSpace ℝ (Fin 2)))) := by
  refine ⟨(TauCeti.isDiracSubalgebra_twoFormGraph_iff_isClosed _).mpr SmoothForm.isClosed_zero,
    TauCeti.isDiracSubalgebra_bivectorGraph isPoissonBracket_darbouxPoissonBracket, fun htop ↦ ?_⟩
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let X := euclideanCoordField 2 0
  let α : SmoothForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) ℝ 1 :=
    mextDerivₗ 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 0 (SmoothForm.ofFunction (b.smoothCoord 0))
  have hpair := congrArg (· (0 : EuclideanSpace ℝ (Fin 2)))
    ((TauCeti.isCourantIsotropic_iff _).mp htop (X, α) Submodule.mem_top (X, α) Submodule.mem_top)
  rw [TauCeti.courantPairing_self_apply, ContMDiffMap.coe_zero, Pi.zero_apply] at hpair
  have hval : α.1 (0 : EuclideanSpace ℝ (Fin 2)) ![X 0] = 1 := by
    rw [← SmoothForm.degreeOneEquiv_apply_apply_vec,
      SmoothForm.degreeOneEquiv_mextDeriv_ofFunction, mvfderiv_euclideanCoordField,
      b.lineDerivation_smoothCoord 0 0]; simp
  linarith

/-- On `EuclideanSpace ℝ (Fin 3)`, there exists a smooth two-form `σ = x₀ dx₁ ∧ dx₂` whose graph
`twoFormGraph σ` is isotropic (`IsCourantIsotropic`) yet **not** an untwisted Dirac subalgebra
(`¬ IsDiracSubalgebra`), while it **is** an `H`-twisted Dirac subalgebra for `H = -dσ`. -/
theorem exists_twoFormGraph_isotropic_and_not_isDiracSubalgebra :
    ∃ σ : SmoothForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) ℝ 2,
      TauCeti.IsCourantIsotropic (TauCeti.twoFormGraph σ) ∧
        ¬ TauCeti.IsDiracSubalgebra (TauCeti.twoFormGraph σ) ∧
        TauCeti.IsTwistedDiracSubalgebra
          (-mextDerivₗ 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 2 σ) (TauCeti.twoFormGraph σ) := by
  refine ⟨space3NonClosedTwoForm, TauCeti.isCourantIsotropic_twoFormGraph _, ?_,
    (TauCeti.isTwistedDiracSubalgebra_twoFormGraph_iff_mextDerivₗ_eq_neg _ _).mpr (neg_neg _).symm⟩
  rw [TauCeti.isDiracSubalgebra_twoFormGraph_iff_isClosed]; intro hcl
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let U := euclideanCoordField 3
  have hbr : ∀ i j : Fin 3, ∀ x : EuclideanSpace ℝ (Fin 3),
      mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (U i) (U j) x = 0 :=
    fun i j x ↦ VectorField.mlieBracket_const_model_space (b i) (b j) x
  have hUd : ∀ (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)),
      MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))).tangent
        (fun y ↦ (U i y : TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          (EuclideanSpace ℝ (Fin 3)))) x := fun i _ ↦ (U i).contMDiff.mdifferentiableAt (by simp)
  have hdx : ∀ (i j : Fin 3) (y : EuclideanSpace ℝ (Fin 3)),
      (mextDerivₗ 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 0
        (SmoothForm.ofFunction (b.smoothCoord i))).1 y ![U j y] =
        if i = j then 1 else 0 := fun i j y ↦ by
    rw [← SmoothForm.degreeOneEquiv_apply_apply_vec, SmoothForm.degreeOneEquiv_mextDeriv_ofFunction,
      mvfderiv_euclideanCoordField, b.lineDerivation_smoothCoord j i]; split_ifs <;> rfl
  have hσ12 : (fun y ↦ space3NonClosedTwoForm.1 y ![U 1 y, U 2 y]) = ⇑(b.smoothCoord 0) := by
    funext y; rw [space3NonClosedTwoForm, SmoothForm.smul_contMDiffMap_apply,
      SmoothForm.wedge_apply_one_one, hdx 1 1 y, hdx 2 2 y, hdx 1 2 y, hdx 2 1 y]
    simp only [↓reduceIte, show (1 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 1 by decide,
      smul_eq_mul]; ring
  have hσ02 : (fun y ↦ space3NonClosedTwoForm.1 y ![U 0 y, U 2 y]) = fun _ ↦ (0 : ℝ) := by
    funext y; rw [space3NonClosedTwoForm, SmoothForm.smul_contMDiffMap_apply,
      SmoothForm.wedge_apply_one_one, hdx 1 0 y, hdx 2 0 y]
    simp [show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide]
  have hσ01 : (fun y ↦ space3NonClosedTwoForm.1 y ![U 0 y, U 1 y]) = fun _ ↦ (0 : ℝ) := by
    funext y; rw [space3NonClosedTwoForm, SmoothForm.smul_contMDiffMap_apply,
      SmoothForm.wedge_apply_one_one, hdx 2 0 y, hdx 2 1 y]
    simp [show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
  have hdσ := SmoothForm.mextDeriv_apply_two (φ := space3NonClosedTwoForm)
    (x := (0 : EuclideanSpace ℝ (Fin 3))) (hUd 0 0) (hUd 1 0) (hUd 2 0)
  have hz : ∀ w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 0,
      space3NonClosedTwoForm.1 0 ![0, w] = 0 :=
    fun _ ↦ (space3NonClosedTwoForm.1 0).map_coord_zero 0 (by simp)
  rw [hσ12, hσ02, hσ01, hbr 0 1 0, hbr 0 2 0, hbr 1 2 0, hz, hz, hz, mvfderiv_const, zero_apply,
    zero_apply, mvfderiv_euclideanCoordField, b.lineDerivation_smoothCoord 0 0,
    (SmoothForm.isClosed_def _).mp hcl] at hdσ
  simp at hdσ

end SeparationWitnesses
end EuclideanSpace
