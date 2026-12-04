module

public import PaperLib.NumberTheory.GaloisDeformation.Subfunctor
public import PaperLib.NumberTheory.GaloisDeformation.TangentCohomology

/-!
# Arithmetic Deformation Conditions and the Mazur–Rubin Selmer Tangent Bridge

Building on `Subfunctor`, `TangentCohomology`, and `Selmer.Defs`, this module defines the
fixed-determinant, unramified, and global locally constrained Galois deformation subfunctors, proves
they are fiber-product-closed deformation conditions (inheriting Schlessinger's conditions `(H_0)`,
`(H_1)`, `(H_2)`, and `(H_4)` under `HasScalarCentralizer`), identifies the tangent subspaces of
`fixedDetSubfunctor` and `unramifiedSubfunctor` inside $H^1(G, \mathrm{Ad}(\rho_0))$ via Jacobi's
infinitesimal determinant formula and inertia restriction, constructs the $k$-linear Mazur–Rubin
Selmer tangent isomorphism `GaloisDeformation.selmerTangentLinearEquiv`, and establishes the
universal cotangent dimension identity
`GaloisDeformation.finrank_cotangent_eq_finrank_selmerModule`.

## Main declarations

* `GaloisDeformation.fixedDetSubfunctor`,
  `GaloisDeformation.instIsStrongDeformationConditionFixedDetSubfunctor`,
  `GaloisDeformation.satisfiesH4_fixedDetSubfunctor_of_hasScalarCentralizer`,
  `GaloisDeformation.comap_deformationTangentSubmodule_fixedDetSubfunctor`.
* `GaloisDeformation.unramifiedSubfunctor`,
  `GaloisDeformation.instIsStrongDeformationConditionUnramifiedSubfunctor`,
  `GaloisDeformation.satisfiesH4_unramifiedSubfunctor_of_hasScalarCentralizer`,
  `GaloisDeformation.firstCohomologyLinearMk_mem_ker_restrictAdjointH1LinearMap_iff`,
  `GaloisDeformation.comap_deformationTangentSubmodule_unramifiedSubfunctor`.
* `GaloisDeformation.globalConstrainedSubfunctor`,
  `GaloisDeformation.instIsDeformationConditionGlobalConstrainedSubfunctor`,
  `GaloisDeformation.instIsStrongDeformationConditionGlobalConstrainedSubfunctor`,
  `GaloisDeformation.satisfiesH4_globalConstrainedSubfunctor_of_hasScalarCentralizer`,
  `GaloisDeformation.deformationSelmerStructure`,
  `GaloisDeformation.comap_deformationTangentSubmodule_globalConstrainedSubfunctor`,
  `GaloisDeformation.selmerTangentLinearEquiv`,
  `GaloisDeformation.finrank_cotangent_eq_finrank_selmerModule`.
* `GaloisDeformation.unramifiedSubfunctor_bot_eq_top`,
  `GaloisDeformation.fixedDetSubfunctor_and_unramifiedSubfunctor_lt_top`: non-vacuity and
  properness witnesses on nontrivial carriers.
-/

public section

open CategoryTheory IsLocalRing TauCeti.Deformation DualNumber TrivSqZeroExt
open Matrix (GeneralLinearGroup)

universe uG

namespace GaloisDeformation

private theorem mem_comap_deformationTangent_mk_iff
    {Λ : Type*} [CommRing Λ] {k : Type*} [Field k] [Algebra Λ k]
    {G : Type uG} [Monoid G] {n : Type*} [DecidableEq n] [Fintype n]
    {ρ₀ : G →* GeneralLinearGroup n k}
    (D : Subfunctor (deformationFunctor (Λ := Λ) ρ₀)) [IsDeformationCondition D]
    (z : NumberTheory.oneCocycleSubmodule k G (AdjointModule ρ₀)) :
    NumberTheory.firstCohomologyLinearMk k G (AdjointModule ρ₀) z ∈
        (deformationTangentSubmodule D).comap
          (deformationTangentCohomologyLinearEquiv (Λ := Λ) ρ₀).toLinearMap ↔
      (Deformation.mk ((framedTangentCohomologyLinearEquiv (Λ := Λ) ρ₀ z).val :
          FramedLift ρ₀ (ArtinLocalAlg.dualNumbers Λ k)) :
        (deformationFunctor (Λ := Λ) ρ₀).obj (ArtinLocalAlg.dualNumbers Λ k)) ∈
        D.obj (ArtinLocalAlg.dualNumbers Λ k) := by
  rw [Submodule.mem_comap, LinearEquiv.coe_toLinearMap,
    deformationTangentCohomologyLinearEquiv_apply_mk, mem_deformationTangentSubmodule_iff,
    tangentLinearMap_apply_toDualNumbers]
  exact Iff.of_eq <| congrArg (· ∈ D.obj (ArtinLocalAlg.dualNumbers Λ k))
    (toDeformationNatTrans_app_apply (Λ := Λ) ρ₀ (ArtinLocalAlg.dualNumbers Λ k)
      (framedTangentCohomologyLinearEquiv (Λ := Λ) ρ₀ z).val)

/-! ### 1. Fixed-determinant deformation condition and trace-zero tangent locus -/

section FixedDeterminant
variable {Λ : Type*} [CommRing Λ] {k : Type*} [Field k] [Algebra Λ k]
  {G : Type uG} [Monoid G] {n : Type*} [DecidableEq n] [Fintype n]

/-- Residual-compatible determinant characters `G →* Aˣ` lifting `det ∘ ρ₀`. -/
private abbrev ResidualDetChar (ρ₀ : G →* GeneralLinearGroup n k) (A : ArtinLocalAlg Λ k) :=
  { ψ : G →* A.obj.leftˣ //
    ∀ g : G, Units.map A.augmentation.toRingHom.toMonoidHom (ψ g) = GeneralLinearGroup.det (ρ₀ g) }

private def framedDetChar {ρ₀ : G →* GeneralLinearGroup n k} {A : ArtinLocalAlg Λ k}
    (ρ : FramedLift ρ₀ A) : ResidualDetChar ρ₀ A :=
  ⟨GeneralLinearGroup.det.comp ρ.hom, fun g ↦ Units.ext <|
    (RingHom.map_det A.augmentation.toRingHom (ρ.hom g).val).trans
      (congrArg (fun M : GeneralLinearGroup n k ↦ M.val.det) (ρ.map_augmentation_hom g))⟩

private def deformationDetChar {ρ₀ : G →* GeneralLinearGroup n k} {A : ArtinLocalAlg Λ k} :
    Deformation ρ₀ A → ResidualDetChar ρ₀ A :=
  Quotient.lift framedDetChar fun ρ₁ ρ₂ h ↦ Subtype.ext <| MonoidHom.ext fun g ↦ by
    obtain ⟨u, hu⟩ := areStrictlyEquivalent_iff.mp ((strictEquivSetoid_rel (A := A)).mp h)
    change GeneralLinearGroup.det (ρ₁.hom g) = GeneralLinearGroup.det (ρ₂.hom g)
    rw [← hu, FramedLift.smul_hom_apply, map_mul, map_mul, map_inv,
      mul_comm (GeneralLinearGroup.det u.1), mul_inv_cancel_right]

private def canonicalDetChar (ρ₀ : G →* GeneralLinearGroup n k) (χ : G →* Λˣ)
    (hχ : ∀ g : G, Units.map (algebraMap Λ k).toMonoidHom (χ g) = GeneralLinearGroup.det (ρ₀ g))
    (A : ArtinLocalAlg Λ k) : ResidualDetChar ρ₀ A :=
  ⟨(Units.map (algebraMap Λ A.obj.left).toMonoidHom).comp χ, fun g ↦ Units.ext <|
    (A.augmentation.commutes (χ g : Λ)).trans (congrArg Units.val (hχ g))⟩

/-- Fixed-determinant deformation subfunctor $\mathrm{Def}_{\rho_0}^{\chi} \subseteq
\mathrm{Def}_{\rho_0}$ for $\chi : G \to^* \Lambda^\times$ lifting $\det \circ \rho_0$. -/
def fixedDetSubfunctor (ρ₀ : G →* GeneralLinearGroup n k) (χ : G →* Λˣ)
    (hχ : ∀ g : G, Units.map (algebraMap Λ k).toMonoidHom (χ g) = GeneralLinearGroup.det (ρ₀ g)) :
    Subfunctor (deformationFunctor (Λ := Λ) ρ₀) where
  obj A := { x : (deformationFunctor (Λ := Λ) ρ₀).obj A |
    deformationDetChar x = canonicalDetChar ρ₀ χ hχ A }
  map {A B} f x hx := by
    let xA : Deformation ρ₀ A := x
    obtain ⟨ρ, hρ⟩ := Deformation.mk_surjective xA
    have hx' : deformationDetChar (Deformation.mk ρ) = canonicalDetChar ρ₀ χ hχ A := hρ.symm ▸ hx
    rw [Deformation.mk_def] at hx'
    have h1 : ∀ g : G, ((ρ.hom g).val.det : A.obj.left) = algebraMap Λ A.obj.left (χ g : Λ) :=
      fun g ↦ congrArg (fun c : ResidualDetChar ρ₀ A ↦ (c.1 g : A.obj.left)) hx'
    change deformationDetChar (Deformation.map f xA) = canonicalDetChar ρ₀ χ hχ B
    rw [← hρ, Deformation.map_mk, Deformation.mk_def]
    refine Subtype.ext (MonoidHom.ext fun g ↦ Units.ext ?_)
    change (((FramedLift.map f ρ).hom g).val.det : B.obj.left) = algebraMap Λ B.obj.left (χ g : Λ)
    rw [FramedLift.map_hom_apply]
    exact (RingHom.map_det f.hom.left.hom.toRingHom (ρ.hom g).val).symm.trans
      ((congrArg f.hom.left.hom (h1 g)).trans (f.hom.left.hom.commutes (χ g : Λ)))

/-- Membership of a strict equivalence class `Deformation.mk ρ` in `fixedDetSubfunctor`. -/
@[simp, grind =] theorem mem_fixedDetSubfunctor_mk_iff (ρ₀ : G →* GeneralLinearGroup n k)
    (χ : G →* Λˣ)
    (hχ : ∀ g : G, Units.map (algebraMap Λ k).toMonoidHom (χ g) = GeneralLinearGroup.det (ρ₀ g))
    {A : ArtinLocalAlg Λ k} {ρ : FramedLift ρ₀ A} :
    (Deformation.mk ρ : Deformation ρ₀ A) ∈
        ((fixedDetSubfunctor (Λ := Λ) ρ₀ χ hχ).obj A : Set (Deformation ρ₀ A)) ↔
      ∀ g : G, GeneralLinearGroup.det (ρ.hom g) =
        Units.map (algebraMap Λ A.obj.left).toMonoidHom (χ g) := by
  change deformationDetChar (Deformation.mk ρ) = canonicalDetChar ρ₀ χ hχ A ↔ _
  rw [Deformation.mk_def]
  exact Subtype.ext_iff.trans DFunLike.ext_iff

/-- `fixedDetSubfunctor ρ₀ χ hχ` is a strong deformation condition on `deformationFunctor ρ₀`
(closed under pullbacks along arbitrary surjections in `ArtinLocalAlg Λ k`). -/
instance instIsStrongDeformationConditionFixedDetSubfunctor (ρ₀ : G →* GeneralLinearGroup n k)
    (χ : G →* Λˣ)
    (hχ : ∀ g : G, Units.map (algebraMap Λ k).toMonoidHom (χ g) = GeneralLinearGroup.det (ρ₀ g)) :
    IsStrongDeformationCondition (fixedDetSubfunctor (Λ := Λ) ρ₀ χ hχ) where
  nonempty_residue := ⟨Deformation.mk (residueFramedLift ρ₀),
    (mem_fixedDetSubfunctor_mk_iff ρ₀ χ hχ).mpr fun g ↦ by
      rw [residueFramedLift_hom_apply]; exact (hχ g).symm⟩
  mem_pullback_of_surjective {A' A'' A} f g hg w h1 h2 := by
    let wP : Deformation ρ₀ (ArtinLocalAlg.pullback f g hg) := w
    obtain ⟨ρ, hρ⟩ := Deformation.mk_surjective wP
    change Deformation.map (ArtinLocalAlg.pullbackFst f g hg) wP ∈
      ((fixedDetSubfunctor ρ₀ χ hχ).obj A' : Set (Deformation ρ₀ A')) at h1
    change Deformation.map (ArtinLocalAlg.pullbackSnd f g hg) wP ∈
      ((fixedDetSubfunctor ρ₀ χ hχ).obj A'' : Set (Deformation ρ₀ A'')) at h2
    rw [← hρ, Deformation.map_mk, mem_fixedDetSubfunctor_mk_iff] at h1 h2
    change wP ∈ ((fixedDetSubfunctor ρ₀ χ hχ).obj _ : Set (Deformation ρ₀ _)); rw [← hρ]
    refine (mem_fixedDetSubfunctor_mk_iff ρ₀ χ hχ).mpr fun γ ↦ ?_
    let d := ((ρ.hom γ).val.det : (ArtinLocalAlg.pullback f g hg).obj.left)
    refine Units.ext (Subtype.ext (Prod.ext ?_ ?_))
    · have hf1 := congrArg Units.val (h1 γ); rw [FramedLift.map_hom_apply] at hf1
      exact (ArtinLocalAlg.pullbackFst_hom_left_hom_apply f g hg d).symm.trans
        ((RingHom.map_det (ArtinLocalAlg.pullbackFst f g hg).hom.left.hom.toRingHom
          (ρ.hom γ).val).trans hf1)
    · have hf2 := congrArg Units.val (h2 γ); rw [FramedLift.map_hom_apply] at hf2
      exact (ArtinLocalAlg.pullbackSnd_hom_left_hom_apply f g hg d).symm.trans
        ((RingHom.map_det (ArtinLocalAlg.pullbackSnd f g hg).hom.left.hom.toRingHom
          (ρ.hom γ).val).trans hf2)

/-- Under `HasScalarCentralizer ρ₀`, `(fixedDetSubfunctor ρ₀ χ hχ).toFunctor` satisfies
Condition `(H_4)`. -/
theorem satisfiesH4_fixedDetSubfunctor_of_hasScalarCentralizer
    {ρ₀ : G →* GeneralLinearGroup n k} (hρ₀ : HasScalarCentralizer ρ₀) (χ : G →* Λˣ)
    (hχ : ∀ g : G, Units.map (algebraMap Λ k).toMonoidHom (χ g) = GeneralLinearGroup.det (ρ₀ g)) :
    SatisfiesH4 (fixedDetSubfunctor (Λ := Λ) ρ₀ χ hχ).toFunctor := by
  let _ := satisfiesH4_deformationFunctor_of_hasScalarCentralizer (Λ := Λ) hρ₀
  infer_instance

/-- Tangent preimage of `fixedDetSubfunctor`: under `deformationTangentCohomologyLinearEquiv`,
$\mathrm{Def}_{\rho_0}^{\chi}(k[\varepsilon])$ corresponds to $\ker(\mathrm{tr}_*)$. -/
theorem comap_deformationTangentSubmodule_fixedDetSubfunctor (ρ₀ : G →* GeneralLinearGroup n k)
    (χ : G →* Λˣ)
    (hχ : ∀ g : G, Units.map (algebraMap Λ k).toMonoidHom (χ g) = GeneralLinearGroup.det (ρ₀ g)) :
    (deformationTangentSubmodule (fixedDetSubfunctor (Λ := Λ) ρ₀ χ hχ)).comap
        (deformationTangentCohomologyLinearEquiv (Λ := Λ) ρ₀).toLinearMap =
      LinearMap.ker (adjointH1TraceLinearMap ρ₀) := by
  ext ξ
  obtain ⟨z, rfl⟩ := NumberTheory.firstCohomologyLinearMk_surjective
    (R := k) (G := G) (M := AdjointModule ρ₀) ξ
  rw [(mem_comap_deformationTangent_mk_iff _ z).trans (mem_fixedDetSubfunctor_mk_iff ρ₀ χ hχ),
    mem_ker_adjointH1TraceLinearMap_mk_iff]
  refine (forall_congr' fun g ↦ ?_).trans
    (GeneralLinearGroup.forall_det_infinitesimalLiftOfCocycle_eq_inl_iff
      (isAdjointCocycle_of_mem_oneCocycleSubmodule z))
  have hhom :
      ((framedTangentCohomologyLinearEquiv (Λ := Λ) ρ₀ z).val.hom g : GeneralLinearGroup n k[ε]) =
      GeneralLinearGroup.infinitesimalLiftOfCocycle
        (isAdjointCocycle_of_mem_oneCocycleSubmodule z) g :=
    framedTangentCohomologyLinearEquiv_apply_hom (Λ := Λ) ρ₀ z g
  have halg : (algebraMap Λ (ArtinLocalAlg.dualNumbers Λ k).obj.left (χ g : Λ) : k[ε]) =
      TrivSqZeroExt.inl ((ρ₀ g : Matrix n n k).det) := by
    change algebraMap Λ k[ε] (χ g : Λ) = _
    rw [IsScalarTower.algebraMap_apply Λ k k[ε], TrivSqZeroExt.algebraMap_eq_inl]
    exact congrArg TrivSqZeroExt.inl (congrArg Units.val (hχ g))
  rw [Units.ext_iff]
  exact Iff.of_eq (congrArg₂ (· = ·) (congrArg (fun M : GeneralLinearGroup n k[ε] ↦ M.val.det) hhom)
    halg)
end FixedDeterminant

/-! ### 2. Unramified deformation condition and inertia-restriction tangent locus -/

section Unramified
variable {Λ : Type*} [CommRing Λ] {k : Type*} [Field k] [Algebra Λ k]
  {G : Type uG} [Monoid G] {n : Type*} [DecidableEq n] [Fintype n]

private def trivialSubmonoidFramedLift (ρ₀ : G →* GeneralLinearGroup n k)
    (I : Submonoid G) (hI : ∀ γ ∈ I, ρ₀ γ = 1) (A : ArtinLocalAlg Λ k) :
    FramedLift (ρ₀.comp I.subtype) A where
  hom := 1
  augmentation_map γ := by
    rw [MonoidHom.one_apply, map_one, MonoidHom.comp_apply, Submonoid.coe_subtype, hI γ.1 γ.2]

/-- Unramified deformation subfunctor $\mathrm{Def}_{\rho_0}^{\mathrm{ur}, I} \subseteq
\mathrm{Def}_{\rho_0}$ for a submonoid $I \le G$ with $\rho_0|_I = 1$. -/
def unramifiedSubfunctor (ρ₀ : G →* GeneralLinearGroup n k)
    (I : Submonoid G) (hI : ∀ γ ∈ I, ρ₀ γ = 1) :
    Subfunctor (deformationFunctor (Λ := Λ) ρ₀) where
  obj A := { x : (deformationFunctor (Λ := Λ) ρ₀).obj A |
    Deformation.restrict I.subtype x = Deformation.mk (trivialSubmonoidFramedLift ρ₀ I hI A) }
  map {A B} f x hx := by
    let xA : Deformation ρ₀ A := x
    have hx' : Deformation.restrict I.subtype xA =
        Deformation.mk (trivialSubmonoidFramedLift ρ₀ I hI A) := hx
    change Deformation.restrict I.subtype (Deformation.map f xA) =
      Deformation.mk (trivialSubmonoidFramedLift ρ₀ I hI B)
    rw [← Deformation.map_restrict, hx', Deformation.map_mk]; congr 1
    refine FramedLift.ext (MonoidHom.ext fun γ ↦ ?_)
    rw [FramedLift.map_hom_apply]; exact map_one _

/-- Membership of a strict equivalence class `Deformation.mk ρ` in `unramifiedSubfunctor`. -/
@[simp, grind =] theorem mem_unramifiedSubfunctor_mk_iff (ρ₀ : G →* GeneralLinearGroup n k)
    (I : Submonoid G) (hI : ∀ γ ∈ I, ρ₀ γ = 1) {A : ArtinLocalAlg Λ k} {ρ : FramedLift ρ₀ A} :
    (Deformation.mk ρ : Deformation ρ₀ A) ∈
        ((unramifiedSubfunctor (Λ := Λ) ρ₀ I hI).obj A : Set (Deformation ρ₀ A)) ↔
      ∀ γ ∈ I, ρ.hom γ = 1 := by
  change Deformation.restrict I.subtype (Deformation.mk ρ) =
      Deformation.mk (trivialSubmonoidFramedLift ρ₀ I hI A) ↔ _
  rw [Deformation.restrict_mk, Deformation.mk_eq_mk_iff, areStrictlyEquivalent_iff]
  refine ⟨fun ⟨u, hu⟩ γ hγ ↦ ?_, fun h ↦ ⟨1, FramedLift.ext (MonoidHom.ext fun γ ↦ ?_)⟩⟩
  · have e0 := congrArg (fun ρ' : FramedLift (ρ₀.comp I.subtype) A ↦ ρ'.hom ⟨γ, hγ⟩) hu
    rw [FramedLift.smul_hom_apply, FramedLift.restrict_hom_apply, Submonoid.coe_subtype] at e0
    have e : u.1 * ρ.hom γ * u.1⁻¹ = 1 := e0
    have hmul : u.1 * ρ.hom γ = u.1 := by simpa using mul_inv_eq_iff_eq_mul.mp e
    exact mul_left_cancel (hmul.trans (mul_one u.1).symm)
  · rw [one_smul, FramedLift.restrict_hom_apply, Submonoid.coe_subtype, h γ.1 γ.2]; rfl

/-- `unramifiedSubfunctor ρ₀ I hI` is a strong deformation condition on `deformationFunctor ρ₀`
(closed under pullbacks along arbitrary surjections in `ArtinLocalAlg Λ k`). -/
instance instIsStrongDeformationConditionUnramifiedSubfunctor
    (ρ₀ : G →* GeneralLinearGroup n k) (I : Submonoid G) (hI : ∀ γ ∈ I, ρ₀ γ = 1) :
    IsStrongDeformationCondition (unramifiedSubfunctor (Λ := Λ) ρ₀ I hI) where
  nonempty_residue := ⟨Deformation.mk (residueFramedLift ρ₀),
    (mem_unramifiedSubfunctor_mk_iff ρ₀ I hI).mpr fun γ hγ ↦ by
      rw [residueFramedLift_hom_apply]; exact hI γ hγ⟩
  mem_pullback_of_surjective {A' A'' A} f g hg w h1 h2 := by
    let wP : Deformation ρ₀ (ArtinLocalAlg.pullback f g hg) := w
    obtain ⟨ρ, hρ⟩ := Deformation.mk_surjective wP
    change Deformation.map (ArtinLocalAlg.pullbackFst f g hg) wP ∈
      ((unramifiedSubfunctor ρ₀ I hI).obj A' : Set (Deformation ρ₀ A')) at h1
    change Deformation.map (ArtinLocalAlg.pullbackSnd f g hg) wP ∈
      ((unramifiedSubfunctor ρ₀ I hI).obj A'' : Set (Deformation ρ₀ A'')) at h2
    rw [← hρ, Deformation.map_mk, mem_unramifiedSubfunctor_mk_iff] at h1 h2
    change wP ∈ ((unramifiedSubfunctor ρ₀ I hI).obj _ : Set (Deformation ρ₀ _)); rw [← hρ]
    refine (mem_unramifiedSubfunctor_mk_iff ρ₀ I hI).mpr fun γ hγ ↦ ?_
    apply (glPullbackMulEquiv n f g hg).injective; rw [map_one]
    refine Subtype.ext (Prod.ext ?_ ?_)
    · have e1 := h1 γ hγ; rw [FramedLift.map_hom_apply] at e1
      exact (glPullbackMulEquiv_apply_fst f g hg (ρ.hom γ)).trans e1
    · have e2 := h2 γ hγ; rw [FramedLift.map_hom_apply] at e2
      exact (glPullbackMulEquiv_apply_snd f g hg (ρ.hom γ)).trans e2

/-- Under `HasScalarCentralizer ρ₀`, `(unramifiedSubfunctor ρ₀ I hI).toFunctor` satisfies
Condition `(H_4)`. -/
theorem satisfiesH4_unramifiedSubfunctor_of_hasScalarCentralizer
    {ρ₀ : G →* GeneralLinearGroup n k} (hρ₀ : HasScalarCentralizer ρ₀)
    (I : Submonoid G) (hI : ∀ γ ∈ I, ρ₀ γ = 1) :
    SatisfiesH4 (unramifiedSubfunctor (Λ := Λ) ρ₀ I hI).toFunctor := by
  let _ := satisfiesH4_deformationFunctor_of_hasScalarCentralizer (Λ := Λ) hρ₀
  infer_instance

/-- When `ρ₀` is trivial on `I ≤ G`, a cocycle class `[z]` lies in
`ker (restrictAdjointH1LinearMap ρ₀ I.subtype)` iff `z(γ) = 0` for all `γ ∈ I`. -/
theorem firstCohomologyLinearMk_mem_ker_restrictAdjointH1LinearMap_iff
    (ρ₀ : G →* GeneralLinearGroup n k) (I : Submonoid G) (hI : ∀ γ ∈ I, ρ₀ γ = 1)
    {z : NumberTheory.oneCocycleSubmodule k G (AdjointModule ρ₀)} :
    NumberTheory.firstCohomologyLinearMk k G (AdjointModule ρ₀) z ∈
        LinearMap.ker (restrictAdjointH1LinearMap ρ₀ I.subtype) ↔
      ∀ γ ∈ I, z.1 γ = 0 := by
  have htriv : ∀ (γ : I) (x : AdjointModule (ρ₀.comp I.subtype)), γ • x = x := fun γ x ↦ by
    apply AdjointModule.ext
    rw [AdjointModule.smul_toMatrix, MonoidHom.comp_apply, Submonoid.coe_subtype, hI γ.1 γ.2]; simp
  rw [LinearMap.mem_ker, restrictAdjointH1LinearMap_mk, ← LinearMap.mem_ker,
    NumberTheory.ker_firstCohomologyLinearMk, Submodule.mem_comap,
    NumberTheory.oneCoboundarySubmodule_eq_bot_of_smul_eq_self htriv, Submodule.mem_bot]
  exact ⟨fun h γ hγ ↦ AdjointModule.ext <|
      congrArg (fun f : I → AdjointModule (ρ₀.comp I.subtype) ↦ (f ⟨γ, hγ⟩).toMatrix) h,
    fun h ↦ funext fun γ ↦ AdjointModule.ext <| by
      change (z.1 γ.1).toMatrix = 0; rw [h γ.1 γ.2, AdjointModule.toMatrix_zero]⟩

/-- Tangent preimage of `unramifiedSubfunctor`: under `deformationTangentCohomologyLinearEquiv`,
$\mathrm{Def}_{\rho_0}^{\mathrm{ur}, I}(k[\varepsilon])$ corresponds to $\ker(\mathrm{res}_I)$.
-/
theorem comap_deformationTangentSubmodule_unramifiedSubfunctor
    (ρ₀ : G →* GeneralLinearGroup n k) (I : Submonoid G) (hI : ∀ γ ∈ I, ρ₀ γ = 1) :
    (deformationTangentSubmodule (unramifiedSubfunctor (Λ := Λ) ρ₀ I hI)).comap
        (deformationTangentCohomologyLinearEquiv (Λ := Λ) ρ₀).toLinearMap =
      LinearMap.ker (restrictAdjointH1LinearMap ρ₀ I.subtype) := by
  ext ξ
  obtain ⟨z, rfl⟩ := NumberTheory.firstCohomologyLinearMk_surjective
    (R := k) (G := G) (M := AdjointModule ρ₀) ξ
  rw [(mem_comap_deformationTangent_mk_iff _ z).trans (mem_unramifiedSubfunctor_mk_iff ρ₀ I hI),
    firstCohomologyLinearMk_mem_ker_restrictAdjointH1LinearMap_iff ρ₀ I hI]
  refine forall₂_congr fun γ hγ ↦ ?_
  have hhom :
      ((framedTangentCohomologyLinearEquiv (Λ := Λ) ρ₀ z).val.hom γ : GeneralLinearGroup n k[ε]) =
      GeneralLinearGroup.oneAddEps (z.1 γ).toMatrix := by
    rw [framedTangentCohomologyLinearEquiv_apply_hom,
      GeneralLinearGroup.infinitesimalLiftOfCocycle_apply, hI γ hγ, map_one, mul_one]
  have heq : (framedTangentCohomologyLinearEquiv (Λ := Λ) ρ₀ z).val.hom γ = 1 ↔
      GeneralLinearGroup.oneAddEps (z.1 γ).toMatrix = (1 : GeneralLinearGroup n k[ε]) :=
    Iff.of_eq (congrArg (· = (1 : GeneralLinearGroup n k[ε])) hhom)
  rw [heq, ← GeneralLinearGroup.oneAddEps_zero, GeneralLinearGroup.oneAddEps_injective.eq_iff,
    ← AdjointModule.toMatrix_zero (ρ₀ := ρ₀), AdjointModule.ext_iff]
end Unramified

/-! ### 3. Global locally constrained deformations and Mazur–Rubin Selmer tangent bridge -/

section GlobalSelmer
variable {Λ : Type*} [CommRing Λ] {k : Type*} [Field k] [Algebra Λ k]
  {G : Type uG} [Monoid G] {n : Type*} [DecidableEq n] [Fintype n]
  {V : Type*} {Gv : V → Type uG} [∀ v, Monoid (Gv v)]

/-- Global $\mathcal{D}$-constrained deformation subfunctor $\mathrm{Def}_{\rho_0, \mathcal{D}}
:= \bigcap_{v \in V} (\iota_v^*)^{-1}(\mathcal{D}_v) \subseteq \mathrm{Def}_{\rho_0}$. -/
def globalConstrainedSubfunctor (ρ₀ : G →* GeneralLinearGroup n k) (ι : ∀ v : V, Gv v →* G)
    (D : ∀ v : V, Subfunctor (deformationFunctor (Λ := Λ) (ρ₀.comp (ι v)))) :
    Subfunctor (deformationFunctor (Λ := Λ) ρ₀) :=
  ⨅ v : V, (D v).preimage (restrictDeformationNatTrans (Λ := Λ) ρ₀ (ι v))

/-- Unfolding equation for `globalConstrainedSubfunctor`. -/
theorem globalConstrainedSubfunctor_def (ρ₀ : G →* GeneralLinearGroup n k) (ι : ∀ v : V, Gv v →* G)
    (D : ∀ v : V, Subfunctor (deformationFunctor (Λ := Λ) (ρ₀.comp (ι v)))) :
    globalConstrainedSubfunctor ρ₀ ι D =
      ⨅ v : V, (D v).preimage (restrictDeformationNatTrans (Λ := Λ) ρ₀ (ι v)) := (rfl)

/-- Membership in `(globalConstrainedSubfunctor ρ₀ ι D).obj A`: `x` lies in the global constrained
subfunctor iff every local restriction `Deformation.restrict (ι v) x` lies in `(D v).obj A`. -/
@[simp, grind =] theorem mem_globalConstrainedSubfunctor_obj_iff
    (ρ₀ : G →* GeneralLinearGroup n k) (ι : ∀ v : V, Gv v →* G)
    (D : ∀ v : V, Subfunctor (deformationFunctor (Λ := Λ) (ρ₀.comp (ι v))))
    {A : ArtinLocalAlg Λ k} {x : (deformationFunctor (Λ := Λ) ρ₀).obj A} :
    x ∈ (globalConstrainedSubfunctor ρ₀ ι D).obj A ↔
      ∀ v : V, Deformation.restrict (ι v) x ∈ (D v).obj A := by
  let xA : Deformation ρ₀ A := x
  change x ∈ (⨅ v : V, (D v).preimage (restrictDeformationNatTrans (Λ := Λ) ρ₀ (ι v))).obj A
    ↔ ∀ v : V, Deformation.restrict (ι v) xA ∈ (D v).obj A
  rw [Subfunctor.iInf_obj, Set.mem_iInter]
  exact forall_congr' fun v ↦ by
    rw [Subfunctor.preimage_obj, Set.mem_preimage]
    exact Iff.of_eq <| congrArg (· ∈ (D v).obj A)
      (restrictDeformationNatTrans_app_apply (Λ := Λ) ρ₀ (ι v) A xA)

/-- `globalConstrainedSubfunctor ρ₀ ι D` is a deformation condition whenever each `D v` is. -/
instance instIsDeformationConditionGlobalConstrainedSubfunctor
    (ρ₀ : G →* GeneralLinearGroup n k) (ι : ∀ v : V, Gv v →* G)
    (D : ∀ v : V, Subfunctor (deformationFunctor (Λ := Λ) (ρ₀.comp (ι v))))
    [∀ v, IsDeformationCondition (D v)] :
    IsDeformationCondition (globalConstrainedSubfunctor ρ₀ ι D) := by
  rw [globalConstrainedSubfunctor_def]; infer_instance

/-- `globalConstrainedSubfunctor ρ₀ ι D` is a strong deformation condition whenever each `D v` is.
-/
instance instIsStrongDeformationConditionGlobalConstrainedSubfunctor
    (ρ₀ : G →* GeneralLinearGroup n k) (ι : ∀ v : V, Gv v →* G)
    (D : ∀ v : V, Subfunctor (deformationFunctor (Λ := Λ) (ρ₀.comp (ι v))))
    [∀ v, IsStrongDeformationCondition (D v)] :
    IsStrongDeformationCondition (globalConstrainedSubfunctor ρ₀ ι D) := by
  rw [globalConstrainedSubfunctor_def]; infer_instance

/-- Under `HasScalarCentralizer ρ₀`, `(globalConstrainedSubfunctor ρ₀ ι D).toFunctor` satisfies
Condition `(H_4)`. -/
theorem satisfiesH4_globalConstrainedSubfunctor_of_hasScalarCentralizer
    {ρ₀ : G →* GeneralLinearGroup n k} (hρ₀ : HasScalarCentralizer ρ₀) (ι : ∀ v : V, Gv v →* G)
    (D : ∀ v : V, Subfunctor (deformationFunctor (Λ := Λ) (ρ₀.comp (ι v))))
    [∀ v, IsDeformationCondition (D v)] :
    SatisfiesH4 (globalConstrainedSubfunctor ρ₀ ι D).toFunctor := by
  let _ := satisfiesH4_deformationFunctor_of_hasScalarCentralizer (Λ := Λ) hρ₀; infer_instance

/-- The $k$-linear Mazur–Rubin Selmer structure $\mathcal{F}_{\mathcal{D}}$ on local adjoint
cohomology $v \mapsto H^1(G_v, \mathrm{Ad}(\rho_0 \circ \iota_v))$ cut out by $\mathcal{D}$.
-/
noncomputable def deformationSelmerStructure (ρ₀ : G →* GeneralLinearGroup n k)
    (ι : ∀ v : V, Gv v →* G)
    (D : ∀ v : V, Subfunctor (deformationFunctor (Λ := Λ) (ρ₀.comp (ι v))))
    [∀ v, IsDeformationCondition (D v)] :
    NumberTheory.SelmerStructure k
      (fun v : V ↦ NumberTheory.FirstCohomology (Gv v) (AdjointModule (ρ₀.comp (ι v)))) where
  localCond v := (deformationTangentSubmodule (D v)).comap
    (deformationTangentCohomologyLinearEquiv (Λ := Λ) (ρ₀.comp (ι v))).toLinearMap

/-- Unfolding equation for `deformationSelmerStructure`. -/
theorem deformationSelmerStructure_def (ρ₀ : G →* GeneralLinearGroup n k) (ι : ∀ v : V, Gv v →* G)
    (D : ∀ v : V, Subfunctor (deformationFunctor (Λ := Λ) (ρ₀.comp (ι v))))
    [∀ v, IsDeformationCondition (D v)] (v : V) :
    (deformationSelmerStructure ρ₀ ι D).localCond v =
      (deformationTangentSubmodule (D v)).comap
        (deformationTangentCohomologyLinearEquiv (Λ := Λ) (ρ₀.comp (ι v))).toLinearMap := (rfl)

/-- Membership in `(deformationSelmerStructure ρ₀ ι D).localCond v` at place `v : V`. -/
@[simp, grind =] theorem mem_deformationSelmerStructure_localCond_iff
    (ρ₀ : G →* GeneralLinearGroup n k) (ι : ∀ v : V, Gv v →* G)
    (D : ∀ v : V, Subfunctor (deformationFunctor (Λ := Λ) (ρ₀.comp (ι v))))
    [∀ v, IsDeformationCondition (D v)] {v : V}
    {ξ : NumberTheory.FirstCohomology (Gv v) (AdjointModule (ρ₀.comp (ι v)))} :
    ξ ∈ (deformationSelmerStructure ρ₀ ι D).localCond v ↔
      (deformationTangentCohomologyLinearEquiv (Λ := Λ) (ρ₀.comp (ι v)) ξ).val ∈
        (D v).obj (ArtinLocalAlg.dualNumbers Λ k) := by
  rw [deformationSelmerStructure_def]; rfl

/-- Under `deformationTangentCohomologyLinearEquiv`, the tangent subspace of
`globalConstrainedSubfunctor ρ₀ ι D` pulls back to `NumberTheory.selmerModule`. -/
theorem comap_deformationTangentSubmodule_globalConstrainedSubfunctor
    (ρ₀ : G →* GeneralLinearGroup n k) (ι : ∀ v : V, Gv v →* G)
    (D : ∀ v : V, Subfunctor (deformationFunctor (Λ := Λ) (ρ₀.comp (ι v))))
    [∀ v, IsDeformationCondition (D v)] :
    (deformationTangentSubmodule (globalConstrainedSubfunctor ρ₀ ι D)).comap
        (deformationTangentCohomologyLinearEquiv (Λ := Λ) ρ₀).toLinearMap =
      NumberTheory.selmerModule (fun v ↦ restrictAdjointH1LinearMap ρ₀ (ι v))
        (deformationSelmerStructure ρ₀ ι D) := by
  ext ξ
  rw [Submodule.mem_comap, mem_deformationTangentSubmodule_iff,
    mem_globalConstrainedSubfunctor_obj_iff, NumberTheory.mem_selmerModule_iff]
  refine forall_congr' fun v ↦ ?_
  rw [mem_deformationSelmerStructure_localCond_iff]
  have hdual := congrArg TangentSpace.val <| LinearMap.congr_fun
    (tangentLinearMap_restrictDeformationNatTrans_comp_deformationTangent (Λ := Λ) ρ₀ (ι v)) ξ
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    tangentLinearMap_apply_toDualNumbers] at hdual
  have hres := restrictDeformationNatTrans_app_apply (Λ := Λ) ρ₀ (ι v)
    (ArtinLocalAlg.dualNumbers Λ k)
    (deformationTangentCohomologyLinearEquiv (Λ := Λ) ρ₀ ξ).val
  exact Iff.of_eq (congrArg (· ∈ (D v).obj _) (hres.symm.trans hdual))

private theorem map_selmerModule_eq_deformationTangentSubmodule
    (ρ₀ : G →* GeneralLinearGroup n k) (ι : ∀ v : V, Gv v →* G)
    (D : ∀ v : V, Subfunctor (deformationFunctor (Λ := Λ) (ρ₀.comp (ι v))))
    [∀ v, IsDeformationCondition (D v)] :
    (NumberTheory.selmerModule (fun v ↦ restrictAdjointH1LinearMap ρ₀ (ι v))
        (deformationSelmerStructure ρ₀ ι D)).map
        (deformationTangentCohomologyLinearEquiv (Λ := Λ) ρ₀).toLinearMap =
      deformationTangentSubmodule (globalConstrainedSubfunctor ρ₀ ι D) := by
  rw [← comap_deformationTangentSubmodule_globalConstrainedSubfunctor]
  exact Submodule.map_comap_eq_of_surjective
    (deformationTangentCohomologyLinearEquiv (Λ := Λ) ρ₀).surjective _

/-- **Mazur–Rubin Selmer tangent isomorphism**: canonical $k$-linear isomorphism
$H^1_{\mathcal{F}_{\mathcal{D}}}(G, \mathrm{Ad}(\rho_0)) \simeq_k
t_{\mathrm{Def}_{\rho_0, \mathcal{D}}}$. -/
noncomputable def selmerTangentLinearEquiv (ρ₀ : G →* GeneralLinearGroup n k)
    (ι : ∀ v : V, Gv v →* G)
    (D : ∀ v : V, Subfunctor (deformationFunctor (Λ := Λ) (ρ₀.comp (ι v))))
    [∀ v, IsDeformationCondition (D v)] :
    NumberTheory.selmerModule (fun v ↦ restrictAdjointH1LinearMap ρ₀ (ι v))
        (deformationSelmerStructure ρ₀ ι D) ≃ₗ[k]
      TangentSpace (globalConstrainedSubfunctor ρ₀ ι D).toFunctor :=
  (((deformationTangentCohomologyLinearEquiv (Λ := Λ) ρ₀).submoduleMap _).trans
    (LinearEquiv.ofEq _ _ (map_selmerModule_eq_deformationTangentSubmodule ρ₀ ι D))).trans
    (subfunctorTangentLinearEquiv (globalConstrainedSubfunctor ρ₀ ι D)).symm

/-- Compatibility of `selmerTangentLinearEquiv` with the ambient tangent inclusion. -/
@[simp, grind =] theorem tangentLinearMap_ι_selmerTangentLinearEquiv
    (ρ₀ : G →* GeneralLinearGroup n k) (ι : ∀ v : V, Gv v →* G)
    (D : ∀ v : V, Subfunctor (deformationFunctor (Λ := Λ) (ρ₀.comp (ι v))))
    [∀ v, IsDeformationCondition (D v)]
    (ξ : NumberTheory.selmerModule (fun v ↦ restrictAdjointH1LinearMap ρ₀ (ι v))
      (deformationSelmerStructure ρ₀ ι D)) :
    tangentLinearMap (globalConstrainedSubfunctor ρ₀ ι D).ι (selmerTangentLinearEquiv ρ₀ ι D ξ) =
      deformationTangentCohomologyLinearEquiv (Λ := Λ) ρ₀ ξ.1 := by
  rw [← subfunctorTangentLinearEquiv_apply_coe, selmerTangentLinearEquiv,
    LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]; rfl

/-- Underlying cohomology class of `(selmerTangentLinearEquiv ρ₀ ι D).symm v`. -/
@[simp, grind =] theorem selmerTangentLinearEquiv_symm_apply_coe
    (ρ₀ : G →* GeneralLinearGroup n k) (ι : ∀ v : V, Gv v →* G)
    (D : ∀ v : V, Subfunctor (deformationFunctor (Λ := Λ) (ρ₀.comp (ι v))))
    [∀ v, IsDeformationCondition (D v)]
    (v : TangentSpace (globalConstrainedSubfunctor ρ₀ ι D).toFunctor) :
    ((selmerTangentLinearEquiv ρ₀ ι D).symm v).1 =
      (deformationTangentCohomologyLinearEquiv (Λ := Λ) ρ₀).symm
        (tangentLinearMap (globalConstrainedSubfunctor ρ₀ ι D).ι v) := by
  apply (deformationTangentCohomologyLinearEquiv (Λ := Λ) ρ₀).injective
  rw [← tangentLinearMap_ι_selmerTangentLinearEquiv ρ₀ ι D
    ((selmerTangentLinearEquiv ρ₀ ι D).symm v), LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]
end GlobalSelmer

/-! ### 4. Universal cotangent dimension identity and nontriviality witnesses -/

section UniversalCotangentDimension
universe uk
variable {k : Type uk} [Field k] {G : Type uk} [Monoid G] {n : Type uk} [DecidableEq n] [Fintype n]
  {V : Type*} {Gv : V → Type uk} [∀ v, Monoid (Gv v)]

/-- **Universal cotangent dimension identity**: when $\Lambda = k$ and $R \in \mathcal{C}_k$
corepresents `(globalConstrainedSubfunctor ρ₀ ι D).toFunctor` with
`[Module.Finite k (IsLocalRing.maximalIdeal R.obj.left).Cotangent]`, one has
$\dim_k(\mathfrak{m}_R / \mathfrak{m}_R^2) =
\dim_k H^1_{\mathcal{F}_{\mathcal{D}}}(G, \mathrm{Ad}(\rho_0))$. -/
theorem finrank_cotangent_eq_finrank_selmerModule
    (ρ₀ : G →* GeneralLinearGroup n k) (ι : ∀ v : V, Gv v →* G)
    (D : ∀ v : V, Subfunctor (deformationFunctor (Λ := k) (ρ₀.comp (ι v))))
    [∀ v, IsDeformationCondition (D v)] (R : ArtinLocalAlg k k)
    (η : corepFunctor R ≅ (globalConstrainedSubfunctor (Λ := k) ρ₀ ι D).toFunctor)
    [Module.Finite k (IsLocalRing.maximalIdeal R.obj.left).Cotangent] :
    Module.finrank k (IsLocalRing.maximalIdeal R.obj.left).Cotangent =
      Module.finrank k
        (NumberTheory.selmerModule (fun v ↦ restrictAdjointH1LinearMap ρ₀ (ι v))
          (deformationSelmerStructure (Λ := k) ρ₀ ι D)) :=
  (finrank_tangentSpace_corepFunctor R).symm.trans
    (((tangentLinearEquiv η).trans (selmerTangentLinearEquiv (Λ := k) ρ₀ ι D).symm).finrank_eq)
end UniversalCotangentDimension

section Witnesses
private def zDiagOneCocycle (k : Type*) [Field k] :
    NumberTheory.oneCocycleSubmodule k (Multiplicative ℤ)
      (AdjointModule (1 : Multiplicative ℤ →* GeneralLinearGroup (Fin 2) k)) :=
  ⟨fun γ ↦ Multiplicative.toAdd γ • ⟨Matrix.single 0 0 1⟩,
    fun g h ↦ AdjointModule.ext <| by simp [AdjointModule.smul_toMatrix, toAdd_mul, add_smul]⟩

/-- For the trivial submonoid `⊥ ≤ G`, the unramified subfunctor equals `⊤`. -/
@[simp] theorem unramifiedSubfunctor_bot_eq_top {Λ k : Type*} [CommRing Λ] [Field k] [Algebra Λ k]
    {G : Type uG} [Monoid G] {n : Type*} [DecidableEq n] [Fintype n]
    (ρ₀ : G →* GeneralLinearGroup n k) :
    unramifiedSubfunctor (Λ := Λ) ρ₀ ⊥
      (fun γ hγ ↦ by rw [Submonoid.mem_bot.mp hγ, map_one]) = ⊤ := by
  ext A x; let xA : Deformation ρ₀ A := x; obtain ⟨ρ, hρ⟩ := Deformation.mk_surjective xA
  change xA ∈ ((unramifiedSubfunctor (Λ := Λ) ρ₀ ⊥ _).obj A : Set (Deformation ρ₀ A)) ↔ True
  rw [← hρ, mem_unramifiedSubfunctor_mk_iff]
  exact ⟨fun _ ↦ trivial, fun _ γ hγ ↦ by rw [Submonoid.mem_bot.mp hγ, map_one]⟩

/-- Over any field `k` on `G = Multiplicative ℤ`, both `fixedDetSubfunctor` (for trivial character)
and `unramifiedSubfunctor` (at `I = ⊤`) are proper subfunctors `< ⊤` witnessed by a nonzero tangent
cohomology class with nonzero trace. -/
theorem fixedDetSubfunctor_and_unramifiedSubfunctor_lt_top (k : Type*) [Field k] :
    fixedDetSubfunctor (Λ := k)
        (1 : Multiplicative ℤ →* GeneralLinearGroup (Fin 2) k) 1 (fun _ ↦ by simp) < ⊤ ∧
      unramifiedSubfunctor (Λ := k)
        (1 : Multiplicative ℤ →* GeneralLinearGroup (Fin 2) k) ⊤ (fun _ _ ↦ rfl) < ⊤ := by
  let ρtriv : Multiplicative ℤ →* GeneralLinearGroup (Fin 2) k := 1
  have hχ : ∀ g : Multiplicative ℤ, Units.map (algebraMap k k).toMonoidHom ((1 : _ →* kˣ) g) =
      GeneralLinearGroup.det (ρtriv g) := fun _ ↦ by simp [ρtriv]
  have hI : ∀ γ ∈ (⊤ : Submonoid (Multiplicative ℤ)), ρtriv γ = 1 := fun _ _ ↦ rfl
  let z := zDiagOneCocycle k
  let ξ := NumberTheory.firstCohomologyLinearMk k (Multiplicative ℤ) (AdjointModule ρtriv) z
  let v := deformationTangentCohomologyLinearEquiv (Λ := k) ρtriv ξ
  have htr : ((z.1 (Multiplicative.ofAdd 1)).toMatrix).trace ≠ 0 := by
    rw [Matrix.trace_fin_two]; simp [z, zDiagOneCocycle]
  refine ⟨lt_top_iff_ne_top.mpr fun htop ↦ htr ?_, lt_top_iff_ne_top.mpr fun htop ↦ htr ?_⟩
  · have hv : v ∈ deformationTangentSubmodule (fixedDetSubfunctor (Λ := k) ρtriv 1 hχ) := by
      rw [mem_deformationTangentSubmodule_iff, htop]; trivial
    have hξ : ξ ∈ (deformationTangentSubmodule (fixedDetSubfunctor (Λ := k) ρtriv 1 hχ)).comap
        (deformationTangentCohomologyLinearEquiv (Λ := k) ρtriv).toLinearMap := hv
    rw [comap_deformationTangentSubmodule_fixedDetSubfunctor,
      mem_ker_adjointH1TraceLinearMap_mk_iff] at hξ
    exact hξ (Multiplicative.ofAdd 1)
  · have hv : v ∈ deformationTangentSubmodule (unramifiedSubfunctor (Λ := k) ρtriv ⊤ hI) := by
      rw [mem_deformationTangentSubmodule_iff, htop]; trivial
    have hξ : ξ ∈ (deformationTangentSubmodule (unramifiedSubfunctor (Λ := k) ρtriv ⊤ hI)).comap
        (deformationTangentCohomologyLinearEquiv (Λ := k) ρtriv).toLinearMap := hv
    rw [comap_deformationTangentSubmodule_unramifiedSubfunctor ρtriv ⊤ hI,
      firstCohomologyLinearMk_mem_ker_restrictAdjointH1LinearMap_iff ρtriv ⊤ hI] at hξ
    rw [hξ (Multiplicative.ofAdd 1) trivial, AdjointModule.toMatrix_zero, Matrix.trace_zero]
end Witnesses

end GaloisDeformation
