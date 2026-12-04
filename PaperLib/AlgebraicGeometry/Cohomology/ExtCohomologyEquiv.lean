module

public import PaperLib.AlgebraicGeometry.Threefold.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import TauCeti.AlgebraicGeometry.Cohomology.Flasque
public import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
public import TauCeti.AlgebraicGeometry.Modules.Sections
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ClosedImmersion
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver
public import TauCeti.LinearAlgebra.ExteriorPower.Basis

/-!
# Linear `Ext`-Cohomology Bridge and Projective Embeddings

This helper module provides:

1. **Canonical `k`-linear structure and natural `Ext^n(𝒪_X, F) ≃ₗ[k] H^n(X, F)`**:
   For any `k`-scheme `X`, `X.Modules` is canonically `k`-linear (scoped inside
   `AlgebraicGeometry.SerreDualityProof`), and dimension shifting along injective/flasque
   resolutions yields a `k`-linear equivalence `extUnitCohomologyEquiv` that is natural in `F`.
2. **Projective embeddings into `ℙ^{n+1}_k` (`N ≥ 1`)**:
   Every projective `k`-scheme admits a closed immersion over `Spec k` into
   `Proj (Sym_k (Fin (n + 2) → k))` for some `n : ℕ`, smooth of relative dimension `n + 1`.
3. **Exterior-power determinant formula** `exteriorPower_ιMulti_matrix_mul`:
   Linear combinations scale top wedge products by the determinant of the coefficient matrix.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Abelian Limits Opposite TopologicalSpace MonoidalCategory Matrix
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology cohomologyFunctor)

universe u

namespace AlgebraicGeometry.SerreDualityProof

/-! ### 1. `k`-Linear Structure on `X.Modules` and Natural `Ext^n(𝒪_X, F) ≃ₗ[k] H^n(X, F)` -/

section LinearAndExtCohomology

/-- Canonical `k`-linear structure on `X.Modules` for `X : Scheme.{u}` over `Spec (.of k)`. -/
scoped instance instLinearSchemeModulesOverField (k : Type u) [Field k] (X : Scheme.{u})
    [X.Over (Spec (.of k))] : CategoryTheory.Linear k X.Modules where
  homModule M N :=
    { smul c φ := M.globalSectionsSmul (Scheme.Modules.baseRingToGlobalSections k X c) ≫ φ
      one_smul φ := by
        change M.globalSectionsSmul (Scheme.Modules.baseRingToGlobalSections k X 1) ≫ φ = φ
        rw [map_one, Scheme.Modules.globalSectionsSmul_one, Category.id_comp]
      mul_smul a b φ := by
        change M.globalSectionsSmul (Scheme.Modules.baseRingToGlobalSections k X (a * b)) ≫ φ =
          M.globalSectionsSmul (Scheme.Modules.baseRingToGlobalSections k X a) ≫
            M.globalSectionsSmul (Scheme.Modules.baseRingToGlobalSections k X b) ≫ φ
        rw [map_mul, Scheme.Modules.globalSectionsSmul_mul, Category.assoc,
          Scheme.Modules.globalSectionsSmul_naturality_assoc]
      smul_zero _ := Limits.comp_zero
      smul_add _ _ _ := Preadditive.comp_add _ _ _ _ _ _
      add_smul a b φ := by
        change M.globalSectionsSmul (Scheme.Modules.baseRingToGlobalSections k X (a + b)) ≫ φ =
          M.globalSectionsSmul (Scheme.Modules.baseRingToGlobalSections k X a) ≫ φ +
            M.globalSectionsSmul (Scheme.Modules.baseRingToGlobalSections k X b) ≫ φ
        rw [map_add, Scheme.Modules.globalSectionsSmul_add, Preadditive.add_comp]
      zero_smul φ := by
        change M.globalSectionsSmul (Scheme.Modules.baseRingToGlobalSections k X 0) ≫ φ = 0
        rw [map_zero, Scheme.Modules.globalSectionsSmul_zero, Limits.zero_comp] }
  smul_comp _ _ _ _ f g := Category.assoc _ f g
  comp_smul _ _ _ f c g := by
    change f ≫ Scheme.Modules.globalSectionsSmul _ _ ≫ g =
      Scheme.Modules.globalSectionsSmul _
        (Scheme.Modules.baseRingToGlobalSections k X c) ≫ f ≫ g
    rw [Scheme.Modules.globalSectionsSmul_naturality_assoc]

/-- Canonical `𝒪_X`-module carrier for `SheafOfModules.unit X.ringCatSheaf`. -/
abbrev structureModule (X : Scheme.{u}) : X.Modules :=
  SheafOfModules.unit X.ringCatSheaf

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

/-- `k`-linear equivalence `(𝒪_X ⟶ F) ≃ₗ[k] Γ(F, ⊤)`. -/
def unitHomTopLinearEquiv (F : X.Modules) :
    (structureModule X ⟶ F) ≃ₗ[k] Γ(F, ⊤) where
  toFun := F.unitHomEquivTop
  invFun := F.unitHomEquivTop.symm
  left_inv := F.unitHomEquivTop.left_inv
  right_inv := F.unitHomEquivTop.right_inv
  map_add' φ ψ := (Scheme.Modules.unitHomEquivTop_apply F (φ + ψ)).trans
    ((Scheme.Modules.unitHomEquivTop_apply F φ) ▸
      (Scheme.Modules.unitHomEquivTop_apply F ψ) ▸ rfl)
  map_smul' c φ := by
    rw [RingHom.id_apply, Scheme.Modules.base_smul_globalSections]
    let r := Scheme.Modules.baseRingToGlobalSections k X c
    let oneTop : Γ(structureModule X, ⊤) := (1 : X.ringCatSheaf.obj.obj (op ⊤))
    have hcomp : F.unitHomEquivTop (c • φ) =
        φ.app ⊤ ((structureModule X).unitHomEquivTop
          ((structureModule X).globalSectionsSmul r)) :=
      Scheme.Modules.unitHomEquivTop_comp (M := structureModule X) (N := F) _ φ
    have h1 : F.unitHomEquivTop φ = φ.app ⊤ oneTop := Scheme.Modules.unitHomEquivTop_apply F φ
    have h2 : (structureModule X).unitHomEquivTop ((structureModule X).globalSectionsSmul r) =
        r • oneTop := by
      refine (Scheme.Modules.unitHomEquivTop_apply (structureModule X) _).trans ?_
      change ((structureModule X).globalSectionsSmul r).app ⊤ oneTop = _
      rw [Scheme.Modules.globalSectionsSmul_app]
      change X.presheaf.map (⊤ : X.Opens).leTop.op r • oneTop = _
      rw [Subsingleton.elim (⊤ : X.Opens).leTop.op (𝟙 _), X.presheaf.map_id]
      rfl
    exact hcomp.trans ((congrArg (φ.app ⊤) h2).trans ((φ.app_smul _ _).trans (h1 ▸ rfl)))

/-- Chosen injective presentation short exact sequence `0 → F → I_F → Q_F → 0`. -/
private def injPresShortComplex (F : X.Modules) : ShortComplex X.Modules :=
  let IP : InjectivePresentation F := Classical.arbitrary _
  ShortComplex.mk IP.f (cokernel.π IP.f) (cokernel.condition IP.f)

private instance injPresShortComplex_mono_f (F : X.Modules) :
    Mono (injPresShortComplex F).f :=
  (Classical.arbitrary (InjectivePresentation F)).mono

private instance injPresShortComplex_epi_g (F : X.Modules) :
    Epi (injPresShortComplex F).g :=
  (inferInstance : Epi (cokernel.π (Classical.arbitrary (InjectivePresentation F)).f))

private lemma injPresShortComplex_shortExact (F : X.Modules) :
    (injPresShortComplex F).ShortExact :=
  ⟨ShortComplex.exact_cokernel (Classical.arbitrary (InjectivePresentation F)).f⟩

private instance injPresShortComplex_injective (F : X.Modules) :
    Injective (injPresShortComplex F).X₂ :=
  (Classical.arbitrary (InjectivePresentation F)).injective

/-- Chosen lift of `g : F ⟶ G` to a morphism of chosen injective presentation short complexes,
with first component definitionally `g`. -/
private def injPresShortComplexLift {F G : X.Modules} (g : F ⟶ G) :
    injPresShortComplex F ⟶ injPresShortComplex G :=
  let IP₁ : InjectivePresentation F := Classical.arbitrary _
  let IP₂ : InjectivePresentation G := Classical.arbitrary _
  let _ : Mono IP₁.f := IP₁.mono
  let _ : Injective IP₂.J := IP₂.injective
  let τ₂ : IP₁.J ⟶ IP₂.J := Injective.factorThru (g ≫ IP₂.f) IP₁.f
  have hcomm12 : IP₁.f ≫ τ₂ = g ≫ IP₂.f :=
    Injective.comp_factorThru (g ≫ IP₂.f) IP₁.f
  let τ₃ : cokernel IP₁.f ⟶ cokernel IP₂.f :=
    cokernel.desc IP₁.f (τ₂ ≫ cokernel.π IP₂.f) (by
      rw [← Category.assoc, hcomm12, Category.assoc, cokernel.condition, Limits.comp_zero])
  have hcomm23 : cokernel.π IP₁.f ≫ τ₃ = τ₂ ≫ cokernel.π IP₂.f :=
    cokernel.π_desc IP₁.f (τ₂ ≫ cokernel.π IP₂.f) _
  { τ₁ := g, τ₂ := τ₂, τ₃ := τ₃, comm₁₂ := hcomm12.symm
    comm₂₃ := hcomm23.symm }

private def extUnitZeroLinearEquiv [HasExt.{u} X.Modules] (F : X.Modules) :
    Ext.{u} (structureModule X) F 0 ≃ₗ[k] Cohomology F 0 :=
  (Ext.linearEquiv₀ (R := k)).trans ((unitHomTopLinearEquiv k F).trans
    (Scheme.Modules.cohomologyZeroBaseLinearEquiv k X F).symm)

private theorem extUnitZeroLinearEquiv_postcomp [HasExt.{u} X.Modules] {F G : X.Modules}
    (g : F ⟶ G) (e : Ext.{u} (structureModule X) F 0) :
    extUnitZeroLinearEquiv k G (Ext.postcompOfLinear (Ext.mk₀ g) k _ (add_zero 0) e) =
      Scheme.Modules.cohomologyMapBaseLinear k X g 0 (extUnitZeroLinearEquiv k F e) := by
  obtain ⟨φ, rfl⟩ := (Ext.linearEquiv₀ (R := k)).symm.surjective e
  apply (Scheme.Modules.cohomologyZeroBaseLinearEquiv k X G).injective
  rw [show Ext.postcompOfLinear (Ext.mk₀ g) k (structureModule X) (add_zero 0)
        ((Ext.linearEquiv₀ (R := k)).symm φ) = (Ext.linearEquiv₀ (R := k)).symm (φ ≫ g) from
      Ext.mk₀_comp_mk₀ φ g, Scheme.Modules.cohomologyZeroBaseLinearEquiv_naturality]
  simp only [extUnitZeroLinearEquiv, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  exact Scheme.Modules.unitHomEquivTop_comp (M := F) (N := G) φ g

private def extUnitOneQuotEquiv [HasExt.{u} X.Modules] (F : X.Modules) :
    (Ext.{u} (structureModule X) (injPresShortComplex F).X₃ 0 ⧸
        LinearMap.range
          (Ext.postcompOfLinear (Ext.mk₀ (injPresShortComplex F).g) k
            (structureModule X) (add_zero 0))) ≃ₗ[k]
      (Cohomology (injPresShortComplex F).X₃ 0 ⧸
        LinearMap.range (Scheme.Modules.cohomologyMapBaseLinear k X (injPresShortComplex F).g 0)) :=
  Submodule.Quotient.equiv _ _ (extUnitZeroLinearEquiv k (injPresShortComplex F).X₃) <| by
    ext z
    simp only [Submodule.mem_map, LinearMap.mem_range]
    refine ⟨fun ⟨x, ⟨y, hy⟩, hzx⟩ ↦
        ⟨extUnitZeroLinearEquiv k (injPresShortComplex F).X₂ y, ?_⟩,
      fun ⟨w, hw⟩ ↦ ⟨Ext.postcompOfLinear (Ext.mk₀ (injPresShortComplex F).g) k
        (structureModule X) (add_zero 0)
        ((extUnitZeroLinearEquiv k (injPresShortComplex F).X₂).symm w), ⟨_, rfl⟩, ?_⟩⟩
    · rw [← hzx, ← hy]
      exact (extUnitZeroLinearEquiv_postcomp k (injPresShortComplex F).g y).symm
    · exact (extUnitZeroLinearEquiv_postcomp k (injPresShortComplex F).g
        ((extUnitZeroLinearEquiv k (injPresShortComplex F).X₂).symm w)).trans
          (by rw [LinearEquiv.apply_symm_apply, hw])

private def extUnitOneLinearEquiv [HasExt.{u} X.Modules] (F : X.Modules) :
    Ext.{u} (structureModule X) F 1 ≃ₗ[k] Cohomology F 1 := by
  let S := injPresShortComplex F
  have hS : S.ShortExact := injPresShortComplex_shortExact F
  have _ : Injective S.X₂ := injPresShortComplex_injective F
  let postG := Ext.postcompOfLinear (Ext.mk₀ S.g) k (structureModule X) (add_zero 0)
  let conn1 := Ext.postcompOfLinear hS.extClass k (structureModule X) (zero_add 1)
  have hsurj : Function.Surjective conn1 := fun y ↦
    Ext.covariant_sequence_exact₁ (structureModule X) hS y
      (Ext.eq_zero_of_injective _) (zero_add 1)
  have hker : LinearMap.ker conn1 = LinearMap.range postG := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    refine ⟨fun hx ↦ Ext.covariant_sequence_exact₃ (structureModule X) hS x (zero_add 1) hx,
      fun ⟨y, hy⟩ ↦ ?_⟩
    subst hy
    change (y.comp (Ext.mk₀ S.g) (add_zero 0)).comp hS.extClass (zero_add 1) = 0
    rw [Ext.comp_assoc_of_second_deg_zero, hS.comp_extClass, Ext.comp_zero]
  exact (conn1.quotKerEquivOfSurjective hsurj).symm.trans ((Submodule.quotEquivOfEq _ _ hker).trans
    ((extUnitOneQuotEquiv k F).trans
      (TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologyOneLinearEquivOfIsFlasque k hS)))

private lemma extUnitOneLinearEquiv_comp_extClass [HasExt.{u} X.Modules] (F : X.Modules)
    (x : Ext.{u} (structureModule X) (injPresShortComplex F).X₃ 0) :
    extUnitOneLinearEquiv k F (x.comp (injPresShortComplex_shortExact F).extClass (zero_add 1)) =
      Scheme.Modules.cohomologyδ (injPresShortComplex_shortExact F) 0 1 rfl
        (extUnitZeroLinearEquiv k (injPresShortComplex F).X₃ x) := by
  let S := injPresShortComplex F
  have hS : S.ShortExact := injPresShortComplex_shortExact F
  have _ : Injective S.X₂ := injPresShortComplex_injective F
  let conn1 := Ext.postcompOfLinear hS.extClass k (structureModule X) (zero_add 1)
  have hsurj : Function.Surjective conn1 := fun y ↦
    Ext.covariant_sequence_exact₁ (structureModule X) hS y
      (Ext.eq_zero_of_injective _) (zero_add 1)
  have hsymm : (conn1.quotKerEquivOfSurjective hsurj).symm (conn1 x) =
      Submodule.Quotient.mk x := by
    apply (conn1.quotKerEquivOfSurjective hsurj).injective
    rw [LinearEquiv.apply_symm_apply, LinearMap.quotKerEquivOfSurjective_apply_mk]
  change (TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologyOneLinearEquivOfIsFlasque k hS)
    ((extUnitOneQuotEquiv k F) ((Submodule.quotEquivOfEq _ _ _)
      ((conn1.quotKerEquivOfSurjective hsurj).symm (conn1 x)))) = _
  rw [hsymm, Submodule.quotEquivOfEq_mk]
  change (TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologyOneLinearEquivOfIsFlasque k hS)
    (Submodule.Quotient.mk (extUnitZeroLinearEquiv k S.X₃ x)) = _
  exact TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologyOneLinearEquivOfIsFlasque_mk k hS _

private def extUnitSuccEquiv [HasExt.{u} X.Modules] {S : ShortComplex X.Modules}
    (hS : S.ShortExact) [Injective S.X₂] (n : ℕ) :
    Ext.{u} (structureModule X) S.X₁ (n + 2) ≃ₗ[k]
      Ext.{u} (structureModule X) S.X₃ (n + 1) := by
  let conn := Ext.postcompOfLinear hS.extClass k (structureModule X) (rfl : (n + 1) + 1 = n + 2)
  have hsurj : Function.Surjective conn := fun y ↦
    Ext.covariant_sequence_exact₁ (structureModule X) hS y (Ext.eq_zero_of_injective _) rfl
  have hinj : Function.Injective conn := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    obtain ⟨z, rfl⟩ := Ext.covariant_sequence_exact₃ (structureModule X) hS x
      (rfl : (n + 1) + 1 = n + 2) (LinearMap.mem_ker.mp hx)
    rw [Ext.eq_zero_of_injective z, Ext.zero_comp]
    exact Submodule.zero_mem _
  exact (LinearEquiv.ofBijective conn ⟨hinj, hsurj⟩).symm

private lemma extUnitSuccEquiv_symm_apply [HasExt.{u} X.Modules] {S : ShortComplex X.Modules}
    (hS : S.ShortExact) [Injective S.X₂] (n : ℕ)
    (x : Ext.{u} (structureModule X) S.X₃ (n + 1)) :
    (extUnitSuccEquiv k hS n).symm x = x.comp hS.extClass rfl :=
  rfl

/-- Natural `k`-linear isomorphism `Ext^n(𝒪_X, F) ≃ₗ[k] H^n(X, F)` for any `k`-scheme `X`. -/
def extUnitCohomologyEquiv [HasExt.{u} X.Modules] :
    (n : ℕ) → (F : X.Modules) → Ext.{u} (structureModule X) F n ≃ₗ[k] Cohomology F n
  | 0, F => extUnitZeroLinearEquiv k F
  | 1, F => extUnitOneLinearEquiv k F
  | n + 2, F =>
      let S := injPresShortComplex F
      have hS : S.ShortExact := injPresShortComplex_shortExact F
      have _ : Injective S.X₂ := injPresShortComplex_injective F
      (extUnitSuccEquiv k hS n).trans ((extUnitCohomologyEquiv (n + 1) S.X₃).trans
        (TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologySuccLinearEquivOfIsFlasque k hS n))

private lemma extUnitCohomologyEquiv_succ_succ_apply [HasExt.{u} X.Modules] (n : ℕ)
    (F : X.Modules) (e : Ext.{u} (structureModule X) F (n + 2)) :
    extUnitCohomologyEquiv k (n + 2) F e =
      TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologySuccLinearEquivOfIsFlasque k
        (injPresShortComplex_shortExact F) n
        (extUnitCohomologyEquiv k (n + 1) (injPresShortComplex F).X₃
          (extUnitSuccEquiv k (injPresShortComplex_shortExact F) n e)) :=
  rfl

/-- In degree `0`, `extUnitCohomologyEquiv` is `Ext.linearEquiv₀` composed with
`unitHomTopLinearEquiv` and `(cohomologyZeroBaseLinearEquiv)⁻¹`. -/
@[simp]
theorem extUnitCohomologyEquiv_zero_apply [HasExt.{u} X.Modules] (F : X.Modules)
    (e : Ext.{u} (structureModule X) F 0) :
    extUnitCohomologyEquiv k 0 F e =
      (Scheme.Modules.cohomologyZeroBaseLinearEquiv k X F).symm
        (F.unitHomEquivTop (Ext.linearEquiv₀ (C := X.Modules) (R := k) e)) := by
  rfl

/-- **Naturality of `extUnitCohomologyEquiv`**: postcomposition with `Ext.mk₀ g` corresponds to
the induced map on sheaf cohomology `cohomologyMapBaseLinear k X g n`. -/
theorem extUnitCohomologyEquiv_naturality [HasExt.{u} X.Modules] :
    ∀ (n : ℕ) {F G : X.Modules} (g : F ⟶ G) (e : Ext.{u} (structureModule X) F n),
      extUnitCohomologyEquiv k n G (e.comp (Ext.mk₀ g) (add_zero n)) =
        Scheme.Modules.cohomologyMapBaseLinear k X g n (extUnitCohomologyEquiv k n F e)
  | 0, F, G, g, e => extUnitZeroLinearEquiv_postcomp k g e
  | 1, F, G, g, e => by
      let φ := injPresShortComplexLift g
      have hS₁ := injPresShortComplex_shortExact F
      have hS₂ := injPresShortComplex_shortExact G
      obtain ⟨x, hx⟩ := Ext.covariant_sequence_exact₁ (structureModule X) hS₁ e
        (Ext.eq_zero_of_injective _) (zero_add 1)
      have hnatExt : (x.comp hS₁.extClass (zero_add 1)).comp (Ext.mk₀ φ.τ₁) (add_zero 1) =
          (x.comp (Ext.mk₀ φ.τ₃) (add_zero 0)).comp hS₂.extClass (zero_add 1) := by
        calc (x.comp hS₁.extClass (zero_add 1)).comp (Ext.mk₀ φ.τ₁) (add_zero 1)
            = x.comp (hS₁.extClass.comp (Ext.mk₀ φ.τ₁) (add_zero 1)) (zero_add 1) :=
              Ext.comp_assoc_of_third_deg_zero _ _ _ (zero_add 1)
          _ = x.comp ((Ext.mk₀ φ.τ₃).comp hS₂.extClass (zero_add 1)) (zero_add 1) :=
              congrArg (fun u ↦ x.comp u (zero_add 1)) (hS₁.extClass_naturality hS₂ φ)
          _ = (x.comp (Ext.mk₀ φ.τ₃) (add_zero 0)).comp hS₂.extClass (zero_add 1) :=
              (Ext.comp_assoc_of_second_deg_zero _ _ _ (zero_add 1)).symm
      have hstep : e.comp (Ext.mk₀ g) (add_zero 1) =
          (x.comp (Ext.mk₀ φ.τ₃) (add_zero 0)).comp hS₂.extClass (zero_add 1) :=
        (congrArg (fun u : Ext.{u} (structureModule X) F 1 ↦
          u.comp (Ext.mk₀ g) (add_zero 1)) hx.symm).trans hnatExt
      refine (congrArg (extUnitOneLinearEquiv k G) hstep).trans ?_
      refine (extUnitOneLinearEquiv_comp_extClass k G _).trans ?_
      refine (congrArg (Scheme.Modules.cohomologyδ hS₂ 0 1 rfl)
        (extUnitZeroLinearEquiv_postcomp k φ.τ₃ x)).trans ?_
      refine (congrArg (Scheme.Modules.cohomologyδ hS₂ 0 1 rfl)
        (congrFun (Scheme.Modules.coe_cohomologyMapBaseLinear k X φ.τ₃ 0) _)).trans ?_
      refine (Scheme.Modules.cohomologyδ_naturality hS₁ hS₂ φ 0 1 rfl
        (extUnitZeroLinearEquiv k (injPresShortComplex F).X₃ x)).symm.trans ?_
      refine (congrFun (Scheme.Modules.coe_cohomologyMapBaseLinear k X g 1) _).symm.trans ?_
      exact congrArg (Scheme.Modules.cohomologyMapBaseLinear k X g 1)
        ((extUnitOneLinearEquiv_comp_extClass k F x).symm.trans
          (congrArg (extUnitOneLinearEquiv k F) hx))
  | n + 2, F, G, g, e => by
      let φ := injPresShortComplexLift g
      have hS₁ := injPresShortComplex_shortExact F
      have hS₂ := injPresShortComplex_shortExact G
      let x : Ext.{u} (structureModule X) (injPresShortComplex F).X₃ (n + 1) :=
        extUnitSuccEquiv k hS₁ n e
      have hx : x.comp hS₁.extClass rfl = e := (extUnitSuccEquiv k hS₁ n).symm_apply_apply e
      have hnatExt : (x.comp hS₁.extClass rfl).comp (Ext.mk₀ φ.τ₁) (add_zero (n + 2)) =
          (x.comp (Ext.mk₀ φ.τ₃) (add_zero (n + 1))).comp hS₂.extClass rfl := by
        calc (x.comp hS₁.extClass rfl).comp (Ext.mk₀ φ.τ₁) (add_zero (n + 2))
            = x.comp (hS₁.extClass.comp (Ext.mk₀ φ.τ₁) (add_zero 1)) rfl :=
              Ext.comp_assoc_of_third_deg_zero _ _ _ rfl
          _ = x.comp ((Ext.mk₀ φ.τ₃).comp hS₂.extClass (zero_add 1)) rfl :=
              congrArg (fun u ↦ x.comp u rfl) (hS₁.extClass_naturality hS₂ φ)
          _ = (x.comp (Ext.mk₀ φ.τ₃) (add_zero (n + 1))).comp hS₂.extClass rfl :=
              (Ext.comp_assoc_of_second_deg_zero _ _ _ rfl).symm
      have hstep : e.comp (Ext.mk₀ g) (add_zero (n + 2)) =
          (x.comp (Ext.mk₀ φ.τ₃) (add_zero (n + 1))).comp hS₂.extClass rfl :=
        (congrArg (fun u : Ext.{u} (structureModule X) F (n + 2) ↦
          u.comp (Ext.mk₀ g) (add_zero (n + 2))) hx.symm).trans hnatExt
      have hsucc : extUnitSuccEquiv k hS₂ n (e.comp (Ext.mk₀ g) (add_zero (n + 2))) =
          x.comp (Ext.mk₀ φ.τ₃) (add_zero (n + 1)) :=
        (extUnitSuccEquiv k hS₂ n).symm.injective
          (((extUnitSuccEquiv k hS₂ n).symm_apply_apply _).trans hstep)
      refine (extUnitCohomologyEquiv_succ_succ_apply k n G _).trans ?_
      refine (congrArg
        (fun u ↦ TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologySuccLinearEquivOfIsFlasque
          k hS₂ n (extUnitCohomologyEquiv k (n + 1)
            (injPresShortComplex G).X₃ u)) hsucc).trans ?_
      refine (congrArg
        (TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologySuccLinearEquivOfIsFlasque k hS₂ n)
        (extUnitCohomologyEquiv_naturality (n + 1) φ.τ₃ x)).trans ?_
      refine (TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologySuccLinearEquivOfIsFlasque_apply
        k hS₂ n _).trans ?_
      refine (congrArg (Scheme.Modules.cohomologyδ hS₂ (n + 1) (n + 2) rfl)
        (congrFun (Scheme.Modules.coe_cohomologyMapBaseLinear k X φ.τ₃ (n + 1)) _)).trans ?_
      refine (Scheme.Modules.cohomologyδ_naturality hS₁ hS₂ φ (n + 1) (n + 2) rfl
        (extUnitCohomologyEquiv k (n + 1) (injPresShortComplex F).X₃ x)).symm.trans ?_
      refine (congrFun (Scheme.Modules.coe_cohomologyMapBaseLinear k X g (n + 2)) _).symm.trans ?_
      exact congrArg (Scheme.Modules.cohomologyMapBaseLinear k X g (n + 2))
        ((TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologySuccLinearEquivOfIsFlasque_apply
          k hS₁ n _).symm.trans (extUnitCohomologyEquiv_succ_succ_apply k n F e).symm)

end LinearAndExtCohomology

/-! ### 2. Projective Embeddings into `ℙ^{n+1}_k` (`N ≥ 1`) -/

section ProjectiveEmbedding

/-- Every projective `k`-scheme admits a closed immersion over `Spec k` into
`Proj (Sym_k (Fin (n + 2) → k))` for some `n : ℕ`. -/
theorem exists_closedImmersion_proj_fin_ge_two (k : Type u) [Field k]
    (X : Scheme.{u}) [X.Over (Spec (.of k))] [X.IsProjectiveOver k] :
    ∃ (n : ℕ)
      (i : X ⟶ Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin (n + 2) → k))),
      IsClosedImmersion i ∧ i.IsOver (Spec (.of k)) := by
  obtain ⟨M, _, _, _, f, hf, hfOver⟩ :=
    Scheme.IsProjectiveOver.exists_isClosedImmersion (R := k) (X := X)
  let _ : AddCommGroup M := Module.addCommMonoidToAddCommGroup k
  let r := Module.finrank k M
  let b : Module.Basis (Fin r) k M := Module.finBasis k M
  let π : (Fin (r + 2) → k) →ₗ[k] M :=
    { toFun := fun v ↦ ∑ j : Fin r, v (Fin.castLE (by omega) j) • b j
      map_add' := fun v w ↦ by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, RingHom.id_apply] }
  have hπSurj : Function.Surjective π := by
    intro m
    refine ⟨fun j ↦ if h : j.1 < r then b.repr m ⟨j.1, h⟩ else 0, ?_⟩
    dsimp only [π, LinearMap.coe_mk, AddHom.coe_mk]
    have hterm : ∀ j : Fin r,
        (if h : (Fin.castLE (by omega : r ≤ r + 2) j).1 < r then
          b.repr m ⟨(Fin.castLE (by omega) j).1, h⟩ else 0) • b j =
        b.repr m j • b j := fun j ↦ by simp [j.2]
    simp_rw [hterm]
    exact b.sum_repr m
  let φ := _root_.SymmetricAlgebra.gradedMap k π
  have hφSurj : Function.Surjective φ := by
    have hmap : Function.Surjective (_root_.SymmetricAlgebra.map k π) := by
      rw [← AlgHom.range_eq_top, eq_top_iff]
      intro a _
      have ha : a ∈ Algebra.adjoin k (Set.range (_root_.SymmetricAlgebra.ι k M)) := by
        rw [_root_.SymmetricAlgebra.adjoin_range_ι]
        exact Algebra.mem_top
      refine Algebra.adjoin_le ?_ ha
      rintro _ ⟨m, rfl⟩
      obtain ⟨v, rfl⟩ := hπSurj m
      exact ⟨_root_.SymmetricAlgebra.ι k _ v, _root_.SymmetricAlgebra.map_apply_ι k π v⟩
    intro y
    obtain ⟨x, hx⟩ := hmap y
    exact ⟨x, (_root_.SymmetricAlgebra.gradedMap_apply k π x).trans hx⟩
  have hirr : HomogeneousIdeal.irrelevant (TauCeti.SymmetricAlgebra.homogeneousSubmodule k M) ≤
      (HomogeneousIdeal.irrelevant
        (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin (r + 2) → k))).map φ :=
    HomogeneousIdeal.irrelevant_le_map_of_surjective φ hφSurj
  let g : Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule k M) ⟶
      Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin (r + 2) → k)) :=
    Proj.map φ hirr
  have _ : IsClosedImmersion g := Proj.isClosedImmersion_map φ hirr hφSurj
  have _ : g.IsOver (Spec (.of k)) := by
    refine ⟨?_⟩
    change g ≫ TauCeti.SymmetricAlgebra.projToSpec k (Fin (r + 2) → k) =
      TauCeti.SymmetricAlgebra.projToSpec k M
    rw [TauCeti.SymmetricAlgebra.projToSpec_def, TauCeti.SymmetricAlgebra.projToSpec_def,
      ← Category.assoc, Proj.map_toSpecZero, Category.assoc, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp]
    congr 2
    ext c
    change (φ.gradedZeroRingHom (algebraMap k _ c) : SymmetricAlgebra k M) =
      (algebraMap k _ c : SymmetricAlgebra k M)
    rw [GradedRingHom.gradedZeroRingHom_apply_coe, _root_.SymmetricAlgebra.gradedMap_apply]
    exact (_root_.SymmetricAlgebra.map k π).commutes c
  exact ⟨r, f ≫ g, inferInstance, inferInstance⟩

/-- `Proj (Sym_k (Fin (N + 1) → k))` is smooth of relative dimension `N` over `Spec k`. -/
instance instSmoothOfRelativeDimensionProjFin (k : Type u) [Field k] (N : ℕ) :
    SmoothOfRelativeDimension N
      (Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin (N + 1) → k)) ↘
        Spec (.of k)) := by
  let e := projSymmetricAlgebraIsoProjectiveSpace (Pi.basisFun k (Fin (N + 1)))
  have hcomp : (Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin (N + 1) → k)) ↘
      Spec (.of k)) = e.hom ≫ (projectiveSpace k N ↘ Spec (.of k)) :=
    (comp_over e.hom (Spec (.of k))).symm
  rw [hcomp]
  have _ : SmoothOfRelativeDimension N (projectiveSpace k N ↘ Spec (.of k)) :=
    instSmoothOfRelativeDimensionProjectiveSpace k N
  have h0N : SmoothOfRelativeDimension (0 + N)
      (e.hom ≫ (projectiveSpace k N ↘ Spec (.of k))) := inferInstance
  simpa only [zero_add] using h0N

end ProjectiveEmbedding

/-! ### 3. Exterior-Power Determinant Formula -/

/-- Linear combination of `n` vectors scales their `n`-fold wedge product by the determinant of
the coefficient matrix. -/
lemma exteriorPower_ιMulti_matrix_mul {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (v : Fin n → M) :
    exteriorPower.ιMulti R n (fun i ↦ ∑ j : Fin n, A i j • v j) =
      A.det • exteriorPower.ιMulti R n v := by
  let L : (Fin n → R) →ₗ[R] M := Fintype.linearCombination R v
  have h1 : exteriorPower.map n L (exteriorPower.map n Aᵀ.toLin'
      (exteriorPower.ιMulti R n (Pi.basisFun R (Fin n)))) =
      A.det • exteriorPower.ιMulti R n v := by
    rw [(Pi.basisFun R (Fin n)).map_exteriorPower_top_eq_det_smul Aᵀ.toLin',
      LinearMap.det_toLin', Matrix.det_transpose, LinearMap.smul_apply, LinearMap.id_apply,
      map_smul, exteriorPower.map_apply_ιMulti]
    congr 1
    congr 1
    ext i
    simp [L]
  have h2 : exteriorPower.map n L (exteriorPower.map n Aᵀ.toLin'
      (exteriorPower.ιMulti R n (Pi.basisFun R (Fin n)))) =
      exteriorPower.ιMulti R n (fun i ↦ ∑ j : Fin n, A i j • v j) := by
    rw [exteriorPower.map_apply_ιMulti, exteriorPower.map_apply_ιMulti]
    congr 1
    ext i
    simp [L, Fintype.linearCombination_apply, Pi.basisFun_apply]
  exact h2.symm.trans h1

/-! ### 4. Projective Transition Permutation & Jacobian Determinant -/

section ExteriorDet

/-- Sign of the cycle `σ : Perm (Fin n)` that sends `a` to `b`, shifts indices strictly between
`a` and `b` by `±1`, and fixes all other indices. -/
private lemma sign_intervalCycle {n : ℕ} (a b : Fin n) (σ : Equiv.Perm (Fin n))
    (hab : a.1 ≤ b.1)
    (ha : σ a = b)
    (hmid : ∀ x : Fin n, a.1 < x.1 → x.1 ≤ b.1 → (σ x).1 + 1 = x.1)
    (hout : ∀ x : Fin n, x.1 < a.1 ∨ b.1 < x.1 → σ x = x) :
    (Equiv.Perm.sign σ : ℤ) = (-1 : ℤ) ^ (b.1 - a.1) := by
  suffices ∀ d : ℕ, ∀ (a b : Fin n) (σ : Equiv.Perm (Fin n)),
      b.1 = a.1 + d → σ a = b →
      (∀ x : Fin n, a.1 < x.1 → x.1 ≤ b.1 → (σ x).1 + 1 = x.1) →
      (∀ x : Fin n, x.1 < a.1 ∨ b.1 < x.1 → σ x = x) →
      (Equiv.Perm.sign σ : ℤ) = (-1 : ℤ) ^ d by
    exact this (b.1 - a.1) a b σ (by omega) ha hmid hout
  intro d
  induction d with
  | zero =>
    intro a b σ hba ha hmid hout
    have hσ1 : σ = 1 := by
      ext x
      rcases lt_trichotomy x.1 a.1 with hx | hx | hx
      · exact congrArg Fin.val (hout x (Or.inl hx))
      · have hxa : x = a := Fin.ext hx
        rw [hxa]
        exact (congrArg Fin.val ha).trans (by change b.1 = a.1; omega)
      · exact congrArg Fin.val (hout x (Or.inr (by omega)))
    rw [hσ1, map_one]
    simp
  | succ d ih =>
    intro a b σ hba ha hmid hout
    let a' : Fin n := ⟨a.1 + 1, by omega⟩
    have haa' : a ≠ a' := by intro h; have := congrArg Fin.val h; dsimp [a'] at this; omega
    let τ := Equiv.swap a a'
    let σ' := σ * τ
    have hsign : (Equiv.Perm.sign σ : ℤ) = -(Equiv.Perm.sign σ' : ℤ) := by
      have hmul : Equiv.Perm.sign σ' = Equiv.Perm.sign σ * Equiv.Perm.sign τ := map_mul _ _ _
      rw [Equiv.Perm.sign_swap haa'] at hmul
      have hcast : (Equiv.Perm.sign σ' : ℤ) = (Equiv.Perm.sign σ : ℤ) * (-1) := by
        rw [hmul]; simp
      omega
    have hσ'a' : σ' a' = b := by
      change σ (Equiv.swap a a' a') = b
      rw [Equiv.swap_apply_right, ha]
    have hσ'mid : ∀ x : Fin n, a'.1 < x.1 → x.1 ≤ b.1 → (σ' x).1 + 1 = x.1 := by
      intro x hx1 hx2
      change (σ (Equiv.swap a a' x)).1 + 1 = x.1
      rw [Equiv.swap_apply_of_ne_of_ne (by intro h; subst h; dsimp [a'] at hx1; omega)
        (by intro h; subst h; omega)]
      exact hmid x (by dsimp [a'] at hx1; omega) hx2
    have hσ'out : ∀ x : Fin n, x.1 < a'.1 ∨ b.1 < x.1 → σ' x = x := by
      intro x hx
      change σ (Equiv.swap a a' x) = x
      rcases hx with hx | hx
      · rcases eq_or_lt_of_le (Nat.le_of_lt_succ hx : x.1 ≤ a.1) with hxa | hxa
        · have hxaeq : x = a := Fin.ext hxa
          rw [hxaeq, Equiv.swap_apply_left]
          have hm : (σ a').1 + 1 = a.1 + 1 :=
            hmid a' (by dsimp [a']; omega) (by dsimp [a']; omega)
          exact Fin.ext (by omega)
        · rw [Equiv.swap_apply_of_ne_of_ne (by intro h; subst h; omega)
            (by intro h; subst h; dsimp [a'] at hxa; omega)]
          exact hout x (Or.inl hxa)
      · rw [Equiv.swap_apply_of_ne_of_ne (by intro h; subst h; omega)
          (by intro h; subst h; dsimp [a'] at hx; omega)]
        exact hout x (Or.inr hx)
    rw [hsign, ih a' b σ' (by dsimp [a']; omega) hσ'a' hσ'mid hσ'out, pow_succ]
    ring

/-- The unique `m : Fin N` such that `β.succAbove m = α`, for `α ≠ β` in `Fin (N + 1)`. -/
def finRemove {N : ℕ} (β α : Fin (N + 1)) (h : α ≠ β) : Fin N :=
  if hlt : α.1 < β.1 then ⟨α.1, by omega⟩ else ⟨α.1 - 1, by
    have hne : α.1 ≠ β.1 := fun heq ↦ h (Fin.ext heq)
    omega⟩

lemma succAbove_finRemove {N : ℕ} (β α : Fin (N + 1)) (h : α ≠ β) :
    β.succAbove (finRemove β α h) = α := by
  dsimp only [finRemove]
  split_ifs with hlt
  · rw [Fin.succAbove_of_castSucc_lt β _ (show (⟨α.1, _⟩ : Fin N).castSucc < β from hlt)]
    exact Fin.ext rfl
  · have hne : α.1 ≠ β.1 := fun heq ↦ h (Fin.ext heq)
    rw [Fin.succAbove_of_le_castSucc β _ (show β ≤ (⟨α.1 - 1, _⟩ : Fin N).castSucc from by
      change β.1 ≤ α.1 - 1; omega)]
    exact Fin.ext (by change α.1 - 1 + 1 = α.1; omega)

lemma finRemove_succAbove {N : ℕ} (β : Fin (N + 1)) (m : Fin N) :
    finRemove β (β.succAbove m) (β.succAbove_ne m) = m :=
  β.succAbove_right_injective (succAbove_finRemove β (β.succAbove m) (β.succAbove_ne m))

/-- Coordinate-transition permutation `σ_{α, β} : Perm (Fin N)` matching `β.succAbove m` with
`α.succAbove (σ m)` when `β.succAbove m ≠ α`, sending `α`'s index to `β`'s index. -/
def projTransitionPerm {N : ℕ} {α β : Fin (N + 1)} (hαβ : α ≠ β) :
    Equiv.Perm (Fin N) :=
  let m₀ : Fin N := finRemove β α hαβ
  let ℓ₀ : Fin N := finRemove α β hαβ.symm
  have hm₀ : β.succAbove m₀ = α := succAbove_finRemove β α hαβ
  have hℓ₀ : α.succAbove ℓ₀ = β := succAbove_finRemove α β hαβ.symm
  let toFun : Fin N → Fin N := fun m ↦
    if h : β.succAbove m = α then ℓ₀ else finRemove α (β.succAbove m) h
  let invFun : Fin N → Fin N := fun ℓ ↦
    if h : α.succAbove ℓ = β then m₀ else finRemove β (α.succAbove ℓ) h
  { toFun := toFun
    invFun := invFun
    left_inv := fun m ↦ by
      dsimp only [toFun, invFun]
      by_cases hm : β.succAbove m = α
      · simp only [hm, ↓reduceDIte, hℓ₀]
        exact β.succAbove_right_injective (hm₀.trans hm.symm)
      · simp only [hm, ↓reduceDIte]
        have h1 : α.succAbove (finRemove α (β.succAbove m) hm) = β.succAbove m :=
          succAbove_finRemove α (β.succAbove m) hm
        have hne : α.succAbove (finRemove α (β.succAbove m) hm) ≠ β := by
          rw [h1]; exact β.succAbove_ne m
        simp only [hne, ↓reduceDIte]
        exact β.succAbove_right_injective ((succAbove_finRemove β _ hne).trans h1)
    right_inv := fun ℓ ↦ by
      dsimp only [toFun, invFun]
      by_cases hℓ : α.succAbove ℓ = β
      · simp only [hℓ, ↓reduceDIte, hm₀]
        exact α.succAbove_right_injective (hℓ₀.trans hℓ.symm)
      · simp only [hℓ, ↓reduceDIte]
        have h1 : β.succAbove (finRemove β (α.succAbove ℓ) hℓ) = α.succAbove ℓ :=
          succAbove_finRemove β (α.succAbove ℓ) hℓ
        have hne : β.succAbove (finRemove β (α.succAbove ℓ) hℓ) ≠ α := by
          rw [h1]; exact α.succAbove_ne ℓ
        simp only [hne, ↓reduceDIte]
        exact α.succAbove_right_injective ((succAbove_finRemove α _ hne).trans h1) }

lemma projTransitionPerm_symm {N : ℕ} {α β : Fin (N + 1)} (hαβ : α ≠ β) :
    (projTransitionPerm hαβ).symm = projTransitionPerm hαβ.symm := by
  ext ℓ
  rfl

lemma projTransitionPerm_apply_finRemove {N : ℕ} {α β : Fin (N + 1)}
    (hαβ : α ≠ β) :
    projTransitionPerm hαβ (finRemove β α hαβ) = finRemove α β hαβ.symm := by
  dsimp only [projTransitionPerm, Equiv.coe_fn_mk]
  simp only [succAbove_finRemove β α hαβ, ↓reduceDIte]

lemma succAbove_projTransitionPerm {N : ℕ} {α β : Fin (N + 1)} (hαβ : α ≠ β)
    {m : Fin N} (hm : m ≠ finRemove β α hαβ) :
    α.succAbove (projTransitionPerm hαβ m) = β.succAbove m := by
  have hne : β.succAbove m ≠ α := fun h ↦
    hm (β.succAbove_right_injective (h.trans (succAbove_finRemove β α hαβ).symm))
  dsimp only [projTransitionPerm, Equiv.coe_fn_mk]
  simp only [hne, ↓reduceDIte]
  exact succAbove_finRemove α (β.succAbove m) hne

lemma sign_projTransitionPerm {N : ℕ} {α β : Fin (N + 1)} (hαβ : α ≠ β) :
    -(Equiv.Perm.sign (projTransitionPerm hαβ) : ℤ) =
      (-1 : ℤ) ^ (α : ℕ) * (-1 : ℤ) ^ (β : ℕ) := by
  have hlt : ∀ {α β : Fin (N + 1)} (h : α < β),
      -(Equiv.Perm.sign (projTransitionPerm h.ne) : ℤ) =
        (-1 : ℤ) ^ (α : ℕ) * (-1 : ℤ) ^ (β : ℕ) := by
    intro α β h
    let m₀ : Fin N := finRemove β α h.ne
    let ℓ₀ : Fin N := finRemove α β h.ne.symm
    have hαβlt : α.1 < β.1 := h
    have hm₀Val : m₀.1 = α.1 := by
      dsimp only [m₀, finRemove]
      simp only [hαβlt, ↓reduceDIte]
    have hℓ₀Val : ℓ₀.1 + 1 = β.1 := by
      dsimp only [ℓ₀, finRemove]
      simp only [show ¬(β.1 < α.1) by omega, ↓reduceDIte]
      omega
    have hsign := sign_intervalCycle m₀ ℓ₀ (projTransitionPerm h.ne) (by omega)
      (projTransitionPerm_apply_finRemove h.ne)
      (fun x hx1 hx2 ↦ by
        have hxne : x ≠ m₀ := fun hx ↦ by subst hx; omega
        have hsucc := succAbove_projTransitionPerm h.ne hxne
        have hβx : (β.succAbove x).1 = x.1 := by
          rw [Fin.succAbove_of_castSucc_lt β x (show x.1 < β.1 by omega)]
          rfl
        by_cases hc : (projTransitionPerm h.ne x).castSucc < α
        · rw [Fin.succAbove_of_castSucc_lt α _ hc] at hsucc
          have h1 : (projTransitionPerm h.ne x).1 < α.1 := hc
          have h2 : (projTransitionPerm h.ne x).1 = x.1 :=
            (congrArg Fin.val hsucc).trans hβx
          omega
        · rw [Fin.succAbove_of_le_castSucc α _ (le_of_not_gt hc)] at hsucc
          exact (congrArg Fin.val hsucc).trans hβx)
      (fun x hx ↦ by
        have hxne : x ≠ m₀ := fun hxm ↦ by
          subst hxm; rcases hx with hx | hx <;> omega
        have hsucc := succAbove_projTransitionPerm h.ne hxne
        rcases hx with hx | hx
        · have hβx : (β.succAbove x).1 = x.1 := by
            rw [Fin.succAbove_of_castSucc_lt β x (show x.1 < β.1 by omega)]
            rfl
          by_cases hc : (projTransitionPerm h.ne x).castSucc < α
          · rw [Fin.succAbove_of_castSucc_lt α _ hc] at hsucc
            exact Fin.ext ((congrArg Fin.val hsucc).trans hβx)
          · rw [Fin.succAbove_of_le_castSucc α _ (le_of_not_gt hc)] at hsucc
            have h1 : α.1 ≤ (projTransitionPerm h.ne x).1 := not_lt.mp hc
            have h2 : (projTransitionPerm h.ne x).1 + 1 = x.1 :=
              (congrArg Fin.val hsucc).trans hβx
            omega
        · have hβx : (β.succAbove x).1 = x.1 + 1 := by
            rw [Fin.succAbove_of_le_castSucc β x (show β.1 ≤ x.1 by omega)]
            rfl
          by_cases hc : (projTransitionPerm h.ne x).castSucc < α
          · rw [Fin.succAbove_of_castSucc_lt α _ hc] at hsucc
            have h1 : (projTransitionPerm h.ne x).1 < α.1 := hc
            have h2 : (projTransitionPerm h.ne x).1 = x.1 + 1 :=
              (congrArg Fin.val hsucc).trans hβx
            omega
          · rw [Fin.succAbove_of_le_castSucc α _ (le_of_not_gt hc)] at hsucc
            have h2 : (projTransitionPerm h.ne x).1 + 1 = x.1 + 1 :=
              (congrArg Fin.val hsucc).trans hβx
            exact Fin.ext (by omega))
    rw [hsign]
    have hexp : β.1 = α.1 + ((ℓ₀.1 - m₀.1) + 1) := by omega
    rw [hexp, pow_add, pow_add, pow_one, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
    ring
  rcases lt_or_gt_of_ne hαβ with h | h
  · exact hlt h
  · have hinv : Equiv.Perm.sign (projTransitionPerm h.ne.symm) =
        Equiv.Perm.sign (projTransitionPerm h.ne) := by
      have hs := projTransitionPerm_symm h.ne
      rw [← hs]
      exact Equiv.Perm.sign_inv (projTransitionPerm h.ne)
    rw [hinv, hlt h, mul_comm]

/-- Determinant of the Jacobian matrix `M` expressing `dt_{β, m}` in terms of `dt_{α, ℓ}`:
row `m₀` has `-v^2` at column `ℓ₀` (0 elsewhere); every row `m ≠ m₀` has `v` at `σ m`
and `c m` at column `ℓ₀` (0 elsewhere). Its determinant is `-(sign σ) * v^(N + 1)`. -/
lemma det_projTransitionMatrix {R : Type*} [CommRing R] {N : ℕ}
    {α β : Fin (N + 1)} (hαβ : α ≠ β) (v : R) (c : Fin N → R) :
    let m₀ : Fin N := finRemove β α hαβ
    let ℓ₀ : Fin N := finRemove α β hαβ.symm
    let σ := projTransitionPerm hαβ
    let M : Matrix (Fin N) (Fin N) R := fun m ℓ ↦
      if m = m₀ then (if ℓ = ℓ₀ then -(v ^ 2) else 0)
      else (if ℓ = σ m then v else if ℓ = ℓ₀ then c m else 0)
    M.det = (((-1 : ℤ) ^ (α : ℕ) * (-1 : ℤ) ^ (β : ℕ) : ℤ) : R) * v ^ (N + 1) := by
  intro m₀ ℓ₀ σ M
  have hσm₀ : σ m₀ = ℓ₀ := projTransitionPerm_apply_finRemove hαβ
  have hσinvℓ₀ : σ.symm ℓ₀ = m₀ := σ.symm_apply_eq.mpr hσm₀.symm
  rw [Matrix.det_apply]
  have hzero : ∀ τ : Equiv.Perm (Fin N), τ ≠ σ.symm →
      Equiv.Perm.sign τ • (∏ ℓ : Fin N, M (τ ℓ) ℓ) = 0 := by
    intro τ hτ
    suffices ∃ ℓ : Fin N, M (τ ℓ) ℓ = 0 by
      obtain ⟨ℓ, hℓ⟩ := this
      have hp : ∏ i : Fin N, M (τ i) i = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ ℓ) hℓ
      rw [hp, smul_zero]
    have hex : ∃ ℓ : Fin N, ℓ ≠ ℓ₀ ∧ τ ℓ ≠ σ.symm ℓ := by
      by_contra! hall
      apply hτ
      refine Equiv.ext fun ℓ ↦ ?_
      by_cases hℓ : ℓ = ℓ₀
      · subst hℓ
        by_contra hne
        let ℓ' := τ.symm (σ.symm ℓ₀)
        have hℓ'ne : ℓ' ≠ ℓ₀ := by
          intro heq
          apply hne
          have happly : τ ℓ' = τ ℓ₀ := congrArg τ heq
          have hinv : τ ℓ' = σ.symm ℓ₀ := τ.apply_symm_apply _
          exact happly.symm.trans hinv
        have h1 : τ ℓ' = σ.symm ℓ' := hall ℓ' hℓ'ne
        have h2 : τ ℓ' = σ.symm ℓ₀ := τ.apply_symm_apply _
        exact hℓ'ne (σ.symm.injective (h1.symm.trans h2))
      · exact hall ℓ hℓ
    obtain ⟨ℓ, hℓ, hτℓ⟩ := hex
    refine ⟨ℓ, ?_⟩
    dsimp only [M]
    by_cases h1 : τ ℓ = m₀
    · simp only [h1, hℓ, ↓reduceIte]
    · have h2 : ℓ ≠ σ (τ ℓ) := fun h ↦ hτℓ ((σ.symm_apply_eq.mpr h).symm)
      simp only [h1, h2, hℓ, ↓reduceIte]
  rw [Finset.sum_eq_single σ.symm (fun τ _ hτ ↦ hzero τ hτ)
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  have hprod : ∏ ℓ : Fin N, M (σ.symm ℓ) ℓ = -(v ^ (N + 1)) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ℓ₀)]
    have hfirst : M (σ.symm ℓ₀) ℓ₀ = -(v ^ 2) := by
      dsimp only [M]
      simp only [hσinvℓ₀, ↓reduceIte]
    have hrest : ∀ ℓ ∈ Finset.univ.erase ℓ₀, M (σ.symm ℓ) ℓ = v := by
      intro ℓ hℓ
      have hne : ℓ ≠ ℓ₀ := Finset.ne_of_mem_erase hℓ
      have hmne : σ.symm ℓ ≠ m₀ := fun h ↦
        hne (σ.symm.injective (h.trans hσinvℓ₀.symm))
      dsimp only [M]
      split_ifs with h1 h2
      · exact absurd h1 hmne
      · rfl
      · exact absurd (σ.apply_symm_apply ℓ).symm h2
    rw [hfirst, Finset.prod_congr rfl hrest, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ ℓ₀), Finset.card_univ, Fintype.card_fin]
    have hN : 1 ≤ N := Fin.pos ℓ₀
    rw [neg_mul, ← pow_add]
    congr 2
    omega
  rw [hprod]
  have hsignInv : Equiv.Perm.sign σ.symm = Equiv.Perm.sign σ := Equiv.Perm.sign_inv σ
  rw [hsignInv, Units.smul_def, zsmul_eq_mul, mul_neg, ← neg_mul, ← Int.cast_neg,
    sign_projTransitionPerm hαβ]

end ExteriorDet

end AlgebraicGeometry.SerreDualityProof

end
