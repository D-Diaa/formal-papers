module

public import PaperLib.AlgebraicGeometry.RelativeProj.Twist.Basic

/-!
# Local Trivialized Graded-Section Equivalences for Invertible-Sheaf Twists

Over any open subset $U \subseteq X$ on which an invertible $\mathcal{O}_X$-module $\mathcal{L}$
admits a nowhere-vanishing section $e \in \Gamma(U, \mathcal{L})$ (i.e.,
`L.obj.nonvanishingLocus e = U`), tensoring degree $n$ with the $n$-th symmetric power $e^n$
defines a $\Gamma(X, U)$-algebra isomorphism
`twistSectionsAlgEquiv : ⨁ n, Γ(A_n, U) ≃ₐ[Γ(X, U)] ⨁ n, Γ((A_{(L)})_n, U)` and inverse graded
ring homomorphisms `twistSectionsGradedHom` and `twistSectionsGradedHomInv`. We prove that
`twistSectionsGradedHom` carries the irrelevant ideal onto the irrelevant ideal, is natural with
respect to open restriction, and transforms under unit rescaling $e \mapsto u \cdot e$ by
precomposition with `GradedAlgebra.unitScaleGradedHom`.

## Main declarations

In `TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra`:

* `bijective_sectionsFunctor_μ_of_nonvanishingLocus_eq`: tensoring sections over `U` with a
  nowhere-vanishing section of an invertible sheaf is bijective.
* `powDegreeOneSection`, `of_powDegreeOneSection`, `nonvanishingLocus_powDegreeOneSection`,
  `powDegreeOneSection_zero`, `powDegreeOneSection_mul`, `powDegreeOneSection_restrict`: degree-$n$
  symmetric powers of a local section of `L`.
* `twistSectionsComponentLinearMap`, `twistSectionsAlgHom`, `twistSectionsAlgEquiv`,
  `twistSectionsGradedHom`, `twistSectionsGradedHomInv`,
  `irrelevant_le_map_twistSectionsGradedHom`, `restrictGradedSections_comp_twistSectionsGradedHom`,
  `twistSectionsGradedHom_units_smul`: local trivialized graded section homomorphisms,
  equivalences, restriction naturality, and unit-scaling covariance.
-/

public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open _root_.DirectSum

namespace TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra

variable {X : Scheme.{u}}

/-! ### Local trivialized graded section isomorphism -/

private lemma bijective_sectionsFunctor_μ_top_of_nonvanishing {Y : Scheme.{u}}
    (P N : Y.Modules) [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y N]
    (e : Γ(N, ⊤)) (he : N.nonvanishingLocus e = ⊤) :
    Function.Bijective (fun m : Γ(P, ⊤) ↦
      Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor (⊤ : Y.Opens)) P N
        (TensorProduct.tmul Γ(Y, ⊤) m e)) := by
  let F := Scheme.Modules.sectionsFunctor (⊤ : Y.Opens)
  let ψ₀ := N.unitIsoEquivNonvanishingSection.symm ⟨e, he⟩
  let ψ : 𝟙_ Y.Modules ≅ N := eqToIso (TauCeti.SheafOfModules.tensorUnit_eq Y.sheaf) ≪≫ ψ₀
  have hψ1 : ψ.hom.app (⊤ : Y.Opens) (1 : Γ(Y, ⊤)) = e := by
    change ψ₀.hom.val.app (op (⊤ : Y.Opens)) (1 : Γ(Y, ⊤)) = e
    rw [Scheme.Modules.unitIsoEquivNonvanishingSection_symm_apply_hom,
      Scheme.Modules.unitHomEquivTop_symm_val_app,
      Subsingleton.elim (⊤ : Y.Opens).leTop (𝟙 ⊤), op_id, N.presheaf.map_id,
      ConcreteCategory.id_apply, one_smul]
  let α : P ≅ P ⊗ N := (ρ_ P).symm ≪≫ whiskerLeftIso P ψ
  have hmor : F.map α.hom = (ρ_ (F.obj P)).inv ≫
      (𝟙 (F.obj P) ⊗ₘ (Functor.LaxMonoidal.ε F ≫ F.map ψ.hom)) ≫
      Functor.LaxMonoidal.μ F P N := by
    have hinv : F.map (ρ_ P).inv = (ρ_ (F.obj P)).inv ≫
        (𝟙 (F.obj P) ⊗ₘ Functor.LaxMonoidal.ε F) ≫ Functor.LaxMonoidal.μ F P (𝟙_ Y.Modules) := by
      rw [MonoidalCategory.id_tensorHom, ← cancel_mono (F.map (ρ_ P).hom), ← F.map_comp,
        Iso.inv_hom_id, F.map_id, Category.assoc, Category.assoc,
        ← Functor.LaxMonoidal.right_unitality F P, Iso.inv_hom_id]
    have hcomp : α.hom = (ρ_ P).inv ≫ (𝟙 P ⊗ₘ ψ.hom) := by
      change (ρ_ P).inv ≫ (P ◁ ψ.hom) = _; rw [MonoidalCategory.id_tensorHom]
    rw [hcomp, F.map_comp, hinv, Category.assoc, Category.assoc,
      ← Functor.LaxMonoidal.μ_natural, F.map_id,
      MonoidalCategory.tensorHom_comp_tensorHom_assoc, Category.id_comp]
  have h1 : (Functor.LaxMonoidal.ε F ≫ F.map ψ.hom)
      ((1 : Γ(Y, ⊤)) : 𝟙_ (ModuleCat.{u} Γ(Y, ⊤))) = e := by
    rw [ConcreteCategory.comp_apply]
    have hε : Functor.LaxMonoidal.ε F ((1 : Γ(Y, ⊤)) : 𝟙_ (ModuleCat.{u} Γ(Y, ⊤))) =
        ((1 : Γ(Y, ⊤)) : F.obj (𝟙_ Y.Modules)) := by
      rw [Scheme.Modules.sectionsFunctor_ε]; rfl
    exact (congrArg (F.map ψ.hom) hε).trans hψ1
  have hfun : (fun m : Γ(P, ⊤) ↦ Functor.LaxMonoidal.μ F P N
      (TensorProduct.tmul Γ(Y, ⊤) m e)) = ⇑(F.map α.hom) := by
    funext m; symm
    have hm0 : F.map α.hom (m : F.obj P) =
        Functor.LaxMonoidal.μ F P N
          ((𝟙 (F.obj P) ⊗ₘ (Functor.LaxMonoidal.ε F ≫ F.map ψ.hom))
            ((ρ_ (F.obj P)).inv (m : F.obj P))) :=
      (ConcreteCategory.congr_hom hmor (m : F.obj P)).trans
        ((ConcreteCategory.comp_apply _ _ _).trans (ConcreteCategory.comp_apply _ _ _))
    exact hm0.trans (congrArg (Functor.LaxMonoidal.μ F P N) <|
      (ModuleCat.MonoidalCategory.tensorHom_tmul (𝟙 (F.obj P))
        (Functor.LaxMonoidal.ε F ≫ F.map ψ.hom) (m : F.obj P)
        ((1 : Γ(Y, ⊤)) : 𝟙_ (ModuleCat.{u} Γ(Y, ⊤)))).trans
        (congrArg (TensorProduct.tmul Γ(Y, ⊤) (m : F.obj P)) h1))
  rw [hfun]; exact (ConcreteCategory.isIso_iff_bijective (F.map α.hom)).mp inferInstance

/-- Tensoring sections over `U` with a nowhere-vanishing section `e` of an invertible sheaf `N`
yields a bijection `Γ(M, U) → Γ(M ⊗ N, U)` for every quasi-coherent module `M`. -/
lemma bijective_sectionsFunctor_μ_of_nonvanishingLocus_eq
    (M N : X.Modules) [M.IsQuasicoherent]
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X N]
    {U : X.Opens} (e : Γ(N, U)) (he : N.nonvanishingLocus e = U) :
    Function.Bijective (fun m : Γ(M, U) ↦
      Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U) M N
        (TensorProduct.tmul Γ(X, U) m e)) := by
  let PM := (Scheme.Modules.pullback U.ι).obj M; let PN := (Scheme.Modules.pullback U.ι).obj N
  let PMN := (Scheme.Modules.pullback U.ι).obj (M ⊗ N)
  have hle : (⊤ : U.toScheme.Opens) ≤ U.ι ⁻¹ᵁ U := by simp
  let eTop : Γ(PN, ⊤) := U.ι.pullbackSectionsLE N U ⊤ hle e
  have hbijTop := bijective_sectionsFunctor_μ_top_of_nonvanishing PM PN eTop <| by
    rw [Scheme.Modules.nonvanishingLocus_pullbackSectionsLE, he]; ext; simp
  let δMor : PMN ⟶ PM ⊗ PN := Functor.OplaxMonoidal.δ (Scheme.Modules.pullback U.ι) M N
  have hbM := Scheme.Modules.bijective_pullbackSectionsLE_ι M U ⊤ rfl
  have hbMN := Scheme.Modules.bijective_pullbackSectionsLE_ι (M ⊗ N) U ⊤ rfl
  have hδ : Function.Bijective
      ((Scheme.Modules.sectionsFunctor (⊤ : U.toScheme.Opens)).map δMor) :=
    (ConcreteCategory.isIso_iff_bijective _).mp inferInstance
  let f : Γ(M, U) → Γ(M ⊗ N, U) := fun m ↦
    Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U) M N (TensorProduct.tmul Γ(X, U) m e)
  have hg : (((Scheme.Modules.sectionsFunctor (⊤ : U.toScheme.Opens)).map δMor) ∘
        U.ι.pullbackSectionsLE (M ⊗ N) U ⊤ hle) ∘ f =
      (fun m ↦ Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor (⊤ : U.toScheme.Opens))
        PM PN (TensorProduct.tmul Γ(U.toScheme, ⊤) m eTop)) ∘
        U.ι.pullbackSectionsLE M U ⊤ hle := by
    funext m
    have hnat := ConcreteCategory.congr_hom (δMor.val.naturality (homOfLE hle).op)
      (U.ι.pullbackSections (M ⊗ N) U (f m))
    change δMor.val.app (op ⊤) (U.ι.pullbackSectionsLE (M ⊗ N) U ⊤ hle (f m)) = _
    rw [Scheme.Hom.pullbackSectionsLE_apply]; refine hnat.trans ?_
    change ((PM ⊗ PN).presheaf.map (homOfLE hle).op)
      (δMor.app (U.ι ⁻¹ᵁ U) (U.ι.pullbackSections (M ⊗ N) U (f m))) = _
    rw [U.ι.δ_app_pullbackSections_μ M U N m e,
      Scheme.Modules.presheaf_map_sectionsFunctor_μ_tmul PM PN (homOfLE hle),
      ← Scheme.Hom.pullbackSectionsLE_apply U.ι M U ⊤ hle m,
      ← Scheme.Hom.pullbackSectionsLE_apply U.ι N U ⊤ hle e]; rfl
  exact (Function.Bijective.of_comp_iff' (hδ.comp hbMN) f).mp (hg.symm ▸ hbijTop.comp hbM)

private lemma laxBraided_tensorμ_mul (U : X.Opens)
    {M₁ N₁ M₂ N₂ W₁ W₂ : X.Modules} (mU : M₁ ⊗ M₂ ⟶ W₁) (mV : N₁ ⊗ N₂ ⟶ W₂)
    (u₁ : Γ(M₁, U)) (v₁ : Γ(N₁, U)) (u₂ : Γ(M₂, U)) (v₂ : Γ(N₂, U)) :
    (Scheme.Modules.sectionsFunctor U).map (tensorμ M₁ N₁ M₂ N₂ ≫ (mU ⊗ₘ mV))
      (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U) (M₁ ⊗ N₁) (M₂ ⊗ N₂)
        (TensorProduct.tmul Γ(X, U)
          (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U) M₁ N₁
            (TensorProduct.tmul Γ(X, U) u₁ v₁))
          (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U) M₂ N₂
            (TensorProduct.tmul Γ(X, U) u₂ v₂)))) =
    Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U) W₁ W₂
      (TensorProduct.tmul Γ(X, U)
        ((Scheme.Modules.sectionsFunctor U).map mU
          (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U) M₁ M₂
            (TensorProduct.tmul Γ(X, U) u₁ u₂)))
        ((Scheme.Modules.sectionsFunctor U).map mV
          (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U) N₁ N₂
            (TensorProduct.tmul Γ(X, U) v₁ v₂)))) := by
  let F := Scheme.Modules.sectionsFunctor U
  change F.map (tensorμ M₁ N₁ M₂ N₂ ≫ (mU ⊗ₘ mV)) _ = _
  have h1 := ConcreteCategory.congr_hom (tensorμ_comp_μ_tensorHom_μ_comp_μ F M₁ N₁ M₂ N₂)
    (TensorProduct.tmul Γ(X, U)
      (TensorProduct.tmul Γ(X, U) (u₁ : F.obj M₁) (v₁ : F.obj N₁) :
        (F.obj M₁ ⊗ F.obj N₁ : ModuleCat.{u} Γ(X, U)))
      (TensorProduct.tmul Γ(X, U) (u₂ : F.obj M₂) (v₂ : F.obj N₂) :
        (F.obj M₂ ⊗ F.obj N₂ : ModuleCat.{u} Γ(X, U))))
  have hnat := ConcreteCategory.congr_hom (Functor.LaxMonoidal.μ_natural F mU mV)
    (TensorProduct.tmul Γ(X, U)
      (Functor.LaxMonoidal.μ F M₁ M₂ (TensorProduct.tmul Γ(X, U) u₁ u₂))
      (Functor.LaxMonoidal.μ F N₁ N₂ (TensorProduct.tmul Γ(X, U) v₁ v₂)))
  let x : ((F.obj M₁ ⊗ F.obj N₁) ⊗ (F.obj M₂ ⊗ F.obj N₂) : ModuleCat.{u} Γ(X, U)) :=
    TensorProduct.tmul Γ(X, U)
      (TensorProduct.tmul Γ(X, U) (u₁ : F.obj M₁) (v₁ : F.obj N₁) :
        (F.obj M₁ ⊗ F.obj N₁ : ModuleCat.{u} Γ(X, U)))
      (TensorProduct.tmul Γ(X, U) (u₂ : F.obj M₂) (v₂ : F.obj N₂) :
        (F.obj M₂ ⊗ F.obj N₂ : ModuleCat.{u} Γ(X, U)))
  have hL : F.map (tensorμ M₁ N₁ M₂ N₂)
      (Functor.LaxMonoidal.μ F (M₁ ⊗ N₁) (M₂ ⊗ N₂)
        (TensorProduct.tmul Γ(X, U)
          (Functor.LaxMonoidal.μ F M₁ N₁ (TensorProduct.tmul Γ(X, U) u₁ v₁))
          (Functor.LaxMonoidal.μ F M₂ N₂ (TensorProduct.tmul Γ(X, U) u₂ v₂)))) =
      ((Functor.LaxMonoidal.μ F M₁ N₁ ⊗ₘ Functor.LaxMonoidal.μ F M₂ N₂) ≫
        Functor.LaxMonoidal.μ F (M₁ ⊗ N₁) (M₂ ⊗ N₂) ≫ F.map (tensorμ M₁ N₁ M₂ N₂)) x := by
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
      ModuleCat.MonoidalCategory.tensorHom_tmul]
  have hR : (tensorμ (F.obj M₁) (F.obj N₁) (F.obj M₂) (F.obj N₂) ≫
      (Functor.LaxMonoidal.μ F M₁ M₂ ⊗ₘ Functor.LaxMonoidal.μ F N₁ N₂) ≫
      Functor.LaxMonoidal.μ F (M₁ ⊗ M₂) (N₁ ⊗ N₂)) x =
      Functor.LaxMonoidal.μ F (M₁ ⊗ M₂) (N₁ ⊗ N₂)
        (TensorProduct.tmul Γ(X, U)
          (Functor.LaxMonoidal.μ F M₁ M₂ (TensorProduct.tmul Γ(X, U) u₁ u₂))
          (Functor.LaxMonoidal.μ F N₁ N₂ (TensorProduct.tmul Γ(X, U) v₁ v₂))) := by
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
    exact congrArg (Functor.LaxMonoidal.μ F (M₁ ⊗ M₂) (N₁ ⊗ N₂))
      (ModuleCat.MonoidalCategory.tensorHom_tmul _ _ _ _)
  rw [F.map_comp, ConcreteCategory.comp_apply, hL, ← h1, hR]
  exact hnat.symm.trans (by
    rw [ConcreteCategory.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul])

private lemma hadamard_gOne (A B : GradedQuasicoherentAlgebra X) (U : X.Opens) :
    GradedMonoid.GOne.one (A := fun n ↦ Γ((hadamard A B).obj.X n, U)) =
      (eqToHom (hadamard_obj_X A B 0).symm).app U
        (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U) (A.obj.X 0) (B.obj.X 0)
          (TensorProduct.tmul Γ(X, U)
            (GradedMonoid.GOne.one (A := fun n ↦ Γ(A.obj.X n, U)))
            (GradedMonoid.GOne.one (A := fun n ↦ Γ(B.obj.X n, U))))) := by
  let F := Scheme.Modules.sectionsFunctor U
  let e1 : F.obj (𝟙_ X.Modules) :=
    Functor.LaxMonoidal.ε F ((1 : Γ(X, U)) : 𝟙_ (ModuleCat.{u} (X.presheaf.obj (op U))))
  have hinv : Functor.LaxMonoidal.ε F ≫ F.map (λ_ (𝟙_ X.Modules)).inv =
      (λ_ (𝟙_ (ModuleCat.{u} (X.presheaf.obj (op U))))).inv ≫
        (Functor.LaxMonoidal.ε F ⊗ₘ Functor.LaxMonoidal.ε F) ≫
        Functor.LaxMonoidal.μ F (𝟙_ X.Modules) (𝟙_ X.Modules) := by
    rw [← cancel_mono (F.map (λ_ (𝟙_ X.Modules)).hom), Category.assoc, ← F.map_comp,
      Iso.inv_hom_id, F.map_id, Category.comp_id, tensorHom_def']
    simp only [Category.assoc]
    rw [← leftUnitor_inv_naturality_assoc (Functor.LaxMonoidal.ε F),
      ← Functor.LaxMonoidal.left_unitality F (𝟙_ X.Modules), Iso.inv_hom_id, Category.comp_id]
  let oneA : 𝟙_ X.Modules ⟶ A.obj.X 0 := A.obj.toMon.one
  let oneB : 𝟙_ X.Modules ⟶ B.obj.X 0 := B.obj.toMon.one
  have hmor : Functor.LaxMonoidal.ε F ≫ F.map ((λ_ (𝟙_ X.Modules)).inv ≫ (oneA ⊗ₘ oneB)) =
      (λ_ (𝟙_ (ModuleCat.{u} (X.presheaf.obj (op U))))).inv ≫
        ((Functor.LaxMonoidal.ε F ≫ F.map oneA) ⊗ₘ (Functor.LaxMonoidal.ε F ≫ F.map oneB)) ≫
        Functor.LaxMonoidal.μ F (A.obj.X 0) (B.obj.X 0) := by
    rw [F.map_comp, ← Category.assoc, hinv, Category.assoc, Category.assoc,
      ← Functor.LaxMonoidal.μ_natural, tensorHom_comp_tensorHom_assoc]
  have happ := ConcreteCategory.congr_hom hmor
    ((1 : Γ(X, U)) : 𝟙_ (ModuleCat.{u} (X.presheaf.obj (op U))))
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    show (λ_ (𝟙_ (ModuleCat.{u} (X.presheaf.obj (op U))))).inv
        ((1 : Γ(X, U)) : 𝟙_ (ModuleCat.{u} (X.presheaf.obj (op U)))) =
      TensorProduct.tmul Γ(X, U) ((1 : Γ(X, U)) : 𝟙_ (ModuleCat.{u} (X.presheaf.obj (op U))))
        ((1 : Γ(X, U)) : 𝟙_ (ModuleCat.{u} (X.presheaf.obj (op U)))) from rfl,
    ModuleCat.MonoidalCategory.tensorHom_tmul, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply] at happ
  have hone : F.map (hadamard A B).obj.toMon.one e1 =
      F.map (eqToHom (hadamard_obj_X A B 0).symm)
        (F.map ((λ_ (𝟙_ X.Modules)).inv ≫ (oneA ⊗ₘ oneB)) e1) :=
    (ConcreteCategory.congr_hom ((congrArg F.map (one_hadamard A B)).trans
      (F.map_comp ((λ_ (𝟙_ X.Modules)).inv ≫ (oneA ⊗ₘ oneB))
        (eqToHom (hadamard_obj_X A B 0).symm))) e1).trans
      (ConcreteCategory.comp_apply _ _ _)
  refine (CommMon.sections_gOne_def (hadamard A B).obj U).trans (hone.trans ?_)
  exact congrArg (F.map (eqToHom (hadamard_obj_X A B 0).symm)) (happ.trans
    (congrArg (Functor.LaxMonoidal.μ F (A.obj.X 0) (B.obj.X 0))
      (congrArg₂ (TensorProduct.tmul Γ(X, U))
        (CommMon.sections_gOne_def A.obj U).symm (CommMon.sections_gOne_def B.obj U).symm)))

private lemma twist_gOne (A : GradedQuasicoherentAlgebra X) (L : InvertibleSheaf X) (U : X.Opens) :
    GradedMonoid.GOne.one (A := fun n ↦ Γ((A.twist L).obj.X n, U)) =
      (eqToHom (twist_obj_X A L 0).symm).app U
        (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U)
          (A.obj.X 0) (L.gradedSymmetricAlgebra.obj.X 0)
          (TensorProduct.tmul Γ(X, U)
            (GradedMonoid.GOne.one (A := fun n ↦ Γ(A.obj.X n, U)))
            (GradedMonoid.GOne.one (A := fun n ↦ Γ(L.gradedSymmetricAlgebra.obj.X n, U))))) := by
  have h : ∀ (T : GradedQuasicoherentAlgebra X) (_ : T = hadamard A L.gradedSymmetricAlgebra)
      (h0 : T.obj.X 0 = A.obj.X 0 ⊗ L.gradedSymmetricAlgebra.obj.X 0),
      GradedMonoid.GOne.one (A := fun n ↦ Γ(T.obj.X n, U)) =
        (eqToHom h0.symm).app U
          (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U)
            (A.obj.X 0) (L.gradedSymmetricAlgebra.obj.X 0)
            (TensorProduct.tmul Γ(X, U)
              (GradedMonoid.GOne.one (A := fun n ↦ Γ(A.obj.X n, U)))
              (GradedMonoid.GOne.one
                (A := fun n ↦ Γ(L.gradedSymmetricAlgebra.obj.X n, U))))) := by
    rintro _ rfl h0
    exact hadamard_gOne A L.gradedSymmetricAlgebra U
  exact h (A.twist L) (twist_def A L) (twist_obj_X A L 0)

private lemma hadamard_gMul (A B : GradedQuasicoherentAlgebra X) (U : X.Opens) {i j : ℕ}
    (ai : Γ(A.obj.X i, U)) (bi : Γ(B.obj.X i, U))
    (aj : Γ(A.obj.X j, U)) (bj : Γ(B.obj.X j, U)) :
    GradedMonoid.GMul.mul (A := fun n ↦ Γ((hadamard A B).obj.X n, U))
        ((eqToHom (hadamard_obj_X A B i).symm).app U
          (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U) (A.obj.X i) (B.obj.X i)
            (TensorProduct.tmul Γ(X, U) ai bi)))
        ((eqToHom (hadamard_obj_X A B j).symm).app U
          (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U) (A.obj.X j) (B.obj.X j)
            (TensorProduct.tmul Γ(X, U) aj bj))) =
      (eqToHom (hadamard_obj_X A B (i + j)).symm).app U
        (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U)
          (A.obj.X (i + j)) (B.obj.X (i + j))
          (TensorProduct.tmul Γ(X, U)
            (GradedMonoid.GMul.mul (A := fun n ↦ Γ(A.obj.X n, U)) ai aj)
            (GradedMonoid.GMul.mul (A := fun n ↦ Γ(B.obj.X n, U)) bi bj))) := by
  let F := Scheme.Modules.sectionsFunctor U
  have hEq : ∀ {P₁ Q₁ P₂ Q₂ : X.Modules} (h₁ : P₁ = Q₁) (h₂ : P₂ = Q₂)
      (x : F.obj Q₁) (y : F.obj Q₂),
      F.map (eqToHom (congrArg₂ (· ⊗ ·) h₁ h₂))
        (Functor.LaxMonoidal.μ F P₁ P₂
          (TensorProduct.tmul Γ(X, U) (F.map (eqToHom h₁.symm) x) (F.map (eqToHom h₂.symm) y))) =
      Functor.LaxMonoidal.μ F Q₁ Q₂ (TensorProduct.tmul Γ(X, U) x y) := by
    rintro _ _ _ _ rfl rfl _ _
    simp only [eqToHom_refl]
    rfl
  let mulA : A.obj.X i ⊗ A.obj.X j ⟶ A.obj.X (i + j) := A.obj.toMon.mul i j
  let mulB : B.obj.X i ⊗ B.obj.X j ⟶ B.obj.X (i + j) := B.obj.toMon.mul i j
  let mid : (A.obj.X i ⊗ B.obj.X i) ⊗ (A.obj.X j ⊗ B.obj.X j) ⟶
      A.obj.X (i + j) ⊗ B.obj.X (i + j) :=
    tensorμ (A.obj.X i) (B.obj.X i) (A.obj.X j) (B.obj.X j) ≫ (mulA ⊗ₘ mulB)
  let tI : F.obj (A.obj.X i ⊗ B.obj.X i) :=
    Functor.LaxMonoidal.μ F (A.obj.X i) (B.obj.X i) (TensorProduct.tmul Γ(X, U) ai bi)
  let tJ : F.obj (A.obj.X j ⊗ B.obj.X j) :=
    Functor.LaxMonoidal.μ F (A.obj.X j) (B.obj.X j) (TensorProduct.tmul Γ(X, U) aj bj)
  let arg : F.obj ((hadamard A B).obj.X i ⊗ (hadamard A B).obj.X j) :=
    Functor.LaxMonoidal.μ F ((hadamard A B).obj.X i) ((hadamard A B).obj.X j)
      (TensorProduct.tmul Γ(X, U)
        (F.map (eqToHom (hadamard_obj_X A B i).symm) tI)
        (F.map (eqToHom (hadamard_obj_X A B j).symm) tJ))
  let eIJ := eqToHom (congrArg₂ (· ⊗ ·) (hadamard_obj_X A B i) (hadamard_obj_X A B j))
  let eSum := eqToHom (hadamard_obj_X A B (i + j)).symm
  have h1 : F.map eIJ arg =
      Functor.LaxMonoidal.μ F (A.obj.X i ⊗ B.obj.X i) (A.obj.X j ⊗ B.obj.X j)
        (TensorProduct.tmul Γ(X, U) tI tJ) :=
    hEq (hadamard_obj_X A B i) (hadamard_obj_X A B j) tI tJ
  let mulAB : (hadamard A B).obj.X i ⊗ (hadamard A B).obj.X j ⟶ (hadamard A B).obj.X (i + j) :=
    (hadamard A B).obj.toMon.mul i j
  have hF : F.map mulAB = F.map eIJ ≫ F.map mid ≫ F.map eSum :=
    (congrArg F.map (mul_hadamard A B i j)).trans <|
      (F.map_comp eIJ (mid ≫ eSum)).trans (congrArg (F.map eIJ ≫ ·) (F.map_comp mid eSum))
  have hmul : F.map mulAB arg = F.map eSum (F.map mid (F.map eIJ arg)) := by
    rw [hF, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
  have h2 := laxBraided_tensorμ_mul U mulA mulB ai bi aj bj
  have hstep1 : F.map mid (F.map eIJ arg) =
      Functor.LaxMonoidal.μ F (A.obj.X (i + j)) (B.obj.X (i + j))
        (TensorProduct.tmul Γ(X, U)
          (F.map mulA (Functor.LaxMonoidal.μ F (A.obj.X i) (A.obj.X j)
            (TensorProduct.tmul Γ(X, U) ai aj)))
          (F.map mulB (Functor.LaxMonoidal.μ F (B.obj.X i) (B.obj.X j)
            (TensorProduct.tmul Γ(X, U) bi bj)))) := by
    rw [h1]
    convert h2 using 0
  have hstep2 : TensorProduct.tmul Γ(X, U)
      (F.map mulA (Functor.LaxMonoidal.μ F (A.obj.X i) (A.obj.X j)
        (TensorProduct.tmul Γ(X, U) ai aj)))
      (F.map mulB (Functor.LaxMonoidal.μ F (B.obj.X i) (B.obj.X j)
        (TensorProduct.tmul Γ(X, U) bi bj))) =
      TensorProduct.tmul Γ(X, U)
        (GradedMonoid.GMul.mul (A := fun n ↦ Γ(A.obj.X n, U)) ai aj)
        (GradedMonoid.GMul.mul (A := fun n ↦ Γ(B.obj.X n, U)) bi bj) :=
    congrArg₂ (TensorProduct.tmul Γ(X, U))
      (A.obj.sections_gMul_def U ai aj).symm (B.obj.sections_gMul_def U bi bj).symm
  exact ((hadamard A B).obj.sections_gMul_def U _ _).trans
    (hmul.trans (congrArg (F.map eSum)
      (hstep1.trans
        (congrArg (Functor.LaxMonoidal.μ F (A.obj.X (i + j)) (B.obj.X (i + j))) hstep2))))

private lemma twist_gMul (A : GradedQuasicoherentAlgebra X) (L : InvertibleSheaf X) (U : X.Opens)
    {i j : ℕ} (ai : Γ(A.obj.X i, U)) (bi : Γ(L.gradedSymmetricAlgebra.obj.X i, U))
    (aj : Γ(A.obj.X j, U)) (bj : Γ(L.gradedSymmetricAlgebra.obj.X j, U)) :
    GradedMonoid.GMul.mul (A := fun n ↦ Γ((A.twist L).obj.X n, U))
        ((eqToHom (twist_obj_X A L i).symm).app U
          (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U)
            (A.obj.X i) (L.gradedSymmetricAlgebra.obj.X i) (TensorProduct.tmul Γ(X, U) ai bi)))
        ((eqToHom (twist_obj_X A L j).symm).app U
          (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U)
            (A.obj.X j) (L.gradedSymmetricAlgebra.obj.X j) (TensorProduct.tmul Γ(X, U) aj bj))) =
      (eqToHom (twist_obj_X A L (i + j)).symm).app U
        (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U)
          (A.obj.X (i + j)) (L.gradedSymmetricAlgebra.obj.X (i + j))
          (TensorProduct.tmul Γ(X, U)
            (GradedMonoid.GMul.mul (A := fun n ↦ Γ(A.obj.X n, U)) ai aj)
            (GradedMonoid.GMul.mul
              (A := fun n ↦ Γ(L.gradedSymmetricAlgebra.obj.X n, U)) bi bj))) := by
  have h : ∀ (T : GradedQuasicoherentAlgebra X) (_ : T = hadamard A L.gradedSymmetricAlgebra)
      (hi : T.obj.X i = A.obj.X i ⊗ L.gradedSymmetricAlgebra.obj.X i)
      (hj : T.obj.X j = A.obj.X j ⊗ L.gradedSymmetricAlgebra.obj.X j)
      (hij : T.obj.X (i + j) = A.obj.X (i + j) ⊗ L.gradedSymmetricAlgebra.obj.X (i + j)),
      GradedMonoid.GMul.mul (A := fun n ↦ Γ(T.obj.X n, U))
          ((eqToHom hi.symm).app U
            (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U)
              (A.obj.X i) (L.gradedSymmetricAlgebra.obj.X i) (TensorProduct.tmul Γ(X, U) ai bi)))
          ((eqToHom hj.symm).app U
            (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U)
              (A.obj.X j) (L.gradedSymmetricAlgebra.obj.X j) (TensorProduct.tmul Γ(X, U) aj bj))) =
        (eqToHom hij.symm).app U
          (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U)
            (A.obj.X (i + j)) (L.gradedSymmetricAlgebra.obj.X (i + j))
            (TensorProduct.tmul Γ(X, U)
              (GradedMonoid.GMul.mul (A := fun n ↦ Γ(A.obj.X n, U)) ai aj)
              (GradedMonoid.GMul.mul
                (A := fun n ↦ Γ(L.gradedSymmetricAlgebra.obj.X n, U)) bi bj))) := by
    rintro _ rfl hi hj hij
    exact hadamard_gMul A L.gradedSymmetricAlgebra U ai bi aj bj
  exact h (A.twist L) (twist_def A L) (twist_obj_X A L i) (twist_obj_X A L j)
    (twist_obj_X A L (i + j))

/-- The degree-$n$ homogeneous section $e^n \in \Gamma(U, \mathrm{Sym}^n(\mathcal{L}))$
obtained as the $n$-th power of `L.toDegreeOneSection U e` in `L.gradedSectionRing U`. -/
def powDegreeOneSection (L : InvertibleSheaf X) (U : X.Opens) (e : Γ(L.obj, U)) (n : ℕ) :
    Γ(L.gradedSymmetricAlgebra.obj.X n, U) :=
  ((L.toDegreeOneSection U e) ^ n) n

/-- Definitional expansion of `GradedQuasicoherentAlgebra.powDegreeOneSection`. -/
lemma powDegreeOneSection_def (L : InvertibleSheaf X) (U : X.Opens) (e : Γ(L.obj, U)) (n : ℕ) :
    powDegreeOneSection L U e n = ((L.toDegreeOneSection U e) ^ n) n := by rfl

/-- Embedding `powDegreeOneSection L U e n` into `L.gradedSectionRing U` recovers
`(L.toDegreeOneSection U e) ^ n`. -/
@[simp, grind =]
lemma of_powDegreeOneSection (L : InvertibleSheaf X) (U : X.Opens) (e : Γ(L.obj, U)) (n : ℕ) :
    DirectSum.of (fun m ↦ Γ(L.gradedSymmetricAlgebra.obj.X m, U)) n
        (powDegreeOneSection L U e n) = (L.toDegreeOneSection U e) ^ n := by
  obtain ⟨en, hen, -⟩ := L.exists_pow_toDegreeOneSection U e n
  rw [show powDegreeOneSection L U e n = en by
    rw [powDegreeOneSection_def, hen,
      DirectSum.of_eq_same (β := fun m ↦ Γ(L.gradedSymmetricAlgebra.obj.X m, U))], hen]

/-- Nonvanishing locus of `powDegreeOneSection L U e n`: `U` in degree `0` and
`L.obj.nonvanishingLocus e` in positive degree. -/
lemma nonvanishingLocus_powDegreeOneSection (L : InvertibleSheaf X) (U : X.Opens)
    (e : Γ(L.obj, U)) (n : ℕ) :
    (L.gradedSymmetricAlgebra.obj.X n).nonvanishingLocus (powDegreeOneSection L U e n) =
      if n = 0 then U else L.obj.nonvanishingLocus e := by
  obtain ⟨en, hen, hnv⟩ := L.exists_pow_toDegreeOneSection U e n
  rwa [DirectSum.of_injective (β := fun m ↦ Γ(L.gradedSymmetricAlgebra.obj.X m, U)) (i := n)
    ((of_powDegreeOneSection L U e n).trans hen)]

/-- The zeroth symmetric power of a section `e ∈ Γ(L.obj, U)` is the degree-`0` unit section. -/
@[simp, grind =]
lemma powDegreeOneSection_zero (L : InvertibleSheaf X) (U : X.Opens) (e : Γ(L.obj, U)) :
    powDegreeOneSection L U e 0 =
      GradedMonoid.GOne.one (A := fun m ↦ Γ(L.gradedSymmetricAlgebra.obj.X m, U)) :=
  DirectSum.of_injective (β := fun m ↦ Γ(L.gradedSymmetricAlgebra.obj.X m, U)) (i := 0) <| by
    rw [of_powDegreeOneSection, pow_zero, DirectSum.one_def]

/-- Graded multiplication of symmetric powers `e^i` and `e^j` equals `e^(i + j)`. -/
lemma powDegreeOneSection_mul (L : InvertibleSheaf X) (U : X.Opens) (e : Γ(L.obj, U)) (i j : ℕ) :
    GradedMonoid.GMul.mul (A := fun m ↦ Γ(L.gradedSymmetricAlgebra.obj.X m, U))
        (powDegreeOneSection L U e i) (powDegreeOneSection L U e j) =
      powDegreeOneSection L U e (i + j) :=
  DirectSum.of_injective (β := fun m ↦ Γ(L.gradedSymmetricAlgebra.obj.X m, U)) (i := i + j) <| by
    rw [← DirectSum.of_mul_of, of_powDegreeOneSection, of_powDegreeOneSection,
      of_powDegreeOneSection, pow_add]

/-- Open restriction of `powDegreeOneSection L U e n` equals `powDegreeOneSection` of the
restricted section. -/
lemma powDegreeOneSection_restrict (L : InvertibleSheaf X) {U V : X.Opens} (k : V ⟶ U)
    (e : Γ(L.obj, U)) (n : ℕ) :
    (L.gradedSymmetricAlgebra.obj.X n).presheaf.map k.op (powDegreeOneSection L U e n) =
      powDegreeOneSection L V (L.obj.presheaf.map k.op e) n :=
  DirectSum.of_injective (β := fun m ↦ Γ(L.gradedSymmetricAlgebra.obj.X m, V)) (i := n) <| by
    rw [← CommMon.restrictGradedSections_of L.gradedSymmetricAlgebra.obj k n,
      of_powDegreeOneSection, map_pow, L.restrictGradedSections_toDegreeOneSection,
      of_powDegreeOneSection]

private lemma powDegreeOneSection_smul (L : InvertibleSheaf X) (U : X.Opens) (r : Γ(X, U))
    (e : Γ(L.obj, U)) (n : ℕ) :
    powDegreeOneSection L U (r • e) n = r ^ n • powDegreeOneSection L U e n :=
  DirectSum.of_injective (β := fun m ↦ Γ(L.gradedSymmetricAlgebra.obj.X m, U)) (i := n) <| by
    have hsmul : L.toDegreeOneSection U (r • e) = r • L.toDegreeOneSection U e := by
      rw [L.toDegreeOneSection_apply, L.toDegreeOneSection_apply,
        Scheme.Modules.Hom.app_smul, DirectSum.of_smul]
    rw [of_powDegreeOneSection, hsmul, Algebra.smul_def, mul_pow, ← map_pow, ← Algebra.smul_def,
      ← of_powDegreeOneSection, DirectSum.of_smul]

/-- Degree-$n$ `Γ(X, U)`-linear map `Γ(A.obj.X n, U) →ₗ[Γ(X, U)] Γ((A.twist L).obj.X n, U)`
sending `a` to the pure-tensor section `a ⊗ e^n`. -/
def twistSectionsComponentLinearMap (A : GradedQuasicoherentAlgebra X) (L : InvertibleSheaf X)
    (U : X.Opens) (e : Γ(L.obj, U)) (n : ℕ) :
    Γ(A.obj.X n, U) →ₗ[Γ(X, U)] Γ((A.twist L).obj.X n, U) :=
  let F := Scheme.Modules.sectionsFunctor U
  (((F.map (eqToHom (twist_obj_X A L n).symm)).hom).comp
    ((Functor.LaxMonoidal.μ F (A.obj.X n) (L.gradedSymmetricAlgebra.obj.X n)).hom)).comp
    (TensorProduct.mk Γ(X, U) (F.obj (A.obj.X n)) (F.obj (L.gradedSymmetricAlgebra.obj.X n)) |>.flip
      (powDegreeOneSection L U e n))

/-- Evaluation of `twistSectionsComponentLinearMap`. -/
lemma twistSectionsComponentLinearMap_apply (A : GradedQuasicoherentAlgebra X)
    (L : InvertibleSheaf X) (U : X.Opens) (e : Γ(L.obj, U)) (n : ℕ) (a : Γ(A.obj.X n, U)) :
    twistSectionsComponentLinearMap A L U e n a =
      (eqToHom (twist_obj_X A L n).symm).app U
        (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U)
          (A.obj.X n) (L.gradedSymmetricAlgebra.obj.X n)
          (TensorProduct.tmul Γ(X, U) a (powDegreeOneSection L U e n))) := by rfl

private lemma bijective_twistSectionsComponentLinearMap (A : GradedQuasicoherentAlgebra X)
    (L : InvertibleSheaf X) {U : X.Opens} (e : Γ(L.obj, U))
    (he : L.obj.nonvanishingLocus e = U) (n : ℕ) :
    Function.Bijective (twistSectionsComponentLinearMap A L U e n) :=
  ((ConcreteCategory.isIso_iff_bijective ((eqToHom (twist_obj_X A L n).symm).app U)).mp
    inferInstance).comp <|
    bijective_sectionsFunctor_μ_of_nonvanishingLocus_eq
      (A.obj.X n) (L.gradedSymmetricAlgebra.obj.X n) (powDegreeOneSection L U e n)
      (by rw [nonvanishingLocus_powDegreeOneSection]; split_ifs <;> simp [he])

/-- The graded `Γ(X, U)`-algebra homomorphism `⨁ n, Γ(A_n, U) →ₐ[Γ(X, U)] ⨁ n, Γ((A_{(L)})_n, U)`
associated to a section `e ∈ Γ(L.obj, U)`, sending homogeneous `a ∈ Γ(A_n, U)` to `a ⊗ e^n`. -/
def twistSectionsAlgHom (A : GradedQuasicoherentAlgebra X) (L : InvertibleSheaf X)
    (U : X.Opens) (e : Γ(L.obj, U)) :
    (⨁ n, Γ(A.obj.X n, U)) →ₐ[Γ(X, U)] (⨁ n, Γ((A.twist L).obj.X n, U)) :=
  DirectSum.toAlgebra Γ(X, U) (fun m ↦ Γ(A.obj.X m, U))
    (fun n ↦ (DirectSum.lof Γ(X, U) ℕ (fun m ↦ Γ((A.twist L).obj.X m, U)) n).comp
      (twistSectionsComponentLinearMap A L U e n))
    (by
      change DirectSum.of (fun m ↦ Γ((A.twist L).obj.X m, U)) 0
        (twistSectionsComponentLinearMap A L U e 0 _) = 1
      rw [twistSectionsComponentLinearMap_apply, powDegreeOneSection_zero]
      exact (congrArg (DirectSum.of _ 0)
        (twist_gOne A L U).symm).trans (DirectSum.of_zero_one _))
    (fun {i j} ai aj ↦ by
      change DirectSum.of (fun m ↦ Γ((A.twist L).obj.X m, U)) (i + j) _ =
        DirectSum.of (fun m ↦ Γ((A.twist L).obj.X m, U)) i _ *
          DirectSum.of (fun m ↦ Γ((A.twist L).obj.X m, U)) j _
      rw [DirectSum.of_mul_of, twistSectionsComponentLinearMap_apply,
        twistSectionsComponentLinearMap_apply, twistSectionsComponentLinearMap_apply]
      exact congrArg (DirectSum.of _ (i + j)) <|
        (congrArg ((eqToHom (twist_obj_X A L (i + j)).symm).app U) <|
          congrArg (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U) _ _) <|
            congrArg (TensorProduct.tmul Γ(X, U) _) (powDegreeOneSection_mul L U e i j).symm).trans
          (twist_gMul A L U ai (powDegreeOneSection L U e i)
            aj (powDegreeOneSection L U e j)).symm)

/-- Definitional characterization of `twistSectionsAlgHom` on degree-$n$ summands. -/
@[simp, grind =]
lemma twistSectionsAlgHom_of (A : GradedQuasicoherentAlgebra X) (L : InvertibleSheaf X)
    (U : X.Opens) (e : Γ(L.obj, U)) (n : ℕ) (a : Γ(A.obj.X n, U)) :
    twistSectionsAlgHom A L U e (DirectSum.of (fun m ↦ Γ(A.obj.X m, U)) n a) =
      DirectSum.of (fun m ↦ Γ((A.twist L).obj.X m, U)) n
        (twistSectionsComponentLinearMap A L U e n a) :=
  (DirectSum.toAlgebra_apply _ _ _ _ _ _).trans (DirectSum.toSemiring_of _ _ _ _ _)

/-- Componentwise evaluation of `twistSectionsAlgHom`. -/
@[simp, grind =]
lemma twistSectionsAlgHom_apply (A : GradedQuasicoherentAlgebra X) (L : InvertibleSheaf X)
    (U : X.Opens) (e : Γ(L.obj, U)) (x : ⨁ n, Γ(A.obj.X n, U)) (n : ℕ) :
    twistSectionsAlgHom A L U e x n = twistSectionsComponentLinearMap A L U e n (x n) :=
  congrArg (· n) <| DFunLike.congr_fun (DirectSum.addHom_ext
    (f := (twistSectionsAlgHom A L U e).toAddMonoidHom)
    (g := DirectSum.map fun m ↦ (twistSectionsComponentLinearMap A L U e m).toAddMonoidHom)
    fun m y ↦ (twistSectionsAlgHom_of A L U e m y).trans
      (DirectSum.map_of (fun m ↦ (twistSectionsComponentLinearMap A L U e m).toAddMonoidHom)
        m y).symm) x

/-- Over any open `U ⊆ X` on which `L` admits a nowhere-vanishing section `e`
(`L.obj.nonvanishingLocus e = U`), tensoring degree $n$ with $e^n$ defines a `Γ(X, U)`-algebra
isomorphism `⨁ n, Γ(A_n, U) ≃ₐ[Γ(X, U)] ⨁ n, Γ((A_{(L)})_n, U)`. -/
def twistSectionsAlgEquiv (A : GradedQuasicoherentAlgebra X) (L : InvertibleSheaf X)
    {U : X.Opens} (e : Γ(L.obj, U)) (he : L.obj.nonvanishingLocus e = U) :
    (⨁ n, Γ(A.obj.X n, U)) ≃ₐ[Γ(X, U)] (⨁ n, Γ((A.twist L).obj.X n, U)) :=
  AlgEquiv.ofBijective (twistSectionsAlgHom A L U e) <| by
    let eqv := DirectSum.congrLinearEquiv fun n ↦
      LinearEquiv.ofBijective (twistSectionsComponentLinearMap A L U e n)
        (bijective_twistSectionsComponentLinearMap A L e he n)
    have hfun : ⇑(twistSectionsAlgHom A L U e) = ⇑eqv := by
      funext x; apply DirectSum.ext; intro n
      rw [twistSectionsAlgHom_apply, congrFun (DirectSum.coe_congrLinearEquiv _) x,
        DirectSum.lmap_apply]; rfl
    exact hfun ▸ eqv.bijective

/-- Underlying `AlgHom` of `twistSectionsAlgEquiv`. -/
lemma twistSectionsAlgEquiv_def (A : GradedQuasicoherentAlgebra X) (L : InvertibleSheaf X)
    {U : X.Opens} (e : Γ(L.obj, U)) (he : L.obj.nonvanishingLocus e = U)
    (x : ⨁ n, Γ(A.obj.X n, U)) :
    twistSectionsAlgEquiv A L e he x = twistSectionsAlgHom A L U e x := by rfl

/-- Evaluation of `twistSectionsAlgEquiv` on a degree-$n$ summand. -/
@[simp, grind =]
lemma twistSectionsAlgEquiv_of (A : GradedQuasicoherentAlgebra X) (L : InvertibleSheaf X)
    {U : X.Opens} (e : Γ(L.obj, U)) (he : L.obj.nonvanishingLocus e = U)
    (n : ℕ) (a : Γ(A.obj.X n, U)) :
    twistSectionsAlgEquiv A L e he (DirectSum.of (fun m ↦ Γ(A.obj.X m, U)) n a) =
      DirectSum.of (fun m ↦ Γ((A.twist L).obj.X m, U)) n
        (twistSectionsComponentLinearMap A L U e n a) :=
  twistSectionsAlgHom_of A L U e n a

/-- `twistSectionsAlgEquiv` identifies the degree-$n$ homogeneous components in both directions. -/
@[simp, grind =]
lemma twistSectionsAlgEquiv_mem_grade_iff (A : GradedQuasicoherentAlgebra X) (L : InvertibleSheaf X)
    {U : X.Opens} (e : Γ(L.obj, U)) (he : L.obj.nonvanishingLocus e = U)
    (n : ℕ) (x : ⨁ m, Γ(A.obj.X m, U)) :
    twistSectionsAlgEquiv A L e he x ∈ (A.twist L).obj.gradedSectionsGrading U n ↔
      x ∈ A.obj.gradedSectionsGrading U n := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨b, hb⟩ := DirectSum.mem_summand.mp hx
    obtain ⟨a, rfl⟩ := (bijective_twistSectionsComponentLinearMap A L e he n).2 b
    exact ((twistSectionsAlgEquiv A L e he).injective
      ((twistSectionsAlgEquiv_of A L e he n a).trans hb)) ▸ A.obj.of_mem_gradedSectionsGrading n a
  · obtain ⟨a, rfl⟩ := DirectSum.mem_summand.mp hx
    rw [twistSectionsAlgEquiv_of]; exact (A.twist L).obj.of_mem_gradedSectionsGrading n _

/-- The graded ring homomorphism
`A.obj.gradedSectionsGrading U →+*ᵍ (A.twist L).obj.gradedSectionsGrading U`
associated to a section `e ∈ Γ(L.obj, U)`. -/
def twistSectionsGradedHom (A : GradedQuasicoherentAlgebra X) (L : InvertibleSheaf X)
    (U : X.Opens) (e : Γ(L.obj, U)) :
    A.obj.gradedSectionsGrading U →+*ᵍ (A.twist L).obj.gradedSectionsGrading U where
  toRingHom := (twistSectionsAlgHom A L U e).toRingHom
  map_mem {n x} hx := by
    obtain ⟨a, rfl⟩ := DirectSum.mem_summand.mp hx
    change twistSectionsAlgHom A L U e _ ∈ _
    rw [twistSectionsAlgHom_of]; exact (A.twist L).obj.of_mem_gradedSectionsGrading n _

/-- Definitional expansion of `twistSectionsGradedHom`. -/
lemma twistSectionsGradedHom_def (A : GradedQuasicoherentAlgebra X) (L : InvertibleSheaf X)
    (U : X.Opens) (e : Γ(L.obj, U)) :
    (twistSectionsGradedHom A L U e).toRingHom = (twistSectionsAlgHom A L U e).toRingHom := by rfl

/-- Underlying evaluation of `twistSectionsGradedHom` agrees with `twistSectionsAlgHom`. -/
@[simp, grind =]
lemma twistSectionsGradedHom_apply (A : GradedQuasicoherentAlgebra X) (L : InvertibleSheaf X)
    (U : X.Opens) (e : Γ(L.obj, U)) (x : ⨁ n, Γ(A.obj.X n, U)) :
    twistSectionsGradedHom A L U e x = twistSectionsAlgHom A L U e x := by rfl

/-- The inverse graded ring homomorphism
`(A.twist L).obj.gradedSectionsGrading U →+*ᵍ A.obj.gradedSectionsGrading U` when `e` vanishes
nowhere on `U`. -/
def twistSectionsGradedHomInv (A : GradedQuasicoherentAlgebra X) (L : InvertibleSheaf X)
    {U : X.Opens} (e : Γ(L.obj, U)) (he : L.obj.nonvanishingLocus e = U) :
    (A.twist L).obj.gradedSectionsGrading U →+*ᵍ A.obj.gradedSectionsGrading U where
  toRingHom := (twistSectionsAlgEquiv A L e he).symm.toRingHom
  map_mem {n y} hy := (twistSectionsAlgEquiv_mem_grade_iff A L e he n _).mp <| by
    convert hy using 1; exact (twistSectionsAlgEquiv A L e he).apply_symm_apply y

/-- Definitional expansion of `twistSectionsGradedHomInv`. -/
lemma twistSectionsGradedHomInv_def (A : GradedQuasicoherentAlgebra X) (L : InvertibleSheaf X)
    {U : X.Opens} (e : Γ(L.obj, U)) (he : L.obj.nonvanishingLocus e = U) :
    (twistSectionsGradedHomInv A L e he).toRingHom =
      (twistSectionsAlgEquiv A L e he).symm.toRingHom := by rfl

/-- Underlying evaluation of `twistSectionsGradedHomInv` agrees with
`(twistSectionsAlgEquiv A L e he).symm`. -/
@[simp, grind =]
lemma twistSectionsGradedHomInv_apply (A : GradedQuasicoherentAlgebra X) (L : InvertibleSheaf X)
    {U : X.Opens} (e : Γ(L.obj, U)) (he : L.obj.nonvanishingLocus e = U)
    (y : ⨁ n, Γ((A.twist L).obj.X n, U)) :
    twistSectionsGradedHomInv A L e he y = (twistSectionsAlgEquiv A L e he).symm y := by rfl

/-- Composing `twistSectionsGradedHom` with `twistSectionsGradedHomInv` is the identity. -/
@[simp, grind =]
lemma twistSectionsGradedHom_comp_inv (A : GradedQuasicoherentAlgebra X) (L : InvertibleSheaf X)
    {U : X.Opens} (e : Γ(L.obj, U)) (he : L.obj.nonvanishingLocus e = U) :
    (twistSectionsGradedHom A L U e).comp (twistSectionsGradedHomInv A L e he) =
      GradedRingHom.id _ :=
  GradedRingHom.ext fun y ↦ (twistSectionsAlgEquiv A L e he).apply_symm_apply y

/-- Composing `twistSectionsGradedHomInv` with `twistSectionsGradedHom` is the identity. -/
@[simp, grind =]
lemma twistSectionsGradedHomInv_comp (A : GradedQuasicoherentAlgebra X) (L : InvertibleSheaf X)
    {U : X.Opens} (e : Γ(L.obj, U)) (he : L.obj.nonvanishingLocus e = U) :
    (twistSectionsGradedHomInv A L e he).comp (twistSectionsGradedHom A L U e) =
      GradedRingHom.id _ :=
  GradedRingHom.ext fun x ↦ (twistSectionsAlgEquiv A L e he).symm_apply_apply x

/-- When `e` vanishes nowhere on `U`, `twistSectionsGradedHom A L U e` carries the irrelevant ideal
onto the irrelevant ideal. -/
lemma irrelevant_le_map_twistSectionsGradedHom (A : GradedQuasicoherentAlgebra X)
    (L : InvertibleSheaf X) {U : X.Opens} (e : Γ(L.obj, U))
    (he : L.obj.nonvanishingLocus e = U) :
    HomogeneousIdeal.irrelevant ((A.twist L).obj.gradedSectionsGrading U) ≤
      (HomogeneousIdeal.irrelevant (A.obj.gradedSectionsGrading U)).map
        (twistSectionsGradedHom A L U e) := by
  rw [HomogeneousIdeal.irrelevant_le]; intro n hn y hy
  rw [← (twistSectionsAlgEquiv A L e he).apply_symm_apply y]
  exact Ideal.mem_map_of_mem _
    (HomogeneousIdeal.mem_irrelevant_of_mem _ hn ((twistSectionsGradedHomInv A L e he).map_mem hy))

/-- `twistSectionsGradedHom` is natural with respect to open restrictions `V ⟶ U`. -/
lemma restrictGradedSections_comp_twistSectionsGradedHom (A : GradedQuasicoherentAlgebra X)
    (L : InvertibleSheaf X) {U V : X.Opens} (k : V ⟶ U) (e : Γ(L.obj, U)) :
    ((A.twist L).obj.restrictGradedSectionsGradedHom k).comp (twistSectionsGradedHom A L U e) =
      (twistSectionsGradedHom A L V (L.obj.presheaf.map k.op e)).comp
        (A.obj.restrictGradedSectionsGradedHom k) := by
  refine GradedRingHom.ext fun x ↦ ?_
  simp only [GradedRingHom.coe_comp, Function.comp_apply,
    CommMon.restrictGradedSectionsGradedHom_apply, twistSectionsGradedHom_apply]
  refine DFunLike.congr_fun (DirectSum.ringHom_ext
    (f := ((A.twist L).obj.restrictGradedSections k).comp (twistSectionsAlgHom A L U e).toRingHom)
    (g := (twistSectionsAlgHom A L V (L.obj.presheaf.map k.op e)).toRingHom.comp
      (A.obj.restrictGradedSections k)) fun n a ↦ ?_) x
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    twistSectionsAlgHom_of, CommMon.restrictGradedSections_of]
  refine congrArg (DirectSum.of _ n) ?_
  rw [twistSectionsComponentLinearMap_apply, twistSectionsComponentLinearMap_apply]
  exact (PresheafOfModules.naturality_apply
      (eqToHom (twist_obj_X A L n).symm).val k.op _).symm.trans
    (congrArg ((eqToHom (twist_obj_X A L n).symm).app V)
      ((Scheme.Modules.presheaf_map_sectionsFunctor_μ_tmul (A.obj.X n)
        (L.gradedSymmetricAlgebra.obj.X n) k a (powDegreeOneSection L U e n)).trans
        (congrArg (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor V) _ _)
          (congrArg (TensorProduct.tmul Γ(X, V) _) (powDegreeOneSection_restrict L k e n)))))

/-- Scaling the section `e` by a unit `u ∈ Γ(X, U)ˣ` precomposes `twistSectionsGradedHom` with
`GradedAlgebra.unitScaleGradedHom`. -/
lemma twistSectionsGradedHom_units_smul (A : GradedQuasicoherentAlgebra X)
    (L : InvertibleSheaf X) (U : X.Opens) (u : Γ(X, U)ˣ) (e : Γ(L.obj, U)) :
    twistSectionsGradedHom A L U ((u : Γ(X, U)) • e) =
      (twistSectionsGradedHom A L U e).comp
        (GradedAlgebra.unitScaleGradedHom (A.obj.gradedSectionsGrading U) u) := by
  refine GradedRingHom.ext fun x ↦ ?_
  simp only [GradedRingHom.coe_comp, Function.comp_apply, twistSectionsGradedHom_apply]
  refine DFunLike.congr_fun (DirectSum.ringHom_ext
    (f := (twistSectionsAlgHom A L U ((u : Γ(X, U)) • e)).toRingHom)
    (g := (twistSectionsAlgHom A L U e).toRingHom.comp
      (GradedAlgebra.unitScaleGradedHom (A.obj.gradedSectionsGrading U) u).toRingHom)
    fun n a ↦ ?_) x
  let a' : (Scheme.Modules.sectionsFunctor U).obj (A.obj.X n) := a
  let en' : (Scheme.Modules.sectionsFunctor U).obj (L.gradedSymmetricAlgebra.obj.X n) :=
    powDegreeOneSection L U e n
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  change twistSectionsAlgHom A L U ((u : Γ(X, U)) • e) _ =
    twistSectionsAlgHom A L U e (GradedAlgebra.unitScaleGradedHom _ u _)
  rw [GradedAlgebra.unitScaleGradedHom_apply_of_mem _ u (A.obj.of_mem_gradedSectionsGrading n a),
    ← DirectSum.of_smul, twistSectionsAlgHom_of, twistSectionsAlgHom_of,
    twistSectionsComponentLinearMap_apply, twistSectionsComponentLinearMap_apply,
    powDegreeOneSection_smul]
  exact congrArg (DirectSum.of _ n) (congrArg ((eqToHom (twist_obj_X A L n).symm).app U)
    (congrArg (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U) _ _)
      ((TensorProduct.tmul_smul ((u : Γ(X, U)) ^ n) a' en').trans
        (TensorProduct.smul_tmul' ((u : Γ(X, U)) ^ n) a' en'))))

end TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra
