module

public import PaperLib.AlgebraicGeometry.Cohomology.ExtCohomologyEquiv
public import PaperLib.AlgebraicGeometry.Modules.Coherent.Basic
public import PaperLib.AlgebraicGeometry.Modules.Coherent.Oka
public import PaperLib.AlgebraicGeometry.Modules.Coherent.WeakSerre
public import TauCeti.Algebra.Homology.Ext.Basic
public import TauCeti.Algebra.Homology.Ext.Equivalence
public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.HigherCohomology
public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.TwistingSheaf
public import TauCeti.AlgebraicGeometry.Modules.InternalHom.GlobalSections
public import TauCeti.AlgebraicGeometry.Modules.Localization
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.BasicOpen
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.GlobalSections
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.TensorProduct
public import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison

/-!
# Projective Space Twisting Setup and Abstract Scheme Helpers

This module provides:
1. `k`-linearity of `ihom L`, `tensorLeft L`, `tensorRight L` on any `k`-scheme, dual exactness,
   gluing morphisms from line bundles (`homFromLineBundle`), an affine-cover epimorphism test,
   and transport lemmas along scheme equalities.
2. The opaque alias `projScheme k n` for `ℙ^{n+1}_k = Proj (Sym_k (Fin (n + 2) → k))`,
   twisting sheaves `pTwist k n m`, twisting autoequivalences `𝒪(m) ⊗ -`, and surjectivity of
   homogeneous multiplication `Sym^d ⟶ Hom(𝒪(m), 𝒪(m + d))`.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Abelian Limits Opposite TopologicalSpace
open MonoidalCategory MonoidalClosed
open AlgebraicGeometry TauCeti TauCeti.CategoryTheory TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry.SerreDualityProof ZeroObject

universe u

namespace AlgebraicGeometry.SerreDualityProof

/-! ### 1. Linear Tensor/Internal-Hom Functors and Abstract-Scheme Helpers -/

section AbstractSchemeHelpers

variable {k : Type u} [Field k]

/-- On any `k`-scheme `X`, `ihom L` is a `k`-linear functor. -/
scoped instance instFunctorLinearIhom {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (L : X.Modules) : (ihom L).Linear k where
  map_smul f c := by
    let r := Scheme.Modules.baseRingToGlobalSections k X c
    change (ihom L).map (Scheme.Modules.globalSectionsSmul _ r ≫ f) =
      Scheme.Modules.globalSectionsSmul _ r ≫ (ihom L).map f
    rw [CategoryTheory.Functor.map_comp, Scheme.Modules.ihom_map_globalSectionsSmul]

private lemma ihomAdjunction_homEquiv_smul {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (L A B : X.Modules) (c : k) (g : L ⊗ A ⟶ B) :
    (ihom.adjunction L).homEquiv A B (c • g) =
      c • (ihom.adjunction L).homEquiv A B g := by
  let r := Scheme.Modules.baseRingToGlobalSections k X c
  have h1 : c • g = g ≫ B.globalSectionsSmul r := by
    change (L ⊗ A).globalSectionsSmul r ≫ g = g ≫ B.globalSectionsSmul r
    exact Scheme.Modules.globalSectionsSmul_naturality g r
  have h2 : (ihom.adjunction L).homEquiv A B (g ≫ B.globalSectionsSmul r) =
      (ihom.adjunction L).homEquiv A B g ≫ (ihom L).map (B.globalSectionsSmul r) :=
    (ihom.adjunction L).homEquiv_naturality_right g (B.globalSectionsSmul r)
  have h3 : (ihom.adjunction L).homEquiv A B g ≫ (ihom L).map (B.globalSectionsSmul r) =
      c • (ihom.adjunction L).homEquiv A B g := by
    rw [Scheme.Modules.ihom_map_globalSectionsSmul]
    exact (Scheme.Modules.globalSectionsSmul_naturality _ r).symm
  rw [h1, h2, h3]

/-- On any `k`-scheme `X`, `tensorLeft L` is a `k`-linear functor. -/
scoped instance instFunctorLinearTensorLeft {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (L : X.Modules) : (MonoidalCategory.tensorLeft L).Linear k where
  map_smul {A B} f c := by
    let adj := ihom.adjunction L
    apply (adj.homEquiv A (L ⊗ B)).injective
    have hmap (h : A ⟶ B) :
        adj.homEquiv A (L ⊗ B) ((MonoidalCategory.tensorLeft L).map h) =
          h ≫ adj.unit.app B := by
      have := adj.homEquiv_naturality_left h (𝟙 (L ⊗ B))
      simpa [adj.homEquiv_unit] using this
    rw [hmap (c • f), ihomAdjunction_homEquiv_smul, hmap f, Linear.smul_comp]

/-- On any `k`-scheme `X`, `tensorRight L` is a `k`-linear functor. -/
scoped instance instFunctorLinearTensorRight {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (L : X.Modules) : (MonoidalCategory.tensorRight L).Linear k where
  map_smul {A B} f c := by
    have hbraid (h : A ⟶ B) :
        (MonoidalCategory.tensorRight L).map h =
          (β_ A L).hom ≫ (MonoidalCategory.tensorLeft L).map h ≫ (β_ B L).inv := by
      change h ▷ L = (β_ A L).hom ≫ (L ◁ h) ≫ (β_ B L).inv
      rw [← BraidedCategory.braiding_naturality_left_assoc, Iso.hom_inv_id, Category.comp_id]
    rw [hbraid (c • f), hbraid f, Functor.map_smul, Linear.smul_comp, Linear.comp_smul]

lemma exact_dualMap_of_exact {V₁ V₂ V₃ : Type*} [AddCommGroup V₁] [Module k V₁]
    [AddCommGroup V₂] [Module k V₂] [AddCommGroup V₃] [Module k V₃]
    {f : V₁ →ₗ[k] V₂} {g : V₂ →ₗ[k] V₃} (hfg : Function.Exact f g) :
    Function.Exact g.dualMap f.dualMap := by
  intro φ
  constructor
  · intro hφ
    have hle : LinearMap.ker g ≤ LinearMap.ker φ := by
      intro x hx
      obtain ⟨y, rfl⟩ := (hfg x).mp hx
      exact LinearMap.congr_fun hφ y
    let φq : (V₂ ⧸ LinearMap.ker g) →ₗ[k] k := Submodule.liftQ (LinearMap.ker g) φ hle
    let φr : LinearMap.range g →ₗ[k] k := φq.comp g.quotKerEquivRange.symm.toLinearMap
    obtain ⟨W, hW⟩ := Submodule.exists_isCompl (LinearMap.range g)
    let p : V₃ →ₗ[k] LinearMap.range g :=
      Submodule.projectionOnto (LinearMap.range g) W hW
    refine ⟨φr.comp p, LinearMap.ext fun x ↦ ?_⟩
    change φr (p (g x)) = φ x
    have hpg : p (g x) = g.rangeRestrict x :=
      Submodule.projectionOnto_apply_left hW ⟨g x, ⟨x, rfl⟩⟩
    rw [hpg]
    change φq (g.quotKerEquivRange.symm (g.rangeRestrict x)) = φ x
    have hq : g.quotKerEquivRange.symm (g.rangeRestrict x) = Submodule.Quotient.mk x := by
      apply g.quotKerEquivRange.injective
      rw [LinearEquiv.apply_symm_apply]
      rfl
    rw [hq]
    rfl
  · rintro ⟨ψ, rfl⟩
    ext y
    change ψ (g (f y)) = 0
    rw [(hfg (f y)).mpr ⟨y, rfl⟩, map_zero]

lemma dualMap_injective_of_surjective {V₁ V₂ : Type*} [AddCommGroup V₁]
    [Module k V₁] [AddCommGroup V₂] [Module k V₂] {g : V₁ →ₗ[k] V₂}
    (hg : Function.Surjective g) : Function.Injective g.dualMap := by
  intro ψ₁ ψ₂ h
  ext y
  obtain ⟨x, rfl⟩ := hg y
  exact LinearMap.congr_fun h x

lemma presheaf_map_comp_apply {X : Scheme.{u}} (M : X.Modules) {U V W : X.Opens}
    (i : W ⟶ V) (j : V ⟶ U) (s : Γ(M, U)) :
    M.presheaf.map i.op (M.presheaf.map j.op s) = M.presheaf.map (i ≫ j).op s := by
  rw [op_comp, CategoryTheory.Functor.map_comp]
  rfl

/-- Glue a morphism `L ⟶ F` from a line bundle `L` with local generators `e i` over an open cover
`U` to an arbitrary module sheaf `F` with sections `u i` sharing the same overlap cocycle `g`. -/
def homFromLineBundle {X : Scheme.{u}} {ι : Type*}
    (L F : X.Modules) (U : ι → X.Opens) (hU : ⨆ i, U i = ⊤)
    (e : ∀ i, Γ(L, U i)) (u : ∀ i, Γ(F, U i)) (g : ∀ i j, Γ(X, U i ⊓ U j))
    (he_bij : ∀ i (V : X.Opens) (hV : V ≤ U i),
      Function.Bijective (fun a : Γ(X, V) ↦ a • L.presheaf.map (homOfLE hV).op (e i)))
    (he_ov : ∀ i j,
      L.presheaf.map (homOfLE inf_le_right).op (e j) =
        g i j • L.presheaf.map (homOfLE inf_le_left).op (e i))
    (hu_ov : ∀ i j,
      F.presheaf.map (homOfLE inf_le_right).op (u j) =
        g i j • F.presheaf.map (homOfLE inf_le_left).op (u i)) :
    { φ : L ⟶ F // ∀ i, φ.app (U i) (e i) = u i } := by
  let coeff (i : ι) (V : X.Opens) (hV : V ≤ U i) : Γ(L, V) ≃ Γ(X, V) :=
    (Equiv.ofBijective _ (he_bij i V hV)).symm
  have hcoeff_spec (i : ι) (V : X.Opens) (hV : V ≤ U i) (s : Γ(L, V)) :
      coeff i V hV s • L.presheaf.map (homOfLE hV).op (e i) = s :=
    (Equiv.ofBijective _ (he_bij i V hV)).apply_symm_apply s
  have hcoeff_eq (i : ι) (V : X.Opens) (hV : V ≤ U i) (s : Γ(L, V)) (a : Γ(X, V))
      (ha : a • L.presheaf.map (homOfLE hV).op (e i) = s) :
      coeff i V hV s = a :=
    (he_bij i V hV).1 ((hcoeff_spec i V hV s).trans ha.symm)
  have hcoeff_res (i : ι) {W V : X.Opens} (hWV : W ≤ V) (hV : V ≤ U i) (s : Γ(L, V)) :
      coeff i W (hWV.trans hV) (L.presheaf.map (homOfLE hWV).op s) =
        X.presheaf.map (homOfLE hWV).op (coeff i V hV s) := by
    apply hcoeff_eq
    have h1 := Scheme.Modules.map_smul L (homOfLE hWV) (coeff i V hV s)
      (L.presheaf.map (homOfLE hV).op (e i))
    rw [hcoeff_spec, presheaf_map_comp_apply] at h1
    exact h1.symm
  let loc (V : X.Opens) (s : Γ(L, V)) (i : ι) : Γ(F, V ⊓ U i) :=
    coeff i (V ⊓ U i) inf_le_right (L.presheaf.map (homOfLE inf_le_left).op s) •
      F.presheaf.map (homOfLE inf_le_right).op (u i)
  have hcov (V : X.Opens) : V ≤ ⨆ i, V ⊓ U i := by
    rw [← inf_iSup_eq, hU, inf_top_eq]
  have hcomp (V : X.Opens) (s : Γ(L, V)) (i j : ι) :
      F.presheaf.map (homOfLE inf_le_left).op (loc V s i) =
        F.presheaf.map (homOfLE inf_le_right).op (loc V s j) := by
    let W := (V ⊓ U i) ⊓ (V ⊓ U j)
    have hWi : W ≤ U i := inf_le_left.trans inf_le_right
    have hWj : W ≤ U j := inf_le_right.trans inf_le_right
    have hWij : W ≤ U i ⊓ U j := le_inf hWi hWj
    let ai : Γ(X, W) := X.presheaf.map (homOfLE inf_le_left).op
      (coeff i (V ⊓ U i) inf_le_right (L.presheaf.map (homOfLE inf_le_left).op s))
    let aj : Γ(X, W) := X.presheaf.map (homOfLE inf_le_right).op
      (coeff j (V ⊓ U j) inf_le_right (L.presheaf.map (homOfLE inf_le_left).op s))
    let gW : Γ(X, W) := X.presheaf.map (homOfLE hWij).op (g i j)
    have hL_ovW : L.presheaf.map (homOfLE hWj).op (e j) =
        gW • L.presheaf.map (homOfLE hWi).op (e i) := by
      have h := congrArg (L.presheaf.map (homOfLE hWij).op) (he_ov i j)
      rw [presheaf_map_comp_apply, Scheme.Modules.map_smul, presheaf_map_comp_apply] at h
      exact h
    have hF_ovW : F.presheaf.map (homOfLE hWj).op (u j) =
        gW • F.presheaf.map (homOfLE hWi).op (u i) := by
      have h := congrArg (F.presheaf.map (homOfLE hWij).op) (hu_ov i j)
      rw [presheaf_map_comp_apply, Scheme.Modules.map_smul, presheaf_map_comp_apply] at h
      exact h
    have hai : ai • L.presheaf.map (homOfLE hWi).op (e i) =
        L.presheaf.map (homOfLE (inf_le_left.trans inf_le_left)).op s := by
      have h := Scheme.Modules.map_smul L (homOfLE (inf_le_left : W ≤ V ⊓ U i))
        (coeff i (V ⊓ U i) inf_le_right (L.presheaf.map (homOfLE inf_le_left).op s))
        (L.presheaf.map (homOfLE inf_le_right).op (e i))
      rw [hcoeff_spec, presheaf_map_comp_apply, presheaf_map_comp_apply] at h
      exact h.symm
    have haj : aj • L.presheaf.map (homOfLE hWj).op (e j) =
        L.presheaf.map (homOfLE (inf_le_left.trans inf_le_left)).op s := by
      have h := Scheme.Modules.map_smul L (homOfLE (inf_le_right : W ≤ V ⊓ U j))
        (coeff j (V ⊓ U j) inf_le_right (L.presheaf.map (homOfLE inf_le_left).op s))
        (L.presheaf.map (homOfLE inf_le_right).op (e j))
      rw [hcoeff_spec, presheaf_map_comp_apply, presheaf_map_comp_apply] at h
      exact h.symm
    have hrel : ai = aj * gW := by
      apply (he_bij i W hWi).1
      dsimp only
      rw [hai, mul_smul, ← hL_ovW, haj]
    have hLhs : F.presheaf.map (homOfLE inf_le_left).op (loc V s i) =
        ai • F.presheaf.map (homOfLE hWi).op (u i) := by
      dsimp only [loc, ai]
      rw [Scheme.Modules.map_smul, presheaf_map_comp_apply]
      rfl
    have hRhs : F.presheaf.map (homOfLE inf_le_right).op (loc V s j) =
        aj • F.presheaf.map (homOfLE hWj).op (u j) := by
      dsimp only [loc, aj]
      rw [Scheme.Modules.map_smul, presheaf_map_comp_apply]
      rfl
    rw [hLhs, hRhs, hF_ovW, ← mul_smul, ← hrel]
  let S2 : TopCat.Sheaf Ab X := ⟨F.presheaf, F.isSheaf⟩
  let fVal (V : X.Opens) (s : Γ(L, V)) : Γ(F, V) :=
    (S2.existsUnique_gluing' (fun i ↦ V ⊓ U i) V (fun _ ↦ homOfLE inf_le_left)
      (hcov V) (loc V s) (hcomp V s)).choose
  have hfVal_res (V : X.Opens) (s : Γ(L, V)) (i : ι) :
      F.presheaf.map (homOfLE inf_le_left).op (fVal V s) = loc V s i :=
    (S2.existsUnique_gluing' (fun i ↦ V ⊓ U i) V (fun _ ↦ homOfLE inf_le_left)
      (hcov V) (loc V s) (hcomp V s)).choose_spec.1 i
  have hfVal_eq (V : X.Opens) (i : ι) (s : Γ(L, V)) (a : Γ(X, V ⊓ U i))
      (ha : L.presheaf.map (homOfLE inf_le_left).op s =
        a • L.presheaf.map (homOfLE inf_le_right).op (e i)) :
      F.presheaf.map (homOfLE inf_le_left).op (fVal V s) =
        a • F.presheaf.map (homOfLE inf_le_right).op (u i) := by
    rw [hfVal_res V s i]
    dsimp only [loc]
    rw [hcoeff_eq i (V ⊓ U i) inf_le_right _ a ha.symm]
  have hfVal_add (V : X.Opens) (s t : Γ(L, V)) : fVal V (s + t) = fVal V s + fVal V t := by
    refine S2.eq_of_locally_eq' (fun i ↦ V ⊓ U i) V (fun _ ↦ homOfLE inf_le_left)
      (hcov V) _ _ fun i ↦ ?_
    obtain ⟨a, ha⟩ := (he_bij i (V ⊓ U i) inf_le_right).2
      (L.presheaf.map (homOfLE inf_le_left).op s)
    obtain ⟨b, hb⟩ := (he_bij i (V ⊓ U i) inf_le_right).2
      (L.presheaf.map (homOfLE inf_le_left).op t)
    dsimp only at ha hb
    have hab : L.presheaf.map (homOfLE inf_le_left).op (s + t) =
        (a + b) • L.presheaf.map (homOfLE inf_le_right).op (e i) := by
      rw [map_add, ← ha, ← hb, add_smul]
    rw [hfVal_eq V i (s + t) (a + b) hab, map_add,
      hfVal_eq V i s a ha.symm, hfVal_eq V i t b hb.symm, add_smul]
  have hfVal_smul (V : X.Opens) (r : Γ(X, V)) (s : Γ(L, V)) :
      fVal V (r • s) = r • fVal V s := by
    refine S2.eq_of_locally_eq' (fun i ↦ V ⊓ U i) V (fun _ ↦ homOfLE inf_le_left)
      (hcov V) _ _ fun i ↦ ?_
    obtain ⟨a, ha⟩ := (he_bij i (V ⊓ U i) inf_le_right).2
      (L.presheaf.map (homOfLE inf_le_left).op s)
    dsimp only at ha
    have hra : L.presheaf.map (homOfLE inf_le_left).op (r • s) =
        (X.presheaf.map (homOfLE inf_le_left).op r * a) •
          L.presheaf.map (homOfLE inf_le_right).op (e i) := by
      rw [Scheme.Modules.map_smul, ← ha, mul_smul]
    rw [hfVal_eq V i (r • s) _ hra, Scheme.Modules.map_smul,
      hfVal_eq V i s a ha.symm, mul_smul]
  have hfVal_nat {W V : X.Opens} (hWV : W ≤ V) (s : Γ(L, V)) :
      fVal W (L.presheaf.map (homOfLE hWV).op s) = F.presheaf.map (homOfLE hWV).op (fVal V s) := by
    refine S2.eq_of_locally_eq' (fun i ↦ W ⊓ U i) W (fun _ ↦ homOfLE inf_le_left)
      (hcov W) _ _ fun i ↦ ?_
    have hinf : W ⊓ U i ≤ V ⊓ U i := inf_le_inf_right (U i) hWV
    have h1 : F.presheaf.map (homOfLE inf_le_left).op
        (F.presheaf.map (homOfLE hWV).op (fVal V s)) =
        F.presheaf.map (homOfLE hinf).op
          (F.presheaf.map (homOfLE inf_le_left).op (fVal V s)) := by
      rw [presheaf_map_comp_apply, presheaf_map_comp_apply]
      rfl
    rw [h1, hfVal_res W _ i, hfVal_res V s i]
    dsimp only [loc]
    rw [Scheme.Modules.map_smul, presheaf_map_comp_apply, ← hcoeff_res i hinf inf_le_right,
      presheaf_map_comp_apply, presheaf_map_comp_apply]
    rfl
  let φ : L ⟶ F :=
    { val :=
        { app := fun V ↦ ModuleCat.ofHom
            { toFun := fVal V.unop
              map_add' := hfVal_add V.unop
              map_smul' := fun r s ↦ hfVal_smul V.unop r s }
          naturality := fun {V W} i ↦ by
            ext s
            change fVal W.unop (L.presheaf.map i s) = F.presheaf.map i (fVal V.unop s)
            rw [show i = (homOfLE (leOfHom i.unop)).op from Subsingleton.elim _ _]
            exact hfVal_nat (leOfHom i.unop) s } }
  refine ⟨φ, fun i ↦ ?_⟩
  refine S2.eq_of_locally_eq' (fun j ↦ U i ⊓ U j) (U i) (fun _ ↦ homOfLE inf_le_left)
    (hcov (U i)) _ _ fun j ↦ ?_
  have heij : L.presheaf.map (homOfLE inf_le_left).op (e i) =
      X.presheaf.map (eqToHom (inf_comm (a := U i) (b := U j))).op (g j i) •
        L.presheaf.map (homOfLE inf_le_right).op (e j) := by
    have h := congrArg (L.presheaf.map (eqToHom (inf_comm (a := U i) (b := U j))).op) (he_ov j i)
    rw [presheaf_map_comp_apply, Scheme.Modules.map_smul, presheaf_map_comp_apply] at h
    exact h
  have huij : F.presheaf.map (homOfLE inf_le_left).op (u i) =
      X.presheaf.map (eqToHom (inf_comm (a := U i) (b := U j))).op (g j i) •
        F.presheaf.map (homOfLE inf_le_right).op (u j) := by
    have h := congrArg (F.presheaf.map (eqToHom (inf_comm (a := U i) (b := U j))).op) (hu_ov j i)
    rw [presheaf_map_comp_apply, Scheme.Modules.map_smul, presheaf_map_comp_apply] at h
    exact h
  exact (hfVal_eq (U i) j (e i) _ heij).trans huij.symm

/-- If a morphism `φ : M ⟶ F` into a quasi-coherent sheaf `F` is surjective on sections over
every open in an affine open cover `U` of `X`, then `φ` is an epimorphism in `X.Modules`. -/
lemma epi_of_surjective_on_affine_cover {X : Scheme.{u}} {ι : Type*}
    {M F : X.Modules} [F.IsQuasicoherent] (φ : M ⟶ F)
    (U : ι → X.Opens) (hUaff : ∀ i, IsAffineOpen (U i)) (hUcov : ⨆ i, U i = ⊤)
    (hsurj : ∀ i, Function.Surjective (φ.app (U i))) : Epi φ := by
  refine Preadditive.epi_of_cancel_zero φ fun {G} g hg ↦ ?_
  refine Scheme.Modules.hom_ext _ _ fun V ↦ ConcreteCategory.hom_ext _ _ fun s ↦ ?_
  change g.app V s = 0
  have hloc : ∀ x : V, ∃ (W : X.Opens) (hle : W ≤ V),
      x.1 ∈ W ∧ G.presheaf.map (homOfLE hle).op (g.app V s) = 0 := by
    intro ⟨x, hxV⟩
    have hxtop : x ∈ ⨆ i, U i := by rw [hUcov]; trivial
    obtain ⟨i, hxi⟩ := Opens.mem_iSup.mp hxtop
    obtain ⟨f, hle, hxf⟩ := (hUaff i).exists_basicOpen_le ⟨x, hxV⟩ hxi
    have hleU : X.basicOpen f ≤ U i := Scheme.basicOpen_le X f
    let hsD := F.presheaf.map (homOfLE hle).op s
    obtain ⟨m, r, hr⟩ := Scheme.Modules.exists_pow_smul_eq_map (M := F) (hUaff i) f rfl hleU hsD
    obtain ⟨a, ha⟩ := hsurj i r
    refine ⟨X.basicOpen f, hle, hxf, ?_⟩
    have h0 : g.app (U i) r = 0 := by
      have hcomp := ConcreteCategory.congr_hom (congrArg (fun h ↦ h.app (U i)) hg) a
      simpa [Scheme.Modules.Hom.comp_app, ha] using hcomp
    have hnat_s : G.presheaf.map (homOfLE hle).op (g.app V s) = g.app (X.basicOpen f) hsD :=
      (ConcreteCategory.congr_hom (g.val.naturality (homOfLE hle).op) s).symm
    have hnat_r : G.presheaf.map (homOfLE hleU).op (g.app (U i) r) =
        g.app (X.basicOpen f) (F.presheaf.map (homOfLE hleU).op r) :=
      (ConcreteCategory.congr_hom (g.val.naturality (homOfLE hleU).op) r).symm
    have hsm : (X.presheaf.map (homOfLE hleU).op f) ^ m • g.app (X.basicOpen f) hsD = 0 := by
      rw [← Scheme.Modules.Hom.app_smul, hr, ← hnat_r, h0, map_zero]
    obtain ⟨u, hu⟩ : IsUnit ((X.presheaf.map (homOfLE hleU).op f) ^ m) :=
      (X.toRingedSpace.isUnit_res_basicOpen f).pow m
    rw [hnat_s]
    calc g.app (X.basicOpen f) hsD
        = (u⁻¹ * u : (Γ(X, X.basicOpen f))ˣ) • g.app (X.basicOpen f) hsD := by simp
      _ = u⁻¹ • ((X.presheaf.map (homOfLE hleU).op f) ^ m • g.app (X.basicOpen f) hsD) := by
        rw [Units.smul_def, Units.smul_def, Units.val_mul, mul_smul, hu]
      _ = 0 := by rw [hsm, smul_zero]
  let S : TopCat.Sheaf Ab X := ⟨G.presheaf, G.isSheaf⟩
  refine S.eq_of_locally_eq' (fun x : V ↦ (hloc x).choose) V
    (fun x ↦ homOfLE (hloc x).choose_spec.choose)
    (fun x hx ↦ Opens.mem_iSup.mpr
      ⟨⟨x, hx⟩, (hloc ⟨x, hx⟩).choose_spec.choose_spec.1⟩)
    (g.app V s) 0 fun x ↦ ?_
  rw [map_zero]
  exact (hloc x).choose_spec.choose_spec.2

/-- Polymorphic coercion from `SheafOfModules X.ringCatSheaf` isomorphisms to `X.Modules`
isomorphisms, preventing the kernel from unfolding concrete schemes like `Proj`. -/
def castSheafIso {X : Scheme.{u}} {A B : X.Modules}
    (e : @Iso (SheafOfModules X.ringCatSheaf) _ A B) : A ≅ B := e

/-- Opaque isomorphism `structureModule X ≅ 𝟙_ X.Modules` on a general scheme `X`, preventing
the kernel from unfolding `LocalizedMonoidal` on concrete schemes like `Proj`. -/
def structureModuleIsoTensorUnit (X : Scheme.{u}) : structureModule X ≅ 𝟙_ X.Modules :=
  Iso.refl _

/-- Unit natural isomorphism `𝟭 C ≅ tensorLeft A ⋙ tensorLeft B` from `𝟙_ C ≅ B ⊗ A`. -/
@[expose] def tensorLeftCompUnitIso {C : Type*} [Category C] [MonoidalCategory C]
    {A B : C} (e0 : 𝟙_ C ≅ B ⊗ A) :
    𝟭 C ≅ MonoidalCategory.tensorLeft A ⋙ MonoidalCategory.tensorLeft B :=
  NatIso.ofComponents
    (fun M ↦ (λ_ M).symm ≪≫ MonoidalCategory.whiskerRightIso e0 M ≪≫ α_ B A M)
    fun {M N} f ↦ by
      simp only [Functor.id_obj, Functor.comp_obj, Functor.id_map, Functor.comp_map,
        Iso.trans_hom, Iso.symm_hom, MonoidalCategory.whiskerRightIso_hom, Category.assoc]
      rw [MonoidalCategory.leftUnitor_inv_naturality_assoc,
        MonoidalCategory.whisker_exchange_assoc]
      congr 2
      exact MonoidalCategory.associator_naturality_right B A f

/-- Braiding natural isomorphism `tensorRight L ≅ tensorLeft L`. -/
@[expose] def tensorRightIsoTensorLeft {C : Type*} [Category C] [MonoidalCategory C]
    [BraidedCategory C] (L : C) :
    MonoidalCategory.tensorRight L ≅ MonoidalCategory.tensorLeft L :=
  NatIso.ofComponents (fun M ↦ β_ M L) fun f ↦
    BraidedCategory.braiding_naturality_left f L

/-- Self-equivalence `C ≌ C` induced by tensoring on the left with an invertible object `A`. -/
@[expose] def tensorLeftEquiv {C : Type*} [Category C] [MonoidalCategory C]
    {A B : C} (e0 : 𝟙_ C ≅ B ⊗ A) (e1 : 𝟙_ C ≅ A ⊗ B) : C ≌ C :=
  CategoryTheory.Equivalence.mk (MonoidalCategory.tensorLeft A) (MonoidalCategory.tensorLeft B)
    (tensorLeftCompUnitIso e0) (tensorLeftCompUnitIso e1).symm

theorem isEquivalence_tensorLeft_of_iso {C : Type*} [Category C] [MonoidalCategory C]
    {A B : C} (e0 : 𝟙_ C ≅ B ⊗ A) (e1 : 𝟙_ C ≅ A ⊗ B) :
    (MonoidalCategory.tensorLeft A).IsEquivalence :=
  (tensorLeftEquiv e0 e1).isEquivalence_functor

theorem isEquivalence_tensorRight_of_iso {C : Type*} [Category C] [MonoidalCategory C]
    [BraidedCategory C] {A B : C} (e0 : 𝟙_ C ≅ B ⊗ A) (e1 : 𝟙_ C ≅ A ⊗ B) :
    (MonoidalCategory.tensorRight A).IsEquivalence :=
  ((tensorLeftEquiv e0 e1).changeFunctor (tensorRightIsoTensorLeft A).symm).isEquivalence_functor

theorem additive_tensorLeft_of_iso {C : Type*} [Category C] [Abelian C]
    [MonoidalCategory C] {A B : C} (e0 : 𝟙_ C ≅ B ⊗ A) (e1 : 𝟙_ C ≅ A ⊗ B) :
    (MonoidalCategory.tensorLeft A).Additive := by
  let _ : (MonoidalCategory.tensorLeft A).IsEquivalence :=
    isEquivalence_tensorLeft_of_iso e0 e1
  exact (MonoidalCategory.tensorLeft A).additive_of_preserves_binary_products

theorem additive_tensorRight_of_iso {C : Type*} [Category C] [Abelian C]
    [MonoidalCategory C] [BraidedCategory C] {A B : C}
    (e0 : 𝟙_ C ≅ B ⊗ A) (e1 : 𝟙_ C ≅ A ⊗ B) :
    (MonoidalCategory.tensorRight A).Additive := by
  let _ : (MonoidalCategory.tensorRight A).IsEquivalence :=
    isEquivalence_tensorRight_of_iso e0 e1
  exact (MonoidalCategory.tensorRight A).additive_of_preserves_binary_products

theorem isEquivalence_tensorLeft_scheme {X : Scheme.{u}} {A B : X.Modules}
    (e0 : 𝟙_ X.Modules ≅ B ⊗ A) (e1 : 𝟙_ X.Modules ≅ A ⊗ B) :
    (MonoidalCategory.tensorLeft A).IsEquivalence :=
  isEquivalence_tensorLeft_of_iso (C := X.Modules) e0 e1

theorem isEquivalence_tensorRight_scheme {X : Scheme.{u}} {A B : X.Modules}
    (e0 : 𝟙_ X.Modules ≅ B ⊗ A) (e1 : 𝟙_ X.Modules ≅ A ⊗ B) :
    (MonoidalCategory.tensorRight A).IsEquivalence :=
  isEquivalence_tensorRight_of_iso (C := X.Modules) e0 e1

theorem additive_tensorLeft_scheme {X : Scheme.{u}} {A B : X.Modules}
    (e0 : 𝟙_ X.Modules ≅ B ⊗ A) (e1 : 𝟙_ X.Modules ≅ A ⊗ B) :
    (MonoidalCategory.tensorLeft A).Additive :=
  additive_tensorLeft_of_iso (C := X.Modules) e0 e1

theorem additive_tensorRight_scheme {X : Scheme.{u}} {A B : X.Modules}
    (e0 : 𝟙_ X.Modules ≅ B ⊗ A) (e1 : 𝟙_ X.Modules ≅ A ⊗ B) :
    (MonoidalCategory.tensorRight A).Additive :=
  additive_tensorRight_of_iso (C := X.Modules) e0 e1

theorem preservesFiniteLimits_tensorLeft_scheme {X : Scheme.{u}} {A B : X.Modules}
    (e0 : 𝟙_ X.Modules ≅ B ⊗ A) (e1 : 𝟙_ X.Modules ≅ A ⊗ B) :
    PreservesFiniteLimits (MonoidalCategory.tensorLeft A) := by
  let _ : (MonoidalCategory.tensorLeft A).IsEquivalence :=
    isEquivalence_tensorLeft_scheme e0 e1
  exact inferInstance

theorem preservesFiniteColimits_tensorLeft_scheme {X : Scheme.{u}} {A B : X.Modules}
    (e0 : 𝟙_ X.Modules ≅ B ⊗ A) (e1 : 𝟙_ X.Modules ≅ A ⊗ B) :
    PreservesFiniteColimits (MonoidalCategory.tensorLeft A) := by
  let _ : (MonoidalCategory.tensorLeft A).IsEquivalence :=
    isEquivalence_tensorLeft_scheme e0 e1
  exact inferInstance

/-- `k`-linear `Ext` equivalence induced by tensoring on the left with an invertible sheaf `A`. -/
def tensorLeftExtLinearEquivScheme {X : Scheme.{u}} [X.Over (Spec (.of k))]
    {A B : X.Modules} (e0 : 𝟙_ X.Modules ≅ B ⊗ A) (e1 : 𝟙_ X.Modules ≅ A ⊗ B)
    (M N : X.Modules) (r : ℕ) :
    Ext.{u} M N r ≃ₗ[k]
      Ext.{u} ((MonoidalCategory.tensorLeft A).obj M)
        ((MonoidalCategory.tensorLeft A).obj N) r :=
  let eq := tensorLeftEquiv (C := X.Modules) e0 e1
  let _ : eq.functor.Additive := additive_tensorLeft_scheme e0 e1
  let _ : eq.functor.Linear k := instFunctorLinearTensorLeft A
  TauCeti.extLinearEquivOfEquivalence k eq M N r

lemma tensorLeftExtLinearEquivScheme_apply {X : Scheme.{u}} [X.Over (Spec (.of k))]
    {A B : X.Modules} (e0 : 𝟙_ X.Modules ≅ B ⊗ A) (e1 : 𝟙_ X.Modules ≅ A ⊗ B)
    [(MonoidalCategory.tensorLeft A).Additive]
    [PreservesFiniteLimits (MonoidalCategory.tensorLeft A)]
    [PreservesFiniteColimits (MonoidalCategory.tensorLeft A)]
    (M N : X.Modules) (r : ℕ) (α : Ext.{u} M N r) :
    tensorLeftExtLinearEquivScheme (k := k) e0 e1 M N r α =
      α.mapExactFunctor (MonoidalCategory.tensorLeft A) := by
  let eq := tensorLeftEquiv (C := X.Modules) e0 e1
  let _ : eq.functor.Additive := additive_tensorLeft_scheme e0 e1
  let _ : eq.functor.Linear k := instFunctorLinearTensorLeft A
  exact TauCeti.extLinearEquivOfEquivalence_apply k eq α

/-- Transport `Ext` along an equality of degrees. -/
def extLinearEquivOfEq {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (M N : X.Modules) {r s : ℕ} (h : r = s) : Ext.{u} M N r ≃ₗ[k] Ext.{u} M N s := by
  subst h; exact LinearEquiv.refl k _

lemma extLinearEquivOfEq_rfl {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (M N : X.Modules) (r : ℕ) (x : Ext.{u} M N r) :
    extLinearEquivOfEq (k := k) M N rfl x = x := by rfl

/-- `k`-linear equivalence `(M ⟶ N) ≃ₗ[k] (M' ⟶ N')` induced by isomorphisms. -/
def homLinearEquivOfIso {X : Scheme.{u}} [X.Over (Spec (.of k))]
    {M M' N N' : X.Modules} (eM : M ≅ M') (eN : N ≅ N') :
    (M ⟶ N) ≃ₗ[k] (M' ⟶ N') where
  toFun f := eM.inv ≫ f ≫ eN.hom
  invFun g := eM.hom ≫ g ≫ eN.inv
  left_inv f := by simp
  right_inv g := by simp
  map_add' f₁ f₂ := by simp [Preadditive.add_comp, Preadditive.comp_add]
  map_smul' c f := by simp [Linear.smul_comp, Linear.comp_smul]

/-- `k`-linear equivalence `(M ⟶ N) ≃ₗ[k] (A ⊗ M ⟶ A ⊗ N)` for invertible `A`. -/
def tensorLeftHomLinearEquivScheme {X : Scheme.{u}} [X.Over (Spec (.of k))]
    {A B : X.Modules} (e0 : 𝟙_ X.Modules ≅ B ⊗ A) (e1 : 𝟙_ X.Modules ≅ A ⊗ B)
    (M N : X.Modules) :
    (M ⟶ N) ≃ₗ[k]
      ((MonoidalCategory.tensorLeft A).obj M ⟶ (MonoidalCategory.tensorLeft A).obj N) :=
  let eq := tensorLeftEquiv (C := X.Modules) e0 e1
  let _ : eq.functor.Additive := additive_tensorLeft_scheme e0 e1
  let _ : eq.functor.Linear k := instFunctorLinearTensorLeft A
  { toFun := fun f ↦ eq.functor.map f
    invFun := fun g ↦ eq.functor.preimage g
    left_inv := fun f ↦ eq.functor.preimage_map f
    right_inv := fun g ↦ eq.functor.map_preimage g
    map_add' := fun _ _ ↦ eq.functor.map_add
    map_smul' := fun c f ↦ eq.functor.map_smul c f }


lemma hom_add_app_apply {X : Scheme.{u}} {M N : X.Modules} (f g : M ⟶ N)
    (U : X.Opens) (s : Γ(M, U)) :
    (f + g).app U s = f.app U s + g.app U s := by rfl

lemma hom_smul_app_apply {X : Scheme.{u}} [X.Over (Spec (.of k))] {M N : X.Modules}
    (c : k) (f : M ⟶ N) (U : X.Opens) (s : Γ(M, U)) :
    (c • f).app U s = f.app U
      (X.presheaf.map U.leTop.op (Scheme.Modules.baseRingToGlobalSections k X c) • s) := by
  change (Scheme.Modules.globalSectionsSmul M
    (Scheme.Modules.baseRingToGlobalSections k X c) ≫ f).app U s = _
  rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    Scheme.Modules.globalSectionsSmul_app]
  rfl

lemma isOver_eqToIso_hom {S X Y : Scheme.{u}} [hX : Scheme.Over X S] [hY : Scheme.Over Y S]
    (h : X = Y) (hOver : HEq (X ↘ S) (Y ↘ S)) :
    (eqToIso h).hom.IsOver S := by
  subst h
  have hEq : hX = hY := by
    cases hX; cases hY
    congr 1
    exact eq_of_heq hOver
  subst hEq
  exact ⟨Category.id_comp _⟩

lemma pushforward_eq_isCoherent {X Y : Scheme.{u}} (h : X = Y)
    (M : X.Modules) [hM : M.IsCoherent] :
    ((Scheme.Modules.pushforward (eqToIso h).hom).obj M).IsCoherent := by
  subst h
  exact (Scheme.Modules.isCoherent_iff_of_iso
    ((Scheme.Modules.pushforwardId (X := X)).app M)).mpr hM

lemma pushforward_eq_map_eq_zero_iff {X Y : Scheme.{u}} (h : X = Y)
    {M N : X.Modules} (f : M ⟶ N) :
    (Scheme.Modules.pushforward (eqToIso h).hom).map f = 0 ↔ f = 0 := by
  cases h
  refine ⟨fun hf ↦ ?_, fun hf ↦ by rw [hf, Functor.map_zero]⟩
  have hf' : (Scheme.Modules.pushforward (𝟙 X)).map f = 0 := hf
  have hnat := (Scheme.Modules.pushforwardId (X := X)).hom.naturality f
  change (Scheme.Modules.pushforward (𝟙 X)).map f ≫
    (Scheme.Modules.pushforwardId (X := X)).hom.app N =
    (Scheme.Modules.pushforwardId (X := X)).hom.app M ≫ f at hnat
  rw [hf', Limits.zero_comp] at hnat
  exact (cancel_epi ((Scheme.Modules.pushforwardId (X := X)).hom.app M)).mp
    (hnat.symm.trans Limits.comp_zero.symm)

/-- Isomorphism `(eqToIso h)_* M ≅ N` from an equality of schemes `h : X = Y` and `HEq M N`. -/
def pushforwardEqObjIso {X Y : Scheme.{u}} (h : X = Y)
    (M : X.Modules) (N : Y.Modules) (hMN : HEq M N) :
    (Scheme.Modules.pushforward (eqToIso h).hom).obj M ≅ N := by
  subst h
  have hEq : M = N := eq_of_heq hMN
  subst hEq
  exact (Scheme.Modules.pushforwardId (X := X)).app M

lemma tensor_heq_of_eq {X Y : Scheme.{u}} (h : X = Y)
    {M₁ M₂ : X.Modules} {N₁ N₂ : Y.Modules} (h₁ : HEq M₁ N₁) (h₂ : HEq M₂ N₂) :
    HEq (M₁ ⊗ M₂) (N₁ ⊗ N₂) := by
  subst h
  have e1 : M₁ = N₁ := eq_of_heq h₁
  have e2 : M₂ = N₂ := eq_of_heq h₂
  subst e1; subst e2
  rfl

lemma structureModule_heq_of_eq {X Y : Scheme.{u}} (h : X = Y) :
    HEq (structureModule X) (structureModule Y) := by
  subst h
  rfl

/-- Transport an isomorphism `N₁ ≅ N₂` along a scheme equality `X = Y` and `HEq` module proofs. -/
def isoOfEqHEq {X Y : Scheme.{u}} (h : X = Y) {M₁ M₂ : X.Modules} {N₁ N₂ : Y.Modules}
    (h₁ : HEq M₁ N₁) (h₂ : HEq M₂ N₂) (e : N₁ ≅ N₂) : M₁ ≅ M₂ := by
  subst h
  have e1 : M₁ = N₁ := eq_of_heq h₁
  have e2 : M₂ = N₂ := eq_of_heq h₂
  subst e1; subst e2
  exact e

/-- Transport a morphism `N₁ ⟶ N₂` along a scheme equality `X = Y` and `HEq` module proofs. -/
def homOfEqHEq {X Y : Scheme.{u}} (h : X = Y) {M₁ M₂ : X.Modules} {N₁ N₂ : Y.Modules}
    (h₁ : HEq M₁ N₁) (h₂ : HEq M₂ N₂) (f : N₁ ⟶ N₂) : M₁ ⟶ M₂ := by
  subst h
  have e1 : M₁ = N₁ := eq_of_heq h₁
  have e2 : M₂ = N₂ := eq_of_heq h₂
  subst e1; subst e2
  exact f

lemma homOfEqHEq_rfl {X : Scheme.{u}} {M₁ M₂ : X.Modules} (f : M₁ ⟶ M₂) :
    homOfEqHEq (rfl : X = X) HEq.rfl HEq.rfl f = f := by
  rfl

lemma pushforward_eq_objIso_conj {X Y : Scheme.{u}} (h : X = Y)
    {M₁ M₂ : X.Modules} {N₁ N₂ : Y.Modules}
    (h₁ : HEq M₁ N₁) (h₂ : HEq M₂ N₂) (f : M₁ ⟶ M₂) :
    (pushforwardEqObjIso h M₁ N₁ h₁).inv ≫
        (Scheme.Modules.pushforward (eqToIso h).hom).map f ≫
        (pushforwardEqObjIso h M₂ N₂ h₂).hom =
      homOfEqHEq h.symm h₁.symm h₂.symm f := by
  subst h
  have e1 : M₁ = N₁ := eq_of_heq h₁
  have e2 : M₂ = N₂ := eq_of_heq h₂
  subst e1; subst e2
  change (Scheme.Modules.pushforwardId (X := X)).inv.app M₁ ≫
      (Scheme.Modules.pushforward (𝟙 X)).map f ≫
      (Scheme.Modules.pushforwardId (X := X)).hom.app M₂ = f
  rw [(Scheme.Modules.pushforwardId (X := X)).hom.naturality f]
  simp

lemma homOfEqHEq_eq_add_of_app {X Y : Scheme.{u}} (h : X = Y)
    {M₁ M₂ : X.Modules} {N₁ N₂ : Y.Modules}
    (h₁ : HEq M₁ N₁) (h₂ : HEq M₂ N₂) (f g₁ g₂ : N₁ ⟶ N₂)
    (happ : ∀ (U : Y.Opens) (s : Γ(N₁, U)), f.app U s = g₁.app U s + g₂.app U s) :
    homOfEqHEq h h₁ h₂ f = homOfEqHEq h h₁ h₂ g₁ + homOfEqHEq h h₁ h₂ g₂ := by
  subst h
  have e1 : M₁ = N₁ := eq_of_heq h₁
  have e2 : M₂ = N₂ := eq_of_heq h₂
  subst e1; subst e2
  apply Scheme.Modules.hom_ext; intro U; apply AddCommGrpCat.hom_ext
  refine AddMonoidHom.ext fun s ↦ happ U s

lemma homOfEqHEq_zero {X Y : Scheme.{u}} (h : X = Y) {M₁ M₂ : X.Modules} {N₁ N₂ : Y.Modules}
    (h₁ : HEq M₁ N₁) (h₂ : HEq M₂ N₂) :
    homOfEqHEq h h₁ h₂ (0 : N₁ ⟶ N₂) = 0 := by
  subst h
  have e1 : M₁ = N₁ := eq_of_heq h₁
  have e2 : M₂ = N₂ := eq_of_heq h₂
  subst e1; subst e2
  rfl

lemma homOfEqHEq_eq_smul_of_globalSectionsSmul {X Y : Scheme.{u}}
    [hX : Scheme.Over X (Spec (.of k))] [hY : Scheme.Over Y (Spec (.of k))]
    (h : X = Y) (hOver : HEq (X ↘ Spec (.of k)) (Y ↘ Spec (.of k)))
    {M₁ M₂ : X.Modules} {N₁ N₂ : Y.Modules}
    (h₁ : HEq M₁ N₁) (h₂ : HEq M₂ N₂) (c : k) (f : N₁ ⟶ N₂) :
    homOfEqHEq h h₁ h₂
        (Scheme.Modules.globalSectionsSmul N₁
          (Scheme.Modules.baseRingToGlobalSections k Y c) ≫ f) =
      c • homOfEqHEq h h₁ h₂ f := by
  subst h
  have hEq : hX = hY := by
    cases hX; cases hY; congr 1; exact eq_of_heq hOver
  subst hEq
  have e1 : M₁ = N₁ := eq_of_heq h₁
  have e2 : M₂ = N₂ := eq_of_heq h₂
  subst e1; subst e2
  rfl

lemma homOfEqHEq_bijective {X Y : Scheme.{u}} (h : X = Y)
    {M₁ M₂ : X.Modules} {N₁ N₂ : Y.Modules}
    (h₁ : HEq M₁ N₁) (h₂ : HEq M₂ N₂) :
    Function.Bijective (homOfEqHEq h h₁ h₂) := by
  subst h
  have e1 : M₁ = N₁ := eq_of_heq h₁
  have e2 : M₂ = N₂ := eq_of_heq h₂
  subst e1; subst e2
  exact Function.bijective_id

/-- `k`-linear equivalence on global sections induced by `X = Y` and `HEq M N`. -/
def sectionsLinearEquivOfEqHEq {X Y : Scheme.{u}}
    [hX : Scheme.Over X (Spec (.of k))] [hY : Scheme.Over Y (Spec (.of k))]
    (h : X = Y) (hOver : HEq (X ↘ Spec (.of k)) (Y ↘ Spec (.of k)))
    {M : X.Modules} {N : Y.Modules} (hM : HEq M N) :
    Γ(M, ⊤) ≃ₗ[k] Γ(N, ⊤) := by
  subst h
  have hEq : hX = hY := by
    cases hX; cases hY; congr 1; exact eq_of_heq hOver
  subst hEq
  have e : M = N := eq_of_heq hM
  subst e
  exact LinearEquiv.refl k _

/-- Multiplication morphism `𝒪(m) ⟶ 𝒪(m + d)` on `Proj 𝒜` given by a degree-`d` element `h`. -/
def twistingMulHomOfGraded {A : Type u} [CommRing A] [Algebra k A]
    (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜] (m : ℤ) {d : ℕ} (h : 𝒜 d) :
    Proj.twistingSheaf 𝒜 m ⟶ Proj.twistingSheaf 𝒜 (m + d) :=
  ⟨PresheafOfModules.homMk
    { app U := AddCommGrpCat.ofHom
        (((Proj.twistingSheaf.mul 𝒜 U.unop m d).flip
          (Proj.toTwistingSheaf 𝒜 (rfl : (d : ℤ) = d) U.unop h)).toAddMonoidHom)
      naturality {U V} i := by
        apply AddCommGrpCat.hom_ext
        refine AddMonoidHom.ext fun s ↦ ?_
        refine (congrArg (Proj.twistingSheaf.mul 𝒜 V.unop m d
          ((Proj.twistingSheaf 𝒜 m).presheaf.map i s))
          (Proj.res_toTwistingSheaf (rfl : (d : ℤ) = d) i.unop h).symm).trans ?_
        exact (Proj.twistingSheaf.res_mul i.unop s
          (Proj.toTwistingSheaf 𝒜 (rfl : (d : ℤ) = d) U.unop h)).symm }
    (fun U r s ↦
      ((Proj.twistingSheaf.mul 𝒜 U.unop m d).flip
        (Proj.toTwistingSheaf 𝒜 (rfl : (d : ℤ) = d) U.unop h)).map_smul r s)⟩

lemma twistingMulHomOfGraded_app {A : Type u} [CommRing A] [Algebra k A]
    (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜] (m : ℤ) {d : ℕ} (h : 𝒜 d)
    (U : (Proj 𝒜).Opens) (s : Γ(Proj.twistingSheaf 𝒜 m, U)) :
    (twistingMulHomOfGraded 𝒜 m h).app U s =
      Proj.twistingSheaf.mul 𝒜 U m d s
        (Proj.toTwistingSheaf 𝒜 (rfl : (d : ℤ) = d) U h) := by
  rfl

lemma twistingMulHomOfGraded_add_app {A : Type u} [CommRing A] [Algebra k A]
    (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜] (m : ℤ) {d : ℕ} (h₁ h₂ : 𝒜 d)
    (U : (Proj 𝒜).Opens) (s : Γ(Proj.twistingSheaf 𝒜 m, U)) :
    (twistingMulHomOfGraded 𝒜 m (h₁ + h₂)).app U s =
      (twistingMulHomOfGraded 𝒜 m h₁).app U s +
        (twistingMulHomOfGraded 𝒜 m h₂).app U s := by
  rw [twistingMulHomOfGraded_app, twistingMulHomOfGraded_app, twistingMulHomOfGraded_app,
    map_add, (Proj.twistingSheaf.mul 𝒜 U m d s).map_add]

lemma twistingMulHomOfGraded_zero {A : Type u} [CommRing A] [Algebra k A]
    (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜] (m : ℤ) (d : ℕ) :
    twistingMulHomOfGraded 𝒜 m (0 : 𝒜 d) = 0 := by
  apply Scheme.Modules.hom_ext; intro U; apply AddCommGrpCat.hom_ext
  refine AddMonoidHom.ext fun s ↦ ?_
  change Proj.twistingSheaf.mul 𝒜 U m d s (Proj.toTwistingSheaf 𝒜 rfl U 0) = 0
  rw [map_zero, map_zero]

lemma twistingMulHomOfGraded_smul {A : Type u} [CommRing A] [Algebra k A]
    (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜] [(Proj 𝒜).Over (Spec (.of k))]
    (m : ℤ) {d : ℕ}
    (hsmul : ∀ (c : k) (h : 𝒜 d),
      Proj.toTwistingSheaf 𝒜 (rfl : (d : ℤ) = d) ⊤ (c • h) =
        c • Proj.toTwistingSheaf 𝒜 (rfl : (d : ℤ) = d) ⊤ h)
    (c : k) (h : 𝒜 d) :
    twistingMulHomOfGraded 𝒜 m (c • h) =
      Scheme.Modules.globalSectionsSmul (Proj.twistingSheaf 𝒜 m)
        (Scheme.Modules.baseRingToGlobalSections k (Proj 𝒜) c) ≫
        twistingMulHomOfGraded 𝒜 m h := by
  apply Scheme.Modules.hom_ext; intro U; apply AddCommGrpCat.hom_ext
  refine AddMonoidHom.ext fun s ↦ ?_
  have hL : (twistingMulHomOfGraded 𝒜 m (c • h)).app U s =
      Proj.twistingSheaf.mul 𝒜 U m d s (Proj.toTwistingSheaf 𝒜 rfl U (c • h)) := rfl
  have hR : (Scheme.Modules.globalSectionsSmul (Proj.twistingSheaf 𝒜 m)
        (Scheme.Modules.baseRingToGlobalSections k (Proj 𝒜) c) ≫
        twistingMulHomOfGraded 𝒜 m h).app U s =
      (Proj 𝒜).presheaf.map U.leTop.op
        (Scheme.Modules.baseRingToGlobalSections k (Proj 𝒜) c) •
        Proj.twistingSheaf.mul 𝒜 U m d s (Proj.toTwistingSheaf 𝒜 rfl U h) := by
    rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
      Scheme.Modules.globalSectionsSmul_app, twistingMulHomOfGraded_app]
    exact ((Proj.twistingSheaf.mul 𝒜 U m d).flip
      (Proj.toTwistingSheaf 𝒜 rfl U h)).map_smul _ s
  rw [hL, hR]
  have hc : Proj.toTwistingSheaf 𝒜 (rfl : (d : ℤ) = d) U (c • h) =
      (Proj 𝒜).presheaf.map U.leTop.op
        (Scheme.Modules.baseRingToGlobalSections k (Proj 𝒜) c) •
        Proj.toTwistingSheaf 𝒜 (rfl : (d : ℤ) = d) U h := by
    rw [← Proj.res_toTwistingSheaf (rfl : (d : ℤ) = d) U.leTop (c • h),
      hsmul c h, Scheme.Modules.base_smul_globalSections, Scheme.Modules.map_smul,
      Proj.res_toTwistingSheaf]
  rw [hc, (Proj.twistingSheaf.mul 𝒜 U m d s).map_smul]

end AbstractSchemeHelpers

/-! ### 2. Twisting Autoequivalences & Ordered Čech Canonical Trace on `ℙ^{n+1}_k` -/

section ProjectiveSpaceSetup

variable (k : Type u) [Field k] (n : ℕ)

/-- Homogeneous grading of `Sym_k (Fin (n + 2) → k)`, whose `Proj` is `ℙ^{n+1}_k`. -/
abbrev projGrading :=
  TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin (n + 2) → k)

/-- Standard basis of `Fin (n + 2) → k`. -/
abbrev projBasis : Module.Basis (Fin (n + 2)) k (Fin (n + 2) → k) :=
  Pi.basisFun k (Fin (n + 2))

/-- Standard homogeneous coordinate `x_α ∈ Sym^1_k (Fin (n + 2) → k)`. -/
abbrev pCoord (α : Fin (n + 2)) :
    SymmetricAlgebra k (Fin (n + 2) → k) :=
  SymmetricAlgebra.ι k (Fin (n + 2) → k) (projBasis k n α)

lemma pCoord_mem (α : Fin (n + 2)) : pCoord k n α ∈ projGrading k n 1 :=
  TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule k (Fin (n + 2) → k) (projBasis k n α)

/-- Standard affine open `D₊(x_α)` on `ℙ^{n+1}_k`. -/
abbrev pOpen (α : Fin (n + 2)) : (Proj (projGrading k n)).Opens :=
  Proj.basicOpen (projGrading k n) (pCoord k n α)

lemma iSup_pOpen_eq_top : ⨆ α : Fin (n + 2), pOpen k n α = ⊤ :=
  TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top k (Fin (n + 2) → k)
    (projBasis k n) (projBasis k n).span_eq

lemma isAffineOpen_pOpen (α : Fin (n + 2)) : IsAffineOpen (pOpen k n α) :=
  Proj.isAffineOpen_basicOpen (projGrading k n) (pCoord k n α) (pCoord_mem k n α) one_pos

/-- `ℙ^{n+1}_k` is locally Noetherian (hence Oka-coherent). -/
scoped instance instIsLocallyNoetherianProj :
    IsLocallyNoetherian (Proj (projGrading k n)) := by
  let _ : SmoothOfRelativeDimension (n + 1) (Proj (projGrading k n) ↘ Spec (.of k)) :=
    instSmoothOfRelativeDimensionProjFin k (n + 1)
  have _ : Smooth (Proj (projGrading k n) ↘ Spec (.of k)) :=
    SmoothOfRelativeDimension.smooth (n + 1) (Proj (projGrading k n) ↘ Spec (.of k))
  exact LocallyOfFiniteType.isLocallyNoetherian (Proj (projGrading k n) ↘ Spec (.of k))

scoped instance instIsOkaCoherentProj : (Proj (projGrading k n)).IsOkaCoherent :=
  Scheme.instIsOkaCoherentOfIsLocallyNoetherian (Proj (projGrading k n))

private lemma isCoherent_of_isInvertible {X : Scheme.{u}} [X.IsOkaCoherent]
    (M : X.Modules) [TauCeti.SheafOfModules.IsInvertible (R := X.ringCatSheaf) M] :
    M.IsCoherent := by
  have _ : M.IsFinitePresentation :=
    TauCeti.SheafOfModules.IsInvertible.isFinitePresentation (R := X.ringCatSheaf) (M := M)
  exact inferInstance

scoped instance instIsCoherentTwistingSheaf (m : ℤ) :
    (Proj.twistingSheaf (projGrading k n) m).IsCoherent :=
  let _ : TauCeti.SheafOfModules.IsInvertible
      (R := (Proj (projGrading k n)).ringCatSheaf)
      (Proj.twistingSheaf (projGrading k n) m) :=
    TauCeti.SymmetricAlgebra.isInvertible_twistingSheaf k (Fin (n + 2) → k) m
  isCoherent_of_isInvertible (Proj.twistingSheaf (projGrading k n) m)

/-- Opaque alias for `ℙ^{n+1}_k = Proj (Sym_k (Fin (n + 2) → k))` as a `Scheme`, preventing
the kernel from unfolding `Proj` inside `Ext` computations. -/
def projScheme : Scheme.{u} :=
  Proj (projGrading k n)

/-- Structural morphism `projScheme k n ⟶ Spec k`. -/
def projSchemeToSpec : projScheme k n ⟶ Spec (.of k) :=
  Proj (projGrading k n) ↘ Spec (.of k)

/-- Structural `Over (Spec k)` instance on `projScheme k n`. -/
scoped instance instOverProjScheme : (projScheme k n).Over (Spec (.of k)) :=
  ⟨projSchemeToSpec k n⟩

theorem projScheme_eq : projScheme k n = Proj (projGrading k n) := by rfl

theorem projSchemeToSpec_heq :
    HEq (projScheme k n ↘ Spec (.of k)) (Proj (projGrading k n) ↘ Spec (.of k)) := by rfl

/-- Canonical identity isomorphism `projScheme k n ≅ Proj (projGrading k n)`. -/
@[expose] def projSchemeIso : projScheme k n ≅ Proj (projGrading k n) :=
  eqToIso (projScheme_eq k n)

scoped instance instIsOverProjSchemeIsoHom :
    (projSchemeIso k n).hom.IsOver (Spec (.of k)) :=
  isOver_eqToIso_hom (projScheme_eq k n) (projSchemeToSpec_heq k n)

scoped instance instIsLocallyNoetherianProjScheme : IsLocallyNoetherian (projScheme k n) :=
  instIsLocallyNoetherianProj k n

scoped instance instIsOkaCoherentProjScheme : (projScheme k n).IsOkaCoherent :=
  Scheme.instIsOkaCoherentOfIsLocallyNoetherian (projScheme k n)

/-- Twisting sheaf `𝒪(m)` as an object of `(projScheme k n).Modules`. -/
def pTwist (m : ℤ) : (projScheme k n).Modules :=
  Proj.twistingSheaf (projGrading k n) m

scoped instance instIsCoherentPTwist (m : ℤ) : (pTwist k n m).IsCoherent :=
  instIsCoherentTwistingSheaf k n m

theorem pTwist_heq (m : ℤ) :
    HEq (pTwist k n m) (Proj.twistingSheaf (projGrading k n) m) := by rfl

theorem projZero_heq :
    HEq (0 : (projScheme k n).Modules) (0 : (Proj (projGrading k n)).Modules) := by rfl

lemma projPushforward_isCoherent (M : (projScheme k n).Modules) [M.IsCoherent] :
    ((Scheme.Modules.pushforward (projSchemeIso k n).hom).obj M).IsCoherent :=
  pushforward_eq_isCoherent (projScheme_eq k n) M

lemma projPushforward_map_eq_zero_iff {M N : (projScheme k n).Modules} (f : M ⟶ N) :
    (Scheme.Modules.pushforward (projSchemeIso k n).hom).map f = 0 ↔ f = 0 :=
  pushforward_eq_map_eq_zero_iff (projScheme_eq k n) f

/-- Canonical identification `pushforward (pTwist m) ≅ Proj.twistingSheaf m`. -/
def pTwistIsoUnderlying (m : ℤ) :
    (Scheme.Modules.pushforward (projSchemeIso k n).hom).obj (pTwist k n m) ≅
      Proj.twistingSheaf (projGrading k n) m :=
  pushforwardEqObjIso (projScheme_eq k n) (pTwist k n m)
    (Proj.twistingSheaf (projGrading k n) m) (pTwist_heq k n m)

/-- View of a morphism between `pTwist` sheaves as one between `Proj.twistingSheaf`s. -/
@[expose] def pTwistUnderlyingHom {a b : ℤ} (f : pTwist k n a ⟶ pTwist k n b) :
    Proj.twistingSheaf (projGrading k n) a ⟶ Proj.twistingSheaf (projGrading k n) b :=
  (pTwistIsoUnderlying k n a).inv ≫
    (Scheme.Modules.pushforward (projSchemeIso k n).hom).map f ≫
    (pTwistIsoUnderlying k n b).hom

lemma pTwistUnderlyingHom_eq_zero_iff {a b : ℤ} (f : pTwist k n a ⟶ pTwist k n b) :
    pTwistUnderlyingHom k n f = 0 ↔ f = 0 := by
  rw [← projPushforward_map_eq_zero_iff k n f, pTwistUnderlyingHom]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have h1 := congrArg (fun g ↦ (pTwistIsoUnderlying k n a).hom ≫ g ≫
    (pTwistIsoUnderlying k n b).inv) h
  simpa using h1

private def twistTensorIsoProj (a b : ℤ) :
    (Proj.twistingSheaf (projGrading k n) a : (Proj (projGrading k n)).Modules) ⊗
      (Proj.twistingSheaf (projGrading k n) b : (Proj (projGrading k n)).Modules) ≅
      (Proj.twistingSheaf (projGrading k n) (a + b) : (Proj (projGrading k n)).Modules) :=
  let P := Proj (projGrading k n)
  let L : P.Modules := Proj.twistingSheaf (projGrading k n) a
  let K : P.Modules := Proj.twistingSheaf (projGrading k n) b
  have hcov : ⨆ i : ULift.{u} (Fin (n + 2)), pOpen k n i.down = ⊤ := by
    rw [← iSup_pOpen_eq_top k n]
    exact le_antisymm (iSup_le fun i ↦ le_iSup (pOpen k n) i.down)
      (iSup_le fun i ↦ le_iSup (fun j : ULift.{u} (Fin (n + 2)) ↦ pOpen k n j.down) ⟨i⟩)
  L.tensorUnderlyingIso K ≪≫
    castSheafIso (TauCeti.SheafOfModules.tensorProductIso P.sheaf L K).symm ≪≫
    castSheafIso (Proj.twistingSheaf.tensorProductIso
      (fun i : ULift.{u} (Fin (n + 2)) ↦ pCoord k n i.down)
      (fun i ↦ pCoord_mem k n i.down) hcov a b)


/-- Tensor product isomorphism `𝒪(a) ⊗ 𝒪(b) ≅ 𝒪(a + b)` on `projScheme k n`. -/
def twistTensorIso (a b : ℤ) :
    pTwist k n a ⊗ pTwist k n b ≅ pTwist k n (a + b) :=
  isoOfEqHEq (projScheme_eq k n)
    (tensor_heq_of_eq (projScheme_eq k n) (pTwist_heq k n a) (pTwist_heq k n b))
    (pTwist_heq k n (a + b))
    (twistTensorIsoProj k n a b)

/-- Canonical isomorphism `𝒪_P ≅ 𝒪(0)` in `(projScheme k n).Modules`. -/
def unitIsoTwistingZero :
    structureModule (projScheme k n) ≅ pTwist k n 0 :=
  isoOfEqHEq (projScheme_eq k n)
    (structureModule_heq_of_eq (projScheme_eq k n))
    (pTwist_heq k n 0)
    (castSheafIso (X := Proj (projGrading k n)) (Proj.unitIsoTwistingSheafZero (projGrading k n)))

/-- Canonical isomorphism `𝒪_P ≅ 𝒪(-m) ⊗ 𝒪(m)` on `projScheme k n`. -/
def twistZeroTensorIso (m : ℤ) :
    𝟙_ (projScheme k n).Modules ≅ pTwist k n (-m) ⊗ pTwist k n m :=
  (structureModuleIsoTensorUnit (projScheme k n)).symm ≪≫
    unitIsoTwistingZero k n ≪≫
    eqToIso (congrArg (pTwist k n) (neg_add_cancel m).symm) ≪≫
    (twistTensorIso k n (-m) m).symm

/-- Canonical isomorphism `𝒪_P ≅ 𝒪(m) ⊗ 𝒪(-m)` on `projScheme k n`. -/
def twistZeroTensorIso' (m : ℤ) :
    𝟙_ (projScheme k n).Modules ≅ pTwist k n m ⊗ pTwist k n (-m) :=
  (structureModuleIsoTensorUnit (projScheme k n)).symm ≪≫
    unitIsoTwistingZero k n ≪≫
    eqToIso (congrArg (pTwist k n) (add_neg_cancel m).symm) ≪≫
    (twistTensorIso k n m (-m)).symm

scoped instance instIsEquivalenceTwistFunctor (m : ℤ) :
    (MonoidalCategory.tensorLeft (pTwist k n m)).IsEquivalence :=
  isEquivalence_tensorLeft_scheme (X := projScheme k n)
    (twistZeroTensorIso k n m) (twistZeroTensorIso' k n m)

scoped instance instAdditiveTwistFunctor (m : ℤ) :
    (MonoidalCategory.tensorLeft (pTwist k n m)).Additive :=
  additive_tensorLeft_scheme (X := projScheme k n)
    (twistZeroTensorIso k n m) (twistZeroTensorIso' k n m)

scoped instance instPreservesFiniteLimitsTwistFunctor (m : ℤ) :
    PreservesFiniteLimits (MonoidalCategory.tensorLeft (pTwist k n m)) :=
  preservesFiniteLimits_tensorLeft_scheme (X := projScheme k n)
    (twistZeroTensorIso k n m) (twistZeroTensorIso' k n m)

scoped instance instPreservesFiniteColimitsTwistFunctor (m : ℤ) :
    PreservesFiniteColimits (MonoidalCategory.tensorLeft (pTwist k n m)) :=
  preservesFiniteColimits_tensorLeft_scheme (X := projScheme k n)
    (twistZeroTensorIso k n m) (twistZeroTensorIso' k n m)

scoped instance instIsEquivalenceTwistRightFunctor (m : ℤ) :
    (MonoidalCategory.tensorRight (pTwist k n m)).IsEquivalence :=
  isEquivalence_tensorRight_scheme (X := projScheme k n)
    (twistZeroTensorIso k n m) (twistZeroTensorIso' k n m)

scoped instance instAdditiveTwistRightFunctor (m : ℤ) :
    (MonoidalCategory.tensorRight (pTwist k n m)).Additive :=
  additive_tensorRight_scheme (X := projScheme k n)
    (twistZeroTensorIso k n m) (twistZeroTensorIso' k n m)


/-- Multiplication by a homogeneous element `h ∈ Sym^d` as a sheaf morphism
`𝒪(m) ⟶ 𝒪(m + d)`. -/
def twistingMulHom (m : ℤ) {d : ℕ} (h : projGrading k n d) :
    Proj.twistingSheaf (projGrading k n) m ⟶
      Proj.twistingSheaf (projGrading k n) (m + d) :=
  twistingMulHomOfGraded (projGrading k n) m h

@[simp]
lemma twistingMulHom_app (m : ℤ) {d : ℕ} (h : projGrading k n d)
    (U : (Proj (projGrading k n)).Opens) (s : Γ(Proj.twistingSheaf (projGrading k n) m, U)) :
    (twistingMulHom k n m h).app U s =
      Proj.twistingSheaf.mul (projGrading k n) U m d s
        (Proj.toTwistingSheaf (projGrading k n) (rfl : (d : ℤ) = d) U h) := by
  rfl

@[simp]
lemma twistingMulHom_zero (m : ℤ) (d : ℕ) :
    twistingMulHom k n m (0 : projGrading k n d) = 0 :=
  twistingMulHomOfGraded_zero (projGrading k n) m d

end ProjectiveSpaceSetup

end AlgebraicGeometry.SerreDualityProof

end
