module

public import PaperLib.AlgebraicTopology.Sphere.Degree
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.Category.ModuleCat.Ulift
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.CategoryTheory.Abelian.Projective.Resolution
import Mathlib.Geometry.Manifold.Instances.Quotient
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.RepresentationTheory.Homological.FiniteCyclic
import Mathlib.RepresentationTheory.Homological.GroupHomology.FiniteCyclic
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Covering.Quotient
import TauCeti.Algebra.Homology.HomologicalComplex.Basic
import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.Naturality
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Compact
import TauCeti.AlgebraicTopology.Singular.ModuleChains.EquivariantMap
import TauCeti.AlgebraicTopology.Singular.ModuleChains.GroupHomology
import TauCeti.AlgebraicTopology.Singular.ModuleChains.Resolution
import TauCeti.AlgebraicTopology.Sphere.Zero
import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup
import TauCeti.RepresentationTheory.Homological.GroupHomology.FiniteCyclic

/-!
# Dold's Theorem on the Mapping Degree of Equivariant Sphere Self-Maps

This module establishes Dold's theorem for free continuous actions of finite cyclic groups
`G = Multiplicative (ZMod p)` on unit spheres `Metric.sphere (0 : E) 1` of nontrivial
finite-dimensional real normed spaces `E : Type w` over all universes and dimensions
(`dim_ℝ E ≥ 1`).

## Main results

- `ContinuousMap.isUnit_zmod_sphereDegree_of_zmod_equivariant`,
  `ContinuousMap.sphereDegree_modEq_of_zmod_equivariant`: Dold's theorem on the mapping degree
  of self-maps intertwining free `Multiplicative (ZMod p)` actions on `sphere (0 : E) 1`.
- `ContinuousMap.surjective_of_zmod_equivariant_of_two_actions`,
  `ContinuousMap.surjective_of_zmod_equivariant`: surjectivity when `1 < p`.
- `ContinuousMap.odd_sphereDegree_of_map_neg`, `ContinuousMap.surjective_sphere_of_map_neg`:
  Borsuk–Ulam odd-degree and surjectivity corollaries (`p = 2`).
- `ContinuousMap.sphereDegree_antipodal_zmod_witness`,
  `ContinuousMap.sphereDegree_rotation_zmod_witness`: nontrivial witnesses (`p = 2` and `p = 3`).
-/

public section

noncomputable section

open CategoryTheory Limits Metric Module NormedSpace
open scoped EuclideanSpace Pointwise Simplicial

universe w

namespace ContinuousMap

private abbrev StdSph (m : ℕ) := sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1

private abbrev ZModG (p : ℕ) := Multiplicative (ZMod p)

private lemma smul_injective_of_free {G α : Type*} [Group G] (act : MulAction G α)
    (hfree : ∀ g : G, g ≠ 1 → ∀ x : α, act.smul g x ≠ x) (x : α) :
    Function.Injective (fun g ↦ act.smul g x) := by
  intro g₁ g₂ heq; by_contra hne
  apply hfree (g₂⁻¹ * g₁) (fun h1 ↦ hne (inv_mul_eq_one.mp h1).symm) x
  exact (act.mul_smul g₂⁻¹ g₁ x).trans ((congrArg (act.smul g₂⁻¹) heq).trans
    ((act.mul_smul g₂⁻¹ g₂ x).symm.trans (by rw [inv_mul_cancel, act.one_smul])))

/-! ### 1. Cross-universe conjugation of `sphereDegree` to `Type 0` -/

section CrossUniverse

private def uliftEuclideanEquiv (n : ℕ) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (ULift.{w} (Fin n)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ Equiv.ulift.{w}.symm

private def uliftEuclideanSphereHomeomorph (n : ℕ) :
    sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ₜ
      sphere (0 : EuclideanSpace ℝ (ULift.{w} (Fin n))) 1 :=
  let e := uliftEuclideanEquiv.{w} n
  { toFun x := ⟨e x, mem_sphere_zero_iff_norm.mpr <|
      (e.norm_map _).trans (mem_sphere_zero_iff_norm.mp x.2)⟩
    invFun y := ⟨e.symm y, mem_sphere_zero_iff_norm.mpr <|
      (e.symm.norm_map _).trans (mem_sphere_zero_iff_norm.mp y.2)⟩
    left_inv x := Subtype.ext (e.symm_apply_apply x)
    right_inv y := Subtype.ext (e.apply_symm_apply y)
    continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _ }

private lemma sphereDegree_conj_ulift {m : ℕ} (f₀ : C(StdSph m, StdSph m)) :
    (ContinuousMap.comp ⟨uliftEuclideanSphereHomeomorph.{w} (m + 2),
        (uliftEuclideanSphereHomeomorph.{w} (m + 2)).continuous⟩
      (f₀.comp ⟨(uliftEuclideanSphereHomeomorph.{w} (m + 2)).symm,
        (uliftEuclideanSphereHomeomorph.{w} (m + 2)).symm.continuous⟩)).sphereDegree =
      f₀.sphereDegree := by
  let u := uliftEuclideanSphereHomeomorph.{w} (m + 2)
  let fw : C(sphere (0 : EuclideanSpace ℝ (ULift.{w} (Fin (m + 2)))) 1, _) :=
    ContinuousMap.comp ⟨u, u.continuous⟩ (f₀.comp ⟨u.symm, u.symm.continuous⟩)
  let X₀ := TopCat.of (StdSph m); let Rw := ModuleCat.of ℤ (ULift.{w} ℤ)
  let Xw := TopCat.of (sphere (0 : EuclideanSpace ℝ (ULift.{w} (Fin (m + 2)))) 1)
  let U := ModuleCat.uliftFunctor.{w, 0} ℤ; let K₀ := (TauCeti.singularChains ℤ).obj X₀
  let UK₀ := (U.mapHomologicalComplex _).obj K₀; let Kw := (TopCat.toSSet.obj Xw).chainComplex Rw
  let eC (k : ℕ) :
      C(Convexity.StdSimplex ℝ (Fin (k + 1)), X₀) ≃ C(Convexity.StdSimplex ℝ (Fin (k + 1)), Xw) :=
    ⟨(ContinuousMap.comp ⟨u, u.continuous⟩ ·), (ContinuousMap.comp ⟨u.symm, u.symm.continuous⟩ ·),
      fun σ ↦ DFunLike.ext _ _ fun t ↦ u.symm_apply_apply (σ t),
      fun τ ↦ DFunLike.ext _ _ fun t ↦ u.apply_symm_apply (τ t)⟩
  let eSimp (k : ℕ) : (TopCat.toSSet.obj X₀) _⦋k⦌ ≃ (TopCat.toSSet.obj Xw) _⦋k⦌ :=
    (X₀.toSSetObjEquiv (.op ⦋k⦌)).trans ((eC k).trans (Xw.toSSetObjEquiv (.op ⦋k⦌)).symm)
  let upLin (k : ℕ) : K₀.X k ≃ₗ[ℤ] UK₀.X k := ULift.moduleEquiv.symm
  let equivX (k : ℕ) : UK₀.X k ≃ₗ[ℤ] Kw.X k := (upLin k).symm.trans <|
    (id ((TopCat.toSSet.obj X₀).chainsLinearEquivFinsupp ℤ k) :
      K₀.X k ≃ₗ[ℤ] ((TopCat.toSSet.obj X₀) _⦋k⦌ →₀ ℤ)).trans <| (Finsupp.domLCongr (eSimp k)).trans
    ((Finsupp.mapRange.linearEquiv (ULift.moduleEquiv (R := ℤ) (M := ℤ)).symm).trans
      ((TopCat.toSSet.obj Xw).chainsLinearEquivFinsupp (ULift.{w} ℤ) k).symm)
  have hequivX_ι (k : ℕ) (σ : (TopCat.toSSet.obj X₀) _⦋k⦌) (a : ℤ) :
      equivX k (upLin k (TauCeti.simplexChain σ a)) = ConcreteCategory.hom
        ((TopCat.toSSet.obj Xw).ιChainComplex (R := Rw) (eSimp k σ)) (ULift.up a) := by
    dsimp only [equivX, LinearEquiv.trans_apply]; rw [LinearEquiv.symm_apply_apply]
    change ((TopCat.toSSet.obj Xw).chainsLinearEquivFinsupp (ULift.{w} ℤ) k).symm
      (Finsupp.mapRange _ (map_zero _) (Finsupp.domLCongr (eSimp k)
        ((TopCat.toSSet.obj X₀).chainsLinearEquivFinsupp ℤ k (TauCeti.simplexChain σ a)))) = _
    rw [SSet.chainsLinearEquivFinsupp_ιChainComplex, Finsupp.domLCongr_single,
      Finsupp.mapRange_single, SSet.chainsLinearEquivFinsupp_symm_single]; rfl
  have heSimp_δ (k : ℕ) (i : Fin (k + 2)) (σ : (TopCat.toSSet.obj X₀) _⦋k + 1⦌) :
      eSimp k ((TopCat.toSSet.obj X₀).δ i σ) = (TopCat.toSSet.obj Xw).δ i (eSimp (k + 1) σ) := by
    apply (Xw.toSSetObjEquiv (.op ⦋k⦌)).injective; refine ContinuousMap.ext fun t ↦ ?_
    dsimp only [eSimp, eC, Equiv.trans_apply, Equiv.coe_fn_mk, ContinuousMap.comp_apply]
    rw [Equiv.apply_symm_apply]; exact congrArg u (TopCat.toSSetObjEquiv_δ_apply σ i t)
  have hext (k l : ℕ) (L L' : UK₀.X k ⟶ Kw.X l) (h : ∀ σ, L (upLin k (TauCeti.simplexChain σ 1)) =
      L' (upLin k (TauCeti.simplexChain σ 1))) : L = L' := by
    let toLin (M : UK₀.X k ⟶ Kw.X l) : K₀.X k →ₗ[ℤ] K₀.X l := (upLin l).symm.toLinearMap.comp
      ((equivX l).symm.toLinearMap.comp (M.hom.comp (upLin k).toLinearMap))
    have hlin := TauCeti.singularChains_linearMap_ext (L := toLin L) (L' := toLin L') fun σ ↦
      congrArg (fun y ↦ (upLin l).symm ((equivX l).symm y)) (h σ)
    apply ModuleCat.hom_ext; ext y; obtain ⟨x, rfl⟩ := (upLin k).surjective y
    exact (equivX l).symm.injective ((upLin l).symm.injective (LinearMap.congr_fun hlin x))
  let FCh := (AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{w} ℤ)).obj Rw
  let iso : UK₀ ≅ FCh.obj Xw := HomologicalComplex.Hom.isoOfComponents
    (fun k ↦ (equivX k).toModuleIso) fun i j (hij : j + 1 = i) ↦ by
      subst hij; refine hext (j + 1) j _ _ fun σ ↦ ?_
      have hdK₀ : UK₀.d (j + 1) j (upLin (j + 1) (TauCeti.simplexChain σ 1)) =
          upLin j (K₀.d (j + 1) j (TauCeti.simplexChain σ 1)) := by
        change (U.map (K₀.d (j + 1) j)) (upLin (j + 1) _) = _; rw [ModuleCat.uliftFunctor_map]; rfl
      change Kw.d (j + 1) j (equivX (j + 1) _) = equivX j (UK₀.d (j + 1) j _)
      rw [hdK₀, hequivX_ι, ← ModuleCat.comp_apply, SSet.ιChainComplex_d,
        TauCeti.singularChains_d_simplexChain]
      simp only [ModuleCat.hom_sum, ModuleCat.hom_zsmul, LinearMap.coe_sum, Finset.sum_apply,
        map_sum, map_zsmul, hequivX_ι, heSimp_δ]; rfl
  have heSimp_f (k : ℕ) (σ : (TopCat.toSSet.obj X₀) _⦋k⦌) :
      eSimp k ((TopCat.toSSet.map (TopCat.ofHom f₀)).app _ σ) =
        (TopCat.toSSet.map (TopCat.ofHom fw)).app _ (eSimp k σ) := by
    apply (Xw.toSSetObjEquiv (.op ⦋k⦌)).injective
    dsimp only [eSimp, eC, Equiv.trans_apply, Equiv.coe_fn_mk]
    rw [Equiv.apply_symm_apply, TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app,
      TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app, Equiv.apply_symm_apply]
    exact ContinuousMap.ext fun t ↦
      congrArg (fun x ↦ u (f₀ x)) (u.symm_apply_apply ((X₀.toSSetObjEquiv (.op ⦋k⦌)) σ t)).symm
  let scf₀ := (TauCeti.singularChains ℤ).map (TopCat.ofHom f₀ : X₀ ⟶ X₀)
  have hnat : (U.mapHomologicalComplex _).map scf₀ ≫ iso.hom =
      iso.hom ≫ FCh.map (TopCat.ofHom fw : Xw ⟶ Xw) := by
    apply HomologicalComplex.hom_ext; intro k; refine hext k k _ _ fun σ ↦ ?_
    have hf₀_up : ((U.mapHomologicalComplex _).map scf₀).f k
        (upLin k (TauCeti.simplexChain σ 1)) = upLin k (scf₀.f k (TauCeti.simplexChain σ 1)) := by
      change (U.map (scf₀.f k)) (upLin k _) = _; rw [ModuleCat.uliftFunctor_map]; rfl
    change equivX k (((U.mapHomologicalComplex _).map scf₀).f k _) =
      (FCh.map (TopCat.ofHom fw)).f k (equivX k _)
    rw [hf₀_up, TauCeti.singularChains_map_f_simplexChain, hequivX_ι, hequivX_ι, heSimp_f]
    change _ = (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom fw)) Rw).f k
      (ConcreteCategory.hom ((TopCat.toSSet.obj Xw).ιChainComplex (R := Rw) (eSimp k σ))
        (ULift.up 1))
    rw [← ModuleCat.comp_apply, SSet.ι_chainComplexMap_f]
  let HF₀ := HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) (m + 1)
  let HFw := HomologicalComplex.homologyFunctor (ModuleCat.{w} ℤ) (ComplexShape.down ℕ) (m + 1)
  let natIso := U.mapHomologicalComplexCompHomologyFunctorIso (ComplexShape.down ℕ) (m + 1)
  let H_iso : (HF₀ ⋙ U).obj K₀ ≅ HFw.obj (FCh.obj Xw) := (natIso.app K₀).symm ≪≫ HFw.mapIso iso
  have hH_nat : (HF₀ ⋙ U).map scf₀ ≫ H_iso.hom =
      H_iso.hom ≫ HFw.map (FCh.map (TopCat.ofHom fw : Xw ⟶ Xw)) := by
    have h2 := congrArg (HomologicalComplex.homologyMap · (m + 1)) hnat
    rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp] at h2
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      (natIso.inv.naturality scf₀))).trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) h2).trans (Category.assoc _ _ _).symm))
  have hf₀_U : (HF₀ ⋙ U).map scf₀ = f₀.sphereDegree • 𝟙 ((HF₀ ⋙ U).obj K₀) := by
    have hf₀_deg : HF₀.map scf₀ = f₀.sphereDegree • 𝟙 (HF₀.obj K₀) := ModuleCat.hom_ext
      (f₀.singularHomologyMap_eq_sphereDegree_smul
        (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := m + 2)))
    change U.map (HF₀.map scf₀) = _; rw [hf₀_deg, Functor.map_zsmul, U.map_id]; rfl
  have hfw_Fw : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} ℤ) (m + 1)).obj Rw).map
      (TopCat.ofHom fw : Xw ⟶ Xw) = f₀.sphereDegree • 𝟙 _ := by
    apply (cancel_epi H_iso.hom).1
    change H_iso.hom ≫ HFw.map (FCh.map (TopCat.ofHom fw : Xw ⟶ Xw)) =
      H_iso.hom ≫ (f₀.sphereDegree • 𝟙 (HFw.obj (FCh.obj Xw)))
    rw [← hH_nat, hf₀_U, Preadditive.zsmul_comp, Category.id_comp, Preadditive.comp_zsmul,
      Category.comp_id]
  have hs :=
    (TauCeti.reducedSingularHomologySuccIso Rw m).hom.naturality (TopCat.ofHom fw : Xw ⟶ Xw)
  rw [hfw_Fw, Preadditive.comp_zsmul, Category.comp_id] at hs
  refine (fw.sphereDegree_eq_iff (TauCeti.finrank_euclideanSpace_ulift_fin.{w} (m + 2))).mpr ?_
  rw [← cancel_mono ((TauCeti.reducedSingularHomologySuccIso Rw m).app Xw).hom]
  exact hs.trans (by rw [Iso.app_hom, Preadditive.zsmul_comp, Category.id_comp])

end CrossUniverse

/-! ### 2. Zero-dimensional spheres (`finrank ℝ E = 1`) -/

section ZeroDim

private lemma sphereDegree_zmod_zeroDim {p : ℕ} [NeZero p] {E : Type w}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    (hE : Module.finrank ℝ E = 1) (act₁ act₂ : MulAction (ZModG p) (sphere (0 : E) 1))
    (hfree₁ : ∀ g : ZModG p, g ≠ 1 → ∀ x : sphere (0 : E) 1, act₁.smul g x ≠ x)
    (hfree₂ : ∀ g : ZModG p, g ≠ 1 → ∀ x : sphere (0 : E) 1, act₂.smul g x ≠ x)
    (f : C(sphere (0 : E) 1, sphere (0 : E) 1))
    (hf : ∀ g x, f (act₁.smul g x) = act₂.smul g (f x)) :
    IsUnit (f.sphereDegree : ZMod p) ∧ (act₁ = act₂ → f.sphereDegree ≡ 1 [ZMOD p]) := by
  by_cases hp1 : p = 1
  · subst hp1
    exact ⟨Subsingleton.elim (f.sphereDegree : ZMod 1) 1 ▸ isUnit_one, fun _ ↦ Int.modEq_one⟩
  · obtain ⟨x₀E, hx₀E⟩ := (NormedSpace.sphere_nonempty (E := E) (x := 0) (r := 1)).mpr zero_le_one
    let x₀ : sphere (0 : E) 1 := ⟨x₀E, hx₀E⟩
    have hpair (x : sphere (0 : E) 1) : x = x₀ ∨ x = -x₀ := by
      have hx : (x : E) ∈ ({(x₀ : E), -(x₀ : E)} : Set E) := by
        rw [← TauCeti.sphere_eq_pair_of_finrank_eq_one hE x₀.2]; exact x.2
      exact hx.elim (fun h ↦ Or.inl (Subtype.ext h)) (fun h ↦ Or.inr (Subtype.ext h))
    classical
    let eBool : sphere (0 : E) 1 ≃ Bool :=
      { toFun x := decide (x = x₀), invFun b := if b then x₀ else -x₀
        left_inv x := by rcases hpair x with rfl | rfl <;>
          simp [(ne_neg_of_mem_unit_sphere ℝ x₀).symm]
        right_inv b := by cases b <;> simp [(ne_neg_of_mem_unit_sphere ℝ x₀).symm] }
    have : Finite (sphere (0 : E) 1) := Finite.of_equiv Bool eBool.symm
    have hcardS : Nat.card (sphere (0 : E) 1) = 2 := by simpa using Nat.card_congr eBool
    have hp2 : p = 2 := by
      have hle := Nat.card_le_card_of_injective _ (smul_injective_of_free act₁ hfree₁ x₀)
      rw [hcardS, Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card] at hle
      have := NeZero.pos p; omega
    subst hp2; let g₀ : ZModG 2 := Multiplicative.ofAdd (1 : ZMod 2)
    have hg₀ : g₀ ≠ 1 := fun h ↦ one_ne_zero (congrArg Multiplicative.toAdd h)
    have hact1 : act₁.smul g₀ x₀ = -x₀ := (hpair _).resolve_left (hfree₁ g₀ hg₀ x₀)
    have hact2 : act₂.smul g₀ (f x₀) = -(f x₀) := by
      have hpair_f (y : sphere (0 : E) 1) : y = f x₀ ∨ y = -(f x₀) := by
        rcases hpair (f x₀) with hfx | hfx <;> rcases hpair y with rfl | rfl <;> simp [hfx]
      exact (hpair_f _).resolve_left (hfree₂ g₀ hg₀ (f x₀))
    have hfneg : f (-x₀) = -(f x₀) := by rw [← hact1, hf g₀ x₀, hact2]
    rcases hpair (f x₀) with hfx | hfx
    · have hfid : f = ContinuousMap.id _ :=
        ContinuousMap.ext fun x ↦ by rcases hpair x with rfl | rfl <;> simp [hfneg, hfx]
      rw [hfid, ContinuousMap.sphereDegree_id]; exact ⟨by simp, fun _ ↦ Int.ModEq.refl _⟩
    · have hfant : f = ContinuousMap.sphereAntipodal E := ContinuousMap.ext fun x ↦ by
        rcases hpair x with rfl | rfl <;> simp [sphereAntipodal_apply, hfneg, hfx]
      rw [hfant, ContinuousMap.sphereDegree_sphereAntipodal, hE, pow_one]
      exact ⟨by simp, fun _ ↦ by decide⟩

end ZeroDim

/-! ### 3. Equivariant singular chain complexes on spheres -/

section EquivariantChains

private structure Acted (G α : Type*) [Monoid G] [TopologicalSpace α]
    (act : MulAction G α) (hcont : @ContinuousConstSMul G α _ act.toSMul) where val : α

private instance instTopologicalSpaceActed {G α : Type*} [Monoid G] [TopologicalSpace α]
    (act : MulAction G α) (hcont : @ContinuousConstSMul G α _ act.toSMul) :
    TopologicalSpace (Acted G α act hcont) := TopologicalSpace.induced Acted.val ‹_›

private def actedHomeomorph {G α : Type*} [Monoid G] [TopologicalSpace α]
    (act : MulAction G α) (hcont : @ContinuousConstSMul G α _ act.toSMul) :
    Acted G α act hcont ≃ₜ α where
  toFun x := x.val; invFun y := ⟨y⟩; left_inv _ := rfl; right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

private instance instMulActionActed {G α : Type*} [Monoid G] [TopologicalSpace α]
    (act : MulAction G α) (hcont : @ContinuousConstSMul G α _ act.toSMul) :
    MulAction G (Acted G α act hcont) where
  smul g x := ⟨act.smul g x.val⟩
  one_smul x := congrArg Acted.mk (act.one_smul x.val)
  mul_smul g h x := congrArg Acted.mk (act.mul_smul g h x.val)

private instance instContinuousConstSMulActed {G α : Type*} [Monoid G] [TopologicalSpace α]
    (act : MulAction G α) (hcont : @ContinuousConstSMul G α _ act.toSMul) :
    ContinuousConstSMul G (Acted G α act hcont) :=
  ⟨fun g ↦ continuous_induced_rng.mpr ((hcont.continuous_const_smul g).comp continuous_induced_dom)⟩

private lemma isCancelSMul_acted {G α : Type*} [Group G] [TopologicalSpace α]
    (act : MulAction G α) (hcont : @ContinuousConstSMul G α _ act.toSMul)
    (hfree : ∀ g : G, g ≠ 1 → ∀ x : α, act.smul g x ≠ x) : IsCancelSMul G (Acted G α act hcont) :=
  ⟨fun _ _ c h ↦ smul_injective_of_free act hfree c.val (congrArg Acted.val h)⟩

private def actedMap {G α : Type*} [Group G] [TopologicalSpace α] (act₁ act₂ : MulAction G α)
    (hc₁ : @ContinuousConstSMul G α _ act₁.toSMul) (hc₂ : @ContinuousConstSMul G α _ act₂.toSMul)
    (f : C(α, α)) : TopCat.of (Acted G α act₁ hc₁) ⟶ TopCat.of (Acted G α act₂ hc₂) :=
  TopCat.ofHom ⟨fun z ↦ ⟨f z.val⟩,
    continuous_induced_rng.mpr (f.continuous.comp continuous_induced_dom)⟩

private lemma actedMap_equiv {G α : Type*} [Group G] [TopologicalSpace α]
    (act₁ act₂ : MulAction G α) (hc₁ : @ContinuousConstSMul G α _ act₁.toSMul)
    (hc₂ : @ContinuousConstSMul G α _ act₂.toSMul) {f : C(α, α)}
    (hf : ∀ g x, f (act₁.smul g x) = act₂.smul g (f x)) (g : G) (z : Acted G α act₁ hc₁) :
    actedMap act₁ act₂ hc₁ hc₂ f (g • z) =
      (MonoidHom.id G) g • actedMap act₁ act₂ hc₁ hc₂ f z :=
  congrArg Acted.mk (hf g z.val)

private abbrev SRep (k : Type) [CommRing k] {G : Type} [Group G] {α : Type} [TopologicalSpace α]
    (act : MulAction G α) (hc : @ContinuousConstSMul G α _ act.toSMul) :=
  TauCeti.singularChainsRep k (TopCat.of (Acted G α act hc)) G

private lemma sphere_pathConnected (m : ℕ) : PathConnectedSpace (StdSph m) := by
  rw [← isPathConnected_iff_pathConnectedSpace]; refine isPathConnected_sphere ?_ 0 zero_le_one
  rw [← Module.finrank_eq_rank ℝ, finrank_euclideanSpace_fin]; norm_cast; omega

private lemma isZero_rep_of_forget₂ {k G : Type} [CommRing k] [Group G] {X : Rep k G}
    (h : IsZero ((forget₂ (Rep k G) (ModuleCat k)).obj X)) : IsZero X :=
  have : Subsingleton X := ModuleCat.isZero_iff_subsingleton.mp h
  (Limits.IsZero.iff_id_eq_zero X).mpr (Rep.hom_ext (by ext; exact Subsingleton.elim _ _))

private lemma singularChainsRepAugmentation_hom_apply (k : Type) [CommRing k] (E : TopCat.{0})
    (G : Type) [Group G] [MulAction G E] [ContinuousConstSMul G E]
    (c : (TauCeti.singularChainsRep k E G).X 0) :
    ((TauCeti.singularChainsRepAugmentation k E G).f 0).hom c =
      TauCeti.singularAugment k E (c : ((TauCeti.singularChains k).obj E).X 0) := by
  rw [TauCeti.singularChainsRepAugmentation_f_zero]
  exact LinearMap.congr_fun (TauCeti.singularAugmentRep_hom_toLinearMap k E G) c

private lemma singularChainsRep_aug_epi (k : Type) [CommRing k] (E : TopCat.{0}) (G : Type)
    [Group G] [MulAction G E] [ContinuousConstSMul G E] [Nonempty E] :
    Epi (TauCeti.singularAugmentRep k E G) := by
  rw [Rep.epi_iff_surjective]; intro a; obtain ⟨e₀⟩ := ‹Nonempty E›
  let σ := (E.toSSetObjEquiv (.op ⦋0⦌)).symm (ContinuousMap.const _ e₀)
  exact ⟨TauCeti.simplexChain σ a, (LinearMap.congr_fun
    (TauCeti.singularAugmentRep_hom_toLinearMap k E G) _).trans
      (TauCeti.singularAugment_simplexChain E σ a)⟩

private lemma singularChainsRep_d_hom_apply (k : Type) [CommRing k] (E : TopCat.{0}) (G : Type)
    [Group G] [MulAction G E] [ContinuousConstSMul G E] (j : ℕ)
    (c : ((TauCeti.singularChains k).obj E).X (j + 1)) :
    ((TauCeti.singularChainsRep k E G).d (j + 1) j).hom c =
      ((TauCeti.singularChains k).obj E).d (j + 1) j c :=
  (ConcreteCategory.congr_hom (TauCeti.singularChainsRep_d k E G j) c).trans
    (TauCeti.singularChainsRepDifferential_hom_apply k E G j c)

private lemma singularChainsRep_d_comp_aug (k : Type) [CommRing k] (E : TopCat.{0}) (G : Type)
    [Group G] [MulAction G E] [ContinuousConstSMul G E] : (TauCeti.singularChainsRep k E G).d 1 0 ≫
      (TauCeti.singularChainsRepAugmentation k E G).f 0 = 0 := by
  have h := (TauCeti.singularChainsRepAugmentation k E G).comm 1 0
  rw [HomologicalComplex.single_obj_d, comp_zero] at h; exact h.symm

private lemma singularChainsRep_exact_zero (k : Type) [CommRing k] (E : TopCat.{0}) (G : Type)
    [Group G] [MulAction G E] [ContinuousConstSMul G E] [PathConnectedSpace E] :
    (ShortComplex.mk ((TauCeti.singularChainsRep k E G).d 1 0)
      ((TauCeti.singularChainsRepAugmentation k E G).f 0)
      (singularChainsRep_d_comp_aug k E G)).Exact := by
  apply (forget₂ (Rep k G) (ModuleCat k)).reflects_exact_of_faithful
  rw [ShortComplex.moduleCat_exact_iff]; intro x hx; simp only [ShortComplex.map_g] at hx
  change ((TauCeti.singularChainsRepAugmentation k E G).f 0).hom x = 0 at hx
  rw [singularChainsRepAugmentation_hom_apply k E G x] at hx
  obtain ⟨b, hb⟩ := TauCeti.singularChains_exists_d_eq_of_augment_eq_zero E x hx
  exact ⟨b, by
    simp only [ShortComplex.map_f]; exact (singularChainsRep_d_hom_apply k E G 0 b).trans hb⟩

private lemma singularChainsRep_exactAt_of_isZero (k : Type) [CommRing k] (E : TopCat.{0})
    (G : Type) [Group G] [MulAction G E] [ContinuousConstSMul G E] {i : ℕ}
    (hi : IsZero (((TauCeti.singularChains k).obj E).homology i)) :
    (TauCeti.singularChainsRep k E G).ExactAt i := by
  rw [HomologicalComplex.exactAt_iff_isZero_homology]; apply isZero_rep_of_forget₂
  let F := forget₂ (Rep k G) (ModuleCat k)
  exact hi.of_iso (((F.mapHomologicalComplexCompHomologyFunctorIso (ComplexShape.down ℕ) i).app
    (TauCeti.singularChainsRep k E G)).symm ≪≫ (HomologicalComplex.homologyFunctor
      (ModuleCat k) _ i).mapIso (TauCeti.singularChainsRepForget₂Iso k E G))

private def singularChainsRepMap (k : Type) [CommRing k] {G : Type} [Group G] {E F : TopCat.{0}}
    [MulAction G E] [MulAction G F] [ContinuousConstSMul G E] [ContinuousConstSMul G F]
    (f : E ⟶ F) (hf : ∀ (g : G) (x : E), f (g • x) = (MonoidHom.id G) g • f x) :
    TauCeti.singularChainsRep k E G ⟶ TauCeti.singularChainsRep k F G where
  f n := Rep.ofHom
    { toLinearMap := (((TauCeti.singularChains k).map f).f n).hom
      isIntertwining' g := LinearMap.ext fun c ↦
        TauCeti.singularChains_map_f_representation k (φ := MonoidHom.id G) f hf n g c }
  comm' i j hij := by
    obtain rfl : j + 1 = i := hij; apply Rep.hom_ext; ext c
    let c' : ((TauCeti.singularChains k).obj E).X (j + 1) := c
    have hc := ConcreteCategory.congr_hom (((TauCeti.singularChains k).map f).comm (j + 1) j) c'
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply] at hc
    change ((TauCeti.singularChainsRep k F G).d (j + 1) j).hom
        ((((TauCeti.singularChains k).map f).f (j + 1)).hom c') =
      (((TauCeti.singularChains k).map f).f j).hom
        (((TauCeti.singularChainsRep k E G).d (j + 1) j).hom c')
    rwa [singularChainsRep_d_hom_apply, singularChainsRep_d_hom_apply]

private lemma singularChainsRepMap_f_zero_comp_aug (k : Type) [CommRing k] {G : Type} [Group G]
    {E F : TopCat.{0}} [MulAction G E] [MulAction G F]
    [ContinuousConstSMul G E] [ContinuousConstSMul G F] (f : E ⟶ F)
    (hf : ∀ (g : G) (x : E), f (g • x) = (MonoidHom.id G) g • f x) :
    (singularChainsRepMap k f hf).f 0 ≫ (TauCeti.singularChainsRepAugmentation k F G).f 0 =
      (TauCeti.singularChainsRepAugmentation k E G).f 0 := by
  apply Rep.hom_ext; ext c
  change ((TauCeti.singularChainsRepAugmentation k F G).f 0).hom _ =
    ((TauCeti.singularChainsRepAugmentation k E G).f 0).hom c
  rw [singularChainsRepAugmentation_hom_apply k F G _,
    singularChainsRepAugmentation_hom_apply k E G c]
  exact TauCeti.singularAugment_map f c

private def actedHomologyIso {m : ℕ} {G : Type} [Group G] (act : MulAction G (StdSph m))
    (hcont : @ContinuousConstSMul G (StdSph m) _ act.toSMul) :
    (forget₂ (Rep ℤ G) (ModuleCat ℤ)).obj ((SRep ℤ act hcont).homology (m + 1)) ≅
      ((TauCeti.singularChains ℤ).obj (TopCat.of (StdSph m))).homology (m + 1) :=
  (((forget₂ (Rep ℤ G) (ModuleCat ℤ)).mapHomologicalComplexCompHomologyFunctorIso
      (ComplexShape.down ℕ) (m + 1)).app _).symm ≪≫
    (HomologicalComplex.homologyFunctor (ModuleCat ℤ) _ (m + 1)).mapIso
      (TauCeti.singularChainsRepForget₂Iso ℤ _ G) ≪≫
    (HomologicalComplex.homologyFunctor (ModuleCat ℤ) _ (m + 1)).mapIso
      ((TauCeti.singularChains ℤ).mapIso (TopCat.isoOfHomeo (actedHomeomorph act hcont)))

private def sphereStdHomologyIso (m : ℕ) :
    ((TauCeti.singularChains ℤ).obj (TopCat.of (StdSph m))).homology (m + 1) ≅ ModuleCat.of ℤ ℤ :=
  ((TauCeti.reducedSingularHomologySuccIso (ModuleCat.of ℤ ℤ) m).app _).symm ≪≫
    TauCeti.reducedSingularHomologySphereIso (ModuleCat.of ℤ ℤ)
      (EuclideanSpace.basisFun (Fin (m + 2)) ℝ)

private def sphereHomologyIso {m : ℕ} {G : Type} [Group G] (act : MulAction G (StdSph m))
    (hcont : @ContinuousConstSMul G (StdSph m) _ act.toSMul) :
    (SRep ℤ act hcont).homology (m + 1) ≃ₗ[ℤ] ℤ :=
  (actedHomologyIso act hcont ≪≫ sphereStdHomologyIso m).toLinearEquiv

private lemma sphereHomologyIso_map {m : ℕ} {G : Type} [Group G]
    {act₁ act₂ : MulAction G (StdSph m)} (hcont₁ : @ContinuousConstSMul G (StdSph m) _ act₁.toSMul)
    (hcont₂ : @ContinuousConstSMul G (StdSph m) _ act₂.toSMul) (f : C(StdSph m, StdSph m))
    (hf : ∀ g x, f (act₁.smul g x) = act₂.smul g (f x))
    (x : (SRep ℤ act₁ hcont₁).homology (m + 1)) :
    sphereHomologyIso act₂ hcont₂ ((HomologicalComplex.homologyMap
        (singularChainsRepMap ℤ (actedMap act₁ act₂ hcont₁ hcont₂ f)
          (actedMap_equiv act₁ act₂ hcont₁ hcont₂ hf)) (m + 1)).hom x) =
      f.sphereDegree * sphereHomologyIso act₁ hcont₁ x := by
  let S := StdSph m; let fAct := actedMap act₁ act₂ hcont₁ hcont₂ f
  let F := forget₂ (Rep ℤ G) (ModuleCat ℤ)
  let K₁ := SRep ℤ act₁ hcont₁; let K₂ := SRep ℤ act₂ hcont₂
  let φ := singularChainsRepMap ℤ fAct (actedMap_equiv act₁ act₂ hcont₁ hcont₂ hf)
  let natIso := F.mapHomologicalComplexCompHomologyFunctorIso (ComplexShape.down ℕ) (m + 1)
  let p₁ := natIso.inv.app K₁; let p₂ := natIso.inv.app K₂
  have hNat : F.map (HomologicalComplex.homologyMap φ (m + 1)) ≫ p₂ =
      p₁ ≫ HomologicalComplex.homologyMap ((F.mapHomologicalComplex _).map φ) (m + 1) :=
    natIso.inv.naturality φ
  have hForget : ((F.mapHomologicalComplex _).map φ) ≫
      (TauCeti.singularChainsRepForget₂Iso ℤ (TopCat.of (Acted G S act₂ hcont₂)) G).hom =
      (TauCeti.singularChainsRepForget₂Iso ℤ (TopCat.of (Acted G S act₁ hcont₁)) G).hom ≫
        (TauCeti.singularChains ℤ).map fAct := by
    apply HomologicalComplex.hom_ext; intro n
    simp only [HomologicalComplex.comp_f, TauCeti.singularChainsRepForget₂Iso_hom_f]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  have hCh : (TauCeti.singularChains ℤ).map fAct ≫
      ((TauCeti.singularChains ℤ).mapIso (TopCat.isoOfHomeo (actedHomeomorph act₂ hcont₂))).hom =
      ((TauCeti.singularChains ℤ).mapIso (TopCat.isoOfHomeo (actedHomeomorph act₁ hcont₁))).hom ≫
        (TauCeti.singularChains ℤ).map (TopCat.ofHom f) := by
    simp only [Functor.mapIso_hom, ← (TauCeti.singularChains ℤ).map_comp]; congr 1
  have hF' := congrArg (HomologicalComplex.homologyMap · (m + 1)) hForget
  have hC' := congrArg (HomologicalComplex.homologyMap · (m + 1)) hCh
  rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp] at hF' hC'
  let fCh :=
    HomologicalComplex.homologyMap ((TauCeti.singularChains ℤ).map (TopCat.ofHom f)) (m + 1)
  have hIso : F.map (HomologicalComplex.homologyMap φ (m + 1)) ≫
      (actedHomologyIso act₂ hcont₂).hom = (actedHomologyIso act₁ hcont₁).hom ≫ fCh := by
    dsimp only [actedHomologyIso, Iso.trans_hom, Iso.symm_hom]
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hNat).trans
      ((Category.assoc _ _ _).trans ((congrArg (p₁ ≫ ·) ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) hF').trans ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) hC').trans (Category.assoc _ _ _).symm))))).trans
            (Category.assoc _ _ _).symm)))
  have hf_deg : fCh = f.sphereDegree • 𝟙 _ := ModuleCat.hom_ext
    (f.singularHomologyMap_eq_sphereDegree_smul (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := m + 2)))
  have h1 := ConcreteCategory.congr_hom hIso x
  rw [hf_deg, ModuleCat.comp_apply, ModuleCat.comp_apply] at h1
  change _ = ModuleCat.Hom.hom (f.sphereDegree • 𝟙 _) ((actedHomologyIso act₁ hcont₁).hom x) at h1
  rw [ModuleCat.hom_zsmul, ModuleCat.hom_id] at h1
  have h2 := congrArg (sphereStdHomologyIso m).hom h1
  change (sphereStdHomologyIso m).hom ((actedHomologyIso act₂ hcont₂).hom _) =
    (sphereStdHomologyIso m).hom (f.sphereDegree • (actedHomologyIso act₁ hcont₁).hom x) at h2
  rwa [map_zsmul, zsmul_eq_mul] at h2

private lemma homological_action_eq_sphereDegree {m : ℕ} {G : Type} [CommGroup G]
    (act : MulAction G (StdSph m)) (hcont : @ContinuousConstSMul G (StdSph m) _ act.toSMul) (g : G)
    (x : (SRep ℤ act hcont).homology (m + 1)) : ((SRep ℤ act hcont).homology (m + 1)).ρ g x =
      (⟨fun y ↦ act.smul g y, hcont.continuous_const_smul g⟩ : C(StdSph m, StdSph m)).sphereDegree •
        x := by
  let S := StdSph m; let K := SRep ℤ act hcont
  let tg : TopCat.of (Acted G S act hcont) ⟶ TopCat.of (Acted G S act hcont) :=
    TopCat.ofHom ⟨(g • ·), continuous_const_smul g⟩
  have htg : ∀ (h : G) (z : Acted G S act hcont), tg (h • z) = (MonoidHom.id G) h • tg z :=
    fun h z ↦ by change g • (h • z) = h • (g • z); rw [← mul_smul, mul_comm g h, mul_smul]
  let T := singularChainsRepMap ℤ tg htg
  have hT : ∀ n, T.f n = Rep.applyAsHom (K.X n) g := fun n ↦ by
    apply Rep.hom_ext; ext c
    change (((TauCeti.singularChains ℤ).map tg).f n).hom c = ((K.X n).applyAsHom g).hom c
    rw [Rep.applyAsHom_apply]
    exact LinearMap.congr_fun (TauCeti.singularChainsRepresentation_apply (k := ℤ)
      (E := TopCat.of (Acted G S act hcont)) n g).symm c
  obtain ⟨y, hy⟩ := (Rep.epi_iff_surjective _).mp (inferInstance : Epi (K.homologyπ (m + 1))) x
  have hcyc : (HomologicalComplex.cyclesMap T (m + 1)).hom y = (K.cycles (m + 1)).ρ g y := by
    apply (Rep.mono_iff_injective _).mp (inferInstance : Mono (K.iCycles (m + 1)))
    have hi := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i T (m + 1)) y
    change (K.iCycles (m + 1)).hom ((HomologicalComplex.cyclesMap T (m + 1)).hom y) =
      (T.f (m + 1)).hom ((K.iCycles (m + 1)).hom y) at hi
    rw [Rep.hom_comm_apply, hi, hT]; exact Rep.applyAsHom_apply g _
  have hhom : (K.homology (m + 1)).ρ g x = (HomologicalComplex.homologyMap T (m + 1)).hom x := by
    have hnat := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality T (m + 1)) y
    change (HomologicalComplex.homologyMap T (m + 1)).hom ((K.homologyπ (m + 1)).hom y) =
      (K.homologyπ (m + 1)).hom ((HomologicalComplex.cyclesMap T (m + 1)).hom y) at hnat
    rw [← hy, hnat, hcyc, Rep.hom_comm_apply]
  let fg : C(S, S) := ⟨fun z ↦ act.smul g z, hcont.continuous_const_smul g⟩
  apply (sphereHomologyIso act hcont).injective; rw [hhom, map_zsmul, zsmul_eq_mul]
  exact sphereHomologyIso_map hcont hcont fg (fun h z ↦ (act.mul_smul g h z).symm.trans
    ((congrArg (fun k ↦ act.smul k z) (mul_comm g h)).trans (act.mul_smul h g z))) x

end EquivariantChains

/-! ### 4. Core Dold congruence in `Type 0` (`finrank ℝ E ≥ 2`) -/

section DoldCore

private lemma xIso_rfl_comp {C : Type*} [Category C] [HasZeroMorphisms C] {ι : Type*}
    {c : ComplexShape ι} {K L : HomologicalComplex C c} {i j : ι}
    (h₁ : i = i) (h₂ : j = j) (f : K.X i ⟶ L.X j) :
    (K.XIsoOfEq h₁).hom ≫ f ≫ (L.XIsoOfEq h₂).hom = f := by simp

private def factorThruEpi {C : Type*} [Category C] {P X Y : C} [Projective P]
    (f : P ⟶ Y) (e : X ⟶ Y) (he : Epi e) : P ⟶ X := have : Epi e := he; Projective.factorThru f e

private lemma factorThruEpi_comp {C : Type*} [Category C] {P X Y : C} [Projective P]
    (f : P ⟶ Y) (e : X ⟶ Y) (he : Epi e) : factorThruEpi f e he ≫ e = f := by
  have : Epi e := he; exact Projective.factorThru_comp f e

private lemma zmodGen_zpowers {p : ℕ} [NeZero p] (x : ZModG p) :
    x ∈ Subgroup.zpowers (Multiplicative.ofAdd (1 : ZMod p)) :=
  ⟨(x.toAdd.val : ℤ), Multiplicative.toAdd.injective (by simp)⟩

private abbrev zmodGen (p : ℕ) : ZModG p := Multiplicative.ofAdd (1 : ZMod p)

private abbrev zmodRes (k : Type) [CommRing k] (p : ℕ) [NeZero p] :=
  Rep.FiniteCyclicGroup.resolution k (zmodGen p) zmodGen_zpowers

private instance instPathConnectedSpaceActedSphere {m : ℕ} {G : Type*} [Group G]
    (act : MulAction G (StdSph m)) (hcont : @ContinuousConstSMul G (StdSph m) _ act.toSMul) :
    PathConnectedSpace (Acted G (StdSph m) act hcont) :=
  let _ := sphere_pathConnected m; (actedHomeomorph act hcont).symm.pathConnectedSpace

private lemma sphere_singularChainsRep_exact {m : ℕ} {G : Type} [Group G]
    (act : MulAction G (StdSph m)) (hcont : @ContinuousConstSMul G (StdSph m) _ act.toSMul)
    {r : ℕ} (hr : r < m) : let K := SRep ℤ act hcont
    (ShortComplex.mk (K.d (r + 2) (r + 1)) (K.d (r + 1) r) (K.d_comp_d _ _ _)).Exact := by
  let R₀ := ModuleCat.of.{0} ℤ ℤ; let S := StdSph m
  have hRed := TauCeti.isZero_reducedSingularHomologyFunctor_sphere_of_ne R₀ (k := r + 1)
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := m + 2)) (by omega)
  have hZeroE := (hRed.of_iso ((TauCeti.reducedSingularHomologySuccIso R₀ r).app
    (TopCat.of S)).symm).of_iso ((HomologicalComplex.homologyFunctor (ModuleCat ℤ) _
      (r + 1)).mapIso ((TauCeti.singularChains ℤ).mapIso (TopCat.isoOfHomeo
        (X := TopCat.of (Acted G S act hcont)) (Y := TopCat.of S) (actedHomeomorph act hcont))))
  exact (HomologicalComplex.exactAt_iff' _ (r + 2) (r + 1) r (by simp) (by simp)).mp
    (singularChainsRep_exactAt_of_isZero ℤ (TopCat.of (Acted G S act hcont)) G hZeroE)

private structure LiftPrefix {p : ℕ} [NeZero p] {m : ℕ} (act : MulAction (ZModG p) (StdSph m))
    (hcont : @ContinuousConstSMul (ZModG p) (StdSph m) _ act.toSMul) (n : ℕ) where
  map : (k : ℕ) → k ≤ n → ((zmodRes ℤ p).complex.X k ⟶ (SRep ℤ act hcont).X k)
  aug_comm : map 0 (Nat.zero_le _) ≫
      (TauCeti.singularChainsRepAugmentation ℤ (TopCat.of (Acted _ _ act hcont)) _).f 0 =
    (zmodRes ℤ p).π.f 0
  comm : ∀ (k : ℕ) (hk : k + 1 ≤ n), map (k + 1) hk ≫ (SRep ℤ act hcont).d (k + 1) k =
    (zmodRes ℤ p).complex.d (k + 1) k ≫ map k (Nat.le_of_succ_le hk)

private abbrev PartialLift {p : ℕ} [NeZero p] {m : ℕ} (act : MulAction (ZModG p) (StdSph m))
    (hcont : @ContinuousConstSMul (ZModG p) (StdSph m) _ act.toSMul) := LiftPrefix act hcont (m + 1)

private def buildLiftPrefix {p : ℕ} [NeZero p] {m : ℕ} (act : MulAction (ZModG p) (StdSph m))
    (hcont : @ContinuousConstSMul (ZModG p) (StdSph m) _ act.toSMul)
    (n : ℕ) (hn : n ≤ m + 1) : LiftPrefix act hcont n :=
  let G := ZModG p; let S := StdSph m; let K := SRep ℤ act hcont; let P := zmodRes ℤ p
  match n with
  | 0 =>
    have hNon : Nonempty (Acted G S act hcont) :=
      let ⟨xS, hxS⟩ := (NormedSpace.sphere_nonempty (r := 1)).mpr zero_le_one; ⟨⟨⟨xS, hxS⟩⟩⟩
    let aug := (TauCeti.singularChainsRepAugmentation ℤ (TopCat.of (Acted G S act hcont)) G).f 0
    have hEpi : Epi aug := by
      dsimp only [aug]; rw [TauCeti.singularChainsRepAugmentation_f_zero]
      exact @singularChainsRep_aug_epi ℤ _ (TopCat.of (Acted G S act hcont)) G _ _ _ hNon
    { map := fun k _ ↦ if hk0 : k = 0 then (P.complex.XIsoOfEq hk0).hom ≫
        factorThruEpi (P.π.f 0) aug hEpi ≫ (K.XIsoOfEq hk0.symm).hom else 0
      aug_comm := by rw [dite_eq_left rfl, xIso_rfl_comp]; exact factorThruEpi_comp _ _ hEpi
      comm := fun _ hk ↦ by omega }
  | 1 =>
    let pre := buildLiftPrefix act hcont 0 (Nat.zero_le _)
    let hEx := singularChainsRep_exact_zero ℤ (TopCat.of (Acted G S act hcont)) G
    let fNext := hEx.liftFromProjective (P.complex.d 1 0 ≫ pre.map 0 (le_refl 0))
      (by rw [Category.assoc, pre.aug_comm]; exact P.complex_d_comp_π_f_zero)
    { map := fun k hk ↦ if hk0 : k ≤ 0 then pre.map k hk0 else
        (P.complex.XIsoOfEq (by omega : k = 1)).hom ≫ fNext ≫ (K.XIsoOfEq (by omega : 1 = k)).hom
      aug_comm := by rw [dite_eq_left (Nat.zero_le _)]; exact pre.aug_comm
      comm := fun k hk ↦ by
        obtain rfl : k = 0 := by omega
        rw [dite_eq_right (by omega), dite_eq_left (Nat.le_refl _), xIso_rfl_comp]
        exact hEx.liftFromProjective_comp _ _ }
  | r + 2 =>
    let pre := buildLiftPrefix act hcont (r + 1) (Nat.le_of_succ_le hn)
    have hEx := sphere_singularChainsRep_exact act hcont (r := r) (by omega)
    let fNext := hEx.liftFromProjective (P.complex.d (r + 2) (r + 1) ≫
      pre.map (r + 1) (le_refl _)) (by rw [Category.assoc, pre.comm r (le_refl _),
        ← Category.assoc, P.complex.d_comp_d, zero_comp])
    { map := fun k hk ↦ if hkn : k ≤ r + 1 then pre.map k hkn else
        (P.complex.XIsoOfEq (by omega : k = r + 2)).hom ≫ fNext ≫ (K.XIsoOfEq (by omega)).hom
      aug_comm := by rw [dite_eq_left (Nat.zero_le _)]; exact pre.aug_comm
      comm := fun k hk ↦ by
        by_cases hkn : k + 1 ≤ r + 1
        · rw [dite_eq_left hkn, dite_eq_left (Nat.le_of_succ_le hkn)]; exact pre.comm k hkn
        · obtain rfl : k = r + 1 := by omega
          rw [dite_eq_right (by omega), dite_eq_left (Nat.le_refl _), xIso_rfl_comp]
          exact hEx.liftFromProjective_comp _ _ }

private def buildPartialLift {p : ℕ} [NeZero p] {m : ℕ} (act : MulAction (ZModG p) (StdSph m))
    (hcont : @ContinuousConstSMul (ZModG p) (StdSph m) _ act.toSMul) : PartialLift act hcont :=
  buildLiftPrefix act hcont (m + 1) (le_refl _)

private def partialLiftHomologyHom {p : ℕ} [NeZero p] {m : ℕ} {act : MulAction (ZModG p) (StdSph m)}
    {hcont : @ContinuousConstSMul (ZModG p) (StdSph m) _ act.toSMul} (φ : PartialLift act hcont) :
    (zmodRes ℤ p).complex.X (m + 2) ⟶ (SRep ℤ act hcont).homology (m + 1) :=
  let P := zmodRes ℤ p; let K := SRep ℤ act hcont
  have hcyc : (P.complex.d (m + 2) (m + 1) ≫ φ.map (m + 1) (le_refl _)) ≫ K.d (m + 1) m = 0 := by
    rw [Category.assoc, φ.comm m (le_refl _), ← Category.assoc, P.complex.d_comp_d, zero_comp]
  K.liftCycles (P.complex.d (m + 2) (m + 1) ≫ φ.map (m + 1) (le_refl _)) m (by simp) hcyc ≫
    K.homologyπ (m + 1)

private def partialLiftCoord {p : ℕ} [NeZero p] {m : ℕ} {act : MulAction (ZModG p) (StdSph m)}
    {hc : @ContinuousConstSMul (ZModG p) (StdSph m) _ act.toSMul} (φ : PartialLift act hc) : ℤ :=
  sphereHomologyIso act hc ((partialLiftHomologyHom φ).hom (MonoidAlgebra.single (1 : ZModG p) 1))

private structure HomotopyPrefix {p : ℕ} [NeZero p] {m : ℕ} {act : MulAction (ZModG p) (StdSph m)}
    {hcont : @ContinuousConstSMul (ZModG p) (StdSph m) _ act.toSMul}
    (ψ₁ ψ₂ : PartialLift act hcont) (n : ℕ) where
  le_m : n ≤ m
  map : (k : ℕ) → k ≤ n → ((zmodRes ℤ p).complex.X k ⟶ (SRep ℤ act hcont).X (k + 1))
  comm0 : map 0 (Nat.zero_le _) ≫ (SRep ℤ act hcont).d 1 0 =
    ψ₁.map 0 (Nat.zero_le _) - ψ₂.map 0 (Nat.zero_le _)
  commSucc : ∀ (k : ℕ) (hk : k + 1 ≤ n), map (k + 1) hk ≫ (SRep ℤ act hcont).d (k + 2) (k + 1) =
    ψ₁.map (k + 1) (Nat.le_trans hk (Nat.le_succ_of_le le_m)) -
      ψ₂.map (k + 1) (Nat.le_trans hk (Nat.le_succ_of_le le_m)) -
      (zmodRes ℤ p).complex.d (k + 1) k ≫ map k (Nat.le_of_succ_le hk)

private def buildHomotopyPrefix {p : ℕ} [NeZero p] {m : ℕ} {act : MulAction (ZModG p) (StdSph m)}
    {hcont : @ContinuousConstSMul (ZModG p) (StdSph m) _ act.toSMul}
    (ψ₁ ψ₂ : PartialLift act hcont) (n : ℕ) (hn : n ≤ m) : HomotopyPrefix ψ₁ ψ₂ n :=
  let G := ZModG p; let S := StdSph m; let K₂ := SRep ℤ act hcont; let P := zmodRes ℤ p
  match n with
  | 0 =>
    let hEx0 := singularChainsRep_exact_zero ℤ (TopCat.of (Acted G S act hcont)) G
    let h0 := hEx0.liftFromProjective (ψ₁.map 0 (Nat.zero_le _) - ψ₂.map 0 (Nat.zero_le _))
      (by rw [Preadditive.sub_comp, ψ₁.aug_comm, ψ₂.aug_comm, sub_self])
    { le_m := hn
      map := fun k _ ↦ (P.complex.XIsoOfEq (by omega : k = 0)).hom ≫ h0 ≫
        (K₂.XIsoOfEq (by omega : 1 = k + 1)).hom
      comm0 := by rw [xIso_rfl_comp]; exact hEx0.liftFromProjective_comp _ _
      commSucc := fun _ hk ↦ by omega }
  | 1 =>
    let pre := buildHomotopyPrefix ψ₁ ψ₂ 0 (Nat.zero_le _)
    have hEx := sphere_singularChainsRep_exact act hcont (r := 0) (by omega)
    let tgt := ψ₁.map 1 (by omega) - ψ₂.map 1 (by omega) - P.complex.d 1 0 ≫ pre.map 0 (le_refl 0)
    have htgt : tgt ≫ K₂.d 1 0 = 0 := by
      dsimp only [tgt]; rw [Preadditive.sub_comp, Preadditive.sub_comp, ψ₁.comm 0 (by omega),
        ψ₂.comm 0 (by omega), ← Preadditive.comp_sub, Category.assoc, pre.comm0, sub_self]
    let h1 := hEx.liftFromProjective tgt htgt
    { le_m := hn
      map := fun k hk ↦ if hk0 : k ≤ 0 then pre.map k hk0 else
        (P.complex.XIsoOfEq (by omega : k = 1)).hom ≫ h1 ≫ (K₂.XIsoOfEq (by omega)).hom
      comm0 := by rw [dite_eq_left (Nat.zero_le _)]; exact pre.comm0
      commSucc := fun k hk ↦ by
        obtain rfl : k = 0 := by omega
        rw [dite_eq_right (by omega), dite_eq_left (Nat.le_refl _), xIso_rfl_comp]
        exact hEx.liftFromProjective_comp tgt htgt }
  | r + 2 =>
    let pre := buildHomotopyPrefix ψ₁ ψ₂ (r + 1) (Nat.le_of_succ_le hn)
    have hEx := sphere_singularChainsRep_exact act hcont (r := r + 1) (by omega)
    let tgt := ψ₁.map (r + 2) (by omega) - ψ₂.map (r + 2) (by omega) -
      P.complex.d (r + 2) (r + 1) ≫ pre.map (r + 1) (le_refl _)
    have htgt : tgt ≫ K₂.d (r + 2) (r + 1) = 0 := by
      dsimp only [tgt]; rw [Preadditive.sub_comp, Preadditive.sub_comp, ψ₁.comm (r + 1) (by omega),
        ψ₂.comm (r + 1) (by omega), Category.assoc, pre.commSucc r (le_refl _),
        Preadditive.comp_sub, Preadditive.comp_sub, P.complex.d_comp_d_assoc, zero_comp, sub_zero]
      dsimp only [P]; abel
    let hNext := hEx.liftFromProjective tgt htgt
    { le_m := hn
      map := fun k hk ↦ if hkn : k ≤ r + 1 then pre.map k hkn else
        (P.complex.XIsoOfEq (by omega : k = r + 2)).hom ≫ hNext ≫ (K₂.XIsoOfEq (by omega)).hom
      comm0 := by rw [dite_eq_left (Nat.zero_le _)]; exact pre.comm0
      commSucc := fun k hk ↦ by
        by_cases hkn : k + 1 ≤ r + 1
        · rw [dite_eq_left hkn, dite_eq_left (Nat.le_of_succ_le hkn)]; exact pre.commSucc k hkn
        · obtain rfl : k = r + 1 := by omega
          rw [dite_eq_right (by omega), dite_eq_left (Nat.le_refl _), xIso_rfl_comp]
          exact hEx.liftFromProjective_comp tgt htgt }

private lemma cyclicRes_d_aux {k G : Type} [CommRing k] [CommGroup G] [Fintype G]
    (g₀ : G) (hg₀ : ∀ x, x ∈ Subgroup.zpowers g₀) {n : ℕ} (e : Rep.leftRegular k G) :
    ((Rep.FiniteCyclicGroup.resolution k g₀ hg₀).complex.d (n + 1) n).hom e =
      if Even (n + 1) then ∑ g : G, (Rep.leftRegular k G).ρ g e
      else (Rep.leftRegular k G).ρ g₀ e - e := by
  let A := Rep.leftRegular k G
  have hd := HomologicalComplex.alternatingConst_d A (φ := A.norm.asHom)
    (ψ := A.applyAsHom g₀ - 𝟙 A) (by ext; simp [Rep.sub_hom, Rep.applyAsHom, Rep.norm])
    (by ext; simp [Rep.sub_hom, Rep.norm, Rep.applyAsHom])
    (fun _ _ ↦ ComplexShape.down_nat_odd_add) (n + 1) n
  have he := ConcreteCategory.congr_hom (hd.trans (ite_eq_left_iff.mpr
    fun (h : ¬(ComplexShape.down ℕ).Rel (n + 1) n) ↦ absurd rfl h))
    (show ((Rep.FiniteCyclicGroup.chainComplexFunctor k g₀).obj A).X (n + 1) from e)
  refine he.trans ?_; split_ifs
  · change A.norm.asHom.hom e = _; rw [Rep.norm_apply]
    simp only [Representation.norm, LinearMap.coe_sum, Finset.sum_apply]; rfl
  · change (A.applyAsHom g₀ - 𝟙 A).hom e = _; rw [Rep.sub_hom]
    change (Rep.Hom.hom (A.applyAsHom g₀)) e - (Rep.Hom.hom (𝟙 A)) e = _
    rw [Rep.applyAsHom_apply]; rfl

private lemma cyclicRes_d_even {k G : Type} [CommRing k] [CommGroup G] [Fintype G]
    (g₀ : G) (hg₀ : ∀ x, x ∈ Subgroup.zpowers g₀) {n : ℕ} (hn : Even (n + 1))
    (e : Rep.leftRegular k G) :
    ((Rep.FiniteCyclicGroup.resolution k g₀ hg₀).complex.d (n + 1) n).hom e =
      ∑ g : G, (Rep.leftRegular k G).ρ g e :=
  (cyclicRes_d_aux g₀ hg₀ e).trans (ite_eq_left_iff.mpr fun h ↦ absurd hn h)

private lemma cyclicRes_d_odd {k G : Type} [CommRing k] [CommGroup G] [Fintype G]
    (g₀ : G) (hg₀ : ∀ x, x ∈ Subgroup.zpowers g₀) {n : ℕ} (hn : ¬Even (n + 1))
    (e : Rep.leftRegular k G) :
    ((Rep.FiniteCyclicGroup.resolution k g₀ hg₀).complex.d (n + 1) n).hom e =
      (Rep.leftRegular k G).ρ g₀ e - e :=
  (cyclicRes_d_aux g₀ hg₀ e).trans (ite_eq_right_iff.mpr fun h ↦ absurd h hn)

private lemma partialLiftCoord_modEq {p : ℕ} [NeZero p] (hp : 1 < p) {m : ℕ}
    {act₁ act₂ : MulAction (ZModG p) (StdSph m)}
    (hcont₁ : @ContinuousConstSMul (ZModG p) (StdSph m) _ act₁.toSMul)
    (hcont₂ : @ContinuousConstSMul (ZModG p) (StdSph m) _ act₂.toSMul)
    (hfree₂ : ∀ g : ZModG p, g ≠ 1 → ∀ x : StdSph m, act₂.smul g x ≠ x)
    (f : C(StdSph m, StdSph m)) (hf : ∀ g x, f (act₁.smul g x) = act₂.smul g (f x))
    (φ₁ : PartialLift act₁ hcont₁) (φ₂ : PartialLift act₂ hcont₂) :
    f.sphereDegree * partialLiftCoord φ₁ ≡ partialLiftCoord φ₂ [ZMOD p] := by
  let G := Multiplicative (ZMod p); let S := StdSph m; let g₀ : G := Multiplicative.ofAdd 1
  let P := Rep.FiniteCyclicGroup.resolution ℤ g₀ zmodGen_zpowers
  let K₁ := SRep ℤ act₁ hcont₁; let K₂ := SRep ℤ act₂ hcont₂
  let fRep := singularChainsRepMap ℤ (actedMap act₁ act₂ hcont₁ hcont₂ f)
    (actedMap_equiv act₁ act₂ hcont₁ hcont₂ hf)
  let ψ₁ : PartialLift act₂ hcont₂ :=
    { map := fun k hk ↦ φ₁.map k hk ≫ fRep.f k
      aug_comm := (Category.assoc _ _ _).trans ((congrArg (φ₁.map 0 _ ≫ ·)
        (singularChainsRepMap_f_zero_comp_aug ℤ _ _)).trans φ₁.aug_comm)
      comm := fun k hk ↦ by
        rw [Category.assoc, fRep.comm (k + 1) k, ← Category.assoc, φ₁.comm k hk, Category.assoc] }
  let dm := P.complex.d (m + 2) (m + 1)
  have hcyc (act : MulAction G S) (hc : @ContinuousConstSMul G S _ act.toSMul)
      (φ : PartialLift act hc) : (dm ≫ φ.map (m + 1) (le_refl _)) ≫ (SRep ℤ act hc).d _ m = 0 :=
    by rw [Category.assoc, φ.comm m (le_refl _), ← Category.assoc, P.complex.d_comp_d, zero_comp]
  have hCoord₁ : partialLiftCoord ψ₁ = f.sphereDegree * partialLiftCoord φ₁ := by
    have hcyc₁ := hcyc act₁ hcont₁ φ₁; have hcycψ := hcyc act₂ hcont₂ ψ₁
    have hCyc : K₂.liftCycles (dm ≫ ψ₁.map (m + 1) (le_refl _)) m (by simp) hcycψ =
        K₁.liftCycles (dm ≫ φ₁.map (m + 1) (le_refl _)) m (by simp) hcyc₁ ≫
          HomologicalComplex.cyclesMap fRep (m + 1) := by
      apply (cancel_mono (K₂.iCycles (m + 1))).1
      dsimp only [K₁, K₂]; rw [HomologicalComplex.liftCycles_i, Category.assoc,
        HomologicalComplex.cyclesMap_i,
        reassoc_of% (HomologicalComplex.liftCycles_i K₁ _ m _ hcyc₁)]
    have hNat : partialLiftHomologyHom ψ₁ =
        partialLiftHomologyHom φ₁ ≫ HomologicalComplex.homologyMap fRep (m + 1) := by
      change K₂.liftCycles _ m (by simp) hcycψ ≫ K₂.homologyπ (m + 1) = _
      rw [hCyc, Category.assoc, ← HomologicalComplex.homologyπ_naturality fRep (m + 1)]; rfl
    dsimp only [partialLiftCoord]; rw [hNat, Rep.hom_comp]
    exact sphereHomologyIso_map hcont₁ hcont₂ f hf _
  let h := buildHomotopyPrefix ψ₁ φ₂ m (le_refl m)
  let Δ := ψ₁.map (m + 1) (le_refl _) - φ₂.map (m + 1) (le_refl _) -
    P.complex.d (m + 1) m ≫ h.map m (le_refl m)
  have hΔ : Δ ≫ K₂.d (m + 1) m = 0 := by
    dsimp only [Δ]; rw [Preadditive.sub_comp, Preadditive.sub_comp, ψ₁.comm m (le_refl _),
      φ₂.comm m (le_refl _), ← Preadditive.comp_sub, Category.assoc]
    cases m with | zero => rw [h.comm0, sub_self] | succ s =>
      rw [h.commSucc s (le_refl _), Preadditive.comp_sub, Preadditive.comp_sub,
        P.complex.d_comp_d_assoc, zero_comp, sub_zero]
      dsimp only [P, ψ₁]; rw [Preadditive.comp_sub]; abel
  let δ := K₂.liftCycles Δ m (by simp) hΔ ≫ K₂.homologyπ (m + 1)
  have hDiffHom : partialLiftHomologyHom ψ₁ - partialLiftHomologyHom φ₂ = dm ≫ δ := by
    let c₁ := K₂.liftCycles (dm ≫ ψ₁.map (m + 1) (le_refl _)) m (by simp) (hcyc act₂ hcont₂ ψ₁)
    let c₂ := K₂.liftCycles (dm ≫ φ₂.map (m + 1) (le_refl _)) m (by simp) (hcyc act₂ hcont₂ φ₂)
    have hc : c₁ - c₂ = dm ≫ K₂.liftCycles Δ m (by simp) hΔ := by
      apply (cancel_mono (K₂.iCycles (m + 1))).1
      rw [Preadditive.sub_comp, HomologicalComplex.liftCycles_i, HomologicalComplex.liftCycles_i,
        Category.assoc, HomologicalComplex.liftCycles_i]; dsimp only [Δ]
      rw [Preadditive.comp_sub, Preadditive.comp_sub, P.complex.d_comp_d_assoc, zero_comp, sub_zero]
    rw [show partialLiftHomologyHom ψ₁ - partialLiftHomologyHom φ₂ =
      (c₁ - c₂) ≫ K₂.homologyπ (m + 1) from (Preadditive.sub_comp _ _ _).symm, hc, Category.assoc]
  let e : Rep.leftRegular ℤ G := MonoidAlgebra.single (1 : G) (1 : ℤ)
  let δ' : Rep.leftRegular ℤ G ⟶ K₂.homology (m + 1) := δ; let d₀ := dm.hom e
  have hdvd : (p : ℤ) ∣ partialLiftCoord ψ₁ - partialLiftCoord φ₂ := by
    dsimp only [partialLiftCoord]
    rw [← map_sub, show (partialLiftHomologyHom ψ₁).hom (MonoidAlgebra.single (1 : G) 1) -
        (partialLiftHomologyHom φ₂).hom (MonoidAlgebra.single (1 : G) 1) = δ'.hom d₀ from
      congrArg (fun φ ↦ Rep.Hom.hom φ e) hDiffHom]
    by_cases heven : Even (m + 2)
    · have hterm (g : G) : (K₂.homology (m + 1)).ρ g (δ'.hom e) = δ'.hom e := by
        rcases eq_or_ne g 1 with rfl | hg; · simp
        · rw [homological_action_eq_sphereDegree act₂ hcont₂ g (δ'.hom e),
            (sphereDegree_eq_of_forall_ne (hfree₂ g hg)).trans (by rw [finrank_euclideanSpace_fin]),
            heven.neg_one_pow, one_zsmul]
      have hcard : (Fintype.card G : ℤ) = p := by
        dsimp only [G]; rw [Fintype.card_multiplicative, ZMod.card]
      rw [show d₀ = ∑ g : G, (Rep.leftRegular ℤ G).ρ g e from
        cyclicRes_d_even g₀ zmodGen_zpowers heven e, map_sum]
      simp_rw [Rep.hom_comm_apply δ', hterm]
      rw [Finset.sum_const, Finset.card_univ, map_nsmul, nsmul_eq_mul, hcard]
      exact ⟨sphereHomologyIso act₂ hcont₂ (δ'.hom e), rfl⟩
    · have hodd : Odd (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 2)))) := by
        rw [finrank_euclideanSpace_fin]; exact Nat.not_even_iff_odd.mp heven
      have hle2 :=
        @TauCeti.natCard_le_two_of_odd_finrank_of_smul_ne G _ _ _ _ _ _ act₂ hcont₂ hodd hfree₂
      have hc : Nat.card G = p := by
        dsimp only [G]; rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
      have hp2 : p = 2 := by omega
      have hg₀ : g₀ ≠ 1 := fun h1 ↦
        let _ : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr (by omega)
        one_ne_zero (congrArg (fun x : Multiplicative (ZMod p) ↦ x.toAdd) h1)
      have hact : (K₂.homology (m + 1)).ρ g₀ (δ'.hom e) - δ'.hom e = (-2 : ℤ) • δ'.hom e := by
        rw [homological_action_eq_sphereDegree act₂ hcont₂ g₀ (δ'.hom e),
          sphereDegree_eq_of_forall_ne (hfree₂ g₀ hg₀), finrank_euclideanSpace_fin,
          (Nat.not_even_iff_odd.mp heven).neg_one_pow]; abel
      rw [show d₀ = (Rep.leftRegular ℤ G).ρ g₀ e - e from
        cyclicRes_d_odd g₀ zmodGen_zpowers heven e, map_sub, Rep.hom_comm_apply, hact,
        map_zsmul, show (p : ℤ) = 2 by exact_mod_cast hp2, zsmul_eq_mul]
      exact ⟨-(sphereHomologyIso act₂ hcont₂ (δ'.hom e)), by ring⟩
  exact (Int.modEq_iff_dvd.mpr (by simpa [dvd_neg, sub_neg_eq_add, hCoord₁] using hdvd)).symm

private def redChain (X : TopCat.{0}) (q k : ℕ) :
    ((TauCeti.singularChains ℤ).obj X).X k →ₗ[ℤ] ((TauCeti.singularChains (ZMod q)).obj X).X k :=
  TauCeti.chainsDesc fun σ ↦ TauCeti.simplexChain σ (1 : ZMod q)

private lemma redChain_simplexChain (X : TopCat.{0}) (q k : ℕ)
    (σ : (TopCat.toSSet.obj X) _⦋k⦌) (a : ℤ) :
    redChain X q k (TauCeti.simplexChain σ a) = TauCeti.simplexChain σ (a : ZMod q) := by
  have h2 := Int.cast_smul_eq_zsmul ℤ a (TauCeti.simplexChain σ (1 : ℤ)); rw [Int.cast_id] at h2
  rw [TauCeti.simplexChain_eq_smul, h2, map_zsmul, redChain, TauCeti.chainsDesc_simplexChain_one,
    ← Int.cast_smul_eq_zsmul (ZMod q), ← TauCeti.simplexChain_eq_smul]

private lemma redChain_d (X : TopCat.{0}) (q k : ℕ)
    (x : ((TauCeti.singularChains ℤ).obj X).X (k + 1)) :
    redChain X q k (((TauCeti.singularChains ℤ).obj X).d (k + 1) k x) =
      ((TauCeti.singularChains (ZMod q)).obj X).d (k + 1) k (redChain X q (k + 1) x) :=
  LinearMap.congr_fun (TauCeti.singularChains_linearMap_ext
    (L := (redChain X q k).comp (((TauCeti.singularChains ℤ).obj X).d (k + 1) k).hom)
    (L' := ((((TauCeti.singularChains (ZMod q)).obj X).d (k + 1) k).hom.restrictScalars ℤ).comp
      (redChain X q (k + 1))) fun σ ↦ by
    change redChain X q k ((((TauCeti.singularChains ℤ).obj X).d (k + 1) k) _) =
      (((TauCeti.singularChains (ZMod q)).obj X).d (k + 1) k) (redChain X q (k + 1) _)
    rw [TauCeti.singularChains_d_simplexChain, map_sum, redChain_simplexChain, Int.cast_one,
      TauCeti.singularChains_d_simplexChain]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_zsmul, redChain_simplexChain, Int.cast_one,
      ← Int.cast_smul_eq_zsmul (ZMod q), Int.cast_pow, Int.cast_neg, Int.cast_one]) x

private lemma redChain_aug (X : TopCat.{0}) (q : ℕ) (x : ((TauCeti.singularChains ℤ).obj X).X 0) :
    TauCeti.singularAugment (ZMod q) X (redChain X q 0 x) =
      (TauCeti.singularAugment ℤ X x : ZMod q) :=
  LinearMap.congr_fun (TauCeti.singularChains_linearMap_ext
    (L := ((TauCeti.singularAugment (ZMod q) X).restrictScalars ℤ).comp (redChain X q 0))
    (L' := (Int.castAddHom (ZMod q)).toIntLinearMap.comp (TauCeti.singularAugment ℤ X)) fun σ ↦ by
    change TauCeti.singularAugment (ZMod q) X (redChain X q 0 (TauCeti.simplexChain σ 1)) =
      (Int.castAddHom (ZMod q)).toIntLinearMap
        (TauCeti.singularAugment ℤ X (TauCeti.simplexChain σ 1))
    rw [redChain_simplexChain, Int.cast_one, TauCeti.singularAugment_simplexChain,
      TauCeti.singularAugment_simplexChain]; simp) x

private lemma redChain_rep (E : TopCat.{0}) (G : Type) [Monoid G] [MulAction G E]
    [ContinuousConstSMul G E] (q k : ℕ) (g : G) (x : ((TauCeti.singularChains ℤ).obj E).X k) :
    redChain E q k ((TauCeti.singularChainsRepresentation ℤ E G k g) x) =
      TauCeti.singularChainsRepresentation (ZMod q) E G k g (redChain E q k x) :=
  LinearMap.congr_fun (TauCeti.singularChains_linearMap_ext
    (L := (redChain E q k).comp (TauCeti.singularChainsRepresentation ℤ E G k g))
    (L' := ((TauCeti.singularChainsRepresentation (ZMod q) E G k g).restrictScalars ℤ).comp
      (redChain E q k)) fun σ ↦ by
    change redChain E q k ((TauCeti.singularChainsRepresentation ℤ E G k g) _) = _
    simp [TauCeti.singularChainsRepresentation_simplexChain, redChain_simplexChain]) x

private lemma redChain_zsmul_eq_zero (X : TopCat.{0}) (q k : ℕ)
    (x : ((TauCeti.singularChains ℤ).obj X).X k) : redChain X q k ((q : ℤ) • x) = 0 := by
  rw [map_zsmul, natCast_zsmul, ← Nat.cast_smul_eq_nsmul (ZMod q) q _, ZMod.natCast_self, zero_smul]

private lemma leftRegular_hom_ext {k G : Type} [CommRing k] [Group G] {A : Rep k G}
    {f g : Rep.leftRegular k G ⟶ A} (h : f.hom (MonoidAlgebra.single (1 : G) (1 : k)) =
      g.hom (MonoidAlgebra.single (1 : G) (1 : k))) : f = g :=
  Rep.hom_ext <| Representation.IntertwiningMap.ext <| MonoidAlgebra.lhom_ext'
    (R := k) (S := k) (M := G) (N := A) fun a ↦ LinearMap.ext_ring <| by
      have h1 : MonoidAlgebra.single a (1 : k) =
          (Rep.leftRegular k G).ρ a (MonoidAlgebra.single (1 : G) (1 : k)) := by
        simp [Rep.leftRegular, Representation.ofMulAction_def]
      change f.hom (MonoidAlgebra.single a 1) = g.hom (MonoidAlgebra.single a 1)
      rw [h1, Rep.hom_comm_apply, Rep.hom_comm_apply, h]

private lemma cyclicRes_pi_single (k : Type) [CommRing k] {G : Type} [CommGroup G] [Fintype G]
    (g₀ : G) (hg₀ : ∀ x, x ∈ Subgroup.zpowers g₀) :
    ((Rep.FiniteCyclicGroup.resolution k g₀ hg₀).π.f 0).hom
      (MonoidAlgebra.single (1 : G) (1 : k)) = (1 : k) := by
  change (Rep.leftRegularHom (Rep.trivial k G k) (1 : k)).hom (MonoidAlgebra.single 1 1) = (1 : k)
  rw [Rep.leftRegularHom_hom_single, Rep.trivial_ρ_apply, one_smul]

private lemma not_dvd_partialLiftCoord {p q : ℕ} [NeZero p] (hq : Nat.Prime q) (hq_dvd : q ∣ p)
    {m : ℕ} {act : MulAction (ZModG p) (StdSph m)}
    (hcont : @ContinuousConstSMul (ZModG p) (StdSph m) _ act.toSMul)
    (hfree : ∀ g : ZModG p, g ≠ 1 → ∀ x : StdSph m, act.smul g x ≠ x)
    (φ : PartialLift act hcont) : ¬ (q : ℤ) ∣ partialLiftCoord φ := by
  intro ⟨a, ha⟩; let _ : Fact (Nat.Prime q) := ⟨hq⟩; let _ : NeZero q := ⟨hq.ne_zero⟩
  let G := Multiplicative (ZMod p); let g₀ : G := Multiplicative.ofAdd (1 : ZMod p)
  let S := StdSph m; let X := TopCat.of (Acted G S act hcont)
  let _ := isCancelSMul_acted act hcont hfree
  let P := Rep.FiniteCyclicGroup.resolution ℤ g₀ zmodGen_zpowers
  let Pq := Rep.FiniteCyclicGroup.resolution (ZMod q) g₀ zmodGen_zpowers
  let K := TauCeti.singularChainsRep ℤ X G; let Kq := TauCeti.singularChainsRep (ZMod q) X G
  let eℤ (n : ℕ) : P.complex.X n := MonoidAlgebra.single (1 : G) (1 : ℤ)
  let eZq (n : ℕ) : Pq.complex.X n := MonoidAlgebra.single (1 : G) (1 : ZMod q)
  have heqH : (partialLiftHomologyHom φ).hom (eℤ (m + 2)) =
      (q : ℤ) • (sphereHomologyIso act hcont).symm a := by
    apply (sphereHomologyIso act hcont).injective; dsimp only [partialLiftCoord] at ha
    rwa [map_zsmul, LinearEquiv.apply_symm_apply, smul_eq_mul]
  obtain ⟨z₀, hz₀⟩ := (Rep.epi_iff_surjective _).mp
    (inferInstance : Epi (K.homologyπ (m + 1))) ((sphereHomologyIso act hcont).symm a)
  have hcyc : (P.complex.d (m + 2) (m + 1) ≫ φ.map (m + 1) (le_refl _)) ≫ K.d (m + 1) m = 0 :=
    by rw [Category.assoc, φ.comm m (le_refl _), ← Category.assoc, P.complex.d_comp_d, zero_comp]
  let cφ : K.cycles (m + 1) := (K.liftCycles
    (P.complex.d (m + 2) (m + 1) ≫ φ.map (m + 1) (le_refl _)) m (by simp) hcyc).hom (eℤ (m + 2))
  have hkerπ : (K.homologyπ (m + 1)).hom (cφ - (q : ℤ) • z₀) = 0 := by
    rw [map_sub, map_zsmul]; change (partialLiftHomologyHom φ).hom (eℤ (m + 2)) -
      (q : ℤ) • (K.homologyπ (m + 1)).hom z₀ = 0; rw [heqH, hz₀, sub_self]
  have hExHM : ((ShortComplex.mk (K.toCycles (m + 2) (m + 1)) (K.homologyπ (m + 1))
      (K.toCycles_comp_homologyπ (m + 2) (m + 1))).map (forget₂ (Rep ℤ G) (ModuleCat ℤ))).Exact :=
    (ShortComplex.exact_of_g_is_cokernel _ (K.homologyIsCokernel (m + 2) (j := m + 1)
      (by simp))).map_of_epi_of_preservesCokernel _ (inferInstance : Epi _) inferInstance
  obtain ⟨b, hb⟩ := (ShortComplex.moduleCat_exact_iff _).mp hExHM (cφ - (q : ℤ) • z₀) hkerπ
  let b' : ((TauCeti.singularChains ℤ).obj X).X (m + 2) := b
  let xφ : ((TauCeti.singularChains ℤ).obj X).X (m + 1) :=
    (φ.map (m + 1) (le_refl _)).hom ((P.complex.d (m + 2) (m + 1)).hom (eℤ (m + 2)))
  let xz₀ : ((TauCeti.singularChains ℤ).obj X).X (m + 1) := (K.iCycles (m + 1)).hom z₀
  have hb' : ((TauCeti.singularChains ℤ).obj X).d (m + 2) (m + 1) b' = xφ - (q : ℤ) • xz₀ := by
    have hbi := congrArg (K.iCycles (m + 1)).hom hb
    change (K.toCycles (m + 2) (m + 1) ≫ K.iCycles (m + 1)).hom b = _ at hbi
    have hci : (K.iCycles (m + 1)).hom cφ = xφ := ConcreteCategory.congr_hom
      (HomologicalComplex.liftCycles_i K _ m (by simp) hcyc) (eℤ (m + 2))
    rw [K.toCycles_i] at hbi; dsimp only [K] at hbi
    rw [singularChainsRep_d_hom_apply ℤ X G (m + 1) b'] at hbi
    rw [hbi, map_sub, map_zsmul, hci]; rfl
  have hredB : redChain X q (m + 1) xφ =
      ((TauCeti.singularChains (ZMod q)).obj X).d (m + 2) (m + 1) (redChain X q (m + 2) b') := by
    have hr := congrArg (redChain X q (m + 1)) hb'
    rw [redChain_d, map_sub, redChain_zsmul_eq_zero, sub_zero] at hr; exact hr.symm
  let redHom (k : ℕ) (u : P.complex.X k ⟶ K.X k) : Pq.complex.X k ⟶ Kq.X k :=
    (Rep.leftRegularHomEquiv (Kq.X k)).symm (redChain X q k (u.hom (eℤ k)))
  have hredHom_e (k : ℕ) (u : P.complex.X k ⟶ K.X k) :
      (redHom k u).hom (eZq k) = redChain X q k (u.hom (eℤ k)) :=
    (Rep.leftRegularHomEquiv_symm_single (A := Kq.X k) _ 1).trans (by rw [map_one]; rfl)
  have hred_d_diff (k : ℕ) (u : P.complex.X k ⟶ K.X k) :
      (Pq.complex.d (k + 1) k ≫ redHom k u).hom (eZq (k + 1)) =
        redChain X q k (u.hom ((P.complex.d (k + 1) k).hom (eℤ (k + 1)))) := by
    let Lf : Rep.leftRegular (ZMod q) G →+ ((TauCeti.singularChains (ZMod q)).obj X).X k :=
      (redHom k u).hom.toLinearMap.toAddMonoidHom
    let Rf : Rep.leftRegular ℤ G →+ ((TauCeti.singularChains (ZMod q)).obj X).X k :=
      (redChain X q k).toAddMonoidHom.comp u.hom.toLinearMap.toAddMonoidHom
    let u' : Rep.leftRegular (ZMod q) G ⟶ Kq.X k := redHom k u
    let uZ : Rep.leftRegular ℤ G ⟶ K.X k := u
    have hcomm_q (g : G) : Lf ((Rep.leftRegular (ZMod q) G).ρ g (MonoidAlgebra.single 1 1)) =
        TauCeti.singularChainsRepresentation (ZMod q) X G k g (redChain X q k (u.hom (eℤ k))) :=
      by have hc := Rep.hom_comm_apply u' g (MonoidAlgebra.single 1 1)
         change Lf _ = TauCeti.singularChainsRepresentation (ZMod q) X G k g
           ((redHom k u).hom (eZq k)) at hc; rwa [hredHom_e] at hc
    have hcomm_Z (g : G) : Rf ((Rep.leftRegular ℤ G).ρ g (MonoidAlgebra.single 1 1)) =
        redChain X q k (TauCeti.singularChainsRepresentation ℤ X G k g (u.hom (eℤ k))) :=
      congrArg (redChain X q k) (Rep.hom_comm_apply uZ g (MonoidAlgebra.single 1 1))
    change Lf ((Pq.complex.d (k + 1) k).hom (MonoidAlgebra.single 1 1)) =
      Rf ((P.complex.d (k + 1) k).hom (MonoidAlgebra.single 1 1)); dsimp only [P, Pq]
    by_cases hev : Even (k + 1)
    · rw [cyclicRes_d_even g₀ zmodGen_zpowers hev _, cyclicRes_d_even g₀ zmodGen_zpowers hev _,
        map_sum, map_sum]
      exact Finset.sum_congr rfl fun g _ ↦
        (hcomm_q g).trans ((redChain_rep X G q k g _).symm.trans (hcomm_Z g).symm)
    · rw [cyclicRes_d_odd g₀ zmodGen_zpowers hev _, cyclicRes_d_odd g₀ zmodGen_zpowers hev _,
        map_sub, map_sub]
      exact congrArg₂ (· - ·) ((hcomm_q g₀).trans
        ((redChain_rep X G q k g₀ _).symm.trans (hcomm_Z g₀).symm)) (hredHom_e k u)
  have h_aug : redHom 0 (φ.map 0 (Nat.zero_le _)) ≫
      (TauCeti.singularChainsRepAugmentation (ZMod q) X G).f 0 = Pq.π.f 0 := by
    refine leftRegular_hom_ext ?_
    let c0 : ((TauCeti.singularChains ℤ).obj X).X 0 := (φ.map 0 (Nat.zero_le _)).hom (eℤ 0)
    have hcomm0 := congrArg (fun ψ ↦ ψ.hom (eℤ 0)) φ.aug_comm
    change ((TauCeti.singularChainsRepAugmentation ℤ X G).f 0).hom c0 = (P.π.f 0).hom (eℤ 0)
      at hcomm0
    rw [singularChainsRepAugmentation_hom_apply ℤ X G c0] at hcomm0
    change ((TauCeti.singularChainsRepAugmentation (ZMod q) X G).f 0).hom
        ((redHom 0 (φ.map 0 (Nat.zero_le _))).hom (eZq 0)) = (Pq.π.f 0).hom (eZq 0)
    rw [hredHom_e]
    change ((TauCeti.singularChainsRepAugmentation (ZMod q) X G).f 0).hom (redChain X q 0 c0) = _
    rw [singularChainsRepAugmentation_hom_apply (ZMod q) X G (redChain X q 0 c0)]
    change TauCeti.singularAugment (ZMod q) X (redChain X q 0 c0) = _
    rw [redChain_aug, hcomm0, cyclicRes_pi_single ℤ g₀ zmodGen_zpowers,
      cyclicRes_pi_single (ZMod q) g₀ _, Int.cast_one]
  have h_comm (k : ℕ) (hk : k + 1 ≤ m + 1) : redHom (k + 1) (φ.map (k + 1) hk) ≫ Kq.d (k + 1) k =
      Pq.complex.d (k + 1) k ≫ redHom k (φ.map k (Nat.le_of_succ_le hk)) := by
    refine leftRegular_hom_ext ?_
    let ck1 : ((TauCeti.singularChains ℤ).obj X).X (k + 1) := (φ.map (k + 1) hk).hom (eℤ (k + 1))
    have hc := congrArg (fun ψ ↦ ψ.hom (eℤ (k + 1))) (φ.comm k hk)
    change (K.d (k + 1) k).hom ck1 = _ at hc; dsimp only [K] at hc
    rw [singularChainsRep_d_hom_apply] at hc
    change (Kq.d (k + 1) k).hom ((redHom (k + 1) (φ.map (k + 1) hk)).hom (eZq (k + 1))) = _
    rw [hredHom_e, singularChainsRep_d_hom_apply]
    exact (redChain_d X q k ck1).symm.trans
      ((congrArg (redChain X q k) hc).trans (hred_d_diff k _).symm)
  let b₀ : Pq.complex.X (m + 2) ⟶ Kq.X (m + 2) :=
    (Rep.leftRegularHomEquiv (Kq.X (m + 2))).symm (redChain X q (m + 2) b')
  have hb₀_comm : b₀ ≫ Kq.d (m + 2) (m + 1) =
      Pq.complex.d (m + 2) (m + 1) ≫ redHom (m + 1) (φ.map (m + 1) (le_refl _)) := by
    refine leftRegular_hom_ext ?_
    have hb0e : b₀.hom (eZq (m + 2)) = redChain X q (m + 2) b' :=
      (Rep.leftRegularHomEquiv_symm_single (A := Kq.X (m + 2)) _ 1).trans (by rw [map_one]; rfl)
    change (Kq.d (m + 2) (m + 1)).hom (b₀.hom (eZq (m + 2))) = _
    rw [hb0e, singularChainsRep_d_hom_apply, ← hredB]
    exact (hred_d_diff (m + 1) (φ.map (m + 1) (le_refl _))).symm
  let preMap (k : ℕ) (hk : k ≤ m + 2) : Pq.complex.X k ⟶ Kq.X k :=
    if hk1 : k ≤ m + 1 then redHom k (φ.map k hk1) else
      (Pq.complex.XIsoOfEq (by omega : k = m + 2)).hom ≫ b₀ ≫ (Kq.XIsoOfEq (by omega)).hom
  have preComm (k : ℕ) (hk : k + 1 ≤ m + 2) : preMap (k + 1) hk ≫ Kq.d (k + 1) k =
      Pq.complex.d (k + 1) k ≫ preMap k (Nat.le_of_succ_le hk) := by
    by_cases hk1 : k + 1 ≤ m + 1
    · dsimp only [preMap]; rw [dite_eq_left hk1, dite_eq_left (Nat.le_of_succ_le hk1)]
      exact h_comm k hk1
    · obtain rfl : k = m + 1 := by omega
      dsimp only [preMap]; rw [dite_eq_right (by omega), dite_eq_left (le_refl _), xIso_rfl_comp]
      exact hb₀_comm
  let eS := actedHomeomorph (α := S) act hcont
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 2))) = (m + 1) + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have hKq_exact (k : ℕ) (hk : m + 1 ≤ k) :
      (ShortComplex.mk (Kq.d (k + 2) (k + 1)) (Kq.d (k + 1) k) (Kq.d_comp_d _ _ _)).Exact :=
    (HomologicalComplex.exactAt_iff' _ (k + 2) (k + 1) k (by simp) (by simp)).mp
      (singularChainsRep_exactAt_of_isZero (ZMod q) X G
        ((TauCeti.isZero_singularHomology_of_compactSpace (M := S)
          (E := EuclideanSpace ℝ (Fin (m + 1))) (ModuleCat.of (ZMod q) (ZMod q))
          (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := m + 1)) (k := k + 1) (by omega)).of_iso
            ((HomologicalComplex.homologyFunctor (ModuleCat (ZMod q)) _ (k + 1)).mapIso
              ((TauCeti.singularChains (ZMod q)).mapIso (TopCat.isoOfHomeo eS)))))
  let extendAux : (n : ℕ) → Σ' (fₙ : Pq.complex.X n ⟶ Kq.X n)
      (fₙ₁ : Pq.complex.X (n + 1) ⟶ Kq.X (n + 1)),
      fₙ₁ ≫ Kq.d (n + 1) n = Pq.complex.d (n + 1) n ≫ fₙ :=
    Nat.rec ⟨preMap 0 (by omega), preMap 1 (by omega), preComm 0 (by omega)⟩ fun r prev ↦
      if hr : r + 2 ≤ m + 2 then ⟨preMap (r + 1) (by omega), preMap (r + 2) hr, preComm (r + 1) hr⟩
      else let hEx := hKq_exact r (by omega); let tgt := Pq.complex.d (r + 2) (r + 1) ≫ prev.2.1
        have htgt : tgt ≫ Kq.d (r + 1) r = 0 := by dsimp only [tgt]; rw [Category.assoc, prev.2.2,
          ← Category.assoc, Pq.complex.d_comp_d, zero_comp]
        ⟨prev.2.1, hEx.liftFromProjective tgt htgt, hEx.liftFromProjective_comp tgt htgt⟩
  have hextend_step (n : ℕ) : (extendAux (n + 1)).1 = (extendAux n).2.1 := by
    by_cases hn2 : n + 2 ≤ m + 2
    · dsimp only [extendAux]; rw [dite_eq_left hn2]
      cases n with | zero => rfl | succ s => dsimp only; rw [dite_eq_left (by omega)]
    · dsimp only [extendAux]; rw [dite_eq_right hn2]
  let Φbar : Pq.complex ⟶ Kq :=
    { f n := (extendAux n).1
      comm' i j (hij : j + 1 = i) := by subst hij; rw [hextend_step j]; exact (extendAux j).2.2 }
  let augq := TauCeti.singularChainsRepAugmentation (ZMod q) X G
  have hΦ_aug : Φbar ≫ augq = Pq.π := (ChainComplex.toSingle₀Equiv _ _).injective <| Subtype.ext <|
    by change preMap 0 (Nat.zero_le _) ≫ augq.f 0 = Pq.π.f 0; dsimp only [preMap]
       rw [dite_eq_left (Nat.zero_le _)]; exact h_aug
  let Ψ0 : Kq.X 0 ⟶ Pq.complex.X 0 := factorThruEpi (augq.f 0) (Pq.π.f 0) inferInstance
  let Ψ : Kq ⟶ Pq.complex := ChainComplex.mkHom Kq Pq.complex Ψ0
    (Pq.exact₀.liftFromProjective (Kq.d 1 0 ≫ Ψ0) (by
      rw [Category.assoc, factorThruEpi_comp]; exact singularChainsRep_d_comp_aug (ZMod q) X G))
    (Pq.exact₀.liftFromProjective_comp _ _) fun n ⟨g, g', w⟩ ↦
      ⟨(Pq.exact_succ n).liftFromProjective (Kq.d (n + 2) (n + 1) ≫ g') (by
          rw [Category.assoc, w, ← Category.assoc, Kq.d_comp_d, zero_comp]),
        (Pq.exact_succ n).liftFromProjective_comp _ _⟩
  have hΨ_aug : Ψ ≫ Pq.π = augq := (ChainComplex.toSingle₀Equiv _ _).injective <| Subtype.ext <|
    by change Ψ.f 0 ≫ Pq.π.f 0 = augq.f 0; rw [ChainComplex.mkHom_f_0, factorThruEpi_comp]
  let htpy : _root_.Homotopy (Φbar ≫ Ψ) (𝟙 Pq.complex) :=
    Pq.liftHomotopy (𝟙 (Rep.trivial (ZMod q) G (ZMod q))) (Φbar ≫ Ψ) (𝟙 Pq.complex)
      (by rw [Category.assoc, hΨ_aug, hΦ_aug, CategoryTheory.Functor.map_id, Category.comp_id])
      (by rw [Category.id_comp, CategoryTheory.Functor.map_id, Category.comp_id])
  let A := Rep.trivial (ZMod q) G (ZMod q); let F := (Rep.coinvariantsTensor (ZMod q) G).obj A
  let FC := F.mapHomologicalComplex (ComplexShape.down ℕ)
  have hret : HomologicalComplex.homologyMap (FC.map Φbar) (m + 2) ≫
      HomologicalComplex.homologyMap (FC.map Ψ) (m + 2) =
      𝟙 ((Pq.complex.coinvariantsTensorObj A).homology (m + 2)) := by
    have hcomp := (F.mapHomotopy htpy).homologyMap_eq (m + 2)
    rwa [FC.map_comp, HomologicalComplex.homologyMap_comp, FC.map_id,
      HomologicalComplex.homologyMap_id] at hcomp
  let _ := (isClosed_sphere : IsClosed (StdSph m)).locallyCompactSpace
  let _ := eS.symm.t2Space; let _ := eS.symm.compactSpace
  let _ := eS.isClosedEmbedding.locallyCompactSpace
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) (Acted G S act hcont) :=
    eS.symm.chartedSpace
  let Q := MulAction.orbitRel.Quotient G (Acted G S act hcont)
  have hCov : IsQuotientCoveringMap (TopCat.ofHom (X := X) (Y := TopCat.of Q)
      ⟨Quotient.mk _, continuous_quotient_mk'⟩) G :=
    isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
  let _ : T2Space Q := t2Space_of_properlyDiscontinuousSMul_of_t2Space
  let _ : CompactSpace Q := Quotient.compactSpace
  have hZeroQ : IsZero (((TauCeti.singularChains (ZMod q)).obj (TopCat.of Q)).homology (m + 2)) :=
    TauCeti.isZero_singularHomology_of_compactSpace (M := Q) (E := EuclideanSpace ℝ (Fin (m + 1)))
      (ModuleCat.of (ZMod q) (ZMod q)) (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := m + 1)) (by omega)
  have hZeroKq : IsZero ((FC.obj Kq).homology (m + 2)) :=
    hZeroQ.of_iso ((HomologicalComplex.homologyFunctor (ModuleCat (ZMod q)) _ (m + 2)).mapIso
      (hCov.singularChainsRepCoinvariantsTensorIso (ZMod q)))
  have hZeroPq : IsZero ((Pq.complex.coinvariantsTensorObj A).homology (m + 2)) := by
    rw [Limits.IsZero.iff_id_eq_zero, ← hret,
      hZeroKq.eq_of_tgt (HomologicalComplex.homologyMap (FC.map Φbar) (m + 2)) 0, zero_comp]
  have hSub : Subsingleton (_root_.groupHomology A (m + 2)) :=
    ModuleCat.isZero_iff_subsingleton.mp (hZeroPq.of_iso (_root_.groupHomologyIso A (m + 2) Pq))
  have hcard : (Nat.card G : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr <| by
    dsimp only [G]; rwa [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  by_cases hev : Even (m + 2)
  · let eGH := Rep.FiniteCyclicGroup.groupHomologyTrivialLinearEquivEven (ZMod q) (ZMod q)
      g₀ zmodGen_zpowers (m + 2) hev
    let x1 : Submodule.torsionBy (ZMod q) (ZMod q) (Nat.card G : ZMod q) :=
      ⟨(1 : ZMod q), by rw [Submodule.mem_torsionBy_iff, hcard, zero_smul]⟩
    exact one_ne_zero (congrArg Subtype.val ((eGH.apply_symm_apply x1).symm.trans
      ((congrArg eGH (@Subsingleton.elim _ hSub (eGH.symm x1) 0)).trans (map_zero eGH))))
  · let eGH := Rep.FiniteCyclicGroup.groupHomologyTrivialLinearEquivOdd (ZMod q) (ZMod q)
      g₀ zmodGen_zpowers (m + 2) (Nat.not_even_iff_odd.mp hev)
    let x1 : QuotSMulTop (Nat.card G : ZMod q) (ZMod q) := Submodule.Quotient.mk 1
    have hmem : (1 : ZMod q) ∈ (Nat.card G : ZMod q) • (⊤ : Submodule (ZMod q) (ZMod q)) :=
      (Submodule.Quotient.mk_eq_zero _).mp ((eGH.apply_symm_apply x1).symm.trans
        ((congrArg eGH (@Subsingleton.elim _ hSub (eGH.symm x1) 0)).trans (map_zero eGH)))
    rw [hcard, zero_smul, Submodule.zero_eq_bot, Submodule.mem_bot] at hmem; exact one_ne_zero hmem

private lemma isUnit_partialLiftCoord {p : ℕ} [NeZero p] {m : ℕ}
    {act : MulAction (ZModG p) (StdSph m)}
    (hcont : @ContinuousConstSMul (ZModG p) (StdSph m) _ act.toSMul)
    (hfree : ∀ g : ZModG p, g ≠ 1 → ∀ x : StdSph m, act.smul g x ≠ x)
    (φ : PartialLift act hcont) : IsUnit (partialLiftCoord φ : ZMod p) := by
  let z : ZMod p := (partialLiftCoord φ : ZMod p)
  have hz : (z.val : ZMod p) = (partialLiftCoord φ : ZMod p) := ZMod.natCast_zmod_val z
  rw [← hz, ZMod.isUnit_iff_coprime]
  refine Nat.coprime_of_dvd fun q hq hqz hqp ↦ not_dvd_partialLiftCoord hq hqp hcont hfree φ ?_
  have hsub : (p : ℤ) ∣ partialLiftCoord φ - z.val := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast, hz, sub_self]
  exact sub_add_cancel (partialLiftCoord φ) (z.val : ℤ) ▸ Int.dvd_add
    (dvd_trans (Int.natCast_dvd_natCast.mpr hqp) hsub) (Int.natCast_dvd_natCast.mpr hqz)

private lemma dold_core_euclidean {p : ℕ} [NeZero p] {m : ℕ}
    (act₁ act₂ : MulAction (ZModG p) (StdSph m))
    (hcont₁ : @ContinuousConstSMul (ZModG p) (StdSph m) _ act₁.toSMul)
    (hcont₂ : @ContinuousConstSMul (ZModG p) (StdSph m) _ act₂.toSMul)
    (hfree₁ : ∀ g : ZModG p, g ≠ 1 → ∀ x : StdSph m, act₁.smul g x ≠ x)
    (hfree₂ : ∀ g : ZModG p, g ≠ 1 → ∀ x : StdSph m, act₂.smul g x ≠ x)
    (f : C(StdSph m, StdSph m)) (hf : ∀ g x, f (act₁.smul g x) = act₂.smul g (f x)) :
    IsUnit (f.sphereDegree : ZMod p) ∧ (act₁ = act₂ → f.sphereDegree ≡ 1 [ZMOD p]) := by
  by_cases hp1 : p = 1
  · subst hp1
    exact ⟨Subsingleton.elim (f.sphereDegree : ZMod 1) 1 ▸ isUnit_one, fun _ ↦ Int.modEq_one⟩
  · have hp : 1 < p := Nat.lt_of_le_of_ne (NeZero.pos p) (Ne.symm hp1)
    let φ₁ := buildPartialLift act₁ hcont₁; let φ₂ := buildPartialLift act₂ hcont₂
    have heqZ : ((f.sphereDegree : ZMod p) * partialLiftCoord φ₁) = partialLiftCoord φ₂ :=
      (Int.cast_mul _ _).symm.trans ((ZMod.intCast_eq_intCast_iff _ _ p).mpr
        (partialLiftCoord_modEq hp hcont₁ hcont₂ hfree₂ f hf φ₁ φ₂))
    refine ⟨(IsUnit.mul_iff.mp (heqZ ▸ isUnit_partialLiftCoord hcont₂ hfree₂ φ₂)).1, ?_⟩
    rintro rfl
    exact (ZMod.intCast_eq_intCast_iff f.sphereDegree 1 p).mp <|
      (isUnit_partialLiftCoord hcont₁ hfree₁ φ₁).mul_right_cancel <| by
        rw [Int.cast_one, one_mul, ← Int.cast_mul]
        exact (ZMod.intCast_eq_intCast_iff _ _ p).mpr
          (partialLiftCoord_modEq hp hcont₁ hcont₁ hfree₁ f hf φ₁ φ₁)

end DoldCore

/-! ### 5. Main public theorems across all universes and dimensions -/

section MainTheorems

@[instance_reducible]
private def conjAction {G α β : Type*} [Group G] [TopologicalSpace α] [TopologicalSpace β]
    (e : α ≃ₜ β) (act : MulAction G β) : MulAction G α where
  smul g x := e.symm (act.smul g (e x))
  one_smul x := (congrArg e.symm (act.one_smul (e x))).trans (e.symm_apply_apply x)
  mul_smul g₁ g₂ x := by
    let _ := act; change e.symm ((g₁ * g₂) • e x) = e.symm (g₁ • (e (e.symm (g₂ • e x))))
    rw [e.apply_symm_apply, mul_smul]

private lemma dold_core_general {p : ℕ} [NeZero p] {E : Type w} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    (act₁ act₂ : MulAction (ZModG p) (sphere (0 : E) 1))
    (hcont₁ : @ContinuousConstSMul (ZModG p) (sphere (0 : E) 1) _ act₁.toSMul)
    (hcont₂ : @ContinuousConstSMul (ZModG p) (sphere (0 : E) 1) _ act₂.toSMul)
    (hfree₁ : ∀ g : ZModG p, g ≠ 1 → ∀ x : sphere (0 : E) 1, act₁.smul g x ≠ x)
    (hfree₂ : ∀ g : ZModG p, g ≠ 1 → ∀ x : sphere (0 : E) 1, act₂.smul g x ≠ x)
    (f : C(sphere (0 : E) 1, sphere (0 : E) 1))
    (hf : ∀ g x, f (act₁.smul g x) = act₂.smul g (f x)) :
    IsUnit (f.sphereDegree : ZMod p) ∧ (act₁ = act₂ → f.sphereDegree ≡ 1 [ZMOD p]) := by
  rcases Nat.eq_or_lt_of_le (Module.finrank_pos (R := ℝ) (M := E)) with h1 | hgt
  · exact sphereDegree_zmod_zeroDim h1.symm act₁ act₂ hfree₁ hfree₂ f hf
  · obtain ⟨m, hm⟩ : ∃ m, Module.finrank ℝ E = m + 2 := ⟨Module.finrank ℝ E - 2, by omega⟩
    let h₁ := uliftEuclideanSphereHomeomorph.{w} (m + 2)
    let h₂ := TauCeti.sphereHomeomorphOfFinrankEq
      ((TauCeti.finrank_euclideanSpace_ulift_fin.{w} (m + 2)).trans hm.symm)
    let h : StdSph m ≃ₜ sphere (0 : E) 1 := h₁.trans h₂
    let f₀ : C(StdSph m, StdSph m) :=
      ContinuousMap.comp ⟨h.symm, h.symm.continuous⟩ (f.comp ⟨h, h.continuous⟩)
    let f₁ : C(sphere (0 : EuclideanSpace ℝ (ULift.{w} (Fin (m + 2)))) 1, _) :=
      ContinuousMap.comp ⟨h₁, h₁.continuous⟩ (f₀.comp ⟨h₁.symm, h₁.symm.continuous⟩)
    have hconj : ContinuousMap.comp ⟨h₂, h₂.continuous⟩ (f₁.comp ⟨h₂.symm, h₂.symm.continuous⟩) =
        f := ContinuousMap.ext fun x ↦ by
      change h (h.symm (f (h (h.symm x)))) = f x; rw [h.apply_symm_apply, h.apply_symm_apply]
    have hdeg : f₀.sphereDegree = f.sphereDegree := by
      rw [← hconj, sphereDegree_conj_homeomorph, sphereDegree_conj_ulift]
    let cact₁ := conjAction h act₁; let cact₂ := conjAction h act₂
    have hcc {act : MulAction (ZModG p) (sphere (0 : E) 1)}
        (hc : @ContinuousConstSMul _ _ _ act.toSMul) :
        @ContinuousConstSMul _ _ _ (conjAction h act).toSMul :=
      @ContinuousConstSMul.mk _ _ _ (conjAction h act).toSMul fun g ↦
        h.symm.continuous.comp ((@ContinuousConstSMul.continuous_const_smul
          _ _ _ act.toSMul hc g).comp h.continuous)
    have hcf {act : MulAction (ZModG p) (sphere (0 : E) 1)}
        (hfr : ∀ g, g ≠ 1 → ∀ x, act.smul g x ≠ x) (g) (hg : g ≠ 1) (x) :
        (conjAction h act).smul g x ≠ x :=
      fun hEq ↦ hfr g hg (h x) ((h.apply_symm_apply _).symm.trans (congrArg h hEq))
    have hcf₀ : ∀ g x, f₀ (cact₁.smul g x) = cact₂.smul g (f₀ x) := fun g x ↦ by
      change h.symm (f (h (h.symm (act₁.smul g (h x))))) =
        h.symm (act₂.smul g (h (h.symm (f (h x)))))
      rw [h.apply_symm_apply, h.apply_symm_apply, hf]
    have hres := dold_core_euclidean cact₁ cact₂ (hcc hcont₁) (hcc hcont₂)
      (hcf hfree₁) (hcf hfree₂) f₀ hcf₀
    rw [hdeg] at hres; exact ⟨hres.1, fun hEq ↦ hres.2 (by subst hEq; rfl)⟩

/-- **Dold's theorem on the mapping degree of equivariant sphere self-maps (two actions).**
If `f` intertwines two free continuous actions of `Multiplicative (ZMod p)` on the unit sphere
of a nontrivial finite-dimensional real normed space `E`, then `(f.sphereDegree : ZMod p)` is a
unit. -/
theorem isUnit_zmod_sphereDegree_of_zmod_equivariant {p : ℕ} [NeZero p]
    {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    (act₁ act₂ : MulAction (Multiplicative (ZMod p)) (sphere (0 : E) 1))
    (hcont₁ : @ContinuousConstSMul (Multiplicative (ZMod p)) (sphere (0 : E) 1) _ act₁.toSMul)
    (hcont₂ : @ContinuousConstSMul (Multiplicative (ZMod p)) (sphere (0 : E) 1) _ act₂.toSMul)
    (hfree₁ : ∀ g : Multiplicative (ZMod p), g ≠ 1 → ∀ x : sphere (0 : E) 1, act₁.smul g x ≠ x)
    (hfree₂ : ∀ g : Multiplicative (ZMod p), g ≠ 1 → ∀ x : sphere (0 : E) 1, act₂.smul g x ≠ x)
    (f : C(sphere (0 : E) 1, sphere (0 : E) 1))
    (hf : ∀ (g : Multiplicative (ZMod p)) (x : sphere (0 : E) 1),
      f (act₁.smul g x) = act₂.smul g (f x)) :
    IsUnit (f.sphereDegree : ZMod p) :=
  (dold_core_general act₁ act₂ hcont₁ hcont₂ hfree₁ hfree₂ f hf).1

/-- **Dold's theorem on the mapping degree of equivariant sphere self-maps (single action).**
If `f` is equivariant for a free continuous action of `Multiplicative (ZMod p)` on the unit
sphere of a nontrivial finite-dimensional real normed space `E`, then
`f.sphereDegree ≡ 1 [ZMOD p]`. -/
theorem sphereDegree_modEq_of_zmod_equivariant {p : ℕ} [NeZero p]
    {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [act : MulAction (Multiplicative (ZMod p)) (sphere (0 : E) 1)]
    [hcont : ContinuousConstSMul (Multiplicative (ZMod p)) (sphere (0 : E) 1)]
    (hfree : ∀ g : Multiplicative (ZMod p), g ≠ 1 → ∀ x : sphere (0 : E) 1, g • x ≠ x)
    (f : C(sphere (0 : E) 1, sphere (0 : E) 1))
    (hf : ∀ (g : Multiplicative (ZMod p)) (x : sphere (0 : E) 1), f (g • x) = g • f x) :
    f.sphereDegree ≡ 1 [ZMOD p] :=
  (dold_core_general act act hcont hcont hfree hfree f hf).2 rfl

/-- Any continuous map intertwining two free continuous actions of `Multiplicative (ZMod p)`
(`1 < p`) on the unit sphere `sphere (0 : E) 1` is surjective. -/
theorem surjective_of_zmod_equivariant_of_two_actions {p : ℕ} [NeZero p] (hp : 1 < p)
    {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    (act₁ act₂ : MulAction (Multiplicative (ZMod p)) (sphere (0 : E) 1))
    (hcont₁ : @ContinuousConstSMul (Multiplicative (ZMod p)) (sphere (0 : E) 1) _ act₁.toSMul)
    (hcont₂ : @ContinuousConstSMul (Multiplicative (ZMod p)) (sphere (0 : E) 1) _ act₂.toSMul)
    (hfree₁ : ∀ g : Multiplicative (ZMod p), g ≠ 1 → ∀ x : sphere (0 : E) 1, act₁.smul g x ≠ x)
    (hfree₂ : ∀ g : Multiplicative (ZMod p), g ≠ 1 → ∀ x : sphere (0 : E) 1, act₂.smul g x ≠ x)
    (f : C(sphere (0 : E) 1, sphere (0 : E) 1))
    (hf : ∀ (g : Multiplicative (ZMod p)) (x : sphere (0 : E) 1),
      f (act₁.smul g x) = act₂.smul g (f x)) :
    Function.Surjective f := by
  refine f.surjective_of_sphereDegree_ne_zero fun h0 ↦ ?_
  have hu :=
    isUnit_zmod_sphereDegree_of_zmod_equivariant act₁ act₂ hcont₁ hcont₂ hfree₁ hfree₂ f hf
  rw [h0, Int.cast_zero] at hu
  let _ : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr hp.ne'; exact not_isUnit_zero hu

/-- Any continuous map equivariant for a free continuous action of `Multiplicative (ZMod p)`
(`1 < p`) on the unit sphere `sphere (0 : E) 1` is surjective. -/
theorem surjective_of_zmod_equivariant {p : ℕ} [NeZero p] (hp : 1 < p)
    {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [MulAction (Multiplicative (ZMod p)) (sphere (0 : E) 1)]
    [ContinuousConstSMul (Multiplicative (ZMod p)) (sphere (0 : E) 1)]
    (hfree : ∀ g : Multiplicative (ZMod p), g ≠ 1 → ∀ x : sphere (0 : E) 1, g • x ≠ x)
    (f : C(sphere (0 : E) 1, sphere (0 : E) 1))
    (hf : ∀ (g : Multiplicative (ZMod p)) (x : sphere (0 : E) 1), f (g • x) = g • f x) :
    Function.Surjective f :=
  surjective_of_zmod_equivariant_of_two_actions hp _ _ inferInstance inferInstance hfree hfree f hf

@[instance_reducible] private def antipodalAction (E : Type w) [NormedAddCommGroup E] :
    MulAction (ZModG 2) (sphere (0 : E) 1) where
  smul g x := if g = 1 then x else -x
  one_smul _ := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  mul_smul g₁ g₂ x := by
    change (if g₁ * g₂ = 1 then x else -x) =
      if g₁ = 1 then (if g₂ = 1 then x else -x) else -(if g₂ = 1 then x else -x)
    rcases (by decide : ∀ g : ZModG 2, g = 1 ∨ g = .ofAdd 1) g₁ with rfl | rfl <;>
      rcases (by decide : ∀ g : ZModG 2, g = 1 ∨ g = .ofAdd 1) g₂ with rfl | rfl <;>
      simp [show Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1 = 1 from rfl]

private lemma antipodalContinuousConstSMul (E : Type w) [NormedAddCommGroup E] :
    @ContinuousConstSMul (ZModG 2) (sphere (0 : E) 1) _ (antipodalAction E).toSMul :=
  @ContinuousConstSMul.mk _ _ _ (antipodalAction E).toSMul fun g ↦ by
    change Continuous (fun x : sphere (0 : E) 1 ↦ if g = 1 then x else -x)
    by_cases hg : g = 1 <;> simp only [hg, ↓reduceIte]; exacts [continuous_id, continuous_neg]

private lemma antipodalFree (E : Type w) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∀ g : ZModG 2, g ≠ 1 → ∀ x : sphere (0 : E) 1, (antipodalAction E).smul g x ≠ x :=
  fun g hg x ↦ by
    change (if g = 1 then x else -x) ≠ x; simp only [hg, ↓reduceIte]
    exact (ne_neg_of_mem_unit_sphere ℝ x).symm

/-- **Borsuk–Ulam odd-degree theorem.** Any continuous odd self-map `f` of the unit sphere
`sphere (0 : E) 1` has odd mapping degree. -/
theorem odd_sphereDegree_of_map_neg {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] (f : C(sphere (0 : E) 1, sphere (0 : E) 1))
    (hf : ∀ x : sphere (0 : E) 1, f (-x) = -f x) : Odd f.sphereDegree :=
  Int.odd_iff.mpr <| @sphereDegree_modEq_of_zmod_equivariant 2 _ E _ _ _ _ (antipodalAction E)
    (antipodalContinuousConstSMul E) (antipodalFree E) f fun g x ↦ by
      change f (if g = 1 then x else -x) = if g = 1 then f x else -f x
      by_cases hg : g = 1 <;> simp [hg, hf x]

/-- Any continuous odd self-map `f` of the unit sphere `sphere (0 : E) 1` is surjective. -/
theorem surjective_sphere_of_map_neg {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] (f : C(sphere (0 : E) 1, sphere (0 : E) 1))
    (hf : ∀ x : sphere (0 : E) 1, f (-x) = -f x) : Function.Surjective f :=
  f.surjective_of_sphereDegree_ne_zero fun h0 ↦ by
    obtain ⟨k, hk⟩ := odd_sphereDegree_of_map_neg f hf; omega

end MainTheorems

/-! ### 6. Concrete nontrivial witnesses (`p = 2` on `S²`, `p = 3` on `S¹`) -/

section Witnesses

/-- Concrete witness for `p = 2`: the antipodal map on `S²` has degree `-1 ≡ 1 [ZMOD 2]` and is
surjective. -/
theorem sphereDegree_antipodal_zmod_witness :
    (sphereAntipodal (EuclideanSpace ℝ (Fin 3))).sphereDegree = -1 ∧
      (sphereAntipodal (EuclideanSpace ℝ (Fin 3))).sphereDegree ≡ 1 [ZMOD 2] ∧
      Function.Surjective (sphereAntipodal (EuclideanSpace ℝ (Fin 3))) :=
  ⟨by rw [sphereDegree_sphereAntipodal, finrank_euclideanSpace_fin]; norm_num,
    @sphereDegree_modEq_of_zmod_equivariant 2 _ (EuclideanSpace ℝ (Fin 3)) _ _ _ _
      (antipodalAction _) (antipodalContinuousConstSMul _) (antipodalFree _) _ fun g x ↦ by
        change sphereAntipodal _ (if g = 1 then x else -x) =
          if g = 1 then sphereAntipodal _ x else -(sphereAntipodal _ x)
        by_cases hg : g = 1 <;> simp [hg, sphereAntipodal_apply],
    surjective_sphere_of_map_neg _ fun x ↦ by simp [sphereAntipodal_apply]⟩

/-- Concrete witness for `p = 3`: the map `z ↦ z ^ 4` on `S¹` is equivariant under the free
`ZMod 3`-rotation action, has mapping degree `4 ≡ 1 [ZMOD 3]`, and is surjective. -/
theorem sphereDegree_rotation_zmod_witness :
    let f : C(sphere (0 : ℂ) 1, sphere (0 : ℂ) 1) :=
      ⟨fun z ↦ ⟨(z : ℂ) ^ 4, by
          rw [mem_sphere_zero_iff_norm, norm_pow, mem_sphere_zero_iff_norm.mp z.2, one_pow]⟩,
        ((continuous_pow 4).comp continuous_subtype_val).subtype_mk fun z ↦ by
          rw [Function.comp_apply, mem_sphere_zero_iff_norm, norm_pow,
            mem_sphere_zero_iff_norm.mp z.2, one_pow]⟩
    f.sphereDegree = 4 ∧ f.sphereDegree ≡ 1 [ZMOD 3] ∧ Function.Surjective f := by
  intro f; let ζ : Circle := Circle.exp (2 * Real.pi / 3)
  have hζ3 : ζ ^ 3 = 1 := Subtype.ext <| by
    dsimp only [ζ]; rw [← Circle.exp_natCast_mul, Circle.coe_exp, Circle.coe_one]; push_cast
    rw [show (3 : ℂ) * (2 * Real.pi / 3) * Complex.I = 2 * Real.pi * Complex.I by ring]
    exact Complex.exp_two_pi_mul_I
  have hζ_ne : ζ ≠ 1 := fun h ↦ by
    have hre := congrArg (fun w : Circle ↦ (w : ℂ).re) h
    simp only [ζ, Circle.coe_exp, Circle.coe_one, Complex.one_re, Complex.exp_ofReal_mul_I_re]
      at hre
    have := Real.cos_neg_of_pi_div_two_lt_of_lt (x := 2 * Real.pi / 3)
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]); linarith
  let rot : MulAction (ZModG 3) (sphere (0 : ℂ) 1) :=
    { smul g z := ⟨(ζ ^ g.toAdd.val : Circle) * (z : ℂ), by
        rw [mem_sphere_zero_iff_norm, norm_mul, Circle.norm_coe, one_mul,
          mem_sphere_zero_iff_norm.mp z.2]⟩
      one_smul z := Subtype.ext (by
        change ((ζ ^ (1 : ZModG 3).toAdd.val : Circle) : ℂ) * z = z; simp [toAdd_one])
      mul_smul g₁ g₂ z := Subtype.ext <| by
        have hp (a b : ZMod 3) : ζ ^ (a + b).val = ζ ^ a.val * ζ ^ b.val := by
          rw [ZMod.val_add, ← pow_add]; conv_rhs => rw [← Nat.div_add_mod (a.val + b.val) 3,
            pow_add, pow_mul, hζ3, one_pow, one_mul]
        change ((ζ ^ (g₁ * g₂).toAdd.val : Circle) : ℂ) * (z : ℂ) =
          ((ζ ^ g₁.toAdd.val : Circle) : ℂ) * (((ζ ^ g₂.toAdd.val : Circle) : ℂ) * (z : ℂ))
        rw [toAdd_mul, hp, Circle.coe_mul, mul_assoc] }
  have hcont : @ContinuousConstSMul (ZModG 3) (sphere (0 : ℂ) 1) _ rot.toSMul :=
    ⟨fun g ↦ (continuous_const.mul continuous_subtype_val).subtype_mk _⟩
  have hfree : ∀ g : ZModG 3, g ≠ 1 → ∀ z : sphere (0 : ℂ) 1, rot.smul g z ≠ z :=
    fun g hg z hEq ↦ by
      have hp : ζ ^ g.toAdd.val = 1 := Circle.coe_injective ((mul_right_cancel₀
        (ne_zero_of_mem_unit_sphere z) ((congrArg Subtype.val hEq).trans
          (one_mul _).symm)).trans Circle.coe_one.symm)
      rcases (by decide : ∀ x : ZModG 3, x = 1 ∨ x = .ofAdd 1 ∨ x = .ofAdd 2) g with
        rfl | rfl | rfl
      · exact hg rfl
      · rw [toAdd_ofAdd, show (1 : ZMod 3).val = 1 from rfl, pow_one] at hp; exact hζ_ne hp
      · rw [toAdd_ofAdd, show (2 : ZMod 3).val = 2 from rfl] at hp; exact hζ_ne (by
          have h4 : ζ ^ 3 * ζ = (ζ ^ 2) ^ 2 := by rw [← pow_succ, ← pow_mul]
          conv_lhs => rw [← one_mul ζ, ← hζ3, h4, hp, one_pow])
  have heq : ∀ (g : ZModG 3) (z : sphere (0 : ℂ) 1), f (rot.smul g z) = rot.smul g (f z) :=
    fun g z ↦ Subtype.ext <| by
      change ((ζ ^ g.toAdd.val : Circle) * (z : ℂ)) ^ 4 =
        (ζ ^ g.toAdd.val : Circle) * (z : ℂ) ^ 4
      rw [Circle.coe_pow, mul_pow, ← pow_mul, mul_comm _ 4, pow_mul, pow_succ (ζ : ℂ),
        ← Circle.coe_pow, hζ3, Circle.coe_one, one_mul]
  let eC : Circle ≃ₜ sphere (0 : ℂ) 1 :=
    { toFun z := ⟨z.1, z.2⟩, invFun z := ⟨z.1, z.2⟩, left_inv _ := rfl, right_inv _ := rfl,
      continuous_toFun := continuous_subtype_val.subtype_mk _,
      continuous_invFun := continuous_subtype_val.subtype_mk _ }
  let pow4C : C(Circle, Circle) := ⟨(· ^ 4), continuous_pow 4⟩; let pow4Top := TopCat.ofHom pow4C
  let γ₀ := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk Circle.expLoop)
  let hw := TauCeti.HurewiczOne.hurewiczHomologyAddEquiv (X := TopCat.of Circle) (1 : Circle)
  let cf := Circle.fundamentalGroupMulEquiv (1 : Circle); let a₀ := hw (Additive.ofMul (.of γ₀))
  have ha₀_ne : a₀ ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (Group.Abelianization.lift cf.toMonoidHom)
      ((congrArg Additive.toMul (hw.injective (h0.trans (map_zero _).symm))).trans toMul_zero)
    rw [toMul_ofMul, Group.Abelianization.lift_apply_of, map_one] at h1; change cf γ₀ = 1 at h1
    dsimp only [cf, γ₀] at h1; rw [Circle.fundamentalGroupMulEquiv_expLoop] at h1
    exact (by decide : Multiplicative.ofAdd (1 : ℤ) ≠ 1) h1
  have hpow_loop : FundamentalGroup.mapOfEq pow4Top.hom (one_pow 4) γ₀ = γ₀ ^ 4 := by
    apply cf.injective; have hm : FundamentalGroup.mapOfEq pow4Top.hom (one_pow 4) γ₀ =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
          ((Circle.expLoop.map pow4C.continuous).cast (one_pow 4).symm (one_pow 4).symm)) := by
      dsimp only [γ₀]; rw [Path.Homotopic.Quotient.mk_cast, Path.Homotopic.Quotient.mk_map]
      exact FundamentalGroup.mapOfEq_apply pow4Top.hom (one_pow 4) _
    rw [hm]; dsimp only [cf]; rw [Circle.fundamentalGroupMulEquiv_fromPath, map_pow,
      Circle.fundamentalGroupMulEquiv_expLoop, ← ofAdd_nsmul, nsmul_eq_mul, mul_one]
    apply congrArg Multiplicative.ofAdd
    trans Circle.degree (Circle.expLoop.map (continuous_pow 4))
    · exact Circle.degree_congr _ _ fun _ ↦ rfl
    · rw [Circle.degree_map_pow, Circle.degree_expLoop]; norm_num
  let sc := TauCeti.singularChains ℤ
  have ha₀_map : (HomologicalComplex.homologyMap (sc.map pow4Top) 1).hom a₀ = (4 : ℤ) • a₀ := by
    rw [TauCeti.HurewiczOne.homologyMap_hurewiczHomologyAddEquiv_mapOfEq pow4Top (one_pow 4),
      toMul_ofMul, Group.Abelianization.map_of, hpow_loop, map_pow, ofMul_pow, map_nsmul,
      ← natCast_zsmul]; rfl
  let eCHom : TopCat.of Circle ⟶ TopCat.of (sphere (0 : ℂ) 1) := TopCat.ofHom ⟨eC, eC.continuous⟩
  let b₀ := (HomologicalComplex.homologyMap (sc.map eCHom) 1).hom a₀
  have hcomm : eCHom ≫ TopCat.ofHom f = pow4Top ≫ eCHom := by ext z : 1; apply Subtype.ext; rfl
  have hb₀_map : (HomologicalComplex.homologyMap (sc.map (TopCat.ofHom f)) 1).hom b₀ =
      (4 : ℤ) • b₀ := by
    dsimp only [b₀]; rw [← ModuleCat.comp_apply, ← HomologicalComplex.homologyMap_comp,
      ← sc.map_comp, hcomm, sc.map_comp, HomologicalComplex.homologyMap_comp,
      ModuleCat.comp_apply, ha₀_map, map_zsmul]
  let eH₁ := (HomologicalComplex.homologyFunctor (ModuleCat ℤ) _ 1).mapIso (sc.mapIso
    (TopCat.isoOfHomeo (X := TopCat.of Circle) (Y := TopCat.of (sphere (0 : ℂ) 1)) eC))
  have hb₀_ne : b₀ ≠ 0 :=
    fun h0 ↦ ha₀_ne (eH₁.toLinearEquiv.injective (h0.trans (map_zero _).symm))
  have hdeg4 : f.sphereDegree = 4 := by
    let iso1 : (sc.obj (TopCat.of (sphere (0 : ℂ) 1))).homology 1 ≅ ModuleCat.of ℤ ℤ :=
      ((TauCeti.reducedSingularHomologySuccIso (ModuleCat.of ℤ ℤ) 0).app _).symm ≪≫
        TauCeti.reducedSingularHomologySphereIsoOfFinrankEq (ModuleCat.of ℤ ℤ)
          (Complex.finrank_real_complex.trans (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)
          1 ≪≫ TauCeti.reducedSingularHomologySphereIso (ModuleCat.of ℤ ℤ)
          (EuclideanSpace.basisFun (Fin 2) ℝ)
    have h1 := congrArg iso1.toLinearEquiv ((LinearMap.congr_fun
      (f.singularHomologyMap_eq_sphereDegree_smul Complex.finrank_real_complex) b₀).symm.trans
        hb₀_map)
    change iso1.toLinearEquiv (f.sphereDegree • b₀) = iso1.toLinearEquiv ((4 : ℤ) • b₀) at h1
    rw [map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul] at h1
    exact mul_right_cancel₀ (fun h0 ↦
      hb₀_ne (iso1.toLinearEquiv.injective (h0.trans (map_zero _).symm))) h1
  exact ⟨hdeg4, @sphereDegree_modEq_of_zmod_equivariant 3 _ ℂ _ _ _ _ rot hcont hfree f heq,
    @surjective_of_zmod_equivariant 3 _ (by omega) ℂ _ _ _ _ rot hcont hfree f heq⟩

end Witnesses

end ContinuousMap

end
