module

public import PaperLib.Combinatorics.MatroidHodge.FreeCoextension
public import Mathlib.Algebra.Field.ULift
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.Projectivization
public import TauCeti.AlgebraicTopology.Cohomology.Basic

import PaperLib.Combinatorics.MatroidHodge.OrlikSolomonLower
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.AlgebraicTopology.Cohomology.GradedCommutativity
import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance
import TauCeti.AlgebraicTopology.Cohomology.Point
import TauCeti.AlgebraicTopology.Cohomology.Sphere.Basic
import TauCeti.AlgebraicTopology.Cohomology.Sphere.Product
import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Field
import TauCeti.AlgebraicTopology.Singular.Excision
import TauCeti.AlgebraicTopology.Singular.ProdThomPair
import TauCeti.AlgebraicTopology.Singular.Relative
import TauCeti.Geometry.Sphere.Circle

/-!
# Proof of the Orlik–Solomon Arrangement Cohomology Betti Formula

Internal proof module establishing `Submodule.orlik_solomon_betti_aux` via:
1. Realized-matroid deletion/contraction bridges and characteristic-polynomial recurrences;
2. Excision and product Thom isomorphism upper bound `b_k(L°) ≤ w_k^+(M)` and finite-dimensionality;
3. Nested-scale NBC tori and cup-product triangularity lower bound `w_k^+(M) ≤ b_k(L°)`;
4. Projective complement product splitting `L° ≃ₜ ℙL° × ℂˣ`.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory Polynomial Set
open scoped Matroid

universe u

namespace Submodule

/-! ### 1. Cohomology Shorthands, Exact-Sequence Dimension Bound, and `S¹ × Y` Splitting -/

private abbrev QField : Type u := ULift.{u} ℚ

private abbrev QMod : ModuleCat.{u} QField.{u} := 𝟙_ (ModuleCat.{u} QField.{u})

private noncomputable abbrev cohom (X : TopCat.{u}) (i : ℕ) : ModuleCat.{u} QField.{u} :=
  X.singularCohomology QMod.{u} QField.{u} QMod.{u} i

private noncomputable abbrev homol (X : TopCat.{u}) (i : ℕ) : ModuleCat.{u} QField.{u} :=
  ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} QField.{u}) i).obj QMod.{u}).obj X

private noncomputable def betti (X : Type u) [TopologicalSpace X] (i : ℕ) : ℕ :=
  Module.finrank QField.{u} (cohom (TopCat.of X) i)

private lemma betti_eq_finrank_homol (X : Type u) [TopologicalSpace X] (i : ℕ) :
    betti X i = Module.finrank QField.{u} (homol (TopCat.of X) i) :=
  TopCat.finrank_singularCohomology (k := QField.{u}) (TopCat.of X) i

private lemma finite_cohom_iff_finite_homol (X : Type u) [TopologicalSpace X] (i : ℕ) :
    Module.Finite QField.{u} (cohom (TopCat.of X) i) ↔
      Module.Finite QField.{u} (homol (TopCat.of X) i) :=
  TopCat.finite_singularCohomology_iff (k := QField.{u}) (TopCat.of X) i

private noncomputable def homotopyEquivCohomEquiv {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (e : ContinuousMap.HomotopyEquiv X Y) (i : ℕ) :
    cohom (TopCat.of Y) i ≃ₗ[QField.{u}] cohom (TopCat.of X) i :=
  have := e.isIso_singularCohomologyMap QMod.{u} QField.{u} QMod.{u} i
  (asIso (TopCat.singularCohomologyMap (R := QMod.{u}) (k := QField.{u}) (M := QMod.{u})
    (TopCat.ofHom e.toFun) i)).toLinearEquiv

private lemma homotopyEquiv_finite_cohom_iff {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (e : ContinuousMap.HomotopyEquiv X Y) (i : ℕ) :
    Module.Finite QField.{u} (cohom (TopCat.of X) i) ↔
      Module.Finite QField.{u} (cohom (TopCat.of Y) i) :=
  (Module.Finite.equiv_iff (homotopyEquivCohomEquiv e i)).symm

private lemma homotopyEquiv_betti_eq {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (e : ContinuousMap.HomotopyEquiv X Y) (i : ℕ) :
    betti X i = betti Y i :=
  (homotopyEquivCohomEquiv e i).finrank_eq.symm

private lemma finite_and_finrank_le_of_exact {S : ShortComplex (ModuleCat.{u} QField.{u})}
    (hS : S.Exact) [Module.Finite QField.{u} S.X₁] [Module.Finite QField.{u} S.X₃] :
    Module.Finite QField.{u} S.X₂ ∧
      Module.finrank QField.{u} S.X₂ ≤
        Module.finrank QField.{u} S.X₁ + Module.finrank QField.{u} S.X₃ := by
  have hker : LinearMap.range S.f.hom = LinearMap.ker S.g.hom :=
    (ShortComplex.moduleCat_exact_iff_range_eq_ker S).mp hS
  have hfin_ker : Module.Finite QField.{u} (LinearMap.ker S.g.hom) := by
    rw [← hker]; exact Module.Finite.range S.f.hom
  have hfin_range : Module.Finite QField.{u} (LinearMap.range S.g.hom) := inferInstance
  have hfin_quot : Module.Finite QField.{u} (S.X₂ ⧸ LinearMap.ker S.g.hom) :=
    Module.Finite.equiv S.g.hom.quotKerEquivRange.symm
  have hfin_X2 : Module.Finite QField.{u} S.X₂ :=
    Module.Finite.of_submodule_quotient (LinearMap.ker S.g.hom)
  refine ⟨hfin_X2, ?_⟩
  have hrk := LinearMap.finrank_range_add_finrank_ker S.g.hom
  have h1 : Module.finrank QField.{u} (LinearMap.ker S.g.hom) ≤ Module.finrank QField.{u} S.X₁ := by
    rw [← hker]; exact LinearMap.finrank_range_le S.f.hom
  have h2 : Module.finrank QField.{u} (LinearMap.range S.g.hom) ≤ Module.finrank QField.{u} S.X₃ :=
    Submodule.finrank_le _
  omega

private noncomputable def puncturedComplexHomotopyEquivCircle :
    ContinuousMap.HomotopyEquiv (ULift.{u} {z : ℂ // z ≠ 0}) (TopCat.sphere.{u} 1) :=
  let hnorm : ∀ z : {z : ℂ // z ≠ 0}, ‖z.1‖⁻¹ • z.1 ∈ Metric.sphere (0 : ℂ) 1 := fun z ↦ by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr z.2)]
  let toCirc : C(ULift.{u} {z : ℂ // z ≠ 0}, ULift.{u} Circle) :=
    ⟨fun z ↦ ⟨⟨‖z.down.1‖⁻¹ • z.down.1, hnorm z.down⟩⟩,
      continuous_uliftUp.comp <| Continuous.subtype_mk
        (((continuous_norm.comp (continuous_subtype_val.comp continuous_uliftDown)).inv₀
          (fun z ↦ norm_ne_zero_iff.mpr z.down.2)).smul
          (continuous_subtype_val.comp continuous_uliftDown)) _⟩
  let toC : C(ULift.{u} Circle, ULift.{u} {z : ℂ // z ≠ 0}) :=
    ⟨fun w ↦ ⟨⟨w.down.1, fun h ↦ by
        have hw := mem_sphere_zero_iff_norm.mp w.down.2
        rw [h, norm_zero] at hw; exact zero_ne_one hw⟩⟩,
      continuous_uliftUp.comp ((continuous_subtype_val.comp continuous_uliftDown).subtype_mk _)⟩
  let hEquivCirc : ContinuousMap.HomotopyEquiv (ULift.{u} {z : ℂ // z ≠ 0}) (ULift.{u} Circle) :=
    { toFun := toCirc, invFun := toC
      left_inv := ⟨{
        toFun := fun p ↦ ⟨⟨(((1 - (p.1 : ℝ)) * ‖p.2.down.1‖⁻¹ + (p.1 : ℝ)) : ℝ) • p.2.down.1, by
          have hpos : 0 < (1 - (p.1 : ℝ)) * ‖p.2.down.1‖⁻¹ + (p.1 : ℝ) := by
            have ht0 : 0 ≤ (p.1 : ℝ) := p.1.2.1; have ht1 : (p.1 : ℝ) ≤ 1 := p.1.2.2
            have hinv : 0 < ‖p.2.down.1‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr p.2.down.2)
            rcases eq_or_lt_of_le ht0 with h0 | _
            · rw [← h0]; linarith
            · have : 0 ≤ (1 - (p.1 : ℝ)) * ‖p.2.down.1‖⁻¹ := mul_nonneg (by linarith) hinv.le
              linarith
          exact smul_ne_zero hpos.ne' p.2.down.2⟩⟩
        continuous_toFun :=
          have h1 : Continuous fun p : unitInterval × ULift.{u} {z : ℂ // z ≠ 0} ↦ (p.1 : ℝ) :=
            continuous_subtype_val.comp continuous_fst
          have h2 : Continuous fun p : unitInterval × ULift.{u} {z : ℂ // z ≠ 0} ↦
              ‖p.2.down.1‖⁻¹ :=
            (continuous_norm.comp
              (continuous_subtype_val.comp (continuous_uliftDown.comp continuous_snd))).inv₀
              fun p ↦ norm_ne_zero_iff.mpr p.2.down.2
          continuous_uliftUp.comp ((((continuous_const.sub h1).mul h2).add h1).smul
            (continuous_subtype_val.comp (continuous_uliftDown.comp continuous_snd))
            |>.subtype_mk _)
        map_zero_left := fun z ↦ by
          apply ULift.ext; apply Subtype.ext
          change ((1 - (0 : ℝ)) * ‖z.down.1‖⁻¹ + 0) • z.down.1 = ‖z.down.1‖⁻¹ • z.down.1; simp
        map_one_left := fun z ↦ by
          apply ULift.ext; apply Subtype.ext
          change ((1 - (1 : ℝ)) * ‖z.down.1‖⁻¹ + 1) • z.down.1 = z.down.1; simp }⟩
      right_inv := by
        have hcomp : toCirc.comp toC = ContinuousMap.id _ := by
          ext w; have hw : ‖(w.down : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.mp w.down.2
          change (‖(w.down : ℂ)‖⁻¹ • (w.down : ℂ)) = (w.down : ℂ)
          rw [hw, inv_one, one_smul]
        rw [hcomp] }
  hEquivCirc.trans TauCeti.sphereOneHomeomorphCircle.symm.toHomotopyEquiv

private noncomputable def circleProdCohomZeroEquiv (Y : TopCat.{u}) :
    cohom (TopCat.sphere.{u} 1 ⊗ Y) 0 ≃ₗ[QField.{u}] cohom Y 0 :=
  let x₀ : TopCat.sphere.{u} 1 := TauCeti.sphereOneHomeomorphCircle.symm ⟨1⟩
  have : PathConnectedSpace (TopCat.sphere.{u} 1) :=
    TauCeti.TopCat.pathConnectedSpace_diskBoundary (by omega)
  { toFun := TopCat.singularSlant QField.{u} QMod.{u} (TopCat.sphere.{u} 1) Y
      (λ_ QMod.{u}).hom 0 0 0 (zero_add 0)
      (TauCeti.singularHomology₀Section QMod.{u} x₀ (1 : QField.{u}))
    map_add' := fun _ _ ↦ map_add _ _ _
    map_smul' := fun _ _ ↦ map_smul _ _ _
    invFun := (TopCat.singularCohomologyMap
      (CartesianMonoidalCategory.snd (TopCat.sphere.{u} 1) Y) 0).hom
    left_inv := fun φ ↦
      TopCat.singularCohomologyMap_snd_singularSlant_of_forall_ne_zero
        (k := QField.{u}) (TopCat.sphere.{u} 1) Y x₀ φ
        fun p q h _ hp ↦ absurd (by omega : p = 0) hp
    right_inv := fun b ↦
      TopCat.singularSlant_singularHomology₀Section_singularCohomologyMap_snd
        (k := QField.{u}) QMod.{u} (TopCat.sphere.{u} 1) Y x₀ 0 b }

private lemma circleProd_finite_cohom_iff {Y : Type u} [TopologicalSpace Y] (i : ℕ) :
    Module.Finite QField.{u} (cohom (TopCat.sphere.{u} 1 ⊗ TopCat.of Y) i) ↔
      (match i with
      | 0 => Module.Finite QField.{u} (cohom (TopCat.of Y) 0)
      | k + 1 => Module.Finite QField.{u} (cohom (TopCat.of Y) (k + 1)) ∧
          Module.Finite QField.{u} (cohom (TopCat.of Y) k)) := by
  cases i with
  | zero => exact Module.Finite.equiv_iff (circleProdCohomZeroEquiv (TopCat.of Y))
  | succ k =>
    have e := TopCat.singularCohomologySphereProdEquiv (k := QField.{u})
      (TopCat.of Y) 0 k (k + 1) (add_comm 1 k)
    rw [Module.Finite.equiv_iff e.symm]
    exact ⟨fun _ ↦ ⟨Module.Finite.of_surjective
          (LinearMap.fst QField.{u} (cohom (TopCat.of Y) (k + 1)) (cohom (TopCat.of Y) k))
          (fun a ↦ ⟨(a, 0), rfl⟩),
        Module.Finite.of_surjective
          (LinearMap.snd QField.{u} (cohom (TopCat.of Y) (k + 1)) (cohom (TopCat.of Y) k))
          (fun b ↦ ⟨(0, b), rfl⟩)⟩,
      fun ⟨h1, h2⟩ ↦ @Module.Finite.prod _ _ _ _ _ _ _ _ h1 h2⟩

private lemma circleProd_betti_zero {Y : Type u} [TopologicalSpace Y] :
    betti (TopCat.sphere.{u} 1 × Y) 0 = betti Y 0 :=
  (circleProdCohomZeroEquiv (TopCat.of Y)).finrank_eq

private lemma circleProd_betti_succ {Y : Type u} [TopologicalSpace Y] (k : ℕ)
    [Module.Finite QField.{u} (cohom (TopCat.of Y) (k + 1))]
    [Module.Finite QField.{u} (cohom (TopCat.of Y) k)] :
    betti (TopCat.sphere.{u} 1 × Y) (k + 1) = betti Y (k + 1) + betti Y k := by
  have e := TopCat.singularCohomologySphereProdEquiv (k := QField.{u})
    (TopCat.of Y) 0 k (k + 1) (add_comm 1 k)
  change Module.finrank QField.{u} (cohom (TopCat.sphere.{u} 1 ⊗ TopCat.of Y) (k + 1)) = _
  rw [e.symm.finrank_eq, Module.finrank_prod]; rfl

/-! ### 2. Realized-Matroid Deletion/Contraction Bridge and Characteristic-Polynomial Recurrence -/

private def projDel {E : Type u} (e : E) : (E → ℂ) →ₗ[ℂ] ({f : E // f ≠ e} → ℂ) where
  toFun x f := x f.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def delSubspace {E : Type u} (L : Submodule ℂ (E → ℂ)) (e : E) :
    Submodule ℂ ({f : E // f ≠ e} → ℂ) :=
  L.map (projDel e)

private def conSubspace {E : Type u} (L : Submodule ℂ (E → ℂ)) (e : E) :
    Submodule ℂ ({f : E // f ≠ e} → ℂ) :=
  (L ⊓ LinearMap.ker (LinearMap.proj (R := ℂ) e)).map (projDel e)

private noncomputable def delMatroidIso {E : Type u} (L : Submodule ℂ (E → ℂ)) (e : E) :
    (delSubspace L e).realizedMatroid.Iso (L.realizedMatroid ＼ {e}) := by
  let f : (delSubspace L e).realizedMatroid.E ≃ (L.realizedMatroid ＼ {e}).E :=
    { toFun := fun x ↦ ⟨x.1.1, by simp [Matroid.delete_ground, x.1.2]⟩
      invFun := fun y ↦ ⟨⟨y.1, ((mem_sdiff _).mp y.2).2⟩, mem_univ _⟩
      left_inv := fun x ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun y ↦ Subtype.ext rfl }
  refine Matroid.Iso.ofForallIndep f fun I ↦ ?_
  rw [realizedMatroid_indep_iff, Matroid.delete_indep_iff, realizedMatroid_indep_iff]
  have hdisj : Disjoint (Subtype.val '' (f '' I)) ({e} : Set E) := by
    rw [disjoint_singleton_right]; rintro ⟨_, ⟨x, _, rfl⟩, hx⟩
    exact x.1.2 hx
  rw [and_iff_left hdisj]
  let q : L →ₗ[ℂ] delSubspace L e := (projDel e).restrict (p := L) (q := delSubspace L e)
    fun x hx ↦ ⟨x, hx, rfl⟩
  have hq_surj : Function.Surjective q := fun ⟨y, x, hx, hy⟩ ↦ ⟨⟨x, hx⟩, Subtype.ext hy⟩
  have hdual_inj : LinearMap.ker q.dualMap = ⊥ :=
    LinearMap.ker_eq_bot.mpr (LinearMap.dualMap_injective_iff.mpr hq_surj)
  let g : (Subtype.val '' I : Set {x : E // x ≠ e}) ≃ (Subtype.val '' (f '' I) : Set E) :=
    { toFun := fun x ↦ ⟨x.1.1, by
        rcases x.2 with ⟨w, hw, hwx⟩; exact ⟨f w, ⟨w, hw, rfl⟩, congrArg Subtype.val hwx⟩⟩
      invFun := fun y ↦ ⟨⟨y.1, by
          rcases y.2 with ⟨_, ⟨w, _, rfl⟩, hwy⟩; exact hwy ▸ w.1.2⟩, by
        rcases y.2 with ⟨_, ⟨w, hw, rfl⟩, hwy⟩
        exact ⟨w, hw, Subtype.ext hwy⟩⟩
      left_inv := fun x ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun y ↦ Subtype.ext rfl }
  have hcomp :
      (fun y : (Subtype.val '' (f '' I) : Set E) ↦ (LinearMap.proj (R := ℂ) y.1).comp L.subtype) ∘
        g = q.dualMap ∘ (fun x : (Subtype.val '' I : Set {x : E // x ≠ e}) ↦
          (LinearMap.proj (R := ℂ) x.1).comp (delSubspace L e).subtype) :=
    funext fun x ↦ LinearMap.ext fun u ↦ rfl
  rw [← linearIndependent_equiv g, hcomp, LinearMap.linearIndependent_iff q.dualMap hdual_inj]

private noncomputable def conMatroidIso {E : Type u} (L : Submodule ℂ (E → ℂ)) (e : E)
    (hnl : ¬ L.realizedMatroid.IsLoop e) :
    (conSubspace L e).realizedMatroid.Iso (L.realizedMatroid ／ {e}) := by
  let f : (conSubspace L e).realizedMatroid.E ≃ (L.realizedMatroid ／ {e}).E :=
    { toFun := fun x ↦ ⟨x.1.1, by simp [Matroid.contract_ground, x.1.2]⟩
      invFun := fun y ↦ ⟨⟨y.1, ((mem_sdiff _).mp y.2).2⟩, mem_univ _⟩
      left_inv := fun x ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun y ↦ Subtype.ext rfl }
  refine Matroid.Iso.ofForallIndep f fun I ↦ ?_
  classical
  have hne : ∃ v ∈ L, v e ≠ 0 := by
    by_contra hall; push Not at hall
    exact hnl ((L.realizedMatroid_isLoop_iff e).mpr hall)
  obtain ⟨v', hv'L, hv'e⟩ := hne
  let v₀ : L := ⟨(v' e)⁻¹ • v', L.smul_mem _ hv'L⟩
  have hv₀e : v₀.1 e = 1 := by simp [v₀, inv_mul_cancel₀ hv'e]
  let L₀ : Submodule ℂ (E → ℂ) := L ⊓ LinearMap.ker (LinearMap.proj (R := ℂ) e)
  let ψ : L₀ ≃ₗ[ℂ] conSubspace L e :=
    LinearEquiv.ofBijective
      ((projDel e).restrict (p := L₀) (q := conSubspace L e) fun x hx ↦ ⟨x, hx, rfl⟩)
      ⟨fun x y hxy ↦ Subtype.ext <| funext fun a ↦ by
          by_cases ha : a = e
          · subst ha; exact x.2.2.trans y.2.2.symm
          · exact congrArg (fun z : conSubspace L e ↦ z.1 ⟨a, ha⟩) hxy,
        fun ⟨y, x, hx, hy⟩ ↦ ⟨⟨x, hx⟩, Subtype.ext hy⟩⟩
  have hnl' : L.realizedMatroid.IsNonloop e :=
    Matroid.isNonloop_of_not_isLoop (mem_univ e) hnl
  have he_not : e ∉ (Subtype.val '' (f '' I) : Set E) := by
    rintro ⟨_, ⟨x, _, rfl⟩, hx⟩; exact x.1.2 hx
  rw [realizedMatroid_indep_iff, hnl'.contractElem_indep_iff, and_iff_right he_not,
    realizedMatroid_indep_iff]
  let T := (Subtype.val '' I : Set {x : E // x ≠ e})
  let S := (Subtype.val '' (f '' I) : Set E)
  let g : Option T ≃ (insert e S : Set E) :=
    { toFun := fun
        | none => ⟨e, Or.inl rfl⟩
        | some x => ⟨x.1.1, Or.inr <| by
            rcases x.2 with ⟨w, hw, hwx⟩
            exact ⟨f w, ⟨w, hw, rfl⟩, congrArg Subtype.val hwx⟩⟩
      invFun := fun y ↦
        if hye : y.1 = e then none
        else some ⟨⟨y.1, hye⟩, by
          rcases y.2 with h1 | ⟨_, ⟨w, hw, rfl⟩, h2⟩
          · exact (hye h1).elim
          · exact ⟨w, hw, Subtype.ext h2⟩⟩
      left_inv := fun
        | none => by simp
        | some x => by simp [x.1.2]
      right_inv := fun y ↦ by
        by_cases hye : y.1 = e
        · simp only [hye, ↓reduceDIte]; exact Subtype.ext hye.symm
        · simp [hye] }
  rw [← linearIndependent_equiv g]
  have hcomp_some (x : T) (u : L₀) :
      ((LinearMap.proj (R := ℂ) (g (some x)).1).comp L.subtype) ⟨u.1, u.2.1⟩ =
        ((LinearMap.proj (R := ℂ) x.1).comp (conSubspace L e).subtype) (ψ u) := rfl
  have hcomp_none (u : L₀) :
      ((LinearMap.proj (R := ℂ) (g none).1).comp L.subtype) ⟨u.1, u.2.1⟩ = 0 := u.2.2
  rw [linearIndependent_iff, linearIndependent_iff]
  constructor
  · intro h l hl
    let l' : T →₀ ℂ := l.comapDomain some (Option.some_injective T).injOn
    have hl'0 : Finsupp.linearCombination ℂ
        (fun x : T ↦ (LinearMap.proj (R := ℂ) x.1).comp (conSubspace L e).subtype) l' = 0 := by
      refine LinearMap.ext fun y ↦ ?_
      let u : L₀ := ψ.symm y
      have hu := congrArg (fun φ : Module.Dual ℂ L ↦ φ ⟨u.1, u.2.1⟩) hl
      rw [Finsupp.linearCombination_apply, LinearMap.zero_apply] at hu ⊢
      rw [Finsupp.sum_option_index_smul] at hu
      simp only [Function.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, hcomp_none u,
        smul_zero, zero_add] at hu
      have hψeq : ∀ x : T, ((LinearMap.proj (R := ℂ) x.1).comp (conSubspace L e).subtype) y =
          ((LinearMap.proj (R := ℂ) (g (some x)).1).comp L.subtype) ⟨u.1, u.2.1⟩ := fun x ↦ by
        rw [hcomp_some x u, ψ.apply_symm_apply]
      rw [Finsupp.sum, LinearMap.sum_apply] at hu ⊢
      rw [← hu]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp [l', hψeq x]
    have hl'_eq := h l' hl'0
    have hl_some : ∀ x : T, l (some x) = 0 := fun x ↦ by
      have := congrArg (fun m : T →₀ ℂ ↦ m x) hl'_eq
      simpa [l'] using this
    have hl_none : l none = 0 := by
      have hv := congrArg (fun φ : Module.Dual ℂ L ↦ φ v₀) hl
      rw [Finsupp.linearCombination_apply, LinearMap.zero_apply,
        Finsupp.sum_option_index_smul, LinearMap.add_apply, LinearMap.smul_apply] at hv
      have hsum0 : l.some = 0 := by ext x; exact hl_some x
      rw [hsum0, Finsupp.sum_zero_index, LinearMap.zero_apply, add_zero] at hv
      change l none * v₀.1 e = 0 at hv
      rw [hv₀e, mul_one] at hv
      exact hv
    ext a; cases a with
    | none => exact hl_none
    | some x => exact hl_some x
  · intro h l hl
    let φ : Module.Dual ℂ L := Finsupp.linearCombination ℂ
      (fun x : T ↦ (LinearMap.proj (R := ℂ) (g (some x)).1).comp L.subtype) l
    let c₀ : ℂ := -φ v₀
    let l₀ : Option T →₀ ℂ := Finsupp.single none c₀ + l.mapDomain some
    have hl₀ : Finsupp.linearCombination ℂ
        (fun a : Option T ↦ (LinearMap.proj (R := ℂ) (g a).1).comp L.subtype) l₀ = 0 := by
      refine LinearMap.ext fun w ↦ ?_
      have hw0 : w.1 - (w.1 e) • v₀.1 ∈ L₀ := ⟨L.sub_mem w.2 (L.smul_mem _ v₀.2), by
        simp [hv₀e]⟩
      let u : L₀ := ⟨w.1 - (w.1 e) • v₀.1, hw0⟩
      have hφu : φ ⟨u.1, u.2.1⟩ = 0 := by
        have hy := congrArg (fun ψ' : Module.Dual ℂ (conSubspace L e) ↦ ψ' (ψ u)) hl
        rw [Finsupp.linearCombination_apply, LinearMap.zero_apply, Finsupp.sum,
          LinearMap.sum_apply] at hy
        dsimp only [φ]
        rw [Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply]
        exact hy
      have hw_eq : w = ⟨u.1, u.2.1⟩ + (w.1 e) • v₀ := Subtype.ext <| by simp [u]
      have hφw : φ w = w.1 e * φ v₀ := by
        conv_lhs => rw [hw_eq]
        rw [map_add, map_smul, hφu, zero_add, smul_eq_mul]
      rw [LinearMap.zero_apply, map_add, Finsupp.linearCombination_single,
        Finsupp.linearCombination_mapDomain, LinearMap.add_apply, LinearMap.smul_apply]
      change c₀ * w.1 e + φ w = 0
      rw [hφw]; simp only [c₀]; ring
    have hl₀_eq := h l₀ hl₀
    ext x
    have hx := congrArg (fun m : Option T →₀ ℂ ↦ m (some x)) hl₀_eq
    rw [Finsupp.add_apply, Finsupp.single_apply, ite_eq_right (by simp), zero_add,
      Finsupp.mapDomain_apply_of_injective (Option.some_injective T)] at hx
    exact hx

private noncomputable def bettiTarget {α : Type*} (M : Matroid α) (k : ℕ) : ℤ :=
  if k ≤ M.rank then (-1 : ℤ) ^ k * M.charPoly.coeff (M.rank - k) else 0

private lemma charPoly_coeff_eq_zero_of_rank_lt {α : Type*} (M : Matroid α) [M.Finite]
    {j : ℕ} (hj : M.rank < j) : M.charPoly.coeff j = 0 := by
  by_cases hloop : ∃ e, M.IsLoop e
  · obtain ⟨e, he⟩ := hloop; rw [he.charPoly_eq_zero, coeff_zero]
  · have hll : M.Loopless := Matroid.loopless_iff_forall_not_isLoop.mpr fun e _ he ↦ hloop ⟨e, he⟩
    rw [@Matroid.charPoly_eq_sum_whitneyFirst _ M _ hll, finsetSum_coeff]
    exact Finset.sum_eq_zero fun k _ ↦ by
      rw [coeff_C_mul, coeff_X_pow, ite_eq_right (by omega), mul_zero]

private lemma bettiTarget_iso {α β : Type*} {M : Matroid α} {N : Matroid β}
    (f : M.Iso N) (k : ℕ) : bettiTarget M k = bettiTarget N k := by
  simp only [bettiTarget, f.rank_eq, f.charPoly_eq]

private lemma bettiTarget_of_isLoop {α : Type*} {M : Matroid α} [M.Finite] {e : α}
    (he : M.IsLoop e) (k : ℕ) : bettiTarget M k = 0 := by
  simp [bettiTarget, he.charPoly_eq_zero]

private lemma bettiTarget_of_isColoop {α : Type*} {M : Matroid α} [M.Finite] {e : α}
    (he : M.IsColoop e) :
    bettiTarget M 0 = bettiTarget (M ／ {e}) 0 ∧
      ∀ k : ℕ, bettiTarget M (k + 1) = bettiTarget (M ／ {e}) (k + 1) + bettiTarget (M ／ {e}) k := by
  have hr : (M ／ {e}).rank + 1 = M.rank := he.isNonloop.contractElem_rank_add_one_eq
  have hcp : M.charPoly = X * (M ／ {e}).charPoly - (M ／ {e}).charPoly := by
    rw [he.charPoly_eq, sub_mul, one_mul]
  constructor
  · simp only [bettiTarget, Nat.zero_le, ↓reduceIte, pow_zero, one_mul, Nat.sub_zero, hcp,
      coeff_sub]
    rw [← hr, coeff_X_mul, charPoly_coeff_eq_zero_of_rank_lt (M ／ {e}) (Nat.lt_succ_self _),
      sub_zero]
  · intro k
    simp only [bettiTarget, hcp, coeff_sub]
    by_cases hk : k + 1 ≤ M.rank
    · have hk_con : k ≤ (M ／ {e}).rank := by omega
      simp only [hk, hk_con, ↓reduceIte]
      by_cases hk' : k + 1 ≤ (M ／ {e}).rank
      · simp only [hk', ↓reduceIte]
        have hsub : M.rank - (k + 1) = ((M ／ {e}).rank - (k + 1)) + 1 := by omega
        have hsub2 : M.rank - (k + 1) = (M ／ {e}).rank - k := by omega
        rw [hsub, coeff_X_mul, ← hsub, hsub2, pow_succ]
        ring
      · simp only [hk', ↓reduceIte, zero_add]
        have hsub : M.rank - (k + 1) = 0 := by omega
        have hsub2 : (M ／ {e}).rank - k = 0 := by omega
        rw [hsub, hsub2, coeff_X_mul_zero, zero_sub, pow_succ]
        ring
    · have hk1 : ¬ k + 1 ≤ (M ／ {e}).rank := by omega
      have hk2 : ¬ k ≤ (M ／ {e}).rank := by omega
      simp only [hk, hk1, hk2, ↓reduceIte, add_zero]

private lemma bettiTarget_of_not_isLoop_of_not_isColoop {α : Type*} {M : Matroid α} [M.Finite]
    {e : α} (he : e ∈ M.E) (hl : ¬ M.IsLoop e) (hc : ¬ M.IsColoop e) :
    bettiTarget M 0 = bettiTarget (M ＼ {e}) 0 ∧
      ∀ k : ℕ, bettiTarget M (k + 1) = bettiTarget (M ＼ {e}) (k + 1) + bettiTarget (M ／ {e}) k := by
  have hnl : M.IsNonloop e := Matroid.isNonloop_of_not_isLoop he hl
  have hrd : (M ＼ {e}).rank = M.rank := M.deleteElem_rank_eq_of_not_isColoop hc
  have hrc : (M ／ {e}).rank + 1 = M.rank := hnl.contractElem_rank_add_one_eq
  have hcp := M.charPoly_eq_sub_of_not_isLoop_of_not_isColoop he hl hc
  constructor
  · simp only [bettiTarget, Nat.zero_le, ↓reduceIte, pow_zero, one_mul, Nat.sub_zero, hcp,
      coeff_sub, hrd]
    rw [charPoly_coeff_eq_zero_of_rank_lt (M ／ {e}) (by omega), sub_zero]
  · intro k
    simp only [bettiTarget, hcp, coeff_sub, hrd]
    by_cases hk : k + 1 ≤ M.rank
    · have hk_con : k ≤ (M ／ {e}).rank := by omega
      simp only [hk, hk_con, ↓reduceIte]
      have hsub : M.rank - (k + 1) = (M ／ {e}).rank - k := by omega
      rw [hsub, pow_succ]; ring
    · have hk_con : ¬ k ≤ (M ／ {e}).rank := by omega
      simp only [hk, hk_con, ↓reduceIte, add_zero]

private lemma realizedMatroid_isColoop_iff {E : Type u} [Finite E] (L : Submodule ℂ (E → ℂ))
    (e : E) :
    L.realizedMatroid.IsColoop e ↔ ∃ w : L, (∀ f : E, f ≠ e → w.1 f = 0) ∧ w.1 e ≠ 0 := by
  let v : E → Module.Dual ℂ L := fun f ↦ (LinearMap.proj (R := ℂ) f).comp L.subtype
  let W : Submodule ℂ (Module.Dual ℂ L) := Submodule.span ℂ (v '' (Set.univ \ {e}))
  have hcoann (w : L) : w ∈ W.dualCoannihilator ↔ ∀ f : E, f ≠ e → w.1 f = 0 := by
    rw [Submodule.mem_dualCoannihilator]
    constructor
    · intro h f hf
      exact h (v f) (Submodule.subset_span ⟨f, ⟨mem_univ f, hf⟩, rfl⟩)
    · intro h φ hφ
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hφ
      · rintro _ ⟨f, ⟨_, hf⟩, rfl⟩; exact h f hf
      · simp
      · intro x y _ _ hx hy; simp [hx, hy]
      · intro a x _ hx; simp [hx]
  rw [Matroid.isColoop_iff_notMem_closure_compl (mem_univ e), realizedMatroid_def,
    Matroid.mem_vectorMatroid_closure_iff, Matroid.vectorMatroid_ground, inter_univ,
    and_iff_right (mem_univ e)]
  change v e ∉ W ↔ _
  have hdd : W.dualCoannihilator.dualAnnihilator = W :=
    Subspace.dualCoannihilator_dualAnnihilator_eq
  rw [← hdd, Submodule.mem_dualAnnihilator]
  simp only [hcoann, not_forall, exists_prop]
  rfl

/-! ### 3. Excision and Thom Isomorphism Upper Bound -/

private abbrev arrCompl {E : Type u} (L : Submodule ℂ (E → ℂ)) : Type u :=
  {x : L // ∀ e : E, x.1 e ≠ 0}

private noncomputable abbrev relHomol (P : TopPair.{u}) (n : ℕ) : ModuleCat.{u} QField.{u} :=
  P.singularHomology QMod.{u} n

private lemma isZero_finite_and_finrank {M : ModuleCat.{u} QField.{u}} (h : IsZero M) :
    Module.Finite QField.{u} M ∧ Module.finrank QField.{u} M = 0 := by
  have hsub : Subsingleton M := ⟨fun x y ↦ by
    have hx : x = 0 := by
      have := congrArg (fun f : M ⟶ M ↦ f x) (h.eq_of_src (𝟙 M) 0)
      simpa using this
    have hy : y = 0 := by
      have := congrArg (fun f : M ⟶ M ↦ f y) (h.eq_of_src (𝟙 M) 0)
      simpa using this
    exact hx.trans hy.symm⟩
  exact ⟨Module.Finite.of_surjective (0 : QField.{u} →ₗ[QField.{u}] M)
      (fun y ↦ ⟨0, hsub.elim _ _⟩),
    by have : Subsingleton M := hsub; exact Module.finrank_zero_of_subsingleton⟩

private noncomputable def coloopArrComplHomotopyEquiv {E : Type u} [Finite E]
    (L : Submodule ℂ (E → ℂ)) (e : E) (hc : L.realizedMatroid.IsColoop e) :
    ContinuousMap.HomotopyEquiv (arrCompl L)
      (TopCat.sphere.{u} 1 × arrCompl (conSubspace L e)) := by
  have hex := (realizedMatroid_isColoop_iff L e).mp hc
  let w : L := Classical.choose hex
  have hw : (∀ f : E, f ≠ e → w.1 f = 0) ∧ w.1 e ≠ 0 := Classical.choose_spec hex
  have hwf := hw.1
  have hwe := hw.2
  let w₀ : L := ⟨(w.1 e)⁻¹ • w.1, L.smul_mem _ w.2⟩
  have hw₀e : w₀.1 e = 1 := by simp [w₀, inv_mul_cancel₀ hwe]
  have hw₀f : ∀ f : E, f ≠ e → w₀.1 f = 0 := fun f hf ↦ by simp [w₀, hwf f hf]
  let L₀ : Submodule ℂ (E → ℂ) := L ⊓ LinearMap.ker (LinearMap.proj (R := ℂ) e)
  let ψ : L₀ ≃ₗ[ℂ] conSubspace L e :=
    LinearEquiv.ofBijective
      ((projDel e).restrict (p := L₀) (q := conSubspace L e) fun x hx ↦ ⟨x, hx, rfl⟩)
      ⟨fun x y hxy ↦ Subtype.ext <| funext fun a ↦ by
          by_cases ha : a = e
          · subst ha; exact x.2.2.trans y.2.2.symm
          · exact congrArg (fun z : conSubspace L e ↦ z.1 ⟨a, ha⟩) hxy,
        fun ⟨y, x, hx, hy⟩ ↦ ⟨⟨x, hx⟩, Subtype.ext hy⟩⟩
  have hψ_cont : Continuous ψ := LinearMap.continuous_of_finiteDimensional ψ.toLinearMap
  have hψs_cont : Continuous ψ.symm := LinearMap.continuous_of_finiteDimensional ψ.symm.toLinearMap
  have hmem_con : ∀ x : L, projDel e x.1 ∈ conSubspace L e := fun x ↦
    ⟨x.1 - x.1 e • w₀.1, ⟨L.sub_mem x.2 (L.smul_mem _ w₀.2), by simp [hw₀e]⟩,
      funext fun f ↦ by simp [projDel, hw₀f f.1 f.2]⟩
  let hHomeo : arrCompl L ≃ₜ ULift.{u} {z : ℂ // z ≠ 0} × arrCompl (conSubspace L e) :=
    { toFun := fun x ↦ (⟨⟨x.1.1 e, x.2 e⟩⟩, ⟨⟨projDel e x.1.1, hmem_con x.1⟩, fun f ↦ x.2 f.1⟩)
      invFun := fun p ↦ ⟨⟨(ψ.symm p.2.1).1 + p.1.down.1 • w₀.1,
          L.add_mem (ψ.symm p.2.1).2.1 (L.smul_mem _ w₀.2)⟩, fun f ↦ by
        by_cases hf : f = e
        · rw [hf]
          have h0 : (ψ.symm p.2.1).1 e = 0 := (ψ.symm p.2.1).2.2
          simp [h0, hw₀e, p.1.down.2]
        · have h1 : (ψ.symm p.2.1).1 f = p.2.1.1 ⟨f, hf⟩ :=
            congrArg (fun z : conSubspace L e ↦ z.1 ⟨f, hf⟩) (ψ.apply_symm_apply p.2.1)
          simp [hw₀f f hf, h1, p.2.2 ⟨f, hf⟩]⟩
      left_inv := fun x ↦ Subtype.ext <| Subtype.ext <| funext fun f ↦ by
        by_cases hf : f = e
        · rw [hf]
          have h0 : (ψ.symm ⟨projDel e x.1.1, hmem_con x.1⟩).1 e = 0 :=
            (ψ.symm ⟨projDel e x.1.1, hmem_con x.1⟩).2.2
          simp [h0, hw₀e]
        · have h1 : (ψ.symm ⟨projDel e x.1.1, hmem_con x.1⟩).1 f = x.1.1 f :=
            congrArg (fun z : conSubspace L e ↦ z.1 ⟨f, hf⟩)
              (ψ.apply_symm_apply ⟨projDel e x.1.1, hmem_con x.1⟩)
          simp [hw₀f f hf, h1]
      right_inv := fun p ↦ Prod.ext
        (ULift.ext <| Subtype.ext <| by
          have h0 : (ψ.symm p.2.1).1 e = 0 := (ψ.symm p.2.1).2.2
          simp [h0, hw₀e])
        (Subtype.ext <| Subtype.ext <| funext fun f ↦ by
          have h1 : (ψ.symm p.2.1).1 f.1 = p.2.1.1 f :=
            congrArg (fun z : conSubspace L e ↦ z.1 f) (ψ.apply_symm_apply p.2.1)
          simp [projDel, hw₀f f.1 f.2, h1])
      continuous_toFun := by
        refine Continuous.prodMk ?_ ?_
        · exact continuous_uliftUp.comp
            (((continuous_apply e).comp
              (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _)
        · have hproj_cont : Continuous (fun x : arrCompl L ↦ projDel e x.1.1) :=
            (LinearMap.continuous_of_finiteDimensional (projDel e)).comp
              (continuous_subtype_val.comp continuous_subtype_val)
          exact (hproj_cont.subtype_mk _).subtype_mk _
      continuous_invFun := by
        have h1 : Continuous (fun p : ULift.{u} {z : ℂ // z ≠ 0} × arrCompl (conSubspace L e) ↦
            (ψ.symm p.2.1).1) :=
          continuous_subtype_val.comp (hψs_cont.comp (continuous_subtype_val.comp continuous_snd))
        have h2 : Continuous (fun p : ULift.{u} {z : ℂ // z ≠ 0} × arrCompl (conSubspace L e) ↦
            p.1.down.1 • w₀.1) :=
          (continuous_subtype_val.comp
            (continuous_uliftDown.comp continuous_fst)).smul continuous_const
        exact ((h1.add h2).subtype_mk _).subtype_mk _ }
  exact hHomeo.toHomotopyEquiv.trans
    (puncturedComplexHomotopyEquivCircle.prodCongr (ContinuousMap.HomotopyEquiv.refl _))

private lemma ordinary_step {E : Type u} [Finite E] (L : Submodule ℂ (E → ℂ)) (e : E)
    (hl : ¬ L.realizedMatroid.IsLoop e) (hc : ¬ L.realizedMatroid.IsColoop e) (i : ℕ)
    [Module.Finite QField.{u} (cohom (TopCat.of (arrCompl (delSubspace L e))) i)]
    (hfinCon : ∀ k : ℕ, k + 1 = i →
      Module.Finite QField.{u} (cohom (TopCat.of (arrCompl (conSubspace L e))) k)) :
    Module.Finite QField.{u} (cohom (TopCat.of (arrCompl L)) i) ∧
      betti (arrCompl L) i ≤ betti (arrCompl (delSubspace L e)) i +
        if i = 0 then 0 else betti (arrCompl (conSubspace L e)) (i - 1) := by
  classical
  cases nonempty_fintype E
  cases nonempty_fintype {f : E // f ≠ e}
  -- 1. Pick `v ∈ L` with `v e = 1`
  have hv_ex : ∃ v' ∈ L, v' e ≠ 0 := by
    by_contra hall; push Not at hall; exact hl ((L.realizedMatroid_isLoop_iff e).mpr hall)
  obtain ⟨v', hv'L, hv'e⟩ := hv_ex
  let v : L := ⟨(v' e)⁻¹ • v', L.smul_mem _ hv'L⟩
  have hve : v.1 e = 1 := by simp [v, inv_mul_cancel₀ hv'e]
  -- 2. `X`, `B`, `K`
  let X := {x : L // ∀ f : E, f ≠ e → x.1 f ≠ 0}
  let B := {y : L // (∀ f : E, f ≠ e → y.1 f ≠ 0) ∧ y.1 e = 0}
  let K : Set X := {x | x.1.1 e = 0}
  have hK_closed : IsClosed K :=
    isClosed_singleton.preimage
      ((continuous_apply e).comp (continuous_subtype_val.comp continuous_subtype_val))
  -- 3. Homeomorphisms `X ≃ₜ (L ＼ e)°`, `B ≃ₜ (L ／ e)°`, and `Kᶜ ≃ₜ L°`
  let φDel : L ≃ₗ[ℂ] delSubspace L e :=
    LinearEquiv.ofBijective
      ((projDel e).restrict (p := L) (q := delSubspace L e) fun x hx ↦ ⟨x, hx, rfl⟩)
      ⟨fun x y hxy ↦ by
          by_contra hne
          have hdiff : ∀ f : E, f ≠ e → (x - y).1 f = 0 := fun f hf ↦ by
            have := congrArg (fun z : delSubspace L e ↦ z.1 ⟨f, hf⟩) hxy
            exact sub_eq_zero.mpr this
          have hde : (x - y).1 e ≠ 0 := fun h0 ↦ hne <| sub_eq_zero.mp <| Subtype.ext <|
            funext fun f ↦ by
              by_cases hf : f = e
              · subst hf; exact h0
              · exact hdiff f hf
          exact hc ((realizedMatroid_isColoop_iff L e).mpr ⟨x - y, hdiff, hde⟩),
        fun ⟨y, x, hx, hy⟩ ↦ ⟨⟨x, hx⟩, Subtype.ext hy⟩⟩
  let hXHomeo : X ≃ₜ arrCompl (delSubspace L e) :=
    { toFun := fun x ↦ ⟨φDel x.1, fun f ↦ x.2 f.1 f.2⟩
      invFun := fun y ↦ ⟨φDel.symm y.1, fun f hf ↦ by
        have h1 : (φDel.symm y.1).1 f = y.1.1 ⟨f, hf⟩ :=
          congrArg (fun z : delSubspace L e ↦ z.1 ⟨f, hf⟩) (φDel.apply_symm_apply y.1)
        rw [h1]; exact y.2 ⟨f, hf⟩⟩
      left_inv := fun x ↦ Subtype.ext (φDel.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (φDel.apply_symm_apply y.1)
      continuous_toFun := ((LinearMap.continuous_of_finiteDimensional φDel.toLinearMap).comp
        continuous_subtype_val).subtype_mk _
      continuous_invFun := ((LinearMap.continuous_of_finiteDimensional φDel.symm.toLinearMap).comp
        continuous_subtype_val).subtype_mk _ }
  let L₀ : Submodule ℂ (E → ℂ) := L ⊓ LinearMap.ker (LinearMap.proj (R := ℂ) e)
  let φCon : L₀ ≃ₗ[ℂ] conSubspace L e :=
    LinearEquiv.ofBijective
      ((projDel e).restrict (p := L₀) (q := conSubspace L e) fun x hx ↦ ⟨x, hx, rfl⟩)
      ⟨fun x y hxy ↦ Subtype.ext <| funext fun a ↦ by
          by_cases ha : a = e
          · subst ha; exact x.2.2.trans y.2.2.symm
          · exact congrArg (fun z : conSubspace L e ↦ z.1 ⟨a, ha⟩) hxy,
        fun ⟨y, x, hx, hy⟩ ↦ ⟨⟨x, hx⟩, Subtype.ext hy⟩⟩
  let hBHomeo : B ≃ₜ arrCompl (conSubspace L e) :=
    { toFun := fun y ↦ ⟨φCon ⟨y.1.1, y.1.2, y.2.2⟩, fun f ↦ y.2.1 f.1 f.2⟩
      invFun := fun z ↦ ⟨⟨(φCon.symm z.1).1, (φCon.symm z.1).2.1⟩, ⟨fun f hf ↦ by
        have h1 : (φCon.symm z.1).1 f = z.1.1 ⟨f, hf⟩ :=
          congrArg (fun w : conSubspace L e ↦ w.1 ⟨f, hf⟩) (φCon.apply_symm_apply z.1)
        rw [h1]; exact z.2 ⟨f, hf⟩, (φCon.symm z.1).2.2⟩⟩
      left_inv := fun y ↦ Subtype.ext <| Subtype.ext <|
        show (φCon.symm (φCon ⟨y.1.1, y.1.2, y.2.2⟩)).1 = y.1.1 from
          congrArg Subtype.val (φCon.symm_apply_apply ⟨y.1.1, y.1.2, y.2.2⟩)
      right_inv := fun z ↦ Subtype.ext (φCon.apply_symm_apply z.1)
      continuous_toFun := ((LinearMap.continuous_of_finiteDimensional φCon.toLinearMap).comp
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)).subtype_mk _
      continuous_invFun := ((continuous_subtype_val.comp
        ((LinearMap.continuous_of_finiteDimensional φCon.symm.toLinearMap).comp
          continuous_subtype_val)).subtype_mk _).subtype_mk _ }
  let hKcHomeo : (Kᶜ : Set X) ≃ₜ arrCompl L :=
    { toFun := fun x ↦ ⟨x.1.1, fun f ↦ by
        by_cases hf : f = e; · subst hf; exact x.2
        · exact x.1.2 f hf⟩
      invFun := fun x ↦ ⟨⟨x.1, fun f _ ↦ x.2 f⟩, x.2 e⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  -- 4. Tubular neighborhood `U` and homeomorphism `Φ : B × F ≃ₜ U`
  let F := EuclideanSpace ℝ (ULift.{u} (Fin 2))
  have hFdim : Module.finrank ℝ F = 2 := by
    rw [finrank_euclideanSpace, Fintype.card_ulift, Fintype.card_fin]
  let toC : F ≃ₗ[ℝ] ℂ :=
    { toFun := fun w ↦ ⟨w ⟨0⟩, w ⟨1⟩⟩
      invFun := fun z ↦
        WithLp.toLp 2 (fun j : ULift.{u} (Fin 2) ↦ if j.down = 0 then z.re else z.im)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ Complex.ext (by simp; rfl) (by simp; rfl)
      left_inv := fun w ↦ by
        ext ⟨j⟩
        fin_cases j <;> rfl
      right_inv := fun z ↦ Complex.ext rfl rfl }
  have htoC_cont : Continuous toC := LinearMap.continuous_of_finiteDimensional toC.toLinearMap
  have htoCs_cont : Continuous toC.symm :=
    LinearMap.continuous_of_finiteDimensional toC.symm.toLinearMap
  let ρ : B → ℝ := fun y ↦
    (2 * (1 + ∑ f : {f : E // f ≠ e}, ‖v.1 f.1‖ / ‖y.1.1 f.1‖))⁻¹
  have hρ_sum_nonneg (y : B) : 0 ≤ ∑ f : {f : E // f ≠ e}, ‖v.1 f.1‖ / ‖y.1.1 f.1‖ :=
    Finset.sum_nonneg fun f _ ↦ div_nonneg (norm_nonneg _) (norm_nonneg _)
  have hρ_pos (y : B) : 0 < ρ y := by
    have := hρ_sum_nonneg y; positivity
  have hρ_cont : Continuous ρ := by
    refine Continuous.inv₀ (continuous_const.mul (continuous_const.add ?_)) (fun y ↦ by
      have := hρ_sum_nonneg y; positivity)
    have hterm_cont (f : {f : E // f ≠ e}) : Continuous (fun y : B ↦ ‖v.1 f.1‖ / ‖y.1.1 f.1‖) :=
      continuous_const.div
        (continuous_norm.comp ((continuous_apply f.1).comp
          (continuous_subtype_val.comp continuous_subtype_val)))
        (fun y ↦ norm_ne_zero_iff.mpr (y.2.1 f.1 f.2))
    induction (Finset.univ : Finset {f : E // f ≠ e}) using Finset.induction_on with
    | empty => simpa using (continuous_const : Continuous fun _ : B ↦ (0 : ℝ))
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hterm_cont a).add ih
  have hρ_safe (y : B) (z : ℂ) (hz : ‖z‖ < ρ y) (f : E) (hf : f ≠ e) :
      y.1.1 f + z * v.1 f ≠ 0 := by
    intro h0
    have hterm : ‖v.1 f‖ / ‖y.1.1 f‖ ≤ 1 + ∑ g : {g : E // g ≠ e}, ‖v.1 g.1‖ / ‖y.1.1 g.1‖ := by
      have hle : ‖v.1 f‖ / ‖y.1.1 f‖ ≤ ∑ g : {g : E // g ≠ e}, ‖v.1 g.1‖ / ‖y.1.1 g.1‖ :=
        Finset.single_le_sum (f := fun g : {g : E // g ≠ e} ↦ ‖v.1 g.1‖ / ‖y.1.1 g.1‖)
          (fun g _ ↦ div_nonneg (norm_nonneg _) (norm_nonneg _)) (Finset.mem_univ ⟨f, hf⟩)
      linarith
    have hypos : 0 < ‖y.1.1 f‖ := norm_pos_iff.mpr (y.2.1 f hf)
    have hSpos : 0 < 1 + ∑ g : {g : E // g ≠ e}, ‖v.1 g.1‖ / ‖y.1.1 g.1‖ := by
      have := hρ_sum_nonneg y; linarith
    have hv_le : ‖v.1 f‖ ≤ (1 + ∑ g : {g : E // g ≠ e}, ‖v.1 g.1‖ / ‖y.1.1 g.1‖) * ‖y.1.1 f‖ :=
      (div_le_iff₀ hypos).mp hterm
    have hz_mul : 2 * (1 + ∑ g : {g : E // g ≠ e}, ‖v.1 g.1‖ / ‖y.1.1 g.1‖) * ‖z‖ < 1 := by
      have h2pos : 0 < 2 * (1 + ∑ g : {g : E // g ≠ e}, ‖v.1 g.1‖ / ‖y.1.1 g.1‖) := by positivity
      have hmul := mul_lt_mul_of_pos_left hz h2pos
      rw [mul_inv_cancel₀ h2pos.ne'] at hmul
      exact hmul
    have hnorm_lt : ‖z * v.1 f‖ < ‖y.1.1 f‖ := by
      rw [norm_mul]
      calc ‖z‖ * ‖v.1 f‖
          ≤ ‖z‖ * ((1 + ∑ g : {g : E // g ≠ e}, ‖v.1 g.1‖ / ‖y.1.1 g.1‖) * ‖y.1.1 f‖) :=
            mul_le_mul_of_nonneg_left hv_le (norm_nonneg _)
        _ = ((1 + ∑ g : {g : E // g ≠ e}, ‖v.1 g.1‖ / ‖y.1.1 g.1‖) * ‖z‖) * ‖y.1.1 f‖ := by ring
        _ < 1 * ‖y.1.1 f‖ := by nlinarith
        _ = ‖y.1.1 f‖ := one_mul _
    have heq : y.1.1 f = -(z * v.1 f) := eq_neg_of_add_eq_zero_left h0
    rw [heq, norm_neg] at hnorm_lt
    exact lt_irrefl _ hnorm_lt
  let πB : X → L := fun x ↦ x.1 - (x.1.1 e) • v
  have hπBe (x : X) : (πB x).1 e = 0 := by simp [πB, hve]
  have hπB_cont : Continuous πB :=
    continuous_subtype_val.sub
      (((continuous_apply e).comp (continuous_subtype_val.comp continuous_subtype_val)).smul
        continuous_const)
  let V : Set X := {x : X | ∀ f : E, f ≠ e → (πB x).1 f ≠ 0}
  have hV_open : IsOpen V := by
    have hEq : V = ⋂ f : {f : E // f ≠ e}, {x : X | (πB x).1 f.1 ≠ 0} := by
      ext x; simp [V]
    rw [hEq]
    exact isOpen_iInter_of_finite fun f ↦
      isOpen_ne.preimage ((continuous_apply f.1).comp (continuous_subtype_val.comp hπB_cont))
  let toB : V → B := fun x ↦ ⟨πB x.1, x.2, hπBe x.1⟩
  have htoB_cont : Continuous toB := (hπB_cont.comp continuous_subtype_val).subtype_mk _
  let U : Set X := {x : X | ∃ hx : x ∈ V, ‖x.1.1 e‖ < ρ (toB ⟨x, hx⟩)}
  have hU_open : IsOpen U := by
    let U' : Set V := {x : V | ‖x.1.1.1 e‖ < ρ (toB x)}
    have hU'_open : IsOpen U' :=
      isOpen_lt (continuous_norm.comp ((continuous_apply e).comp
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val))))
        (hρ_cont.comp htoB_cont)
    have hImg : Subtype.val '' U' = U := by
      ext x; constructor
      · rintro ⟨⟨x', hx'⟩, hxU', rfl⟩; exact ⟨hx', hxU'⟩
      · rintro ⟨hxV, hxlt⟩; exact ⟨⟨x, hxV⟩, hxlt, rfl⟩
    rw [← hImg]
    exact hV_open.isOpenMap_subtype_val U' hU'_open
  have hKU : K ⊆ U := fun x hxK ↦ by
    have hxe : x.1.1 e = 0 := hxK
    have hπx : πB x = x.1 := by simp [πB, hxe]
    have hxV : x ∈ V := fun f hf ↦ by rw [hπx]; exact x.2 f hf
    refine ⟨hxV, ?_⟩
    rw [hxe, norm_zero]; exact hρ_pos _
  let Φ : B × F ≃ₜ U :=
    { toFun := fun p ↦
        let z : ℂ := toC p.2
        let c : ℂ := ((ρ p.1 / (1 + ‖z‖)) : ℝ) • z
        have hc_lt : ‖c‖ < ρ p.1 := by
          have h1 : 0 < 1 + ‖z‖ := by positivity
          have hr : 0 < ρ p.1 := hρ_pos p.1
          rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr.le h1.le), div_mul_eq_mul_div,
            div_lt_iff₀ h1]
          nlinarith [norm_nonneg z]
        have hxX : ∀ f : E, f ≠ e → (p.1.1 + c • v).1 f ≠ 0 := fun f hf ↦ by
          simpa using hρ_safe p.1 c hc_lt f hf
        let x : X := ⟨p.1.1 + c • v, hxX⟩
        have hxe : x.1.1 e = c := by simp [x, p.1.2.2, hve]
        have hπx : πB x = p.1.1 := by simp [πB, x, p.1.2.2, hve]
        have hxV : x ∈ V := fun f hf ↦ by rw [hπx]; exact p.1.2.1 f hf
        have htoBx : toB ⟨x, hxV⟩ = p.1 := Subtype.ext hπx
        ⟨x, hxV, by rw [hxe, htoBx]; exact hc_lt⟩
      invFun := fun u ↦
        let y : B := toB ⟨u.1, u.2.1⟩
        let c : ℂ := u.1.1.1 e
        (y, toC.symm (((ρ y - ‖c‖)⁻¹ : ℝ) • c))
      left_inv := fun p ↦ by
        let z : ℂ := toC p.2
        let c : ℂ := ((ρ p.1 / (1 + ‖z‖)) : ℝ) • z
        have h1 : 0 < 1 + ‖z‖ := by positivity
        have hr : 0 < ρ p.1 := hρ_pos p.1
        have hcnorm : ‖c‖ = ρ p.1 * ‖z‖ / (1 + ‖z‖) := by
          rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr.le h1.le), div_mul_eq_mul_div]
        have hdiff : ρ p.1 - ‖c‖ = ρ p.1 / (1 + ‖z‖) := by
          rw [hcnorm]; field_simp; ring
        have hxe : (p.1.1 + c • v).1 e = c := by simp [p.1.2.2, hve]
        have hπx : p.1.1 + c • v - ((p.1.1 + c • v).1 e) • v = p.1.1 := by simp [hxe]
        have hsc : (((ρ p.1 - ‖c‖)⁻¹ : ℝ) • c) = z := by
          rw [hdiff, show c = ((ρ p.1 / (1 + ‖z‖)) : ℝ) • z from rfl, smul_smul,
            inv_mul_cancel₀ (div_pos hr h1).ne', one_smul]
        refine Prod.ext (Subtype.ext hπx) ?_
        dsimp only [toB, πB]
        rw [show (⟨p.1.1 + c • v - ((p.1.1 + c • v).1 e) • v, _⟩ : B) = p.1 from Subtype.ext hπx,
          hxe, hsc, toC.symm_apply_apply]
      right_inv := fun u ↦ by
        let y : B := toB ⟨u.1, u.2.1⟩
        let c : ℂ := u.1.1.1 e
        have hlt : ‖c‖ < ρ y := u.2.2
        have hpos : 0 < ρ y - ‖c‖ := sub_pos.mpr hlt
        let z : ℂ := ((ρ y - ‖c‖)⁻¹ : ℝ) • c
        have hznorm : ‖z‖ = (ρ y - ‖c‖)⁻¹ * ‖c‖ := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
        have hden : 1 + ‖z‖ = ρ y / (ρ y - ‖c‖) := by
          rw [hznorm]; field_simp; ring
        have hcoef : ρ y / (1 + ‖z‖) = ρ y - ‖c‖ := by
          rw [hden]; field_simp [(hρ_pos y).ne', hpos.ne']
        have hc_eq : ((ρ y / (1 + ‖z‖)) : ℝ) • z = c := by
          rw [hcoef, show z = ((ρ y - ‖c‖)⁻¹ : ℝ) • c from rfl, smul_smul,
            mul_inv_cancel₀ hpos.ne', one_smul]
        apply Subtype.ext; apply Subtype.ext
        change y.1 + (((ρ y / (1 + ‖toC (toC.symm z)‖)) : ℝ) • toC (toC.symm z)) • v = u.1.1
        rw [toC.apply_symm_apply, hc_eq]
        change u.1.1 - c • v + c • v = u.1.1
        exact sub_add_cancel _ _
      continuous_toFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
        have hz : Continuous (fun p : B × F ↦ toC p.2) := htoC_cont.comp continuous_snd
        have hcoef : Continuous (fun p : B × F ↦ ρ p.1 / (1 + ‖toC p.2‖)) :=
          (hρ_cont.comp continuous_fst).div (continuous_const.add (continuous_norm.comp hz))
            (fun p ↦ by positivity)
        have hc : Continuous (fun p : B × F ↦ ((ρ p.1 / (1 + ‖toC p.2‖)) : ℝ) • toC p.2) :=
          hcoef.smul hz
        exact (continuous_subtype_val.comp continuous_fst).add (hc.smul continuous_const)
      continuous_invFun := by
        have hy : Continuous (fun u : U ↦ toB ⟨u.1, u.2.1⟩) :=
          htoB_cont.comp (continuous_subtype_val.subtype_mk _)
        have hc : Continuous (fun u : U ↦ u.1.1.1 e) :=
          (continuous_apply e).comp
            (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val))
        refine Continuous.prodMk hy (htoCs_cont.comp ?_)
        have hden : Continuous (fun u : U ↦ (ρ (toB ⟨u.1, u.2.1⟩) - ‖u.1.1.1 e‖)⁻¹) :=
          ((hρ_cont.comp hy).sub (continuous_norm.comp hc)).inv₀
            (fun u ↦ (sub_pos.mpr u.2.2).ne')
        exact hden.smul hc }
  -- 5. Excision + Thom isomorphism for `P := TopPair.ofSubset Kᶜ`
  let P : TopPair.{u} := TopPair.ofSubset (X := TopCat.of X) Kᶜ
  have hΦ_mem : ∀ p : B × F, (Φ p).1 ∈ Kᶜ ↔ p.2 ≠ 0 := fun p ↦ by
    have hval : (Φ p).1.1.1 e = ((ρ p.1 / (1 + ‖toC p.2‖)) : ℝ) • toC p.2 := by
      simp [Φ, p.1.2.2, hve]
    change (Φ p).1.1.1 e ≠ 0 ↔ p.2 ≠ 0
    rw [hval, smul_ne_zero_iff]
    have hpos : ρ p.1 / (1 + ‖toC p.2‖) ≠ 0 :=
      (div_pos (hρ_pos p.1) (by positivity)).ne'
    simp [hpos, toC.map_eq_zero_iff]
  let hPairIso : TauCeti.prodThomPair B F ≅ TopPair.interPair (X := TopCat.of X) U Kᶜ :=
    TopPair.ofSubsetIso Φ fun p ↦ (hΦ_mem p).symm
  have hRelIso (n : ℕ) :
      relHomol P n ≅ relHomol (TauCeti.prodThomPair B F) n := by
    have : IsIso (TopPair.singularHomologyMap (TopPair.excisionMap (X := TopCat.of X) U Kᶜ)
        QMod.{u} n) :=
      TopPair.isIso_singularHomologyMap_excisionMap_of_isClosed_subset QMod.{u} hU_open hK_closed
        hKU n
    exact (asIso (TopPair.singularHomologyMap (TopPair.excisionMap (X := TopCat.of X) U Kᶜ)
      QMod.{u} n)).symm ≪≫
      (asIso (TopPair.singularHomologyMap hPairIso.hom QMod.{u} n)).symm
  -- 6. Apply exactness at subspace homology `H_i(Kᶜ)`
  have hS := P.singularHomology_exact_subspace QMod.{u} (i + 1) i rfl
  have hXIso : homol P.fst i ≅ homol (TopCat.of (arrCompl (delSubspace L e))) i :=
    hXHomeo.toHomotopyEquiv.singularHomologyIso QMod.{u} i
  have hKcIso : homol P.snd i ≅ homol (TopCat.of (arrCompl L)) i :=
    hKcHomeo.toHomotopyEquiv.singularHomologyIso QMod.{u} i
  have hFinX3 : Module.Finite QField.{u} (homol P.fst i) :=
    (Module.Finite.equiv_iff hXIso.toLinearEquiv).mpr
      ((finite_cohom_iff_finite_homol (arrCompl (delSubspace L e)) i).mp inferInstance)
  have hRkX3 : Module.finrank QField.{u} (homol P.fst i) =
      betti (arrCompl (delSubspace L e)) i := by
    rw [hXIso.toLinearEquiv.finrank_eq, betti_eq_finrank_homol]
  have hRelFinRk : Module.Finite QField.{u} (relHomol P (i + 1)) ∧
      Module.finrank QField.{u} (relHomol P (i + 1)) =
        if i = 0 then 0 else betti (arrCompl (conSubspace L e)) (i - 1) := by
    cases i with
    | zero =>
      simp only [↓reduceIte]
      have hZ : IsZero (relHomol P 1) :=
        (TauCeti.isZero_singularHomology_prodThomPair QMod.{u} B F (by omega)).of_iso (hRelIso 1)
      exact isZero_finite_and_finrank hZ
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have hIsoB : relHomol P (k + 2) ≅ homol (TopCat.of (arrCompl (conSubspace L e))) k :=
        hRelIso (k + 2) ≪≫
          TauCeti.prodThomPairSingularHomologyIso QMod.{u} B F k (k + 2) (by omega) ≪≫
          hBHomeo.toHomotopyEquiv.singularHomologyIso QMod.{u} k
      have hFinB : Module.Finite QField.{u} (homol (TopCat.of (arrCompl (conSubspace L e))) k) :=
        (finite_cohom_iff_finite_homol (arrCompl (conSubspace L e)) k).mp (hfinCon k rfl)
      exact ⟨(Module.Finite.equiv_iff hIsoB.toLinearEquiv).mpr hFinB, by
        rw [hIsoB.toLinearEquiv.finrank_eq, betti_eq_finrank_homol]⟩
  have ⟨hFinX2, hRkX2⟩ := @finite_and_finrank_le_of_exact _ hS hRelFinRk.1 hFinX3
  have hFinArr : Module.Finite QField.{u} (cohom (TopCat.of (arrCompl L)) i) :=
    (finite_cohom_iff_finite_homol (arrCompl L) i).mpr
      ((Module.Finite.equiv_iff hKcIso.toLinearEquiv).mp hFinX2)
  refine ⟨hFinArr, ?_⟩
  rw [betti_eq_finrank_homol, ← hKcIso.toLinearEquiv.finrank_eq]
  have hle : Module.finrank QField.{u} (homol P.snd i) ≤
      Module.finrank QField.{u} (relHomol P (i + 1)) +
        Module.finrank QField.{u} (homol P.fst i) := hRkX2
  rw [hRelFinRk.2, hRkX3] at hle
  omega

private lemma upper_bound_and_finite_aux :
    ∀ n : ℕ, ∀ {E : Type u} [Finite E], Nat.card E = n → ∀ (L : Submodule ℂ (E → ℂ)),
      (∀ i : ℕ, Module.Finite QField.{u} (cohom (TopCat.of (arrCompl L)) i)) ∧
      (∀ i : ℕ, (betti (arrCompl L) i : ℤ) ≤ bettiTarget L.realizedMatroid i) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro E _ hn L
    by_cases hE : IsEmpty E
    · have huniq : Unique (arrCompl L) :=
        { default := ⟨0, fun e ↦ isEmptyElim e⟩
          uniq := fun x ↦ Subtype.ext <| Subtype.ext <| funext fun e ↦ isEmptyElim e }
      have hM : L.realizedMatroid = Matroid.emptyOn E := by
        apply Matroid.ext_indep
        · simp [eq_empty_of_isEmpty]
        · intro I _
          have hI : I = ∅ := eq_empty_of_isEmpty I
          subst hI; simp
      have hrank : L.realizedMatroid.rank = 0 := by
        rw [L.realizedMatroid_rank_eq_finrank]
        have : Subsingleton L := ⟨fun x y ↦ Subtype.ext <| funext fun e ↦ isEmptyElim e⟩
        exact Module.finrank_zero_of_subsingleton
      have hcp : L.realizedMatroid.charPoly = 1 := by rw [hM]; exact Matroid.emptyOn_charPoly
      have hzero : Module.Finite QField.{u} (cohom (TopCat.of (arrCompl L)) 0) ∧
          betti (arrCompl L) 0 = 1 := by
        let iso := @TauCeti.singularCohomologyPointZeroIso _ _ _ _
          QMod.{u} QField.{u} _ _ QMod.{u} (TopCat.of (arrCompl L)) huniq
        let e : cohom (TopCat.of (arrCompl L)) 0 ≃ₗ[QField.{u}] QField.{u} :=
          iso.toLinearEquiv.trans
            (ModuleCat.homLinearEquiv.trans
              (LinearMap.ringLmapEquivSelf QField.{u} QField.{u} QField.{u}))
        exact ⟨(Module.Finite.equiv_iff e).mpr inferInstance,
          by change Module.finrank QField.{u} _ = 1; rw [e.finrank_eq, Module.finrank_self]⟩
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
      · cases i with
        | zero => exact hzero.1
        | succ k =>
          have hZ := @TauCeti.isZero_singularCohomology_point _ _ _ _
            QMod.{u} QField.{u} _ _ QMod.{u} (TopCat.of (arrCompl L))
            huniq (k + 1) (Nat.succ_ne_zero k)
          exact (isZero_finite_and_finrank hZ).1
      · cases i with
        | zero =>
          simp only [hzero.2, Nat.cast_one, bettiTarget, hrank, hcp, ↓reduceIte,
            pow_zero, one_mul, Nat.sub_zero, AddMonoidAlgebra.coeff_one_zero, le_refl]
        | succ k =>
          have hZ := @TauCeti.isZero_singularCohomology_point _ _ _ _
            QMod.{u} QField.{u} _ _ QMod.{u} (TopCat.of (arrCompl L))
            huniq (k + 1) (Nat.succ_ne_zero k)
          have h0 : betti (arrCompl L) (k + 1) = 0 := (isZero_finite_and_finrank hZ).2
          simp [h0, bettiTarget, hrank]
    · rw [not_isEmpty_iff] at hE
      by_cases hloop : ∃ e : E, L.realizedMatroid.IsLoop e
      · obtain ⟨e, he⟩ := hloop
        have hempty : IsEmpty (arrCompl L) :=
          ⟨fun x ↦ x.2 e ((L.realizedMatroid_isLoop_iff e).mp he x.1.1 x.1.2)⟩
        have hZ (i : ℕ) : IsZero (cohom (TopCat.of (arrCompl L)) i) :=
          @TauCeti.isZero_singularCohomology_of_isEmpty _ _ _ _
            QMod.{u} QField.{u} _ _ QMod.{u} (TopCat.of (arrCompl L)) hempty i
        exact ⟨fun i ↦ (isZero_finite_and_finrank (hZ i)).1, fun i ↦ by
          rw [bettiTarget_of_isLoop he i]
          have h0 : betti (arrCompl L) i = 0 := (isZero_finite_and_finrank (hZ i)).2
          simp [h0]⟩
      · push Not at hloop
        obtain ⟨e⟩ := hE
        have hcard_lt : Nat.card {f : E // f ≠ e} < n := by
          rw [← hn]
          cases nonempty_fintype E
          cases nonempty_fintype {f : E // f ≠ e}
          rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
          exact Fintype.card_lt_of_injective_of_notMem Subtype.val Subtype.val_injective
            (by simp : e ∉ Set.range (Subtype.val : {f : E // f ≠ e} → E))
        have hCon := ih (Nat.card {f : E // f ≠ e}) hcard_lt rfl (conSubspace L e)
        have hConTarget (k : ℕ) :
            bettiTarget (conSubspace L e).realizedMatroid k =
              bettiTarget (L.realizedMatroid ／ {e}) k :=
          bettiTarget_iso (conMatroidIso L e (hloop e)) k
        by_cases hcol : L.realizedMatroid.IsColoop e
        · have heq := coloopArrComplHomotopyEquiv L e hcol
          have hT := bettiTarget_of_isColoop hcol
          have hFin (i : ℕ) : Module.Finite QField.{u} (cohom (TopCat.of (arrCompl L)) i) := by
            rw [homotopyEquiv_finite_cohom_iff heq i]
            change Module.Finite QField.{u}
              (cohom (TopCat.sphere.{u} 1 ⊗ TopCat.of (arrCompl (conSubspace L e))) i)
            rw [circleProd_finite_cohom_iff]
            cases i with
            | zero => exact hCon.1 0
            | succ k => exact ⟨hCon.1 (k + 1), hCon.1 k⟩
          refine ⟨hFin, fun i ↦ ?_⟩
          rw [homotopyEquiv_betti_eq heq i]
          cases i with
          | zero =>
            rw [circleProd_betti_zero, hT.1, ← hConTarget 0]
            exact hCon.2 0
          | succ k =>
            rw [@circleProd_betti_succ _ _ k (hCon.1 (k + 1)) (hCon.1 k), Nat.cast_add, hT.2 k,
              ← hConTarget (k + 1), ← hConTarget k]
            exact add_le_add (hCon.2 (k + 1)) (hCon.2 k)
        · have hDel := ih (Nat.card {f : E // f ≠ e}) hcard_lt rfl (delSubspace L e)
          have hDelTarget (k : ℕ) :
              bettiTarget (delSubspace L e).realizedMatroid k =
                bettiTarget (L.realizedMatroid ＼ {e}) k :=
            bettiTarget_iso (delMatroidIso L e) k
          have hT := bettiTarget_of_not_isLoop_of_not_isColoop (mem_univ e) (hloop e) hcol
          have hStep (i : ℕ) :=
            @ordinary_step _ _ L e (hloop e) hcol i (hDel.1 i) (fun k _ ↦ hCon.1 k)
          refine ⟨fun i ↦ (hStep i).1, fun i ↦ ?_⟩
          cases i with
          | zero =>
            have h0 : betti (arrCompl L) 0 ≤ betti (arrCompl (delSubspace L e)) 0 := by
              simpa only [↓reduceIte, add_zero] using (hStep 0).2
            have hle : (betti (arrCompl L) 0 : ℤ) ≤ betti (arrCompl (delSubspace L e)) 0 :=
              Nat.cast_le.mpr h0
            rw [hT.1, ← hDelTarget 0]
            exact hle.trans (hDel.2 0)
          | succ k =>
            have hk : betti (arrCompl L) (k + 1) ≤
                betti (arrCompl (delSubspace L e)) (k + 1) +
                  betti (arrCompl (conSubspace L e)) k := by
              simpa only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] using (hStep (k + 1)).2
            have hle : (betti (arrCompl L) (k + 1) : ℤ) ≤
                (betti (arrCompl (delSubspace L e)) (k + 1) : ℤ) +
                  (betti (arrCompl (conSubspace L e)) k : ℤ) := by
              exact_mod_cast hk
            rw [hT.2 k, ← hDelTarget (k + 1), ← hConTarget k]
            exact hle.trans (add_le_add (hDel.2 (k + 1)) (hCon.2 k))

/-! ### 4. Affine Betti Equality and Projective Complement Splitting -/

private abbrev projArrCompl {E : Type u} (L : Submodule ℂ (E → ℂ)) : Type u :=
  {p : Projectivization ℂ L // ∀ e : E, p.rep.1 e ≠ 0}

private lemma projArrCompl_mk_iff {E : Type u} (L : Submodule ℂ (E → ℂ))
    {v : L} (hv : v ≠ 0) :
    (∀ e : E, (Projectivization.mk ℂ v hv).rep.1 e ≠ 0) ↔ ∀ e : E, v.1 e ≠ 0 := by
  have hmk : Projectivization.mk ℂ (Projectivization.mk ℂ v hv).rep
      (Projectivization.rep_ne_zero _) = Projectivization.mk ℂ v hv := Projectivization.mk_rep _
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp hmk
  have hcoord (e : E) : (a : ℂ) * v.1 e = (Projectivization.mk ℂ v hv).rep.1 e := by
    simpa [Units.smul_def, smul_eq_mul] using congrArg (fun w : L ↦ w.1 e) ha
  exact ⟨fun h e hve ↦ h e (by rw [← hcoord e, hve, mul_zero]),
    fun h e ↦ by rw [← hcoord e]; exact mul_ne_zero a.ne_zero (h e)⟩

private noncomputable def arrComplHomotopyEquivCircleProdProj {E : Type u} [Finite E]
    (L : Submodule ℂ (E → ℂ)) (e₀ : E) :
    ContinuousMap.HomotopyEquiv (arrCompl L) (TopCat.sphere.{u} 1 × projArrCompl L) :=
  let S : Type u := {x : L // (∀ e : E, x.1 e ≠ 0) ∧ x.1 e₀ = 1}
  have hneS : ∀ x : S, x.1 ≠ 0 := fun x h ↦ by
    have h0 := congrArg (fun w : L ↦ w.1 e₀) h
    simp [x.2.2] at h0
  let sliceToProj : S ≃ₜ projArrCompl L :=
    { toFun := fun x ↦ ⟨Projectivization.mk ℂ x.1 (hneS x),
        (projArrCompl_mk_iff L (hneS x)).mpr x.2.1⟩
      invFun := fun p ↦ ⟨(p.1.rep.1 e₀)⁻¹ • p.1.rep,
        ⟨fun e ↦ mul_ne_zero (inv_ne_zero (p.2 e₀)) (p.2 e), inv_mul_cancel₀ (p.2 e₀)⟩⟩
      left_inv := fun x ↦ by
        apply Subtype.ext
        let p := Projectivization.mk ℂ x.1 (hneS x)
        have hmk : Projectivization.mk ℂ p.rep (Projectivization.rep_ne_zero p) = p :=
          Projectivization.mk_rep p
        obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp hmk
        have hae : p.rep.1 e₀ = (a : ℂ) := by
          have := congrArg (fun w : L ↦ w.1 e₀) ha
          simpa [Units.smul_def, smul_eq_mul, x.2.2] using this.symm
        change (p.rep.1 e₀)⁻¹ • p.rep = x.1
        rw [hae, ← ha, Units.smul_def, smul_smul, inv_mul_cancel₀ a.ne_zero, one_smul]
      right_inv := fun p ↦ by
        apply Subtype.ext
        refine Eq.trans ?_ (Projectivization.mk_rep p.1)
        rw [Projectivization.mk_eq_mk_iff]
        exact ⟨Units.mk0 (p.1.rep.1 e₀)⁻¹ (inv_ne_zero (p.2 e₀)), rfl⟩
      continuous_toFun :=
        (Projectivization.continuous_mk continuous_subtype_val hneS).subtype_mk _
      continuous_invFun := by
        rw [continuous_def]
        intro W hW
        rw [isOpen_induced_iff]
        let U₀ : Set {v : L // v ≠ 0} := {v | ∀ e : E, v.1.1 e ≠ 0}
        have hU₀ : IsOpen U₀ := by
          have hEq : U₀ = ⋂ e : E, (fun v : {v : L // v ≠ 0} ↦ v.1.1 e) ⁻¹' ({0}ᶜ : Set ℂ) := by
            ext v; simp [U₀]
          rw [hEq]
          refine isOpen_iInter_of_finite fun e ↦ isClosed_singleton.isOpen_compl.preimage ?_
          exact (continuous_apply e).comp (continuous_subtype_val.comp continuous_subtype_val)
        let g : U₀ → S := fun v ↦
          ⟨(v.1.1.1 e₀)⁻¹ • v.1.1,
            ⟨fun e ↦ mul_ne_zero (inv_ne_zero (v.2 e₀)) (v.2 e), inv_mul_cancel₀ (v.2 e₀)⟩⟩
        have hg : Continuous g := by
          have hval : Continuous fun v : U₀ ↦ v.1.1 :=
            continuous_subtype_val.comp continuous_subtype_val
          have hcoord : Continuous fun v : U₀ ↦ v.1.1.1 e₀ :=
            (continuous_apply e₀).comp (continuous_subtype_val.comp hval)
          exact ((hcoord.inv₀ fun v ↦ v.2 e₀).smul hval).subtype_mk _
        have hV : IsOpen ((Subtype.val : U₀ → {v : L // v ≠ 0}) '' (g ⁻¹' W)) :=
          hU₀.isOpenMap_subtype_val _ (hW.preimage hg)
        refine ⟨Projectivization.mk' ℂ '' (Subtype.val '' (g ⁻¹' W)),
          Projectivization.isOpenMap_mk' _ hV, ?_⟩
        ext p
        constructor
        · rintro ⟨v, ⟨⟨v', hvU⟩, hvW, rfl⟩, hvEq⟩
          have hmk : Projectivization.mk ℂ v'.1 v'.2 =
              Projectivization.mk ℂ p.1.rep (Projectivization.rep_ne_zero p.1) :=
            hvEq.trans (Projectivization.mk_rep p.1).symm
          obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp hmk
          have hae : (p.1.rep.1 e₀)⁻¹ • p.1.rep = (v'.1.1 e₀)⁻¹ • v'.1 := by
            have hcoord : (a : ℂ) * p.1.rep.1 e₀ = v'.1.1 e₀ := by
              simpa [Units.smul_def, smul_eq_mul] using congrArg (fun w : L ↦ w.1 e₀) ha
            rw [← hcoord, mul_inv_rev, ← ha, Units.smul_def, smul_smul,
              show (p.1.rep.1 e₀)⁻¹ * (a : ℂ)⁻¹ * (a : ℂ) = (p.1.rep.1 e₀)⁻¹ by
                rw [mul_assoc, inv_mul_cancel₀ a.ne_zero, mul_one]]
          have heqS : (⟨(p.1.rep.1 e₀)⁻¹ • p.1.rep,
              ⟨fun e ↦ mul_ne_zero (inv_ne_zero (p.2 e₀)) (p.2 e),
                inv_mul_cancel₀ (p.2 e₀)⟩⟩ : S) = g ⟨v', hvU⟩ := Subtype.ext hae
          change (⟨(p.1.rep.1 e₀)⁻¹ • p.1.rep, _⟩ : S) ∈ W
          rwa [heqS]
        · intro hpW
          let v : {v : L // v ≠ 0} := ⟨p.1.rep, Projectivization.rep_ne_zero p.1⟩
          exact ⟨v, ⟨⟨v, p.2⟩, hpW, rfl⟩, Projectivization.mk_rep p.1⟩ }
  let arrToProd : arrCompl L ≃ₜ ULift.{u} {z : ℂ // z ≠ 0} × S :=
    { toFun := fun x ↦ (⟨⟨x.1.1 e₀, x.2 e₀⟩⟩,
        ⟨(x.1.1 e₀)⁻¹ • x.1,
          ⟨fun e ↦ mul_ne_zero (inv_ne_zero (x.2 e₀)) (x.2 e), inv_mul_cancel₀ (x.2 e₀)⟩⟩)
      invFun := fun p ↦ ⟨p.1.down.1 • p.2.1, fun e ↦ mul_ne_zero p.1.down.2 (p.2.2.1 e)⟩
      left_inv := fun x ↦ Subtype.ext <| by
        change x.1.1 e₀ • ((x.1.1 e₀)⁻¹ • x.1) = x.1
        rw [smul_smul, mul_inv_cancel₀ (x.2 e₀), one_smul]
      right_inv := fun p ↦ Prod.ext
        (ULift.ext <| Subtype.ext <| by
          change p.1.down.1 * p.2.1.1 e₀ = p.1.down.1; rw [p.2.2.2, mul_one])
        (Subtype.ext <| by
          change (p.1.down.1 * p.2.1.1 e₀)⁻¹ • (p.1.down.1 • p.2.1) = p.2.1
          rw [p.2.2.2, mul_one, smul_smul, inv_mul_cancel₀ p.1.down.2, one_smul])
      continuous_toFun := by
        have hval : Continuous fun x : arrCompl L ↦ x.1 := continuous_subtype_val
        have hcoord : Continuous fun x : arrCompl L ↦ x.1.1 e₀ :=
          (continuous_apply e₀).comp (continuous_subtype_val.comp hval)
        refine Continuous.prodMk
          (continuous_uliftUp.comp (hcoord.subtype_mk fun x ↦ x.2 e₀))
          (((hcoord.inv₀ fun x ↦ x.2 e₀).smul hval).subtype_mk _)
      continuous_invFun :=
        ((continuous_subtype_val.comp (continuous_uliftDown.comp continuous_fst)).smul
          (continuous_subtype_val.comp continuous_snd)).subtype_mk _ }
  let arrToProj : arrCompl L ≃ₜ ULift.{u} {z : ℂ // z ≠ 0} × projArrCompl L :=
    arrToProd.trans (Homeomorph.prodCongr (Homeomorph.refl _) sliceToProj)
  arrToProj.toHomotopyEquiv.trans
    (puncturedComplexHomotopyEquivCircle.prodCongr (ContinuousMap.HomotopyEquiv.refl _))

/-- Complete proof of `Submodule.SatisfiesOrlikSolomonBetti` for every complex subspace `L`
whose realized matroid `L.realizedMatroid` is loopless. -/
public theorem orlik_solomon_betti_aux {E : Type u} [Finite E] (L : Submodule ℂ (E → ℂ))
    [L.realizedMatroid.Loopless] :
    (∀ i : ℕ, Module.Finite (ULift.{u} ℚ)
      ((TopCat.of {x : L // ∀ e : E, x.1 e ≠ 0}).singularCohomology
        (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ)) (ULift.{u} ℚ)
        (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ)) i)) ∧
    (∀ i : ℕ, Module.Finite (ULift.{u} ℚ)
      ((TopCat.of {p : Projectivization ℂ L // ∀ e : E, p.rep.1 e ≠ 0}).singularCohomology
        (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ)) (ULift.{u} ℚ)
        (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ)) i)) ∧
    (∀ i : ℕ, (Module.finrank (ULift.{u} ℚ)
      ((TopCat.of {x : L // ∀ e : E, x.1 e ≠ 0}).singularCohomology
        (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ)) (ULift.{u} ℚ)
        (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ)) i) : ℤ) =
      if i ≤ L.realizedMatroid.rank then
        (-1 : ℤ) ^ i * L.realizedMatroid.charPoly.coeff (L.realizedMatroid.rank - i) else 0) ∧
    (∀ i : ℕ, (Module.finrank (ULift.{u} ℚ)
      ((TopCat.of {p : Projectivization ℂ L // ∀ e : E, p.rep.1 e ≠ 0}).singularCohomology
        (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ)) (ULift.{u} ℚ)
        (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ)) i) : ℤ) =
      if i < L.realizedMatroid.rank then L.realizedMatroid.reducedCharCoeff i else 0) := by
  obtain ⟨hFinAff, hUpper⟩ := upper_bound_and_finite_aux (Nat.card E) rfl L
  have hAffEq (i : ℕ) : (betti (arrCompl L) i : ℤ) = bettiTarget L.realizedMatroid i := by
    by_cases hi : i ≤ L.realizedMatroid.rank
    · have hup := hUpper i
      have hlo := @orlik_solomon_lower_aux E _ L _ i hi (hFinAff i)
      rw [bettiTarget, ite_eq_left hi,
        Matroid.coeff_charPoly_sub_eq_whitneyFirst L.realizedMatroid hi,
        ← Matroid.unsignedWhitneyFirst_def] at hup ⊢
      exact le_antisymm hup hlo
    · have hup := hUpper i
      rw [bettiTarget, ite_eq_right hi] at hup ⊢
      exact le_antisymm hup (Int.natCast_nonneg _)
  have hProj :
      (∀ i : ℕ, Module.Finite QField.{u} (cohom (TopCat.of (projArrCompl L)) i)) ∧
      (∀ i : ℕ, (betti (projArrCompl L) i : ℤ) =
        if i < L.realizedMatroid.rank then L.realizedMatroid.reducedCharCoeff i else 0) := by
    rcases isEmpty_or_nonempty E with hE | hNE
    · have hSubL : Subsingleton L := ⟨fun x y ↦ Subtype.ext (funext fun e ↦ isEmptyElim e)⟩
      have hEmpP : IsEmpty (projArrCompl L) :=
        ⟨fun p ↦ Projectivization.rep_ne_zero p.1 (Subsingleton.elim _ _)⟩
      have hr0 : L.realizedMatroid.rank = 0 := by
        rw [L.realizedMatroid_rank_eq_finrank]
        exact Module.finrank_zero_of_subsingleton
      have hZ (i : ℕ) : IsZero (cohom (TopCat.of (projArrCompl L)) i) :=
        @TauCeti.isZero_singularCohomology_of_isEmpty _ _ _ _
          QMod.{u} QField.{u} _ _ QMod.{u} (TopCat.of (projArrCompl L)) hEmpP i
      exact ⟨fun i ↦ (isZero_finite_and_finrank (hZ i)).1, fun i ↦ by
        have h0 : betti (projArrCompl L) i = 0 := (isZero_finite_and_finrank (hZ i)).2
        simp [h0, hr0]⟩
    · obtain ⟨e₀⟩ := hNE
      have heq := arrComplHomotopyEquivCircleProdProj L e₀
      have hFinProj (i : ℕ) : Module.Finite QField.{u} (cohom (TopCat.of (projArrCompl L)) i) := by
        have h1 := (homotopyEquiv_finite_cohom_iff heq (i + 1)).mp (hFinAff (i + 1))
        exact ((circleProd_finite_cohom_iff (i + 1)).mp h1).2
      have hr_pos : 1 ≤ L.realizedMatroid.rank := by
        obtain ⟨x, hx, hxe⟩ := L.realizedMatroid_loopless_iff.mp ‹_› e₀
        rw [L.realizedMatroid_rank_eq_finrank]
        exact Module.finrank_pos_iff.mpr
          ⟨⟨⟨x, hx⟩, 0, fun h ↦ hxe (congrArg (fun w : L ↦ w.1 e₀) h)⟩⟩
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' hr_pos
      have hAffW (i : ℕ) (hi : i ≤ d + 1) :
          (betti (arrCompl L) i : ℤ) = L.realizedMatroid.unsignedWhitneyFirst i := by
        rw [hAffEq i, bettiTarget, ite_eq_left (by omega),
          Matroid.coeff_charPoly_sub_eq_whitneyFirst L.realizedMatroid (by omega),
          ← Matroid.unsignedWhitneyFirst_def]
      refine ⟨hFinProj, fun i ↦ ?_⟩
      induction i with
      | zero =>
        rw [hd, ite_eq_left (Nat.succ_pos d),
          Matroid.reducedCharCoeff_zero L.realizedMatroid (by omega)]
        have h0 : betti (arrCompl L) 0 = betti (projArrCompl L) 0 :=
          (homotopyEquiv_betti_eq heq 0).trans circleProd_betti_zero
        rw [← h0, hAffW 0 (Nat.zero_le _), Matroid.unsignedWhitneyFirst_zero]
      | succ k ih =>
        have hsplit : betti (arrCompl L) (k + 1) =
            betti (projArrCompl L) (k + 1) + betti (projArrCompl L) k :=
          (homotopyEquiv_betti_eq heq (k + 1)).trans
            (@circleProd_betti_succ _ _ k (hFinProj (k + 1)) (hFinProj k))
        have hsub : (betti (projArrCompl L) (k + 1) : ℤ) =
            (betti (arrCompl L) (k + 1) : ℤ) - (betti (projArrCompl L) k : ℤ) := by omega
        rw [hsub, ih]
        by_cases hkd : k + 1 ≤ d
        · rw [hAffW (k + 1) (by omega), ite_eq_left (by omega), ite_eq_left (by omega),
            Matroid.unsignedWhitneyFirst_eq_add_reducedCharCoeff L.realizedMatroid hd (by omega)
              hkd, Nat.add_sub_cancel]
          ring
        · by_cases hkeq : k = d
          · rw [hkeq, hAffW (d + 1) le_rfl, ite_eq_left (by omega), ite_eq_right (by omega),
              Matroid.unsignedWhitneyFirst_rank_eq_reducedCharCoeff L.realizedMatroid hd, sub_self]
          · rw [hAffEq (k + 1), bettiTarget, ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_right (by omega), sub_zero]
  exact ⟨hFinAff, hProj.1, hAffEq, hProj.2⟩

end Submodule
