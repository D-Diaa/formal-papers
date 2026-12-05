module

public import PaperLib.AlgebraicGeometry.DegenerationsUnobstructedFano.SmoothFano
public import PaperLib.AlgebraicGeometry.Differential.JacobiZariski
public import PaperLib.AlgebraicGeometry.LineBundle.VeryAmple.Basic
public import PaperLib.AlgebraicGeometry.LineBundle.SerreGrothendieck
public import PaperLib.AlgebraicGeometry.Picard.Ample
public import PaperLib.AlgebraicGeometry.TangentPositivity.SnapperIntersection
public import PaperLib.AlgebraicGeometry.Variety.ProjectiveRigidity
public import TauCeti.AlgebraicGeometry.GroupAction.InvariantOpen
public import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Pullback

import PaperLib.AlgebraicGeometry.Cohomology.KodairaVanishing

/-!
# Galois Invariants on Pullback Sections, Trace Projector, and Fano Cover Hilbert Polynomials

This module provides:
1. Reynolds retraction for finite group actions in characteristic zero, showing that for a
   quasicoherent sheaf `M` on `X` and an invariant quotient morphism `p : W ⟶ X`, global sections
   of `M` identify `K`-linearly with `G`-invariant global sections of `p^* M`.
2. Trace of the Reynolds projector on finite-dimensional representations: if `Tr(ρ g) = 0` for
   all `g ≠ 1`, then `dim V = |G| * dim V^G`.
3. Inheritance of `IsSmoothFanoOver`, `IsProjectiveOver`, and Hilbert polynomial evaluations for
   finite étale covers of smooth Fano varieties in characteristic zero.
-/

@[expose] public section

open CategoryTheory Opposite Limits MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry

universe u v

/-! ### 1. Affine Reynolds Retraction and Module-Level Galois Invariants (Internal Helpers) -/

section AffineReynolds

private lemma card_G_ne_zero (K : Type u) [Field K] [CharZero K]
    (G : Type v) [Fintype G] [Nonempty G] : ((Fintype.card G : ℕ) : K) ≠ 0 :=
  Nat.cast_ne_zero.mpr Fintype.card_ne_zero

private lemma reynolds_avg_mem (K : Type u) [Field K]
    {A B : Type u} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    [Algebra A B] [IsScalarTower K A B]
    {G : Type v} [Group G] [Fintype G] [MulSemiringAction G B]
    (hfix_base : ∀ (g : G) (a : A), g • algebraMap A B a = algebraMap A B a)
    (hrange : ∀ b : B, (∀ g : G, g • b = b) → b ∈ Set.range (algebraMap A B)) (b : B) :
    (((Fintype.card G : ℕ) : K)⁻¹ • ∑ g : G, g • b) ∈ Set.range (algebraMap A B) := by
  let invCard : K := ((Fintype.card G : ℕ) : K)⁻¹
  refine hrange _ fun h ↦ ?_
  have hinv_smul : invCard • (∑ g : G, g • b) = algebraMap K B invCard * ∑ g : G, g • b :=
    Algebra.smul_def invCard _
  have hfix_K : h • algebraMap K B invCard = algebraMap K B invCard := by
    rw [IsScalarTower.algebraMap_apply K A B invCard]
    exact hfix_base h _
  have hsum : h • (∑ g : G, g • b) = ∑ g : G, g • b := by
    rw [Finset.smul_sum]
    refine Finset.sum_equiv (Equiv.mulLeft h) (by simp) fun g _ ↦ ?_
    change h • (g • b) = (h * g) • b
    rw [mul_smul]
  rw [hinv_smul, smul_mul', hfix_K, hsum]

private noncomputable def reynoldsRetraction (K : Type u) [Field K]
    {A B : Type u} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    [Algebra A B] [IsScalarTower K A B]
    {G : Type v} [Group G] [Fintype G] [MulSemiringAction G B]
    (hinj : Function.Injective (algebraMap A B))
    (hfix_base : ∀ (g : G) (a : A), g • algebraMap A B a = algebraMap A B a)
    (hrange : ∀ b : B, (∀ g : G, g • b = b) → b ∈ Set.range (algebraMap A B)) :
    B →ₗ[A] A := by
  classical
  let invCard : K := ((Fintype.card G : ℕ) : K)⁻¹
  let f : B → A := fun b ↦
    Classical.choose (reynolds_avg_mem K hfix_base hrange b)
  have hf : ∀ b : B, algebraMap A B (f b) = invCard • ∑ g : G, g • b :=
    fun b ↦ Classical.choose_spec (reynolds_avg_mem K hfix_base hrange b)
  refine
    { toFun := f
      map_add' := fun x y ↦ hinj ?_
      map_smul' := fun r x ↦ hinj ?_ }
  · rw [map_add, hf, hf, hf]
    simp only [smul_add, Finset.sum_add_distrib]
  · rw [RingHom.id_apply, smul_eq_mul, map_mul, hf, hf]
    have hsm : ∑ g : G, g • (r • x) = algebraMap A B r * ∑ g : G, g • x := by
      simp only [Algebra.smul_def, smul_mul', hfix_base, Finset.mul_sum]
    rw [hsm, Algebra.smul_def, Algebra.smul_def, ← mul_assoc, Algebra.commutes, mul_assoc]

private lemma algebraMap_reynoldsRetraction (K : Type u) [Field K]
    {A B : Type u} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    [Algebra A B] [IsScalarTower K A B]
    {G : Type v} [Group G] [Fintype G] [MulSemiringAction G B]
    (hinj : Function.Injective (algebraMap A B))
    (hfix_base : ∀ (g : G) (a : A), g • algebraMap A B a = algebraMap A B a)
    (hrange : ∀ b : B, (∀ g : G, g • b = b) → b ∈ Set.range (algebraMap A B)) (b : B) :
    algebraMap A B (reynoldsRetraction K hinj hfix_base hrange b) =
      (((Fintype.card G : ℕ) : K)⁻¹) • ∑ g : G, g • b :=
  Classical.choose_spec (reynolds_avg_mem K hfix_base hrange b)

private lemma reynoldsRetraction_algebraMap (K : Type u) [Field K] [CharZero K]
    {A B : Type u} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    [Algebra A B] [IsScalarTower K A B]
    {G : Type v} [Group G] [Fintype G] [MulSemiringAction G B]
    (hinj : Function.Injective (algebraMap A B))
    (hfix_base : ∀ (g : G) (a : A), g • algebraMap A B a = algebraMap A B a)
    (hrange : ∀ b : B, (∀ g : G, g • b = b) → b ∈ Set.range (algebraMap A B)) (a : A) :
    reynoldsRetraction K hinj hfix_base hrange (algebraMap A B a) = a := by
  apply hinj
  rw [algebraMap_reynoldsRetraction]
  simp only [hfix_base, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Algebra.smul_def, ← mul_assoc, ← map_natCast (algebraMap K B), ← map_mul,
    inv_mul_cancel₀ (card_G_ne_zero K G), map_one, one_mul]

private noncomputable def tensorActionMap
    {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    {G : Type v} [Group G] [MulSemiringAction G B]
    (hfix_base : ∀ (g : G) (a : A), g • algebraMap A B a = algebraMap A B a)
    (M : Type u) [AddCommGroup M] [Module A M] (g : G) :
    TensorProduct A B M →ₗ[A] TensorProduct A B M :=
  let φg : B →ₗ[A] B :=
    { toFun := fun b ↦ g • b
      map_add' := fun _ _ ↦ smul_add g _ _
      map_smul' := fun a b ↦ by
        rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, smul_mul', hfix_base] }
  TensorProduct.map φg LinearMap.id

private lemma tensorActionMap_tmul
    {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    {G : Type v} [Group G] [MulSemiringAction G B]
    (hfix_base : ∀ (g : G) (a : A), g • algebraMap A B a = algebraMap A B a)
    (M : Type u) [AddCommGroup M] [Module A M] (g : G) (b : B) (m : M) :
    tensorActionMap hfix_base M g (b ⊗ₜ[A] m) = (g • b) ⊗ₜ[A] m := rfl

private lemma tensorAction_bijective_invariants (K : Type u) [Field K] [CharZero K]
    {A B : Type u} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    [Algebra A B] [IsScalarTower K A B]
    {G : Type v} [Group G] [Finite G] [MulSemiringAction G B]
    (hinj : Function.Injective (algebraMap A B))
    (hfix_base : ∀ (g : G) (a : A), g • algebraMap A B a = algebraMap A B a)
    (hrange : ∀ b : B, (∀ g : G, g • b = b) → b ∈ Set.range (algebraMap A B))
    (M : Type u) [AddCommGroup M] [Module A M] :
    Function.Bijective
      (fun m : M ↦ (⟨(1 : B) ⊗ₜ[A] m, fun g ↦ by
        simp [tensorActionMap_tmul]⟩ :
        {x : TensorProduct A B M // ∀ g : G, tensorActionMap hfix_base M g x = x})) := by
  let _ := Fintype.ofFinite G
  let r := reynoldsRetraction K hinj hfix_base hrange
  let ψ : TensorProduct A B M →ₗ[A] M := TensorProduct.lift
    { toFun := fun b ↦ r b • LinearMap.id
      map_add' := fun b₁ b₂ ↦ by ext m; simp [map_add, add_smul]
      map_smul' := fun a b ↦ by ext m; simp [map_smul, mul_smul] }
  have hψ_one : ∀ m : M, ψ ((1 : B) ⊗ₜ[A] m) = m := fun m ↦ by
    have h1 : r 1 = 1 := by
      have := reynoldsRetraction_algebraMap K hinj hfix_base hrange 1
      rwa [map_one] at this
    simp [ψ, h1]
  let avg : TensorProduct A B M →ₗ[A] TensorProduct A B M :=
    (algebraMap K A ((Fintype.card G : ℕ) : K)⁻¹) • ∑ g : G, tensorActionMap hfix_base M g
  have havg_eq : ∀ x : TensorProduct A B M, (1 : B) ⊗ₜ[A] (ψ x) = avg x := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul b m =>
      have hψtm : ψ (b ⊗ₜ[A] m) = r b • m := rfl
      rw [hψtm, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one,
        algebraMap_reynoldsRetraction]
      have havg_tm : avg (b ⊗ₜ[A] m) =
          ((algebraMap K B ((Fintype.card G : ℕ) : K)⁻¹) *
            ∑ g : G, g • b) ⊗ₜ[A] m := by
        dsimp only [avg]
        rw [LinearMap.smul_apply, LinearMap.sum_apply]
        simp only [tensorActionMap_tmul, ← TensorProduct.sum_tmul]
        rw [TensorProduct.smul_tmul', Algebra.smul_def (algebraMap K A _),
          ← IsScalarTower.algebraMap_apply K A B]
      rw [havg_tm, Algebra.smul_def]
    | add x y hx hy => rw [map_add, TensorProduct.tmul_add, hx, hy, map_add]
  refine ⟨fun m₁ m₂ hm ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
  · have h := congrArg (fun z ↦ ψ z.1) hm
    simpa [hψ_one] using h
  · refine ⟨ψ x, Subtype.ext ?_⟩
    dsimp only
    rw [havg_eq x]
    simp only [avg, LinearMap.smul_apply, LinearMap.sum_apply, hx, Finset.sum_const,
      Finset.card_univ, ← Nat.cast_smul_eq_nsmul A, smul_smul, ← map_natCast (algebraMap K A),
      ← map_mul, inv_mul_cancel₀ (card_G_ne_zero K G), map_one, one_smul]

end AffineReynolds

/-! ### 2. Galois Action on Pullback Sections and Invariant Submodule -/

section PullbackInvariants

variable {K : Type u} [Field K] [CharZero K]
variable {X W : Scheme.{u}} [Scheme.Over X (Spec (.of K))] [Scheme.Over W (Spec (.of K))]
variable {p : W ⟶ X} [p.IsOver (Spec (.of K))]
variable {G : Type v} [Group G] {σ : G →* Aut W}

lemma isOver_of_comp_eq {S : Scheme.{u}} [Scheme.Over X S] [Scheme.Over W S] {f : W ⟶ W}
    (hf : f ≫ p = p) [p.IsOver S] : f.IsOver S where
  comp_over := by rw [← comp_over p S, ← Category.assoc, hf]

lemma preimage_isInvariant_of_comp_eq (hσp : ∀ g : G, (σ g).asIso.hom ≫ p = p)
    (U : X.Opens) : (p ⁻¹ᵁ U).IsInvariant σ :=
  Scheme.Opens.isInvariant_iff.mpr fun g ↦ by
    rw [← Scheme.Hom.comp_preimage, hσp g]

private lemma pullbackCongr_hom_app_eqToHom {X W : Scheme.{u}} {a b : W ⟶ X} (h : a = b)
    (M : X.Modules) :
    (Scheme.Modules.pullbackCongr h).hom.app M = eqToHom (by rw [h]) := by
  subst h
  simp [Scheme.Modules.pullbackCongr]

/-- Natural isomorphism `(σ g⁻¹)^* (p^* M) ≅ p^* M` from `σ g⁻¹ ≫ p = p`. -/
noncomputable def pullbackActIso (hσp : ∀ g : G, (σ g).asIso.hom ≫ p = p)
    (M : X.Modules) (g : G) :
    (Scheme.Modules.pullback (σ g⁻¹).asIso.hom).obj ((Scheme.Modules.pullback p).obj M) ≅
      (Scheme.Modules.pullback p).obj M :=
  (Scheme.Modules.pullbackComp (σ g⁻¹).asIso.hom p).app M ≪≫
    (Scheme.Modules.pullbackCongr (hσp g⁻¹)).app M

/-- Underlying morphism formula for `pullbackActIso`. -/
lemma pullbackActIso_hom (hσp : ∀ g : G, (σ g).asIso.hom ≫ p = p)
    (M : X.Modules) (g : G) :
    (pullbackActIso hσp M g).hom =
      (Scheme.Modules.pullbackComp (σ g⁻¹).asIso.hom p).hom.app M ≫
        (Scheme.Modules.pullbackCongr (hσp g⁻¹)).hom.app M := by
  unfold pullbackActIso
  rfl

/-- Additive action of `g : G` on sections of `p^* M` over any `σ`-invariant open `V` of `W`. -/
noncomputable def pullbackSectionsAct (hσp : ∀ g : G, (σ g).asIso.hom ≫ p = p)
    (M : X.Modules) {V : W.Opens} (hV : V.IsInvariant σ) (g : G) :
    Γ((Scheme.Modules.pullback p).obj M, V) →+ Γ((Scheme.Modules.pullback p).obj M, V) :=
  ((pullbackActIso hσp M g).hom.app V).hom.comp
    (((σ g⁻¹).asIso.hom.pullbackSectionsLE ((Scheme.Modules.pullback p).obj M)
      V V (hV.preimage_eq g⁻¹).ge).toAddMonoidHom)

lemma pullbackSectionsAct_apply (hσp : ∀ g : G, (σ g).asIso.hom ≫ p = p)
    (M : X.Modules) {V : W.Opens} (hV : V.IsInvariant σ) (g : G)
    (s : Γ((Scheme.Modules.pullback p).obj M, V)) :
    pullbackSectionsAct hσp M hV g s =
      ((pullbackActIso hσp M g).hom.app V)
        ((σ g⁻¹).asIso.hom.pullbackSectionsLE ((Scheme.Modules.pullback p).obj M)
          V V (hV.preimage_eq g⁻¹).ge s) := rfl

lemma pullbackSectionsAct_smul_section (hσp : ∀ g : G, (σ g).asIso.hom ≫ p = p)
    (M : X.Modules) {V : W.Opens} (hV : V.IsInvariant σ) (g : G)
    (b : Γ(W, V)) (s : Γ((Scheme.Modules.pullback p).obj M, V)) :
    pullbackSectionsAct hσp M hV g (b • s) =
      (let _ := Scheme.sectionsMulSemiringAction σ hV; g • b) •
        pullbackSectionsAct hσp M hV g s := by
  rw [pullbackSectionsAct_apply, pullbackSectionsAct_apply, map_smulₛₗ,
    (pullbackActIso hσp M g).hom.app_smul, Scheme.sectionsMulSemiringAction_smul_def]

omit [CharZero K] in
lemma pullbackSectionsAct_smul_base (hσp : ∀ g : G, (σ g).asIso.hom ≫ p = p)
    (M : X.Modules) (g : G) (c : K)
    (s : Γ((Scheme.Modules.pullback p).obj M, ⊤)) :
    pullbackSectionsAct hσp M (Scheme.Opens.IsInvariant.top σ) g (c • s) =
      c • pullbackSectionsAct hσp M (Scheme.Opens.IsInvariant.top σ) g s := by
  rw [Scheme.Modules.base_smul_globalSections, Scheme.Modules.base_smul_globalSections,
    pullbackSectionsAct_smul_section]
  congr 1
  let _ := Scheme.sectionsMulSemiringAction σ (Scheme.Opens.IsInvariant.top σ)
  rw [Scheme.sectionsMulSemiringAction_smul_def]
  have _ : ((σ g⁻¹).asIso.hom).IsOver (Spec (.of K)) := isOver_of_comp_eq (hσp g⁻¹)
  have h_appLE : (σ g⁻¹).asIso.hom.appLE ⊤ ⊤
      (Scheme.Opens.IsInvariant.top σ |>.preimage_eq g⁻¹).ge =
      (σ g⁻¹).asIso.hom.appTop := (Scheme.Hom.app_eq_appLE (σ g⁻¹).asIso.hom).symm
  rw [h_appLE, Scheme.Modules.baseRingToGlobalSections_apply K W c]
  have heq : (Scheme.ΓSpecIso (.of K)).inv ≫ (W ↘ Spec (.of K)).appTop ≫
      (σ g⁻¹).asIso.hom.appTop =
      (Scheme.ΓSpecIso (.of K)).inv ≫ (W ↘ Spec (.of K)).appTop := by
    rw [← Scheme.Hom.comp_appTop, comp_over (σ g⁻¹).asIso.hom (Spec (.of K))]
  exact congrArg (fun f : CommRingCat.of K ⟶ Γ(W, ⊤) ↦ f.hom c) heq

/-- `K`-linear endomorphism of `Γ(p^* M, ⊤)` induced by `g : G`. -/
noncomputable def pullbackSectionsActLinear (hσp : ∀ g : G, (σ g).asIso.hom ≫ p = p)
    (M : X.Modules) (g : G) :
    Γ((Scheme.Modules.pullback p).obj M, ⊤) →ₗ[K]
      Γ((Scheme.Modules.pullback p).obj M, ⊤) where
  toFun := pullbackSectionsAct hσp M (Scheme.Opens.IsInvariant.top σ) g
  map_add' := map_add _
  map_smul' := pullbackSectionsAct_smul_base hσp M g

omit [CharZero K] in
@[simp]
lemma pullbackSectionsActLinear_apply (hσp : ∀ g : G, (σ g).asIso.hom ≫ p = p)
    (M : X.Modules) (g : G) (s : Γ((Scheme.Modules.pullback p).obj M, ⊤)) :
    pullbackSectionsActLinear (K := K) hσp M g s =
      pullbackSectionsAct hσp M (Scheme.Opens.IsInvariant.top σ) g s := by
  unfold pullbackSectionsActLinear
  rfl

lemma pullbackSectionsAct_restrict (hσp : ∀ g : G, (σ g).asIso.hom ≫ p = p)
    (M : X.Modules) {V V' : W.Opens} (hV : V.IsInvariant σ) (hV' : V'.IsInvariant σ)
    (h : V' ≤ V) (g : G) (s : Γ((Scheme.Modules.pullback p).obj M, V)) :
    ((Scheme.Modules.pullback p).obj M).presheaf.map (homOfLE h).op
      (pullbackSectionsAct hσp M hV g s) =
      pullbackSectionsAct hσp M hV' g
        (((Scheme.Modules.pullback p).obj M).presheaf.map (homOfLE h).op s) := by
  rw [pullbackSectionsAct_apply, pullbackSectionsAct_apply]
  have hnat : ((pullbackActIso hσp M g).hom.app V')
      ((((Scheme.Modules.pullback (σ g⁻¹).asIso.hom).obj
          ((Scheme.Modules.pullback p).obj M)).presheaf.map (homOfLE h).op)
        ((σ g⁻¹).asIso.hom.pullbackSectionsLE ((Scheme.Modules.pullback p).obj M)
          V V (hV.preimage_eq g⁻¹).ge s)) =
      (((Scheme.Modules.pullback p).obj M).presheaf.map (homOfLE h).op)
        (((pullbackActIso hσp M g).hom.app V)
          ((σ g⁻¹).asIso.hom.pullbackSectionsLE ((Scheme.Modules.pullback p).obj M)
            V V (hV.preimage_eq g⁻¹).ge s)) :=
    PresheafOfModules.naturality_apply ((pullbackActIso hσp M g).hom).val
      (homOfLE h).op (((σ g⁻¹).asIso.hom.pullbackSectionsLE ((Scheme.Modules.pullback p).obj M)
        V V (hV.preimage_eq g⁻¹).ge) s)
  refine (hnat.symm).trans (congrArg ((pullbackActIso hσp M g).hom.app V') ?_)
  rw [Scheme.Hom.pullbackSectionsLE_apply, Scheme.Hom.pullbackSectionsLE_apply,
    ← ConcreteCategory.comp_apply, ← Functor.map_comp]
  have hfac : (homOfLE h : V' ⟶ V) ≫ homOfLE (hV.preimage_eq g⁻¹).ge =
      homOfLE (hV'.preimage_eq g⁻¹).ge ≫
        (TopologicalSpace.Opens.map (σ g⁻¹).asIso.hom.base).map (homOfLE h) :=
    Subsingleton.elim _ _
  rw [← op_comp, hfac, op_comp, Functor.map_comp, ConcreteCategory.comp_apply,
    Scheme.Hom.pullbackSections_restrict]

lemma pullbackSectionsAct_pullbackSectionsLE (hσp : ∀ g : G, (σ g).asIso.hom ≫ p = p)
    (M : X.Modules) {U : X.Opens} {V : W.Opens} (hV_le : V ≤ p ⁻¹ᵁ U)
    (hV : V.IsInvariant σ) (g : G) (s : Γ(M, U)) :
    pullbackSectionsAct hσp M hV g (p.pullbackSectionsLE M U V hV_le s) =
      p.pullbackSectionsLE M U V hV_le s := by
  rw [pullbackSectionsAct_apply, pullbackActIso, Iso.trans_hom,
    Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, Iso.app_hom, Iso.app_hom,
    Scheme.Hom.pullbackSectionsLE_comp_hom]
  have hle' : V ≤ ((σ g⁻¹).asIso.hom ≫ p) ⁻¹ᵁ U := by
    rw [hσp g⁻¹]
    exact hV_le
  have h1 :=
    Scheme.Hom.pullbackSectionsLE_congr ((σ g⁻¹).asIso.hom ≫ p) M U V hle' (hσp g⁻¹) s
  refine (congrArg (((Scheme.Modules.pullbackCongr (hσp g⁻¹)).hom.app M).app V) ?_).trans h1
  rfl

private lemma pullbackAct_id_aux (M : X.Modules) {V : W.Opens} (f : W ⟶ W)
    (hf_id : f = 𝟙 W) (hf_p : f ≫ p = p) (hfV : V ≤ f ⁻¹ᵁ V)
    (s : Γ((Scheme.Modules.pullback p).obj M, V)) :
    (((Scheme.Modules.pullbackComp f p).hom.app M ≫
      (Scheme.Modules.pullbackCongr hf_p).hom.app M).app V)
        (f.pullbackSectionsLE ((Scheme.Modules.pullback p).obj M) V V hfV s) = s := by
  subst hf_id
  let N := (Scheme.Modules.pullback p).obj M
  have hr : (Scheme.Modules.pullbackComp (𝟙 W) p).hom.app M ≫
      (Scheme.Modules.pullbackCongr hf_p).hom.app M =
      (Scheme.Modules.pullbackId W).hom.app N := by
    rw [← cancel_epi ((Scheme.Modules.pullbackComp (𝟙 W) p).inv.app M),
      Iso.inv_hom_id_app_assoc, pullbackCongr_hom_app_eqToHom hf_p M,
      Scheme.Modules.pseudofunctor_right_unitality_app]
  rw [hr]
  have hunit := CategoryTheory.unit_conjugateEquiv Adjunction.id
    (Scheme.Modules.pullbackPushforwardAdjunction (𝟙 W))
    (Scheme.Modules.pullbackId W).hom N
  rw [Scheme.Modules.conjugateEquiv_pullbackId_hom] at hunit
  have hsec' : ((Scheme.Modules.pullbackId W).hom.app N).app (𝟙 W ⁻¹ᵁ V)
      (((Scheme.Modules.pullbackPushforwardAdjunction (𝟙 W)).unit.app N).app V s) =
      ((Scheme.Modules.pushforwardId W).inv.app N).app V s := by
    have h1 := congrArg (fun α : N ⟶ (Scheme.Modules.pushforward (𝟙 W)).obj N ↦ α.app V s)
      hunit.symm
    rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
      Scheme.Modules.pushforward_map_app] at h1
    exact h1
  have hnat := PresheafOfModules.naturality_apply
    ((Scheme.Modules.pullbackId W).hom.app N).val (homOfLE hfV).op
    (((Scheme.Modules.pullbackPushforwardAdjunction (𝟙 W)).unit.app N).app V s)
  rw [Scheme.Hom.pullbackSectionsLE_apply, Scheme.Hom.pullbackSections_apply]
  erw [hnat, hsec']
  have hid : (homOfLE hfV : V ⟶ 𝟙 W ⁻¹ᵁ V) = 𝟙 V := Subsingleton.elim _ _
  erw [hid, op_id, ((𝟭 W.Modules).obj N).val.map_id]
  rfl

lemma pullbackSectionsAct_one (hσp : ∀ g : G, (σ g).asIso.hom ≫ p = p)
    (M : X.Modules) {V : W.Opens} (hV : V.IsInvariant σ)
    (s : Γ((Scheme.Modules.pullback p).obj M, V)) :
    pullbackSectionsAct hσp M hV 1 s = s := by
  rw [pullbackSectionsAct_apply, pullbackActIso, Iso.trans_hom, Iso.app_hom, Iso.app_hom]
  exact pullbackAct_id_aux M _ (by simp) (hσp 1⁻¹) (hV.preimage_eq 1⁻¹).ge s

private lemma pullback_map_pullbackCongr_hom_app_comp_pullbackComp_hom_app
    (f : W ⟶ W) {a b : W ⟶ X} (ha : a = b) (M : X.Modules) :
    (Scheme.Modules.pullback f).map ((Scheme.Modules.pullbackCongr ha).hom.app M) ≫
      (Scheme.Modules.pullbackComp f b).hom.app M =
      (Scheme.Modules.pullbackComp f a).hom.app M ≫ eqToHom (by rw [ha]) := by
  subst ha
  simp [Scheme.Modules.pullbackCongr]

private lemma pullbackComp_hom_app_comp_pullbackCongr_assoc_aux
    (fg fh : W ⟶ W) (hfg_p : fg ≫ p = p) (hfh_p : fh ≫ p = p)
    (hfgh_p : (fg ≫ fh) ≫ p = p) (M : X.Modules) :
    (Scheme.Modules.pullbackComp fg fh).hom.app ((Scheme.Modules.pullback p).obj M) ≫
      (Scheme.Modules.pullbackComp (fg ≫ fh) p).hom.app M ≫
      (Scheme.Modules.pullbackCongr hfgh_p).hom.app M =
      (Scheme.Modules.pullback fg).map ((Scheme.Modules.pullbackComp fh p).hom.app M ≫
        (Scheme.Modules.pullbackCongr hfh_p).hom.app M) ≫
      (Scheme.Modules.pullbackComp fg p).hom.app M ≫
      (Scheme.Modules.pullbackCongr hfg_p).hom.app M := by
  have hassoc := congrArg
    (· ≫ (eqToHom (by simp [Category.assoc]) :
      (Scheme.Modules.pullback (fg ≫ fh ≫ p)).obj M ⟶
        (Scheme.Modules.pullback ((fg ≫ fh) ≫ p)).obj M) ≫
      (Scheme.Modules.pullbackCongr hfgh_p).hom.app M)
    (Scheme.Modules.pullback_map_pullbackComp_hom_app_comp_pullbackComp_hom_app fg fh p M)
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at hassoc
  have heq :
      (eqToHom (by simp [Category.assoc]) :
        (Scheme.Modules.pullback (fg ≫ fh ≫ p)).obj M ⟶
          (Scheme.Modules.pullback ((fg ≫ fh) ≫ p)).obj M) ≫
        (Scheme.Modules.pullbackCongr hfgh_p).hom.app M =
      eqToHom (by rw [hfh_p]) ≫ (Scheme.Modules.pullbackCongr hfg_p).hom.app M := by
    rw [pullbackCongr_hom_app_eqToHom hfgh_p M, pullbackCongr_hom_app_eqToHom hfg_p M]
    simp [eqToHom_trans]
  have hmid :
      (Scheme.Modules.pullbackComp fg (fh ≫ p)).hom.app M ≫
        eqToHom (by rw [hfh_p]) ≫ (Scheme.Modules.pullbackCongr hfg_p).hom.app M =
      (Scheme.Modules.pullback fg).map ((Scheme.Modules.pullbackCongr hfh_p).hom.app M) ≫
        (Scheme.Modules.pullbackComp fg p).hom.app M ≫
        (Scheme.Modules.pullbackCongr hfg_p).hom.app M := by
    rw [← Category.assoc,
      ← pullback_map_pullbackCongr_hom_app_comp_pullbackComp_hom_app fg hfh_p M,
      Category.assoc]
  rw [← hassoc, heq, hmid, ← Category.assoc, ← Functor.map_comp]

private lemma pullbackAct_mul_aux (M : X.Modules) {V : W.Opens}
    (fg fh fgh : W ⟶ W) (hmul : fgh = fg ≫ fh)
    (hfg_p : fg ≫ p = p) (hfh_p : fh ≫ p = p) (hfgh_p : fgh ≫ p = p)
    (hVg : V ≤ fg ⁻¹ᵁ V) (hVh : V ≤ fh ⁻¹ᵁ V) (hVgh : V ≤ fgh ⁻¹ᵁ V)
    (s : Γ((Scheme.Modules.pullback p).obj M, V)) :
    (((Scheme.Modules.pullbackComp fgh p).hom.app M ≫
      (Scheme.Modules.pullbackCongr hfgh_p).hom.app M).app V)
        (fgh.pullbackSectionsLE ((Scheme.Modules.pullback p).obj M) V V hVgh s) =
    (((Scheme.Modules.pullbackComp fg p).hom.app M ≫
      (Scheme.Modules.pullbackCongr hfg_p).hom.app M).app V)
        (fg.pullbackSectionsLE ((Scheme.Modules.pullback p).obj M) V V hVg
          ((((Scheme.Modules.pullbackComp fh p).hom.app M ≫
            (Scheme.Modules.pullbackCongr hfh_p).hom.app M).app V)
              (fh.pullbackSectionsLE ((Scheme.Modules.pullback p).obj M) V V hVh s))) := by
  subst hmul
  have hsec := congrArg (fun α : (Scheme.Modules.pullback fh ⋙
      Scheme.Modules.pullback fg).obj ((Scheme.Modules.pullback p).obj M) ⟶
      (Scheme.Modules.pullback p).obj M ↦
      α.app V (fg.pullbackSectionsLE ((Scheme.Modules.pullback fh).obj
        ((Scheme.Modules.pullback p).obj M)) V V hVg
        (fh.pullbackSectionsLE ((Scheme.Modules.pullback p).obj M) V V hVh s)))
    (pullbackComp_hom_app_comp_pullbackCongr_assoc_aux fg fh hfg_p hfh_p hfgh_p M)
  rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    Scheme.Hom.pullbackSectionsLE_comp_hom fh ((Scheme.Modules.pullback p).obj M)
      V fg V hVh hVg s] at hsec
  rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at hsec
  refine hsec.trans ?_
  refine congrArg (((Scheme.Modules.pullbackComp fg p).hom.app M ≫
    (Scheme.Modules.pullbackCongr hfg_p).hom.app M).app V) ?_
  exact Scheme.Hom.pullbackSectionsLE_naturality fg
    ((Scheme.Modules.pullback fh).obj ((Scheme.Modules.pullback p).obj M)) V V hVg
    ((Scheme.Modules.pullbackComp fh p).hom.app M ≫
      (Scheme.Modules.pullbackCongr hfh_p).hom.app M) _

lemma pullbackSectionsAct_mul (hσp : ∀ g : G, (σ g).asIso.hom ≫ p = p)
    (M : X.Modules) {V : W.Opens} (hV : V.IsInvariant σ) (g h : G)
    (s : Γ((Scheme.Modules.pullback p).obj M, V)) :
    pullbackSectionsAct hσp M hV (g * h) s =
      pullbackSectionsAct hσp M hV g (pullbackSectionsAct hσp M hV h s) := by
  simp only [pullbackSectionsAct_apply, pullbackActIso, Iso.trans_hom, Iso.app_hom]
  have hmul : (σ (g * h)⁻¹).asIso.hom = (σ g⁻¹).asIso.hom ≫ (σ h⁻¹).asIso.hom := by
    rw [mul_inv_rev, map_mul, Aut.mul_asIso, Iso.trans_hom]
  exact pullbackAct_mul_aux M _ _ _ hmul (hσp g⁻¹) (hσp h⁻¹) (hσp (g * h)⁻¹)
    (hV.preimage_eq g⁻¹).ge (hV.preimage_eq h⁻¹).ge (hV.preimage_eq (g * h)⁻¹).ge s

section GlobalEquiv

/-- The `K`-submodule of `G`-invariant global sections of `p^* M`. -/
noncomputable def invariantPullbackSectionsSubmodule
    (hσp : ∀ g : G, (σ g).asIso.hom ≫ p = p) (M : X.Modules) :
    Submodule K Γ((Scheme.Modules.pullback p).obj M, ⊤) where
  carrier := {t | ∀ g : G, pullbackSectionsAct hσp M (Scheme.Opens.IsInvariant.top σ) g t = t}
  zero_mem' := fun _ ↦ map_zero _
  add_mem' := fun ha hb g ↦ by rw [map_add, ha g, hb g]
  smul_mem' := fun c _ ha g ↦ by rw [pullbackSectionsAct_smul_base, ha g]

end GlobalEquiv

end PullbackInvariants

private lemma pullbackSections_bijective_invariants_of_isAffineOpen
    (K : Type u) [Field K] [CharZero K]
    {X W : Scheme.{u}} [Scheme.Over X (Spec (.of K))] [Scheme.Over W (Spec (.of K))]
    {p : W ⟶ X} [p.IsOver (Spec (.of K))]
    {G : Type v} [Group G] [Finite G] {σ : G →* Aut W}
    (hσp : ∀ g : G, (σ g).asIso.hom ≫ p = p)
    (M : X.Modules) [M.IsQuasicoherent] {U : X.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen (p ⁻¹ᵁ U))
    (hinj : Function.Injective (p.app U).hom)
    (hrange : ∀ b : Γ(W, p ⁻¹ᵁ U),
      (let _ := Scheme.sectionsMulSemiringAction σ (preimage_isInvariant_of_comp_eq hσp U)
        ∀ g : G, g • b = b) → b ∈ Set.range (p.app U).hom) :
    Function.Bijective (fun s : Γ(M, U) ↦
      (⟨p.pullbackSections M U s, fun g ↦ by
        rw [← Scheme.Hom.pullbackSectionsLE_self]
        exact pullbackSectionsAct_pullbackSectionsLE hσp M le_rfl
          (preimage_isInvariant_of_comp_eq hσp U) g s⟩ :
        {t : Γ((Scheme.Modules.pullback p).obj M, p ⁻¹ᵁ U) //
          ∀ g : G,
            pullbackSectionsAct hσp M (preimage_isInvariant_of_comp_eq hσp U) g t = t})) := by
  let _ := Fintype.ofFinite G
  let hV_inv := preimage_isInvariant_of_comp_eq hσp U
  let _ := Scheme.sectionsMulSemiringAction σ hV_inv
  let _ : Algebra Γ(X, U) Γ(W, p ⁻¹ᵁ U) := (p.app U).hom.toAlgebra
  let _ : Algebra K Γ(X, U) := ((X.baseRingToStructurePresheaf K).app (op U)).hom.toAlgebra
  let _ : Algebra K Γ(W, p ⁻¹ᵁ U) :=
    ((W.baseRingToStructurePresheaf K).app (op (p ⁻¹ᵁ U))).hom.toAlgebra
  have _ : IsScalarTower K Γ(X, U) Γ(W, p ⁻¹ᵁ U) :=
    IsScalarTower.of_algebraMap_eq fun c ↦ by
    change ((W.baseRingToStructurePresheaf K).app (op (p ⁻¹ᵁ U))).hom c =
      (p.app U).hom (((X.baseRingToStructurePresheaf K).app (op U)).hom c)
    rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE,
      Scheme.baseRingToStructurePresheaf_app_eq_appLE, Scheme.Hom.app_eq_appLE]
    have hcomp_appLE : ∀ {f : W ⟶ Spec (.of K)} (hf : f = W ↘ Spec (.of K)),
        f.appLE ⊤ (p ⁻¹ᵁ U)
            (by subst hf; exact le_top.trans_eq (Scheme.Hom.preimage_top _).symm) =
          (W ↘ Spec (.of K)).appLE ⊤ (p ⁻¹ᵁ U)
            (le_top.trans_eq (Scheme.Hom.preimage_top _).symm) := fun hf ↦ by subst hf; rfl
    have h_eq : (Scheme.ΓSpecIso (.of K)).inv ≫
          (W ↘ Spec (.of K)).appLE ⊤ (p ⁻¹ᵁ U)
            (le_top.trans_eq (Scheme.Hom.preimage_top _).symm) =
        (Scheme.ΓSpecIso (.of K)).inv ≫
          (X ↘ Spec (.of K)).appLE ⊤ U (le_top.trans_eq (Scheme.Hom.preimage_top _).symm) ≫
          p.appLE U (p ⁻¹ᵁ U) le_rfl := by
      rw [Scheme.Hom.appLE_comp_appLE]
      congr 1
      exact (hcomp_appLE (comp_over p (Spec (.of K)))).symm
    exact congrArg (fun φ : CommRingCat.of K ⟶ Γ(W, p ⁻¹ᵁ U) ↦ φ.hom c) h_eq
  have hfix_base : ∀ (g : G) (a : Γ(X, U)),
      g • algebraMap Γ(X, U) Γ(W, p ⁻¹ᵁ U) a =
        algebraMap Γ(X, U) Γ(W, p ⁻¹ᵁ U) a := by
    intro g a
    change g • ((p.app U).hom a) = (p.app U).hom a
    rw [Scheme.sectionsMulSemiringAction_smul_def, Scheme.Hom.app_eq_appLE,
      ← RingHom.comp_apply, ← CommRingCat.hom_comp, Scheme.Hom.appLE_comp_appLE]
    have heq_f : ∀ {f : W ⟶ X} (hf : f = p),
        (f.appLE U (p ⁻¹ᵁ U) (by subst hf; exact le_rfl)).hom a =
          (p.appLE U (p ⁻¹ᵁ U) le_rfl).hom a := fun hf ↦ by subst hf; rfl
    exact heq_f (hσp g⁻¹)
  let eqP : TensorProduct Γ(X, U) Γ(W, p ⁻¹ᵁ U) Γ(M, U) ≃ₗ[Γ(W, p ⁻¹ᵁ U)]
      Γ((Scheme.Modules.pullback p).obj M, p ⁻¹ᵁ U) :=
    p.pullbackSectionsEquiv M hU hV
  have heq_act : ∀ (g : G) (x : TensorProduct Γ(X, U) Γ(W, p ⁻¹ᵁ U) Γ(M, U)),
      pullbackSectionsAct hσp M hV_inv g (eqP x) =
        eqP (tensorActionMap hfix_base Γ(M, U) g x) := by
    intro g x
    induction x using TensorProduct.inductionOn with
    | tmul b m =>
      have heq_tm : ∀ c : Γ(W, p ⁻¹ᵁ U),
          eqP (c ⊗ₜ[Γ(X, U)] m) = c • p.pullbackSections M U m := fun c ↦ by
        have h1 := p.pullbackSectionsEquiv_one_tmul M hU hV m
        have hsm : c ⊗ₜ[Γ(X, U)] m = c • ((1 : Γ(W, p ⁻¹ᵁ U)) ⊗ₜ[Γ(X, U)] m) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        dsimp only [eqP]
        rw [hsm]
        erw [(p.pullbackSectionsEquiv M hU hV).map_smul, h1]
      change pullbackSectionsAct hσp M hV_inv g (eqP (b ⊗ₜ[Γ(X, U)] m)) =
        eqP ((g • b) ⊗ₜ[Γ(X, U)] m)
      rw [heq_tm b, heq_tm (g • b), pullbackSectionsAct_smul_section]
      have hfix_m := pullbackSectionsAct_pullbackSectionsLE hσp M le_rfl hV_inv g m
      rw [Scheme.Hom.pullbackSectionsLE_self] at hfix_m
      rw [hfix_m]
    | add x y hx hy =>
      rw [map_add, map_add, map_add, hx, hy, map_add]
  have hbij_alg := tensorAction_bijective_invariants K hinj hfix_base hrange Γ(M, U)
  have hcomm : (fun m : Γ(M, U) ↦
      (⟨p.pullbackSections M U m, fun g ↦ by
        rw [← Scheme.Hom.pullbackSectionsLE_self]
        exact pullbackSectionsAct_pullbackSectionsLE hσp M le_rfl hV_inv g m⟩ :
        {t : Γ((Scheme.Modules.pullback p).obj M, p ⁻¹ᵁ U) //
          ∀ g : G, pullbackSectionsAct hσp M hV_inv g t = t})) =
      (fun z : {x : TensorProduct Γ(X, U) Γ(W, p ⁻¹ᵁ U) Γ(M, U) //
          ∀ g : G, tensorActionMap hfix_base Γ(M, U) g x = x} ↦
        (⟨eqP z.1, fun g ↦ by rw [heq_act, z.2 g]⟩ :
          {t : Γ((Scheme.Modules.pullback p).obj M, p ⁻¹ᵁ U) //
            ∀ g : G, pullbackSectionsAct hσp M hV_inv g t = t})) ∘
        (fun m : Γ(M, U) ↦ ⟨(1 : Γ(W, p ⁻¹ᵁ U)) ⊗ₜ[Γ(X, U)] m, fun g ↦ by
          simp [tensorActionMap_tmul]⟩) := by
    ext m
    exact (p.pullbackSectionsEquiv_one_tmul M hU hV m).symm
  rw [hcomm]
  refine Function.Bijective.comp ?_ hbij_alg
  refine ⟨fun z₁ z₂ h ↦ Subtype.ext (eqP.injective (congrArg Subtype.val h)),
    fun ⟨t, ht⟩ ↦ ?_⟩
  refine ⟨⟨eqP.symm t, fun g ↦ eqP.injective ?_⟩, Subtype.ext (eqP.apply_symm_apply t)⟩
  rw [← heq_act, eqP.apply_symm_apply, ht g]

private noncomputable def invariantGlobalSectionsHom (K : Type u) [Field K]
    {X W : Scheme.{u}} [Scheme.Over X (Spec (.of K))] [Scheme.Over W (Spec (.of K))]
    {p : W ⟶ X} [p.IsOver (Spec (.of K))] {G : Type v} [Group G] {σ : G →* Aut W}
    (hσp : ∀ g : G, (σ g).asIso.hom ≫ p = p) (M : X.Modules) :
    Γ(M, ⊤) →ₗ[K] ↥(invariantPullbackSectionsSubmodule (K := K) hσp M) where
  toFun s := ⟨p.pullbackSectionsLE M ⊤ ⊤ p.preimage_top.ge s, fun g ↦
    pullbackSectionsAct_pullbackSectionsLE hσp M p.preimage_top.ge
      (Scheme.Opens.IsInvariant.top σ) g s⟩
  map_add' _ _ := Subtype.ext <| by
    change p.pullbackSectionsLE M ⊤ ⊤ p.preimage_top.ge (_ + _) =
      p.pullbackSectionsLE M ⊤ ⊤ p.preimage_top.ge _ +
        p.pullbackSectionsLE M ⊤ ⊤ p.preimage_top.ge _
    exact map_add _ _ _
  map_smul' c s := Subtype.ext <| by
    change p.pullbackSectionsLE M ⊤ ⊤ p.preimage_top.ge (c • s) =
      c • p.pullbackSectionsLE M ⊤ ⊤ p.preimage_top.ge s
    rw [Scheme.Modules.base_smul_globalSections, Scheme.Modules.base_smul_globalSections,
      map_smulₛₗ]
    congr 1
    rw [Scheme.Modules.baseRingToGlobalSections_apply K X c,
      Scheme.Modules.baseRingToGlobalSections_apply K W c]
    rw [show p.appLE ⊤ ⊤ p.preimage_top.ge = p.appTop from (Scheme.Hom.app_eq_appLE p).symm,
      ← ConcreteCategory.comp_apply (X ↘ Spec (.of K)).appTop p.appTop,
      ← Scheme.Hom.comp_appTop, comp_over p (Spec (.of K))]

section PullbackInvariants

variable {K : Type u} [Field K] [CharZero K]
variable {X W : Scheme.{u}} [Scheme.Over X (Spec (.of K))] [Scheme.Over W (Spec (.of K))]
variable {p : W ⟶ X} [p.IsOver (Spec (.of K))]
variable {G : Type v} [Group G] {σ : G →* Aut W}

section GlobalEquiv

private lemma invariantGlobalSectionsHom_injective [Finite G]
    (hσp : ∀ g : G, (σ g).asIso.hom ≫ p = p)
    (hbasis : ∀ (x : X) (O : X.Opens), x ∈ O →
      ∃ U : X.Opens, x ∈ U ∧ U ≤ O ∧ IsAffineOpen U ∧ IsAffineOpen (p ⁻¹ᵁ U) ∧
        Function.Injective (p.app U).hom ∧
        (∀ b : Γ(W, p ⁻¹ᵁ U),
          (let _ := Scheme.sectionsMulSemiringAction σ (preimage_isInvariant_of_comp_eq hσp U)
            ∀ g : G, g • b = b) → b ∈ Set.range (p.app U).hom))
    (M : X.Modules) [M.IsQuasicoherent] :
    Function.Injective (invariantGlobalSectionsHom K hσp M) := by
  intro s₁ s₂ h
  refine TopCat.Presheaf.section_ext
    (⟨M.presheaf, M.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat X) ⊤ s₁ s₂ fun x _ ↦ ?_
  obtain ⟨U, hxU, _, hU, hV, hinj, hrange⟩ := hbasis x ⊤ trivial
  have hres : M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op s₁ =
      M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op s₂ := by
    refine (pullbackSections_bijective_invariants_of_isAffineOpen K hσp M
      hU hV hinj hrange).1 (Subtype.ext ?_)
    have hres_eq (t' : Γ(M, ⊤)) :
        ((Scheme.Modules.pullback p).obj M).presheaf.map
          (homOfLE (le_top : p ⁻¹ᵁ U ≤ ⊤)).op
          (p.pullbackSectionsLE M ⊤ ⊤ p.preimage_top.ge t') =
        p.pullbackSections M U (M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op t') := by
      rw [Scheme.Hom.pullbackSectionsLE_apply, ← ConcreteCategory.comp_apply,
        ← Functor.map_comp, ← op_comp]
      have hhom : homOfLE (le_top : p ⁻¹ᵁ U ≤ ⊤) ≫ homOfLE p.preimage_top.ge =
          (TopologicalSpace.Opens.map p.base).map (homOfLE (le_top : U ≤ ⊤)) :=
        Subsingleton.elim _ _
      rw [hhom, Scheme.Hom.pullbackSections_restrict]
    dsimp only
    rw [← hres_eq s₁, ← hres_eq s₂]
    exact congrArg (((Scheme.Modules.pullback p).obj M).presheaf.map
      (homOfLE (le_top : p ⁻¹ᵁ U ≤ ⊤)).op) (Subtype.ext_iff.mp h)
  rw [← TopCat.Presheaf.germ_res_apply M.presheaf (homOfLE (le_top : U ≤ ⊤)) x hxU s₁,
    ← TopCat.Presheaf.germ_res_apply M.presheaf (homOfLE (le_top : U ≤ ⊤)) x hxU s₂, hres]

private lemma invariantGlobalSectionsHom_surjective [Finite G]
    (hσp : ∀ g : G, (σ g).asIso.hom ≫ p = p)
    (hbasis : ∀ (x : X) (O : X.Opens), x ∈ O →
      ∃ U : X.Opens, x ∈ U ∧ U ≤ O ∧ IsAffineOpen U ∧ IsAffineOpen (p ⁻¹ᵁ U) ∧
        Function.Injective (p.app U).hom ∧
        (∀ b : Γ(W, p ⁻¹ᵁ U),
          (let _ := Scheme.sectionsMulSemiringAction σ (preimage_isInvariant_of_comp_eq hσp U)
            ∀ g : G, g • b = b) → b ∈ Set.range (p.app U).hom))
    (M : X.Modules) [M.IsQuasicoherent] :
    Function.Surjective (invariantGlobalSectionsHom K hσp M) := by
  rintro ⟨t, ht⟩
  let J := {U : X.Opens // IsAffineOpen U ∧ IsAffineOpen (p ⁻¹ᵁ U) ∧
    Function.Injective (p.app U).hom ∧
    (∀ b : Γ(W, p ⁻¹ᵁ U),
      (let _ := Scheme.sectionsMulSemiringAction σ (preimage_isInvariant_of_comp_eq hσp U)
        ∀ g : G, g • b = b) → b ∈ Set.range (p.app U).hom)}
  have hcov : ⊤ ≤ ⨆ U : J, U.1 := fun x _ ↦ by
    obtain ⟨U, hx, _, h1, h2, h3, h4⟩ := hbasis x ⊤ trivial
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨U, h1, h2, h3, h4⟩, hx⟩
  have hinj_U (U : J) : Function.Injective (fun s : Γ(M, U.1) ↦
      p.pullbackSections M U.1 s) := fun s₁ s₂ h ↦
    (pullbackSections_bijective_invariants_of_isAffineOpen K hσp M U.2.1 U.2.2.1 U.2.2.2.1
      U.2.2.2.2).1 (Subtype.ext h)
  have hbij (U : J) := pullbackSections_bijective_invariants_of_isAffineOpen K hσp M
    U.2.1 U.2.2.1 U.2.2.2.1 U.2.2.2.2
  choose sec hsec using fun U : J ↦ (hbij U).2
    ⟨((Scheme.Modules.pullback p).obj M).presheaf.map
        (homOfLE (le_top : p ⁻¹ᵁ U.1 ≤ ⊤)).op t,
      fun g ↦ by
        have h1 := pullbackSectionsAct_restrict hσp M (Scheme.Opens.IsInvariant.top σ)
          (preimage_isInvariant_of_comp_eq hσp U.1) le_top g t
        rw [ht g] at h1
        exact h1.symm⟩
  have hsec_eq (U : J) : p.pullbackSections M U.1 (sec U) =
      ((Scheme.Modules.pullback p).obj M).presheaf.map (homOfLE le_top).op t :=
    congrArg Subtype.val (hsec U)
  have hcompat : ∀ U V : J,
      M.presheaf.map (homOfLE (inf_le_left : U.1 ⊓ V.1 ≤ U.1)).op (sec U) =
        M.presheaf.map (homOfLE (inf_le_right : U.1 ⊓ V.1 ≤ V.1)).op (sec V) := by
    intro U V
    refine TopCat.Presheaf.section_ext
      (⟨M.presheaf, M.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat X) (U.1 ⊓ V.1) _ _ fun x hx ↦ ?_
    obtain ⟨W₀, hxW, hWle, h1, h2, h3, h4⟩ := hbasis x (U.1 ⊓ V.1) hx
    let T : J := ⟨W₀, h1, h2, h3, h4⟩
    have hres : M.presheaf.map (homOfLE hWle).op
          (M.presheaf.map (homOfLE (inf_le_left : U.1 ⊓ V.1 ≤ U.1)).op (sec U)) =
        M.presheaf.map (homOfLE hWle).op
          (M.presheaf.map (homOfLE (inf_le_right : U.1 ⊓ V.1 ≤ V.1)).op (sec V)) := by
      apply hinj_U T
      dsimp only
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp,
        ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp,
        ← Scheme.Hom.pullbackSections_restrict, ← Scheme.Hom.pullbackSections_restrict,
        hsec_eq U, hsec_eq V, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
        ← ConcreteCategory.comp_apply, ← Functor.map_comp]
      rfl
    rw [← TopCat.Presheaf.germ_res_apply M.presheaf (homOfLE hWle) x hxW _,
      ← TopCat.Presheaf.germ_res_apply M.presheaf (homOfLE hWle) x hxW _, hres]
  obtain ⟨s, hs, _⟩ := TopCat.Sheaf.existsUnique_gluing'
    (⟨M.presheaf, M.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat X) (fun U : J ↦ U.1) ⊤
    (fun _ ↦ homOfLE le_top) hcov sec hcompat
  refine ⟨s, Subtype.ext ?_⟩
  have hpcov : (⊤ : W.Opens) ≤ ⨆ U : J, p ⁻¹ᵁ U.1 := by
    rw [← Scheme.Hom.preimage_iSup, ← Scheme.Hom.preimage_top]
    exact Set.preimage_mono hcov
  refine TopCat.Presheaf.section_ext
    (⟨((Scheme.Modules.pullback p).obj M).presheaf,
      ((Scheme.Modules.pullback p).obj M).isSheaf⟩ : TopCat.Sheaf AddCommGrpCat W)
    ⊤ _ t fun x hx ↦ ?_
  obtain ⟨U, hxU⟩ := TopologicalSpace.Opens.mem_iSup.mp (hpcov hx)
  have hres : ((Scheme.Modules.pullback p).obj M).presheaf.map
        (homOfLE (le_top : p ⁻¹ᵁ U.1 ≤ ⊤)).op (invariantGlobalSectionsHom K hσp M s).1 =
      ((Scheme.Modules.pullback p).obj M).presheaf.map
        (homOfLE (le_top : p ⁻¹ᵁ U.1 ≤ ⊤)).op t := by
    change ((Scheme.Modules.pullback p).obj M).presheaf.map
        (homOfLE (le_top : p ⁻¹ᵁ U.1 ≤ ⊤)).op
        (p.pullbackSectionsLE M ⊤ ⊤ p.preimage_top.ge s) = _
    rw [Scheme.Hom.pullbackSectionsLE_apply, ← ConcreteCategory.comp_apply,
      ← Functor.map_comp, ← op_comp]
    have hhom : homOfLE (le_top : p ⁻¹ᵁ U.1 ≤ ⊤) ≫ homOfLE p.preimage_top.ge =
        (TopologicalSpace.Opens.map p.base).map (homOfLE (le_top : U.1 ≤ ⊤)) :=
      Subsingleton.elim _ _
    rw [hhom, Scheme.Hom.pullbackSections_restrict, hs U, hsec_eq U]
  rw [← TopCat.Presheaf.germ_res_apply ((Scheme.Modules.pullback p).obj M).presheaf
      (homOfLE (le_top : p ⁻¹ᵁ U.1 ≤ ⊤)) x hxU _,
    ← TopCat.Presheaf.germ_res_apply ((Scheme.Modules.pullback p).obj M).presheaf
      (homOfLE (le_top : p ⁻¹ᵁ U.1 ≤ ⊤)) x hxU t, hres]

/-- For a morphism `p : W ⟶ X` with finite group action `σ` over `X` having an invariant affine
quotient basis, global sections of any quasicoherent `M` identify `K`-linearly with the `G`-fixed
global sections of `p^* M`. -/
@[no_expose] noncomputable def invariantGlobalSectionsLinearEquiv [Finite G]
    (hσp : ∀ g : G, (σ g).asIso.hom ≫ p = p)
    (hbasis : ∀ (x : X) (O : X.Opens), x ∈ O →
      ∃ U : X.Opens, x ∈ U ∧ U ≤ O ∧ IsAffineOpen U ∧ IsAffineOpen (p ⁻¹ᵁ U) ∧
        Function.Injective (p.app U).hom ∧
        (∀ b : Γ(W, p ⁻¹ᵁ U),
          (let _ := Scheme.sectionsMulSemiringAction σ (preimage_isInvariant_of_comp_eq hσp U)
            ∀ g : G, g • b = b) → b ∈ Set.range (p.app U).hom))
    (M : X.Modules) [M.IsQuasicoherent] :
    Γ(M, ⊤) ≃ₗ[K] ↥(invariantPullbackSectionsSubmodule (K := K) hσp M) :=
  LinearEquiv.ofBijective (invariantGlobalSectionsHom K hσp M)
    ⟨invariantGlobalSectionsHom_injective hσp hbasis M,
      invariantGlobalSectionsHom_surjective hσp hbasis M⟩

end GlobalEquiv

end PullbackInvariants

/-! ### 3. Trace of Reynolds Projector -/

section TraceProjector

open Module (finrank)

/-- Submodule of `G`-fixed vectors for a linear representation `ρ`. -/
def fixedPointSubmodule {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {G : Type*} (ρ : G → (V →ₗ[K] V)) : Submodule K V where
  carrier := {v : V | ∀ g : G, ρ g v = v}
  zero_mem' := fun _ ↦ map_zero _
  add_mem' := fun ha hb g ↦ by rw [map_add, ha g, hb g]
  smul_mem' := fun c _ ha g ↦ by rw [map_smul, ha g]

private lemma linearMap_idempotent_trace_eq_finrank_range {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (P : V →ₗ[K] V) (hP : P.comp P = P) :
    LinearMap.trace K V P = (finrank K (LinearMap.range P) : K) := by
  classical
  let bW := Module.Basis.ofVectorSpace K (LinearMap.range P)
  let bZ := Module.Basis.ofVectorSpace K (LinearMap.ker P)
  let e : (LinearMap.range P × LinearMap.ker P) ≃ₗ[K] V :=
    { toFun := fun p ↦ p.1.1 + p.2.1
      invFun := fun v ↦
        ⟨⟨P v, v, rfl⟩,
         ⟨v - P v, by
           have hPv : P (P v) = P v := LinearMap.congr_fun hP v
           rw [LinearMap.mem_ker, map_sub, hPv, sub_self]⟩⟩
      left_inv := fun ⟨⟨_, w, rfl⟩, ⟨z, hz⟩⟩ ↦ by
        have hz0 : P z = 0 := LinearMap.mem_ker.mp hz
        have hPw : P (P w) = P w := LinearMap.congr_fun hP w
        ext
        · simp [hPw, hz0]
        · simp [hPw, hz0]
      right_inv := fun v ↦ by simp
      map_add' := fun _ _ ↦ by simp; abel
      map_smul' := fun _ _ ↦ by simp }
  let b := (bW.prod bZ).map e
  rw [LinearMap.trace_eq_matrix_trace K b P]
  have hdiag : ∀ i, Matrix.diag (LinearMap.toMatrix b b P) i =
      if i.isLeft then (1 : K) else 0 := by
    intro i
    rcases i with iW | iZ
    · simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, Sum.isLeft_inl, ↓reduceIte]
      have hbi : b (Sum.inl iW) = (bW iW : V) := by
        change ((bW.prod bZ) (Sum.inl iW)).1.1 + ((bW.prod bZ) (Sum.inl iW)).2.1 = (bW iW : V)
        simp
      have hPbi : P (b (Sum.inl iW)) = b (Sum.inl iW) := by
        rw [hbi]
        obtain ⟨y, hy⟩ := (bW iW).2
        rw [← hy]
        exact LinearMap.congr_fun hP y
      rw [hPbi, b.repr_self, Finsupp.single_eq_same]
    · simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, Sum.isLeft_inr]
      have hbi : b (Sum.inr iZ) = (bZ iZ : V) := by
        change ((bW.prod bZ) (Sum.inr iZ)).1.1 + ((bW.prod bZ) (Sum.inr iZ)).2.1 = (bZ iZ : V)
        simp
      have hPbi : P (b (Sum.inr iZ)) = 0 := by
        rw [hbi]
        exact LinearMap.mem_ker.mp (bZ iZ).2
      rw [hPbi, map_zero, Finsupp.zero_apply]
      rfl
  rw [Matrix.trace, Finset.sum_congr rfl fun i _ ↦ hdiag i, Finset.sum_boole]
  have hcnt : (Finset.univ.filter fun i :
      Module.Basis.ofVectorSpaceIndex K (LinearMap.range P) ⊕
      Module.Basis.ofVectorSpaceIndex K (LinearMap.ker P) ↦ i.isLeft).card =
      finrank K (LinearMap.range P) := by
    rw [Module.finrank_eq_card_basis bW, Finset.card_filter, Fintype.sum_sum_type]
    simp
  exact congrArg (Nat.cast (R := K)) hcnt

/-- If a finite group `G` acts `K`-linearly on a finite-dimensional `K`-vector space `V`
(`CharZero K`) such that `Tr(ρ g) = 0` for all `g ≠ 1`, then `dim V = |G| * dim V^G`. -/
theorem finrank_eq_card_mul_finrank_fixedPoints {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {G : Type*} [Group G] [Fintype G]
    (ρ : G → (V →ₗ[K] V)) (h1 : ρ 1 = LinearMap.id)
    (hmul : ∀ g h : G, ρ (g * h) = (ρ g).comp (ρ h))
    (htrace : ∀ g : G, g ≠ 1 → LinearMap.trace K V (ρ g) = 0) :
    finrank K V = Fintype.card G * finrank K ↥(fixedPointSubmodule ρ) := by
  classical
  let invCard : K := ((Fintype.card G : ℕ) : K)⁻¹
  let P : V →ₗ[K] V := invCard • ∑ g : G, ρ g
  have hP_comp : ∀ g : G, (ρ g).comp P = P := fun g ↦ by
    ext v
    simp only [P, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply, map_smul,
      map_sum]
    congr 1
    refine Finset.sum_equiv (Equiv.mulLeft g) (by simp) fun h _ ↦ ?_
    change (ρ g) ((ρ h) v) = (ρ (g * h)) v
    rw [hmul, LinearMap.comp_apply]
  have hP_idem : P.comp P = P := by
    ext v
    change (invCard • ∑ g : G, ρ g) (P v) = P v
    simp only [LinearMap.smul_apply, LinearMap.sum_apply]
    have hterm : ∀ g : G, ρ g (P v) = P v := fun g ↦ LinearMap.congr_fun (hP_comp g) v
    simp only [hterm, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul K (Fintype.card G) (P v), smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_smul]
  have hrange_eq : ∀ v : V, v ∈ LinearMap.range P ↔ ∀ g : G, ρ g v = v := fun v ↦ by
    constructor
    · rintro ⟨w, rfl⟩ g
      exact LinearMap.congr_fun (hP_comp g) w
    · intro hv
      refine ⟨v, ?_⟩
      simp only [P, LinearMap.smul_apply, LinearMap.sum_apply, hv, Finset.sum_const,
        Finset.card_univ]
      rw [← Nat.cast_smul_eq_nsmul K (Fintype.card G) v, smul_smul,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_smul]
  let eRng : LinearMap.range P ≃ₗ[K] ↥(fixedPointSubmodule ρ) :=
    { toFun := fun ⟨v, hv⟩ ↦ ⟨v, (hrange_eq v).mp hv⟩
      invFun := fun ⟨v, hv⟩ ↦ ⟨v, (hrange_eq v).mpr hv⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have htr1 := linearMap_idempotent_trace_eq_finrank_range P hP_idem
  have htr2 : LinearMap.trace K V P = invCard * (finrank K V : K) := by
    simp only [P, map_smul, map_sum, smul_eq_mul]
    rw [Finset.sum_eq_single (1 : G)]
    · rw [h1, LinearMap.trace_id]
    · intro g _ hg
      exact htrace g hg
    · intro hnot
      exact (hnot (Finset.mem_univ (1 : G))).elim
  have hmul_eq : (finrank K V : K) =
      (Fintype.card G : K) * (finrank K (LinearMap.range P) : K) := by
    have heq := htr2.symm.trans htr1
    have hcard : (Fintype.card G : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    calc (finrank K V : K)
        = (Fintype.card G : K) * (invCard * (finrank K V : K)) := by
          rw [← mul_assoc, mul_inv_cancel₀ hcard, one_mul]
      _ = (Fintype.card G : K) * (finrank K (LinearMap.range P) : K) := by rw [heq]
  rw [← eRng.finrank_eq]
  exact_mod_cast hmul_eq

end TraceProjector

/-! ### 4. Fano Inheritance and Hilbert Polynomials Along Finite Étale Covers -/

section FanoEtaleCover

variable (K : Type u) [Field K] [CharZero K]
variable {X W : Scheme.{u}} [Scheme.Over X (Spec (.of K))] [Scheme.Over W (Spec (.of K))]

/-- Along an étale morphism `p : W ⟶ X` of smooth `K`-schemes, `ω_{W/K} ≅ p^* ω_{X/K}`. -/
noncomputable def canonicalSheafPullbackEtaleIso (p : W ⟶ X) [p.IsOver (Spec (.of K))]
    [Etale p] [Smooth (X ↘ Spec (.of K))] [Smooth (W ↘ Spec (.of K))] :
    canonicalSheaf K W ≅ (InvertibleSheaf.pullback p).obj (canonicalSheaf K X) :=
  let isoDiff : FiniteLocallyFreeSheaf.relativeDifferentials K W ≅
      (FiniteLocallyFreeSheaf.pullback p).obj (FiniteLocallyFreeSheaf.relativeDifferentials K X) :=
    ObjectProperty.isoMk (Scheme.Modules.isFiniteLocallyFree W)
      (eqToIso (FiniteLocallyFreeSheaf.relativeDifferentials_obj K W) ≪≫
        (Scheme.Hom.differentialsIsoRelativeDifferentials K W).symm ≪≫
        eqToIso (congrArg Scheme.Hom.differentials (comp_over p (Spec (.of K))).symm) ≪≫
        (Scheme.Hom.differentialsPullbackEtaleIso p (X ↘ Spec (.of K))).symm ≪≫
        (Scheme.Modules.pullback p).mapIso
          (Scheme.Hom.differentialsIsoRelativeDifferentials K X) ≪≫
        eqToIso ((congrArg ((Scheme.Modules.pullback p).obj)
          (FiniteLocallyFreeSheaf.relativeDifferentials_obj K X).symm).trans
          (FiniteLocallyFreeSheaf.pullback_obj_obj p
            (FiniteLocallyFreeSheaf.relativeDifferentials K X)).symm))
  eqToIso (FiniteLocallyFreeSheaf.determinantCore_obj _).symm ≪≫
    (FiniteLocallyFreeSheaf.determinantCore W).mapIso (Core.isoMk isoDiff) ≪≫
    eqToIso (FiniteLocallyFreeSheaf.determinantCore_obj _) ≪≫
    (FiniteLocallyFreeSheaf.pullbackDetIso p
      (FiniteLocallyFreeSheaf.relativeDifferentials K X)).symm

/-- Along an étale morphism `p : W ⟶ X` of smooth `K`-schemes,
`ω_{W/K}^∨ ≅ p^* ω_{X/K}^∨`. -/
noncomputable def anticanonicalSheafPullbackEtaleIso (p : W ⟶ X) [p.IsOver (Spec (.of K))]
    [Etale p] [Smooth (X ↘ Spec (.of K))] [Smooth (W ↘ Spec (.of K))] :
    anticanonicalSheaf K W ≅ (InvertibleSheaf.pullback p).obj (anticanonicalSheaf K X) := by
  let L := canonicalSheaf K X
  let E := (InvertibleSheaf.toFiniteLocallyFree X).obj L
  have hL1 : (SheafOfModules.isInvertible W).ι.obj
      (InvertibleSheaf.dual ((InvertibleSheaf.pullback p).obj L)) =
      (Scheme.Modules.isFiniteLocallyFree W).ι.obj
        (FiniteLocallyFreeSheaf.dual ((FiniteLocallyFreeSheaf.pullback p).obj E)) := by
    change (InvertibleSheaf.dual ((InvertibleSheaf.pullback p).obj L)).obj =
      (FiniteLocallyFreeSheaf.dual ((FiniteLocallyFreeSheaf.pullback p).obj E)).obj
    rw [InvertibleSheaf.dual_obj, InvertibleSheaf.pullback_obj_obj,
      FiniteLocallyFreeSheaf.dual_obj, FiniteLocallyFreeSheaf.pullback_obj_obj,
      ObjectProperty.ιOfLE_obj_obj]
    rfl
  have hL2 : (Scheme.Modules.isFiniteLocallyFree W).ι.obj
      ((FiniteLocallyFreeSheaf.pullback p).obj (FiniteLocallyFreeSheaf.dual E)) =
      (SheafOfModules.isInvertible W).ι.obj
        ((InvertibleSheaf.pullback p).obj (InvertibleSheaf.dual L)) := by
    change ((FiniteLocallyFreeSheaf.pullback p).obj (FiniteLocallyFreeSheaf.dual E)).obj =
      ((InvertibleSheaf.pullback p).obj (InvertibleSheaf.dual L)).obj
    rw [FiniteLocallyFreeSheaf.pullback_obj_obj, FiniteLocallyFreeSheaf.dual_obj,
      ObjectProperty.ιOfLE_obj_obj, InvertibleSheaf.pullback_obj_obj, InvertibleSheaf.dual_obj]
    rfl
  exact InvertibleSheaf.dualCongr (canonicalSheafPullbackEtaleIso K p) ≪≫
    ObjectProperty.isoMk (SheafOfModules.isInvertible W)
      (eqToIso hL1 ≪≫
        (Scheme.Modules.isFiniteLocallyFree W).ι.mapIso
          (FiniteLocallyFreeSheaf.pullbackDualIso p E).symm ≪≫
        eqToIso hL2)

omit [CharZero K] in
/-- A finite étale cover `p : W ⟶ X` (`Nonempty W`) of a smooth Fano variety over `K` is smooth
Fano and projective over `K`. -/
theorem isSmoothFanoOver_and_isProjective_of_finite_etale
    (hX : X.IsSmoothFanoOver K) (p : W ⟶ X) [p.IsOver (Spec (.of K))]
    [IsFinite p] [Etale p] (hne : Nonempty W) :
    W.IsSmoothFanoOver K ∧ W.IsProjectiveOver K := by
  have _ : Smooth (X ↘ Spec (.of K)) := hX.smooth
  have _ : IsProper (X ↘ Spec (.of K)) := hX.isProper
  have hsmW : Smooth (W ↘ Spec (.of K)) := by
    rw [← comp_over p (Spec (.of K))]
    infer_instance
  have hprW : IsProper (W ↘ Spec (.of K)) := by
    rw [← comp_over p (Spec (.of K))]
    infer_instance
  have hα : LineBundleClass.pullback p (anticanonicalClass K X) = anticanonicalClass K W := by
    rw [anticanonicalClass_def, anticanonicalClass_def, LineBundleClass.pullback_mk,
      LineBundleClass.mk_eq_mk_iff]
    exact ⟨((SheafOfModules.isInvertible W).ι.mapIso
      (anticanonicalSheafPullbackEtaleIso K p)).symm⟩
  have hamp : (anticanonicalClass K W).IsAmple :=
    hα ▸ hX.isAmple_anticanonicalClass.pullback_of_isFinite p
  have hFano : W.IsSmoothFanoOver K := ⟨hne, hsmW, hprW, hamp⟩
  have _ : LocallyOfFiniteType (W ↘ Spec (.of K)) := inferInstance
  obtain ⟨N, _, hva⟩ := hamp.exists_forall_ge_pow_isVeryAmple K
  obtain ⟨n, i_L, hi_L, _, _⟩ :=
    (LineBundleClass.isVeryAmple_iff_exists_isClosedImmersion (R := K)).mp (hva N le_rfl)
  exact ⟨hFano, Scheme.IsProjectiveOver.of_isClosedImmersion K i_L⟩

omit [CharZero K] in
private lemma finrank_cohomology_zero_unit_of_isIntegral {Z : Scheme.{u}}
    [IsAlgClosed K] [Scheme.Over Z (Spec (.of K))] [IsProper (Z ↘ Spec (.of K))] [IsIntegral Z] :
    Module.finrank K (Scheme.Modules.Cohomology (𝟙_ Z.Modules) 0) = 1 := by
  rw [Scheme.Modules.finrank_cohomology_zero_eq_finrank_globalSections K]
  have hbij : Function.Bijective (Z ↘ Spec (.of K)).appTop :=
    Z.appTop_bijective_of_isAlgClosed_of_isReduced_of_connectedSpace K
  have hbase : Function.Bijective (Scheme.Modules.baseRingToGlobalSections K Z) := by
    have hcomp : Scheme.Modules.baseRingToGlobalSections K Z =
        (Z ↘ Spec (.of K)).appTop.hom.comp (Scheme.ΓSpecIso (.of K)).inv.hom := by
      ext c
      exact Scheme.Modules.baseRingToGlobalSections_apply K Z c
    rw [hcomp]
    exact hbij.comp (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of K)).inv)
  let eLin : K ≃ₗ[K] Γ(𝟙_ Z.Modules, ⊤) :=
    { toFun := fun c ↦ (Scheme.Modules.baseRingToGlobalSections K Z c : Γ(Z, ⊤))
      invFun := Function.surjInv hbase.2
      left_inv := Function.leftInverse_surjInv hbase
      right_inv := Function.rightInverse_surjInv hbase.2
      map_add' := fun a b ↦ map_add (Scheme.Modules.baseRingToGlobalSections K Z) a b
      map_smul' := fun a b ↦ by
        change Scheme.Modules.baseRingToGlobalSections K Z (a * b) =
          Scheme.Modules.baseRingToGlobalSections K Z a *
            Scheme.Modules.baseRingToGlobalSections K Z b
        exact map_mul (Scheme.Modules.baseRingToGlobalSections K Z) a b }
  rw [← eLin.finrank_eq, Module.finrank_self]

private lemma subsingleton_cohomology_anticanonical_npow {Z : Scheme.{u}}
    [Scheme.Over Z (Spec (.of K))] [Z.IsSmoothProjectiveVarietyOver K] [Z.IsSmoothFanoOver K]
    (n : ℕ) [SmoothOfRelativeDimension n (Z ↘ Spec (.of K))]
    (m : ℕ) (_hm : 1 ≤ m) (d : ℕ) (q : ℕ) (hq : 0 < q) :
    let _ := SmoothOfRelativeDimension.smooth n (Z ↘ Spec (.of K))
    Subsingleton (Scheme.Modules.Cohomology
      (((anticanonicalSheaf K Z).npow m).npow d).obj q) := by
  let _ := SmoothOfRelativeDimension.smooth n (Z ↘ Spec (.of K))
  let B : InvertibleSheaf Z := (anticanonicalSheaf K Z).npow (1 + m * d)
  have hB : B.IsAmple := by
    have hmk : LineBundleClass.mk B = (anticanonicalClass K Z) ^ (1 + m * d) := by
      rw [InvertibleSheaf.mk_npow, anticanonicalClass_def]
    exact InvertibleSheaf.isAmple_iff.mpr
      (hmk ▸ (inferInstance : Z.IsSmoothFanoOver K).isAmple_anticanonicalClass.pow (by omega))
  have hvan := PaperLib.AlgebraicGeometry.kodaira_vanishing_char_zero (K := K) n B hB q hq
  have hmk : LineBundleClass.mk (((anticanonicalSheaf K Z).npow m).npow d) =
      LineBundleClass.mk ((canonicalSheaf K Z).tensorProduct B) := by
    rw [InvertibleSheaf.mk_npow, InvertibleSheaf.mk_npow, LineBundleClass.mk_tensorProduct,
      InvertibleSheaf.mk_npow, mk_canonicalSheaf, mk_anticanonicalSheaf, ← pow_mul,
      pow_add, pow_one, ← mul_assoc, canonicalClass_mul_anticanonicalClass, one_mul]
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk
  let eObj : ((canonicalSheaf K Z).obj ⊗ B.obj) ≅
      (((anticanonicalSheaf K Z).npow m).npow d).obj :=
    (InvertibleSheaf.tensorProductObjIso (canonicalSheaf K Z) B).symm ≪≫ e.symm
  have _ : Subsingleton (Scheme.Modules.Cohomology ((canonicalSheaf K Z).obj ⊗ B.obj) q) := hvan
  exact (Scheme.Modules.cohomologyBaseLinearEquivOfIso K eObj q).symm.toEquiv.subsingleton

/-- For a smooth projective Fano variety `Z` over an algebraically closed field `K` of char 0 and
`L = (anticanonicalSheaf K Z).npow m` (`m ≥ 1`), `hilbertPoly K n (𝟙_ Z.Modules) L` evaluates
at every `d : ℕ` to `finrank K Γ((L.npow d).obj, ⊤)` and at `0` to `1`. -/
theorem hilbertPoly_fano_eval_nat_and_zero [IsAlgClosed K] {Z : Scheme.{u}}
    [Scheme.Over Z (Spec (.of K))] [Z.IsSmoothProjectiveVarietyOver K] [Z.IsSmoothFanoOver K]
    (n : ℕ) [SmoothOfRelativeDimension n (Z ↘ Spec (.of K))]
    (m : ℕ) (hm : 1 ≤ m) :
    let _ := SmoothOfRelativeDimension.smooth n (Z ↘ Spec (.of K))
    let L : InvertibleSheaf Z := (anticanonicalSheaf K Z).npow m
    (∀ d : ℕ, (hilbertPoly K n (𝟙_ Z.Modules) L).eval (d : ℚ) =
      (Module.finrank K Γ((L.npow d).obj, ⊤) : ℚ)) ∧
    (hilbertPoly K n (𝟙_ Z.Modules) L).eval 0 = 1 := by
  let _ := SmoothOfRelativeDimension.smooth n (Z ↘ Spec (.of K))
  let L : InvertibleSheaf Z := (anticanonicalSheaf K Z).npow m
  have _ : IsIntegral Z :=
    (inferInstance : Z.IsSmoothProjectiveVarietyOver K).toIsSmoothVarietyOver.toIsVarietyOver
      |>.toIsIntegral
  have _ : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian (Z ↘ Spec (.of K))
  have _ : (𝟙_ Z.Modules).IsCoherent := inferInstance
  have hL_amp : L.IsAmple := by
    have hmk : LineBundleClass.mk L = (anticanonicalClass K Z) ^ m := by
      rw [InvertibleSheaf.mk_npow, anticanonicalClass_def]
    exact InvertibleSheaf.isAmple_iff.mpr
      (hmk ▸ (inferInstance : Z.IsSmoothFanoOver K).isAmple_anticanonicalClass.pow hm)
  have hdim : topologicalKrullDim Z = (n : WithBot ℕ∞) :=
    TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension
      (Z ↘ Spec (.of K))
  have hsupp : supportDim (𝟙_ Z.Modules) ≤ (n : WithBot ℕ∞) :=
    (Topology.IsEmbedding.subtypeVal.isInducing.topologicalKrullDim_le).trans hdim.le
  have hev_nat (d : ℕ) : (hilbertPoly K n (𝟙_ Z.Modules) L).eval (d : ℚ) =
      (Module.finrank K Γ((L.npow d).obj, ⊤) : ℚ) := by
    have hz := hilbertPoly_eval_int K L hL_amp n (𝟙_ Z.Modules) hsupp L (d : ℤ)
    rw [Int.cast_natCast, sheafChi_congr K (λ_ (L.zpow (d : ℤ)).obj)] at hz
    have hmk : LineBundleClass.mk (L.zpow (d : ℤ)) = LineBundleClass.mk (L.npow d) := by
      rw [InvertibleSheaf.mk_zpow, zpow_natCast, ← InvertibleSheaf.mk_npow]
    obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk
    rw [hz, sheafChi_congr K e]
    have hpos : ∀ q : ℕ, 0 < q → Subsingleton (Scheme.Modules.Cohomology (L.npow d).obj q) :=
      fun q hq ↦ subsingleton_cohomology_anticanonical_npow K n m hm d q hq
    rw [sheafChi_eq_eulerCharBelow K (L.npow d).obj 1 (fun i hi ↦ hpos i (by omega)),
      Scheme.Modules.eulerCharBelow_succ, Scheme.Modules.eulerCharBelow_zero,
      Scheme.Modules.finrank_cohomology_zero_eq_finrank_globalSections K]
    simp
  refine ⟨hev_nat, ?_⟩
  have hev0 := hev_nat 0
  rw [Nat.cast_zero] at hev0
  rw [hev0]
  have hmk0 : LineBundleClass.mk (L.npow 0) = 1 := by rw [InvertibleSheaf.mk_npow, pow_zero]
  obtain ⟨e0⟩ := LineBundleClass.mk_eq_one_iff.mp hmk0
  have hfin0 : Module.finrank K Γ((L.npow 0).obj, ⊤) =
      Module.finrank K (Scheme.Modules.Cohomology (𝟙_ Z.Modules) 0) := by
    rw [← Scheme.Modules.finrank_cohomology_zero_eq_finrank_globalSections K]
    exact Scheme.Modules.finrank_cohomology_congr K e0 0
  rw [hfin0, finrank_cohomology_zero_unit_of_isIntegral K]
  norm_num

end FanoEtaleCover

end AlgebraicGeometry
