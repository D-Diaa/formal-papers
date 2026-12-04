module

public import Mathlib.Algebra.Group.Torsion
public import Mathlib.GroupTheory.Index
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LongExactSequence
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Shapiro
public import Mathlib.RepresentationTheory.Homological.GroupHomology.LongExactSequence
public import Mathlib.RepresentationTheory.Homological.GroupHomology.Shapiro
public import TauCeti.RepresentationTheory.Homological.GroupHomology.Shapiro
public import PaperLib.Algebra.ArithmeticGroups.WellRoundedRetract.SteinbergTransvections

import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Equivariant Finite-Stabilizer Cellular Spines and Homological Finiteness

General homological and cohomological finiteness criterion for discrete groups acting cellularly
with finite stabilizers and finitely many cell orbits on acyclic/contractible spines, proved via
Shapiro's lemma, contragredient `ℤ`-linear duality on projective chain modules, the long exact
homology and cohomology sequences, and Noetherianity of `ℤ`.

## Main declarations

* Coset permutation modules and contragredient duality:
  `cosetPermRep`, `cosetPermRep_ρ_single`, `CosetChainCarrier`, `finiteOrbitChainRep`,
  `finiteOrbitChainRep_ρ_apply`, `mkFiniteOrbitHom`, `mkFiniteOrbitHom_apply`,
  `mkFiniteOrbitHom_zero`, `canonicalSpineAugmentation`, `canonicalSpineAugmentation_apply`,
  `surjective_canonicalSpineAugmentation`, `isIso_canonicalSpineAugmentation_top`, `dualIntRep`,
  `dualIntRep_ρ_apply`, `module_finite_groupHomology_cosetPermRep`,
  `module_finite_groupCohomology_dual_cosetPermRep`,
  `module_finite_groupHomology_finiteOrbitChainRep`,
  `module_finite_groupCohomology_dual_finiteOrbitChainRep`.
* Equivariant 1-dimensional and `d`-dimensional finite-stabilizer spines:
  `shortExact_of_injective_surjective_exact`, `EquivariantCell1Spine`,
  `EquivariantFiniteResolution`, `EquivariantFiniteSpine`, `finiteOrbitChainResolution`,
  `EquivariantCell1Spine.toFiniteSpine`, `nonempty_finiteSpine_of_cell1Spine`,
  `module_finite_groupHomology_of_finiteSpine`, `module_finite_groupCohomology_of_finiteSpine`,
  `module_finite_groupHomology_of_cell1Spine`, `module_finite_groupCohomology_of_cell1Spine`,
  `module_finite_integralGroupCohomology_of_cell1Spine`,
  `subsingleton_groupHomology_of_finiteSpine_of_isMulTorsionFree`,
  `subsingleton_groupCohomology_of_finiteSpine_of_isMulTorsionFree`,
  `subsingleton_integralGroupCohomology_of_finiteSpine_of_isMulTorsionFree`.
* General concrete spine witnesses and orbifold Euler characteristics:
  `finiteGroupFiniteSpine`, `nonempty_finiteGroupFiniteSpine`, `finiteGroupCell1Spine`,
  `intCell1Spine`, `intTrivialFiniteResolution`, `subsingleton_groupHomology_int_of_gt_one`,
  `subsingleton_groupCohomology_int_of_gt_one`, `orbifoldEulerChar`, `orbifoldEulerChar_eq`,
  `orbifoldEulerChar_finiteGroupCell1Spine`, `orbifoldEulerChar_intCell1Spine`.
-/

@[expose] public section

noncomputable section

open CategoryTheory ShortComplex Rep Representation
open Algebra.ArithmeticGroups.SteinbergTransvections

namespace Algebra.ArithmeticGroups.EquivariantSpineHomology

/-! ### Section 1: Coset Permutation Modules, Shapiro's Lemma, and Contragredient Duality -/

section CosetChainModules

/-- Coset permutation `ℤ[G]`-module `ℤ[G ⧸ H]` on carrier `(G ⧸ H) →₀ ℤ`. -/
def cosetPermRep {G : Type} [Group G] (H : Subgroup G) : Rep.{0} ℤ G :=
  Rep.of (X := (G ⧸ H) →₀ ℤ)
    { toFun := fun g ↦ Finsupp.lmapDomain ℤ ℤ (g • · : G ⧸ H → G ⧸ H)
      map_one' := by
        refine Finsupp.lhom_ext' fun q ↦ LinearMap.ext_ring ?_
        simp
      map_mul' := fun g₁ g₂ ↦ by
        refine Finsupp.lhom_ext' fun q ↦ LinearMap.ext_ring ?_
        simp [mul_smul] }

/-- Action of `g : G` on a basis generator `Finsupp.single x c` of `cosetPermRep H`. -/
@[scoped simp]
theorem cosetPermRep_ρ_single {G : Type} [Group G] (H : Subgroup G) (g : G) (x : G ⧸ H) (c : ℤ) :
    (cosetPermRep H).ρ g (Finsupp.single x c) = Finsupp.single (g • x) c := by
  change (Finsupp.lmapDomain ℤ ℤ (g • · : G ⧸ H → G ⧸ H)) (Finsupp.single x c) = _
  simp

/-- Underlying `ℤ`-module carrier `∀ i : Fin m, (G ⧸ H i) →₀ ℤ` of `finiteOrbitChainRep H`. -/
abbrev CosetChainCarrier {G : Type} [Group G] {m : ℕ} (H : Fin m → Subgroup G) : Type :=
  ∀ i : Fin m, (G ⧸ H i) →₀ ℤ

/-- Finite direct sum `⨁_{i : Fin m} ℤ[G ⧸ H_i]` modeling equivariant cellular chain groups with
stabilizers `H_i ≤ G`. -/
def finiteOrbitChainRep {G : Type} [Group G] {m : ℕ} (H : Fin m → Subgroup G) : Rep.{0} ℤ G :=
  Rep.of (X := CosetChainCarrier H)
    { toFun := fun g ↦ LinearMap.pi fun i ↦
        Finsupp.lmapDomain ℤ ℤ (g • · : G ⧸ H i → G ⧸ H i) ∘ₗ LinearMap.proj i
      map_one' := by
        refine LinearMap.ext fun f ↦ funext fun i ↦ ?_
        change Finsupp.mapDomain ((1 : G) • ·) (f i) = f i
        have hid : ((1 : G) • · : G ⧸ H i → G ⧸ H i) = _root_.id := funext fun q ↦ one_smul G q
        rw [hid, Finsupp.mapDomain_id]
      map_mul' := fun g₁ g₂ ↦ by
        refine LinearMap.ext fun f ↦ funext fun i ↦ ?_
        change Finsupp.mapDomain ((g₁ * g₂) • ·) (f i) =
          Finsupp.mapDomain (g₁ • ·) (Finsupp.mapDomain (g₂ • ·) (f i))
        rw [← Finsupp.mapDomain_comp]
        congr 1
        ext q
        exact mul_smul g₁ g₂ q }

/-- Coordinatewise `G`-action on `finiteOrbitChainRep H`. -/
@[scoped simp]
theorem finiteOrbitChainRep_ρ_apply {G : Type} [Group G] {m : ℕ} (H : Fin m → Subgroup G)
    (g : G) (f : finiteOrbitChainRep H) (i : Fin m) :
    ((finiteOrbitChainRep H).ρ g f) i = Finsupp.mapDomain (g • ·) (f i) := by
  rfl

/-- Constructor for `Rep ℤ G` morphisms between `finiteOrbitChainRep` modules from an equivariant
`ℤ`-linear map on carriers. -/
def mkFiniteOrbitHom {G : Type} [Group G] {m₁ m₀ : ℕ} {H₁ : Fin m₁ → Subgroup G}
    {H₀ : Fin m₀ → Subgroup G} (f : CosetChainCarrier H₁ →ₗ[ℤ] CosetChainCarrier H₀)
    (hf : ∀ (g : G) (x : CosetChainCarrier H₁) (i : Fin m₀),
      f (fun j ↦ Finsupp.mapDomain (g • ·) (x j)) i = Finsupp.mapDomain (g • ·) (f x i)) :
    finiteOrbitChainRep H₁ ⟶ finiteOrbitChainRep H₀ :=
  Rep.ofHom
    { toLinearMap := f
      isIntertwining' := fun g ↦ LinearMap.ext fun x ↦ funext fun i ↦ hf g x i }

/-- Evaluation of `mkFiniteOrbitHom` on an element of `finiteOrbitChainRep H₁`. -/
@[scoped simp]
theorem mkFiniteOrbitHom_apply {G : Type} [Group G] {m₁ m₀ : ℕ} {H₁ : Fin m₁ → Subgroup G}
    {H₀ : Fin m₀ → Subgroup G} (f : CosetChainCarrier H₁ →ₗ[ℤ] CosetChainCarrier H₀)
    (hf : ∀ (g : G) (x : CosetChainCarrier H₁) (i : Fin m₀),
      f (fun j ↦ Finsupp.mapDomain (g • ·) (x j)) i = Finsupp.mapDomain (g • ·) (f x i))
    (x : finiteOrbitChainRep H₁) :
    (mkFiniteOrbitHom f hf).hom x = f (x : CosetChainCarrier H₁) := by
  rfl

/-- `mkFiniteOrbitHom` sends the zero linear map to the zero morphism in `Rep ℤ G`. -/
@[scoped simp]
theorem mkFiniteOrbitHom_zero {G : Type} [Group G] {m₁ m₀ : ℕ} {H₁ : Fin m₁ → Subgroup G}
    {H₀ : Fin m₀ → Subgroup G} :
    mkFiniteOrbitHom (H₁ := H₁) (H₀ := H₀) 0 (fun _ _ _ ↦ by simp) = 0 := by
  ext
  rfl

/-- Canonical `G`-equivariant augmentation `⨁_{i : Fin m₀} ℤ[G ⧸ H₀_i] ⟶ ℤ` summing all
coefficients across all `0`-cell orbits. -/
def canonicalSpineAugmentation {G : Type} [Group G] {m₀ : ℕ} (H₀ : Fin m₀ → Subgroup G) :
    finiteOrbitChainRep H₀ ⟶ Rep.trivial ℤ G ℤ :=
  Rep.ofHom
    { toLinearMap :=
        ∑ i : Fin m₀,
          (Finsupp.lsum ℤ fun _ : G ⧸ H₀ i ↦ LinearMap.id (R := ℤ) (M := ℤ)).comp
            (LinearMap.proj i)
      isIntertwining' := fun g ↦ LinearMap.ext fun y ↦ by
        simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.sum_apply,
          LinearMap.proj_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change (Finsupp.lsum ℤ fun _ : G ⧸ H₀ i ↦ LinearMap.id (R := ℤ) (M := ℤ))
          (Finsupp.mapDomain (g • ·) (y i)) =
          (Finsupp.lsum ℤ fun _ : G ⧸ H₀ i ↦ LinearMap.id (R := ℤ) (M := ℤ)) (y i)
        simp only [Finsupp.lsum_apply]
        rw [Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)] }

/-- Formula for `canonicalSpineAugmentation H₀` on a chain `y : finiteOrbitChainRep H₀`. -/
@[scoped simp]
theorem canonicalSpineAugmentation_apply {G : Type} [Group G] {m₀ : ℕ}
    (H₀ : Fin m₀ → Subgroup G) (y : finiteOrbitChainRep H₀) :
    (canonicalSpineAugmentation H₀).hom y =
      ∑ i : Fin m₀,
        (Finsupp.lsum ℤ fun _ : G ⧸ H₀ i ↦ LinearMap.id (R := ℤ) (M := ℤ))
          ((y : CosetChainCarrier H₀) i) := by
  let y' : CosetChainCarrier H₀ := y
  change (∑ i : Fin m₀,
    (Finsupp.lsum ℤ fun _ : G ⧸ H₀ i ↦ LinearMap.id (R := ℤ) (M := ℤ)).comp
      (LinearMap.proj i)) y' = _
  simp only [LinearMap.sum_apply, LinearMap.coe_comp, Function.comp_apply, LinearMap.proj_apply]
  rfl

/-- Whenever `0 < m₀`, `canonicalSpineAugmentation H₀` is surjective onto `ℤ`. -/
theorem surjective_canonicalSpineAugmentation {G : Type} [Group G] {m₀ : ℕ}
    (H₀ : Fin m₀ → Subgroup G) (hm : 0 < m₀) :
    Function.Surjective (canonicalSpineAugmentation H₀).hom := by
  classical
  intro c
  let i₀ : Fin m₀ := ⟨0, hm⟩
  let y₀ : finiteOrbitChainRep H₀ := Pi.single i₀ (Finsupp.single (QuotientGroup.mk (1 : G)) c)
  refine ⟨y₀, ?_⟩
  rw [canonicalSpineAugmentation_apply, Finset.sum_eq_single i₀]
  · simp [y₀]
  · intro j _ hj
    simp [y₀, Pi.single_eq_of_ne hj]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ i₀))

/-- Contragredient `ℤ`-linear dual `Hom_ℤ(M, ℤ)` of a `ℤ[G]`-module `M`. -/
def dualIntRep {G : Type} [Group G] (M : Rep.{0} ℤ G) : Rep.{0} ℤ G :=
  Rep.of (X := M.V →ₗ[ℤ] ℤ)
    { toFun := fun g ↦
        { toFun := fun φ ↦ φ.comp (M.ρ g⁻¹)
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      map_one' := by
        refine LinearMap.ext fun φ ↦ LinearMap.ext fun m ↦ ?_
        simp
      map_mul' := fun g₁ g₂ ↦ by
        refine LinearMap.ext fun φ ↦ LinearMap.ext fun m ↦ ?_
        simp [mul_inv_rev] }

/-- Action formula for the contragredient representation `dualIntRep M`. -/
@[scoped simp]
theorem dualIntRep_ρ_apply {G : Type} [Group G] (M : Rep.{0} ℤ G) (g : G)
    (φ : dualIntRep M) :
    (dualIntRep M).ρ g φ = ((φ : M.V →ₗ[ℤ] ℤ).comp (M.ρ g⁻¹) : dualIntRep M) := by
  rfl

private def dualIntRepMap {G : Type} [Group G] {M N : Rep.{0} ℤ G} (f : M ⟶ N) :
    dualIntRep N ⟶ dualIntRep M :=
  Rep.ofHom
    { toLinearMap :=
        { toFun := fun ψ ↦ ψ.comp f.hom.toLinearMap
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      isIntertwining' := fun g ↦ LinearMap.ext fun (ψ : N.V →ₗ[ℤ] ℤ) ↦ LinearMap.ext fun m ↦ by
        dsimp [dualIntRep]
        rw [Rep.hom_comm_apply] }

private def cosetPermRepIsoInd {G : Type} [Group G] (H : Subgroup G) :
    cosetPermRep H ≅ Rep.ind H.subtype (Rep.trivial ℤ H ℤ) := by
  let T : Rep.{0} ℤ H := Rep.trivial ℤ H ℤ
  let toIndFn : G ⧸ H → (ℤ →ₗ[ℤ] IndV H.subtype T.ρ) := fun q ↦
    Quotient.liftOn' q (fun g ↦ IndV.mk H.subtype T.ρ g⁻¹) fun a b hab ↦ by
      refine LinearMap.ext fun c ↦ ?_
      have hmem : a⁻¹ * b ∈ H := QuotientGroup.leftRel_apply.1 hab
      let h : H := ⟨b⁻¹ * a, by simpa using H.inv_mem hmem⟩
      have hmk := Coinvariants.mk_tmul_inv
        ((Representation.leftRegular ℤ G).comp H.subtype) T.ρ
        (MonoidAlgebra.single a⁻¹ (1 : ℤ)) c h
      have hact : ((Representation.leftRegular ℤ G).comp H.subtype) h
          (MonoidAlgebra.single a⁻¹ (1 : ℤ)) = MonoidAlgebra.single b⁻¹ (1 : ℤ) := by
        simp [Representation.leftRegular, ofMulAction_single, h]
      have htriv : T.ρ h⁻¹ c = c := rfl
      rw [hact, htriv] at hmk
      dsimp [IndV.mk]
      exact hmk
  let homLin : ((G ⧸ H) →₀ ℤ) →ₗ[ℤ] IndV H.subtype T.ρ :=
    { toFun := fun f ↦ f.sum fun q c ↦ toIndFn q c
      map_add' := fun f₁ f₂ ↦ Finsupp.sum_add_index' (fun _ ↦ map_zero _) (fun _ ↦ map_add _)
      map_smul' := fun r f ↦ by
        dsimp
        rw [Finsupp.sum_smul_index' (fun _ ↦ map_zero _), Finsupp.smul_sum]
        exact Finset.sum_congr rfl fun q _ ↦ map_smul (toIndFn q) r (f q) }
  have hhom_single : ∀ (g : G) (c : ℤ),
      homLin (Finsupp.single (QuotientGroup.mk g) c) = IndV.mk H.subtype T.ρ g⁻¹ c := by
    intro g c
    simp only [homLin, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.sum_single_index, map_zero]
    rfl
  let homMap : cosetPermRep H ⟶ Rep.ind H.subtype T :=
    Rep.ofHom
      { toLinearMap := homLin
        isIntertwining' := fun u ↦ by
          refine Finsupp.lhom_ext' fun q ↦ LinearMap.ext_ring ?_
          refine Quotient.inductionOn' q fun g ↦ ?_
          change homLin ((cosetPermRep H).ρ u (Finsupp.single (QuotientGroup.mk g) 1)) =
            Representation.ind H.subtype T.ρ u (homLin (Finsupp.single (QuotientGroup.mk g) 1))
          rw [cosetPermRep_ρ_single, hhom_single g 1]
          change homLin (Finsupp.single (QuotientGroup.mk (u * g)) 1) = _
          rw [hhom_single (u * g) 1, Representation.ind_mk, mul_inv_rev] }
  let q1 : G ⧸ H := QuotientGroup.mk (1 : G)
  let genH : T ⟶ Rep.res H.subtype (cosetPermRep H) :=
    Rep.ofHom
      { toLinearMap := Finsupp.lsingle q1
        isIntertwining' := fun h ↦ LinearMap.ext fun c ↦ by
          have hfix : h.1 • q1 = q1 := by
            change QuotientGroup.mk (h.1 * 1) = QuotientGroup.mk (1 : G)
            rw [mul_one]
            exact QuotientGroup.eq.2 (by simp)
          change Finsupp.single q1 c = (cosetPermRep H).ρ h.1 (Finsupp.single q1 c)
          rw [cosetPermRep_ρ_single, hfix] }
  let invMap : Rep.ind H.subtype T ⟶ cosetPermRep H :=
    (Rep.indResHomEquiv H.subtype T (cosetPermRep H)).symm genH
  have hinv_mk : ∀ (g : G) (c : ℤ),
      invMap.hom (IndV.mk H.subtype T.ρ g c) = Finsupp.single (QuotientGroup.mk g⁻¹) c := by
    intro g c
    have h1 : IndV.mk H.subtype T.ρ g c =
        Representation.ind H.subtype T.ρ g⁻¹ (IndV.mk H.subtype T.ρ 1 c) := by
      rw [Representation.ind_mk, one_mul, inv_inv]
    rw [h1, Rep.hom_comm_apply]
    have hunit : invMap.hom (IndV.mk H.subtype T.ρ 1 c) = Finsupp.single q1 c :=
      congrArg (fun φ : T ⟶ Rep.res H.subtype (cosetPermRep H) ↦ φ.hom c)
        ((Rep.indResHomEquiv H.subtype T (cosetPermRep H)).apply_symm_apply genH)
    rw [hunit, cosetPermRep_ρ_single]
    change Finsupp.single (QuotientGroup.mk (g⁻¹ * 1)) c = _
    rw [mul_one]
  refine { hom := homMap, inv := invMap, hom_inv_id := ?_, inv_hom_id := ?_ }
  · refine Rep.hom_ext (IntertwiningMap.ext (Finsupp.lhom_ext' fun q ↦ LinearMap.ext_ring ?_))
    refine Quotient.inductionOn' q fun g ↦ ?_
    change invMap.hom (homLin (Finsupp.single (QuotientGroup.mk g) 1)) =
      Finsupp.single (QuotientGroup.mk g) 1
    rw [hhom_single, hinv_mk, inv_inv]
  · refine Rep.hom_ext (IntertwiningMap.ext (IndV.hom_ext _ _ fun g ↦ LinearMap.ext fun c ↦ ?_))
    change homLin (invMap.hom (IndV.mk H.subtype T.ρ g c)) = IndV.mk H.subtype T.ρ g c
    rw [hinv_mk, hhom_single, inv_inv]

private def dualCosetPermRepIsoCoind {G : Type} [Group G] (H : Subgroup G) :
    dualIntRep (cosetPermRep H) ≅ Rep.coind H.subtype (Rep.trivial ℤ H ℤ) := by
  let T : Rep.{0} ℤ H := Rep.trivial ℤ H ℤ
  let homMap : dualIntRep (cosetPermRep H) ⟶ Rep.coind H.subtype T :=
    Rep.ofHom
      { toLinearMap :=
          { toFun := fun (φ : ((G ⧸ H) →₀ ℤ) →ₗ[ℤ] ℤ) ↦
              ⟨fun g ↦ φ (Finsupp.single (QuotientGroup.mk g⁻¹) 1), fun h g ↦ by
                change φ (Finsupp.single (QuotientGroup.mk (h.1 * g)⁻¹) 1) =
                  φ (Finsupp.single (QuotientGroup.mk g⁻¹) 1)
                have hq : (QuotientGroup.mk (h.1 * g)⁻¹ : G ⧸ H) = QuotientGroup.mk g⁻¹ := by
                  refine QuotientGroup.eq.2 ?_
                  have heq : ((h.1 * g)⁻¹)⁻¹ * g⁻¹ = h.1 := by group
                  rw [heq]
                  exact h.2
                rw [hq]⟩
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        isIntertwining' := fun u ↦ LinearMap.ext fun (φ : ((G ⧸ H) →₀ ℤ) →ₗ[ℤ] ℤ) ↦
          Subtype.ext (funext fun g ↦ by
            change φ ((cosetPermRep H).ρ u⁻¹ (Finsupp.single (QuotientGroup.mk g⁻¹) 1)) =
              φ (Finsupp.single (QuotientGroup.mk (g * u)⁻¹) 1)
            rw [cosetPermRep_ρ_single, mul_inv_rev]
            rfl) }
  let evalCoset (f : coindV H.subtype T.ρ) (q : G ⧸ H) : ℤ :=
    Quotient.liftOn' q (fun g ↦ f.1 g⁻¹) fun a b hab ↦ by
      have hmem : a⁻¹ * b ∈ H := QuotientGroup.leftRel_apply.1 hab
      let h : H := ⟨b⁻¹ * a, by simpa using H.inv_mem hmem⟩
      have hmul : h.1 * a⁻¹ = b⁻¹ := by simp [h, mul_assoc]
      rw [← hmul]
      exact (f.2 h a⁻¹).symm
  have heval_mk : ∀ (f : coindV H.subtype T.ρ) (g : G),
      evalCoset f (QuotientGroup.mk g) = f.1 g⁻¹ := fun _ _ ↦ rfl
  let invLin (f : coindV H.subtype T.ρ) : ((G ⧸ H) →₀ ℤ) →ₗ[ℤ] ℤ :=
    { toFun := fun d ↦ d.sum fun q c ↦ c * evalCoset f q
      map_add' := fun d₁ d₂ ↦
        Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)
      map_smul' := fun r d ↦ by
        dsimp
        rw [Finsupp.sum_smul_index' (fun _ ↦ zero_mul _), Finsupp.sum, Finsupp.sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [smul_eq_mul, mul_assoc] }
  have hinv_single : ∀ (f : coindV H.subtype T.ρ) (g : G) (c : ℤ),
      invLin f (Finsupp.single (QuotientGroup.mk g) c) = c * f.1 g⁻¹ := fun f g c ↦ by
    change ((Finsupp.single (QuotientGroup.mk g) c).sum fun q x ↦ x * evalCoset f q) = c * f.1 g⁻¹
    rw [Finsupp.sum_single_index (zero_mul (evalCoset f (QuotientGroup.mk g))), heval_mk]
  let invMap : Rep.coind H.subtype T ⟶ dualIntRep (cosetPermRep H) :=
    Rep.ofHom
      { toLinearMap :=
          { toFun := invLin
            map_add' := fun f₁ f₂ ↦ LinearMap.ext fun (d : (G ⧸ H) →₀ ℤ) ↦ by
              change ∑ q ∈ d.support, d q * evalCoset (f₁ + f₂) q =
                (∑ q ∈ d.support, d q * evalCoset f₁ q) +
                  (∑ q ∈ d.support, d q * evalCoset f₂ q)
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun q _ ↦
                Quotient.inductionOn' q fun _ ↦ mul_add _ _ _
            map_smul' := fun r f ↦ LinearMap.ext fun (d : (G ⧸ H) →₀ ℤ) ↦ by
              change ∑ q ∈ d.support, d q * evalCoset (r • f) q =
                r * ∑ q ∈ d.support, d q * evalCoset f q
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun q _ ↦
                Quotient.inductionOn' q fun _ ↦ mul_left_comm _ _ _ }
        isIntertwining' := fun u ↦ LinearMap.ext fun f ↦ LinearMap.ext fun d ↦ by
          let d' : (G ⧸ H) →₀ ℤ := d
          change invLin (Representation.coind H.subtype T.ρ u f) d' =
            invLin f (Finsupp.mapDomain (u⁻¹ • ·) d')
          refine Finsupp.induction_linear d' (by simp)
            (fun a b ha hb ↦ by rw [map_add, Finsupp.mapDomain_add, map_add, ha, hb]) fun q c ↦ ?_
          refine Quotient.inductionOn' q fun g ↦ ?_
          rw [Finsupp.mapDomain_single, hinv_single]
          change c * f.1 (g⁻¹ * u) = invLin f (Finsupp.single (QuotientGroup.mk (u⁻¹ * g)) c)
          rw [hinv_single, mul_inv_rev, inv_inv] }
  refine { hom := homMap, inv := invMap, hom_inv_id := ?_, inv_hom_id := ?_ }
  · refine Rep.hom_ext (IntertwiningMap.ext (LinearMap.ext fun φ ↦ LinearMap.ext fun d ↦ ?_))
    let φ' : ((G ⧸ H) →₀ ℤ) →ₗ[ℤ] ℤ := φ
    let d' : (G ⧸ H) →₀ ℤ := d
    change invLin (homMap.hom φ) d' = φ' d'
    refine Finsupp.induction_linear d' (by simp)
      (fun a b ha hb ↦ by rw [map_add, map_add, ha, hb]) fun q c ↦ ?_
    refine Quotient.inductionOn' q fun g ↦ ?_
    rw [hinv_single]
    change c * φ' (Finsupp.single (QuotientGroup.mk (g⁻¹)⁻¹) 1) =
      φ' (Finsupp.single (QuotientGroup.mk g) c)
    rw [inv_inv, ← smul_eq_mul, ← φ'.map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  · refine Rep.hom_ext (IntertwiningMap.ext (LinearMap.ext fun f ↦ Subtype.ext (funext fun g ↦ ?_)))
    change invLin f (Finsupp.single (QuotientGroup.mk g⁻¹) 1) = f.1 g
    rw [hinv_single, one_mul, inv_inv]

/-- Shapiro's lemma finiteness: for any finite subgroup `H ≤ G` and `q : ℕ`, `H_q(G; ℤ[G ⧸ H])` is
finitely generated over `ℤ`. -/
theorem module_finite_groupHomology_cosetPermRep {G : Type} [Group G] (H : Subgroup G)
    [Finite H] (q : ℕ) :
    Module.Finite ℤ (groupHomology (cosetPermRep H) q) := by
  classical
  have hiso : groupHomology (cosetPermRep H) q ≅ groupHomology (Rep.trivial ℤ H ℤ) q :=
    (groupHomology.functor ℤ G q).mapIso (cosetPermRepIsoInd H) ≪≫
      groupHomology.indIso H (Rep.trivial ℤ H ℤ) q
  have _hfin : Module.Finite ℤ (groupHomology (Rep.trivial ℤ H ℤ) q) :=
    module_finite_groupHomology_of_finite H q
  exact Module.Finite.equiv hiso.toLinearEquiv.symm

/-- Dual Shapiro's lemma finiteness: for any finite subgroup `H ≤ G` and `q : ℕ`,
`H^q(G; Hom_ℤ(ℤ[G ⧸ H], ℤ))` is finitely generated over `ℤ`. -/
theorem module_finite_groupCohomology_dual_cosetPermRep {G : Type} [Group G] (H : Subgroup G)
    [Finite H] (q : ℕ) :
    Module.Finite ℤ (groupCohomology (dualIntRep (cosetPermRep H)) q) := by
  have hiso : groupCohomology (dualIntRep (cosetPermRep H)) q ≅
      groupCohomology (Rep.trivial ℤ H ℤ) q :=
    (groupCohomology.functor ℤ G q).mapIso (dualCosetPermRepIsoCoind H) ≪≫
      groupCohomology.coindIso (Rep.trivial ℤ H ℤ) q
  have _hfin : Module.Finite ℤ (groupCohomology (Rep.trivial ℤ H ℤ) q) :=
    module_finite_groupCohomology_of_finite H q
  exact Module.Finite.equiv hiso.toLinearEquiv.symm

/-- Linear criterion for `ShortExact` in `Rep ℤ G` via injectivity, surjectivity, and exactness
on underlying `ℤ`-modules. -/
theorem shortExact_of_injective_surjective_exact {G : Type} [Group G]
    {S : ShortComplex (Rep.{0} ℤ G)} (hinj : Function.Injective S.f.hom)
    (hsurj : Function.Surjective S.g.hom)
    (hex : ∀ x₂ : S.X₂, S.g.hom x₂ = 0 → ∃ x₁ : S.X₁, S.f.hom x₁ = x₂) :
    S.ShortExact where
  mono_f := (Rep.mono_iff_injective S.f).2 hinj
  epi_g := (Rep.epi_iff_surjective S.g).2 hsurj
  exact := by
    rw [← S.exact_map_iff_of_faithful (forget₂ (Rep.{0} ℤ G) (ModuleCat.{0} ℤ))]
    rw [ShortComplex.moduleCat_exact_iff]
    exact hex

private lemma projective_and_dual_shortExact {G : Type} [Group G]
    {S : ShortComplex (Rep.{0} ℤ G)} (hS : S.ShortExact)
    [Module.Projective ℤ S.X₂.V] [Module.Projective ℤ S.X₃.V] :
    Module.Projective ℤ S.X₁.V ∧
      (ShortComplex.mk (dualIntRepMap S.g) (dualIntRepMap S.f) (by
        refine Rep.hom_ext (IntertwiningMap.ext (LinearMap.ext fun (φ : S.X₃.V →ₗ[ℤ] ℤ) ↦ ?_))
        refine LinearMap.ext fun x ↦ ?_
        have hz : S.g.hom (S.f.hom x) = 0 :=
          congrArg (fun u : S.X₁ ⟶ S.X₃ ↦ u.hom x) S.zero
        change φ (S.g.hom (S.f.hom x)) = 0
        rw [hz, map_zero])).ShortExact := by
  let fL : S.X₁.V →ₗ[ℤ] S.X₂.V := S.f.hom.toLinearMap
  let gL : S.X₂.V →ₗ[ℤ] S.X₃.V := S.g.hom.toLinearMap
  have hinj : Function.Injective fL := (Rep.mono_iff_injective S.f).1 hS.mono_f
  have hsurj : Function.Surjective gL := (Rep.epi_iff_surjective S.g).1 hS.epi_g
  have hex : ∀ m : S.X₂.V, gL m = 0 → ∃ k : S.X₁.V, fL k = m := by
    have hexMod := hS.exact.map (forget₂ (Rep.{0} ℤ G) (ModuleCat.{0} ℤ))
    rw [ShortComplex.moduleCat_exact_iff] at hexMod
    exact hexMod
  obtain ⟨s, hs⟩ := Module.projective_lifting_property gL LinearMap.id hsurj
  have hs_app : ∀ z, gL (s z) = z := fun z ↦ LinearMap.congr_fun hs z
  have hgf : ∀ k : S.X₁.V, gL (fL k) = 0 := fun k ↦
    congrArg (fun u : S.X₁ ⟶ S.X₃ ↦ u.hom k) S.zero
  have hex_sub : ∀ m : S.X₂.V, ∃ k : S.X₁.V, fL k = m - s (gL m) := fun m ↦
    hex (m - s (gL m)) (by rw [map_sub, hs_app, sub_self])
  let rAdd : S.X₂.V →+ S.X₁.V :=
    { toFun := fun m ↦ Classical.choose (hex_sub m)
      map_zero' := hinj (by
        rw [Classical.choose_spec (hex_sub 0), map_zero, map_zero, map_zero, sub_zero])
      map_add' := fun m₁ m₂ ↦ hinj (by
        calc fL (Classical.choose (hex_sub (m₁ + m₂)))
            = (m₁ + m₂) - s (gL (m₁ + m₂)) := Classical.choose_spec (hex_sub (m₁ + m₂))
          _ = (m₁ - s (gL m₁)) + (m₂ - s (gL m₂)) := by
              rw [gL.map_add, s.map_add]
              abel
          _ = fL (Classical.choose (hex_sub m₁)) +
              fL (Classical.choose (hex_sub m₂)) := by
              rw [Classical.choose_spec (hex_sub m₁), Classical.choose_spec (hex_sub m₂)]
          _ = fL (Classical.choose (hex_sub m₁) + Classical.choose (hex_sub m₂)) :=
              (fL.map_add _ _).symm) }
  let r : S.X₂.V →ₗ[ℤ] S.X₁.V :=
    { toFun := rAdd
      map_add' := rAdd.map_add
      map_smul' := fun c m ↦ by
        dsimp only [RingHom.id_apply]
        induction c using Int.induction_on with
        | zero =>
          rw [S.X₂.hV2.zero_smul, map_zero, S.X₁.hV2.zero_smul]
        | succ n ih =>
          rw [add_smul, S.X₂.hV2.toMulAction.one_smul, map_add, ih,
            add_smul, S.X₁.hV2.toMulAction.one_smul]
        | pred n ih =>
          rw [sub_smul, S.X₂.hV2.toMulAction.one_smul, map_sub, ih,
            sub_smul, S.X₁.hV2.toMulAction.one_smul] }
  have hr_spec : ∀ m : S.X₂.V, fL (r m) = m - s (gL m) := fun m ↦
    Classical.choose_spec (hex_sub m)
  have hrf : r.comp fL = LinearMap.id := by
    ext k
    apply hinj
    change fL (r (fL k)) = fL k
    rw [hr_spec, hgf k, map_zero, sub_zero]
  refine ⟨Module.Projective.of_split fL r hrf,
    shortExact_of_injective_surjective_exact ?_ ?_ ?_⟩
  · intro (φ₁ : S.X₃.V →ₗ[ℤ] ℤ) (φ₂ : S.X₃.V →ₗ[ℤ] ℤ) hφ
    refine LinearMap.ext fun z ↦ ?_
    have hz := LinearMap.congr_fun hφ (s z)
    change φ₁ (gL (s z)) = φ₂ (gL (s z)) at hz
    rwa [hs_app] at hz
  · intro (α : S.X₁.V →ₗ[ℤ] ℤ)
    refine ⟨α.comp r, LinearMap.ext fun k ↦ ?_⟩
    exact congrArg α (LinearMap.congr_fun hrf k)
  · intro (ψ : S.X₂.V →ₗ[ℤ] ℤ) hψ
    refine ⟨ψ.comp s, LinearMap.ext fun m ↦ ?_⟩
    have hψk : ψ (fL (r m)) = 0 := LinearMap.congr_fun hψ (r m)
    rw [hr_spec, map_sub] at hψk
    exact (sub_eq_zero.1 hψk).symm

private lemma split_finiteOrbitChainRep_succ {G : Type} [Group G] {m : ℕ}
    (H : Fin (m + 1) → Subgroup G) :
    ∃ (ι : cosetPermRep (H 0) ⟶ finiteOrbitChainRep H)
      (π : finiteOrbitChainRep H ⟶ finiteOrbitChainRep (H ∘ Fin.succ))
      (hzero : ι ≫ π = 0),
      (ShortComplex.mk ι π hzero).ShortExact := by
  let ι : cosetPermRep (H 0) ⟶ finiteOrbitChainRep H :=
    Rep.ofHom
      { toLinearMap := LinearMap.single ℤ (fun i : Fin (m + 1) ↦ (G ⧸ H i) →₀ ℤ) 0
        isIntertwining' := fun g ↦ LinearMap.ext fun (x : (G ⧸ H 0) →₀ ℤ) ↦ funext fun i ↦ by
          dsimp [cosetPermRep, finiteOrbitChainRep]
          by_cases hi : i = 0
          · subst hi
            simp
          · simp [Pi.single_eq_of_ne hi] }
  let π : finiteOrbitChainRep H ⟶ finiteOrbitChainRep (H ∘ Fin.succ) :=
    Rep.ofHom
      { toLinearMap :=
          { toFun := fun f j ↦ f j.succ
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        isIntertwining' := fun _ ↦ LinearMap.ext fun _ ↦ rfl }
  have hzero : ι ≫ π = 0 := by
    refine Rep.hom_ext (IntertwiningMap.ext (LinearMap.ext fun (x : (G ⧸ H 0) →₀ ℤ) ↦
      funext fun j ↦ ?_))
    change Pi.single (M := fun k : Fin (m + 1) ↦ (G ⧸ H k) →₀ ℤ) 0 x j.succ = 0
    exact Pi.single_eq_of_ne (Fin.succ_ne_zero j) x
  refine ⟨ι, π, hzero, shortExact_of_injective_surjective_exact ?_ ?_ ?_⟩
  · intro x₁ x₂ hx
    let x₁' : (G ⧸ H 0) →₀ ℤ := x₁
    let x₂' : (G ⧸ H 0) →₀ ℤ := x₂
    have h0 : Pi.single (M := fun k : Fin (m + 1) ↦ (G ⧸ H k) →₀ ℤ) 0 x₁' 0 =
        Pi.single (M := fun k : Fin (m + 1) ↦ (G ⧸ H k) →₀ ℤ) 0 x₂' 0 :=
      congrFun hx 0
    rw [Pi.single_eq_same, Pi.single_eq_same] at h0
    exact h0
  · intro y
    let y' : ∀ j : Fin m, (G ⧸ H j.succ) →₀ ℤ := y
    refine ⟨Fin.cases (motive := fun i : Fin (m + 1) ↦ (G ⧸ H i) →₀ ℤ) 0 y', funext fun j ↦ ?_⟩
    change (Fin.cases (motive := fun i : Fin (m + 1) ↦ (G ⧸ H i) →₀ ℤ) 0 y') j.succ = y' j
    exact Fin.cases_succ j
  · intro (f : CosetChainCarrier H) hf
    refine ⟨f 0, funext fun i ↦ ?_⟩
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · change Pi.single (M := fun k : Fin (m + 1) ↦ (G ⧸ H k) →₀ ℤ) 0 (f 0) 0 = f 0
      simp
    · have hj : f j.succ = 0 := congrFun hf j
      change Pi.single (M := fun k : Fin (m + 1) ↦ (G ⧸ H k) →₀ ℤ) 0 (f 0) j.succ = f j.succ
      rw [Pi.single_eq_of_ne (Fin.succ_ne_zero j), hj]

local instance instProjectiveFiniteOrbitChainRep {G : Type} [Group G] {m : ℕ}
    (H : Fin m → Subgroup G) : Module.Projective ℤ (finiteOrbitChainRep H).V := by
  change Module.Projective ℤ (∀ i : Fin m, (G ⧸ H i) →₀ ℤ)
  infer_instance

private lemma module_finite_of_isZero_moduleCat {X : ModuleCat.{0} ℤ} (hX : Limits.IsZero X) :
    Module.Finite ℤ X := by
  have hsub : Subsingleton X := (ModuleCat.isZero_of_iff_subsingleton (R := ℤ)).1 hX
  exact Module.Finite.of_surjective (0 : ℤ →ₗ[ℤ] X) fun x ↦ ⟨0, hsub.elim _ x⟩

/-- Every `finiteOrbitChainRep H` with finite stabilizers `H i` has finitely generated integral
group homology in all degrees `q : ℕ`. -/
theorem module_finite_groupHomology_finiteOrbitChainRep {G : Type} [Group G] {m : ℕ}
    (H : Fin m → Subgroup G) (hH : ∀ i, Finite (H i)) (q : ℕ) :
    Module.Finite ℤ (groupHomology (finiteOrbitChainRep H) q) := by
  induction m with
  | zero =>
    have hzero : Limits.IsZero (finiteOrbitChainRep H) := by
      rw [Rep.isZero_iff]
      change Subsingleton (∀ i : Fin 0, (G ⧸ H i) →₀ ℤ)
      infer_instance
    exact module_finite_of_isZero_moduleCat ((groupHomology.functor ℤ G q).map_isZero hzero)
  | succ m ih =>
    obtain ⟨ι, π, hzero, hSE⟩ := split_finiteOrbitChainRep_succ H
    have _hf0 : Finite (H 0) := hH 0
    let S_hom := groupHomology.mapShortComplex₂ (ShortComplex.mk ι π hzero) q
    have _hfin1 : Module.Finite ℤ S_hom.X₁ := module_finite_groupHomology_cosetPermRep (H 0) q
    have _hfin3 : Module.Finite ℤ S_hom.X₃ := ih (H ∘ Fin.succ) (fun j ↦ hH j.succ)
    exact module_finite_of_exact_noetherian (groupHomology.mapShortComplex₂_exact hSE q)

/-- Every contragredient `dualIntRep (finiteOrbitChainRep H)` with finite stabilizers `H i` has
finitely generated integral group cohomology in all degrees `q : ℕ`. -/
theorem module_finite_groupCohomology_dual_finiteOrbitChainRep {G : Type} [Group G] {m : ℕ}
    (H : Fin m → Subgroup G) (hH : ∀ i, Finite (H i)) (q : ℕ) :
    Module.Finite ℤ (groupCohomology (dualIntRep (finiteOrbitChainRep H)) q) := by
  induction m with
  | zero =>
    have hzero : Limits.IsZero (dualIntRep (finiteOrbitChainRep H)) := by
      rw [Rep.isZero_iff]
      refine ⟨fun (φ₁ : CosetChainCarrier H →ₗ[ℤ] ℤ) (φ₂ : CosetChainCarrier H →ₗ[ℤ] ℤ) ↦
        LinearMap.ext fun f ↦ ?_⟩
      have hsub : Subsingleton (CosetChainCarrier H) := inferInstance
      rw [hsub.elim f 0, map_zero, map_zero]
    exact module_finite_of_isZero_moduleCat ((groupCohomology.functor ℤ G q).map_isZero hzero)
  | succ m ih =>
    obtain ⟨ι, π, hzero, hSE⟩ := split_finiteOrbitChainRep_succ H
    have hDualSE := (projective_and_dual_shortExact hSE).2
    have _hf0 : Finite (H 0) := hH 0
    have hExact := groupCohomology.mapShortComplex₂_exact hDualSE q
    refine @module_finite_of_exact_noetherian _ _ _ _ hExact ?_ ?_
    · exact ih (H ∘ Fin.succ) (fun j ↦ hH j.succ)
    · exact module_finite_groupCohomology_dual_cosetPermRep (H 0) q

end CosetChainModules

/-! ### Section 2: Equivariant Spines and All-Degree Homological & Cohomological Finiteness -/

section SpinesAndWitnesses

/-- One-dimensional cocompact finite-stabilizer equivariant cellular spine for `G`: a short exact
sequence `0 ⟶ ⨁_j ℤ[G ⧸ H₁_j] ⟶ ⨁_i ℤ[G ⧸ H₀_i] ⟶ ℤ ⟶ 0` in `Rep ℤ G` with finite stabilizers. -/
structure EquivariantCell1Spine (G : Type) [Group G] where
  /-- Number of `G`-orbits of `0`-cells. -/
  m₀ : ℕ
  /-- Vertex stabilizer subgroups `H₀ i ≤ G`. -/
  H₀ : Fin m₀ → Subgroup G
  /-- Finiteness of vertex stabilizers. -/
  finite_H₀ : ∀ i, Finite (H₀ i)
  /-- Number of `G`-orbits of `1`-cells. -/
  m₁ : ℕ
  /-- Edge stabilizer subgroups `H₁ j ≤ G`. -/
  H₁ : Fin m₁ → Subgroup G
  /-- Finiteness of edge stabilizers. -/
  finite_H₁ : ∀ j, Finite (H₁ j)
  /-- Equivariant cellular boundary morphism `M₁ ⟶ M₀`. -/
  d : finiteOrbitChainRep H₁ ⟶ finiteOrbitChainRep H₀
  /-- Equivariant augmentation morphism `M₀ ⟶ ℤ`. -/
  ε : finiteOrbitChainRep H₀ ⟶ Rep.trivial ℤ G ℤ
  /-- Vanishing of `d ≫ ε`. -/
  comp_zero : d ≫ ε = 0
  /-- Short exactness witnessing contractibility of the 1-dimensional spine. -/
  shortExact : (ShortComplex.mk d ε comp_zero).ShortExact

/-- Inductive `d`-dimensional finite-stabilizer resolution of a `ℤ[G]`-module `M` by finite sums
of coset permutation modules `ℤ[G ⧸ H_i]` with `H_i ≤ G` finite. -/
inductive EquivariantFiniteResolution (G : Type) [Group G] : Rep.{0} ℤ G → ℕ → Type 1 where
  /-- Zero-dimensional resolution `⨁_i ℤ[G ⧸ H_i] ≅ M`. -/
  | zero {M : Rep.{0} ℤ G} (m : ℕ) (H : Fin m → Subgroup G) (hH : ∀ i, Finite (H i))
      (iso : finiteOrbitChainRep H ≅ M) : EquivariantFiniteResolution G M 0
  /-- Inductive step `0 ⟶ K ⟶ ⨁_i ℤ[G ⧸ H_i] ⟶ M ⟶ 0` with a `d`-dimensional resolution of `K`. -/
  | step {M K : Rep.{0} ℤ G} {d : ℕ} (m : ℕ) (H : Fin m → Subgroup G) (hH : ∀ i, Finite (H i))
      (ι : K ⟶ finiteOrbitChainRep H) (π : finiteOrbitChainRep H ⟶ M) (w : ι ≫ π = 0)
      (shortExact : (ShortComplex.mk ι π w).ShortExact)
      (tail : EquivariantFiniteResolution G K d) : EquivariantFiniteResolution G M (d + 1)

/-- `d`-dimensional cocompact finite-stabilizer spine for `G` resolving `Rep.trivial ℤ G ℤ`. -/
abbrev EquivariantFiniteSpine (G : Type) [Group G] (d : ℕ) : Type 1 :=
  EquivariantFiniteResolution G (Rep.trivial ℤ G ℤ) d

/-- Canonical `0`-dimensional `EquivariantFiniteResolution` of `finiteOrbitChainRep H` when all
stabilizers `H i` are finite. -/
def finiteOrbitChainResolution {G : Type} [Group G] {m : ℕ} (H : Fin m → Subgroup G)
    (hH : ∀ i, Finite (H i)) :
    EquivariantFiniteResolution G (finiteOrbitChainRep H) 0 :=
  EquivariantFiniteResolution.zero m H hH (Iso.refl _)

/-- Canonical `1`-dimensional `EquivariantFiniteSpine` induced by an `EquivariantCell1Spine G`. -/
def EquivariantCell1Spine.toFiniteSpine {G : Type} [Group G] (S : EquivariantCell1Spine G) :
    EquivariantFiniteSpine G 1 :=
  EquivariantFiniteResolution.step S.m₀ S.H₀ S.finite_H₀ S.d S.ε S.comp_zero S.shortExact
    (EquivariantFiniteResolution.zero S.m₁ S.H₁ S.finite_H₁ (Iso.refl _))

/-- Existence of an `EquivariantCell1Spine G` implies `Nonempty (EquivariantFiniteSpine G 1)`. -/
theorem nonempty_finiteSpine_of_cell1Spine {G : Type} [Group G] (S : EquivariantCell1Spine G) :
    Nonempty (EquivariantFiniteSpine G 1) := by
  exact ⟨S.toFiniteSpine⟩

private def dualTrivialIso {G : Type} [Group G] :
    dualIntRep (Rep.trivial ℤ G ℤ) ≅ Rep.trivial ℤ G ℤ where
  hom := Rep.ofHom
    { toLinearMap :=
        { toFun := fun (φ : ℤ →ₗ[ℤ] ℤ) ↦ φ 1
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      isIntertwining' := fun _ ↦ rfl }
  inv := Rep.ofHom
    { toLinearMap := LinearMap.ringLmapEquivSelf ℤ ℤ ℤ |>.symm.toLinearMap
      isIntertwining' := fun _ ↦ rfl }
  hom_inv_id := Rep.hom_ext (IntertwiningMap.ext (LinearMap.ext fun (φ : ℤ →ₗ[ℤ] ℤ) ↦
    LinearMap.ext_ring (by
      change ((LinearMap.ringLmapEquivSelf ℤ ℤ ℤ).symm (φ 1)) 1 = φ 1
      simp)))
  inv_hom_id := Rep.hom_ext (IntertwiningMap.ext (LinearMap.ext fun c ↦ by
    change ((LinearMap.ringLmapEquivSelf ℤ ℤ ℤ).symm c) 1 = c
    simp))

private theorem module_finite_groupHomology_of_resolution {G : Type} [Group G] {M : Rep.{0} ℤ G}
    {d : ℕ} (R : EquivariantFiniteResolution G M d) :
    ∀ q : ℕ, Module.Finite ℤ (groupHomology M q) := by
  induction R with
  | @zero M' m H hH iso =>
    intro q
    have _hfin : Module.Finite ℤ ((groupHomology.functor ℤ G q).obj (finiteOrbitChainRep H)) :=
      module_finite_groupHomology_finiteOrbitChainRep H hH q
    exact Module.Finite.equiv ((groupHomology.functor ℤ G q).mapIso iso).toLinearEquiv
  | @step M' K' d' m H hH ι π w hSE _ ih =>
    intro q
    rcases q with _ | q
    · have _hfinP : Module.Finite ℤ (groupHomology (finiteOrbitChainRep H) 0) :=
        module_finite_groupHomology_finiteOrbitChainRep H hH 0
      have _hfinCoP : Module.Finite ℤ ((coinvariantsFunctor ℤ G).obj (finiteOrbitChainRep H)) :=
        Module.Finite.equiv (groupHomology.H0Iso (finiteOrbitChainRep H)).toLinearEquiv
      have hsurjπ : Function.Surjective π.hom := (Rep.epi_iff_surjective π).1 hSE.epi_g
      have hsurjCo : Function.Surjective ((coinvariantsFunctor ℤ G).map π).hom := by
        intro y
        obtain ⟨m₀, rfl⟩ := Coinvariants.mk_surjective _ y
        obtain ⟨p₀, hp₀⟩ := hsurjπ m₀
        refine ⟨Coinvariants.mk _ p₀, ?_⟩
        change Coinvariants.mk _ (π.hom p₀) = Coinvariants.mk _ m₀
        rw [hp₀]
      have _hfinCoM : Module.Finite ℤ ((coinvariantsFunctor ℤ G).obj M') :=
        Module.Finite.of_surjective ((coinvariantsFunctor ℤ G).map π).hom hsurjCo
      exact Module.Finite.equiv (groupHomology.H0Iso M').toLinearEquiv.symm
    · let S_les := groupHomology.mapShortComplex₃ hSE (i := q + 1) (j := q) rfl
      have _hfin1 : Module.Finite ℤ S_les.X₁ :=
        module_finite_groupHomology_finiteOrbitChainRep H hH (q + 1)
      have _hfin3 : Module.Finite ℤ S_les.X₃ := ih q
      exact module_finite_of_exact_noetherian (groupHomology.mapShortComplex₃_exact hSE rfl)

private theorem module_finite_groupCohomology_dual_of_resolution {G : Type} [Group G]
    {M : Rep.{0} ℤ G} {d : ℕ} (R : EquivariantFiniteResolution G M d) :
    Module.Projective ℤ M.V → ∀ q : ℕ, Module.Finite ℤ (groupCohomology (dualIntRep M) q) := by
  induction R with
  | @zero M' m H hH iso =>
    intro _ q
    have hDualIso : dualIntRep M' ≅ dualIntRep (finiteOrbitChainRep H) :=
      { hom := dualIntRepMap iso.hom
        inv := dualIntRepMap iso.inv
        hom_inv_id := Rep.hom_ext (IntertwiningMap.ext (LinearMap.ext fun (φ : M'.V →ₗ[ℤ] ℤ) ↦
          LinearMap.ext fun x ↦ by
            change φ (iso.hom.hom (iso.inv.hom x)) = φ x
            simp))
        inv_hom_id := Rep.hom_ext (IntertwiningMap.ext (LinearMap.ext fun
            (φ : CosetChainCarrier H →ₗ[ℤ] ℤ) ↦
          LinearMap.ext fun x ↦ by
            change φ (iso.inv.hom (iso.hom.hom x)) = φ x
            simp)) }
    have _hfin : Module.Finite ℤ
        ((groupCohomology.functor ℤ G q).obj (dualIntRep (finiteOrbitChainRep H))) :=
      module_finite_groupCohomology_dual_finiteOrbitChainRep H hH q
    exact Module.Finite.equiv ((groupCohomology.functor ℤ G q).mapIso hDualIso).toLinearEquiv.symm
  | @step M' K' d' m H hH ι π w hSE _ ih =>
    intro hProjM q
    let S_rep := ShortComplex.mk ι π w
    have _hProjX2 : Module.Projective ℤ S_rep.X₂.V := instProjectiveFiniteOrbitChainRep H
    have _hProjX3 : Module.Projective ℤ S_rep.X₃.V := hProjM
    obtain ⟨hProjK, hDualSE⟩ := projective_and_dual_shortExact hSE
    rcases q with _ | q
    · have _hfinP : Module.Finite ℤ
          (groupCohomology (dualIntRep (finiteOrbitChainRep H)) 0) :=
        module_finite_groupCohomology_dual_finiteOrbitChainRep H hH 0
      have _hfinInvP : Module.Finite ℤ
          (dualIntRep (finiteOrbitChainRep H)).ρ.invariants :=
        Module.Finite.equiv (groupCohomology.H0Iso _).toLinearEquiv
      let jMap : (dualIntRep M').ρ.invariants →ₗ[ℤ]
          (dualIntRep (finiteOrbitChainRep H)).ρ.invariants :=
        { toFun := fun x ↦ ⟨(dualIntRepMap π).hom x.1, fun g ↦ by
            rw [← Rep.hom_comm_apply, x.2 g]⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun c x ↦ Subtype.ext (map_smul _ c x.1) }
      have hinj : Function.Injective jMap := fun x₁ x₂ hx ↦
        Subtype.ext ((Rep.mono_iff_injective (dualIntRepMap π)).1 hDualSE.mono_f
          (congrArg Subtype.val hx))
      let eM := (groupCohomology.H0Iso (dualIntRep M')).toLinearEquiv
      let emb : (groupCohomology (dualIntRep M') 0 : Type) →ₗ[ℤ]
          (dualIntRep (finiteOrbitChainRep H)).ρ.invariants :=
        { toFun := fun z ↦ jMap (eM z)
          map_add' := fun a b ↦ by rw [map_add, map_add]
          map_smul' := fun c a ↦ by
            rw [eM.map_smul]
            exact map_smul jMap c (eM a) }
      exact module_finite_of_injective_noetherian emb (hinj.comp eM.injective)
    · let S_les := groupCohomology.mapShortComplex₁ hDualSE (i := q) (j := q + 1) rfl
      have _hfin1 : Module.Finite ℤ S_les.X₁ := ih hProjK q
      have _hfin3 : Module.Finite ℤ S_les.X₃ :=
        module_finite_groupCohomology_dual_finiteOrbitChainRep H hH (q + 1)
      exact module_finite_of_exact_noetherian (groupCohomology.mapShortComplex₁_exact hDualSE rfl)

/-- Every group admitting an `EquivariantFiniteSpine G d` has finitely generated integral homology
`H_q(G; ℤ)` in EVERY degree `q : ℕ`. -/
theorem module_finite_groupHomology_of_finiteSpine {G : Type} [Group G] {d : ℕ}
    (S : EquivariantFiniteSpine G d) (q : ℕ) :
    Module.Finite ℤ (groupHomology (Rep.trivial ℤ G ℤ) q) := by
  exact module_finite_groupHomology_of_resolution S q

/-- Every group admitting an `EquivariantFiniteSpine G d` has finitely generated integral cohomology
`H^q(G; ℤ)` in EVERY degree `q : ℕ`. -/
theorem module_finite_groupCohomology_of_finiteSpine {G : Type} [Group G] {d : ℕ}
    (S : EquivariantFiniteSpine G d) (q : ℕ) :
    Module.Finite ℤ (groupCohomology (Rep.trivial ℤ G ℤ) q) := by
  have hProj : Module.Projective ℤ (Rep.trivial ℤ G ℤ).V := by
    change Module.Projective ℤ ℤ
    infer_instance
  have _hfinDual : Module.Finite ℤ
      ((groupCohomology.functor ℤ G q).obj (dualIntRep (Rep.trivial ℤ G ℤ))) :=
    module_finite_groupCohomology_dual_of_resolution S hProj q
  exact Module.Finite.equiv ((groupCohomology.functor ℤ G q).mapIso dualTrivialIso).toLinearEquiv

/-- Every group admitting a 1-dimensional `EquivariantCell1Spine G` has finitely generated integral
homology `H_q(G; ℤ)` in EVERY degree `q : ℕ`. -/
theorem module_finite_groupHomology_of_cell1Spine {G : Type} [Group G]
    (S : EquivariantCell1Spine G) (q : ℕ) :
    Module.Finite ℤ (groupHomology (Rep.trivial ℤ G ℤ) q) := by
  exact module_finite_groupHomology_of_finiteSpine S.toFiniteSpine q

/-- Every group admitting a 1-dimensional `EquivariantCell1Spine G` has finitely generated integral
cohomology `H^q(G; ℤ)` in EVERY degree `q : ℕ`. -/
theorem module_finite_groupCohomology_of_cell1Spine {G : Type} [Group G]
    (S : EquivariantCell1Spine G) (q : ℕ) :
    Module.Finite ℤ (groupCohomology (Rep.trivial ℤ G ℤ) q) := by
  exact module_finite_groupCohomology_of_finiteSpine S.toFiniteSpine q

/-- `integralGroupCohomology G q` is finitely generated in every degree when `G` admits an
`EquivariantCell1Spine`. -/
theorem module_finite_integralGroupCohomology_of_cell1Spine {G : Type} [Group G]
    (S : EquivariantCell1Spine G) (q : ℕ) :
    Module.Finite ℤ (integralGroupCohomology G q) := by
  rw [integralGroupCohomology_eq]
  exact module_finite_groupCohomology_of_cell1Spine S q

/-- For a single orbit with stabilizer `⊤ : Subgroup G`, `canonicalSpineAugmentation` is an
isomorphism `ℤ[G ⧸ G] ≅ ℤ` in `Rep ℤ G`. -/
theorem isIso_canonicalSpineAugmentation_top (G : Type) [Group G] :
    IsIso (canonicalSpineAugmentation (fun _ : Fin 1 ↦ (⊤ : Subgroup G))) := by
  let q1 : G ⧸ (⊤ : Subgroup G) := QuotientGroup.mk (1 : G)
  have hsub : Subsingleton (G ⧸ (⊤ : Subgroup G)) :=
    ⟨fun a b ↦ Quotient.inductionOn₂' a b fun _ _ ↦ QuotientGroup.eq.2 (Subgroup.mem_top _)⟩
  let invMap : Rep.trivial ℤ G ℤ ⟶
      finiteOrbitChainRep (fun _ : Fin 1 ↦ (⊤ : Subgroup G)) :=
    Rep.ofHom
      { toLinearMap :=
          { toFun := fun c _ ↦ Finsupp.single q1 c
            map_add' := fun a b ↦ funext fun _ ↦ Finsupp.single_add q1 a b
            map_smul' := fun r c ↦ funext fun _ ↦ by simp }
        isIntertwining' := fun g ↦ LinearMap.ext fun c ↦ funext fun _ ↦ by
          dsimp [finiteOrbitChainRep]
          rw [Finsupp.mapDomain_single, hsub.elim (g • q1) q1] }
  refine ⟨⟨invMap, ?_, ?_⟩⟩
  · refine Rep.hom_ext (IntertwiningMap.ext (LinearMap.ext fun f ↦ funext fun i ↦ ?_))
    let f' : CosetChainCarrier (fun _ : Fin 1 ↦ (⊤ : Subgroup G)) := f
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    refine Finsupp.ext fun q ↦ ?_
    rw [hsub.elim q q1]
    change Finsupp.single q1
      ((canonicalSpineAugmentation (fun _ : Fin 1 ↦ (⊤ : Subgroup G))).hom f) q1 = (f' 0) q1
    rw [Finsupp.single_eq_same, canonicalSpineAugmentation_apply, Fin.sum_univ_one]
    by_cases hmem : q1 ∈ (f' 0).support
    · rw [Finsupp.lsum_apply, Finsupp.sum, Finset.sum_eq_single q1]
      · rfl
      · intro b _ hb
        exact False.elim (hb (hsub.elim b q1))
      · intro hnot
        exact False.elim (hnot hmem)
    · rw [Finsupp.notMem_support_iff.1 hmem, Finsupp.lsum_apply, Finsupp.sum, Finset.sum_eq_zero]
      intro b hb
      exact False.elim (hmem (hsub.elim b q1 ▸ hb))
  · refine Rep.hom_ext (IntertwiningMap.ext (LinearMap.ext fun c ↦ ?_))
    let y₀ : finiteOrbitChainRep (fun _ : Fin 1 ↦ (⊤ : Subgroup G)) :=
      fun _ ↦ Finsupp.single q1 c
    change (canonicalSpineAugmentation (fun _ : Fin 1 ↦ (⊤ : Subgroup G))).hom y₀ = c
    rw [canonicalSpineAugmentation_apply, Fin.sum_univ_one]
    simp [y₀]

/-- Zero-dimensional `EquivariantFiniteSpine` for every finite group `G`. -/
def finiteGroupFiniteSpine (G : Type) [Group G] [Finite G] : EquivariantFiniteSpine G 0 :=
  have _ : IsIso (canonicalSpineAugmentation (fun _ : Fin 1 ↦ (⊤ : Subgroup G))) :=
    isIso_canonicalSpineAugmentation_top G
  EquivariantFiniteResolution.zero 1 (fun _ ↦ ⊤) (fun _ ↦ inferInstance)
    (asIso (canonicalSpineAugmentation (fun _ : Fin 1 ↦ (⊤ : Subgroup G))))

/-- `EquivariantFiniteSpine G 0` is inhabited for every finite group `G`. -/
theorem nonempty_finiteGroupFiniteSpine (G : Type) [Group G] [Finite G] :
    Nonempty (EquivariantFiniteSpine G 0) := by
  exact ⟨finiteGroupFiniteSpine G⟩

/-- Canonical `EquivariantCell1Spine G` for every finite group `G` (`m₀ = 1`, `m₁ = 0`). -/
def finiteGroupCell1Spine (G : Type) [Group G] [Finite G] : EquivariantCell1Spine G where
  m₀ := 1
  H₀ := fun _ ↦ ⊤
  finite_H₀ := fun _ ↦ inferInstance
  m₁ := 0
  H₁ := Fin.elim0
  finite_H₁ := fun j ↦ j.elim0
  d := 0
  ε := canonicalSpineAugmentation (fun _ : Fin 1 ↦ (⊤ : Subgroup G))
  comp_zero := Limits.zero_comp
  shortExact := by
    have _ : IsIso (canonicalSpineAugmentation (fun _ : Fin 1 ↦ (⊤ : Subgroup G))) :=
      isIso_canonicalSpineAugmentation_top G
    have hbij := ConcreteCategory.bijective_of_isIso
      (canonicalSpineAugmentation (fun _ : Fin 1 ↦ (⊤ : Subgroup G)))
    have hsub0 : Subsingleton (CosetChainCarrier (Fin.elim0 : Fin 0 → Subgroup G)) :=
      inferInstance
    refine shortExact_of_injective_surjective_exact
      (fun x₁ x₂ _ ↦ hsub0.elim x₁ x₂) hbij.2 fun x₂ hx₂ ↦ ⟨0, ?_⟩
    rw [map_zero]
    exact (hbij.1 (hx₂.trans (map_zero _).symm)).symm

/-- Real-line cellular spine `0 ⟶ ℤ[ℤ] ⟶ ℤ[ℤ] ⟶ ℤ ⟶ 0` for `Multiplicative ℤ`. -/
def intCell1Spine : EquivariantCell1Spine (Multiplicative ℤ) where
  m₀ := 1
  H₀ := fun _ ↦ ⊥
  finite_H₀ := fun _ ↦ inferInstance
  m₁ := 1
  H₁ := fun _ ↦ ⊥
  finite_H₁ := fun _ ↦ inferInstance
  d := mkFiniteOrbitHom
    (LinearMap.pi fun _ ↦
      (Finsupp.lmapDomain ℤ ℤ
        (fun q : Multiplicative ℤ ⧸ (⊥ : Subgroup (Multiplicative ℤ)) ↦
          Multiplicative.ofAdd (1 : ℤ) • q) - LinearMap.id).comp (LinearMap.proj 0))
    (fun g x _ ↦ by
      let shift : Multiplicative ℤ ⧸ (⊥ : Subgroup (Multiplicative ℤ)) →
          Multiplicative ℤ ⧸ (⊥ : Subgroup (Multiplicative ℤ)) :=
        fun q ↦ Multiplicative.ofAdd (1 : ℤ) • q
      change Finsupp.mapDomain shift (Finsupp.mapDomain (g • ·) (x 0)) -
          Finsupp.mapDomain (g • ·) (x 0) =
        Finsupp.mapDomain (g • ·) (Finsupp.mapDomain shift (x 0) - x 0)
      rw [Finsupp.mapDomain_sub]
      congr 1
      rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
      congr 1
      ext q
      change Multiplicative.ofAdd (1 : ℤ) • (g • q) = g • (Multiplicative.ofAdd (1 : ℤ) • q)
      rw [← mul_smul, ← mul_smul, mul_comm])
  ε := canonicalSpineAugmentation (fun _ : Fin 1 ↦ (⊥ : Subgroup (Multiplicative ℤ)))
  comp_zero := by
    refine Rep.hom_ext (IntertwiningMap.ext (LinearMap.ext fun x ↦ ?_))
    let x' : CosetChainCarrier (fun _ : Fin 1 ↦ (⊥ : Subgroup (Multiplicative ℤ))) := x
    change (canonicalSpineAugmentation (fun _ : Fin 1 ↦ (⊥ : Subgroup (Multiplicative ℤ)))).hom
      ((mkFiniteOrbitHom _ _).hom x) = 0
    rw [canonicalSpineAugmentation_apply, Fin.sum_univ_one]
    change (Finsupp.lsum ℤ fun _ : Multiplicative ℤ ⧸ (⊥ : Subgroup (Multiplicative ℤ)) ↦
      LinearMap.id (R := ℤ) (M := ℤ))
      (Finsupp.mapDomain (fun q ↦ Multiplicative.ofAdd (1 : ℤ) • q) (x' 0) - x' 0) = 0
    rw [map_sub, sub_eq_zero, Finsupp.lsum_apply, Finsupp.lsum_apply]
    exact Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
  shortExact := by
    let Z := Multiplicative ℤ
    let qEquiv : Z ⧸ (⊥ : Subgroup Z) ≃ ℤ :=
      (QuotientGroup.quotientBot (G := Z)).toEquiv.trans Multiplicative.toAdd
    have hq_smul : ∀ (k : ℤ) (q : Z ⧸ (⊥ : Subgroup Z)),
        qEquiv (Multiplicative.ofAdd k • q) = k + qEquiv q := fun k q ↦
      Quotient.inductionOn' q fun _ ↦ rfl
    let shift : (Z ⧸ (⊥ : Subgroup Z)) → (Z ⧸ (⊥ : Subgroup Z)) :=
      fun q ↦ Multiplicative.ofAdd (1 : ℤ) • q
    let d0 : ((Z ⧸ (⊥ : Subgroup Z)) →₀ ℤ) →ₗ[ℤ] ((Z ⧸ (⊥ : Subgroup Z)) →₀ ℤ) :=
      Finsupp.lmapDomain ℤ ℤ shift - LinearMap.id
    refine shortExact_of_injective_surjective_exact ?_
      (surjective_canonicalSpineAugmentation _ (by omega)) ?_
    · have hker : ∀ x : CosetChainCarrier (fun _ : Fin 1 ↦ (⊥ : Subgroup Z)),
          (∀ i : Fin 1, d0 (x 0) = 0) → x = 0 := by
        intro x hx
        by_contra hne
        have hx0 : x 0 ≠ 0 := fun h0 ↦ hne (funext fun i ↦ Subsingleton.elim i 0 ▸ h0)
        let y : ℤ →₀ ℤ := (x 0).comapDomain qEquiv.symm qEquiv.symm.injective.injOn
        have hy_app : ∀ n : ℤ, y n = (x 0) (qEquiv.symm n) := fun n ↦ by simp [y]
        have hy0 : y ≠ 0 := fun hyz ↦ hx0 (Finsupp.ext fun q ↦ by
          simpa [hy_app] using Finsupp.ext_iff.1 hyz (qEquiv q))
        let n₀ := y.support.max' (Finsupp.support_nonempty_iff.2 hy0)
        have hn₀mem : n₀ ∈ y.support := Finset.max'_mem _ _
        have hn₀out : n₀ + 1 ∉ y.support := fun h ↦ by
          have hle := Finset.le_max' y.support (n₀ + 1) h
          omega
        have hshift_inj : Function.Injective shift := fun a b h ↦ by
          have h' := congrArg (Multiplicative.ofAdd (-1 : ℤ) • ·) h
          simpa [shift, ← mul_smul] using h'
        have hsq : shift (qEquiv.symm n₀) = qEquiv.symm (n₀ + 1) := by
          apply qEquiv.injective
          change qEquiv (Multiplicative.ofAdd (1 : ℤ) • qEquiv.symm n₀) = _
          rw [hq_smul, qEquiv.apply_symm_apply, qEquiv.apply_symm_apply, add_comm]
        have hmap : (Finsupp.mapDomain shift (x 0)) (qEquiv.symm (n₀ + 1)) = y n₀ := by
          rw [← hsq, Finsupp.mapDomain_apply_of_injective hshift_inj, ← hy_app]
        have hx_eval := congrArg (fun f : (Z ⧸ (⊥ : Subgroup Z)) →₀ ℤ ↦ f (qEquiv.symm (n₀ + 1)))
          (hx 0)
        change (Finsupp.mapDomain shift (x 0)) (qEquiv.symm (n₀ + 1)) -
          (x 0) (qEquiv.symm (n₀ + 1)) = 0 at hx_eval
        rw [hmap, ← hy_app, Finsupp.notMem_support_iff.1 hn₀out, sub_zero] at hx_eval
        exact (Finsupp.mem_support_iff.1 hn₀mem) hx_eval
      intro x₁ x₂ h
      have hdiff : ∀ i : Fin 1, d0 ((x₁ - x₂) 0) = 0 := fun i ↦ by
        have hi := congrFun h i
        change d0 (x₁ 0) = d0 (x₂ 0) at hi
        change d0 (x₁ 0 - x₂ 0) = 0
        rw [map_sub, hi, sub_self]
      exact sub_eq_zero.1 (hker _ hdiff)
    · let sumZ : ((Z ⧸ (⊥ : Subgroup Z)) →₀ ℤ) →ₗ[ℤ] ℤ :=
        Finsupp.lsum ℤ fun _ : Z ⧸ (⊥ : Subgroup Z) ↦ LinearMap.id (R := ℤ) (M := ℤ)
      let R_sub : Submodule ℤ ((Z ⧸ (⊥ : Subgroup Z)) →₀ ℤ) := LinearMap.range d0
      have hstep : ∀ n : ℤ,
          Finsupp.single (qEquiv.symm (n + 1)) (1 : ℤ) -
            Finsupp.single (qEquiv.symm n) 1 ∈ R_sub := by
        intro n
        refine ⟨Finsupp.single (qEquiv.symm n) 1, ?_⟩
        have hsq : shift (qEquiv.symm n) = qEquiv.symm (n + 1) := by
          apply qEquiv.injective
          change qEquiv (Multiplicative.ofAdd (1 : ℤ) • qEquiv.symm n) = _
          rw [hq_smul, qEquiv.apply_symm_apply, qEquiv.apply_symm_apply, add_comm]
        simp [d0, hsq]
      have hbase : ∀ n : ℤ,
          Finsupp.single (qEquiv.symm n) (1 : ℤ) - Finsupp.single (qEquiv.symm 0) 1 ∈ R_sub := by
        intro n
        induction n using Int.induction_on with
        | zero => simp
        | succ m ih =>
          convert R_sub.add_mem (hstep m) ih using 1
          abel
        | pred m ih =>
          have h := R_sub.sub_mem ih (hstep (-(m : ℤ) - 1))
          have heq : -(m : ℤ) - 1 + 1 = -(m : ℤ) := by ring
          rw [heq] at h
          convert h using 1
          abel
      have hall : ∀ v : (Z ⧸ (⊥ : Subgroup Z)) →₀ ℤ,
          v - (sumZ v) • Finsupp.single (qEquiv.symm 0) 1 ∈ R_sub := by
        intro v
        refine Finsupp.induction_linear v (by simp) (fun a b ha hb ↦ ?_) (fun q c ↦ ?_)
        · convert R_sub.add_mem ha hb using 1
          rw [map_add, add_smul]
          abel
        · have h := R_sub.smul_mem c (hbase (qEquiv q))
          rw [qEquiv.symm_apply_apply] at h
          convert h using 1
          have hsc : sumZ (Finsupp.single q c) = c := by simp [sumZ]
          rw [hsc, smul_sub, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, mul_one]
      intro y hy
      let y' : CosetChainCarrier (fun _ : Fin 1 ↦ (⊥ : Subgroup Z)) := y
      have hmem := hall (y' 0)
      have h0 : sumZ (y' 0) = 0 := by
        have hy' : (canonicalSpineAugmentation (fun _ : Fin 1 ↦ (⊥ : Subgroup Z))).hom y = 0 := hy
        rw [canonicalSpineAugmentation_apply, Fin.sum_univ_one] at hy'
        exact hy'
      rw [h0, zero_smul, sub_zero] at hmem
      obtain ⟨u, hu⟩ := hmem
      refine ⟨fun _ ↦ u, funext fun i ↦ ?_⟩
      fin_cases i
      exact hu

/-- Rational orbifold Euler characteristic `∑_i |H₀_i|⁻¹ - ∑_j |H₁_j|⁻¹` of an
`EquivariantCell1Spine`. -/
def orbifoldEulerChar {G : Type} [Group G] (S : EquivariantCell1Spine G) : ℚ :=
  (∑ i : Fin S.m₀, (Nat.card (S.H₀ i) : ℚ)⁻¹) - (∑ j : Fin S.m₁, (Nat.card (S.H₁ j) : ℚ)⁻¹)

/-- Explicit defining formula for `orbifoldEulerChar S`. -/
@[scoped simp]
theorem orbifoldEulerChar_eq {G : Type} [Group G] (S : EquivariantCell1Spine G) :
    orbifoldEulerChar S =
      (∑ i : Fin S.m₀, (Nat.card (S.H₀ i) : ℚ)⁻¹) -
        (∑ j : Fin S.m₁, (Nat.card (S.H₁ j) : ℚ)⁻¹) := by
  rfl

/-- Orbifold Euler characteristic of `finiteGroupCell1Spine G` equals `|G|⁻¹`. -/
theorem orbifoldEulerChar_finiteGroupCell1Spine (G : Type) [Group G] [Finite G] :
    orbifoldEulerChar (finiteGroupCell1Spine G) = (Nat.card G : ℚ)⁻¹ := by
  simp [orbifoldEulerChar_eq, finiteGroupCell1Spine]

/-- Orbifold Euler characteristic of `intCell1Spine` vanishes (`1 - 1 = 0`). -/
theorem orbifoldEulerChar_intCell1Spine : orbifoldEulerChar intCell1Spine = 0 := by
  simp [orbifoldEulerChar_eq, intCell1Spine]

/-- Concrete `1`-dimensional `EquivariantFiniteResolution` of `ℤ` over `Multiplicative ℤ` induced
by the real-line translation spine `intCell1Spine`. -/
def intTrivialFiniteResolution :
    EquivariantFiniteResolution (Multiplicative ℤ)
      (Rep.trivial ℤ (Multiplicative ℤ) ℤ) 1 :=
  intCell1Spine.toFiniteSpine

private lemma subsingleton_subgroup_of_isMulTorsionFree {G : Type} [Group G]
    [IsMulTorsionFree G] (H : Subgroup G) [Finite H] : Subsingleton H := by
  have h1 : ∀ z : H, z = 1 := fun z ↦ by
    by_contra hz
    have hzG : (z : G) ≠ 1 := fun h ↦ hz (Subtype.ext h)
    obtain ⟨m, n, hmn, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ ↦ z ^ k)
    exact hmn (IsMulTorsionFree.pow_right_injective hzG
      (by simpa using congrArg Subtype.val heq))
  exact ⟨fun x y ↦ (h1 x).trans (h1 y).symm⟩

private lemma subsingleton_of_isZero_moduleCat {X : ModuleCat.{0} ℤ} (hX : Limits.IsZero X) :
    Subsingleton X := by
  have hid : (𝟙 X : X ⟶ X) = 0 := hX.eq_of_src (𝟙 X) 0
  have h0 : ∀ x : X, x = 0 := fun x ↦ by
    calc x = (𝟙 X : X ⟶ X).hom x := rfl
      _ = (0 : X ⟶ X).hom x := congrArg (fun f : X ⟶ X ↦ f.hom x) hid
      _ = 0 := rfl
  exact ⟨fun a b ↦ (h0 a).trans (h0 b).symm⟩

private lemma isZero_of_exact_moduleCat {S : ShortComplex (ModuleCat.{0} ℤ)} (hS : S.Exact)
    (h1 : Limits.IsZero S.X₁) (h3 : Limits.IsZero S.X₃) : Limits.IsZero S.X₂ := by
  have hsub1 : Subsingleton S.X₁ := subsingleton_of_isZero_moduleCat h1
  have hsub3 : Subsingleton S.X₃ := subsingleton_of_isZero_moduleCat h3
  rw [ShortComplex.moduleCat_exact_iff] at hS
  have h0 : ∀ x : S.X₂, x = 0 := fun x ↦ by
    obtain ⟨x₁, hx₁⟩ := hS x (hsub3.elim (S.g.hom x) 0)
    rw [← hx₁, hsub1.elim x₁ 0, map_zero]
  refine ⟨fun Y ↦ ⟨⟨⟨0⟩, fun f ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)⟩⟩,
    fun Y ↦ ⟨⟨⟨0⟩, fun f ↦ ModuleCat.hom_ext (LinearMap.ext fun y ↦ h0 (f.hom y))⟩⟩⟩
  rw [h0 x, map_zero]
  rfl

private lemma isZero_groupHomology_succ_cosetPermRep {G : Type} [Group G]
    [IsMulTorsionFree G] (H : Subgroup G) [Finite H] (q : ℕ) :
    Limits.IsZero (groupHomology (cosetPermRep H) (q + 1)) := by
  classical
  have _hsub : Subsingleton H := subsingleton_subgroup_of_isMulTorsionFree H
  have hiso : groupHomology (cosetPermRep H) (q + 1) ≅
      groupHomology (Rep.trivial ℤ H ℤ) (q + 1) :=
    (groupHomology.functor ℤ G (q + 1)).mapIso (cosetPermRepIsoInd H) ≪≫
      groupHomology.indIso H (Rep.trivial ℤ H ℤ) (q + 1)
  exact (isZero_groupHomology_succ_of_subsingleton (A := Rep.trivial ℤ H ℤ) q).of_iso hiso

private lemma isZero_groupCohomology_succ_dual_cosetPermRep {G : Type} [Group G]
    [IsMulTorsionFree G] (H : Subgroup G) [Finite H] (q : ℕ) :
    Limits.IsZero (groupCohomology (dualIntRep (cosetPermRep H)) (q + 1)) := by
  have _hsub : Subsingleton H := subsingleton_subgroup_of_isMulTorsionFree H
  have hiso : groupCohomology (dualIntRep (cosetPermRep H)) (q + 1) ≅
      groupCohomology (Rep.trivial ℤ H ℤ) (q + 1) :=
    (groupCohomology.functor ℤ G (q + 1)).mapIso (dualCosetPermRepIsoCoind H) ≪≫
      groupCohomology.coindIso (Rep.trivial ℤ H ℤ) (q + 1)
  exact (isZero_groupCohomology_succ_of_subsingleton (Rep.trivial ℤ H ℤ) q).of_iso hiso

private lemma isZero_groupHomology_succ_finiteOrbitChainRep {G : Type} [Group G]
    [IsMulTorsionFree G] {m : ℕ} (H : Fin m → Subgroup G) (hH : ∀ i, Finite (H i)) (q : ℕ) :
    Limits.IsZero (groupHomology (finiteOrbitChainRep H) (q + 1)) := by
  induction m with
  | zero =>
    have hzero : Limits.IsZero (finiteOrbitChainRep H) := by
      rw [Rep.isZero_iff]
      change Subsingleton (∀ i : Fin 0, (G ⧸ H i) →₀ ℤ)
      infer_instance
    exact (groupHomology.functor ℤ G (q + 1)).map_isZero hzero
  | succ m ih =>
    obtain ⟨ι, π, hzero, hSE⟩ := split_finiteOrbitChainRep_succ H
    have _hf0 : Finite (H 0) := hH 0
    exact isZero_of_exact_moduleCat (groupHomology.mapShortComplex₂_exact hSE (q + 1))
      (isZero_groupHomology_succ_cosetPermRep (H 0) q)
      (ih (H ∘ Fin.succ) (fun j ↦ hH j.succ))

private lemma isZero_groupCohomology_succ_dual_finiteOrbitChainRep {G : Type} [Group G]
    [IsMulTorsionFree G] {m : ℕ} (H : Fin m → Subgroup G) (hH : ∀ i, Finite (H i)) (q : ℕ) :
    Limits.IsZero (groupCohomology (dualIntRep (finiteOrbitChainRep H)) (q + 1)) := by
  induction m with
  | zero =>
    have hzero : Limits.IsZero (dualIntRep (finiteOrbitChainRep H)) := by
      rw [Rep.isZero_iff]
      refine ⟨fun (φ₁ : CosetChainCarrier H →ₗ[ℤ] ℤ) (φ₂ : CosetChainCarrier H →ₗ[ℤ] ℤ) ↦
        LinearMap.ext fun f ↦ ?_⟩
      have hsub : Subsingleton (CosetChainCarrier H) := inferInstance
      rw [hsub.elim f 0, map_zero, map_zero]
    exact (groupCohomology.functor ℤ G (q + 1)).map_isZero hzero
  | succ m ih =>
    obtain ⟨ι, π, hzero, hSE⟩ := split_finiteOrbitChainRep_succ H
    let S_rep := ShortComplex.mk ι π hzero
    have _hProjX2 : Module.Projective ℤ S_rep.X₂.V := instProjectiveFiniteOrbitChainRep H
    have _hProjX3 : Module.Projective ℤ S_rep.X₃.V :=
      instProjectiveFiniteOrbitChainRep (H ∘ Fin.succ)
    have hDualSE := (projective_and_dual_shortExact hSE).2
    have _hf0 : Finite (H 0) := hH 0
    exact isZero_of_exact_moduleCat (groupCohomology.mapShortComplex₂_exact hDualSE (q + 1))
      (ih (H ∘ Fin.succ) (fun j ↦ hH j.succ))
      (isZero_groupCohomology_succ_dual_cosetPermRep (H 0) q)

private theorem isZero_groupHomology_of_resolution_gt {G : Type} [Group G] [IsMulTorsionFree G]
    {M : Rep.{0} ℤ G} {d : ℕ} (R : EquivariantFiniteResolution G M d) :
    ∀ {q : ℕ}, d < q → Limits.IsZero (groupHomology M q) := by
  induction R with
  | @zero M' m H hH iso =>
    intro q hq
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
    exact (isZero_groupHomology_succ_finiteOrbitChainRep H hH k).of_iso
      ((groupHomology.functor ℤ G (k + 1)).mapIso iso.symm)
  | @step M' K' d' m H hH ι π w hSE _ ih =>
    intro q hq
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
    have hdk : d' < k := by omega
    exact isZero_of_exact_moduleCat (groupHomology.mapShortComplex₃_exact hSE (i := k + 1)
      (j := k) rfl) (isZero_groupHomology_succ_finiteOrbitChainRep H hH k) (ih hdk)

private theorem isZero_groupCohomology_dual_of_resolution_gt {G : Type} [Group G]
    [IsMulTorsionFree G] {M : Rep.{0} ℤ G} {d : ℕ} (R : EquivariantFiniteResolution G M d) :
    Module.Projective ℤ M.V → ∀ {q : ℕ}, d < q →
      Limits.IsZero (groupCohomology (dualIntRep M) q) := by
  induction R with
  | @zero M' m H hH iso =>
    intro _ q hq
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
    have hDualIso : dualIntRep M' ≅ dualIntRep (finiteOrbitChainRep H) :=
      { hom := dualIntRepMap iso.hom
        inv := dualIntRepMap iso.inv
        hom_inv_id := Rep.hom_ext (IntertwiningMap.ext (LinearMap.ext fun (φ : M'.V →ₗ[ℤ] ℤ) ↦
          LinearMap.ext fun x ↦ by
            change φ (iso.hom.hom (iso.inv.hom x)) = φ x
            simp))
        inv_hom_id := Rep.hom_ext (IntertwiningMap.ext (LinearMap.ext fun
            (φ : CosetChainCarrier H →ₗ[ℤ] ℤ) ↦
          LinearMap.ext fun x ↦ by
            change φ (iso.inv.hom (iso.hom.hom x)) = φ x
            simp)) }
    exact (isZero_groupCohomology_succ_dual_finiteOrbitChainRep H hH k).of_iso
      ((groupCohomology.functor ℤ G (k + 1)).mapIso hDualIso)
  | @step M' K' d' m H hH ι π w hSE _ ih =>
    intro hProjM q hq
    let S_rep := ShortComplex.mk ι π w
    have _hProjX2 : Module.Projective ℤ S_rep.X₂.V := instProjectiveFiniteOrbitChainRep H
    have _hProjX3 : Module.Projective ℤ S_rep.X₃.V := hProjM
    obtain ⟨hProjK, hDualSE⟩ := projective_and_dual_shortExact hSE
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
    have hdk : d' < k := by omega
    exact isZero_of_exact_moduleCat (groupCohomology.mapShortComplex₁_exact hDualSE (i := k)
      (j := k + 1) rfl) (ih hProjK hdk)
      (isZero_groupCohomology_succ_dual_finiteOrbitChainRep H hH k)

/-- **Serre / Borel–Serre Torsion-Free Spine Homology Vanishing**: if a torsion-free group `G`
admits a `d`-dimensional `EquivariantFiniteSpine G d`, then `H_q(G; ℤ) = 0` for all `q > d`. -/
theorem subsingleton_groupHomology_of_finiteSpine_of_isMulTorsionFree {G : Type} [Group G]
    [IsMulTorsionFree G] {d : ℕ} (S : EquivariantFiniteSpine G d) {q : ℕ} (hq : d < q) :
    Subsingleton (groupHomology (Rep.trivial ℤ G ℤ) q) :=
  subsingleton_of_isZero_moduleCat (isZero_groupHomology_of_resolution_gt S hq)

/-- **Serre / Borel–Serre Torsion-Free Spine Cohomological Dimension Bound**: if a torsion-free
group `G` admits a `d`-dimensional `EquivariantFiniteSpine G d`, then `H^q(G; ℤ) = 0` for all
`q > d` (`cd_ℤ(G) ≤ d`). -/
theorem subsingleton_groupCohomology_of_finiteSpine_of_isMulTorsionFree {G : Type} [Group G]
    [IsMulTorsionFree G] {d : ℕ} (S : EquivariantFiniteSpine G d) {q : ℕ} (hq : d < q) :
    Subsingleton (groupCohomology (Rep.trivial ℤ G ℤ) q) := by
  have hProj : Module.Projective ℤ (Rep.trivial ℤ G ℤ).V := by
    change Module.Projective ℤ ℤ
    infer_instance
  have hZero : Limits.IsZero (groupCohomology (Rep.trivial ℤ G ℤ) q) :=
    (isZero_groupCohomology_dual_of_resolution_gt S hProj hq).of_iso
      ((groupCohomology.functor ℤ G q).mapIso dualTrivialIso.symm)
  exact subsingleton_of_isZero_moduleCat hZero

/-- Torsion-free spine cohomological vanishing for `integralGroupCohomology G q` (`q > d`). -/
theorem subsingleton_integralGroupCohomology_of_finiteSpine_of_isMulTorsionFree {G : Type}
    [Group G] [IsMulTorsionFree G] {d : ℕ} (S : EquivariantFiniteSpine G d) {q : ℕ}
    (hq : d < q) : Subsingleton (integralGroupCohomology G q) := by
  rw [integralGroupCohomology_eq]
  exact subsingleton_groupCohomology_of_finiteSpine_of_isMulTorsionFree S hq

/-- Ground instance on `Multiplicative ℤ`: `H_q(ℤ; ℤ) = 0` for all `q > 1` via `intCell1Spine`. -/
theorem subsingleton_groupHomology_int_of_gt_one {q : ℕ} (hq : 1 < q) :
    Subsingleton (groupHomology (Rep.trivial ℤ (Multiplicative ℤ) ℤ) q) :=
  subsingleton_groupHomology_of_finiteSpine_of_isMulTorsionFree intTrivialFiniteResolution hq

/-- Ground instance on `Multiplicative ℤ`: `H^q(ℤ; ℤ) = 0` for all `q > 1` via `intCell1Spine`. -/
theorem subsingleton_groupCohomology_int_of_gt_one {q : ℕ} (hq : 1 < q) :
    Subsingleton (groupCohomology (Rep.trivial ℤ (Multiplicative ℤ) ℤ) q) :=
  subsingleton_groupCohomology_of_finiteSpine_of_isMulTorsionFree intTrivialFiniteResolution hq

end SpinesAndWitnesses

end Algebra.ArithmeticGroups.EquivariantSpineHomology
