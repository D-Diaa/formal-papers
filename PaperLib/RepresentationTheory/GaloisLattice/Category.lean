module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.FiniteExtension
public import TauCeti.RepresentationTheory.GaloisLattice.Duality
public import TauCeti.RepresentationTheory.GaloisLattice.SeparableActionField
public import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Basic
public import TauCeti.RepresentationTheory.LinHom.Basic
public import TauCeti.RepresentationTheory.LinearCharacter.Basic

import PaperLib.RepresentationTheory.GaloisLattice.PontryaginDuality
import TauCeti.LinearAlgebra.FreeModule.PID
import TauCeti.LinearAlgebra.Submodule.Primitive

/-!
# Categorical Closure, Splitting Criteria, and Weil Restriction of Galois Lattices

Categorical closure, saturated subrepresentations and torsion-free quotients, splitting criteria,
base change, Weil restriction, and quadratic non-split separation witnesses for integral Galois
lattices (`galoisLatticeProperty` and `GaloisLatticeCat`) over an arbitrary field `k`.

## Main declarations

* `TauCeti.galoisLatticeProperty_iff_isOpen_ker`: open-kernel characterization of Galois lattices.
* `TauCeti.GaloisLatticeCat.trivial`, `TauCeti.GaloisLatticeCat.IsSplit`,
  `TauCeti.GaloisLatticeCat.ofMulAction`: trivial, split, and permutation Galois lattices.
* `TauCeti.GaloisLatticeCat.prod`, `TauCeti.GaloisLatticeCat.tensor`,
  `TauCeti.GaloisLatticeCat.linHom`, `TauCeti.GaloisLatticeCat.dualTensorHomIso`: direct sums,
  tensor products, internal homomorphisms, rank formulas, and contragredient contraction.
* `Subrepresentation.IsSaturated`, `TauCeti.GaloisLatticeCat.subrepresentation`,
  `TauCeti.GaloisLatticeCat.quotient`, `TauCeti.galoisLatticeProperty_quotient_iff_isSaturated`:
  saturated subrepresentations, quotient Galois lattices, `ℤ`-splitting, and rank additivity.
* `TauCeti.GaloisLatticeCat.resOfContinuous`, `TauCeti.GaloisLatticeCat.baseChange`,
  `TauCeti.GaloisLatticeCat.isSplit_resOfContinuous_separableActionField`: base change along
  continuous Galois maps and finite Galois trivialization over `separableActionField M`.
* `TauCeti.GaloisLatticeCat.weilRestrictionCoind`, `TauCeti.GaloisLatticeCat.weilRestrictionInd`,
  `TauCeti.GaloisLatticeCat.weilRestrictionIndCoindIso`,
  `TauCeti.GaloisLatticeCat.weilRestrictionExtension`: Weil restriction along open subgroups and
  finite separable extensions.
* `TauCeti.GaloisLatticeCat.quadImagLattice`,
  `TauCeti.GaloisLatticeCat.not_isSplit_quadImagLattice`,
  `TauCeti.GaloisLatticeCat.isSplit_baseChange_quadImagLattice`: rank-`1` quadratic Galois lattice
  over `ℚ` attached to `X ^ 2 + 1`, non-split over `ℚ` and split over `ℚ⟮i⟯`.
-/

public section

open CategoryTheory
open scoped TensorProduct MonoidAlgebra

namespace Rep
universe u v w
variable {R : Type u} [CommRing R] {G : Type v} [Group G]
/-- Binary product of bundled representations in `Rep.{w} R G`. -/
noncomputable abbrev prod (A B : Rep.{w} R G) : Rep.{w} R G := Rep.of (A.ρ.prod B.ρ)

/-- Tensor product of bundled representations in `Rep.{max u w} R G`. -/
noncomputable abbrev tprod (A B : Rep.{max u w} R G) : Rep.{max u w} R G := Rep.of (A.ρ.tprod B.ρ)

/-- Internal homomorphism representation `Hom_R(A, B)` in `Rep.{w} R G`. -/
noncomputable abbrev linHom (A B : Rep.{w} R G) : Rep.{w} R G := Rep.of (A.ρ.linHom B.ρ)

/-- A `Subrepresentation A.ρ` bundled as an object of `Rep.{w} R G`. -/
abbrev ofSubrepresentation {A : Rep.{w} R G} (S : Subrepresentation A.ρ) : Rep.{w} R G :=
  Rep.of S.toRepresentation

/-- The quotient of `A : Rep.{w} R G` by `S : Subrepresentation A.ρ` in `Rep.{w} R G`. -/
abbrev quotientOfSubrepresentation {A : Rep.{w} R G} (S : Subrepresentation A.ρ) : Rep.{w} R G :=
  Rep.of S.quotient
end Rep

namespace Subrepresentation
section Ring
variable {R G V : Type*} [Ring R] [Monoid G] [AddCommGroup V] [Module R V]
  {ρ : Representation R G V}
/-- A subrepresentation `S` of `ρ` is saturated (pure) when `V ⧸ S.toSubmodule` is torsion-free. -/
protected class IsSaturated (S : Subrepresentation ρ) : Prop where
  /-- The quotient `R`-module `V ⧸ S.toSubmodule` is torsion-free. -/
  isTorsionFree_quotient : Module.IsTorsionFree R (V ⧸ S.toSubmodule)

/-- Unfolded definition of `Subrepresentation.IsSaturated`. -/
@[simp, grind =]
theorem isSaturated_iff_isTorsionFree_quotient (S : Subrepresentation ρ) :
    S.IsSaturated ↔ Module.IsTorsionFree R (V ⧸ S.toSubmodule) :=
  ⟨fun h ↦ h.isTorsionFree_quotient, fun h ↦ ⟨h⟩⟩

/-- The quotient by a saturated subrepresentation is torsion-free. -/
instance instIsTorsionFreeQuotient (S : Subrepresentation ρ) [S.IsSaturated] :
    Module.IsTorsionFree R (V ⧸ S.toSubmodule) :=
  Subrepresentation.IsSaturated.isTorsionFree_quotient

/-- The top subrepresentation `⊤` is saturated since `V ⧸ ⊤` is a subsingleton. -/
instance instIsSaturatedTop : (⊤ : Subrepresentation ρ).IsSaturated where
  isTorsionFree_quotient := by
    have : Subsingleton (V ⧸ (⊤ : Subrepresentation ρ).toSubmodule) := by
      rw [toSubmodule_top]; infer_instance
    infer_instance

/-- The bottom subrepresentation `⊥` of a torsion-free module is saturated. -/
instance instIsSaturatedBot [Module.IsTorsionFree R V] : (⊥ : Subrepresentation ρ).IsSaturated where
  isTorsionFree_quotient :=
    let e := Submodule.quotEquivOfEqBot _ (toSubmodule_bot (ρ := ρ))
    e.injective.moduleIsTorsionFree e.toLinearMap fun _ _ ↦ map_smul _ _ _
end Ring

section IsDomain
variable {R G V : Type*} [Ring R] [IsDomain R] [Monoid G] [AddCommGroup V] [Module R V]
  {ρ : Representation R G V}
/-- Over a domain, `S` is saturated iff `c • m ∈ S → m ∈ S` for every nonzero scalar `c ≠ 0`. -/
theorem isSaturated_iff_smul_mem (S : Subrepresentation ρ) :
    S.IsSaturated ↔ ∀ ⦃c : R⦄, c ≠ 0 → ∀ ⦃m : V⦄, c • m ∈ S → m ∈ S := by
  rw [isSaturated_iff_isTorsionFree_quotient]
  refine ⟨fun h c hc m hcm ↦ ?_, fun h ↦
    S.toSubmodule.isTorsionFree_quotient_of_smul_mem fun c m hc hcm ↦ h hc hcm⟩
  have hq : c • S.toSubmodule.mkQ m = 0 := by
    rwa [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact (Submodule.Quotient.mk_eq_zero S.toSubmodule).mp ((smul_eq_zero.mp hq).resolve_left hc)

/-- Over a domain, binary intersections preserve saturation of subrepresentations. -/
theorem IsSaturated.inf {S₁ S₂ : Subrepresentation ρ} (h₁ : S₁.IsSaturated)
    (h₂ : S₂.IsSaturated) : (S₁ ⊓ S₂).IsSaturated := by
  rw [isSaturated_iff_smul_mem] at h₁ h₂ ⊢
  exact fun c hc m hm ↦ ⟨h₁ hc hm.1, h₂ hc hm.2⟩
end IsDomain

/-- `[Nontrivial]` separation witnesses for `Subrepresentation.IsSaturated` on `ℤ`: `⊥` is
saturated while `2ℤ` is not saturated. -/
theorem exists_isSaturated_and_not_isSaturated_int :
    let ρ := Representation.trivial ℤ (Multiplicative ℤ) ℤ
    Nontrivial ℤ ∧ (∃ S : Subrepresentation ρ, S.IsSaturated) ∧
      (∃ S : Subrepresentation ρ, ¬ S.IsSaturated) := by
  refine ⟨inferInstance, ⟨⊥, inferInstance⟩, ⟨⟨Submodule.span ℤ {(2 : ℤ)}, fun _ _ hx ↦ hx⟩, ?_⟩⟩
  rw [isSaturated_iff_smul_mem]; intro h
  have h1 : (1 : ℤ) ∈ Submodule.span ℤ {(2 : ℤ)} :=
    h (by decide : (2 : ℤ) ≠ 0) (Submodule.subset_span (by simp))
  rw [Ideal.mem_span_singleton] at h1; exact absurd h1 (by decide)
end Subrepresentation

namespace TauCeti
universe u

section PIDRepHelpers
universe uR uG uV
variable {R : Type uR} [CommRing R] {G : Type uG} [Group G]
private theorem finrank_int_congr {V : Type*} [AddCommGroup V] (m₁ m₂ : Module ℤ V) :
    @Module.finrank ℤ V _ _ m₁ = @Module.finrank ℤ V _ _ m₂ := by
  obtain rfl : m₁ = m₂ := Subsingleton.elim _ _; rfl

private theorem rep_prod_ker_le (A B : Rep.{uV} R G) :
    A.ρ.ker ⊓ B.ρ.ker ≤ (A.prod B).ρ.ker := fun _ hg ↦
  MonoidHom.mem_ker.mpr <| LinearMap.ext fun x ↦
    Prod.ext (LinearMap.congr_fun (MonoidHom.mem_ker.mp hg.1) x.1)
      (LinearMap.congr_fun (MonoidHom.mem_ker.mp hg.2) x.2)

private theorem rep_tprod_free_and_finite (A B : Rep.{max uR uV} R G) [Module.Free R A]
    [Module.Finite R A] [Module.Free R B] [Module.Finite R B] :
    Module.Free R (A.tprod B) ∧ Module.Finite R (A.tprod B) := ⟨inferInstance, inferInstance⟩

private theorem rep_tprod_ker_le (A B : Rep.{max uR uV} R G) :
    A.ρ.ker ⊓ B.ρ.ker ≤ (A.tprod B).ρ.ker := fun _ hg ↦
  MonoidHom.mem_ker.mpr <| TensorProduct.ext' (R := R) (M := A.V) (N := B.V) fun v w ↦ by
    simp [Representation.tprod_apply, MonoidHom.mem_ker.mp hg.1, MonoidHom.mem_ker.mp hg.2,
      one_apply_eq_self]

private noncomputable def dualTensorLinHomIso (A B : Rep.{max uR uV} R G)
    [Module.Finite R A] [Module.Projective R A] : A.dual.tprod B ≅ A.linHom B :=
  Rep.mkIso (Representation.Equiv.dualTensorHomOfProjective A.ρ B.ρ)

private theorem dualTensorLinHomIso_hom_apply (A B : Rep.{max uR uV} R G)
    [Module.Finite R A] [Module.Projective R A] (φ : Module.Dual R A) (b : B) (a : A) :
    ((dualTensorLinHomIso A B).hom.hom (φ ⊗ₜ[R] b)) a = φ a • b := by
  rw [dualTensorLinHomIso, Rep.mkIso_hom_hom_apply]
  change Representation.Equiv.dualTensorHomOfProjective A.ρ B.ρ (φ ⊗ₜ[R] b) a = φ a • b
  rw [Representation.Equiv.dualTensorHomOfProjective_apply, dualTensorHom_apply]

private theorem rep_subrep_free_finite [IsDomain R] [IsPrincipalIdealRing R]
    (A : Rep.{uV} R G) [Module.Free R A] [Module.Finite R A] (S : Subrepresentation A.ρ) :
    Module.Free R (Rep.ofSubrepresentation S) ∧ Module.Finite R (Rep.ofSubrepresentation S) :=
  ⟨S.toSubmodule.free_of_isPrincipalIdealRing, inferInstance⟩

private theorem rep_subrep_ker_le (A : Rep.{uV} R G) (S : Subrepresentation A.ρ) :
    A.ρ.ker ≤ (Rep.ofSubrepresentation S).ρ.ker := fun g hg ↦
  MonoidHom.mem_ker.mpr <| LinearMap.ext fun x ↦ Subtype.ext <| by
    change A.ρ g x.1 = x.1; rw [MonoidHom.mem_ker.mp hg, one_apply_eq_self]

private noncomputable def rep_subrep_subtype (A : Rep.{uV} R G) (S : Subrepresentation A.ρ) :
    Rep.ofSubrepresentation S ⟶ A := Rep.ofHom S.subtype

private noncomputable def rep_quotient_mk (A : Rep.{uV} R G) (S : Subrepresentation A.ρ) :
    A ⟶ Rep.quotientOfSubrepresentation S := Rep.ofHom ⟨S.toSubmodule.mkQ, fun _ ↦ rfl⟩

private theorem rep_quotient_finite (A : Rep.{uV} R G) [Module.Finite R A]
    (S : Subrepresentation A.ρ) : Module.Finite R (Rep.quotientOfSubrepresentation S) :=
  Module.Finite.of_surjective S.toSubmodule.mkQ S.toSubmodule.mkQ_surjective

private theorem rep_quotient_free_iff_isSaturated [IsDomain R] [IsPrincipalIdealRing R]
    (A : Rep.{uV} R G) [Module.Finite R A] (S : Subrepresentation A.ρ) :
    Module.Free R (Rep.quotientOfSubrepresentation S) ↔ S.IsSaturated := by
  let _ : Module.Finite R (A ⧸ S.toSubmodule) := rep_quotient_finite A S
  exact Module.free_iff_isTorsionFree.trans
    (Subrepresentation.isSaturated_iff_isTorsionFree_quotient S).symm

private theorem rep_quotient_ker_le (A : Rep.{uV} R G) (S : Subrepresentation A.ρ) :
    A.ρ.ker ≤ (Rep.quotientOfSubrepresentation S).ρ.ker := fun g hg ↦
  MonoidHom.mem_ker.mpr <| LinearMap.ext fun (q : A ⧸ S.toSubmodule) ↦ by
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective S.toSubmodule q
    change Submodule.Quotient.mk (A.ρ g v) = Submodule.Quotient.mk v
    rw [MonoidHom.mem_ker.mp hg, one_apply_eq_self]

private theorem rep_coind_free_finite_and_finrank [StrongRankCondition R]
    (S : Subgroup G) [S.FiniteIndex] (N : Rep.{uV} R S) [Module.Free R N] [Module.Finite R N] :
    (Module.Free R (Rep.coind S.subtype N) ∧ Module.Finite R (Rep.coind S.subtype N)) ∧
      @Module.finrank R (Rep.coind S.subtype N) _ _ (Rep.coind S.subtype N).hV2 =
        S.index * @Module.finrank R N _ _ N.hV2 := by
  let _ := S.fintypeQuotientOfFiniteIndex
  let _ : Fintype (Quotient (QuotientGroup.rightRel S)) := QuotientGroup.fintypeQuotientRightRel
  let e := TauCeti.Rep.coindSubtypeEquivPi N
  refine ⟨⟨Module.Free.of_equiv e.symm, Module.Finite.equiv e.symm⟩, ?_⟩
  rw [LinearEquiv.finrank_eq e, Module.finrank_pi_fintype]
  simp [QuotientGroup.card_quotient_rightRel, Subgroup.index_eq_card]

private theorem rep_coind_normalCore_le_ker (S : Subgroup G) (N : Rep.{uV} R S) :
    (N.ρ.ker.map S.subtype).normalCore ≤ (Rep.coind S.subtype N).ρ.ker := fun w hw ↦ by
  let V : Subgroup G := N.ρ.ker.map S.subtype
  refine MonoidHom.mem_ker.mpr <| LinearMap.ext fun (f : Representation.coindV S.subtype N.ρ) ↦
    Subtype.ext (funext fun g ↦ ?_)
  change f.1 (g * w) = f.1 g
  obtain ⟨u, hu, hug⟩ := Subgroup.mem_map.mp <|
    V.normalCore_le ((Subgroup.normalCore_normal V).conj_mem w hw g)
  rw [(by rw [hug]; group : g * w = S.subtype u * g), f.2 u g, MonoidHom.mem_ker.mp hu,
    one_apply_eq_self]

private noncomputable def rep_res_prod_iso {H : Type*} [Group H] (φ : H →* G)
    (A B : Rep.{uV} R G) : Rep.res φ (A.prod B) ≅ (Rep.res φ A).prod (Rep.res φ B) :=
  Rep.mkIso (Representation.Equiv.mk (LinearEquiv.refl R (A.V × B.V)) fun _ ↦ rfl)

private noncomputable def rep_res_tprod_iso {H : Type*} [Group H] (φ : H →* G)
    (A B : Rep.{max uR uV} R G) : Rep.res φ (A.tprod B) ≅ (Rep.res φ A).tprod (Rep.res φ B) :=
  Rep.mkIso (Representation.Equiv.mk (LinearEquiv.refl R (A.V ⊗[R] B.V)) fun _ ↦ rfl)

private theorem rep_finrank_ofMulAction {X : Type uV} [StrongRankCondition R]
    [MulAction G X] [Finite X] :
    @Module.finrank R (Rep.ofMulAction R G X) _ _ (Rep.ofMulAction R G X).hV2 = Nat.card X := by
  cases nonempty_fintype X
  rw [Module.finrank_eq_card_basis (MonoidAlgebra.basis X R), Nat.card_eq_fintype_card]

private theorem rep_finrank_prod [StrongRankCondition R] (A B : Rep.{uV} R G) [Module.Free R A]
    [Module.Finite R A] [Module.Free R B] [Module.Finite R B] :
    @Module.finrank R (A.prod B) _ _ (A.prod B).hV2 =
      @Module.finrank R A _ _ A.hV2 + @Module.finrank R B _ _ B.hV2 := Module.finrank_prod

private theorem rep_finrank_tprod [StrongRankCondition R] (A B : Rep.{max uR uV} R G)
    [Module.Free R A] [Module.Free R B] :
    @Module.finrank R (A.tprod B) _ _ (A.tprod B).hV2 =
      @Module.finrank R A _ _ A.hV2 * @Module.finrank R B _ _ B.hV2 := Module.finrank_tensorProduct

private theorem rep_finrank_dual (A : Rep.{max uR uV} R G)
    [Module.Free R A] [Module.Finite R A] :
    @Module.finrank R A.dual _ _ A.dual.hV2 = @Module.finrank R A _ _ A.hV2 := by
  classical exact (Module.Free.chooseBasis R A).toDualEquiv.finrank_eq.symm

private theorem rep_exists_isCompl_and_finrank_of_isSaturated [IsDomain R]
    [IsPrincipalIdealRing R] (A : Rep.{uV} R G) [Module.Free R A] [Module.Finite R A]
    (S : Subrepresentation A.ρ) [S.IsSaturated] :
    (∃ T : Submodule R A, IsCompl S.toSubmodule T) ∧
      @Module.finrank R A _ _ A.hV2 =
        @Module.finrank R S.toSubmodule _ _ _ + @Module.finrank R (A ⧸ S.toSubmodule) _ _ _ := by
  let _ : Module.Finite R (A ⧸ S.toSubmodule) := rep_quotient_finite A S
  exact ⟨(Submodule.exists_isCompl_iff_isTorsionFree_quotient S.toSubmodule).mpr
    (Subrepresentation.IsSaturated.isTorsionFree_quotient (S := S)),
    (Submodule.finrank_quotient_add_finrank S.toSubmodule).symm.trans (add_comm _ _)⟩

private theorem rep_finrank_eq_of_iso {A B : Rep.{uV} R G} (e : A ≅ B) :
    @Module.finrank R A _ _ A.hV2 = @Module.finrank R B _ _ B.hV2 :=
  (Representation.equivOfIso e).toLinearEquiv.finrank_eq
end PIDRepHelpers

section OpenKernel
variable {k : Type u} [Field k]

private def vectorStabilizer {G V : Type*} [Group G] [AddCommGroup V] [Module ℤ V]
    (ρ : Representation ℤ G V) (x : V) : Subgroup G where
  carrier := {g | ρ g x = x}
  one_mem' := by rw [Set.mem_ofPred_eq, map_one, one_apply_eq_self]
  mul_mem' {a b} ha hb := by
    rw [Set.mem_ofPred_eq] at ha hb ⊢; rw [map_mul, mul_apply_eq_comp, hb, ha]
  inv_mem' {a} ha := by rw [Set.mem_ofPred_eq] at ha ⊢; simpa using (congrArg (ρ a⁻¹) ha).symm

/-- Every open subgroup of `Field.absoluteGaloisGroup k` has finite index. -/
theorem finiteIndex_of_isOpen_absoluteGaloisGroup {U : Subgroup (Field.absoluteGaloisGroup k)}
    (hU : IsOpen (U : Set (Field.absoluteGaloisGroup k))) : U.FiniteIndex :=
  have : Finite (Field.absoluteGaloisGroup k ⧸ U) :=
    Field.absoluteGaloisGroup.finite_quotient_of_isOpen U hU
  Subgroup.finiteIndex_of_finite_quotient

/-- Every bundled `OpenSubgroup` of `Field.absoluteGaloisGroup k` has finite index. -/
instance instFiniteIndexOpenSubgroupAbsoluteGaloisGroup
    (U : OpenSubgroup (Field.absoluteGaloisGroup k)) : U.toSubgroup.FiniteIndex :=
  finiteIndex_of_isOpen_absoluteGaloisGroup U.isOpen

/-- Open-kernel characterization: `galoisLatticeProperty k M` holds iff `M` is finite free over
`ℤ` and `M.ρ.ker` is open in `Field.absoluteGaloisGroup k`. -/
theorem galoisLatticeProperty_iff_isOpen_ker (M : Rep.{u} ℤ (Field.absoluteGaloisGroup k)) :
    galoisLatticeProperty k M ↔
      (@Module.Free ℤ M _ _ M.hV2 ∧ @Module.Finite ℤ M _ _ M.hV2) ∧
        IsOpen (M.ρ.ker : Set (Field.absoluteGaloisGroup k)) := by
  rw [galoisLatticeProperty_iff]
  refine and_congr_right fun ⟨_, hfin⟩ ↦ ⟨fun hopen ↦ ?_, fun hker x ↦
    Subgroup.isOpen_mono (H₂ := vectorStabilizer M.ρ x) (fun g hg ↦ ?_) hker⟩
  · let _ : Module.Finite ℤ M := hfin; exact Representation.isOpen_ker_of_finite M.ρ hopen
  · change M.ρ g x = x; rw [MonoidHom.mem_ker.mp hg, one_apply_eq_self]

/-- Sufficient criterion for `galoisLatticeProperty k` from an open subgroup inside `M.ρ.ker`. -/
theorem galoisLatticeProperty_of_isOpen_le_ker {M : Rep.{u} ℤ (Field.absoluteGaloisGroup k)}
    (hfree : @Module.Free ℤ M _ _ M.hV2) (hfin : @Module.Finite ℤ M _ _ M.hV2)
    {U : Subgroup (Field.absoluteGaloisGroup k)}
    (hU : IsOpen (U : Set (Field.absoluteGaloisGroup k))) (hle : U ≤ M.ρ.ker) :
    galoisLatticeProperty k M :=
  (galoisLatticeProperty_iff_isOpen_ker M).mpr ⟨⟨hfree, hfin⟩, Subgroup.isOpen_mono hle hU⟩
end OpenKernel

section PropertyClosure
variable (k : Type u) [Field k]

/-- Any finite free `ℤ`-module with trivial Galois action satisfies `galoisLatticeProperty k`. -/
theorem galoisLatticeProperty_trivial (V : Type u) [AddCommGroup V] [Module ℤ V]
    [Module.Free ℤ V] [Module.Finite ℤ V] :
    galoisLatticeProperty k (Rep.trivial ℤ (Field.absoluteGaloisGroup k) V) :=
  galoisLatticeProperty_of_isOpen_le_ker (U := ⊤) inferInstance inferInstance isOpen_univ
    fun _ _ ↦ rfl

/-- Permutation representations on finite `Γ_k`-sets with open stabilizers are Galois lattices. -/
theorem galoisLatticeProperty_ofMulAction (X : Type u) [Finite X]
    [MulAction (Field.absoluteGaloisGroup k) X]
    (hopen : ∀ x : X, IsOpen (MulAction.stabilizer (Field.absoluteGaloisGroup k) x :
      Set (Field.absoluteGaloisGroup k))) :
    galoisLatticeProperty k (Rep.ofMulAction ℤ (Field.absoluteGaloisGroup k) X) := by
  let b := MonoidAlgebra.basis X ℤ
  let U : Subgroup (Field.absoluteGaloisGroup k) :=
    ⨅ x : X, MulAction.stabilizer (Field.absoluteGaloisGroup k) x
  have hUopen : IsOpen (U : Set (Field.absoluteGaloisGroup k)) := by
    rw [Subgroup.coe_iInf]; exact isOpen_iInter_of_finite hopen
  refine galoisLatticeProperty_of_isOpen_le_ker
    (M := Rep.ofMulAction ℤ (Field.absoluteGaloisGroup k) X)
    (Module.Free.of_basis b) (Module.Finite.of_basis b) hUopen fun σ hσ ↦ ?_
  refine MonoidHom.mem_ker.mpr <| MonoidAlgebra.lhom_ext' fun x ↦ LinearMap.ext_ring ?_
  simp [Representation.ofMulAction_single,
    MulAction.mem_stabilizer_iff.mp (Subgroup.mem_iInf.mp hσ x)]

variable {k}

/-- Binary products of integral Galois lattices satisfy `galoisLatticeProperty k`. -/
theorem galoisLatticeProperty_prod {M N : Rep.{u} ℤ (Field.absoluteGaloisGroup k)}
    (hM : galoisLatticeProperty k M) (hN : galoisLatticeProperty k N) :
    galoisLatticeProperty k (M.prod N) := by
  obtain ⟨⟨hMf, hMfin⟩, hMo⟩ := (galoisLatticeProperty_iff_isOpen_ker M).mp hM
  obtain ⟨⟨hNf, hNfin⟩, hNo⟩ := (galoisLatticeProperty_iff_isOpen_ker N).mp hN
  let _ := hMf; let _ := hMfin; let _ := hNf; let _ := hNfin
  exact galoisLatticeProperty_of_isOpen_le_ker (M := M.prod N)
    inferInstance inferInstance (hMo.inter hNo) (rep_prod_ker_le M N)

/-- Integral tensor products of Galois lattices satisfy `galoisLatticeProperty k`. -/
theorem galoisLatticeProperty_tprod {M N : Rep.{u} ℤ (Field.absoluteGaloisGroup k)}
    (hM : galoisLatticeProperty k M) (hN : galoisLatticeProperty k N) :
    galoisLatticeProperty k (M.tprod N) := by
  obtain ⟨⟨hMf, hMfin⟩, hMo⟩ := (galoisLatticeProperty_iff_isOpen_ker M).mp hM
  obtain ⟨⟨hNf, hNfin⟩, hNo⟩ := (galoisLatticeProperty_iff_isOpen_ker N).mp hN
  let _ := hMf; let _ := hMfin; let _ := hNf; let _ := hNfin
  obtain ⟨hfree, hfin⟩ := rep_tprod_free_and_finite.{0, u, u} M N
  exact galoisLatticeProperty_of_isOpen_le_ker (M := M.tprod N)
    hfree hfin (hMo.inter hNo) (rep_tprod_ker_le.{0, u, u} M N)

/-- Internal homomorphism representations `Hom_ℤ(M, N)` between Galois lattices are Galois
lattices. -/
theorem galoisLatticeProperty_linHom {M N : Rep.{u} ℤ (Field.absoluteGaloisGroup k)}
    (hM : galoisLatticeProperty k M) (hN : galoisLatticeProperty k N) :
    galoisLatticeProperty k (M.linHom N) := by
  rcases M with @⟨MV, hMV1, hMV2, ρM⟩
  obtain rfl : hMV2 = AddCommGroup.toIntModule MV := Subsingleton.elim _ _
  have hM' := (galoisLatticeProperty_iff k (Rep.of ρM)).mp hM
  let _ := hM'.1.1; let _ := hM'.1.2
  exact ObjectProperty.prop_of_iso (galoisLatticeProperty k)
    (dualTensorLinHomIso.{0, u, u} (Rep.of ρM) N)
    (galoisLatticeProperty_tprod (galoisLatticeProperty_dual ρM hM'.2) hN)

/-- Every subrepresentation of an integral Galois lattice satisfies `galoisLatticeProperty k`. -/
theorem galoisLatticeProperty_subrepresentation {M : Rep.{u} ℤ (Field.absoluteGaloisGroup k)}
    (hM : galoisLatticeProperty k M) (S : Subrepresentation M.ρ) :
    galoisLatticeProperty k (Rep.ofSubrepresentation S) := by
  obtain ⟨⟨hMf, hMfin⟩, hMo⟩ := (galoisLatticeProperty_iff_isOpen_ker M).mp hM
  let _ := hMf; let _ := hMfin
  obtain ⟨hSfree, hSfin⟩ := rep_subrep_free_finite M S
  exact galoisLatticeProperty_of_isOpen_le_ker (M := Rep.ofSubrepresentation S)
    hSfree hSfin hMo (rep_subrep_ker_le M S)

/-- For a Galois lattice `M` and subrepresentation `S`, `Rep.quotientOfSubrepresentation S`
satisfies `galoisLatticeProperty k` iff `S` is saturated in `M`. -/
theorem galoisLatticeProperty_quotient_iff_isSaturated
    {M : Rep.{u} ℤ (Field.absoluteGaloisGroup k)}
    (hM : galoisLatticeProperty k M) (S : Subrepresentation M.ρ) :
    galoisLatticeProperty k (Rep.quotientOfSubrepresentation S) ↔ S.IsSaturated := by
  obtain ⟨⟨hMf, hMfin⟩, hMo⟩ := (galoisLatticeProperty_iff_isOpen_ker M).mp hM
  let _ := hMf; let _ := hMfin
  rw [galoisLatticeProperty_iff_isOpen_ker,
    and_iff_left (Subgroup.isOpen_mono (rep_quotient_ker_le M S) hMo),
    and_iff_left (rep_quotient_finite M S)]
  exact rep_quotient_free_iff_isSaturated M S

/-- Restriction along a continuous homomorphism `φ : Γ_K →* Γ_k` preserves
`galoisLatticeProperty`. -/
theorem galoisLatticeProperty_res_of_continuous {K : Type u} [Field K]
    {φ : Field.absoluteGaloisGroup K →* Field.absoluteGaloisGroup k} (hφ : Continuous φ)
    {M : Rep.{u} ℤ (Field.absoluteGaloisGroup k)} (hM : galoisLatticeProperty k M) :
    galoisLatticeProperty K (Rep.res φ M) :=
  let hM' := (galoisLatticeProperty_iff_isOpen_ker M).mp hM
  (galoisLatticeProperty_iff_isOpen_ker (Rep.res φ M)).mpr ⟨hM'.1, hM'.2.preimage hφ⟩

/-- Coinduction (Weil restriction) from an open subgroup `U ≤ Γ_k` preserves the Galois-lattice
property. -/
theorem galoisLatticeProperty_coind (U : OpenSubgroup (Field.absoluteGaloisGroup k))
    (N : Rep.{u} ℤ U.toSubgroup) [Module.Free ℤ N] [Module.Finite ℤ N]
    (hopen : ∀ y : N, IsOpen {u : U.toSubgroup | N.ρ u y = y}) :
    galoisLatticeProperty k (Rep.coind U.toSubgroup.subtype N) := by
  obtain ⟨⟨hfree, hfin⟩, -⟩ := rep_coind_free_finite_and_finrank.{0, u, u} U.toSubgroup N
  let V : Subgroup (Field.absoluteGaloisGroup k) := N.ρ.ker.map U.toSubgroup.subtype
  have hVo : IsOpen (V : Set (Field.absoluteGaloisGroup k)) := by
    rw [Subgroup.coe_map]
    exact U.isOpen.isOpenMap_subtype_val _ (Representation.isOpen_ker_of_finite N.ρ hopen)
  have := finiteIndex_of_isOpen_absoluteGaloisGroup hVo
  exact galoisLatticeProperty_of_isOpen_le_ker (M := Rep.coind U.toSubgroup.subtype N) hfree hfin
    (Subgroup.isOpen_of_isClosed_of_finiteIndex V.normalCore
      (V.normalCore_isClosed (Subgroup.isClosed_of_isOpen V hVo)))
    (rep_coind_normalCore_le_ker.{0, u, u} U.toSubgroup N)

/-- Induction (Weil restriction) from an open subgroup `U ≤ Γ_k` preserves the Galois-lattice
property. -/
theorem galoisLatticeProperty_ind (U : OpenSubgroup (Field.absoluteGaloisGroup k))
    (N : Rep.{u} ℤ U.toSubgroup) [Module.Free ℤ N] [Module.Finite ℤ N]
    (hopen : ∀ y : N, IsOpen {u : U.toSubgroup | N.ρ u y = y}) :
    galoisLatticeProperty k (Rep.ind U.toSubgroup.subtype N) := by
  classical
  exact ObjectProperty.prop_of_iso (galoisLatticeProperty k)
    (Rep.indCoindIso.{u, 0, u} N).symm (galoisLatticeProperty_coind U N hopen)
end PropertyClosure

namespace GaloisLatticeCat

section TrivialSplitPerm
variable (k : Type u) [Field k]
/-- The trivial integral Galois lattice on a finitely generated free `ℤ`-module `V`. -/
noncomputable abbrev trivial (V : Type u) [AddCommGroup V] [Module ℤ V]
    [Module.Free ℤ V] [Module.Finite ℤ V] : GaloisLatticeCat k :=
  ⟨Rep.trivial ℤ (Field.absoluteGaloisGroup k) V, galoisLatticeProperty_trivial k V⟩

/-- The `ℤ`-rank of a trivial Galois lattice equals the `ℤ`-rank of its underlying module. -/
theorem finrank_trivial (V : Type u) [AddCommGroup V] [Module ℤ V]
    [Module.Free ℤ V] [Module.Finite ℤ V] :
    Module.finrank ℤ (trivial k V).obj = Module.finrank ℤ V := finrank_int_congr _ _

/-- Permutation Galois lattice `ℤ[X]` on a finite `Γ_k`-set `X` with open point stabilizers. -/
noncomputable abbrev ofMulAction (X : Type u) [Finite X] [MulAction (Field.absoluteGaloisGroup k) X]
    (hopen : ∀ x : X, IsOpen (MulAction.stabilizer (Field.absoluteGaloisGroup k) x :
      Set (Field.absoluteGaloisGroup k))) : GaloisLatticeCat k :=
  ⟨Rep.ofMulAction ℤ (Field.absoluteGaloisGroup k) X, galoisLatticeProperty_ofMulAction k X hopen⟩

/-- The `ℤ`-rank of a permutation Galois lattice `ℤ[X]` equals `Nat.card X`. -/
theorem finrank_ofMulAction (X : Type u) [Finite X] [MulAction (Field.absoluteGaloisGroup k) X]
    (hopen : ∀ x : X, IsOpen (MulAction.stabilizer (Field.absoluteGaloisGroup k) x :
      Set (Field.absoluteGaloisGroup k))) :
    Module.finrank ℤ (ofMulAction k X hopen).obj = Nat.card X :=
  (finrank_int_congr _ _).trans rep_finrank_ofMulAction.{0, u, u}

variable {k}
/-- An integral Galois lattice `M` over `k` is split when every absolute Galois automorphism acts
as the identity on `M`. -/
class IsSplit (M : GaloisLatticeCat k) : Prop where
  /-- Every absolute Galois automorphism acts as the identity linear map on `M.obj`. -/
  ρ_eq_one : ∀ σ : Field.absoluteGaloisGroup k, M.obj.ρ σ = 1

/-- Unfolded definition of `GaloisLatticeCat.IsSplit`. -/
@[simp, grind =]
theorem isSplit_iff (M : GaloisLatticeCat k) :
    IsSplit M ↔ ∀ σ : Field.absoluteGaloisGroup k, M.obj.ρ σ = 1 :=
  ⟨fun h ↦ h.ρ_eq_one, fun h ↦ ⟨h⟩⟩

/-- Every trivial Galois lattice is split. -/
instance instIsSplitTrivial (V : Type u) [AddCommGroup V] [Module ℤ V]
    [Module.Free ℤ V] [Module.Finite ℤ V] : IsSplit (trivial k V) := ⟨fun _ ↦ rfl⟩

/-- On a split Galois lattice, every absolute Galois automorphism fixes every element. -/
@[simp]
theorem ρ_apply_of_isSplit (M : GaloisLatticeCat k) [IsSplit M]
    (σ : Field.absoluteGaloisGroup k) (x : M.obj) : M.obj.ρ σ x = x := by
  rw [IsSplit.ρ_eq_one σ, one_apply_eq_self]

/-- Splitting transfers across isomorphisms in `GaloisLatticeCat k`. -/
theorem isSplit_of_iso {M N : GaloisLatticeCat k} (e : M ≅ N) (hM : IsSplit M) : IsSplit N := by
  rw [isSplit_iff] at hM ⊢; intro σ
  let f := Representation.equivOfIso ((galoisLatticeProperty k).ι.mapIso e)
  refine LinearMap.ext fun y ↦ f.symm.toLinearEquiv.injective ?_
  have hint := Representation.IntertwiningMap.isIntertwining _ _ f.symm.toIntertwiningMap σ y
  rw [Representation.Equiv.coe_toIntertwiningMap] at hint
  change f.symm.toLinearEquiv (N.obj.ρ σ y) = f.symm.toLinearEquiv y
  simpa [hM σ, one_apply_eq_self] using hint

/-- Isomorphic Galois lattices are simultaneously split or non-split. -/
theorem isSplit_iff_of_iso {M N : GaloisLatticeCat k} (e : M ≅ N) : IsSplit M ↔ IsSplit N :=
  ⟨isSplit_of_iso e, isSplit_of_iso e.symm⟩

/-- `M` is split iff its action kernel `M.obj.ρ.ker` is `⊤`. -/
theorem isSplit_iff_ker_eq_top (M : GaloisLatticeCat k) : IsSplit M ↔ M.obj.ρ.ker = ⊤ := by
  rw [isSplit_iff, Subgroup.eq_top_iff']; exact forall_congr' fun _ ↦ MonoidHom.mem_ker.symm

/-- `M` is split iff its faithful finite action quotient `actionQuotient M` is a subsingleton. -/
theorem isSplit_iff_subsingleton_actionQuotient (M : GaloisLatticeCat k) :
    IsSplit M ↔ Subsingleton (actionQuotient M) := by
  rw [isSplit_iff_ker_eq_top]
  refine ⟨fun h ↦ ⟨fun q₁ q₂ ↦ ?_⟩, fun h ↦ (Subgroup.eq_top_iff' _).mpr fun σ ↦ ?_⟩
  · obtain ⟨g₁, rfl⟩ := QuotientGroup.mk'_surjective M.obj.ρ.ker q₁
    obtain ⟨g₂, rfl⟩ := QuotientGroup.mk'_surjective M.obj.ρ.ker q₂
    exact QuotientGroup.eq.mpr (h ▸ Subgroup.mem_top _)
  · simpa using QuotientGroup.eq.mp (Subsingleton.elim (σ : actionQuotient M) (1 : _))

/-- `M` is split iff `M` is isomorphic in `GaloisLatticeCat k` to `trivial k M.obj`. -/
theorem isSplit_iff_nonempty_iso_trivial (M : GaloisLatticeCat k) :
    IsSplit M ↔ Nonempty (M ≅ trivial k M.obj) := by
  refine ⟨fun h ↦ ⟨ObjectProperty.isoMk (galoisLatticeProperty k)
    (Rep.mkIso (Representation.Equiv.mk (LinearEquiv.refl ℤ M.obj) fun σ ↦ ?_))⟩,
    fun ⟨e⟩ ↦ isSplit_of_iso e.symm inferInstance⟩
  ext x; change M.obj.ρ σ x = x; rw [(isSplit_iff M).mp h σ, one_apply_eq_self]
end TrivialSplitPerm

section MonoidalClosedOps
variable {k : Type u} [Field k]
/-- Binary direct sum (product) of two integral Galois lattices over `k`. -/
noncomputable abbrev prod (M N : GaloisLatticeCat k) : GaloisLatticeCat k :=
  ⟨M.obj.prod N.obj, galoisLatticeProperty_prod M.property N.property⟩

/-- Integral tensor product of two integral Galois lattices over `k`. -/
noncomputable abbrev tensor (M N : GaloisLatticeCat k) : GaloisLatticeCat k :=
  ⟨M.obj.tprod N.obj, galoisLatticeProperty_tprod M.property N.property⟩

/-- Internal homomorphism Galois lattice `Hom_ℤ(M, N)` with conjugation Galois action. -/
noncomputable abbrev linHom (M N : GaloisLatticeCat k) : GaloisLatticeCat k :=
  ⟨M.obj.linHom N.obj, galoisLatticeProperty_linHom M.property N.property⟩

/-- Contragredient contraction isomorphism `M.dual.tensor N ≅ M.linHom N` in `GaloisLatticeCat k`,
sending `φ ⊗ₜ n` to `m ↦ φ m • n`. -/
noncomputable def dualTensorHomIso (M N : GaloisLatticeCat k) :
    M.dual.tensor N ≅ M.linHom N :=
  ObjectProperty.isoMk (galoisLatticeProperty k) (dualTensorLinHomIso.{0, u, u} M.obj N.obj)

/-- Forward evaluation of the contraction isomorphism `dualTensorHomIso` on pure tensors. -/
@[simp, grind =]
theorem dualTensorHomIso_hom_apply (M N : GaloisLatticeCat k)
    (φ : Module.Dual ℤ M.obj) (n : N.obj) (m : M.obj) :
    ((dualTensorHomIso M N).hom.hom (φ ⊗ₜ[ℤ] n)) m = φ m • n :=
  (dualTensorLinHomIso_hom_apply.{0, u, u} M.obj N.obj φ n m).trans
    (@int_smul_eq_zsmul N.obj _ N.obj.hV2 (φ m) n)

/-- Rank of the contragredient dual Galois lattice. -/
theorem finrank_dual (M : GaloisLatticeCat k) :
    Module.finrank ℤ M.dual.obj = Module.finrank ℤ M.obj :=
  (finrank_int_congr _ M.dual.obj.hV2).trans
    ((rep_finrank_dual.{0, u, u} M.obj).trans (finrank_int_congr M.obj.hV2 _))

/-- Rank of a binary direct sum of Galois lattices. -/
theorem finrank_prod (M N : GaloisLatticeCat k) :
    Module.finrank ℤ (M.prod N).obj = Module.finrank ℤ M.obj + Module.finrank ℤ N.obj :=
  (finrank_int_congr _ (M.obj.prod N.obj).hV2).trans <|
    (rep_finrank_prod.{0, u, u} M.obj N.obj).trans <|
      congrArg₂ (· + ·) (finrank_int_congr M.obj.hV2 _) (finrank_int_congr N.obj.hV2 _)

/-- Rank of an integral tensor product of Galois lattices. -/
theorem finrank_tensor (M N : GaloisLatticeCat k) :
    Module.finrank ℤ (M.tensor N).obj = Module.finrank ℤ M.obj * Module.finrank ℤ N.obj :=
  (finrank_int_congr _ (M.obj.tprod N.obj).hV2).trans <|
    (rep_finrank_tprod.{0, u, u} M.obj N.obj).trans <|
      congrArg₂ (· * ·) (finrank_int_congr M.obj.hV2 _) (finrank_int_congr N.obj.hV2 _)

/-- Rank of the internal homomorphism Galois lattice `M.linHom N`. -/
theorem finrank_linHom (M N : GaloisLatticeCat k) :
    Module.finrank ℤ (M.linHom N).obj = Module.finrank ℤ M.obj * Module.finrank ℤ N.obj :=
  (finrank_int_congr _ (M.linHom N).obj.hV2).trans <|
    (rep_finrank_eq_of_iso.{0, u, u}
      ((galoisLatticeProperty k).ι.mapIso (dualTensorHomIso M N))).symm.trans <|
      (finrank_int_congr (M.dual.tensor N).obj.hV2 _).trans
        ((finrank_tensor M.dual N).trans (congrArg (· * _) (finrank_dual M)))
end MonoidalClosedOps

section SubquotientsCat
variable {k : Type u} [Field k]
/-- Any subrepresentation `S` of a Galois lattice `M` as an object of `GaloisLatticeCat k`. -/
noncomputable abbrev subrepresentation (M : GaloisLatticeCat k)
    (S : Subrepresentation M.obj.ρ) : GaloisLatticeCat k :=
  ⟨Rep.ofSubrepresentation S, galoisLatticeProperty_subrepresentation M.property S⟩

/-- Canonical monomorphism `M.subrepresentation S ⟶ M` in `GaloisLatticeCat k`. -/
noncomputable def subrepresentationSubtype (M : GaloisLatticeCat k)
    (S : Subrepresentation M.obj.ρ) : M.subrepresentation S ⟶ M :=
  ObjectProperty.homMk (rep_subrep_subtype.{0, u, u} M.obj S)

/-- The quotient of a Galois lattice `M` by a saturated subrepresentation `S` in
`GaloisLatticeCat k`. -/
noncomputable abbrev quotient (M : GaloisLatticeCat k)
    (S : Subrepresentation M.obj.ρ) [hS : S.IsSaturated] : GaloisLatticeCat k :=
  ⟨Rep.quotientOfSubrepresentation S,
    (galoisLatticeProperty_quotient_iff_isSaturated M.property S).mpr hS⟩

/-- Canonical quotient epimorphism `M ⟶ M.quotient S` in `GaloisLatticeCat k`. -/
noncomputable def quotientMk (M : GaloisLatticeCat k)
    (S : Subrepresentation M.obj.ρ) [S.IsSaturated] : M ⟶ M.quotient S :=
  ObjectProperty.homMk (rep_quotient_mk.{0, u, u} M.obj S)

/-- For a saturated subrepresentation `S` of `M`, `S.toSubmodule` admits a `ℤ`-linear complement in
`M.obj` (so `0 → S → M → M / S → 0` splits over `ℤ`). -/
theorem exists_isCompl_of_isSaturated (M : GaloisLatticeCat k)
    (S : Subrepresentation M.obj.ρ) [S.IsSaturated] :
    ∃ T : Submodule ℤ M.obj, IsCompl S.toSubmodule T :=
  (rep_exists_isCompl_and_finrank_of_isSaturated.{0, u, u} M.obj S).1

/-- Additive `ℤ`-rank formula `rk(M) = rk(S) + rk(M / S)` for any saturated subrepresentation `S`
of `M` (where `(M.subrepresentation S).obj` and `(M.quotient S).obj` have carriers `S.toSubmodule`
and `M.obj ⧸ S.toSubmodule` definitionally). -/
theorem finrank_eq_add_finrank_quotient (M : GaloisLatticeCat k)
    (S : Subrepresentation M.obj.ρ) [S.IsSaturated] :
    Module.finrank ℤ M.obj =
      Module.finrank ℤ S.toSubmodule + Module.finrank ℤ (M.obj ⧸ S.toSubmodule) :=
  (finrank_int_congr _ M.obj.hV2).trans <|
    (rep_exists_isCompl_and_finrank_of_isSaturated.{0, u, u} M.obj S).2.trans <|
      congrArg₂ (· + ·) (finrank_int_congr _ _) (finrank_int_congr _ _)
end SubquotientsCat

section BaseChangeAndWeilCat
variable {k K : Type u} [Field k] [Field K]
/-- Base change of `M` along a continuous homomorphism `φ : Γ_K →* Γ_k`. -/
noncomputable abbrev resOfContinuous
    (φ : Field.absoluteGaloisGroup K →* Field.absoluteGaloisGroup k)
    (hφ : Continuous φ) (M : GaloisLatticeCat k) : GaloisLatticeCat K :=
  ⟨Rep.res φ M.obj, galoisLatticeProperty_res_of_continuous hφ M.property⟩

/-- Functorial base change of Galois lattices along a continuous homomorphism of absolute Galois
groups. -/
noncomputable def resOfContinuousFunctor
    (φ : Field.absoluteGaloisGroup K →* Field.absoluteGaloisGroup k)
    (hφ : Continuous φ) : GaloisLatticeCat k ⥤ GaloisLatticeCat K :=
  ObjectProperty.lift (galoisLatticeProperty K)
    ((galoisLatticeProperty k).ι ⋙ Rep.resFunctor φ)
    fun M ↦ galoisLatticeProperty_res_of_continuous hφ M.property

/-- Base change of a Galois lattice along a field homomorphism `ι : k →+* K`. -/
noncomputable abbrev baseChange (ι : k →+* K) (M : GaloisLatticeCat k) : GaloisLatticeCat K :=
  resOfContinuous (Field.absoluteGaloisGroup.map ι).toMonoidHom
    (Field.absoluteGaloisGroup.map ι).continuous_toFun M

/-- Base change along a continuous Galois homomorphism preserves `ℤ`-rank. -/
theorem finrank_resOfContinuous (φ : Field.absoluteGaloisGroup K →* Field.absoluteGaloisGroup k)
    (hφ : Continuous φ) (M : GaloisLatticeCat k) :
    Module.finrank ℤ (resOfContinuous φ hφ M).obj = Module.finrank ℤ M.obj := rfl

/-- Base change along a field homomorphism preserves `ℤ`-rank. -/
theorem finrank_baseChange (ι : k →+* K) (M : GaloisLatticeCat k) :
    Module.finrank ℤ (baseChange ι M).obj = Module.finrank ℤ M.obj := rfl

/-- Base change commutes with binary direct sums up to canonical isomorphism in
`GaloisLatticeCat K`. -/
noncomputable def resOfContinuousProdIso
    (φ : Field.absoluteGaloisGroup K →* Field.absoluteGaloisGroup k)
    (hφ : Continuous φ) (M N : GaloisLatticeCat k) :
    resOfContinuous φ hφ (M.prod N) ≅ (resOfContinuous φ hφ M).prod (resOfContinuous φ hφ N) :=
  ObjectProperty.isoMk (galoisLatticeProperty K) (rep_res_prod_iso.{0, u, u} φ M.obj N.obj)

/-- Base change commutes with integral tensor products up to canonical isomorphism in
`GaloisLatticeCat K`. -/
noncomputable def resOfContinuousTensorIso
    (φ : Field.absoluteGaloisGroup K →* Field.absoluteGaloisGroup k)
    (hφ : Continuous φ) (M N : GaloisLatticeCat k) :
    resOfContinuous φ hφ (M.tensor N) ≅
      (resOfContinuous φ hφ M).tensor (resOfContinuous φ hφ N) :=
  ObjectProperty.isoMk (galoisLatticeProperty K) (rep_res_tprod_iso.{0, u, u} φ M.obj N.obj)

/-- Base change commutes with contragredient duals up to canonical isomorphism in
`GaloisLatticeCat K`. -/
noncomputable def resOfContinuousDualIso
    (φ : Field.absoluteGaloisGroup K →* Field.absoluteGaloisGroup k)
    (hφ : Continuous φ) (M : GaloisLatticeCat k) :
    resOfContinuous φ hφ M.dual ≅ (resOfContinuous φ hφ M).dual :=
  ObjectProperty.isoMk (galoisLatticeProperty K) (Rep.resDualIso φ M.obj)

/-- Base change preserves splitness of Galois lattices. -/
instance instIsSplitResOfContinuous
    (φ : Field.absoluteGaloisGroup K →* Field.absoluteGaloisGroup k)
    (hφ : Continuous φ) (M : GaloisLatticeCat k) [IsSplit M] :
    IsSplit (resOfContinuous φ hφ M) := ⟨fun τ ↦ IsSplit.ρ_eq_one (φ τ)⟩

/-- Finite Galois trivialization: restricting `M` along `TauCeti.absoluteGaloisGroupExtend k
(separableActionField M) σ₀` yields a split Galois lattice over `separableActionField M`. -/
theorem isSplit_resOfContinuous_separableActionField (M : GaloisLatticeCat k)
    (σ₀ : separableActionField M →ₐ[k] SeparableClosure k) :
    IsSplit (resOfContinuous (TauCeti.absoluteGaloisGroupExtend k (separableActionField M) σ₀)
      (TauCeti.continuous_absoluteGaloisGroupExtend k (separableActionField M) σ₀) M) := by
  rw [isSplit_iff]; intro τ
  set g := TauCeti.absoluteGaloisGroupExtend k (separableActionField M) σ₀ τ
  have hg_fix := (TauCeti.mem_range_absoluteGaloisGroupExtend_iff k (separableActionField M) σ₀).mp
    ⟨τ, rfl⟩
  let ιEmb := (actionField M).val.comp (separableActionField M).val
  let ιCan : separableActionField M →ₐ[k] SeparableClosure k :=
    { toFun a := ⟨ιEmb a, mem_separableClosure_iff.mpr
        ((Algebra.IsSeparable.isSeparable k a).map ιEmb ιEmb.injective)⟩
      map_one' := by ext; simp [ιEmb]
      map_mul' _ _ := by ext; simp [ιEmb]
      map_zero' := by ext; simp [ιEmb]
      map_add' _ _ := by ext; simp [ιEmb]
      commutes' _ := by ext; simp [ιEmb] }
  have hg_fix_can : TauCeti.absoluteGaloisGroupRestrictEquiv k g ∈
      TauCeti.galoisSubgroup k (separableActionField M) ιCan := by
    change TauCeti.absoluteGaloisGroupRestrictEquiv k g ∈
      (TauCeti.galoisSubgroup k (separableActionField M) ιCan).toSubgroup
    rwa [TauCeti.galoisSubgroup_toSubgroup, ← TauCeti.fixingOpenNormalSubgroup_toSubgroup ιCan,
      TauCeti.fixingOpenNormalSubgroup_toSubgroup σ₀, ← TauCeti.galoisSubgroup_toSubgroup]
  rw [TauCeti.mem_galoisSubgroup_iff] at hg_fix_can
  have hrest_one : separableActionFieldRestriction M g = 1 := AlgEquiv.ext fun a ↦ by
    apply Subtype.coe_injective; apply Subtype.coe_injective
    exact (separableActionFieldRestriction_apply M g a).trans
      ((TauCeti.coe_absoluteGaloisGroupRestrictEquiv_apply k g (ιCan a)).symm.trans
        (congrArg Subtype.val (hg_fix_can a)))
  refine LinearMap.ext fun x ↦ ?_
  change M.obj.ρ g x = x
  rw [← separableActionFieldRepresentation_restrict_apply M g x, hrest_one, map_one,
    one_apply_eq_self]

/-- Coinduced Weil restriction of an integral `U`-lattice `N` along `U ≤ Γ_k`. -/
noncomputable abbrev weilRestrictionCoind (U : OpenSubgroup (Field.absoluteGaloisGroup k))
    (N : Rep.{u} ℤ U.toSubgroup) [Module.Free ℤ N] [Module.Finite ℤ N]
    (hopen : ∀ y : N, IsOpen {u : U.toSubgroup | N.ρ u y = y}) : GaloisLatticeCat k :=
  ⟨Rep.coind U.toSubgroup.subtype N, galoisLatticeProperty_coind U N hopen⟩

/-- Induced Weil restriction of an integral `U`-lattice `N` along `U ≤ Γ_k`. -/
noncomputable abbrev weilRestrictionInd (U : OpenSubgroup (Field.absoluteGaloisGroup k))
    (N : Rep.{u} ℤ U.toSubgroup) [Module.Free ℤ N] [Module.Finite ℤ N]
    (hopen : ∀ y : N, IsOpen {u : U.toSubgroup | N.ρ u y = y}) : GaloisLatticeCat k :=
  ⟨Rep.ind U.toSubgroup.subtype N, galoisLatticeProperty_ind U N hopen⟩

/-- Canonical finite-index comparison isomorphism
`weilRestrictionInd U N hopen ≅ weilRestrictionCoind U N hopen` in `GaloisLatticeCat k`. -/
noncomputable def weilRestrictionIndCoindIso (U : OpenSubgroup (Field.absoluteGaloisGroup k))
    (N : Rep.{u} ℤ U.toSubgroup) [Module.Free ℤ N] [Module.Finite ℤ N]
    (hopen : ∀ y : N, IsOpen {u : U.toSubgroup | N.ρ u y = y}) :
    weilRestrictionInd U N hopen ≅ weilRestrictionCoind U N hopen := by
  classical exact ObjectProperty.isoMk (galoisLatticeProperty k) (Rep.indCoindIso.{u, 0, u} N)

/-- Rank formula for coinduced Weil restriction: `rk(Coind_U^{Γ_k}(N)) = [Γ_k : U] * rk(N)`. -/
theorem finrank_weilRestrictionCoind (U : OpenSubgroup (Field.absoluteGaloisGroup k))
    (N : Rep.{u} ℤ U.toSubgroup) [Module.Free ℤ N] [Module.Finite ℤ N]
    (hopen : ∀ y : N, IsOpen {u : U.toSubgroup | N.ρ u y = y}) :
    Module.finrank ℤ (weilRestrictionCoind U N hopen).obj =
      U.toSubgroup.index * Module.finrank ℤ N :=
  (finrank_int_congr _ (Rep.coind U.toSubgroup.subtype N).hV2).trans <|
    (rep_coind_free_finite_and_finrank.{0, u, u} U.toSubgroup N).2.trans <|
      congrArg (U.toSubgroup.index * ·) (finrank_int_congr N.hV2 _)

/-- Rank formula for induced Weil restriction: `rk(Ind_U^{Γ_k}(N)) = [Γ_k : U] * rk(N)`. -/
theorem finrank_weilRestrictionInd (U : OpenSubgroup (Field.absoluteGaloisGroup k))
    (N : Rep.{u} ℤ U.toSubgroup) [Module.Free ℤ N] [Module.Finite ℤ N]
    (hopen : ∀ y : N, IsOpen {u : U.toSubgroup | N.ρ u y = y}) :
    Module.finrank ℤ (weilRestrictionInd U N hopen).obj =
      U.toSubgroup.index * Module.finrank ℤ N :=
  (finrank_int_congr _ (weilRestrictionInd U N hopen).obj.hV2).trans <|
    (rep_finrank_eq_of_iso.{0, u, u}
      ((galoisLatticeProperty k).ι.mapIso (weilRestrictionIndCoindIso U N hopen))).trans <|
      (finrank_int_congr (weilRestrictionCoind U N hopen).obj.hV2 _).trans
        (finrank_weilRestrictionCoind U N hopen)

/-- Open subgroup of `Field.absoluteGaloisGroup k` cut out by a finite separable extension `L / k`
with chosen `k`-embedding `σ₀ : L →ₐ[k] SeparableClosure k`. -/
noncomputable def extensionOpenSubgroup (L : Type u) [Field L] [Algebra k L]
    [FiniteDimensional k L] (σ₀ : L →ₐ[k] SeparableClosure k) :
    OpenSubgroup (Field.absoluteGaloisGroup k) :=
  ⟨(TauCeti.absoluteGaloisGroupExtend k L σ₀).range,
    TauCeti.isOpen_range_absoluteGaloisGroupExtend k L σ₀⟩

/-- Unfolded definition of `GaloisLatticeCat.extensionOpenSubgroup`. -/
theorem extensionOpenSubgroup_def (L : Type u) [Field L] [Algebra k L]
    [FiniteDimensional k L] (σ₀ : L →ₐ[k] SeparableClosure k) :
    (extensionOpenSubgroup L σ₀).toSubgroup =
      (TauCeti.absoluteGaloisGroupExtend k L σ₀).range := (rfl)

/-- The index of `extensionOpenSubgroup L σ₀` equals the field degree `Module.finrank k L`. -/
@[simp, grind =]
theorem index_extensionOpenSubgroup (L : Type u) [Field L] [Algebra k L]
    [FiniteDimensional k L] (σ₀ : L →ₐ[k] SeparableClosure k) :
    (extensionOpenSubgroup L σ₀).toSubgroup.index = Module.finrank k L :=
  TauCeti.index_range_absoluteGaloisGroupExtend k L σ₀

/-- Point stabilizers remain open when pulling `N : GaloisLatticeCat L` back to
`extensionOpenSubgroup L σ₀`. -/
theorem isOpen_res_extensionOpenSubgroup (L : Type u) [Field L] [Algebra k L]
    [FiniteDimensional k L] (σ₀ : L →ₐ[k] SeparableClosure k) (N : GaloisLatticeCat L)
    (y : Rep.res (TauCeti.absoluteGaloisGroupExtendEquiv k L σ₀
      (extensionOpenSubgroup_def L σ₀).symm).symm.toMonoidHom N.obj) :
    IsOpen {u : (extensionOpenSubgroup L σ₀).toSubgroup |
      (Rep.res (TauCeti.absoluteGaloisGroupExtendEquiv k L σ₀
        (extensionOpenSubgroup_def L σ₀).symm).symm.toMonoidHom N.obj).ρ u y = y} :=
  (isOpen_setOf_ρ_eq L N y).preimage
    (TauCeti.absoluteGaloisGroupExtendEquiv k L σ₀
      (extensionOpenSubgroup_def L σ₀).symm).symm.continuous_toFun

/-- Weil restriction of `N : GaloisLatticeCat L` along a finite separable extension `L / k`
(equipped with `σ₀ : L →ₐ[k] SeparableClosure k`). -/
noncomputable abbrev weilRestrictionExtension (L : Type u) [Field L] [Algebra k L]
    [FiniteDimensional k L] (σ₀ : L →ₐ[k] SeparableClosure k) (N : GaloisLatticeCat L) :
    GaloisLatticeCat k :=
  let φ := (TauCeti.absoluteGaloisGroupExtendEquiv k L σ₀
    (extensionOpenSubgroup_def L σ₀).symm).symm.toMonoidHom
  let _ : Module.Free ℤ (Rep.res φ N.obj) := instModuleFree L N
  let _ : Module.Finite ℤ (Rep.res φ N.obj) := instModuleFinite L N
  weilRestrictionInd (extensionOpenSubgroup L σ₀) (Rep.res φ N.obj)
    (isOpen_res_extensionOpenSubgroup L σ₀ N)

/-- Rank formula `rk_ℤ(Res_{L/k}(N)) = [L : k] * rk_ℤ(N)` for Weil restriction along `L / k`. -/
theorem finrank_weilRestrictionExtension (L : Type u) [Field L] [Algebra k L]
    [FiniteDimensional k L] (σ₀ : L →ₐ[k] SeparableClosure k) (N : GaloisLatticeCat L) :
    Module.finrank ℤ (weilRestrictionExtension L σ₀ N).obj =
      Module.finrank k L * Module.finrank ℤ N.obj := by
  let φ := (TauCeti.absoluteGaloisGroupExtendEquiv k L σ₀
    (extensionOpenSubgroup_def L σ₀).symm).symm.toMonoidHom
  let _ : Module.Free ℤ (Rep.res φ N.obj) := instModuleFree L N
  let _ : Module.Finite ℤ (Rep.res φ N.obj) := instModuleFinite L N
  exact (finrank_weilRestrictionInd (extensionOpenSubgroup L σ₀)
    (Rep.res φ N.obj) (isOpen_res_extensionOpenSubgroup L σ₀ N)).trans
    (congrArg (· * Module.finrank ℤ N.obj) (index_extensionOpenSubgroup L σ₀))
end BaseChangeAndWeilCat

section QuadraticWitness
open Polynomial IntermediateField
private theorem X_sq_add_one_degree_ne_zero : ((X ^ 2 + C 1 : ℚ[X])).degree ≠ 0 := by
  rw [degree_X_pow_add_C (by decide : 0 < 2)]; decide

/-- Chosen root of `X ^ 2 + 1` in `SeparableClosure ℚ`. -/
noncomputable def imagRatSep : SeparableClosure ℚ :=
  have : IsAlgClosed (SeparableClosure ℚ) := inferInstance
  (IsAlgClosed.exists_aeval_eq_zero (SeparableClosure ℚ) (X ^ 2 + C 1 : ℚ[X])
    X_sq_add_one_degree_ne_zero).choose

private theorem imagRatSep_sq : imagRatSep ^ 2 = -1 := by
  have : IsAlgClosed (SeparableClosure ℚ) := inferInstance
  have h : aeval imagRatSep (X ^ 2 + C 1 : ℚ[X]) = 0 :=
    (IsAlgClosed.exists_aeval_eq_zero (SeparableClosure ℚ) (X ^ 2 + C 1 : ℚ[X])
      X_sq_add_one_degree_ne_zero).choose_spec
  simp only [map_add, map_pow, aeval_X, map_one] at h; exact eq_neg_of_add_eq_zero_left h

/-- Chosen root `i` of `X ^ 2 + 1` in `AlgebraicClosure ℚ`. -/
noncomputable def imagRat : AlgebraicClosure ℚ :=
  algebraMap (SeparableClosure ℚ) (AlgebraicClosure ℚ) imagRatSep

/-- Unfolded definition of `GaloisLatticeCat.imagRat`. -/
theorem imagRat_def :
    imagRat = algebraMap (SeparableClosure ℚ) (AlgebraicClosure ℚ) imagRatSep := (rfl)

/-- The chosen root `imagRat` in `AlgebraicClosure ℚ` satisfies `imagRat ^ 2 = -1`. -/
@[simp, grind =]
theorem imagRat_sq : imagRat ^ 2 = -1 := by
  rw [imagRat, ← map_pow, imagRatSep_sq, map_neg, map_one]

private theorem neg_imagRat_ne : -imagRat ≠ imagRat := fun h ↦ by
  have h0 : imagRat = 0 := CharZero.eq_neg_self_iff.mp h.symm
  have hsq := imagRat_sq; rw [h0, zero_pow (by decide : 2 ≠ 0)] at hsq; norm_num at hsq

private theorem imagRat_apply_eq_or_eq_neg (σ : Field.absoluteGaloisGroup ℚ) :
    AlgEquiv.toAlgHom σ imagRat = imagRat ∨ AlgEquiv.toAlgHom σ imagRat = -imagRat :=
  sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [← map_pow, imagRat_sq, map_neg, map_one])

private theorem exists_aut_imagRat_eq_neg :
    ∃ σ : Field.absoluteGaloisGroup ℚ, AlgEquiv.toAlgHom σ imagRat = -imagRat := by
  by_contra h; push Not at h
  have hp := (TauCeti.mem_perfectClosure_iff_fixed (F := ℚ) (E := AlgebraicClosure ℚ)).mpr
    fun σ ↦ (imagRat_apply_eq_or_eq_neg σ).resolve_right (h σ)
  rw [perfectClosure.eq_bot_of_isSeparable ℚ (AlgebraicClosure ℚ), IntermediateField.mem_bot] at hp
  rcases hp with ⟨q, hq⟩
  have hsq : algebraMap ℚ (AlgebraicClosure ℚ) (q ^ 2 + 1) = 0 := by
    rw [map_add, map_pow, map_one, hq, imagRat_sq, neg_add_cancel]
  have hq0 := (RingHom.injective (algebraMap ℚ (AlgebraicClosure ℚ))) (hsq.trans (map_zero _).symm)
  nlinarith [sq_nonneg q]

private noncomputable def quadImagSign (σ : Field.absoluteGaloisGroup ℚ) : ℤˣ := by
  classical exact if AlgEquiv.toAlgHom σ imagRat = imagRat then 1 else -1

private theorem quadImagSign_of_eq {σ : Field.absoluteGaloisGroup ℚ}
    (h : AlgEquiv.toAlgHom σ imagRat = imagRat) : quadImagSign σ = 1 := by
  dsimp only [quadImagSign]; simp [h]

private theorem quadImagSign_of_eq_neg {σ : Field.absoluteGaloisGroup ℚ}
    (h : AlgEquiv.toAlgHom σ imagRat = -imagRat) : quadImagSign σ = -1 := by
  dsimp only [quadImagSign]; simp [h, neg_imagRat_ne]

/-- Continuous quadratic character `χ : Γ_ℚ → ℤˣ` sending `σ` to `1` if `σ(i) = i` and `-1` if
`σ(i) = -i`. -/
noncomputable def quadImagCharacter : Field.absoluteGaloisGroup ℚ →* ℤˣ where
  toFun := quadImagSign
  map_one' := quadImagSign_of_eq rfl
  map_mul' σ τ := by
    have hmul : AlgEquiv.toAlgHom (σ * τ) imagRat =
        AlgEquiv.toAlgHom σ (AlgEquiv.toAlgHom τ imagRat) := rfl
    rcases imagRat_apply_eq_or_eq_neg τ with hτ | hτ <;>
      rcases imagRat_apply_eq_or_eq_neg σ with hσ | hσ
    · rw [quadImagSign_of_eq (by rw [hmul, hτ, hσ]), quadImagSign_of_eq hσ,
        quadImagSign_of_eq hτ, mul_one]
    · rw [quadImagSign_of_eq_neg (by rw [hmul, hτ, hσ]), quadImagSign_of_eq_neg hσ,
        quadImagSign_of_eq hτ, mul_one]
    · rw [quadImagSign_of_eq_neg (by rw [hmul, hτ, map_neg, hσ]), quadImagSign_of_eq hσ,
        quadImagSign_of_eq_neg hτ, one_mul]
    · rw [quadImagSign_of_eq (by rw [hmul, hτ, map_neg, hσ, neg_neg]), quadImagSign_of_eq_neg hσ,
        quadImagSign_of_eq_neg hτ]; decide

/-- Evaluation of `quadImagCharacter` when `σ(i) = i`. -/
theorem quadImagCharacter_apply_of_eq {σ : Field.absoluteGaloisGroup ℚ}
    (h : AlgEquiv.toAlgHom σ imagRat = imagRat) : quadImagCharacter σ = 1 := quadImagSign_of_eq h

/-- Evaluation of `quadImagCharacter` when `σ(i) = -i`. -/
theorem quadImagCharacter_apply_of_eq_neg {σ : Field.absoluteGaloisGroup ℚ}
    (h : AlgEquiv.toAlgHom σ imagRat = -imagRat) : quadImagCharacter σ = -1 :=
  quadImagSign_of_eq_neg h

private theorem isOpen_ker_quadImagCharacter :
    IsOpen (quadImagCharacter.ker : Set (Field.absoluteGaloisGroup ℚ)) := by
  have : FiniteDimensional ℚ (ℚ⟮imagRatSep⟯ : IntermediateField ℚ (SeparableClosure ℚ)) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral imagRatSep)
  have hset : (quadImagCharacter.ker : Set (Field.absoluteGaloisGroup ℚ)) =
      TauCeti.absoluteGaloisGroupRestrictEquiv ℚ ⁻¹'
        ((ℚ⟮imagRatSep⟯ : IntermediateField ℚ (SeparableClosure ℚ)).fixingSubgroup :
          Set (TauCeti.AbsoluteGaloisGroup ℚ)) := by
    ext σ
    rw [SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_preimage, SetLike.mem_coe,
      IntermediateField.fixingSubgroup_adjoin_simple, MulAction.mem_stabilizer_iff,
      AlgEquiv.smul_def, ← Subtype.coe_inj,
      TauCeti.coe_absoluteGaloisGroupRestrictEquiv_apply ℚ σ imagRatSep]
    change quadImagCharacter σ = 1 ↔ AlgEquiv.toAlgHom σ imagRat = imagRat
    rcases imagRat_apply_eq_or_eq_neg σ with hσ | hσ
    · simp [quadImagCharacter_apply_of_eq hσ, hσ]
    · rw [quadImagCharacter_apply_of_eq_neg hσ, hσ]
      exact ⟨fun h ↦ absurd (congrArg Units.val h) (by decide),
        fun h ↦ False.elim (neg_imagRat_ne h)⟩
  rw [hset]
  exact (IntermediateField.fixingSubgroup_isOpen _).preimage
    (TauCeti.absoluteGaloisGroupRestrictEquiv ℚ).continuous

/-- The rank-`1` quadratic Galois lattice over `ℚ` attached to `X ^ 2 + 1`, corresponding to the
norm-one circle torus `R^{(1)}_{ℚ(i)/ℚ}(𝔾_m)`. -/
noncomputable def quadImagLattice : GaloisLatticeCat ℚ :=
  ⟨Rep.of (Representation.ofLinearCharacter quadImagCharacter),
    galoisLatticeProperty_of_isOpen_le_ker inferInstance inferInstance
      isOpen_ker_quadImagCharacter fun σ hσ ↦ by
        have h1 : quadImagCharacter σ = 1 := MonoidHom.mem_ker.mp hσ
        exact MonoidHom.mem_ker.mpr (LinearMap.ext fun _ ↦ by simp [h1])⟩

/-- Unfolded definition of `quadImagLattice`. -/
theorem quadImagLattice_def :
    quadImagLattice.obj = Rep.of (Representation.ofLinearCharacter quadImagCharacter) := (rfl)

/-- The quadratic Galois lattice `quadImagLattice` has `ℤ`-rank `1`. -/
@[simp, grind =]
theorem finrank_quadImagLattice : Module.finrank ℤ quadImagLattice.obj = 1 :=
  Module.finrank_self ℤ

/-- The underlying `ℤ`-module of `quadImagLattice` is nontrivial. -/
instance instNontrivialQuadImagLattice : Nontrivial quadImagLattice.obj := by
  change Nontrivial ℤ; infer_instance

/-- The rank-`1` quadratic Galois lattice `quadImagLattice` is not split over `ℚ`. -/
theorem not_isSplit_quadImagLattice : ¬ IsSplit quadImagLattice := fun hsplit ↦ by
  obtain ⟨σ, hσ⟩ := exists_aut_imagRat_eq_neg
  have hact := ρ_apply_of_isSplit quadImagLattice σ (1 : ℤ)
  change Representation.ofLinearCharacter quadImagCharacter σ (1 : ℤ) = 1 at hact
  rw [Representation.ofLinearCharacter_apply, quadImagCharacter_apply_of_eq_neg hσ] at hact
  norm_num at hact

private theorem exists_ringHom_map_comm {F E : Type*} [Field F] [Field E] (f : F →+* E) :
    ∃ g : AlgebraicClosure F →+* AlgebraicClosure E,
      ∀ (σ : Field.absoluteGaloisGroup E) (x : AlgebraicClosure F),
        g (AlgEquiv.toAlgHom (Field.absoluteGaloisGroup.map f σ) x) =
          AlgEquiv.toAlgHom σ (g x) := by
  let _ : Algebra F E := f.toAlgebra
  let g : AlgebraicClosure F →ₐ[F] AlgebraicClosure E := IsAlgClosed.lift
  let _ : Algebra (AlgebraicClosure F) (AlgebraicClosure E) := g.toAlgebra
  exact ⟨g.toRingHom, fun σ x ↦
    ((σ : Gal(AlgebraicClosure E / E)).restrictScalarsHom F).restrictNormal_commutes
      (AlgebraicClosure F) x⟩

/-- Base change of `quadImagLattice` along `ℚ → ℚ⟮imagRat⟯` yields a split Galois lattice over
`ℚ⟮imagRat⟯`. -/
theorem isSplit_baseChange_quadImagLattice :
    IsSplit (baseChange (algebraMap ℚ (ℚ⟮imagRat⟯ : IntermediateField ℚ (AlgebraicClosure ℚ)))
      quadImagLattice) := by
  rw [isSplit_iff]; intro τ
  obtain ⟨g, hg⟩ := exists_ringHom_map_comm
    (algebraMap ℚ (ℚ⟮imagRat⟯ : IntermediateField ℚ (AlgebraicClosure ℚ)))
  let iL : (ℚ⟮imagRat⟯ : IntermediateField ℚ (AlgebraicClosure ℚ)) :=
    ⟨imagRat, IntermediateField.mem_adjoin_simple_self ℚ imagRat⟩
  have hiL_sq : (algebraMap ℚ⟮imagRat⟯ (AlgebraicClosure ℚ⟮imagRat⟯) iL) ^ 2 = -1 := by
    rw [← map_pow, (Subtype.ext (by simp [iL]) : iL ^ 2 = -1), map_neg, map_one]
  have hg_sq : (g imagRat) ^ 2 = (algebraMap ℚ⟮imagRat⟯ (AlgebraicClosure ℚ⟮imagRat⟯) iL) ^ 2 := by
    rw [← map_pow, imagRat_sq, map_neg, map_one, hiL_sq]
  let τ' : Gal(AlgebraicClosure ℚ⟮imagRat⟯ / ℚ⟮imagRat⟯) := τ
  have hτ_fix : τ' (g imagRat) = g imagRat := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hg_sq with hpos | hneg
    · rw [hpos, AlgEquiv.commutes]
    · rw [hneg, map_neg, AlgEquiv.commutes]
  have himag_fix : AlgEquiv.toAlgHom
      (Field.absoluteGaloisGroup.map
        (algebraMap ℚ (ℚ⟮imagRat⟯ : IntermediateField ℚ (AlgebraicClosure ℚ))) τ)
      imagRat = imagRat := g.injective ((hg τ imagRat).trans hτ_fix)
  refine LinearMap.ext fun (n : ℤ) ↦ ?_
  change Representation.ofLinearCharacter quadImagCharacter
    (Field.absoluteGaloisGroup.map
      (algebraMap ℚ (ℚ⟮imagRat⟯ : IntermediateField ℚ (AlgebraicClosure ℚ))) τ) n = n
  rw [Representation.ofLinearCharacter_apply, quadImagCharacter_apply_of_eq himag_fix,
    Units.val_one, one_mul]

/-- Positive and negative `[Nontrivial]` separation witnesses for `GaloisLatticeCat.IsSplit` over
`ℚ`: `trivial ℚ ℤ` is split while `quadImagLattice` is non-split of rank `1`. -/
theorem exists_nontrivial_isSplit_and_not_isSplit_rat :
    (∃ M : GaloisLatticeCat ℚ, Nontrivial M.obj ∧ IsSplit M) ∧
      (∃ M : GaloisLatticeCat ℚ, Nontrivial M.obj ∧ ¬ IsSplit M) :=
  ⟨⟨trivial ℚ ℤ, by change Nontrivial ℤ; infer_instance, inferInstance⟩,
    ⟨quadImagLattice, inferInstance, not_isSplit_quadImagLattice⟩⟩
end QuadraticWitness

end GaloisLatticeCat
end TauCeti
