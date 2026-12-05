/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ArithmeticInterpretability.BaumslagSolitar
public import PaperLib.NumberTheory.ArithmeticInterpretability.GroupInterp

import PaperLib.NumberTheory.ArithmeticInterpretability.VirtuallyNilpotentInt
import PaperLib.NumberTheory.ArithmeticInterpretability.ModuleActionInt
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Polynomial.Basic

/-!
# First-Order Interpretation of `ℤ` in Finitely Generated Metabelian Groups

This module proves Noskov's interpretability theorem for finitely generated metabelian groups
(`Group.interpretable_int_of_fg_metabelian`): every finitely generated group `G` whose commutator
subgroup `commutator G` is abelian (`IsMulCommutative (commutator G)`) and which is not virtually
abelian interprets the ring of integers `(Language.ring, ℤ)` with parameters in
`(Language.group, G)`.

## Proof structure

Let `Q := Abelianization G`, `Λ := MonoidAlgebra ℤ Q`, and view `commutator G` additively as a
`Λ`-module `CommMod G` via conjugation by `G`.
1. **Noetherianity and Finite Generation**: `Λ` is a surjective image of
   `MvPolynomial (Fin r ⊕ Fin r) ℤ`, hence Noetherian; `CommMod G` is generated over `Λ` by the
   finitely many basic commutators `⁅g i, g j⁆`.
2. **Parameter-Free Definability of `commutator G`**: Every element of `commutator G` is a product
   of `r * r + r` commutators in `G` (splitting each `Λ`-coefficient into its augmentation part and
   its augmentation-ideal part), yielding a parameter-free formula defining `commutator G`.
3. **Minimal Prime Dichotomy** on `I := Module.annihilator Λ (CommMod G)`:
   - *Case 1*: If for every `P ∈ I.minimalPrimes` the image of `Q` in `(Λ ⧸ P)ˣ` is finite, then
     the intersection of the kernels pulls back to a finite-index nilpotent subgroup of `G`,
     reducing directly to `VirtuallyNilpotentInt.interpretable_int_of_fg_virtuallyNilpotent`.
   - *Case 2*: Otherwise some `P ∈ I.minimalPrimes` yields an infinite finitely generated unit
     subgroup `T ≤ (Λ ⧸ P)ˣ`. By `minimalPrimes_annihilator_subset_associatedPrimes`, `P` is an
     associated prime of `CommMod G`; killing the finitely generated `(Λ ⧸ P)`-torsion of the
     `P`-annihilated submodule `A_P` by a nonzero `d₀ ∈ Λ ⧸ P` yields a definable nonzero finitely
     generated torsion-free `(Λ ⧸ P)`-module section `e : M_sub ↪ G`, reducing directly to
     `Group.interpretable_int_of_definable_module_action`.
-/

public section

open FirstOrder FirstOrder.Language
open scoped commutatorElement

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing TauCeti.Group.structureOfGroup

namespace Group

/-! ### Section 1: Additive `ℤ[G^ab]`-Module Structure on `commutator G` -/

section CommModSetup

private structure CommMod (G : Type*) [Group G] where
  val : commutator G

private lemma CommMod.ext {G : Type*} [Group G] {a b : CommMod G} (h : a.val = b.val) : a = b := by
  cases a; cases b; congr

private lemma CommMod.ext_val {G : Type*} [Group G] {a b : CommMod G}
    (h : (a.val : G) = (b.val : G)) : a = b :=
  CommMod.ext (Subtype.ext h)

variable {G : Type*} [Group G] [hcomm : IsMulCommutative (commutator G)]

private instance instAddCommGroupCommMod : AddCommGroup (CommMod G) where
  add a b := ⟨a.val * b.val⟩
  add_assoc a b c := CommMod.ext (mul_assoc a.val b.val c.val)
  zero := ⟨1⟩
  zero_add a := CommMod.ext (one_mul a.val)
  add_zero a := CommMod.ext (mul_one a.val)
  nsmul n a := ⟨a.val ^ n⟩
  nsmul_zero a := CommMod.ext (pow_zero a.val)
  nsmul_succ n a := CommMod.ext (pow_succ a.val n)
  neg a := ⟨a.val⁻¹⟩
  zsmul z a := ⟨a.val ^ z⟩
  zsmul_zero' a := CommMod.ext (zpow_zero a.val)
  zsmul_succ' n a := CommMod.ext (by
    change a.val ^ ((n.succ : ℕ) : ℤ) = a.val ^ (n : ℤ) * a.val
    rw [Nat.cast_succ, zpow_add_one])
  zsmul_neg' n a := CommMod.ext (by
    change a.val ^ Int.negSucc n = (a.val ^ ((n.succ : ℕ) : ℤ))⁻¹
    rw [zpow_negSucc, zpow_natCast])
  neg_add_cancel a := CommMod.ext (inv_mul_cancel a.val)
  add_comm a b := CommMod.ext (hcomm.is_comm.comm a.val b.val)

private lemma CommMod.zero_val : ((0 : CommMod G).val : G) = 1 := rfl

private lemma CommMod.add_val (a b : CommMod G) :
    ((a + b).val : G) = (a.val : G) * (b.val : G) := rfl

private lemma CommMod.neg_val (a : CommMod G) : ((-a).val : G) = (a.val : G)⁻¹ := rfl

private lemma CommMod.nsmul_val (n : ℕ) (a : CommMod G) :
    ((n • a).val : G) = (a.val : G) ^ n :=
  Subgroup.coe_pow (commutator G) a.val n

private lemma CommMod.zsmul_val (n : ℤ) (a : CommMod G) :
    ((n • a).val : G) = (a.val : G) ^ n :=
  Subgroup.coe_zpow (commutator G) a.val n

private lemma CommMod.sum_val_eq_list_prod {ι : Type*} (s : Finset ι) (f : ι → CommMod G) :
    ((∑ i ∈ s, f i).val : G) = (s.toList.map (fun i ↦ ((f i).val : G))).prod := by
  classical
  let _ : CommGroup (commutator G) :=
    { (inferInstance : Group (commutator G)) with
      mul_comm := fun a b ↦ hcomm.is_comm.comm a b }
  have hsub : (∑ i ∈ s, f i).val = ∏ i ∈ s, (f i).val := by
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, ← ih]; rfl
  have hlist : (∏ i ∈ s, (f i).val) = (s.toList.map (fun i ↦ (f i).val)).prod := by
    rw [Finset.prod_eq_multiset_prod, ← Finset.coe_toList s, Multiset.map_coe, Multiset.prod_coe]
  rw [hsub, hlist]
  change (commutator G).subtype ((s.toList.map (fun i ↦ (f i).val)).prod) = _
  rw [map_list_prod, List.map_map]
  rfl

private def conjLinear (g : G) : CommMod G →ₗ[ℤ] CommMod G where
  toFun a := ⟨⟨g * (a.val : G) * g⁻¹,
    (Subgroup.commutator_normal (G := G) ⊤ ⊤).conj_mem (a.val : G) a.val.2 g⟩⟩
  map_add' a b := CommMod.ext_val (by simp only [CommMod.add_val]; group)
  map_smul' n a := by
    change (⟨⟨g * ((n • a).val : G) * g⁻¹, _⟩⟩ : CommMod G) =
      n • ⟨⟨g * (a.val : G) * g⁻¹, _⟩⟩
    apply CommMod.ext_val
    simp only [CommMod.zsmul_val, conj_zpow]

private def conjUnitsHom : G →* (Module.End ℤ (CommMod G))ˣ where
  toFun g :=
    { val := conjLinear g
      inv := conjLinear g⁻¹
      val_inv := by
        ext a; apply CommMod.ext_val
        change g * (g⁻¹ * (a.val : G) * g⁻¹⁻¹) * g⁻¹ = (a.val : G); group
      inv_val := by
        ext a; apply CommMod.ext_val
        change g⁻¹ * (g * (a.val : G) * g⁻¹) * g⁻¹⁻¹ = (a.val : G); group }
  map_one' := Units.ext (by
    ext a; apply CommMod.ext_val
    change 1 * (a.val : G) * 1⁻¹ = (a.val : G); group)
  map_mul' g h := Units.ext (by
    ext a; apply CommMod.ext_val
    change g * h * (a.val : G) * (g * h)⁻¹ = g * (h * (a.val : G) * h⁻¹) * g⁻¹; group)

private lemma commutator_le_ker_conjUnitsHom :
    commutator G ≤ (conjUnitsHom (G := G)).ker := by
  intro c hc
  rw [MonoidHom.mem_ker]
  apply Units.ext
  ext a
  apply CommMod.ext_val
  have hc_comm : c * (a.val : G) = (a.val : G) * c :=
    congrArg Subtype.val (hcomm.is_comm.comm ⟨c, hc⟩ a.val)
  change c * (a.val : G) * c⁻¹ = (a.val : G)
  rw [hc_comm, mul_inv_cancel_right]

private noncomputable def conjQHom :
    Group.Abelianization G →* (Module.End ℤ (CommMod G))ˣ :=
  QuotientGroup.lift (commutator G) conjUnitsHom commutator_le_ker_conjUnitsHom

private noncomputable def actRingHom :
    MonoidAlgebra ℤ (Group.Abelianization G) →+* Module.End ℤ (CommMod G) :=
  (MonoidAlgebra.lift ℤ (Module.End ℤ (CommMod G)) (Group.Abelianization G)
    ((Units.coeHom _).comp conjQHom)).toRingHom

private noncomputable instance instModuleCommMod :
    Module (MonoidAlgebra ℤ (Group.Abelianization G)) (CommMod G) :=
  Module.compHom (CommMod G) actRingHom

private lemma single_smul_commMod (g : G) (n : ℤ) (a : CommMod G) :
    ((MonoidAlgebra.single (Group.Abelianization.of g) n • a).val : G) =
      (g * (a.val : G) * g⁻¹) ^ n := by
  change ((actRingHom (MonoidAlgebra.single (Group.Abelianization.of g) n) a).val : G) = _
  simp only [actRingHom, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MonoidAlgebra.lift_single,
    LinearMap.smul_apply, CommMod.zsmul_val]
  rfl

private lemma monoidAlgebra_sum_single {R M : Type*} [CommRing R]
    (f : MonoidAlgebra R M) :
    ∑ x ∈ f.coeff.support, MonoidAlgebra.single x (f.coeff x) = f := by
  apply MonoidAlgebra.coeff_injective
  rw [MonoidAlgebra.coeff_sum]
  simpa only [MonoidAlgebra.coeff_single, Finsupp.sum] using Finsupp.sum_single f.coeff

private lemma single_one_smul_commMod (g : G) (a : CommMod G) :
    ((MonoidAlgebra.single (Group.Abelianization.of g) (1 : ℤ) • a).val : G) =
      g * (a.val : G) * g⁻¹ := by
  rw [single_smul_commMod, zpow_one]

private lemma commutator_eq_single_sub_one_smul (g : G) (a : CommMod G) :
    (⟨⟨⁅g, (a.val : G)⁆, Subgroup.commutator_mem_commutator trivial trivial⟩⟩ : CommMod G) =
      (MonoidAlgebra.single (Group.Abelianization.of g) (1 : ℤ) - 1) • a := by
  apply CommMod.ext_val
  rw [sub_smul, one_smul, sub_eq_add_neg, CommMod.add_val, CommMod.neg_val,
    single_one_smul_commMod]
  exact commutatorElement_def g (a.val : G)

private lemma commutator_right_eq_neg_single_sub_one_smul (a : CommMod G) (g : G) :
    (⟨⟨⁅(a.val : G), g⁆, Subgroup.commutator_mem_commutator trivial trivial⟩⟩ : CommMod G) =
      -(MonoidAlgebra.single (Group.Abelianization.of g) (1 : ℤ) - 1) • a := by
  apply CommMod.ext_val
  rw [neg_smul, CommMod.neg_val, ← commutator_eq_single_sub_one_smul]
  simp only [commutatorElement_def]
  group

/-! ### Section 2: Noetherianity of `ℤ[G^ab]`, Finite Generation, and Commutator Width -/

private noncomputable def groupRingEval {r : ℕ} (g : Fin r → G) :
    MvPolynomial (Fin r ⊕ Fin r) ℤ →+* MonoidAlgebra ℤ (Group.Abelianization G) :=
  MvPolynomial.eval₂Hom (Int.castRingHom _)
    (Sum.elim (fun i ↦ MonoidAlgebra.single (Group.Abelianization.of (g i)) 1)
      (fun i ↦ MonoidAlgebra.single (Group.Abelianization.of (g i))⁻¹ 1))

omit hcomm in
private lemma groupRingEval_surjective {r : ℕ} {g : Fin r → G}
    (hgen : Subgroup.closure (Set.range g) = ⊤) :
    Function.Surjective (groupRingEval g) := by
  classical
  let ev := groupRingEval g
  have hQ_sub : ∀ x : Group.Abelianization G, MonoidAlgebra.single x (1 : ℤ) ∈ ev.range := by
    let K : Subgroup (Group.Abelianization G) :=
      { carrier := {x | MonoidAlgebra.single x (1 : ℤ) ∈ ev.range ∧
          MonoidAlgebra.single x⁻¹ (1 : ℤ) ∈ ev.range}
        one_mem' := ⟨⟨1, by rw [map_one]; exact MonoidAlgebra.one_def.symm⟩,
          ⟨1, by rw [inv_one, map_one]; exact MonoidAlgebra.one_def.symm⟩⟩
        mul_mem' := fun {a b} ⟨⟨pa, hpa⟩, ⟨pa', hpa'⟩⟩ ⟨⟨pb, hpb⟩, ⟨pb', hpb'⟩⟩ ↦
          ⟨⟨pa * pb, by rw [map_mul, hpa, hpb, MonoidAlgebra.single_mul_single, one_mul]⟩,
           ⟨pb' * pa', by
             rw [mul_inv_rev, map_mul, hpb', hpa', MonoidAlgebra.single_mul_single, one_mul]⟩⟩
        inv_mem' := fun {a} ⟨ha, ha'⟩ ↦ ⟨ha', by rwa [inv_inv]⟩ }
    have hK_top : K = ⊤ := by
      rw [eq_top_iff]
      intro x _
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
      have hcomap : Subgroup.closure (Set.range g) ≤ K.comap Group.Abelianization.of := by
        rw [Subgroup.closure_le]
        rintro _ ⟨i, rfl⟩
        exact ⟨⟨MvPolynomial.X (Sum.inl i), by simp [ev, groupRingEval]⟩,
          ⟨MvPolynomial.X (Sum.inr i), by simp [ev, groupRingEval]⟩⟩
      exact hcomap (hgen ▸ trivial)
    intro x
    exact (hK_top ▸ Subgroup.mem_top x : x ∈ K).1
  intro f
  have hf_mem : f ∈ ev.range := by
    rw [← monoidAlgebra_sum_single f]
    refine Subring.sum_mem ev.range fun x _ ↦ ?_
    have h1 : MonoidAlgebra.single x (f.coeff x) =
        ((f.coeff x : ℤ) : MonoidAlgebra ℤ (Group.Abelianization G)) *
        MonoidAlgebra.single x (1 : ℤ) := by
      rw [← zsmul_eq_mul, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [h1]
    exact Subring.mul_mem ev.range (⟨Int.cast (f.coeff x), map_intCast ev (f.coeff x)⟩) (hQ_sub x)
  exact hf_mem

omit hcomm in
private lemma isNoetherianRing_monoidAlgebra_of_generators {r : ℕ} {g : Fin r → G}
    (hgen : Subgroup.closure (Set.range g) = ⊤) :
    IsNoetherianRing (MonoidAlgebra ℤ (Group.Abelianization G)) :=
  isNoetherianRing_of_surjective (MvPolynomial (Fin r ⊕ Fin r) ℤ) _ (groupRingEval g)
    (groupRingEval_surjective hgen)

private lemma commMod_span_basic_commutators {r : ℕ} {g : Fin r → G}
    (hgen : Subgroup.closure (Set.range g) = ⊤) :
    Submodule.span (MonoidAlgebra ℤ (Group.Abelianization G))
      (Set.range fun p : Fin r × Fin r ↦
        (⟨⟨⁅g p.1, g p.2⁆, Subgroup.commutator_mem_commutator trivial trivial⟩⟩ : CommMod G)) =
      ⊤ := by
  let K : Submodule (MonoidAlgebra ℤ (Group.Abelianization G)) (CommMod G) :=
    Submodule.span _ (Set.range fun p : Fin r × Fin r ↦
      (⟨⟨⁅g p.1, g p.2⁆, Subgroup.commutator_mem_commutator trivial trivial⟩⟩ : CommMod G))
  let N : Subgroup G :=
    { carrier := {x : G | ∃ hx : x ∈ commutator G, (⟨⟨x, hx⟩⟩ : CommMod G) ∈ K}
      one_mem' := ⟨(commutator G).one_mem, K.zero_mem⟩
      mul_mem' := fun {a b} ⟨ha, hKa⟩ ⟨hb, hKb⟩ ↦
        ⟨(commutator G).mul_mem ha hb, K.add_mem hKa hKb⟩
      inv_mem' := fun {a} ⟨ha, hKa⟩ ↦
        ⟨(commutator G).inv_mem ha, K.neg_mem hKa⟩ }
  have hN_normal : N.Normal := by
    refine ⟨fun x ⟨hx, hKx⟩ y ↦ ?_⟩
    refine ⟨(Subgroup.commutator_normal (G := G) ⊤ ⊤).conj_mem x hx y, ?_⟩
    have hsmul := K.smul_mem (MonoidAlgebra.single (Group.Abelianization.of y) (1 : ℤ)) hKx
    have heq : MonoidAlgebra.single (Group.Abelianization.of y) (1 : ℤ) •
        (⟨⟨x, hx⟩⟩ : CommMod G) =
        ⟨⟨y * x * y⁻¹, (Subgroup.commutator_normal (G := G) ⊤ ⊤).conj_mem x hx y⟩⟩ := by
      apply CommMod.ext_val
      exact single_one_smul_commMod y ⟨⟨x, hx⟩⟩
    rwa [heq] at hsmul
  have hQ_comm : ∀ x y : G ⧸ N, x * y = y * x := by
    have hgenQ : Subgroup.closure (Set.range fun i : Fin r ↦ (g i : G ⧸ N)) = ⊤ := by
      rw [eq_top_iff]
      intro x _
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
      have hcomap : Subgroup.closure (Set.range g) ≤
          (Subgroup.closure (Set.range fun i : Fin r ↦ (g i : G ⧸ N))).comap
            (QuotientGroup.mk' N) := by
        rw [Subgroup.closure_le]
        rintro _ ⟨i, rfl⟩
        exact Subgroup.subset_closure ⟨i, rfl⟩
      exact hcomap (hgen ▸ trivial)
    have hpair : ∀ i j : Fin r, (g i : G ⧸ N) * (g j : G ⧸ N) = (g j : G ⧸ N) * (g i : G ⧸ N) := by
      intro i j
      have hcomm_mem : ⁅g i, g j⁆ ∈ N :=
        ⟨Subgroup.commutator_mem_commutator trivial trivial,
          Submodule.subset_span ⟨(i, j), rfl⟩⟩
      have hq1 : (QuotientGroup.mk' N) ⁅g i, g j⁆ = 1 :=
        (QuotientGroup.eq_one_iff _).mpr hcomm_mem
      simp only [commutatorElement_def, map_mul, map_inv] at hq1
      exact mul_inv_eq_one.mp (by
        calc
          (g i : G ⧸ N) * (g j : G ⧸ N) * ((g j : G ⧸ N) * (g i : G ⧸ N))⁻¹
              = (g i : G ⧸ N) * (g j : G ⧸ N) * (g i : G ⧸ N)⁻¹ * (g j : G ⧸ N)⁻¹ := by group
          _ = 1 := hq1)
    have hcent_i : ∀ i : Fin r, ∀ y : G ⧸ N, y * (g i : G ⧸ N) = (g i : G ⧸ N) * y := by
      intro i y
      have hle : Subgroup.closure (Set.range fun j : Fin r ↦ (g j : G ⧸ N)) ≤
          Subgroup.centralizer {(g i : G ⧸ N)} := by
        rw [Subgroup.closure_le]
        rintro _ ⟨j, rfl⟩ _ hmem
        rw [Set.mem_singleton_iff.mp hmem]
        exact hpair i j
      exact (hle (hgenQ ▸ trivial) _ (Set.mem_singleton _)).symm
    intro x y
    have hle : Subgroup.closure (Set.range fun i : Fin r ↦ (g i : G ⧸ N)) ≤
        Subgroup.centralizer {y} := by
      rw [Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩ _ hmem
      rw [Set.mem_singleton_iff.mp hmem]
      exact hcent_i i y
    exact (hle (hgenQ ▸ trivial) _ (Set.mem_singleton _)).symm
  have hcomm_le : commutator G ≤ N := by
    rw [commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨x, y, rfl⟩
    rw [SetLike.mem_coe, ← QuotientGroup.eq_one_iff]
    simp only [commutatorElement_def, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
    rw [hQ_comm (QuotientGroup.mk x) (QuotientGroup.mk y)]
    group
  rw [eq_top_iff]
  rintro ⟨⟨x, hx⟩⟩ _
  obtain ⟨_, hKx⟩ := hcomm_le hx
  exact hKx

private noncomputable def augmentationHom :
    MonoidAlgebra ℤ (Group.Abelianization G) →+* ℤ :=
  (MonoidAlgebra.lift ℤ ℤ (Group.Abelianization G)
    { toFun := fun _ ↦ (1 : ℤ)
      map_one' := rfl
      map_mul' := fun _ _ ↦ (mul_one 1).symm }).toRingHom

omit hcomm in
private lemma augmentationHom_single (q : Group.Abelianization G) (n : ℤ) :
    augmentationHom (G := G) (MonoidAlgebra.single q n) = n := by
  simp [augmentationHom, MonoidAlgebra.lift_single]

omit hcomm in
private lemma mem_span_single_sub_one_of_augmentation_eq_zero {r : ℕ} {g : Fin r → G}
    (hgen : Subgroup.closure (Set.range g) = ⊤)
    {f : MonoidAlgebra ℤ (Group.Abelianization G)} (hf : augmentationHom (G := G) f = 0) :
    f ∈ Ideal.span (Set.range fun i : Fin r ↦
      MonoidAlgebra.single (Group.Abelianization.of (g i)) (1 : ℤ) - 1) := by
  classical
  let J : Ideal (MonoidAlgebra ℤ (Group.Abelianization G)) :=
    Ideal.span (Set.range fun i : Fin r ↦
      MonoidAlgebra.single (Group.Abelianization.of (g i)) (1 : ℤ) - 1)
  have hQ_mem : ∀ x : Group.Abelianization G, MonoidAlgebra.single x (1 : ℤ) - 1 ∈ J := by
    let K : Subgroup (Group.Abelianization G) :=
      { carrier := {x | MonoidAlgebra.single x (1 : ℤ) - 1 ∈ J}
        one_mem' := by
          change MonoidAlgebra.single (1 : Group.Abelianization G) (1 : ℤ) - 1 ∈ J
          rw [← MonoidAlgebra.one_def, sub_self]; exact J.zero_mem
        mul_mem' := fun {a b} ha hb ↦ by
          change MonoidAlgebra.single (a * b) (1 : ℤ) - 1 ∈ J
          have hdecomp : MonoidAlgebra.single (a * b) (1 : ℤ) - 1 =
              MonoidAlgebra.single a (1 : ℤ) * (MonoidAlgebra.single b (1 : ℤ) - 1) +
                (MonoidAlgebra.single a (1 : ℤ) - 1) := by
            rw [mul_sub, mul_one, MonoidAlgebra.single_mul_single, one_mul]; ring
          rw [hdecomp]
          exact J.add_mem (J.mul_mem_left _ hb) ha
        inv_mem' := fun {a} ha ↦ by
          change MonoidAlgebra.single a⁻¹ (1 : ℤ) - 1 ∈ J
          have hdecomp : MonoidAlgebra.single a⁻¹ (1 : ℤ) - 1 =
              -(MonoidAlgebra.single a⁻¹ (1 : ℤ) * (MonoidAlgebra.single a (1 : ℤ) - 1)) := by
            rw [mul_sub, mul_one, MonoidAlgebra.single_mul_single, inv_mul_cancel, one_mul,
              ← MonoidAlgebra.one_def]; ring
          rw [hdecomp]
          exact J.neg_mem (J.mul_mem_left _ ha) }
    have hK_top : K = ⊤ := by
      rw [eq_top_iff]
      intro x _
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
      have hcomap : Subgroup.closure (Set.range g) ≤ K.comap Group.Abelianization.of := by
        rw [Subgroup.closure_le]
        rintro _ ⟨i, rfl⟩
        exact Ideal.subset_span ⟨i, rfl⟩
      exact hcomap (hgen ▸ trivial)
    intro x
    have hxK : x ∈ K := hK_top ▸ Subgroup.mem_top x
    exact hxK
  have hsum_eq : f = ∑ x ∈ f.coeff.support,
      ((f.coeff x : ℤ) : MonoidAlgebra ℤ (Group.Abelianization G)) *
        (MonoidAlgebra.single x (1 : ℤ) - 1) := by
    have h1 : f = ∑ x ∈ f.coeff.support, MonoidAlgebra.single x (f.coeff x) :=
      (monoidAlgebra_sum_single f).symm
    have haug : ∑ x ∈ f.coeff.support, f.coeff x = 0 := by
      conv_rhs => rw [← hf, h1, map_sum]
      exact Finset.sum_congr rfl fun x _ ↦ (augmentationHom_single x (f.coeff x)).symm
    have hzero : ∑ x ∈ f.coeff.support,
        ((f.coeff x : ℤ) : MonoidAlgebra ℤ (Group.Abelianization G)) = 0 := by
      rw [← Int.cast_sum, haug, Int.cast_zero]
    calc
      f = (∑ x ∈ f.coeff.support, MonoidAlgebra.single x (f.coeff x)) -
          ∑ x ∈ f.coeff.support,
            ((f.coeff x : ℤ) : MonoidAlgebra ℤ (Group.Abelianization G)) := by
        rw [hzero, sub_zero, ← h1]
      _ = ∑ x ∈ f.coeff.support,
          (MonoidAlgebra.single x (f.coeff x) -
            ((f.coeff x : ℤ) : MonoidAlgebra ℤ (Group.Abelianization G))) := by
        rw [Finset.sum_sub_distrib]
      _ = ∑ x ∈ f.coeff.support,
          ((f.coeff x : ℤ) : MonoidAlgebra ℤ (Group.Abelianization G)) *
            (MonoidAlgebra.single x (1 : ℤ) - 1) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [mul_sub, mul_one, ← zsmul_eq_mul, MonoidAlgebra.smul_single,
          smul_eq_mul, mul_one]
  rw [hsum_eq]
  exact J.sum_mem fun x _ ↦ J.mul_mem_left _ (hQ_mem x)

private lemma exists_smul_eq_commutator_zpow (x y : G) (n : ℤ) :
    ∃ u : MonoidAlgebra ℤ (Group.Abelianization G),
      augmentationHom (G := G) u = n ∧
      u • (⟨⟨⁅x, y⁆, Subgroup.commutator_mem_commutator trivial trivial⟩⟩ : CommMod G) =
        ⟨⟨⁅x, y ^ n⁆, Subgroup.commutator_mem_commutator trivial trivial⟩⟩ := by
  have hnat : ∀ m : ℕ, ∃ u : MonoidAlgebra ℤ (Group.Abelianization G),
      augmentationHom (G := G) u = (m : ℤ) ∧
      u • (⟨⟨⁅x, y⁆, Subgroup.commutator_mem_commutator trivial trivial⟩⟩ : CommMod G) =
        ⟨⟨⁅x, y ^ m⁆, Subgroup.commutator_mem_commutator trivial trivial⟩⟩ := by
    intro m
    induction m with
    | zero =>
      refine ⟨0, map_zero _, CommMod.ext_val ?_⟩
      simp [CommMod.zero_val, commutatorElement_def]
    | succ m ih =>
      obtain ⟨u, hu_aug, hu_smul⟩ := ih
      refine ⟨1 + MonoidAlgebra.single (Group.Abelianization.of y) (1 : ℤ) * u, ?_, ?_⟩
      · rw [map_add, map_one, map_mul, augmentationHom_single, hu_aug, one_mul, Nat.cast_succ,
          add_comm]
      · apply CommMod.ext_val
        rw [add_smul, one_smul, mul_smul, hu_smul, CommMod.add_val, single_one_smul_commMod]
        change ⁅x, y⁆ * (y * ⁅x, y ^ m⁆ * y⁻¹) = ⁅x, y ^ (m + 1)⁆
        rw [pow_succ']
        simp only [commutatorElement_def]
        group
  cases n with
  | ofNat m =>
    obtain ⟨u, hu1, hu2⟩ := hnat m
    exact ⟨u, hu1, by simpa only [Int.ofNat_eq_natCast, zpow_natCast] using hu2⟩
  | negSucc m =>
    obtain ⟨u, hu1, hu2⟩ := hnat (m + 1)
    refine ⟨-(MonoidAlgebra.single (Group.Abelianization.of (y ^ (m + 1))⁻¹) (1 : ℤ) * u), ?_, ?_⟩
    · rw [map_neg, map_mul, augmentationHom_single, hu1, one_mul, Int.negSucc_eq]
      push_cast; ring
    · apply CommMod.ext_val
      rw [neg_smul, mul_smul, hu2, CommMod.neg_val, single_one_smul_commMod]
      change ((y ^ (m + 1))⁻¹ * ⁅x, y ^ (m + 1)⁆ * (y ^ (m + 1))⁻¹⁻¹)⁻¹ = ⁅x, y ^ Int.negSucc m⁆
      rw [zpow_negSucc]
      simp only [commutatorElement_def]
      group

private lemma exists_fin_commutator_prod_of_mem_commutator {r : ℕ} {g : Fin r → G}
    (hgen : Subgroup.closure (Set.range g) = ⊤) {a : G} (ha : a ∈ commutator G) :
    ∃ x y : Fin (r * r + r) → G,
      a = ((List.finRange (r * r + r)).map fun t ↦ ⁅x t, y t⁆).prod := by
  classical
  let c : Fin r × Fin r → CommMod G := fun p ↦
    ⟨⟨⁅g p.1, g p.2⁆, Subgroup.commutator_mem_commutator trivial trivial⟩⟩
  have hmem : (⟨⟨a, ha⟩⟩ : CommMod G) ∈
      Submodule.span (MonoidAlgebra ℤ (Group.Abelianization G)) (Set.range c) := by
    rw [commMod_span_basic_commutators hgen]
    trivial
  obtain ⟨f₀, hf₀⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hmem
  let f : Fin r × Fin r → MonoidAlgebra ℤ (Group.Abelianization G) := fun p ↦ f₀ p
  have hf_sum : ∑ p : Fin r × Fin r, f p • c p = ⟨⟨a, ha⟩⟩ := by
    rw [← hf₀, Finsupp.sum_fintype f₀ (fun i a ↦ a • c i) (fun i ↦ zero_smul _ (c i))]
  -- Split each f p into augmentation u p (giving ⁅g p.1, (g p.2)^(ε(f p))⁆) plus ker ε
  have hu_ex : ∀ p : Fin r × Fin r, ∃ u : MonoidAlgebra ℤ (Group.Abelianization G),
      augmentationHom (G := G) u = augmentationHom (G := G) (f p) ∧
      u • c p = ⟨⟨⁅g p.1, (g p.2) ^ (augmentationHom (G := G) (f p))⁆,
        Subgroup.commutator_mem_commutator trivial trivial⟩⟩ :=
    fun p ↦ exists_smul_eq_commutator_zpow (g p.1) (g p.2) (augmentationHom (G := G) (f p))
  choose u hu_aug hu_smul using hu_ex
  have hdiff_mem : ∀ p : Fin r × Fin r,
      f p - u p ∈ Ideal.span (Set.range fun k : Fin r ↦
        MonoidAlgebra.single (Group.Abelianization.of (g k)) (1 : ℤ) - 1) := fun p ↦
    mem_span_single_sub_one_of_augmentation_eq_zero hgen (by rw [map_sub, hu_aug, sub_self])
  have hh_ex : ∀ p : Fin r × Fin r, ∃ h : Fin r → MonoidAlgebra ℤ (Group.Abelianization G),
      f p - u p = ∑ k : Fin r,
        h k * (MonoidAlgebra.single (Group.Abelianization.of (g k)) (1 : ℤ) - 1) := by
    intro p
    obtain ⟨h₀, hh₀⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (hdiff_mem p)
    refine ⟨fun k ↦ h₀ k, ?_⟩
    rw [← hh₀, Finsupp.sum_fintype h₀
      (fun i a ↦ a • (MonoidAlgebra.single (Group.Abelianization.of (g i)) (1 : ℤ) - 1))
      (fun i ↦ zero_smul _ _)]
    exact Finset.sum_congr rfl fun _ _ ↦ smul_eq_mul _ _
  choose h hh using hh_ex
  let m : Fin r → CommMod G := fun k ↦ ∑ p : Fin r × Fin r, h p k • c p
  have hdecomp : (⟨⟨a, ha⟩⟩ : CommMod G) =
      (∑ p : Fin r × Fin r,
        (⟨⟨⁅g p.1, (g p.2) ^ (augmentationHom (G := G) (f p))⁆,
          Subgroup.commutator_mem_commutator trivial trivial⟩⟩ : CommMod G)) +
      (∑ k : Fin r,
        (⟨⟨⁅g k, ((m k).val : G)⁆,
          Subgroup.commutator_mem_commutator trivial trivial⟩⟩ : CommMod G)) := by
    rw [← hf_sum]
    have hsplit : ∀ p : Fin r × Fin r, f p • c p = u p • c p + (f p - u p) • c p := fun p ↦ by
      rw [← add_smul, add_sub_cancel]
    calc
      ∑ p : Fin r × Fin r, f p • c p
          = (∑ p : Fin r × Fin r, u p • c p) +
            (∑ p : Fin r × Fin r, (f p - u p) • c p) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun p _ ↦ hsplit p
      _ = (∑ p : Fin r × Fin r,
            (⟨⟨⁅g p.1, (g p.2) ^ (augmentationHom (G := G) (f p))⁆,
              Subgroup.commutator_mem_commutator trivial trivial⟩⟩ : CommMod G)) +
          (∑ k : Fin r,
            (MonoidAlgebra.single (Group.Abelianization.of (g k)) (1 : ℤ) - 1) • m k) := by
        congr 1
        · exact Finset.sum_congr rfl fun p _ ↦ hu_smul p
        · calc
            ∑ p : Fin r × Fin r, (f p - u p) • c p
                = ∑ p : Fin r × Fin r, ∑ k : Fin r,
                    (h p k * (MonoidAlgebra.single (Group.Abelianization.of (g k)) (1 : ℤ) -
                      1)) • c p :=
              Finset.sum_congr rfl fun p _ ↦ by rw [hh p, Finset.sum_smul]
            _ = ∑ k : Fin r, ∑ p : Fin r × Fin r,
                  (MonoidAlgebra.single (Group.Abelianization.of (g k)) (1 : ℤ) - 1) •
                    (h p k • c p) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
              rw [mul_comm, mul_smul]
            _ = ∑ k : Fin r,
                  (MonoidAlgebra.single (Group.Abelianization.of (g k)) (1 : ℤ) - 1) • m k :=
              Finset.sum_congr rfl fun k _ ↦ (Finset.smul_sum).symm
      _ = _ := by
        congr 1
        exact Finset.sum_congr rfl fun k _ ↦ (commutator_eq_single_sub_one_smul (g k) (m k)).symm
  -- Index the r * r + r commutators by Fin (r * r + r)
  let eIdx : (Fin r × Fin r) ⊕ Fin r ≃ Fin (r * r + r) :=
    (Equiv.sumCongr finProdFinEquiv (Equiv.refl (Fin r))).trans finSumFinEquiv
  let x : Fin (r * r + r) → G := fun t ↦
    match eIdx.symm t with
    | Sum.inl p => g p.1
    | Sum.inr k => g k
  let y : Fin (r * r + r) → G := fun t ↦
    match eIdx.symm t with
    | Sum.inl p => (g p.2) ^ (augmentationHom (G := G) (f p))
    | Sum.inr k => ((m k).val : G)
  let term : Fin (r * r + r) → CommMod G := fun t ↦
    ⟨⟨⁅x t, y t⁆, Subgroup.commutator_mem_commutator trivial trivial⟩⟩
  have hsum_idx : (⟨⟨a, ha⟩⟩ : CommMod G) = ∑ t : Fin (r * r + r), term t := by
    rw [hdecomp]
    symm
    rw [Fintype.sum_equiv eIdx.symm (fun t ↦ term t) (fun s ↦ term (eIdx s))
      (fun t ↦ by simp), Fintype.sum_sum_type]
    congr 1
    · refine Finset.sum_congr rfl fun p _ ↦ ?_
      apply CommMod.ext_val
      simp only [term, x, y, Equiv.symm_apply_apply]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      apply CommMod.ext_val
      simp only [term, x, y, Equiv.symm_apply_apply]
  refine ⟨x, y, ?_⟩
  let _ : CommGroup (commutator G) :=
    { (inferInstance : Group (commutator G)) with
      mul_comm := fun u v ↦ hcomm.is_comm.comm u v }
  have hprod_eq : (∑ t : Fin (r * r + r), term t).val =
      ((List.finRange (r * r + r)).map fun t ↦ (term t).val).prod := by
    have h1 : (∑ t : Fin (r * r + r), term t).val = ∏ t : Fin (r * r + r), (term t).val := by
      have hs : ∀ s : Finset (Fin (r * r + r)),
          (∑ t ∈ s, term t).val = ∏ t ∈ s, (term t).val := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => rfl
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, ← ih]; rfl
      exact hs Finset.univ
    rw [h1, Fin.prod_univ_def]
  have hfin_val : ((∑ t : Fin (r * r + r), term t).val : G) =
      ((List.finRange (r * r + r)).map fun t ↦ ⁅x t, y t⁆).prod := by
    rw [hprod_eq]
    change (commutator G).subtype (((List.finRange (r * r + r)).map fun t ↦ (term t).val).prod) = _
    rw [map_list_prod, List.map_map]
    rfl
  rw [← hfin_val]
  exact congrArg (fun z : CommMod G ↦ (z.val : G)) hsum_idx

private def commProdTerm {A : Type*} (N : ℕ) :
    Language.group[[A]].Term (Fin 1 ⊕ (Fin N ⊕ Fin N)) :=
  listProdGroupTerm <| (List.finRange N).map fun i ↦
    let tx : Language.group[[A]].Term (Fin 1 ⊕ (Fin N ⊕ Fin N)) :=
      Term.var (Sum.inr (Sum.inl i))
    let ty : Language.group[[A]].Term (Fin 1 ⊕ (Fin N ⊕ Fin N)) :=
      Term.var (Sum.inr (Sum.inr i))
    tx * ty * tx⁻¹ * ty⁻¹

private noncomputable def commWidthFormula {A : Type*} (N : ℕ) :
    Language.group[[A]].Formula (Fin 1) :=
  (Term.equal (Term.var (Sum.inl 0)) (commProdTerm (A := A) N)).iExs (Fin N ⊕ Fin N)

private lemma realize_commWidthFormula {A : Set G} {r : ℕ} {g : Fin r → G}
    (hgen : Subgroup.closure (Set.range g) = ⊤) (v : Fin 1 → G) :
    (commWidthFormula (A := A) (r * r + r)).Realize v ↔ v 0 ∈ commutator G := by
  simp only [commWidthFormula, Formula.realize_iExs, Formula.realize_equal, Term.realize_var,
    Sum.elim_inl, commProdTerm, realize_listProdGroupTerm, List.map_map]
  constructor
  · rintro ⟨w, hw⟩
    rw [hw]
    refine Subgroup.list_prod_mem (commutator G) ?_
    intro z hz
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hz
    simp only [Function.comp_apply, TauCeti.Group.realize_coeff_mul,
      TauCeti.Group.realize_coeff_inv, Term.realize_var, Sum.elim_inr, ← commutatorElement_def]
    exact Subgroup.commutator_mem_commutator trivial trivial
  · intro hv
    obtain ⟨x, y, hxy⟩ := exists_fin_commutator_prod_of_mem_commutator hgen hv
    refine ⟨Sum.elim x y, ?_⟩
    rw [hxy]
    congr 1
    refine List.map_congr_left fun i _ ↦ ?_
    simp only [Function.comp_apply, TauCeti.Group.realize_coeff_mul,
      TauCeti.Group.realize_coeff_inv, Term.realize_var, Sum.elim_inr, Sum.elim_inl,
      commutatorElement_def]

/-! ### Section 3: First-Order Group Terms for `ℤ[G^ab]`-Module Action -/

private def npowGroupTerm {A α : Type*} (t : Language.group[[A]].Term α) :
    ℕ → Language.group[[A]].Term α
  | 0 => 1
  | n + 1 => npowGroupTerm t n * t

omit hcomm in
private lemma realize_npowGroupTerm {A : Set G} {α : Type*}
    (t : Language.group[[A]].Term α) (n : ℕ) (v : α → G) :
    (npowGroupTerm t n).realize v = (t.realize v) ^ n := by
  induction n with
  | zero => simp [npowGroupTerm]
  | succ n ih => simp [npowGroupTerm, TauCeti.Group.realize_coeff_mul, ih, pow_succ]

private def zpowGroupTerm {A α : Type*} (t : Language.group[[A]].Term α) :
    ℤ → Language.group[[A]].Term α
  | Int.ofNat n => npowGroupTerm t n
  | Int.negSucc n => (npowGroupTerm t (n + 1))⁻¹

omit hcomm in
private lemma realize_zpowGroupTerm {A : Set G} {α : Type*}
    (t : Language.group[[A]].Term α) (n : ℤ) (v : α → G) :
    (zpowGroupTerm t n).realize v = (t.realize v) ^ n := by
  cases n with
  | ofNat n =>
    simp [zpowGroupTerm, realize_npowGroupTerm]
  | negSucc n =>
    simp [zpowGroupTerm, TauCeti.Group.realize_coeff_inv, realize_npowGroupTerm, zpow_negSucc]

private noncomputable def actGroupTerm {A : Set G} (liftQ : Group.Abelianization G → G)
    (r : MonoidAlgebra ℤ (Group.Abelianization G))
    (hr : ∀ q ∈ r.coeff.support, liftQ q ∈ A) {α : Type*} (t : Language.group[[A]].Term α) :
    Language.group[[A]].Term α :=
  listProdGroupTerm <| r.coeff.support.toList.attach.map fun ⟨q, hq⟩ ↦
    let ca : A := ⟨liftQ q, hr q (Finset.mem_toList.mp hq)⟩
    let c : Language.group[[A]].Term α := Term.func (l := 0) (Sum.inr ca) Fin.elim0
    zpowGroupTerm (c * t * c⁻¹) (r.coeff q)

private lemma realize_actGroupTerm {A : Set G} (liftQ : Group.Abelianization G → G)
    (hlift : ∀ q : Group.Abelianization G, Group.Abelianization.of (liftQ q) = q)
    (r : MonoidAlgebra ℤ (Group.Abelianization G))
    (hr : ∀ q ∈ r.coeff.support, liftQ q ∈ A) {α : Type*} (t : Language.group[[A]].Term α)
    (v : α → G) (a : CommMod G) (ht : t.realize v = (a.val : G)) :
    (actGroupTerm liftQ r hr t).realize v = ((r • a).val : G) := by
  rw [actGroupTerm, realize_listProdGroupTerm, List.map_map]
  have hsum : r • a = ∑ q ∈ r.coeff.support, MonoidAlgebra.single q (r.coeff q) • a := by
    conv_lhs => rw [← monoidAlgebra_sum_single r]
    rw [Finset.sum_smul]
  rw [hsum, CommMod.sum_val_eq_list_prod]
  have hattach :
      r.coeff.support.toList.map (fun q ↦ ((MonoidAlgebra.single q (r.coeff q) • a).val : G)) =
      r.coeff.support.toList.attach.map
        (fun ⟨q, _⟩ ↦ ((MonoidAlgebra.single q (r.coeff q) • a).val : G)) := by
    rw [List.map_attach_eq_pmap]
    exact (List.pmap_eq_map _).symm
  rw [hattach]
  congr 1
  refine List.map_congr_left fun ⟨q, hq⟩ _ ↦ ?_
  simp only [Function.comp_apply, realize_zpowGroupTerm, TauCeti.Group.realize_coeff_mul,
    TauCeti.Group.realize_coeff_inv, ht]
  change (liftQ q * (a.val : G) * (liftQ q)⁻¹) ^ r.coeff q =
    ((MonoidAlgebra.single q (r.coeff q) • a).val : G)
  conv_rhs => rw [← hlift q]
  rw [single_smul_commMod, hlift q]

/-! ### Section 4: Quotient-Ring Module Structure on `A_P` -/

private structure QuotMod (P : Ideal (MonoidAlgebra ℤ (Group.Abelianization G))) where
  val : Submodule.torsionBySet (MonoidAlgebra ℤ (Group.Abelianization G)) (CommMod G) (P : Set _)

private lemma QuotMod.ext {P : Ideal (MonoidAlgebra ℤ (Group.Abelianization G))}
    {a b : QuotMod P} (h : a.val = b.val) : a = b := by
  cases a; cases b; congr

private noncomputable instance instAddCommGroupQuotMod
    (P : Ideal (MonoidAlgebra ℤ (Group.Abelianization G))) : AddCommGroup (QuotMod P) where
  add a b := ⟨a.val + b.val⟩
  add_assoc a b c := QuotMod.ext (add_assoc a.val b.val c.val)
  zero := ⟨0⟩
  zero_add a := QuotMod.ext (zero_add a.val)
  add_zero a := QuotMod.ext (add_zero a.val)
  nsmul n a := ⟨n • a.val⟩
  nsmul_zero a := QuotMod.ext (zero_nsmul a.val)
  nsmul_succ n a := QuotMod.ext (succ_nsmul a.val n)
  neg a := ⟨-a.val⟩
  zsmul z a := ⟨z • a.val⟩
  zsmul_zero' a := QuotMod.ext (zero_zsmul a.val)
  zsmul_succ' n a := QuotMod.ext (by
    change ((n.succ : ℕ) : ℤ) • a.val = (n : ℤ) • a.val + a.val
    rw [Nat.cast_succ, add_zsmul, one_zsmul])
  zsmul_neg' n a := QuotMod.ext (by
    change Int.negSucc n • a.val = -(((n.succ : ℕ) : ℤ) • a.val)
    rw [negSucc_zsmul, natCast_zsmul])
  neg_add_cancel a := QuotMod.ext (neg_add_cancel a.val)
  add_comm a b := QuotMod.ext (add_comm a.val b.val)

private noncomputable instance instModuleQuotMod
    (P : Ideal (MonoidAlgebra ℤ (Group.Abelianization G))) :
    Module (MonoidAlgebra ℤ (Group.Abelianization G) ⧸ P) (QuotMod P) where
  smul d a :=
    ⟨Quotient.liftOn' d (fun r ↦ r • a.val) fun r₁ r₂ hrel ↦ by
      apply Subtype.ext
      have hdiff : r₁ - r₂ ∈ P := (Submodule.quotientRel_def P).mp hrel
      have h0 : (r₁ - r₂) • a.val.1 = 0 :=
        (Submodule.mem_torsionBySet_iff _ _).mp a.val.2 ⟨r₁ - r₂, hdiff⟩
      rw [sub_smul] at h0
      exact sub_eq_zero.mp h0⟩
  one_smul a := QuotMod.ext (one_smul _ a.val)
  mul_smul d₁ d₂ a :=
    Quotient.inductionOn₂' d₁ d₂ fun r₁ r₂ ↦ QuotMod.ext (mul_smul r₁ r₂ a.val)
  smul_zero d := Quotient.inductionOn' d fun r ↦ QuotMod.ext (smul_zero r)
  smul_add d a b := Quotient.inductionOn' d fun r ↦ QuotMod.ext (smul_add r a.val b.val)
  add_smul d₁ d₂ a :=
    Quotient.inductionOn₂' d₁ d₂ fun r₁ r₂ ↦ QuotMod.ext (add_smul r₁ r₂ a.val)
  zero_smul a := QuotMod.ext (zero_smul _ a.val)

private lemma QuotMod.mk_smul (P : Ideal (MonoidAlgebra ℤ (Group.Abelianization G)))
    (r : MonoidAlgebra ℤ (Group.Abelianization G)) (a : QuotMod P) :
    (Ideal.Quotient.mk P r) • a = ⟨r • a.val⟩ := rfl

private lemma QuotMod.sum_val {P : Ideal (MonoidAlgebra ℤ (Group.Abelianization G))}
    {ι : Type*} (s : Finset ι) (f : ι → QuotMod P) :
    (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl

/-! ### Section 5: Main Theorem for Finitely Generated Metabelian Groups -/

private noncomputable def unitMapOfPrime (P : Ideal (MonoidAlgebra ℤ (Group.Abelianization G))) :
    Group.Abelianization G →* (MonoidAlgebra ℤ (Group.Abelianization G) ⧸ P)ˣ where
  toFun q :=
    { val := Ideal.Quotient.mk P (MonoidAlgebra.single q (1 : ℤ))
      inv := Ideal.Quotient.mk P (MonoidAlgebra.single q⁻¹ (1 : ℤ))
      val_inv := by
        rw [← map_mul, MonoidAlgebra.single_mul_single, mul_inv_cancel, one_mul,
          ← MonoidAlgebra.one_def, map_one]
      inv_val := by
        rw [← map_mul, MonoidAlgebra.single_mul_single, inv_mul_cancel, one_mul,
          ← MonoidAlgebra.one_def, map_one] }
  map_one' := Units.ext (by
    change Ideal.Quotient.mk P (MonoidAlgebra.single (1 : Group.Abelianization G) (1 : ℤ)) = 1
    rw [← MonoidAlgebra.one_def, map_one])
  map_mul' a b := Units.ext (by
    change Ideal.Quotient.mk P (MonoidAlgebra.single (a * b) (1 : ℤ)) =
      Ideal.Quotient.mk P (MonoidAlgebra.single a (1 : ℤ)) *
        Ideal.Quotient.mk P (MonoidAlgebra.single b (1 : ℤ))
    rw [← map_mul, MonoidAlgebra.single_mul_single, one_mul])

omit hcomm in
private lemma finiteIndex_comap_of_finiteIndex {Q : Type*} [Group Q]
    (f : G →* Q) (H : Subgroup Q) [H.FiniteIndex] : (H.comap f).FiniteIndex := by
  let qMap : G ⧸ H.comap f → Q ⧸ H :=
    Quotient.lift (fun x : G ↦ (f x : Q ⧸ H)) fun x y hrel ↦ by
      have hmem : x⁻¹ * y ∈ H.comap f := (QuotientGroup.leftRel_apply).mp hrel
      apply QuotientGroup.eq.mpr
      simpa only [Subgroup.mem_comap, map_mul, map_inv] using hmem
  have hqMap_inj : Function.Injective qMap := by
    intro a b hab
    refine Quotient.inductionOn₂' a b (fun x y h ↦ ?_) hab
    apply QuotientGroup.eq.mpr
    have h' : (f x)⁻¹ * f y ∈ H := QuotientGroup.eq.mp h
    simpa only [Subgroup.mem_comap, map_mul, map_inv] using h'
  let _ : Finite (Q ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  let _ : Finite (G ⧸ H.comap f) := Finite.of_injective qMap hqMap_inj
  exact Subgroup.finiteIndex_of_finite_quotient

private lemma metabelian_case1_virtuallyNilpotent [Group.FG G]
    (hnoeth : IsNoetherianRing (MonoidAlgebra ℤ (Group.Abelianization G)))
    (hva : ¬ Group.IsVirtuallyAbelian G)
    (hcase : ∀ P ∈ (Module.annihilator (MonoidAlgebra ℤ (Group.Abelianization G))
      (CommMod G)).minimalPrimes, Finite (unitMapOfPrime (G := G) P).range) :
    Interpretable Language.ring ℤ Language.group G := by
  classical
  let Λ := MonoidAlgebra ℤ (Group.Abelianization G)
  let _ : IsNoetherianRing Λ := hnoeth
  let I : Ideal Λ := Module.annihilator Λ (CommMod G)
  have hmin_fin : I.minimalPrimes.Finite := Ideal.finite_minimalPrimes_of_isNoetherianRing Λ I
  let H_Q : Subgroup (Group.Abelianization G) :=
    ⨅ P ∈ hmin_fin.toFinset, (unitMapOfPrime (G := G) P).ker
  have hHQ_fi : H_Q.FiniteIndex := by
    refine Subgroup.finiteIndex_iInf' (s := hmin_fin.toFinset)
      (fun P ↦ (unitMapOfPrime (G := G) P).ker) fun P hP ↦ ?_
    let _ : Finite (unitMapOfPrime (G := G) P).range := hcase P (hmin_fin.mem_toFinset.mp hP)
    exact Subgroup.finiteIndex_ker (unitMapOfPrime (G := G) P)
  let _ : H_Q.FiniteIndex := hHQ_fi
  let H : Subgroup G := H_Q.comap Group.Abelianization.of
  have hH_fi : H.FiniteIndex := finiteIndex_comap_of_finiteIndex Group.Abelianization.of H_Q
  have hH_rad : ∀ h ∈ H,
      MonoidAlgebra.single (Group.Abelianization.of h) (1 : ℤ) - 1 ∈ I.radical := by
    intro h hh
    rw [← Ideal.sInf_minimalPrimes]
    refine Ideal.mem_sInf.mpr fun P hP ↦ ?_
    have hmemP : Group.Abelianization.of h ∈ (unitMapOfPrime (G := G) P).ker := by
      have h1 : Group.Abelianization.of h ∈ H_Q := hh
      exact (Subgroup.mem_iInf.mp ((Subgroup.mem_iInf.mp h1) P)) (hmin_fin.mem_toFinset.mpr hP)
    have hmk1 : Ideal.Quotient.mk P (MonoidAlgebra.single (Group.Abelianization.of h) (1 : ℤ)) =
      1 :=
      congrArg Units.val (MonoidHom.mem_ker.mp hmemP)
    rw [← map_one (Ideal.Quotient.mk P), Ideal.Quotient.eq] at hmk1
    exact hmk1
  have hlcs : ∀ k : ℕ, ∀ x ∈ H.lowerCentralSeries (k + 1),
      ∃ hx : x ∈ commutator G,
        (⟨⟨x, hx⟩⟩ : CommMod G) ∈ (I.radical ^ k) • (⊤ : Submodule Λ (CommMod G)) := by
    intro k
    induction k with
    | zero =>
      intro x hx
      have hx_comm : x ∈ commutator G := by
        have hle : H.lowerCentralSeries 1 ≤ commutator G := by
          rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_zero]
          exact Subgroup.commutator_mono le_top le_top
        exact hle hx
      refine ⟨hx_comm, ?_⟩
      rw [pow_zero, Ideal.one_eq_top, Submodule.top_smul]
      trivial
    | succ k ih =>
      let Target : Subgroup G :=
        { carrier := {x : G | ∃ hx : x ∈ commutator G,
            (⟨⟨x, hx⟩⟩ : CommMod G) ∈ (I.radical ^ (k + 1)) • (⊤ : Submodule Λ (CommMod G))}
          one_mem' := ⟨(commutator G).one_mem, Submodule.zero_mem _⟩
          mul_mem' := fun {a b} ⟨ha, hTa⟩ ⟨hb, hTb⟩ ↦
            ⟨(commutator G).mul_mem ha hb, Submodule.add_mem _ hTa hTb⟩
          inv_mem' := fun {a} ⟨ha, hTa⟩ ↦
            ⟨(commutator G).inv_mem ha, Submodule.neg_mem _ hTa⟩ }
      have hle : H.lowerCentralSeries (k + 2) ≤ Target := by
        rw [Subgroup.lowerCentralSeries_succ, Subgroup.commutator_le]
        intro y hy h hh
        obtain ⟨hy_comm, hy_mod⟩ := ih y hy
        refine ⟨Subgroup.commutator_mem_commutator trivial trivial, ?_⟩
        have hcomm_eq :
            (⟨⟨⁅y, h⁆, Subgroup.commutator_mem_commutator trivial trivial⟩⟩ : CommMod G) =
              -(MonoidAlgebra.single (Group.Abelianization.of h) (1 : ℤ) - 1) •
                (⟨⟨y, hy_comm⟩⟩ : CommMod G) :=
          commutator_right_eq_neg_single_sub_one_smul ⟨⟨y, hy_comm⟩⟩ h
        rw [hcomm_eq, pow_succ', mul_smul]
        exact Submodule.smul_mem_smul (I.radical.neg_mem (hH_rad h hh)) hy_mod
      intro x hx
      exact hle hx
  obtain ⟨N, hN⟩ := I.exists_radical_pow_le_of_fg (IsNoetherian.noetherian I.radical)
  have hH_lcs_bot : H.lowerCentralSeries (N + 1) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    obtain ⟨hx_comm, hx_mod⟩ := hlcs N x hx
    have hzero : (⟨⟨x, hx_comm⟩⟩ : CommMod G) = 0 := by
      have hle_bot : (I.radical ^ N) • (⊤ : Submodule Λ (CommMod G)) ≤ ⊥ := by
        rw [Submodule.smul_le]
        intro r hr m _
        rw [Submodule.mem_bot]
        exact Module.mem_annihilator.mp (hN hr) m
      exact (Submodule.mem_bot Λ).mp (hle_bot hx_mod)
    exact congrArg (fun z : CommMod G ↦ (z.val : G)) hzero
  have hH_nilp : Group.IsNilpotent H :=
    Subgroup.isNilpotent_of_lowerCentralSeries_eq_bot hH_lcs_bot
  exact interpretable_int_of_fg_virtuallyNilpotent ⟨H, hH_nilp, hH_fi⟩ hva

private lemma metabelian_case2_moduleAction [Group.FG G] {r : ℕ} (g : Fin r → G)
    (hgenG : Subgroup.closure (Set.range g) = ⊤)
    (hnoeth : IsNoetherianRing (MonoidAlgebra ℤ (Group.Abelianization G)))
    (hfin : Module.Finite (MonoidAlgebra ℤ (Group.Abelianization G)) (CommMod G))
    (P : Ideal (MonoidAlgebra ℤ (Group.Abelianization G)))
    (hP_min : P ∈ (Module.annihilator (MonoidAlgebra ℤ (Group.Abelianization G))
      (CommMod G)).minimalPrimes)
    (hT_inf : Infinite (unitMapOfPrime (G := G) P).range) :
    Interpretable Language.ring ℤ Language.group G := by
  classical
  let Λ := MonoidAlgebra ℤ (Group.Abelianization G)
  let _ : IsNoetherianRing Λ := hnoeth
  let _ : Module.Finite Λ (CommMod G) := hfin
  let _ : P.IsPrime := hP_min.1.1
  let D := Λ ⧸ P
  let ψP : Group.Abelianization G →* Dˣ := unitMapOfPrime (G := G) P
  let T : Subgroup Dˣ := ψP.range
  let _ : Infinite T := hT_inf
  let π : G →* T := ψP.rangeRestrict.comp Group.Abelianization.of
  have hπ_surj : Function.Surjective π := by
    rintro ⟨u, q, rfl⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨x, Subtype.ext rfl⟩
  let _ : Group.FG T := Group.fg_of_surjective hπ_surj
  -- Generating set s₀ ⊆ T for D as a subring
  let s₀ : Finset D :=
    (Finset.univ.image fun i : Fin r ↦ (ψP (Group.Abelianization.of (g i)) : D)) ∪
    (Finset.univ.image fun i : Fin r ↦ (ψP (Group.Abelianization.of (g i))⁻¹ : D))
  have hs₀_sub : ∀ x ∈ s₀, ∃ t ∈ T, (t : D) = x := by
    intro x hx
    rcases Finset.mem_union.mp hx with h1 | h2
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
      exact ⟨ψP (Group.Abelianization.of (g i)), ⟨Group.Abelianization.of (g i), rfl⟩, rfl⟩
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h2
      exact ⟨ψP (Group.Abelianization.of (g i))⁻¹, ⟨(Group.Abelianization.of (g i))⁻¹, rfl⟩, rfl⟩
  have hs₀_gen : Subring.closure (s₀ : Set D) = ⊤ := by
    rw [eq_top_iff]
    intro d _
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective d
    obtain ⟨poly, rfl⟩ := groupRingEval_surjective hgenG f
    have hpoly : ∀ p : MvPolynomial (Fin r ⊕ Fin r) ℤ,
        Ideal.Quotient.mk P (groupRingEval g p) ∈ Subring.closure (s₀ : Set D) := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C a =>
        have h1 : Ideal.Quotient.mk P (groupRingEval g (MvPolynomial.C a)) = (a : D) := by
          simp [groupRingEval]
        rw [h1]
        exact intCast_mem _ a
      | add p q hp hq =>
        rw [map_add, map_add]
        exact Subring.add_mem _ hp hq
      | mul_X p j hp =>
        rw [map_mul, map_mul]
        refine Subring.mul_mem _ hp (Subring.subset_closure ?_)
        cases j with
        | inl i =>
          exact Finset.mem_coe.mpr (Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨i, Finset.mem_univ i,
              by simp [groupRingEval, ψP, unitMapOfPrime]⟩))
        | inr i =>
          exact Finset.mem_coe.mpr (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨i, Finset.mem_univ i,
              by simp [groupRingEval, ψP, unitMapOfPrime]⟩))
    exact hpoly poly
  -- P is an associated prime of CommMod G, giving a₁ ∈ CommMod G with Ann_Λ(a₁) = P
  have hP_assoc : IsAssociatedPrime P (CommMod G) :=
    Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes Λ (CommMod G) hP_min
  obtain ⟨_, a₁, hP_colon⟩ := (isAssociatedPrime_iff (I := P) (M := CommMod G)).mp hP_assoc
  have ha₁_ann : ∀ f : Λ, f • a₁ = 0 ↔ f ∈ P := fun f ↦ by
    rw [hP_colon, Submodule.mem_colon_singleton, Submodule.mem_bot]
  -- Build the D-module QuotMod P and kill its finitely generated torsion
  let A_P : Submodule Λ (CommMod G) := Submodule.torsionBySet Λ (CommMod G) (P : Set Λ)
  have ha₁_mem : a₁ ∈ A_P := (Submodule.mem_torsionBySet_iff _ _).mpr fun ⟨p, hp⟩ ↦
    (ha₁_ann p).mpr hp
  let _ : IsNoetherianRing D :=
    isNoetherianRing_of_surjective Λ D (Ideal.Quotient.mk P) Ideal.Quotient.mk_surjective
  let _ : Module.Finite D (QuotMod P) := by
    have hAP_fg : A_P.FG := IsNoetherian.noetherian A_P
    obtain ⟨F_AP, hF_AP⟩ := hAP_fg
    have hx_mem : ∀ x ∈ F_AP, x ∈ A_P := fun x hx ↦ hF_AP ▸ Submodule.subset_span hx
    rw [Module.finite_def]
    refine ⟨F_AP.attach.image fun x ↦ (⟨⟨x.1, hx_mem x.1 x.2⟩⟩ : QuotMod P), ?_⟩
    rw [eq_top_iff]
    intro y _
    have hy_span : y.val.1 ∈ Submodule.span Λ (F_AP : Set (CommMod G)) := hF_AP ▸ y.val.2
    obtain ⟨c, _, hc⟩ := Submodule.mem_span_finset.mp hy_span
    have hy_eq : y = ∑ x ∈ F_AP.attach,
        (Ideal.Quotient.mk P (c x.1)) • (⟨⟨x.1, hx_mem x.1 x.2⟩⟩ : QuotMod P) := by
      apply QuotMod.ext
      apply Subtype.ext
      rw [QuotMod.sum_val, ← hc, ← Finset.sum_attach F_AP (fun z ↦ c z • z)]
      change (∑ x ∈ F_AP.attach, ((Ideal.Quotient.mk P (c x.1) •
        (⟨⟨x.1, hx_mem x.1 x.2⟩⟩ : QuotMod P)).val : A_P) : CommMod G) = _
      rw [Submodule.coe_sum]
    rw [hy_eq]
    exact Submodule.sum_mem _ fun x _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span
        (Finset.mem_image_of_mem _ (Finset.mem_attach _ x)))
  let Tor : Submodule D (QuotMod P) := Submodule.torsion D (QuotMod P)
  have hTor_fg : Tor.FG := IsNoetherian.noetherian Tor
  obtain ⟨F_tor, hF_tor⟩ := hTor_fg
  have htor_ann : ∀ x : QuotMod P, x ∈ F_tor → ∃ d : D, d ≠ 0 ∧ d • x = 0 := fun x hx ↦ by
    have hxTor : x ∈ Tor := hF_tor ▸ Submodule.subset_span hx
    obtain ⟨⟨d, hd⟩, hdx⟩ := (Submodule.mem_torsion_iff x).mp hxTor
    exact ⟨d, nonZeroDivisors.ne_zero hd, hdx⟩
  choose ann hann0 hann_eq using fun x : {z // z ∈ F_tor} ↦ htor_ann x.1 x.2
  let d₀ : D := ∏ x ∈ F_tor.attach, ann x
  have hd₀ : d₀ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun x _ ↦ hann0 x
  have hd₀_kill : ∀ x ∈ Tor, d₀ • x = 0 := by
    have hle : Submodule.span D (F_tor : Set (QuotMod P)) ≤
        Submodule.torsionBy D (QuotMod P) d₀ := by
      rw [Submodule.span_le]
      intro x hx
      rw [SetLike.mem_coe, Submodule.mem_torsionBy_iff]
      have hsplit : d₀ = (∏ y ∈ F_tor.attach.erase ⟨x, hx⟩, ann y) * ann ⟨x, hx⟩ := by
        rw [mul_comm]
        exact (Finset.mul_prod_erase F_tor.attach ann (Finset.mem_attach _ ⟨x, hx⟩)).symm
      rw [hsplit, mul_smul, hann_eq ⟨x, hx⟩, smul_zero]
    intro x hx
    exact (Submodule.mem_torsionBy_iff d₀ x).mp (hle (hF_tor ▸ hx))
  obtain ⟨r₀, hr₀⟩ := Ideal.Quotient.mk_surjective d₀
  -- Torsion-free nonzero finitely generated D-module M_sub := d₀ • QuotMod P
  let M_sub : Submodule D (QuotMod P) := (LinearMap.lsmul D (QuotMod P) d₀).range
  let _ : Module.Finite D M_sub := Module.Finite.range _
  let _ : Nontrivial M_sub := by
    refine ⟨⟨⟨d₀ • ⟨⟨a₁, ha₁_mem⟩⟩, ⟨⟨⟨a₁, ha₁_mem⟩⟩, rfl⟩⟩, 0, fun h0 ↦ ?_⟩⟩
    have h1 : d₀ • (⟨⟨a₁, ha₁_mem⟩⟩ : QuotMod P) = 0 := congrArg Subtype.val h0
    have h2 : r₀ • a₁ = 0 := by
      have hval := congrArg (fun z : QuotMod P ↦ z.val.1) h1
      rw [← hr₀, QuotMod.mk_smul] at hval
      exact hval
    have hr₀P : r₀ ∈ P := (ha₁_ann r₀).mp h2
    exact hd₀ (by rw [← hr₀]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hr₀P)
  let _ : Module.IsTorsionFree D M_sub := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]
    rintro d ⟨_, ⟨a, rfl⟩⟩ hda
    by_cases hd0 : d = 0
    · exact Or.inl hd0
    · right
      apply Subtype.ext
      have hprod0 : (d * d₀) • a = 0 := by
        rw [mul_smul]
        exact congrArg Subtype.val hda
      have haTor : a ∈ Tor := (Submodule.mem_torsion_iff a).mpr
        ⟨⟨d * d₀, mem_nonZeroDivisors_of_ne_zero (mul_ne_zero hd0 hd₀)⟩, hprod0⟩
      exact hd₀_kill a haTor
  -- Embed e : M_sub → G and verify conjugation
  let e : M_sub → G := fun m ↦ (m.1.val.1.val : G)
  have he_inj : Function.Injective e := fun m₁ m₂ hm ↦
    Subtype.ext (QuotMod.ext (Subtype.ext (CommMod.ext_val hm)))
  have he_add : ∀ x y : M_sub, e (x + y) = e x * e y := fun _ _ ↦ rfl
  have hconj : ∀ (x : G) (m : M_sub), x * e m * x⁻¹ = e (((π x).1 : D) • m) := by
    intro x m
    change x * (m.1.val.1.val : G) * x⁻¹ =
      (((Ideal.Quotient.mk P
        (MonoidAlgebra.single (Group.Abelianization.of x) (1 : ℤ)) • m.1).val.1 :
        CommMod G).val : G)
    rw [QuotMod.mk_smul]
    exact (single_one_smul_commMod x m.1.val.1).symm
  -- FO-definability of Set.range e in G using a finite generating set FP of P and r₀
  obtain ⟨FP, hFP⟩ := IsNoetherian.noetherian P
  choose liftQ hliftQ using fun q : Group.Abelianization G ↦ QuotientGroup.mk_surjective q
  let Qsupp : Finset (Group.Abelianization G) :=
    r₀.coeff.support ∪ FP.biUnion (fun p ↦ p.coeff.support)
  let Param : Set G := liftQ '' (Qsupp : Set (Group.Abelianization G))
  have hr₀_param : ∀ q ∈ r₀.coeff.support, liftQ q ∈ Param := fun q hq ↦
    ⟨q, Finset.mem_coe.mpr (Finset.mem_union_left _ hq), rfl⟩
  have hp_param : ∀ p : {z // z ∈ FP}, ∀ q ∈ p.1.coeff.support, liftQ q ∈ Param := fun p q hq ↦
    ⟨q, Finset.mem_coe.mpr (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨p.1, p.2, hq⟩)), rfl⟩
  let varA : Language.group[[Param]].Term (Fin 1 ⊕ Unit) := Term.var (Sum.inr ())
  let varY : Language.group[[Param]].Term (Fin 1 ⊕ Unit) := Term.var (Sum.inl 0)
  let φM : Language.group[[Param]].Formula (Fin 1) :=
    (substGroupFormula1 (commWidthFormula (A := Param) (r * r + r)) varA ⊓
      (Formula.iInf fun p : {z // z ∈ FP} ↦
        Term.equal (actGroupTerm liftQ p.1 (hp_param p) varA) 1) ⊓
      Term.equal varY (actGroupTerm liftQ r₀ hr₀_param varA)).iExs Unit
  have hφM : ∀ v : Fin 1 → G, φM.Realize v ↔ v 0 ∈ Set.range e := by
    intro v
    simp only [φM, Formula.realize_iExs, Formula.realize_inf, Formula.realize_iInf,
      realize_substGroupFormula1_iff, realize_commWidthFormula hgenG,
      Formula.realize_equal, Term.realize_var, Sum.elim_inr, Sum.elim_inl,
      TauCeti.Group.realize_coeff_one, varA, varY]
    constructor
    · rintro ⟨w, ⟨⟨ha_comm, hall⟩, hvy⟩⟩
      let a : CommMod G := ⟨⟨w (), ha_comm⟩⟩
      have ha_AP : a ∈ A_P := by
        have hle : Ideal.span (FP : Set Λ) ≤ Submodule.colon ⊥ {a} := by
          rw [Ideal.span_le]
          intro p hp
          rw [SetLike.mem_coe, Submodule.mem_colon_singleton, Submodule.mem_bot]
          have h1 := hall ⟨p, hp⟩
          rw [realize_actGroupTerm liftQ hliftQ p (hp_param ⟨p, hp⟩) varA (Sum.elim v w) a rfl]
            at h1
          exact CommMod.ext_val h1
        refine (Submodule.mem_torsionBySet_iff _ _).mpr fun ⟨p, hp⟩ ↦ ?_
        rw [← hFP] at hp
        exact (Submodule.mem_bot Λ).mp ((Submodule.mem_colon_singleton).mp (hle hp))
      refine ⟨⟨d₀ • ⟨⟨a, ha_AP⟩⟩, ⟨⟨⟨a, ha_AP⟩⟩, rfl⟩⟩, ?_⟩
      rw [hvy, realize_actGroupTerm liftQ hliftQ r₀ hr₀_param varA (Sum.elim v w) a rfl]
      simp only [e, ← hr₀]
      rfl
    · rintro ⟨⟨_, ⟨⟨⟨a, ha_AP⟩⟩, rfl⟩⟩, hev⟩
      refine ⟨fun _ ↦ (a.val : G), ⟨⟨a.val.2, fun ⟨p, hp⟩ ↦ ?_⟩, ?_⟩⟩
      · rw [realize_actGroupTerm liftQ hliftQ p (hp_param ⟨p, hp⟩) varA
          (Sum.elim v (fun _ ↦ (a.val : G))) a rfl]
        have hpP : p ∈ P := hFP ▸ Ideal.subset_span hp
        have h0 : p • a = 0 := (Submodule.mem_torsionBySet_iff _ _).mp ha_AP ⟨p, hpP⟩
        rw [h0]; rfl
      · rw [realize_actGroupTerm liftQ hliftQ r₀ hr₀_param varA
          (Sum.elim v (fun _ ↦ (a.val : G))) a rfl, ← hev]
        simp only [e, LinearMap.lsmul_apply, ← hr₀]
        rfl
  exact interpretable_int_of_definable_module_action T s₀ hs₀_sub hs₀_gen e he_inj he_add
    π hπ_surj hconj Param φM hφM

end CommModSetup

/-- **Noskov's Theorem for Finitely Generated Metabelian Groups**: every finitely generated group
`G` with abelian commutator subgroup (`IsMulCommutative (commutator G)`) that is not virtually
abelian interprets `(Language.ring, ℤ)` with parameters in `(Language.group, G)`. -/
theorem interpretable_int_of_fg_metabelian {G : Type*} [Group G] [Group.FG G]
    [IsMulCommutative (commutator G)] (hva : ¬ Group.IsVirtuallyAbelian G) :
    Interpretable Language.ring ℤ Language.group G := by
  classical
  obtain ⟨S, hS⟩ := Group.exists_of_isMulFG G
  let r := S.card
  let g : Fin r → G := fun i ↦ (S.equivFin.symm i).1
  have hgenG : Subgroup.closure (Set.range g) = ⊤ := by
    have hset : Set.range g = (S : Set G) := by
      ext x
      simp only [Set.mem_range, Finset.mem_coe, g]
      exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (S.equivFin.symm i).2,
        fun hx ↦ ⟨S.equivFin ⟨x, hx⟩, by simp⟩⟩
    rw [hset, hS]
  have hnoeth : IsNoetherianRing (MonoidAlgebra ℤ (Group.Abelianization G)) :=
    isNoetherianRing_monoidAlgebra_of_generators hgenG
  have hfin : Module.Finite (MonoidAlgebra ℤ (Group.Abelianization G)) (CommMod G) := by
    rw [Module.finite_def]
    let bc : Fin r × Fin r → CommMod G := fun p ↦
      ⟨⟨⁅g p.1, g p.2⁆, Subgroup.commutator_mem_commutator trivial trivial⟩⟩
    refine ⟨Finset.univ.image bc, ?_⟩
    have hset : ((Finset.univ.image bc : Finset (CommMod G)) : Set (CommMod G)) = Set.range bc := by
      ext z; simp
    rw [hset]
    exact commMod_span_basic_commutators hgenG
  by_cases hcase : ∀ P ∈ (Module.annihilator (MonoidAlgebra ℤ (Group.Abelianization G))
      (CommMod G)).minimalPrimes, Finite (unitMapOfPrime (G := G) P).range
  · exact metabelian_case1_virtuallyNilpotent hnoeth hva hcase
  · have hexP : ∃ P ∈ (Module.annihilator (MonoidAlgebra ℤ (Group.Abelianization G))
        (CommMod G)).minimalPrimes, Infinite (unitMapOfPrime (G := G) P).range := by
      by_contra hnone
      exact hcase fun P hP ↦ not_infinite_iff_finite.mp fun hinf ↦ hnone ⟨P, hP, hinf⟩
    obtain ⟨P, hP_min, hT_inf⟩ := hexP
    exact metabelian_case2_moduleAction g hgenG hnoeth hfin P hP_min hT_inf

end Group
