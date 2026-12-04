/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Growth.Basic
public import PaperLib.GroupTheory.Solvable.DerivedLength
public import PaperLib.NumberTheory.ArithmeticInterpretability.FinitelyGenerated
public import TauCeti.GroupTheory.SpecificGroups.Affine.Basic

import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.LocalRing.Module
import PaperLib.GroupTheory.Growth.VirtualNilpotence

/-!
# Affine Representations of Finitely Generated Metabelian Groups (Groves–Breuillard Theorem)

This module proves the Groves (1978) / Breuillard (2007) affine representation theorem for finitely
generated metabelian groups that are not virtually nilpotent, using the explicit commutator-cocycle
construction over the residue field of a minimal prime ideal of the annihilator of `[G, G]` over
`ℤ[G^ab]`. All results are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

- `Group.CommutatorModule`, `Group.CommutatorModule.mkComm`,
  `Group.instAddCommGroupCommutatorModule`, `Group.CommutatorModule.actRingHom`,
  `Group.instModuleCommutatorModule`: additive `MonoidAlgebra ℤ (Abelianization G)`-module
  structure on `[G, G]` for a metabelian group via conjugation.
- `Group.unitMapOfPrime`: canonical unit homomorphism `G^ab →* (ℤ[G^ab] ⧸ P)ˣ` attached to an
  ideal `P`.
- `Group.characterOfPrime`: multiplicative character `G →* P.ResidueFieldˣ` induced by a prime
  ideal `P` of `ℤ[G^ab]`.
- `Group.grovesCocycle`, `Group.grovesAffineHom`: explicit Groves translation 1-cocycle and
  associated affine homomorphism `G →* TauCeti.AffineGroup K`.

## Main results

- `Group.CommutatorModule.single_smul_val`, `Group.CommutatorModule.single_one_smul_val`,
  `Group.CommutatorModule.mkComm_right_eq_one_sub_single_smul`,
  `Group.CommutatorModule.mkComm_mul_left`: conjugation action, commutator, and cocycle
  identities in `CommutatorModule G`.
- `Group.isNoetherianRing_monoidAlgebra_abelianization`,
  `Group.isFinitelyGeneratedRing_monoidAlgebra_abelianization`,
  `Group.moduleFinite_commutatorModule`: Noetherianity and finite generation of `ℤ[G^ab]`, and
  finite generation of `CommutatorModule G` over `ℤ[G^ab]`.
- `Group.isVirtuallyNilpotent_of_forall_minimalPrimes_finite_unitRange`: minimal-prime virtual
  nilpotency criterion for finitely generated metabelian groups.
- `Group.exists_ne_zero_linearMap_residueField`,
  `Group.field_fg_residueField_monoidAlgebra_abelianization`: existence of a nonzero equivariant
  linear functional into `P.ResidueField` (a finitely generated field) at any prime `P` containing
  the annihilator of a finitely generated module.
- `Group.exists_not_isOfFinOrder_of_fg_infinite`,
  `Group.not_isMulCommutative_of_mem_affineGroup`,
  `Group.not_isVirtuallyNilpotent_of_mem_affineGroup`: infinite-order linear element criterion and
  non-commutativity / non-virtual-nilpotency of affine subgroups.
- `Group.exists_affineGroup_hom_of_fg_isMetabelian_not_isVirtuallyNilpotent`,
  `Group.exists_affineGroup_hom_of_fg_isMetabelian_hasExponentialGrowth`,
  `BaumslagSolitarOne.isMetabelian`,
  `Group.exists_nontrivial_fg_isMetabelian_not_isVirtuallyNilpotent_affine`: headline
  Groves–Breuillard theorem, exponential-growth specialization, and concrete witness on
  `BaumslagSolitarOne 2`.

## References

- J. R. J. Groves, *Soluble groups with every proper quotient polycyclic*, Illinois J. Math.
  **22** (1978), 90–95, `doi:10.1215/ijm/1256048838`.
- E. Breuillard, *On uniform exponential growth for solvable groups*, Pure Appl. Math. Q.
  **3** (2007), no. 4, 949–967, `doi:10.4310/pamq.2007.v3.n4.a4`, `arXiv:math/0602076`.
- J. C. Lennox and D. J. S. Robinson, *The Theory of Infinite Soluble Groups*, Oxford Univ.
  Press, 2004, `ISBN 978-0-19-850728-4`, `doi:10.1093/acprof:oso/9780198507284.001.0001`.
- D. Segal, *Polycyclic Groups*, Cambridge Univ. Press, 1983, `ISBN 978-0-521-24146-5`,
  `doi:10.1017/cbo9780511565953`.
-/

public section

open scoped commutatorElement TensorProduct

namespace Group

/-! ### 1. Public `ℤ[G^ab]`-Module Structure on `[G, G]` -/

section CommutatorModuleBasic

/-- Additive wrapper around the commutator subgroup `commutator G` of a group `G`, carrying a
`MonoidAlgebra ℤ (Abelianization G)`-module structure via conjugation when `G` is metabelian. -/
@[ext]
structure CommutatorModule (G : Type*) [Group G] where
  /-- The underlying element of the commutator subgroup `commutator G`. -/
  val : _root_.commutator G

variable {G : Type*} [Group G]

/-- Extensionality for `CommutatorModule G` via equality in the ambient group `G`. -/
theorem CommutatorModule.ext_val {a b : CommutatorModule G} (h : (a.val : G) = (b.val : G)) :
    a = b :=
  CommutatorModule.ext (Subtype.ext h)

/-- Canonical element of `CommutatorModule G` represented by a commutator `⁅x, y⁆`. -/
@[expose]
def CommutatorModule.mkComm (x y : G) : CommutatorModule G :=
  ⟨⟨⁅x, y⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)⟩⟩

/-- Definitional expansion of `CommutatorModule.mkComm`. -/
theorem CommutatorModule.mkComm_def (x y : G) :
    CommutatorModule.mkComm x y =
      ⟨⟨⁅x, y⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)⟩⟩ :=
  rfl

/-- Coercion of `CommutatorModule.mkComm x y` to `G` equals the commutator `⁅x, y⁆`. -/
@[simp, grind =]
theorem CommutatorModule.mkComm_val (x y : G) :
    ((CommutatorModule.mkComm x y).val : G) = ⁅x, y⁆ := rfl

end CommutatorModuleBasic

section CommutatorModuleAction

variable {G : Type*} [Group G] [Group.IsMetabelian G]

/-- Additive commutative group structure on `CommutatorModule G` for a metabelian group `G`,
induced by the commutative multiplication on `commutator G`. -/
instance instAddCommGroupCommutatorModule : AddCommGroup (CommutatorModule G) where
  add a b := ⟨a.val * b.val⟩
  add_assoc a b c := CommutatorModule.ext (mul_assoc a.val b.val c.val)
  zero := ⟨1⟩
  zero_add a := CommutatorModule.ext (one_mul a.val)
  add_zero a := CommutatorModule.ext (mul_one a.val)
  nsmul n a := ⟨a.val ^ n⟩
  nsmul_zero a := CommutatorModule.ext (pow_zero a.val)
  nsmul_succ n a := CommutatorModule.ext (pow_succ a.val n)
  neg a := ⟨a.val⁻¹⟩
  zsmul z a := ⟨a.val ^ z⟩
  zsmul_zero' a := CommutatorModule.ext (zpow_zero a.val)
  zsmul_succ' n a := CommutatorModule.ext <| by
    change a.val ^ ((n.succ : ℕ) : ℤ) = a.val ^ (n : ℤ) * a.val; rw [Nat.cast_succ, zpow_add_one]
  zsmul_neg' n a := CommutatorModule.ext <| by
    change a.val ^ Int.negSucc n = (a.val ^ ((n.succ : ℕ) : ℤ))⁻¹; rw [zpow_negSucc, zpow_natCast]
  neg_add_cancel a := CommutatorModule.ext (inv_mul_cancel a.val)
  add_comm a b := CommutatorModule.ext (mul_comm' a.val b.val)

/-- Coercion of `0 : CommutatorModule G` to `G` equals `1`. -/
@[simp, grind =]
theorem CommutatorModule.zero_val : ((0 : CommutatorModule G).val : G) = 1 := rfl

/-- Coercion of `(a + b : CommutatorModule G)` to `G` equals `(a.val : G) * (b.val : G)`. -/
@[simp, grind =]
theorem CommutatorModule.add_val (a b : CommutatorModule G) :
    ((a + b).val : G) = (a.val : G) * (b.val : G) := rfl

/-- Coercion of `(-a : CommutatorModule G)` to `G` equals `(a.val : G)⁻¹`. -/
@[simp, grind =]
theorem CommutatorModule.neg_val (a : CommutatorModule G) :
    ((-a).val : G) = (a.val : G)⁻¹ := rfl

/-- Coercion of `(a - b : CommutatorModule G)` to `G` equals `(a.val : G) * (b.val : G)⁻¹`. -/
@[simp, grind =]
theorem CommutatorModule.sub_val (a b : CommutatorModule G) :
    ((a - b).val : G) = (a.val : G) * (b.val : G)⁻¹ := by
  rw [sub_eq_add_neg, CommutatorModule.add_val, CommutatorModule.neg_val]

/-- Coercion of `(n • a : CommutatorModule G)` (`n : ℕ`) to `G` equals `(a.val : G) ^ n`. -/
@[simp, grind =]
theorem CommutatorModule.nsmul_val (n : ℕ) (a : CommutatorModule G) :
    ((n • a).val : G) = (a.val : G) ^ n :=
  Subgroup.coe_pow (_root_.commutator G) a.val n

/-- Coercion of `(n • a : CommutatorModule G)` (`n : ℤ`) to `G` equals `(a.val : G) ^ n`. -/
@[simp, grind =]
theorem CommutatorModule.zsmul_val (n : ℤ) (a : CommutatorModule G) :
    ((n • a).val : G) = (a.val : G) ^ n :=
  Subgroup.coe_zpow (_root_.commutator G) a.val n

/-- Action ring homomorphism `MonoidAlgebra ℤ (Abelianization G) →+* Module.End ℤ _`
extending left conjugation on `commutator G`. -/
@[expose]
noncomputable def CommutatorModule.actRingHom :
    MonoidAlgebra ℤ (Group.Abelianization G) →+* Module.End ℤ (CommutatorModule G) :=
  let conjLinear (g : G) : CommutatorModule G →ₗ[ℤ] CommutatorModule G :=
    { toFun := fun a ↦ ⟨⟨g * (a.val : G) * g⁻¹,
        (Subgroup.commutator_normal (G := G) ⊤ ⊤).conj_mem (a.val : G) a.val.2 g⟩⟩
      map_add' := fun _ _ ↦ CommutatorModule.ext_val <| by
        simp only [CommutatorModule.add_val]; group
      map_smul' := fun n a ↦ CommutatorModule.ext_val <| by
        simp only [CommutatorModule.zsmul_val, conj_zpow]; rfl }
  let conjUnitsHom : G →* (Module.End ℤ (CommutatorModule G))ˣ :=
    { toFun := fun g ↦
        { val := conjLinear g
          inv := conjLinear g⁻¹
          val_inv := by ext a; change g * (g⁻¹ * (a.val : G) * g⁻¹⁻¹) * g⁻¹ = (a.val : G); group
          inv_val := by ext a; change g⁻¹ * (g * (a.val : G) * g⁻¹) * g⁻¹⁻¹ = (a.val : G); group }
      map_one' := Units.ext (by ext a; change 1 * (a.val : G) * 1⁻¹ = (a.val : G); group)
      map_mul' := fun g h ↦ Units.ext (by
        ext a; change g * h * (a.val : G) * (g * h)⁻¹ = g * (h * (a.val : G) * h⁻¹) * g⁻¹; group) }
  (MonoidAlgebra.lift ℤ (Module.End ℤ (CommutatorModule G)) (Group.Abelianization G)
    ((Units.coeHom _).comp (QuotientGroup.lift (_root_.commutator G) conjUnitsHom fun c hc ↦ by
      rw [MonoidHom.mem_ker]; apply Units.ext; ext a
      have hc_comm : c * (a.val : G) = (a.val : G) * c :=
        congrArg Subtype.val (mul_comm' (⟨c, hc⟩ : _root_.commutator G) a.val)
      change c * (a.val : G) * c⁻¹ = (a.val : G)
      rw [hc_comm, mul_inv_cancel_right]))).toRingHom

/-- The canonical `MonoidAlgebra ℤ (Abelianization G)`-module structure on `CommutatorModule G`
for a metabelian group `G`, where `MonoidAlgebra.single (Abelianization.of g) 1` acts by left
conjugation `a ↦ g * a * g⁻¹`. -/
noncomputable instance instModuleCommutatorModule :
    Module (MonoidAlgebra ℤ (Group.Abelianization G)) (CommutatorModule G) :=
  Module.compHom (CommutatorModule G) CommutatorModule.actRingHom

/-- Scalar multiplication by `MonoidAlgebra.single (Abelianization.of g) n` raises the
`g`-conjugate of `a` to the `n`-th power. -/
@[simp, grind =]
theorem CommutatorModule.single_smul_val (g : G) (n : ℤ) (a : CommutatorModule G) :
    ((MonoidAlgebra.single (Group.Abelianization.of g) n • a).val : G) =
      (g * (a.val : G) * g⁻¹) ^ n := by
  change ((CommutatorModule.actRingHom
      (MonoidAlgebra.single (Group.Abelianization.of g) n) a).val : G) = _
  simp only [CommutatorModule.actRingHom, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    MonoidAlgebra.lift_single, LinearMap.smul_apply, CommutatorModule.zsmul_val]
  rfl

/-- Scalar multiplication by `MonoidAlgebra.single (Abelianization.of g) 1` acts on
`CommutatorModule G` by left conjugation `g * a * g⁻¹`. -/
theorem CommutatorModule.single_one_smul_val (g : G) (a : CommutatorModule G) :
    ((MonoidAlgebra.single (Group.Abelianization.of g) (1 : ℤ) • a).val : G) =
      g * (a.val : G) * g⁻¹ := by
  rw [CommutatorModule.single_smul_val, zpow_one]

/-- Commutator-action identity `⁅a, g⁆ = (1 - [g]) • a` in `CommutatorModule G`. -/
theorem CommutatorModule.mkComm_right_eq_one_sub_single_smul (a : CommutatorModule G) (g : G) :
    CommutatorModule.mkComm (a.val : G) g =
      (1 - MonoidAlgebra.single (Group.Abelianization.of g) (1 : ℤ)) • a := by
  apply CommutatorModule.ext_val
  rw [sub_smul, one_smul, CommutatorModule.sub_val, CommutatorModule.single_one_smul_val,
    CommutatorModule.mkComm_val, commutatorElement_def]
  group

/-- Cocycle identity `⁅g * h, g₀⁆ = [g] • ⁅h, g₀⁆ + ⁅g, g₀⁆` in `CommutatorModule G`. -/
theorem CommutatorModule.mkComm_mul_left (g h g₀ : G) :
    CommutatorModule.mkComm (g * h) g₀ =
      MonoidAlgebra.single (Group.Abelianization.of g) (1 : ℤ) • CommutatorModule.mkComm h g₀ +
        CommutatorModule.mkComm g g₀ := by
  apply CommutatorModule.ext_val
  rw [CommutatorModule.add_val, CommutatorModule.single_one_smul_val]
  simp only [CommutatorModule.mkComm_val, commutatorElement_def]
  group

end CommutatorModuleAction

section GroupRingFiniteness

private noncomputable def groupRingEval {G : Type*} [Group G] {r : ℕ} (g : Fin r → G) :
    MvPolynomial (Fin r ⊕ Fin r) ℤ →+* MonoidAlgebra ℤ (Group.Abelianization G) :=
  MvPolynomial.eval₂Hom (Int.castRingHom _)
    (Sum.elim (fun i ↦ MonoidAlgebra.single (Group.Abelianization.of (g i)) 1)
      (fun i ↦ MonoidAlgebra.single (Group.Abelianization.of (g i))⁻¹ 1))

private lemma groupRingEval_surjective {G : Type*} [Group G] {r : ℕ} {g : Fin r → G}
    (hgen : Subgroup.closure (Set.range g) = ⊤) : Function.Surjective (groupRingEval g) := by
  classical
  let ev := groupRingEval g
  have hQ_sub : ∀ x : Group.Abelianization G, MonoidAlgebra.single x (1 : ℤ) ∈ ev.range := by
    let K : Subgroup (Group.Abelianization G) :=
      { carrier := {x | MonoidAlgebra.single x (1 : ℤ) ∈ ev.range ∧
          MonoidAlgebra.single x⁻¹ (1 : ℤ) ∈ ev.range}
        one_mem' := ⟨⟨1, by rw [map_one]; exact MonoidAlgebra.one_def.symm⟩,
          ⟨1, by rw [inv_one, map_one]; exact MonoidAlgebra.one_def.symm⟩⟩
        mul_mem' := fun ⟨⟨pa, hpa⟩, ⟨pa', hpa'⟩⟩ ⟨⟨pb, hpb⟩, ⟨pb', hpb'⟩⟩ ↦
          ⟨⟨pa * pb, by rw [map_mul, hpa, hpb, MonoidAlgebra.single_mul_single, one_mul]⟩,
           ⟨pb' * pa', by
             rw [mul_inv_rev, map_mul, hpb', hpa', MonoidAlgebra.single_mul_single, one_mul]⟩⟩
        inv_mem' := fun ⟨ha, ha'⟩ ↦ ⟨ha', by rwa [inv_inv]⟩ }
    have hK_top : K = ⊤ := eq_top_iff.mpr fun x _ ↦ by
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
      have hcomap : Subgroup.closure (Set.range g) ≤ K.comap Group.Abelianization.of := by
        rw [Subgroup.closure_le]; rintro _ ⟨i, rfl⟩
        exact ⟨⟨MvPolynomial.X (Sum.inl i), by simp [ev, groupRingEval]⟩,
          ⟨MvPolynomial.X (Sum.inr i), by simp [ev, groupRingEval]⟩⟩
      exact hcomap (hgen ▸ trivial)
    exact fun x ↦ (hK_top ▸ Subgroup.mem_top x : x ∈ K).1
  intro f; change f ∈ ev.range
  rw [← MonoidAlgebra.sum_coeff_single f]
  refine Subring.sum_mem ev.range fun x _ ↦ ?_
  have h1 : MonoidAlgebra.single x (f.coeff x) =
      ((f.coeff x : ℤ) : MonoidAlgebra ℤ (Group.Abelianization G)) *
        MonoidAlgebra.single x (1 : ℤ) := by
    rw [← zsmul_eq_mul, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  rw [h1]
  exact Subring.mul_mem ev.range ⟨Int.cast (f.coeff x), map_intCast ev (f.coeff x)⟩ (hQ_sub x)

private lemma exists_fin_generators (G : Type*) [Group G] [Group.FG G] :
    ∃ (r : ℕ) (g : Fin r → G), Subgroup.closure (Set.range g) = ⊤ := by
  classical
  obtain ⟨S, hS⟩ := Group.exists_of_isMulFG G
  refine ⟨S.card, fun i ↦ (S.equivFin.symm i).1, ?_⟩
  have hset : Set.range (fun i : Fin S.card ↦ (S.equivFin.symm i).1) = (S : Set G) := by
    ext x; simp only [Set.mem_range, Finset.mem_coe]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (S.equivFin.symm i).2, fun hx ↦ ⟨S.equivFin ⟨x, hx⟩, by simp⟩⟩
  rw [hset, hS]

/-- For a finitely generated group `G`, the integral group ring `MonoidAlgebra ℤ (Abelianization G)`
is Noetherian. -/
theorem isNoetherianRing_monoidAlgebra_abelianization (G : Type*) [Group G] [Group.FG G] :
    IsNoetherianRing (MonoidAlgebra ℤ (Group.Abelianization G)) := by
  obtain ⟨_, g, hgen⟩ := exists_fin_generators G
  exact isNoetherianRing_of_surjective (MvPolynomial _ ℤ) _ (groupRingEval g)
    (groupRingEval_surjective hgen)

private lemma isFinitelyGeneratedRing_mvPolynomial_int (σ : Type*) [Finite σ] :
    IsFinitelyGeneratedRing (MvPolynomial σ ℤ) := by
  classical
  have : Fintype σ := Fintype.ofFinite σ
  refine ⟨Finset.univ.image MvPolynomial.X, top_unique fun p _ ↦ ?_⟩
  refine MvPolynomial.induction_on p (fun a ↦ ?_) (fun _ _ hp hq ↦ Subring.add_mem _ hp hq)
    (fun _ i hp ↦ Subring.mul_mem _ hp (Subring.subset_closure
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i)))))
  simpa only [eq_intCast] using intCast_mem _ a

/-- For a finitely generated group `G`, the integral group ring `MonoidAlgebra ℤ (Abelianization G)`
is finitely generated as a ring. -/
theorem isFinitelyGeneratedRing_monoidAlgebra_abelianization (G : Type*) [Group G] [Group.FG G] :
    IsFinitelyGeneratedRing (MonoidAlgebra ℤ (Group.Abelianization G)) := by
  obtain ⟨_, g, hgen⟩ := exists_fin_generators G
  exact (isFinitelyGeneratedRing_mvPolynomial_int _).of_surjective (groupRingEval g)
    (groupRingEval_surjective hgen)

private lemma commutatorModule_span_basic_commutators {G : Type*} [Group G] [Group.IsMetabelian G]
    {r : ℕ} {g : Fin r → G} (hgen : Subgroup.closure (Set.range g) = ⊤) :
    Submodule.span (MonoidAlgebra ℤ (Group.Abelianization G))
      (Set.range fun p : Fin r × Fin r ↦ CommutatorModule.mkComm (g p.1) (g p.2)) = ⊤ := by
  -- Step 1: View the submodule spanned by basic commutators as a normal subgroup `N ≤ [G, G]`.
  let K : Submodule (MonoidAlgebra ℤ (Group.Abelianization G)) (CommutatorModule G) :=
    Submodule.span _ (Set.range fun p : Fin r × Fin r ↦ CommutatorModule.mkComm (g p.1) (g p.2))
  let N : Subgroup G :=
    { carrier := {x : G | ∃ hx : x ∈ _root_.commutator G, (⟨⟨x, hx⟩⟩ : CommutatorModule G) ∈ K}
      one_mem' := ⟨(_root_.commutator G).one_mem, K.zero_mem⟩
      mul_mem' := fun ⟨ha, hKa⟩ ⟨hb, hKb⟩ ↦
        ⟨(_root_.commutator G).mul_mem ha hb, K.add_mem hKa hKb⟩
      inv_mem' := fun ⟨ha, hKa⟩ ↦ ⟨(_root_.commutator G).inv_mem ha, K.neg_mem hKa⟩ }
  have hN_normal : N.Normal := ⟨fun x ⟨hx, hKx⟩ y ↦ by
    refine ⟨(Subgroup.commutator_normal (G := G) ⊤ ⊤).conj_mem x hx y, ?_⟩
    have hsmul := K.smul_mem (MonoidAlgebra.single (Group.Abelianization.of y) (1 : ℤ)) hKx
    have heq : MonoidAlgebra.single (Group.Abelianization.of y) (1 : ℤ) •
        (⟨⟨x, hx⟩⟩ : CommutatorModule G) =
        ⟨⟨y * x * y⁻¹, (Subgroup.commutator_normal (G := G) ⊤ ⊤).conj_mem x hx y⟩⟩ :=
      CommutatorModule.ext_val (CommutatorModule.single_one_smul_val y ⟨⟨x, hx⟩⟩)
    rwa [heq] at hsmul⟩
  -- Step 2: Show the quotient `G ⧸ N` is abelian because its generators pairwise commute.
  have hQ_comm : ∀ x y : G ⧸ N, x * y = y * x := by
    have hgenQ : Subgroup.closure (Set.range fun i : Fin r ↦ (g i : G ⧸ N)) = ⊤ :=
      eq_top_iff.mpr fun x _ ↦ by
        obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
        have hcomap : Subgroup.closure (Set.range g) ≤
            (Subgroup.closure (Set.range fun i : Fin r ↦ (g i : G ⧸ N))).comap
              (QuotientGroup.mk' N) := by
          rw [Subgroup.closure_le]; rintro _ ⟨i, rfl⟩; exact Subgroup.subset_closure ⟨i, rfl⟩
        exact hcomap (hgen ▸ trivial)
    have hpair : ∀ i j : Fin r, (g i : G ⧸ N) * (g j : G ⧸ N) = (g j : G ⧸ N) * (g i : G ⧸ N) := by
      intro i j
      have hq1 : (QuotientGroup.mk' N) ⁅g i, g j⁆ = 1 := (QuotientGroup.eq_one_iff _).mpr
        ⟨Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _),
          Submodule.subset_span ⟨(i, j), rfl⟩⟩
      rwa [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm] at hq1
    have hcent_i : ∀ i : Fin r, ∀ y : G ⧸ N, y * (g i : G ⧸ N) = (g i : G ⧸ N) * y := fun i y ↦ by
      have hle : Subgroup.closure (Set.range fun j : Fin r ↦ (g j : G ⧸ N)) ≤
          Subgroup.centralizer {(g i : G ⧸ N)} := by
        rw [Subgroup.closure_le]; rintro _ ⟨j, rfl⟩ _ hmem
        exact (Set.mem_singleton_iff.mp hmem) ▸ hpair i j
      exact (hle (hgenQ ▸ trivial) _ (Set.mem_singleton _)).symm
    intro x y
    have hle : Subgroup.closure (Set.range fun i : Fin r ↦ (g i : G ⧸ N)) ≤
        Subgroup.centralizer {y} := by
      rw [Subgroup.closure_le]; rintro _ ⟨i, rfl⟩ _ hmem
      exact (Set.mem_singleton_iff.mp hmem) ▸ hcent_i i y
    exact (hle (hgenQ ▸ trivial) _ (Set.mem_singleton _)).symm
  -- Step 3: Deduce `[G, G] ≤ N`, so `K = ⊤`.
  have hcomm_le : _root_.commutator G ≤ N := by
    rw [commutator_eq_closure, Subgroup.closure_le]; rintro _ ⟨x, y, rfl⟩
    rw [SetLike.mem_coe, ← QuotientGroup.eq_one_iff]
    change (QuotientGroup.mk' N) ⁅x, y⁆ = 1
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact hQ_comm (QuotientGroup.mk x) (QuotientGroup.mk y)
  exact eq_top_iff.mpr fun ⟨⟨_, hx⟩⟩ _ ↦ (hcomm_le hx).2

/-- For a finitely generated metabelian group `G`, `CommutatorModule G` is a finitely generated
module over `MonoidAlgebra ℤ (Abelianization G)`. -/
theorem moduleFinite_commutatorModule (G : Type*) [Group G] [Group.FG G] [Group.IsMetabelian G] :
    Module.Finite (MonoidAlgebra ℤ (Group.Abelianization G)) (CommutatorModule G) := by
  classical
  obtain ⟨r, g, hgen⟩ := exists_fin_generators G
  rw [Module.finite_def]
  let bc : Fin r × Fin r → CommutatorModule G := fun p ↦ CommutatorModule.mkComm (g p.1) (g p.2)
  refine ⟨Finset.univ.image bc, ?_⟩
  have hset : ((Finset.univ.image bc : Finset (CommutatorModule G)) : Set (CommutatorModule G)) =
      Set.range bc := by ext z; simp
  rw [hset]
  exact commutatorModule_span_basic_commutators hgen

/-- Canonical group homomorphism `Abelianization G →* (MonoidAlgebra ℤ (Abelianization G) ⧸ P)ˣ`
attached to an ideal `P` of `MonoidAlgebra ℤ (Abelianization G)`. -/
@[expose]
noncomputable def unitMapOfPrime (G : Type*) [Group G]
    (P : Ideal (MonoidAlgebra ℤ (Group.Abelianization G))) :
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

/-- Coercion of `unitMapOfPrime G P q` to the quotient ring `MonoidAlgebra ℤ (Abelianization G) ⧸ P`
is the residue class of `MonoidAlgebra.single q 1`. -/
@[simp, grind =]
theorem val_unitMapOfPrime (G : Type*) [Group G]
    (P : Ideal (MonoidAlgebra ℤ (Group.Abelianization G))) (q : Group.Abelianization G) :
    ((unitMapOfPrime G P q : (MonoidAlgebra ℤ (Group.Abelianization G) ⧸ P)ˣ) :
        MonoidAlgebra ℤ (Group.Abelianization G) ⧸ P) =
      Ideal.Quotient.mk P (MonoidAlgebra.single q (1 : ℤ)) := rfl

/-- Coercion of `(unitMapOfPrime G P q)⁻¹` to `MonoidAlgebra ℤ (Abelianization G) ⧸ P` is the
residue class of `MonoidAlgebra.single q⁻¹ 1`. -/
@[simp, grind =]
theorem val_inv_unitMapOfPrime (G : Type*) [Group G]
    (P : Ideal (MonoidAlgebra ℤ (Group.Abelianization G))) (q : Group.Abelianization G) :
    (((unitMapOfPrime G P q)⁻¹ : (MonoidAlgebra ℤ (Group.Abelianization G) ⧸ P)ˣ) :
        MonoidAlgebra ℤ (Group.Abelianization G) ⧸ P) =
      Ideal.Quotient.mk P (MonoidAlgebra.single q⁻¹ (1 : ℤ)) := rfl

end GroupRingFiniteness

/-! ### 2. Minimal-Prime Virtual-Nilpotency Criterion -/

section MinimalPrimeCriterion

/-- **Minimal-prime virtual-nilpotency criterion**: if `G` is a finitely generated metabelian group
such that the unit homomorphism `unitMapOfPrime G P` has finite image for every minimal prime `P`
of `Module.annihilator (MonoidAlgebra ℤ (Abelianization G)) (CommutatorModule G)`, then `G` is
virtually nilpotent. -/
theorem isVirtuallyNilpotent_of_forall_minimalPrimes_finite_unitRange
    {G : Type*} [Group G] [Group.FG G] [Group.IsMetabelian G]
    (hfin : ∀ P ∈ (Module.annihilator (MonoidAlgebra ℤ (Group.Abelianization G))
      (CommutatorModule G)).minimalPrimes, Finite (unitMapOfPrime G P).range) :
    Group.IsVirtuallyNilpotent G := by
  classical
  -- Step 1: Intersect kernels of `unitMapOfPrime G P` over the finitely many minimal primes `P`.
  let Λ := MonoidAlgebra ℤ (Group.Abelianization G)
  have : IsNoetherianRing Λ := isNoetherianRing_monoidAlgebra_abelianization G
  let I : Ideal Λ := Module.annihilator Λ (CommutatorModule G)
  have hmin_fin : I.minimalPrimes.Finite := Ideal.finite_minimalPrimes_of_isNoetherianRing Λ I
  let H_Q : Subgroup (Group.Abelianization G) := ⨅ P ∈ hmin_fin.toFinset, (unitMapOfPrime G P).ker
  have hHQ_fi : H_Q.FiniteIndex := Subgroup.finiteIndex_iInf' (s := hmin_fin.toFinset)
    (fun P ↦ (unitMapOfPrime G P).ker) fun P hP ↦ by
      have : Finite (unitMapOfPrime G P).range := hfin P (hmin_fin.mem_toFinset.mp hP)
      exact Subgroup.finiteIndex_ker (unitMapOfPrime G P)
  let H : Subgroup G := H_Q.comap Group.Abelianization.of
  have hH_fi : H.FiniteIndex := inferInstance
  -- Step 2: Every `h ∈ H` satisfies `1 - [h] ∈ I.radical`, driving `H.lowerCentralSeries (k + 1)`
  -- into `(I.radical ^ k) • ⊤`.
  have hH_rad : ∀ h ∈ H,
      1 - MonoidAlgebra.single (Group.Abelianization.of h) (1 : ℤ) ∈ I.radical := by
    intro h hh
    rw [← Ideal.sInf_minimalPrimes]
    refine Ideal.mem_sInf.mpr fun P hP ↦ ?_
    have hmemP : Group.Abelianization.of h ∈ (unitMapOfPrime G P).ker :=
      (Subgroup.mem_iInf.mp ((Subgroup.mem_iInf.mp hh) P)) (hmin_fin.mem_toFinset.mpr hP)
    have hmk1 :
        Ideal.Quotient.mk P (MonoidAlgebra.single (Group.Abelianization.of h) (1 : ℤ)) = 1 :=
      congrArg Units.val (MonoidHom.mem_ker.mp hmemP)
    have hsub : MonoidAlgebra.single (Group.Abelianization.of h) (1 : ℤ) - 1 ∈ P := by
      rw [← map_one (Ideal.Quotient.mk P), Ideal.Quotient.eq] at hmk1; exact hmk1
    simpa only [neg_sub] using P.neg_mem hsub
  have hlcs : ∀ k : ℕ, ∀ x ∈ H.lowerCentralSeries (k + 1),
      ∃ hx : x ∈ _root_.commutator G,
        (⟨⟨x, hx⟩⟩ : CommutatorModule G) ∈
          (I.radical ^ k) • (⊤ : Submodule Λ (CommutatorModule G)) := by
    intro k
    induction k with
    | zero =>
      intro x hx
      have hle : H.lowerCentralSeries 1 ≤ _root_.commutator G := by
        rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_zero]
        exact Subgroup.commutator_mono le_top le_top
      exact ⟨hle hx, by rw [pow_zero, Ideal.one_eq_top, Submodule.top_smul]; trivial⟩
    | succ k ih =>
      let Target : Subgroup G :=
        { carrier := {x : G | ∃ hx : x ∈ _root_.commutator G,
            (⟨⟨x, hx⟩⟩ : CommutatorModule G) ∈
              (I.radical ^ (k + 1)) • (⊤ : Submodule Λ (CommutatorModule G))}
          one_mem' := ⟨(_root_.commutator G).one_mem, Submodule.zero_mem _⟩
          mul_mem' := fun ⟨ha, hTa⟩ ⟨hb, hTb⟩ ↦
            ⟨(_root_.commutator G).mul_mem ha hb, Submodule.add_mem _ hTa hTb⟩
          inv_mem' := fun ⟨ha, hTa⟩ ↦ ⟨(_root_.commutator G).inv_mem ha, Submodule.neg_mem _ hTa⟩ }
      have hle : H.lowerCentralSeries (k + 2) ≤ Target := by
        rw [Subgroup.lowerCentralSeries_succ, Subgroup.commutator_le]
        intro y hy h hh
        obtain ⟨hy_comm, hy_mod⟩ := ih y hy
        refine ⟨Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _), ?_⟩
        have hcomm_eq :
            (⟨⟨⁅y, h⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top _)
              (Subgroup.mem_top _)⟩⟩ : CommutatorModule G) =
              (1 - MonoidAlgebra.single (Group.Abelianization.of h) (1 : ℤ)) •
                (⟨⟨y, hy_comm⟩⟩ : CommutatorModule G) :=
          CommutatorModule.mkComm_right_eq_one_sub_single_smul ⟨⟨y, hy_comm⟩⟩ h
        rw [hcomm_eq, pow_succ', mul_smul]
        exact Submodule.smul_mem_smul (hH_rad h hh) hy_mod
      exact fun x hx ↦ hle hx
  -- Step 3: Noetherianity yields `I.radical ^ N ≤ I`, forcing `H.lowerCentralSeries (N + 1) = ⊥`.
  obtain ⟨N, hN⟩ := I.exists_radical_pow_le_of_fg (IsNoetherian.noetherian I.radical)
  have hH_lcs_bot : H.lowerCentralSeries (N + 1) = ⊥ := eq_bot_iff.mpr fun x hx ↦ by
    obtain ⟨_, hx_mod⟩ := hlcs N x hx
    have hle_bot : (I.radical ^ N) • (⊤ : Submodule Λ (CommutatorModule G)) ≤ ⊥ :=
      Submodule.smul_le.mpr fun r hr m _ ↦
        (Submodule.mem_bot Λ).mpr (Module.mem_annihilator.mp (hN hr) m)
    exact congrArg (fun z : CommutatorModule G ↦ (z.val : G))
      ((Submodule.mem_bot Λ).mp (hle_bot hx_mod))
  exact ⟨H, Subgroup.isNilpotent_of_lowerCentralSeries_eq_bot hH_lcs_bot, hH_fi⟩

end MinimalPrimeCriterion

/-! ### 3. Nonzero Equivariant Functional into the Residue Field at a Prime -/

section ResidueFieldFunctional

/-- **Nonzero residue-field linear functional**: for any finitely generated module `M` over a
commutative ring `R` and any prime ideal `P` containing `Module.annihilator R M`, there exists a
nonzero `R`-linear map `f : M →ₗ[R] P.ResidueField`. -/
theorem exists_ne_zero_linearMap_residueField {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Module.Finite R M] (P : Ideal R) [P.IsPrime]
    (hP : Module.annihilator R M ≤ P) :
    ∃ f : M →ₗ[R] P.ResidueField, f ≠ 0 := by
  have hsupp : (⟨P, inferInstance⟩ : PrimeSpectrum R) ∈ Module.support R M :=
    Module.mem_support_iff_of_finite.mpr hP
  have hnt : Nontrivial (P.ResidueField ⊗[R] M) :=
    (Module.mem_support_iff_nontrivial_residueField_tensorProduct ⟨P, inferInstance⟩).mp hsupp
  obtain ⟨φ, hφ⟩ := exists_ne (0 : Module.Dual P.ResidueField (P.ResidueField ⊗[R] M))
  refine ⟨(φ.restrictScalars R).comp (TensorProduct.mk R P.ResidueField M 1), fun hf ↦ hφ ?_⟩
  refine LinearMap.ext fun x ↦ TensorProduct.inductionOn x (fun c m ↦ ?_) (fun u v hu hv ↦ ?_)
  · have h1 : φ (1 ⊗ₜ[R] m) = 0 := LinearMap.congr_fun hf m
    calc
      φ (c ⊗ₜ[R] m) = φ (c • (1 ⊗ₜ[R] m)) := by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      _ = c • φ (1 ⊗ₜ[R] m) := map_smul φ c _
      _ = 0 := by rw [h1, smul_zero]
  · rw [map_add, hu, hv, LinearMap.zero_apply, LinearMap.zero_apply, LinearMap.zero_apply, add_zero]

/-- The multiplicative character `G →* P.ResidueFieldˣ` induced by a prime ideal `P` of
`MonoidAlgebra ℤ (Abelianization G)`. -/
@[expose]
noncomputable def characterOfPrime (G : Type*) [Group G]
    (P : Ideal (MonoidAlgebra ℤ (Group.Abelianization G))) [P.IsPrime] :
    G →* P.ResidueFieldˣ :=
  ((Units.map (algebraMap (MonoidAlgebra ℤ (Group.Abelianization G) ⧸ P) P.ResidueField :
      (MonoidAlgebra ℤ (Group.Abelianization G) ⧸ P) →* P.ResidueField)).comp
    (unitMapOfPrime G P)).comp Group.Abelianization.of

/-- Definitional expansion of `Group.characterOfPrime`. -/
theorem characterOfPrime_def (G : Type*) [Group G]
    (P : Ideal (MonoidAlgebra ℤ (Group.Abelianization G))) [P.IsPrime] :
    characterOfPrime G P =
      ((Units.map (algebraMap (MonoidAlgebra ℤ (Group.Abelianization G) ⧸ P) P.ResidueField :
          (MonoidAlgebra ℤ (Group.Abelianization G) ⧸ P) →* P.ResidueField)).comp
        (unitMapOfPrime G P)).comp Group.Abelianization.of := rfl

/-- Coercion of `characterOfPrime G P g` to `P.ResidueField` equals the image of
`MonoidAlgebra.single (Group.Abelianization.of g) 1`. -/
@[simp, grind =]
theorem val_characterOfPrime (G : Type*) [Group G]
    (P : Ideal (MonoidAlgebra ℤ (Group.Abelianization G))) [P.IsPrime] (g : G) :
    ((characterOfPrime G P g : P.ResidueFieldˣ) : P.ResidueField) =
      algebraMap (MonoidAlgebra ℤ (Group.Abelianization G)) P.ResidueField
        (MonoidAlgebra.single (Group.Abelianization.of g) (1 : ℤ)) := rfl

/-- For a finitely generated group `G` and any prime ideal `P` of
`MonoidAlgebra ℤ (Abelianization G)`, the residue field `P.ResidueField` is finitely generated as
a field (`Field.FG`). -/
theorem field_fg_residueField_monoidAlgebra_abelianization (G : Type*) [Group G] [Group.FG G]
    (P : Ideal (MonoidAlgebra ℤ (Group.Abelianization G))) [P.IsPrime] : Field.FG P.ResidueField :=
  ((isFinitelyGeneratedRing_monoidAlgebra_abelianization G).of_surjective
    (Ideal.Quotient.mk P) Ideal.Quotient.mk_surjective).field_fg_of_isFractionRing

private lemma infinite_range_characterOfPrime_of_infinite_unitRange {G : Type*} [Group G]
    (P : Ideal (MonoidAlgebra ℤ (Group.Abelianization G))) [P.IsPrime]
    (hinf : Infinite (unitMapOfPrime G P).range) :
    Infinite (characterOfPrime G P).range := by
  let ι : (unitMapOfPrime G P).range → (characterOfPrime G P).range := fun u ↦
    ⟨Units.map (algebraMap (MonoidAlgebra ℤ (Group.Abelianization G) ⧸ P) P.ResidueField :
        (MonoidAlgebra ℤ (Group.Abelianization G) ⧸ P) →* P.ResidueField) u.1, by
      obtain ⟨q, hq⟩ := u.2; obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      exact ⟨g, by rw [← hq]; rfl⟩⟩
  refine Infinite.of_injective ι fun u₁ u₂ heq ↦ Subtype.ext <| Units.ext <|
    Ideal.injective_algebraMap_quotient_residueField P <|
      congrArg (fun x : (characterOfPrime G P).range ↦ ((x.1 : P.ResidueFieldˣ) : P.ResidueField))
        heq

end ResidueFieldFunctional

/-! ### 4. Explicit Groves Commutator-Cocycle Affine Homomorphism -/

section GrovesConstruction

/-- If a finitely generated group `G` maps into a commutative group `A` with infinite image, then
some element `g₀ : G` maps to an element of infinite order (`¬ IsOfFinOrder (χ g₀)`). -/
theorem exists_not_isOfFinOrder_of_fg_infinite {G A : Type*} [Group G] [CommGroup A]
    [Group.FG G] (χ : G →* A) (hinf : Infinite χ.range) :
    ∃ g₀ : G, ¬ IsOfFinOrder (χ g₀) := by
  have : Group.FG χ.range := Group.fg_of_surjective χ.rangeRestrict_surjective
  by_contra h; push Not at h
  have htor : IsMulTorsion χ.range := by
    rintro ⟨_, g, rfl⟩
    obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp (h g)
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, Subtype.ext hpow⟩
  have : Finite χ.range := CommGroup.finite_of_fg_isMulTorsion (G := χ.range) htor
  exact not_finite χ.range

section Cocycle

variable {G K : Type*} [Group G] [Group.IsMetabelian G] [Field K]
variable (χ : G →* Kˣ) (f : CommutatorModule G →+ K)

/-- The Groves translation 1-cocycle `g ↦ f(⁅g, g₀⁆) / (1 - χ(g₀))` associated to a character
`χ : G →* Kˣ`, a `χ`-equivariant additive map `f : CommutatorModule G →+ K`, and a basepoint
`g₀ : G` (intended for `χ g₀ ≠ 1`; nontriviality and evaluation on `commutator G` require
`χ g₀ ≠ 1`). -/
@[expose]
noncomputable def grovesCocycle (g₀ g : G) : K :=
  f (CommutatorModule.mkComm g g₀) / (1 - (χ g₀ : K))

/-- Definitional expansion of `Group.grovesCocycle`. -/
theorem grovesCocycle_def (g₀ g : G) :
    grovesCocycle χ f g₀ g = f (CommutatorModule.mkComm g g₀) / (1 - (χ g₀ : K)) := rfl

/-- The Groves translation 1-cocycle vanishes at the identity `1`. -/
@[simp, grind =]
theorem grovesCocycle_one (g₀ : G) : grovesCocycle χ f g₀ 1 = 0 := by
  have h0 : CommutatorModule.mkComm (1 : G) g₀ = 0 :=
    CommutatorModule.ext_val (by simp [commutatorElement_def])
  rw [grovesCocycle_def, h0, map_zero, zero_div]

/-- The Groves translation 1-cocycle vanishes at its basepoint `g₀`. -/
@[simp, grind =]
theorem grovesCocycle_self (g₀ : G) : grovesCocycle χ f g₀ g₀ = 0 := by
  have h0 : CommutatorModule.mkComm g₀ g₀ = 0 := CommutatorModule.ext_val (by simp)
  rw [grovesCocycle_def, h0, map_zero, zero_div]

section EquivariantCocycle

variable (hequiv : ∀ (g : G) (a : CommutatorModule G),
  f (MonoidAlgebra.single (Group.Abelianization.of g) (1 : ℤ) • a) = (χ g : K) * f a)

include hequiv

/-- The 1-cocycle identity for `Group.grovesCocycle`. -/
theorem grovesCocycle_mul (g₀ g h : G) :
    grovesCocycle χ f g₀ (g * h) =
      grovesCocycle χ f g₀ g + (χ g : K) * grovesCocycle χ f g₀ h := by
  simp only [grovesCocycle_def, CommutatorModule.mkComm_mul_left, map_add, hequiv, add_div,
    mul_div_assoc, add_comm]

/-- When `χ g₀ ≠ 1`, `Group.grovesCocycle` restricts on `commutator G` to `f`. -/
theorem grovesCocycle_commutator {g₀ : G} (hg₀ : χ g₀ ≠ 1) (a : CommutatorModule G) :
    grovesCocycle χ f g₀ (a.val : G) = f a := by
  have hsub_ne : (1 : K) - (χ g₀ : K) ≠ 0 := sub_ne_zero.mpr fun h ↦ hg₀ (Units.ext h.symm)
  rw [grovesCocycle_def, CommutatorModule.mkComm_right_eq_one_sub_single_smul, sub_smul, one_smul,
    map_sub, hequiv, show f a - (χ g₀ : K) * f a = (1 - (χ g₀ : K)) * f a by ring,
    mul_div_cancel_left₀ _ hsub_ne]

/-- The explicit Groves affine homomorphism `G →* TauCeti.AffineGroup K` sending `g` to
`(grovesCocycle χ f g₀ g, χ g)` (intended for `χ g₀ ≠ 1`). -/
@[expose]
noncomputable def grovesAffineHom (g₀ : G) : G →* TauCeti.AffineGroup K where
  toFun g := SemidirectProduct.mk (Multiplicative.ofAdd (grovesCocycle χ f g₀ g)) (χ g)
  map_one' := by
    apply SemidirectProduct.ext
    · apply Multiplicative.toAdd.injective; simp [grovesCocycle_one]
    · simp
  map_mul' g h := by
    apply SemidirectProduct.ext
    · apply Multiplicative.toAdd.injective
      simp [SemidirectProduct.mul_left, TauCeti.affineAction_apply_toAdd,
        grovesCocycle_mul χ f hequiv g₀ g h]
    · simp

/-- Definitional expansion of `Group.grovesAffineHom`. -/
theorem grovesAffineHom_def (g₀ g : G) :
    grovesAffineHom χ f hequiv g₀ g =
      SemidirectProduct.mk (Multiplicative.ofAdd (grovesCocycle χ f g₀ g)) (χ g) := rfl

/-- Translation coordinate of `Group.grovesAffineHom χ f hequiv g₀ g` is `grovesCocycle`. -/
@[simp, grind =]
theorem grovesAffineHom_left_toAdd (g₀ g : G) :
    (grovesAffineHom χ f hequiv g₀ g).left.toAdd = grovesCocycle χ f g₀ g := rfl

/-- Linear coordinate of `Group.grovesAffineHom χ f hequiv g₀ g` is `χ g`. -/
@[simp, grind =]
theorem grovesAffineHom_right (g₀ g : G) : (grovesAffineHom χ f hequiv g₀ g).right = χ g := rfl

/-- At the basepoint `g₀`, `Group.grovesAffineHom` evaluates to the pure linear element
`SemidirectProduct.inr (χ g₀)`. -/
theorem grovesAffineHom_self (g₀ : G) :
    grovesAffineHom χ f hequiv g₀ g₀ = SemidirectProduct.inr (χ g₀) := by
  apply SemidirectProduct.ext
  · apply Multiplicative.toAdd.injective; simp
  · rfl

/-- When `χ g₀ ≠ 1`, `Group.grovesAffineHom` sends each `a : CommutatorModule G` to the pure
translation `SemidirectProduct.inl (Multiplicative.ofAdd (f a))`. -/
theorem grovesAffineHom_commutator {g₀ : G} (hg₀ : χ g₀ ≠ 1) (a : CommutatorModule G) :
    grovesAffineHom χ f hequiv g₀ (a.val : G) =
      SemidirectProduct.inl (Multiplicative.ofAdd (f a)) := by
  apply SemidirectProduct.ext
  · apply Multiplicative.toAdd.injective
    simpa only [grovesAffineHom_left_toAdd, SemidirectProduct.left_inl, toAdd_ofAdd] using
      grovesCocycle_commutator χ f hequiv hg₀ a
  · exact Group.Abelianization.commutator_le_ker χ a.val.2

end EquivariantCocycle

end Cocycle

section AffineNonNilpotence

private lemma affine_conj_inr_inl {K : Type*} [Field K] (v : Kˣ) (x : K) :
    (SemidirectProduct.inr v : TauCeti.AffineGroup K) *
        SemidirectProduct.inl (Multiplicative.ofAdd x) *
        (SemidirectProduct.inr v)⁻¹ =
      SemidirectProduct.inl (Multiplicative.ofAdd ((v : K) * x)) := by
  rw [← map_inv, ← SemidirectProduct.inl_aut]
  apply SemidirectProduct.ext
  · apply Multiplicative.toAdd.injective; simp [TauCeti.affineAction_apply_toAdd]
  · simp

private lemma affine_commutator_inl_inr {K : Type*} [Field K] (x : K) (v : Kˣ) :
    ⁅(SemidirectProduct.inl (Multiplicative.ofAdd x) : TauCeti.AffineGroup K),
        (SemidirectProduct.inr v : TauCeti.AffineGroup K)⁆ =
      SemidirectProduct.inl (Multiplicative.ofAdd ((1 - (v : K)) * x)) := by
  rw [commutatorElement_def]
  have hinv : (SemidirectProduct.inl (Multiplicative.ofAdd x) : TauCeti.AffineGroup K)⁻¹ =
      SemidirectProduct.inl (Multiplicative.ofAdd (-x)) := by rw [← map_inv, ← ofAdd_neg]
  rw [hinv, mul_assoc (SemidirectProduct.inl _), mul_assoc (SemidirectProduct.inl _),
    affine_conj_inr_inl, ← map_mul, ← ofAdd_add]
  congr 2; ring

/-- A subgroup `Γ` of `TauCeti.AffineGroup K` over a field `K` containing both a nontrivial
translation `(b₀, 1)` (`b₀ ≠ 0`) and a nontrivial pure linear element `(0, u)` (`u ≠ 1`) is not
commutative. -/
theorem not_isMulCommutative_of_mem_affineGroup {K : Type*} [Field K]
    {Γ : Subgroup (TauCeti.AffineGroup K)} {b₀ : K} {u : Kˣ}
    (hb₀ : b₀ ≠ 0) (hu : u ≠ 1)
    (hτ : SemidirectProduct.inl (Multiplicative.ofAdd b₀) ∈ Γ)
    (hγ : SemidirectProduct.inr u ∈ Γ) : ¬ IsMulCommutative Γ := by
  intro _
  let τ : Γ := ⟨SemidirectProduct.inl (Multiplicative.ofAdd b₀), hτ⟩
  let γ : Γ := ⟨SemidirectProduct.inr u, hγ⟩
  have hval : ⁅(τ : TauCeti.AffineGroup K), (γ : TauCeti.AffineGroup K)⁆ = 1 := by
    simpa only [map_commutatorElement, Subgroup.coe_subtype, map_one] using
      congrArg Γ.subtype (commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm' τ γ))
  rw [affine_commutator_inl_inr] at hval
  have hzero : (1 - (u : K)) * b₀ = 0 := by
    simpa only [SemidirectProduct.left_inl, toAdd_ofAdd, SemidirectProduct.one_left,
      toAdd_one] using congrArg (fun x : TauCeti.AffineGroup K ↦ x.left.toAdd) hval
  exact mul_ne_zero (sub_ne_zero.mpr fun h ↦ hu (Units.ext h.symm)) hb₀ hzero

/-- A subgroup `Γ` of `TauCeti.AffineGroup K` over a field `K` containing both a nontrivial
translation `(b₀, 1)` (`b₀ ≠ 0`) and a pure linear element `(0, u)` of infinite multiplicative
order (`¬ IsOfFinOrder u`) is not virtually nilpotent. -/
theorem not_isVirtuallyNilpotent_of_mem_affineGroup {K : Type*} [Field K]
    {Γ : Subgroup (TauCeti.AffineGroup K)} {b₀ : K} {u : Kˣ}
    (hb₀ : b₀ ≠ 0) (hu : ¬ IsOfFinOrder u)
    (hτ : SemidirectProduct.inl (Multiplicative.ofAdd b₀) ∈ Γ)
    (hγ : SemidirectProduct.inr u ∈ Γ) : ¬ Group.IsVirtuallyNilpotent Γ := by
  rintro ⟨H, hNil, hFI⟩
  have : Finite (Γ ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  let τ : Γ := ⟨SemidirectProduct.inl (Multiplicative.ofAdd b₀), hτ⟩
  let γ : Γ := ⟨SemidirectProduct.inr u, hγ⟩
  -- Step 1: Extract a positive power `h₀ = γ ^ m ∈ H` with linear part `v = u ^ m ≠ 1`.
  obtain ⟨i₁, j₁, hij₁, hq₁⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun n : ℕ ↦ ((γ ^ n : Γ) : Γ ⧸ H))
  have hm_ex : ∃ m : ℕ, 0 < m ∧ γ ^ m ∈ H := by
    rcases lt_or_gt_of_ne hij₁ with hlt | hlt
    · refine ⟨j₁ - i₁, Nat.sub_pos_of_lt hlt, ?_⟩
      have hmem : (γ ^ i₁)⁻¹ * γ ^ j₁ ∈ H := QuotientGroup.eq.mp hq₁
      rwa [show (γ ^ i₁)⁻¹ * γ ^ j₁ = γ ^ (j₁ - i₁) by
        rw [inv_mul_eq_iff_eq_mul, ← pow_add, Nat.add_sub_of_le hlt.le]] at hmem
    · refine ⟨i₁ - j₁, Nat.sub_pos_of_lt hlt, ?_⟩
      have hmem : (γ ^ j₁)⁻¹ * γ ^ i₁ ∈ H := QuotientGroup.eq.mp hq₁.symm
      rwa [show (γ ^ j₁)⁻¹ * γ ^ i₁ = γ ^ (i₁ - j₁) by
        rw [inv_mul_eq_iff_eq_mul, ← pow_add, Nat.add_sub_of_le hlt.le]] at hmem
  obtain ⟨m, hm_pos, hm_mem⟩ := hm_ex
  let h₀ : H := ⟨γ ^ m, hm_mem⟩
  let v : Kˣ := u ^ m
  have hh₀_val : ((h₀ : Γ) : TauCeti.AffineGroup K) = SemidirectProduct.inr v := by
    change ((γ ^ m : Γ) : TauCeti.AffineGroup K) = SemidirectProduct.inr (u ^ m)
    rw [Subgroup.coe_pow, map_pow]
  have h1sub_ne : (1 : K) - (v : K) ≠ 0 := sub_ne_zero.mpr fun h ↦
    hu (isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm_pos, Units.ext h.symm⟩)
  -- Step 2: By pigeonhole on `γ ^ n * τ * (γ ^ n)⁻¹` mod `H`, extract a nonzero translation
  -- `t₀ ∈ H`.
  let conjτ : ℕ → Γ := fun n ↦ γ ^ n * τ * (γ ^ n)⁻¹
  have hconjτ_val : ∀ n : ℕ, ((conjτ n : Γ) : TauCeti.AffineGroup K) =
      SemidirectProduct.inl (Multiplicative.ofAdd ((u : K) ^ n * b₀)) := fun n ↦ by
    change ((γ : TauCeti.AffineGroup K) ^ n) * (τ : TauCeti.AffineGroup K) *
        ((γ : TauCeti.AffineGroup K) ^ n)⁻¹ = _
    rw [(map_pow SemidirectProduct.inr u n).symm, affine_conj_inr_inl, Units.val_pow_eq_pow_val]
  obtain ⟨i₂, j₂, hij₂, hq₂⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun n : ℕ ↦ (conjτ n : Γ ⧸ H))
  let t₀ : H := ⟨(conjτ i₂)⁻¹ * conjτ j₂, QuotientGroup.eq.mp hq₂⟩
  let c : K := ((u : K) ^ j₂ - (u : K) ^ i₂) * b₀
  have ht₀_val : ((t₀ : Γ) : TauCeti.AffineGroup K) =
      SemidirectProduct.inl (Multiplicative.ofAdd c) := by
    change ((conjτ i₂ : Γ) : TauCeti.AffineGroup K)⁻¹ *
        ((conjτ j₂ : Γ) : TauCeti.AffineGroup K) = _
    rw [hconjτ_val i₂, hconjτ_val j₂, ← map_inv, ← ofAdd_neg, ← map_mul, ← ofAdd_add]
    congr 2; dsimp only [c]; ring
  have hc_ne : c ≠ 0 := fun hc0 ↦ hij₂.symm <| (injective_pow_iff_not_isOfFinOrder.mpr hu) <|
    Units.ext <| by simpa only [Units.val_pow_eq_pow_val] using
      sub_eq_zero.mp ((mul_eq_zero.mp hc0).resolve_right hb₀)
  -- Step 3: Iterated commutators `seq n = [..., [t₀, h₀], ..., h₀]` stay nonzero in
  -- `H.lowerCentralSeries n`.
  let seq : ℕ → H := Nat.rec t₀ (fun _ prev ↦ ⁅prev, h₀⁆)
  have hseq_mem : ∀ n : ℕ, seq n ∈ Subgroup.lowerCentralSeries (⊤ : Subgroup H) n := fun n ↦ by
    induction n with
    | zero => exact Subgroup.lowerCentralSeries_zero (⊤ : Subgroup H) ▸ Subgroup.mem_top _
    | succ n ih =>
      exact Subgroup.lowerCentralSeries_succ (⊤ : Subgroup H) n ▸
        Subgroup.commutator_mem_commutator ih (Subgroup.mem_top h₀)
  have hseq_val : ∀ n : ℕ, ((seq n).1 : TauCeti.AffineGroup K) =
      SemidirectProduct.inl (Multiplicative.ofAdd ((1 - (v : K)) ^ n * c)) := fun n ↦ by
    induction n with
    | zero => rw [pow_zero, one_mul]; exact ht₀_val
    | succ n ih =>
      change (Γ.subtype (H.subtype ⁅seq n, h₀⁆) : TauCeti.AffineGroup K) = _
      rw [map_commutatorElement, map_commutatorElement, Subgroup.coe_subtype, Subgroup.coe_subtype,
        ih, hh₀_val, affine_commutator_inl_inr]
      congr 2; rw [pow_succ', mul_assoc]
  obtain ⟨n, hn⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.mp hNil
  have hseq1 : seq n = 1 := Subgroup.mem_bot.mp (hn ▸ hseq_mem n)
  have hval1 : ((seq n).1 : TauCeti.AffineGroup K) = 1 := by rw [hseq1]; rfl
  rw [hseq_val n] at hval1
  have hzero : (1 - (v : K)) ^ n * c = 0 := by
    simpa only [SemidirectProduct.left_inl, toAdd_ofAdd, SemidirectProduct.one_left,
      toAdd_one] using congrArg (fun x : TauCeti.AffineGroup K ↦ x.left.toAdd) hval1
  exact mul_ne_zero (pow_ne_zero n h1sub_ne) hc_ne hzero

end AffineNonNilpotence

end GrovesConstruction

/-! ### 5. Groves–Breuillard Theorem, Exponential-Growth Corollary, and Witness -/

section MainTheorem

universe u

/-- **Groves–Breuillard Affine Representation Theorem**: every finitely generated metabelian group
`G` that is not virtually nilpotent admits a homomorphism `ρ : G →* TauCeti.AffineGroup K` into
the one-dimensional affine group over a finitely generated field `K` (`Field.FG K`) whose image
`ρ.range` is finitely generated, non-abelian, not virtually nilpotent, and contains an element
whose linear part has infinite multiplicative order. -/
theorem exists_affineGroup_hom_of_fg_isMetabelian_not_isVirtuallyNilpotent
    {G : Type u} [Group G] [Group.FG G] [Group.IsMetabelian G]
    (hnot : ¬ Group.IsVirtuallyNilpotent G) :
    ∃ (K : Type u) (_ : Field K) (_ : Field.FG K) (ρ : G →* TauCeti.AffineGroup K),
      Group.FG ρ.range ∧
        ¬ IsMulCommutative ρ.range ∧
        ¬ Group.IsVirtuallyNilpotent ρ.range ∧
        ∃ γ ∈ ρ.range, ¬ IsOfFinOrder (γ.right : Kˣ) := by
  -- Step 1: Locate a minimal prime `P` of `Ann(CommutatorModule G)` with infinite unit image.
  have hexP : ∃ P ∈ (Module.annihilator (MonoidAlgebra ℤ (Group.Abelianization G))
      (CommutatorModule G)).minimalPrimes, Infinite (unitMapOfPrime G P).range := by
    by_contra hnone
    exact hnot <| isVirtuallyNilpotent_of_forall_minimalPrimes_finite_unitRange fun P hP ↦
      not_infinite_iff_finite.mp fun hinf ↦ hnone ⟨P, hP, hinf⟩
  obtain ⟨P, hP_min, hP_inf⟩ := hexP
  have : P.IsPrime := hP_min.1.1
  have : Module.Finite (MonoidAlgebra ℤ (Group.Abelianization G)) (CommutatorModule G) :=
    moduleFinite_commutatorModule G
  -- Step 2: Build the finitely generated residue field `K = P.ResidueField`, nonzero equivariant
  -- functional `f`, and infinite-order character value `χ g₀`.
  let K := P.ResidueField
  have hK_fg : Field.FG K := field_fg_residueField_monoidAlgebra_abelianization G P
  obtain ⟨f, hf_ne⟩ := exists_ne_zero_linearMap_residueField P hP_min.1.2
  have hex_a : ∃ a₀ : CommutatorModule G, f a₀ ≠ 0 := by
    by_contra h; push Not at h; exact hf_ne (LinearMap.ext h)
  obtain ⟨a₀, ha₀⟩ := hex_a
  let χ : G →* Kˣ := characterOfPrime G P
  obtain ⟨g₀, hg₀_ord⟩ := exists_not_isOfFinOrder_of_fg_infinite χ
    (infinite_range_characterOfPrime_of_infinite_unitRange P hP_inf)
  have hg₀_ne : χ g₀ ≠ 1 := fun h1 ↦ hg₀_ord (h1 ▸ IsOfFinOrder.one)
  have hequiv : ∀ (g : G) (a : CommutatorModule G),
      f.toAddMonoidHom (MonoidAlgebra.single (Group.Abelianization.of g) (1 : ℤ) • a) =
        (χ g : K) * f.toAddMonoidHom a := fun g a ↦ by
    change f (MonoidAlgebra.single (Group.Abelianization.of g) (1 : ℤ) • a) = (χ g : K) * f a
    rw [map_smul, Algebra.smul_def, val_characterOfPrime]
  -- Step 3: Form `ρ := grovesAffineHom χ f g₀` and deduce non-commutativity and
  -- non-virtual-nilpotency of `ρ.range`.
  let ρ : G →* TauCeti.AffineGroup K := grovesAffineHom χ f.toAddMonoidHom hequiv g₀
  have hτ_mem : SemidirectProduct.inl (Multiplicative.ofAdd (f a₀)) ∈ ρ.range :=
    ⟨(a₀.val : G), grovesAffineHom_commutator χ f.toAddMonoidHom hequiv hg₀_ne a₀⟩
  have hγ_mem : SemidirectProduct.inr (χ g₀) ∈ ρ.range :=
    ⟨g₀, grovesAffineHom_self χ f.toAddMonoidHom hequiv g₀⟩
  exact ⟨K, inferInstance, hK_fg, ρ, Group.fg_of_surjective ρ.rangeRestrict_surjective,
    not_isMulCommutative_of_mem_affineGroup ha₀ hg₀_ne hτ_mem hγ_mem,
    not_isVirtuallyNilpotent_of_mem_affineGroup ha₀ hg₀_ord hτ_mem hγ_mem,
    ρ g₀, ⟨g₀, rfl⟩, hg₀_ord⟩

/-- **Exponential-growth specialization of the Groves–Breuillard theorem**: every metabelian group
of exponential word growth admits a homomorphism into `TauCeti.AffineGroup K` over a finitely
generated field `K` with finitely generated, non-abelian, non-virtually-nilpotent image
containing an element with infinite-order linear part. -/
theorem exists_affineGroup_hom_of_fg_isMetabelian_hasExponentialGrowth
    {G : Type u} [Group G] [Group.IsMetabelian G] [Group.HasExponentialGrowth G] :
    ∃ (K : Type u) (_ : Field K) (_ : Field.FG K) (ρ : G →* TauCeti.AffineGroup K),
      Group.FG ρ.range ∧
        ¬ IsMulCommutative ρ.range ∧
        ¬ Group.IsVirtuallyNilpotent ρ.range ∧
        ∃ γ ∈ ρ.range, ¬ IsOfFinOrder (γ.right : Kˣ) := by
  have hnot : ¬ Group.IsVirtuallyNilpotent G := fun hvn ↦
    (Group.hasSubexponentialGrowth_iff_not_hasExponentialGrowth.mp
      (Group.HasSubexponentialGrowth.of_fg_isVirtuallyNilpotent hvn)) inferInstance
  exact exists_affineGroup_hom_of_fg_isMetabelian_not_isVirtuallyNilpotent hnot

end MainTheorem

end Group

section ConcreteWitness

/-- Every Baumslag–Solitar group `BaumslagSolitarOne k` (`k : ℕ`) is metabelian, as its commutator
subgroup lies in the abelian normal translation subgroup `SemidirectProduct.inl.range`. -/
theorem BaumslagSolitarOne.isMetabelian (k : ℕ) : Group.IsMetabelian (BaumslagSolitarOne k) := by
  rw [Group.isMetabelian_iff_isMulCommutative_commutator]
  have hle : _root_.commutator (BaumslagSolitarOne k) ≤
      (SemidirectProduct.inl : Multiplicative (Localization.Away (k : ℤ)) →*
        BaumslagSolitarOne k).range := by
    rw [SemidirectProduct.range_inl_eq_ker_rightHom]
    exact Group.Abelianization.commutator_le_ker SemidirectProduct.rightHom
  refine ⟨⟨fun x y ↦ Subtype.ext ?_⟩⟩
  obtain ⟨a, ha⟩ := hle x.2; obtain ⟨b, hb⟩ := hle y.2
  rw [Subgroup.coe_mul, Subgroup.coe_mul, ← ha, ← hb, ← map_mul, ← map_mul, mul_comm]

/-- Concrete `[Nontrivial]` intended-domain witness (`BaumslagSolitarOne 2`) inhabiting the
hypotheses and conclusion of
`Group.exists_affineGroup_hom_of_fg_isMetabelian_not_isVirtuallyNilpotent`. -/
theorem Group.exists_nontrivial_fg_isMetabelian_not_isVirtuallyNilpotent_affine :
    ∃ (G : Type) (_ : Group G) (_ : Nontrivial G) (_ : Group.FG G) (_ : Group.IsMetabelian G),
      ¬ Group.IsVirtuallyNilpotent G ∧
        ∃ (K : Type) (_ : Field K) (_ : Field.FG K) (ρ : G →* TauCeti.AffineGroup K),
          Group.FG ρ.range ∧
            ¬ IsMulCommutative ρ.range ∧
            ¬ Group.IsVirtuallyNilpotent ρ.range ∧
            ∃ γ ∈ ρ.range, ¬ IsOfFinOrder (γ.right : Kˣ) := by
  have : Group.IsMetabelian (BaumslagSolitarOne 2) := BaumslagSolitarOne.isMetabelian 2
  have hnot : ¬ Group.IsVirtuallyNilpotent (BaumslagSolitarOne 2) := fun hvn ↦
    (Group.hasSubexponentialGrowth_iff_not_hasExponentialGrowth.mp
      (Group.HasSubexponentialGrowth.of_fg_isVirtuallyNilpotent hvn)) inferInstance
  exact ⟨BaumslagSolitarOne 2, inferInstance, inferInstance, inferInstance, inferInstance, hnot,
    Group.exists_affineGroup_hom_of_fg_isMetabelian_hasExponentialGrowth⟩

end ConcreteWitness

end
