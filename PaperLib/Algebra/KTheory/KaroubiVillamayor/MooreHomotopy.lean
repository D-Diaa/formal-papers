/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.RingTheory.Finiteness.Basic

import Mathlib.Data.ZMod.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Group

/-!
# Simplicial Group Moore Homotopy, Boundary Normality, and Abelian Torsion Quotients

Following J. C. Moore (*Séminaire H. Cartan* **7** (1954/55), Exp. 18) and J. P. May (*Simplicial
Objects in Algebraic Topology*, Van Nostrand, 1967, §17, Theorem 17.4), this module develops under
standard Lean axioms (`[propext, Classical.choice, Quot.sound]`, `0` megatheorems) the foundational
abelian torsion/quotient carriers and the Moore complex and homotopy functoriality of simplicial
groups:

1. **Abelian Torsion Subgroups, Scalar Quotients, and Factorial Cokernels**:
   `addTorsionSubgroup`, `finite_of_fg_torsion`, `nsmulSubgroup`, `modQuotGroup`, `modQuotMk`,
   `surjective_modQuotMk`, and `HasFactorialCoker`.
2. **Simplicial Groups, Moore Cycles, Horns, Boundaries, and Homotopy Groups**:
   `SimplicialGroup`, `SimplicialGroupHom`, `mooreCycles`, `mooreHorns`, `mooreBdry`, `mooreRels`,
   and the abelian homotopy group `mooreHomotopy`.
3. **Degeneracy Commutator Horns and Boundary Normality**:
   `degenComm`, `face_zero_degenComm`, `face_succ_degenComm`, `degenComm_mem_horns`,
   `comm_mem_mooreBdry`, `instMooreBdryNormal`, `mooreRels_eq_mooreBdry`, `ofMul_mk_eq_iff`, and
   `ofMul_mk_eq_zero_iff`.
4. **Covariant Functoriality and Constant Simplicial Realizations**:
   `simplicialId`, `simplicialComp`, `cycleMap`, `homotopyMap`, `cycleMap_id`, `cycleMap_comp`,
   `homotopyMap_id`, `homotopyMap_comp`, `unitSimplicial`, `unitSimplicialHom`, `constSimplicial`,
   `mooreCycles_const`, and `subsingleton_const_homotopy`.
-/

public noncomputable section

namespace PaperLib.Algebra.KTheory.KaroubiVillamayor.MooreHomotopy

universe u v w

/-! ### 1. Abelian Torsion Subgroups, Scalar Quotients, and Factorial Cokernels -/

/-- Additive torsion subgroup `{a : A | ∃ n > 0, n • a = 0}` of an abelian group `A`
(`\label{def:kv-mh-torsion}`). -/
@[expose] def addTorsionSubgroup (A : Type u) [AddCommGroup A] : AddSubgroup A where
  carrier := {a : A | ∃ n : ℕ, 0 < n ∧ n • a = 0}
  zero_mem' := ⟨1, Nat.one_pos, smul_zero 1⟩
  add_mem' := by
    rintro a b ⟨m, hm, ha⟩ ⟨n, hn, hb⟩
    refine ⟨m * n, Nat.mul_pos hm hn, ?_⟩
    rw [nsmul_add, mul_comm m n, mul_nsmul', ha, smul_zero, zero_add,
      mul_comm n m, mul_nsmul', hb, smul_zero]
  neg_mem' := by
    rintro a ⟨n, hn, ha⟩
    exact ⟨n, hn, by rw [smul_neg, ha, neg_zero]⟩

/-- Membership criterion for `addTorsionSubgroup A` (`\label{def:kv-mh-torsion}`). -/
theorem mem_addTorsionSubgroup_iff {A : Type u} [AddCommGroup A] {a : A} :
    a ∈ addTorsionSubgroup A ↔ ∃ n : ℕ, 0 < n ∧ n • a = 0 :=
  Iff.rfl

private theorem finite_closure_finset {A : Type u} [AddCommGroup A]
    (htors : ∀ a : A, a ∈ addTorsionSubgroup A) :
    ∀ (T : Finset A), Finite ↥(AddSubgroup.closure (T : Set A)) := by
  classical
  intro T
  induction T using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty, AddSubgroup.closure_empty]
    infer_instance
  | @insert g S _ ih =>
    obtain ⟨n, hn, hng⟩ := mem_addTorsionSubgroup_iff.mp (htors g)
    have hmem : ∀ p : Fin n × ↥(AddSubgroup.closure (S : Set A)),
        p.1.1 • g + p.2.1 ∈ AddSubgroup.closure ((insert g S : Finset A) : Set A) := by
      intro p
      have hg_mem : g ∈ AddSubgroup.closure ((insert g S : Finset A) : Set A) := by
        apply AddSubgroup.subset_closure
        rw [Finset.coe_insert]
        exact Set.mem_insert g (S : Set A)
      have hy_mem : p.2.1 ∈ AddSubgroup.closure ((insert g S : Finset A) : Set A) := by
        refine AddSubgroup.closure_mono ?_ p.2.2
        rw [Finset.coe_insert]
        exact Set.subset_insert g (S : Set A)
      exact add_mem (nsmul_mem hg_mem p.1.1) hy_mem
    have _ : Finite (Fin n × ↥(AddSubgroup.closure (S : Set A))) := Finite.instProd
    refine Finite.of_surjective (fun p ↦ ⟨p.1.1 • g + p.2.1, hmem p⟩) ?_
    rintro ⟨x, hx⟩
    rw [Finset.coe_insert, ← Set.singleton_union, AddSubgroup.closure_union,
      AddSubgroup.mem_sup] at hx
    rcases hx with ⟨u, hu, z0, hz0, rfl⟩
    obtain ⟨z, rfl⟩ := AddSubgroup.mem_closure_singleton.mp hu
    have hn_int : (0 : ℤ) < (n : ℤ) := Nat.cast_pos.mpr hn
    have hnonneg : 0 ≤ z % (n : ℤ) := Int.emod_nonneg z hn_int.ne'
    have hlt_int : z % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos z hn_int
    let r : ℕ := (z % (n : ℤ)).toNat
    have hr_cast : (r : ℤ) = z % (n : ℤ) := Int.toNat_of_nonneg hnonneg
    have hr_lt : r < n := by
      apply Nat.cast_lt (α := ℤ).mp
      rw [hr_cast]
      exact hlt_int
    have hzg : z • g = r • g := by
      have hdiv : z = (z / (n : ℤ)) * (n : ℤ) + (r : ℤ) := by
        rw [hr_cast, mul_comm, Int.mul_ediv_add_emod]
      conv_lhs => rw [hdiv]
      rw [add_zsmul, mul_zsmul, natCast_zsmul, hng, smul_zero, zero_add, natCast_zsmul]
    refine ⟨(⟨r, hr_lt⟩, ⟨z0, hz0⟩), ?_⟩
    apply Subtype.ext
    dsimp only
    rw [hzg]

/-- Every finitely generated torsion abelian group is finite (`\label{thm:kv-mh-fg-torsion}`). -/
theorem finite_of_fg_torsion (A : Type u) [AddCommGroup A] (hfg : AddGroup.FG A)
    (htors : ∀ a : A, a ∈ addTorsionSubgroup A) : Finite A := by
  obtain ⟨S₀, hcl₀, hfin₀⟩ := AddGroup.fg_iff.mp hfg
  let S : Finset A := hfin₀.toFinset
  have hcl : AddSubgroup.closure (S : Set A) = ⊤ := by
    rw [Set.Finite.coe_toFinset]
    exact hcl₀
  have _ : Finite ↥(AddSubgroup.closure (S : Set A)) := finite_closure_finset htors S
  refine Finite.of_surjective (fun x : ↥(AddSubgroup.closure (S : Set A)) ↦ x.1) ?_
  intro a
  refine ⟨⟨a, ?_⟩, rfl⟩
  rw [hcl]
  exact AddSubgroup.mem_top a

/-- Subgroup `n • A` of `n`-multiples in an abelian group `A` (`\label{def:kv-mh-torsion}`). -/
@[expose] def nsmulSubgroup (n : ℕ) (A : Type u) [AddCommGroup A] : AddSubgroup A where
  carrier := Set.range fun a : A ↦ n • a
  zero_mem' := ⟨0, smul_zero n⟩
  add_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, nsmul_add a b n⟩
  neg_mem' := by
    rintro _ ⟨a, rfl⟩
    exact ⟨-a, smul_neg n a⟩

/-- Membership criterion for `nsmulSubgroup n A` (`\label{def:kv-mh-torsion}`). -/
theorem mem_nsmulSubgroup_iff {n : ℕ} {A : Type u} [AddCommGroup A] {x : A} :
    x ∈ nsmulSubgroup n A ↔ ∃ a : A, n • a = x :=
  Iff.rfl

/-- Scalar quotient `A ⧸ (n • A)` of an abelian group `A` (`\label{def:kv-mh-torsion}`). -/
@[expose] def modQuotGroup (n : ℕ) (A : Type u) [AddCommGroup A] : Type u :=
  A ⧸ nsmulSubgroup n A

/-- Canonical `AddCommGroup` structure on `modQuotGroup n A` (`\label{def:kv-mh-torsion}`). -/
instance instAddCommGroupModQuot (n : ℕ) (A : Type u) [AddCommGroup A] :
    AddCommGroup (modQuotGroup n A) :=
  QuotientAddGroup.Quotient.addCommGroup (nsmulSubgroup n A)

/-- Canonical quotient homomorphism `A →+ modQuotGroup n A` (`\label{def:kv-mh-torsion}`). -/
@[expose] def modQuotMk (n : ℕ) (A : Type u) [AddCommGroup A] : A →+ modQuotGroup n A :=
  QuotientAddGroup.mk' (nsmulSubgroup n A)

/-- Surjectivity of `modQuotMk n A` (`\label{def:kv-mh-torsion}`). -/
theorem surjective_modQuotMk (n : ℕ) (A : Type u) [AddCommGroup A] :
    Function.Surjective (modQuotMk n A) :=
  QuotientAddGroup.mk'_surjective (nsmulSubgroup n A)

/-- Factorial-cokernel predicate asserting `2 ≤ M` and `M! • y ∈ ch.range` for all `y : H`
(`\label{def:kv-mh-torsion}`). -/
@[expose] def HasFactorialCoker {K H : Type*} [AddCommGroup K] [AddCommGroup H]
    (M : ℕ) (ch : K →+ H) : Prop :=
  2 ≤ M ∧ ∀ y : H, M.factorial • y ∈ ch.range

/-- Unfolding characterization of `HasFactorialCoker` (`\label{def:kv-mh-torsion}`). -/
theorem hasFactorialCoker_iff {K H : Type*} [AddCommGroup K] [AddCommGroup H]
    (M : ℕ) (ch : K →+ H) :
    HasFactorialCoker M ch ↔ 2 ≤ M ∧ ∀ y : H, M.factorial • y ∈ ch.range :=
  Iff.rfl

/-! ### 2. Simplicial Groups, Moore Cycles, Horns, Boundaries, and Homotopy Groups -/

/-- Simplicial group `(G_k)_{k ∈ ℕ}` equipped with face homomorphisms
`face k j : G_{k+1} →* G_k` and degeneracy homomorphisms `degen k j : G_k →* G_{k+1}` satisfying
the simplicial face-degeneracy identities (`\label{def:kv-mh-simplicial}`). -/
structure SimplicialGroup where
  /-- Degree-`k` group carrier. -/
  obj : ℕ → Type u
  /-- Group structure in each degree `k`. -/
  [instGrp : ∀ k, Group (obj k)]
  /-- Simplicial face homomorphisms `d_j : G_{k+1} →* G_k`. -/
  face : ∀ k : ℕ, Fin (k + 2) → (obj (k + 1) →* obj k)
  /-- Simplicial degeneracy homomorphisms `s_j : G_k →* G_{k+1}`. -/
  degen : ∀ k : ℕ, Fin (k + 1) → (obj k →* obj (k + 1))
  /-- Lower face-degeneracy identity `d_{j.castSucc} ∘ s_j = id`. -/
  face_castSucc :
    ∀ (k : ℕ) (j : Fin (k + 1)) (x : obj k),
      face k j.castSucc (degen k j x) = x
  /-- Upper face-degeneracy identity `d_{j.succ} ∘ s_j = id`. -/
  face_succ :
    ∀ (k : ℕ) (j : Fin (k + 1)) (x : obj k),
      face k j.succ (degen k j x) = x
  /-- Below-diagonal face-degeneracy identity `d_i(s_{j+1} x) = s_j(d_i x)` for `i ≤ j`. -/
  face_lt_degen :
    ∀ (k : ℕ) (i : Fin (k + 2)) (j : Fin (k + 1)) (x : obj (k + 1)),
      i.val ≤ j.val →
      face (k + 1) i.castSucc (degen (k + 1) j.succ x) =
        degen k j (face k i x)
  /-- Above-diagonal face-degeneracy identity `d_{i+1}(s_j x) = s_j(d_i x)` for `j < i`. -/
  face_gt_degen :
    ∀ (k : ℕ) (i : Fin (k + 2)) (j : Fin (k + 1)) (x : obj (k + 1)),
      j.val < i.val →
      face (k + 1) i.succ (degen (k + 1) j.castSucc x) =
        degen k j (face k i x)

attribute [instance] SimplicialGroup.instGrp

/-- Morphism of simplicial groups commuting with all face homomorphisms
(`\label{def:kv-mh-simplicial}`). -/
structure SimplicialGroupHom (G : SimplicialGroup.{u}) (H : SimplicialGroup.{v}) where
  /-- Degreewise group homomorphism `G_k →* H_k`. -/
  app : ∀ k : ℕ, G.obj k →* H.obj k
  /-- Compatibility with face homomorphisms. -/
  comm_face :
    ∀ (k : ℕ) (j : Fin (k + 2)) (x : G.obj (k + 1)),
      app k (G.face k j x) = H.face k j (app (k + 1) x)

/-- Degree-`(n + 1)` Moore cycle subgroup `⨅ j : Fin (n + 2), ker (d_j)` inside `G.obj (n + 1)`
(`\label{def:kv-mh-moore}`). -/
@[expose] def mooreCycles (G : SimplicialGroup.{u}) (n : ℕ) : Subgroup (G.obj (n + 1)) :=
  ⨅ j : Fin (n + 2), (G.face n j).ker

/-- Membership criterion for `mooreCycles G n` (`\label{def:kv-mh-moore}`). -/
@[simp]
theorem mem_mooreCycles (G : SimplicialGroup.{u}) (n : ℕ) {x : G.obj (n + 1)} :
    x ∈ mooreCycles G n ↔ ∀ j : Fin (n + 2), G.face n j x = 1 := by
  unfold mooreCycles
  rw [Subgroup.mem_iInf]
  rfl

/-- Horn subgroup inside `G.obj (n + 2)` whose `d_0`-image forms the degree-`(n + 1)` Moore
boundaries (`\label{def:kv-mh-moore}`). -/
@[expose] def mooreHorns (G : SimplicialGroup.{u}) (n : ℕ) : Subgroup (G.obj (n + 2)) where
  carrier := {w : G.obj (n + 2) |
    (∀ j : Fin (n + 2), G.face (n + 1) j.succ w = 1) ∧
      G.face (n + 1) 0 w ∈ mooreCycles G n}
  one_mem' := ⟨fun _ ↦ map_one _, by
    rw [map_one]
    exact (mooreCycles G n).one_mem⟩
  mul_mem' := by
    rintro a b ⟨ha₁, ha₀⟩ ⟨hb₁, hb₀⟩
    refine ⟨fun j ↦ by rw [map_mul, ha₁ j, hb₁ j, mul_one], ?_⟩
    rw [map_mul]
    exact (mooreCycles G n).mul_mem ha₀ hb₀
  inv_mem' := by
    rintro a ⟨ha₁, ha₀⟩
    refine ⟨fun j ↦ by rw [map_inv, ha₁ j, inv_one], ?_⟩
    rw [map_inv]
    exact (mooreCycles G n).inv_mem ha₀

/-- Degree-`(n + 1)` Moore boundary subgroup inside `mooreCycles G n`
(`\label{def:kv-mh-moore}`). -/
@[expose] def mooreBdry (G : SimplicialGroup.{u}) (n : ℕ) :
    Subgroup (mooreCycles G n) :=
  Subgroup.map
    { toFun := fun w : mooreHorns G n ↦ ⟨G.face (n + 1) 0 w.1, w.2.2⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b ↦ Subtype.ext (map_mul _ a.1 b.1) }
    ⊤

/-- Normal-and-abelianizing relation subgroup generated by `mooreBdry G n` and commutators in
`mooreCycles G n` (`\label{def:kv-mh-moore}`). -/
@[expose] def mooreRels (G : SimplicialGroup.{u}) (n : ℕ) :
    Subgroup (mooreCycles G n) :=
  Subgroup.normalClosure
    ((mooreBdry G n : Set (mooreCycles G n)) ∪
      {c : mooreCycles G n |
        ∃ x y : mooreCycles G n, c = x * y * x⁻¹ * y⁻¹})

/-- Normality of `mooreRels G n` (`\label{def:kv-mh-moore}`). -/
instance instMooreNormal (G : SimplicialGroup.{u}) (n : ℕ) :
    (mooreRels G n).Normal :=
  Subgroup.normalClosure_normal

/-- Degree-`(n + 1)` abelian Moore homotopy group `π_{n+1}(G_•, 1)` (`\label{def:kv-mh-moore}`). -/
@[expose] def mooreHomotopy (G : SimplicialGroup.{u}) (n : ℕ) : Type u :=
  Additive (mooreCycles G n ⧸ mooreRels G n)

/-- Canonical `AddCommGroup` structure on `mooreHomotopy G n` (`\label{def:kv-mh-moore}`). -/
instance instMooreGroup (G : SimplicialGroup.{u}) (n : ℕ) :
    AddCommGroup (mooreHomotopy G n) := by
  let N := mooreRels G n
  have hcomm : ∀ a b : mooreCycles G n ⧸ N, a * b = b * a := by
    intro a b
    refine QuotientGroup.induction_on a fun x ↦ QuotientGroup.induction_on b fun y ↦ ?_
    change QuotientGroup.mk (x * y) = QuotientGroup.mk (y * x)
    rw [QuotientGroup.eq]
    refine Subgroup.subset_normalClosure (Or.inr ⟨y⁻¹, x⁻¹, ?_⟩)
    simp only [mul_inv_rev, inv_inv, mul_assoc]
  let instCG : CommGroup (mooreCycles G n ⧸ N) :=
    { (inferInstance : Group (mooreCycles G n ⧸ N)) with mul_comm := hcomm }
  exact @Additive.addCommGroup _ instCG

/-! ### 3. Degeneracy Commutator Horns and Moore Boundary Normality -/

/-- May–Moore degeneracy commutator horn element `[s_0(x) s_1(x)⁻¹, s_0(y)]` in `G.obj (n + 2)`
lifting the commutator of two degree-`(n + 1)` Moore cycles `x, y : mooreCycles G n`
(`\label{def:kv-mh-degencomm}`). -/
@[expose] def degenComm (G : SimplicialGroup.{u}) (n : ℕ) (x y : mooreCycles G n) :
    G.obj (n + 2) :=
  let z₀ : Fin (n + 1) := 0
  let a := G.degen (n + 1) z₀.castSucc x.1 * (G.degen (n + 1) z₀.succ x.1)⁻¹
  let b := G.degen (n + 1) z₀.castSucc y.1
  a * b * a⁻¹ * b⁻¹

/-- Zeroth face of `degenComm G n x y`, recovering the cycle commutator
`x.1 * y.1 * x.1⁻¹ * y.1⁻¹` (`\label{thm:kv-mh-bdry-normal}`). -/
@[simp]
theorem face_zero_degenComm (G : SimplicialGroup.{u}) (n : ℕ) (x y : mooreCycles G n) :
    G.face (n + 1) 0 (degenComm G n x y) = x.1 * y.1 * x.1⁻¹ * y.1⁻¹ := by
  let z₀ : Fin (n + 1) := 0
  have hx0 : G.face n 0 x.1 = 1 := (mem_mooreCycles G n).mp x.2 0
  have hz00 : (0 : Fin (n + 3)) = z₀.castSucc.castSucc := Fin.ext rfl
  have hz0c : (0 : Fin (n + 3)) = (0 : Fin (n + 2)).castSucc := Fin.ext rfl
  have hs0x : G.face (n + 1) 0 (G.degen (n + 1) z₀.castSucc x.1) = x.1 := by
    rw [hz00]
    exact G.face_castSucc (n + 1) z₀.castSucc x.1
  have hs1x : G.face (n + 1) 0 (G.degen (n + 1) z₀.succ x.1) = 1 := by
    rw [hz0c, G.face_lt_degen n 0 z₀ x.1 le_rfl, hx0, map_one]
  have hs0y : G.face (n + 1) 0 (G.degen (n + 1) z₀.castSucc y.1) = y.1 := by
    rw [hz00]
    exact G.face_castSucc (n + 1) z₀.castSucc y.1
  unfold degenComm
  simp only [z₀, map_mul, map_inv, hs0x, hs1x, hs0y, inv_one, mul_one]

/-- Vanishing of all positive faces `d_{j.succ}` on `degenComm G n x y`
(`\label{thm:kv-mh-bdry-normal}`). -/
@[simp]
theorem face_succ_degenComm (G : SimplicialGroup.{u}) (n : ℕ) (x y : mooreCycles G n)
    (j : Fin (n + 2)) :
    G.face (n + 1) j.succ (degenComm G n x y) = 1 := by
  let z₀ : Fin (n + 1) := 0
  unfold degenComm
  by_cases hj : j = 0
  · have hjz : j = z₀.castSucc := Fin.ext (by simp [hj, z₀])
    have h11 : z₀.castSucc.succ = z₀.succ.castSucc := Fin.ext rfl
    have hs0x : G.face (n + 1) j.succ (G.degen (n + 1) z₀.castSucc x.1) = x.1 := by
      rw [hjz]
      exact G.face_succ (n + 1) z₀.castSucc x.1
    have hs1x : G.face (n + 1) j.succ (G.degen (n + 1) z₀.succ x.1) = x.1 := by
      rw [hjz, h11]
      exact G.face_castSucc (n + 1) z₀.succ x.1
    simp only [z₀, map_mul, map_inv, hs0x, hs1x, mul_inv_cancel, inv_one, one_mul, mul_one]
  · have hjpos : z₀.val < j.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hj)
    have hyj : G.face n j y.1 = 1 := (mem_mooreCycles G n).mp y.2 j
    have hs0y : G.face (n + 1) j.succ (G.degen (n + 1) z₀.castSucc y.1) = 1 := by
      rw [G.face_gt_degen n j z₀ y.1 hjpos, hyj, map_one]
    simp only [z₀, map_mul, map_inv, hs0y, inv_one, mul_one, mul_inv_cancel]

/-- Membership of `degenComm G n x y` in the horn subgroup `mooreHorns G n`
(`\label{def:kv-mh-degencomm}`). -/
@[simp]
theorem degenComm_mem_horns (G : SimplicialGroup.{u}) (n : ℕ) (x y : mooreCycles G n) :
    degenComm G n x y ∈ mooreHorns G n := by
  refine ⟨fun j ↦ face_succ_degenComm G n x y j, ?_⟩
  rw [face_zero_degenComm]
  exact (x * y * x⁻¹ * y⁻¹).2

/-- Every commutator `x * y * x⁻¹ * y⁻¹` of degree-`(n + 1)` Moore cycles lies in the Moore
boundary subgroup `mooreBdry G n` (`\label{thm:kv-mh-bdry-normal}`). -/
theorem comm_mem_mooreBdry (G : SimplicialGroup.{u}) (n : ℕ) (x y : mooreCycles G n) :
    x * y * x⁻¹ * y⁻¹ ∈ mooreBdry G n := by
  refine Subgroup.mem_map.mpr
    ⟨⟨degenComm G n x y, degenComm_mem_horns G n x y⟩, Subgroup.mem_top _, ?_⟩
  exact Subtype.ext (face_zero_degenComm G n x y)

/-- Normality of the Moore boundary subgroup `mooreBdry G n` inside `mooreCycles G n`
(`\label{thm:kv-mh-bdry-normal}`). -/
instance instMooreBdryNormal (G : SimplicialGroup.{u}) (n : ℕ) :
    (mooreBdry G n).Normal where
  conj_mem b hb g := by
    have hprod : (g * b * g⁻¹ * b⁻¹) * b = g * b * g⁻¹ := by
      group
    rw [← hprod]
    exact (mooreBdry G n).mul_mem (comm_mem_mooreBdry G n g b) hb

/-- Exact identification `mooreRels G n = mooreBdry G n` between the normal-abelianizing relation
subgroup and the Moore boundary subgroup (`\label{thm:kv-mh-bdry-normal}`). -/
theorem mooreRels_eq_mooreBdry (G : SimplicialGroup.{u}) (n : ℕ) :
    mooreRels G n = mooreBdry G n := by
  apply le_antisymm
  · refine Subgroup.normalClosure_le_normal ?_
    rintro c (hc | ⟨x, y, rfl⟩)
    · exact hc
    · exact comm_mem_mooreBdry G n x y
  · intro c hc
    exact Subgroup.subset_normalClosure (Or.inl hc)

/-- Quotient equality criterion in `mooreHomotopy G n`: two Moore cycles represent the same
homotopy class if and only if `x⁻¹ * y ∈ mooreBdry G n` (`\label{thm:kv-mh-bdry-normal}`). -/
theorem ofMul_mk_eq_iff (G : SimplicialGroup.{u}) (n : ℕ) (x y : mooreCycles G n) :
    (Additive.ofMul (QuotientGroup.mk x) : mooreHomotopy G n) =
      Additive.ofMul (QuotientGroup.mk y) ↔ x⁻¹ * y ∈ mooreBdry G n := by
  rw [Equiv.apply_eq_iff_eq, QuotientGroup.eq, mooreRels_eq_mooreBdry]

/-- Exactness criterion at `mooreHomotopy G n`: the class of a Moore cycle `x` vanishes if and only
if `x ∈ mooreBdry G n` (`\label{thm:kv-mh-bdry-normal}`). -/
theorem ofMul_mk_eq_zero_iff (G : SimplicialGroup.{u}) (n : ℕ) (x : mooreCycles G n) :
    (Additive.ofMul (QuotientGroup.mk x) : mooreHomotopy G n) = 0 ↔ x ∈ mooreBdry G n := by
  change Additive.ofMul (QuotientGroup.mk (s := mooreRels G n) x) =
    Additive.ofMul 1 ↔ x ∈ mooreBdry G n
  rw [Equiv.apply_eq_iff_eq, QuotientGroup.eq_one_iff, mooreRels_eq_mooreBdry]

/-! ### 4. Covariant Functoriality and Constant Simplicial Realizations -/

/-- Identity morphism on a simplicial group `G` (`\label{def:kv-mh-functor}`). -/
@[expose] def simplicialId (G : SimplicialGroup.{u}) : SimplicialGroupHom G G where
  app k := MonoidHom.id (G.obj k)
  comm_face _ _ _ := rfl

/-- Evaluation of `simplicialId G` in degree `k` (`\label{def:kv-mh-functor}`). -/
@[simp]
theorem simplicialId_app (G : SimplicialGroup.{u}) (k : ℕ) (x : G.obj k) :
    (simplicialId G).app k x = x :=
  rfl

/-- Composition of morphisms of simplicial groups (`\label{def:kv-mh-functor}`). -/
@[expose] def simplicialComp {G : SimplicialGroup.{u}} {H : SimplicialGroup.{v}}
    {K : SimplicialGroup.{w}} (g : SimplicialGroupHom H K) (f : SimplicialGroupHom G H) :
    SimplicialGroupHom G K where
  app k := (g.app k).comp (f.app k)
  comm_face k j x := by
    simp only [MonoidHom.comp_apply, f.comm_face, g.comm_face]

/-- Evaluation of `simplicialComp g f` in degree `k` (`\label{def:kv-mh-functor}`). -/
@[simp]
theorem simplicialComp_app {G : SimplicialGroup.{u}} {H : SimplicialGroup.{v}}
    {K : SimplicialGroup.{w}} (g : SimplicialGroupHom H K) (f : SimplicialGroupHom G H)
    (k : ℕ) (x : G.obj k) :
    (simplicialComp g f).app k x = g.app k (f.app k x) :=
  rfl

/-- Every morphism of simplicial groups maps `mooreCycles G n` into `mooreCycles H n`
(`\label{thm:kv-mh-functor}`). -/
theorem map_mem_mooreCycles {G : SimplicialGroup.{u}} {H : SimplicialGroup.{v}}
    (f : SimplicialGroupHom G H) (n : ℕ) {x : G.obj (n + 1)} (hx : x ∈ mooreCycles G n) :
    f.app (n + 1) x ∈ mooreCycles H n := by
  rw [mem_mooreCycles] at hx ⊢
  intro j
  rw [← f.comm_face n j x, hx j, map_one]

/-- Induced group homomorphism `mooreCycles G n →* mooreCycles H n` along a morphism of simplicial
groups (`\label{def:kv-mh-functor}`). -/
@[expose] def cycleMap {G : SimplicialGroup.{u}} {H : SimplicialGroup.{v}}
    (f : SimplicialGroupHom G H) (n : ℕ) :
    mooreCycles G n →* mooreCycles H n where
  toFun x := ⟨f.app (n + 1) x.1, map_mem_mooreCycles f n x.2⟩
  map_one' := Subtype.ext (map_one (f.app (n + 1)))
  map_mul' x y := Subtype.ext (map_mul (f.app (n + 1)) x.1 y.1)

/-- Underlying carrier evaluation of `cycleMap f n` (`\label{def:kv-mh-functor}`). -/
@[simp]
theorem coe_cycleMap {G : SimplicialGroup.{u}} {H : SimplicialGroup.{v}}
    (f : SimplicialGroupHom G H) (n : ℕ) (x : mooreCycles G n) :
    (cycleMap f n x : H.obj (n + 1)) = f.app (n + 1) x.1 :=
  rfl

/-- Every morphism of simplicial groups maps `mooreHorns G n` into `mooreHorns H n`
(`\label{thm:kv-mh-functor}`). -/
theorem map_mem_mooreHorns {G : SimplicialGroup.{u}} {H : SimplicialGroup.{v}}
    (f : SimplicialGroupHom G H) (n : ℕ) {w : G.obj (n + 2)} (hw : w ∈ mooreHorns G n) :
    f.app (n + 2) w ∈ mooreHorns H n := by
  refine ⟨fun j ↦ ?_, ?_⟩
  · rw [← f.comm_face (n + 1) j.succ w, hw.1 j, map_one]
  · rw [← f.comm_face (n + 1) 0 w]
    exact map_mem_mooreCycles f n hw.2

/-- Compatibility of `cycleMap f n` with Moore boundary subgroups (`\label{thm:kv-mh-functor}`). -/
theorem cycleMap_mem_mooreBdry {G : SimplicialGroup.{u}} {H : SimplicialGroup.{v}}
    (f : SimplicialGroupHom G H) (n : ℕ) {c : mooreCycles G n} (hc : c ∈ mooreBdry G n) :
    cycleMap f n c ∈ mooreBdry H n := by
  obtain ⟨w, _, rfl⟩ := Subgroup.mem_map.mp hc
  refine Subgroup.mem_map.mpr
    ⟨⟨f.app (n + 2) w.1, map_mem_mooreHorns f n w.2⟩, Subgroup.mem_top _, ?_⟩
  exact Subtype.ext (f.comm_face (n + 1) 0 w.1).symm

/-- Inclusion `mooreRels G n ≤ (mooreRels H n).comap (cycleMap f n)` along any morphism of
simplicial groups (`\label{thm:kv-mh-functor}`). -/
theorem mooreRels_le_comap {G : SimplicialGroup.{u}} {H : SimplicialGroup.{v}}
    (f : SimplicialGroupHom G H) (n : ℕ) :
    mooreRels G n ≤ (mooreRels H n).comap (cycleMap f n) := by
  rw [mooreRels_eq_mooreBdry G n, mooreRels_eq_mooreBdry H n]
  intro c hc
  exact Subgroup.mem_comap.mpr (cycleMap_mem_mooreBdry f n hc)

/-- Induced additive group homomorphism `mooreHomotopy G n →+ mooreHomotopy H n` along a morphism
of simplicial groups (`\label{def:kv-mh-functor}`). -/
@[expose] def homotopyMap {G : SimplicialGroup.{u}} {H : SimplicialGroup.{v}}
    (f : SimplicialGroupHom G H) (n : ℕ) :
    mooreHomotopy G n →+ mooreHomotopy H n where
  toFun a :=
    Additive.ofMul
      (QuotientGroup.map (mooreRels G n) (mooreRels H n)
        (cycleMap f n) (mooreRels_le_comap f n) (Additive.toMul a))
  map_zero' :=
    congrArg Additive.ofMul (map_one _)
  map_add' a b :=
    congrArg Additive.ofMul (map_mul _ (Additive.toMul a) (Additive.toMul b))

/-- Evaluation of `homotopyMap f n` on the homotopy class of a Moore cycle `x`
(`\label{def:kv-mh-functor}`). -/
@[simp]
theorem homotopyMap_ofMul_mk {G : SimplicialGroup.{u}} {H : SimplicialGroup.{v}}
    (f : SimplicialGroupHom G H) (n : ℕ) (x : mooreCycles G n) :
    homotopyMap f n (Additive.ofMul (QuotientGroup.mk x)) =
      Additive.ofMul (QuotientGroup.mk (cycleMap f n x)) :=
  congrArg Additive.ofMul
    (QuotientGroup.map_mk (mooreRels G n) (mooreRels H n)
      (cycleMap f n) (mooreRels_le_comap f n) x)

/-- Identity functoriality of `cycleMap` (`\label{thm:kv-mh-functor}`). -/
@[simp]
theorem cycleMap_id (G : SimplicialGroup.{u}) (n : ℕ) :
    cycleMap (simplicialId G) n = MonoidHom.id (mooreCycles G n) := by
  ext x
  rfl

/-- Composition functoriality of `cycleMap` (`\label{thm:kv-mh-functor}`). -/
theorem cycleMap_comp {G : SimplicialGroup.{u}} {H : SimplicialGroup.{v}}
    {K : SimplicialGroup.{w}} (g : SimplicialGroupHom H K) (f : SimplicialGroupHom G H)
    (n : ℕ) :
    cycleMap (simplicialComp g f) n = (cycleMap g n).comp (cycleMap f n) := by
  ext x
  rfl

/-- Identity functoriality of `homotopyMap` (`\label{thm:kv-mh-functor}`). -/
@[simp]
theorem homotopyMap_id (G : SimplicialGroup.{u}) (n : ℕ) :
    homotopyMap (simplicialId G) n = AddMonoidHom.id (mooreHomotopy G n) := by
  ext a
  obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective (Additive.toMul a)
  have ha : a = Additive.ofMul (QuotientGroup.mk x) := by
    rw [← ofMul_toMul a, ← hx]
  rw [AddMonoidHom.id_apply, ha, homotopyMap_ofMul_mk, cycleMap_id, MonoidHom.id_apply]

/-- Composition functoriality of `homotopyMap` (`\label{thm:kv-mh-functor}`). -/
theorem homotopyMap_comp {G : SimplicialGroup.{u}} {H : SimplicialGroup.{v}}
    {K : SimplicialGroup.{w}} (g : SimplicialGroupHom H K) (f : SimplicialGroupHom G H)
    (n : ℕ) :
    homotopyMap (simplicialComp g f) n = (homotopyMap g n).comp (homotopyMap f n) := by
  ext a
  obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective (Additive.toMul a)
  have ha : a = Additive.ofMul (QuotientGroup.mk x) := by
    rw [← ofMul_toMul a, ← hx]
  rw [AddMonoidHom.comp_apply, ha, homotopyMap_ofMul_mk, homotopyMap_ofMul_mk,
    homotopyMap_ofMul_mk, cycleMap_comp, MonoidHom.comp_apply]

/-- Constant trivial simplicial group `k ↦ PUnit` (`\label{def:kv-mh-const}`). -/
@[expose] def unitSimplicial : SimplicialGroup.{0} where
  obj _ := PUnit
  face _ _ := 1
  degen _ _ := 1
  face_castSucc _ _ _ := rfl
  face_succ _ _ _ := rfl
  face_lt_degen _ _ _ _ _ := rfl
  face_gt_degen _ _ _ _ _ := rfl

/-- Identity morphism on `unitSimplicial` (`\label{def:kv-mh-const}`). -/
@[expose] def unitSimplicialHom : SimplicialGroupHom unitSimplicial unitSimplicial where
  app _ := MonoidHom.id PUnit
  comm_face _ _ _ := rfl

/-- Constant simplicial group with carrier `M` in every degree and identity face and degeneracy
homomorphisms (`\label{def:kv-mh-const}`). -/
@[expose] def constSimplicial (M : Type u) [Group M] : SimplicialGroup.{u} where
  obj _ := M
  face _ _ := MonoidHom.id M
  degen _ _ := MonoidHom.id M
  face_castSucc _ _ _ := rfl
  face_succ _ _ _ := rfl
  face_lt_degen _ _ _ _ _ := rfl
  face_gt_degen _ _ _ _ _ := rfl

/-- Evaluation of face homomorphisms on `constSimplicial M` (`\label{def:kv-mh-const}`). -/
@[simp]
theorem constSimplicial_face (M : Type u) [Group M] (k : ℕ) (j : Fin (k + 2)) (x : M) :
    (constSimplicial M).face k j x = x :=
  rfl

/-- Evaluation of degeneracy homomorphisms on `constSimplicial M` (`\label{def:kv-mh-const}`). -/
@[simp]
theorem constSimplicial_degen (M : Type u) [Group M] (k : ℕ) (j : Fin (k + 1)) (x : M) :
    (constSimplicial M).degen k j x = x :=
  rfl

/-- Vanishing `mooreCycles (constSimplicial M) n = ⊥` of all positive-degree Moore cycle subgroups
of a constant simplicial group (`\label{prop:kv-mh-const}`). -/
theorem mooreCycles_const (M : Type u) [Group M] (n : ℕ) :
    mooreCycles (constSimplicial M) n = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  intro x hx
  exact (mem_mooreCycles (constSimplicial M) n).mp hx 0

/-- Triviality of all positive-degree Moore homotopy groups `mooreHomotopy (constSimplicial M) n`
of a constant simplicial group (`\label{prop:kv-mh-const}`). -/
theorem subsingleton_const_homotopy (M : Type u) [Group M] (n : ℕ) :
    Subsingleton (mooreHomotopy (constSimplicial M) n) := by
  refine ⟨fun a b ↦ ?_⟩
  obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective (Additive.toMul a)
  obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective (Additive.toMul b)
  have ha : a = Additive.ofMul (QuotientGroup.mk x) := by
    rw [← ofMul_toMul a, ← hx]
  have hb : b = Additive.ofMul (QuotientGroup.mk y) := by
    rw [← ofMul_toMul b, ← hy]
  have hx1 : x = 1 := Subtype.ext ((mem_mooreCycles (constSimplicial M) n).mp x.2 0)
  have hy1 : y = 1 := Subtype.ext ((mem_mooreCycles (constSimplicial M) n).mp y.2 0)
  rw [ha, hb, hx1, hy1]

/-- Concrete ground producer exercising `addTorsionSubgroup`, `finite_of_fg_torsion`, `modQuotMk`,
`HasFactorialCoker`, and `unitSimplicialHom` (`\label{prop:kv-mh-const}`). -/
theorem ground_torsion_and_quot :
    (0 : ℤ) ∈ addTorsionSubgroup ℤ ∧
      Finite Unit ∧
      Function.Surjective (modQuotMk 3 ℤ) ∧
      unitSimplicialHom.app 0 PUnit.unit = PUnit.unit ∧
      HasFactorialCoker 2 (0 : mooreHomotopy unitSimplicial 0 →+ Unit) := by
  refine ⟨(addTorsionSubgroup ℤ).zero_mem, ?_, surjective_modQuotMk 3 ℤ, rfl, ?_⟩
  · exact finite_of_fg_torsion Unit
      (AddGroup.fg_iff.mpr ⟨∅, Subsingleton.elim _ _, Set.finite_empty⟩)
      fun _ ↦ ⟨1, Nat.one_pos, Subsingleton.elim _ _⟩
  · rw [hasFactorialCoker_iff]
    exact ⟨le_rfl, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩

/-- Concrete ground producer over `Multiplicative ℤ` for `constSimplicial`, `degenComm`,
`simplicialId`, and `simplicialComp` (`\label{prop:kv-mh-const}`). -/
theorem ground_const_simplicial :
    degenComm (constSimplicial (Multiplicative ℤ)) 0 1 1 = 1 ∧
      (simplicialId (constSimplicial (Multiplicative ℤ))).app 0
          (Multiplicative.ofAdd (1 : ℤ)) = Multiplicative.ofAdd (1 : ℤ) ∧
      (simplicialComp
          (simplicialId (constSimplicial (Multiplicative ℤ)))
          (simplicialId (constSimplicial (Multiplicative ℤ)))).app 0
          (Multiplicative.ofAdd (1 : ℤ)) = Multiplicative.ofAdd (1 : ℤ) :=
  ⟨rfl, rfl, rfl⟩

/-- Concrete ground producer over `Multiplicative ℤ` for `cycleMap`, `homotopyMap`, and
`mooreHomotopy` (`\label{prop:kv-mh-const}`). -/
theorem ground_const_homotopy :
    cycleMap (simplicialId (constSimplicial (Multiplicative ℤ))) 0 1 = 1 ∧
      homotopyMap (simplicialId (constSimplicial (Multiplicative ℤ))) 0 0 = 0 ∧
      Subsingleton (mooreHomotopy (constSimplicial (Multiplicative ℤ)) 0) :=
  ⟨rfl, map_zero _, subsingleton_const_homotopy (Multiplicative ℤ) 0⟩

end PaperLib.Algebra.KTheory.KaroubiVillamayor.MooreHomotopy
