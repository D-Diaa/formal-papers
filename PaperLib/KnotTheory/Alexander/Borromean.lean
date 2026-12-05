module

public import PaperLib.AlgebraicTopology.Cellular.ReidemeisterTorsion.FoxJacobian
public import Mathlib.GroupTheory.PresentedGroup

/-!
# Borromean Link Group, Wirtinger Symmetry, and Fox Jacobian

Group presentation, Wirtinger product identity and third-relator redundancy, order-$3$ cyclic
symmetry, abelianization, split Brunnian quotient, and $2 \times 3$ Fox Jacobian factorization for
the Borromean link group $G_B = \langle x_0, x_1, x_2 \mid r, s \rangle$.

## Main definitions

- `PaperLib.KnotTheory.BorromeanGroup`, `PaperLib.KnotTheory.BorromeanGroup.relR`,
  `PaperLib.KnotTheory.BorromeanGroup.relS`, `PaperLib.KnotTheory.BorromeanGroup.relW`,
  `PaperLib.KnotTheory.BorromeanGroup.a`, `PaperLib.KnotTheory.BorromeanGroup.b`,
  `PaperLib.KnotTheory.BorromeanGroup.c`, `PaperLib.KnotTheory.BorromeanGroup.lift`,
  `PaperLib.KnotTheory.BorromeanGroup.wirtingerEquiv`,
  `PaperLib.KnotTheory.BorromeanGroup.rotEquiv`,
  `PaperLib.KnotTheory.BorromeanGroup.abelianizationEquiv`,
  `PaperLib.KnotTheory.BorromeanGroup.brunnianQuot`,
  `PaperLib.KnotTheory.BorromeanGroup.brunnianSection`,
  `PaperLib.KnotTheory.BorromeanGroup.toGroupRingHom`,
  `PaperLib.KnotTheory.BorromeanGroup.foxJacobian`,
  `PaperLib.KnotTheory.BorromeanGroup.reducedMinorZero`.

## Main results

- `PaperLib.KnotTheory.borromean_relator_product_eq_one`,
  `PaperLib.KnotTheory.borromean_third_relator_eq_one`,
  `PaperLib.KnotTheory.BorromeanGroup.rotEquiv_pow_three`,
  `PaperLib.KnotTheory.BorromeanGroup.brunnianQuot_comp_brunnianSection`,
  `PaperLib.KnotTheory.BorromeanGroup.brunnianQuot_surjective`,
  `PaperLib.KnotTheory.BorromeanGroup.foxJacobian_eq`,
  `PaperLib.KnotTheory.BorromeanGroup.foxJacobian_submatrix_zero_eq`.

## References

- D. Rolfsen, *Knots and Links*, Mathematics Lecture Series 7, Publish or Perish, 1976,
  ISBN 0-914098-16-0.
- R. H. Fox, *Free Differential Calculus. I: Derivation in the Free Group Ring*,
  Ann. of Math. (2) 57 (1953), 547–560, doi:10.2307/1969736.
- J. Milnor, *Link Groups*, Ann. of Math. (2) 59 (1954), 177–195, doi:10.2307/1969685.
- R. H. Crowell and R. H. Fox, *Introduction to Knot Theory*, GTM 57, Springer, 1977,
  doi:10.1007/978-1-4612-9935-6.
-/

public section

open scoped commutatorElement

namespace PaperLib.KnotTheory

/-! ### Wirtinger Identity and Fox Commutator Helpers -/

section WirtingerIdentity

/-- In every group $G$, the product of $[u, [z, v^{-1}]]$, the $(u z u^{-1} v^{-1})$-conjugate of
$[v, [u, z^{-1}]]$, and the $(u z v^{-1} z^{-1})$-conjugate of $[z, [v, u^{-1}]]$ equals $1$. -/
theorem borromean_relator_product_eq_one {G : Type*} [Group G] (u v z : G) :
    ⁅u, ⁅z, v⁻¹⁆⁆ * ((u * z * u⁻¹ * v⁻¹) * ⁅v, ⁅u, z⁻¹⁆⁆ * (u * z * u⁻¹ * v⁻¹)⁻¹) *
      ((u * z * v⁻¹ * z⁻¹) * ⁅z, ⁅v, u⁻¹⁆⁆ * (u * z * v⁻¹ * z⁻¹)⁻¹) = 1 := by
  simp only [commutatorElement_def]; group

/-- In every group $G$, $[u, [z, v^{-1}]] = 1$ and $[v, [u, z^{-1}]] = 1$ imply $[z, [v, u^{-1}]] =
1$. -/
theorem borromean_third_relator_eq_one {G : Type*} [Group G] {u v z : G}
    (hr : ⁅u, ⁅z, v⁻¹⁆⁆ = 1) (hs : ⁅v, ⁅u, z⁻¹⁆⁆ = 1) : ⁅z, ⁅v, u⁻¹⁆⁆ = 1 := by
  have h := borromean_relator_product_eq_one u v z
  rw [hr, hs, mul_one, mul_inv_cancel, one_mul, one_mul] at h
  simpa [mul_assoc] using congr_arg (fun x ↦ (u * z * v⁻¹ * z⁻¹)⁻¹ * x * (u * z * v⁻¹ * z⁻¹)) h

private lemma foxGroupDeriv_commutatorElement {α : Type*} (i : α) (u v : FreeGroup α) :
    FreeGroup.foxGroupDeriv i ⁅u, v⁆ =
      (1 - MonoidAlgebra.of ℤ (FreeGroup α) (u * v * u⁻¹)) * FreeGroup.foxGroupDeriv i u +
        (MonoidAlgebra.of ℤ (FreeGroup α) u - MonoidAlgebra.of ℤ (FreeGroup α) ⁅u, v⁆) *
          FreeGroup.foxGroupDeriv i v := by
  rw [commutatorElement_def, FreeGroup.foxGroupDeriv_mul, FreeGroup.foxGroupDeriv_mul,
    FreeGroup.foxGroupDeriv_mul, FreeGroup.foxGroupDeriv_inv, FreeGroup.foxGroupDeriv_inv]
  simp only [map_mul, sub_mul, one_mul, neg_mul, mul_neg, ← mul_assoc]; abel

private lemma map_foxGroupDeriv_commutatorElement_of_eq_one {α R : Type*} [Ring R]
    (ρ : MonoidAlgebra ℤ (FreeGroup α) →+* R) (i : α) (u v : FreeGroup α)
    (h : ρ (MonoidAlgebra.of ℤ (FreeGroup α) ⁅u, v⁆) = 1) :
    ρ (FreeGroup.foxGroupDeriv i ⁅u, v⁆) =
      (1 - ρ (MonoidAlgebra.of ℤ (FreeGroup α) v)) * ρ (FreeGroup.foxGroupDeriv i u) +
        (ρ (MonoidAlgebra.of ℤ (FreeGroup α) u) - 1) * ρ (FreeGroup.foxGroupDeriv i v) := by
  have huv : u * v * u⁻¹ = ⁅u, v⁆ * v := by simp only [commutatorElement_def]; group
  have hρuv : ρ (MonoidAlgebra.of ℤ (FreeGroup α) (u * v * u⁻¹)) =
      ρ (MonoidAlgebra.of ℤ (FreeGroup α) v) := by rw [huv, map_mul, RingHom.map_mul, h, one_mul]
  rw [foxGroupDeriv_commutatorElement, map_add, RingHom.map_mul, RingHom.map_mul, map_sub, map_sub,
    RingHom.map_one, hρuv, h]

private lemma foxGroupDeriv_commutator_of_inv_left {α : Type*} {j k : α} (hkj : k ≠ j) :
    FreeGroup.foxGroupDeriv j ⁅FreeGroup.of j, (FreeGroup.of k)⁻¹⁆ =
      1 - MonoidAlgebra.of ℤ (FreeGroup α)
        (FreeGroup.of j * (FreeGroup.of k)⁻¹ * (FreeGroup.of j)⁻¹) := by
  rw [foxGroupDeriv_commutatorElement, FreeGroup.foxGroupDeriv_of_self,
    FreeGroup.foxGroupDeriv_of_inv_ne hkj, mul_one, mul_zero, add_zero]

private lemma foxGroupDeriv_commutator_of_inv_right {α : Type*} {j k : α} (hjk : j ≠ k) :
    FreeGroup.foxGroupDeriv k ⁅FreeGroup.of j, (FreeGroup.of k)⁻¹⁆ =
      MonoidAlgebra.of ℤ (FreeGroup α)
        (FreeGroup.of j * (FreeGroup.of k)⁻¹ * (FreeGroup.of j)⁻¹) *
        (1 - MonoidAlgebra.of ℤ (FreeGroup α) (FreeGroup.of j)) := by
  rw [foxGroupDeriv_commutatorElement, FreeGroup.foxGroupDeriv_of_ne hjk,
    FreeGroup.foxGroupDeriv_of_inv_self, mul_zero, zero_add, sub_mul, mul_neg, mul_neg,
    ← map_mul, ← map_mul]
  have h1 : FreeGroup.of j * (FreeGroup.of k)⁻¹ * (FreeGroup.of j)⁻¹ * FreeGroup.of j =
      FreeGroup.of j * (FreeGroup.of k)⁻¹ := by group
  have h2 : ⁅FreeGroup.of j, (FreeGroup.of k)⁻¹⁆ * (FreeGroup.of k)⁻¹ =
      FreeGroup.of j * (FreeGroup.of k)⁻¹ * (FreeGroup.of j)⁻¹ := by
    simp only [commutatorElement_def]; group
  rw [mul_sub, mul_one, ← map_mul, h1, h2]; abel

private lemma foxGroupDeriv_commutator_of_inv_ne {α : Type*} {i j k : α}
    (hji : j ≠ i) (hki : k ≠ i) :
    FreeGroup.foxGroupDeriv i ⁅FreeGroup.of j, (FreeGroup.of k)⁻¹⁆ = 0 := by
  rw [foxGroupDeriv_commutatorElement, FreeGroup.foxGroupDeriv_of_ne hji,
    FreeGroup.foxGroupDeriv_of_inv_ne hki, mul_zero, mul_zero, add_zero]

end WirtingerIdentity

/-! ### The Borromean Link Group and Its $2 \times 3$ Fox Jacobian -/

namespace BorromeanGroup

/-- First Borromean defining relator $r = [x_0, [x_2, x_1^{-1}]] \in F_3$. -/
def relR : FreeGroup (Fin 3) :=
  ⁅FreeGroup.of (0 : Fin 3), ⁅FreeGroup.of (2 : Fin 3), (FreeGroup.of (1 : Fin 3))⁻¹⁆⁆

lemma relR_def : relR =
    ⁅FreeGroup.of (0 : Fin 3), ⁅FreeGroup.of (2 : Fin 3), (FreeGroup.of (1 : Fin 3))⁻¹⁆⁆ := by
  rw [relR]

/-- Second Borromean defining relator $s = [x_1, [x_0, x_2^{-1}]] \in F_3$. -/
def relS : FreeGroup (Fin 3) :=
  ⁅FreeGroup.of (1 : Fin 3), ⁅FreeGroup.of (0 : Fin 3), (FreeGroup.of (2 : Fin 3))⁻¹⁆⁆

lemma relS_def : relS =
    ⁅FreeGroup.of (1 : Fin 3), ⁅FreeGroup.of (0 : Fin 3), (FreeGroup.of (2 : Fin 3))⁻¹⁆⁆ := by
  rw [relS]

/-- Third Wirtinger relator $w = [x_2, [x_1, x_0^{-1}]] \in F_3$. -/
def relW : FreeGroup (Fin 3) :=
  ⁅FreeGroup.of (2 : Fin 3), ⁅FreeGroup.of (1 : Fin 3), (FreeGroup.of (0 : Fin 3))⁻¹⁆⁆

lemma relW_def : relW =
    ⁅FreeGroup.of (2 : Fin 3), ⁅FreeGroup.of (1 : Fin 3), (FreeGroup.of (0 : Fin 3))⁻¹⁆⁆ := by
  rw [relW]

/-- Two-element defining relator set $\{r, s\} \subseteq F_3$ of the Borromean link group. -/
def relSet : Set (FreeGroup (Fin 3)) := {relR, relS}

@[simp, grind =] lemma mem_relSet_iff (u : FreeGroup (Fin 3)) :
    u ∈ relSet ↔ u = relR ∨ u = relS := by
  simp only [relSet, Set.mem_insert_iff, Set.mem_singleton_iff]

/-- Symmetric three-element Wirtinger relator set $\{r, s, w\} \subseteq F_3$. -/
def wirtingerRelSet : Set (FreeGroup (Fin 3)) := {relR, relS, relW}

@[simp, grind =] lemma mem_wirtingerRelSet_iff (u : FreeGroup (Fin 3)) :
    u ∈ wirtingerRelSet ↔ u = relR ∨ u = relS ∨ u = relW := by
  simp only [wirtingerRelSet, Set.mem_insert_iff, Set.mem_singleton_iff]

end BorromeanGroup

/-- The Borromean link group $G_B = \langle x_0, x_1, x_2 \mid r, s \rangle$. -/
@[expose] def BorromeanGroup : Type := PresentedGroup BorromeanGroup.relSet

namespace BorromeanGroup

lemma borromeanGroup_def : BorromeanGroup = PresentedGroup relSet := rfl

/-- Group structure on `PaperLib.KnotTheory.BorromeanGroup`. -/
instance instGroup : Group BorromeanGroup := inferInstanceAs (Group (PresentedGroup relSet))

/-- Quotient homomorphism $F_3 \to G_B$. -/
def mk : FreeGroup (Fin 3) →* BorromeanGroup := PresentedGroup.mk relSet

/-- First meridian generator $a = \bar{x}_0 \in G_B$. -/
def a : BorromeanGroup := PresentedGroup.of (rels := relSet) 0

lemma a_def : a = PresentedGroup.of (rels := relSet) 0 := by rw [a]

/-- Second meridian generator $b = \bar{x}_1 \in G_B$. -/
def b : BorromeanGroup := PresentedGroup.of (rels := relSet) 1

lemma b_def : b = PresentedGroup.of (rels := relSet) 1 := by rw [b]

/-- Third meridian generator $c = \bar{x}_2 \in G_B$. -/
def c : BorromeanGroup := PresentedGroup.of (rels := relSet) 2

lemma c_def : c = PresentedGroup.of (rels := relSet) 2 := by rw [c]

@[simp, grind =] lemma mk_of_zero : mk (FreeGroup.of 0) = a := by rw [mk, a]; rfl

@[simp, grind =] lemma mk_of_one : mk (FreeGroup.of 1) = b := by rw [mk, b]; rfl

@[simp, grind =] lemma mk_of_two : mk (FreeGroup.of 2) = c := by rw [mk, c]; rfl

@[simp, grind =] lemma mk_relR : mk relR = 1 := PresentedGroup.one_of_mem (rels := relSet) (by simp)

@[simp, grind =] lemma mk_relS : mk relS = 1 := PresentedGroup.one_of_mem (rels := relSet) (by simp)

/-- First defining commutator relation $[a, [c, b^{-1}]] = 1$ in $G_B$. -/
theorem rel_r : ⁅a, ⁅c, b⁻¹⁆⁆ = 1 := by have h := mk_relR; rw [relR_def] at h; simpa using h

/-- Second defining commutator relation $[b, [a, c^{-1}]] = 1$ in $G_B$. -/
theorem rel_s : ⁅b, ⁅a, c⁻¹⁆⁆ = 1 := by have h := mk_relS; rw [relS_def] at h; simpa using h

/-- Redundant third Wirtinger commutator relation $[c, [b, a^{-1}]] = 1$ in $G_B$. -/
theorem rel_w : ⁅c, ⁅b, a⁻¹⁆⁆ = 1 := borromean_third_relator_eq_one rel_r rel_s

@[simp, grind =] lemma mk_relW : mk relW = 1 := by simpa [relW_def] using rel_w

private lemma lift_rels {G : Type*} [Group G] {u v z : G}
    (hr : ⁅u, ⁅z, v⁻¹⁆⁆ = 1) (hs : ⁅v, ⁅u, z⁻¹⁆⁆ = 1)
    (r : FreeGroup (Fin 3)) (hmem : r ∈ relSet) : FreeGroup.lift ![u, v, z] r = 1 := by
  rcases (mem_relSet_iff r).mp hmem with rfl | rfl
  · simpa [relR_def] using hr
  · simpa [relS_def] using hs

/-- Universal lift from `PaperLib.KnotTheory.BorromeanGroup` to any group $G$. -/
def lift {G : Type*} [Group G] (u v z : G) (hr : ⁅u, ⁅z, v⁻¹⁆⁆ = 1) (hs : ⁅v, ⁅u, z⁻¹⁆⁆ = 1) :
    BorromeanGroup →* G := PresentedGroup.toGroup (rels := relSet) (lift_rels hr hs)

@[simp, grind =] lemma lift_a {G : Type*} [Group G] (u v z : G)
    (hr : ⁅u, ⁅z, v⁻¹⁆⁆ = 1) (hs : ⁅v, ⁅u, z⁻¹⁆⁆ = 1) : lift u v z hr hs a = u :=
  PresentedGroup.toGroup.of (rels := relSet) (lift_rels hr hs) (x := (0 : Fin 3))

@[simp, grind =] lemma lift_b {G : Type*} [Group G] (u v z : G)
    (hr : ⁅u, ⁅z, v⁻¹⁆⁆ = 1) (hs : ⁅v, ⁅u, z⁻¹⁆⁆ = 1) : lift u v z hr hs b = v :=
  PresentedGroup.toGroup.of (rels := relSet) (lift_rels hr hs) (x := (1 : Fin 3))

@[simp, grind =] lemma lift_c {G : Type*} [Group G] (u v z : G)
    (hr : ⁅u, ⁅z, v⁻¹⁆⁆ = 1) (hs : ⁅v, ⁅u, z⁻¹⁆⁆ = 1) : lift u v z hr hs c = z :=
  PresentedGroup.toGroup.of (rels := relSet) (lift_rels hr hs) (x := (2 : Fin 3))

@[ext] lemma hom_ext {G : Type*} [Group G] {f g : BorromeanGroup →* G}
    (ha : f a = g a) (hb : f b = g b) (hc : f c = g c) : f = g :=
  PresentedGroup.ext (rels := relSet) fun i ↦ by fin_cases i <;> assumption

/-- Canonical group isomorphism $G_B \simeq \langle x_0, x_1, x_2 \mid r, s, w \rangle$. -/
def wirtingerEquiv : BorromeanGroup ≃* PresentedGroup wirtingerRelSet :=
  QuotientGroup.congr (Subgroup.normalClosure relSet) (Subgroup.normalClosure wirtingerRelSet)
    (MulEquiv.refl (FreeGroup (Fin 3))) (by
      have hnc : Subgroup.normalClosure wirtingerRelSet = Subgroup.normalClosure relSet :=
        le_antisymm (Subgroup.normalClosure_le_normal fun u hu ↦ by
          rcases (mem_wirtingerRelSet_iff u).mp hu with rfl | rfl | rfl
          · exact Subgroup.subset_normalClosure (by simp)
          · exact Subgroup.subset_normalClosure (by simp)
          · exact (PresentedGroup.mk_eq_one_iff (rels := relSet)).mp mk_relW)
          (Subgroup.normalClosure_mono fun u hu ↦ by
            rcases (mem_relSet_iff u).mp hu with rfl | rfl <;> simp)
      simpa using hnc.symm)

@[simp, grind =] lemma wirtingerEquiv_mk (w : FreeGroup (Fin 3)) :
    wirtingerEquiv (mk w) = PresentedGroup.mk wirtingerRelSet w := by rw [wirtingerEquiv, mk]; rfl

@[simp, grind =] lemma wirtingerEquiv_symm_mk (w : FreeGroup (Fin 3)) :
    wirtingerEquiv.symm (PresentedGroup.mk wirtingerRelSet w) = mk w := by
  rw [wirtingerEquiv, mk]; rfl

private def rotHom : BorromeanGroup →* BorromeanGroup := lift b c a rel_s rel_w

private def rotInvHom : BorromeanGroup →* BorromeanGroup := lift c a b rel_w rel_r

/-- Order-$3$ cyclic permutation automorphism $(a, b, c) \mapsto (b, c, a)$ of $G_B$. -/
def rotEquiv : BorromeanGroup ≃* BorromeanGroup :=
  MonoidHom.toMulEquiv rotHom rotInvHom (by ext <;> simp [rotHom, rotInvHom])
    (by ext <;> simp [rotHom, rotInvHom])

@[simp, grind =] lemma rotEquiv_a : rotEquiv a = b := by simp [rotEquiv, rotHom]

@[simp, grind =] lemma rotEquiv_b : rotEquiv b = c := by simp [rotEquiv, rotHom]

@[simp, grind =] lemma rotEquiv_c : rotEquiv c = a := by simp [rotEquiv, rotHom]

@[simp, grind =] lemma rotEquiv_symm_a : rotEquiv.symm a = c := by simp [rotEquiv, rotInvHom]

@[simp, grind =] lemma rotEquiv_symm_b : rotEquiv.symm b = a := by simp [rotEquiv, rotInvHom]

@[simp, grind =] lemma rotEquiv_symm_c : rotEquiv.symm c = b := by simp [rotEquiv, rotInvHom]

/-- The cyclic permutation automorphism `PaperLib.KnotTheory.BorromeanGroup.rotEquiv` has cube equal
to $1$ in $\mathrm{MulAut}(G_B)$. -/
theorem rotEquiv_pow_three : (rotEquiv : MulAut BorromeanGroup) ^ 3 = 1 := by
  ext g
  have hcomp : (rotEquiv.toMonoidHom.comp rotEquiv.toMonoidHom).comp rotEquiv.toMonoidHom =
      MonoidHom.id BorromeanGroup := by ext <;> simp
  simpa [pow_succ, MulAut.mul_def, MulAut.one_def] using DFunLike.congr_fun hcomp g

private def toMultFinThree : BorromeanGroup →* Multiplicative (Fin 3 → ℤ) :=
  lift (Multiplicative.ofAdd (Pi.single 0 1)) (Multiplicative.ofAdd (Pi.single 1 1))
    (Multiplicative.ofAdd (Pi.single 2 1))
    (Commute.all _ _).commutator_eq (Commute.all _ _).commutator_eq

private def prodToAbelianization : Multiplicative (Fin 3 →
    ℤ) →* Group.Abelianization BorromeanGroup where
  toFun v := (Group.Abelianization.of a) ^ (Multiplicative.toAdd v 0) *
    (Group.Abelianization.of b) ^ (Multiplicative.toAdd v 1) *
    (Group.Abelianization.of c) ^ (Multiplicative.toAdd v 2)
  map_one' := by simp
  map_mul' u v := by
    simp only [toAdd_mul, Pi.add_apply, zpow_add]
    rw [mul_mul_mul_comm (Group.Abelianization.of a ^ Multiplicative.toAdd u 0)
      (Group.Abelianization.of a ^ Multiplicative.toAdd v 0)
      (Group.Abelianization.of b ^ Multiplicative.toAdd u 1)
      (Group.Abelianization.of b ^ Multiplicative.toAdd v 1), mul_mul_mul_comm]

/-- Canonical abelianization isomorphism
$G_B^{\mathrm{ab}} \simeq \mathrm{Multiplicative}(\mathrm{Fin}\,3 \to \mathbb{Z})$. -/
def abelianizationEquiv : Group.Abelianization BorromeanGroup ≃* Multiplicative (Fin 3 → ℤ) :=
  MonoidHom.toMulEquiv (Group.Abelianization.lift toMultFinThree) prodToAbelianization
    (by apply Group.Abelianization.hom_ext; ext <;> simp [toMultFinThree, prodToAbelianization])
    (MonoidHom.ext fun v ↦ Multiplicative.toAdd.injective (funext fun i ↦ by
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply, prodToAbelianization, toMultFinThree,
        MonoidHom.coe_mk, OneHom.coe_mk, map_mul, map_zpow, Group.Abelianization.lift_apply_of,
        lift_a, lift_b, lift_c, toAdd_mul, toAdd_zpow, toAdd_ofAdd, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      fin_cases i <;> simp))

@[simp, grind =] lemma abelianizationEquiv_of_a :
    abelianizationEquiv (Group.Abelianization.of a) = Multiplicative.ofAdd (Pi.single 0 1) := by
  simp [abelianizationEquiv, toMultFinThree]

@[simp, grind =] lemma abelianizationEquiv_of_b :
    abelianizationEquiv (Group.Abelianization.of b) = Multiplicative.ofAdd (Pi.single 1 1) := by
  simp [abelianizationEquiv, toMultFinThree]

@[simp, grind =] lemma abelianizationEquiv_of_c :
    abelianizationEquiv (Group.Abelianization.of c) = Multiplicative.ofAdd (Pi.single 2 1) := by
  simp [abelianizationEquiv, toMultFinThree]

@[simp, grind =] lemma abelianizationEquiv_symm_ofAdd (v : Fin 3 → ℤ) :
    abelianizationEquiv.symm (Multiplicative.ofAdd v) =
      (Group.Abelianization.of a) ^ (v 0) * (Group.Abelianization.of b) ^ (v 1) *
        (Group.Abelianization.of c) ^ (v 2) := by rw [abelianizationEquiv]; rfl

/-- Brunnian quotient homomorphism $G_B \twoheadrightarrow F_2$ killing $c \mapsto 1$. -/
def brunnianQuot : BorromeanGroup →* FreeGroup (Fin 2) :=
  lift (FreeGroup.of 0) (FreeGroup.of 1) 1 (by simp) (by simp)

lemma brunnianQuot_def :
    brunnianQuot = lift (FreeGroup.of 0) (FreeGroup.of 1) 1 (by simp) (by simp) := by
  rw [brunnianQuot]

@[simp, grind =] lemma brunnianQuot_a : brunnianQuot a = FreeGroup.of 0 := lift_a ..

@[simp, grind =] lemma brunnianQuot_b : brunnianQuot b = FreeGroup.of 1 := lift_b ..

@[simp, grind =] lemma brunnianQuot_c : brunnianQuot c = 1 := lift_c ..

/-- Splitting homomorphism $F_2 \to G_B$ sending $(x_0, x_1) \mapsto (a, b)$. -/
def brunnianSection : FreeGroup (Fin 2) →* BorromeanGroup := FreeGroup.lift ![a, b]

lemma brunnianSection_def : brunnianSection = FreeGroup.lift ![a, b] := by rw [brunnianSection]

@[simp, grind =] lemma brunnianSection_of_zero : brunnianSection (FreeGroup.of 0) = a := by
  simp [brunnianSection]

@[simp, grind =] lemma brunnianSection_of_one : brunnianSection (FreeGroup.of 1) = b := by
  simp [brunnianSection]

/-- `PaperLib.KnotTheory.BorromeanGroup.brunnianSection` is a right-inverse section of
`brunnianQuot`. -/
@[simp, grind =] theorem brunnianQuot_comp_brunnianSection :
    brunnianQuot.comp brunnianSection = MonoidHom.id (FreeGroup (Fin 2)) :=
  FreeGroup.ext_hom _ _ fun i ↦ by fin_cases i <;> simp

/-- Killing $c \mapsto 1$ defines a surjective homomorphism $G_B \twoheadrightarrow F_2$. -/
theorem brunnianQuot_surjective : Function.Surjective brunnianQuot :=
  Function.RightInverse.surjective (DFunLike.congr_fun brunnianQuot_comp_brunnianSection)

/-- Canonical integral group-ring projection $\mathbb{Z}[F_3] \to \mathbb{Z}[G_B]$. -/
noncomputable def toGroupRingHom :
    MonoidAlgebra ℤ (FreeGroup (Fin 3)) →+* MonoidAlgebra ℤ BorromeanGroup :=
  MonoidAlgebra.mapDomainRingHom ℤ mk

@[simp, grind =] lemma toGroupRingHom_single (w : FreeGroup (Fin 3)) (n : ℤ) :
    toGroupRingHom (MonoidAlgebra.single w n) = MonoidAlgebra.single (mk w) n := by
  simp [toGroupRingHom]

@[grind =] lemma toGroupRingHom_of (w : FreeGroup (Fin 3)) :
    toGroupRingHom (MonoidAlgebra.of ℤ (FreeGroup (Fin 3)) w) =
      MonoidAlgebra.of ℤ BorromeanGroup (mk w) := by simp [MonoidAlgebra.of_apply]

/-- The $2 \times 3$ Fox Jacobian matrix $J_B$ of $(r, s)$ over $\mathbb{Z}[G_B]$. -/
noncomputable def foxJacobian : Matrix (Fin 2) (Fin 3) (MonoidAlgebra ℤ BorromeanGroup) :=
  PaperLib.FreeGroup.foxJacobianMatrix ![relR, relS] toGroupRingHom

lemma foxJacobian_def :
    foxJacobian = PaperLib.FreeGroup.foxJacobianMatrix ![relR, relS] toGroupRingHom := by
  rw [foxJacobian]

@[simp, grind =] lemma foxJacobian_apply (i : Fin 2) (j : Fin 3) :
    foxJacobian i j = toGroupRingHom (FreeGroup.foxGroupDeriv j (![relR, relS] i)) := by
  rw [foxJacobian, PaperLib.FreeGroup.foxJacobianMatrix_apply]

/-- Closed-form $2 \times 3$ matrix identity for
`PaperLib.KnotTheory.BorromeanGroup.foxJacobian`. -/
theorem foxJacobian_eq :
    foxJacobian = Matrix.of
      ![![1 - MonoidAlgebra.of ℤ BorromeanGroup ⁅c, b⁻¹⁆,
          (MonoidAlgebra.of ℤ BorromeanGroup a - 1) *
            MonoidAlgebra.of ℤ BorromeanGroup (c * b⁻¹ * c⁻¹) *
            (1 - MonoidAlgebra.of ℤ BorromeanGroup c),
          (MonoidAlgebra.of ℤ BorromeanGroup a - 1) *
            (1 - MonoidAlgebra.of ℤ BorromeanGroup (c * b⁻¹ * c⁻¹))],
        ![(MonoidAlgebra.of ℤ BorromeanGroup b - 1) *
            (1 - MonoidAlgebra.of ℤ BorromeanGroup (a * c⁻¹ * a⁻¹)),
          1 - MonoidAlgebra.of ℤ BorromeanGroup ⁅a, c⁻¹⁆,
          (MonoidAlgebra.of ℤ BorromeanGroup b - 1) *
            MonoidAlgebra.of ℤ BorromeanGroup (a * c⁻¹ * a⁻¹) *
            (1 - MonoidAlgebra.of ℤ BorromeanGroup a)]] := by
  have hr : toGroupRingHom (MonoidAlgebra.of ℤ _ relR) = 1 := by
    rw [toGroupRingHom_of, mk_relR, map_one]
  have hs : toGroupRingHom (MonoidAlgebra.of ℤ _ relS) = 1 := by
    rw [toGroupRingHom_of, mk_relS, map_one]
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, foxJacobian_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  · rw [relR_def, map_foxGroupDeriv_commutatorElement_of_eq_one toGroupRingHom 0 _ _ hr,
      FreeGroup.foxGroupDeriv_of_self, foxGroupDeriv_commutator_of_inv_ne (by decide) (by decide)]
    simp
  · rw [relR_def, map_foxGroupDeriv_commutatorElement_of_eq_one toGroupRingHom 1 _ _ hr,
      FreeGroup.foxGroupDeriv_of_ne (by decide), foxGroupDeriv_commutator_of_inv_right (by decide)]
    simp [mul_assoc]
  · rw [relR_def, map_foxGroupDeriv_commutatorElement_of_eq_one toGroupRingHom 2 _ _ hr,
      FreeGroup.foxGroupDeriv_of_ne (by decide), foxGroupDeriv_commutator_of_inv_left (by decide)]
    simp
  · rw [relS_def, map_foxGroupDeriv_commutatorElement_of_eq_one toGroupRingHom 0 _ _ hs,
      FreeGroup.foxGroupDeriv_of_ne (by decide), foxGroupDeriv_commutator_of_inv_left (by decide)]
    simp
  · rw [relS_def, map_foxGroupDeriv_commutatorElement_of_eq_one toGroupRingHom 1 _ _ hs,
      FreeGroup.foxGroupDeriv_of_self, foxGroupDeriv_commutator_of_inv_ne (by decide) (by decide)]
    simp
  · rw [relS_def, map_foxGroupDeriv_commutatorElement_of_eq_one toGroupRingHom 2 _ _ hs,
      FreeGroup.foxGroupDeriv_of_ne (by decide), foxGroupDeriv_commutator_of_inv_right (by decide)]
    simp [mul_assoc]

/-- Reduced $2 \times 2$ matrix $M_0$ over $\mathbb{Z}[G_B]$ obtained after factoring $a - 1$ out of
row $0$ of the column-$0$-deleted minor of $J_B$. -/
noncomputable def reducedMinorZero : Matrix (Fin 2) (Fin 2) (MonoidAlgebra ℤ BorromeanGroup) :=
  Matrix.of
    ![![MonoidAlgebra.of ℤ BorromeanGroup (c * b⁻¹ * c⁻¹) *
          (1 - MonoidAlgebra.of ℤ BorromeanGroup c),
        1 - MonoidAlgebra.of ℤ BorromeanGroup (c * b⁻¹ * c⁻¹)],
      ![1 - MonoidAlgebra.of ℤ BorromeanGroup ⁅a, c⁻¹⁆,
        (MonoidAlgebra.of ℤ BorromeanGroup b - 1) *
          MonoidAlgebra.of ℤ BorromeanGroup (a * c⁻¹ * a⁻¹) *
          (1 - MonoidAlgebra.of ℤ BorromeanGroup a)]]

lemma reducedMinorZero_def : reducedMinorZero = Matrix.of
    ![![MonoidAlgebra.of ℤ BorromeanGroup (c * b⁻¹ * c⁻¹) *
          (1 - MonoidAlgebra.of ℤ BorromeanGroup c),
        1 - MonoidAlgebra.of ℤ BorromeanGroup (c * b⁻¹ * c⁻¹)],
      ![1 - MonoidAlgebra.of ℤ BorromeanGroup ⁅a, c⁻¹⁆,
        (MonoidAlgebra.of ℤ BorromeanGroup b - 1) *
          MonoidAlgebra.of ℤ BorromeanGroup (a * c⁻¹ * a⁻¹) *
          (1 - MonoidAlgebra.of ℤ BorromeanGroup a)]] := by rw [reducedMinorZero]

@[simp, grind =] lemma reducedMinorZero_zero_zero : reducedMinorZero 0 0 =
    MonoidAlgebra.of ℤ BorromeanGroup (c * b⁻¹ * c⁻¹) *
      (1 - MonoidAlgebra.of ℤ BorromeanGroup c) := by rw [reducedMinorZero]; rfl

@[simp, grind =] lemma reducedMinorZero_zero_one :
    reducedMinorZero 0 1 = 1 - MonoidAlgebra.of ℤ BorromeanGroup (c * b⁻¹ * c⁻¹) := by
  rw [reducedMinorZero]; rfl

@[simp, grind =] lemma reducedMinorZero_one_zero :
    reducedMinorZero 1 0 = 1 - MonoidAlgebra.of ℤ BorromeanGroup ⁅a, c⁻¹⁆ := by
  rw [reducedMinorZero]; rfl

@[simp, grind =] lemma reducedMinorZero_one_one : reducedMinorZero 1 1 =
    (MonoidAlgebra.of ℤ BorromeanGroup b - 1) * MonoidAlgebra.of ℤ BorromeanGroup (a * c⁻¹ * a⁻¹) *
      (1 - MonoidAlgebra.of ℤ BorromeanGroup a) := by rw [reducedMinorZero]; rfl

/-- Deleting column $0$ of $J_B$ factors its $2 \times 2$ minor as
$\mathrm{diag}(a - 1, 1) \cdot M_0$ over $\mathbb{Z}[G_B]$. -/
theorem foxJacobian_submatrix_zero_eq :
    foxJacobian.submatrix id Fin.succ =
      Matrix.diagonal ![MonoidAlgebra.of ℤ BorromeanGroup a - 1, 1] * reducedMinorZero := by
  rw [foxJacobian_eq, reducedMinorZero_def]
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal_mul, mul_assoc]

end BorromeanGroup

end PaperLib.KnotTheory
