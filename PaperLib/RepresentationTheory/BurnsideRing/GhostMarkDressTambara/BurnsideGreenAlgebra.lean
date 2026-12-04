module

public import PaperLib.AlgebraicTopology.Equivariant.EquivariantMackeySpectra
public import PaperLib.RepresentationTheory.BurnsideRing.GhostMarkDressTambara.BurnsideGreenBox
public import PaperLib.RepresentationTheory.BurnsideRing.Multiplication

import PaperLib.RepresentationTheory.Action.BurnsideTableOfMarks.BurnsideGhostMackey
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.GroupAction.Quotient
import TauCeti.GroupTheory.DoubleCoset.Finite
import TauCeti.GroupTheory.Perm.FinThree.Subgroup

/-!
# Weyl Extensions, Dress Congruence, Lindner Spans, and Green–Box Algebra

This module develops Weyl subgroup extensions, the Cauchy–Frobenius–Dress congruence and ghost
cokernel order, the Lindner double-coset span category and its action on Dress–Green Mackey
functors `AlgebraicTopology.MackeyFunctor`, the adjunction between Mackey pairings and the box
product, symmetric monoidal coherence for the box product, and the equivalence between commutative
Green functors and commutative monoids under the box product.

## Main definitions
- `weylExtension`, `weylFixedByEquiv`
- `LindnerBasicSpan`, `lindnerSpanAction`
- `boxTmulPairing`, `boxHomFromPairing`, `pairingFromBoxHom`, `boxProductHomEquivPairing`
- `boxProductMap`, `boxSwapHom`, `boxBraiding`, `boxAssocHom`, `boxAssocInv`, `boxAssociator`
- `BoxCommMonoid`, `commGreenFunctorToBoxCommMonoid`, `BoxCommMonoid.toCommGreenFunctor`,
  `commGreenFunctorEquivBoxCommMonoid`

## Main results
- `totalMarkRingHom_ofMulAction`, `totalMarkRingHom_basis_eq_zero_of_not_le`,
  `totalMarkRingHom_basis_self`, `burnsideMarkHom_injective_ghostRing`
- `weylCard_dvd_sum_totalMarkRingHom`, `mem_range_totalMarkRingHom_iff_dressCongruence`,
  `burnsideCokernel_weylEulerCongruence`
- `lindnerSpanAction_comp`, `boxHom_ext`, `boxTriHom_ext_left`, `boxTriHom_ext_right`
- `greenFunctor_mul_tr_tr`, `greenFunctor_boxProduct_symmMonoidal`

## References
- A. W. M. Dress, *Contributions to the theory of induced representations*, LNM 342 (1973),
  183–240.
- H. Lindner, *A remark on Mackey-functors*, Manuscripta Math. 18 (1976), 273–278.
- T. tom Dieck, *Transformation Groups and Representation Theory*, LNM 766, Springer (1979).
-/

public section

open CategoryTheory hiding comp_apply id_apply
open scoped Pointwise TensorProduct
open _root_.AlgebraicTopology (MackeyFunctor)
open PaperLib.AlgebraicTopology.EquivariantMackey (GreenFunctor CommGreenFunctor)

universe v u w w₁ w₂ w₃ w₄

namespace PaperLib.AlgebraicTopology.GenuineBurnsideTomDieck

/-! ### 1. Weyl Extensions and Dress Congruence -/

section DressCongruence
open BurnsideRing (totalMarkRingHom basis ofMulAction)

section WeylAux
variable {G : Type u} [Group G]

private lemma weylExt_le (H : Subgroup G) (a b : Subgroup.normalizer (H : Set G))
    (h : (a : G)⁻¹ * (b : G) ∈ H) :
    H ⊔ Subgroup.zpowers (b : G) ≤ H ⊔ Subgroup.zpowers (a : G) := by
  refine sup_le le_sup_left (Subgroup.zpowers_le.mpr ?_); rw [← mul_inv_cancel_left (a : G) b]
  exact Subgroup.mul_mem _ (Subgroup.mem_sup_right (Subgroup.mem_zpowers _))
    (Subgroup.mem_sup_left h)

/-- Weyl subgroup extension `weylExtension H w = ⟨H, n⟩` for `w = nH ∈ W_G(H)`. -/
def weylExtension (H : Subgroup G) (w : H.WeylGroup) : Subgroup G :=
  Quotient.liftOn' w (fun n : Subgroup.normalizer (H : Set G) ↦ H ⊔ Subgroup.zpowers (n : G))
    fun a b hab ↦
      have h : (a : G)⁻¹ * (b : G) ∈ H :=
        Subgroup.mem_subgroupOf.mp (QuotientGroup.leftRel_apply.mp hab)
      le_antisymm (weylExt_le H b a (by simpa [mul_inv_rev] using H.inv_mem h)) (weylExt_le H a b h)

/-- Evaluates `weylExtension` on a Weyl coset class `Subgroup.WeylGroup.mk n`. -/
@[grind =] lemma weylExtension_mk (H : Subgroup G) (n : Subgroup.normalizer (H : Set G)) :
    weylExtension H (Subgroup.WeylGroup.mk n) = H ⊔ Subgroup.zpowers (n : G) := by
  unfold weylExtension; rfl

/-- Every subgroup `H` is contained in `weylExtension H w`. -/
lemma le_weylExtension (H : Subgroup G) (w : H.WeylGroup) : H ≤ weylExtension H w :=
  Quotient.inductionOn' w fun _ ↦ le_sup_left

/-- Weyl extension by the identity Weyl element returns `H`. -/
@[simp, grind =] lemma weylExtension_one (H : Subgroup G) : weylExtension H 1 = H := by
  rw [show (1 : H.WeylGroup) = Subgroup.WeylGroup.mk 1 from rfl, weylExtension_mk]; simp

private lemma orbitType_lt_weylExtension_of_ne_one [Finite G] (H : Subgroup G) {w : H.WeylGroup}
    (hw : w ≠ 1) : OrbitType.mk H < OrbitType.mk (weylExtension H w) := by
  have hlt : H < weylExtension H w := by
    obtain ⟨n, rfl⟩ := H.normalizerQuotientMk_surjective w
    refine lt_of_le_of_ne (le_weylExtension H _) fun hEq ↦
      hw ((H.normalizerQuotientMk_eq_one_iff n).mpr ?_)
    have hm : (n : G) ∈ weylExtension H (Subgroup.WeylGroup.mk n) :=
      weylExtension_mk H n ▸ Subgroup.mem_sup_right (Subgroup.mem_zpowers _)
    rwa [← hEq] at hm
  exact lt_of_le_of_ne (OrbitType.mk_le_mk_iff.mpr ⟨1, by simpa using hlt.le⟩) fun hEq ↦
    hlt.ne <| Subgroup.eq_of_le_of_card_ge hlt.le (OrbitType.mk_eq_mk_iff.mp hEq).card_eq.ge

/-- Canonical left action of the Weyl group `W_G(H)` on `X^H`. -/
scoped instance instWeylFixedAction (H : Subgroup G) (X : Type*) [MulAction G X] :
    MulAction H.WeylGroup (MulAction.fixedPointsSet H X) where
  smul w x := Quotient.liftOn' w (fun n : Subgroup.normalizer (H : Set G) ↦
    ⟨(n : G) • x.1, fun h hh ↦ by
      have hc : (n : G)⁻¹ * h * (n : G) ∈ H :=
        (Subgroup.mem_normalizer_iff.mp n.2 ((n : G)⁻¹ * h * (n : G))).mpr
          (by simpa [mul_assoc] using hh)
      rw [show h • ((n : G) • x.1) = (n : G) • (((n : G)⁻¹ * h * (n : G)) • x.1) by
        simp [mul_smul], x.2 _ hc]⟩)
    fun a b hab ↦ Subtype.ext <| by
      have hab' : (a : G)⁻¹ * (b : G) ∈ H :=
        Subgroup.mem_subgroupOf.mp (QuotientGroup.leftRel_apply.mp hab)
      calc (a : G) • x.1 = (a : G) • (((a : G)⁻¹ * (b : G)) • x.1) := by rw [x.2 _ hab']
        _ = (b : G) • x.1 := by simp [← mul_smul]
  one_smul x := Subtype.ext <| one_smul G x.1
  mul_smul w₁ w₂ x := Quotient.inductionOn' w₁ fun _ ↦ Quotient.inductionOn' w₂ fun _ ↦
    Subtype.ext (mul_smul _ _ x.1)

/-- Evaluates the Weyl action of `Subgroup.WeylGroup.mk n` on `X^H`. -/
@[grind =] lemma weylFixedAction_smul_mk (H : Subgroup G) (X : Type*) [MulAction G X]
    (n : Subgroup.normalizer (H : Set G)) (x : MulAction.fixedPointsSet H X) :
    ((Subgroup.WeylGroup.mk n : H.WeylGroup) • x).1 = (n : G) • x.1 := rfl

/-- Bijection `(X^H)^w ≃ X^{weylExtension H w}`. -/
def weylFixedByEquiv (H : Subgroup G) (X : Type*) [MulAction G X] (w : H.WeylGroup) :
    MulAction.fixedBy (MulAction.fixedPointsSet H X) w ≃
      MulAction.fixedPointsSet (weylExtension H w) X where
  toFun x := ⟨x.1.1, by
    rw [MulAction.mem_fixedPointsSet_iff_le_stabilizer]
    obtain ⟨n, rfl⟩ := H.normalizerQuotientMk_surjective w
    change weylExtension H (Subgroup.WeylGroup.mk n) ≤ MulAction.stabilizer G x.1.1
    rw [weylExtension_mk, sup_le_iff]; exact ⟨x.1.2, Subgroup.zpowers_le.mpr
      ((weylFixedAction_smul_mk H X n x.1).symm.trans (congrArg Subtype.val x.2))⟩⟩
  invFun y := ⟨⟨y.1, fun _ hh ↦ y.2 _ (le_weylExtension H w hh)⟩, by
    obtain ⟨n, rfl⟩ := H.normalizerQuotientMk_surjective w
    exact Subtype.ext <| (weylFixedAction_smul_mk H X n _).trans <|
      y.2 _ (weylExtension_mk H n ▸ Subgroup.mem_sup_right (Subgroup.mem_zpowers _))⟩
  left_inv _ := rfl; right_inv _ := rfl

section FiniteDress
variable [Finite G]

/-- Evaluates the total mark homomorphism on a finite `G`-set `[X]` at `H` as `|X^H|`. -/
lemma totalMarkRingHom_ofMulAction (X : Type*) [MulAction G X] [Finite X]
    (H : Subgroup G) : totalMarkRingHom (ofMulAction X) (OrbitType.mk H) =
      (Nat.card (MulAction.fixedPointsSet H X) : ℤ) :=
  (BurnsideRing.totalMarkRingHom_apply _ _).trans (BurnsideRing.mark_ofMulAction _ _)

/-- Upper-triangularity of the total mark homomorphism on orbit-type basis elements. -/
lemma totalMarkRingHom_basis_eq_zero_of_not_le {oL oH : OrbitType G} (h : ¬ oL ≤ oH) :
    totalMarkRingHom (basis oH) oL = 0 := by
  rw [BurnsideRing.totalMarkRingHom_apply, BurnsideRing.mark_basis,
    OrbitType.subconjugateCount_eq_zero_of_not_le h]; simp

/-- Diagonal evaluation of the total mark homomorphism on an orbit-type basis element. -/
lemma totalMarkRingHom_basis_self (oH : OrbitType G) :
    totalMarkRingHom (basis oH) oH = (oH.weylCard : ℤ) := by
  rw [BurnsideRing.totalMarkRingHom_apply, BurnsideRing.mark_basis,
    OrbitType.subconjugateCount_self]; simp

/-- Dress divisibility congruence for every Burnside ring element `a : BurnsideRing G`. -/
theorem weylCard_dvd_sum_totalMarkRingHom (a : BurnsideRing G) (H : Subgroup G)
    [Fintype H.WeylGroup] : (Nat.card H.WeylGroup : ℤ) ∣
      ∑ w : H.WeylGroup, totalMarkRingHom a (OrbitType.mk (weylExtension H w)) := by
  classical
  have hact : ∀ (X : Type u) [MulAction G X] [Finite X], (Nat.card H.WeylGroup : ℤ) ∣
      ∑ w : H.WeylGroup, totalMarkRingHom (ofMulAction X)
        (OrbitType.mk (weylExtension H w)) := fun X _ _ ↦ by
    let _ := Fintype.ofFinite (MulAction.fixedPointsSet H X)
    let _ := Fintype.ofFinite
      (MulAction.orbitRel.Quotient H.WeylGroup (MulAction.fixedPointsSet H X))
    refine ⟨Nat.card (MulAction.orbitRel.Quotient H.WeylGroup (MulAction.fixedPointsSet H X)), ?_⟩
    simp only [totalMarkRingHom_ofMulAction]; rw [mul_comm]; exact_mod_cast (by
      rw [Finset.sum_congr rfl fun w _ ↦ by
          rw [Nat.card_congr (weylFixedByEquiv H X w).symm, Nat.card_eq_fintype_card],
        MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group,
        Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] :
      ∑ w : H.WeylGroup, Nat.card (MulAction.fixedPointsSet (weylExtension H w) X) =
        Nat.card (MulAction.orbitRel.Quotient H.WeylGroup (MulAction.fixedPointsSet H X)) *
          Nat.card H.WeylGroup)
  rw [← BurnsideRing.sum_coeff_smul_basis a]; simp only [map_sum, Finset.sum_apply]
  rw [Finset.sum_comm]; refine Finset.dvd_sum fun o _ ↦ ?_
  rw [show (∑ w : H.WeylGroup, totalMarkRingHom (a.coeff o • basis o)
      (OrbitType.mk (weylExtension H w))) = a.coeff o * ∑ w : H.WeylGroup,
        totalMarkRingHom (basis o) (OrbitType.mk (weylExtension H w)) by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_zsmul, Pi.smul_apply,
      smul_eq_mul], show basis o = ofMulAction (G ⧸ o.out) by
    rw [BurnsideRing.ofMulAction_quotient, OrbitType.mk_out]]
  exact dvd_mul_of_dvd_right (hact (G ⧸ o.out)) _

/-- **Cauchy–Frobenius–Dress congruence characterization** of the Burnside ghost image. -/
theorem mem_range_totalMarkRingHom_iff_dressCongruence (x : OrbitType G → ℤ) :
    x ∈ (totalMarkRingHom (G := G)).toAddMonoidHom.range ↔
      ∀ (H : Subgroup G) [Fintype H.WeylGroup],
        (Nat.card H.WeylGroup : ℤ) ∣
          ∑ w : H.WeylGroup, x (OrbitType.mk (weylExtension H w)) := by
  classical
  refine ⟨fun ⟨a, ha⟩ H _ ↦ ha ▸ weylCard_dvd_sum_totalMarkRingHom a H, fun hx ↦ ?_⟩
  have hstep : ∀ k : ℕ, ∃ a : BurnsideRing G, ∀ o : OrbitType G,
      Nat.card G - o.card < k → (x - totalMarkRingHom a) o = 0 := by
    intro k; induction k with
    | zero => exact ⟨0, fun _ ho ↦ (Nat.not_lt_zero _ ho).elim⟩
    | succ k ih =>
      rcases ih with ⟨a₀, ha₀⟩; let y := x - totalMarkRingHom a₀
      let S := Finset.univ.filter (fun o : OrbitType G ↦ Nat.card G - o.card = k)
      have hdvd : ∀ o ∈ S, (o.weylCard : ℤ) ∣ y o := fun o ho ↦ by
        let _ : Fintype o.out.WeylGroup := Fintype.ofFinite _
        have hy := dvd_sub (hx o.out) (weylCard_dvd_sum_totalMarkRingHom a₀ o.out)
        simp only [← Finset.sum_sub_distrib, ← Pi.sub_apply] at hy
        have hcol : (∑ w : o.out.WeylGroup, y (OrbitType.mk (weylExtension o.out w))) = y o := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : o.out.WeylGroup)),
            weylExtension_one, OrbitType.mk_out, Finset.sum_eq_zero fun w hw ↦ ?_, add_zero]
          have := (Finset.mem_filter.mp ho).2; have := OrbitType.card_lt_of_lt (by
            simpa [OrbitType.mk_out] using
              orbitType_lt_weylExtension_of_ne_one o.out (Finset.mem_erase.mp hw).1)
          have := OrbitType.card_le_card_group (OrbitType.mk (weylExtension o.out w))
          exact ha₀ _ (by omega)
        rwa [hcol, show Nat.card o.out.WeylGroup = o.weylCard by
          rw [← OrbitType.weylCard_mk, OrbitType.mk_out]] at hy
      let δ : BurnsideRing G := ∑ o ∈ S, (y o / (o.weylCard : ℤ)) • basis o
      refine ⟨a₀ + δ, fun oL hoL ↦ ?_⟩
      have hnotle : ∀ {o : OrbitType G}, o ∈ S → oL ≠ o → ¬ oL ≤ o :=
        fun {o} ho hne hle ↦ by
          have := (Finset.mem_filter.mp ho).2
          have := OrbitType.card_lt_of_lt (lt_of_le_of_ne hle hne)
          have := OrbitType.card_le_card_group o; have := OrbitType.card_le_card_group oL; omega
      rw [show (x - totalMarkRingHom (a₀ + δ)) oL = y oL - totalMarkRingHom δ oL by
        simp [y, map_add, sub_sub]]
      by_cases hlt : Nat.card G - oL.card < k
      · rw [show totalMarkRingHom δ oL = 0 by
          simp only [δ, map_sum, Finset.sum_apply]; exact Finset.sum_eq_zero fun o ho ↦ by
            rw [map_zsmul, Pi.smul_apply, smul_eq_mul, totalMarkRingHom_basis_eq_zero_of_not_le
              (hnotle ho (by rintro rfl; have := (Finset.mem_filter.mp ho).2; omega)), mul_zero],
          sub_zero]; exact ha₀ oL hlt
      · have hmem : oL ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        rw [show totalMarkRingHom δ oL = y oL by
          simp only [δ, map_sum, Finset.sum_apply]; rw [Finset.sum_eq_single oL (fun o ho hne ↦ by
            rw [map_zsmul, Pi.smul_apply, smul_eq_mul, totalMarkRingHom_basis_eq_zero_of_not_le
              (hnotle ho hne.symm), mul_zero]) (fun h ↦ (h hmem).elim), map_zsmul, Pi.smul_apply,
            smul_eq_mul, totalMarkRingHom_basis_self, Int.ediv_mul_cancel (hdvd oL hmem)], sub_self]
  rcases hstep (Nat.card G + 1) with ⟨a, ha⟩
  exact ⟨a, funext fun o ↦ (sub_eq_zero.mp (ha o (Nat.lt_succ_of_le (Nat.sub_le _ _)))).symm⟩
end FiniteDress
end WeylAux

/-- **Burnside table-of-marks embedding theorem**: `totalMarkRingHom` is an injective ring
homomorphism into the ghost ring `OrbitType G → ℤ`, evaluating `[X]` to `|X^H|`, upper-triangular
with respect to subconjugacy, and with diagonal entries `oH.weylCard`. -/
theorem burnsideMarkHom_injective_ghostRing (G : Type u) [Group G] [Finite G] :
    Function.Injective (totalMarkRingHom (G := G)) ∧
      (∀ (X : Type u) [MulAction G X] [Finite X] (H : Subgroup G),
        totalMarkRingHom (ofMulAction X) (OrbitType.mk H) =
          (Nat.card (MulAction.fixedPointsSet H X) : ℤ)) ∧
      (∀ {oL oH : OrbitType G}, ¬ oL ≤ oH → totalMarkRingHom (basis oH) oL = 0) ∧
      (∀ oH : OrbitType G, totalMarkRingHom (basis oH) oH = (oH.weylCard : ℤ)) :=
  ⟨BurnsideRing.totalMarkRingHom_injective, fun X _ _ H ↦ totalMarkRingHom_ofMulAction X H,
    fun {_ _} h ↦ totalMarkRingHom_basis_eq_zero_of_not_le h, totalMarkRingHom_basis_self⟩

/-- **Weyl–Euler cokernel and Cauchy–Frobenius–Dress congruence theorem**. -/
theorem burnsideCokernel_weylEulerCongruence (G : Type u) [Group G] [Finite G] :
    Nat.card ((OrbitType G → ℤ) ⧸ (totalMarkRingHom (G := G)).toAddMonoidHom.range) =
      (∏ o : OrbitType G, o.weylCard) ∧ ∀ x : OrbitType G → ℤ,
      x ∈ (totalMarkRingHom (G := G)).toAddMonoidHom.range ↔
        ∀ (H : Subgroup G) [Fintype H.WeylGroup],
          (Nat.card H.WeylGroup : ℤ) ∣
            ∑ w : H.WeylGroup, x (OrbitType.mk (weylExtension H w)) := by
  refine ⟨?_, mem_range_totalMarkRingHom_iff_dressCongruence⟩
  have h := PaperLib.RepresentationTheory.Action.natCard_burnsideGhostCokernel_eq_prod_weylCard G
  rwa [PaperLib.RepresentationTheory.Action.burnsideGhostHom_def] at h
end DressCongruence

/-! ### Internal Conjugation, Mackey, and Double-Coset Helpers -/

section InternalAux
open LinearMap (comp_apply comp_assoc id_apply id_comp comp_id)

section SubgroupAux
variable {G : Type u} [Group G]
private abbrev cSub (g : G) (H : Subgroup G) : Subgroup G := H.map (MulAut.conj g).toMonoidHom
private lemma cSub_one (H : Subgroup G) : cSub (1 : G) H = H := by ext; simp [cSub]
private lemma cSub_self {H : Subgroup G} {h : G} (hh : h ∈ H) : cSub h H = H :=
  Subgroup.conj_smul_eq_self_of_mem hh
private lemma cSub_inf (A B : Subgroup G) (g : G) : cSub g (A ⊓ B) = cSub g A ⊓ cSub g B :=
  Subgroup.map_inf A B _ (MulAut.conj g).injective
private lemma cSub_comp (A : Subgroup G) (g₁ g₂ : G) : cSub g₂ (cSub g₁ A) = cSub (g₂ * g₁) A := by
  rw [cSub, cSub, Subgroup.map_map]; congr 1; ext; simp
private lemma cSub_mul_eq {H K L : Subgroup G} {g₁ g₂ : G} (h₁ : cSub g₁ H = K)
    (h₂ : cSub g₂ K = L) : cSub (g₂ * g₁) H = L := by rw [← h₂, ← h₁, cSub_comp]
private lemma cSub_inv_eq {H K : Subgroup G} {g : G} (h : cSub g H = K) : cSub g⁻¹ K = H := by
  rw [← h, cSub_comp, inv_mul_cancel, cSub_one]
private abbrev mc (H K : Subgroup G) (s : G) :=
  _root_.AlgebraicTopology.map_conj_inf_map_conj_inv_eq H K s
private lemma bcLe {H H' A : Subgroup G} {g : G} (hAH : A ≤ H) (hHH' : cSub g H = H') :
    cSub g A ≤ H' := hHH' ▸ Subgroup.map_mono hAH
end SubgroupAux

section MackeyAux
variable {R : Type v} [Semiring R] {G : Type u} [Group G] [Finite G]
variable (M : MackeyFunctor.{v, u, w} R G)

private lemma conj_congr {H K : Subgroup G} {g₁ g₂ : G} (hg : g₁ = g₂) (h₁ : cSub g₁ H = K)
    (h₂ : cSub g₂ H = K) : M.conj g₁ h₁ = M.conj g₂ h₂ := by
  subst hg; rfl
private lemma tr_comp_conj_of_eq {A B J : Subgroup G} {g : G} (hAB : cSub g A = B)
    (hA : cSub g A ≤ J) (hB : B ≤ J) :
    (M.tr hB).comp (M.conj g hAB) = (M.tr hA).comp (M.conj g rfl) := by
  have h1 : cSub (1 : G) (cSub g A) = B := (cSub_one _).trans hAB
  have hct := M.conj_tr 1 hA h1 (cSub_one J) hB; rw [M.conj_one J (cSub_one J), id_comp] at hct
  have hm := M.conj_mul g 1 rfl h1 (by rw [one_mul]; exact hAB)
  rw [conj_congr M (one_mul g) _ hAB] at hm
  rw [← hm, ← comp_assoc, ← hct]
private lemma conj_res_eq_of_mul_right {A D E C : Subgroup G} {g₁ g₂ a : G} (ha : a ∈ A)
    (hg : g₁ = g₂ * a) (hDA : D ≤ A) (hEA : E ≤ A) (h₁ : cSub g₁ D = C) (h₂ : cSub g₂ E = C)
    (p : M.obj A) : M.conj g₁ h₁ (M.res hDA p) = M.conj g₂ h₂ (M.res hEA p) := by
  subst hg; have hDE : cSub a D = E := by
    rw [← cSub_inv_eq h₂, ← h₁, cSub_comp]; exact congrArg (cSub · D) (by group)
  have hr := DFunLike.congr_fun (M.conj_res a hDA hDE (cSub_self ha) hEA) p
  rw [comp_apply, comp_apply, DFunLike.congr_fun (M.conj_mem ha (cSub_self ha)) p, id_apply] at hr
  rw [← hr, ← comp_apply (M.conj g₂ h₂), M.conj_mul a g₂ hDE h₂ h₁]
private lemma conj_conj_res_eq {A D E B C : Subgroup G} {g₁ g₂ g₃ a : G} (ha : a ∈ A)
    (hg : g₂ * g₁ = g₃ * a) (hDA : D ≤ A) (hEA : E ≤ A) (h₁ : cSub g₁ D = B)
    (h₂ : cSub g₂ B = C) (h₃ : cSub g₃ E = C) (p : M.obj A) :
    M.conj g₂ h₂ (M.conj g₁ h₁ (M.res hDA p)) = M.conj g₃ h₃ (M.res hEA p) := by
  rw [← comp_apply (M.conj g₂ h₂), M.conj_mul g₁ g₂ h₁ h₂ (cSub_mul_eq h₁ h₂)]
  exact conj_res_eq_of_mul_right M ha hg hDA hEA (cSub_mul_eq h₁ h₂) h₃ p
end MackeyAux

section DoubleCosetAux
variable {G : Type u} [Group G]
private abbrev dcSub (K H L : Subgroup G) :=
  DoubleCoset.Quotient (K.subgroupOf L : Set L) (H.subgroupOf L : Set L)
private abbrev dcMk (K H L : Subgroup G) (x : L) : dcSub K H L :=
  DoubleCoset.mk (K.subgroupOf L) (H.subgroupOf L) x
private noncomputable abbrev dcRep {K H L : Subgroup G} (D : dcSub K H L) : L :=
  @Quotient.out _ (DoubleCoset.setoid (K.subgroupOf L : Set L) (H.subgroupOf L : Set L)) D
private lemma dcRep_eq {K H L : Subgroup G} (D : dcSub K H L) : dcMk K H L (dcRep D) = D :=
  @Quotient.out_eq _ (DoubleCoset.setoid (K.subgroupOf L : Set L) (H.subgroupOf L : Set L)) D
private lemma dc_coe_rel {K H L : Subgroup G} {x y : L} (h : dcMk K H L x = dcMk K H L y) :
    ∃ k : L, (k : G) ∈ K ∧ ∃ a : L, (a : G) ∈ H ∧ (y : G) = k * (x : G) * a := by
  obtain ⟨k, hk, a, ha, hr⟩ := DoubleCoset.eq.mp h
  exact ⟨k, hk, a, ha, by simpa [Subgroup.coe_mul, mul_assoc] using congrArg Subtype.val hr⟩
private lemma dc_mk_eq {K H L : Subgroup G} {x y : L} (k a : L) (hk : (k : G) ∈ K)
    (ha : (a : G) ∈ H) (h : (y : G) = k * (x : G) * a) : dcMk K H L x = dcMk K H L y :=
  DoubleCoset.eq.mpr ⟨k, hk, a, ha, Subtype.ext (by simpa [Subgroup.coe_mul, mul_assoc] using h)⟩
private lemma dcRep_eq_rel {K A H : Subgroup G} (D : dcSub K A H) {x : H}
    (hx : dcMk K A H x = D) : ∃ k ∈ K, ∃ a ∈ A, (x : G) = k * (dcRep D : G) * a := by
  obtain ⟨k, hk, a, ha, h⟩ := dc_coe_rel ((dcRep_eq D).trans hx.symm); exact ⟨k.1, hk, a.1, ha, h⟩
private def dcInv (H K L : Subgroup G) : dcSub K H L ≃ dcSub H K L :=
  let m {A B : Subgroup G} (D : dcSub A B L) : dcSub B A L := Quotient.liftOn D
    (fun x : L ↦ dcMk B A L x⁻¹) fun _ _ hab ↦ by
      obtain ⟨a, ha, b, hb, heq⟩ := dc_coe_rel (Quotient.sound hab)
      exact dc_mk_eq b⁻¹ a⁻¹ (B.inv_mem hb) (A.inv_mem ha) (by simp [heq, mul_assoc])
  ⟨m, m, fun D ↦ Quotient.inductionOn D fun _ ↦ congrArg (dcMk _ _ _) (inv_inv _),
    fun D ↦ Quotient.inductionOn D fun _ ↦ congrArg (dcMk _ _ _) (inv_inv _)⟩
end DoubleCosetAux
end InternalAux

/-! ### 2. Lindner Span Presentation and Double-Coset Composition -/

section LindnerSection
open LinearMap (comp_apply comp_assoc id_apply id_comp comp_id)

/-- A Lindner basic span `G/H ← G/L → G/K` in the Burnside category of `G`. -/
@[ext] structure LindnerBasicSpan (G : Type u) [Group G] (H K : Subgroup G) where
  /-- Apex subgroup `L ≤ G` of the span. -/
  apex : Subgroup G
  /-- Inclusion of the apex subgroup into `H`. -/
  le_left : apex ≤ H
  /-- Conjugating element `g ∈ G` mapping `L` into `K`. -/
  conjElem : G
  /-- Inclusion of the conjugated apex `g L g⁻¹` into `K`. -/
  conj_le_right : apex.map (MulAut.conj conjElem).toMonoidHom ≤ K

namespace LindnerBasicSpan
variable {G : Type u} [Group G]
/-- Identity Lindner span on `H`. -/
def id (H : Subgroup G) : LindnerBasicSpan G H H := ⟨H, le_rfl, 1, (cSub_one H).le⟩
/-- Opposite Lindner span `K ← H` obtained by reversing legs. -/
def op {H K : Subgroup G} (s : LindnerBasicSpan G H K) : LindnerBasicSpan G K H :=
  ⟨cSub s.conjElem s.apex, s.conj_le_right, s.conjElem⁻¹, (cSub_inv_eq rfl).le.trans s.le_left⟩
/-- Restriction Lindner span from `H` to `K ≤ H`. -/
def restriction {K H : Subgroup G} (h : K ≤ H) : LindnerBasicSpan G H K :=
  ⟨K, h, 1, (cSub_one K).le⟩
/-- Transfer Lindner span from `K ≤ H` to `H`. -/
def transfer {K H : Subgroup G} (h : K ≤ H) : LindnerBasicSpan G K H :=
  ⟨K, le_rfl, 1, (cSub_one K).le.trans h⟩
/-- Conjugation Lindner span along `g H g⁻¹ = K`. -/
def conj {H K : Subgroup G} (g : G) (h : H.map (MulAut.conj g).toMonoidHom = K) :
    LindnerBasicSpan G H K := ⟨H, le_rfl, g, h.le⟩
/-- Double-coset Mackey Lindner span associated with `s ∈ G`. -/
def mackey (H K : Subgroup G) (s : G) : LindnerBasicSpan G H K :=
  ⟨H ⊓ K.map (MulAut.conj s⁻¹).toMonoidHom, inf_le_left, s, (mc H K s).le.trans inf_le_left⟩

private lemma compSpan_conj_le {H K J : Subgroup G} (s₁ : LindnerBasicSpan G H K)
    (s₂ : LindnerBasicSpan G K J) (d : K) : cSub (s₂.conjElem * (d : G) * s₁.conjElem)
      (s₁.apex ⊓ cSub ((d : G) * s₁.conjElem)⁻¹ s₂.apex) ≤ J :=
  le_trans (by rw [cSub_inf, cSub_comp, show (s₂.conjElem * (d : G) * s₁.conjElem) *
    ((d : G) * s₁.conjElem)⁻¹ = s₂.conjElem by group]; exact inf_le_right) s₂.conj_le_right

/-- Pullback composite span of `s₁` and `s₂` at double-coset representative `d ∈ K`. -/
def compSpan {H K J : Subgroup G} (s₁ : LindnerBasicSpan G H K)
    (s₂ : LindnerBasicSpan G K J) (d : K) : LindnerBasicSpan G H J :=
  ⟨s₁.apex ⊓ cSub ((d : G) * s₁.conjElem)⁻¹ s₂.apex, inf_le_left.trans s₁.le_left,
    s₂.conjElem * (d : G) * s₁.conjElem, compSpan_conj_le s₁ s₂ d⟩

private lemma compSpan_dom_eq {H K J : Subgroup G} (s₁ : LindnerBasicSpan G H K)
    (s₂ : LindnerBasicSpan G K J) (d : K) :
    cSub s₁.conjElem (s₁.apex ⊓ cSub ((d : G) * s₁.conjElem)⁻¹ s₂.apex) =
      cSub s₁.conjElem s₁.apex ⊓ cSub (d : G)⁻¹ s₂.apex := by
  rw [cSub_inf, cSub_comp]
  exact congrArg (cSub s₁.conjElem s₁.apex ⊓ ·) (congrArg (cSub · _) (by group))

private lemma compSpan_cod_eq {H K J : Subgroup G} (s₁ : LindnerBasicSpan G H K)
    (s₂ : LindnerBasicSpan G K J) (d : K) :
    cSub (compSpan s₁ s₂ d).conjElem (compSpan s₁ s₂ d).apex =
      cSub s₂.conjElem (s₂.apex ⊓ cSub (d : G) (cSub s₁.conjElem s₁.apex)) := by
  simp only [compSpan, cSub_inf, cSub_comp]; rw [inf_comm (cSub _ s₂.apex)]
  exact congrArg₂ (· ⊓ ·) (congrArg (cSub · _) (by group)) (congrArg (cSub · _) (by group))
end LindnerBasicSpan

section LindnerAction
variable {R : Type v} [Semiring R] {G : Type u} [Group G] [Finite G]
variable (M : MackeyFunctor.{v, u, w} R G)

/-- Action `M.tr ∘ M.conj ∘ M.res : M(H) →ₗ[R] M(K)` of a `LindnerBasicSpan G H K`. -/
def lindnerSpanAction {H K : Subgroup G} (s : LindnerBasicSpan G H K) : M.obj H →ₗ[R] M.obj K :=
  (M.tr s.conj_le_right).comp ((M.conj s.conjElem rfl).comp (M.res s.le_left))

/-- The identity Lindner span acts as the identity linear map on `M(H)`. -/
@[simp, grind =] theorem lindnerSpanAction_id (H : Subgroup G) :
    lindnerSpanAction M (LindnerBasicSpan.id H) = LinearMap.id := by
  dsimp only [lindnerSpanAction]
  change (M.tr _).comp ((M.conj 1 rfl).comp (M.res le_rfl)) = _
  rw [M.res_refl, comp_id]
  have htr := M.conj_tr 1 (le_rfl : H ≤ H) rfl (cSub_one H) (cSub_one H).le
  rw [M.conj_one H (cSub_one H), M.tr_refl, id_comp] at htr; exact htr.symm

/-- The restriction Lindner span acts as `M.res h`. -/
@[simp, grind =] theorem lindnerSpanAction_restriction {K H : Subgroup G} (h : K ≤ H) :
    lindnerSpanAction M (LindnerBasicSpan.restriction h) = M.res h := by
  dsimp only [lindnerSpanAction]
  change (M.tr _).comp ((M.conj 1 rfl).comp (M.res h)) = M.res h
  have htr := M.conj_tr 1 (le_rfl : K ≤ K) rfl (cSub_one K) (cSub_one K).le
  rw [M.conj_one K (cSub_one K), M.tr_refl, id_comp] at htr; rw [← comp_assoc, ← htr, id_comp]

/-- The transfer Lindner span acts as `M.tr h`. -/
@[simp, grind =] theorem lindnerSpanAction_transfer {K H : Subgroup G} (h : K ≤ H) :
    lindnerSpanAction M (LindnerBasicSpan.transfer h) = M.tr h := by
  dsimp only [lindnerSpanAction]
  change (M.tr _).comp ((M.conj 1 rfl).comp (M.res le_rfl)) = M.tr h
  rw [M.res_refl, comp_id]
  exact (tr_comp_conj_of_eq M (cSub_one K) _ h).symm.trans
    (by rw [M.conj_one K (cSub_one K), comp_id])

/-- The conjugation Lindner span acts as `M.conj g h`. -/
@[simp, grind =] theorem lindnerSpanAction_conj {H K : Subgroup G} (g : G)
    (h : H.map (MulAut.conj g).toMonoidHom = K) :
    lindnerSpanAction M (LindnerBasicSpan.conj g h) = M.conj g h := by
  dsimp only [lindnerSpanAction]
  change (M.tr _).comp ((M.conj g rfl).comp (M.res le_rfl)) = M.conj g h
  rw [M.res_refl, comp_id]
  exact (tr_comp_conj_of_eq M h h.le le_rfl).symm.trans (by rw [M.tr_refl, id_comp])

/-- The Mackey Lindner span acts as `M.mackeySummand H K s`. -/
@[simp, grind =] theorem lindnerSpanAction_mackey (H K : Subgroup G) (s : G) :
    lindnerSpanAction M (LindnerBasicSpan.mackey H K s) = M.mackeySummand H K s := by
  dsimp only [lindnerSpanAction]
  rw [M.mackeySummand_def]
  change (M.tr _).comp ((M.conj s rfl).comp (M.res inf_le_left)) = _
  rw [← comp_assoc, ← comp_assoc]
  exact congrArg (·.comp (M.res inf_le_left)) (tr_comp_conj_of_eq M (mc H K s) _ inf_le_left).symm

/-- **Lindner double-coset span composition law**. -/
theorem lindnerSpanAction_comp {H K J : Subgroup G} (s₁ : LindnerBasicSpan G H K)
    (s₂ : LindnerBasicSpan G K J)
    (r : DoubleCoset.Quotient (s₂.apex.subgroupOf K : Set K)
      ((s₁.apex.map (MulAut.conj s₁.conjElem).toMonoidHom).subgroupOf K : Set K) → K)
    (hr : ∀ D, DoubleCoset.mk (s₂.apex.subgroupOf K)
      ((s₁.apex.map (MulAut.conj s₁.conjElem).toMonoidHom).subgroupOf K) (r D) = D) :
    (lindnerSpanAction M s₂).comp (lindnerSpanAction M s₁) =
      ∑ᶠ D, lindnerSpanAction M (LindnerBasicSpan.compSpan s₁ s₂ (r D)) := by
  let _ := Fintype.ofFinite (DoubleCoset.Quotient (s₂.apex.subgroupOf K : Set K)
    ((s₁.apex.map (MulAut.conj s₁.conjElem).toMonoidHom).subgroupOf K : Set K))
  rw [finsum_eq_sum_of_fintype]
  dsimp only [lindnerSpanAction]
  have hmid := M.res_comp_tr_eq_finsum_transversal s₁.conj_le_right s₂.le_left r hr
  rw [finsum_eq_sum_of_fintype] at hmid
  have hre : ((M.tr s₂.conj_le_right).comp ((M.conj s₂.conjElem rfl).comp (M.res s₂.le_left))).comp
      ((M.tr s₁.conj_le_right).comp ((M.conj s₁.conjElem rfl).comp (M.res s₁.le_left))) =
      ∑ D, (M.tr s₂.conj_le_right).comp ((M.conj s₂.conjElem rfl).comp ((M.mackeySummand _ s₂.apex
        (r D : G)).comp ((M.conj s₁.conjElem rfl).comp (M.res s₁.le_left)))) := by
    ext x; simp only [comp_apply, LinearMap.sum_apply]
    rw [← comp_apply (M.res s₂.le_left) (M.tr s₁.conj_le_right), hmid, LinearMap.sum_apply,
      map_sum, map_sum]
  rw [hre]; refine Finset.sum_congr rfl fun D _ ↦ ?_; set d := r D
  have hdom := LindnerBasicSpan.compSpan_dom_eq s₁ s₂ d
  have hcod := LindnerBasicSpan.compSpan_cod_eq s₁ s₂ d
  have hmidC := cSub_mul_eq hdom (mc _ _ (d : G))
  have hcod' : cSub (s₂.conjElem * ((d : G) * s₁.conjElem))
      (s₁.apex ⊓ cSub ((d : G) * s₁.conjElem)⁻¹ s₂.apex) =
      cSub s₂.conjElem (s₂.apex ⊓ cSub (d : G) (cSub s₁.conjElem s₁.apex)) := by
    rw [← mul_assoc]; exact hcod
  rw [M.mackeySummand_def]; ext; simp only [comp_apply]
  rw [← comp_apply (M.res inf_le_left) (M.conj s₁.conjElem rfl),
    (M.conj_res s₁.conjElem inf_le_left hdom rfl
      (inf_le_left : cSub s₁.conjElem s₁.apex ⊓ cSub (d : G)⁻¹ s₂.apex ≤ _)).symm, comp_apply,
    ← comp_apply (M.conj s₂.conjElem rfl) (M.tr inf_le_left),
    M.conj_tr s₂.conjElem (inf_le_left : s₂.apex ⊓ cSub (d : G) (cSub s₁.conjElem s₁.apex) ≤ _)
      rfl rfl (Subgroup.map_mono inf_le_left), comp_apply, ← comp_apply (M.tr _), M.tr_comp,
    ← comp_apply (M.res _), M.res_comp, ← comp_apply (M.conj _ _) (M.conj s₁.conjElem _),
    M.conj_mul s₁.conjElem (d : G) hdom (mc _ _ _) hmidC,
    ← comp_apply (M.conj s₂.conjElem _) (M.conj _ _),
    M.conj_mul ((d : G) * s₁.conjElem) s₂.conjElem hmidC rfl hcod',
    conj_congr M (mul_assoc s₂.conjElem (d : G) s₁.conjElem).symm hcod' hcod,
    ← comp_apply (M.tr _)]
  exact DFunLike.congr_fun (tr_comp_conj_of_eq M hcod
    (LindnerBasicSpan.compSpan s₁ s₂ d).conj_le_right
    ((Subgroup.map_mono inf_le_left).trans s₂.conj_le_right)) _
end LindnerAction
end LindnerSection

/-! ### 3. Mackey Pairings Universal Property and Symmetric Monoidal Structure -/

section BoxEquivAndMonoidal
open LinearMap (comp_apply comp_assoc id_apply id_comp comp_id mk₂_apply compl₁₂_apply flip_apply)
open _root_.AlgebraicTopology.MackeyFunctor (mackeySummand mackeySummand_apply)
variable {R : Type v} [CommRing R] {G : Type u} [Group G] [Finite G]

section UnivProp
variable (M : MackeyFunctor.{v, u, w₁} R G) (N : MackeyFunctor.{v, u, w₂} R G)

/-- Universal `MackeyPairing M N (boxProduct M N)` given by `boxTmul H le_rfl`. -/
noncomputable def boxTmulPairing : MackeyPairing M N (boxProduct M N) where
  app H := boxTmul H le_rfl; naturality_res h m n := boxProduct_res_boxTmul_self h m n
  naturality_conj g h m n := boxProduct_conj_boxTmul_self g h m n
  tr_left h m n := by rw [boxProduct_tr_boxTmul, boxTmul_tr_left]
  tr_right h m n := by rw [boxProduct_tr_boxTmul, boxTmul_tr_right]

/-- Evaluates `boxTmulPairing M N` at subgroup `H`. -/
@[simp, grind =] theorem boxTmulPairing_app (H : Subgroup G) :
    (boxTmulPairing M N).app H = boxTmul H le_rfl := by unfold boxTmulPairing; rfl

section HomPairing
variable (P : MackeyFunctor.{v, u, max u w₁ w₂} R G)

private noncomputable def boxHomLift_f {Q : MackeyFunctor.{v, u, w₃} R G}
    (φ : MackeyPairing M N Q) {H K : Subgroup G} (hKH : K ≤ H) :
    M.obj K →ₗ[R] N.obj K →ₗ[R] Q.obj H :=
  LinearMap.mk₂ R (fun m n ↦ Q.tr hKH (φ.app K m n))
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)

private lemma boxHomLift_hc {Q : MackeyFunctor.{v, u, w₃} R G} (φ : MackeyPairing M N Q)
    (H : Subgroup G) {K K' : Subgroup G} (h₁ : K ≤ H) (h₂ : K' ≤ H) {g : G} (hg : g ∈ H)
    (hK : K.map (MulAut.conj g).toMonoidHom = K') (m : M.obj K) (n : N.obj K) :
    boxHomLift_f M N φ h₂ (M.conj g hK m) (N.conj g hK n) =
      boxHomLift_f M N φ h₁ m n := by
  dsimp only [boxHomLift_f, mk₂_apply]
  rw [← φ.naturality_conj g hK, ← comp_apply (Q.tr h₂),
    ← Q.conj_tr g h₁ hK (cSub_self hg) h₂, comp_apply,
    DFunLike.congr_fun (Q.conj_mem hg (cSub_self hg)) _, id_apply]

private lemma boxHomLift_hL {Q : MackeyFunctor.{v, u, w₃} R G} (φ : MackeyPairing M N Q)
    (H : Subgroup G) {J K : Subgroup G} (h₁ : J ≤ K) (h₂ : K ≤ H) (m : M.obj J) (n : N.obj K) :
    boxHomLift_f M N φ h₂ (M.tr h₁ m) n =
      boxHomLift_f M N φ (h₁.trans h₂) m (N.res h₁ n) := by
  dsimp only [boxHomLift_f, mk₂_apply]
  rw [← φ.tr_left h₁, ← comp_apply (Q.tr _), Q.tr_comp]

private lemma boxHomLift_hR {Q : MackeyFunctor.{v, u, w₃} R G} (φ : MackeyPairing M N Q)
    (H : Subgroup G) {J K : Subgroup G} (h₁ : J ≤ K) (h₂ : K ≤ H) (m : M.obj K) (n : N.obj J) :
    boxHomLift_f M N φ h₂ m (N.tr h₁ n) =
      boxHomLift_f M N φ (h₁.trans h₂) (M.res h₁ m) n := by
  dsimp only [boxHomLift_f, mk₂_apply]
  rw [← φ.tr_right h₁, ← comp_apply (Q.tr _), Q.tr_comp]

private noncomputable def boxHomLift {Q : MackeyFunctor.{v, u, w₃} R G}
    (φ : MackeyPairing M N Q) (H : Subgroup G) : (boxProduct M N).obj H →ₗ[R] Q.obj H :=
  boxProductLift (fun {_} hKH ↦ boxHomLift_f M N φ hKH)
    (boxHomLift_hc M N φ H) (boxHomLift_hL M N φ H) (boxHomLift_hR M N φ H)

private lemma boxHomLift_apply {Q : MackeyFunctor.{v, u, w₃} R G} (φ : MackeyPairing M N Q)
    {H K : Subgroup G} (hKH : K ≤ H) (m : M.obj K) (n : N.obj K) :
    boxHomLift M N φ H (boxTmul H hKH m n) = Q.tr hKH (φ.app K m n) :=
  (boxProductLift_boxTmul (M := M) (N := N) (f := fun {_} hKH ↦ boxHomLift_f M N φ hKH)
    (hc := boxHomLift_hc M N φ H) (hL := boxHomLift_hL M N φ H)
    (hR := boxHomLift_hR M N φ H) hKH m n).trans rfl

/-- Canonical morphism `M □ N ⟶ P` induced by a `MackeyPairing M N P`. -/
noncomputable def boxHomFromPairing (φ : MackeyPairing M N P) : boxProduct M N ⟶ P where
  app := boxHomLift M N φ
  naturality_res := fun {K H} h ↦ boxProduct_ext_linear fun {A} hAH m n ↦ by
    let _ := Fintype.ofFinite
      (DoubleCoset.Quotient (K.subgroupOf H : Set H) (A.subgroupOf H : Set H))
    rw [comp_apply, comp_apply, boxHomLift_apply, boxProduct_res_boxTmul, ← comp_apply (P.res h),
      P.res_comp_tr_eq_finsum_transversal hAH h Quotient.out DoubleCoset.out_eq',
      finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, LinearMap.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun D _ ↦ by
      rw [boxHomLift_apply, mackeySummand_apply, ← φ.naturality_conj, ← φ.naturality_res]
  naturality_tr := fun _ ↦ boxProduct_ext_linear fun _ _ _ ↦ by
    simp only [comp_apply, boxHomLift_apply, boxProduct_tr_boxTmul, P.tr_comp_apply]
  naturality_conj := fun {H H'} g hHH' ↦ boxProduct_ext_linear fun {A} hAH m n ↦ by
    simp only [comp_apply, boxHomLift_apply, boxProduct_conj_boxTmul]
    rw [← comp_apply (P.conj g hHH'),
      P.conj_tr g hAH rfl hHH' (hHH' ▸ Subgroup.map_mono hAH), comp_apply, φ.naturality_conj]

/-- Evaluates `boxHomFromPairing` on a general box generator `boxTmul H hKH m n`. -/
@[simp, grind =] theorem boxHomFromPairing_app_boxTmul (φ : MackeyPairing M N P) {H K : Subgroup G}
    (hKH : K ≤ H) (m : M.obj K) (n : N.obj K) :
    (boxHomFromPairing M N P φ).app H (boxTmul H hKH m n) = P.tr hKH (φ.app K m n) :=
  boxHomLift_apply M N φ hKH m n

/-- Restriction of a morphism `boxProduct M N ⟶ P` along `boxTmulPairing M N`. -/
noncomputable def pairingFromBoxHom (η : boxProduct M N ⟶ P) : MackeyPairing M N P where
  app H := LinearMap.mk₂ R (fun m n ↦ η.app H (boxTmul H le_rfl m n))
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
  naturality_res h m n := by
    dsimp only [mk₂_apply]
    rw [← comp_apply (P.res h), ← η.naturality_res h, comp_apply, boxProduct_res_boxTmul_self]
  naturality_conj g h m n := by
    dsimp only [mk₂_apply]
    rw [← comp_apply (P.conj g h), ← η.naturality_conj g h, comp_apply,
      boxProduct_conj_boxTmul_self]
  tr_left h m n := by
    dsimp only [mk₂_apply]; rw [← comp_apply (P.tr h), ← η.naturality_tr h, comp_apply,
      boxProduct_tr_boxTmul, boxTmul_tr_left]
  tr_right h m n := by
    dsimp only [mk₂_apply]; rw [← comp_apply (P.tr h), ← η.naturality_tr h, comp_apply,
      boxProduct_tr_boxTmul, boxTmul_tr_right]

/-- Evaluates the restricted Mackey pairing `pairingFromBoxHom M N P η` at `H`. -/
@[simp, grind =] theorem pairingFromBoxHom_app (η : boxProduct M N ⟶ P)
    (H : Subgroup G) (m : M.obj H) (n : N.obj H) :
    (pairingFromBoxHom M N P η).app H m n = η.app H (boxTmul H le_rfl m n) := by
  unfold pairingFromBoxHom; rfl

/-- **Universal property of the box product**: `(M □ N ⟶ P) ≃ MackeyPairing M N P`. -/
noncomputable def boxProductHomEquivPairing : (boxProduct M N ⟶ P) ≃ MackeyPairing M N P where
  toFun := pairingFromBoxHom M N P; invFun := boxHomFromPairing M N P
  left_inv η := MackeyFunctor.Hom.ext (funext fun H ↦ boxProduct_ext_linear
    fun {K} hKH m n ↦ by
      rw [boxHomFromPairing_app_boxTmul, pairingFromBoxHom_app, ← comp_apply (P.tr hKH),
        ← η.naturality_tr hKH, comp_apply, boxProduct_tr_boxTmul])
  right_inv _ := by ext; simp

/-- Forward application of `boxProductHomEquivPairing`. -/
@[simp, grind =] theorem boxProductHomEquivPairing_apply (η : boxProduct M N ⟶ P) :
    boxProductHomEquivPairing M N P η = pairingFromBoxHom M N P η := by
  unfold boxProductHomEquivPairing; rfl

/-- Inverse application of `boxProductHomEquivPairing`. -/
@[simp, grind =] theorem boxProductHomEquivPairing_symm_apply (φ : MackeyPairing M N P) :
    (boxProductHomEquivPairing M N P).symm φ = boxHomFromPairing M N P φ := by
  unfold boxProductHomEquivPairing; rfl
end HomPairing
end UnivProp

section BoxExtAndMonoidalMaps
variable {M : MackeyFunctor.{v, u, w₁} R G} {N : MackeyFunctor.{v, u, w₂} R G}
variable {P : MackeyFunctor.{v, u, w₃} R G}

/-- Extensionality for morphisms out of `boxProduct M N` on diagonal generators. -/
theorem boxHom_ext {P' : MackeyFunctor.{v, u, max u w₁ w₂} R G} {η θ : boxProduct M N ⟶ P'}
    (h : ∀ H (m : M.obj H) (n : N.obj H),
      η.app H (boxTmul H le_rfl m n) = θ.app H (boxTmul H le_rfl m n)) : η = θ :=
  MackeyFunctor.Hom.ext (funext fun H ↦ boxProduct_ext_linear fun {K} hKH m n ↦ by
    rw [← boxProduct_tr_boxTmul le_rfl hKH m n, ← comp_apply (η.app H), η.naturality_tr,
      ← comp_apply (θ.app H), θ.naturality_tr]; simp only [comp_apply, h K m n])

/-- Extensionality for morphisms out of `(M □ N) □ P`. -/
theorem boxTriHom_ext_left {Q : MackeyFunctor.{v, u, max u w₁ w₂ w₃} R G}
    {η θ : boxProduct (boxProduct M N) P ⟶ Q}
    (h : ∀ H (m : M.obj H) (n : N.obj H) (p : P.obj H),
      η.app H (boxTmul H le_rfl (boxTmul H le_rfl m n) p) =
        θ.app H (boxTmul H le_rfl (boxTmul H le_rfl m n) p)) : η = θ :=
  boxHom_ext fun H x p ↦ DFunLike.congr_fun (boxProduct_ext_linear
    (f := (η.app H).comp ((boxTmul H le_rfl).flip p))
    (g := (θ.app H).comp ((boxTmul H le_rfl).flip p)) fun {K} hKH m n ↦ by
      dsimp only [comp_apply, flip_apply]; rw [← boxProduct_tr_boxTmul le_rfl hKH m n,
        boxTmul_tr_left, ← boxProduct_tr_boxTmul (M := boxProduct M N) le_rfl hKH,
        ← comp_apply (η.app H), η.naturality_tr, ← comp_apply (θ.app H), θ.naturality_tr]
      simp only [comp_apply, h]) x

/-- Extensionality for morphisms out of `M □ (N □ P)`. -/
theorem boxTriHom_ext_right {Q : MackeyFunctor.{v, u, max u w₁ w₂ w₃} R G}
    {η θ : boxProduct M (boxProduct N P) ⟶ Q}
    (h : ∀ H (m : M.obj H) (n : N.obj H) (p : P.obj H),
      η.app H (boxTmul H le_rfl m (boxTmul H le_rfl n p)) =
        θ.app H (boxTmul H le_rfl m (boxTmul H le_rfl n p))) : η = θ :=
  boxHom_ext fun H m y ↦ DFunLike.congr_fun (boxProduct_ext_linear
    (f := (η.app H).comp (boxTmul H le_rfl m)) (g := (θ.app H).comp (boxTmul H le_rfl m))
    fun {K} hKH n p ↦ by
      dsimp only [comp_apply]; rw [← boxProduct_tr_boxTmul le_rfl hKH n p, boxTmul_tr_right,
        ← boxProduct_tr_boxTmul (M := M) (N := boxProduct N P) le_rfl hKH,
        ← comp_apply (η.app H), η.naturality_tr, ← comp_apply (θ.app H), θ.naturality_tr]
      simp only [comp_apply, h]) y

/-- Bifunctorial action `f □ g : M □ N ⟶ M' □ N'` on morphisms of Mackey functors. -/
noncomputable def boxProductMap {M' : MackeyFunctor.{v, u, w₁} R G}
    {N' : MackeyFunctor.{v, u, w₂} R G} (f : M ⟶ M') (g : N ⟶ N') :
    boxProduct M N ⟶ boxProduct M' N' :=
  boxHomFromPairing M N (boxProduct M' N')
    { app := fun H ↦ LinearMap.mk₂ R (fun m n ↦ boxTmul H le_rfl (f.app H m) (g.app H n))
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
      naturality_res := fun h m n ↦ by
        dsimp only [mk₂_apply]; rw [boxProduct_res_boxTmul_self, ← comp_apply (M'.res h),
          ← f.naturality_res h, ← comp_apply (N'.res h), ← g.naturality_res h]; rfl
      naturality_conj := fun x h m n ↦ by
        dsimp only [mk₂_apply]; rw [boxProduct_conj_boxTmul_self, ← comp_apply (M'.conj x h),
          ← f.naturality_conj x h, ← comp_apply (N'.conj x h), ← g.naturality_conj x h]; rfl
      tr_left := fun h m n ↦ by
        dsimp only [mk₂_apply]; rw [boxProduct_tr_boxTmul, ← comp_apply (f.app _),
          f.naturality_tr h, ← comp_apply (g.app _), g.naturality_res h, comp_apply, comp_apply,
          boxTmul_tr_left]
      tr_right := fun h m n ↦ by
        dsimp only [mk₂_apply]; rw [boxProduct_tr_boxTmul, ← comp_apply (f.app _),
          f.naturality_res h, ← comp_apply (g.app _), g.naturality_tr h, comp_apply, comp_apply,
          boxTmul_tr_right] }

/-- Evaluates `boxProductMap f g` on a general box generator. -/
@[simp, grind =] theorem boxProductMap_app_boxTmul {M' : MackeyFunctor.{v, u, w₁} R G}
    {N' : MackeyFunctor.{v, u, w₂} R G} (f : M ⟶ M') (g : N ⟶ N') {H K : Subgroup G}
    (hKH : K ≤ H) (m : M.obj K) (n : N.obj K) :
    (boxProductMap f g).app H (boxTmul H hKH m n) = boxTmul H hKH (f.app K m) (g.app K n) := by
  dsimp only [boxProductMap]; rw [boxHomFromPairing_app_boxTmul]; dsimp only [mk₂_apply]; simp

/-- Identity preservation for the box-product bifunctor. -/
theorem boxProductMap_id (M : MackeyFunctor.{v, u, w₁} R G) (N : MackeyFunctor.{v, u, w₂} R G) :
    boxProductMap (𝟙 M) (𝟙 N) = 𝟙 (boxProduct M N) := boxHom_ext fun H m n ↦ by simp

/-- Composition preservation for the box-product bifunctor. -/
theorem boxProductMap_comp {M₁ M₂ M₃ : MackeyFunctor.{v, u, w₁} R G}
    {N₁ N₂ N₃ : MackeyFunctor.{v, u, w₂} R G} (f₁ : M₁ ⟶ M₂) (g₁ : N₁ ⟶ N₂)
    (f₂ : M₂ ⟶ M₃) (g₂ : N₂ ⟶ N₃) :
    boxProductMap f₁ g₁ ≫ boxProductMap f₂ g₂ = boxProductMap (f₁ ≫ f₂) (g₁ ≫ g₂) :=
  boxHom_ext fun H m n ↦ by simp

variable (M N P)

/-- Symmetry morphism `M □ N ⟶ N □ M`. -/
noncomputable def boxSwapHom : boxProduct M N ⟶ boxProduct N M :=
  boxHomFromPairing M N (boxProduct N M)
    { app := fun H ↦ (boxTmul H le_rfl).flip
      naturality_res := fun _ _ _ ↦ by rw [flip_apply, flip_apply, boxProduct_res_boxTmul_self]
      naturality_conj := fun _ _ _ _ ↦ by
        rw [flip_apply, flip_apply, boxProduct_conj_boxTmul_self]
      tr_left := fun _ _ _ ↦ by rw [flip_apply, flip_apply, boxProduct_tr_boxTmul, boxTmul_tr_right]
      tr_right := fun _ _ _ ↦ by
        rw [flip_apply, flip_apply, boxProduct_tr_boxTmul, boxTmul_tr_left] }

/-- Evaluates the symmetry morphism `boxSwapHom M N` on a box generator. -/
@[simp, grind =] theorem boxSwapHom_app_boxTmul {H K : Subgroup G} (hKH : K ≤ H) (m : M.obj K)
    (n : N.obj K) : (boxSwapHom M N).app H (boxTmul H hKH m n) = boxTmul H hKH n m := by
  dsimp only [boxSwapHom]; simp

/-- Symmetry isomorphism `M □ N ≅ N □ M`. -/
noncomputable def boxBraiding (M : MackeyFunctor.{v, u, w₁} R G)
    (N : MackeyFunctor.{v, u, w₂} R G) : boxProduct M N ≅ boxProduct N M where
  hom := boxSwapHom M N; inv := boxSwapHom N M
  hom_inv_id := boxHom_ext fun H m n ↦ by simp
  inv_hom_id := boxHom_ext fun H m n ↦ by simp

private noncomputable def baMap_f (H : Subgroup G) (p : P.obj H) {K : Subgroup G} (hKH : K ≤ H) :
    M.obj K →ₗ[R] N.obj K →ₗ[R] (boxProduct M (boxProduct N P)).obj H :=
  LinearMap.mk₂ R (fun m n ↦ boxTmul H hKH m (boxTmul K le_rfl n (P.res hKH p)))
    (fun _ _ _ ↦ by simp [map_add]) (fun _ _ _ ↦ by simp [map_smul])
    (fun _ _ _ ↦ by simp [map_add]) (fun _ _ _ ↦ by simp [map_smul])

private lemma baMap_hc (H : Subgroup G) (p : P.obj H) {K K' : Subgroup G} (hKH : K ≤ H)
    (hK'H : K' ≤ H) {g : G} (hg : g ∈ H) (hK : K.map (MulAut.conj g).toMonoidHom = K')
    (m : M.obj K) (n : N.obj K) :
    baMap_f M N P H p hK'H (M.conj g hK m) (N.conj g hK n) =
      baMap_f M N P H p hKH m n := by
  dsimp only [baMap_f, mk₂_apply]
  have hp : P.conj g hK (P.res hKH p) = P.res hK'H p := by
    rw [← comp_apply (P.conj g hK), P.conj_res g hKH hK (cSub_self hg) hK'H, comp_apply,
      DFunLike.congr_fun (P.conj_mem hg (cSub_self hg)) p, id_apply]
  rw [← hp, ← boxProduct_conj_boxTmul_self g hK n (P.res hKH p), boxTmul_conj hKH hK'H hg hK]

private lemma baMap_hL (H : Subgroup G) (p : P.obj H) {J K : Subgroup G} (h₁ : J ≤ K)
    (h₂ : K ≤ H) (m : M.obj J) (n : N.obj K) :
    baMap_f M N P H p h₂ (M.tr h₁ m) n =
      baMap_f M N P H p (h₁.trans h₂) m (N.res h₁ n) := by
  dsimp only [baMap_f, mk₂_apply]
  rw [boxTmul_tr_left h₁ h₂, boxProduct_res_boxTmul_self h₁ n, P.res_comp_apply]

private lemma baMap_hR (H : Subgroup G) (p : P.obj H) {J K : Subgroup G} (h₁ : J ≤ K)
    (h₂ : K ≤ H) (m : M.obj K) (n : N.obj J) :
    baMap_f M N P H p h₂ m (N.tr h₁ n) =
      baMap_f M N P H p (h₁.trans h₂) (M.res h₁ m) n := by
  dsimp only [baMap_f, mk₂_apply]
  rw [boxTmul_tr_left (M := N) (N := P) h₁ le_rfl n (P.res h₂ p), P.res_comp_apply,
    ← boxProduct_tr_boxTmul (M := N) (N := P) le_rfl h₁ n _, boxTmul_tr_right h₁ h₂]

private noncomputable def baMap (H : Subgroup G) (p : P.obj H) :
    (boxProduct M N).obj H →ₗ[R] (boxProduct M (boxProduct N P)).obj H :=
  boxProductLift (fun {_} hKH ↦ baMap_f M N P H p hKH)
    (baMap_hc M N P H p) (baMap_hL M N P H p) (baMap_hR M N P H p)

private lemma baMap_bt {H K : Subgroup G} (hKH : K ≤ H) (m : M.obj K) (n : N.obj K) (p : P.obj H) :
    baMap M N P H p (boxTmul H hKH m n) = boxTmul H hKH m (boxTmul K le_rfl n (P.res hKH p)) :=
  (boxProductLift_boxTmul (M := M) (N := N) (f := fun {_} hKH ↦ baMap_f M N P H p hKH)
    (hc := baMap_hc M N P H p) (hL := baMap_hL M N P H p) (hR := baMap_hR M N P H p)
    hKH m n).trans rfl

private noncomputable def baApp (H : Subgroup G) :
    (boxProduct M N).obj H →ₗ[R] P.obj H →ₗ[R] (boxProduct M (boxProduct N P)).obj H :=
  LinearMap.mk₂ R (fun x p ↦ baMap M N P H p x) (fun _ _ _ ↦ map_add _ _ _)
    (fun _ _ _ ↦ map_smul _ _ _)
    (fun x p₁ p₂ ↦ DFunLike.congr_fun (boxProduct_ext_linear (M := M) (N := N)
      (f := baMap M N P H (p₁ + p₂)) (g := baMap M N P H p₁ + baMap M N P H p₂) fun _ _ _ ↦ by
        simp only [LinearMap.add_apply, baMap_bt, map_add]) x)
    (fun r x p ↦ DFunLike.congr_fun (boxProduct_ext_linear (M := M) (N := N)
      (f := baMap M N P H (r • p)) (g := r • baMap M N P H p) fun _ _ _ ↦ by
        simp only [LinearMap.smul_apply, baMap_bt, map_smul]) x)

private lemma ba_trR {K J H : Subgroup G} (h : K ≤ H) (hJH : J ≤ H) (D : dcSub K J H)
    (m : M.obj J) (n : N.obj J) (p : P.obj K) :
    boxTmul H (inf_le_left.trans h) (M.conj (dcRep D : G) (mc J K _) (M.res inf_le_left m))
      (boxTmul (K ⊓ cSub (dcRep D : G) J) le_rfl
        (N.conj (dcRep D : G) (mc J K _) (N.res inf_le_left n)) (P.res inf_le_left p)) =
      boxTmul H hJH m (boxTmul J le_rfl n (P.mackeySummand K J (dcRep (dcInv J K H D) : G) p)) := by
  set E := dcInv J K H D; set s := (dcRep D : G); set t := (dcRep E : G)
  have hE_eq : dcMk J K H (dcRep D)⁻¹ = E := by
    change _ = dcInv J K H D; nth_rw 2 [← dcRep_eq D]; rfl
  obtain ⟨j, hj, k, hk, hst⟩ := dcRep_eq_rel E (x := (dcRep D)⁻¹) hE_eq
  have hst_mul : (s * j) * t = k⁻¹ := by
    have hts : s⁻¹ = j * t * k := by simpa [E, s, t] using hst
    have hinv := congrArg Inv.inv hts; rw [inv_inv] at hinv; rw [hinv]; group
  have hsub : cSub (s * j) (J ⊓ cSub t K) = K ⊓ cSub s J := by
    rw [cSub_inf, ← cSub_comp, cSub_self hj, cSub_comp, hst_mul, cSub_self (K.inv_mem hk), inf_comm]
  rw [mackeySummand_apply, boxTmul_tr_right (M := N) (N := P) inf_le_left le_rfl,
    ← boxProduct_tr_boxTmul (M := N) (N := P) le_rfl inf_le_left,
    boxTmul_tr_right (M := M) (N := boxProduct N P) inf_le_left hJH,
    ← boxTmul_conj (inf_le_left.trans hJH) (inf_le_left.trans h)
      (H.mul_mem (dcRep D).2 (hJH hj)) hsub, boxProduct_conj_boxTmul_self (s * j) hsub,
    conj_res_eq_of_mul_right M hj rfl inf_le_left inf_le_left hsub (mc J K s) m,
    conj_res_eq_of_mul_right N hj rfl inf_le_left inf_le_left hsub (mc J K s) n,
    conj_conj_res_eq P (K.inv_mem hk) (by rw [hst_mul, one_mul]) inf_le_left inf_le_left
      (mc K J t) hsub (cSub_one _) p, P.conj_one_apply]

private noncomputable def baPairing :
    MackeyPairing (boxProduct M N) P (boxProduct M (boxProduct N P)) where
  app := baApp M N P
  naturality_res {K H} h x p := by
    dsimp only [baApp, mk₂_apply]; refine DFunLike.congr_fun (boxProduct_ext_linear
      (f := ((boxProduct M (boxProduct N P)).res h).comp (baMap M N P H p))
      (g := (baMap M N P K (P.res h p)).comp ((boxProduct M N).res h)) fun {A} hAH m n ↦ ?_) x
    let _ := Fintype.ofFinite
      (DoubleCoset.Quotient (K.subgroupOf H : Set H) (A.subgroupOf H : Set H))
    rw [comp_apply, comp_apply, baMap_bt, boxProduct_res_boxTmul, boxProduct_res_boxTmul,
      finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, map_sum]
    refine Finset.sum_congr rfl fun D _ ↦ ?_; set s := ((Quotient.out D : H) : G)
    simp only [baMap_bt, boxProduct_res_boxTmul_self, boxProduct_conj_boxTmul_self]
    rw [P.res_comp_apply, conj_res_eq_of_mul_right P (Quotient.out D).2 (one_mul s).symm _
      (inf_le_left.trans h) (mc A K s) (cSub_one _) p, P.conj_one_apply, P.res_comp_apply]
  naturality_conj {H H'} g hHH' x p := by
    dsimp only [baApp, mk₂_apply]; refine DFunLike.congr_fun (boxProduct_ext_linear
      (f := ((boxProduct M (boxProduct N P)).conj g hHH').comp (baMap M N P H p))
      (g := (baMap M N P H' (P.conj g hHH' p)).comp ((boxProduct M N).conj g hHH'))
      fun {A} hAH m n ↦ ?_) x
    simp only [comp_apply, baMap_bt, boxProduct_conj_boxTmul]
    rw [← comp_apply (P.conj g rfl), P.conj_res g hAH rfl hHH' (bcLe hAH hHH'), comp_apply]
  tr_left {K H} h x p := by
    dsimp only [baApp, mk₂_apply]; refine DFunLike.congr_fun (boxProduct_ext_linear
      (f := ((boxProduct M (boxProduct N P)).tr h).comp (baMap M N P K (P.res h p)))
      (g := (baMap M N P H p).comp ((boxProduct M N).tr h)) fun {J} hJK m n ↦ ?_) x
    simp only [comp_apply, baMap_bt, boxProduct_tr_boxTmul, P.res_comp_apply]
  tr_right {K H} h x p := by
    dsimp only [baApp, mk₂_apply]; refine DFunLike.congr_fun (boxProduct_ext_linear
      (f := ((boxProduct M (boxProduct N P)).tr h).comp
        ((baMap M N P K p).comp ((boxProduct M N).res h)))
      (g := baMap M N P H (P.tr h p)) fun {J} hJH m n ↦ ?_) x
    let _ := Fintype.ofFinite (dcSub K J H)
    let _ := Fintype.ofFinite (dcSub J K H)
    rw [comp_apply, comp_apply, baMap_bt, boxProduct_res_boxTmul, ← comp_apply (P.res hJH),
      P.res_comp_tr_eq_finsum_transversal h hJH Quotient.out DoubleCoset.out_eq',
      finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, LinearMap.sum_apply, map_sum,
      map_sum, map_sum, map_sum]
    change (∑ D : dcSub K J H, (_ : (boxProduct M (boxProduct N P)).obj H)) =
      ∑ E : dcSub J K H, (_ : (boxProduct M (boxProduct N P)).obj H)
    exact Fintype.sum_equiv (dcInv J K H) _ _ fun D ↦ by
      simp only [baMap_bt, boxProduct_tr_boxTmul]; exact ba_trR M N P h hJH D m n p

/-- Associativity morphism `(M □ N) □ P ⟶ M □ (N □ P)`. -/
noncomputable def boxAssocHom :
    boxProduct (boxProduct M N) P ⟶ boxProduct M (boxProduct N P) :=
  boxHomFromPairing (boxProduct M N) P (boxProduct M (boxProduct N P)) (baPairing M N P)

/-- Evaluates the forward associator `boxAssocHom M N P` on diagonal generators. -/
@[simp, grind =] theorem boxAssocHom_app_boxTmul (H : Subgroup G) (m : M.obj H) (n : N.obj H)
    (p : P.obj H) :
    (boxAssocHom M N P).app H (boxTmul H le_rfl (boxTmul H le_rfl m n) p) =
      boxTmul H le_rfl m (boxTmul H le_rfl n p) := by
  dsimp only [boxAssocHom]; rw [boxHomFromPairing_app_boxTmul]
  dsimp only [baPairing, baApp, mk₂_apply]; rw [baMap_bt]; simp

/-- Inverse associativity morphism `M □ (N □ P) ⟶ (M □ N) □ P`. -/
noncomputable def boxAssocInv :
    boxProduct M (boxProduct N P) ⟶ boxProduct (boxProduct M N) P :=
  boxSwapHom M (boxProduct N P) ≫ boxProductMap (boxSwapHom N P) (𝟙 M) ≫ boxAssocHom P N M ≫
    boxProductMap (𝟙 P) (boxSwapHom N M) ≫ boxSwapHom P (boxProduct M N)

/-- Evaluates the inverse associator `boxAssocInv M N P` on diagonal generators. -/
@[simp, grind =] theorem boxAssocInv_app_boxTmul (H : Subgroup G) (m : M.obj H) (n : N.obj H)
    (p : P.obj H) :
    (boxAssocInv M N P).app H (boxTmul H le_rfl m (boxTmul H le_rfl n p)) =
      boxTmul H le_rfl (boxTmul H le_rfl m n) p := by
  dsimp only [boxAssocInv]; simp

/-- Associator isomorphism `(M □ N) □ P ≅ M □ (N □ P)`. -/
noncomputable def boxAssociator :
    boxProduct (boxProduct M N) P ≅ boxProduct M (boxProduct N P) where
  hom := boxAssocHom M N P; inv := boxAssocInv M N P
  hom_inv_id := boxTriHom_ext_left fun H m n p ↦ by
    rw [MackeyFunctor.category_comp_app, comp_apply, boxAssocHom_app_boxTmul,
      boxAssocInv_app_boxTmul, MackeyFunctor.category_id_app, id_apply]
  inv_hom_id := boxTriHom_ext_right fun H m n p ↦ by simp
end BoxExtAndMonoidalMaps
end BoxEquivAndMonoidal

/-! ### 4. Commutative Monoids for the Box Product and Green Equivalence -/

section BoxCommMonoidsAndGreen
open LinearMap (comp_apply id_apply)

/-- A commutative monoid object internal to Mackey functors under `boxProduct`. -/
structure BoxCommMonoid (R : Type v) [CommRing R] (G : Type u) [Group G] [Finite G] where
  /-- Underlying Dress–Green Mackey functor. -/
  toMackey : MackeyFunctor.{v, u, max u w} R G
  /-- Multiplicative unit element `one H ∈ toMackey.obj H` at each subgroup `H ≤ G`. -/
  one : ∀ H : Subgroup G, toMackey.obj H
  /-- Restriction preserves the multiplicative unit. -/
  res_one : ∀ {H K : Subgroup G} (h : H ≤ K), toMackey.res h (one K) = one H
  /-- Conjugation preserves the multiplicative unit. -/
  conj_one : ∀ {H K : Subgroup G} (g : G) (h : H.map (MulAut.conj g).toMonoidHom = K),
    toMackey.conj g h (one H) = one K
  /-- Multiplication morphism `toMackey □ toMackey ⟶ toMackey`. -/
  mulHom : boxProduct toMackey toMackey ⟶ toMackey
  /-- Associativity coherence for `mulHom` with respect to `boxAssociator`. -/
  mulHom_assoc : (boxAssociator toMackey toMackey toMackey).hom ≫
      boxProductMap (𝟙 toMackey) mulHom ≫ mulHom = boxProductMap mulHom (𝟙 toMackey) ≫ mulHom
  /-- Left unit law for `mulHom`. -/
  one_mulHom : ∀ (H : Subgroup G) (x : toMackey.obj H),
    mulHom.app H (boxTmul H le_rfl (one H) x) = x
  /-- Right unit law for `mulHom`. -/
  mulHom_one : ∀ (H : Subgroup G) (x : toMackey.obj H),
    mulHom.app H (boxTmul H le_rfl x (one H)) = x
  /-- Commutativity of `mulHom` under the box braiding. -/
  mulHom_comm : (boxBraiding toMackey toMackey).hom ≫ mulHom = mulHom

/-- Extensionality for `CommGreenFunctor` when underlying `MackeyFunctor`s agree. -/
theorem commGreenFunctor_eq_of_fields {R : Type v} [CommSemiring R] {G : Type u} [Group G]
    [Finite G] {Γ₁ Γ₂ : CommGreenFunctor.{v, u, w} R G}
    (hM : Γ₁.toMackeyFunctor = Γ₂.toMackeyFunctor)
    (h1 : ∀ H, cast (congrArg (fun M ↦ M.obj H) hM) (Γ₁.one H) = Γ₂.one H)
    (hm : ∀ H x y, cast (congrArg (fun M ↦ M.obj H) hM) (Γ₁.mul H x y) =
      Γ₂.mul H (cast (congrArg (fun M ↦ M.obj H) hM) x)
        (cast (congrArg (fun M ↦ M.obj H) hM) y)) : Γ₁ = Γ₂ := by
  rcases Γ₁ with ⟨⟨M₁, o₁, μ₁, _, _, _, _, _, _, _, _, _⟩, _⟩
  rcases Γ₂ with ⟨⟨M₂, o₂, μ₂, _, _, _, _, _, _, _, _, _⟩, _⟩
  dsimp only at hM h1 hm; subst hM
  have ho : o₁ = o₂ := funext h1
  have hmu : μ₁ = μ₂ := funext fun H ↦ LinearMap.ext₂ (hm H)
  subst ho hmu; rfl

/-- Extensionality for `BoxCommMonoid` when underlying `MackeyFunctor`s agree. -/
theorem BoxCommMonoid.eq_of_fields {R : Type v} [CommRing R] {G : Type u} [Group G] [Finite G]
    {B₁ B₂ : BoxCommMonoid.{v, u, w} R G} (hM : B₁.toMackey = B₂.toMackey)
    (h1 : ∀ H, cast (congrArg (fun M ↦ M.obj H) hM) (B₁.one H) = B₂.one H)
    (hm : cast (congrArg (fun M ↦ boxProduct M M ⟶ M) hM) B₁.mulHom = B₂.mulHom) : B₁ = B₂ := by
  rcases B₁ with ⟨M₁, o₁, _, _, μ₁, _, _, _, _⟩; rcases B₂ with ⟨M₂, o₂, _, _, μ₂, _, _, _, _⟩
  dsimp only at hM h1 hm; subst hM
  have ho : o₁ = o₂ := funext h1
  have hmu : μ₁ = μ₂ := hm
  subst ho hmu
  rfl

/-- Convert a commutative Green functor into a `BoxCommMonoid` via the box pairing. -/
@[expose] noncomputable def commGreenFunctorToBoxCommMonoid (R : Type v) [CommRing R]
    (G : Type u) [Group G] [Finite G] (Γ : CommGreenFunctor.{v, u, max u w} R G) :
    BoxCommMonoid.{v, u, w} R G where
  toMackey := Γ.toMackeyFunctor; one := Γ.one; res_one := Γ.res_map_one
  conj_one := Γ.conj_map_one
  mulHom := boxHomFromPairing _ _ _
    { app := Γ.mul, naturality_res := fun h x y ↦ Γ.res_map_mul h x y
      naturality_conj := fun g h x y ↦ Γ.conj_map_mul g h x y
      tr_left := fun h x y ↦ Γ.tr_mul_res h x y, tr_right := fun h x y ↦ Γ.tr_res_mul h y x }
  mulHom_assoc := boxTriHom_ext_left fun H x y z ↦ by
    simp only [MackeyFunctor.category_comp_app, comp_apply, MackeyFunctor.category_id_app,
      id_apply, boxAssociator, boxAssocHom_app_boxTmul, boxProductMap_app_boxTmul,
      boxHomFromPairing_app_boxTmul, MackeyFunctor.tr_refl_apply]
    exact (Γ.mul_assoc H x y z).symm
  one_mulHom H x := by simp [Γ.one_mul]
  mulHom_one H x := by simp [Γ.mul_one]
  mulHom_comm := boxHom_ext fun H x y ↦ by
    simp only [MackeyFunctor.category_comp_app, comp_apply, boxBraiding,
      boxSwapHom_app_boxTmul, boxHomFromPairing_app_boxTmul, MackeyFunctor.tr_refl_apply]
    exact Γ.mul_comm H y x

/-- Underlying Mackey functor of `commGreenFunctorToBoxCommMonoid`. -/
@[simp, grind =] theorem commGreenFunctorToBoxCommMonoid_toMackey {R : Type v} [CommRing R]
    {G : Type u} [Group G] [Finite G] (Γ : CommGreenFunctor.{v, u, max u w} R G) :
    (commGreenFunctorToBoxCommMonoid R G Γ).toMackey = Γ.toMackeyFunctor := rfl

/-- Unit element of `commGreenFunctorToBoxCommMonoid`. -/
@[simp, grind =] theorem commGreenFunctorToBoxCommMonoid_one {R : Type v} [CommRing R]
    {G : Type u} [Group G] [Finite G] (Γ : CommGreenFunctor.{v, u, max u w} R G)
    (H : Subgroup G) : (commGreenFunctorToBoxCommMonoid R G Γ).one H = Γ.one H := rfl

/-- Evaluates multiplication of `commGreenFunctorToBoxCommMonoid` on diagonal box generators. -/
@[grind =] theorem commGreenFunctorToBoxCommMonoid_mulHom_boxTmul {R : Type v}
    [CommRing R] {G : Type u} [Group G] [Finite G] (Γ : CommGreenFunctor.{v, u, max u w} R G)
    (H : Subgroup G) (x y : Γ.obj H) :
    (commGreenFunctorToBoxCommMonoid R G Γ).mulHom.app H (boxTmul H le_rfl x y) = Γ.mul H x y := by
  change (boxHomFromPairing Γ.toMackeyFunctor Γ.toMackeyFunctor Γ.toMackeyFunctor
    _).app H (boxTmul H le_rfl x y) = Γ.mul H x y
  rw [boxHomFromPairing_app_boxTmul, MackeyFunctor.tr_refl_apply]

/-- Convert a `BoxCommMonoid` into a `CommGreenFunctor`. -/
@[expose] noncomputable def BoxCommMonoid.toCommGreenFunctor (R : Type v) [CommRing R]
    (G : Type u) [Group G] [Finite G] (B : BoxCommMonoid.{v, u, w} R G) :
    CommGreenFunctor.{v, u, max u w} R G where
  toMackeyFunctor := B.toMackey; one := B.one
  mul H := (pairingFromBoxHom B.toMackey B.toMackey B.toMackey B.mulHom).app H
  one_mul H x := by rw [pairingFromBoxHom_app]; exact B.one_mulHom H x
  mul_one H x := by rw [pairingFromBoxHom_app]; exact B.mulHom_one H x
  mul_assoc H x y z := by
    have h := DFunLike.congr_fun (congrArg (fun η ↦ η.app H) B.mulHom_assoc)
      (boxTmul H le_rfl (boxTmul H le_rfl x y) z)
    simp only [MackeyFunctor.category_comp_app, comp_apply, MackeyFunctor.category_id_app,
      id_apply, boxAssociator, boxAssocHom_app_boxTmul, boxProductMap_app_boxTmul] at h
    simpa [pairingFromBoxHom_app] using h.symm
  res_map_one := B.res_one
  res_map_mul := (pairingFromBoxHom B.toMackey B.toMackey B.toMackey B.mulHom).naturality_res
  conj_map_one := B.conj_one
  conj_map_mul := (pairingFromBoxHom B.toMackey B.toMackey B.toMackey B.mulHom).naturality_conj
  tr_mul_res := (pairingFromBoxHom B.toMackey B.toMackey B.toMackey B.mulHom).tr_left
  tr_res_mul h x y := (pairingFromBoxHom B.toMackey B.toMackey B.toMackey B.mulHom).tr_right h y x
  mul_comm H x y := by
    have h := DFunLike.congr_fun (congrArg (fun η ↦ η.app H) B.mulHom_comm) (boxTmul H le_rfl x y)
    simp only [MackeyFunctor.category_comp_app, comp_apply, boxBraiding,
      boxSwapHom_app_boxTmul] at h
    simpa [pairingFromBoxHom_app] using h.symm

/-- Underlying Mackey functor of `BoxCommMonoid.toCommGreenFunctor`. -/
@[simp, grind =] theorem BoxCommMonoid.toCommGreenFunctor_toMackey {R : Type v} [CommRing R]
    {G : Type u} [Group G] [Finite G] (B : BoxCommMonoid.{v, u, w} R G) :
    (B.toCommGreenFunctor R G).toMackeyFunctor = B.toMackey := rfl

/-- Unit element of `BoxCommMonoid.toCommGreenFunctor`. -/
@[simp, grind =] theorem BoxCommMonoid.toCommGreenFunctor_one {R : Type v} [CommRing R]
    {G : Type u} [Group G] [Finite G] (B : BoxCommMonoid.{v, u, w} R G) (H : Subgroup G) :
    (B.toCommGreenFunctor R G).one H = B.one H := rfl

/-- Evaluates multiplication of `BoxCommMonoid.toCommGreenFunctor` via `B.mulHom`. -/
@[grind =] theorem BoxCommMonoid.toCommGreenFunctor_mul {R : Type v} [CommRing R]
    {G : Type u} [Group G] [Finite G] (B : BoxCommMonoid.{v, u, w} R G) (H : Subgroup G)
    (x y : B.toMackey.obj H) :
    (B.toCommGreenFunctor R G).mul H x y = B.mulHom.app H (boxTmul H le_rfl x y) := by
  change (pairingFromBoxHom B.toMackey B.toMackey B.toMackey B.mulHom).app H x y = _
  rw [pairingFromBoxHom_app]

/-- **Equivalence between commutative Green functors and commutative monoids under
`boxProduct`**. -/
@[expose] noncomputable def commGreenFunctorEquivBoxCommMonoid (R : Type v) [CommRing R]
    (G : Type u) [Group G] [Finite G] :
    CommGreenFunctor.{v, u, max u w} R G ≃ BoxCommMonoid.{v, u, w} R G where
  toFun := commGreenFunctorToBoxCommMonoid R G
  invFun := BoxCommMonoid.toCommGreenFunctor R G
  left_inv Γ := commGreenFunctor_eq_of_fields rfl (fun _ ↦ rfl) fun H x y ↦
    (BoxCommMonoid.toCommGreenFunctor_mul (commGreenFunctorToBoxCommMonoid R G Γ) H x y).trans
      (commGreenFunctorToBoxCommMonoid_mulHom_boxTmul Γ H x y)
  right_inv B := BoxCommMonoid.eq_of_fields rfl (fun _ ↦ rfl) <| boxHom_ext fun H x y ↦
    (commGreenFunctorToBoxCommMonoid_mulHom_boxTmul
      (B.toCommGreenFunctor R G) H x y).trans
      (BoxCommMonoid.toCommGreenFunctor_mul B H x y)

/-- Forward application of `commGreenFunctorEquivBoxCommMonoid`. -/
@[simp, grind =] theorem commGreenFunctorEquivBoxCommMonoid_apply {R : Type v} [CommRing R]
    {G : Type u} [Group G] [Finite G] (Γ : CommGreenFunctor.{v, u, max u w} R G) :
    commGreenFunctorEquivBoxCommMonoid R G Γ = commGreenFunctorToBoxCommMonoid R G Γ := rfl

/-- Inverse application of `commGreenFunctorEquivBoxCommMonoid`. -/
@[simp, grind =] theorem commGreenFunctorEquivBoxCommMonoid_symm_apply {R : Type v}
    [CommRing R] {G : Type u} [Group G] [Finite G] (B : BoxCommMonoid.{v, u, w} R G) :
    (commGreenFunctorEquivBoxCommMonoid R G).symm B = B.toCommGreenFunctor R G := rfl

/-- **Mackey double-coset multiplication decomposition** in a `GreenFunctor`. -/
theorem greenFunctor_mul_tr_tr {R : Type v} [CommSemiring R] {G : Type u} [Group G] [Finite G]
    (Γ : GreenFunctor.{v, u, w} R G) {H K L : Subgroup G} (hHL : H ≤ L) (hKL : K ≤ L)
    (x : Γ.obj H) (y : Γ.obj K) :
    Γ.mul L (Γ.tr hHL x) (Γ.tr hKL y) =
      ∑ᶠ D : DoubleCoset.Quotient (K.subgroupOf L : Set L) (H.subgroupOf L : Set L),
        Γ.tr (inf_le_left.trans hKL :
            K ⊓ H.map (MulAut.conj ((Quotient.out D : L) : G)).toMonoidHom ≤ L)
          (Γ.mul _ (Γ.conj ((Quotient.out D : L) : G)
              (_root_.AlgebraicTopology.map_conj_inf_map_conj_inv_eq H K _)
              (Γ.res inf_le_left x)) (Γ.res inf_le_left y)) := by
  let _ := Fintype.ofFinite
    (DoubleCoset.Quotient (K.subgroupOf L : Set L) (H.subgroupOf L : Set L))
  rw [← Γ.tr_res_mul hKL y (Γ.tr hHL x), ← comp_apply (Γ.res hKL) (Γ.tr hHL), Γ.mackey hHL hKL,
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    LinearMap.sum_apply, map_sum (Γ.mul K), LinearMap.sum_apply, map_sum (Γ.tr hKL)]
  refine Finset.sum_congr rfl fun D _ ↦ ?_
  simp only [comp_apply]
  have h1 := Γ.tr_mul_res
    (inf_le_left : K ⊓ H.map (MulAut.conj ((Quotient.out D : L) : G)).toMonoidHom ≤ K)
    (Γ.conj ((Quotient.out D : L) : G)
      (_root_.AlgebraicTopology.map_conj_inf_map_conj_inv_eq H K _)
      (Γ.res inf_le_left x)) y
  have h2 := Γ.tr_comp_apply
    (inf_le_left : K ⊓ H.map (MulAut.conj ((Quotient.out D : L) : G)).toMonoidHom ≤ K) hKL
    (Γ.mul _ (Γ.conj ((Quotient.out D : L) : G)
        (_root_.AlgebraicTopology.map_conj_inf_map_conj_inv_eq H K _)
        (Γ.res inf_le_left x)) (Γ.res inf_le_left y))
  exact (congrArg (Γ.tr hKL) h1).symm.trans h2

/-- **Symmetric monoidal box product and Green-functor equivalence theorem**. -/
theorem greenFunctor_boxProduct_symmMonoidal
    (R : Type v) [CommRing R] (G : Type u) [Group G] [Finite G] :
    (∀ (M N P : MackeyFunctor.{v, u, max u w} R G),
      Nonempty ((boxProduct M N ⟶ P) ≃ MackeyPairing M N P) ∧
      Function.Bijective (boxProductHomEquivPairing M N P)) ∧
    (∀ (M N : MackeyFunctor.{v, u, max u w} R G),
      (boxBraiding M N).hom ≫ (boxBraiding M N).inv = 𝟙 (boxProduct M N) ∧
      (boxBraiding M N).inv ≫ (boxBraiding M N).hom = 𝟙 (boxProduct N M)) ∧
    (∀ (M N P : MackeyFunctor.{v, u, max u w} R G),
      (boxAssociator M N P).hom ≫ (boxAssociator M N P).inv =
        𝟙 (boxProduct (boxProduct M N) P) ∧
      (boxAssociator M N P).inv ≫ (boxAssociator M N P).hom =
        𝟙 (boxProduct M (boxProduct N P))) ∧
    Function.Bijective (commGreenFunctorEquivBoxCommMonoid.{v, u, w} R G) ∧
    (∀ (Γ : CommGreenFunctor.{v, u, max u w} R G) {K H : Subgroup G} (h : K ≤ H)
        (x : Γ.obj K) (y : Γ.obj H),
      Γ.tr h (Γ.mul K x (Γ.res h y)) = Γ.mul H (Γ.tr h x) y ∧
      Γ.tr h (Γ.mul K (Γ.res h y) x) = Γ.mul H y (Γ.tr h x)) ∧
    (∀ (Γ : CommGreenFunctor.{v, u, max u w} R G) {H K L : Subgroup G}
        (hHL : H ≤ L) (hKL : K ≤ L) (x : Γ.obj H) (y : Γ.obj K),
      Γ.mul L (Γ.tr hHL x) (Γ.tr hKL y) =
        ∑ᶠ D : DoubleCoset.Quotient (K.subgroupOf L : Set L) (H.subgroupOf L : Set L),
          Γ.tr (inf_le_left.trans hKL :
              K ⊓ H.map (MulAut.conj ((Quotient.out D : L) : G)).toMonoidHom ≤ L)
            (Γ.mul _ (Γ.conj ((Quotient.out D : L) : G)
                (_root_.AlgebraicTopology.map_conj_inf_map_conj_inv_eq H K _)
                (Γ.res inf_le_left x)) (Γ.res inf_le_left y))) :=
  ⟨fun M N P ↦ ⟨⟨boxProductHomEquivPairing M N P⟩, (boxProductHomEquivPairing M N P).bijective⟩,
   fun M N ↦ ⟨(boxBraiding M N).hom_inv_id, (boxBraiding M N).inv_hom_id⟩,
   fun M N P ↦ ⟨(boxAssociator M N P).hom_inv_id, (boxAssociator M N P).inv_hom_id⟩,
   (commGreenFunctorEquivBoxCommMonoid.{v, u, w} R G).bijective,
   fun Γ _ _ h x y ↦ ⟨Γ.tr_mul_res h x y, Γ.tr_res_mul h x y⟩,
   fun Γ {_ _ _} hHL hKL x y ↦ greenFunctor_mul_tr_tr Γ.toGreenFunctor hHL hKL x y⟩

/-! ### 5. Private Non-Vacuity and Sharpness Witnesses -/

private theorem burnsideCokernel_and_dress_witness :
    Nat.card ((OrbitType (Multiplicative (ZMod 2)) → ℤ) ⧸
      (BurnsideRing.totalMarkRingHom (G := Multiplicative (ZMod 2))).toAddMonoidHom.range) = 2 ∧
    Nat.card ((OrbitType (Equiv.Perm (Fin 3)) → ℤ) ⧸
      (BurnsideRing.totalMarkRingHom (G := Equiv.Perm (Fin 3))).toAddMonoidHom.range) = 12 ∧
    (let x₂ : OrbitType (Multiplicative (ZMod 2)) → ℤ :=
      fun o ↦ @ite _ (o = ⊥) (Classical.propDecidable _) 1 0
    x₂ ∉ (BurnsideRing.totalMarkRingHom (G := Multiplicative (ZMod 2))).toAddMonoidHom.range) ∧
    (let x₃ : OrbitType (Equiv.Perm (Fin 3)) → ℤ :=
      fun o ↦ @ite _ (o = ⊥) (Classical.propDecidable _) 1 0
    x₃ ∉ (BurnsideRing.totalMarkRingHom (G := Equiv.Perm (Fin 3))).toAddMonoidHom.range) := by
  classical
  have hz2 : Nat.card ((OrbitType (Multiplicative (ZMod 2)) → ℤ) ⧸
      (BurnsideRing.totalMarkRingHom (G := Multiplicative (ZMod 2))).toAddMonoidHom.range) = 2 := by
    simpa [PaperLib.RepresentationTheory.Action.burnsideGhostHom_def] using
      PaperLib.RepresentationTheory.Action.natCard_burnsideGhostCokernel_zmod2
  have hs3 : Nat.card ((OrbitType (Equiv.Perm (Fin 3)) → ℤ) ⧸
      (BurnsideRing.totalMarkRingHom (G := Equiv.Perm (Fin 3))).toAddMonoidHom.range) = 12 := by
    rw [(burnsideCokernel_weylEulerCongruence (Equiv.Perm (Fin 3))).1]
    let H₂ := MulAction.stabilizer (Equiv.Perm (Fin 3)) (2 : Fin 3)
    let H₃ := alternatingGroup (Fin 3)
    let o₀ : OrbitType (Equiv.Perm (Fin 3)) := ⊥; let o₂ := OrbitType.mk H₂
    let o₃ := OrbitType.mk H₃; let o₆ : OrbitType (Equiv.Perm (Fin 3)) := ⊤
    have hconj : ∀ a : Fin 3, OrbitType.mk (MulAction.stabilizer (Equiv.Perm (Fin 3)) a) = o₂ :=
      fun a ↦ OrbitType.mk_eq_mk_iff.mpr ⟨Equiv.swap a 2, by
        ext x; simp only [Subgroup.mem_pointwise_smul_iff_inv_smul_mem,
          MulAction.mem_stabilizer_iff, Equiv.Perm.smul_def, H₂]
        change ((Equiv.swap a 2)⁻¹ * x * Equiv.swap a 2) a = a ↔ x 2 = 2
        rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.Perm.inv_def,
          (Equiv.swap a 2).symm_apply_eq, Equiv.swap_apply_left]⟩
    have huniv : (Finset.univ : Finset (OrbitType (Equiv.Perm (Fin 3)))) = {o₀, o₂, o₃, o₆} := by
      ext o; refine ⟨fun _ ↦ ?_, fun _ ↦ Finset.mem_univ _⟩
      induction o using OrbitType.ind with | h H =>
      rcases Subgroup.fin_three_cases H with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [o₀, o₂, o₃, o₆, OrbitType.bot_def, OrbitType.top_def, hconj, H₃]
    have hG : Nat.card (Equiv.Perm (Fin 3)) = 6 := by rw [Nat.card_eq_fintype_card]; decide
    have hc₂ : o₂.card = 2 :=
      (OrbitType.card_mk H₂).trans (TauCeti.card_stabilizer_perm_fin_three 2)
    have hc₃ : o₃.card = 3 := (OrbitType.card_mk H₃).trans TauCeti.card_alternatingGroup_fin_three
    have hw₀ : o₀.weylCard = 6 := by rw [OrbitType.weylCard_bot, hG]
    have hw₂ : o₂.weylCard = 1 := by
      rw [OrbitType.weylCard_mk]; change H₂.relIndex (Subgroup.normalizer (H₂ : Set _)) = 1
      have hd2 : 2 ∣ Nat.card (Subgroup.normalizer (H₂ : Set (Equiv.Perm (Fin 3)))) := by
        rw [← TauCeti.card_stabilizer_perm_fin_three 2]
        exact Subgroup.card_dvd_of_le (Subgroup.le_normalizer : H₂ ≤ _)
      have hdvd := Subgroup.card_subgroup_dvd_card
        (Subgroup.normalizer (H₂ : Set (Equiv.Perm (Fin 3))))
      obtain ⟨k, hk⟩ := hd2; rw [hk, hG] at hdvd
      have hk6 : 2 * k ≤ 6 := Nat.le_of_dvd (by decide) hdvd
      have hne3 : k ≠ 3 := fun hk3 ↦ TauCeti.not_normal_stabilizer_perm_fin_three 2
        (Subgroup.normalizer_eq_top_iff.mp (Subgroup.eq_top_of_card_eq _ (by rw [hk, hk3, hG])))
      have hne2 : k ≠ 2 := fun hk2 ↦ by rw [hk2] at hdvd; exact (by decide : ¬ 4 ∣ 6) hdvd
      have hpos : 0 < Nat.card (Subgroup.normalizer (H₂ : Set (Equiv.Perm (Fin 3)))) := Nat.card_pos
      rw [(Subgroup.eq_of_le_of_card_ge Subgroup.le_normalizer
        (by rw [TauCeti.card_stabilizer_perm_fin_three 2, hk]; omega)).symm, Subgroup.relIndex_self]
    have hw₃ : o₃.weylCard = 2 := by
      rw [OrbitType.weylCard_mk]; change H₃.relIndex (Subgroup.normalizer (H₃ : Set _)) = 2
      rw [Subgroup.normalizer_eq_top_iff.mpr (alternatingGroup.normal (α := Fin 3)),
        Subgroup.relIndex_top_right]
      have hm := Subgroup.card_mul_index H₃
      rw [TauCeti.card_alternatingGroup_fin_three, hG] at hm; omega
    have hne : ∀ {a b : OrbitType (Equiv.Perm (Fin 3))}, a.card ≠ b.card → a ≠ b :=
      fun hxy h ↦ hxy (congrArg OrbitType.card h)
    have h0 : o₀.card = 1 := by simp [o₀, OrbitType.bot_def]
    have h6 : o₆.card = 6 := by
      change (⊤ : OrbitType (Equiv.Perm (Fin 3))).card = 6
      rw [OrbitType.top_def, OrbitType.card_mk, Subgroup.card_top, hG]
    rw [huniv, Finset.prod_insert, Finset.prod_insert, Finset.prod_insert, Finset.prod_singleton,
      hw₀, hw₂, hw₃, OrbitType.weylCard_top]
    · norm_num
    · exact Finset.notMem_singleton.mpr (hne (by omega))
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne (by omega), hne (by omega)⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne (by omega), hne (by omega), hne (by omega)⟩
  have hnot : ∀ {G : Type} [Group G] [Finite G] [Nontrivial G],
      (fun o : OrbitType G ↦ @ite _ (o = ⊥) (Classical.propDecidable _) (1 : ℤ) 0) ∉
        (BurnsideRing.totalMarkRingHom (G := G)).toAddMonoidHom.range := fun {G} _ _ _ hm ↦ by
    let _ := Fintype.ofFinite (⊥ : Subgroup G).WeylGroup
    have hd := ((burnsideCokernel_weylEulerCongruence G).2 _).mp hm (⊥ : Subgroup G)
    have hsum : (∑ w : (⊥ : Subgroup G).WeylGroup,
        @ite _ (OrbitType.mk (weylExtension ⊥ w) = ⊥)
          (Classical.propDecidable _) (1 : ℤ) 0) = 1 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : (⊥ : Subgroup G).WeylGroup)),
        weylExtension_one, OrbitType.bot_def, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        Finset.sum_eq_zero fun w hw ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_gt <| by
          simpa [OrbitType.bot_def] using
            orbitType_lt_weylExtension_of_ne_one ⊥ (Finset.mem_erase.mp hw).1), add_zero]
    rw [hsum, ← OrbitType.weylCard_mk, ← OrbitType.bot_def, OrbitType.weylCard_bot] at hd
    exact not_le_of_gt (Finite.one_lt_card (α := G))
      (Nat.le_of_dvd zero_lt_one (Int.ofNat_dvd.mp hd))
  exact ⟨hz2, hs3, hnot, hnot⟩

private theorem boxCommMonoid_const_zmod2_witness :
    let G := Multiplicative (ZMod 2)
    let Γ := CommGreenFunctor.const ℤ G ℤ
    let B := commGreenFunctorEquivBoxCommMonoid ℤ G Γ
    B.mulHom.app ⊤ (boxTmul ⊤ le_rfl (2 : ℤ) (3 : ℤ)) = (6 : ℤ) ∧
      B.mulHom.app ⊤ (boxTmul ⊤ le_rfl (2 : ℤ) (3 : ℤ)) ≠ (0 : ℤ) ∧
      B.toMackey.tr (bot_le : (⊥ : Subgroup G) ≤ ⊤) (1 : ℤ) = (2 : ℤ) := by
  let G := Multiplicative (ZMod 2); let Γ := CommGreenFunctor.const ℤ G ℤ
  have h6 : (commGreenFunctorEquivBoxCommMonoid ℤ G Γ).mulHom.app ⊤
      (boxTmul ⊤ le_rfl (2 : ℤ) (3 : ℤ)) = (6 : ℤ) := by
    refine (commGreenFunctorToBoxCommMonoid_mulHom_boxTmul Γ ⊤ (2 : ℤ) (3 : ℤ)).trans ?_
    change ((2 : ℤ) * (3 : ℤ)) = (6 : ℤ)
    norm_num
  refine ⟨h6, fun h0 ↦ absurd (h6.symm.trans h0) (by norm_num : (6 : ℤ) ≠ 0), ?_⟩
  change ((⊥ : Subgroup G).relIndex ⊤ • (1 : ℤ)) = (2 : ℤ)
  rw [Subgroup.relIndex_top_right, Subgroup.index_bot, Nat.card_eq_fintype_card,
    Fintype.card_multiplicative, ZMod.card]
  norm_num

end BoxCommMonoidsAndGreen
end PaperLib.AlgebraicTopology.GenuineBurnsideTomDieck
