module

public import PaperLib.GroupTheory.GroupHomology.HopfFormula.Theorem

import TauCeti.RepresentationTheory.Homological.GroupHomology.FiniteCyclic

/-!
# Concrete Hopf Formula Calculations

Explicit calculations of second integral homology via Hopf's formula and Heisenberg central
extensions: `H₂(ℤ × ℤ, ℤ) ≃+ ℤ`, `H₂(C₂ × C₂, ℤ) ≃+ ZMod 2` (cardinality `2`, nontrivial), and
`H₂(C₂, ℤ) = 0`.

## Main declarations

* `groupHomology.basic_commutator_notMem_mutualCommutator`,
  `groupHomology.commutatorFreeTwoQuotientMulEquiv`,
  `groupHomology.H2AbelianizationFreeTwoAddEquiv`.
* `groupHomology.freeAbelianTwoPres`, `groupHomology.freeAbelianTwoPres_surjective`,
  `groupHomology.H2FreeAbelianTwoAddEquiv`, `groupHomology.nontrivial_H2_freeAbelianTwo`.
* `groupHomology.KleinFour`, `groupHomology.kleinFourPres`,
  `groupHomology.kleinFourPres_surjective`, `groupHomology.kleinFourHopfAddEquiv`,
  `groupHomology.H2KleinFourAddEquiv`, `groupHomology.natCard_H2_kleinFour`,
  `groupHomology.nontrivial_H2_kleinFour`, `groupHomology.isZero_H2_cyclicTwo`.
-/

public noncomputable section
open CategoryTheory Limits
open scoped commutatorElement
namespace groupHomology
section ConcreteCalculations
@[ext] private structure Heisenberg (R : Type*) where (a b c : R)
namespace Heisenberg
variable {R : Type*} [CommRing R]
private instance : One (Heisenberg R) := ⟨⟨0, 0, 0⟩⟩

private instance : Mul (Heisenberg R) := ⟨fun x y ↦ ⟨x.a + y.a, x.b + y.b, x.c + y.c + x.a * y.b⟩⟩

private instance : Inv (Heisenberg R) := ⟨fun x ↦ ⟨-x.a, -x.b, -x.c + x.a * x.b⟩⟩

@[simp] private lemma one_a : (1 : Heisenberg R).a = 0 := rfl

@[simp] private lemma one_b : (1 : Heisenberg R).b = 0 := rfl

@[simp] private lemma one_c : (1 : Heisenberg R).c = 0 := rfl

@[simp] private lemma mul_a (x y : Heisenberg R) : (x * y).a = x.a + y.a := rfl

@[simp] private lemma mul_b (x y : Heisenberg R) : (x * y).b = x.b + y.b := rfl

@[simp] private lemma mul_c (x y : Heisenberg R) : (x * y).c = x.c + y.c + x.a * y.b := rfl

@[simp] private lemma inv_a (x : Heisenberg R) : x⁻¹.a = -x.a := rfl

@[simp] private lemma inv_b (x : Heisenberg R) : x⁻¹.b = -x.b := rfl

@[simp] private lemma inv_c (x : Heisenberg R) : x⁻¹.c = -x.c + x.a * x.b := rfl

private instance : Group (Heisenberg R) :=
  { mul_assoc := fun _ _ _ ↦ by ext <;> simp <;> ring, one_mul := fun _ ↦ by ext <;> simp,
    mul_one := fun _ ↦ by ext <;> simp, inv_mul_cancel := fun _ ↦ by ext <;> simp }

variable (R) in
private def freeTwoLift : FreeGroup (Fin 2) →* Heisenberg R :=
  FreeGroup.lift fun i ↦ if i = 0 then ⟨1, 0, 0⟩ else ⟨0, 1, 0⟩

@[simp] private lemma freeTwoLift_of_zero :
    freeTwoLift R (FreeGroup.of 0) = ⟨1, 0, 0⟩ := by simp [freeTwoLift]

@[simp] private lemma freeTwoLift_of_one :
    freeTwoLift R (FreeGroup.of 1) = ⟨0, 1, 0⟩ := by simp [freeTwoLift]

private lemma ab_zero_of_mem_commutator {w : FreeGroup (Fin 2)}
    (hw : w ∈ commutator (FreeGroup (Fin 2))) :
    (freeTwoLift R w).a = 0 ∧ (freeTwoLift R w).b = 0 :=
  Subgroup.closure_induction (fun _ ⟨u, _, v, _, h⟩ ↦ by
      subst h; simp only [commutatorElement_def, map_mul, map_inv, mul_a, inv_a, mul_b, inv_b]
      exact ⟨by ring, by ring⟩)
    (by simp) (fun _ _ _ _ hu hv ↦ by simp [hu.1, hu.2, hv.1, hv.2])
    (fun _ _ hu ↦ by simp [hu.1, hu.2]) hw
end Heisenberg
open Heisenberg

private lemma commute_closure_pair {Q : Type*} [Group Q] {x y : Q} (hxy : Commute x y) :
    ∀ u ∈ Subgroup.closure ({x, y} : Set Q),
      ∀ v ∈ Subgroup.closure ({x, y} : Set Q), Commute u v := by
  have hg0 : ∀ g ∈ ({x, y} : Set Q), ∀ v ∈ Subgroup.closure ({x, y} : Set Q), Commute g v :=
    fun g hg v hv ↦ Subgroup.closure_induction
      (fun _ hz ↦ by
        rcases hg with rfl | rfl <;> rcases hz with rfl | rfl
        exacts [Commute.refl _, hxy, hxy.symm, Commute.refl _])
      (Commute.one_right _) (fun _ _ _ _ ha hb ↦ ha.mul_right hb) (fun _ _ ha ↦ ha.inv_right) hv
  exact fun u hu v hv ↦ Subgroup.closure_induction (fun z hz ↦ hg0 z hz v hv)
    (Commute.one_left _) (fun _ _ _ _ ha hb ↦ ha.mul_left hb) (fun _ _ ha ↦ ha.inv_left) hu

private def basicCommTwo : commutator (FreeGroup (Fin 2)) :=
  ⟨⁅FreeGroup.of (0 : Fin 2), FreeGroup.of (1 : Fin 2)⁆, by
    rw [commutator_def]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)⟩

private lemma commutator_freeTwo_zpow_surjective (x : commutator (FreeGroup (Fin 2))) :
    ∃ n : ℤ, QuotientGroup.mk (s := ⁅(⊤ : Subgroup (FreeGroup (Fin 2))),
        commutator (FreeGroup (Fin 2))⁆.subgroupOf (commutator (FreeGroup (Fin 2)))) x =
      (QuotientGroup.mk basicCommTwo) ^ n := by
  let N := ⁅(⊤ : Subgroup (FreeGroup (Fin 2))), commutator (FreeGroup (Fin 2))⁆
  let π := QuotientGroup.mk' N
  have hz_c : π basicCommTwo.1 ∈ Subgroup.center (FreeGroup (Fin 2) ⧸ N) := by
    rw [Subgroup.mem_center_iff]; intro q; obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N q
    rw [← map_mul, ← map_mul, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq]
    have hc : (g * basicCommTwo.1)⁻¹ * (basicCommTwo.1 * g) = ⁅g⁻¹, basicCommTwo.1⁻¹⁆⁻¹ := by
      simp [commutatorElement_def, mul_assoc]
    exact hc ▸ N.inv_mem (Subgroup.commutator_mem_commutator (Subgroup.mem_top _)
      ((commutator _).inv_mem basicCommTwo.2))
  let Z : Subgroup (FreeGroup (Fin 2) ⧸ N) := Subgroup.zpowers (π basicCommTwo.1)
  have : Z.Normal := Subgroup.normal_of_le_center (Subgroup.zpowers_le.2 hz_c)
  let φ : FreeGroup (Fin 2) →* (FreeGroup (Fin 2) ⧸ N) ⧸ Z := (QuotientGroup.mk' Z).comp π
  have hc01 : Commute (φ (FreeGroup.of 0)) (φ (FreeGroup.of 1)) :=
    commutatorElement_eq_one_iff_commute.1 <| (map_commutatorElement φ _ _).symm.trans <|
      (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_zpowers (π basicCommTwo.1))
  have hgen : ∀ u, φ u ∈ Subgroup.closure {φ (FreeGroup.of 0), φ (FreeGroup.of 1)} := fun u ↦ by
    induction u using FreeGroup.induction_on with
    | one => simp
    | of i =>
      fin_cases i <;> exact Subgroup.subset_closure (by simp)
    | inv_of _ ih => exact Subgroup.inv_mem _ ih
    | mul _ _ iha ihb => exact Subgroup.mul_mem _ iha ihb
  rcases x with ⟨w, hw⟩
  have hwZ : π w ∈ Z := (QuotientGroup.eq_one_iff _).1 <| by
    change φ w = 1; induction hw using Subgroup.closure_induction with
    | mem _ h =>
      rcases h with ⟨u, _, v, _, rfl⟩
      exact (map_commutatorElement φ u v).trans <| commutatorElement_eq_one_iff_commute.2
        (commute_closure_pair hc01 _ (hgen u) _ (hgen v))
    | one | mul _ _ _ _ _ _ | inv _ _ _ => simp_all
  rcases Subgroup.mem_zpowers_iff.1 hwZ with ⟨n, hn⟩
  refine ⟨n, ?_⟩; rw [← QuotientGroup.mk_zpow, QuotientGroup.eq, Subgroup.mem_subgroupOf]
  have hn' : QuotientGroup.mk (s := N) (basicCommTwo.1 ^ n) = QuotientGroup.mk (s := N) w := by
    simpa [π] using hn
  rw [QuotientGroup.eq] at hn'; simpa using N.inv_mem hn'

private lemma freeTwoLift_c_eq_zero_of_ab_zero {R : Type*} [CommRing R]
    {K : Subgroup (FreeGroup (Fin 2))} [K.Normal]
    (hK : ∀ r ∈ K, (freeTwoLift R r).a = 0 ∧ (freeTwoLift R r).b = 0)
    {w : FreeGroup (Fin 2)} (hw : w ∈ ⁅(⊤ : Subgroup (FreeGroup (Fin 2))), K⁆) :
    (freeTwoLift R w).c = 0 :=
  Subgroup.closure_induction (fun _ ⟨g, _, r, hr, h⟩ ↦ by
      subst h; obtain ⟨hra, hrb⟩ := hK r hr
      simp only [commutatorElement_def, map_mul, map_inv, mul_c, mul_a, inv_a, inv_b, inv_c, hra,
        hrb]; ring)
    (by simp) (fun u _ hu _ ihu ihv ↦ by
      simp [(hK u (Subgroup.commutator_le_right ⊤ K hu)).1, ihu, ihv])
    (fun u hu ihu ↦ by simp [(hK u (Subgroup.commutator_le_right ⊤ K hu)).1, ihu]) hw

/-- The basic commutator `[x_0, x_1]` in `FreeGroup (Fin 2)` does not lie in `[F₂, [F₂, F₂]]`. -/
theorem basic_commutator_notMem_mutualCommutator :
    ⁅FreeGroup.of (0 : Fin 2), FreeGroup.of (1 : Fin 2)⁆ ∉
      ⁅(⊤ : Subgroup (FreeGroup (Fin 2))), commutator (FreeGroup (Fin 2))⁆ := fun hmem ↦ by
  have h0 := freeTwoLift_c_eq_zero_of_ab_zero (R := ℤ) (fun _ ↦ ab_zero_of_mem_commutator) hmem
  simp [commutatorElement_def] at h0

private def heisCenterLift {R : Type*} [CommRing R] {H K : Subgroup (FreeGroup (Fin 2))} [K.Normal]
    [(⁅(⊤ : Subgroup (FreeGroup (Fin 2))), K⁆.subgroupOf H).Normal] (hHK : H ≤ K)
    (hK : ∀ r ∈ K, (freeTwoLift R r).a = 0 ∧ (freeTwoLift R r).b = 0) :
    H ⧸ ⁅(⊤ : Subgroup (FreeGroup (Fin 2))), K⁆.subgroupOf H →* Multiplicative R :=
  QuotientGroup.lift _ ⟨⟨fun x ↦ Multiplicative.ofAdd (freeTwoLift R x.1).c, rfl⟩, fun x y ↦ by
      simp [Subgroup.coe_mul, (hK x.1 (hHK x.2)).1, ofAdd_add]⟩
    fun x hx ↦ ofAdd_eq_one.2 (freeTwoLift_c_eq_zero_of_ab_zero hK hx)

/-- **Rank-2 Free-Abelian Hopf Quotient**: `[F₂, F₂] ⧸ [F₂, [F₂, F₂]] ≃* Multiplicative ℤ`. -/
def commutatorFreeTwoQuotientMulEquiv : commutator (FreeGroup (Fin 2)) ⧸
      ⁅(⊤ : Subgroup (FreeGroup (Fin 2))),
        commutator (FreeGroup (Fin 2))⁆.subgroupOf (commutator (FreeGroup (Fin 2))) ≃*
      Multiplicative ℤ := by
  let fwd := heisCenterLift (R := ℤ) le_rfl (fun _ ↦ ab_zero_of_mem_commutator)
  have hc0 : fwd (QuotientGroup.mk basicCommTwo) = Multiplicative.ofAdd (1 : ℤ) := by
    change Multiplicative.ofAdd
      (freeTwoLift ℤ ⁅FreeGroup.of (0 : Fin 2), FreeGroup.of (1 : Fin 2)⁆).c =
        Multiplicative.ofAdd 1; simp [commutatorElement_def]
  exact MulEquiv.ofBijective fwd
    ⟨(MonoidHom.ker_eq_bot_iff fwd).1 <| eq_bot_iff.2 fun q hq ↦ by
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨n, hn⟩ := commutator_freeTwo_zpow_surjective x
      rw [MonoidHom.mem_ker, hn, map_zpow, hc0, ← ofAdd_zsmul, zsmul_one, Int.cast_id,
        ofAdd_eq_one] at hq
      rw [hn, hq, zpow_zero, Subgroup.mem_bot],
     fun m ↦ ⟨(QuotientGroup.mk basicCommTwo) ^ m.toAdd, by
      rw [map_zpow, hc0, ← ofAdd_zsmul, zsmul_one, Int.cast_id, ofAdd_toAdd]⟩⟩

/-- **Second Homology of `F₂^ab`**: `H₂(F₂^ab, ℤ) ≃+ Additive ([F₂, F₂] ⧸ [F₂, [F₂, F₂]])`. -/
def H2AbelianizationFreeTwoAddEquiv :
    groupHomology (Rep.trivial ℤ (Group.Abelianization (FreeGroup (Fin 2))) ℤ) 2 ≃+
      Additive (commutator (FreeGroup (Fin 2)) ⧸
        ⁅(⊤ : Subgroup (FreeGroup (Fin 2))),
          commutator (FreeGroup (Fin 2))⁆.subgroupOf (commutator (FreeGroup (Fin 2)))) := by
  refine (hopfFreeAddEquiv (Group.Abelianization.of (G := FreeGroup (Fin 2)))
    (QuotientGroup.mk'_surjective _)).trans ?_
  let F₂ := FreeGroup (Fin 2)
  have hmut : ⁅(⊤ : Subgroup F₂), (Group.Abelianization.of (G := F₂)).ker⁆ =
      ⁅(⊤ : Subgroup F₂), commutator F₂⁆ := by rw [Group.Abelianization.ker_of]
  let fwd := QuotientGroup.lift (⁅(⊤ : Subgroup F₂), (Group.Abelianization.of (G :=
    F₂)).ker⁆.subgroupOf
      ((Group.Abelianization.of (G := F₂)).ker ⊓ commutator F₂))
    ((QuotientGroup.mk' (⁅(⊤ : Subgroup F₂), commutator F₂⁆.subgroupOf (commutator F₂))).comp
      (Subgroup.inclusion inf_le_right)) fun x hx ↦ (QuotientGroup.eq_one_iff _).2 (hmut ▸ hx)
  exact (MulEquiv.ofBijective fwd
    ⟨(MonoidHom.ker_eq_bot_iff fwd).1 <| eq_bot_iff.2 fun q hq ↦ by
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q; rw [MonoidHom.mem_ker] at hq
      change QuotientGroup.mk (⟨x.1, x.2.2⟩ : commutator F₂) =
        (1 : commutator F₂ ⧸ ⁅(⊤ : Subgroup F₂), commutator F₂⁆.subgroupOf (commutator F₂)) at hq
      rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf] at hq
      rw [Subgroup.mem_bot, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
      exact hmut.symm ▸ hq,
     fun q ↦ by
      obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective q
      exact ⟨QuotientGroup.mk ⟨c.1, (Group.Abelianization.ker_of F₂).symm ▸ c.2, c.2⟩,
        rfl⟩⟩).toAdditive

/-- Standard two-generator free presentation `FreeGroup (Fin 2) →* Multiplicative (ℤ × ℤ)`. -/
def freeAbelianTwoPres : FreeGroup (Fin 2) →* Multiplicative (ℤ × ℤ) :=
  FreeGroup.lift fun i ↦ if i = 0 then Multiplicative.ofAdd (1, 0) else Multiplicative.ofAdd (0, 1)

/-- Defining expression for `groupHomology.freeAbelianTwoPres`. -/
theorem freeAbelianTwoPres_def : freeAbelianTwoPres = FreeGroup.lift fun i ↦
    if i = 0 then Multiplicative.ofAdd (1, 0) else Multiplicative.ofAdd (0, 1) := (rfl)

/-- `groupHomology.freeAbelianTwoPres` is surjective onto `Multiplicative (ℤ × ℤ)`. -/
theorem freeAbelianTwoPres_surjective : Function.Surjective freeAbelianTwoPres := fun m ↦ by
  refine ⟨FreeGroup.of 0 ^ m.toAdd.1 * FreeGroup.of 1 ^ m.toAdd.2, ?_⟩
  apply Multiplicative.toAdd.injective; ext <;> simp [freeAbelianTwoPres, toAdd_mul, toAdd_zpow]

private def abFreeTwoMulEquiv : Group.Abelianization (FreeGroup (Fin 2)) ≃* Multiplicative (ℤ × ℤ)
    := by
  let invH : Multiplicative (ℤ × ℤ) →* Group.Abelianization (FreeGroup (Fin 2)) :=
    { toFun m := Group.Abelianization.of (FreeGroup.of 0) ^ m.toAdd.1 *
        Group.Abelianization.of (FreeGroup.of 1) ^ m.toAdd.2
      map_one' := by simp
      map_mul' x y := by
        rw [toAdd_mul, Prod.fst_add, Prod.snd_add, zpow_add, zpow_add, mul_mul_mul_comm] }
  have hcomp : invH.comp (Group.Abelianization.lift freeAbelianTwoPres) = MonoidHom.id _ :=
    Group.Abelianization.hom_ext _ _ <| FreeGroup.ext_hom _ _ fun (i : Fin 2) ↦ by
      fin_cases i <;> simp [invH, freeAbelianTwoPres]
  exact ⟨⟨Group.Abelianization.lift freeAbelianTwoPres, invH, fun g ↦ DFunLike.congr_fun hcomp g,
    fun m ↦ Multiplicative.toAdd.injective <| by
      ext <;> simp [invH, freeAbelianTwoPres, toAdd_mul, toAdd_zpow]⟩, map_mul _⟩

private def h2FreeTwoBridge {k : Type} [CommRing k] :
    groupHomology (Rep.trivial k (Multiplicative (ℤ × ℤ)) k) 2 ≅
      groupHomology (Rep.trivial k (Group.Abelianization (FreeGroup (Fin 2))) k) 2 :=
  mapIso abFreeTwoMulEquiv.symm (LinearEquiv.refl k k) (fun _ ↦ rfl) 2

/-- **Second Integral Homology of `ℤ × ℤ`**: `H₂(Multiplicative (ℤ × ℤ), ℤ) ≃+ ℤ`. -/
def H2FreeAbelianTwoAddEquiv : groupHomology (Rep.trivial ℤ (Multiplicative (ℤ × ℤ)) ℤ) 2 ≃+ ℤ :=
  (h2FreeTwoBridge (k := ℤ)).toLinearEquiv.toAddEquiv.trans
    (H2AbelianizationFreeTwoAddEquiv.trans
      (commutatorFreeTwoQuotientMulEquiv.toAdditive.trans
        ⟨⟨fun x ↦ x.toMul.toAdd, fun n ↦ Additive.ofMul (Multiplicative.ofAdd n),
          fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩))

/-- `H₂(Multiplicative (ℤ × ℤ), ℤ)` is nontrivial (`≃+ ℤ`). -/
theorem nontrivial_H2_freeAbelianTwo :
    Nontrivial (groupHomology (Rep.trivial ℤ (Multiplicative (ℤ × ℤ)) ℤ) 2) :=
  H2FreeAbelianTwoAddEquiv.toEquiv.nontrivial

/-- The Klein four-group `C₂ × C₂ = Multiplicative (ZMod 2) × Multiplicative (ZMod 2)`. -/
abbrev KleinFour : Type := Multiplicative (ZMod 2) × Multiplicative (ZMod 2)

/-- Standard free presentation `FreeGroup (Fin 2) →* KleinFour` of `C₂ × C₂`. -/
def kleinFourPres : FreeGroup (Fin 2) →* KleinFour := FreeGroup.lift fun i ↦
  if i = 0 then (Multiplicative.ofAdd 1, 1) else (1, Multiplicative.ofAdd 1)

/-- Defining expression for `groupHomology.kleinFourPres`. -/
theorem kleinFourPres_def : kleinFourPres = FreeGroup.lift fun i ↦
    if i = 0 then (Multiplicative.ofAdd 1, 1) else (1, Multiplicative.ofAdd 1) := (rfl)

@[simp, grind =] theorem kleinFourPres_of_zero :
    kleinFourPres (FreeGroup.of 0) = (Multiplicative.ofAdd 1, 1) := by simp [kleinFourPres]

@[simp, grind =] theorem kleinFourPres_of_one :
    kleinFourPres (FreeGroup.of 1) = (1, Multiplicative.ofAdd 1) := by simp [kleinFourPres]

/-- `groupHomology.kleinFourPres` is surjective onto `KleinFour`. -/
theorem kleinFourPres_surjective : Function.Surjective kleinFourPres := fun ⟨x, y⟩ ↦ by
  have h2 : ∀ z : Multiplicative (ZMod 2), z.toAdd = 0 ∨ z.toAdd = 1 := fun z ↦ by
    rcases Fin.exists_fin_two.1 ⟨z.toAdd, rfl⟩ with h | h <;> [left; right] <;> exact h
  rcases h2 x with hx0 | hx1 <;> rcases h2 y with hy0 | hy1
  exacts [⟨1, by ext <;> simp [kleinFourPres, hx0, hy0]⟩,
    ⟨FreeGroup.of 1, by ext <;> simp [kleinFourPres, hx0, hy1]⟩,
    ⟨FreeGroup.of 0, by ext <;> simp [kleinFourPres, hx1, hy0]⟩,
    ⟨FreeGroup.of 0 * FreeGroup.of 1, by ext <;> simp [kleinFourPres, hx1, hy1]⟩]

private lemma freeTwoLift_zmod2_mem_ker {w : FreeGroup (Fin 2)} (hw : w ∈ kleinFourPres.ker) :
    (freeTwoLift (ZMod 2) w).a = 0 ∧ (freeTwoLift (ZMod 2) w).b = 0 := by
  let proj : Heisenberg (ZMod 2) →* KleinFour :=
    ⟨⟨fun x ↦ (Multiplicative.ofAdd x.a, Multiplicative.ofAdd x.b), rfl⟩,
      fun x y ↦ by ext <;> simp [ofAdd_add]⟩
  have hcomp : proj.comp (freeTwoLift (ZMod 2)) = kleinFourPres :=
    FreeGroup.ext_hom _ _ fun i ↦ by fin_cases i <;> rfl
  have h := (DFunLike.congr_fun hcomp w).trans (MonoidHom.mem_ker.1 hw)
  exact ⟨ofAdd_eq_one.1 (Prod.ext_iff.1 h).1, ofAdd_eq_one.1 (Prod.ext_iff.1 h).2⟩

private lemma basic_commutator_sq_mem_mutual_kleinFour :
    ⁅FreeGroup.of (0 : Fin 2), FreeGroup.of (1 : Fin 2)⁆ ^ 2 ∈
      ⁅(⊤ : Subgroup (FreeGroup (Fin 2))), kleinFourPres.ker⁆ := by
  let x := FreeGroup.of (0 : Fin 2); let y := FreeGroup.of (1 : Fin 2)
  have hx2 : x ^ 2 ∈ kleinFourPres.ker := by
    rw [MonoidHom.mem_ker, map_pow]; ext <;> simp [x, kleinFourPres]; rfl
  have hxy_ker : ⁅x, y⁆ ∈ kleinFourPres.ker := by
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_commute]
    exact Commute.all _ _
  have hid : ⁅x, y⁆ ^ 2 = ⁅x, ⁅x, y⁆⁆⁻¹ * ⁅y, x ^ 2⁆⁻¹ := by
    simp [sq, commutatorElement_def, mul_assoc]
  exact hid ▸ Subgroup.mul_mem _
    (Subgroup.inv_mem _ (Subgroup.commutator_mem_commutator (Subgroup.mem_top x) hxy_ker))
    (Subgroup.inv_mem _ (Subgroup.commutator_mem_commutator (Subgroup.mem_top y) hx2))

/-- **Klein-Four Hopf Quotient Calculation**: Hopf quotient of `kleinFourPres` `≃+ ZMod 2`. -/
def kleinFourHopfAddEquiv : Additive (↥(kleinFourPres.ker ⊓ commutator (FreeGroup (Fin 2))) ⧸
      ⁅(⊤ : Subgroup (FreeGroup (Fin 2))), kleinFourPres.ker⁆.subgroupOf
        (kleinFourPres.ker ⊓ commutator (FreeGroup (Fin 2)))) ≃+ ZMod 2 := by
  let K := kleinFourPres.ker ⊓ commutator (FreeGroup (Fin 2))
  let S := ⁅(⊤ : Subgroup (FreeGroup (Fin 2))), kleinFourPres.ker⁆.subgroupOf K
  have hcomm_le : commutator (FreeGroup (Fin 2)) ≤ kleinFourPres.ker := by
    rw [commutator_def, Subgroup.commutator_le]; intro u _ v _
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_commute]
    exact Commute.all _ _
  let c₀ : K := ⟨basicCommTwo.1, hcomm_le basicCommTwo.2, basicCommTwo.2⟩
  let fwd : Additive (K ⧸ S) →+ ZMod 2 :=
    (heisCenterLift (R := ZMod 2) inf_le_left (fun _ ↦ freeTwoLift_zmod2_mem_ker)).toAdditive
  let g₀ : Additive (K ⧸ S) := Additive.ofMul (QuotientGroup.mk c₀)
  have hg₀2 : ((2 : ℕ) : ℤ) • g₀ = 0 := by
    rw [natCast_zsmul]; change Additive.ofMul ((QuotientGroup.mk c₀) ^ 2) = 0
    rw [ofMul_eq_zero, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf,
      Subgroup.coe_pow]
    exact basic_commutator_sq_mem_mutual_kleinFour
  have hfg₀ : fwd g₀ = 1 := by
    change Multiplicative.toAdd (Multiplicative.ofAdd
      (freeTwoLift (ZMod 2) ⁅FreeGroup.of (0 : Fin 2), FreeGroup.of (1 : Fin 2)⁆).c) = 1
    rw [toAdd_ofAdd, commutatorElement_def]
    simp only [map_mul, map_inv, freeTwoLift_of_zero, freeTwoLift_of_one,
      mul_c, mul_a, inv_a, inv_b, inv_c]; rfl
  exact AddEquiv.ofBijective fwd
    ⟨(AddMonoidHom.ker_eq_bot_iff fwd).1 <| eq_bot_iff.2 fun q hq ↦ by
      obtain ⟨x, rfl⟩ : ∃ x : K, Additive.ofMul (QuotientGroup.mk x) = q :=
        ⟨Quotient.out q.toMul, by simp [QuotientGroup.mk]⟩
      obtain ⟨n, hn⟩ := commutator_freeTwo_zpow_surjective ⟨x.1, x.2.2⟩
      have hqn : Additive.ofMul (QuotientGroup.mk x) = n • g₀ := by
        change Additive.ofMul (QuotientGroup.mk x) = Additive.ofMul ((QuotientGroup.mk c₀) ^ n)
        congr 1; rw [← QuotientGroup.mk_zpow, QuotientGroup.eq, Subgroup.mem_subgroupOf]
        rw [← QuotientGroup.mk_zpow, QuotientGroup.eq, Subgroup.mem_subgroupOf] at hn
        exact Subgroup.commutator_mono le_rfl hcomm_le hn
      rw [AddMonoidHom.mem_ker, hqn, map_zsmul, hfg₀, zsmul_one,
        ZMod.intCast_zmod_eq_zero_iff_dvd] at hq
      rcases hq with ⟨m, rfl⟩
      rw [hqn, mul_comm, mul_smul, hg₀2, smul_zero, AddSubgroup.mem_bot],
     fun z ↦ ⟨z.val • g₀, by rw [map_nsmul, hfg₀, nsmul_one, ZMod.natCast_zmod_val]⟩⟩

/-- **Second Integral Homology of the Klein Four-Group**: `H₂(KleinFour, ℤ) ≃+ ZMod 2`. -/
def H2KleinFourAddEquiv : groupHomology (Rep.trivial ℤ KleinFour ℤ) 2 ≃+ ZMod 2 :=
  (hopfFreeAddEquiv kleinFourPres kleinFourPres_surjective).trans kleinFourHopfAddEquiv

/-- `H₂(KleinFour, ℤ)` has cardinality `2`. -/
theorem natCard_H2_kleinFour : Nat.card (groupHomology (Rep.trivial ℤ KleinFour ℤ) 2) = 2 :=
  (Nat.card_congr H2KleinFourAddEquiv.toEquiv).trans (Nat.card_zmod 2)

/-- `H₂(KleinFour, ℤ)` is nontrivial, in contrast with `isZero_H2_cyclicTwo` (`H₂(C₂, ℤ) = 0`). -/
theorem nontrivial_H2_kleinFour : Nontrivial (groupHomology (Rep.trivial ℤ KleinFour ℤ) 2) :=
  H2KleinFourAddEquiv.toEquiv.nontrivial

/-- Second integral homology `H₂(C₂, ℤ)` of the cyclic group of order `2` vanishes. -/
theorem isZero_H2_cyclicTwo :
    IsZero (groupHomology (Rep.trivial ℤ (Multiplicative (ZMod 2)) ℤ) 2) :=
  ModuleCat.isZero_iff_subsingleton.2
    (Rep.FiniteCyclicGroup.subsingleton_groupHomology_trivial_int_of_even 2 (by decide))
end ConcreteCalculations
end groupHomology
