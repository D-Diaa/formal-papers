module

public import PaperLib.AlgebraicGeometry.ParahoricFlag.AffineCoxeter
public import PaperLib.AlgebraicGeometry.ParahoricFlag.ChevalleyGeneration
public import Mathlib.RingTheory.LaurentSeries
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Coroot
public import TauCeti.GroupTheory.TitsSystem.Coxeter

import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.LinearAlgebra.FreeModule.Int
import Mathlib.RingTheory.PowerSeries.Order
import TauCeti.Algebra.AlgebraicGroup.Chevalley.RankOne
import TauCeti.Algebra.Group.Subgroup.Pointwise
import TauCeti.GroupTheory.TitsSystem.Bruhat.Length

/-!
# Kottwitz Kernel and Fundamental Group Quotient for Chevalley Loop Groups

For any valid Dynkin type `t`, Chevalley datum `D : t.ChevalleyDatum ht`, and field `k` satisfying
`¬ ringChar k ∣ Nat.card ((Fin t.rank → ℤ) ⧸ D.weightLattice)`, this module establishes:

1. **Laurent series loop group setup** (`ringChar_laurentSeries`, `arcToLoopPoints`,
   `laurentXUnit`, `laurentUnitsOrderHom`, `torusPoints_injective`, `prRootSubgpPts_injective`).
2. **Simply connected root closure and torus intersection** (`rootClosurePoints`,
   `corootTorusPoints`, `corootTitsSystem`, `mem_intersection_of_normalizes_subgroupB`,
   `torusPoints_inf_rootClosurePoints`):
   over any field `F`, `(D.torusPoints F).range ⊓ rootClosurePoints D F = corootTorusPoints D F`.
3. **Kottwitz kernel and fundamental group quotient** (`arcTorusPoints`, `kottwitzKernel`,
   `kottwitzKernel_normal`, `torusPoints_inf_kottwitzKernel`, `kottwitzQuotientMulEquiv`,
   `arcIwahori_map_le_kottwitzKernel`):
   `kottwitzKernel D k ◁ D.points (LaurentSeries k)` with quotient isomorphic to
   `Multiplicative ((Fin t.rank → ℤ) ⧸ D.weightLattice)`.
-/

public section

open Multiplicative
open TauCeti TauCeti.DynkinType
open scoped Pointwise

namespace AlgebraicGeometry.Parahoric

universe v

/-! ### 1. Laurent Series Characteristic, Arc-to-Loop Embedding, and Order Homomorphism -/

section LaurentSeriesSetup

/-- The characteristic of `LaurentSeries k` equals the characteristic of the field `k`. -/
@[simp]
theorem ringChar_laurentSeries (k : Type v) [Field k] :
    ringChar (LaurentSeries k) = ringChar k := by
  let f : k →+* LaurentSeries k := (HahnSeries.ofPowerSeries ℤ k).comp PowerSeries.C
  let _ : CharP k (ringChar k) := ringChar.charP k
  have hcp : CharP (LaurentSeries k) (ringChar k) :=
    (RingHom.charP_iff f f.injective (ringChar k)).mp inferInstance
  exact ringChar.eq (LaurentSeries k) (ringChar k)

/-- Over `LaurentSeries k` with `¬ ringChar k ∣ |P / Λ(D)|`, every point of `D.points` is
elementary. -/
theorem points_laurentSeries_eq_elementaryPoints {t : DynkinType} {ht : t.Valid}
    (D : t.ChevalleyDatum ht) (k : Type v) [Field k]
    (htame : ¬ ringChar k ∣ Nat.card ((Fin t.rank → ℤ) ⧸ D.weightLattice)) :
    elementaryPoints D (LaurentSeries k) = ⊤ := by
  refine points_eq_elementaryPoints D (LaurentSeries k) ?_
  rwa [ringChar_laurentSeries]

/-- Canonical embedding `D.points (PowerSeries k) →* D.points (LaurentSeries k)` induced by
`HahnSeries.ofPowerSeries ℤ k`. -/
noncomputable def arcToLoopPoints {t : DynkinType} {ht : t.Valid} (D : t.ChevalleyDatum ht)
    (k : Type v) [CommRing k] :
    D.points (PowerSeries k) →* D.points (LaurentSeries k) :=
  (D.pointsPresentation (PowerSeries k)).map (D.pointsPresentation (LaurentSeries k))
    (HahnSeries.ofPowerSeries ℤ k)

theorem arcToLoopPoints_def {t : DynkinType} {ht : t.Valid} (D : t.ChevalleyDatum ht)
    (k : Type v) [CommRing k] :
    arcToLoopPoints D k = (D.pointsPresentation (PowerSeries k)).map
      (D.pointsPresentation (LaurentSeries k)) (HahnSeries.ofPowerSeries ℤ k) := (rfl)

theorem arcToLoopPoints_injective {t : DynkinType} {ht : t.Valid} (D : t.ChevalleyDatum ht)
    (k : Type v) [CommRing k] :
    Function.Injective (arcToLoopPoints D k) := by
  intro x y hxy
  apply (D.points (PowerSeries k)).subtype_injective
  apply Matrix.GeneralLinearGroup.map_injective (f := HahnSeries.ofPowerSeries ℤ k)
    HahnSeries.ofPowerSeries_injective
  simp only [Subgroup.coe_subtype]
  rw [← GeneralLinear.IntegralPointsPresentation.coe_map (D.pointsPresentation (PowerSeries k))
      (D.pointsPresentation (LaurentSeries k)) (HahnSeries.ofPowerSeries ℤ k) x,
    ← GeneralLinear.IntegralPointsPresentation.coe_map (D.pointsPresentation (PowerSeries k))
      (D.pointsPresentation (LaurentSeries k)) (HahnSeries.ofPowerSeries ℤ k) y]
  exact congrArg Subtype.val hxy

@[simp]
theorem arcToLoopPoints_torusPoints {t : DynkinType} {ht : t.Valid} (D : t.ChevalleyDatum ht)
    (k : Type v) [CommRing k] (s : Fin t.rank → (PowerSeries k)ˣ) :
    arcToLoopPoints D k (D.torusPoints (PowerSeries k) s) =
      D.torusPoints (LaurentSeries k)
        (fun i => Units.map (HahnSeries.ofPowerSeries ℤ k).toMonoidHom (s i)) :=
  D.map_torusPoints (HahnSeries.ofPowerSeries ℤ k) s

@[simp]
theorem arcToLoopPoints_rootSubgroupPoints {t : DynkinType} {ht : t.Valid}
    (D : t.ChevalleyDatum ht) (k : Type v) [CommRing k] (γ : Fin t.numRoots)
    (u : Multiplicative (PowerSeries k)) :
    arcToLoopPoints D k (D.rootSubgroupPoints γ (PowerSeries k) u) =
      D.rootSubgroupPoints γ (LaurentSeries k)
        (ofAdd (HahnSeries.ofPowerSeries ℤ k (toAdd u))) :=
  D.map_rootSubgroupPoints (HahnSeries.ofPowerSeries ℤ k) γ u

/-- The uniformizer `X = HahnSeries.single 1 1` as a unit of `LaurentSeries k`. -/
noncomputable def laurentXUnit (k : Type v) [Field k] : (LaurentSeries k)ˣ :=
  Units.mk0 (HahnSeries.single (1 : ℤ) (1 : k)) (by
    intro h
    have := congrArg (fun f : LaurentSeries k => f.coeff 1) h
    simp at this)

@[simp]
theorem coe_laurentXUnit (k : Type v) [Field k] :
    (laurentXUnit k : LaurentSeries k) = HahnSeries.single 1 1 :=
  (rfl)

theorem order_laurentXUnit (k : Type v) [Field k] :
    (laurentXUnit k : LaurentSeries k).order = 1 := by
  rw [coe_laurentXUnit, HahnSeries.order_single one_ne_zero]

/-- The order homomorphism `(LaurentSeries k)ˣ →* Multiplicative ℤ`. -/
noncomputable def laurentUnitsOrderHom (k : Type v) [Field k] :
    (LaurentSeries k)ˣ →* Multiplicative ℤ where
  toFun u := ofAdd (u : LaurentSeries k).order
  map_one' := by simp [HahnSeries.order_one]
  map_mul' u v := by
    change ofAdd ((u : LaurentSeries k) * (v : LaurentSeries k)).order =
      ofAdd (u : LaurentSeries k).order * ofAdd (v : LaurentSeries k).order
    rw [HahnSeries.order_mul u.ne_zero v.ne_zero, ofAdd_add]

@[simp]
theorem laurentUnitsOrderHom_apply (k : Type v) [Field k] (u : (LaurentSeries k)ˣ) :
    laurentUnitsOrderHom k u = ofAdd (u : LaurentSeries k).order :=
  (rfl)

theorem laurentUnitsOrderHom_surjective (k : Type v) [Field k] :
    Function.Surjective (laurentUnitsOrderHom k) := by
  intro m
  refine ⟨(laurentXUnit k) ^ (toAdd m), ?_⟩
  rw [map_zpow, laurentUnitsOrderHom_apply, order_laurentXUnit, ← ofAdd_zsmul, zsmul_eq_mul,
    Int.cast_id, mul_one, ofAdd_toAdd]

theorem ker_laurentUnitsOrderHom (k : Type v) [Field k] :
    (laurentUnitsOrderHom k).ker =
      (Units.map (HahnSeries.ofPowerSeries ℤ k).toMonoidHom).range := by
  ext u
  simp only [MonoidHom.mem_ker, laurentUnitsOrderHom_apply, MonoidHom.mem_range]
  constructor
  · intro hu
    have hord : (u : LaurentSeries k).order = 0 := by
      simpa using congrArg toAdd hu
    have hu_eq : (HahnSeries.ofPowerSeries ℤ k) (u : LaurentSeries k).powerSeriesPart = u := by
      have h := LaurentSeries.single_order_mul_powerSeriesPart (u : LaurentSeries k)
      rw [hord, ← HahnSeries.C_apply, HahnSeries.C_one, one_mul] at h
      exact h
    have hisu : IsUnit (u : LaurentSeries k).powerSeriesPart := by
      rw [PowerSeries.isUnit_iff_constantCoeff]
      refine isUnit_iff_ne_zero.mpr ?_
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, LaurentSeries.powerSeriesPart_coeff,
        Nat.cast_zero, add_zero]
      exact HahnSeries.coeff_order_eq_zero.not.mpr u.ne_zero
    obtain ⟨v, hv⟩ := hisu
    refine ⟨v, Units.ext ?_⟩
    simpa [hv] using hu_eq
  · rintro ⟨v, rfl⟩
    have hcoeff0 : ((HahnSeries.ofPowerSeries ℤ k (v : PowerSeries k)) : LaurentSeries k).coeff 0
        ≠ 0 := by
      change (HahnSeries.ofPowerSeries ℤ k (v : PowerSeries k)).coeff (0 : ℕ) ≠ 0
      rw [LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_zero_eq_constantCoeff_apply]
      exact (PowerSeries.isUnit_iff_constantCoeff.mp v.isUnit).ne_zero
    have hle : (HahnSeries.ofPowerSeries ℤ k (v : PowerSeries k)).order ≤ 0 :=
      HahnSeries.order_le_of_coeff_ne_zero hcoeff0
    have hge : 0 ≤ (HahnSeries.ofPowerSeries ℤ k (v : PowerSeries k)).order := by
      by_contra hlt
      push Not at hlt
      have hne := HahnSeries.coeff_order_eq_zero.not.mpr
        (Units.map (HahnSeries.ofPowerSeries ℤ k).toMonoidHom v).ne_zero
      have h0 : (HahnSeries.ofPowerSeries ℤ k (v : PowerSeries k)).coeff
          (HahnSeries.ofPowerSeries ℤ k (v : PowerSeries k)).order = 0 := by
        rw [PowerSeries.coeff_coe, ite_eq_left hlt]
      exact hne h0
    have hord : (HahnSeries.ofPowerSeries ℤ k (v : PowerSeries k)).order = 0 := le_antisymm hle hge
    change ofAdd (HahnSeries.ofPowerSeries ℤ k (v : PowerSeries k)).order = 1
    rw [hord, ofAdd_zero]

/-- `D.torusPoints A` is injective over every commutative ring `A`. -/
theorem torusPoints_injective {t : DynkinType} {ht : t.Valid} (D : t.ChevalleyDatum ht)
    (A : Type v) [CommRing A] :
    Function.Injective (D.torusPoints A) := by
  intro s₁ s₂ h
  have hdiag : ∀ j : Fin D.dim, torusCharacter s₁ (D.coordinateWeight j) =
      torusCharacter s₂ (D.coordinateWeight j) := fun j => by
    have hj := congrFun (congrFun
      (congrArg (fun x : D.points A => ((x.1 : Matrix.GeneralLinearGroup (Fin D.dim) A) :
        Matrix (Fin D.dim) (Fin D.dim) A)) h) j) j
    apply Units.ext
    simpa [D.coe_torusPoints] using hj
  have hchar : ∀ w ∈ Submodule.span ℤ (Set.range D.coordinateWeight),
      torusCharacter s₁ w = torusCharacter s₂ w := fun w hw => by
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      exact hdiag j
    | zero => simp
    | add x y _ _ hx hy => rw [torusCharacter_add, torusCharacter_add, hx, hy]
    | smul a x _ hx =>
      have hnsmul : ∀ n : ℕ, torusCharacter s₁ (n • x) = torusCharacter s₂ (n • x) := fun n => by
        rw [torusCharacter_nsmul, torusCharacter_nsmul, hx]
      rcases a with n | n
      · exact hnsmul n
      · rw [Int.negSucc_eq, neg_zsmul, ← Nat.cast_succ, natCast_zsmul, torusCharacter_neg,
          torusCharacter_neg, hnsmul (n + 1)]
  funext i
  have hmem : Pi.single (M := fun _ => ℤ) i (1 : ℤ) ∈
      Submodule.span ℤ (Set.range D.coordinateWeight) := by
    rw [D.span_range_coordinateWeight_eq_top]; trivial
  simpa using hchar _ hmem

/-- Over a commutative ring `A` where `|P / Λ(D)|` is a unit, every root subgroup homomorphism
`D.rootSubgroupPoints γ A` is injective. -/
theorem prRootSubgpPts_injective {t : DynkinType} {ht : t.Valid} (D : t.ChevalleyDatum ht)
    {A : Type v} [CommRing A]
    (hunit : IsUnit ((Nat.card ((Fin t.rank → ℤ) ⧸ D.weightLattice) : ℕ) : A))
    (γ : Fin t.numRoots) :
    Function.Injective (D.rootSubgroupPoints γ A) := by
  intro a b hab
  let u₁ : Fin t.numRoots → A := Function.update (0 : Fin t.numRoots → A) γ (toAdd a)
  let u₂ : Fin t.numRoots → A := Function.update (0 : Fin t.numRoots → A) γ (toAdd b)
  have hprod_single : ∀ (l : List (Fin t.numRoots)) (x : A),
      l.Nodup →
      (l.map fun δ => D.rootSubgroupPoints δ A
          (ofAdd (Function.update (0 : Fin t.numRoots → A) γ x δ))).prod =
        if γ ∈ l then D.rootSubgroupPoints γ A (ofAdd x) else 1 := by
    intro l x hnd
    induction l with
    | nil => simp
    | cons d rest ih =>
      rw [List.nodup_cons] at hnd
      rw [List.map_cons, List.prod_cons, ih hnd.2]
      by_cases hd : d = γ
      · subst hd
        rw [ite_eq_right hnd.1, ite_eq_left (by simp), Function.update_self, mul_one]
      · rw [Function.update_of_ne hd, Pi.zero_apply, ofAdd_zero, map_one, one_mul]
        simp [Ne.symm hd]
  have hbc_eq : bigCellParam D A u₁ 1 = bigCellParam D A u₂ 1 := by
    simp only [bigCellParam_def, map_one, mul_one, u₁, u₂]
    rw [hprod_single _ _ (negRootOrderedList_nodup t ht),
      hprod_single _ _ (negRootOrderedList_nodup t ht),
      hprod_single _ _ (posRootOrderedList_nodup t ht),
      hprod_single _ _ (posRootOrderedList_nodup t ht)]
    by_cases hpos : (t.rationalBase ht).IsPos γ
    · have h1 : γ ∉ negRootOrderedList t ht := by
        rw [mem_negRootOrderedList, mem_negRoots]; exact not_not.mpr hpos
      have h2 : γ ∈ posRootOrderedList t ht := by
        rw [mem_posRootOrderedList, mem_posRoots]; exact hpos
      simp [h1, h2, hab]
    · have h1 : γ ∈ negRootOrderedList t ht := by
        rw [mem_negRootOrderedList, mem_negRoots]; exact hpos
      have h2 : γ ∉ posRootOrderedList t ht := by
        rw [mem_posRootOrderedList, mem_posRoots]; exact hpos
      simp [h1, h2, hab]
  have hu := (bigCellParam_inj D hunit hbc_eq).1
  have hval := congrFun hu γ
  simp only [u₁, u₂, Function.update_self] at hval
  exact toAdd.injective hval

end LaurentSeriesSetup

/-! ### 2. Simply Connected Root Closure `E_sc` and `T_D(F) ∩ E_sc = T_sc(F)` -/

section RootClosureTits

variable {t : DynkinType} {ht : t.Valid} (D : t.ChevalleyDatum ht)

/-- The subgroup `E_sc(A)` of `D.points A` generated by all root subgroups `U_γ(A)`. -/
noncomputable def rootClosurePoints (A : Type v) [CommRing A] : Subgroup (D.points A) :=
  Subgroup.closure (⋃ γ : Fin t.numRoots, Set.range (D.rootSubgroupPoints γ A))

theorem rootClosurePoints_def (A : Type v) [CommRing A] :
    rootClosurePoints D A =
      Subgroup.closure (⋃ γ : Fin t.numRoots, Set.range (D.rootSubgroupPoints γ A)) := (rfl)

/-- The coroot torus `T_sc(A)` of `D.points A` generated by all simple coroot images
`D.simpleCorootPoints i A`. -/
noncomputable def corootTorusPoints (A : Type v) [CommRing A] : Subgroup (D.points A) :=
  ⨆ i : Fin t.rank, (D.simpleCorootPoints i A).range

theorem rootSubgroupPoints_mem_rootClosurePoints (A : Type v) [CommRing A]
    (γ : Fin t.numRoots) (u : Multiplicative A) :
    D.rootSubgroupPoints γ A u ∈ rootClosurePoints D A :=
  Subgroup.subset_closure (Set.mem_iUnion.mpr ⟨γ, u, rfl⟩)

theorem positivePoints_le_rootClosurePoints (A : Type v) [CommRing A] :
    D.positivePoints A ≤ rootClosurePoints D A :=
  D.positivePoints_le_iff.mpr fun γ _ u => rootSubgroupPoints_mem_rootClosurePoints D A γ u

theorem weylElement_mem_rootClosurePoints (A : Type v) [CommRing A] (γ : Fin t.numRoots) (s : Aˣ) :
    D.weylElement γ A s ∈ rootClosurePoints D A := by
  rw [D.weylElement_def]
  exact mul_mem (mul_mem (rootSubgroupPoints_mem_rootClosurePoints D A _ _)
    (rootSubgroupPoints_mem_rootClosurePoints D A _ _))
    (rootSubgroupPoints_mem_rootClosurePoints D A _ _)

theorem simpleCorootPoints_mem_rootClosurePoints (A : Type v) [CommRing A]
    (i : Fin t.rank) (s : Aˣ) :
    D.simpleCorootPoints i A s ∈ rootClosurePoints D A := by
  have hword : D.simpleCorootPoints i A s =
      D.weylElement (t.simpleIndex ht i) A s * (D.weylElement (t.simpleIndex ht i) A 1)⁻¹ := by
    apply Subtype.ext
    have h := D.coe_simpleCorootPoints_eq_root_word i A s
    simpa only [D.weylElement_def, Subgroup.coe_mul, Subgroup.coe_inv,
      D.coe_rootSubgroupPoints_simpleIndex, D.coe_rootSubgroupPoints_reflectionPerm_simpleIndex,
      inv_one, Units.val_one] using h
  rw [hword]
  exact mul_mem (weylElement_mem_rootClosurePoints D A _ _)
    (inv_mem (weylElement_mem_rootClosurePoints D A _ _))

theorem corootTorusPoints_le_rootClosurePoints (A : Type v) [CommRing A] :
    corootTorusPoints D A ≤ rootClosurePoints D A := by
  refine iSup_le fun i => ?_
  rintro _ ⟨s, rfl⟩
  exact simpleCorootPoints_mem_rootClosurePoints D A i s

theorem corootTorusPoints_le_range_torusPoints (A : Type v) [CommRing A] :
    corootTorusPoints D A ≤ (D.torusPoints A).range := by
  refine iSup_le fun i => ?_
  rintro _ ⟨s, rfl⟩
  exact ⟨D.simpleCorootParameter i A s, (D.simpleCorootPoints_eq_torusPoints i A s).symm⟩

theorem mem_corootTorusPoints_iff_exists_prod (A : Type v) [CommRing A] (x : D.points A) :
    x ∈ corootTorusPoints D A ↔
      ∃ u : Fin t.rank → Aˣ,
        x = D.torusPoints A (∏ i : Fin t.rank, D.simpleCorootParameter i A (u i)) := by
  constructor
  · intro hx
    let S : Subgroup (D.points A) :=
      { carrier := {y | ∃ u : Fin t.rank → Aˣ,
          y = D.torusPoints A (∏ i : Fin t.rank, D.simpleCorootParameter i A (u i))}
        one_mem' := ⟨1, by simp⟩
        mul_mem' := by
          rintro _ _ ⟨u₁, rfl⟩ ⟨u₂, rfl⟩
          refine ⟨u₁ * u₂, ?_⟩
          rw [← map_mul, ← Finset.prod_mul_distrib]
          congr 1
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [Pi.mul_apply, map_mul]
        inv_mem' := by
          rintro _ ⟨u, rfl⟩
          refine ⟨u⁻¹, ?_⟩
          rw [← map_inv, ← Finset.prod_inv_distrib]
          congr 1
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [Pi.inv_apply, map_inv] }
    have hle : corootTorusPoints D A ≤ S := by
      refine iSup_le fun i => ?_
      rintro _ ⟨s, rfl⟩
      refine ⟨Pi.mulSingle i s, ?_⟩
      rw [D.simpleCorootPoints_eq_torusPoints]
      congr 1
      rw [Finset.prod_eq_single i]
      · simp
      · intro j _ hji
        simp [Pi.mulSingle_eq_of_ne hji]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    exact hle hx
  · rintro ⟨u, rfl⟩
    suffices ∀ s : Finset (Fin t.rank),
        D.torusPoints A (∏ i ∈ s, D.simpleCorootParameter i A (u i)) ∈ corootTorusPoints D A from
      this Finset.univ
    intro s
    induction s using Finset.cons_induction with
    | empty => simp [one_mem]
    | cons i s hi ih =>
      rw [Finset.prod_cons, map_mul, ← D.simpleCorootPoints_eq_torusPoints]
      exact mul_mem (Subgroup.mem_iSup_of_mem i ⟨u i, rfl⟩) ih

theorem torusPoints_conj_mem_rootClosurePoints (A : Type v) [CommRing A]
    (s : Fin t.rank → Aˣ) {g : D.points A} (hg : g ∈ rootClosurePoints D A) :
    D.torusPoints A s * g * (D.torusPoints A s)⁻¹ ∈ rootClosurePoints D A := by
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨γ, u, rfl⟩ := Set.mem_iUnion.mp hx
    rw [← ofAdd_toAdd u, D.torusPoints_conj_rootSubgroupPoints]
    exact rootSubgroupPoints_mem_rootClosurePoints D A γ _
  | one => simp [one_mem]
  | mul x y _ _ hx hy =>
    have heq : D.torusPoints A s * (x * y) * (D.torusPoints A s)⁻¹ =
        (D.torusPoints A s * x * (D.torusPoints A s)⁻¹) *
        (D.torusPoints A s * y * (D.torusPoints A s)⁻¹) := by group
    rw [heq]; exact mul_mem hx hy
  | inv x _ hx =>
    have heq : D.torusPoints A s * x⁻¹ * (D.torusPoints A s)⁻¹ =
        (D.torusPoints A s * x * (D.torusPoints A s)⁻¹)⁻¹ := by group
    rw [heq]; exact inv_mem hx

theorem weylElement_conj_mem_corootTorusPoints (A : Type v) [CommRing A]
    (i : Fin t.rank) {g : D.points A} (hg : g ∈ corootTorusPoints D A) :
    D.weylElement (t.simpleIndex ht i) A 1 * g * (D.weylElement (t.simpleIndex ht i) A 1)⁻¹ ∈
      corootTorusPoints D A := by
  have hle : corootTorusPoints D A ≤
      (corootTorusPoints D A).comap
        (MulAut.conj (D.weylElement (t.simpleIndex ht i) A 1)).toMonoidHom := by
    refine iSup_le fun j => ?_
    rintro _ ⟨s, rfl⟩
    change D.weylElement (t.simpleIndex ht i) A 1 * D.simpleCorootPoints j A s *
        (D.weylElement (t.simpleIndex ht i) A 1)⁻¹ ∈ corootTorusPoints D A
    rw [D.simpleCorootPoints_eq_torusPoints, D.weylElement_conj_torusPoints,
      D.simpleReflectionTorusParameter_def, map_div, ← D.simpleCorootPoints_eq_torusPoints,
      ← D.simpleCorootPoints_eq_torusPoints]
    exact div_mem (Subgroup.mem_iSup_of_mem j ⟨s, rfl⟩) (Subgroup.mem_iSup_of_mem i ⟨_, rfl⟩)
  exact hle hg

theorem rootClosurePoints_sup_torusPoints_eq_elementaryPoints (A : Type v) [CommRing A] :
    rootClosurePoints D A ⊔ (D.torusPoints A).range = elementaryPoints D A := by
  refine le_antisymm ?_ ?_
  · refine sup_le ?_ ?_
    · rw [rootClosurePoints, Subgroup.closure_le]
      rintro _ hx
      obtain ⟨γ, u, rfl⟩ := Set.mem_iUnion.mp hx
      exact rootSubgroupPoints_mem_elementaryPoints D A γ u
    · rintro _ ⟨s, rfl⟩
      exact torusPoints_mem_elementaryPoints D A s
  · rw [elementaryPoints_def]
    refine sup_le ?_ ?_
    · rw [D.borelSubgroup_def]
      exact sup_le ((positivePoints_le_rootClosurePoints D A).trans le_sup_left) le_sup_right
    · rw [D.weylSubgroup_def, Subgroup.closure_le]
      rintro _ (⟨s, rfl⟩ | ⟨i, rfl⟩)
      · exact Subgroup.mem_sup_right ⟨s, rfl⟩
      · exact Subgroup.mem_sup_left (weylElement_mem_rootClosurePoints D A _ _)

private noncomputable def corootBorelAmb (F : Type v) [Field F] : Subgroup (D.points F) :=
  D.positivePoints F ⊔ corootTorusPoints D F

private noncomputable def corootWeylAmb (F : Type v) [Field F] : Subgroup (D.points F) :=
  Subgroup.closure (Set.range fun i : Fin t.rank => D.weylElement (t.simpleIndex ht i) F 1) ⊔
    corootTorusPoints D F

private lemma corootBorelAmb_le_rootClosure (F : Type v) [Field F] :
    corootBorelAmb D F ≤ rootClosurePoints D F :=
  sup_le (positivePoints_le_rootClosurePoints D F) (corootTorusPoints_le_rootClosurePoints D F)

private lemma corootWeylAmb_le_rootClosure (F : Type v) [Field F] :
    corootWeylAmb D F ≤ rootClosurePoints D F :=
  sup_le ((Subgroup.closure_le _).mpr (by
    rintro _ ⟨i, rfl⟩; exact weylElement_mem_rootClosurePoints D F _ _))
    (corootTorusPoints_le_rootClosurePoints D F)

private lemma corootBorelAmb_le_borel (F : Type v) [Field F] :
    corootBorelAmb D F ≤ D.borelSubgroup F := by
  rw [corootBorelAmb, D.borelSubgroup_def]
  exact sup_le_sup_left (corootTorusPoints_le_range_torusPoints D F) _

private lemma corootWeylAmb_le_weyl (F : Type v) [Field F] :
    corootWeylAmb D F ≤ D.weylSubgroup F := by
  refine sup_le ((Subgroup.closure_le _).mpr ?_)
    ((corootTorusPoints_le_range_torusPoints D F).trans ?_)
  · rintro _ ⟨i, rfl⟩; exact D.weylElement_mem_weylSubgroup F i
  · rintro _ ⟨s, rfl⟩; exact D.torusPoints_mem_weylSubgroup F s

private lemma exists_pos_mul_corootTorus_of_mem_corootBorelAmb (F : Type v) [Field F]
    {g : D.points F} (hg : g ∈ corootBorelAmb D F) :
    ∃ u ∈ D.positivePoints F, ∃ h ∈ corootTorusPoints D F, g = u * h := by
  have hnorm : corootTorusPoints D F ≤ Subgroup.normalizer (D.positivePoints F : Set _) :=
    (corootTorusPoints_le_range_torusPoints D F).trans
      (D.range_torusPoints_le_normalizer_positivePoints F)
  obtain ⟨u, hu, h, hh, hEq⟩ := (Subgroup.mem_sup_of_right_le_normalizer_left hnorm).mp hg
  exact ⟨u, hu, h, hh, hEq.symm⟩

private lemma corootBorelAmb_inf_range_torusPoints (F : Type v) [Field F] :
    corootBorelAmb D F ⊓ (D.torusPoints F).range = corootTorusPoints D F := by
  refine le_antisymm ?_ (le_inf le_sup_right (corootTorusPoints_le_range_torusPoints D F))
  rintro g ⟨hgB, ⟨s, rfl⟩⟩
  obtain ⟨u, hu, h, hh, heq⟩ := exists_pos_mul_corootTorus_of_mem_corootBorelAmb D F hgB
  obtain ⟨s', hs'⟩ := corootTorusPoints_le_range_torusPoints D F hh
  have hu_tor : u = D.torusPoints F (s * s'⁻¹) := by
    rw [map_mul, map_inv, hs', heq]; group
  have hu_one : u = 1 := by
    have htri := blockUnitriangular_of_mem_positivePoints D F hu
    have hdiag : (u.1 : Matrix (Fin D.dim) (Fin D.dim) F) =
        ((D.torusPoints F (s * s'⁻¹)).1 : Matrix (Fin D.dim) (Fin D.dim) F) :=
      congrArg (fun x : D.points F => (x.1 : Matrix (Fin D.dim) (Fin D.dim) F)) hu_tor
    apply (D.points F).subtype_injective
    apply Units.ext
    ext r c
    change (u.1 : Matrix (Fin D.dim) (Fin D.dim) F) r c =
      (1 : Matrix (Fin D.dim) (Fin D.dim) F) r c
    by_cases hrc : r = c
    · subst hrc
      simpa using htri.apply_of_eq (i := r) (j := r) rfl
    · rw [hdiag, D.coe_torusPoints]
      simp [diagGL_apply, hrc]
  rw [heq, hu_one, one_mul]
  exact hh

private lemma corootBorelAmb_inf_corootWeylAmb (F : Type v) [Field F] :
    corootBorelAmb D F ⊓ corootWeylAmb D F = corootTorusPoints D F := by
  refine le_antisymm ?_ (le_inf le_sup_right le_sup_right)
  intro g ⟨hgB, hgN⟩
  have hgT : g ∈ (D.torusPoints F).range := by
    rw [← borelSubgroup_inf_weylSubgroup_eq_range_torusPoints D F]
    exact ⟨corootBorelAmb_le_borel D F hgB, corootWeylAmb_le_weyl D F hgN⟩
  exact (corootBorelAmb_inf_range_torusPoints D F).le ⟨hgB, hgT⟩

private lemma corootWeylAmb_le_normalizer_corootTorus (F : Type v) [Field F] :
    corootWeylAmb D F ≤ Subgroup.normalizer (corootTorusPoints D F : Set _) := by
  refine sup_le ((Subgroup.closure_le _).mpr ?_) Subgroup.le_normalizer
  rintro _ ⟨i, rfl⟩
  change D.weylElement (t.simpleIndex ht i) F 1 ∈
    Subgroup.normalizer (corootTorusPoints D F : Set _)
  rw [Subgroup.mem_normalizer_iff]
  intro h
  constructor
  · intro hh; exact weylElement_conj_mem_corootTorusPoints D F i hh
  · intro hh
    have hsq : D.weylElement (t.simpleIndex ht i) F 1 *
        D.weylElement (t.simpleIndex ht i) F 1 = D.simpleCorootPoints i F (-1) :=
      D.weylElement_mul_self i F
    have hconj := weylElement_conj_mem_corootTorusPoints D F i hh
    have heq : h = (D.simpleCorootPoints i F (-1))⁻¹ *
        (D.weylElement (t.simpleIndex ht i) F 1 *
          (D.weylElement (t.simpleIndex ht i) F 1 * h *
            (D.weylElement (t.simpleIndex ht i) F 1)⁻¹) *
          (D.weylElement (t.simpleIndex ht i) F 1)⁻¹) *
        D.simpleCorootPoints i F (-1) := by
      rw [← hsq]; group
    rw [heq]
    exact mul_mem (mul_mem (inv_mem (Subgroup.mem_iSup_of_mem i ⟨-1, rfl⟩)) hconj)
      (Subgroup.mem_iSup_of_mem i ⟨-1, rfl⟩)

private lemma exists_positiveExcludingSimple_mul_corootTorus_mul_simpleRoot (F : Type v) [Field F]
    (i : Fin t.rank) {b : D.points F} (hb : b ∈ corootBorelAmb D F) :
    ∃ u' ∈ positiveExcludingSimple D i F, ∃ h ∈ corootTorusPoints D F, ∃ a : F,
      b = u' * h * D.rootSubgroupPoints (t.simpleIndex ht i) F (ofAdd a) := by
  obtain ⟨u, hu, h, hh, rfl⟩ := exists_pos_mul_corootTorus_of_mem_corootBorelAmb D F hb
  obtain ⟨u', hu', a, rfl⟩ := exists_positiveExcludingSimple_mul_rootSubgroupPoints D i F hu
  obtain ⟨s, hs⟩ := corootTorusPoints_le_range_torusPoints D F hh
  refine ⟨u', hu', h, hh,
    (torusCharacter s⁻¹ (D.coordinateRoot (t.simpleIndex ht i)) : F) * a, ?_⟩
  have hconj := D.torusPoints_conj_rootSubgroupPoints (t.simpleIndex ht i) F s⁻¹ a
  rw [map_inv, hs, inv_inv] at hconj
  calc u' * D.rootSubgroupPoints (t.simpleIndex ht i) F (ofAdd a) * h
      = u' * h * (h⁻¹ * D.rootSubgroupPoints (t.simpleIndex ht i) F (ofAdd a) * h) := by group
    _ = _ := by rw [hconj]

private lemma simpleWeyl_mul_corootBorel_mul_weyl_single (F : Type v) [Field F]
    (i : Fin t.rank) (n : D.points F) (hn : n ∈ corootWeylAmb D F)
    (hpos : (t.simplyConnectedRootDatum ht).weylGroupToPerm
        (D.weylProjection F ⟨n, corootWeylAmb_le_weyl D F hn⟩)⁻¹
        (t.simpleIndex ht i) ∈ posRoots (t.rationalRootSystem ht) (t.rationalBase ht))
    (b : D.points F) (hb : b ∈ corootBorelAmb D F) :
    D.weylElement (t.simpleIndex ht i) F 1 * b * n ∈
      DoubleCoset.doubleCoset (D.weylElement (t.simpleIndex ht i) F 1 * n)
        (corootBorelAmb D F) (corootBorelAmb D F) := by
  obtain ⟨u', hu', h, hh, a, rfl⟩ :=
    exists_positiveExcludingSimple_mul_corootTorus_mul_simpleRoot D F i hb
  let ni := D.weylElement (t.simpleIndex ht i) F 1
  have h1 : ni * u' * ni⁻¹ ∈ corootBorelAmb D F :=
    Subgroup.mem_sup_left (positiveExcludingSimple_le_positivePoints D i F
      (weylElement_conj_mem_positiveExcludingSimple D i F hu'))
  have h2 : ni * h * ni⁻¹ ∈ corootBorelAmb D F :=
    Subgroup.mem_sup_right (weylElement_conj_mem_corootTorusPoints D F i hh)
  obtain ⟨c, hc⟩ := prWeylSubgp_conj_rootSubgpPts D F
    ⟨n, corootWeylAmb_le_weyl D F hn⟩⁻¹ (t.simpleIndex ht i)
  have h3 : n⁻¹ * D.rootSubgroupPoints (t.simpleIndex ht i) F (ofAdd a) * n ∈
      corootBorelAmb D F := by
    have hconj : n⁻¹ * D.rootSubgroupPoints (t.simpleIndex ht i) F (ofAdd a) * n =
        D.rootSubgroupPoints
          ((t.simplyConnectedRootDatum ht).weylGroupToPerm
            (D.weylProjection F ⟨n, corootWeylAmb_le_weyl D F hn⟩)⁻¹ (t.simpleIndex ht i)) F
          (ofAdd ((c : F) * a)) := by
      simpa [map_inv] using hc a
    rw [hconj]
    exact Subgroup.mem_sup_left (D.rootSubgroupPoints_mem_positivePoints F hpos _)
  rw [DoubleCoset.mem_doubleCoset]
  refine ⟨(ni * u' * ni⁻¹) * (ni * h * ni⁻¹), mul_mem h1 h2,
    n⁻¹ * D.rootSubgroupPoints (t.simpleIndex ht i) F (ofAdd a) * n, h3, ?_⟩
  dsimp only [ni]
  group

/-- The finite Tits system on the simply connected root closure `rootClosurePoints D F`. -/
noncomputable def corootTitsSystem (F : Type v) [Field F] :
    TauCeti.TitsSystem (rootClosurePoints D F) := by
  let E := rootClosurePoints D F
  let B : Subgroup E := (corootBorelAmb D F).subgroupOf E
  let N : Subgroup E := (corootWeylAmb D F).subgroupOf E
  have hBN_eq : B.subgroupOf N =
      ((corootTorusPoints D F).subgroupOf E).subgroupOf N := by
    ext ⟨⟨g, hgE⟩, hgN⟩
    change g ∈ corootBorelAmb D F ↔ g ∈ corootTorusPoints D F
    exact ⟨fun hgB => (corootBorelAmb_inf_corootWeylAmb D F).le ⟨hgB, hgN⟩,
      fun hgT => Subgroup.mem_sup_right hgT⟩
  have hnorm : (B.subgroupOf N).Normal := by
    rw [hBN_eq]
    constructor
    intro ⟨⟨g, hgE⟩, hgN⟩ hgT ⟨⟨n, hnE⟩, hnN⟩
    change n * g * n⁻¹ ∈ corootTorusPoints D F
    exact (Subgroup.mem_normalizer_iff.mp
      (corootWeylAmb_le_normalizer_corootTorus D F hnN) g).mp hgT
  let _ := hnorm
  let ni : Fin t.rank → N := fun i =>
    ⟨⟨D.weylElement (t.simpleIndex ht i) F 1, weylElement_mem_rootClosurePoints D F _ _⟩,
      Subgroup.mem_sup_left (Subgroup.subset_closure ⟨i, rfl⟩)⟩
  let S : Set (N ⧸ B.subgroupOf N) := Set.range fun i : Fin t.rank => QuotientGroup.mk (ni i)
  refine
    { subgroupB := B
      subgroupN := N
      closure_subgroupB_union_subgroupN := ?_
      intersection_normal := hnorm
      simple := S
      closure_simple := ?_
      exists_simpleRep_mul_self_mem := ?_
      mul_doubleCoset_subset := ?_
      exists_conj_not_mem := ?_ }
  · refine eq_top_iff.mpr ?_
    rintro ⟨g, hg⟩ _
    have hle : rootClosurePoints D F ≤ (Subgroup.closure ((B : Set E) ∪ N)).map E.subtype := by
      rw [rootClosurePoints, Subgroup.closure_le]
      rintro _ hx
      obtain ⟨γ, u, rfl⟩ := Set.mem_iUnion.mp hx
      have hmem_simp := D.rootSubgroupPoints_mem_closure γ F u
      have hsub : Subgroup.closure (⋃ i : Fin t.rank,
          Set.range (D.rootSubgroupPoints (t.simpleIndex ht i) F) ∪
            Set.range (D.rootSubgroupPoints ((t.simplyConnectedRootDatum ht).reflectionPerm
              (t.simpleIndex ht i) (t.simpleIndex ht i)) F)) ≤
          (Subgroup.closure ((B : Set E) ∪ N)).map E.subtype := by
        rw [Subgroup.closure_le]
        rintro _ hy
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy
        rcases hi with ⟨v, rfl⟩ | ⟨v, rfl⟩
        · refine ⟨⟨_, rootSubgroupPoints_mem_rootClosurePoints D F _ _⟩,
            Subgroup.subset_closure (Or.inl (Subgroup.mem_sup_left
              (D.rootSubgroupPoints_mem_positivePoints F
                ((mem_posRoots _ _ _).mpr ((t.rationalBase ht).isPos_of_mem_support
                  (t.simpleIndex_mem_support i))) v))), rfl⟩
        · let ε := t.chevalleyWeylSign ht (t.simpleIndex ht i) (t.simpleIndex ht i)
          have hconj := D.weylElement_conj_rootSubgroupPoints i (t.simpleIndex ht i) F
            (((ε : ℤ) : F) * toAdd v)
          have hεsq : (((ε : ℤ) : F) * (((ε : ℤ) : F) * toAdd v)) = toAdd v := by
            have : (ε : ℤ) * (ε : ℤ) = 1 := by
              rcases Int.units_eq_one_or ε with hε | hε <;> rw [hε] <;> norm_num
            calc (((ε : ℤ) : F) * (((ε : ℤ) : F) * toAdd v))
                = (((ε : ℤ) * (ε : ℤ) : ℤ) : F) * toAdd v := by push_cast; ring
              _ = toAdd v := by rw [this]; simp
          rw [hεsq, ofAdd_toAdd] at hconj
          have hni_mem : (ni i).1 ∈ Subgroup.closure ((B : Set E) ∪ N) :=
            Subgroup.subset_closure (Or.inr (ni i).2)
          have hpos_mem : (⟨D.rootSubgroupPoints (t.simpleIndex ht i) F
              (ofAdd (((ε : ℤ) : F) * toAdd v)),
              rootSubgroupPoints_mem_rootClosurePoints D F _ _⟩ : E) ∈
              Subgroup.closure ((B : Set E) ∪ N) :=
            Subgroup.subset_closure (Or.inl (Subgroup.mem_sup_left
              (D.rootSubgroupPoints_mem_positivePoints F
                ((mem_posRoots _ _ _).mpr ((t.rationalBase ht).isPos_of_mem_support
                  (t.simpleIndex_mem_support i))) _)))
          refine ⟨(ni i).1 * ⟨_, rootSubgroupPoints_mem_rootClosurePoints D F _ _⟩ * (ni i).1⁻¹,
            mul_mem (mul_mem hni_mem hpos_mem) (inv_mem hni_mem), ?_⟩
          exact hconj
      exact hsub hmem_simp
    obtain ⟨x, hx, hxeq⟩ := hle hg
    have : x = ⟨g, hg⟩ := Subtype.ext hxeq
    rwa [← this]
  · refine eq_top_iff.mpr ?_
    intro w _
    obtain ⟨⟨⟨g, hgE⟩, hgN⟩, rfl⟩ := QuotientGroup.mk_surjective w
    have hle : corootWeylAmb D F ≤
        ((Subgroup.closure S).comap (QuotientGroup.mk' (B.subgroupOf N))).map
          (E.subtype.comp N.subtype) := by
      refine sup_le ((Subgroup.closure_le _).mpr ?_) ?_
      · rintro _ ⟨i, rfl⟩
        exact ⟨ni i, Subgroup.subset_closure ⟨i, rfl⟩, rfl⟩
      · intro h hh
        refine ⟨⟨⟨h, corootTorusPoints_le_rootClosurePoints D F hh⟩,
            Subgroup.mem_sup_right hh⟩, ?_, rfl⟩
        change QuotientGroup.mk _ ∈ Subgroup.closure S
        have h1 : (QuotientGroup.mk
            (⟨⟨h, corootTorusPoints_le_rootClosurePoints D F hh⟩,
              Subgroup.mem_sup_right hh⟩ : N) :
            N ⧸ B.subgroupOf N) = 1 := by
          rw [QuotientGroup.eq_one_iff]
          exact Subgroup.mem_sup_right hh
        rw [h1]
        exact one_mem _
    obtain ⟨x, hx, hxeq⟩ := hle hgN
    have : x = ⟨⟨g, hgE⟩, hgN⟩ := Subtype.ext (Subtype.ext hxeq)
    rwa [← this]
  · rintro s ⟨i, rfl⟩
    refine ⟨ni i, rfl, ?_⟩
    change D.weylElement (t.simpleIndex ht i) F 1 * D.weylElement (t.simpleIndex ht i) F 1 ∈
      corootBorelAmb D F
    rw [D.weylElement_mul_self]
    exact Subgroup.mem_sup_right (Subgroup.mem_iSup_of_mem i ⟨-1, rfl⟩)
  · rintro s ⟨i, rfl⟩
    refine ⟨ni i, rfl, fun w => ?_⟩
    rintro g hg
    obtain ⟨g₁, hg₁, g₂, hg₂, rfl⟩ := Set.mem_mul.mp hg
    obtain ⟨b₁, hb₁, b₂, hb₂, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hg₁
    obtain ⟨b₃, hb₃, b₄, hb₄, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hg₂
    have hb₂₃ : ((b₂ * b₃ : E) : D.points F) ∈ corootBorelAmb D F := mul_mem hb₂ hb₃
    have hcore : (ni i : E) * (b₂ * b₃) * (w : E) ∈
        DoubleCoset.doubleCoset ((ni i * w : N) : E) B B ∪
          DoubleCoset.doubleCoset (w : E) B B := by
      let β := (t.simplyConnectedRootDatum ht).weylGroupToPerm
        (D.weylProjection F ⟨(w : E).1, corootWeylAmb_le_weyl D F w.2⟩)⁻¹
        (t.simpleIndex ht i)
      by_cases hpos : β ∈ posRoots (t.rationalRootSystem ht) (t.rationalBase ht)
      · left
        have hmem := simpleWeyl_mul_corootBorel_mul_weyl_single D F i (w : E).1 w.2 hpos
          ((b₂ * b₃ : E).1) hb₂₃
        obtain ⟨x, hx, y, hy, hxy⟩ := DoubleCoset.mem_doubleCoset.mp hmem
        refine DoubleCoset.mem_doubleCoset.mpr
          ⟨⟨x, corootBorelAmb_le_rootClosure D F hx⟩, hx,
           ⟨y, corootBorelAmb_le_rootClosure D F hy⟩, hy, Subtype.ext hxy⟩
      · obtain ⟨u', hu', h, hh, a, ha⟩ :=
          exists_positiveExcludingSimple_mul_corootTorus_mul_simpleRoot D F i hb₂₃
        by_cases ha0 : a = 0
        · left
          rw [ha0, ofAdd_zero, map_one, mul_one] at ha
          let niF := D.weylElement (t.simpleIndex ht i) F 1
          have h1 : niF * u' * niF⁻¹ ∈ corootBorelAmb D F :=
            Subgroup.mem_sup_left (positiveExcludingSimple_le_positivePoints D i F
              (weylElement_conj_mem_positiveExcludingSimple D i F hu'))
          have h2 : niF * h * niF⁻¹ ∈ corootBorelAmb D F :=
            Subgroup.mem_sup_right (weylElement_conj_mem_corootTorusPoints D F i hh)
          refine DoubleCoset.mem_doubleCoset.mpr
            ⟨⟨(niF * u' * niF⁻¹) * (niF * h * niF⁻¹),
                corootBorelAmb_le_rootClosure D F (mul_mem h1 h2)⟩, mul_mem h1 h2,
             1, one_mem _, Subtype.ext ?_⟩
          change niF * ((b₂ * b₃ : E) : D.points F) * (w : E).1 =
            ((niF * u' * niF⁻¹) * (niF * h * niF⁻¹)) * (niF * (w : E).1) * 1
          rw [ha]
          group
        · right
          let u : Fˣ := Units.mk0 a ha0
          let niF := D.weylElement (t.simpleIndex ht i) F 1
          have h1 : niF * u' * niF⁻¹ ∈ corootBorelAmb D F :=
            Subgroup.mem_sup_left (positiveExcludingSimple_le_positivePoints D i F
              (weylElement_conj_mem_positiveExcludingSimple D i F hu'))
          have h2 : niF * h * niF⁻¹ ∈ corootBorelAmb D F :=
            Subgroup.mem_sup_right (weylElement_conj_mem_corootTorusPoints D F i hh)
          have hrank := D.weylElement_mul_rootSubgroup_mul_weylElement i F u
          have hsq : niF * niF = D.simpleCorootPoints i F (-1) := D.weylElement_mul_self i F
          have hni_x : niF * D.rootSubgroupPoints (t.simpleIndex ht i) F (ofAdd a) =
              D.rootSubgroupPoints (t.simpleIndex ht i) F (ofAdd (-((u⁻¹ : Fˣ) : F))) *
                D.simpleCorootPoints i F (-u⁻¹) * niF *
                D.rootSubgroupPoints (t.simpleIndex ht i) F (ofAdd (-((u⁻¹ : Fˣ) : F))) *
                (D.simpleCorootPoints i F (-1))⁻¹ * niF := by
            have h1' : niF * D.rootSubgroupPoints (t.simpleIndex ht i) F (ofAdd a) * niF =
                D.rootSubgroupPoints (t.simpleIndex ht i) F (ofAdd (-((u⁻¹ : Fˣ) : F))) *
                  D.simpleCorootPoints i F (-u⁻¹) * niF *
                  D.rootSubgroupPoints (t.simpleIndex ht i) F (ofAdd (-((u⁻¹ : Fˣ) : F))) := hrank
            calc niF * D.rootSubgroupPoints (t.simpleIndex ht i) F (ofAdd a)
                = (niF * D.rootSubgroupPoints (t.simpleIndex ht i) F (ofAdd a) * niF) *
                    (niF * niF)⁻¹ * niF := by group
              _ = _ := by rw [h1', hsq]
          have hpos_neg : (t.simplyConnectedRootDatum ht).weylGroupToPerm
              (D.weylProjection F ⟨(w : E).1, corootWeylAmb_le_weyl D F w.2⟩)⁻¹
              ((t.simplyConnectedRootDatum ht).reflectionPerm
                (t.simpleIndex ht i) (t.simpleIndex ht i)) ∈
              posRoots (t.rationalRootSystem ht) (t.rationalBase ht) := by
            have hperm_neg : (t.simplyConnectedRootDatum ht).weylGroupToPerm
                (D.weylProjection F ⟨(w : E).1, corootWeylAmb_le_weyl D F w.2⟩)⁻¹
                ((t.simplyConnectedRootDatum ht).reflectionPerm
                  (t.simpleIndex ht i) (t.simpleIndex ht i)) =
                (t.simplyConnectedRootDatum ht).reflectionPerm β β := by
              have hwN : (w : E).1 ∈ corootWeylAmb D F := w.2
              let g := (D.weylProjection F ⟨(w : E).1, corootWeylAmb_le_weyl D F hwN⟩)⁻¹
              change (t.simplyConnectedRootDatum ht).weylGroupToPerm g
                  ((t.simplyConnectedRootDatum ht).reflectionPerm
                    (t.simpleIndex ht i) (t.simpleIndex ht i)) =
                (t.simplyConnectedRootDatum ht).reflectionPerm
                  ((t.simplyConnectedRootDatum ht).weylGroupToPerm g (t.simpleIndex ht i))
                  ((t.simplyConnectedRootDatum ht).weylGroupToPerm g (t.simpleIndex ht i))
              apply (t.simplyConnectedRootDatum ht).root.injective
              rw [← RootPairing.weylGroup_apply_root, RootPairing.root_reflectionPerm,
                RootPairing.reflection_apply_self, smul_neg, RootPairing.weylGroup_apply_root,
                RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self]
            rw [mem_posRoots] at hpos ⊢
            rw [hperm_neg, ← t.reflectionPerm_rationalRootSystem ht]
            have hneg_h : (t.rationalBase ht).height
                ((t.rationalRootSystem ht).reflectionPerm β β) = -(t.rationalBase ht).height β :=
              (t.rationalBase ht).height_reflectionPerm_self β
            have hne0 := (t.rationalBase ht).height_ne_zero β
            rw [RootPairing.Base.isPos_iff] at hpos ⊢
            omega
          have hpos_nw : (t.simplyConnectedRootDatum ht).weylGroupToPerm
              (D.weylProjection F ⟨niF * (w : E).1,
                mul_mem (D.weylElement_mem_weylSubgroup F i)
                  (corootWeylAmb_le_weyl D F w.2)⟩)⁻¹ (t.simpleIndex ht i) ∈
              posRoots (t.rationalRootSystem ht) (t.rationalBase ht) := by
            have hproj : D.weylProjection F ⟨niF * (w : E).1,
                mul_mem (D.weylElement_mem_weylSubgroup F i)
                  (corootWeylAmb_le_weyl D F w.2)⟩ =
                RootPairing.weylGroup.ofIdx (t.simplyConnectedRootDatum ht) (t.simpleIndex ht i) *
                  D.weylProjection F ⟨(w : E).1, corootWeylAmb_le_weyl D F w.2⟩ := by
              have hmul : (⟨niF * (w : E).1, mul_mem (D.weylElement_mem_weylSubgroup F i)
                  (corootWeylAmb_le_weyl D F w.2)⟩ : D.weylSubgroup F) =
                  ⟨niF, D.weylElement_mem_weylSubgroup F i⟩ *
                  ⟨(w : E).1, corootWeylAmb_le_weyl D F w.2⟩ := rfl
              rw [hmul, map_mul, D.weylProjection_weylElement]
            rw [hproj, mul_inv_rev, map_mul, Equiv.Perm.mul_apply,
              RootPairing.weylGroup.ofIdx_inv_eq, RootPairing.weylGroupToPerm_ofIdx_apply]
            exact hpos_neg
          have hstep := simpleWeyl_mul_corootBorel_mul_weyl_single D F i (niF * (w : E).1)
            (mul_mem (Subgroup.mem_sup_left (Subgroup.subset_closure ⟨i, rfl⟩)) w.2) hpos_nw
            (D.rootSubgroupPoints (t.simpleIndex ht i) F (ofAdd (-((u⁻¹ : Fˣ) : F))) *
              (D.simpleCorootPoints i F (-1))⁻¹)
            (mul_mem (Subgroup.mem_sup_left (D.rootSubgroupPoints_mem_positivePoints F
              ((mem_posRoots _ _ _).mpr ((t.rationalBase ht).isPos_of_mem_support
                (t.simpleIndex_mem_support i))) _))
              (Subgroup.mem_sup_right (inv_mem (Subgroup.mem_iSup_of_mem i ⟨-1, rfl⟩))))
          obtain ⟨x, hx, y, hy, hxy⟩ := DoubleCoset.mem_doubleCoset.mp hstep
          have hleft_B : (niF * u' * niF⁻¹) * (niF * h * niF⁻¹) *
              (D.rootSubgroupPoints (t.simpleIndex ht i) F (ofAdd (-((u⁻¹ : Fˣ) : F))) *
                D.simpleCorootPoints i F (-u⁻¹)) * x * D.simpleCorootPoints i F (-1) ∈
              corootBorelAmb D F := by
            refine mul_mem (mul_mem (mul_mem (mul_mem h1 h2) ?_) hx)
              (Subgroup.mem_sup_right (Subgroup.mem_iSup_of_mem i ⟨-1, rfl⟩))
            exact mul_mem (Subgroup.mem_sup_left (D.rootSubgroupPoints_mem_positivePoints F
              ((mem_posRoots _ _ _).mpr ((t.rationalBase ht).isPos_of_mem_support
                (t.simpleIndex_mem_support i))) _))
              (Subgroup.mem_sup_right (Subgroup.mem_iSup_of_mem i ⟨-u⁻¹, rfl⟩))
          refine DoubleCoset.mem_doubleCoset.mpr
            ⟨⟨_, corootBorelAmb_le_rootClosure D F hleft_B⟩, hleft_B,
             ⟨y, corootBorelAmb_le_rootClosure D F hy⟩, hy, Subtype.ext ?_⟩
          change niF * ((b₂ * b₃ : E) : D.points F) * (w : E).1 =
            ((niF * u' * niF⁻¹) * (niF * h * niF⁻¹) *
              (D.rootSubgroupPoints (t.simpleIndex ht i) F (ofAdd (-((u⁻¹ : Fˣ) : F))) *
                D.simpleCorootPoints i F (-u⁻¹)) * x * D.simpleCorootPoints i F (-1)) *
              (w : E).1 * y
          have hcalc : niF * ((b₂ * b₃ : E) : D.points F) * (w : E).1 =
              (niF * u' * niF⁻¹) * (niF * h * niF⁻¹) *
              (D.rootSubgroupPoints (t.simpleIndex ht i) F (ofAdd (-((u⁻¹ : Fˣ) : F))) *
                D.simpleCorootPoints i F (-u⁻¹)) *
              (niF * (D.rootSubgroupPoints (t.simpleIndex ht i) F (ofAdd (-((u⁻¹ : Fˣ) : F))) *
                (D.simpleCorootPoints i F (-1))⁻¹) * (niF * (w : E).1)) := by
            rw [ha]
            calc niF * (u' * h * D.rootSubgroupPoints (t.simpleIndex ht i) F (ofAdd a)) * (w : E).1
                = (niF * u' * niF⁻¹) * (niF * h * niF⁻¹) *
                    (niF * D.rootSubgroupPoints (t.simpleIndex ht i) F (ofAdd a)) * (w : E).1 := by
                  group
              _ = _ := by rw [hni_x]; group
          rw [hcalc, hxy]
          have hcomm : niF * (niF * (w : E).1) = D.simpleCorootPoints i F (-1) * (w : E).1 := by
            rw [← mul_assoc, hsq]
          rw [hcomm]
          group
    rcases hcore with hL | hR
    · left
      obtain ⟨x, hx, y, hy, hxy⟩ := DoubleCoset.mem_doubleCoset.mp hL
      refine DoubleCoset.mem_doubleCoset.mpr
        ⟨b₁ * x, mul_mem hb₁ hx, y * b₄, mul_mem hy hb₄, ?_⟩
      calc b₁ * (ni i : E) * b₂ * (b₃ * (w : E) * b₄)
          = b₁ * ((ni i : E) * (b₂ * b₃) * (w : E)) * b₄ := by group
        _ = b₁ * (x * ((ni i * w : N) : E) * y) * b₄ := by rw [hxy]
        _ = _ := by group
    · right
      obtain ⟨x, hx, y, hy, hxy⟩ := DoubleCoset.mem_doubleCoset.mp hR
      refine DoubleCoset.mem_doubleCoset.mpr
        ⟨b₁ * x, mul_mem hb₁ hx, y * b₄, mul_mem hy hb₄, ?_⟩
      calc b₁ * (ni i : E) * b₂ * (b₃ * (w : E) * b₄)
          = b₁ * ((ni i : E) * (b₂ * b₃) * (w : E)) * b₄ := by group
        _ = b₁ * (x * (w : E) * y) * b₄ := by rw [hxy]
        _ = _ := by group
  · rintro s ⟨i, rfl⟩
    refine ⟨ni i, rfl,
      ⟨⟨D.rootSubgroupPoints (t.simpleIndex ht i) F (ofAdd (1 : F)),
        rootSubgroupPoints_mem_rootClosurePoints D F _ _⟩,
       Subgroup.mem_sup_left (D.rootSubgroupPoints_mem_positivePoints F
         ((mem_posRoots _ _ _).mpr ((t.rationalBase ht).isPos_of_mem_support
           (t.simpleIndex_mem_support i))) _)⟩, ?_⟩
    intro hmem
    have hmem_bor : D.weylElement (t.simpleIndex ht i) F 1 *
        D.rootSubgroupPoints (t.simpleIndex ht i) F (ofAdd (1 : F)) *
        (D.weylElement (t.simpleIndex ht i) F 1)⁻¹ ∈ D.borelSubgroup F :=
      corootBorelAmb_le_borel D F hmem
    rw [D.weylElement_conj_rootSubgroupPoints] at hmem_bor
    have hneg_mem : D.rootSubgroupPoints ((t.simplyConnectedRootDatum ht).reflectionPerm
        (t.simpleIndex ht i) (t.simpleIndex ht i)) F
        (ofAdd (((t.chevalleyWeylSign ht (t.simpleIndex ht i) (t.simpleIndex ht i) : ℤ) : F) * 1))
        ∈ negativePoints D F := by
      have hneg : (t.simplyConnectedRootDatum ht).reflectionPerm
          (t.simpleIndex ht i) (t.simpleIndex ht i) ∈
          negRoots (t.rationalRootSystem ht) (t.rationalBase ht) := by
        rw [mem_negRoots, RootPairing.Base.isPos_iff, ← t.reflectionPerm_rationalRootSystem ht]
        have hneg_h : (t.rationalBase ht).height
            ((t.rationalRootSystem ht).reflectionPerm (t.simpleIndex ht i) (t.simpleIndex ht i)) =
            -(t.rationalBase ht).height (t.simpleIndex ht i) :=
          (t.rationalBase ht).height_reflectionPerm_self (t.simpleIndex ht i)
        have hpos := (t.rationalBase ht).isPos_iff.mp
          ((t.rationalBase ht).isPos_of_mem_support (t.simpleIndex_mem_support i))
        omega
      exact rootSubgroupPoints_mem_negativePoints D F hneg _
    have hone : D.rootSubgroupPoints ((t.simplyConnectedRootDatum ht).reflectionPerm
        (t.simpleIndex ht i) (t.simpleIndex ht i)) F
        (ofAdd (((t.chevalleyWeylSign ht (t.simpleIndex ht i) (t.simpleIndex ht i) : ℤ) : F) * 1))
        = 1 := by
      have hinf : _ ∈ negativePoints D F ⊓ D.borelSubgroup F := ⟨hneg_mem, hmem_bor⟩
      rwa [negativePoints_inf_borelSubgroup_eq_bot D F, Subgroup.mem_bot] at hinf
    have hne1 : D.rootSubgroupPoints ((t.simplyConnectedRootDatum ht).reflectionPerm
        (t.simpleIndex ht i) (t.simpleIndex ht i)) F
        (ofAdd (((t.chevalleyWeylSign ht (t.simpleIndex ht i) (t.simpleIndex ht i) : ℤ) : F) * 1))
        ≠ 1 := by
      intro h1
      have hpos1 : D.rootSubgroupPoints (t.simpleIndex ht i) F (ofAdd (1 : F)) = 1 := by
        have hconj := D.weylElement_conj_rootSubgroupPoints i (t.simpleIndex ht i) F (1 : F)
        rw [h1] at hconj
        calc D.rootSubgroupPoints (t.simpleIndex ht i) F (ofAdd (1 : F))
            = (D.weylElement (t.simpleIndex ht i) F 1)⁻¹ *
                (D.weylElement (t.simpleIndex ht i) F 1 *
                  D.rootSubgroupPoints (t.simpleIndex ht i) F (ofAdd (1 : F)) *
                  (D.weylElement (t.simpleIndex ht i) F 1)⁻¹) *
                D.weylElement (t.simpleIndex ht i) F 1 := by group
          _ = 1 := by rw [hconj]; group
      have hneg_m1 : D.rootSubgroupPoints ((t.simplyConnectedRootDatum ht).reflectionPerm
          (t.simpleIndex ht i) (t.simpleIndex ht i)) F (ofAdd (-1 : F)) = 1 := by
        rcases Int.units_eq_one_or
            (t.chevalleyWeylSign ht (t.simpleIndex ht i) (t.simpleIndex ht i)) with hε1 | hεm1
        · rw [hε1] at h1
          have h1' : D.rootSubgroupPoints ((t.simplyConnectedRootDatum ht).reflectionPerm
              (t.simpleIndex ht i) (t.simpleIndex ht i)) F (ofAdd (1 : F)) = 1 := by
            simp at h1
          have := congrArg Inv.inv h1'
          simpa [← map_inv, ← ofAdd_neg] using this
        · rw [hεm1] at h1
          simp at h1
      have hni1 : D.weylElement (t.simpleIndex ht i) F 1 = 1 := by
        rw [D.weylElement_def, inv_one, Units.val_one, hpos1, hneg_m1, mul_one, mul_one]
      have hproj := D.weylProjection_weylElement F i
      have hproj1 : D.weylProjection F ⟨D.weylElement (t.simpleIndex ht i) F 1,
          D.weylElement_mem_weylSubgroup F i⟩ = 1 := by
        have : (⟨D.weylElement (t.simpleIndex ht i) F 1,
            D.weylElement_mem_weylSubgroup F i⟩ : D.weylSubgroup F) = 1 := Subtype.ext hni1
        rw [this, map_one]
      rw [hproj] at hproj1
      exact RootPairing.weylGroup.ofIdx_ne_one _ _ hproj1
    exact hne1 hone

/-- In any Tits system `T`, an element `n ∈ N` normalizing `B` lies in `B ∩ N`. -/
theorem mem_intersection_of_normalizes_subgroupB {G : Type*} [Group G] (T : TauCeti.TitsSystem G)
    {n : T.subgroupN} (hnorm : ∀ b ∈ T.subgroupB, (n : G) * b * (n : G)⁻¹ ∈ T.subgroupB) :
    n ∈ T.intersection := by
  let w : T.WeylGroup := QuotientGroup.mk n
  by_contra hnot
  have hw_ne : w ≠ 1 := by
    intro h1
    exact hnot ((QuotientGroup.eq_one_iff n).mp h1)
  obtain ⟨s, hs⟩ := T.coxeterSystem.exists_leftDescent_of_ne_one hw_ne
  have hlt : T.simpleGenerators.wordLength ((s : T.WeylGroup) * w) <
      T.simpleGenerators.wordLength w := by
    have hdesc := T.coxeterSystem.isLeftDescent_iff.mp hs
    rw [T.coxeterSystem_length, T.coxeterSystem_length, T.coxeterSystem_simple] at hdesc
    omega
  have hlt' : T.simpleGenerators.wordLength (s * w) <
      T.simpleGenerators.wordLength (s * (s * w)) := by
    simpa [T.simple_mul_simple_cancel_left s.property] using hlt
  have hmul_eq : T.bruhatCell (s : T.WeylGroup) * T.bruhatCell ((s : T.WeylGroup) * w) =
      T.bruhatCell w := by
    have h := (T.bruhatCell_mul_eq_iff_wordLength_lt s.property (s * w)).mpr hlt'
    simpa [T.simple_mul_simple_cancel_left s.property] using h
  obtain ⟨r, hr_mk, b, hb_not⟩ := T.exists_conj_not_mem s.1 s.2
  have hinv_mk : QuotientGroup.mk (r⁻¹ * n) = (s : T.WeylGroup) * w := by
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, hr_mk, T.inv_simple s.2]
  have hmem : (r : G) * (b : G) * (r : G)⁻¹ * (n : G) ∈ T.bruhatCell w := by
    rw [← hmul_eq]
    have h1 : (r : G) * (b : G) ∈ T.bruhatCell (s : T.WeylGroup) := by
      rw [← hr_mk, T.bruhatCell_mk, DoubleCoset.mem_doubleCoset]
      exact ⟨1, one_mem _, b.1, b.2, by group⟩
    have h2 : ((r⁻¹ * n : T.subgroupN) : G) ∈ T.bruhatCell ((s : T.WeylGroup) * w) := by
      rw [← hinv_mk, T.bruhatCell_mk]
      exact DoubleCoset.mem_doubleCoset_self _ _ _
    have hprod := Set.mul_mem_mul h1 h2
    simpa [mul_assoc] using hprod
  rw [T.bruhatCell_mk, DoubleCoset.mem_doubleCoset] at hmem
  obtain ⟨b₁, hb₁, b₂, hb₂, hbe⟩ := hmem
  have hconj : (r : G) * (b : G) * (r : G)⁻¹ = b₁ * ((n : G) * b₂ * (n : G)⁻¹) := by
    calc (r : G) * (b : G) * (r : G)⁻¹
        = ((r : G) * (b : G) * (r : G)⁻¹ * (n : G)) * (n : G)⁻¹ := by group
      _ = (b₁ * (n : G) * b₂) * (n : G)⁻¹ := by rw [hbe]
      _ = _ := by group
  exact hb_not (hconj ▸ mul_mem hb₁ (hnorm b₂ hb₂))

/-- **Exact torus intersection**: over any field `F`, the intersection of the full torus
`(D.torusPoints F).range` with the root closure `rootClosurePoints D F` is the coroot torus
`corootTorusPoints D F`. -/
theorem torusPoints_inf_rootClosurePoints (F : Type v) [Field F] :
    (D.torusPoints F).range ⊓ rootClosurePoints D F = corootTorusPoints D F := by
  refine le_antisymm ?_
    (le_inf (corootTorusPoints_le_range_torusPoints D F)
      (corootTorusPoints_le_rootClosurePoints D F))
  rintro g ⟨⟨s, rfl⟩, hgE⟩
  let T := corootTitsSystem D F
  obtain ⟨w, hw, _⟩ := T.existsUnique_mem_bruhatCell ⟨D.torusPoints F s, hgE⟩
  obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective w
  rw [T.bruhatCell_mk, DoubleCoset.mem_doubleCoset] at hw
  obtain ⟨b₁, hb₁, b₂, hb₂, heq⟩ := hw
  have hb₁' : b₁.1 ∈ corootBorelAmb D F := hb₁
  have hb₂' : b₂.1 ∈ corootBorelAmb D F := hb₂
  have hn_val : (n : rootClosurePoints D F).1 =
      (b₁ : rootClosurePoints D F).1⁻¹ * D.torusPoints F s * (b₂ : rootClosurePoints D F).1⁻¹ := by
    have hval := congrArg Subtype.val heq
    change D.torusPoints F s = (b₁ : rootClosurePoints D F).1 *
      (n : rootClosurePoints D F).1 * (b₂ : rootClosurePoints D F).1 at hval
    rw [hval]; group
  have hn_tor : (n : rootClosurePoints D F).1 ∈ (D.torusPoints F).range := by
    rw [← borelSubgroup_inf_weylSubgroup_eq_range_torusPoints D F]
    refine ⟨?_, corootWeylAmb_le_weyl D F n.2⟩
    change (n : rootClosurePoints D F).1 ∈ D.borelSubgroup F
    rw [hn_val]
    exact (D.borelSubgroup F).mul_mem
      ((D.borelSubgroup F).mul_mem
        ((D.borelSubgroup F).inv_mem (corootBorelAmb_le_borel D F hb₁'))
        (D.range_torusPoints_le_borelSubgroup F ⟨s, rfl⟩))
      ((D.borelSubgroup F).inv_mem (corootBorelAmb_le_borel D F hb₂'))
  obtain ⟨s_n, hs_n⟩ := hn_tor
  have hn_norm : ∀ b ∈ T.subgroupB,
      (n : rootClosurePoints D F) * b * (n : rootClosurePoints D F)⁻¹ ∈ T.subgroupB := by
    intro b hb
    change (n : rootClosurePoints D F).1 * b.1 * (n : rootClosurePoints D F).1⁻¹ ∈
      corootBorelAmb D F
    obtain ⟨u, hu, h, hh, hbu⟩ := exists_pos_mul_corootTorus_of_mem_corootBorelAmb D F hb
    change b.1 = u * h at hbu
    rw [hbu, ← hs_n]
    have h1 : D.torusPoints F s_n * u * (D.torusPoints F s_n)⁻¹ ∈ D.positivePoints F :=
      (Subgroup.mem_normalizer_iff.mp
        (D.range_torusPoints_le_normalizer_positivePoints F ⟨s_n, rfl⟩) u).mp hu
    obtain ⟨s_h, hs_h⟩ := corootTorusPoints_le_range_torusPoints D F hh
    have h2 : D.torusPoints F s_n * h * (D.torusPoints F s_n)⁻¹ = h := by
      rw [← hs_h, ← map_inv, ← map_mul, ← map_mul]
      congr 1; funext j; simp
    have heq2 : D.torusPoints F s_n * (u * h) * (D.torusPoints F s_n)⁻¹ =
        (D.torusPoints F s_n * u * (D.torusPoints F s_n)⁻¹) *
        (D.torusPoints F s_n * h * (D.torusPoints F s_n)⁻¹) := by group
    rw [heq2, h2]
    exact mul_mem (Subgroup.mem_sup_left h1) (Subgroup.mem_sup_right hh)
  have hn_mem : n ∈ T.intersection := mem_intersection_of_normalizes_subgroupB T hn_norm
  have hgB : D.torusPoints F s ∈ corootBorelAmb D F := by
    have hval := congrArg Subtype.val heq
    change D.torusPoints F s = (b₁ : rootClosurePoints D F).1 *
      (n : rootClosurePoints D F).1 * (b₂ : rootClosurePoints D F).1 at hval
    rw [hval]
    exact mul_mem (mul_mem hb₁' hn_mem) hb₂'
  exact (corootBorelAmb_inf_range_torusPoints D F).le ⟨hgB, s, rfl⟩

end RootClosureTits

/-! ### 3. Kottwitz Kernel `G₀`, Fundamental Group Quotient, and Iwahori Containment -/

section KottwitzQuotient

variable {t : DynkinType} {ht : t.Valid} (D : t.ChevalleyDatum ht)

/-- The arc torus `T_D(O)` embedded inside `D.points (LaurentSeries k)`. -/
noncomputable def arcTorusPoints (k : Type v) [CommRing k] :
    Subgroup (D.points (LaurentSeries k)) :=
  (D.torusPoints (PowerSeries k)).range.map (arcToLoopPoints D k)

theorem mem_arcTorusPoints_iff (k : Type v) [CommRing k] (g : D.points (LaurentSeries k)) :
    g ∈ arcTorusPoints D k ↔
      ∃ s : Fin t.rank → (PowerSeries k)ˣ,
        arcToLoopPoints D k (D.torusPoints (PowerSeries k) s) = g := by
  simp only [arcTorusPoints, Subgroup.mem_map, MonoidHom.mem_range]
  exact ⟨fun ⟨_, ⟨s, rfl⟩, h⟩ => ⟨s, h⟩, fun ⟨s, h⟩ => ⟨_, ⟨s, rfl⟩, h⟩⟩

/-- The **Kottwitz kernel** `G₀ = E_sc(K) ⊔ T_D(O)` inside `D.points (LaurentSeries k)`. -/
noncomputable def kottwitzKernel (k : Type v) [CommRing k] :
    Subgroup (D.points (LaurentSeries k)) :=
  rootClosurePoints D (LaurentSeries k) ⊔ arcTorusPoints D k

theorem kottwitzKernel_def (k : Type v) [CommRing k] :
    kottwitzKernel D k = rootClosurePoints D (LaurentSeries k) ⊔ arcTorusPoints D k := (rfl)

theorem rootClosurePoints_le_kottwitzKernel (k : Type v) [CommRing k] :
    rootClosurePoints D (LaurentSeries k) ≤ kottwitzKernel D k :=
  le_sup_left

theorem arcTorusPoints_le_kottwitzKernel (k : Type v) [CommRing k] :
    arcTorusPoints D k ≤ kottwitzKernel D k :=
  le_sup_right

theorem arcTorusPoints_le_range_torusPoints (k : Type v) [CommRing k] :
    arcTorusPoints D k ≤ (D.torusPoints (LaurentSeries k)).range := by
  rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
  rw [arcToLoopPoints_torusPoints]
  exact ⟨_, rfl⟩

theorem kottwitzKernel_normal (k : Type v) [Field k]
    (htame : ¬ ringChar k ∣ Nat.card ((Fin t.rank → ℤ) ⧸ D.weightLattice)) :
    (kottwitzKernel D k).Normal := by
  have hnorm_E : (D.torusPoints (LaurentSeries k)).range ≤
      Subgroup.normalizer (kottwitzKernel D k : Set (D.points (LaurentSeries k))) := by
    rintro _ ⟨s, rfl⟩
    rw [Subgroup.mem_normalizer_iff]
    intro g
    have hconj_mem : ∀ (u : Fin t.rank → (LaurentSeries k)ˣ) (x : D.points (LaurentSeries k)),
        x ∈ kottwitzKernel D k →
          D.torusPoints (LaurentSeries k) u * x * (D.torusPoints (LaurentSeries k) u)⁻¹ ∈
            kottwitzKernel D k := by
      intro u x hx
      have hle : kottwitzKernel D k ≤
          (kottwitzKernel D k).comap
            (MulAut.conj (D.torusPoints (LaurentSeries k) u)).toMonoidHom := by
        refine sup_le ?_ ?_
        · intro y hy
          exact Subgroup.mem_sup_left
            (torusPoints_conj_mem_rootClosurePoints D (LaurentSeries k) u hy)
        · intro y hy
          obtain ⟨s_y, hs_y⟩ := arcTorusPoints_le_range_torusPoints D k hy
          have hcomm : D.torusPoints (LaurentSeries k) u * y *
              (D.torusPoints (LaurentSeries k) u)⁻¹ = y := by
            rw [← hs_y, ← map_inv, ← map_mul, ← map_mul]
            congr 1; funext j; simp
          change D.torusPoints (LaurentSeries k) u * y *
              (D.torusPoints (LaurentSeries k) u)⁻¹ ∈ kottwitzKernel D k
          rw [hcomm]
          exact Subgroup.mem_sup_right hy
      exact hle hx
    refine ⟨hconj_mem s g, fun h => ?_⟩
    have h' := hconj_mem s⁻¹ _ h
    simpa [map_inv, mul_assoc] using h'
  have htop : Subgroup.normalizer (kottwitzKernel D k : Set (D.points (LaurentSeries k))) = ⊤ := by
    rw [eq_top_iff, ← points_laurentSeries_eq_elementaryPoints D k htame,
      ← rootClosurePoints_sup_torusPoints_eq_elementaryPoints]
    exact sup_le ((rootClosurePoints_le_kottwitzKernel D k).trans Subgroup.le_normalizer) hnorm_E
  exact (Subgroup.normalizer_eq_top_iff).mp htop

theorem torusPoints_inf_kottwitzKernel (k : Type v) [Field k] :
    (D.torusPoints (LaurentSeries k)).range ⊓ kottwitzKernel D k =
      corootTorusPoints D (LaurentSeries k) ⊔ arcTorusPoints D k := by
  refine le_antisymm ?_ (le_inf
    (sup_le (corootTorusPoints_le_range_torusPoints D _) (arcTorusPoints_le_range_torusPoints D k))
    (sup_le ((corootTorusPoints_le_rootClosurePoints D _).trans le_sup_left) le_sup_right))
  have hnorm_arc : arcTorusPoints D k ≤
      Subgroup.normalizer (rootClosurePoints D (LaurentSeries k) : Set _) := by
    intro g hg
    obtain ⟨s, rfl⟩ := arcTorusPoints_le_range_torusPoints D k hg
    rw [Subgroup.mem_normalizer_iff]
    intro x
    refine ⟨torusPoints_conj_mem_rootClosurePoints D (LaurentSeries k) s, fun h => ?_⟩
    have h' := torusPoints_conj_mem_rootClosurePoints D (LaurentSeries k) s⁻¹ h
    simpa [map_inv, mul_assoc] using h'
  rintro g ⟨hgT, hgG⟩
  obtain ⟨e, he, a, ha, rfl⟩ :=
    (Subgroup.mem_sup_of_right_le_normalizer_left hnorm_arc).mp hgG
  have heT : e ∈ (D.torusPoints (LaurentSeries k)).range := by
    have haT := arcTorusPoints_le_range_torusPoints D k ha
    have : e = e * a * a⁻¹ := by group
    rw [this]; exact mul_mem hgT (inv_mem haT)
  have he_cor : e ∈ corootTorusPoints D (LaurentSeries k) := by
    rw [← torusPoints_inf_rootClosurePoints D (LaurentSeries k)]
    exact ⟨heT, he⟩
  exact mul_mem (Subgroup.mem_sup_left he_cor) (Subgroup.mem_sup_right ha)

/-- **Kottwitz fundamental group quotient isomorphism**:
`D.points (LaurentSeries k) ⧸ kottwitzKernel D k` is isomorphic to
`Multiplicative ((Fin t.rank → ℤ) ⧸ D.weightLattice)`. -/
theorem kottwitzQuotientMulEquiv (k : Type v) [Field k]
    (htame : ¬ ringChar k ∣ Nat.card ((Fin t.rank → ℤ) ⧸ D.weightLattice)) :
    let _ := kottwitzKernel_normal D k htame
    Nonempty ((D.points (LaurentSeries k) ⧸ kottwitzKernel D k) ≃*
      Multiplicative ((Fin t.rank → ℤ) ⧸ D.weightLattice)) := by
  let _ := kottwitzKernel_normal D k htame
  let K := LaurentSeries k
  let G₀ := kottwitzKernel D k
  let T := (D.torusPoints K).range
  have hsup : G₀ ⊔ T = ⊤ := by
    rw [eq_top_iff, ← points_laurentSeries_eq_elementaryPoints D k htame,
      ← rootClosurePoints_sup_torusPoints_eq_elementaryPoints]
    exact sup_le ((rootClosurePoints_le_kottwitzKernel D k).trans le_sup_left) le_sup_right
  let π : (Fin t.rank → Kˣ) →* (D.points K ⧸ G₀) :=
    (QuotientGroup.mk' G₀).comp (D.torusPoints K)
  have hπ_surj : Function.Surjective π := by
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    have hmem : g ∈ G₀ ⊔ T := by rw [hsup]; trivial
    have hnorm_G₀ : T ≤ Subgroup.normalizer (G₀ : Set _) := by
      rw [Subgroup.normalizer_eq_top_iff.mpr inferInstance]
      exact le_top
    obtain ⟨g₀, hg₀, _, ⟨s, rfl⟩, rfl⟩ :=
      (Subgroup.mem_sup_of_right_le_normalizer_left hnorm_G₀).mp hmem
    refine ⟨s, ?_⟩
    simp only [π, MonoidHom.comp_apply, QuotientGroup.mk'_apply]
    rw [QuotientGroup.eq]
    have hconj : (D.torusPoints K s)⁻¹ * g₀ * D.torusPoints K s ∈ G₀ := by
      have hn : G₀.Normal := inferInstance
      simpa [mul_assoc] using hn.conj_mem g₀ hg₀ (D.torusPoints K s)⁻¹
    simpa [mul_assoc] using hconj
  let valHom : (Fin t.rank → Kˣ) →* Multiplicative (Fin t.rank → ℤ) :=
    { toFun := fun s => ofAdd (fun j => (s j : K).order)
      map_one' := by
        change ofAdd (fun j : Fin t.rank => ((1 : Kˣ) : K).order) = 1
        simp [HahnSeries.order_one]
        rfl
      map_mul' := fun s₁ s₂ => by
        change ofAdd (fun j : Fin t.rank => ((s₁ j * s₂ j : Kˣ) : K).order) =
          ofAdd (fun j => (s₁ j : K).order) * ofAdd (fun j => (s₂ j : K).order)
        rw [← ofAdd_add]
        congr 1; funext j
        exact HahnSeries.order_mul (s₁ j).ne_zero (s₂ j).ne_zero }
  have hval_surj : Function.Surjective valHom := by
    intro m
    refine ⟨fun j => (laurentXUnit k) ^ (toAdd m j), ?_⟩
    change ofAdd (fun j => (((laurentXUnit k) ^ (toAdd m j) : Kˣ) : K).order) = m
    have hcoord : (fun j : Fin t.rank => (((laurentXUnit k) ^ (toAdd m j) : Kˣ) : K).order) =
        toAdd m := by
      funext j
      have := congrArg toAdd (map_zpow (laurentUnitsOrderHom k) (laurentXUnit k) (toAdd m j))
      simpa [laurentUnitsOrderHom_apply, order_laurentXUnit] using this
    rw [hcoord, ofAdd_toAdd]
  let M : Matrix (Fin t.rank) (Fin t.rank) ℤ :=
    Matrix.of fun i j => (D.weightLatticeBasis j : Fin t.rank → ℤ) i
  have hrangeM : LinearMap.range M.mulVecLin = D.weightLattice := by
    ext v
    simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
    constructor
    · rintro ⟨c, rfl⟩
      have heq : M.mulVec c =
          ∑ j : Fin t.rank, c j • (D.weightLatticeBasis j : Fin t.rank → ℤ) := by
        ext i
        simp [Matrix.mulVec, dotProduct, Finset.sum_apply, M, mul_comm]
      rw [heq]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (D.weightLatticeBasis j).2
    · intro hv
      refine ⟨D.weightLatticeBasis.repr ⟨v, hv⟩, ?_⟩
      ext i
      have hrep := congrArg (fun x : D.weightLattice => (x : Fin t.rank → ℤ) i)
        (D.weightLatticeBasis.sum_repr ⟨v, hv⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul] at hrep
      change M.mulVec (D.weightLatticeBasis.repr ⟨v, hv⟩) i = v i
      rw [← hrep]
      simp [Matrix.mulVec, dotProduct, M, mul_comm]
  have hdetM : M.det ≠ 0 := by
    intro h0
    have hcard : Nat.card ((Fin t.rank → ℤ) ⧸ D.weightLattice) = M.det.natAbs := by
      rw [← Submodule.natAbs_det_basis_change (Pi.basisFun ℤ (Fin t.rank)) D.weightLattice
        D.weightLatticeBasis]
      refine congrArg Int.natAbs ?_
      rw [Module.Basis.det_apply]
      congr 1
    rw [h0, Int.natAbs_zero] at hcard
    have hpos : 0 < Nat.card ((Fin t.rank → ℤ) ⧸ D.weightLattice) := by
      refine Nat.pos_of_ne_zero ?_
      have hne : D.weightLattice.toAddSubgroup.index ≠ 0 :=
        Int.submodule_toAddSubgroup_index_ne_zero_iff.mpr ⟨D.weightLatticeBasis.equivFun⟩
      have heq : Nat.card ((Fin t.rank → ℤ) ⧸ D.weightLattice) =
          D.weightLattice.toAddSubgroup.index :=
        (Submodule.natAbs_det_basis_change (Pi.basisFun ℤ (Fin t.rank)) D.weightLattice
          D.weightLatticeBasis).symm.trans
          (AddSubgroup.index_eq_natAbs_det (Pi.basisFun ℤ (Fin t.rank))
            D.weightLattice.toAddSubgroup D.weightLatticeBasis).symm
      rwa [heq]
    omega
  let Lt : AddSubgroup (Fin t.rank → ℤ) := (LinearMap.range M.transpose.mulVecLin).toAddSubgroup
  let qHom : (Fin t.rank → Kˣ) →* Multiplicative ((Fin t.rank → ℤ) ⧸ Lt) :=
    (AddMonoidHom.toMultiplicative (QuotientAddGroup.mk' Lt)).comp valHom
  have hq_surj : Function.Surjective qHom := fun x => by
    obtain ⟨v, hv⟩ := QuotientAddGroup.mk_surjective (toAdd x)
    obtain ⟨s, hs⟩ := hval_surj (ofAdd v)
    refine ⟨s, ?_⟩
    simp only [qHom, MonoidHom.comp_apply, hs]
    change ofAdd (QuotientAddGroup.mk v : (Fin t.rank → ℤ) ⧸ Lt) = x
    rw [hv, ofAdd_toAdd]
  have hprod_order : ∀ (u : Fin t.rank → Kˣ) (j : Fin t.rank),
      (((∏ i : Fin t.rank, D.simpleCorootParameter i K (u i)) j : Kˣ) : K).order =
        (M.transpose.mulVec (fun i => (u i : K).order)) j := by
    intro u j
    have hprod_j : (∏ i : Fin t.rank, D.simpleCorootParameter i K (u i)) j =
        ∏ i : Fin t.rank, (u i) ^ ((D.weightLatticeBasis j : Fin t.rank → ℤ) i) := by
      rw [Finset.prod_apply]
      refine Finset.prod_congr rfl fun i _ => ?_
      exact D.simpleCorootParameter_apply i K (u i) j
    have hord := congrArg toAdd (map_prod (laurentUnitsOrderHom k)
      (fun i => (u i) ^ ((D.weightLatticeBasis j : Fin t.rank → ℤ) i)) Finset.univ)
    rw [← hprod_j] at hord
    simp only [toAdd_prod, map_zpow, toAdd_zpow, zsmul_eq_mul, Int.cast_id] at hord
    change (((∏ i : Fin t.rank, D.simpleCorootParameter i K (u i)) j : Kˣ) : K).order =
      ∑ i : Fin t.rank, (D.weightLatticeBasis j : Fin t.rank → ℤ) i * ((u i : Kˣ) : K).order
      at hord
    rw [hord]
    simp [Matrix.mulVec, dotProduct, M]
  have hker_eq : π.ker = qHom.ker := by
    ext s
    simp only [MonoidHom.mem_ker, π, qHom, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff]
    have hmem_inf : D.torusPoints K s ∈ G₀ ↔
        D.torusPoints K s ∈ corootTorusPoints D K ⊔ arcTorusPoints D k := by
      rw [← torusPoints_inf_kottwitzKernel D k]
      exact ⟨fun h => ⟨⟨s, rfl⟩, h⟩, fun h => h.2⟩
    rw [hmem_inf]
    have hker_q : (AddMonoidHom.toMultiplicative (QuotientAddGroup.mk' Lt)) (valHom s) = 1 ↔
        (fun j => (s j : K).order) ∈ LinearMap.range M.transpose.mulVecLin := by
      change ofAdd (QuotientAddGroup.mk (fun j => (s j : K).order) : (Fin t.rank → ℤ) ⧸ Lt) = 1 ↔
        _
      rw [← ofAdd_zero, ofAdd.injective.eq_iff, QuotientAddGroup.eq_zero_iff]
      rfl
    rw [hker_q]
    constructor
    · intro hmem
      have hcomm : ∀ g ∈ corootTorusPoints D K, ∀ a ∈ arcTorusPoints D k, g * a = a * g := by
        intro g hg a ha
        obtain ⟨sg, rfl⟩ := corootTorusPoints_le_range_torusPoints D K hg
        obtain ⟨sa, rfl⟩ := arcTorusPoints_le_range_torusPoints D k ha
        rw [← map_mul, ← map_mul, mul_comm]
      have hnorm_ca : arcTorusPoints D k ≤
          Subgroup.normalizer (corootTorusPoints D K : Set _) := fun a ha => by
        rw [Subgroup.mem_normalizer_iff]
        intro g
        constructor
        · intro hg; rw [← hcomm g hg a ha]; simpa [mul_assoc] using hg
        · intro hg
          have h1 := hcomm _ hg a⁻¹ (inv_mem ha)
          have heq : g = a⁻¹ * (a * g * a⁻¹) * a := by group
          rw [heq, ← h1]; simpa [mul_assoc] using hg
      obtain ⟨c, hc, a, ha, heq⟩ :=
        (Subgroup.mem_sup_of_right_le_normalizer_left hnorm_ca).mp hmem
      obtain ⟨u, rfl⟩ := (mem_corootTorusPoints_iff_exists_prod D K c).mp hc
      obtain ⟨_, ⟨sa, rfl⟩, rfl⟩ := ha
      rw [arcToLoopPoints_torusPoints, ← map_mul] at heq
      have hs_eq : s = (∏ i : Fin t.rank, D.simpleCorootParameter i K (u i)) *
          (fun j => Units.map (HahnSeries.ofPowerSeries ℤ k).toMonoidHom (sa j)) :=
        (torusPoints_injective D K heq).symm
      refine ⟨fun i => (u i : K).order, ?_⟩
      ext j
      have hj : (s j : K).order =
          (((∏ i : Fin t.rank, D.simpleCorootParameter i K (u i)) j : Kˣ) : K).order +
            ((Units.map (HahnSeries.ofPowerSeries ℤ k).toMonoidHom (sa j) : Kˣ) : K).order := by
        have hsj := congrFun hs_eq j
        rw [hsj, Pi.mul_apply, Units.val_mul, HahnSeries.order_mul (Units.ne_zero _)
          (Units.ne_zero _)]
      have h0 : ((Units.map (HahnSeries.ofPowerSeries ℤ k).toMonoidHom (sa j) : Kˣ) : K).order =
          0 := by
        have hker_mem : Units.map (HahnSeries.ofPowerSeries ℤ k).toMonoidHom (sa j) ∈
            (laurentUnitsOrderHom k).ker := by
          rw [ker_laurentUnitsOrderHom]
          exact ⟨sa j, rfl⟩
        simpa [MonoidHom.mem_ker, laurentUnitsOrderHom_apply] using congrArg toAdd hker_mem
      rw [hj, h0, add_zero, hprod_order]
      rfl
    · rintro ⟨v, hv⟩
      let u : Fin t.rank → Kˣ := fun i => (laurentXUnit k) ^ (v i)
      let p : Fin t.rank → Kˣ := ∏ i : Fin t.rank, D.simpleCorootParameter i K (u i)
      have hp_mem : D.torusPoints K p ∈ corootTorusPoints D K :=
        (mem_corootTorusPoints_iff_exists_prod D K (D.torusPoints K p)).mpr ⟨u, rfl⟩
      have hord_rem : ∀ j : Fin t.rank, ((s * p⁻¹) j : Kˣ) ∈
          (Units.map (HahnSeries.ofPowerSeries ℤ k).toMonoidHom).range := fun j => by
        rw [← ker_laurentUnitsOrderHom, MonoidHom.mem_ker, laurentUnitsOrderHom_apply]
        have hu_ord : (fun i => (u i : K).order) = v := by
          funext i
          have := congrArg toAdd (map_zpow (laurentUnitsOrderHom k) (laurentXUnit k) (v i))
          simpa [u, laurentUnitsOrderHom_apply, order_laurentXUnit] using this
        have hp_ord : ((p j : Kˣ) : K).order = (s j : K).order := by
          rw [hprod_order u j, hu_ord]
          exact congrFun hv j
        have hinv_ord : (((p j)⁻¹ : Kˣ) : K).order = -((p j : Kˣ) : K).order := by
          have h := congrArg toAdd (map_inv (laurentUnitsOrderHom k) (p j))
          rw [toAdd_inv] at h
          exact h
        change ofAdd (((s j * (p j)⁻¹ : Kˣ) : K).order) = 1
        rw [Units.val_mul, HahnSeries.order_mul (s j).ne_zero (p j)⁻¹.ne_zero, hinv_ord, hp_ord,
          add_neg_cancel, ofAdd_zero]
      choose sa hsa using hord_rem
      have hrem_mem : D.torusPoints K (s * p⁻¹) ∈ arcTorusPoints D k := by
        refine ⟨D.torusPoints (PowerSeries k) sa, ⟨sa, rfl⟩, ?_⟩
        rw [arcToLoopPoints_torusPoints]
        congr 1
        funext j
        exact hsa j
      have hsplit : D.torusPoints K s = D.torusPoints K p * D.torusPoints K (s * p⁻¹) := by
        rw [← map_mul]; congr 1; funext j; simp
      rw [hsplit]
      exact mul_mem (Subgroup.mem_sup_left hp_mem) (Subgroup.mem_sup_right hrem_mem)
  have e_loop_Lt : (D.points K ⧸ G₀) ≃* Multiplicative ((Fin t.rank → ℤ) ⧸ Lt) :=
    (QuotientGroup.quotientKerEquivOfSurjective π hπ_surj).symm.trans
      ((QuotientGroup.quotientMulEquivOfEq hker_eq).trans
        (QuotientGroup.quotientKerEquivOfSurjective qHom hq_surj))
  obtain ⟨e_trans⟩ := quotient_range_transpose_mulVecLin_equiv M hdetM
  have e_L_W : ((Fin t.rank → ℤ) ⧸ (LinearMap.range M.mulVecLin).toAddSubgroup) ≃+
      ((Fin t.rank → ℤ) ⧸ D.weightLattice.toAddSubgroup) :=
    QuotientAddGroup.quotientAddEquivOfEq (congrArg Submodule.toAddSubgroup hrangeM)
  have e_Lt_W : ((Fin t.rank → ℤ) ⧸ Lt) ≃+ ((Fin t.rank → ℤ) ⧸ D.weightLattice.toAddSubgroup) :=
    e_trans.trans e_L_W
  exact ⟨e_loop_Lt.trans e_Lt_W.toMultiplicative⟩

/-- The image of the Iwahori subgroup `arcIwahori D k` under `arcToLoopPoints D k` lies inside
the Kottwitz kernel `kottwitzKernel D k`. -/
theorem arcIwahori_map_le_kottwitzKernel (k : Type v) [Field k]
    (htame : ¬ ringChar k ∣ Nat.card ((Fin t.rank → ℤ) ⧸ D.weightLattice)) :
    (arcIwahori D k).map (arcToLoopPoints D k) ≤ kottwitzKernel D k := by
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨u, s, _, rfl⟩ := (mem_arcIwahori_iff_bigCell D k htame g).mp hg
  rw [arcToLoopPoints, map_bigCellParam, bigCellParam_def]
  have hlist_mem : ∀ l : List (Fin t.numRoots),
      (l.map fun γ => D.rootSubgroupPoints γ (LaurentSeries k)
        (ofAdd (HahnSeries.ofPowerSeries ℤ k (u γ)))).prod ∈
        kottwitzKernel D k := fun l =>
    Subgroup.list_prod_mem _ fun x hx => by
      obtain ⟨γ, _, rfl⟩ := List.mem_map.mp hx
      exact rootClosurePoints_le_kottwitzKernel D k
        (rootSubgroupPoints_mem_rootClosurePoints D (LaurentSeries k) γ _)
  have htor_mem : D.torusPoints (LaurentSeries k)
      (fun i => Units.map (HahnSeries.ofPowerSeries ℤ k).toMonoidHom (s i)) ∈
      kottwitzKernel D k := by
    refine arcTorusPoints_le_kottwitzKernel D k ⟨D.torusPoints (PowerSeries k) s, ⟨s, rfl⟩, ?_⟩
    exact arcToLoopPoints_torusPoints D k s
  exact mul_mem (mul_mem (hlist_mem _) htor_mem) (hlist_mem _)

end KottwitzQuotient

end AlgebraicGeometry.Parahoric
