/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic
public import PaperLib.AlgebraicTopology.ClassifyingSpace.FiniteCyclic
public import PaperLib.RepresentationTheory.Homological.CupProduct.Ring
public import TauCeti.GroupTheory.SpecificGroups.Cyclic.Log
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic

import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PaperLib.RepresentationTheory.Homological.CupProduct.Properties
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Data.Nat.Carry
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Resolution
import TauCeti.RepresentationTheory.Homological.Resolution

/-!
# Even Cohomology Subalgebra, Coefficient Ring Change, and All-Degree Cyclic Cohomology Ring

Graded-ring infrastructure for group cohomology with trivial coefficients:
1. `evenCohomologySubalgebra k G`: commutative subalgebra on even degrees via Koszul sign.
2. `cohomologyCoeffMap σ G n` / `cohomologyRingCoeffMap σ G`: coefficient ring change preserving
   group pullbacks, `trivialCup`, `H1π`, and `H2π`.
3. `barToPeriodicAll`: explicit all-degree comparison `B_•(C) ⟶ P_•(C)` for `C = ⟨g⟩`,
   giving `of (2m) (cyclicGenEven m) = (of 2 cyclicGenTwo)^m`, `cyclicGenOne ⌣ cyclicGenOne = 0`
   when `IsUnit (2 : k)`, and `cyclicGen_eq_π_barToPeriodicAll`.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory Rep groupCohomology
open Rep.FiniteCyclicGroup
open TauCeti (cyclicLog pow_cyclicLog cyclicLog_lt cyclicLog_pow cyclicLog_mul)

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.CyclicCohomologyRing

universe u

/-! ### 1. Even Cohomology Commutative Subalgebra and Coefficient Ring Change -/

section EvenSubalgebra

variable {k G : Type u} [CommRing k] [Group G]

private theorem directSum_eq_sum_support (x : CohomologyRing k G) :
    let _ : ∀ i, DecidableEq (groupCohomology (Rep.trivial k G k) i) := fun _ ↦ Classical.decEq _
    x = ∑ i ∈ x.support,
      DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial k G k) m : Type u)) i (x i) := by
  classical
  exact (DFinsupp.sum_single (f := x)).symm

private theorem directSum_finset_sum_apply {ι : Type*} (s : Finset ι)
    (f : ι → CohomologyRing k G) (n : ℕ) : (∑ i ∈ s, f i) n = ∑ i ∈ s, (f i) n :=
  map_sum (DirectSum.component k ℕ (fun m ↦ (groupCohomology (Rep.trivial k G k) m : Type u)) n)
    f s

variable (k G)

/-- Even-degree subalgebra of `CohomologyRing k G` (`\label{def:sct-ccr-even-coeff}`). -/
@[expose] def evenCohomologySubalgebra : Subalgebra k (CohomologyRing k G) where
  carrier := {x | ∀ n : ℕ, Odd n → x n = 0}
  one_mem' n hn := by
    change (DirectSum.of (fun m ↦ groupCohomology (Rep.trivial k G k) m) 0 _) n = 0
    exact DirectSum.of_eq_of_ne _ _ _ (by rintro rfl; exact Nat.not_odd_zero hn)
  mul_mem' {x y} hx hy n hn := by
    classical
    rw [directSum_eq_sum_support x, directSum_eq_sum_support y, Finset.sum_mul]
    simp only [Finset.mul_sum, directSum_finset_sum_apply]
    refine Finset.sum_eq_zero fun p hp ↦ Finset.sum_eq_zero fun q hq ↦ ?_
    have hp_ev : Even p :=
      Nat.not_odd_iff_even.mp fun ho ↦ (DFinsupp.mem_support_iff.mp hp) (hx p ho)
    have hq_ev : Even q :=
      Nat.not_odd_iff_even.mp fun ho ↦ (DFinsupp.mem_support_iff.mp hq) (hy q ho)
    rw [DirectSum.of_mul_of]
    exact DirectSum.of_eq_of_ne _ _ _
      fun h ↦ (Nat.not_odd_iff_even.mpr (hp_ev.add hq_ev)) (h ▸ hn)
  zero_mem' _ _ := rfl
  add_mem' {x y} hx hy n hn := by simp [hx n hn, hy n hn]
  algebraMap_mem' r n hn := by
    change (DirectSum.of (fun m ↦ groupCohomology (Rep.trivial k G k) m) 0 _) n = 0
    exact DirectSum.of_eq_of_ne _ _ _ (by rintro rfl; exact Nat.not_odd_zero hn)

/-- Commutative ring structure on `evenCohomologySubalgebra k G` via Koszul graded commutativity
(`\label{def:sct-ccr-even-coeff}`). -/
instance instCommRingEvenCohomologySubalgebra : CommRing (evenCohomologySubalgebra k G) :=
  { (inferInstance : Ring (evenCohomologySubalgebra k G)) with
    mul_comm := fun x y ↦ Subtype.ext <| by
      classical
      change (x : CohomologyRing k G) * y = y * x
      rw [directSum_eq_sum_support (x : CohomologyRing k G),
        directSum_eq_sum_support (y : CohomologyRing k G), Finset.sum_mul, Finset.sum_mul]
      simp only [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr rfl fun q hq ↦ ?_
      obtain ⟨r, rfl⟩ : Even p :=
        Nat.not_odd_iff_even.mp fun ho ↦ (DFinsupp.mem_support_iff.mp hp) (y.2 p ho)
      rw [of_mul_of_gradedComm, show (-1 : k) ^ (q * (r + r)) = 1 by
        rw [show q * (r + r) = 2 * (q * r) by ring, pow_mul]; norm_num, one_smul] }

/-- Homogeneous embedding `H^{2n}(G, k) → evenCohomologySubalgebra k G`
(`\label{def:sct-ccr-even-coeff}`). -/
@[expose] def evenOf (n : ℕ) (α : groupCohomology (Rep.trivial k G k) (2 * n)) :
    evenCohomologySubalgebra k G :=
  ⟨DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial k G k) m : Type u)) (2 * n) α,
    fun m hm ↦ DirectSum.of_eq_of_ne _ _ _
      (by rintro rfl; exact (Nat.not_odd_iff_even.mpr (even_two_mul n)) hm)⟩

@[simp] theorem coe_evenOf (n : ℕ) (α : groupCohomology (Rep.trivial k G k) (2 * n)) :
    (evenOf k G n α : CohomologyRing k G) =
      DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial k G k) m : Type u)) (2 * n) α := rfl

/-- Restriction of `cohomologyRingMap φ` to `evenCohomologySubalgebra`
(`\label{def:sct-ccr-even-coeff}`). -/
@[expose] def evenCohomologyRingMap {G' : Type u} [Group G'] (φ : G' →* G) :
    evenCohomologySubalgebra k G →ₐ[k] evenCohomologySubalgebra k G' :=
  ((cohomologyRingMap (k := k) φ).comp (evenCohomologySubalgebra k G).val).codRestrict
    (evenCohomologySubalgebra k G') fun x n hn ↦ by
      classical
      change (cohomologyRingMap (k := k) φ (x : CohomologyRing k G)) n = 0
      rw [directSum_eq_sum_support (x : CohomologyRing k G), map_sum, directSum_finset_sum_apply]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      rw [cohomologyRingMap_of]
      have hp_ev : Even p :=
        Nat.not_odd_iff_even.mp fun ho ↦ (DFinsupp.mem_support_iff.mp hp) (x.2 p ho)
      exact DirectSum.of_eq_of_ne _ _ _ (fun h ↦ (Nat.not_odd_iff_even.mpr hp_ev) (h ▸ hn))

@[simp] theorem evenCohomologyRingMap_evenOf {G' : Type u} [Group G'] (φ : G' →* G) (n : ℕ)
    (α : groupCohomology (Rep.trivial k G k) (2 * n)) :
    evenCohomologyRingMap k G φ (evenOf k G n α) =
      evenOf k G' n (groupCohomology.map φ (𝟙 (Rep.trivial k G' k)) (2 * n) α) :=
  Subtype.ext (cohomologyRingMap_of φ (2 * n) α)

@[simp] theorem evenCohomologyRingMap_id :
    evenCohomologyRingMap k G (MonoidHom.id G) = AlgHom.id k (evenCohomologySubalgebra k G) :=
  AlgHom.ext fun x ↦ Subtype.ext <|
    congrArg (fun f : CohomologyRing k G →ₐ[k] CohomologyRing k G ↦ f x.1)
      (cohomologyRingMap_id (k := k) (G := G))

theorem evenCohomologyRingMap_comp {G' G'' : Type u} [Group G'] [Group G''] (φ : G' →* G)
    (ψ : G'' →* G') : evenCohomologyRingMap k G (φ.comp ψ) =
      (evenCohomologyRingMap k G' ψ).comp (evenCohomologyRingMap k G φ) :=
  AlgHom.ext fun x ↦ Subtype.ext <|
    congrArg (fun f : CohomologyRing k G →ₐ[k] CohomologyRing k G'' ↦ f x.1)
      (cohomologyRingMap_comp (k := k) φ ψ)

end EvenSubalgebra

section CoeffChange

variable {k k' : Type u} [CommRing k] [CommRing k'] (σ : k →+* k')
  (G : Type u) [Group G]

private theorem d_comp_coeffMap (n : ℕ) (f : (Fin n → G) → k) :
    inhomogeneousCochains.d (Rep.trivial k' G k') n (σ ∘ f) =
      σ ∘ inhomogeneousCochains.d (Rep.trivial k G k) n f := by
  funext g
  simp only [inhomogeneousCochains.d_hom_apply, Function.comp_apply,
    Representation.trivial_apply, map_add, map_sum, smul_eq_mul, map_mul,
    map_pow, map_neg, map_one]

private def cocyclesCoeffMap (n : ℕ) :
    (cocycles (Rep.trivial k G k) n : Type u) →+
      (cocycles (Rep.trivial k' G k') n : Type u) where
  toFun c := cocyclesMk (σ ∘ iCocycles (Rep.trivial k G k) n c) (by
    rw [d_comp_coeffMap]
    have hc : inhomogeneousCochains.d (Rep.trivial k G k) n
        (iCocycles (Rep.trivial k G k) n c) = 0 := by
      rw [← inhomogeneousCochains.d_def]
      exact (inhomogeneousCochains _).moduleCat_d_iCycles_apply n (n + 1) c
    rw [hc]; funext _; exact map_zero σ)
  map_zero' := (inhomogeneousCochains (Rep.trivial k' G k')).moduleCat_iCycles_injective n <| by
    change iCocycles (Rep.trivial k' G k') n _ = iCocycles (Rep.trivial k' G k') n 0
    rw [iCocycles_mk, map_zero, map_zero]; funext _; exact map_zero σ
  map_add' c₁ c₂ :=
    (inhomogeneousCochains (Rep.trivial k' G k')).moduleCat_iCycles_injective n <| by
      change iCocycles (Rep.trivial k' G k') n _ = iCocycles (Rep.trivial k' G k') n (_ + _)
      rw [iCocycles_mk, map_add, map_add, iCocycles_mk, iCocycles_mk]
      funext g; simp only [Function.comp_apply, map_add, Pi.add_apply]

private theorem iCocycles_cocyclesCoeffMap (n : ℕ) (c : cocycles (Rep.trivial k G k) n) :
    iCocycles (Rep.trivial k' G k') n (cocyclesCoeffMap σ G n c) =
      σ ∘ iCocycles (Rep.trivial k G k) n c := by
  dsimp [cocyclesCoeffMap]; exact iCocycles_mk _ _

private theorem cocyclesCoeffMap_ker_le (n : ℕ) :
    (π (Rep.trivial k G k) n).hom.toAddMonoidHom.ker ≤
      ((π (Rep.trivial k' G k') n).hom.toAddMonoidHom.comp (cocyclesCoeffMap σ G n)).ker := by
  intro c hc
  rw [AddMonoidHom.mem_ker] at hc ⊢
  change π (Rep.trivial k' G k') n (cocyclesCoeffMap σ G n c) = 0
  cases n with
  | zero =>
    have hprev : (ComplexShape.up ℕ).prev 0 = (ComplexShape.up ℕ).prev 0 := rfl
    obtain ⟨u, hu⟩ :=
      ((inhomogeneousCochains (Rep.trivial k G k)).moduleCat_homologyπ_eq_zero_iff hprev c).mp hc
    rw [(inhomogeneousCochains (Rep.trivial k' G k')).moduleCat_homologyπ_eq_zero_iff hprev]
    have h0 : (inhomogeneousCochains (Rep.trivial k G k)).d ((ComplexShape.up ℕ).prev 0) 0 = 0 :=
      (inhomogeneousCochains _).shape _ _ (by simp)
    have hc0 : iCocycles (Rep.trivial k G k) 0 c = 0 := by
      have hi := congrArg (iCocycles (Rep.trivial k G k) 0) hu.symm
      rwa [← ConcreteCategory.comp_apply, HomologicalComplex.toCycles_i, h0] at hi
    refine ⟨0, (inhomogeneousCochains (Rep.trivial k' G k')).moduleCat_iCycles_injective 0 ?_⟩
    change iCocycles (Rep.trivial k' G k') 0 _ = iCocycles (Rep.trivial k' G k') 0 _
    rw [map_zero, map_zero, iCocycles_cocyclesCoeffMap, hc0]; funext _; exact (map_zero σ).symm
  | succ m =>
    have hm : (ComplexShape.up ℕ).prev (m + 1) = m := CochainComplex.prev_nat_succ m
    obtain ⟨u, hu⟩ :=
      ((inhomogeneousCochains (Rep.trivial k G k)).moduleCat_homologyπ_eq_zero_iff hm c).mp hc
    rw [(inhomogeneousCochains (Rep.trivial k' G k')).moduleCat_homologyπ_eq_zero_iff hm]
    refine ⟨σ ∘ (u : (Fin m → G) → k),
      (inhomogeneousCochains (Rep.trivial k' G k')).moduleCat_iCycles_injective (m + 1) ?_⟩
    have hi := congrArg (iCocycles (Rep.trivial k G k) (m + 1)) hu
    rw [← ConcreteCategory.comp_apply, HomologicalComplex.toCycles_i] at hi
    rw [← ConcreteCategory.comp_apply, HomologicalComplex.toCycles_i]
    change (inhomogeneousCochains (Rep.trivial k' G k')).d m (m + 1) (σ ∘ u) =
      iCocycles (Rep.trivial k' G k') (m + 1) (cocyclesCoeffMap σ G (m + 1) c)
    rw [iCocycles_cocyclesCoeffMap, ← hi, inhomogeneousCochains.d_def,
      inhomogeneousCochains.d_def]
    exact d_comp_coeffMap σ G m u

/-- Additive pushforward `H^n(G, k) →+ H^n(G, k')` from `σ : k →+* k'`
(`\label{def:sct-ccr-even-coeff}`). -/
def cohomologyCoeffMap (n : ℕ) :
    groupCohomology (Rep.trivial k G k) n →+ groupCohomology (Rep.trivial k' G k') n :=
  AddMonoidHom.liftOfSurjective (π (Rep.trivial k G k) n).hom.toAddMonoidHom
    ((inhomogeneousCochains (Rep.trivial k G k)).moduleCat_homologyπ_surjective n)
    ⟨(π (Rep.trivial k' G k') n).hom.toAddMonoidHom.comp (cocyclesCoeffMap σ G n),
      cocyclesCoeffMap_ker_le σ G n⟩

private theorem cohomologyCoeffMap_π (n : ℕ) (c : cocycles (Rep.trivial k G k) n) :
    cohomologyCoeffMap σ G n (π (Rep.trivial k G k) n c) =
      π (Rep.trivial k' G k') n (cocyclesCoeffMap σ G n c) :=
  AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ c

/-- `cohomologyCoeffMap` respects `σ`-semilinear scalar multiplication
(`\label{thm:sct-ccr-even-coeff}`). -/
theorem cohomologyCoeffMap_smul (n : ℕ) (r : k) (α : groupCohomology (Rep.trivial k G k) n) :
    cohomologyCoeffMap σ G n (r • α) = σ r • cohomologyCoeffMap σ G n α := by
  obtain ⟨c, rfl⟩ :=
    (inhomogeneousCochains (Rep.trivial k G k)).moduleCat_homologyπ_surjective n α
  change cohomologyCoeffMap σ G n (r • π (Rep.trivial k G k) n c) =
    σ r • cohomologyCoeffMap σ G n (π (Rep.trivial k G k) n c)
  rw [← map_smul, cohomologyCoeffMap_π, cohomologyCoeffMap_π, ← map_smul]; congr 1
  apply (inhomogeneousCochains (Rep.trivial k' G k')).moduleCat_iCycles_injective n
  change iCocycles (Rep.trivial k' G k') n _ = iCocycles (Rep.trivial k' G k') n _
  rw [iCocycles_cocyclesCoeffMap, map_smul, map_smul, iCocycles_cocyclesCoeffMap]
  funext g; simp [smul_eq_mul, map_mul]

/-- `cohomologyCoeffMap` commutes with change-of-group pullbacks `groupCohomology.map φ`
(`\label{thm:sct-ccr-even-coeff}`). -/
theorem cohomologyCoeffMap_map {G' : Type u} [Group G'] (φ : G' →* G) (n : ℕ)
    (α : groupCohomology (Rep.trivial k G k) n) :
    cohomologyCoeffMap σ G' n (groupCohomology.map φ (𝟙 (Rep.trivial k G' k)) n α) =
      groupCohomology.map φ (𝟙 (Rep.trivial k' G' k')) n (cohomologyCoeffMap σ G n α) := by
  obtain ⟨c, rfl⟩ :=
    (inhomogeneousCochains (Rep.trivial k G k)).moduleCat_homologyπ_surjective n α
  have h1 := π_map_apply φ
    (𝟙 (Rep.trivial k G' k) : Rep.res φ (Rep.trivial k G k) ⟶ Rep.trivial k G' k) n c
  have h2 := π_map_apply φ
    (𝟙 (Rep.trivial k' G' k') : Rep.res φ (Rep.trivial k' G k') ⟶ Rep.trivial k' G' k') n
    (cocyclesCoeffMap σ G n c)
  change cohomologyCoeffMap σ G' n
      (groupCohomology.map φ
        (𝟙 (Rep.trivial k G' k) : Rep.res φ (Rep.trivial k G k) ⟶ Rep.trivial k G' k) n
        (π (Rep.trivial k G k) n c)) =
    groupCohomology.map φ
      (𝟙 (Rep.trivial k' G' k') : Rep.res φ (Rep.trivial k' G k') ⟶ Rep.trivial k' G' k') n
      (cohomologyCoeffMap σ G n (π (Rep.trivial k G k) n c))
  rw [h1, cohomologyCoeffMap_π, cohomologyCoeffMap_π, h2]; congr 1
  apply (inhomogeneousCochains (Rep.trivial k' G' k')).moduleCat_iCycles_injective n
  change iCocycles (Rep.trivial k' G' k') n _ = iCocycles (Rep.trivial k' G' k') n _
  rw [iCocycles_cocyclesCoeffMap,
    (inhomogeneousCochains (Rep.trivial k G k)).moduleCat_iCycles_cyclesMap_apply n,
    (inhomogeneousCochains (Rep.trivial k' G k')).moduleCat_iCycles_cyclesMap_apply n,
    iCocycles_cocyclesCoeffMap]; rfl

private theorem cochainCupWith_trivial_lid {R H : Type u} [CommRing R] [Group H]
    {p q r : ℕ} (hpq : p + q = r) (f : (Fin p → H) → R) (g : (Fin q → H) → R)
    (x : Fin r → H) :
    cochainCupWith (M := Rep.trivial R H R) (N := Rep.trivial R H R) (P := Rep.trivial R H R)
      (λ_ (Rep.trivial R H R)).hom p q r hpq f g x =
      f (fun i ↦ x ⟨i.val, by omega⟩) * g (fun j ↦ x ⟨p + j.val, by omega⟩) := by
  have hp : ∀ (n : ℕ) (a : R),
      prefixProd n (⇑(Representation.trivial R H R) ∘ x) a = a := by
    intro n a; induction n with
    | zero => rw [prefixProd_zero]; rfl
    | succ n ih => rw [prefixProd_def]; dsimp only; split_ifs <;> simp [mul_apply_eq_comp, ih]
  simp [cochainCupWith_apply, cochainCup_apply, Rep.hom_hom_leftUnitor, smul_eq_mul, hp]

/-- `cohomologyCoeffMap` preserves `trivialCup` (`\label{thm:sct-ccr-even-coeff}`). -/
theorem cohomologyCoeffMap_trivialCup (p q r : ℕ) (hpq : p + q = r)
    (α : groupCohomology (Rep.trivial k G k) p) (β : groupCohomology (Rep.trivial k G k) q) :
    cohomologyCoeffMap σ G r (trivialCup k G p q r hpq α β) =
      trivialCup k' G p q r hpq (cohomologyCoeffMap σ G p α) (cohomologyCoeffMap σ G q β) := by
  obtain ⟨a, rfl⟩ :=
    (inhomogeneousCochains (Rep.trivial k G k)).moduleCat_homologyπ_surjective p α
  obtain ⟨b, rfl⟩ :=
    (inhomogeneousCochains (Rep.trivial k G k)).moduleCat_homologyπ_surjective q β
  change cohomologyCoeffMap σ G r (trivialCup k G p q r hpq (π _ p a) (π _ q b)) =
    trivialCup k' G p q r hpq (cohomologyCoeffMap σ G p (π _ p a))
      (cohomologyCoeffMap σ G q (π _ q b))
  rw [cohomologyCoeffMap_π, cohomologyCoeffMap_π, trivialCup_def, trivialCup_def,
    cupWith_π_π, cupWith_π_π, cohomologyCoeffMap_π]; congr 1
  apply (inhomogeneousCochains (Rep.trivial k' G k')).moduleCat_iCycles_injective r
  change iCocycles (Rep.trivial k' G k') r _ = iCocycles (Rep.trivial k' G k') r _
  rw [iCocycles_cocyclesCoeffMap, iCocycles_mk, iCocycles_mk]; funext g
  rw [Function.comp_apply, cochainCupWith_trivial_lid, cochainCupWith_trivial_lid,
    iCocycles_cocyclesCoeffMap, iCocycles_cocyclesCoeffMap, map_mul]; rfl

private theorem H0IsoOfIsTrivial_inv_one (R : Type u) [CommRing R] :
    (H0IsoOfIsTrivial (Rep.trivial R G R)).inv (1 : R) =
      π (Rep.trivial R G R) 0 (cocyclesMk (fun _ ↦ (1 : R)) (by
        funext g; change _ = (0 : R); simp [inhomogeneousCochains.d_hom_apply])) := by
  let c : cocycles (Rep.trivial R G R) 0 := cocyclesMk (fun _ ↦ (1 : R)) (by
    funext g; change _ = (0 : R); simp [inhomogeneousCochains.d_hom_apply])
  apply (ModuleCat.mono_iff_injective (H0IsoOfIsTrivial (Rep.trivial R G R)).hom).1 inferInstance
  rw [Iso.inv_hom_id_apply]
  have hp := ConcreteCategory.congr_hom (π_comp_H0IsoOfIsTrivial_hom (Rep.trivial R G R)) c
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hp
  rw [hp]; change 1 = iCocycles (Rep.trivial R G R) 0 c default; rw [iCocycles_mk]

/-- `cohomologyCoeffMap` preserves the degree-`0` unit (`\label{thm:sct-ccr-even-coeff}`). -/
theorem cohomologyCoeffMap_one :
    cohomologyCoeffMap σ G 0 ((H0IsoOfIsTrivial (Rep.trivial k G k)).inv (1 : k)) =
      (H0IsoOfIsTrivial (Rep.trivial k' G k')).inv (1 : k') := by
  rw [H0IsoOfIsTrivial_inv_one G k, H0IsoOfIsTrivial_inv_one G k', cohomologyCoeffMap_π]; congr 1
  apply (inhomogeneousCochains (Rep.trivial k' G k')).moduleCat_iCycles_injective 0
  change iCocycles (Rep.trivial k' G k') 0 _ = iCocycles (Rep.trivial k' G k') 0 _
  rw [iCocycles_cocyclesCoeffMap, iCocycles_mk, iCocycles_mk]; funext _; exact map_one σ

/-- Ring hom `CohomologyRing k G →+* CohomologyRing k' G` from `σ : k →+* k'`
(`\label{def:sct-ccr-even-coeff}`). -/
@[expose] def cohomologyRingCoeffMap : CohomologyRing k G →+* CohomologyRing k' G :=
  DirectSum.toSemiring
    (fun n ↦ (DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial k' G k') m : Type u)) n).comp
      (cohomologyCoeffMap σ G n))
    (by
      change DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial k' G k') m : Type u)) 0
        (cohomologyCoeffMap σ G 0 ((H0IsoOfIsTrivial (Rep.trivial k G k)).inv 1)) = 1
      rw [cohomologyCoeffMap_one]; rfl)
    (fun {p q} α β ↦ by
      change DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial k' G k') m : Type u)) (p + q)
          (cohomologyCoeffMap σ G (p + q) (trivialCup k G p q (p + q) rfl α β)) =
        DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial k' G k') m : Type u)) p _ *
          DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial k' G k') m : Type u)) q _
      rw [DirectSum.of_mul_of, cohomologyCoeffMap_trivialCup]; rfl)

@[simp] theorem cohomologyRingCoeffMap_of (n : ℕ) (α : groupCohomology (Rep.trivial k G k) n) :
    cohomologyRingCoeffMap σ G
        (DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial k G k) m : Type u)) n α) =
      DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial k' G k') m : Type u)) n
        (cohomologyCoeffMap σ G n α) :=
  DirectSum.toSemiring_of
    (A := fun m ↦ (groupCohomology (Rep.trivial k G k) m : Type u)) _ _ _ n α

/-- `cohomologyRingCoeffMap` commutes with `cohomologyRingMap φ`
(`\label{thm:sct-ccr-even-coeff}`). -/
theorem cohomologyRingCoeffMap_comp_cohomologyRingMap {G' : Type u} [Group G'] (φ : G' →* G)
    (x : CohomologyRing k G) :
    cohomologyRingCoeffMap σ G' (cohomologyRingMap (k := k) φ x) =
      cohomologyRingMap (k := k') φ (cohomologyRingCoeffMap σ G x) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of n α => simp [cohomologyCoeffMap_map]
  | add _ _ h₁ h₂ => simp [h₁, h₂]

/-- Functoriality of `cohomologyCoeffMap` (`\label{thm:sct-ccr-even-coeff}`). -/
theorem cohomologyCoeffMap_comp {k'' : Type u} [CommRing k''] (τ : k' →+* k'') (n : ℕ)
    (α : groupCohomology (Rep.trivial k G k) n) :
    cohomologyCoeffMap (τ.comp σ) G n α =
      cohomologyCoeffMap τ G n (cohomologyCoeffMap σ G n α) := by
  obtain ⟨c, rfl⟩ :=
    (inhomogeneousCochains (Rep.trivial k G k)).moduleCat_homologyπ_surjective n α
  change cohomologyCoeffMap (τ.comp σ) G n (π _ n c) =
    cohomologyCoeffMap τ G n (cohomologyCoeffMap σ G n (π _ n c))
  rw [cohomologyCoeffMap_π, cohomologyCoeffMap_π, cohomologyCoeffMap_π]; congr 1
  apply (inhomogeneousCochains (Rep.trivial k'' G k'')).moduleCat_iCycles_injective n
  change iCocycles _ n _ = iCocycles _ n _
  rw [iCocycles_cocyclesCoeffMap, iCocycles_cocyclesCoeffMap, iCocycles_cocyclesCoeffMap]; rfl

/-- `cohomologyCoeffMap` preserves `H2π` (`\label{thm:sct-ccr-even-coeff}`). -/
theorem cohomologyCoeffMap_H2π (c : cocycles₂ (Rep.trivial k G k))
    (c' : cocycles₂ (Rep.trivial k' G k')) (hc : ∀ p, c' p = σ (c p)) :
    cohomologyCoeffMap σ G 2 (H2π (Rep.trivial k G k) c) = H2π (Rep.trivial k' G k') c' := by
  change cohomologyCoeffMap σ G 2 (π _ 2 ((isoCocycles₂ _).inv c)) =
    π _ 2 ((isoCocycles₂ _).inv c')
  rw [cohomologyCoeffMap_π]; congr 1
  apply (inhomogeneousCochains (Rep.trivial k' G k')).moduleCat_iCycles_injective 2
  change iCocycles _ 2 _ = iCocycles _ 2 _; rw [iCocycles_cocyclesCoeffMap]; funext g
  have hi : ∀ (R : Type u) [CommRing R] (d : cocycles₂ (Rep.trivial R G R)),
      iCocycles (Rep.trivial R G R) 2 ((isoCocycles₂ _).inv d) g = d (g 0, g 1) :=
    fun R _ d ↦ by rw [← cocyclesMk₂_eq, iCocycles_mk]; simp [cochainsIso₂]
  rw [Function.comp_apply, hi k c, hi k' c', hc]

/-- `cohomologyCoeffMap` preserves `H1π` (`\label{thm:sct-ccr-even-coeff}`). -/
theorem cohomologyCoeffMap_H1π (c : cocycles₁ (Rep.trivial k G k))
    (c' : cocycles₁ (Rep.trivial k' G k')) (hc : ∀ x, c' x = σ (c x)) :
    cohomologyCoeffMap σ G 1 (H1π (Rep.trivial k G k) c) = H1π (Rep.trivial k' G k') c' := by
  change cohomologyCoeffMap σ G 1 (π _ 1 ((isoCocycles₁ _).inv c)) =
    π _ 1 ((isoCocycles₁ _).inv c')
  rw [cohomologyCoeffMap_π]; congr 1
  apply (inhomogeneousCochains (Rep.trivial k' G k')).moduleCat_iCycles_injective 1
  change iCocycles _ 1 _ = iCocycles _ 1 _; rw [iCocycles_cocyclesCoeffMap]; funext g
  have hi : ∀ (R : Type u) [CommRing R] (d : cocycles₁ (Rep.trivial R G R)),
      iCocycles (Rep.trivial R G R) 1 ((isoCocycles₁ _).inv d) g = d (g 0) :=
    fun R _ d ↦ by rw [← cocyclesMk₁_eq, iCocycles_mk]; simp [cochainsIso₁]
  rw [Function.comp_apply, hi k c, hi k' c', hc]

end CoeffChange

/-! ### 2. All-Degree Periodic Comparison and Cyclic Cohomology Ring -/

section CyclicRing

variable (k : Type u) {C : Type u} [CommRing k] [CommGroup C] [Fintype C]
  (g : C) (hg : ∀ x, x ∈ Subgroup.zpowers g)

/-- The `1`-cochain `(x ↦ cyclicLog x)` in `k` (`\label{def:sct-ccr-cyclic}`). -/
@[expose] def cyclicLogCochain : (Fin 1 → C) → k :=
  fun x ↦ (cyclicLog g hg (x 0) : k)

/-- The elementary carry `2`-cochain `(x₀, x₁) ↦ 1` if `L(x₀) + L(x₁) ≥ |C|` else `0`
(`\label{def:sct-ccr-cyclic}`). -/
@[expose] def carryCochain1 : (Fin 2 → C) → k :=
  fun x ↦ if orderOf g ≤ cyclicLog g hg (x 0) + cyclicLog g hg (x 1) then 1 else 0

theorem d_carryCochain1_eq_zero :
    inhomogeneousCochains.d (Rep.trivial k C k) 2 (carryCochain1 k g hg) = 0 := by
  funext x
  change inhomogeneousCochains.d (Rep.trivial k C k) 2 (carryCochain1 k g hg) x = (0 : k)
  simp only [inhomogeneousCochains.d_hom_apply, Representation.trivial_apply, carryCochain1]
  rw [Fin.sum_univ_three]
  have hc0 : Fin.contractNth 0 (· * ·) x = ![x 0 * x 1, x 2] := by funext i; fin_cases i <;> rfl
  have hc1 : Fin.contractNth 1 (· * ·) x = ![x 0, x 1 * x 2] := by funext i; fin_cases i <;> rfl
  have hc2 : Fin.contractNth 2 (· * ·) x = ![x 0, x 1] := by funext i; fin_cases i <;> rfl
  rw [hc0, hc1, hc2]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, cyclicLog_mul, smul_eq_mul]
  have h := Nat.carry_add_carry (cyclicLog_lt g hg (x 0)) (cyclicLog_lt g hg (x 1))
    (cyclicLog_lt g hg (x 2))
  let a := cyclicLog g hg (x 0); let b := cyclicLog g hg (x 1); let c := cyclicLog g hg (x 2)
  change (if orderOf g ≤ (a + b) % orderOf g + c then 1 else 0) +
      (if orderOf g ≤ a + b then 1 else 0) = (if orderOf g ≤ b + c then 1 else 0) +
      (if orderOf g ≤ a + (b + c) % orderOf g then 1 else 0) at h
  change (if orderOf g ≤ b + c then (1 : k) else 0) +
    (((-1 : k) ^ (0 + 1) * (if orderOf g ≤ (a + b) % orderOf g + c then 1 else 0) +
      (-1 : k) ^ (1 + 1) * (if orderOf g ≤ a + (b + c) % orderOf g then 1 else 0)) +
      (-1 : k) ^ (2 + 1) * (if orderOf g ≤ a + b then 1 else 0)) = 0
  split_ifs at h ⊢ <;> (try omega) <;> ring

/-- Iterated `m`-fold cup power of the carry `2`-cochain in degree `2 * m`
(`\label{def:sct-ccr-cyclic}`). -/
@[expose] def carryProd : (m : ℕ) → (Fin (2 * m) → C) → k
  | 0 => fun _ ↦ 1
  | m + 1 =>
    cochainCupWith (M := Rep.trivial k C k) (N := Rep.trivial k C k) (P := Rep.trivial k C k)
      (λ_ (Rep.trivial k C k)).hom 2 (2 * m) (2 * (m + 1)) (by omega)
      (carryCochain1 k g hg) (carryProd m)

@[simp] theorem carryProd_zero (v : Fin (2 * 0) → C) : carryProd k g hg 0 v = 1 := rfl

private theorem carryProd_succ_apply (m : ℕ) (x : Fin (2 * (m + 1)) → C) :
    carryProd k g hg (m + 1) x =
      carryCochain1 k g hg (fun i : Fin 2 ↦ x ⟨i.val, by omega⟩) *
        carryProd k g hg m (fun j : Fin (2 * m) ↦ x ⟨2 + j.val, by omega⟩) :=
  cochainCupWith_trivial_lid _ _ _ x

theorem d_carryProd_eq_zero (m : ℕ) :
    inhomogeneousCochains.d (Rep.trivial k C k) (2 * m) (carryProd k g hg m) = 0 := by
  induction m with
  | zero => funext _; change _ = (0 : k); simp [carryProd, inhomogeneousCochains.d_hom_apply]
  | succ m ih =>
    rw [carryProd, d_cochainCupWith, d_carryCochain1_eq_zero, ih,
      LinearMap.map_zero₂, map_zero, smul_zero, add_zero]

/-- Partial geometric sum `1 + g + ⋯ + g^{t - 1}` in `MonoidAlgebra k C`
(`\label{def:sct-ccr-cyclic}`). -/
abbrev geomSumMA (t : ℕ) : MonoidAlgebra k C :=
  ∑ l ∈ Finset.range t, MonoidAlgebra.single (g ^ l) 1

omit [Fintype C] in
theorem applyAsHom_sub_geomSumMA [Finite C] (x : C) :
    (applyAsHom (leftRegular k C) g - 𝟙 (leftRegular k C)).hom
        (geomSumMA k g (cyclicLog g hg x)) =
      MonoidAlgebra.single x 1 - MonoidAlgebra.single 1 1 := by
  simp only [sub_hom, Representation.IntertwiningMap.coe_sub, Pi.sub_apply, Rep.hom_id,
    Representation.IntertwiningMap.id_apply, map_sum]
  have hρ (l : ℕ) : (applyAsHom (leftRegular k C) g).hom (MonoidAlgebra.single (g ^ l) 1) =
      MonoidAlgebra.single (g ^ (l + 1)) 1 :=
    (Representation.ofMulAction_single (k := k) g (g ^ l) (1 : k)).trans
      (by rw [smul_eq_mul, pow_succ'])
  simp_rw [hρ]
  rw [Finset.sum_range_sub (fun l ↦ MonoidAlgebra.single (g ^ l) (1 : k)),
    pow_cyclicLog, pow_zero]

private theorem geomSumMA_mul_sub (x y : C) :
    (leftRegular k C).ρ x (geomSumMA k g (cyclicLog g hg y)) -
        geomSumMA k g (cyclicLog g hg (x * y)) + geomSumMA k g (cyclicLog g hg x) =
      (if orderOf g ≤ cyclicLog g hg x + cyclicLog g hg y then
        ∑ c : C, MonoidAlgebra.single c (1 : k) else 0) := by
  set i := cyclicLog g hg x; set j := cyclicLog g hg y
  have hi : i < orderOf g := cyclicLog_lt g hg x; have hj : j < orderOf g := cyclicLog_lt g hg y
  have hx : x = g ^ i := (pow_cyclicLog g hg x).symm
  have hρ : (leftRegular k C).ρ x (geomSumMA k g j) =
      ∑ l ∈ Finset.range j, MonoidAlgebra.single (g ^ (i + l)) (1 : k) := by
    rw [map_sum]; refine Finset.sum_congr rfl fun l _ ↦
      (Representation.ofMulAction_single (k := k) x (g ^ l) (1 : k)).trans
        (by rw [smul_eq_mul, hx, pow_add])
  have hadd : geomSumMA k g (i + j) =
      geomSumMA k g i + ∑ l ∈ Finset.range j, MonoidAlgebra.single (g ^ (i + l)) (1 : k) :=
    Finset.sum_range_add (fun l ↦ MonoidAlgebra.single (g ^ l) (1 : k)) i j
  rw [hρ, cyclicLog_mul]
  have hsub : geomSumMA k g (i + j) - geomSumMA k g ((i + j) % orderOf g) =
      if orderOf g ≤ i + j then ∑ c : C, MonoidAlgebra.single c (1 : k) else 0 := by
    split_ifs with h
    · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le h
      rw [hr, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega), geomSumMA, Finset.sum_range_add]
      simp only [pow_add, pow_orderOf_eq_one, one_mul, add_sub_cancel_right]
      refine Finset.sum_nbij' (fun l ↦ g ^ l) (cyclicLog g hg) (fun _ _ ↦ Finset.mem_univ _)
        (fun c _ ↦ Finset.mem_range.2 (cyclicLog_lt g hg c)) (fun l hl ↦ by
          rw [cyclicLog_pow, Nat.mod_eq_of_lt (Finset.mem_range.1 hl)])
        (fun c _ ↦ pow_cyclicLog g hg c) (fun _ _ ↦ rfl)
    · rw [Nat.mod_eq_of_lt (not_le.1 h), sub_self]
  rw [← hsub, hadd]; abel

/-- Degree-`n` component of `barToPeriodicAll` (`\label{def:sct-ccr-cyclic}`). -/
@[expose] def barToPeriodicAllF : (n : ℕ) → free k C (Fin n → C) ⟶ leftRegular k C
  | n =>
    if h : Even n then
      freeLift k C (leftRegular k C) fun x ↦
        carryProd k g hg (n / 2)
          (x ∘ Fin.cast (by rcases h with ⟨m, rfl⟩; omega)) • MonoidAlgebra.single 1 1
    else
      freeLift k C (leftRegular k C) fun x ↦
        carryProd k g hg (n / 2)
          (fun i ↦ x ⟨i.val + 1, by
            rcases Nat.not_even_iff_odd.mp h with ⟨m, rfl⟩; omega⟩) •
          geomSumMA k g (cyclicLog g hg
            (x ⟨0, by rcases Nat.not_even_iff_odd.mp h with ⟨m, rfl⟩; omega⟩))

theorem barToPeriodicAllF_even (m : ℕ) (x : Fin (2 * m) → C) :
    (barToPeriodicAllF k g hg (2 * m)).hom (Finsupp.single x (MonoidAlgebra.single 1 1)) =
      carryProd k g hg m x • MonoidAlgebra.single 1 1 := by
  simp only [barToPeriodicAllF, dite_eq_left (even_two_mul m), Rep.hom_ofHom,
    Representation.freeLift_single_single, one_smul, map_one, one_apply_eq_self]
  have hcast : ∀ (a : ℕ) (h : 2 * a = 2 * m) (f : Fin (2 * m) → C),
      carryProd k g hg a (f ∘ Fin.cast h) = carryProd k g hg m f := fun a h f ↦ by
    obtain rfl : a = m := by omega
    rfl
  rw [hcast (2 * m / 2) (by omega)]

theorem barToPeriodicAllF_odd (m : ℕ) (x : Fin (2 * m + 1) → C) :
    (barToPeriodicAllF k g hg (2 * m + 1)).hom (Finsupp.single x (MonoidAlgebra.single 1 1)) =
      carryProd k g hg m (fun i ↦ x i.succ) • geomSumMA k g (cyclicLog g hg (x 0)) := by
  have hodd : ¬ Even (2 * m + 1) := Nat.not_even_iff_odd.mpr ⟨m, rfl⟩
  simp only [barToPeriodicAllF, dite_eq_right hodd, Rep.hom_ofHom,
    Representation.freeLift_single_single, one_smul, map_one, one_apply_eq_self]
  have hcast : ∀ (a : ℕ) (h : a = m),
      carryProd k g hg a (fun i : Fin (2 * a) ↦ x ⟨i.val + 1, by omega⟩) =
        carryProd k g hg m (fun i ↦ x i.succ) := by rintro a rfl; rfl
  rw [hcast _ (by omega)]; rfl

private theorem barToPeriodicAllF_comm_odd (m : ℕ) :
    barToPeriodicAllF k g hg (2 * m + 1) ≫
        (applyAsHom (leftRegular k C) g - 𝟙 (leftRegular k C)) =
      Rep.barComplex.d k C (2 * m) ≫ barToPeriodicAllF k g hg (2 * m) := by
  refine free_ext _ _ _ _ _ fun x ↦ ?_
  rw [Rep.hom_comp, Rep.hom_comp, Representation.IntertwiningMap.comp_apply,
    Representation.IntertwiningMap.comp_apply, barToPeriodicAllF_odd, map_smul,
    applyAsHom_sub_geomSumMA, Rep.barComplex.d_single, map_add, map_sum]
  have hfirst : (barToPeriodicAllF k g hg (2 * m)).hom
      (Finsupp.single (fun i ↦ x i.succ) (MonoidAlgebra.single (x 0) 1)) =
      carryProd k g hg m (fun i ↦ x i.succ) • MonoidAlgebra.single (x 0) 1 := by
    have hs : Finsupp.single (fun i ↦ x i.succ) (MonoidAlgebra.single (x 0) (1 : k)) =
        (free k C (Fin (2 * m) → C)).ρ (x 0)
          (Finsupp.single (fun i ↦ x i.succ) (MonoidAlgebra.single 1 1)) := by
      simp [Rep.free, Representation.ofMulAction_single]
    rw [hs, Rep.hom_comm_apply, barToPeriodicAllF_even, map_smul]
    exact congrArg (_ • ·)
      ((Representation.ofMulAction_single (k := k) (x 0) 1 1).trans (by simp))
  have htail (j : Fin (2 * m + 1)) : (barToPeriodicAllF k g hg (2 * m)).hom
      (Finsupp.single (j.contractNth (· * ·) x)
        (MonoidAlgebra.single 1 ((-1 : k) ^ (j.val + 1)))) =
      ((-1 : k) ^ (j.val + 1) * carryProd k g hg m (j.contractNth (· * ·) x)) •
        MonoidAlgebra.single 1 1 := by
    have hs : Finsupp.single (j.contractNth (· * ·) x)
          (MonoidAlgebra.single 1 ((-1 : k) ^ (j.val + 1))) =
        (-1 : k) ^ (j.val + 1) • Finsupp.single (j.contractNth (· * ·) x)
          (MonoidAlgebra.single (1 : C) (1 : k)) := by
      rw [Finsupp.smul_single, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [hs, map_smul, barToPeriodicAllF_even, smul_smul]
  rw [hfirst, Finset.sum_congr rfl fun j _ ↦ htail j, ← Finset.sum_smul]
  have hd := congrFun (d_carryProd_eq_zero k g hg m) x
  simp only [inhomogeneousCochains.d_hom_apply, Representation.trivial_apply, smul_eq_mul] at hd
  rw [eq_neg_of_add_eq_zero_right hd, neg_smul, smul_sub, sub_eq_add_neg]

private theorem barToPeriodicAllF_comm_even (m : ℕ) :
    barToPeriodicAllF k g hg (2 * m + 2) ≫ (leftRegular k C).norm.asHom =
      Rep.barComplex.d k C (2 * m + 1) ≫ barToPeriodicAllF k g hg (2 * m + 1) := by
  refine free_ext _ _ _ _ _ fun x ↦ ?_
  rw [Rep.hom_comp, Rep.hom_comp, Representation.IntertwiningMap.comp_apply,
    Representation.IntertwiningMap.comp_apply]
  have hL : (barToPeriodicAllF k g hg (2 * m + 2)).hom
      (Finsupp.single x (MonoidAlgebra.single 1 1)) =
      carryProd k g hg (m + 1) x • MonoidAlgebra.single 1 1 :=
    barToPeriodicAllF_even k g hg (m + 1) x
  rw [hL, map_smul]
  have hN : (leftRegular k C).norm.asHom.hom (MonoidAlgebra.single 1 1) =
      ∑ c : C, MonoidAlgebra.single c (1 : k) := by
    rw [Rep.norm_apply]; simp [Representation.norm, Representation.ofMulAction_single]
  rw [hN, carryProd_succ_apply, Rep.barComplex.d_single, map_add, map_sum, Fin.sum_univ_succ]
  let tail2 : Fin (2 * m) → C := fun j ↦ x ⟨2 + j.val, by omega⟩
  have hfront : (barToPeriodicAllF k g hg (2 * m + 1)).hom
      (Finsupp.single (fun i ↦ x i.succ) (MonoidAlgebra.single (x 0) 1)) =
      carryProd k g hg m tail2 •
        (leftRegular k C).ρ (x 0) (geomSumMA k g (cyclicLog g hg (x 1))) := by
    have hs : Finsupp.single (fun i ↦ x i.succ) (MonoidAlgebra.single (x 0) (1 : k)) =
        (free k C (Fin (2 * m + 1) → C)).ρ (x 0)
          (Finsupp.single (fun i ↦ x i.succ) (MonoidAlgebra.single 1 1)) := by
      simp [Rep.free, Representation.ofMulAction_single]
    rw [hs, Rep.hom_comm_apply, barToPeriodicAllF_odd, map_smul]
    congr 1; congr 1; funext i; congr 1; ext; dsimp; omega
  have hj0 : (barToPeriodicAllF k g hg (2 * m + 1)).hom
      (Finsupp.single (Fin.contractNth 0 (· * ·) x)
        (MonoidAlgebra.single 1 ((-1 : k) ^ (0 + 1)))) =
      -(carryProd k g hg m tail2 • geomSumMA k g (cyclicLog g hg (x 0 * x 1))) := by
    have hs : Finsupp.single (Fin.contractNth 0 (· * ·) x)
          (MonoidAlgebra.single 1 ((-1 : k) ^ (0 + 1))) =
        (-1 : k) • Finsupp.single (Fin.contractNth 0 (· * ·) x)
          (MonoidAlgebra.single (1 : C) (1 : k)) := by
      rw [Finsupp.smul_single, MonoidAlgebra.smul_single, smul_eq_mul, mul_one, zero_add, pow_one]
    rw [hs, map_smul, barToPeriodicAllF_odd, neg_one_smul]; congr 1
    have h0 : Fin.contractNth 0 (· * ·) x 0 = x 0 * x 1 := rfl
    have ht : (fun i : Fin (2 * m) ↦ Fin.contractNth 0 (· * ·) x i.succ) = tail2 := by
      funext i; rw [Fin.contractNth_apply_of_gt 0 (· * ·) x i.succ (Nat.succ_pos _)]
      congr 1; ext; dsimp; omega
    rw [h0, ht]
  have hjsucc (l : Fin (2 * m + 1)) : (barToPeriodicAllF k g hg (2 * m + 1)).hom
      (Finsupp.single (Fin.contractNth l.succ (· * ·) x)
        (MonoidAlgebra.single 1 ((-1 : k) ^ (l.succ.val + 1)))) =
      (-((-1 : k) ^ (l.val + 1) *
        carryProd k g hg m (l.contractNth (· * ·) (fun i ↦ x i.succ)))) •
        geomSumMA k g (cyclicLog g hg (x 0)) := by
    have hs : Finsupp.single (Fin.contractNth l.succ (· * ·) x)
          (MonoidAlgebra.single 1 ((-1 : k) ^ (l.succ.val + 1))) =
        (-1 : k) ^ (l.succ.val + 1) • Finsupp.single (Fin.contractNth l.succ (· * ·) x)
          (MonoidAlgebra.single (1 : C) (1 : k)) := by
      rw [Finsupp.smul_single, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [hs, map_smul, barToPeriodicAllF_odd, smul_smul]
    have h0 : Fin.contractNth l.succ (· * ·) x 0 = x 0 :=
      Fin.contractNth_apply_of_lt l.succ (· * ·) x 0 (Nat.succ_pos _)
    have ht : (fun i : Fin (2 * m) ↦ Fin.contractNth l.succ (· * ·) x i.succ) =
        l.contractNth (· * ·) (fun i ↦ x i.succ) := by
      funext i
      rcases lt_trichotomy i.val l.val with hlt | heq | hgt
      · rw [Fin.contractNth_apply_of_lt l.succ _ _ i.succ (Nat.succ_lt_succ hlt),
          Fin.contractNth_apply_of_lt l _ _ i hlt]; congr 1
      · rw [Fin.contractNth_apply_of_eq l.succ _ _ i.succ (by simp [heq]),
          Fin.contractNth_apply_of_eq l _ _ i heq]; congr 2
      · rw [Fin.contractNth_apply_of_gt l.succ _ _ i.succ (Nat.succ_lt_succ hgt),
          Fin.contractNth_apply_of_gt l _ _ i hgt]
    rw [h0, ht, Fin.val_succ, pow_succ, mul_neg_one, neg_mul]
  rw [hfront, Fin.val_zero, hj0, Finset.sum_congr rfl fun l _ ↦ hjsucc l, ← Finset.sum_smul]
  have hd : inhomogeneousCochains.d (Rep.trivial k C k) (2 * m) (carryProd k g hg m)
      (fun i ↦ x i.succ) = (0 : k) := congrFun (d_carryProd_eq_zero k g hg m) (fun i ↦ x i.succ)
  simp only [inhomogeneousCochains.d_hom_apply, Representation.trivial_apply, smul_eq_mul] at hd
  have hts : (fun i : Fin (2 * m) ↦ x i.succ.succ) = tail2 := by
    funext i; congr 1; ext; dsimp; omega
  rw [hts] at hd
  have hsum : ∑ l : Fin (2 * m + 1), -((-1 : k) ^ (l.val + 1) *
        carryProd k g hg m (l.contractNth (· * ·) (fun i ↦ x i.succ))) =
      carryProd k g hg m tail2 := by
    rw [Finset.sum_neg_distrib]; exact neg_eq_iff_add_eq_zero.mpr (by rw [add_comm]; exact hd)
  rw [hsum]
  have hgm := congrArg (carryProd k g hg m tail2 • ·) (geomSumMA_mul_sub k g hg (x 0) (x 1))
  rw [smul_add, smul_sub] at hgm
  have hc1 : (carryCochain1 k g hg (fun i : Fin 2 ↦ x ⟨i.val, by omega⟩) *
        carryProd k g hg m tail2) • (∑ c : C, MonoidAlgebra.single c (1 : k)) =
      carryProd k g hg m tail2 •
        (if orderOf g ≤ cyclicLog g hg (x 0) + cyclicLog g hg (x 1) then
          ∑ c : C, MonoidAlgebra.single c (1 : k) else 0) := by
    change ((if orderOf g ≤ cyclicLog g hg (x 0) + cyclicLog g hg (x 1) then (1 : k) else 0) *
        carryProd k g hg m tail2) • _ = _
    split_ifs <;> simp
  rw [hc1, ← hgm]; abel

/-- Explicit all-degree comparison chain map `B_•(C) ⟶ P_•(C)` from the bar resolution to the
two-periodic resolution (`\label{def:sct-ccr-cyclic}`). -/
@[expose] def barToPeriodicAll :
    (Rep.barResolution k C).complex ⟶ (Rep.FiniteCyclicGroup.resolution k g hg).complex where
  f := barToPeriodicAllF k g hg
  comm' := by
    rintro i j rfl
    change barToPeriodicAllF k g hg (j + 1) ≫
        ((Rep.FiniteCyclicGroup.chainComplexFunctor k g).obj (leftRegular k C)).d (j + 1) j =
      (Rep.barComplex k C).d (j + 1) j ≫ barToPeriodicAllF k g hg j
    rw [Rep.barComplex.d_def]
    rcases Nat.even_or_odd j with hev | ⟨m, rfl⟩
    · obtain ⟨m, rfl⟩ : ∃ m, j = 2 * m := by
        rcases hev with ⟨m, rfl⟩; exact ⟨m, by omega⟩
      have hodd : ¬ Even (2 * m + 1) := Nat.not_even_iff_odd.mpr ⟨m, rfl⟩
      simp only [Rep.FiniteCyclicGroup.chainComplexFunctor, HomologicalComplex.alternatingConst_d,
        ite_eq_right hodd, ComplexShape.down_Rel, ↓reduceIte]
      exact barToPeriodicAllF_comm_odd k g hg m
    · have hev2 : Even (2 * m + 1 + 1) := ⟨m + 1, by omega⟩
      simp only [Rep.FiniteCyclicGroup.chainComplexFunctor, HomologicalComplex.alternatingConst_d,
        ite_eq_left hev2, ComplexShape.down_Rel, ↓reduceIte]
      exact barToPeriodicAllF_comm_even k g hg m

theorem barToPeriodicAll_f_zero_comp_π :
    (barToPeriodicAll k g hg).f 0 ≫ (Rep.FiniteCyclicGroup.resolution k g hg).π.f 0 =
      (Rep.barResolution k C).π.f 0 := by
  have hπ : (Rep.FiniteCyclicGroup.resolution k g hg).π.f 0 =
      leftRegularHom (Rep.trivial k C k) (1 : k) :=
    ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _
  change barToPeriodicAllF k g hg 0 ≫ _ = _; rw [hπ]
  refine free_ext _ _ _ _ _ fun x ↦ ?_
  have h1 : (leftRegularHom (Rep.trivial k C k) (1 : k)).hom (MonoidAlgebra.single 1 1) = 1 := by
    rw [leftRegularHom_hom_single]; simp
  exact (congrArg (leftRegularHom (Rep.trivial k C k) (1 : k)).hom
    ((barToPeriodicAllF_even k g hg 0 x).trans (by rw [carryProd, one_smul]))).trans
    (h1.trans (TauCeti.Rep.barResolution_π_f_zero_single x 1 1).symm)

theorem norm_trivial_one_eq_zero (hcard : (Nat.card C : k) = 0) :
    (Rep.trivial k C k).norm.asHom.hom (1 : k) = 0 := by
  rw [Rep.norm_apply]
  simp only [Representation.norm, LinearMap.coe_sum, Finset.sum_apply, Representation.trivial_apply,
    Finset.sum_const, Finset.card_univ, nsmul_one, ← Nat.card_eq_fintype_card, hcard]

/-- Canonical degree-`2` generator `t_g ∈ H^2(C, k)` (`\label{def:sct-ccr-cyclic}`). -/
@[expose] def cyclicGenTwo : groupCohomology (Rep.trivial k C k) 2 :=
  groupCohomologyπEven (Rep.trivial k C k) g hg 2 even_two ⟨1, by simp [Rep.applyAsHom, sub_hom]⟩

theorem cyclicGenTwo_eq_H2π : cyclicGenTwo k g hg = H2π (Rep.trivial k C k)
    (carryCocycle (Rep.trivial k C k) g hg ⟨1, by simp [Rep.applyAsHom, sub_hom]⟩) :=
  groupCohomologyπEven_two_apply _ _ _ _

/-- Canonical degree-`2m` generator `t_g^{(m)} ∈ H^{2m}(C, k)` (`\label{def:sct-ccr-cyclic}`). -/
@[expose] def cyclicGenEven : (m : ℕ) → groupCohomology (Rep.trivial k C k) (2 * m)
  | 0 => (H0IsoOfIsTrivial (Rep.trivial k C k)).inv (1 : k)
  | m + 1 => groupCohomologyπEven (Rep.trivial k C k) g hg (2 * (m + 1)) (even_two_mul (m + 1))
      ⟨1, by simp [Rep.applyAsHom, sub_hom]⟩

/-- Canonical degree-`1` generator `e_g ∈ H^1(C, k)` when `(Nat.card C : k) = 0`
(`\label{def:sct-ccr-cyclic}`). -/
@[expose] def cyclicGenOne (hcard : (Nat.card C : k) = 0) :
    groupCohomology (Rep.trivial k C k) 1 :=
  groupCohomologyπOdd (Rep.trivial k C k) g hg 1 odd_one ⟨1, norm_trivial_one_eq_zero k hcard⟩

theorem cyclicGenOne_eq_H1π (hcard : (Nat.card C : k) = 0) :
    cyclicGenOne k g hg hcard = H1π (Rep.trivial k C k)
      (partialNormCocycle (Rep.trivial k C k) g hg ⟨1, norm_trivial_one_eq_zero k hcard⟩) :=
  groupCohomologyπOdd_one_apply _ _ _ _

/-- Canonical degree-`(2m + 1)` generator `e_g t_g^m ∈ H^{2m+1}(C, k)` when `(Nat.card C : k) = 0`
(`\label{def:sct-ccr-cyclic}`). -/
@[expose] def cyclicGenOdd (hcard : (Nat.card C : k) = 0) (m : ℕ) :
    groupCohomology (Rep.trivial k C k) (2 * m + 1) :=
  groupCohomologyπOdd (Rep.trivial k C k) g hg (2 * m + 1) ⟨m, rfl⟩
    ⟨1, norm_trivial_one_eq_zero k hcard⟩

/-- Unified degree-`p` generator `γ_p ∈ H^p(C, k)` when `(Nat.card C : k) = 0`
(`\label{def:sct-ccr-cyclic}`). -/
@[expose] def cyclicGen (hcard : (Nat.card C : k) = 0) (p : ℕ) :
    groupCohomology (Rep.trivial k C k) p :=
  if h : Even p then
    cast (congrArg (fun n ↦ (groupCohomology (Rep.trivial k C k) n : Type u))
      (by rcases h with ⟨m, rfl⟩; omega)) (cyclicGenEven k g hg (p / 2))
  else
    cast (congrArg (fun n ↦ (groupCohomology (Rep.trivial k C k) n : Type u))
      (by rcases Nat.not_even_iff_odd.mp h with ⟨m, rfl⟩; omega))
      (cyclicGenOdd k g hg hcard (p / 2))

theorem cyclicGen_two_mul (hcard : (Nat.card C : k) = 0) (m : ℕ) :
    cyclicGen k g hg hcard (2 * m) = cyclicGenEven k g hg m := by
  simp only [cyclicGen, even_two_mul, ↓reduceDIte]
  exact eq_of_heq ((cast_heq _ _).trans (by congr 1; omega))

theorem cyclicGen_two_mul_add_one (hcard : (Nat.card C : k) = 0) (m : ℕ) :
    cyclicGen k g hg hcard (2 * m + 1) = cyclicGenOdd k g hg hcard m := by
  simp only [cyclicGen, Nat.not_even_iff_odd.mpr ⟨m, rfl⟩, ↓reduceDIte]
  exact eq_of_heq ((cast_heq _ _).trans (by congr 1; omega))

private theorem moduleCatCyclesIso_inv_homology_eq {S : ShortComplex (ModuleCat.{u} k)}
    {X Y Z : CochainComplex (ModuleCat.{u} k) ℕ} {n : ℕ} (φ : S ⟶ X.sc n) (ψ₁ : X ⟶ Y)
    (ψ₂ : Y ⟶ Z) (f : S.moduleCatLeftHomologyData.K ⟶ Z.cycles n)
    (hf : S.moduleCatLeftHomologyData.i ≫ φ.τ₂ ≫ (ψ₁ ≫ ψ₂).f n = f ≫ Z.iCycles n) :
    S.moduleCatCyclesIso.inv ≫ S.homologyπ ≫
        (ShortComplex.homologyMap φ ≫ HomologicalComplex.homologyMap ψ₁ n) ≫
          HomologicalComplex.homologyMap ψ₂ n = f ≫ Z.homologyπ n := by
  refine (congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg₂ (· ≫ ·)
      (ShortComplex.homologyπ_naturality _)
      (HomologicalComplex.homologyMap_comp _ _ n).symm).trans ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (HomologicalComplex.homologyπ_naturality _ n))))))).trans ?_
  refine ((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm).trans
    (congrArg (· ≫ Z.homologyπ n) ?_)
  rw [← cancel_mono (Z.iCycles n), ← hf]
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (HomologicalComplex.cyclesMap_i _ n)))).trans ((congrArg (_ ≫ ·)
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (ShortComplex.cyclesMap_i _)))).trans
      (((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans (Category.assoc _ _ _).symm).trans
        (congrArg (· ≫ _) (ShortComplex.moduleCatCyclesIso_inv_iCycles _)))))

/-- Every positive even generator `cyclicGenEven (m + 1)` is represented in inhomogeneous cochains
by `carryProd (m + 1)` (`\label{thm:sct-ccr-cyclic-ring}`). -/
theorem cyclicGenEven_eq_π_carryProd (m : ℕ) :
    cyclicGenEven k g hg (m + 1) =
      π (Rep.trivial k C k) (2 * (m + 1))
        (cocyclesMk (carryProd k g hg (m + 1)) (d_carryProd_eq_zero k g hg (m + 1))) := by
  let A := Rep.trivial k C k
  let f : ↧(LinearMap.ker (applyAsHom A g - 𝟙 A).hom.toLinearMap) ⟶
      (inhomogeneousCochains A).cycles (2 * (m + 1)) :=
    ModuleCat.ofHom
      { toFun a :=
          a.1 • cocyclesMk (carryProd k g hg (m + 1)) (d_carryProd_eq_zero k g hg (m + 1))
        map_add' a b := add_smul a.1 b.1 _
        map_smul' r a := mul_smul r a.1 _ }
  have hhom : groupCohomologyπEven A g hg (2 * (m + 1)) (even_two_mul (m + 1)) =
      f ≫ π A (2 * (m + 1)) := by
    rw [groupCohomologyπEven, groupCohomologyIsoEven]
    simp only [Iso.trans_inv, TauCeti.Rep.groupCohomologyIso_inv_eq_homologyMap A _ _
      (barToPeriodicAll_f_zero_comp_π k g hg)]
    rw [HomologicalComplex.alternatingConstHomologyIsoEven, ShortComplex.homologyMapIso_inv,
      HomologicalComplex.homologyMapIso_inv]
    refine moduleCatCyclesIso_inv_homology_eq k (S := normHomCompSub A g) _ _ _ f ?_
    ext a v
    refine Eq.trans (b := (leftRegularHom A a.1).hom
      (((barToPeriodicAll k g hg).f (2 * (m + 1))).hom
        (Finsupp.single v (MonoidAlgebra.single 1 1)))) rfl ?_
    have hval : ((barToPeriodicAll k g hg).f (2 * (m + 1))).hom
        (Finsupp.single v (MonoidAlgebra.single 1 1)) =
        carryProd k g hg (m + 1) v • MonoidAlgebra.single 1 1 :=
      barToPeriodicAllF_even k g hg (m + 1) v
    rw [hval]
    change (leftRegularHom A a.1).hom
        (carryProd k g hg (m + 1) v • (MonoidAlgebra.single 1 1 : MonoidAlgebra k C)) =
      iCocycles A (2 * (m + 1)) (f a) v
    rw [map_smul, leftRegularHom_hom_single]
    simp only [A, Representation.trivial_apply, one_smul]
    change carryProd k g hg (m + 1) v • a.1 =
      iCocycles A (2 * (m + 1)) (a.1 • cocyclesMk (carryProd k g hg (m + 1)) _) v
    rw [map_smul, Pi.smul_apply, iCocycles_mk, smul_eq_mul, smul_eq_mul, mul_comm]
  have hpt := ConcreteCategory.congr_hom hhom ⟨1, by simp [A, Rep.applyAsHom, sub_hom]⟩
  rw [cyclicGenEven, hpt, ConcreteCategory.comp_apply]
  change π A (2 * (m + 1)) ((1 : k) • _) = _; rw [one_smul]

/-- In `CohomologyRing k C`, `of (2m) (cyclicGenEven m) = (of 2 cyclicGenTwo)^m`
(`\label{thm:sct-ccr-cyclic-ring}`). -/
theorem of_cyclicGenEven_eq_pow (m : ℕ) :
    DirectSum.of (fun n ↦ (groupCohomology (Rep.trivial k C k) n : Type u)) (2 * m)
        (cyclicGenEven k g hg m) =
      (DirectSum.of (fun n ↦ (groupCohomology (Rep.trivial k C k) n : Type u)) 2
        (cyclicGenTwo k g hg)) ^ m := by
  induction m with
  | zero => rw [pow_zero]; rfl
  | succ m ih =>
    rw [pow_succ', ← ih, DirectSum.of_mul_of]
    have hdeg : 2 + 2 * m = 2 * (m + 1) := by omega
    refine DFinsupp.single_eq_of_sigma_eq (Sigma.ext hdeg.symm ?_)
    have hstep : cyclicGenEven k g hg (m + 1) =
        trivialCup k C 2 (2 * m) (2 * (m + 1)) hdeg
          (cyclicGenTwo k g hg) (cyclicGenEven k g hg m) := by
      cases m with
      | zero =>
        change cyclicGenEven k g hg 1 =
          trivialCup k C 2 0 2 rfl (cyclicGenTwo k g hg)
            ((H0IsoOfIsTrivial (Rep.trivial k C k)).inv 1)
        rw [trivialCup_one_right]; rfl
      | succ m =>
        rw [cyclicGenEven_eq_π_carryProd, cyclicGenEven_eq_π_carryProd]
        have h2 : cyclicGenTwo k g hg =
            π (Rep.trivial k C k) 2
              (cocyclesMk (carryCochain1 k g hg) (d_carryCochain1_eq_zero k g hg)) := by
          have h := cyclicGenEven_eq_π_carryProd k g hg 0
          change cyclicGenTwo k g hg = _ at h; rw [h]; congr 1
          apply (inhomogeneousCochains (Rep.trivial k C k)).moduleCat_iCycles_injective 2
          change iCocycles _ 2 _ = iCocycles _ 2 _
          rw [iCocycles_mk, iCocycles_mk]; funext v
          rw [carryProd_succ_apply, carryProd, mul_one]
        rw [h2, trivialCup_def, cupWith_π_π]; congr 1
        apply (inhomogeneousCochains (Rep.trivial k C k)).moduleCat_iCycles_injective _
        change iCocycles _ _ _ = iCocycles _ _ _
        rw [iCocycles_mk, iCocycles_mk, iCocycles_mk, iCocycles_mk]; rfl
    rw [hstep]
    have hheq : ∀ (r : ℕ) (h : 2 + 2 * m = r),
        HEq (trivialCup k C 2 (2 * m) r h (cyclicGenTwo k g hg) (cyclicGenEven k g hg m))
          (trivialCup k C 2 (2 * m) (2 + 2 * m) rfl (cyclicGenTwo k g hg)
            (cyclicGenEven k g hg m)) := by rintro _ rfl; rfl
    exact hheq _ hdeg

private theorem d_cyclicLogCochain_eq_zero (hcard : (Nat.card C : k) = 0) :
    inhomogeneousCochains.d (Rep.trivial k C k) 1 (cyclicLogCochain k g hg) = 0 := by
  funext v
  change inhomogeneousCochains.d (Rep.trivial k C k) 1 (cyclicLogCochain k g hg) v = (0 : k)
  simp only [inhomogeneousCochains.d_hom_apply, Representation.trivial_apply, cyclicLogCochain]
  rw [Fin.sum_univ_two]
  have hc0 : Fin.contractNth 0 (· * ·) v 0 = v 0 * v 1 := rfl
  have hc1 : Fin.contractNth 1 (· * ·) v 0 = v 0 := rfl
  rw [hc0, hc1, cyclicLog_mul]; simp only [Fin.val_zero, Fin.val_one, Fin.succ_zero_eq_one]
  have hlt0 := cyclicLog_lt g hg (v 0); have hlt1 := cyclicLog_lt g hg (v 1)
  have hord : (orderOf g : k) = 0 := by rwa [orderOf_eq_card_of_forall_mem_zpowers hg]
  by_cases h : orderOf g ≤ cyclicLog g hg (v 0) + cyclicLog g hg (v 1)
  · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega), Nat.cast_sub h, hord, sub_zero]
    push_cast; ring
  · rw [Nat.mod_eq_of_lt (not_le.1 h)]; push_cast; ring

private theorem cyclicGenOne_eq_π_cyclicLog (hcard : (Nat.card C : k) = 0) :
    cyclicGenOne k g hg hcard =
      π (Rep.trivial k C k) 1
        (cocyclesMk (cyclicLogCochain k g hg) (d_cyclicLogCochain_eq_zero k g hg hcard)) := by
  let A := Rep.trivial k C k
  rw [cyclicGenOne, groupCohomologyπOdd_one_apply]; change π A 1 ((isoCocycles₁ A).inv _) = _
  congr 1; apply (inhomogeneousCochains A).moduleCat_iCycles_injective 1
  change iCocycles A 1 _ = iCocycles A 1 _
  rw [← cocyclesMk₁_eq, iCocycles_mk, iCocycles_mk]; funext v
  change (partialNormCocycle A g hg ⟨1, _⟩ : C → k) (v 0) = (cyclicLog g hg (v 0) : k)
  rw [partialNormCocycle_apply]
  simp only [A, Representation.trivial_apply, Finset.sum_const, Finset.card_range, nsmul_one]

/-- Every odd-degree generator `cyclicGenOdd m` is represented by `cyclicLogCochain ⌣ carryProd m`
(`\label{thm:sct-ccr-cyclic-ring}`). -/
theorem cyclicGenOdd_eq_trivialCup (hcard : (Nat.card C : k) = 0) (m : ℕ) :
    cyclicGenOdd k g hg hcard m =
      trivialCup k C 1 (2 * m) (2 * m + 1) (by omega)
        (cyclicGenOne k g hg hcard) (cyclicGenEven k g hg m) := by
  let A := Rep.trivial k C k
  cases m with
  | zero =>
    change cyclicGenOne k g hg hcard =
      trivialCup k C 1 0 1 rfl (cyclicGenOne k g hg hcard) ((H0IsoOfIsTrivial A).inv 1)
    rw [trivialCup_one_right]
  | succ m =>
    rw [cyclicGenOne_eq_π_cyclicLog k g hg hcard, cyclicGenEven_eq_π_carryProd, trivialCup_def,
      cupWith_π_π]
    have hd1 :
        inhomogeneousCochains.d (𝟙_ (Rep.{u, u, u} k C)) 1 (cyclicLogCochain k g hg) = 0 :=
      d_cyclicLogCochain_eq_zero k g hg hcard
    let z : cocycles A (2 * (m + 1) + 1) :=
      cocyclesMk (cochainCupWith (λ_ A).hom 1 (2 * (m + 1)) (2 * (m + 1) + 1) (by omega)
        (iCocycles A 1 (cocyclesMk (cyclicLogCochain k g hg)
          (d_cyclicLogCochain_eq_zero k g hg hcard)))
        (iCocycles A (2 * (m + 1)) (cocyclesMk (carryProd k g hg (m + 1))
          (d_carryProd_eq_zero k g hg (m + 1)))))
        (by
          rw [d_cochainCupWith, iCocycles_mk, iCocycles_mk, hd1, d_carryProd_eq_zero,
            LinearMap.map_zero₂, map_zero, smul_zero, add_zero])
    let f : ↧(LinearMap.ker A.norm.asHom.hom.toLinearMap) ⟶
        (inhomogeneousCochains A).cycles (2 * (m + 1) + 1) :=
      ModuleCat.ofHom
        { toFun := fun a ↦ a.1 • z
          map_add' := fun a b ↦ add_smul a.1 b.1 _
          map_smul' := fun r a ↦ mul_smul r a.1 _ }
    have hhom : groupCohomologyπOdd A g hg (2 * (m + 1) + 1) ⟨m + 1, rfl⟩ =
        f ≫ π A (2 * (m + 1) + 1) := by
      dsimp only [groupCohomologyπOdd, groupCohomologyIsoOdd,
        HomologicalComplex.alternatingConstHomologyIsoOdd]
      simp only [Iso.trans_inv, TauCeti.Rep.groupCohomologyIso_inv_eq_homologyMap A _ _
        (barToPeriodicAll_f_zero_comp_π k g hg), ShortComplex.homologyMapIso_inv,
        HomologicalComplex.homologyMapIso_inv]
      refine moduleCatCyclesIso_inv_homology_eq k (S := subCompNormHom A g) _ _ _ f ?_
      ext a v
      refine Eq.trans (b := (leftRegularHom A a.1).hom ((barToPeriodicAllF k g hg
        (2 * (m + 1) + 1)).hom (Finsupp.single v (MonoidAlgebra.single 1 1)))) rfl ?_
      rw [barToPeriodicAllF_odd k g hg (m + 1) v]
      change (leftRegularHom A a.1).hom
          (carryProd k g hg (m + 1) (fun i ↦ v i.succ) • geomSumMA k g (cyclicLog g hg (v 0))) =
        iCocycles A (2 * (m + 1) + 1) (f a) v
      rw [map_smul, map_sum]
      have hsum : ∑ l ∈ Finset.range (cyclicLog g hg (v 0)),
          (leftRegularHom A a.1).hom (MonoidAlgebra.single (g ^ l) 1) =
          (cyclicLog g hg (v 0) : k) * a.1 := by
        have ht (l : ℕ) : (leftRegularHom A a.1).hom (MonoidAlgebra.single (g ^ l) 1) = a.1 := by
          rw [leftRegularHom_hom_single]; simp only [A, Representation.trivial_apply, one_smul]
        rw [Finset.sum_congr rfl fun l _ ↦ ht l, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul]
      have htail : (fun j : Fin (2 * (m + 1)) ↦ v ⟨1 + j.val, by omega⟩) =
          fun i : Fin (2 * (m + 1)) ↦ v i.succ := by funext i; congr 1; ext; dsimp; omega
      have hf : iCocycles A (2 * (m + 1) + 1) (f a) v =
          a.1 * iCocycles A (2 * (m + 1) + 1) z v := by
        change iCocycles A (2 * (m + 1) + 1) (a.1 • z) v = _; rw [map_smul]; rfl
      rw [hsum, hf]; dsimp only [z, A]
      rw [iCocycles_mk, cochainCupWith_trivial_lid, iCocycles_mk, iCocycles_mk, htail]
      change carryProd k g hg (m + 1) (fun i ↦ v i.succ) • ((cyclicLog g hg (v 0) : k) * a.1) =
        a.1 * ((cyclicLog g hg (v 0) : k) * carryProd k g hg (m + 1) (fun i ↦ v i.succ))
      rw [smul_eq_mul]; ring
    have hpt := ConcreteCategory.congr_hom hhom ⟨1, norm_trivial_one_eq_zero k hcard⟩
    rw [cyclicGenOdd, hpt, ConcreteCategory.comp_apply]
    change π A (2 * (m + 1) + 1) ((1 : k) • z) = _; rw [one_smul]

/-- In `CohomologyRing k C`, `of (2m + 1) (cyclicGenOdd m)` equals
`of 1 cyclicGenOne * (of 2 cyclicGenTwo)^m` (`\label{thm:sct-ccr-cyclic-ring}`). -/
theorem of_cyclicGenOdd_eq_mul_pow (hcard : (Nat.card C : k) = 0) (m : ℕ) :
    DirectSum.of (fun n ↦ (groupCohomology (Rep.trivial k C k) n : Type u)) (2 * m + 1)
        (cyclicGenOdd k g hg hcard m) =
      DirectSum.of (fun n ↦ (groupCohomology (Rep.trivial k C k) n : Type u)) 1
          (cyclicGenOne k g hg hcard) *
        (DirectSum.of (fun n ↦ (groupCohomology (Rep.trivial k C k) n : Type u)) 2
          (cyclicGenTwo k g hg)) ^ m := by
  rw [← of_cyclicGenEven_eq_pow, DirectSum.of_mul_of]
  have hdeg : 1 + 2 * m = 2 * m + 1 := by omega
  refine DFinsupp.single_eq_of_sigma_eq (Sigma.ext hdeg.symm ?_)
  rw [cyclicGenOdd_eq_trivialCup]
  have hheq : ∀ (r : ℕ) (h : 1 + 2 * m = r),
      HEq (trivialCup k C 1 (2 * m) r h (cyclicGenOne k g hg hcard) (cyclicGenEven k g hg m))
        (trivialCup k C 1 (2 * m) (1 + 2 * m) rfl (cyclicGenOne k g hg hcard)
          (cyclicGenEven k g hg m)) := by
    rintro _ rfl; rfl
  exact hheq _ hdeg

/-- When `2` is a unit in `k` (e.g. `k = ZMod (r^m)` for an odd prime `r ≠ 2`), the degree-`1`
generator squares to zero: `e_g ⌣ e_g = 0` (`\label{thm:sct-ccr-cyclic-ring}`). -/
theorem trivialCup_cyclicGenOne_self_eq_zero (hcard : (Nat.card C : k) = 0)
    (h2 : IsUnit (2 : k)) :
    trivialCup k C 1 1 2 rfl (cyclicGenOne k g hg hcard) (cyclicGenOne k g hg hcard) = 0 := by
  have hcomm := trivialCup_gradedComm (k := k) (G := C) (p := 1) (q := 1) (r := 2) rfl
    (cyclicGenOne k g hg hcard) (cyclicGenOne k g hg hcard)
  simp only [mul_one, pow_one, neg_one_smul] at hcomm
  have htwo : (2 : k) • trivialCup k C 1 1 2 rfl
      (cyclicGenOne k g hg hcard) (cyclicGenOne k g hg hcard) = 0 := by
    rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr hcomm
  obtain ⟨u, hu⟩ := h2
  have hinv := congrArg (((u⁻¹ : kˣ) : k) • ·) htwo
  rw [smul_smul, ← hu, Units.inv_mul, one_smul, smul_zero] at hinv
  exact hinv

/-- Free rank-`1` identification `H^{2m}(C, k) ≃ₗ[k] k` sending `cyclicGenEven m ↦ 1` when
`(Nat.card C : k) = 0` (`\label{thm:sct-ccr-cyclic-ring}`). -/
@[expose] def cyclicCohomologyEvenEquiv (hcard : (Nat.card C : k) = 0) (m : ℕ) :
    groupCohomology (Rep.trivial k C k) (2 * m) ≃ₗ[k] k :=
  match m with
  | 0 => (H0IsoOfIsTrivial (Rep.trivial k C k)).toLinearEquiv
  | m + 1 =>
    (groupCohomologyTrivialLinearEquivEven k k g hg (2 * (m + 1)) (even_two_mul (m + 1))).trans
      ((Submodule.quotEquivOfEq _ ⊥ (by
        ext x
        simp only [Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and,
          Submodule.mem_bot]
        exact ⟨fun ⟨_, hy⟩ ↦ hy ▸ by rw [hcard, zero_smul],
          fun hx ↦ ⟨0, by rw [hx, smul_zero]⟩⟩)).trans
        (Submodule.quotEquivOfEqBot ⊥ rfl))

theorem cyclicCohomologyEvenEquiv_gen (hcard : (Nat.card C : k) = 0) (m : ℕ) :
    cyclicCohomologyEvenEquiv k g hg hcard m (cyclicGenEven k g hg m) = 1 := by
  cases m with
  | zero => exact (H0IsoOfIsTrivial (Rep.trivial k C k)).inv_hom_id_apply 1
  | succ m =>
    change Submodule.quotEquivOfEqBot ⊥ rfl (Submodule.quotEquivOfEq _ ⊥ _
      (groupCohomologyTrivialLinearEquivEven k k g hg (2 * (m + 1)) (even_two_mul (m + 1))
        (groupCohomologyπEven (Rep.trivial k C k) g hg (2 * (m + 1)) (even_two_mul (m + 1))
          ⟨1, _⟩))) = 1
    rw [groupCohomologyTrivialLinearEquivEven_groupCohomologyπEven]; rfl

/-- Free rank-`1` identification `H^{2m+1}(C, k) ≃ₗ[k] k` sending `cyclicGenOdd m ↦ 1` when
`(Nat.card C : k) = 0` (`\label{thm:sct-ccr-cyclic-ring}`). -/
@[expose] def cyclicCohomologyOddEquiv (hcard : (Nat.card C : k) = 0) (m : ℕ) :
    groupCohomology (Rep.trivial k C k) (2 * m + 1) ≃ₗ[k] k :=
  (groupCohomologyTrivialLinearEquivOdd k k g hg (2 * m + 1) ⟨m, rfl⟩).trans
    (LinearEquiv.trans (LinearEquiv.ofEq _ ⊤ (by
      rw [Nat.card_eq_fintype_card] at hcard; ext x; simp [Submodule.mem_torsionBy_iff, hcard]))
      Submodule.topEquiv)

theorem cyclicCohomologyOddEquiv_gen (hcard : (Nat.card C : k) = 0) (m : ℕ) :
    cyclicCohomologyOddEquiv k g hg hcard m (cyclicGenOdd k g hg hcard m) = 1 := by
  change (groupCohomologyTrivialLinearEquivOdd k k g hg (2 * m + 1) ⟨m, rfl⟩
    (groupCohomologyπOdd (Rep.trivial k C k) g hg (2 * m + 1) ⟨m, rfl⟩ ⟨1, _⟩) : k) = 1
  exact coe_groupCohomologyTrivialLinearEquivOdd_groupCohomologyπOdd k k g hg _ ⟨m, rfl⟩ _

/-- Coefficient change `σ : k →+* k'` carries `cyclicGenTwo k` to `cyclicGenTwo k'`
(`\label{thm:sct-ccr-cyclic-ring}`). -/
theorem cohomologyCoeffMap_cyclicGenTwo {k' : Type u} [CommRing k'] (σ : k →+* k') :
    cohomologyCoeffMap σ C 2 (cyclicGenTwo k g hg) = cyclicGenTwo k' g hg := by
  rw [cyclicGenTwo, cyclicGenTwo, groupCohomologyπEven_two_apply, groupCohomologyπEven_two_apply]
  refine cohomologyCoeffMap_H2π σ C _ _ fun p ↦ by
    rw [carryCocycle_apply, carryCocycle_apply]; split_ifs <;> simp

/-- Coefficient change `σ : k →+* k'` carries `cyclicGenOne k` to `cyclicGenOne k'`
(`\label{thm:sct-ccr-cyclic-ring}`). -/
theorem cohomologyCoeffMap_cyclicGenOne {k' : Type u} [CommRing k'] (σ : k →+* k')
    (hcard : (Nat.card C : k) = 0) (hcard' : (Nat.card C : k') = 0) :
    cohomologyCoeffMap σ C 1 (cyclicGenOne k g hg hcard) = cyclicGenOne k' g hg hcard' := by
  rw [cyclicGenOne, cyclicGenOne, groupCohomologyπOdd_one_apply, groupCohomologyπOdd_one_apply]
  refine cohomologyCoeffMap_H1π σ C _ _ fun x ↦ by
    rw [partialNormCocycle_apply, partialNormCocycle_apply]
    simp only [Representation.trivial_apply, map_sum, map_one]

/-- Explicit inhomogeneous cocycle for `cyclicGen p` (`\label{thm:sct-ccr-cyclic-ring}`). -/
theorem cyclicGen_eq_π_barToPeriodicAll (hcard : (Nat.card C : k) = 0) (p : ℕ) :
    ∃ c : cocycles (Rep.trivial k C k) p,
      cyclicGen k g hg hcard p = π (Rep.trivial k C k) p c ∧
      ∀ v : Fin p → C,
        iCocycles (Rep.trivial k C k) p c v =
          (leftRegularHom (Rep.trivial k C k) (1 : k)).hom
            ((barToPeriodicAllF k g hg p).hom (Finsupp.single v (MonoidAlgebra.single 1 1))) := by
  let A := Rep.trivial k C k
  rcases Nat.even_or_odd p with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h2m : m + m = 2 * m := (two_mul m).symm
    rw [h2m]
    have hgen : cyclicGen k g hg hcard (2 * m) = cyclicGenEven k g hg m := by
      simp only [cyclicGen, dite_eq_left (even_two_mul m)]
      have hc : ∀ (a : ℕ) (h : 2 * a = 2 * m),
          cast (congrArg (fun n ↦ (groupCohomology A n : Type u)) h)
            (cyclicGenEven k g hg a) = cyclicGenEven k g hg m := fun a h ↦ by
        obtain rfl : a = m := by omega
        rfl
      exact hc (2 * m / 2) (by omega)
    rw [hgen]
    cases m with
    | zero =>
      refine ⟨cocyclesMk (fun _ ↦ (1 : k)) (by
        funext _; change _ = (0 : k); simp [inhomogeneousCochains.d_hom_apply]),
        H0IsoOfIsTrivial_inv_one C k, fun _ ↦ by
          rw [iCocycles_mk, barToPeriodicAllF_even, carryProd, one_smul, leftRegularHom_hom_single]
          simp⟩
    | succ m =>
      refine ⟨cocyclesMk (carryProd k g hg (m + 1)) (d_carryProd_eq_zero k g hg (m + 1)),
        cyclicGenEven_eq_π_carryProd k g hg m, fun _ ↦ by
          rw [iCocycles_mk, barToPeriodicAllF_even, map_smul, leftRegularHom_hom_single]; simp⟩
  · have hgen : cyclicGen k g hg hcard (2 * m + 1) = cyclicGenOdd k g hg hcard m := by
      simp only [cyclicGen, dite_eq_right (Nat.not_even_iff_odd.mpr ⟨m, rfl⟩)]
      have hc : ∀ (a : ℕ) (h : 2 * a + 1 = 2 * m + 1),
          cast (congrArg (fun n ↦ (groupCohomology A n : Type u)) h)
            (cyclicGenOdd k g hg hcard a) = cyclicGenOdd k g hg hcard m := fun a h ↦ by
        obtain rfl : a = m := by omega
        rfl
      exact hc ((2 * m + 1) / 2) (by omega)
    rw [hgen, cyclicGenOdd_eq_trivialCup, cyclicGenOne_eq_π_cyclicLog k g hg hcard]
    have h2 : cyclicGenEven k g hg m =
        π A (2 * m) (cocyclesMk (carryProd k g hg m) (d_carryProd_eq_zero k g hg m)) := by
      cases m with
      | zero => exact H0IsoOfIsTrivial_inv_one C k
      | succ m => exact cyclicGenEven_eq_π_carryProd k g hg m
    rw [h2, trivialCup_def, cupWith_π_π]; refine ⟨_, rfl, fun v ↦ ?_⟩
    rw [iCocycles_mk, barToPeriodicAllF_odd, map_smul, map_sum]
    have hsum : ∑ l ∈ Finset.range (cyclicLog g hg (v 0)),
        (leftRegularHom A (1 : k)).hom (MonoidAlgebra.single (g ^ l) 1) =
        (cyclicLog g hg (v 0) : k) := by
      have ht (l : ℕ) : (leftRegularHom A (1 : k)).hom (MonoidAlgebra.single (g ^ l) 1) = 1 := by
        rw [leftRegularHom_hom_single]; simp only [A, Representation.trivial_apply, one_smul]
      rw [Finset.sum_congr rfl fun l _ ↦ ht l, Finset.sum_const, Finset.card_range, nsmul_one]
    have htail : (fun j : Fin (2 * m) ↦ v ⟨1 + j.val, by omega⟩) = fun i ↦ v i.succ := by
      funext i; congr 1; ext; dsimp; omega
    rw [hsum]; dsimp only [A]
    rw [cochainCupWith_trivial_lid, iCocycles_mk, iCocycles_mk, htail]
    change (cyclicLog g hg (v 0) : k) * carryProd k g hg m (fun i ↦ v i.succ) =
      carryProd k g hg m (fun i ↦ v i.succ) • (cyclicLog g hg (v 0) : k)
    rw [smul_eq_mul]; ring

end CyclicRing

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.CyclicCohomologyRing
