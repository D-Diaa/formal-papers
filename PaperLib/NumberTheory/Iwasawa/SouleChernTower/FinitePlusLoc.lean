/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.KTheory.Devissage.DedekindResidue
public import PaperLib.Algebra.KTheory.Devissage.LocalizationExact
public import PaperLib.Algebra.KTheory.QuillenFiniteField.AdamsOrder
public import PaperLib.Algebra.KTheory.QuillenPlus.CoprimeLocalizationAlgebra
public import PaperLib.NumberTheory.Iwasawa.SouleChern.GaloisDeltaDescent
public import TauCeti.AlgebraicTopology.EilenbergMacLane.Existence
public import TauCeti.AlgebraicTopology.EilenbergMacLane.Uniqueness
public import TauCeti.Topology.Homotopy.HomotopyGroup.Product
public import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence
public import TauCeti.Topology.Homotopy.MappingPath.Exact

/-!
# Quillen's Finite-Field Higher K-Groups and Dedekind Away-Localization Cokernel Bound

Following D. Quillen (*Ann. of Math.* **96** (1972), 552–586; LNM **341**, Springer, 1973, §§5–7)
and C. Soulé (*Invent. Math.* **55** (1979), 251–295), this module proves under standard Lean
axioms (`[propext, Classical.choice, Quot.sound]`):
1. Homotopy-fiber exactness & Quillen's finite-field theorem (`homotopyFiberConnectHom`,
   `quillen_adams_fiber_structure`, `quillen_finiteField_fiber_structure`).
2. Unconditional `TopCat.{0}` model (`bottSpace`, `adamsPsiSubOneMap`, `quillenFiniteFieldSpace`).
3. Categorical away-from-`r` Serre localization & primary dévissage (`rPowerTorsionFG`).
4. Dedekind away-localization sequence, `ℤ_[r]`-tensor surjectivity, and Soulé tower pullback.
5. Ground witnesses (`ℚ`, `ZMod 3`, `ZMod 5`) and sharpness counterexamples (`q = 1`, `i = 1`, `7`).
-/

public noncomputable section

open CategoryTheory Limits AlgebraicTopology NumberField
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open TauCeti TauCeti.TopCat TauCeti.EilenbergMacLane
open PaperLib.Algebra.KTheory
open PaperLib.Algebra.KTheory.QuillenFiniteField.AdamsOrder
open PaperLib.Algebra.KTheory.QuillenPlus.CoprimeLocalizationAlgebra
open PaperLib.Algebra.KTheory.LocalizationExact PaperLib.Algebra.KTheory.DedekindResidue
open PaperLib.Algebra.KTheory.KaroubiVillamayor.DeltaSimplicialGroup
open PaperLib.NumberTheory.Iwasawa.SouleChern.KaroubiMooreChern
open PaperLib.NumberTheory.Iwasawa.SouleChern.GaloisDeltaDescent
open PaperLib.NumberTheory.Iwasawa.SouleChern.PadicCokerDescent
open PaperLib.NumberTheory.Iwasawa.SouleChern.PadicNakayamaTower
open scoped BigOperators NumberField TensorProduct Topology Topology.Homotopy

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.FinitePlusLoc

/-! ### 1. Homotopy-Fiber Exact Sequence and Quillen's Finite-Field Theorem (1972) -/

section HomotopyFiberExact

variable {X Y : TopCat.{0}} (f : X ⟶ Y) (x : X)

private abbrev fibSpace : TopCat.{0} := TopCat.of (MappingPathFiber f.hom (f x))
private abbrev fibPt := TopCat.Hom.homotopyFiberBasepoint f x
private abbrev fibBase : fibSpace f x := (fibPt f x).1
private abbrev fibProj : fibSpace f x ⟶ X := TopCat.Hom.homotopyFiberProj f x
private lemma fibProj_base : fibProj f x (fibBase f x) = x := Set.mem_singleton_iff.1 (fibPt f x).2
private abbrev fixedEndPathProj : TopCat.of (MappingPathFiber (ContinuousMap.id Y) (f x)) ⟶ Y :=
  TopCat.ofHom (MappingPathFiber.proj (ContinuousMap.id Y) (f x))
private theorem serreFibrations_fixedEndPathProj : serreFibrations (fixedEndPathProj f x) :=
  (MappingPathFiber.isHurewiczFibration_proj.{0} (ContinuousMap.id Y) (f x)).mem_serreFibrations
private abbrev homotopyFiberToPath :
    fibSpace f x ⟶ TopCat.of (MappingPathFiber (ContinuousMap.id Y) (f x)) :=
  TopCat.ofHom (MappingPathFiber.map f.hom (ContinuousMap.id Y) rfl rfl)
private theorem commSq_homotopyFiberToPath :
    CommSq (homotopyFiberToPath f x) (fibProj f x) (fixedEndPathProj f x) f :=
  ⟨ConcreteCategory.hom_ext _ _ fun z ↦
    (ContinuousMap.congr_fun
      (MappingPathFiber.proj_comp_map f.hom (ContinuousMap.id Y) rfl rfl) z).trans
      (congrArg f ((MappingPathFiber.proj_apply f.hom (f x) z).trans
        (TopCat.Hom.homotopyFiberProj_apply f x z).symm))⟩
private def fiberHomeomorphPathFiber :
    (fibProj f x).fiber x ≃ₜ (fixedEndPathProj f x).fiber (f x) :=
  (TopCat.Hom.homotopyFiberFiberHomeomorph f x).trans
    (MappingPathFiber.projFiberHomeomorphPath (ContinuousMap.id Y) (f x) (f x)).symm
private theorem commSq_fiberMap_hom_eq :
    ((commSq_homotopyFiberToPath f x).fiberMap x).hom =
      ⟨fiberHomeomorphPathFiber f x, (fiberHomeomorphPathFiber f x).continuous⟩ := by
  refine ContinuousMap.ext fun q ↦ Subtype.ext (Subtype.ext ?_)
  have hφq := MappingPathFiber.projFiberHomeomorphPath_symm_val_val (ContinuousMap.id Y) (f x) (f x)
    (TopCat.Hom.homotopyFiberFiberHomeomorph f x q)
  refine ((congrArg Subtype.val
    (CommSq.fiberMap_apply_coe (commSq_homotopyFiberToPath f x) x q)).trans
      (MappingPathFiber.map_val _ _ _ _ _)).trans (hφq ▸ Prod.ext ?_ ?_)
  · exact congrArg f ((TopCat.Hom.homotopyFiberProj_apply f x q.1).symm.trans q.2)
  · exact ContinuousMap.ext fun t ↦ (TopCat.Hom.homotopyFiberFiberHomeomorph_apply f x q t).symm
private def fiberMapMulEquiv (n : ℕ) :
    HomotopyGroup (Fin (n + 1)) ((fibProj f x).fiber x) (fibPt f x) ≃*
      HomotopyGroup (Fin (n + 1)) ((fixedEndPathProj f x).fiber (f x))
        ((commSq_homotopyFiberToPath f x).fiberMap x (fibPt f x)) :=
  MulEquiv.ofBijective
    (HomotopyGroup.mapHom ((commSq_homotopyFiberToPath f x).fiberMap x).hom rfl) (by
      have hφ := commSq_fiberMap_hom_eq f x
      have heq := (DFunLike.congr_fun hφ (fibPt f x)).symm
      refine (HomotopyGroup.bijective_map_congr hφ rfl heq).mpr ?_
      rw [← funext (HomotopyGroup.homeomorphEquivOfEq_apply (N := Fin (n + 1))
        (fiberHomeomorphPathFiber f x) heq)]
      exact (HomotopyGroup.homeomorphEquivOfEq (N := Fin (n + 1))
        (fiberHomeomorphPathFiber f x) heq).bijective)
private def pathBoundaryMulEquiv (n : ℕ) :
    HomotopyGroup (Option (Fin (n + 1))) Y (f x) ≃*
      HomotopyGroup (Fin (n + 1)) ((fixedEndPathProj f x).fiber (f x))
        ((commSq_homotopyFiberToPath f x).fiberMap x (fibPt f x)) :=
  MulEquiv.ofBijective
    (fibrationBoundaryHom (serreFibrations_fixedEndPathProj f x)
      ((commSq_homotopyFiberToPath f x).fiberMap x (fibPt f x)))
    ⟨(injective_iff_map_eq_one _).mpr fun a ha ↦ by
        rw [coe_fibrationBoundaryHom, ← HomotopyGroup.mk_const_eq_one] at ha
        rw [← HomotopyGroup.mk_const_eq_one]
        exact (fibrationBoundary_eq_const_iff_of_subsingleton _).mp ha,
      by
        rw [coe_fibrationBoundaryHom]
        exact surjective_fibrationBoundary_of_subsingleton _⟩
private def basepointEqMulEquiv {B : TopCat.{0}} {b₁ b₂ : B} (h : b₁ = b₂) (n : ℕ) :
    π_ (n + 1) B b₁ ≃* π_ (n + 1) B b₂ :=
  HomotopyGroup.homeomorphMulEquivOfEq (Homeomorph.refl B) h
private lemma basepointEqMulEquiv_map {B : TopCat.{0}} {b₀ : B} (φ : B ⟶ B) (hφ : φ b₀ = b₀)
    {n : ℕ} (a : π_ (n + 1) B b₀) :
    basepointEqMulEquiv hφ n (HomotopyGroup.map φ.hom (rfl : φ.hom b₀ = φ.hom b₀) a) =
      HomotopyGroup.map φ.hom hφ a :=
  (HomotopyGroup.homeomorphMulEquivOfEq_apply (Homeomorph.refl B) hφ _).trans
    ((HomotopyGroup.map_comp_apply ⟨Homeomorph.refl B, (Homeomorph.refl B).continuous⟩
      hφ φ.hom (rfl : φ.hom b₀ = φ.hom b₀) a).trans
      (HomotopyGroup.map_congr (ContinuousMap.ext fun _ ↦ rfl) _ _ a))
private lemma bijective_mapHom_of_isWeak {A B : TopCat.{0}} (w : A ⟶ B) {a : A} {b : B}
    (hw_base : w a = b) (hw : w.hom.IsWeakHomotopyEquivalence) (n : ℕ) :
    Function.Bijective (HomotopyGroup.mapHom (N := Fin (n + 1)) w.hom hw_base) := by
  rw [funext (HomotopyGroup.mapHom_apply (N := Fin (n + 1)) w.hom hw_base)]
  exact (HomotopyGroup.bijective_map_congr rfl hw_base rfl).mpr (hw.bijective (n + 1) a)

/-- Group-level connecting homomorphism `π_{n+2}(Y, f x) →* π_{n+1}(MappingPathFiber f (f x), f₀)`
of the homotopy fiber sequence of `f : X ⟶ Y` (`\label{def:sct-ffpl-connect}`). -/
def homotopyFiberConnectHom (n : ℕ) :
    π_ (n + 2) Y (f x) →*
      π_ (n + 1) (TopCat.of (MappingPathFiber f.hom (f x)))
        (TopCat.Hom.homotopyFiberBasepoint f x).1 :=
  (HomotopyGroup.mapHom ((fibProj f x).fiberι x).hom
    (TopCat.Hom.fiberι_apply (fibProj f x) x (fibPt f x))).comp
    ((fiberMapMulEquiv f x n).symm.toMonoidHom.comp
      ((pathBoundaryMulEquiv f x n).toMonoidHom.comp
        (HomotopyGroup.congrMulEquiv (finSuccEquiv (n + 1))).toMonoidHom))

/-- Exactness at `π_{n+2}(Y, f x)` (`\label{thm:sct-ffpl-fiber-exact}`). -/
theorem ker_homotopyFiberConnectHom (n : ℕ) :
    (homotopyFiberConnectHom f x n).ker =
      (HomotopyGroup.mapHom (N := Fin (n + 2)) f.hom (rfl : f x = f x)).range := by
  ext y
  rw [MonoidHom.mem_ker, MonoidHom.mem_range]
  have hp := TopCat.Hom.serreFibrations_homotopyFiberProj f x
  have hpY := serreFibrations_fixedEndPathProj f x
  let sq := commSq_homotopyFiberToPath f x
  let cEX := HomotopyGroup.congrMulEquiv (X := X) (x := x) (finSuccEquiv (n + 1))
  let cEY := HomotopyGroup.congrMulEquiv (X := Y) (x := f x) (finSuccEquiv (n + 1))
  change HomotopyGroup.map ((fibProj f x).fiberι x).hom (TopCat.Hom.fiberι_apply _ x (fibPt f x))
      ((fiberMapMulEquiv f x n).symm (pathBoundaryMulEquiv f x n (cEY y))) = 1 ↔ _
  rw [← HomotopyGroup.mk_const_eq_one, ← mem_range_fibrationBoundary_iff hp]
  have hpb : ∀ u, pathBoundaryMulEquiv f x n u =
      fibrationBoundary hpY (sq.fiberMap x (fibPt f x)) u :=
    congrFun (coe_fibrationBoundaryHom hpY (sq.fiberMap x (fibPt f x)))
  constructor
  · rintro ⟨a, ha⟩
    have hEq : pathBoundaryMulEquiv f x n (HomotopyGroup.map f.hom rfl a) =
        pathBoundaryMulEquiv f x n (cEY y) := by
      rw [hpb, fibrationBoundary_map sq hp hpY a]
      have hha := congrArg (fiberMapMulEquiv f x n) ha
      rw [MulEquiv.apply_symm_apply] at hha
      exact (HomotopyGroup.mapHom_apply (sq.fiberMap x).hom rfl _).symm.trans hha
    refine ⟨cEX.symm a, cEY.injective ?_⟩
    rw [HomotopyGroup.mapHom_apply, ← ContinuousMap.map_congrMulEquiv,
      MulEquiv.apply_symm_apply, (pathBoundaryMulEquiv f x n).injective hEq]
  · rintro ⟨z, rfl⟩
    refine ⟨cEX z, (fiberMapMulEquiv f x n).injective ?_⟩
    rw [MulEquiv.apply_symm_apply, HomotopyGroup.mapHom_apply, hpb,
      ← ContinuousMap.map_congrMulEquiv, fibrationBoundary_map sq hp hpY (cEX z)]
    exact HomotopyGroup.mapHom_apply (sq.fiberMap x).hom rfl _

/-- Exactness at `π_{n+1}(Fib f, f₀)` (`\label{thm:sct-ffpl-fiber-exact}`). -/
theorem range_homotopyFiberConnectHom (n : ℕ) :
    (homotopyFiberConnectHom f x n).range =
      (HomotopyGroup.mapHom (N := Fin (n + 1)) (TopCat.Hom.homotopyFiberProj f x).hom
        (Set.mem_singleton_iff.1 (TopCat.Hom.homotopyFiberBasepoint f x).2)).ker := by
  ext c
  rw [MonoidHom.mem_range, MonoidHom.mem_ker, HomotopyGroup.mapHom_apply,
    ← HomotopyGroup.mk_const_eq_one,
    ← mem_range_homotopyGroupMap_fiberι_iff (TopCat.Hom.serreFibrations_homotopyFiberProj f x)]
  let eqv := ((HomotopyGroup.congrMulEquiv (finSuccEquiv (n + 1))).trans
    (pathBoundaryMulEquiv f x n)).trans (fiberMapMulEquiv f x n).symm
  exact ⟨fun ⟨y, hy⟩ ↦ ⟨eqv y, hy⟩,
    fun ⟨d, hd⟩ ↦ ⟨eqv.symm d, by simpa [homotopyFiberConnectHom, eqv] using hd⟩⟩

/-- Exactness at `π_{n+1}(X, x)` (`\label{thm:sct-ffpl-fiber-exact}`). -/
theorem range_homotopyFiberProj_mapHom (n : ℕ) :
    (HomotopyGroup.mapHom (N := Fin (n + 1)) (TopCat.Hom.homotopyFiberProj f x).hom
      (Set.mem_singleton_iff.1 (TopCat.Hom.homotopyFiberBasepoint f x).2)).range =
      (HomotopyGroup.mapHom (N := Fin (n + 1)) f.hom (rfl : f x = f x)).ker := by
  ext a
  rw [MonoidHom.mem_range, MonoidHom.mem_ker, HomotopyGroup.mapHom_apply,
    ← HomotopyGroup.mk_const_eq_one]
  have hmem := TopCat.Hom.mem_range_homotopyGroupMap_homotopyFiberProj_iff
    (N := Fin n) f x (a := HomotopyGroup.congrEquiv (finSuccEquiv n) a)
  constructor
  · rintro ⟨c, rfl⟩
    have h0 := hmem.mp ⟨HomotopyGroup.congrEquiv (finSuccEquiv n) c,
      by rw [HomotopyGroup.mapHom_apply, HomotopyGroup.map_congrEquiv]⟩
    rw [HomotopyGroup.map_congrEquiv, ← HomotopyGroup.congrEquiv_const (finSuccEquiv n)] at h0
    exact (HomotopyGroup.congrEquiv (finSuccEquiv n)).injective h0
  · intro ha
    obtain ⟨c', hc'⟩ := hmem.mpr (by
      rw [HomotopyGroup.map_congrEquiv, ha, HomotopyGroup.congrEquiv_const])
    refine ⟨(HomotopyGroup.congrEquiv (finSuccEquiv n)).symm c',
      (HomotopyGroup.congrEquiv (finSuccEquiv n)).injective ?_⟩
    rw [HomotopyGroup.mapHom_apply, ← HomotopyGroup.map_congrEquiv, Equiv.apply_symm_apply, hc']
end HomotopyFiberExact

section QuillenFiniteFieldFiber
/-- Additive quotient `ℤ ⧸ (adamsPsiSubOneHom q k).range ≃+ ZMod (adamsOrder q k)`
(`\label{lem:sct-ffpl-zmod-quot}`). -/
@[expose] def intQuotAdamsRangeEquivZMod {q k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) :
    (ℤ ⧸ (adamsPsiSubOneHom q k).range) ≃+ ZMod (adamsOrder q k) := by
  have hker : (Int.castAddHom (ZMod (adamsOrder q k))).ker = (adamsPsiSubOneHom q k).range := by
    ext a
    rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_range, Int.coe_castAddHom,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨fun ⟨m, hm⟩ ↦ ⟨m, (adamsPsiSubOneHom_eq_adamsOrder_mul hq hk m).1.trans hm.symm⟩,
      fun ⟨m, hm⟩ ↦ ⟨m, hm.symm.trans (adamsPsiSubOneHom_eq_adamsOrder_mul hq hk m).1⟩⟩
  exact (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective
      (Int.castAddHom (ZMod (adamsOrder q k))) ZMod.intCast_surjective)
/-- **Quillen's Even Vanishing on the Adams Fiber** (`\label{thm:sct-ffpl-quillen-ff}`). -/
theorem subsingleton_homotopyGroup_even_adamsFiber
    {B : TopCat.{0}} {b₀ : B} (φ : B ⟶ B) (hφ : φ b₀ = b₀) (m : ℕ)
    (hodd : Subsingleton (π_ (2 * m + 3) B (φ b₀)))
    (hinj : Function.Injective (HomotopyGroup.mapHom (N := Fin (2 * m + 2)) φ.hom hφ)) :
    Subsingleton (π_ (2 * m + 2) (TopCat.of (MappingPathFiber φ.hom (φ b₀)))
      (TopCat.Hom.homotopyFiberBasepoint φ b₀).1) := by
  let pHom := HomotopyGroup.mapHom (N := Fin (2 * m + 2)) (fibProj φ b₀).hom (fibProj_base φ b₀)
  have hproj_inj : Function.Injective pHom := by
    rw [← MonoidHom.ker_eq_bot_iff, ← range_homotopyFiberConnectHom φ b₀ (2 * m + 1), eq_bot_iff]
    rintro _ ⟨y, rfl⟩
    rw [Subsingleton.elim y 1, map_one]
    exact Subgroup.one_mem _
  have hker_φ : (HomotopyGroup.mapHom (N := Fin (2 * m + 2)) φ.hom (rfl : φ b₀ = φ b₀)).ker = ⊥ :=
    (MonoidHom.ker_eq_bot_iff _).mpr ((HomotopyGroup.injective_map_congr rfl rfl hφ).mpr hinj)
  have hp1 : ∀ a, pHom a = 1 := fun a ↦ by
    have hmem : pHom a ∈ pHom.range := ⟨a, rfl⟩
    rw [range_homotopyFiberProj_mapHom φ b₀ (2 * m + 1), hker_φ, Subgroup.mem_bot] at hmem
    exact hmem
  exact ⟨fun a b ↦ hproj_inj ((hp1 a).trans (hp1 b).symm)⟩
/-- **Quillen's Odd Cyclic Formula on the Adams Fiber** (`\label{thm:sct-ffpl-quillen-ff}`). -/
def adamsFiberOddHomotopyGroupMulEquiv
    {B : TopCat.{0}} {b₀ : B} (φ : B ⟶ B) (hφ : φ b₀ = b₀) {q : ℕ} (hq : 2 ≤ q) (m : ℕ)
    (hodd : Subsingleton (π_ (2 * m + 1) B b₀))
    (eB : π_ (2 * m + 2) B b₀ ≃* Multiplicative ℤ)
    (hact : ∀ a : π_ (2 * m + 2) B b₀,
      eB (HomotopyGroup.map φ.hom hφ a) =
        Multiplicative.ofAdd (adamsPsiSubOneHom q (m + 1) (Multiplicative.toAdd (eB a)))) :
    π_ (2 * m + 1) (TopCat.of (MappingPathFiber φ.hom (φ b₀)))
        (TopCat.Hom.homotopyFiberBasepoint φ b₀).1 ≃*
      Multiplicative (ZMod (adamsOrder q (m + 1))) := by
  let eB' := (basepointEqMulEquiv hφ (2 * m + 1)).trans eB
  let δ := homotopyFiberConnectHom φ b₀ (2 * m)
  have hδ_surj : Function.Surjective δ := fun c ↦ by
    change c ∈ δ.range
    rw [range_homotopyFiberConnectHom φ b₀ (2 * m), MonoidHom.mem_ker]
    exact hodd.elim _ _
  let ψ := δ.comp eB'.symm.toMonoidHom
  have hψ_ker : ψ.ker = AddSubgroup.toSubgroup (adamsPsiSubOneHom q (m + 1)).range := by
    ext z
    rw [MonoidHom.mem_ker]
    change δ (eB'.symm z) = 1 ↔ _
    rw [← MonoidHom.mem_ker, ker_homotopyFiberConnectHom φ b₀ (2 * m), MonoidHom.mem_range]
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨Multiplicative.toAdd (eB a), ?_⟩
      have hz := congrArg eB' ha
      rw [MulEquiv.apply_symm_apply, MulEquiv.trans_apply, HomotopyGroup.mapHom_apply,
        basepointEqMulEquiv_map φ hφ a, hact a] at hz
      simpa only [toAdd_ofAdd] using congrArg Multiplicative.toAdd hz
    · rintro ⟨k, hk⟩
      refine ⟨eB.symm (Multiplicative.ofAdd k), eB'.injective ?_⟩
      rw [MulEquiv.apply_symm_apply, MulEquiv.trans_apply, HomotopyGroup.mapHom_apply,
        basepointEqMulEquiv_map φ hφ, hact, MulEquiv.apply_symm_apply, toAdd_ofAdd]
      exact (congrArg Multiplicative.ofAdd hk).trans (ofAdd_toAdd z)
  let φQ : (Multiplicative ℤ ⧸ AddSubgroup.toSubgroup (adamsPsiSubOneHom q (m + 1)).range) →*
      Multiplicative (ℤ ⧸ (adamsPsiSubOneHom q (m + 1)).range) :=
    QuotientGroup.lift _
      (AddMonoidHom.toMultiplicative (QuotientAddGroup.mk' (adamsPsiSubOneHom q (m + 1)).range))
      (fun _ hx ↦ (QuotientAddGroup.eq_zero_iff _).mpr hx)
  let eQ2 := (QuotientGroup.quotientMulEquivOfEq hψ_ker).trans
    (MulEquiv.ofBijective φQ ⟨(injective_iff_map_eq_one φQ).mpr fun g hg ↦
        QuotientGroup.induction_on g (fun x hx ↦ (QuotientGroup.eq_one_iff x).mpr
          ((QuotientAddGroup.eq_zero_iff (Multiplicative.toAdd x)).mp
            (congrArg Multiplicative.toAdd hx))) hg,
      fun y ↦ by
        obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective (Multiplicative.toAdd y)
        refine ⟨QuotientGroup.mk (Multiplicative.ofAdd x), ?_⟩
        change Multiplicative.ofAdd (QuotientAddGroup.mk x) = y
        rw [hx, ofAdd_toAdd]⟩)
  exact (QuotientGroup.quotientKerEquivOfSurjective ψ (hδ_surj.comp eB'.symm.surjective)).symm.trans
    (eQ2.trans (AddEquiv.toMultiplicative (intQuotAdamsRangeEquivZMod hq (Nat.succ_pos m))))
variable {B X : TopCat.{0}} {b₀ : B} {x₀ : X} (φ : B ⟶ B) (hφ : φ b₀ = b₀)
  (w : X ⟶ TopCat.of (MappingPathFiber φ.hom (φ b₀)))
  (hw_base : w x₀ = (TopCat.Hom.homotopyFiberBasepoint φ b₀).1)
  (hw : w.hom.IsWeakHomotopyEquivalence)
  (hoddB : ∀ m : ℕ, Subsingleton (π_ (2 * m + 1) B b₀))
  (eB : ∀ m : ℕ, π_ (2 * m + 2) B b₀ ≃* Multiplicative ℤ)
include w hw_base hw hoddB in
/-- **General Quillen Adams-Fiber Homotopy Group Computation**
(`\label{thm:sct-ffpl-quillen-ff}`). -/
theorem quillen_adams_fiber_structure {q : ℕ} (hq : 2 ≤ q)
    (hact : ∀ (m : ℕ) (a : π_ (2 * m + 2) B b₀),
      eB m (HomotopyGroup.map φ.hom hφ a) =
        Multiplicative.ofAdd (adamsPsiSubOneHom q (m + 1) (Multiplicative.toAdd (eB m a))))
    {i : ℕ} (hi : 2 ≤ i) :
    Subsingleton (π_ (2 * i - 2) X x₀) ∧
      Nonempty (π_ (2 * (i - 2) + 1) X x₀ ≃* Multiplicative (ZMod (adamsOrder q (i - 1)))) ∧
      Finite (π_ (2 * i - 3) X x₀) ∧
      Nat.card (π_ (2 * i - 3) X x₀) = q ^ (i - 1) - 1 ∧
      ∀ g : π_ (2 * (i - 2) + 1) X x₀,
        g ^ (q ^ (i - 1) - 1) = (1 : π_ (2 * (i - 2) + 1) X x₀) := by
  set m : ℕ := i - 2
  have hinj_phi : Function.Injective (HomotopyGroup.mapHom (N := Fin (2 * m + 2)) φ.hom hφ) := by
    intro a₁ a₂ h12
    have h1 := congrArg (eB m) h12
    rw [HomotopyGroup.mapHom_apply, HomotopyGroup.mapHom_apply, hact m a₁, hact m a₂] at h1
    exact (eB m).injective (Multiplicative.toAdd.injective
      ((adamsPsiSubOneHom_injective hq (Nat.succ_pos m)).1 (congrArg Multiplicative.toAdd h1)))
  have _ := subsingleton_homotopyGroup_even_adamsFiber φ hφ m (hφ.symm ▸ hoddB (m + 1)) hinj_phi
  have _ : Subsingleton (π_ (2 * m + 2) X x₀) :=
    ((HomotopyGroup.bijective_map_congr rfl hw_base rfl).mpr
      (hw.bijective (2 * m + 2) x₀)).1.subsingleton
  let eW := MulEquiv.ofBijective (HomotopyGroup.mapHom (N := Fin (2 * m + 1)) w.hom hw_base)
    (bijective_mapHom_of_isWeak w hw_base hw (2 * m))
  let eMul : π_ (2 * m + 1) X x₀ ≃* Multiplicative (ZMod (adamsOrder q (i - 1))) :=
    eW.trans ((adamsFiberOddHomotopyGroupMulEquiv φ hφ hq m (hoddB m) (eB m) (hact m)).trans
      (AddEquiv.toMultiplicative (ZMod.ringEquivCongr
        (congrArg (adamsOrder q) (show m + 1 = i - 1 by omega))).toAddEquiv))
  let eCard := (HomotopyGroup.congrEquiv (X := X) (x := x₀)
    (finCongr (show 2 * i - 3 = 2 * m + 1 by omega))).trans eMul.toEquiv
  have hpos := (one_le_adamsOrder hq (by omega : 1 ≤ i - 1)).2.1
  have _ : NeZero (adamsOrder q (i - 1)) := ⟨by omega⟩
  have hcard : Nat.card (π_ (2 * i - 3) X x₀) = q ^ (i - 1) - 1 := by
    rw [Nat.card_congr eCard, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    rfl
  refine ⟨(HomotopyGroup.congrEquiv (finCongr (show 2 * i - 2 = 2 * m + 2 by omega))).subsingleton,
    ⟨eMul⟩, Finite.of_equiv _ eCard.symm, hcard, fun g ↦ eMul.injective ?_⟩
  rw [map_pow, map_one]
  change Multiplicative.ofAdd ((adamsOrder q (i - 1)) • Multiplicative.toAdd (eMul g)) = 1
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  rfl
include w hw_base hw hoddB in
/-- **Quillen's Finite-Field Higher K-Group Theorem (1972)** (`\label{thm:sct-ffpl-quillen-ff}`). -/
theorem quillen_finiteField_fiber_structure
    (Fq : Type*) [Field Fq] [Fintype Fq] (r : ℕ) [hr : Fact r.Prime] [CharP Fq r]
    (hact : ∀ (m : ℕ) (a : π_ (2 * m + 2) B b₀),
      eB m (HomotopyGroup.map φ.hom hφ a) =
        Multiplicative.ofAdd
          (adamsPsiSubOneHom (Fintype.card Fq) (m + 1) (Multiplicative.toAdd (eB m a))))
    {i : ℕ} (hi : 2 ≤ i) :
    let q := Fintype.card Fq
    Subsingleton (π_ (2 * i - 2) X x₀) ∧
      Nonempty (π_ (2 * (i - 2) + 1) X x₀ ≃* Multiplicative (ZMod (adamsOrder q (i - 1)))) ∧
      Finite (π_ (2 * i - 3) X x₀) ∧
      Nat.card (π_ (2 * i - 3) X x₀) = q ^ (i - 1) - 1 ∧
      (∀ g : π_ (2 * (i - 2) + 1) X x₀,
        g ^ (q ^ (i - 1) - 1) = (1 : π_ (2 * (i - 2) + 1) X x₀)) ∧
      Nat.Coprime r (q ^ (i - 1) - 1) ∧
      IsUnit ((adamsOrder q (i - 1) : ℕ) : ℤ_[r]) := by
  intro q
  have hq : 2 ≤ q := Fintype.one_lt_card
  obtain ⟨d, _, hd_card⟩ := FiniteField.card Fq r
  have hr_dvd_q : r ∣ q := show r ∣ Fintype.card Fq from hd_card.symm ▸ dvd_pow_self r d.pos.ne'
  have hgen := quillen_adams_fiber_structure φ hφ w hw_base hw hoddB eB hq hact hi
  have het := etaleTateIdeal_char_prime_vanishing r hq (by omega : 1 ≤ i - 1) hr_dvd_q
  exact ⟨hgen.1, hgen.2.1, hgen.2.2.1, hgen.2.2.2.1, hgen.2.2.2.2,
    hr.out.coprime_iff_not_dvd.mpr het.1, het.2.1⟩
end QuillenFiniteFieldFiber

/-! ### 2. Unconditional `TopCat.{0}` Construction of `BU`, `ψ^q - 1`, and `BGL(𝔽_q)^+` -/

section BottAdamsConstruction

private abbrev H2 (m : ℕ) : TopCat.{0} ⥤ ModuleCat.{0} ℤ :=
  (singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * m + 2)).obj (ModuleCat.of ℤ ℤ)
private def bottWedgeSurj (m : ℕ) : (H2 m).obj (sphereWedge ℤ (2 * m + 2)) →ₗ[ℤ] ℤ :=
  (exists_surjective_singularHomology_wedge ℤ (2 * m)).choose
private abbrev bottRel (m : ℕ) := relationAttach ℤ (2 * m) (bottWedgeSurj m)
private abbrev bottPres (m : ℕ) : TopCat.{0} := presentation ℤ (2 * m) (bottWedgeSurj m)
private abbrev bottPresBase (m : ℕ) : bottPres m := presentationBase ℤ (2 * m) (bottWedgeSurj m)

/-- The `(2m + 2)`-nd Eilenberg–Mac Lane factor `K(ℤ, 2m + 2)` (`\label{def:sct-ffpl-bott}`). -/
def bottFactor (m : ℕ) : TopCat.{0} :=
  killHomotopyGroups (2 * m + 3) (bottPres m) (bottPresBase m)
/-- Basepoint of `bottFactor m` (`\label{def:sct-ffpl-bott}`). -/
def bottFactorBase (m : ℕ) : bottFactor m :=
  killHomotopyGroupsIncl (2 * m + 3) (bottPres m) (bottPresBase m) (bottPresBase m)
private theorem isEM_bottFactor (m : ℕ) :
    IsEilenbergMacLaneSpace (Multiplicative ℤ) (2 * m + 2) (bottFactor m) (bottFactorBase m) :=
  isEilenbergMacLaneSpace_killHomotopyGroups_presentation ℤ (2 * m) (bottWedgeSurj m)
    (exists_surjective_singularHomology_wedge ℤ (2 * m)).choose_spec
private def bottPresHomologyEquiv (m : ℕ) : (H2 m).obj (bottPres m) ≃ₗ[ℤ] ℤ :=
  (((H2 m).map (cellAttachmentIncl (bottRel m))).hom.quotKerEquivOfSurjective
    (surjective_singularHomologyMap_cellAttachmentIncl (bottRel m) ℤ)).symm.trans
    ((Submodule.quotEquivOfEq _ _ (ker_singularHomologyMap_presentation ℤ (2 * m)
        (bottWedgeSurj m))).trans
      ((bottWedgeSurj m).quotKerEquivOfSurjective
        (exists_surjective_singularHomology_wedge ℤ (2 * m)).choose_spec))
private theorem bottPresHomologyEquiv_incl (m : ℕ) (w : (H2 m).obj (sphereWedge ℤ (2 * m + 2))) :
    bottPresHomologyEquiv m (((H2 m).map (cellAttachmentIncl (bottRel m))).hom w) =
      bottWedgeSurj m w := by
  let e1 := ((H2 m).map (cellAttachmentIncl (bottRel m))).hom.quotKerEquivOfSurjective
    (surjective_singularHomologyMap_cellAttachmentIncl (bottRel m) ℤ)
  have hmk : e1.symm (((H2 m).map (cellAttachmentIncl _)).hom w) = Submodule.Quotient.mk w :=
    e1.injective (LinearEquiv.apply_symm_apply e1 _)
  change ((bottWedgeSurj m).quotKerEquivOfSurjective
      (exists_surjective_singularHomology_wedge ℤ (2 * m)).choose_spec)
    ((Submodule.quotEquivOfEq _ _ (ker_singularHomologyMap_presentation ℤ (2 * m)
      (bottWedgeSurj m))) (e1.symm _)) = _
  rw [hmk]
  rfl
private def bottPresPiEquiv (m : ℕ) :
    Additive (π_ (2 * m + 2) (bottPres m) (bottPresBase m)) ≃+ ℤ :=
  (HomotopyGroup.hurewiczAddEquiv
    (subsingleton_homotopyGroup_presentation ℤ (2 * m) (bottWedgeSurj m))).trans
    (bottPresHomologyEquiv m).toAddEquiv
private def bottPresPiMulEquiv (m : ℕ) :
    π_ (2 * m + 2) (bottPres m) (bottPresBase m) ≃* Multiplicative ℤ where
  toFun g := Multiplicative.ofAdd (bottPresPiEquiv m (Additive.ofMul g))
  invFun z := Additive.toMul ((bottPresPiEquiv m).symm (Multiplicative.toAdd z))
  left_inv _ := by simp
  right_inv _ := by simp
  map_mul' a b := by
    change Multiplicative.ofAdd (bottPresPiEquiv m (Additive.ofMul a + Additive.ofMul b)) = _
    rw [map_add, ofAdd_add]

/-- Isomorphism `π_{2m+2}(bottFactor m) ≃* Multiplicative ℤ` (`\label{def:sct-ffpl-bott}`). -/
def bottFactorPiEquiv (m : ℕ) :
    π_ (2 * m + 2) (bottFactor m) (bottFactorBase m) ≃* Multiplicative ℤ :=
  (killHomotopyGroupsHomotopyGroupMulEquiv (2 * m + 3) (bottPres m) (bottPresBase m)
    (2 * m + 2) (Nat.lt_succ_self _)).symm.trans (bottPresPiMulEquiv m)
private theorem exists_bottFactorMap_realizing (m : ℕ) (α : ℤ →ₗ[ℤ] ℤ) :
    ∃ (F : bottFactor m ⟶ bottFactor m) (hF : F (bottFactorBase m) = bottFactorBase m),
      ∀ x : π_ (2 * m + 2) (bottFactor m) (bottFactorBase m),
        bottFactorPiEquiv m (HomotopyGroup.map F.hom hF x) =
          Multiplicative.ofAdd (α (Multiplicative.toAdd (bottFactorPiEquiv m x))) := by
  obtain ⟨f, hf_base, hfθ⟩ := exists_singularHomologyMap_cellAttachmentIncl_comp_eq
    (ψ := bottWedgeSurj m) (subsingleton_homotopyGroup_presentation ℤ (2 * m) (bottWedgeSurj m))
    ((bottPresHomologyEquiv m).symm.toLinearMap ∘ₗ α)
  have hHf : ∀ y : (H2 m).obj (bottPres m),
      bottPresHomologyEquiv m (((H2 m).map f).hom y) = α (bottPresHomologyEquiv m y) := fun y ↦ by
    obtain ⟨w, rfl⟩ := surjective_singularHomologyMap_cellAttachmentIncl (bottRel m) ℤ y
    have hc : ((H2 m).map f).hom (((H2 m).map (cellAttachmentIncl _)).hom w) =
        ((H2 m).map (cellAttachmentIncl _ ≫ f)).hom w := by
      rw [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply]
    rw [hc, hfθ, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply, bottPresHomologyEquiv_incl]
  have hf_pi : ∀ a : π_ (2 * m + 2) (bottPres m) (bottPresBase m),
      bottPresPiEquiv m (Additive.ofMul (HomotopyGroup.map f.hom hf_base a)) =
        α (bottPresPiEquiv m (Additive.ofMul a)) := fun a ↦ by
    dsimp only [bottPresPiEquiv, AddEquiv.trans_apply, LinearEquiv.coe_toAddEquiv]
    rw [HomotopyGroup.hurewiczAddEquiv_apply_eq_hurewiczIntHom,
      HomotopyGroup.hurewiczAddEquiv_apply_eq_hurewiczIntHom,
      HomotopyGroup.hurewiczIntHom_map, TopCat.ofHom_hom]
    exact hHf _
  let ι : bottPres m ⟶ bottFactor m :=
    killHomotopyGroupsIncl (2 * m + 3) (bottPres m) (bottPresBase m)
  have hbase_comp : (f ≫ ι) (bottPresBase m) = bottFactorBase m := by
    rw [ConcreteCategory.comp_apply, hf_base]
    rfl
  obtain ⟨F0, hF_eq0⟩ := (f ≫ ι).exists_killHomotopyGroupsIncl_comp_eq (n := 2 * m + 3)
    (fun k hk ↦ hbase_comp.symm ▸ (isEM_bottFactor m).subsingleton_homotopyGroup (by omega))
  let F : bottFactor m ⟶ bottFactor m := F0
  have hF_eq : ι ≫ F = f ≫ ι := hF_eq0
  have hF_base : F (bottFactorBase m) = bottFactorBase m := by
    change F (ι (bottPresBase m)) = bottFactorBase m
    rw [← ConcreteCategory.comp_apply, hF_eq, hbase_comp]
  refine ⟨F, hF_base, fun x ↦ ?_⟩
  let eι : π_ (2 * m + 2) (bottPres m) (bottPresBase m) ≃*
      π_ (2 * m + 2) (bottFactor m) (bottFactorBase m) :=
    killHomotopyGroupsHomotopyGroupMulEquiv (2 * m + 3) (bottPres m) (bottPresBase m)
      (2 * m + 2) (Nat.lt_succ_self _)
  obtain ⟨a, rfl⟩ := eι.surjective x
  have hFx : HomotopyGroup.map F.hom hF_base (eι a) = eι (HomotopyGroup.map f.hom hf_base a) :=
    (congrArg (HomotopyGroup.map F.hom hF_base)
      (killHomotopyGroupsHomotopyGroupMulEquiv_apply _ _ _ _ _ a)).trans
      ((HomotopyGroup.map_comp_apply F.hom hF_base ι.hom rfl a).trans
        ((HomotopyGroup.map_congr (congrArg TopCat.Hom.hom hF_eq) _ _ a).trans
          ((HomotopyGroup.map_comp_apply ι.hom rfl f.hom hf_base a).symm.trans
            (killHomotopyGroupsHomotopyGroupMulEquiv_apply _ _ _ _ _ _).symm)))
  rw [hFx]
  change bottPresPiMulEquiv m (eι.symm (eι (HomotopyGroup.map f.hom hf_base a))) =
    Multiplicative.ofAdd (α (Multiplicative.toAdd (bottPresPiMulEquiv m (eι.symm (eι a)))))
  rw [MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply]
  exact congrArg Multiplicative.ofAdd (hf_pi a)

/-- Explicit `TopCat.{0}` model of `BU ≃_w ∏_{m ≥ 0} K(ℤ, 2m + 2)` (`\label{def:sct-ffpl-bott}`). -/
abbrev bottSpace : TopCat.{0} := TopCat.of (∀ m : ℕ, bottFactor m)
/-- Basepoint of `bottSpace` (`\label{def:sct-ffpl-bott}`). -/
abbrev bottSpaceBase : bottSpace := fun m ↦ bottFactorBase m
/-- All odd homotopy groups `π_{2m+1}(bottSpace)` vanish (`\label{prop:sct-ffpl-bott}`). -/
theorem subsingleton_homotopyGroup_odd_bottSpace (m : ℕ) :
    Subsingleton (π_ (2 * m + 1) bottSpace bottSpaceBase) := by
  have _ : ∀ j : ℕ, Subsingleton (π_ (2 * m + 1) (bottFactor j) (bottSpaceBase j)) := fun j ↦
    (isEM_bottFactor j).subsingleton_homotopyGroup (by omega)
  exact HomotopyGroup.subsingleton_pi
/-- Bott isomorphism `π_{2m+2}(bottSpace) ≃* Multiplicative ℤ` (`\label{prop:sct-ffpl-bott}`). -/
def bottSpacePiEquiv (m : ℕ) :
    π_ (2 * m + 2) bottSpace bottSpaceBase ≃* Multiplicative ℤ :=
  let eCoord : (∀ j : ℕ, π_ (2 * m + 2) (bottFactor j) (bottSpaceBase j)) ≃*
      π_ (2 * m + 2) (bottFactor m) (bottFactorBase m) :=
    { toFun := fun f ↦ f m
      invFun := fun y j ↦ if hj : j = m then
        cast (congrArg (fun k ↦ π_ (2 * m + 2) (bottFactor k) (bottSpaceBase k)) hj.symm) y else 1
      left_inv := fun f ↦ funext fun j ↦ by
        by_cases hj : j = m
        · subst hj
          simp
        · exact ((isEM_bottFactor j).subsingleton_homotopyGroup (by omega)).elim _ _
      right_inv := fun _ ↦ by simp
      map_mul' := fun _ _ ↦ rfl }
  ((HomotopyGroup.piMulEquiv (N := Fin (2 * m + 2)) bottSpaceBase).trans eCoord).trans
    (bottFactorPiEquiv m)
/-- Based endomorphism `bottFactor m ⟶ bottFactor m` realizing `(q^(m+1) - 1) · id`
(`\label{def:sct-ffpl-bott}`). -/
def adamsPsiSubOneFactorMap (q m : ℕ) : bottFactor m ⟶ bottFactor m :=
  (exists_bottFactorMap_realizing m (adamsPsiSubOneHom q (m + 1)).toIntLinearMap).choose
private theorem adamsPsiSubOneFactorMap_base (q m : ℕ) :
    adamsPsiSubOneFactorMap q m (bottFactorBase m) = bottFactorBase m :=
  (exists_bottFactorMap_realizing m (adamsPsiSubOneHom q (m + 1)).toIntLinearMap).choose_spec.choose
private theorem adamsPsiSubOneFactorMap_act (q m : ℕ)
    (x : π_ (2 * m + 2) (bottFactor m) (bottFactorBase m)) :
    bottFactorPiEquiv m (HomotopyGroup.map (adamsPsiSubOneFactorMap q m).hom
      (adamsPsiSubOneFactorMap_base q m) x) =
      Multiplicative.ofAdd (adamsPsiSubOneHom q (m + 1)
        (Multiplicative.toAdd (bottFactorPiEquiv m x))) :=
  (exists_bottFactorMap_realizing m
    (adamsPsiSubOneHom q (m + 1)).toIntLinearMap).choose_spec.choose_spec x
/-- Genuine `TopCat.{0}` Adams difference endomorphism `ψ^q - 1 : bottSpace ⟶ bottSpace`
(`\label{def:sct-ffpl-bott}`). -/
def adamsPsiSubOneMap (q : ℕ) : bottSpace ⟶ bottSpace :=
  TopCat.ofHom (ContinuousMap.pi fun m ↦ (adamsPsiSubOneFactorMap q m).hom.comp
    (ContinuousMap.eval m))
/-- `adamsPsiSubOneMap q` preserves `bottSpaceBase` (`\label{prop:sct-ffpl-bott}`). -/
theorem adamsPsiSubOneMap_base (q : ℕ) : adamsPsiSubOneMap q bottSpaceBase = bottSpaceBase :=
  funext fun m ↦ adamsPsiSubOneFactorMap_base q m
/-- Action of `adamsPsiSubOneMap q` on `π_{2m+2}(bottSpace)` (`\label{prop:sct-ffpl-bott}`). -/
theorem bottSpacePiEquiv_adamsPsiSubOneMap (q m : ℕ)
    (a : π_ (2 * m + 2) bottSpace bottSpaceBase) :
    bottSpacePiEquiv m (HomotopyGroup.map (adamsPsiSubOneMap q).hom (adamsPsiSubOneMap_base q) a) =
      Multiplicative.ofAdd (adamsPsiSubOneHom q (m + 1)
        (Multiplicative.toAdd (bottSpacePiEquiv m a))) := by
  have hcomm : (ContinuousMap.eval m).comp (adamsPsiSubOneMap q).hom =
      (adamsPsiSubOneFactorMap q m).hom.comp (ContinuousMap.eval m) := ContinuousMap.ext fun _ ↦ rfl
  dsimp only [bottSpacePiEquiv, MulEquiv.trans_apply, MulEquiv.coe_mk, Equiv.coe_fn_mk]
  rw [HomotopyGroup.piMulEquiv_apply, HomotopyGroup.piMulEquiv_apply, HomotopyGroup.map_comp_apply,
    HomotopyGroup.map_congr hcomm _ (adamsPsiSubOneFactorMap_base q m),
    ← HomotopyGroup.map_comp_apply]
  exact adamsPsiSubOneFactorMap_act q m _
/-- Explicit `TopCat.{0}` model of `BGL(𝔽_q)^+ ≃_w hofib(ψ^q - 1)` (`\label{def:sct-ffpl-bott}`). -/
abbrev quillenFiniteFieldSpace (q : ℕ) : TopCat.{0} :=
  TopCat.of (MappingPathFiber (adamsPsiSubOneMap q).hom (adamsPsiSubOneMap q bottSpaceBase))
/-- Basepoint of `quillenFiniteFieldSpace q` (`\label{def:sct-ffpl-bott}`). -/
abbrev quillenFiniteFieldBase (q : ℕ) : quillenFiniteFieldSpace q :=
  (TopCat.Hom.homotopyFiberBasepoint (adamsPsiSubOneMap q) bottSpaceBase).1
/-- **Unconditional Quillen Finite-Field Homotopy Groups on `quillenFiniteFieldSpace q`**
(`\label{thm:sct-ffpl-quillen-space}`). -/
theorem quillenFiniteFieldSpace_homotopyGroups {q : ℕ} (hq : 2 ≤ q) {i : ℕ} (hi : 2 ≤ i) :
    Subsingleton (π_ (2 * i - 2) (quillenFiniteFieldSpace q) (quillenFiniteFieldBase q)) ∧
      Nonempty (π_ (2 * (i - 2) + 1) (quillenFiniteFieldSpace q) (quillenFiniteFieldBase q) ≃*
        Multiplicative (ZMod (adamsOrder q (i - 1)))) ∧
      Finite (π_ (2 * i - 3) (quillenFiniteFieldSpace q) (quillenFiniteFieldBase q)) ∧
      Nat.card (π_ (2 * i - 3) (quillenFiniteFieldSpace q) (quillenFiniteFieldBase q)) =
        q ^ (i - 1) - 1 ∧
      ∀ g : π_ (2 * (i - 2) + 1) (quillenFiniteFieldSpace q) (quillenFiniteFieldBase q),
        g ^ (q ^ (i - 1) - 1) =
          (1 : π_ (2 * (i - 2) + 1) (quillenFiniteFieldSpace q) (quillenFiniteFieldBase q)) :=
  quillen_adams_fiber_structure (adamsPsiSubOneMap q) (adamsPsiSubOneMap_base q)
    (𝟙 (quillenFiniteFieldSpace q)) rfl ContinuousMap.IsWeakHomotopyEquivalence.id
    subsingleton_homotopyGroup_odd_bottSpace bottSpacePiEquiv hq
    (bottSpacePiEquiv_adamsPsiSubOneMap q) hi
/-- Unconditional identification `π_1(quillenFiniteFieldSpace (Fintype.card Fq)) ≃* Fqˣ`
(`\label{thm:sct-ffpl-quillen-space}`). -/
def quillenFiniteFieldSpacePi1EquivUnits (Fq : Type*) [Field Fq] [Fintype Fq] :
    π_ 1 (quillenFiniteFieldSpace (Fintype.card Fq))
      (quillenFiniteFieldBase (Fintype.card Fq)) ≃* Fqˣ :=
  (adamsFiberOddHomotopyGroupMulEquiv (adamsPsiSubOneMap (Fintype.card Fq))
    (adamsPsiSubOneMap_base (Fintype.card Fq)) Fintype.one_lt_card 0
    (subsingleton_homotopyGroup_odd_bottSpace 0) (bottSpacePiEquiv 0)
    (bottSpacePiEquiv_adamsPsiSubOneMap (Fintype.card Fq) 0)).trans (quillenK1UnitsEquiv Fq)
end BottAdamsConstruction

/-! ### 3. Categorical Away-from-`r` Serre Localization and Primary Dévissage -/

section CategoricalAwayDevissage

open ZeroObject
attribute [local instance] essentiallySmall_serreQuotient
variable (F₀ : Type) [Field F₀] [NumberField F₀] (r : ℕ) [hr : Fact r.Prime]

/-- Height-one prime ideals of `𝓞 F₀` lying above `r` (`\label{def:sct-ffpl-devissage}`). -/
@[expose] def primesAboveFinset : Finset (HeightOneSpectrum (𝓞 F₀)) :=
  (PaperLib.NumberTheory.Iwasawa.finite_primesAboveSet F₀ hr.out.ne_zero).toFinset
/-- Membership in `primesAboveFinset F₀ r` (`\label{def:sct-ffpl-devissage}`). -/
@[simp]
theorem mem_primesAboveFinset_iff {v : HeightOneSpectrum (𝓞 F₀)} :
    v ∈ primesAboveFinset F₀ r ↔ (r : 𝓞 F₀) ∈ v.asIdeal := by
  rw [primesAboveFinset, Set.Finite.mem_toFinset,
      PaperLib.NumberTheory.Iwasawa.mem_primesAboveSet_iff]
/-- Away-from-`r` residue target `∀ v ∣ r, ZMod (|𝔽_v|^k - 1)`
(`\label{def:sct-ffpl-devissage}`). -/
abbrev awayResidueTarget (k : ℕ) : Type :=
  ∀ v : primesAboveFinset F₀ r, ZMod (adamsOrder (Nat.card (𝓞 F₀ ⧸ v.1.asIdeal)) k)
/-- Finitely generated `r`-power torsion `𝓞 F₀`-modules (`\label{def:sct-ffpl-devissage}`). -/
@[expose] def rPowerTorsionFG : ObjectProperty (FGModuleCat.{0} (𝓞 F₀)) :=
  fun M ↦ ∀ x : M, ∃ n : ℕ, ((r : 𝓞 F₀) ^ n) • x = 0
/-- `rPowerTorsionFG F₀ r` is a Serre class (`\label{thm:sct-ffpl-devissage}`). -/
instance instIsSerreClassRPowerTorsionFG : (rPowerTorsionFG F₀ r).IsSerreClass where
  exists_zero := by
    refine ⟨(0 : FGModuleCat.{0} (𝓞 F₀)), isZero_zero _, fun _ ↦ ⟨0, ?_⟩⟩
    have _ : Subsingleton ((0 : FGModuleCat.{0} (𝓞 F₀)) : Type) :=
      ModuleCat.subsingleton_of_isZero
        ((forget₂ (FGModuleCat.{0} (𝓞 F₀)) (ModuleCat.{0} (𝓞 F₀))).map_isZero (isZero_zero _))
    exact Subsingleton.elim _ _
  prop_of_mono {M N} f _ hN := fun x ↦ by
    obtain ⟨n, hn⟩ := hN (f.hom.hom x)
    exact ⟨n, (ModuleCat.mono_iff_injective f.hom).mp
      (inferInstance : Mono ((forget₂ (FGModuleCat.{0} (𝓞 F₀)) (ModuleCat.{0} (𝓞 F₀))).map f))
      (by rw [LinearMap.map_smul, hn, map_zero])⟩
  prop_of_epi {M N} f _ hM := fun y ↦ by
    obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective f.hom).mp
      (inferInstance : Epi ((forget₂ (FGModuleCat.{0} (𝓞 F₀)) (ModuleCat.{0} (𝓞 F₀))).map f)) y
    obtain ⟨n, hn⟩ := hM x
    exact ⟨n, by rw [← LinearMap.map_smul, hn, map_zero]⟩
  prop_X₂_of_shortExact {S} hS h₁ h₃ := fun x ↦ by
    let F := forget₂ (FGModuleCat.{0} (𝓞 F₀)) (ModuleCat.{0} (𝓞 F₀))
    have hexact : Function.Exact S.f.hom.hom S.g.hom.hom :=
      (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact (S.map F)).mp
        (hS.map_of_exact F).exact
    obtain ⟨n₃, hn₃⟩ := h₃ (S.g.hom.hom x)
    obtain ⟨y, hy⟩ := (hexact (((r : 𝓞 F₀) ^ n₃) • x)).mp (by rw [LinearMap.map_smul, hn₃])
    obtain ⟨n₁, hn₁⟩ := h₁ y
    exact ⟨n₁ + n₃, by rw [pow_add, mul_smul, ← hy, ← LinearMap.map_smul, hn₁, map_zero]⟩
omit hr in
/-- **Away-from-`r` Exact `K₀`-Localization Sequence** (`\label{thm:sct-ffpl-devissage}`). -/
theorem exact_away_rPower_k0_localization :
    Function.Exact (inclusionK0Map.{0, 0} (rPowerTorsionFG F₀ r))
        (serreQuotientK0Map.{0, 0} (rPowerTorsionFG F₀ r)) ∧
      Function.Surjective (serreQuotientK0Map.{0, 0} (rPowerTorsionFG F₀ r)) :=
  ⟨exact_inclusion_serreQuotientK0Map.{0, 0, 0} (rPowerTorsionFG F₀ r),
    serreQuotientK0Map_surjective.{0, 0} (rPowerTorsionFG F₀ r)⟩
/-- **Away-from-`r` Primary Dévissage Decomposition** (`\label{thm:sct-ffpl-devissage}`). -/
theorem rPowerTorsionFG_primary_devissage
    (M : FGModuleCat.{0} (𝓞 F₀)) (hM : rPowerTorsionFG F₀ r M) :
    Module.IsTorsion (𝓞 F₀) M ∧
      HasFiniteSubcatFiltration (isPrimeResidueTorsionObj (𝓞 F₀)) (ModuleCat.of (𝓞 F₀) M) ∧
      DirectSum.IsInternal
        (fun p : (UniqueFactorizationMonoid.factors
            (⊤ : Submodule (𝓞 F₀) M).annihilator).toFinset ↦
          Submodule.torsionBySet (𝓞 F₀) M
            (p ^ (UniqueFactorizationMonoid.factors
              (⊤ : Submodule (𝓞 F₀) M).annihilator).count ↑p : Ideal (𝓞 F₀))) ∧
      ∀ p ∈ UniqueFactorizationMonoid.factors (⊤ : Submodule (𝓞 F₀) M).annihilator,
        (r : 𝓞 F₀) ∈ p := by
  classical
  have hTor : Module.IsTorsion (𝓞 F₀) M := fun x ↦ by
    obtain ⟨n, hn⟩ := hM x
    exact ⟨⟨(r : 𝓞 F₀) ^ n,
      mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n (Nat.cast_ne_zero.mpr hr.out.ne_zero))⟩, hn⟩
  obtain ⟨s, hs⟩ := (Module.finite_def (R := 𝓞 F₀) (M := M)).mp inferInstance
  choose exp hexp using fun x : M ↦ hM x
  let N : ℕ := s.sup exp
  have hN_ann : (r : 𝓞 F₀) ^ N ∈ (⊤ : Submodule (𝓞 F₀) M).annihilator := by
    rw [Submodule.mem_annihilator]
    intro x _
    refine Submodule.span_induction (fun y hy ↦ ?_) (smul_zero _)
      (fun _ _ _ _ hu hv ↦ by rw [smul_add, hu, hv, add_zero])
      (fun _ _ _ hu ↦ by rw [smul_comm, hu, smul_zero]) (hs ▸ Submodule.mem_top : x ∈ _)
    dsimp only [N]
    rw [← Nat.sub_add_cancel (Finset.le_sup (f := exp) hy), pow_add, mul_smul, hexp y, smul_zero]
  refine ⟨hTor, hasFiniteSubcatFiltration_of_isTorsion (R := 𝓞 F₀) M hTor,
    isInternal_prime_power_torsion_dedekind (R := 𝓞 F₀) M hTor, fun p hp ↦ ?_⟩
  have hp_prime : Prime p := UniqueFactorizationMonoid.prime_of_factor p hp
  exact ((Ideal.prime_iff_isPrime hp_prime.ne_zero).mp hp_prime).mem_of_pow_mem N
    (Ideal.le_of_dvd (UniqueFactorizationMonoid.dvd_of_mem_factors hp) hN_ann)
/-- Cardinality, annihilation, and `r`-coprimality of `awayResidueTarget F₀ r k`
(`\label{prop:sct-ffpl-residue-target}`). -/
theorem residuePiZMod_card_annihilate_coprime {k : ℕ} (hk : 1 ≤ k) :
    Finite (awayResidueTarget F₀ r k) ∧
      Nat.card (awayResidueTarget F₀ r k) = primeResidueOrder F₀ r k ∧
      (∀ z : awayResidueTarget F₀ r k, primeResidueOrder F₀ r k • z = 0) ∧
      Nat.Coprime r (Nat.card (awayResidueTarget F₀ r k)) ∧
      IsUnit ((primeResidueOrder F₀ r k : ℕ) : ℤ_[r]) := by
  have _ : ∀ v : primesAboveFinset F₀ r,
      NeZero (adamsOrder (Nat.card (𝓞 F₀ ⧸ v.1.asIdeal)) k) := fun v ↦ by
    have _ : v.1.asIdeal.IsMaximal := v.1.isMaximal
    have hpos := (one_le_adamsOrder (show 2 ≤ Nat.card (𝓞 F₀ ⧸ v.1.asIdeal) from
      two_le_residueCard_of_mem F₀ r v.1.asIdeal ((mem_primesAboveFinset_iff F₀ r).mp v.2)) hk).2.1
    exact ⟨by omega⟩
  have hcard : Nat.card (awayResidueTarget F₀ r k) = primeResidueOrder F₀ r k := by
    rw [Nat.card_pi]
    simp only [Nat.card_zmod]
    exact (Finset.prod_coe_sort (primesAboveFinset F₀ r)
      (fun v ↦ adamsOrder (Nat.card (𝓞 F₀ ⧸ v.asIdeal)) k)).trans rfl
  have hann : ∀ z : awayResidueTarget F₀ r k, primeResidueOrder F₀ r k • z = 0 := fun z ↦
    funext fun v ↦ by
      obtain ⟨t, ht⟩ : adamsOrder (Nat.card (𝓞 F₀ ⧸ v.1.asIdeal)) k ∣ primeResidueOrder F₀ r k :=
        Finset.dvd_prod_of_mem _ v.2
      change primeResidueOrder F₀ r k • z v = 0
      rw [ht, nsmul_eq_mul, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_mul]
  have hcop := (coprime_resOrder F₀ r hk).2
  exact ⟨inferInstance, hcard, hann, hcard ▸ hcop.symm,
    (isUnit_natCast_padicInt_iff_coprime r (primeResidueOrder F₀ r k)).mpr hcop.symm⟩
end CategoricalAwayDevissage

/-! ### 4. Quillen's Dedekind Away-from-`r` Localization Sequence & `ℤ_[r]`-Tensor Surjectivity -/

section DedekindAwayLocalization

variable (F₀ : Type) [Field F₀] [NumberField F₀] (r : ℕ) [hr : Fact r.Prime]

/-- `TopCat.{0}` residue-fiber space `∏_{v ∣ r} BGL(𝔽_v)^+` (`\label{def:sct-ffpl-res-fiber}`). -/
abbrev residueFiberSpace : TopCat.{0} :=
  TopCat.of (∀ v : primesAboveFinset F₀ r,
    quillenFiniteFieldSpace (Nat.card (𝓞 F₀ ⧸ v.1.asIdeal)))
/-- Basepoint of `residueFiberSpace F₀ r` (`\label{def:sct-ffpl-res-fiber}`). -/
abbrev residueFiberBase : residueFiberSpace F₀ r :=
  fun v ↦ quillenFiniteFieldBase (Nat.card (𝓞 F₀ ⧸ v.1.asIdeal))
/-- Even-degree vanishing `Subsingleton (π_{2i-2}(residueFiberSpace F₀ r))` for `i ≥ 2`
(`\label{prop:sct-ffpl-res-fiber}`). -/
theorem subsingleton_homotopyGroup_even_residueFiberSpace {i : ℕ} (hi : 2 ≤ i) :
    Subsingleton (π_ (2 * i - 2) (residueFiberSpace F₀ r) (residueFiberBase F₀ r)) := by
  have _ : ∀ v : primesAboveFinset F₀ r,
      Subsingleton (π_ (2 * i - 2) (quillenFiniteFieldSpace (Nat.card (𝓞 F₀ ⧸ v.1.asIdeal)))
        (residueFiberBase F₀ r v)) := fun v ↦ by
    have _ : v.1.asIdeal.IsMaximal := v.1.isMaximal
    exact (quillenFiniteFieldSpace_homotopyGroups
      (two_le_residueCard_of_mem F₀ r v.1.asIdeal ((mem_primesAboveFinset_iff F₀ r).mp v.2)) hi).1
  exact HomotopyGroup.subsingleton_pi
/-- Odd-degree isomorphism `π_{2m+1}(residueFiberSpace F₀ r) ≃* ∏_{v ∣ r} ZMod (|𝔽_v|^{m+1} - 1)`
(`\label{prop:sct-ffpl-res-fiber}`). -/
def residueFiberOddMulEquiv (m : ℕ) :
    π_ (2 * m + 1) (residueFiberSpace F₀ r) (residueFiberBase F₀ r) ≃*
      ∀ v : primesAboveFinset F₀ r,
        Multiplicative (ZMod (adamsOrder (Nat.card (𝓞 F₀ ⧸ v.1.asIdeal)) (m + 1))) :=
  (HomotopyGroup.piMulEquiv (N := Fin (2 * m + 1)) (residueFiberBase F₀ r)).trans
    (MulEquiv.piCongrRight fun v ↦
      have _ : v.1.asIdeal.IsMaximal := v.1.isMaximal
      adamsFiberOddHomotopyGroupMulEquiv
        (adamsPsiSubOneMap (Nat.card (𝓞 F₀ ⧸ v.1.asIdeal)))
        (adamsPsiSubOneMap_base (Nat.card (𝓞 F₀ ⧸ v.1.asIdeal)))
        (two_le_residueCard_of_mem F₀ r v.1.asIdeal ((mem_primesAboveFinset_iff F₀ r).mp v.2)) m
        (subsingleton_homotopyGroup_odd_bottSpace m) (bottSpacePiEquiv m)
        (bottSpacePiEquiv_adamsPsiSubOneMap (Nat.card (𝓞 F₀ ⧸ v.1.asIdeal)) m))
/-- Exact order `Nat.card (π_{2i-3}(residueFiberSpace F₀ r)) = primeResidueOrder F₀ r (i - 1)`
(`\label{prop:sct-ffpl-res-fiber}`). -/
theorem natCard_homotopyGroup_odd_residueFiberSpace {i : ℕ} (hi : 2 ≤ i) :
    Finite (π_ (2 * i - 3) (residueFiberSpace F₀ r) (residueFiberBase F₀ r)) ∧
      Nat.card (π_ (2 * i - 3) (residueFiberSpace F₀ r) (residueFiberBase F₀ r)) =
        primeResidueOrder F₀ r (i - 1) := by
  set m : ℕ := i - 2
  let e := (HomotopyGroup.congrEquiv (finCongr (show 2 * i - 3 = 2 * m + 1 by omega))).trans
    ((residueFiberOddMulEquiv F₀ r m).toEquiv.trans
      (Equiv.piCongrRight fun _ ↦ Multiplicative.toAdd))
  have hres := residuePiZMod_card_annihilate_coprime F₀ r (k := m + 1) (Nat.succ_pos m)
  have _ : Finite (awayResidueTarget F₀ r (m + 1)) := hres.1
  exact ⟨Finite.of_equiv _ e.symm, by rw [Nat.card_congr e, hres.2.1, show i - 1 = m + 1 by omega]⟩
/-- Additive pushforward `Additive (π_{2m+2} X_int) →+ Additive (π_{2m+2} X_loc)`
(`\label{def:sct-ffpl-loc-seq}`). -/
@[expose] def locPushforwardAddHom {X_int X_loc : TopCat.{0}} (j : X_int ⟶ X_loc)
    (x_int : X_int) (m : ℕ) :
    Additive (π_ (2 * m + 2) X_int x_int) →+ Additive (π_ (2 * m + 2) X_loc (j x_int)) :=
  MonoidHom.toAdditive (HomotopyGroup.mapHom (N := Fin (2 * m + 2)) j.hom rfl)
variable {X_int X_loc : TopCat.{0}} (j : X_int ⟶ X_loc) (x_int : X_int)
  (w : residueFiberSpace F₀ r ⟶ TopCat.of (MappingPathFiber j.hom (j x_int)))
  (hw_base : w (residueFiberBase F₀ r) = (TopCat.Hom.homotopyFiberBasepoint j x_int).1)
  (hw : w.hom.IsWeakHomotopyEquivalence)
/-- Additive residue boundary homomorphism (`\label{def:sct-ffpl-loc-seq}`). -/
def locBoundaryResHom (m : ℕ) :
    Additive (π_ (2 * m + 2) X_loc (j x_int)) →+ awayResidueTarget F₀ r (m + 1) :=
  let eW := MulEquiv.ofBijective (HomotopyGroup.mapHom (N := Fin (2 * m + 1)) w.hom hw_base)
    (bijective_mapHom_of_isWeak w hw_base hw (2 * m))
  let eToPi : Multiplicative (awayResidueTarget F₀ r (m + 1)) ≃*
      (∀ v : primesAboveFinset F₀ r,
        Multiplicative (ZMod (adamsOrder (Nat.card (𝓞 F₀ ⧸ v.1.asIdeal)) (m + 1)))) :=
    { toFun := fun g v ↦ Multiplicative.ofAdd (Multiplicative.toAdd g v)
      invFun := fun g ↦ Multiplicative.ofAdd (fun v ↦ Multiplicative.toAdd (g v))
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  MonoidHom.toAdditive (eToPi.symm.toMonoidHom.comp
    ((residueFiberOddMulEquiv F₀ r m).toMonoidHom.comp
      (eW.symm.toMonoidHom.comp (homotopyFiberConnectHom j x_int (2 * m)))))
/-- Exact four-term additive localization sequence (`\label{def:sct-ffpl-loc-seq}`). -/
@[expose] def awayLocalizationFourTermSeq (m : ℕ) :
    FourTermSeq
      (Additive (π_ (2 * m + 2) (TopCat.of (MappingPathFiber j.hom (j x_int)))
        (TopCat.Hom.homotopyFiberBasepoint j x_int).1))
      (Additive (π_ (2 * m + 2) X_int x_int))
      (Additive (π_ (2 * m + 2) X_loc (j x_int)))
      (awayResidueTarget F₀ r (m + 1)) where
  leftMap := MonoidHom.toAdditive (HomotopyGroup.mapHom (N := Fin (2 * m + 2))
    (TopCat.Hom.homotopyFiberProj j x_int).hom
    (Set.mem_singleton_iff.1 (TopCat.Hom.homotopyFiberBasepoint j x_int).2))
  midMap := locPushforwardAddHom j x_int m
  rightMap := locBoundaryResHom F₀ r j x_int w hw_base hw m
/-- Exactness of `awayLocalizationFourTermSeq` (`\label{thm:sct-ffpl-loc-main}`). -/
theorem exactAtBoth_awayLocalizationFourTermSeq (m : ℕ) :
    ExactAtBoth (awayLocalizationFourTermSeq F₀ r j x_int w hw_base hw m) := by
  refine ⟨?_, ?_⟩
  · ext a
    rw [AddMonoidHom.mem_range, AddMonoidHom.mem_ker]
    have h1 := congrArg (Additive.toMul a ∈ ·) (range_homotopyFiberProj_mapHom j x_int (2 * m + 1))
    rw [MonoidHom.mem_range, MonoidHom.mem_ker] at h1
    change (∃ c, Additive.ofMul (HomotopyGroup.map _ _ (Additive.toMul c)) = a) ↔
      Additive.ofMul (HomotopyGroup.map j.hom rfl (Additive.toMul a)) = 0
    exact ⟨fun ⟨c, hc⟩ ↦ congrArg Additive.ofMul
        (h1.mp ⟨Additive.toMul c, congrArg Additive.toMul hc⟩),
      fun ha ↦ let ⟨c, hc⟩ := h1.mpr (congrArg Additive.toMul ha)
        ⟨Additive.ofMul c, congrArg Additive.ofMul hc⟩⟩
  · ext b
    rw [AddMonoidHom.mem_range, AddMonoidHom.mem_ker]
    have hmem := congrArg (Additive.toMul b ∈ ·) (ker_homotopyFiberConnectHom j x_int (2 * m)).symm
    change (∃ a, Additive.ofMul (HomotopyGroup.map j.hom rfl (Additive.toMul a)) = b) ↔
      locBoundaryResHom F₀ r j x_int w hw_base hw m b = 0
    have hleft : (∃ a, Additive.ofMul (HomotopyGroup.map j.hom rfl (Additive.toMul a)) = b) ↔
        Additive.toMul b ∈ (HomotopyGroup.mapHom (N := Fin (2 * m + 2)) j.hom rfl).range :=
      ⟨fun ⟨a, ha⟩ ↦ ⟨Additive.toMul a, congrArg Additive.toMul ha⟩,
        fun ⟨a, ha⟩ ↦ ⟨Additive.ofMul a, congrArg Additive.ofMul ha⟩⟩
    rw [hleft, hmem, MonoidHom.mem_ker]
    refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
    · dsimp only [locBoundaryResHom]
      change Multiplicative.toAdd _ = 0
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, MonoidHom.comp_apply, h0, map_one, map_one,
        map_one, toAdd_one]
    · dsimp only [locBoundaryResHom] at h0
      have h1 : (residueFiberOddMulEquiv F₀ r m)
          ((MulEquiv.ofBijective (HomotopyGroup.mapHom (N := Fin (2 * m + 1)) w.hom hw_base)
            (bijective_mapHom_of_isWeak w hw_base hw (2 * m))).symm
            (homotopyFiberConnectHom j x_int (2 * m) (Additive.toMul b))) = 1 :=
        funext fun v ↦ congrArg Multiplicative.ofAdd (congrFun h0 v)
      exact (MulEquiv.symm _).injective (((residueFiberOddMulEquiv F₀ r m).injective
        (h1.trans (map_one _).symm)).trans (map_one _).symm)
include w hw_base hw in
/-- **Quillen's Dedekind Away-from-`r` Localization Cokernel Bound and `ℤ_[r]`-Tensor
Surjectivity** (`\label{thm:sct-ffpl-loc-main}`). -/
theorem dedekind_away_localization_cokernel_and_padicTensor (m : ℕ) :
    Function.Injective (locPushforwardAddHom j x_int m) ∧
      (∀ a : Additive (π_ (2 * m + 2) X_loc (j x_int)),
        primeResidueOrder F₀ r (m + 1) • a ∈ (locPushforwardAddHom j x_int m).range) ∧
      Function.Bijective (mapPadicTensor r (locPushforwardAddHom j x_int m)) ∧
      Function.Surjective (mapPadicTensor r (locPushforwardAddHom j x_int m)) ∧
      Function.Bijective (mapLPrimary r (locPushforwardAddHom j x_int m)) ∧
      (∀ n : ℕ, Function.Bijective (mapModLPowQuot r n (locPushforwardAddHom j x_int m))) := by
  let S := awayLocalizationFourTermSeq F₀ r j x_int w hw_base hw m
  have hEx := exactAtBoth_awayLocalizationFourTermSeq F₀ r j x_int w hw_base hw m
  have hw_even := (HomotopyGroup.bijective_map_congr rfl hw_base rfl).mpr
    (hw.bijective (2 * m + 2) (residueFiberBase F₀ r))
  have hsubR := subsingleton_homotopyGroup_even_residueFiberSpace F₀ r (i := m + 2) (by omega)
  rw [show 2 * (m + 2) - 2 = 2 * m + 2 by omega] at hsubR
  have _ : Subsingleton (π_ (2 * m + 2) (fibSpace j x_int) (fibBase j x_int)) :=
    hw_even.2.subsingleton
  have _ : Subsingleton (Additive (π_ (2 * m + 2) (fibSpace j x_int) (fibBase j x_int))) :=
    Additive.toMul.subsingleton
  have hcop_left : Nat.Coprime r
      (Nat.card (Additive (π_ (2 * m + 2) (fibSpace j x_int) (fibBase j x_int)))) := by
    rw [Nat.card_unique]
    exact Nat.coprime_one_right r
  have hres := residuePiZMod_card_annihilate_coprime F₀ r (k := m + 1) (Nat.succ_pos m)
  have _ : Finite (awayResidueTarget F₀ r (m + 1)) := hres.1
  have hinj : Function.Injective (locPushforwardAddHom j x_int m) := by
    rw [← AddMonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro a ha
    rcases (hEx.1 ▸ ha : a ∈ S.leftMap.range) with ⟨c, rfl⟩
    rw [Subsingleton.elim c 0, map_zero]
    exact AddSubgroup.zero_mem _
  have hcoker : ∀ a : Additive (π_ (2 * m + 2) X_loc (j x_int)),
      primeResidueOrder F₀ r (m + 1) • a ∈ (locPushforwardAddHom j x_int m).range := fun a ↦ by
    change primeResidueOrder F₀ r (m + 1) • a ∈ S.midMap.range
    rw [hEx.2, AddMonoidHom.mem_ker, map_nsmul]
    exact hres.2.2.1 _
  have hbij := bijective_mapPadicTensor_of_coprime r S hEx hcop_left hres.2.2.2.1
  exact ⟨hinj, hcoker, hbij, hbij.2,
    bijective_mapLPrimary_of_coprime r S hEx hcop_left hres.2.2.2.1,
    fun n ↦ bijective_mapModLPowQuot_of_coprime r n S hEx hcop_left hres.2.2.2.1⟩
include w hw_base hw in
/-- Index-`i` (`2 ≤ i`) restatement of injectivity and `primeResidueOrder F₀ r (i - 1)` power
annihilation on `π_{2(i-2)+2}` (`\label{thm:sct-ffpl-loc-main}`). -/
theorem dedekind_away_localization_pow_mem_range {i : ℕ} (hi : 2 ≤ i) :
    2 * (i - 2) + 2 = 2 * i - 2 ∧
      Function.Injective
        (HomotopyGroup.mapHom (N := Fin (2 * (i - 2) + 2)) j.hom (rfl : j x_int = j x_int)) ∧
      ∀ g : π_ (2 * (i - 2) + 2) X_loc (j x_int),
        g ^ (primeResidueOrder F₀ r (i - 1)) ∈
          (HomotopyGroup.mapHom (N := Fin (2 * (i - 2) + 2)) j.hom
            (rfl : j x_int = j x_int)).range := by
  have hmain :=
    dedekind_away_localization_cokernel_and_padicTensor F₀ r j x_int w hw_base hw (i - 2)
  refine ⟨by omega, fun a₁ a₂ h12 ↦
    congrArg Additive.toMul (hmain.1 (congrArg Additive.ofMul h12)), fun g ↦ ?_⟩
  obtain ⟨a, ha⟩ := hmain.2.1 (Additive.ofMul g)
  refine ⟨Additive.toMul a, ?_⟩
  rw [show i - 1 = i - 2 + 1 by omega]
  exact congrArg Additive.toMul ha
include w hw_base hw in
/-- **Soulé Coherent Mod-`r^m` Tower Pullback on Topological Higher K-Groups**
(`\label{cor:sct-ffpl-soule-pullback}`). -/
theorem soule_pullback_modTower_topK (m : ℕ) (wt : ℤ) (M : ℕ)
    (chPos : ∀ k : ℕ, Additive (π_ (2 * m + 2) X_loc (j x_int)) →+
      MinLocusModPowH2 F₀ r wt (k + 1))
    (hcohPos : ∀ (k : ℕ) (a : Additive (π_ (2 * m + 2) X_loc (j x_int))),
      minLocusStep F₀ r wt (Nat.le_succ (k + 1)) (chPos (k + 1) a) = chPos k a)
    (hcokerPos : ∀ (k : ℕ) (y : MinLocusModPowH2 F₀ r wt (k + 1)),
      M.factorial • y ∈ (chPos k).range) :
    IsCoherentChernTower F₀ r wt
        (pullbackModTower F₀ r wt (locPushforwardAddHom j x_int m) chPos) ∧
      ∀ (k : ℕ) (y : MinLocusModPowH2 F₀ r wt k),
        M.factorial • y ∈
          (pullbackModTower F₀ r wt (locPushforwardAddHom j x_int m) chPos k).range :=
  pullback_modTower F₀ r wt M (coprime_resOrder F₀ r (Nat.succ_pos m)).2
    (locPushforwardAddHom j x_int m)
    (dedekind_away_localization_cokernel_and_padicTensor F₀ r j x_int w hw_base hw m).2.1
    chPos hcohPos hcokerPos
include w hw_base hw in
/-- **Transport to Karoubi–Villamayor `AlgebraicK`** (`\label{cor:sct-ffpl-soule-pullback}`). -/
theorem kv_away_localization_of_top_comparison {i : ℕ} (hi : 2 ≤ i)
    (eInt : AlgebraicK (𝓞 F₀) (2 * i - 2) ≃+ Additive (π_ (2 * (i - 2) + 2) X_int x_int))
    (eLoc : AlgebraicK (AwayPrimeInt F₀ r) (2 * i - 2) ≃+
      Additive (π_ (2 * (i - 2) + 2) X_loc (j x_int)))
    (hcomm : ∀ x, eLoc (algebraicKMap (intToAwayPrime F₀ r) (2 * i - 2) x) =
      locPushforwardAddHom j x_int (i - 2) (eInt x)) :
    ∀ a : AlgebraicK (AwayPrimeInt F₀ r) (2 * i - 2),
      primeResidueOrder F₀ r (i - 1) • a ∈
        (algebraicKMap (intToAwayPrime F₀ r) (2 * i - 2)).range := fun a ↦ by
  obtain ⟨y, hy⟩ := (dedekind_away_localization_cokernel_and_padicTensor
    F₀ r j x_int w hw_base hw (i - 2)).2.1 (eLoc a)
  refine ⟨eInt.symm y, eLoc.injective ?_⟩
  rw [hcomm, AddEquiv.apply_symm_apply, map_nsmul, show i - 1 = i - 2 + 1 by omega, hy]
end DedekindAwayLocalization

/-! ### 5. Concrete Ground Witnesses and Sharpness Counterexamples -/

section GroundAndSharpness

/-- Scoped primality instances for `3` and `5` (`\label{prop:sct-ffpl-ground}`). -/
scoped instance instPrimeThree : Fact (Nat.Prime 3) := ⟨by decide⟩
scoped instance instPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- The unique height-one prime ideal `(3)` of `𝓞 ℚ` (`\label{prop:sct-ffpl-ground}`). -/
@[expose] def ratThreePrime : HeightOneSpectrum (𝓞 ℚ) where
  asIdeal := Ideal.span {(3 : 𝓞 ℚ)}
  isPrime := (isMaximal_and_residueCard_rat_span_prime 3).1.isPrime
  ne_bot := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.mpr (by decide)

private def homeomorphOfEq {α : Type*} (F : α → TopCat.{0}) {a b : α} (h : a = b) :
    F a ≃ₜ F b := h ▸ Homeomorph.refl (F a)
private lemma homeomorphOfEq_self {α : Type*} (F : α → TopCat.{0}) {a : α} (h : a = a) :
    homeomorphOfEq F h = Homeomorph.refl (F a) := by
  rw [Subsingleton.elim h rfl]
  rfl
private lemma homeomorphOfEq_base {α : Type*} (F : α → TopCat.{0}) (b : ∀ a, F a)
    {x y : α} (h : x = y) : homeomorphOfEq F h (b x) = b y := by
  cases h
  rfl
private def piUniqueHomeomorph {ι : Type*} (F : ι → TopCat.{0}) (i₀ : ι) (huniq : ∀ i, i = i₀) :
    TopCat.of (∀ i, F i) ≃ₜ F i₀ where
  toFun f := f i₀
  invFun y i := homeomorphOfEq F (huniq i).symm y
  left_inv f := funext fun i ↦ by
    rcases huniq i with rfl
    dsimp only
    rw [homeomorphOfEq_self]
    rfl
  right_inv y := by
    dsimp only
    rw [homeomorphOfEq_self]
    rfl
  continuous_toFun := continuous_apply i₀
  continuous_invFun := continuous_pi fun i ↦ by
    rcases huniq i with rfl
    rw [homeomorphOfEq_self]
    exact continuous_id

/-- Over `ℚ`, `primesAboveFinset ℚ 3 = {ratThreePrime}`, residue card `3`, and order `8`
(`\label{prop:sct-ffpl-ground}`). -/
theorem rat_three_primesAbove_and_primeResidueOrder :
    primesAboveFinset ℚ 3 = {ratThreePrime} ∧
      Nat.card (𝓞 ℚ ⧸ ratThreePrime.asIdeal) = 3 ∧
      primeResidueOrder ℚ 3 2 = 8 := by
  have hcard3 : Nat.card (𝓞 ℚ ⧸ ratThreePrime.asIdeal) = 3 :=
    (isMaximal_and_residueCard_rat_span_prime 3).2
  have hset : primesAboveFinset ℚ 3 = {ratThreePrime} := by
    ext v
    rw [mem_primesAboveFinset_iff, Finset.mem_singleton]
    refine ⟨fun hv ↦ HeightOneSpectrum.ext
      (((isMaximal_and_residueCard_rat_span_prime 3).1.eq_of_le
        v.isPrime.ne_top (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hv))).symm), ?_⟩
    rintro rfl
    exact Ideal.subset_span (Set.mem_singleton _)
  have hord : primeResidueOrder ℚ 3 2 = 8 := by
    change ∏ v ∈ primesAboveFinset ℚ 3, ((Nat.card (𝓞 ℚ ⧸ v.asIdeal)) ^ 2 - 1) = 8
    rw [hset, Finset.prod_singleton, hcard3]
    decide
  exact ⟨hset, hcard3, hord⟩
/-- Ground verification of Quillen's Finite-Field Theorem over `ZMod 3` (`i = 3`) and `ZMod 5`
(`i = 2`) (`\label{prop:sct-ffpl-ground}`). -/
theorem ground_quillen_finiteField_zmod3_zmod5 :
    Subsingleton (π_ 4 (quillenFiniteFieldSpace 3) (quillenFiniteFieldBase 3)) ∧
      Nat.card (π_ 3 (quillenFiniteFieldSpace 3) (quillenFiniteFieldBase 3)) = 8 ∧
      Nat.Coprime 3 8 ∧
      Subsingleton (π_ 2 (quillenFiniteFieldSpace 5) (quillenFiniteFieldBase 5)) ∧
      Nonempty (π_ 1 (quillenFiniteFieldSpace 5) (quillenFiniteFieldBase 5) ≃* (ZMod 5)ˣ) ∧
      Nat.card (π_ 1 (quillenFiniteFieldSpace 5) (quillenFiniteFieldBase 5)) = 4 := by
  have h3 := quillen_finiteField_fiber_structure (adamsPsiSubOneMap 3) (adamsPsiSubOneMap_base 3)
    (𝟙 (quillenFiniteFieldSpace 3)) rfl ContinuousMap.IsWeakHomotopyEquivalence.id
    subsingleton_homotopyGroup_odd_bottSpace bottSpacePiEquiv (ZMod 3) 3
    (fun m a ↦ by simpa [ZMod.card] using bottSpacePiEquiv_adamsPsiSubOneMap 3 m a)
    (i := 3) (by decide)
  have h5 := quillenFiniteFieldSpace_homotopyGroups (q := 5) (by decide) (i := 2) (by decide)
  have e5 : π_ 1 (quillenFiniteFieldSpace 5) (quillenFiniteFieldBase 5) ≃* (ZMod 5)ˣ :=
    Eq.mp (congrArg (fun n ↦ π_ 1 (quillenFiniteFieldSpace n) (quillenFiniteFieldBase n) ≃*
      (ZMod 5)ˣ) (ZMod.card 5)) (quillenFiniteFieldSpacePi1EquivUnits (ZMod 5))
  exact ⟨h3.1, by simpa [ZMod.card] using h3.2.2.2.1, by decide, h5.1, ⟨e5⟩, h5.2.2.2.1⟩
/-- **Non-Degenerate Infinite-Group `TopCat.{0}` Ground Witness over `ℚ` at `r = 3`, `i = 3`**
(`\label{prop:sct-ffpl-ground}`). -/
theorem ground_dedekind_away_localization_rat_three :
    primeResidueOrder ℚ 3 2 = 8 ∧
      Function.Injective (locPushforwardAddHom (adamsPsiSubOneMap 3) bottSpaceBase 1) ∧
      ¬ Function.Surjective (locPushforwardAddHom (adamsPsiSubOneMap 3) bottSpaceBase 1) ∧
      (∀ a : Additive (π_ 4 bottSpace (adamsPsiSubOneMap 3 bottSpaceBase)),
        8 • a ∈ (locPushforwardAddHom (adamsPsiSubOneMap 3) bottSpaceBase 1).range) ∧
      Function.Surjective (mapPadicTensor 3
        (locPushforwardAddHom (adamsPsiSubOneMap 3) bottSpaceBase 1)) ∧
      Function.Bijective (mapPadicTensor 3
        (locPushforwardAddHom (adamsPsiSubOneMap 3) bottSpaceBase 1)) := by
  have hrat := rat_three_primesAbove_and_primeResidueOrder
  have hmem : ratThreePrime ∈ primesAboveFinset ℚ 3 := hrat.1 ▸ Finset.mem_singleton_self _
  have huniq : ∀ v : primesAboveFinset ℚ 3, v = ⟨ratThreePrime, hmem⟩ := fun v ↦
    Subtype.ext (Finset.mem_singleton.mp (hrat.1 ▸ v.2))
  let eRat : residueFiberSpace ℚ 3 ≃ₜ quillenFiniteFieldSpace 3 :=
    (piUniqueHomeomorph (fun v : primesAboveFinset ℚ 3 ↦
        quillenFiniteFieldSpace (Nat.card (𝓞 ℚ ⧸ v.1.asIdeal)))
      ⟨ratThreePrime, hmem⟩ huniq).trans (homeomorphOfEq quillenFiniteFieldSpace hrat.2.1)
  let w : residueFiberSpace ℚ 3 ⟶ fibSpace (adamsPsiSubOneMap 3) bottSpaceBase :=
    TopCat.ofHom ⟨eRat, eRat.continuous⟩
  have hw_base : w (residueFiberBase ℚ 3) = fibBase (adamsPsiSubOneMap 3) bottSpaceBase :=
    homeomorphOfEq_base quillenFiniteFieldSpace quillenFiniteFieldBase hrat.2.1
  have hmain := dedekind_away_localization_cokernel_and_padicTensor ℚ 3 (adamsPsiSubOneMap 3)
    bottSpaceBase w hw_base eRat.toHomotopyEquiv.isWeakHomotopyEquivalence 1
  have hnot_surj : ¬ Function.Surjective
      (locPushforwardAddHom (adamsPsiSubOneMap 3) bottSpaceBase 1) := fun hsurj ↦ by
    let eB' := (basepointEqMulEquiv (adamsPsiSubOneMap_base 3) 3).trans (bottSpacePiEquiv 1)
    obtain ⟨a, ha⟩ := hsurj (Additive.ofMul (eB'.symm (Multiplicative.ofAdd 1)))
    have h1 := congrArg (fun z ↦ Multiplicative.toAdd (eB' (Additive.toMul z))) ha
    change Multiplicative.toAdd (eB' (HomotopyGroup.map (adamsPsiSubOneMap 3).hom rfl
        (Additive.toMul a))) = Multiplicative.toAdd (eB' (eB'.symm (Multiplicative.ofAdd 1))) at h1
    rw [MulEquiv.trans_apply, basepointEqMulEquiv_map (adamsPsiSubOneMap 3)
        (adamsPsiSubOneMap_base 3), bottSpacePiEquiv_adamsPsiSubOneMap 3 1,
      MulEquiv.apply_symm_apply, toAdd_ofAdd, toAdd_ofAdd,
      (adamsPsiSubOneHom_eq_adamsOrder_mul (by decide : 2 ≤ 3) (by decide : 1 ≤ 2) _).1] at h1
    change (8 : ℤ) * _ = 1 at h1
    omega
  have h8 : ∀ a : Additive (π_ 4 bottSpace (adamsPsiSubOneMap 3 bottSpaceBase)),
      8 • a ∈ (locPushforwardAddHom (adamsPsiSubOneMap 3) bottSpaceBase 1).range := fun a ↦ by
    have ha := hmain.2.1 a
    rw [show primeResidueOrder ℚ 3 (1 + 1) = 8 from hrat.2.2] at ha
    exact ha
  exact ⟨hrat.2.2, hmain.1, hnot_surj, h8, hmain.2.2.2.1, hmain.2.2.1⟩
/-- **Sharpness Counterexample 1 (`q = 1`)** (`\label{prop:sct-ffpl-sharpness}`). -/
theorem sharpness_quillen_finiteField_q_eq_one :
    ¬ Subsingleton (π_ 2 (quillenFiniteFieldSpace 1) (quillenFiniteFieldBase 1)) := by
  intro hsub
  have hsurj : Function.Surjective (HomotopyGroup.mapHom (N := Fin 2)
      (fibProj (adamsPsiSubOneMap 1) bottSpaceBase).hom
      (fibProj_base (adamsPsiSubOneMap 1) bottSpaceBase)) := fun a ↦ by
    change a ∈ (HomotopyGroup.mapHom (N := Fin 2)
      (fibProj (adamsPsiSubOneMap 1) bottSpaceBase).hom _).range
    rw [range_homotopyFiberProj_mapHom (adamsPsiSubOneMap 1) bottSpaceBase 1, MonoidHom.mem_ker]
    let eB' := (basepointEqMulEquiv (adamsPsiSubOneMap_base 1) 1).trans (bottSpacePiEquiv 0)
    apply eB'.injective
    rw [map_one, MulEquiv.trans_apply, HomotopyGroup.mapHom_apply,
      basepointEqMulEquiv_map (adamsPsiSubOneMap 1) (adamsPsiSubOneMap_base 1),
      bottSpacePiEquiv_adamsPsiSubOneMap 1 0 a]
    change Multiplicative.ofAdd ((1 : ℤ) ^ 1 * _ - _) = 1
    simp
  have _ : Subsingleton (π_ 2 bottSpace bottSpaceBase) := hsurj.subsingleton
  have hsubZ : Subsingleton (Multiplicative ℤ) := (bottSpacePiEquiv 0).surjective.subsingleton
  exact Int.one_ne_zero (congrArg Multiplicative.toAdd
    (hsubZ.elim (Multiplicative.ofAdd (1 : ℤ)) (Multiplicative.ofAdd (0 : ℤ))))
/-- **Sharpness Counterexample 2 (`i = 1`)** (`\label{prop:sct-ffpl-sharpness}`). -/
theorem sharpness_degree_one_away_localization_fails :
    ¬ Nat.Coprime 3 (adamsOrder 3 0) ∧
      dedekindRatBoundaryHom (TauCeti.AlgebraicK1.ofUnits ℚ twoRatUnit) ≠ 1 ∧
      ¬ Function.Surjective (mapPadicTensor 3 (AddMonoidHom.inl (ZMod 2) ℤ)) := by
  refine ⟨by decide, dedekindRatBoundaryHom_two_ne_one, fun hsurj ↦ ?_⟩
  have hcop : Nat.Coprime 3 (Nat.card (ZMod 2)) := by
    rw [Nat.card_zmod]
    decide
  have _ : Subsingleton (ℤ_[3] ⊗[ℤ] ZMod 2) := subsingleton_padicTensor_of_coprime 3 (ZMod 2) hcop
  have hsubCod : Subsingleton (ℤ_[3] ⊗[ℤ] (ZMod 2 × ℤ)) := hsurj.subsingleton
  let rid3 := TensorProduct.rid ℤ ℤ_[3]
  have hproj := congrArg (fun t ↦ rid3 (mapPadicTensor 3 (AddMonoidHom.snd (ZMod 2) ℤ) t))
    (hsubCod.elim ((1 : ℤ_[3]) ⊗ₜ[ℤ] ((0, 1) : ZMod 2 × ℤ)) 0)
  simp [rid3] at hproj
/-- **Sharpness Counterexample 3 (tame prime `7 ≠ 3`)** (`\label{prop:sct-ffpl-sharpness}`). -/
theorem sharpness_uninverted_tame_prime_noncoprime :
    ¬ Nat.Coprime 3 (adamsOrder 7 1) ∧
      ¬ Subsingleton (ℤ_[3] ⊗[ℤ] ZMod (adamsOrder 7 1)) ∧
      ¬ Function.Surjective (mapPadicTensor 3 (0 : Unit →+ ZMod (adamsOrder 7 1))) := by
  have hdvd : 3 ∣ adamsOrder 7 1 := by decide
  have hnot_sub : ¬ Subsingleton (ℤ_[3] ⊗[ℤ] ZMod (adamsOrder 7 1)) := fun hsub ↦ by
    let cast3 : ZMod (adamsOrder 7 1) →+* ZMod 3 := ZMod.castHom hdvd (ZMod 3)
    let bil : ℤ_[3] →ₗ[ℤ] ZMod (adamsOrder 7 1) →ₗ[ℤ] ZMod 3 :=
      LinearMap.mk₂ ℤ (fun z a ↦ PadicInt.toZMod z * cast3 a)
        (fun _ _ _ ↦ by rw [map_add, add_mul])
        (fun _ _ _ ↦ by
          rw [zsmul_eq_mul, zsmul_eq_mul, map_mul, map_intCast]
          ring)
        (fun _ _ _ ↦ by rw [map_add, mul_add])
        (fun _ _ _ ↦ by
          rw [zsmul_eq_mul, zsmul_eq_mul, map_mul, map_intCast]
          ring)
    have h1 := congrArg (TensorProduct.lift bil)
      (hsub.elim ((1 : ℤ_[3]) ⊗ₜ[ℤ] (1 : ZMod (adamsOrder 7 1))) 0)
    simp only [TensorProduct.lift.tmul, map_zero] at h1
    change PadicInt.toZMod 1 * cast3 1 = 0 at h1
    rw [map_one, map_one, one_mul] at h1
    exact one_ne_zero h1
  refine ⟨by decide, hnot_sub, fun hsurj ↦ hnot_sub ?_⟩
  have _ : Subsingleton (ℤ_[3] ⊗[ℤ] Unit) := ⟨fun x y ↦ by
    have h0 : ∀ t : ℤ_[3] ⊗[ℤ] Unit, t = 0 := fun t ↦ by
      induction t using TensorProduct.inductionOn with
      | tmul _ u => exact (show u = 0 from rfl) ▸ TensorProduct.tmul_zero _ _
      | add _ _ ha hb => rw [ha, hb, add_zero]
    exact (h0 x).trans (h0 y).symm⟩
  exact hsurj.subsingleton
end GroundAndSharpness

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.FinitePlusLoc
