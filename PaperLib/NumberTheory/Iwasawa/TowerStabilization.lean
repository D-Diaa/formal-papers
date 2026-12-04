/-
Copyright (c) 2026 The PaperLib contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.Iwasawa.GrowthFormula
public import PaperLib.NumberTheory.Iwasawa.LayerClassModule

import PaperLib.NumberTheory.Iwasawa.Nakayama
import Mathlib.FieldTheory.Galois.Abelian
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.KrullTopology
import Mathlib.GroupTheory.Sylow
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import TauCeti.Algebra.Module.Torsion.EulerQuotient
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Rational
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Quotient
import TauCeti.FieldTheory.Galois.Restriction
import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.HilbertTower
import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RayClassField
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Transport
import TauCeti.NumberTheory.NumberField.UnramifiedTower
import TauCeti.NumberTheory.Padics.Module
import TauCeti.NumberTheory.RamificationInertia.Galois
import TauCeti.NumberTheory.RamificationInertia.HilbertTheory.Compositum
import TauCeti.NumberTheory.RamificationInertia.NumberField
import TauCeti.NumberTheory.RamificationInertia.SeparableDegree
import TauCeti.NumberTheory.RamificationInertia.Tower
import TauCeti.NumberTheory.RamificationInertia.Unramified
import TauCeti.RingTheory.DedekindDomain.Different.Derivative
import TauCeti.RingTheory.IsGaloisGroup.IntegralClosure
import TauCeti.RingTheory.Iwasawa.VerticalBlock
import TauCeti.RingTheory.PowerSeries.Weierstrass.Norm
import TauCeti.RingTheory.QuotSMulTop
import TauCeti.RingTheory.RegularLocalRing.PowerSeries

/-!
# Shifted $\mathbb{Z}_p$-Towers, Ramification Onset, and $\nu_{p, 0, m}$-Quotient Growth

This module establishes the Galois-theoretic, ramification-theoretic, and $\Lambda$-module
bridges for finite layers of $\mathbb{Z}_p$-towers over number fields: shifted $\mathbb{Z}_p$-towers
and cyclotomic level filtrations, ramification persistence and Hilbert-finiteness obstructions,
profinite compactness, and $\nu_{p, 0, m}(X)$-quotient growth with its $\mu > 0$ $p$-torsion bound.

## Main declarations

* `Iwasawa.padicIntClosedLevelEquiv`, `Iwasawa.instIsZpExtensionZpLayer`,
  `Iwasawa.zpLayerShiftEquiv`, `Iwasawa.absCyclotomicZpChar`,
  `Iwasawa.exists_level_fixingSubgroup_map_zpLayer`,
  `Iwasawa.isUnramifiedIn_adjoin_of_pow_eq_one`, `Iwasawa.isPrimitiveRoot_of_pow_prime_pow`:
  shifted $\mathbb{Z}_p$-tower structure, cyclotomic level filtration, and root-of-unity bridges.
* `Iwasawa.ramificationIdx_zpLayer_succ_of_not_unramified`,
  `Iwasawa.ramificationIdx_and_isUnramifiedAt_zpLayer_shift`,
  `Iwasawa.not_forall_unramified_zpLayer`: ramification persistence, shifted-layer transport, and
  Hilbert-finiteness obstruction in $\mathbb{Z}_p$-towers of number fields.
* `Iwasawa.nonempty_iInter_of_antitone_isClosed`, `Iwasawa.exists_compat_of_antitone_finite`,
  `Iwasawa.isClosed_sum_mk_smul_eq`, `Iwasawa.isTorsion_of_finite_quotSMulTop_nuSeries_one`,
  `Iwasawa.exists_natCard_quotSMulTop_nuSeries_zero_and_mu_zero`: profinite inverse-limit
  compactness, torsion criterion, and $\nu_{p, 0, m}$-quotient growth with $\mu > 0$ $p$-torsion
  rank lower bound.
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IsLocalRing NumberField
open PowerSeries TauCeti TauCeti.ClassFieldTheory
open scoped NumberField Topology Pointwise nonZeroDivisors Polynomial PowerSeries

open Iwasawa

namespace PaperLib.NumberTheory.Iwasawa

/-! ### 1. Shifted $\mathbb{Z}_p$-Extensions and Layer Transitivity -/

section ShiftedZpTower

/-- Continuous multiplicative isomorphism $\mathbb{Z}_p \simeq p^m \mathbb{Z}_p$ sending $x \in
\mathbb{Z}_p$ to $p^m x$. -/
def padicIntClosedLevelEquiv (p : ℕ) [hp : Fact p.Prime] (m : ℕ) :
    Multiplicative ℤ_[p] ≃ₜ* (padicIntClosedLevel p m).toSubgroup :=
  let fwd : Multiplicative ℤ_[p] →* (padicIntClosedLevel p m).toSubgroup :=
    { toFun := fun x ↦ ⟨Multiplicative.ofAdd ((p : ℤ_[p]) ^ m * x.toAdd),
        (mem_padicIntClosedLevel_iff p).mpr ⟨x.toAdd, rfl⟩⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun x y ↦ Subtype.ext (by simp [mul_add]) }
  have hbij : Function.Bijective fwd :=
    ⟨fun x y hxy ↦ by
      have hpm0 : (p : ℤ_[p]) ^ m ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.mpr hp.out.ne_zero)
      have hval : (p : ℤ_[p]) ^ m * x.toAdd = (p : ℤ_[p]) ^ m * y.toAdd := by
        simpa [fwd] using congrArg (fun z : (padicIntClosedLevel p m).toSubgroup ↦ z.1.toAdd) hxy
      exact Multiplicative.toAdd.injective (mul_left_cancel₀ hpm0 hval),
     fun ⟨y, hy⟩ ↦ by
      obtain ⟨z, hz⟩ := (mem_padicIntClosedLevel_iff p).mp hy
      exact ⟨Multiplicative.ofAdd z,
        Subtype.ext (Multiplicative.toAdd.injective (by simpa [fwd] using hz.symm))⟩⟩
  let e : Multiplicative ℤ_[p] ≃* (padicIntClosedLevel p m).toSubgroup :=
    MulEquiv.ofBijective fwd hbij
  have hcont : Continuous e :=
    (continuous_ofAdd.comp (continuous_const.mul continuous_toAdd)).subtype_mk _
  ContinuousMulEquiv.mk e hcont
    (hcont.continuous_symm_of_equiv_compact_to_t2 (f := e.toEquiv))

private def fixingSubgroupEquivGal {K L : Type*} [Field K] [Field L] [Algebra K L]
    [IsGalois K L] (F : IntermediateField K L) [FiniteDimensional K F]
    (hclosed : IsClosed (F.fixingSubgroup : Set Gal(L/K))) :
    F.fixingSubgroup ≃ₜ* Gal(L/F) := by
  have : IsGalois F L := IsGalois.tower_top_of_isGalois K F L
  let e : F.fixingSubgroup ≃* Gal(L/F) :=
    { toFun := fun σ ↦ { toRingEquiv := σ.1.toRingEquiv, commutes' := fun x ↦ σ.2 x }
      invFun := fun g ↦ ⟨g.restrictScalars K, fun x ↦ g.commutes x⟩
      left_inv := fun _ ↦ Subtype.ext (AlgEquiv.ext fun _ ↦ rfl)
      right_inv := fun _ ↦ AlgEquiv.ext fun _ ↦ rfl
      map_mul' := fun _ _ ↦ AlgEquiv.ext fun _ ↦ rfl }
  have hcont : Continuous e := by
    refine continuous_of_continuousAt_one e.toMonoidHom (continuousAt_def.mpr fun U hU ↦ ?_)
    rw [map_one] at hU
    obtain ⟨MF, hMF_fin, hMF_U⟩ := (krullTopology_mem_nhds_one_iff F L U).mp hU
    have : FiniteDimensional F MF := hMF_fin
    let MK : IntermediateField K L := MF.restrictScalars K
    have : FiniteDimensional K MK := FiniteDimensional.trans K F MF
    rw [nhds_subtype_eq_comap, Filter.mem_comap]
    refine ⟨MK.fixingSubgroup,
      (IntermediateField.fixingSubgroup_isOpen MK).mem_nhds MK.fixingSubgroup.one_mem, ?_⟩
    intro σ hσ
    apply hMF_U
    exact fun ⟨x, hx⟩ ↦ hσ ⟨x, hx⟩
  have : CompactSpace F.fixingSubgroup := isCompact_iff_compactSpace.mp hclosed.isCompact
  have : T2Space Gal(L/F) := krullTopology_t2
  exact ContinuousMulEquiv.mk e hcont
    (hcont.continuous_symm_of_equiv_compact_to_t2 (f := e.toEquiv))

private def shiftedZpGaloisEquiv (p : ℕ) [Fact p.Prime] (K L : Type*) [Field K] [Field L]
    [Algebra K L] [IsZpExtension p K L] (e : ℕ) (κ : Gal(L/K) ≃ₜ* Multiplicative ℤ_[p]) :
    Gal(L/zpLayer p K L e) ≃ₜ* Multiplicative ℤ_[p] := by
  let F := zpLayer p K L e
  have hfix : F.fixingSubgroup = (zpGaloisLevel p K L e).toSubgroup :=
    fixingSubgroup_zpLayer p K L e
  have hcl : IsClosed (F.fixingSubgroup : Set Gal(L/K)) :=
    hfix ▸ (zpGaloisLevel p K L e).toOpenSubgroup.isClosed
  have hmap : ∀ σ : F.fixingSubgroup, κ σ.1 ∈ (padicIntClosedLevel p e).toSubgroup := fun σ ↦ by
    have hmem : σ.1 ∈ zpGaloisLevel p K L e := (SetLike.ext_iff.mp hfix σ.1).mp σ.2
    exact (mem_padicIntClosedLevel_iff p).mpr
      ((mem_zpGaloisLevel_iff_of_equiv p K L κ).mp hmem)
  have hpre : ∀ y : (padicIntClosedLevel p e).toSubgroup,
      κ.symm y.1 ∈ F.fixingSubgroup := fun y ↦ by
    rw [hfix]
    change κ.symm y.1 ∈ zpGaloisLevel p K L e
    rw [mem_zpGaloisLevel_iff_of_equiv p K L κ, κ.apply_symm_apply]
    exact (mem_padicIntClosedLevel_iff p).mp y.2
  let e2 : F.fixingSubgroup ≃ₜ* (padicIntClosedLevel p e).toSubgroup :=
    { toFun := fun σ ↦ ⟨κ σ.1, hmap σ⟩
      invFun := fun y ↦ ⟨κ.symm y.1, hpre y⟩
      left_inv := fun σ ↦ Subtype.ext (κ.symm_apply_apply σ.1)
      right_inv := fun y ↦ Subtype.ext (κ.apply_symm_apply y.1)
      map_mul' := fun σ τ ↦ Subtype.ext (map_mul κ σ.1 τ.1)
      continuous_toFun := (κ.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (κ.symm.continuous.comp continuous_subtype_val).subtype_mk _ }
  exact (fixingSubgroupEquivGal F hcl).symm.trans (e2.trans (padicIntClosedLevelEquiv p e).symm)

/-- Over any finite layer `F = zpLayer p K L e` of a $\mathbb{Z}_p$-extension $L / K$, the top
extension $L / F$ is again a $\mathbb{Z}_p$-extension. -/
scoped instance instIsZpExtensionZpLayer (p : ℕ) [Fact p.Prime] (K L : Type*) [Field K] [Field L]
    [Algebra K L] [IsZpExtension p K L] (e : ℕ) :
    IsZpExtension p (zpLayer p K L e) L := by
  obtain ⟨κ⟩ := IsZpExtension.nonempty_galoisEquiv (p := p) (K := K) (L := L)
  exact
    { toIsGalois := IsGalois.tower_top_of_isGalois K (zpLayer p K L e) L
      nonempty_galoisEquiv := ⟨shiftedZpGaloisEquiv p K L e κ⟩ }

private theorem restrictScalars_zpLayer_eq (p : ℕ) [hp : Fact p.Prime] (K L : Type*) [Field K]
    [Field L] [Algebra K L] [IsZpExtension p K L] (e m : ℕ) :
    (zpLayer p (zpLayer p K L e) L m).restrictScalars K = zpLayer p K L (e + m) := by
  let F := zpLayer p K L e
  let Fm := zpLayer p F L m
  have : FiniteDimensional K (Fm.restrictScalars K) := FiniteDimensional.trans K F Fm
  have hfin_ne_top : Fm.restrictScalars K ≠ ⊤ :=
    (finiteDimensional_iff_ne_top p K L (Fm.restrictScalars K)).mp inferInstance
  obtain ⟨k, hk, _⟩ :=
    (eq_top_or_existsUnique_eq_zpLayer p K L (Fm.restrictScalars K)).resolve_left hfin_ne_top
  have hdeg1 : Module.finrank K (Fm.restrictScalars K) = p ^ k := by
    rw [hk, finrank_zpLayer]
  have hdeg2 : Module.finrank K (Fm.restrictScalars K) = p ^ (e + m) := by
    change Module.finrank K Fm = p ^ (e + m)
    rw [← Module.finrank_mul_finrank K F Fm, finrank_zpLayer, finrank_zpLayer, ← pow_add]
  exact hk.trans (congrArg (zpLayer p K L)
    (Nat.pow_right_injective hp.out.one_lt (hdeg1.symm.trans hdeg2)))

/-- Canonical $K$-algebra isomorphism $(K_e)_m \simeq_K K_{e + m}$ identifying the $m$-th layer of
the shifted $\mathbb{Z}_p$-extension $L / K_e$ with the $(e + m)$-th layer of $L / K$. -/
def zpLayerShiftEquiv (p : ℕ) [Fact p.Prime] (K L : Type*) [Field K] [Field L]
    [Algebra K L] [IsZpExtension p K L] (e m : ℕ) :
    zpLayer p (zpLayer p K L e) L m ≃ₐ[K] zpLayer p K L (e + m) :=
  IntermediateField.equivOfEq (restrictScalars_zpLayer_eq p K L e m)

/-- Continuous $\mathbb{Z}_p$-projection of the $p$-adic cyclotomic character on
`Field.absoluteGaloisGroup K`. -/
def absCyclotomicZpChar (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] :
    Field.absoluteGaloisGroup K →ₜ* Multiplicative ℤ_[p] :=
  (ContinuousMonoidHom.snd (ZMod (p ^ padicUnitsDepth p))ˣ (Multiplicative ℤ_[p])).comp
    (((padicIntUnitsEquivZModUnitsProd p) :
      ℤ_[p]ˣ →ₜ* (ZMod (p ^ padicUnitsDepth p))ˣ × Multiplicative ℤ_[p]).comp
      (continuousLocalCyclotomicCharacter p K))

/-- Pointwise evaluation of `absCyclotomicZpChar` via `padicIntUnitsEquivZModUnitsProd`. -/
@[simp]
theorem absCyclotomicZpChar_apply (p : ℕ) [Fact p.Prime] (K : Type*) [Field K]
    (σ : Field.absoluteGaloisGroup K) :
    absCyclotomicZpChar p K σ =
      (padicIntUnitsEquivZModUnitsProd p (localCyclotomicCharacter p K σ)).2 := by
  simp [absCyclotomicZpChar]

/-- **Cyclotomic $\mathbb{Z}_p$-level filtration inside `Field.absoluteGaloisGroup K`.** For any
characteristic-zero field $K$ whose cyclotomic $\mathbb{Z}_p$-extension $K_\infty / K$ is cut out
by `absCyclotomicZpChar p K = 1`, there exists $m_K \in \mathbb{N}$ such that the image of
`absCyclotomicZpChar p K` is $p^{m_K} \mathbb{Z}_p$ and the $n$-th layer $K_{n, p}$ is fixed by the
preimage of $p^{m_K + n} \mathbb{Z}_p$. -/
theorem exists_level_fixingSubgroup_map_zpLayer (p : ℕ) [hp : Fact p.Prime]
    {K : Type*} [Field K] [CharZero K]
    {Kinf : IntermediateField K (AlgebraicClosure K)} [IsZpExtension p K Kinf]
    (hKinf : ∀ σ : Gal(AlgebraicClosure K/K),
      σ ∈ Kinf.fixingSubgroup ↔
        (padicIntUnitsEquivZModUnitsProd p (localCyclotomicCharacter p K σ)).2 = 1) :
    ∃ mK : ℕ,
      (absCyclotomicZpChar p K).range = (padicIntClosedLevel p mK).toSubgroup ∧
      ∀ (n : ℕ) (σ : Gal(AlgebraicClosure K/K)),
        σ ∈ ((zpLayer p K Kinf n).map Kinf.val).fixingSubgroup ↔
          absCyclotomicZpChar p K (σ : Field.absoluteGaloisGroup K) ∈
            (padicIntLevel p (mK + n)).toSubgroup := by
  have hfix : Kinf.fixingSubgroup = (absCyclotomicZpChar p K).ker := SetLike.ext fun σ ↦
    (hKinf σ).trans (Iff.of_eq (congrArg (· = 1) (absCyclotomicZpChar_apply p K σ).symm))
  have hrange_ne_bot : (absCyclotomicZpChar p K).range ≠ ⊥ := by
    intro hbot
    have hKinf_fix_top : Kinf.fixingSubgroup = ⊤ := by
      ext σ
      simp only [Subgroup.mem_top, iff_true]
      have hmem : absCyclotomicZpChar p K σ ∈ (absCyclotomicZpChar p K).range := ⟨σ, rfl⟩
      rw [hbot, Subgroup.mem_bot] at hmem
      exact (hKinf σ).mpr ((absCyclotomicZpChar_apply p K σ).symm.trans hmem)
    have hbot_fix : (⊥ : IntermediateField K (AlgebraicClosure K)).fixingSubgroup = ⊤ := by
      ext τ
      simp
    have hKinf_bot : Kinf = ⊥ := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup Kinf, hKinf_fix_top, ← hbot_fix,
        InfiniteGalois.fixedField_fixingSubgroup]
    have hfin : FiniteDimensional K Kinf := hKinf_bot ▸ inferInstance
    exact not_finiteDimensional_of_isZpExtension p K Kinf hfin
  let Hcl : ClosedSubgroup (Multiplicative ℤ_[p]) :=
    ⟨(absCyclotomicZpChar p K).range,
      (isCompact_range (absCyclotomicZpChar p K).continuous).isClosed⟩
  obtain ⟨mK, hmK, _⟩ := (closedSubgroup_padicInt_eq_bot_or_existsUnique p Hcl).resolve_left
    fun h ↦ hrange_ne_bot (congrArg ClosedSubgroup.toSubgroup h)
  have hrange : (absCyclotomicZpChar p K).range = (padicIntClosedLevel p mK).toSubgroup :=
    congrArg ClosedSubgroup.toSubgroup hmK
  refine ⟨mK, hrange, fun n σ ↦ ?_⟩
  let Habs : Subgroup (Field.absoluteGaloisGroup K) := (absCyclotomicZpChar p K).ker
  have : Habs.Normal := (absCyclotomicZpChar p K).toMonoidHom.normal_ker
  let ψbar : Field.absoluteGaloisGroup K ⧸ Habs ≃* (absCyclotomicZpChar p K).range :=
    QuotientGroup.quotientKerEquivRange (absCyclotomicZpChar p K).toMonoidHom
  have hψbar_cont : Continuous ψbar :=
    (QuotientGroup.isQuotientMap_mk Habs).continuous_iff.mpr
      ((absCyclotomicZpChar p K).continuous.subtype_mk _)
  let ψbarTop : Field.absoluteGaloisGroup K ⧸ Habs ≃ₜ* (absCyclotomicZpChar p K).range :=
    ContinuousMulEquiv.mk ψbar hψbar_cont
      (hψbar_cont.continuous_symm_of_equiv_compact_to_t2 (f := ψbar.toEquiv))
  let rEquiv : (absCyclotomicZpChar p K).range ≃ₜ* (padicIntClosedLevel p mK).toSubgroup :=
    { toMulEquiv := MulEquiv.subgroupCongr hrange
      continuous_toFun := continuous_id.subtype_map fun _ hx ↦ hrange ▸ hx
      continuous_invFun := continuous_id.subtype_map fun _ hx ↦ hrange.symm ▸ hx }
  let qEquiv : Field.absoluteGaloisGroup K ⧸ Habs ≃ₜ* Gal(↥Kinf/K) :=
    absoluteGaloisGroupQuotientEquivOfEq (K := K) (M := Kinf) hfix.symm
  let κK : Gal(↥Kinf/K) ≃ₜ* Multiplicative ℤ_[p] :=
    qEquiv.symm.trans (ψbarTop.trans (rEquiv.trans (padicIntClosedLevelEquiv p mK).symm))
  let σExt : Gal(↥Kinf/K) := AlgEquiv.restrictNormalHom Kinf σ
  have hfix_map : σ ∈ ((zpLayer p K Kinf n).map Kinf.val).fixingSubgroup ↔
      σExt ∈ zpGaloisLevel p K Kinf n := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    constructor
    · intro hσ
      change σExt ∈ (zpGaloisLevel p K Kinf n).toSubgroup
      rw [← fixingSubgroup_zpLayer p K Kinf n, IntermediateField.mem_fixingSubgroup_iff]
      intro y hy
      have hy_mem : Kinf.val y ∈ (zpLayer p K Kinf n).map Kinf.val := by
        rw [IntermediateField.mem_map]
        exact ⟨y, hy, rfl⟩
      exact Kinf.val.injective ((AlgEquiv.restrictNormal_commutes σ Kinf y).trans
        (hσ (Kinf.val y) hy_mem))
    · intro hσ x hx
      rw [IntermediateField.mem_map] at hx
      rcases hx with ⟨y, hy, rfl⟩
      exact (AlgEquiv.restrictNormal_commutes σ Kinf y).symm.trans
        (congrArg Kinf.val ((mem_zpLayer_iff p K Kinf).mp hy σExt hσ))
  rw [hfix_map, mem_zpGaloisLevel_iff_of_equiv p K Kinf κK]
  have hκ_mul : (p : ℤ_[p]) ^ mK * (κK σExt).toAdd =
      (absCyclotomicZpChar p K (σ : Field.absoluteGaloisGroup K)).toAdd := by
    have hq : qEquiv.symm (AlgEquiv.restrictNormalHom Kinf (σ : Field.absoluteGaloisGroup K)) =
        QuotientGroup.mk (s := Habs) (σ : Field.absoluteGaloisGroup K) :=
      absoluteGaloisGroupQuotientEquivOfEq_symm_restrictNormalHom hfix.symm
        (σ : Field.absoluteGaloisGroup K)
    have hr : (rEquiv (ψbarTop (qEquiv.symm σExt))).1 =
        absCyclotomicZpChar p K (σ : Field.absoluteGaloisGroup K) := by
      change (rEquiv (ψbar (qEquiv.symm (AlgEquiv.restrictNormalHom Kinf
        (σ : Field.absoluteGaloisGroup K))))).1 = _
      rw [hq]
      rfl
    change ((padicIntClosedLevelEquiv p mK (κK σExt)).1).toAdd = _
    dsimp only [κK, ContinuousMulEquiv.trans_apply]
    rw [(padicIntClosedLevelEquiv p mK).apply_symm_apply, hr]
  have hpmK0 : (p : ℤ_[p]) ^ mK ≠ 0 := pow_ne_zero mK (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  change (p : ℤ_[p]) ^ n ∣ (κK σExt).toAdd ↔
    absCyclotomicZpChar p K (σ : Field.absoluteGaloisGroup K) ∈ padicIntLevel p (mK + n)
  rw [mem_padicIntLevel_iff p (mK + n), pow_add, ← hκ_mul, mul_dvd_mul_iff_left hpmK0]

/-- Adjoining an $m$-th root of unity $z \in L$ ($m \neq 0$) to a number field $K$ is unramified at
every prime ideal $P$ of $\mathcal{O}_K$ with $m \notin P$. -/
theorem isUnramifiedIn_adjoin_of_pow_eq_one {K L : Type*} [Field K] [NumberField K]
    [Field L] [Algebra K L] {m : ℕ} (hm : m ≠ 0) {z : L} (hz : z ^ m = 1)
    [NumberField (IntermediateField.adjoin K {z})]
    {P : Ideal (𝓞 K)} (hpm : (m : 𝓞 K) ∉ P) :
    Algebra.IsUnramifiedIn (𝓞 (IntermediateField.adjoin K {z})) P := by
  let E := IntermediateField.adjoin K {z}
  let zE : E := ⟨z, IntermediateField.mem_adjoin_simple_self K z⟩
  have hzE : zE ^ m = 1 := Subtype.ext (by simpa [zE] using hz)
  have : Algebra.IsAlgebraic K E :=
    let _ : FiniteDimensional K E := Module.Finite.of_restrictScalars_finite ℚ K E
    inferInstance
  have hfield : IntermediateField.adjoin K {zE} = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x.1 ∈ (IntermediateField.adjoin K {zE}).map E.val := by
      rw [IntermediateField.adjoin_map, Set.image_singleton]
      exact x.2
    rcases hx with ⟨u, hu, hux⟩
    exact (Subtype.ext hux : u = x) ▸ hu
  have hadj : Algebra.adjoin K {zE} = ⊤ :=
    (IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (Algebra.IsAlgebraic.isAlgebraic zE)).symm.trans
      (congrArg IntermediateField.toSubalgebra hfield)
  let xO : 𝓞 E :=
    ⟨zE, (IsIntegral.pow_iff (Nat.pos_of_ne_zero hm)).mp (hzE ▸ isIntegral_one)⟩
  have hxO_pow : xO ^ m = algebraMap (𝓞 K) (𝓞 E) 1 :=
    (IsFractionRing.injective (𝓞 E) E) (by
      rw [map_pow, map_one, map_one]
      exact hzE)
  have hdiff_m : (m : 𝓞 E) ∈ differentIdeal (𝓞 K) (𝓞 E) := by
    simpa using natCast_mul_mem_differentIdeal_of_pow_eq (A := 𝓞 K) (K := K) (L := E)
      (B := 𝓞 E) (x := xO) hadj hxO_pow
  intro Q _ hQlies
  by_contra hQram
  have hm_Q : (m : 𝓞 E) ∈ Q := Ideal.le_of_dvd (dvd_differentIdeal_iff.mpr hQram) hdiff_m
  exact hpm (hQlies.over ▸ Ideal.mem_comap.mpr (by simpa using hm_Q))

/-- Extracting a $p^n$-th root $\eta$ of a primitive $(d q_0)$-th root of unity $\zeta_0$ when
$p \mid q_0$ ($d, q_0 \neq 0$) produces a primitive $(d q_0 p^n)$-th root of unity. -/
theorem isPrimitiveRoot_of_pow_prime_pow {p d q0 n : ℕ} [hp : Fact p.Prime]
    (hd : d ≠ 0) (hpq0 : p ∣ q0) (hq0_ne : q0 ≠ 0) {F : Type*} [Field F] {ζ0 η : F}
    (hζ0 : IsPrimitiveRoot ζ0 (d * q0)) (hη : η ^ p ^ n = ζ0) :
    IsPrimitiveRoot η (d * q0 * p ^ n) := by
  have hN0_pos : 0 < d * q0 := Nat.mul_pos (Nat.pos_of_ne_zero hd) (Nat.pos_of_ne_zero hq0_ne)
  have hη_pow1 : η ^ (d * q0 * p ^ n) = 1 := by
    rw [mul_comm (d * q0) (p ^ n), pow_mul, hη, hζ0.pow_eq_one]
  rcases orderOf_dvd_of_pow_eq_one hη_pow1 with ⟨t, ht⟩
  have ht_eq_one : t = 1 := by
    by_contra ht1
    obtain ⟨r, hr_prime, t', rfl⟩ := Nat.exists_prime_and_dvd ht1
    have hr_dvd_N : r ∣ d * q0 * p ^ n := ⟨orderOf η * t', by
      rw [ht]
      ring⟩
    by_cases hrp : r = p
    · rw [hrp] at ht hr_dvd_N
      cases n with
      | zero =>
        rw [pow_zero, mul_one] at ht
        rw [pow_zero, pow_one] at hη
        subst hη
        rw [← hζ0.eq_orderOf] at ht
        have h1 : 1 = p * t' := Nat.eq_of_mul_eq_mul_left hN0_pos ((mul_one (d * q0)).trans ht)
        rcases t' with _ | t'
        · simp at h1
        · have hle : p ≤ p * (t' + 1) := Nat.le_mul_of_pos_right p (Nat.succ_pos t')
          have hp2 := hp.out.two_le
          omega
      | succ n' =>
        rcases hpq0 with ⟨q1, rfl⟩
        have hdiv : d * q1 * p ^ (n' + 1) = orderOf η * t' :=
          Nat.eq_of_mul_eq_mul_left hp.out.pos
            (calc p * (d * q1 * p ^ (n' + 1)) = d * (p * q1) * p ^ (n' + 1) := by ring
              _ = orderOf η * (p * t') := ht
              _ = p * (orderOf η * t') := by ring)
        have hζ0_pow : ζ0 ^ (d * q1) = 1 := by
          rw [← hη, ← pow_mul, mul_comm (p ^ (n' + 1)) (d * q1), hdiv, pow_mul,
            pow_orderOf_eq_one, one_pow]
        have hq1_ne : q1 ≠ 0 := fun h0 ↦ hq0_ne (by rw [h0, mul_zero])
        have hle := Nat.le_of_dvd
          (Nat.mul_pos (Nat.pos_of_ne_zero hd) (Nat.pos_of_ne_zero hq1_ne))
          (hζ0.dvd_of_pow_eq_one (d * q1) hζ0_pow)
        have hp2 := hp.out.two_le
        nlinarith
    · have hcop_r_pow : r.Coprime (p ^ n) :=
        ((Nat.coprime_primes hr_prime hp.out).mpr hrp).pow_right n
      rcases hcop_r_pow.dvd_of_dvd_mul_right hr_dvd_N with ⟨m0, hm0⟩
      have hdiv : m0 * p ^ n = orderOf η * t' :=
        Nat.eq_of_mul_eq_mul_left hr_prime.pos
          (calc r * (m0 * p ^ n) = (r * m0) * p ^ n := by ring
            _ = d * q0 * p ^ n := by rw [← hm0]
            _ = orderOf η * (r * t') := ht
            _ = r * (orderOf η * t') := by ring)
      have hζ0_pow : ζ0 ^ m0 = 1 := by
        rw [← hη, ← pow_mul, mul_comm (p ^ n) m0, hdiv, pow_mul, pow_orderOf_eq_one, one_pow]
      have hm0_pos : 0 < m0 := Nat.pos_of_ne_zero fun h0 ↦ hN0_pos.ne' (by rw [hm0, h0, mul_zero])
      have hle := Nat.le_of_dvd hm0_pos (hζ0.dvd_of_pow_eq_one m0 hζ0_pow)
      have hr2 := hr_prime.two_le
      nlinarith
  rw [ht_eq_one, mul_one] at ht
  exact IsPrimitiveRoot.iff_orderOf.mpr ht.symm

end ShiftedZpTower

/-! ### 2. Ramification Persistence and Non-Unramifiedness of $\mathbb{Z}_p$-Towers -/

section RamificationPersistence

private lemma unique_order_p_subgroup_le_of_cyclic {p n : ℕ} [hp : Fact p.Prime] {G : Type*}
    [Group G] [Finite G] (e : G ≃* Multiplicative (ZMod (p ^ (n + 1))))
    {N I : Subgroup G} (hN_card : Nat.card N = p) (hI_ne : I ≠ ⊥) :
    N ≤ I := by
  have hG_card : Nat.card G = p ^ (n + 1) := by
    rw [Nat.card_congr e.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hI_p : IsPGroup p I := (IsPGroup.of_card hG_card).to_subgroup I
  have : Nontrivial I := (Subgroup.nontrivial_iff_ne_bot I).mpr hI_ne
  obtain ⟨kI, hkI_pos, hkI⟩ := hI_p.nontrivial_iff_card.mp inferInstance
  let _ : Fintype I := Fintype.ofFinite I
  have hkI_fin : Fintype.card I = p ^ kI := (Nat.card_eq_fintype_card (α := I)).symm.trans hkI
  obtain ⟨x, hx_ord⟩ := exists_prime_orderOf_dvd_card p (hkI_fin ▸ dvd_pow_self p hkI_pos.ne')
  let K0 : Subgroup G :=
    (Subgroup.zpowers (Multiplicative.ofAdd ((p ^ n : ℕ) : ZMod (p ^ (n + 1))))).comap
      e.toMonoidHom
  have hK0_card_le : Nat.card K0 ≤ p := by
    have hmap : K0 = (Subgroup.zpowers
        (Multiplicative.ofAdd ((p ^ n : ℕ) : ZMod (p ^ (n + 1))))).map e.symm.toMonoidHom := by
      ext g
      simp only [K0, Subgroup.mem_comap, Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
      exact ⟨fun hg ↦ ⟨e g, hg, e.symm_apply_apply g⟩,
        fun ⟨_, hy, hgy⟩ ↦ hgy ▸ by simpa using hy⟩
    rw [hmap, Subgroup.card_map_of_injective e.symm.injective, Nat.card_zpowers]
    have hpow_p : (Multiplicative.ofAdd ((p ^ n : ℕ) : ZMod (p ^ (n + 1)))) ^ p = 1 := by
      apply Multiplicative.toAdd.injective
      rw [toAdd_pow, toAdd_ofAdd, toAdd_one, nsmul_eq_mul]
      norm_cast
      rw [mul_comm p (p ^ n), ← pow_succ, ZMod.natCast_self]
    exact Nat.le_of_dvd hp.out.pos (orderOf_dvd_of_pow_eq_one hpow_p)
  have h_pow_p_mem_K0 : ∀ g : G, g ^ p = 1 → g ∈ K0 := by
    intro g hg
    change e g ∈ Subgroup.zpowers (Multiplicative.ofAdd ((p ^ n : ℕ) : ZMod (p ^ (n + 1))))
    let a : ℕ := (e g).toAdd.val
    have ha_eq : (a : ZMod (p ^ (n + 1))) = (e g).toAdd := ZMod.natCast_zmod_val _
    have hpa : ((p * a : ℕ) : ZMod (p ^ (n + 1))) = 0 := by
      have h1 := congrArg (fun z : Multiplicative (ZMod (p ^ (n + 1))) ↦ z.toAdd)
        ((map_pow e g p).symm.trans (hg.symm ▸ map_one e))
      rw [toAdd_pow, toAdd_one, ← ha_eq, nsmul_eq_mul] at h1
      exact_mod_cast h1
    have hdvd : p ^ (n + 1) ∣ p * a := (ZMod.natCast_eq_zero_iff (p * a) (p ^ (n + 1))).mp hpa
    rw [pow_succ'] at hdvd
    rcases (Nat.mul_dvd_mul_iff_left hp.out.pos).mp hdvd with ⟨q, hq⟩
    rw [Subgroup.mem_zpowers_iff]
    refine ⟨(q : ℤ), Multiplicative.toAdd.injective ?_⟩
    rw [zpow_natCast, toAdd_pow, toAdd_ofAdd, ← ha_eq, hq, nsmul_eq_mul]
    push_cast
    ring
  let _ : Fintype N := Fintype.ofFinite N
  have hN_fin : Fintype.card N = p := (Nat.card_eq_fintype_card (α := N)).symm.trans hN_card
  have hN_le_K0 : N ≤ K0 := fun g hg ↦
    h_pow_p_mem_K0 g (congrArg Subtype.val ((hN_fin ▸ pow_card_eq_one : (⟨g, hg⟩ : N) ^ p = 1)))
  have hN_eq_K0 : N = K0 :=
    Subgroup.eq_of_le_of_card_ge hN_le_K0 (hK0_card_le.trans_eq hN_card.symm)
  let Ix : Subgroup G := Subgroup.zpowers x.1
  have hx1_ord : orderOf x.1 = p := (Subgroup.orderOf_mk x.1 x.2).symm.trans hx_ord
  have hIx_card : Nat.card Ix = p := (Nat.card_zpowers x.1).trans hx1_ord
  have hIx_le_K0 : Ix ≤ K0 :=
    Subgroup.zpowers_le.mpr (h_pow_p_mem_K0 x.1 (hx1_ord ▸ pow_orderOf_eq_one x.1))
  have hIx_eq_K0 : Ix = K0 :=
    Subgroup.eq_of_le_of_card_ge hIx_le_K0 (hK0_card_le.trans_eq hIx_card.symm)
  rw [hN_eq_K0, ← hIx_eq_K0]
  exact Subgroup.zpowers_le.mpr x.2

/-- **Stepwise total ramification after onset in a $\mathbb{Z}_p$-tower.** If a maximal ideal $Q$
of $\mathcal{O}_{K_{n + 1}}$ lies over a prime of $\mathcal{O}_{K_n}$ that is already ramified over
$\mathcal{O}_K$, then $Q$ is totally ramified of relative ramification index $p$ over
$\mathcal{O}_{K_n}$. -/
theorem ramificationIdx_zpLayer_succ_of_not_unramified (p : ℕ) [hp : Fact p.Prime]
    {K L : Type*} [Field K] [NumberField K] [Field L] [Algebra K L] [IsZpExtension p K L]
    (n : ℕ) [Algebra (zpLayer p K L n) (zpLayer p K L (n + 1))]
    [IsScalarTower K (zpLayer p K L n) (zpLayer p K L (n + 1))]
    (Q : Ideal (𝓞 (zpLayer p K L (n + 1)))) [Q.IsMaximal]
    (hram : ¬ Algebra.IsUnramifiedAt (𝓞 K) (Q.under (𝓞 (zpLayer p K L n)))) :
    Q.ramificationIdx (𝓞 (zpLayer p K L n)) = p := by
  let En := zpLayer p K L n
  let En1 := zpLayer p K L (n + 1)
  have : IsGalois En En1 := IsGalois.tower_top_of_isGalois K En En1
  have hdeg_rel : Module.finrank En En1 = p := by
    have hmul := Module.finrank_mul_finrank K En En1
    rw [finrank_zpLayer, finrank_zpLayer, pow_succ] at hmul
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos n) hmul
  have : Module.Finite (𝓞 K) (𝓞 En1) := Module.Finite.of_restrictScalars_finite ℤ (𝓞 K) (𝓞 En1)
  have : Module.Finite (𝓞 En) (𝓞 En1) :=
    Module.Finite.of_restrictScalars_finite ℤ (𝓞 En) (𝓞 En1)
  have : IsGaloisGroup Gal(En1/K) (𝓞 K) (𝓞 En1) :=
    IsGaloisGroup.of_isIntegralClosure_tower Gal(En1/K) ℤ ℚ K En1 (𝓞 K) (𝓞 En1)
  have : IsGaloisGroup Gal(En1/En) (𝓞 En) (𝓞 En1) :=
    IsGaloisGroup.of_isIntegralClosure_tower Gal(En1/En) ℤ ℚ En En1 (𝓞 En) (𝓞 En1)
  have hQ_not_unram : ¬ Algebra.IsUnramifiedAt (𝓞 K) Q := fun hur ↦ by
    have : Algebra.IsUnramifiedAt (𝓞 K) Q := hur
    exact hram (Algebra.IsUnramifiedAt.of_liesOver (𝓞 K) (Q.under (𝓞 En)) Q)
  have hI_ne : Q.inertia Gal(En1/K) ≠ ⊥ :=
    (Ideal.isUnramifiedAt_iff_inertia_eq_bot_of_isMaximal (G := Gal(En1/K)) Q).not.mp hQ_not_unram
  let emb : Gal(En1/En) →* Gal(En1/K) := AlgEquiv.restrictScalarsHom K
  let N : Subgroup Gal(En1/K) := Subgroup.map emb ⊤
  have hN_card : Nat.card N = p := by
    rw [Subgroup.card_map_of_injective (AlgEquiv.restrictScalars_injective K),
      Nat.card_congr Subgroup.topEquiv.toEquiv, IsGalois.card_aut_eq_finrank, hdeg_rel]
  obtain ⟨eGal⟩ := nonempty_galoisZpLayerMulEquiv p K L (n + 1)
  have hN_le_I : N ≤ Q.inertia Gal(En1/K) :=
    unique_order_p_subgroup_le_of_cyclic eGal hN_card hI_ne
  have hI_rel_top : Q.inertia Gal(En1/En) = ⊤ := by
    rw [eq_top_iff]
    intro g _
    have hg_mem : emb g ∈ Q.inertia Gal(En1/K) := hN_le_I ⟨g, trivial, rfl⟩
    rw [Ideal.mem_inertia] at hg_mem
    rwa [Ideal.mem_inertia]
  let qEn : Ideal (𝓞 En) := Q.under (𝓞 En)
  have : Finite (𝓞 En ⧸ qEn) := Ring.HasFiniteQuotients.finiteQuotient
    (Ideal.under_ne_bot (𝓞 En)
      (Ring.ne_bot_of_isMaximal_of_not_isField ‹_› (NumberField.RingOfIntegers.not_isField En1)))
  let : Field (𝓞 En ⧸ qEn) := Ideal.Quotient.field qEn
  let : Field (𝓞 En1 ⧸ Q) := Ideal.Quotient.field Q
  have hcard_I := Ideal.card_inertia_eq_ramificationIdx_of_isSeparable
    (R := 𝓞 En) (G := Gal(En1/En)) Q
  rw [hI_rel_top, Nat.card_congr Subgroup.topEquiv.toEquiv,
    IsGalois.card_aut_eq_finrank, hdeg_rel] at hcard_I
  exact hcard_I.symm

private lemma isUnramifiedAt_of_eq {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {P Q : Ideal S} [P.IsPrime] [Q.IsPrime] (h : P = Q) (hp : Algebra.IsUnramifiedAt R P) :
    Algebra.IsUnramifiedAt R Q := by
  subst h
  exact hp

/-- **Transport of total ramification and unramifiedness to the shifted $\mathbb{Z}_p$-tower.**
Let $F = \mathrm{zpLayer}\ p\ K\ L\ e$ and $w$ be a height-one prime of
$\mathcal{O}_{\mathrm{zpLayer}\ p\ F\ L\ m}$ lying over $v = w \cap \mathcal{O}_F$: if $v$ is
ramified over $\mathcal{O}_K$, then $e(w / v) = p^m$; if every height-one prime of
$\mathcal{O}_{\mathrm{zpLayer}\ p\ K\ L\ (e + m)}$ above $v$ is unramified over $\mathcal{O}_K$,
then $w$ is unramified over $\mathcal{O}_F$. -/
theorem ramificationIdx_and_isUnramifiedAt_zpLayer_shift (p : ℕ) [hp : Fact p.Prime]
    {K L : Type*} [Field K] [NumberField K] [Field L] [Algebra K L] [IsZpExtension p K L]
    (e m : ℕ) (w : HeightOneSpectrum (𝓞 (zpLayer p (zpLayer p K L e) L m))) :
    (¬ Algebra.IsUnramifiedAt (𝓞 K) (w.under (𝓞 (zpLayer p K L e))).asIdeal →
      w.asIdeal.ramificationIdx (𝓞 (zpLayer p K L e)) = p ^ m) ∧
    ((∀ u : HeightOneSpectrum (𝓞 (zpLayer p K L (e + m))),
        (let _ : Algebra (zpLayer p K L e) (zpLayer p K L (e + m)) :=
          (IntermediateField.inclusion
            ((zpLayer_le_zpLayer_iff p K L).mpr (Nat.le_add_right e m))).toRingHom.toAlgebra
         u.asIdeal.LiesOver (w.under (𝓞 (zpLayer p K L e))).asIdeal) →
          Algebra.IsUnramifiedAt (𝓞 K) u.asIdeal) →
      Algebra.IsUnramifiedAt (𝓞 (zpLayer p K L e)) w.asIdeal) := by
  let F := zpLayer p K L e
  let Fm := zpLayer p F L m
  let Kem := zpLayer p K L (e + m)
  let v : HeightOneSpectrum (𝓞 F) := w.under (𝓞 F)
  let eShift : Fm ≃ₐ[K] Kem := zpLayerShiftEquiv p K L e m
  let hle_e : F ≤ Kem := (zpLayer_le_zpLayer_iff p K L).mpr (Nat.le_add_right e m)
  let : Algebra F Kem := (IntermediateField.inclusion hle_e).toRingHom.toAlgebra
  have : IsScalarTower K F Kem := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let eShiftF : Fm ≃ₐ[F] Kem := { toRingEquiv := eShift.toRingEquiv, commutes' := fun _ ↦ rfl }
  let fOF : 𝓞 Fm ≃ₐ[𝓞 F] 𝓞 Kem := NumberField.RingOfIntegers.mapAlgEquiv eShiftF
  let wTop : HeightOneSpectrum (𝓞 Kem) :=
    ⟨w.asIdeal.map fOF.toRingEquiv.toRingHom, Ideal.map_isPrime_of_equiv fOF.toRingEquiv,
      (Ideal.map_eq_bot_iff_of_injective fOF.injective).not.mpr w.ne_bot⟩
  have hcomap : w.asIdeal = wTop.asIdeal.comap fOF.toRingEquiv.toRingHom :=
    (Ideal.comap_map_of_bijective fOF.toRingEquiv.toRingHom fOF.bijective).symm
  have hwTop_over : wTop.asIdeal.LiesOver v.asIdeal := ⟨by
    ext a
    change algebraMap (𝓞 F) (𝓞 Fm) a ∈ w.asIdeal ↔
      algebraMap (𝓞 F) (𝓞 Kem) a ∈ wTop.asIdeal
    rw [hcomap, Ideal.mem_comap, ← fOF.commutes a]
    rfl⟩
  have : IsGalois F Kem := IsGalois.tower_top_of_isGalois K F Kem
  have : Module.Finite (𝓞 F) (𝓞 Fm) := Module.Finite.of_restrictScalars_finite ℤ _ _
  have : Module.Finite (𝓞 F) (𝓞 Kem) := Module.Finite.of_restrictScalars_finite ℤ _ _
  have : IsGaloisGroup Gal(Fm/F) (𝓞 F) (𝓞 Fm) :=
    IsGaloisGroup.of_isIntegralClosure_tower _ ℤ ℚ F Fm _ _
  have : IsGaloisGroup Gal(Kem/F) (𝓞 F) (𝓞 Kem) :=
    IsGaloisGroup.of_isIntegralClosure_tower _ ℤ ℚ F Kem _ _
  have : w.asIdeal.IsMaximal := w.isMaximal
  have : wTop.asIdeal.IsMaximal := wTop.isMaximal
  have : wTop.asIdeal.IsPrime := wTop.isPrime
  let eInert : w.asIdeal.inertia Gal(Fm/F) ≃ wTop.asIdeal.inertia Gal(Kem/F) :=
    { toFun := fun ⟨g, hg⟩ ↦ ⟨eShiftF.symm.trans (g.trans eShiftF), by
        rw [Ideal.mem_inertia]
        intro y
        obtain ⟨x, rfl⟩ := fOF.surjective y
        have hsmul : (eShiftF.symm.trans (g.trans eShiftF)) • fOF x = fOF (g • x) := by
          apply RingOfIntegers.coe_injective
          change eShiftF (g (eShiftF.symm (eShiftF (x : Fm)))) = _
          rw [eShiftF.symm_apply_apply]
          rfl
        rw [hsmul, ← map_sub]
        exact Ideal.mem_map_of_mem fOF.toRingEquiv.toRingHom ((Ideal.mem_inertia.mp hg) x)⟩
      invFun := fun ⟨h, hh⟩ ↦ ⟨eShiftF.trans (h.trans eShiftF.symm), by
        rw [Ideal.mem_inertia]
        intro x
        have hsmul : fOF ((eShiftF.trans (h.trans eShiftF.symm)) • x) = h • fOF x := by
          apply RingOfIntegers.coe_injective
          change eShiftF (eShiftF.symm (h (eShiftF (x : Fm)))) = _
          rw [eShiftF.apply_symm_apply]
          rfl
        rw [hcomap, Ideal.mem_comap]
        change fOF ((eShiftF.trans (h.trans eShiftF.symm)) • x - x) ∈ wTop.asIdeal
        rw [map_sub, hsmul]
        exact (Ideal.mem_inertia.mp hh) (fOF x)⟩
      left_inv := fun ⟨g, _⟩ ↦ Subtype.ext (AlgEquiv.ext fun z ↦ by
        change eShiftF.symm (eShiftF (g (eShiftF.symm (eShiftF z)))) = g z
        rw [eShiftF.symm_apply_apply, eShiftF.symm_apply_apply])
      right_inv := fun ⟨h, _⟩ ↦ Subtype.ext (AlgEquiv.ext fun z ↦ by
        change eShiftF (eShiftF.symm (h (eShiftF (eShiftF.symm z)))) = h z
        rw [eShiftF.apply_symm_apply, eShiftF.apply_symm_apply]) }
  constructor
  · intro hv_ram
    let : Field (𝓞 F ⧸ w.asIdeal.under (𝓞 F)) := Ideal.Quotient.field _
    have : Finite (𝓞 F ⧸ w.asIdeal.under (𝓞 F)) :=
      Ring.HasFiniteQuotients.finiteQuotient (w.under (𝓞 F)).ne_bot
    let : Field (𝓞 Fm ⧸ w.asIdeal) := Ideal.Quotient.field _
    cases m with
    | zero =>
      have hdeg0 : Module.finrank F Fm = 1 := (finrank_zpLayer p F L 0).trans (pow_zero p)
      have hcard0 : Nat.card Gal(Fm/F) = 1 := (IsGalois.card_aut_eq_finrank F Fm).trans hdeg0
      have : Subsingleton Gal(Fm/F) := (Nat.card_eq_one_iff_unique.mp hcard0).1
      rw [← Ideal.card_inertia_eq_ramificationIdx_of_isSeparable (R := 𝓞 F) (G := Gal(Fm/F))
        w.asIdeal, pow_zero]
      exact Nat.card_unique
    | succ m' =>
      let algF (k : ℕ) : Algebra F (zpLayer p K L (e + (k + 1))) :=
        (IntermediateField.inclusion
          ((zpLayer_le_zpLayer_iff p K L).mpr (Nat.le_add_right e (k + 1)))).toRingHom.toAlgebra
      have hram_pos : ∀ (k : ℕ),
          let _ : Algebra F (zpLayer p K L (e + (k + 1))) := algF k
          ∀ (Qk : Ideal (𝓞 (zpLayer p K L (e + (k + 1))))) [Qk.IsMaximal],
            Qk.LiesOver v.asIdeal → Qk.ramificationIdx (𝓞 F) = p ^ (k + 1) := by
        intro k
        induction k with
        | zero =>
          dsimp only
          let _ : Algebra F (zpLayer p K L (e + 1)) := algF 0
          have : IsScalarTower K F (zpLayer p K L (e + 1)) :=
            IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
          intro Q1 _ hQ1_over
          rw [pow_one]
          exact ramificationIdx_zpLayer_succ_of_not_unramified p e Q1 fun hur ↦
            hv_ram (isUnramifiedAt_of_eq (Q1.over_def v.asIdeal).symm hur)
        | succ k ih =>
          dsimp only
          let _ : Algebra F (zpLayer p K L (e + (k + 1))) := algF k
          let _ : Algebra F (zpLayer p K L (e + (k + 2))) := algF (k + 1)
          let _ : Algebra (zpLayer p K L (e + (k + 1))) (zpLayer p K L (e + (k + 2))) :=
            (IntermediateField.inclusion
              ((zpLayer_le_zpLayer_iff p K L).mpr
                (Nat.le_succ (e + (k + 1))))).toRingHom.toAlgebra
          have : IsScalarTower F (zpLayer p K L (e + (k + 1))) (zpLayer p K L (e + (k + 2))) :=
            IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
          have : IsScalarTower (𝓞 F) (𝓞 (zpLayer p K L (e + (k + 1))))
              (𝓞 (zpLayer p K L (e + (k + 2)))) :=
            IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
          have : IsScalarTower K F (zpLayer p K L (e + (k + 1))) :=
            IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
          have : IsScalarTower K (zpLayer p K L (e + (k + 1))) (zpLayer p K L (e + (k + 2))) :=
            IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
          intro Qk2 _ hQk2_over
          let Qk1 : Ideal (𝓞 (zpLayer p K L (e + (k + 1)))) := Qk2.under _
          have : Qk1.IsMaximal := Ring.DimensionLEOne.maximalOfPrime
            (Ideal.under_ne_bot _
              (Ring.ne_bot_of_isMaximal_of_not_isField ‹_›
                (NumberField.RingOfIntegers.not_isField _)))
            inferInstance
          have hQk1_over_v : Qk1.LiesOver v.asIdeal := ⟨by
            rw [Qk2.over_def v.asIdeal, Ideal.under_def, Ideal.under_def,
              IsScalarTower.algebraMap_eq (𝓞 F) (𝓞 (zpLayer p K L (e + (k + 1))))
                (𝓞 (zpLayer p K L (e + (k + 2)))),
              ← Ideal.comap_comap]⟩
          have hQk1_not_unram : ¬ Algebra.IsUnramifiedAt (𝓞 K) Qk1 := fun hur ↦ by
            have : Algebra.IsUnramifiedAt (𝓞 K) Qk1 := hur
            have : Qk1.LiesOver v.asIdeal := hQk1_over_v
            exact hv_ram (Algebra.IsUnramifiedAt.of_liesOver (𝓞 K) v.asIdeal Qk1)
          have hstep : Qk2.ramificationIdx (𝓞 (zpLayer p K L (e + (k + 1)))) = p :=
            ramificationIdx_zpLayer_succ_of_not_unramified p (e + (k + 1)) Qk2 hQk1_not_unram
          rw [Ideal.ramificationIdx_tower (R := 𝓞 F) Qk1 Qk2,
            ih Qk1 hQk1_over_v, hstep, ← pow_succ]
      let : Field (𝓞 F ⧸ wTop.asIdeal.under (𝓞 F)) := Ideal.Quotient.field _
      have : Finite (𝓞 F ⧸ wTop.asIdeal.under (𝓞 F)) :=
        Ring.HasFiniteQuotients.finiteQuotient (wTop.under (𝓞 F)).ne_bot
      let : Field (𝓞 Kem ⧸ wTop.asIdeal) := Ideal.Quotient.field _
      rw [← Ideal.card_inertia_eq_ramificationIdx_of_isSeparable (R := 𝓞 F) (G := Gal(Fm/F))
        w.asIdeal, Nat.card_congr eInert,
        Ideal.card_inertia_eq_ramificationIdx_of_isSeparable (R := 𝓞 F) (G := Gal(Kem/F))
          wTop.asIdeal]
      exact hram_pos m' wTop.asIdeal hwTop_over
  · intro hur_top
    have hwTop_unram_K : Algebra.IsUnramifiedAt (𝓞 K) wTop.asIdeal := hur_top wTop hwTop_over
    have : Module.Finite (𝓞 K) (𝓞 Kem) := Module.Finite.of_restrictScalars_finite ℤ _ _
    have : IsGaloisGroup Gal(Kem/K) (𝓞 K) (𝓞 Kem) :=
      IsGaloisGroup.of_isIntegralClosure_tower _ ℤ ℚ K Kem _ _
    have hI_K : wTop.asIdeal.inertia Gal(Kem/K) = ⊥ :=
      (Ideal.isUnramifiedAt_iff_inertia_eq_bot_of_isMaximal wTop.asIdeal).mp hwTop_unram_K
    have hI_F : wTop.asIdeal.inertia Gal(Kem/F) = ⊥ := by
      rw [Subgroup.eq_bot_iff_forall]
      intro g hg
      have hgK : g.restrictScalars K ∈ wTop.asIdeal.inertia Gal(Kem/K) :=
        Ideal.mem_inertia.mpr (Ideal.mem_inertia.mp hg)
      rw [hI_K, Subgroup.mem_bot] at hgK
      exact AlgEquiv.restrictScalars_injective K hgK
    rw [Ideal.isUnramifiedAt_iff_inertia_eq_bot_of_isMaximal (G := Gal(Fm/F)) w.asIdeal,
      Subgroup.eq_bot_iff_forall]
    intro g hg
    let u : Gal(Kem/F) := (eInert ⟨g, hg⟩).1
    have hu : u ∈ wTop.asIdeal.inertia Gal(Kem/F) := (eInert ⟨g, hg⟩).2
    rw [hI_F, Subgroup.mem_bot] at hu
    have hg1 : (⟨g, hg⟩ : w.asIdeal.inertia Gal(Fm/F)) = ⟨1, one_mem _⟩ :=
      eInert.injective (Subtype.ext (hu.trans (AlgEquiv.ext fun z ↦ by
        change (1 : Gal(Kem/F)) z = eShiftF ((1 : Gal(Fm/F)) (eShiftF.symm z))
        rw [AlgEquiv.one_apply, AlgEquiv.one_apply, eShiftF.apply_symm_apply])))
    exact congrArg Subtype.val hg1

/-- **No $\mathbb{Z}_p$-extension of a number field is everywhere unramified.** Over any number
field $K$, if a $\mathbb{Z}_p$-extension $L / K$ is unramified at all infinite places across all
finite layers, then some finite prime of $\mathcal{O}_K$ must ramify at some finite layer. -/
theorem not_forall_unramified_zpLayer (p : ℕ) [hp : Fact p.Prime]
    (K L : Type*) [Field K] [NumberField K] [Field L] [Algebra K L] [IsZpExtension p K L]
    (hinf : ∀ n : ℕ, IsUnramifiedAtInfinitePlaces K (zpLayer p K L n))
    (hall : ∀ (n : ℕ) (w : HeightOneSpectrum (𝓞 (zpLayer p K L n))),
      Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal) :
    False := by
  let n : ℕ := NumberField.classNumber K
  let En := zpLayer p K L n
  have : Algebra.IsAlgebraic ℚ En := Algebra.IsAlgebraic.trans ℚ K En
  let jEn : En →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  let jK : K →ₐ[ℚ] AlgebraicClosure ℚ := jEn.comp (IsScalarTower.toAlgHom ℚ K En)
  have hle : jK.fieldRange ≤ jEn.fieldRange := fun _ ⟨k, hk⟩ ↦ hk ▸ ⟨algebraMap K En k, rfl⟩
  let K0 : Type := ↥jK.fieldRange
  let E0 : Type := ↥jEn.fieldRange
  let : Algebra K0 E0 := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  let eK : K ≃ₐ[ℚ] K0 := jK.equivFieldRange
  let eE : En ≃ₐ[ℚ] E0 := jEn.equivFieldRange
  have : FiniteDimensional ℚ K0 := Module.Finite.equiv eK.toLinearEquiv
  have : FiniteDimensional ℚ E0 := Module.Finite.equiv eE.toLinearEquiv
  have : NumberField K0 := ⟨⟩
  have : NumberField E0 := ⟨⟩
  have hcomm : ∀ k : K, eE (algebraMap K En k) = algebraMap K0 E0 (eK k) := fun _ ↦ rfl
  obtain ⟨hgal0, hur0⟩ := isGalois_and_isUnramifiedAt_of_ringEquiv eK.toRingEquiv eE.toRingEquiv
    hcomm (hall n)
  have : IsGalois K0 E0 := hgal0
  have : IsAbelianGalois K En :=
    { toIsGalois := inferInstance
      is_comm := ⟨fun g1 g2 ↦ by
        obtain ⟨eCyc⟩ := nonempty_galoisZpLayerMulEquiv p K L n
        exact eCyc.injective (by rw [map_mul, map_mul, mul_comm])⟩ }
  have : IsAbelianGalois K0 E0 :=
    isAbelianGalois_of_ringEquiv eK.toRingEquiv eE.toRingEquiv hcomm
  have : IsUnramifiedAtInfinitePlaces K En := hinf n
  have hinf0 : IsUnramifiedAtInfinitePlaces K0 E0 :=
    NumberField.isUnramifiedAtInfinitePlaces_of_ringEquiv eK.toRingEquiv eE.toRingEquiv
      (RingHom.ext fun k ↦ (hcomm k).symm)
  let ι0 : E0 →ₐ[K0] SeparableClosure K0 := IsSepClosed.lift
  let H0 := hilbertClassField K0
  have hle_H : ι0.fieldRange ≤ H0 :=
    (fieldRange_le_hilbertClassField_iff ι0).mpr ⟨hur0, hinf0⟩
  have hcomp : (algebraMap K0 E0).comp eK.toRingEquiv.toRingHom =
      eE.toRingEquiv.toRingHom.comp (algebraMap K En) := RingHom.ext fun k ↦ (hcomm k).symm
  have hdeg0 : Module.finrank K0 E0 = p ^ n := by
    rw [← Algebra.finrank_eq_of_equiv_equiv eK.toRingEquiv eE.toRingEquiv hcomp, finrank_zpLayer]
  have hle_deg : Module.finrank K0 E0 ≤ NumberField.classNumber K0 := by
    rw [ι0.equivFieldRange.toLinearEquiv.finrank_eq, ← finrank_hilbertClassField K0]
    exact LinearMap.finrank_le_finrank_of_injective
      (f := (IntermediateField.inclusion hle_H).toLinearMap)
      (IntermediateField.inclusion hle_H).injective
  rw [hdeg0, ← RingEquiv.classNumber_eq eK.toRingEquiv] at hle_deg
  exact absurd hle_deg (not_le.mpr (Nat.lt_pow_self hp.out.one_lt))

end RamificationPersistence

/-! ### 3. Profinite Compactness and $\nu_{p, 0, m}$-Quotient Growth -/

section NuZeroGrowth

/-- Intersection of an antitone sequence of nonempty closed subsets in a compact space is
nonempty. -/
theorem nonempty_iInter_of_antitone_isClosed {T : Type*} [TopologicalSpace T]
    [CompactSpace T] {C : ℕ → Set T} (hcl : ∀ n, IsClosed (C n)) (hanti : Antitone C)
    (hne : ∀ n, (C n).Nonempty) : (⋂ n, C n).Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hcov : (Set.univ : Set T) ⊆ ⋃ n, (C n)ᶜ := by
    rw [← Set.compl_iInter, hemp, Set.compl_empty]
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun n ↦ (C n)ᶜ)
    (fun n ↦ (hcl n).isOpen_compl) hcov
  let N : ℕ := s.sup id
  obtain ⟨x, hx⟩ := hne N
  obtain ⟨n, hn_mem, hxn⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
  exact hxn (hanti (Finset.le_sup (f := id) hn_mem) hx)

/-- **Finite-fiber projective-limit compactness (Kőnig's lemma).** Given an antitone sequence of
nonempty subsets $C_N \subseteq \prod_{k \in \mathbb{N}} \iota_k$ of finite types $\iota_k$ such
that membership in $C_N$ depends only on coordinates $k \le M_N$, the intersection
$\bigcap_{N \in \mathbb{N}} C_N$ is nonempty. -/
theorem exists_compat_of_antitone_finite {ι : ℕ → Type*} [∀ k, Finite (ι k)]
    {C : ℕ → Set (∀ k : ℕ, ι k)} (hanti : Antitone C) (hne : ∀ N, (C N).Nonempty)
    (hfin_dep : ∀ N, ∃ M : ℕ, ∀ u v : ∀ k : ℕ, ι k, (∀ k ≤ M, u k = v k) → (u ∈ C N ↔ v ∈ C N)) :
    (⋂ N, C N).Nonempty := by
  let e (k : ℕ) : ι k ≃ Fin (Nat.card (ι k)) := Finite.equivFinOfCardEq rfl
  let ePi : (∀ k : ℕ, ι k) ≃ ∀ k : ℕ, Fin (Nat.card (ι k)) := Equiv.piCongrRight e
  let C' (N : ℕ) : Set (∀ k : ℕ, Fin (Nat.card (ι k))) := ePi.symm ⁻¹' C N
  have hcl' (N : ℕ) : IsClosed (C' N) := by
    obtain ⟨M, hM⟩ := hfin_dep N
    refine isOpen_compl_iff.mp (isOpen_iff_forall_mem_open.mpr fun w0 hw0 ↦ ?_)
    refine ⟨⋂ k : Fin (M + 1), (fun w : ∀ k, Fin (Nat.card (ι k)) ↦ w k.1) ⁻¹' {w0 k.1},
      ?_, isOpen_iInter_of_finite fun k ↦ (isOpen_discrete _).preimage (continuous_apply k.1),
      Set.mem_iInter.mpr fun _ ↦ rfl⟩
    intro w hw hw_in
    refine hw0 ((hM (ePi.symm w) (ePi.symm w0) fun k hk ↦ ?_).mp hw_in)
    have hwk : w k = w0 k := Set.mem_iInter.mp hw ⟨k, Nat.lt_succ_of_le hk⟩
    exact congrArg (e k).symm hwk
  have hanti' : Antitone C' := fun _ _ hle _ hw ↦ hanti hle hw
  have hne' (N : ℕ) : (C' N).Nonempty := by
    obtain ⟨u, hu⟩ := hne N
    exact ⟨ePi u, by simpa [C'] using hu⟩
  obtain ⟨w, hw⟩ := nonempty_iInter_of_antitone_isClosed hcl' hanti' hne'
  exact ⟨ePi.symm w, Set.mem_iInter.mpr fun N ↦ Set.mem_iInter.mp hw N⟩

/-- Closedness of the fiber $\{c \in (\mathbb{Z}_p^{\mathbb{N}})^d \mid \sum_{i = 1}^d (\sum_n
c_{i, n} X^n) \cdot u_i = b\}$ in the product topology of $\mathbb{Z}_p$. -/
theorem isClosed_sum_mk_smul_eq (p : ℕ) [hp : Fact p.Prime] (F L : Type*)
    [Field F] [NumberField F] [Field L] [Algebra F L] [IsZpExtension p F L]
    (κ : Gal(L/F) ≃ₜ* Multiplicative ℤ_[p]) {d : ℕ} (m : ℕ)
    (u : Fin d → zpLayerPClassGroup p F L κ m) (target : zpLayerPClassGroup p F L κ m) :
    IsClosed { c : Fin d → ℕ → ℤ_[p] |
      (∑ i : Fin d, PowerSeries.mk (c i) • u i) = target } := by
  let A := zpLayerPClassGroup p F L κ m
  let em : ℕ := padicValNat p (NumberField.classNumber (zpLayer p F L m))
  have hexp (a : A) : (PowerSeries.C ((p : ℤ_[p]) ^ em) : ℤ_[p]⟦X⟧) • a = 0 := by
    have hcast : (PowerSeries.C ((p : ℤ_[p]) ^ em) : ℤ_[p]⟦X⟧) = ((p ^ em : ℕ) : ℤ_[p]⟦X⟧) := by
      simp
    have : Finite A := finite_zpLayerPClassGroup p F L κ m
    rw [hcast, Nat.cast_smul_eq_nsmul, ← natCard_zpLayerPClassGroup p F L κ m]
    exact card_nsmul_eq_zero'
  have hC_smul (r : ℤ_[p]) (a : A) :
      (PowerSeries.C r : ℤ_[p]⟦X⟧) • a = (r.toZModPow em).val • a := by
    let nr : ℕ := (r.toZModPow em).val
    have hker : r - (nr : ℤ_[p]) ∈ Ideal.span {(p : ℤ_[p]) ^ em} := by
      rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_natCast,
        ZMod.natCast_zmod_val, sub_self]
    rcases Ideal.mem_span_singleton.mp hker with ⟨z, hz⟩
    have hr_eq : (PowerSeries.C r : ℤ_[p]⟦X⟧) =
        (nr : ℤ_[p]⟦X⟧) + PowerSeries.C z * PowerSeries.C ((p : ℤ_[p]) ^ em) := by
      have h1 : r = (nr : ℤ_[p]) + z * (p : ℤ_[p]) ^ em :=
        eq_add_of_sub_eq' (hz.trans (mul_comm _ _))
      rw [h1, map_add, map_natCast, map_mul]
    rw [hr_eq, add_smul, mul_smul, hexp a, smul_zero, add_zero, Nat.cast_smul_eq_nsmul]
  have homega_smul (a : A) : ((1 + PowerSeries.X : ℤ_[p]⟦X⟧) ^ (p ^ m) - 1) • a = 0 := by
    have h0 := one_add_X_pow_smul_zpLayerPClassGroup p F L κ m 0 a
    have hm := one_add_X_pow_smul_zpLayerPClassGroup p F L κ m (p ^ m) a
    rw [pow_zero, one_smul, pow_zero] at h0
    have hord : zpLayerCanonicalGen p F L κ m ^ (p ^ m) = 1 := by
      rw [← orderOf_zpLayerCanonicalGen p F L κ m, pow_orderOf_eq_one]
    rw [hord] at hm
    rw [sub_smul, one_smul, hm, ← h0, sub_self]
  let Ppoly : ℤ_[p][X] := (1 + Polynomial.X) ^ (p ^ m) - 1 - Polynomial.X ^ (p ^ m)
  have hP_dvd : Polynomial.C (p : ℤ_[p]) ∣ Ppoly := by
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro j
    rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod,
      RingHom.mem_ker, ← Polynomial.coeff_map]
    have hmap : Ppoly.map (PadicInt.toZMod (p := p)) = 0 := by
      simp only [Ppoly, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_add,
        Polynomial.map_one, Polynomial.map_X]
      rw [add_pow_char_pow (p := p) (1 : (ZMod p)[X]) Polynomial.X m,
        one_pow, add_sub_cancel_left, sub_self]
    rw [hmap, Polynomial.coeff_zero]
  rcases hP_dvd with ⟨Qpoly, hQpoly⟩
  have hXpm_smul (a : A) : ((PowerSeries.X : ℤ_[p]⟦X⟧) ^ (p ^ m)) • a =
      (PowerSeries.C (p : ℤ_[p]) : ℤ_[p]⟦X⟧) • (-((Qpoly : ℤ_[p]⟦X⟧) • a)) := by
    have hcoe := congrArg (Polynomial.coeToPowerSeries.ringHom (R := ℤ_[p])) hQpoly
    simp only [Polynomial.coeToPowerSeries.ringHom_apply, Ppoly, Polynomial.coe_sub,
      Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X,
      Polynomial.coe_mul, Polynomial.coe_C] at hcoe
    have h1 : (PowerSeries.X : ℤ_[p]⟦X⟧) ^ (p ^ m) =
        ((1 + PowerSeries.X : ℤ_[p]⟦X⟧) ^ (p ^ m) - 1) -
          PowerSeries.C (p : ℤ_[p]) * (Qpoly : ℤ_[p]⟦X⟧) := by
      linear_combination -hcoe
    rw [h1, sub_smul, homega_smul a, zero_sub, mul_smul, smul_neg]
  have hpow_k : ∀ (k : ℕ) (a : A), ∃ y : A,
      ((PowerSeries.X : ℤ_[p]⟦X⟧) ^ (p ^ m * k)) • a =
        (PowerSeries.C ((p : ℤ_[p]) ^ k) : ℤ_[p]⟦X⟧) • y := by
    intro k
    induction k with
    | zero =>
      intro a
      exact ⟨a, by simp⟩
    | succ k ih =>
      intro a
      obtain ⟨y, hy⟩ := ih (-((Qpoly : ℤ_[p]⟦X⟧) • a))
      refine ⟨y, ?_⟩
      rw [Nat.mul_succ, pow_add, mul_smul, hXpm_smul a, ← mul_smul,
        mul_comm ((PowerSeries.X : ℤ_[p]⟦X⟧) ^ (p ^ m * k)), mul_smul, hy,
        ← mul_smul, ← map_mul, ← pow_succ']
  let Bm : ℕ := p ^ m * em
  have hXBm_zero (a : A) : ((PowerSeries.X : ℤ_[p]⟦X⟧) ^ Bm) • a = 0 := by
    obtain ⟨y, hy⟩ := hpow_k em a
    exact hy.trans (hexp y)
  have htrunc (s : ℕ → ℤ_[p]) (b : A) : PowerSeries.mk s • b =
      ∑ j ∈ Finset.range Bm, ((s j).toZModPow em).val • ((PowerSeries.X : ℤ_[p]⟦X⟧) ^ j • b) := by
    have hsplit : PowerSeries.mk s =
        (∑ j ∈ Finset.range Bm, PowerSeries.C (s j) * (PowerSeries.X : ℤ_[p]⟦X⟧) ^ j) +
          (PowerSeries.X : ℤ_[p]⟦X⟧) ^ Bm * PowerSeries.mk (fun j ↦ s (Bm + j)) := by
      ext k
      rw [map_add, map_sum (PowerSeries.coeff k), coeff_mk]
      by_cases hk : k < Bm
      · have hk_nle : ¬ Bm ≤ k := not_le.mpr hk
        have hk_mem : k ∈ Finset.range Bm := Finset.mem_range.mpr hk
        simp only [coeff_X_pow_mul', hk_nle, ite_false, add_zero, coeff_C_mul, coeff_X_pow,
          mul_boole]
        rw [Finset.sum_ite_eq, ite_eq_left_iff.mpr fun h ↦ absurd hk_mem h]
      · have hk_le : Bm ≤ k := not_lt.mp hk
        rw [coeff_X_pow_mul', ite_eq_left_iff.mpr fun h ↦ absurd hk_le h, coeff_mk,
          Nat.add_sub_of_le hk_le, Finset.sum_eq_zero, zero_add]
        intro j hj
        have hjk : k ≠ j := ne_of_gt (lt_of_lt_of_le (Finset.mem_range.mp hj) hk_le)
        simp only [coeff_C_mul, coeff_X_pow, hjk, ite_false, mul_zero]
    rw [hsplit, add_smul, mul_smul, hXBm_zero, add_zero, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_smul, hC_smul]
  refine isOpen_compl_iff.mp (isOpen_iff_forall_mem_open.mpr fun c0 hc0 ↦ ?_)
  refine ⟨⋂ (i : Fin d) (j : Fin Bm),
      ((fun s : ℕ → ℤ_[p] ↦ s j.1) ∘ (fun c : Fin d → ℕ → ℤ_[p] ↦ c i)) ⁻¹'
        Metric.ball (c0 i j.1) ((p : ℝ) ^ (-(em : ℤ))),
    ?_, isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
      Metric.isOpen_ball.preimage ((continuous_apply j.1).comp (continuous_apply i)),
    Set.mem_iInter.mpr fun _ ↦ Set.mem_iInter.mpr fun _ ↦
      Metric.mem_ball_self (zpow_pos (Nat.cast_pos.mpr hp.out.pos) _)⟩
  intro c hc hc_in
  refine hc0 ?_
  change (∑ i : Fin d, PowerSeries.mk (c0 i) • u i) = target
  rw [← hc_in]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [htrunc (c0 i) (u i), htrunc (c i) (u i)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hball : c i j ∈ Metric.ball (c0 i j) ((p : ℝ) ^ (-(em : ℤ))) :=
    Set.mem_iInter.mp (Set.mem_iInter.mp hc i) ⟨j, Finset.mem_range.mp hj⟩
  have hmem : c i j - c0 i j ∈ RingHom.ker (PadicInt.toZModPow em) := by
    rw [PadicInt.ker_toZModPow]
    exact (PadicInt.norm_le_pow_iff_mem_span_pow _ em).mp (Metric.mem_ball.mp hball).le
  have heq : (c i j).toZModPow em = (c0 i j).toZModPow em :=
    sub_eq_zero.mp (by rwa [RingHom.mem_ker, map_sub] at hmem)
  rw [heq]

private lemma padicInt_p_mem_maximalIdeal (p : ℕ) [Fact p.Prime] :
    (p : ℤ_[p]) ∈ maximalIdeal ℤ_[p] := by
  rw [PadicInt.maximalIdeal_eq_span_p]
  exact Ideal.mem_span_singleton_self _

/-- **$\nu_{p, 0, 1}$-quotient finiteness implies $\Lambda$-torsion.** Every finitely generated
$\mathbb{Z}_p\llbracket X \rrbracket$-module $M$ with $M / \nu_{p, 0, 1}(X) M$ finite is a torsion
$\mathbb{Z}_p\llbracket X \rrbracket$-module. -/
theorem isTorsion_of_finite_quotSMulTop_nuSeries_one (p : ℕ) [hp : Fact p.Prime] {M : Type*}
    [AddCommGroup M] [Module ℤ_[p]⟦X⟧ M] [Module.Finite ℤ_[p]⟦X⟧ M]
    (hfin : Finite (QuotSMulTop (nuSeries p ℤ_[p] 0 1) M)) :
    Module.IsTorsion ℤ_[p]⟦X⟧ M := by
  let ν1 := nuSeries p ℤ_[p] 0 1
  have hdim : ringKrullDim ℤ_[p]⟦X⟧ = 2 :=
    TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing
  obtain ⟨r, a, b, m, Fp, k, _, hFk, f, hf⟩ :=
    TauCeti.Iwasawa.exists_isPseudoIsomorphism_elementary (M := M) (PadicInt.irreducible_p (p := p))
  let V := ∀ i, ℤ_[p]⟦X⟧ ⧸ Ideal.span {PowerSeries.C ((p : ℤ_[p]) ^ m i)}
  let H := ∀ j, ℤ_[p]⟦X⟧ ⧸ Ideal.span {((Fp j ^ k j : ℤ_[p][X]) : ℤ_[p]⟦X⟧)}
  have hfinE : Finite (QuotSMulTop ν1 ((Fin r → ℤ_[p]⟦X⟧) × V × H)) :=
    (hf.finite_quotSMulTop_iff hdim ν1).mp hfin
  have hr0 : r = 0 := by
    by_contra hr
    have i0 : Fin r := ⟨0, Nat.pos_of_ne_zero hr⟩
    have hfst : Function.Surjective (LinearMap.fst ℤ_[p]⟦X⟧ (Fin r → ℤ_[p]⟦X⟧) (V × H)) :=
      Prod.fst_surjective
    have hfinF : Finite (QuotSMulTop ν1 (Fin r → ℤ_[p]⟦X⟧)) :=
      Finite.of_surjective _ (QuotSMulTop.map_surjective ν1 hfst)
    have hproj : Function.Surjective
        (LinearMap.proj (R := ℤ_[p]⟦X⟧) (φ := fun _ : Fin r ↦ ℤ_[p]⟦X⟧) i0) :=
      LinearMap.proj_surjective i0
    have hfin1 : Finite (QuotSMulTop ν1 ℤ_[p]⟦X⟧) :=
      Finite.of_surjective _ (QuotSMulTop.map_surjective ν1 hproj)
    have hspan : (ν1 • (⊤ : Submodule ℤ_[p]⟦X⟧ ℤ_[p]⟦X⟧)) =
        Ideal.span {((nuPoly p ℤ_[p] 0 1 : ℤ_[p][X]) : ℤ_[p]⟦X⟧)} := by
      ext s
      rw [Submodule.mem_smul_pointwise_iff_exists, Ideal.mem_span_singleton, ← nuSeries_def]
      exact ⟨fun ⟨t, _, ht⟩ ↦ ⟨t, ht.symm⟩, fun ⟨t, ht⟩ ↦ ⟨t, trivial, ht.symm⟩⟩
    let Q1 := ℤ_[p]⟦X⟧ ⧸ Ideal.span {((nuPoly p ℤ_[p] 0 1 : ℤ_[p][X]) : ℤ_[p]⟦X⟧)}
    have : Finite Q1 := Finite.of_equiv _ (Submodule.quotEquivOfEq _ _ hspan).toEquiv
    have hP1 := isDistinguishedAt_nuPoly p (padicInt_p_mem_maximalIdeal p) 0 1
    have H1 := hP1.isWeierstrassFactorizationAt
    have : Module.Free ℤ_[p] Q1 := H1.free_quotient
    have : Module.Finite ℤ_[p] Q1 := H1.finite_quotient
    have hdeg : Module.finrank ℤ_[p] Q1 = p - 1 := by
      rw [H1.finrank_quotient, natDegree_nuPoly p ℤ_[p] (Nat.zero_le 1), pow_one, pow_zero]
    have : Nonempty (Fin (Module.finrank ℤ_[p] Q1)) :=
      ⟨⟨0, hdeg ▸ Nat.sub_pos_of_lt hp.out.one_lt⟩⟩
    have : Infinite ℤ_[p] := Infinite.of_injective (Nat.cast : ℕ → ℤ_[p]) Nat.cast_injective
    have : Infinite Q1 :=
      Infinite.of_injective _ (Module.finBasis ℤ_[p] Q1).equivFun.symm.injective
    exact not_finite Q1
  subst hr0
  have hE_tors : Module.IsTorsion ℤ_[p]⟦X⟧
      (TauCeti.Iwasawa.Elementary ℤ_[p] (p : ℤ_[p]) 0 m Fp k) := by
    refine Module.IsTorsion.prod (fun _ ↦ ⟨1, Subsingleton.elim _ _⟩)
      (Module.IsTorsion.prod ?_ ?_)
    · classical
      refine fun x ↦ ⟨⟨PowerSeries.C ((p : ℤ_[p]) ^ (∑ i, m i)),
        mem_nonZeroDivisors_of_ne_zero ?_⟩, ?_⟩
      · rw [map_ne_zero_iff _ PowerSeries.C_injective]
        exact pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
      · ext i
        change PowerSeries.C ((p : ℤ_[p]) ^ (∑ l, m l)) • x i = 0
        obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (x i)
        have hdvd : (p : ℤ_[p]) ^ m i ∣ (p : ℤ_[p]) ^ (∑ l, m l) :=
          pow_dvd_pow _ (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
        rcases hdvd with ⟨q, hq⟩
        rw [← hs, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul,
          Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
        exact ⟨PowerSeries.C q * s, by rw [hq, _root_.map_mul PowerSeries.C, mul_assoc]⟩
    · classical
      refine fun x ↦ ⟨⟨∏ j, ((Fp j ^ k j : ℤ_[p][X]) : ℤ_[p]⟦X⟧),
        mem_nonZeroDivisors_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ ↦
          Polynomial.coe_eq_zero_iff.not.mpr (((hFk j).1.pow (k j)).monic.ne_zero))⟩, ?_⟩
      ext j
      change (∏ l, ((Fp l ^ k l : ℤ_[p][X]) : ℤ_[p]⟦X⟧)) • x j = 0
      obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (x j)
      rw [← hs, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul,
        Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact ⟨(∏ l ∈ Finset.univ.erase j, ((Fp l ^ k l : ℤ_[p][X]) : ℤ_[p]⟦X⟧)) * s, by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), mul_assoc]⟩
  have hker_tors : Module.IsTorsion ℤ_[p]⟦X⟧ (LinearMap.ker f) := hf.isPseudoNull_ker.isTorsion
  intro y
  obtain ⟨a1, ha1⟩ := @hE_tors (f y)
  have hmem : a1 • y ∈ LinearMap.ker f := by
    rw [LinearMap.mem_ker, Submonoid.smul_def, map_smul, ← Submonoid.smul_def, ha1]
  obtain ⟨a2, ha2⟩ := @hker_tors ⟨a1 • y, hmem⟩
  exact ⟨a2 * a1, (mul_smul a2 a1 y).trans (congrArg Subtype.val ha2)⟩

private lemma natCard_quotSMulTop_mul_of_torsionBy_eq_bot {R N : Type*} [CommRing R]
    [AddCommGroup N] [Module R N] {a b : R} (hb : Submodule.torsionBy R N b = ⊥)
    (hfa : Finite (QuotSMulTop a N)) (hfb : Finite (QuotSMulTop b N)) :
    Finite (QuotSMulTop (b * a) N) ∧
    Nat.card (QuotSMulTop (b * a) N) =
      Nat.card (QuotSMulTop b N) * Nat.card (QuotSMulTop a N) := by
  let AB : Submodule R N := (b * a) • ⊤
  let B : Submodule R N := b • ⊤
  have hle : AB ≤ B := fun _ ⟨x, _, hx⟩ ↦ hx ▸ ⟨a • x, trivial, (mul_smul b a x).symm⟩
  let ψ0 : N →ₗ[R] N ⧸ AB := AB.mkQ.comp (LinearMap.lsmul R N b)
  let SubB : Submodule R (N ⧸ AB) := LinearMap.range ψ0
  have hSubB_eq : SubB = B.map AB.mkQ := by
    ext q
    simp only [SubB, ψ0, LinearMap.mem_range, LinearMap.comp_apply, LinearMap.lsmul_apply,
      Submodule.mem_map, B, Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨b • x, ⟨x, rfl⟩, hx⟩, fun ⟨_, ⟨x, rfl⟩, hq⟩ ↦ ⟨x, hq⟩⟩
  have hbins : Function.Injective (fun x : N ↦ b • x) := fun x y hxy ↦ sub_eq_zero.mp <|
    (Submodule.mem_bot R).mp <| hb ▸ (Submodule.mem_torsionBy_iff _ _).mpr
      ((smul_sub b x y).trans (sub_eq_zero.mpr hxy))
  have hψ_ker : LinearMap.ker ψ0.rangeRestrict = a • (⊤ : Submodule R N) := by
    ext x
    rw [LinearMap.ker_rangeRestrict, LinearMap.mem_ker, LinearMap.comp_apply,
      LinearMap.lsmul_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_smul_pointwise_iff_exists]
    exact ⟨fun ⟨z, _, hz⟩ ↦ ⟨z, trivial, hbins ((mul_smul b a z).symm.trans hz)⟩,
      fun ⟨z, _, hz⟩ ↦ ⟨z, trivial, (mul_smul b a z).trans (congrArg (b • ·) hz)⟩⟩
  let eSub : QuotSMulTop a N ≃ₗ[R] ↥SubB := Submodule.quotEquivOfEq _ _ hψ_ker.symm ≪≫ₗ
    ψ0.rangeRestrict.quotKerEquivOfSurjective ψ0.surjective_rangeRestrict
  let eQuot : ((N ⧸ AB) ⧸ SubB) ≃ₗ[R] QuotSMulTop b N :=
    Submodule.quotEquivOfEq _ _ hSubB_eq ≪≫ₗ Submodule.quotientQuotientEquivQuotient AB B hle
  have : Finite ↥SubB := Finite.of_equiv _ eSub.toEquiv
  have : Finite ((N ⧸ AB) ⧸ SubB) := Finite.of_equiv _ eQuot.symm.toEquiv
  obtain ⟨sec, hsec⟩ := SubB.mkQ_surjective.hasRightInverse
  have : Finite (QuotSMulTop (b * a) N) :=
    Finite.of_surjective (fun p : ↥SubB × ((N ⧸ AB) ⧸ SubB) ↦ p.1.1 + sec p.2) fun q ↦
      ⟨(⟨q - sec (SubB.mkQ q), (Submodule.Quotient.mk_eq_zero SubB).mp
        ((map_sub SubB.mkQ q _).trans (sub_eq_zero.mpr (hsec (SubB.mkQ q)).symm))⟩, SubB.mkQ q),
        sub_add_cancel q _⟩
  have hlag : Nat.card (N ⧸ AB) = Nat.card ((N ⧸ AB) ⧸ SubB) * Nat.card ↥SubB :=
    AddSubgroup.index_eq_card SubB.toAddSubgroup ▸
      (AddSubgroup.index_mul_card SubB.toAddSubgroup).symm
  exact ⟨‹_›, hlag.trans (congrArg₂ (· * ·)
    (Nat.card_congr eQuot.toEquiv) (Nat.card_congr eSub.symm.toEquiv))⟩

/-- **Asymptotic $\nu_{p, 0, m}$-quotient growth and $\mu > 0$ $p$-torsion lower bound.** Let $M$ be
a finitely generated torsion $\mathbb{Z}_p\llbracket X \rrbracket$-module such that
$M / \nu_{p, 0, m}(X) M$ is finite for every $m \in \mathbb{N}$. Then:
1. There exists $M_0 \in \mathbb{N}$ such that for every $m \ge M_0$,
   $\lvert M / \nu_{p, 0, m}(X) M \rvert = \lvert M / \nu_{p, 0, M_0}(X) M \rvert \cdot
   p^{\mu(M)(p^m - p^{M_0}) + \lambda(M)(m - M_0)}$.
2. If $\mu(M) \neq 0$, there exists $c_1 > 0$ such that for every $m \in \mathbb{N}$,
   $p^{p^m - 1} \le c_1 \cdot \lvert (M / \nu_{p, 0, m}(X) M)[p] \rvert$. -/
theorem exists_natCard_quotSMulTop_nuSeries_zero_and_mu_zero (p : ℕ) [hp : Fact p.Prime]
    {M : Type*} [AddCommGroup M] [Module ℤ_[p]⟦X⟧ M] [Module.Finite ℤ_[p]⟦X⟧ M]
    (hM_tors : Module.IsTorsion ℤ_[p]⟦X⟧ M)
    (hM_fin : ∀ m : ℕ, Finite (QuotSMulTop (nuSeries p ℤ_[p] 0 m) M)) :
    (∃ M0 : ℕ, ∀ m ≥ M0,
      Nat.card (QuotSMulTop (nuSeries p ℤ_[p] 0 m) M) =
        Nat.card (QuotSMulTop (nuSeries p ℤ_[p] 0 M0) M) *
          p ^ (TauCeti.Iwasawa.muInvariant ℤ_[p] M * (p ^ m - p ^ M0) +
            TauCeti.Iwasawa.lambdaInvariant ℤ_[p] M * (m - M0))) ∧
    (TauCeti.Iwasawa.muInvariant ℤ_[p] M ≠ 0 →
      ∃ c1 : ℕ, 0 < c1 ∧ ∀ m : ℕ,
        p ^ (p ^ m - 1) ≤
          c1 * Nat.card {y : QuotSMulTop (nuSeries p ℤ_[p] 0 m) M // p • y = 0}) := by
  have hdim : ringKrullDim ℤ_[p]⟦X⟧ = 2 :=
    TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing
  obtain ⟨r, a, b, m_exp, Fp, k_exp, hm_ne, hFk, f0, hf0⟩ :=
    TauCeti.Iwasawa.exists_isPseudoIsomorphism_elementary (M := M) (PadicInt.irreducible_p (p := p))
  let V (i : Fin a) := ℤ_[p]⟦X⟧ ⧸ Ideal.span {PowerSeries.C ((p : ℤ_[p]) ^ m_exp i)}
  let H (j : Fin b) := ℤ_[p]⟦X⟧ ⧸ Ideal.span {((Fp j ^ k_exp j : ℤ_[p][X]) : ℤ_[p]⟦X⟧)}
  let E := (∀ i, V i) × (∀ j, H j)
  have hr0 : r = 0 := by
    by_contra hr
    have i0 : Fin r := ⟨0, Nat.pos_of_ne_zero hr⟩
    have hcoker_tors := hf0.isPseudoNull_coker.isTorsion
    have hE_tors : Module.IsTorsion ℤ_[p]⟦X⟧
        (TauCeti.Iwasawa.Elementary ℤ_[p] (p : ℤ_[p]) r m_exp Fp k_exp) := fun y ↦ by
      obtain ⟨c1, hc1⟩ := @hcoker_tors (Submodule.Quotient.mk y)
      rw [Submonoid.smul_def, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hc1
      obtain ⟨x, hx⟩ := hc1
      obtain ⟨c2, hc2⟩ := @hM_tors x
      refine ⟨c2 * c1, ?_⟩
      rw [mul_smul, Submonoid.smul_def c1, ← hx, Submonoid.smul_def, ← map_smul,
        ← Submonoid.smul_def, hc2, map_zero]
    have hfst : Function.Surjective (LinearMap.fst ℤ_[p]⟦X⟧ (Fin r → ℤ_[p]⟦X⟧) E) :=
      Prod.fst_surjective
    have hF_tors : Module.IsTorsion ℤ_[p]⟦X⟧ (Fin r → ℤ_[p]⟦X⟧) := hE_tors.of_surjective hfst
    have hproj : Function.Surjective
        (LinearMap.proj (R := ℤ_[p]⟦X⟧) (φ := fun _ : Fin r ↦ ℤ_[p]⟦X⟧) i0) :=
      LinearMap.proj_surjective i0
    have h1_tors : Module.IsTorsion ℤ_[p]⟦X⟧ ℤ_[p]⟦X⟧ := hF_tors.of_surjective hproj
    obtain ⟨⟨s, hs⟩, hs1⟩ := @h1_tors 1
    exact nonZeroDivisors.ne_zero hs (by simpa [Submonoid.smul_def] using hs1)
  subst hr0
  let eProj : TauCeti.Iwasawa.Elementary ℤ_[p] (p : ℤ_[p]) 0 m_exp Fp k_exp ≃ₗ[ℤ_[p]⟦X⟧] E :=
    LinearEquiv.uniqueProd
  let f : M →ₗ[ℤ_[p]⟦X⟧] E := eProj.toLinearMap ∘ₗ f0
  have hf : TauCeti.Iwasawa.IsPseudoIsomorphism f :=
    (TauCeti.Iwasawa.IsPseudoIsomorphism.of_bijective eProj.bijective).comp hf0
  let mu : ℕ := TauCeti.Iwasawa.muInvariant ℤ_[p] M
  let lam : ℕ := TauCeti.Iwasawa.lambdaInvariant ℤ_[p] M
  have hmu : mu = ∑ i, m_exp i :=
    hf0.muInvariant_eq_sum (PadicInt.irreducible_p (p := p)) fun j ↦ (hFk j).1.monic
  have hlam : lam = ∑ j, k_exp j * (Fp j).natDegree :=
    hf0.lambdaInvariant_eq_sum (PadicInt.irreducible_p (p := p))
      (fun j ↦ (hFk j).1) (fun j ↦ (hFk j).2.1)
  have ⟨hker_fin, hcoker_fin⟩ := (TauCeti.Iwasawa.isPseudoIsomorphism_iff_finite hdim).mp hf
  refine ⟨?_, fun hmu_ne ↦ ?_⟩
  · let m0 : ℕ := lam + 1
    have hG_dist (j : Fin b) : (Fp j ^ k_exp j).IsDistinguishedAt (maximalIdeal ℤ_[p]) :=
      (hFk j).1.pow (k_exp j)
    have hG_deg (j : Fin b) : (Fp j ^ k_exp j).natDegree * ramificationIndex p ℤ_[p] < m0 := by
      rw [ramificationIndex_padicInt p, mul_one, (hFk j).1.monic.natDegree_pow]
      exact Nat.lt_succ_of_le (hlam ▸ Finset.single_le_sum
        (f := fun j ↦ k_exp j * (Fp j).natDegree) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j))
    have hE_fin0 : Finite (QuotSMulTop (nuSeries p ℤ_[p] 0 m0) E) :=
      (hf.finite_quotSMulTop_iff hdim (nuSeries p ℤ_[p] 0 m0)).mp (hM_fin m0)
    have hHj_fin0 (j : Fin b) : Finite (QuotSMulTop (nuSeries p ℤ_[p] 0 m0) (H j)) := by
      have hsnd : Function.Surjective (LinearMap.snd ℤ_[p]⟦X⟧ (∀ i, V i) (∀ j, H j)) :=
        Prod.snd_surjective
      have hHpi : Finite (QuotSMulTop (nuSeries p ℤ_[p] 0 m0) (∀ j, H j)) :=
        Finite.of_surjective _ (QuotSMulTop.map_surjective _ hsnd)
      exact Finite.of_surjective _
        (QuotSMulTop.map_surjective _ (LinearMap.proj_surjective j))
    have hV_tors (k1 k2 : ℕ) (i : Fin a) :
        Submodule.torsionBy ℤ_[p]⟦X⟧ (V i) (nuSeries p ℤ_[p] k1 k2) = ⊥ := by
      rw [nuSeries_def]
      refine PowerSeries.torsionBy_quotient_span_C_pow_eq_bot
        (PadicInt.irreducible_p (p := p)).prime (fun h0 ↦ ?_) (m_exp i)
      have hc := congrArg (PowerSeries.coeff (nuPoly p ℤ_[p] k1 k2).natDegree) h0
      rw [PowerSeries.coeff_map, map_zero, Polynomial.coeff_coe,
        (monic_nuPoly p ℤ_[p] k1 k2).coeff_natDegree, map_one] at hc
      exact one_ne_zero hc
    have hE_tors_of (r : ℤ_[p]⟦X⟧) (hv : ∀ i, Submodule.torsionBy ℤ_[p]⟦X⟧ (V i) r = ⊥)
        (hh : ∀ j, Submodule.torsionBy ℤ_[p]⟦X⟧ (H j) r = ⊥) :
        Submodule.torsionBy ℤ_[p]⟦X⟧ E r = ⊥ := by
      rw [eq_bot_iff]
      rintro ⟨xv, xh⟩ hxy
      rw [Submodule.mem_torsionBy_iff, Prod.smul_mk, Prod.mk_eq_zero] at hxy
      have hxv : xv = 0 := funext fun i ↦ (Submodule.mem_bot ℤ_[p]⟦X⟧).mp
        (hv i ▸ (Submodule.mem_torsionBy_iff _ _).mpr (congrFun hxy.1 i))
      have hxh : xh = 0 := funext fun j ↦ (Submodule.mem_bot ℤ_[p]⟦X⟧).mp
        (hh j ▸ (Submodule.mem_torsionBy_iff _ _).mpr (congrFun hxy.2 j))
      exact hxv ▸ hxh ▸ Submodule.zero_mem _
    have hE_tors_rel : ∀ {m : ℕ}, m0 ≤ m →
        Submodule.torsionBy ℤ_[p]⟦X⟧ E (nuSeries p ℤ_[p] m0 m) = ⊥ := fun {_} _ ↦
      hE_tors_of _ (hV_tors m0 _) fun j ↦
        torsionBy_nuSeries_quotient_span_eq_bot (hG_dist j) (hG_deg j) _
    have hE_tors_0 : Submodule.torsionBy ℤ_[p]⟦X⟧ E (nuSeries p ℤ_[p] 0 m0) = ⊥ :=
      hE_tors_of _ (hV_tors 0 m0) fun j ↦ by
        have Hw := (hG_dist j).isWeierstrassFactorizationAt
        exact (Hw.torsionBy_eq_bot_iff _).mpr ((Hw.finite_quotSMulTop_iff _).mp (hHj_fin0 j))
    have hE_tors_full : ∀ {m : ℕ}, m0 ≤ m →
        Submodule.torsionBy ℤ_[p]⟦X⟧ E (nuSeries p ℤ_[p] 0 m) = ⊥ := fun {m} hm ↦ by
      rw [eq_bot_iff]
      intro z hz
      rw [Submodule.mem_torsionBy_iff, ← nuSeries_mul_nuSeries p ℤ_[p] (Nat.zero_le m0) hm,
        mul_comm, mul_smul] at hz
      have hz1 : nuSeries p ℤ_[p] 0 m0 • z = 0 := (Submodule.mem_bot ℤ_[p]⟦X⟧).mp
        (hE_tors_rel hm ▸ (Submodule.mem_torsionBy_iff _ _).mpr hz)
      exact (Submodule.mem_bot ℤ_[p]⟦X⟧).mp
        (hE_tors_0 ▸ (Submodule.mem_torsionBy_iff _ _).mpr hz1)
    have hE_card_rel : ∀ {m : ℕ}, m0 ≤ m →
        Finite (QuotSMulTop (nuSeries p ℤ_[p] m0 m) E) ∧
        Nat.card (QuotSMulTop (nuSeries p ℤ_[p] m0 m) E) =
          p ^ (mu * (p ^ m - p ^ m0) + lam * (m - m0)) := fun {m} hm ↦ by
      let rq := nuSeries p ℤ_[p] m0 m
      have hν_dist := isDistinguishedAt_nuPoly p (padicInt_p_mem_maximalIdeal p) m0 m
      have hV_card (i : Fin a) :
          Nat.card (QuotSMulTop rq (V i)) = p ^ (m_exp i * (p ^ m - p ^ m0)) := by
        dsimp only [rq, V]
        rw [nuSeries_def, TauCeti.Iwasawa.natCard_quotSMulTop_quotient_span_C_pow
          (PadicInt.irreducible_p (p := p)) hν_dist.isWeierstrassFactorizationAt (m_exp i),
          natDegree_nuPoly p ℤ_[p] hm, PadicInt.card_residueField p]
      have : ∀ i, Finite (QuotSMulTop rq (V i)) := fun i ↦
        Nat.finite_of_card_ne_zero ((hV_card i).symm ▸ pow_ne_zero _ hp.out.ne_zero)
      have : ∀ j, Finite (QuotSMulTop rq (H j)) := fun j ↦
        finite_quotSMulTop_nuSeries_quotient_span (hG_dist j) (hG_deg j) m
      have hH_card (j : Fin b) :
          Nat.card (QuotSMulTop rq (H j)) = p ^ ((k_exp j * (Fp j).natDegree) * (m - m0)) := by
        dsimp only [rq, H]
        rw [natCard_quotSMulTop_nuSeries_quotient_span (hG_dist j) (hG_deg j) m,
          PadicInt.card_residueField p, ramificationIndex_padicInt p, one_mul,
          (hFk j).1.monic.natDegree_pow]
      let eProd := QuotSMulTop.equivQuotTensor rq E ≪≫ₗ
        TensorProduct.prodRight ℤ_[p]⟦X⟧ ℤ_[p]⟦X⟧ (ℤ_[p]⟦X⟧ ⧸ Ideal.span {rq})
          (∀ i, V i) (∀ j, H j) ≪≫ₗ
        (QuotSMulTop.equivQuotTensor rq (∀ i, V i)).symm.prodCongr
          (QuotSMulTop.equivQuotTensor rq (∀ j, H j)).symm
      let ePiV := QuotSMulTop.equivQuotTensor rq (∀ i, V i) ≪≫ₗ
        TensorProduct.piRight ℤ_[p]⟦X⟧ ℤ_[p]⟦X⟧ (ℤ_[p]⟦X⟧ ⧸ Ideal.span {rq}) V ≪≫ₗ
        LinearEquiv.piCongrRight fun i ↦ (QuotSMulTop.equivQuotTensor rq (V i)).symm
      let ePiH := QuotSMulTop.equivQuotTensor rq (∀ j, H j) ≪≫ₗ
        TensorProduct.piRight ℤ_[p]⟦X⟧ ℤ_[p]⟦X⟧ (ℤ_[p]⟦X⟧ ⧸ Ideal.span {rq}) H ≪≫ₗ
        LinearEquiv.piCongrRight fun j ↦ (QuotSMulTop.equivQuotTensor rq (H j)).symm
      let eEq := eProd ≪≫ₗ ePiV.prodCongr ePiH
      refine ⟨Finite.of_equiv _ eEq.symm.toEquiv, ?_⟩
      rw [Nat.card_congr eEq.toEquiv, Nat.card_prod, Nat.card_pi, Nat.card_pi]
      simp only [hV_card, hH_card]
      rw [Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, ← pow_add,
        ← Finset.sum_mul, ← hmu, ← Finset.sum_mul, ← hlam]
    have hle_ker : ∀ {m : ℕ}, m0 ≤ m →
        Submodule.torsionBy ℤ_[p]⟦X⟧ M (nuSeries p ℤ_[p] 0 m) ≤ LinearMap.ker f :=
      fun {m} hm y hy ↦ LinearMap.mem_ker.mpr <| (Submodule.mem_bot ℤ_[p]⟦X⟧).mp <|
        hE_tors_full hm ▸ (Submodule.mem_torsionBy_iff _ _).mpr
          ((map_smul f _ y).symm.trans
            ((congrArg f ((Submodule.mem_torsionBy_iff _ _).mp hy)).trans (map_zero f)))
    have hmono_sub : ∀ {m1 m2 : ℕ}, m1 ≤ m2 →
        Submodule.torsionBy ℤ_[p]⟦X⟧ M (nuSeries p ℤ_[p] 0 m1) ≤
          Submodule.torsionBy ℤ_[p]⟦X⟧ M (nuSeries p ℤ_[p] 0 m2) := fun hm12 y hy ↦ by
      obtain ⟨q, hq⟩ := nuSeries_dvd_nuSeries_left p ℤ_[p] (Nat.zero_le _) hm12
      rw [Submodule.mem_torsionBy_iff] at hy ⊢
      rw [hq, mul_comm, mul_smul, hy, smul_zero]
    let tCard (t : ℕ) : ℕ :=
      Nat.card (Submodule.torsionBy ℤ_[p]⟦X⟧ M (nuSeries p ℤ_[p] 0 (m0 + t)))
    have ht_mono : Monotone tCard := fun t1 t2 ht ↦ by
      have : Finite (Submodule.torsionBy ℤ_[p]⟦X⟧ M (nuSeries p ℤ_[p] 0 (m0 + t2))) :=
        Finite.of_injective _ (Submodule.inclusion_injective (hle_ker (Nat.le_add_right m0 t2)))
      exact Nat.card_le_card_of_injective _
        (Submodule.inclusion_injective (hmono_sub (Nat.add_le_add_left ht m0)))
    have ht_le (t : ℕ) : tCard t ≤ Nat.card (LinearMap.ker f) :=
      Nat.card_le_card_of_injective _
        (Submodule.inclusion_injective (hle_ker (Nat.le_add_right m0 t)))
    have hex_stab : ∃ K0 : ℕ, ∀ t ≥ K0, tCard t = tCard K0 := by
      by_contra! hns
      have hstep (K0 : ℕ) : ∃ t, K0 ≤ t ∧ tCard K0 < tCard t := by
        obtain ⟨t, ht, hne⟩ := hns K0
        exact ⟨t, ht, lt_of_le_of_ne (ht_mono ht) hne.symm⟩
      choose nxt _ hnxt using hstep
      have hgrow (j : ℕ) : j ≤ tCard (nxt^[j] 0) := by
        induction j with
        | zero => exact Nat.zero_le _
        | succ j ih =>
          have hlt : tCard (nxt^[j] 0) < tCard (nxt^[j + 1] 0) := by
            simpa only [Function.iterate_succ_apply'] using hnxt (nxt^[j] 0)
          omega
      exact absurd (hgrow (Nat.card (LinearMap.ker f) + 1))
        (not_le.mpr (Nat.lt_succ_of_le (ht_le _)))
    obtain ⟨K0, hK0⟩ := hex_stab
    let M0 : ℕ := m0 + K0
    have hm0_M0 : m0 ≤ M0 := Nat.le_add_right m0 K0
    refine ⟨M0, fun m hm ↦ ?_⟩
    have hm0_m : m0 ≤ m := hm0_M0.trans hm
    have hcard_E_full : ∀ {l : ℕ}, m0 ≤ l →
        Finite (QuotSMulTop (nuSeries p ℤ_[p] 0 l) E) ∧
        Nat.card (QuotSMulTop (nuSeries p ℤ_[p] 0 l) E) =
          p ^ (mu * (p ^ l - p ^ m0) + lam * (l - m0)) *
            Nat.card (QuotSMulTop (nuSeries p ℤ_[p] 0 m0) E) := fun {l} hl ↦ by
      obtain ⟨hfin_rel, hcard_rel⟩ := hE_card_rel hl
      have hmul_nu : nuSeries p ℤ_[p] 0 l = nuSeries p ℤ_[p] m0 l * nuSeries p ℤ_[p] 0 m0 := by
        rw [mul_comm, nuSeries_mul_nuSeries p ℤ_[p] (Nat.zero_le m0) hl]
      have hprod := natCard_quotSMulTop_mul_of_torsionBy_eq_bot (hE_tors_rel hl) hE_fin0 hfin_rel
      exact ⟨hmul_nu ▸ hprod.1, (congrArg (fun r ↦ Nat.card (QuotSMulTop r E)) hmul_nu).trans
        (hprod.2.trans (congrArg (· * _) hcard_rel))⟩
    have heuler_l : ∀ {l : ℕ}, M0 ≤ l →
        Nat.card (QuotSMulTop (nuSeries p ℤ_[p] 0 l) M) =
          Nat.card (QuotSMulTop (nuSeries p ℤ_[p] 0 l) E) * tCard K0 := fun {l} hl ↦ by
      have hm0_l : m0 ≤ l := hm0_M0.trans hl
      have : Finite (QuotSMulTop (nuSeries p ℤ_[p] 0 l) E) := (hcard_E_full hm0_l).1
      have : Subsingleton (Submodule.torsionBy ℤ_[p]⟦X⟧ E (nuSeries p ℤ_[p] 0 l)) :=
        Submodule.subsingleton_iff_eq_bot.mpr (hE_tors_full hm0_l)
      have hE1 : Nat.card (Submodule.torsionBy ℤ_[p]⟦X⟧ E (nuSeries p ℤ_[p] 0 l)) = 1 :=
        Nat.card_unique
      have heu := TauCeti.natCard_quotSMulTop_mul_natCard_torsionBy_of_finite_ker_of_finite_coker
        (nuSeries p ℤ_[p] 0 l) f
      rw [hE1, mul_one] at heu
      have ht_eq : Nat.card (Submodule.torsionBy ℤ_[p]⟦X⟧ M (nuSeries p ℤ_[p] 0 l)) =
          tCard K0 := by
        simpa [tCard, Nat.add_sub_of_le hm0_l] using hK0 (l - m0) (by omega)
      exact heu.trans (congrArg _ ht_eq)
    rw [heuler_l hm, heuler_l le_rfl, (hcard_E_full hm0_m).2, (hcard_E_full hm0_M0).2]
    have hp_le1 : p ^ m0 ≤ p ^ M0 := Nat.pow_le_pow_right hp.out.pos hm0_M0
    have hp_le2 : p ^ M0 ≤ p ^ m := Nat.pow_le_pow_right hp.out.pos hm
    have hexp : mu * (p ^ m - p ^ m0) + lam * (m - m0) =
        (mu * (p ^ M0 - p ^ m0) + lam * (M0 - m0)) +
          (mu * (p ^ m - p ^ M0) + lam * (m - M0)) := by
      have hp_sp : p ^ m - p ^ m0 = (p ^ M0 - p ^ m0) + (p ^ m - p ^ M0) := by omega
      have hm_sp : m - m0 = (M0 - m0) + (m - M0) := by omega
      rw [hp_sp, hm_sp]
      ring
    rw [hexp, pow_add]
    ring
  · have ha_ne : a ≠ 0 := fun ha0 ↦ by
      subst ha0
      exact hmu_ne (by simpa using hmu)
    let i0 : Fin a := ⟨0, Nat.pos_of_ne_zero ha_ne⟩
    let V1 := ℤ_[p]⟦X⟧ ⧸ Ideal.span {PowerSeries.C (p : ℤ_[p])}
    have hspan_le : Ideal.span {PowerSeries.C ((p : ℤ_[p]) ^ m_exp i0)} ≤
        Ideal.span {PowerSeries.C (p : ℤ_[p])} := by
      rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
      obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (hm_ne i0)
      exact ⟨PowerSeries.C ((p : ℤ_[p]) ^ t),
        by rw [ht, pow_succ', _root_.map_mul PowerSeries.C]⟩
    let π1 : V i0 →ₗ[ℤ_[p]⟦X⟧] V1 := Submodule.factor hspan_le
    have hπ1_surj : Function.Surjective π1 := Submodule.factor_surjective hspan_le
    let π : E →ₗ[ℤ_[p]⟦X⟧] V1 :=
      π1.comp ((LinearMap.proj i0).comp (LinearMap.fst ℤ_[p]⟦X⟧ (∀ i, V i) (∀ j, H j)))
    have hπ_surj : Function.Surjective π :=
      hπ1_surj.comp ((LinearMap.proj_surjective (R := ℤ_[p]⟦X⟧) (φ := V) i0).comp
        Prod.fst_surjective)
    let g : M →ₗ[ℤ_[p]⟦X⟧] V1 := π.comp f
    have hle_ker_π : LinearMap.range f ≤ LinearMap.ker ((LinearMap.range g).mkQ.comp π) := by
      rintro _ ⟨y, rfl⟩
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact ⟨y, rfl⟩
    let desc0 : (E ⧸ LinearMap.range f) →ₗ[ℤ_[p]⟦X⟧] (V1 ⧸ LinearMap.range g) :=
      (LinearMap.range f).liftQ ((LinearMap.range g).mkQ.comp π) hle_ker_π
    have hdesc0_surj : Function.Surjective desc0 := fun q ↦ by
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      obtain ⟨z, rfl⟩ := hπ_surj v
      exact ⟨Submodule.Quotient.mk z, rfl⟩
    have : Finite (V1 ⧸ LinearMap.range g) := Finite.of_surjective desc0 hdesc0_surj
    let c1 : ℕ := Nat.card (V1 ⧸ LinearMap.range g)
    refine ⟨c1, Nat.card_pos, fun m ↦ ?_⟩
    let νm := nuSeries p ℤ_[p] 0 m
    let Ym := QuotSMulTop νm M
    let Qm := QuotSMulTop νm V1
    let gm : Ym →ₗ[ℤ_[p]⟦X⟧] Qm := QuotSMulTop.map νm g
    have : Finite Ym := hM_fin m
    have hν_dist := isDistinguishedAt_nuPoly p (padicInt_p_mem_maximalIdeal p) 0 m
    have hν_wf := hν_dist.isWeierstrassFactorizationAt
    have hQm_card : Nat.card Qm = p ^ (p ^ m - 1) := by
      dsimp only [Qm, V1, νm]
      rw [nuSeries_def, ← pow_one (p : ℤ_[p]),
        TauCeti.Iwasawa.natCard_quotSMulTop_quotient_span_C_pow
          (PadicInt.irreducible_p (p := p)) hν_wf 1,
        natDegree_nuPoly p ℤ_[p] (Nat.zero_le m), PadicInt.card_residueField p, one_mul, pow_zero]
    have : Finite Qm :=
      Nat.finite_of_card_ne_zero (hQm_card.symm ▸ pow_ne_zero _ hp.out.ne_zero)
    have hle_qm : LinearMap.range g ≤
        LinearMap.ker ((LinearMap.range gm).mkQ.comp (νm • (⊤ : Submodule ℤ_[p]⟦X⟧ V1)).mkQ) := by
      rintro _ ⟨y, rfl⟩
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact ⟨Submodule.Quotient.mk y, rfl⟩
    let desc_m : (V1 ⧸ LinearMap.range g) →ₗ[ℤ_[p]⟦X⟧] (Qm ⧸ LinearMap.range gm) :=
      (LinearMap.range g).liftQ
        ((LinearMap.range gm).mkQ.comp (νm • (⊤ : Submodule ℤ_[p]⟦X⟧ V1)).mkQ) hle_qm
    have hdesc_m_surj : Function.Surjective desc_m := fun q ↦ by
      obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ u
      exact ⟨Submodule.Quotient.mk v, rfl⟩
    have hcard_coker_m : Nat.card (Qm ⧸ LinearMap.range gm) ≤ c1 :=
      Nat.card_le_card_of_surjective desc_m hdesc_m_surj
    have hQm_lag := (AddSubgroup.index_mul_card (LinearMap.range gm).toAddSubgroup).symm
    rw [AddSubgroup.index_eq_card] at hQm_lag
    have hQm_le : p ^ (p ^ m - 1) ≤ c1 * Nat.card (LinearMap.range gm) := by
      rw [← hQm_card, hQm_lag]
      exact Nat.mul_le_mul_right _ hcard_coker_m
    have hp_zero_Qm (q : Qm) : p • q = 0 := by
      obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective u
      rw [← Submodule.Quotient.mk_smul, ← Nat.cast_smul_eq_nsmul ℤ_[p]⟦X⟧,
        Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul,
        show (Ideal.Quotient.mk (Ideal.span {PowerSeries.C (p : ℤ_[p])})
          ((p : ℤ_[p]⟦X⟧) * s)) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr
          (Ideal.mem_span_singleton.mpr ⟨s, by simp⟩),
        Submodule.Quotient.mk_zero]
    let μp : Ym →+ Ym := nsmulAddMonoidHom p
    have hrange_le_ker : μp.range ≤ gm.toAddMonoidHom.ker := by
      rintro _ ⟨y, rfl⟩
      exact (map_nsmul gm p y).trans (hp_zero_Qm (gm y))
    let bar_gm : (Ym ⧸ μp.range) →+ LinearMap.range gm :=
      QuotientAddGroup.lift μp.range gm.toAddMonoidHom.rangeRestrict fun _ hx ↦
        Subtype.ext (hrange_le_ker hx)
    have hrg_le_quot : Nat.card (LinearMap.range gm) ≤ Nat.card (Ym ⧸ μp.range) :=
      Nat.card_le_card_of_surjective bar_gm fun ⟨_, y, hy⟩ ↦
        ⟨QuotientAddGroup.mk y, Subtype.ext hy⟩
    have hlag_r : Nat.card (Ym ⧸ μp.range) * Nat.card μp.range = Nat.card Ym :=
      AddSubgroup.index_eq_card μp.range ▸ AddSubgroup.index_mul_card μp.range
    have hlag_k : Nat.card (Ym ⧸ μp.ker) * Nat.card μp.ker = Nat.card Ym :=
      AddSubgroup.index_eq_card μp.ker ▸ AddSubgroup.index_mul_card μp.ker
    have hquot_eq_r : Nat.card (Ym ⧸ μp.ker) = Nat.card μp.range :=
      Nat.card_congr (QuotientAddGroup.quotientKerEquivRange μp).toEquiv
    have hquot_eq_ker : Nat.card (Ym ⧸ μp.range) = Nat.card μp.ker :=
      Nat.eq_of_mul_eq_mul_right Nat.card_pos
        (hlag_r.trans (hlag_k.symm.trans (by rw [hquot_eq_r, mul_comm])))
    have hker_eq : Nat.card μp.ker = Nat.card {y : Ym // p • y = 0} :=
      Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ Iff.rfl)
    exact hQm_le.trans (Nat.mul_le_mul_left c1 (hrg_le_quot.trans_eq (hquot_eq_ker.trans hker_eq)))

end NuZeroGrowth

end PaperLib.NumberTheory.Iwasawa
