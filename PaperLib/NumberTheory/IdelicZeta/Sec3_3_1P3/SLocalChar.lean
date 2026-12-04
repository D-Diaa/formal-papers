/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.NumberField.AdeleRing
public import Mathlib.Topology.Algebra.PontryaginDual
public import TauCeti.Analysis.SpecialFunctions.Complex.ArchimedeanCharacter
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.FiniteComponent
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.InfinityType
public import TauCeti.NumberTheory.NumberField.Global.Ideles.GaloisAction
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Splitting

import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Instances.AddCircle.Defs
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import TauCeti.RingTheory.ClassGroup.HeightOneSpectrum
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import TauCeti.Topology.Algebra.PontryaginDual

/-!
# `S`-local adeles, `S`-local ideles, quasi-characters, and Hecke character extensions

Let `F` be a number field and `S_f` a finite set of finite places of `F`. This file develops the
`S`-local adele ring `A_{F,S}`, the `S`-local idele group `J_{F,S}`, its norm `|·|_{F,S}`, the
norm-one subgroup `J_{F,S}^1` with its splitting `J_{F,S} ≃ₜ* J_{F,S}^1 × ℝ_{>0}`, the
quasi-character group `Ω(J_{F,S})`, local restrictions of unitary `S`-local characters to real,
complex, and finite places, and the extension of continuous unitary characters from the open-closed
subgroup `C_{F,S} ⊂ C_F` to global unitary Hecke characters unramified outside a finite set
`S'_f ⊇ S_f` generating the class group.

## Main definitions

* `IdelicZeta.SLocalAdele`: the `S`-local adele ring
  `InfiniteAdeleRing F × ∀ v : S_f, v.1.adicCompletion F`.
* `IdelicZeta.SLocalIdele`: the `S`-local idele group
  `(InfiniteAdeleRing F)ˣ × ∀ v : S_f, (v.1.adicCompletion F)ˣ`.
* `IdelicZeta.ofInfinitePlace`, `IdelicZeta.ofFinitePlace`: closed topological
  group embeddings of the local unit groups at infinite and finite places into `SLocalIdele`.
* `IdelicZeta.sLocalNorm`, `IdelicZeta.sLocalNormSection`,
  `IdelicZeta.sLocalNormOne`, `IdelicZeta.sLocalNormOneProdEquiv`: the `S`-local
  norm, its continuous section at an infinite place, its kernel, and the resulting splitting
  `J_{F,S} ≃ₜ* J_{F,S}^1 × ℝ_{>0}`.
* `IdelicZeta.SLocalQuasiChar`, `IdelicZeta.SLocalUnitaryChar`,
  `IdelicZeta.sLocalNormPow`, `IdelicZeta.SLocalUnitaryChar.toQuasiChar`,
  `IdelicZeta.SLocalUnitaryChar.twist`: quasi-characters, unitary characters, norm powers,
  and twisting on `J_{F,S}`.
* `IdelicZeta.SLocalUnitaryChar.infiniteComponent`, `finiteComponent`, `realComponent`,
  `complexComponent`, `realParity`, `realImagShift`, `complexAngularFreq`, `complexImagShift`:
  local restrictions and archimedean parameters of a unitary `S`-local character.
* `IdelicZeta.sIdeleClassSubgroup`, `IdelicZeta.sIdelesToSLocalIdele`: the
  open-closed subgroup `C_{F,S} ⊂ C_F` and the continuous projection `I_{F,S} →ₜ* J_{F,S}`.

## Main results

* `IdelicZeta.realComponent_eq_realUnitsCharacter`,
  `IdelicZeta.complexComponent_eq_complexUnitsCharacter`: explicit archimedean formulas for
  unitary `S`-local characters.
* `IdelicZeta.exists_continuous_extension_of_isOpen`: every continuous unitary character of
  an open subgroup of a commutative topological group extends to the ambient group.
* `IdelicZeta.exists_heckeCharacter_extension_of_sIdeleClass`,
  `IdelicZeta.exists_heckeCharacter_extension_of_sLocalUnitaryChar`: extension of unitary
  characters from `C_{F,S}` and from `S`-unit-trivial unitary characters of `J_{F,S}` to global
  unitary Hecke characters unramified outside a finite set `S'_f ⊇ S_f` generating the class group.

## Source correspondence

Formalizes Section 3.3.1 (the `S`-local adele ring, `S`-local idele group, norm splitting,
quasi-characters, local restrictions, and Remark 3.3.1.6 on extending unitary characters from
`C_{F,S}` to global Hecke characters).
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField NumberField.InfinitePlace
  NumberField.InfinitePlace.Completion TauCeti.GlobalNumberFields Topology
open scoped NNReal NumberField

namespace IdelicZeta

/-! ### Part 1: `S`-local adeles, `S`-local ideles, and the `S`-local norm -/

section SLocalIdele

variable (F : Type*) [Field F] [NumberField F] (S_f : Finset (HeightOneSpectrum (𝓞 F)))

/-- The `S`-local adele ring `A_{F,S} = F_∞ × ∏_{v ∈ S_f} F_v` for a finite set `S_f` of finite
places of a number field `F`. -/
abbrev SLocalAdele :=
  InfiniteAdeleRing F × (∀ v : S_f, v.1.adicCompletion F)

/-- The `S`-local idele group `J_{F,S} = F_∞ˣ × ∏_{v ∈ S_f} F_vˣ` for a finite set `S_f` of finite
places of a number field `F`. -/
abbrev SLocalIdele :=
  (InfiniteAdeleRing F)ˣ × (∀ v : S_f, (v.1.adicCompletion F)ˣ)

variable {F S_f}

omit [NumberField F] in
private lemma infiniteAdeleRing_one_apply (w : InfinitePlace F) :
    (1 : InfiniteAdeleRing F) w = 1 :=
  rfl

omit [NumberField F] in
private lemma infiniteAdeleRing_mul_apply (a b : InfiniteAdeleRing F) (w : InfinitePlace F) :
    (a * b) w = a w * b w :=
  rfl

/-- The continuous group homomorphism embedding `F_wˣ` into `J_{F,S}` at an infinite place `w`,
setting all other infinite and finite coordinates to `1`. -/
def ofInfinitePlace (w : InfinitePlace F) : w.Completionˣ →ₜ* SLocalIdele F S_f where
  toMonoidHom :=
    (MonoidHom.inl (InfiniteAdeleRing F)ˣ (∀ v : S_f, (v.1.adicCompletion F)ˣ)).comp
      (Units.map (InfiniteAdeleRing.ofCompletion w))
  continuous_toFun :=
    ((InfiniteAdeleRing.continuous_ofCompletion F w).units_map _).prodMk continuous_const

/-- The infinite component of `ofInfinitePlace w u` is `u` placed at `w`. -/
@[simp]
theorem ofInfinitePlace_apply_fst (w : InfinitePlace F) (u : w.Completionˣ) :
    (ofInfinitePlace (S_f := S_f) w u).1 = Units.map (InfiniteAdeleRing.ofCompletion w) u :=
  (rfl)

/-- The finite component of `ofInfinitePlace w u` is `1`. -/
@[simp]
theorem ofInfinitePlace_apply_snd (w : InfinitePlace F) (u : w.Completionˣ) :
    (ofInfinitePlace (S_f := S_f) w u).2 = 1 :=
  (rfl)

/-- At its own infinite place `w`, the coordinate of `ofInfinitePlace w u` is `u`. -/
theorem coe_ofInfinitePlace_fst_self (w : InfinitePlace F) (u : w.Completionˣ) :
    ((ofInfinitePlace (S_f := S_f) w u).1 : InfiniteAdeleRing F) w = (u : w.Completion) := by
  classical
  change InfiniteAdeleRing.ofCompletion w (u : w.Completion) w = (u : w.Completion)
  rw [InfiniteAdeleRing.ofCompletion_apply, Pi.mulSingle_eq_same]

/-- Away from its own infinite place `w`, the coordinates of `ofInfinitePlace w u` are `1`. -/
theorem coe_ofInfinitePlace_fst_of_ne {w w' : InfinitePlace F} (h : w' ≠ w) (u : w.Completionˣ) :
    ((ofInfinitePlace (S_f := S_f) w u).1 : InfiniteAdeleRing F) w' = 1 := by
  classical
  change InfiniteAdeleRing.ofCompletion w (u : w.Completion) w' = 1
  rw [InfiniteAdeleRing.ofCompletion_apply, Pi.mulSingle_eq_of_ne h]

/-- The embedding `ofInfinitePlace w : F_wˣ →ₜ* J_{F,S}` is injective. -/
theorem ofInfinitePlace_injective (w : InfinitePlace F) :
    Function.Injective (ofInfinitePlace (F := F) (S_f := S_f) w) := by
  intro u v h
  apply Units.ext
  have h1 := congrArg (fun x : SLocalIdele F S_f ↦ (x.1 : InfiniteAdeleRing F) w) h
  simpa only [coe_ofInfinitePlace_fst_self] using h1

/-- The embedding `ofInfinitePlace w : F_wˣ →ₜ* J_{F,S}` is a closed topological embedding. -/
theorem isClosedEmbedding_ofInfinitePlace (w : InfinitePlace F) :
    IsClosedEmbedding (ofInfinitePlace (F := F) (S_f := S_f) w) := by
  let proj : SLocalIdele F S_f → w.Completionˣ :=
    fun x ↦ ContinuousMulEquiv.piUnits x.1 w
  have hproj : Continuous proj :=
    (continuous_apply w).comp (ContinuousMulEquiv.piUnits.continuous.comp continuous_fst)
  have hleft : Function.LeftInverse proj (ofInfinitePlace (F := F) (S_f := S_f) w) := by
    intro u
    exact Units.ext (coe_ofInfinitePlace_fst_self (S_f := S_f) w u)
  have hclosed : IsClosed (Set.range (ofInfinitePlace (F := F) (S_f := S_f) w)) := by
    have hset : Set.range (ofInfinitePlace (F := F) (S_f := S_f) w) =
        {x : SLocalIdele F S_f | ofInfinitePlace w (proj x) = x} := by
      ext x
      constructor
      · rintro ⟨u, rfl⟩
        exact congrArg (ofInfinitePlace w) (hleft u)
      · intro hx
        exact ⟨proj x, hx⟩
    rw [hset]
    exact isClosed_eq ((ofInfinitePlace w).continuous.comp hproj) continuous_id
  exact ⟨.of_leftInverse hleft hproj (ofInfinitePlace w).continuous, hclosed⟩

/-- The continuous group homomorphism embedding `F_vˣ` into `J_{F,S}` at a finite place `v ∈ S_f`,
setting all other coordinates to `1`. -/
def ofFinitePlace (v : S_f) : (v.1.adicCompletion F)ˣ →ₜ* SLocalIdele F S_f where
  toMonoidHom := by
    classical
    exact (MonoidHom.inr (InfiniteAdeleRing F)ˣ (∀ u : S_f, (u.1.adicCompletion F)ˣ)).comp
      (MonoidHom.mulSingle (fun u : S_f ↦ (u.1.adicCompletion F)ˣ) v)
  continuous_toFun := by
    classical
    refine continuous_const.prodMk (continuous_pi fun v' ↦ ?_)
    by_cases hv : v' = v
    · subst hv
      exact continuous_id.congr fun u ↦
        (Pi.mulSingle_eq_same (M := fun x : S_f ↦ (x.1.adicCompletion F)ˣ) v' u).symm
    · have hconst : (fun u : (v.1.adicCompletion F)ˣ ↦
          MonoidHom.mulSingle (fun x : S_f ↦ (x.1.adicCompletion F)ˣ) v u v') = fun _ ↦ 1 := by
        funext u
        exact Pi.mulSingle_eq_of_ne (M := fun x : S_f ↦ (x.1.adicCompletion F)ˣ) hv u
      rw [hconst]
      exact continuous_const

/-- The infinite component of `ofFinitePlace v u` is `1`. -/
@[simp]
theorem ofFinitePlace_apply_fst (v : S_f) (u : (v.1.adicCompletion F)ˣ) :
    (ofFinitePlace v u).1 = 1 :=
  (rfl)

/-- At its own finite place `v`, the coordinate of `ofFinitePlace v u` is `u`. -/
@[simp]
theorem ofFinitePlace_apply_snd_self (v : S_f) (u : (v.1.adicCompletion F)ˣ) :
    (ofFinitePlace v u).2 v = u := by
  classical
  exact Pi.mulSingle_eq_same (M := fun x : S_f ↦ (x.1.adicCompletion F)ˣ) v u

/-- Away from its own finite place `v`, the coordinates of `ofFinitePlace v u` are `1`. -/
@[simp]
theorem ofFinitePlace_apply_snd_of_ne {v v' : S_f} (h : v' ≠ v) (u : (v.1.adicCompletion F)ˣ) :
    (ofFinitePlace v u).2 v' = 1 := by
  classical
  exact Pi.mulSingle_eq_of_ne (M := fun x : S_f ↦ (x.1.adicCompletion F)ˣ) h u

/-- The embedding `ofFinitePlace v : F_vˣ →ₜ* J_{F,S}` is injective. -/
theorem ofFinitePlace_injective (v : S_f) :
    Function.Injective (ofFinitePlace (F := F) (S_f := S_f) v) := by
  intro u₁ u₂ h
  have h2 := congrArg (fun x : SLocalIdele F S_f ↦ x.2 v) h
  simpa only [ofFinitePlace_apply_snd_self] using h2

/-- The embedding `ofFinitePlace v : F_vˣ →ₜ* J_{F,S}` is a closed topological embedding. -/
theorem isClosedEmbedding_ofFinitePlace (v : S_f) :
    IsClosedEmbedding (ofFinitePlace (F := F) (S_f := S_f) v) := by
  let proj : SLocalIdele F S_f → (v.1.adicCompletion F)ˣ := fun x ↦ x.2 v
  have hproj : Continuous proj := (continuous_apply v).comp continuous_snd
  have hleft : Function.LeftInverse proj (ofFinitePlace (F := F) (S_f := S_f) v) :=
    ofFinitePlace_apply_snd_self v
  have hclosed : IsClosed (Set.range (ofFinitePlace (F := F) (S_f := S_f) v)) := by
    have hset : Set.range (ofFinitePlace (F := F) (S_f := S_f) v) =
        {x : SLocalIdele F S_f | ofFinitePlace v (proj x) = x} := by
      ext x
      constructor
      · rintro ⟨u, rfl⟩
        exact congrArg (ofFinitePlace v) (hleft u)
      · intro hx
        exact ⟨proj x, hx⟩
    rw [hset]
    exact isClosed_eq ((ofFinitePlace v).continuous.comp hproj) continuous_id
  exact ⟨.of_leftInverse hleft hproj (ofFinitePlace v).continuous, hclosed⟩

/-! ### The `S`-local norm and its splitting -/

private def sLocalNormAux (x : SLocalIdele F S_f) : ℝ :=
  (∏ w : InfinitePlace F, completionNormalizedAbsValue w ((x.1 : InfiniteAdeleRing F) w)) *
    ∏ v : S_f, ‖(x.2 v : v.1.adicCompletion F)‖

private lemma sLocalNormAux_nonneg (x : SLocalIdele F S_f) : 0 ≤ sLocalNormAux x :=
  mul_nonneg (Finset.prod_nonneg fun w _ ↦ by simp [completionNormalizedAbsValue_apply])
    (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)

private lemma sLocalNormAux_one : sLocalNormAux (1 : SLocalIdele F S_f) = 1 := by
  simp only [sLocalNormAux, Prod.fst_one, Prod.snd_one, Units.val_one, Pi.one_apply, norm_one,
    Finset.prod_const_one, mul_one]
  exact Finset.prod_eq_one fun w _ ↦ by rw [infiniteAdeleRing_one_apply, map_one]

private lemma sLocalNormAux_mul (x y : SLocalIdele F S_f) :
    sLocalNormAux (x * y) = sLocalNormAux x * sLocalNormAux y := by
  simp only [sLocalNormAux, Prod.fst_mul, Prod.snd_mul, Units.val_mul, infiniteAdeleRing_mul_apply,
    Pi.mul_apply, map_mul, norm_mul, Finset.prod_mul_distrib]
  ring

private lemma continuous_sLocalNormAux : Continuous (sLocalNormAux (F := F) (S_f := S_f)) := by
  refine Continuous.mul ?_ ?_
  · refine continuous_finsetProd Finset.univ fun w _ ↦ ?_
    exact (continuous_completionNormalizedAbsValue w).comp
      (((continuous_apply w).comp Units.continuous_val).comp continuous_fst)
  · refine continuous_finsetProd Finset.univ fun v _ ↦ ?_
    exact continuous_norm.comp
      (Units.continuous_val.comp ((continuous_apply v).comp continuous_snd))

private def sLocalNormHom : SLocalIdele F S_f →* ℝ≥0ˣ :=
  MonoidHom.toHomUnits
    { toFun x := (sLocalNormAux x).toNNReal
      map_one' := by simp [sLocalNormAux_one]
      map_mul' x y := by rw [sLocalNormAux_mul, Real.toNNReal_mul (sLocalNormAux_nonneg x)] }

/-- The `S`-local idele norm `|·|_{F,S} : J_{F,S} →ₜ* ℝ≥0ˣ`, given by the product of the normalized
absolute values at all infinite places and the `v`-adic norms at all finite places `v ∈ S_f`. -/
def sLocalNorm : SLocalIdele F S_f →ₜ* ℝ≥0ˣ where
  toMonoidHom := sLocalNormHom
  continuous_toFun := by
    have h : Continuous fun x : SLocalIdele F S_f ↦ (sLocalNormHom x : ℝ≥0) :=
      continuous_real_toNNReal.comp continuous_sLocalNormAux
    exact Units.continuous_iff.mpr ⟨h, (h.comp continuous_inv).congr fun x ↦ by simp⟩

/-- Evaluating the `S`-local idele norm gives the product of the normalized archimedean absolute
values and the finite norms at places in `S_f`. -/
theorem coe_sLocalNorm (x : SLocalIdele F S_f) :
    ((sLocalNorm x : ℝ≥0) : ℝ) =
      (∏ w : InfinitePlace F, completionNormalizedAbsValue w ((x.1 : InfiniteAdeleRing F) w)) *
        ∏ v : S_f, ‖(x.2 v : v.1.adicCompletion F)‖ :=
  Real.coe_toNNReal _ (sLocalNormAux_nonneg x)

/-- On an `S`-local idele concentrated at an infinite place `w`, `sLocalNorm` equals the normalized
absolute value at `w`. -/
@[simp]
theorem coe_sLocalNorm_ofInfinitePlace (w : InfinitePlace F) (u : w.Completionˣ) :
    ((sLocalNorm (ofInfinitePlace (S_f := S_f) w u) : ℝ≥0) : ℝ) =
      completionNormalizedAbsValue w u := by
  rw [coe_sLocalNorm, Finset.prod_eq_single w
    (fun w' _ hw' ↦ by rw [coe_ofInfinitePlace_fst_of_ne hw', map_one]) (by simp),
    coe_ofInfinitePlace_fst_self]
  simp

/-- On an `S`-local idele concentrated at a finite place `v ∈ S_f`, `sLocalNorm` equals the
`v`-adic norm. -/
@[simp]
theorem coe_sLocalNorm_ofFinitePlace (v : S_f) (u : (v.1.adicCompletion F)ˣ) :
    ((sLocalNorm (ofFinitePlace v u) : ℝ≥0) : ℝ) = ‖(u : v.1.adicCompletion F)‖ := by
  rw [coe_sLocalNorm, Finset.prod_eq_single v
    (fun v' _ hv' ↦ by simp [ofFinitePlace_apply_snd_of_ne hv']) (by simp),
    ofFinitePlace_apply_snd_self]
  have h1 : (∏ w : InfinitePlace F,
      completionNormalizedAbsValue w (((ofFinitePlace v u).1 : InfiniteAdeleRing F) w)) = 1 :=
    Finset.prod_eq_one fun w _ ↦ by
      rw [ofFinitePlace_apply_fst, Units.val_one, infiniteAdeleRing_one_apply, map_one]
  rw [h1, one_mul]

/-- The continuous section of `sLocalNorm` at an infinite place `w`, sending `t : ℝ≥0ˣ` to the
`S`-local idele concentrated at `w` with coordinate `t ^ (1 / m_w)`. -/
def sLocalNormSection (w : InfinitePlace F) : ℝ≥0ˣ →ₜ* SLocalIdele F S_f :=
  (ofInfinitePlace (S_f := S_f) w).comp (completionNormSection w)

/-- Evaluation formula for `sLocalNormSection w`. -/
theorem sLocalNormSection_apply (w : InfinitePlace F) (t : ℝ≥0ˣ) :
    sLocalNormSection (S_f := S_f) w t = ofInfinitePlace w (completionNormSection w t) :=
  (rfl)

/-- The section `sLocalNormSection w` is right inverse to `sLocalNorm`. -/
@[simp]
theorem sLocalNorm_sLocalNormSection (w : InfinitePlace F) (t : ℝ≥0ˣ) :
    sLocalNorm (sLocalNormSection (S_f := S_f) w t) = t :=
  Units.ext <| NNReal.eq <| by
    rw [sLocalNormSection_apply, coe_sLocalNorm_ofInfinitePlace,
      completionNormalizedAbsValue_completionNormSection]

/-- The `S`-local idele norm `sLocalNorm` is surjective onto `ℝ≥0ˣ`. -/
theorem sLocalNorm_surjective : Function.Surjective (sLocalNorm (F := F) (S_f := S_f)) := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  exact Function.RightInverse.surjective (sLocalNorm_sLocalNormSection w)

/-- The `S`-local idele norm `sLocalNorm` is an open quotient map onto `ℝ≥0ˣ`. -/
theorem isOpenQuotientMap_sLocalNorm :
    IsOpenQuotientMap (sLocalNorm (F := F) (S_f := S_f)) := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  exact MonoidHom.isOpenQuotientMap_of_isQuotientMap <|
    .of_inverse (sLocalNormSection (S_f := S_f) w).continuous sLocalNorm.continuous
      (sLocalNorm_sLocalNormSection w)

variable (F S_f) in
/-- The norm-one subgroup `J_{F,S}^1` of the `S`-local idele group `J_{F,S}`, defined as the
kernel of `sLocalNorm`. -/
def sLocalNormOne : Subgroup (SLocalIdele F S_f) :=
  (sLocalNorm (F := F) (S_f := S_f)).ker

/-- Membership in `sLocalNormOne F S_f` is equivalent to `sLocalNorm x = 1`. -/
@[simp]
theorem mem_sLocalNormOne_iff {x : SLocalIdele F S_f} :
    x ∈ sLocalNormOne F S_f ↔ sLocalNorm x = 1 :=
  MonoidHom.mem_ker

/-- The norm-one subgroup `J_{F,S}^1` is closed in `J_{F,S}`. -/
theorem isClosed_sLocalNormOne :
    IsClosed (sLocalNormOne F S_f : Set (SLocalIdele F S_f)) :=
  (sLocalNorm (F := F) (S_f := S_f)).isClosed_ker

/-- The topological group splitting `J_{F,S} ≃ₜ* J_{F,S}^1 × ℝ≥0ˣ` determined by an infinite
place `w`. -/
def sLocalNormOneProdEquiv (w : InfinitePlace F) :
    SLocalIdele F S_f ≃ₜ* sLocalNormOne F S_f × ℝ≥0ˣ :=
  ContinuousMulEquiv.kerProdOfRightInverse
    (sLocalNorm (F := F) (S_f := S_f))
    (sLocalNormSection (S_f := S_f) w)
    (sLocalNorm_sLocalNormSection w)
    (fun _ ↦ mem_sLocalNormOne_iff)

/-- The norm-one component of `sLocalNormOneProdEquiv w` is `x * (sLocalNormSection w |x|)⁻¹`. -/
@[simp]
theorem coe_sLocalNormOneProdEquiv_fst (w : InfinitePlace F) (x : SLocalIdele F S_f) :
    ((sLocalNormOneProdEquiv w x).1 : SLocalIdele F S_f) =
      x * (sLocalNormSection w (sLocalNorm x))⁻¹ := by
  rw [sLocalNormOneProdEquiv, ContinuousMulEquiv.coe_kerProdOfRightInverse_apply_fst]

/-- The `ℝ≥0ˣ` component of `sLocalNormOneProdEquiv w` is `sLocalNorm x`. -/
@[simp]
theorem sLocalNormOneProdEquiv_snd (w : InfinitePlace F) (x : SLocalIdele F S_f) :
    (sLocalNormOneProdEquiv w x).2 = sLocalNorm x := by
  rw [sLocalNormOneProdEquiv, ContinuousMulEquiv.kerProdOfRightInverse_apply_snd]

/-- The inverse of `sLocalNormOneProdEquiv w` multiplies the norm-one part by the section at `w`. -/
@[simp]
theorem sLocalNormOneProdEquiv_symm_apply (w : InfinitePlace F)
    (p : sLocalNormOne F S_f × ℝ≥0ˣ) :
    (sLocalNormOneProdEquiv w).symm p = (p.1 : SLocalIdele F S_f) * sLocalNormSection w p.2 := by
  rw [sLocalNormOneProdEquiv, ContinuousMulEquiv.kerProdOfRightInverse_symm_apply]

end SLocalIdele

/-! ### Part 2: Quasi-characters `Ω(J_{F,S})`, unitary characters, and local restrictions -/

section SLocalChars

variable (F : Type*) [Field F] [NumberField F] (S_f : Finset (HeightOneSpectrum (𝓞 F)))

/-- The group `Ω(J_{F,S})` of quasi-characters (continuous homomorphisms `J_{F,S} →ₜ* ℂˣ`). -/
abbrev SLocalQuasiChar :=
  ContinuousMonoidHom (SLocalIdele F S_f) ℂˣ

/-- The group of unitary characters (Pontryagin dual `J_{F,S} →ₜ* Circle`) of `J_{F,S}`. -/
abbrev SLocalUnitaryChar :=
  PontryaginDual (SLocalIdele F S_f)

variable {F S_f}

/-- The continuous embedding `Circle →ₜ* ℂˣ` sending a unit complex number to the corresponding
complex unit. -/
private def circleToUnitsHom : Circle →ₜ* ℂˣ where
  toMonoidHom := Circle.toUnits
  continuous_toFun :=
    Units.isEmbedding_val₀.continuous_iff.mpr continuous_subtype_val

/-- The quasi-character `x ↦ |x|_{F,S}^s` on `J_{F,S}` for a complex exponent `s`. -/
def sLocalNormPow (s : ℂ) : SLocalQuasiChar F S_f :=
  (sLocalNorm (F := F) (S_f := S_f)).toMonoidHom.cpowCharacter
    (sLocalNorm (F := F) (S_f := S_f)).continuous s

/-- Evaluating `sLocalNormPow s` at `x` gives `(|x|_{F,S} : ℂ) ^ s`. -/
@[simp]
theorem coe_sLocalNormPow_apply (s : ℂ) (x : SLocalIdele F S_f) :
    ((sLocalNormPow s x : ℂˣ) : ℂ) = (((sLocalNorm x : ℝ≥0) : ℝ) : ℂ) ^ s :=
  MonoidHom.coe_cpowCharacter_apply _ _ s x

/-- The absolute value of `sLocalNormPow s x` is `|x|_{F,S} ^ s.re`. -/
theorem norm_sLocalNormPow_apply (s : ℂ) (x : SLocalIdele F S_f) :
    ‖((sLocalNormPow s x : ℂˣ) : ℂ)‖ = ((sLocalNorm x : ℝ≥0) : ℝ) ^ s.re :=
  MonoidHom.norm_coe_cpowCharacter_apply _ _ s x

/-- The zeroth power `sLocalNormPow 0` is the trivial quasi-character. -/
@[simp]
theorem sLocalNormPow_zero : sLocalNormPow (F := F) (S_f := S_f) 0 = 1 :=
  MonoidHom.cpowCharacter_zero _ _

/-- Norm-power quasi-characters multiply by adding exponents. -/
theorem sLocalNormPow_add (s t : ℂ) :
    sLocalNormPow (F := F) (S_f := S_f) (s + t) = sLocalNormPow s * sLocalNormPow t :=
  MonoidHom.cpowCharacter_add _ _ s t

namespace SLocalUnitaryChar

/-- View a unitary character `χ : J_{F,S} →ₜ* Circle` as a quasi-character `J_{F,S} →ₜ* ℂˣ`. -/
def toQuasiChar (χ : SLocalUnitaryChar F S_f) : SLocalQuasiChar F S_f :=
  circleToUnitsHom.comp χ

/-- Evaluating `χ.toQuasiChar` gives the underlying complex value of `χ`. -/
@[simp]
theorem coe_toQuasiChar_apply (χ : SLocalUnitaryChar F S_f) (x : SLocalIdele F S_f) :
    ((χ.toQuasiChar x : ℂˣ) : ℂ) = (χ x : ℂ) :=
  (rfl)

/-- Every value of `χ.toQuasiChar` has complex modulus `1`. -/
theorem norm_toQuasiChar_apply (χ : SLocalUnitaryChar F S_f) (x : SLocalIdele F S_f) :
    ‖((χ.toQuasiChar x : ℂˣ) : ℂ)‖ = 1 :=
  Circle.norm_coe (χ x)

/-- The trivial unitary character embeds as the trivial quasi-character. -/
@[simp]
theorem toQuasiChar_one : toQuasiChar (1 : SLocalUnitaryChar F S_f) = 1 :=
  ContinuousMonoidHom.ext fun _ ↦ Units.ext rfl

/-- Embedding unitary characters into quasi-characters preserves multiplication. -/
@[simp]
theorem toQuasiChar_mul (χ ψ : SLocalUnitaryChar F S_f) :
    (χ * ψ).toQuasiChar = χ.toQuasiChar * ψ.toQuasiChar :=
  ContinuousMonoidHom.ext fun _ ↦ Units.ext rfl

/-- Embedding unitary characters into quasi-characters preserves inversion. -/
@[simp]
theorem toQuasiChar_inv (χ : SLocalUnitaryChar F S_f) :
    χ⁻¹.toQuasiChar = χ.toQuasiChar⁻¹ :=
  eq_inv_of_mul_eq_one_left <| by rw [← toQuasiChar_mul, inv_mul_cancel, toQuasiChar_one]

/-- The twist `χ · |·|_{F,S}^s` of a unitary character `χ` by a complex exponent `s`. -/
def twist (χ : SLocalUnitaryChar F S_f) (s : ℂ) : SLocalQuasiChar F S_f :=
  χ.toQuasiChar * sLocalNormPow s

/-- Evaluating `χ.twist s` at `x` gives `χ(x) · |x|_{F,S}^s`. -/
@[simp]
theorem coe_twist_apply (χ : SLocalUnitaryChar F S_f) (s : ℂ) (x : SLocalIdele F S_f) :
    ((χ.twist s x : ℂˣ) : ℂ) = (χ x : ℂ) * (((sLocalNorm x : ℝ≥0) : ℝ) : ℂ) ^ s := by
  rw [twist, ContinuousMonoidHom.mul_apply, Units.val_mul, coe_toQuasiChar_apply,
    coe_sLocalNormPow_apply]

/-- The local restriction of a unitary character `χ` to the completion units `F_wˣ` at an
infinite place `w`. -/
def infiniteComponent (χ : SLocalUnitaryChar F S_f) (w : InfinitePlace F) :
    PontryaginDual w.Completionˣ :=
  PontryaginDual.map (ofInfinitePlace (S_f := S_f) w) χ

/-- Evaluation of the infinite component of `χ` at `w`. -/
@[simp]
theorem infiniteComponent_apply (χ : SLocalUnitaryChar F S_f) (w : InfinitePlace F)
    (u : w.Completionˣ) :
    χ.infiniteComponent w u = χ (ofInfinitePlace w u) :=
  (rfl)

/-- The trivial unitary character has trivial infinite components. -/
@[simp]
theorem infiniteComponent_one (w : InfinitePlace F) :
    (1 : SLocalUnitaryChar F S_f).infiniteComponent w = 1 :=
  (rfl)

/-- Infinite components of a product are the products of the infinite components. -/
@[simp]
theorem infiniteComponent_mul (χ ψ : SLocalUnitaryChar F S_f) (w : InfinitePlace F) :
    (χ * ψ).infiniteComponent w = χ.infiniteComponent w * ψ.infiniteComponent w :=
  (rfl)

/-- Infinite components of an inverse are the inverses of the infinite components. -/
@[simp]
theorem infiniteComponent_inv (χ : SLocalUnitaryChar F S_f) (w : InfinitePlace F) :
    χ⁻¹.infiniteComponent w = (χ.infiniteComponent w)⁻¹ :=
  (rfl)

/-- The local restriction of a unitary character `χ` to the completion units `F_vˣ` at a finite
place `v ∈ S_f`. -/
def finiteComponent (χ : SLocalUnitaryChar F S_f) (v : S_f) :
    PontryaginDual (v.1.adicCompletion F)ˣ :=
  PontryaginDual.map (ofFinitePlace v) χ

/-- Evaluation of the finite component of `χ` at `v ∈ S_f`. -/
@[simp]
theorem finiteComponent_apply (χ : SLocalUnitaryChar F S_f) (v : S_f)
    (u : (v.1.adicCompletion F)ˣ) :
    χ.finiteComponent v u = χ (ofFinitePlace v u) :=
  (rfl)

/-- The trivial unitary character has trivial finite components. -/
@[simp]
theorem finiteComponent_one (v : S_f) :
    (1 : SLocalUnitaryChar F S_f).finiteComponent v = 1 :=
  (rfl)

/-- Finite components of a product are the products of the finite components. -/
@[simp]
theorem finiteComponent_mul (χ ψ : SLocalUnitaryChar F S_f) (v : S_f) :
    (χ * ψ).finiteComponent v = χ.finiteComponent v * ψ.finiteComponent v :=
  (rfl)

/-- The finite component of the inverse character is the inverse of the finite component. -/
@[simp]
theorem finiteComponent_inv (χ : SLocalUnitaryChar F S_f) (v : S_f) :
    χ⁻¹.finiteComponent v = (χ.finiteComponent v)⁻¹ :=
  (rfl)

/-- The quasi-character component of `χ` at a real place `w`, transported along `ℝ ≃ F_w`. -/
def realComponent (χ : SLocalUnitaryChar F S_f) (w : {w : InfinitePlace F // w.IsReal}) :
    ℝˣ →ₜ* ℂˣ :=
  (circleToUnitsHom.comp (χ.infiniteComponent w.1)).comp
    (Units.mapContinuousMulEquiv (continuousMulEquivRealOfIsReal w.2)).symm

/-- Evaluation of the real component of `χ` at a real place `w`. -/
@[simp]
theorem realComponent_apply (χ : SLocalUnitaryChar F S_f)
    (w : {w : InfinitePlace F // w.IsReal}) (x : ℝˣ) :
    ((χ.realComponent w x : ℂˣ) : ℂ) =
      (χ.infiniteComponent w.1
        ((Units.mapContinuousMulEquiv (continuousMulEquivRealOfIsReal w.2)).symm x) : ℂ) :=
  (rfl)

/-- Every value of the real component of a unitary character has modulus `1`. -/
theorem norm_realComponent_apply (χ : SLocalUnitaryChar F S_f)
    (w : {w : InfinitePlace F // w.IsReal}) (x : ℝˣ) :
    ‖((χ.realComponent w x : ℂˣ) : ℂ)‖ = 1 :=
  Circle.norm_coe _

/-- The trivial unitary character has trivial real components. -/
@[simp]
theorem realComponent_one (w : {w : InfinitePlace F // w.IsReal}) :
    (1 : SLocalUnitaryChar F S_f).realComponent w = 1 :=
  ContinuousMonoidHom.ext fun _ ↦ Units.ext rfl

/-- Real components of a product are the products of the real components. -/
@[simp]
theorem realComponent_mul (χ ψ : SLocalUnitaryChar F S_f)
    (w : {w : InfinitePlace F // w.IsReal}) :
    (χ * ψ).realComponent w = χ.realComponent w * ψ.realComponent w :=
  ContinuousMonoidHom.ext fun _ ↦ Units.ext rfl

/-- Real components of an inverse are the inverses of the real components. -/
@[simp]
theorem realComponent_inv (χ : SLocalUnitaryChar F S_f)
    (w : {w : InfinitePlace F // w.IsReal}) :
    χ⁻¹.realComponent w = (χ.realComponent w)⁻¹ :=
  eq_inv_of_mul_eq_one_left <| by rw [← realComponent_mul, inv_mul_cancel, realComponent_one]

/-- The quasi-character component of `χ` at a complex place `w`, transported along `ℂ ≃ F_w`. -/
def complexComponent (χ : SLocalUnitaryChar F S_f) (w : {w : InfinitePlace F // w.IsComplex}) :
    ℂˣ →ₜ* ℂˣ :=
  (circleToUnitsHom.comp (χ.infiniteComponent w.1)).comp
    (Units.mapContinuousMulEquiv (continuousMulEquivComplexOfIsComplex w.2)).symm

/-- Evaluation of the complex component of `χ` at a complex place `w`. -/
@[simp]
theorem complexComponent_apply (χ : SLocalUnitaryChar F S_f)
    (w : {w : InfinitePlace F // w.IsComplex}) (z : ℂˣ) :
    ((χ.complexComponent w z : ℂˣ) : ℂ) =
      (χ.infiniteComponent w.1
        ((Units.mapContinuousMulEquiv (continuousMulEquivComplexOfIsComplex w.2)).symm z) : ℂ) :=
  (rfl)

/-- Every value of the complex component of a unitary character has modulus `1`. -/
theorem norm_complexComponent_apply (χ : SLocalUnitaryChar F S_f)
    (w : {w : InfinitePlace F // w.IsComplex}) (z : ℂˣ) :
    ‖((χ.complexComponent w z : ℂˣ) : ℂ)‖ = 1 :=
  Circle.norm_coe _

/-- The trivial unitary character has trivial complex components. -/
@[simp]
theorem complexComponent_one (w : {w : InfinitePlace F // w.IsComplex}) :
    (1 : SLocalUnitaryChar F S_f).complexComponent w = 1 :=
  ContinuousMonoidHom.ext fun _ ↦ Units.ext rfl

/-- Complex components of a product are the products of the complex components. -/
@[simp]
theorem complexComponent_mul (χ ψ : SLocalUnitaryChar F S_f)
    (w : {w : InfinitePlace F // w.IsComplex}) :
    (χ * ψ).complexComponent w = χ.complexComponent w * ψ.complexComponent w :=
  ContinuousMonoidHom.ext fun _ ↦ Units.ext rfl

/-- Complex components of an inverse are the inverses of the complex components. -/
@[simp]
theorem complexComponent_inv (χ : SLocalUnitaryChar F S_f)
    (w : {w : InfinitePlace F // w.IsComplex}) :
    χ⁻¹.complexComponent w = (χ.complexComponent w)⁻¹ :=
  eq_inv_of_mul_eq_one_left <| by
    rw [← complexComponent_mul, inv_mul_cancel, complexComponent_one]

/-- The sign parity `ε_w ∈ ZMod 2` of a unitary character `χ` at a real place `w`. -/
def realParity (χ : SLocalUnitaryChar F S_f) (w : {w : InfinitePlace F // w.IsReal}) : ZMod 2 :=
  (TauCeti.realUnitsCharacterEquiv.symm (χ.realComponent w)).toAdd.2

/-- The real imaginary-shift parameter `t_w ∈ ℝ` of a unitary character `χ` at a real place `w`,
so that `χ_w(x) = |x|^{i t_w} · sgn(x)^{ε_w}`. -/
def realImagShift (χ : SLocalUnitaryChar F S_f) (w : {w : InfinitePlace F // w.IsReal}) : ℝ :=
  (TauCeti.realUnitsCharacterEquiv.symm (χ.realComponent w)).toAdd.1.im

/-- At a real place `w`, the component of a unitary character `χ` is
`x ↦ |x|^{i · realImagShift χ w} · sgn(x)^{realParity χ w}`. -/
theorem realComponent_eq_realUnitsCharacter (χ : SLocalUnitaryChar F S_f)
    (w : {w : InfinitePlace F // w.IsReal}) :
    χ.realComponent w =
      TauCeti.realUnitsCharacter (χ.realImagShift w * Complex.I) (χ.realParity w) := by
  obtain ⟨s, ε, hs⟩ := TauCeti.exists_eq_realUnitsCharacter (χ.realComponent w)
  have hre : s.re = 0 := by
    have h2 := χ.norm_realComponent_apply w (Units.mk0 2 two_ne_zero)
    rw [hs, TauCeti.norm_coe_realUnitsCharacter_apply, Units.val_mk0, abs_two] at h2
    have hpow : (2 : ℝ) ^ s.re = (2 : ℝ) ^ (0 : ℝ) := by simpa using h2
    exact (Real.rpow_right_inj two_pos (by norm_num)).mp hpow
  have hs_eq : s = (s.im : ℂ) * Complex.I := by
    apply Complex.ext
    · simp [hre]
    · simp
  simp only [realImagShift, realParity, hs, TauCeti.realUnitsCharacterEquiv_symm_apply, toAdd_ofAdd]
  rw [← hs_eq]

/-- The angular frequency `k_w ∈ ℤ` of a unitary character `χ` at a complex place `w`. -/
def complexAngularFreq (χ : SLocalUnitaryChar F S_f) (w : {w : InfinitePlace F // w.IsComplex}) :
    ℤ :=
  (TauCeti.complexUnitsCharacterEquiv.symm (χ.complexComponent w)).toAdd.2

/-- The real imaginary-shift parameter `t_w ∈ ℝ` of a unitary character `χ` at a complex place `w`,
normalized so that `χ_w(z) = |z|^{2 i t_w} · (z / |z|)^{k_w} = |z|_w^{i t_w} · (z / |z|)^{k_w}`. -/
def complexImagShift (χ : SLocalUnitaryChar F S_f) (w : {w : InfinitePlace F // w.IsComplex}) :
    ℝ :=
  (TauCeti.complexUnitsCharacterEquiv.symm (χ.complexComponent w)).toAdd.1.im / 2

/-- At a complex place `w`, the component of a unitary character `χ` is
`z ↦ |z|^{2 i · complexImagShift χ w} · (z / |z|)^{complexAngularFreq χ w}`. -/
theorem complexComponent_eq_complexUnitsCharacter (χ : SLocalUnitaryChar F S_f)
    (w : {w : InfinitePlace F // w.IsComplex}) :
    χ.complexComponent w =
      TauCeti.complexUnitsCharacter (2 * χ.complexImagShift w * Complex.I)
        (χ.complexAngularFreq w) := by
  obtain ⟨s, k, hs⟩ := TauCeti.exists_eq_complexUnitsCharacter (χ.complexComponent w)
  have hre : s.re = 0 := by
    have h2 := χ.norm_complexComponent_apply w (Units.mk0 2 two_ne_zero)
    rw [hs, TauCeti.norm_coe_complexUnitsCharacter_apply, Units.val_mk0, Complex.norm_two] at h2
    have hpow : (2 : ℝ) ^ s.re = (2 : ℝ) ^ (0 : ℝ) := by simpa using h2
    exact (Real.rpow_right_inj two_pos (by norm_num)).mp hpow
  have hs_eq : s = (2 : ℂ) * ((s.im / 2 : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext
    · simp [hre]
    · simp only [Complex.mul_im, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero,
        mul_one, add_zero]
      ring
  simp only [complexImagShift, complexAngularFreq, hs,
    TauCeti.complexUnitsCharacterEquiv_symm_apply, toAdd_ofAdd]
  rw [← hs_eq]

private lemma realComponent_inv_eq_realUnitsCharacter (χ : SLocalUnitaryChar F S_f)
    (w : {w : InfinitePlace F // w.IsReal}) :
    χ⁻¹.realComponent w =
      TauCeti.realUnitsCharacter (-(χ.realImagShift w * Complex.I)) (-χ.realParity w) := by
  rw [realComponent_inv]
  symm
  apply eq_inv_of_mul_eq_one_right
  rw [χ.realComponent_eq_realUnitsCharacter w, ← TauCeti.realUnitsCharacter_add, add_neg_cancel,
    add_neg_cancel]
  simp

private lemma complexComponent_inv_eq_complexUnitsCharacter (χ : SLocalUnitaryChar F S_f)
    (w : {w : InfinitePlace F // w.IsComplex}) :
    χ⁻¹.complexComponent w =
      TauCeti.complexUnitsCharacter (-(2 * χ.complexImagShift w * Complex.I))
        (-χ.complexAngularFreq w) := by
  rw [complexComponent_inv]
  symm
  apply eq_inv_of_mul_eq_one_right
  rw [χ.complexComponent_eq_complexUnitsCharacter w, ← TauCeti.complexUnitsCharacter_add,
    add_neg_cancel, add_neg_cancel]
  simp

/-- Taking the inverse of a unitary character preserves its real parity (since `-ε = ε` in
`ZMod 2`). -/
@[simp]
theorem realParity_inv (χ : SLocalUnitaryChar F S_f) (w : {w : InfinitePlace F // w.IsReal}) :
    χ⁻¹.realParity w = χ.realParity w := by
  have h := (χ⁻¹.realComponent_eq_realUnitsCharacter w).symm.trans
    (χ.realComponent_inv_eq_realUnitsCharacter w)
  rw [TauCeti.realUnitsCharacter_inj] at h
  rw [h.2]
  exact CharTwo.neg_eq _

/-- Taking the inverse of a unitary character negates its real imaginary shift. -/
@[simp]
theorem realImagShift_inv (χ : SLocalUnitaryChar F S_f) (w : {w : InfinitePlace F // w.IsReal}) :
    χ⁻¹.realImagShift w = -χ.realImagShift w := by
  have h := (χ⁻¹.realComponent_eq_realUnitsCharacter w).symm.trans
    (χ.realComponent_inv_eq_realUnitsCharacter w)
  rw [TauCeti.realUnitsCharacter_inj] at h
  have him := congrArg Complex.im h.1
  simpa using him

/-- Taking the inverse of a unitary character negates its complex angular frequency. -/
@[simp]
theorem complexAngularFreq_inv (χ : SLocalUnitaryChar F S_f)
    (w : {w : InfinitePlace F // w.IsComplex}) :
    χ⁻¹.complexAngularFreq w = -χ.complexAngularFreq w := by
  have h := (χ⁻¹.complexComponent_eq_complexUnitsCharacter w).symm.trans
    (χ.complexComponent_inv_eq_complexUnitsCharacter w)
  rw [TauCeti.complexUnitsCharacter_inj] at h
  exact h.2

/-- Taking the inverse of a unitary character negates its complex imaginary shift. -/
@[simp]
theorem complexImagShift_inv (χ : SLocalUnitaryChar F S_f)
    (w : {w : InfinitePlace F // w.IsComplex}) :
    χ⁻¹.complexImagShift w = -χ.complexImagShift w := by
  have h := (χ⁻¹.complexComponent_eq_complexUnitsCharacter w).symm.trans
    (χ.complexComponent_inv_eq_complexUnitsCharacter w)
  rw [TauCeti.complexUnitsCharacter_inj] at h
  have him := congrArg Complex.im h.1
  simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.neg_im, mul_one, mul_zero, add_zero, zero_add, sub_zero, Complex.re_ofNat,
    Complex.im_ofNat] at him
  linarith

end SLocalUnitaryChar

end SLocalChars

/-! ### Part 3: Extending unitary characters from open subgroups and `C_{F,S} ⊂ C_F` -/

section OpenSubgroupExtension

/-- The additive circle `AddCircle (1 : ℝ)` is isomorphic as an additive group to
`Additive Circle` via `AddCircle.homeomorphCircle one_ne_zero`. -/
private def addCircleOneEquivAdditiveCircle :
    AddCircle (1 : ℝ) ≃+ Additive Circle where
  toEquiv := (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).toEquiv.trans Additive.ofMul
  map_add' x y := by
    change Additive.ofMul (AddCircle.homeomorphCircle one_ne_zero (x + y)) =
      Additive.ofMul (AddCircle.homeomorphCircle one_ne_zero x) +
        Additive.ofMul (AddCircle.homeomorphCircle one_ne_zero y)
    simp only [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_add]
    rfl

/-- **Extension of unitary characters from open subgroups**: if `H` is an open subgroup of a
commutative topological group `G`, then every continuous unitary character `χ : PontryaginDual H`
extends to a continuous unitary character `χ' : PontryaginDual G`. -/
theorem exists_continuous_extension_of_isOpen
    {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    (H : Subgroup G) (hH : IsOpen (H : Set G)) (χ : PontryaginDual H) :
    ∃ χ' : PontryaginDual G, ∀ h : H, χ' h = χ h := by
  -- Use Baer's criterion for the divisible abelian group `AddCircle (1 : ℝ) ≃+ Additive Circle`.
  let e := addCircleOneEquivAdditiveCircle
  have hbaer : Module.Baer ℤ (AddCircle (1 : ℝ)) :=
    have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
    Module.Baer.of_divisible (AddCircle (1 : ℝ))
  let i : Additive H →+ Additive G := H.subtype.toAdditive
  have hi : Function.Injective i := Subtype.val_injective
  let g : Additive H →+ AddCircle (1 : ℝ) :=
    e.symm.toAddMonoidHom.comp χ.toMonoidHom.toAdditive
  obtain ⟨h, hh⟩ := hbaer.extension_property_addMonoidHom i hi g
  let φ : G →* Circle := (e.toAddMonoidHom.comp h).toMultiplicative
  have hφ_agree : ∀ x : H, φ x = χ x := by
    intro x
    have hx := DFunLike.congr_fun hh (Additive.ofMul x)
    have hx' : h (Additive.ofMul (x : G)) = e.symm (Additive.ofMul (χ x)) := hx
    change Additive.toMul (e (h (Additive.ofMul (x : G)))) = χ x
    rw [hx', e.apply_symm_apply]
    rfl
  -- Continuity of `φ` follows from continuity at `1`, since `H` is an open neighborhood of `1`.
  have hcont_one : ContinuousAt φ 1 := by
    rw [ContinuousAt, Filter.tendsto_iff_forall_eventually_mem]
    intro U hU
    have hU' : (χ : H → Circle) ⁻¹' U ∈ 𝓝 (1 : H) := by
      refine χ.continuous.continuousAt.preimage_mem_nhds ?_
      simpa [hφ_agree 1] using hU
    rw [nhds_induced] at hU'
    obtain ⟨V, hV, hVU⟩ := hU'
    filter_upwards [Filter.inter_mem hV (hH.mem_nhds H.one_mem)] with x ⟨hxV, hxH⟩
    have hmem : (⟨x, hxH⟩ : H) ∈ (χ : H → Circle) ⁻¹' U := hVU hxV
    simpa [Set.mem_preimage, hφ_agree ⟨x, hxH⟩] using hmem
  exact ⟨⟨φ, continuous_of_continuousAt_one φ hcont_one⟩, hφ_agree⟩

end OpenSubgroupExtension

section SIdeleClassExtension

variable (F : Type*) [Field F] [NumberField F] (S_f : Finset (HeightOneSpectrum (𝓞 F)))

/-- The subgroup `C_{F,S}` of the idele class group `C_F`, defined as the image of the `S`-ideles
`I_{F,S}` under the quotient map `I_F → C_F`. -/
def sIdeleClassSubgroup : Subgroup (IdeleClassGroup (𝓞 F) F) :=
  (sIdeles F (S_f : Set (HeightOneSpectrum (𝓞 F)))).map
    (QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 F) F))

variable {F S_f}

/-- An idele class lies in `sIdeleClassSubgroup F S_f` iff it is represented by an `S`-idele. -/
theorem mem_sIdeleClassSubgroup_iff {c : IdeleClassGroup (𝓞 F) F} :
    c ∈ sIdeleClassSubgroup F S_f ↔
      ∃ x ∈ sIdeles F (S_f : Set (HeightOneSpectrum (𝓞 F))),
        (x : IdeleClassGroup (𝓞 F) F) = c :=
  Subgroup.mem_map

omit [NumberField F] in
/-- For `K = F`, `primesAbove (𝓞 F) (𝓞 F) S` is just `S`. -/
private lemma primesAbove_self (S : Set (HeightOneSpectrum (𝓞 F))) :
    primesAbove (𝓞 F) (𝓞 F) S = S := by
  ext v
  have hv : v.under (𝓞 F) = v := by
    apply HeightOneSpectrum.ext
    rw [HeightOneSpectrum.under_asIdeal]
    exact Ideal.comap_id _
  simp [mem_primesAbove_iff, hv]

/-- Every idele in the trivial congruence subgroup is an `S`-idele. -/
private lemma ideleCongruenceSubgroup_one_le_sIdeles :
    ideleCongruenceSubgroup (Modulus.one F) ≤
      sIdeles F (S_f : Set (HeightOneSpectrum (𝓞 F))) := by
  intro x hx
  rw [mem_sIdeles_iff]
  intro v _
  exact ideleCongruenceSubgroup.valued_ideleFiniteCoord_eq_one hx v

/-- The `S`-ideles `I_{F,S}` form an open subgroup of the idele group `I_F`. -/
theorem isOpen_sIdeles :
    IsOpen (sIdeles F (S_f : Set (HeightOneSpectrum (𝓞 F))) : Set (IdeleGroup (𝓞 F) F)) :=
  Subgroup.isOpen_mono ideleCongruenceSubgroup_one_le_sIdeles
    (isOpen_ideleCongruenceSubgroup (Modulus.one F))

/-- The subgroup `C_{F,S}` is open in the idele class group `C_F`. -/
theorem isOpen_sIdeleClassSubgroup :
    IsOpen (sIdeleClassSubgroup F S_f : Set (IdeleClassGroup (𝓞 F) F)) := by
  rw [sIdeleClassSubgroup, Subgroup.coe_map, QuotientGroup.coe_mk']
  exact QuotientGroup.isOpenMap_coe _ isOpen_sIdeles

/-- The subgroup `C_{F,S}` is closed in the idele class group `C_F`. -/
theorem isClosed_sIdeleClassSubgroup :
    IsClosed (sIdeleClassSubgroup F S_f : Set (IdeleClassGroup (𝓞 F) F)) :=
  (sIdeleClassSubgroup F S_f).isClosed_of_isOpen isOpen_sIdeleClassSubgroup

/-- The continuous projection `I_{F,S} →ₜ* J_{F,S}` forgetting the finite coordinates outside
`S_f`. -/
def sIdelesToSLocalIdele :
    sIdeles F (S_f : Set (HeightOneSpectrum (𝓞 F))) →ₜ* SLocalIdele F S_f where
  toMonoidHom :=
    (Units.map (MonoidHom.fst (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F))).comp
      (sIdeles F (S_f : Set (HeightOneSpectrum (𝓞 F)))).subtype
    |>.prod
      (MonoidHom.pi fun v : S_f ↦
        v.1.ideleFiniteCoord.comp (sIdeles F (S_f : Set (HeightOneSpectrum (𝓞 F)))).subtype)
  continuous_toFun := by
    refine Continuous.prodMk ?_ (continuous_pi fun v ↦ ?_)
    · exact (Continuous.units_map _ continuous_fst).comp continuous_subtype_val
    · have hfin : Continuous (v.1.ideleFiniteCoord (K := F) (R := 𝓞 F)) := by
        have heq : (v.1.ideleFiniteCoord (K := F) (R := 𝓞 F) : IdeleGroup (𝓞 F) F → _) =
            fun x ↦ (IdeleGroup.localUnitsEquiv (𝓞 F) F x).2 v.1 := funext fun x ↦
          (IdeleGroup.localUnitsEquiv_apply_snd x v.1).symm
        rw [heq]
        exact (RestrictedProduct.continuous_eval v.1).comp
          (continuous_snd.comp (IdeleGroup.localUnitsEquiv (𝓞 F) F).continuous)
      exact hfin.comp continuous_subtype_val

/-- The infinite component of `sIdelesToSLocalIdele x` is the infinite component of `x`. -/
@[simp]
theorem sIdelesToSLocalIdele_apply_fst (x : sIdeles F (S_f : Set (HeightOneSpectrum (𝓞 F)))) :
    ((sIdelesToSLocalIdele x).1 : InfiniteAdeleRing F) =
      ((x : IdeleGroup (𝓞 F) F) : AdeleRing (𝓞 F) F).1 :=
  (rfl)

/-- The finite component at `v ∈ S_f` of `sIdelesToSLocalIdele x` is the `v`-coordinate of `x`. -/
@[simp]
theorem sIdelesToSLocalIdele_apply_snd (x : sIdeles F (S_f : Set (HeightOneSpectrum (𝓞 F))))
    (v : S_f) :
    (sIdelesToSLocalIdele x).2 v = v.1.ideleFiniteCoord (x : IdeleGroup (𝓞 F) F) :=
  (rfl)

/-- An idele concentrated at an infinite place `w` lies in `sIdeles F S_f`. -/
private lemma ofCompletion_mem_sIdeles (w : InfinitePlace F) (u : w.Completionˣ) :
    IdeleGroup.ofCompletion (𝓞 F) F w u ∈ sIdeles F (S_f : Set (HeightOneSpectrum (𝓞 F))) := by
  rw [mem_sIdeles_iff]
  intro v _
  simp

/-- An idele concentrated at a finite place `v ∈ S_f` lies in `sIdeles F S_f`. -/
private lemma ofAdicCompletion_mem_sIdeles (v : S_f) (u : (v.1.adicCompletion F)ˣ) :
    IdeleGroup.ofAdicCompletion (𝓞 F) F v.1 u ∈
      sIdeles F (S_f : Set (HeightOneSpectrum (𝓞 F))) := by
  rw [mem_sIdeles_iff]
  intro v' hv'
  have hne : v' ≠ v.1 := by
    intro h
    have hv : v'.under (𝓞 F) = v' :=
      HeightOneSpectrum.ext ((HeightOneSpectrum.under_asIdeal (𝓞 F) v').trans (Ideal.comap_id _))
    have hmem : v'.under (𝓞 F) ∈ (S_f : Set (HeightOneSpectrum (𝓞 F))) := by
      rw [hv, h]
      exact v.2
    exact hv' hmem
  simp [HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_of_ne v' hne]

/-- An idele concentrated at a finite place `v ∉ S_f` with unit valuation lies in
`sIdeles F S_f`. -/
private lemma ofAdicCompletion_unit_mem_sIdeles {v : HeightOneSpectrum (𝓞 F)}
    {u : (v.adicCompletion F)ˣ} (hu : Valued.v (u : v.adicCompletion F) = 1) :
    IdeleGroup.ofAdicCompletion (𝓞 F) F v u ∈
      sIdeles F (S_f : Set (HeightOneSpectrum (𝓞 F))) := by
  rw [mem_sIdeles_iff]
  intro v' _
  rcases eq_or_ne v' v with rfl | hne
  · simpa using hu
  · simp [HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_of_ne v' hne]

/-- The projection `sIdelesToSLocalIdele : I_{F,S} →ₜ* J_{F,S}` is surjective. -/
theorem sIdelesToSLocalIdele_surjective :
    Function.Surjective (sIdelesToSLocalIdele (F := F) (S_f := S_f)) := by
  classical
  rintro ⟨x_inf, x_f⟩
  let z : IdeleGroup (𝓞 F) F :=
    IdeleGroup.ofInfiniteIdele (𝓞 F) F x_inf *
      ∏ v : S_f, IdeleGroup.ofAdicCompletion (𝓞 F) F v.1 (x_f v)
  have hz : z ∈ sIdeles F (S_f : Set (HeightOneSpectrum (𝓞 F))) :=
    Subgroup.mul_mem _ (ofInfiniteIdele_mem_sIdeles _ x_inf)
      (Subgroup.prod_mem _ fun v _ ↦ ofAdicCompletion_mem_sIdeles v (x_f v))
  refine ⟨⟨z, hz⟩, Prod.ext ?_ (funext fun v ↦ ?_)⟩
  · apply Units.ext
    rw [sIdelesToSLocalIdele_apply_fst]
    funext w
    have hcoord : w.ideleInfiniteCoord z =
        w.ideleInfiniteCoord (IdeleGroup.ofInfiniteIdele (𝓞 F) F x_inf) := by
      simp [z]
    have h1 := congrArg Units.val hcoord
    simpa [InfinitePlace.coe_ideleInfiniteCoord, IdeleGroup.coe_ofInfiniteIdele] using h1
  · rw [sIdelesToSLocalIdele_apply_snd]
    simp only [z, map_mul, map_prod]
    have hinf : v.1.ideleFiniteCoord (IdeleGroup.ofInfiniteIdele (𝓞 F) F x_inf) = 1 := by
      apply Units.ext
      simp [HeightOneSpectrum.coe_ideleFiniteCoord, IdeleGroup.coe_ofInfiniteIdele]
    rw [hinf, one_mul, Finset.prod_eq_single v
      (fun v' _ hv' ↦ HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_of_ne v.1
        (fun h ↦ hv' (Subtype.ext h.symm)) (x_f v'))
      (fun h ↦ (h (Finset.mem_univ v)).elim),
      HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_self]

/-- The projection `sIdelesToSLocalIdele` sends the idele concentrated at `w` to
`ofInfinitePlace w u`. -/
private lemma sIdelesToSLocalIdele_ofCompletion (w : InfinitePlace F) (u : w.Completionˣ) :
    sIdelesToSLocalIdele (S_f := S_f)
      ⟨IdeleGroup.ofCompletion (𝓞 F) F w u, ofCompletion_mem_sIdeles w u⟩ =
      ofInfinitePlace w u := by
  refine Prod.ext (Units.ext ?_) (funext fun v ↦ ?_)
  · rfl
  · simp [sIdelesToSLocalIdele_apply_snd]

/-- The projection `sIdelesToSLocalIdele` sends the idele concentrated at `v ∈ S_f` to
`ofFinitePlace v u`. -/
private lemma sIdelesToSLocalIdele_ofAdicCompletion (v : S_f) (u : (v.1.adicCompletion F)ˣ) :
    sIdelesToSLocalIdele (S_f := S_f)
      ⟨IdeleGroup.ofAdicCompletion (𝓞 F) F v.1 u, ofAdicCompletion_mem_sIdeles v u⟩ =
      ofFinitePlace v u := by
  refine Prod.ext (Units.ext ?_) (funext fun v' ↦ ?_)
  · rfl
  · rw [sIdelesToSLocalIdele_apply_snd]
    rcases eq_or_ne v' v with rfl | hne
    · simp
    · have hne' : v'.1 ≠ v.1 := fun h ↦ hne (Subtype.ext h)
      simp [HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_of_ne v'.1 hne',
        ofFinitePlace_apply_snd_of_ne hne]

/-- The projection `sIdelesToSLocalIdele` sends any integral unit concentrated at `v ∉ S_f` to
`1`. -/
private lemma sIdelesToSLocalIdele_ofAdicCompletion_of_notMem {v : HeightOneSpectrum (𝓞 F)}
    (hv : v ∉ S_f) {u : (v.adicCompletion F)ˣ} (hu : Valued.v (u : v.adicCompletion F) = 1) :
    sIdelesToSLocalIdele (S_f := S_f)
      ⟨IdeleGroup.ofAdicCompletion (𝓞 F) F v u, ofAdicCompletion_unit_mem_sIdeles hu⟩ = 1 := by
  refine Prod.ext (Units.ext ?_) (funext fun v' ↦ ?_)
  · rfl
  · rw [sIdelesToSLocalIdele_apply_snd]
    have hne : v'.1 ≠ v := fun h ↦ hv (h ▸ v'.2)
    simp [HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_of_ne v'.1 hne]

/-- If the primes in `S'_f` generate `ClassGroup (𝓞 F)`, then `sIdeleClassSubgroup F S'_f = ⊤`. -/
theorem sIdeleClassSubgroup_eq_top_of_closure_eq_top
    {S'_f : Finset (HeightOneSpectrum (𝓞 F))}
    (hgen : Subgroup.closure
      (HeightOneSpectrum.classGroupMk '' (S'_f : Set (HeightOneSpectrum (𝓞 F)))) = ⊤) :
    sIdeleClassSubgroup F S'_f = ⊤ := by
  rw [eq_top_iff]
  intro c _
  have hgen' : Subgroup.closure (HeightOneSpectrum.classGroupMk ''
      primesAbove (𝓞 F) (𝓞 F) (S'_f : Set (HeightOneSpectrum (𝓞 F)))) = ⊤ := by
    rwa [primesAbove_self]
  obtain ⟨x, hx, rfl⟩ := exists_mem_sIdeles_mk_eq hgen' c
  exact mem_sIdeleClassSubgroup_iff.mpr ⟨x, hx, rfl⟩

/-- **Extension from `C_{F,S}` to `C_F`**: every continuous unitary character
`χ_S : PontryaginDual (sIdeleClassSubgroup F S_f)` extends to a global unitary Hecke character
`χ' : HeckeCharacter F` unramified outside a finite set `S'_f ⊇ S_f` of finite places generating
the class group (so `sIdeleClassSubgroup F S'_f = ⊤`). -/
theorem exists_heckeCharacter_extension_of_sIdeleClass
    (χ_S : PontryaginDual (sIdeleClassSubgroup F S_f)) :
    ∃ (χ' : HeckeCharacter F) (S'_f : Finset (HeightOneSpectrum (𝓞 F))),
      S_f ⊆ S'_f ∧
      (∀ c : IdeleClassGroup (𝓞 F) F, ‖(χ' c : ℂ)‖ = 1) ∧
      (∀ c : sIdeleClassSubgroup F S_f, (χ' c : ℂ) = (χ_S c : ℂ)) ∧
      (∀ v : HeightOneSpectrum (𝓞 F), v ∉ S'_f → χ'.conductorExponent v = 0) ∧
      Subgroup.closure
        (HeightOneSpectrum.classGroupMk '' (S'_f : Set (HeightOneSpectrum (𝓞 F)))) = ⊤ ∧
      sIdeleClassSubgroup F S'_f = ⊤ := by
  classical
  have hopen : IsOpen (sIdeleClassSubgroup F S_f : Set (IdeleClassGroup (𝓞 F) F)) :=
    isOpen_sIdeleClassSubgroup
  obtain ⟨ψ, hψ⟩ := exists_continuous_extension_of_isOpen (G := IdeleClassGroup (𝓞 F) F)
    (sIdeleClassSubgroup F S_f) hopen χ_S
  let χ' : HeckeCharacter F := circleToUnitsHom.comp ψ
  have hunitary : ∀ c : IdeleClassGroup (𝓞 F) F, ‖(χ' c : ℂ)‖ = 1 :=
    fun c ↦ Circle.norm_coe (ψ c)
  have hagree : ∀ c : sIdeleClassSubgroup F S_f, (χ' c : ℂ) = (χ_S c : ℂ) := by
    intro c
    change (ψ c : ℂ) = (χ_S c : ℂ)
    rw [hψ c]
  -- Choose a finite superset of `S_f` containing all ramified places of `χ'` and generating the
  -- finite class group `ClassGroup (𝓞 F)`.
  have hram : {v : HeightOneSpectrum (𝓞 F) | χ'.conductorExponent v ≠ 0}.Finite :=
    Filter.eventually_cofinite.mp χ'.eventually_conductorExponent_eq_zero
  obtain ⟨S'_f, hsub, hgen, -⟩ :=
    ClassGroup.exists_finset_superset_closure_classGroupMk_image_eq_top
      (R := 𝓞 F) (S_f ∪ hram.toFinset) (one_ne_zero : (1 : 𝓞 F) ≠ 0)
  refine ⟨χ', S'_f, Finset.subset_union_left.trans hsub, hunitary, hagree, ?_, hgen,
    sIdeleClassSubgroup_eq_top_of_closure_eq_top hgen⟩
  intro v hv
  by_contra hne
  exact hv (hsub (Finset.mem_union_right _ (hram.mem_toFinset.mpr hne)))

/-- **Extension from `S`-unit-trivial unitary characters of `J_{F,S}`**: every unitary character
`χ : SLocalUnitaryChar F S_f` that is trivial on global `S`-units descends to `C_{F,S}` and
extends to a global unitary Hecke character `χ' : HeckeCharacter F` agreeing with `χ` at every
infinite place `w` and every `v ∈ S_f`, unramified at every `v ∉ S_f`, with a finite superset
`S'_f ⊇ S_f` generating `ClassGroup (𝓞 F)` (so `sIdeleClassSubgroup F S'_f = ⊤`). -/
theorem exists_heckeCharacter_extension_of_sLocalUnitaryChar
    (χ : SLocalUnitaryChar F S_f)
    (hunits : ∀ a : Fˣ,
      ∀ ha : IdeleGroup.unitEmbedding (𝓞 F) F a ∈
        sIdeles F (S_f : Set (HeightOneSpectrum (𝓞 F))),
      χ (sIdelesToSLocalIdele ⟨IdeleGroup.unitEmbedding (𝓞 F) F a, ha⟩) = 1) :
    ∃ (χ' : HeckeCharacter F) (S'_f : Finset (HeightOneSpectrum (𝓞 F))),
      S_f ⊆ S'_f ∧
      (∀ c : IdeleClassGroup (𝓞 F) F, ‖(χ' c : ℂ)‖ = 1) ∧
      (∀ (w : InfinitePlace F) (u : w.Completionˣ),
        (χ'.infiniteComponent w u : ℂ) = (χ.infiniteComponent w u : ℂ)) ∧
      (∀ (v : S_f) (u : (v.1.adicCompletion F)ˣ),
        (χ'.finiteComponent v.1 u : ℂ) = (χ.finiteComponent v u : ℂ)) ∧
      (∀ v : HeightOneSpectrum (𝓞 F), v ∉ S_f → χ'.conductorExponent v = 0) ∧
      Subgroup.closure
        (HeightOneSpectrum.classGroupMk '' (S'_f : Set (HeightOneSpectrum (𝓞 F)))) = ⊤ ∧
      sIdeleClassSubgroup F S'_f = ⊤ := by
  classical
  -- Pull `χ` back to `I_{F,S}` via `sIdelesToSLocalIdele`.
  let χ_I : PontryaginDual (sIdeles F (S_f : Set (HeightOneSpectrum (𝓞 F)))) :=
    PontryaginDual.map sIdelesToSLocalIdele χ
  -- The canonical continuous surjection `I_{F,S} → C_{F,S}` is an open quotient map because
  -- `I_{F,S}` is open in `I_F` and `I_F → C_F` is an open map.
  let q : sIdeles F (S_f : Set (HeightOneSpectrum (𝓞 F))) →* sIdeleClassSubgroup F S_f :=
    ((QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 F) F)).comp
      (sIdeles F (S_f : Set (HeightOneSpectrum (𝓞 F)))).subtype).codRestrict
      (sIdeleClassSubgroup F S_f)
      (fun x ↦ mem_sIdeleClassSubgroup_iff.mpr ⟨x.1, x.2, rfl⟩)
  have hq_cont : Continuous q :=
    (QuotientGroup.continuous_mk.comp continuous_subtype_val).subtype_mk _
  have hq_surj : Function.Surjective q := by
    rintro ⟨c, hc⟩
    obtain ⟨x, hx, rfl⟩ := mem_sIdeleClassSubgroup_iff.mp hc
    exact ⟨⟨x, hx⟩, rfl⟩
  have hq_open : IsOpenMap q := by
    intro U hU
    rw [isOpen_induced_iff] at hU ⊢
    obtain ⟨V, hV, rfl⟩ := hU
    refine ⟨QuotientGroup.mk ''
        (V ∩ (sIdeles F (S_f : Set (HeightOneSpectrum (𝓞 F))) : Set (IdeleGroup (𝓞 F) F))),
      QuotientGroup.isOpenMap_coe _ (hV.inter (isOpen_sIdeles (F := F) (S_f := S_f))), ?_⟩
    ext ⟨c, hc⟩
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_inter_iff, SetLike.mem_coe,
      Subtype.exists]
    constructor
    · rintro ⟨x, ⟨hxV, hxS⟩, hxc⟩
      exact ⟨x, hxS, hxV, Subtype.ext hxc⟩
    · rintro ⟨x, hxS, hxV, hxc⟩
      exact ⟨x, ⟨hxV, hxS⟩, congrArg Subtype.val hxc⟩
  -- `χ_I` kills `ker q = I_{F,S} ∩ Fˣ`, by `hunits`.
  have hker :
      q.ker ≤ (χ_I : sIdeles F (S_f : Set (HeightOneSpectrum (𝓞 F))) →* Circle).ker := by
    intro x hx
    rw [MonoidHom.mem_ker] at hx ⊢
    have hmk : (x.1 : IdeleClassGroup (𝓞 F) F) = 1 := congrArg Subtype.val hx
    have hprinc : x.1 ∈ IdeleGroup.principalSubgroup (𝓞 F) F :=
      (QuotientGroup.eq_one_iff x.1).mp hmk
    obtain ⟨a, ha⟩ := hprinc
    have hmem : IdeleGroup.unitEmbedding (𝓞 F) F a ∈
        sIdeles F (S_f : Set (HeightOneSpectrum (𝓞 F))) := ha.symm ▸ x.2
    have hxa : x = ⟨IdeleGroup.unitEmbedding (𝓞 F) F a, hmem⟩ := Subtype.ext ha.symm
    rw [hxa]
    exact hunits a hmem
  -- Descend `χ_I` along the open surjection `q` to `PontryaginDual (sIdeleClassSubgroup F S_f)`.
  let χ_S_hom : sIdeleClassSubgroup F S_f →* Circle :=
    q.liftOfSurjective hq_surj ⟨(χ_I : _ →* Circle), hker⟩
  have hχ_S_eq : ∀ x : sIdeles F (S_f : Set (HeightOneSpectrum (𝓞 F))),
      χ_S_hom (q x) = χ_I x :=
    fun x ↦ MonoidHom.liftOfRightInverse_comp_apply q _ _ _ x
  have hχ_S_cont : Continuous χ_S_hom := by
    have hquot : IsQuotientMap q := hq_open.isQuotientMap hq_cont hq_surj
    rw [hquot.continuous_iff]
    exact χ_I.continuous.congr fun x ↦ (hχ_S_eq x).symm
  let χ_S : PontryaginDual (sIdeleClassSubgroup F S_f) := ⟨χ_S_hom, hχ_S_cont⟩
  -- Extend `χ_S` to a global unitary Hecke character `χ'` on `C_F`.
  obtain ⟨χ', S'_f, hsub, hunitary, hagree, -, hgen, htop⟩ :=
    exists_heckeCharacter_extension_of_sIdeleClass χ_S
  refine ⟨χ', S'_f, hsub, hunitary, ?_, ?_, ?_, hgen, htop⟩
  · intro w u
    let x : sIdeles F (S_f : Set (HeightOneSpectrum (𝓞 F))) :=
      ⟨IdeleGroup.ofCompletion (𝓞 F) F w u, ofCompletion_mem_sIdeles w u⟩
    have hq_val : (q x : IdeleClassGroup (𝓞 F) F) = IdeleClassGroup.ofCompletion (𝓞 F) F w u :=
      rfl
    rw [HeckeCharacter.infiniteComponent_apply, ← hq_val, hagree (q x)]
    change (χ_S_hom (q x) : ℂ) = (χ (ofInfinitePlace w u) : ℂ)
    rw [hχ_S_eq x]
    change (χ (sIdelesToSLocalIdele x) : ℂ) = (χ (ofInfinitePlace w u) : ℂ)
    rw [sIdelesToSLocalIdele_ofCompletion]
  · intro v u
    let x : sIdeles F (S_f : Set (HeightOneSpectrum (𝓞 F))) :=
      ⟨IdeleGroup.ofAdicCompletion (𝓞 F) F v.1 u, ofAdicCompletion_mem_sIdeles v u⟩
    have hq_val : (q x : IdeleClassGroup (𝓞 F) F) =
        IdeleClassGroup.ofAdicCompletion (𝓞 F) F v.1 u :=
      rfl
    rw [HeckeCharacter.finiteComponent_apply, ← hq_val, hagree (q x)]
    change (χ_S_hom (q x) : ℂ) = (χ (ofFinitePlace v u) : ℂ)
    rw [hχ_S_eq x]
    change (χ (sIdelesToSLocalIdele x) : ℂ) = (χ (ofFinitePlace v u) : ℂ)
    rw [sIdelesToSLocalIdele_ofAdicCompletion]
  · intro v hv
    rw [HeckeCharacter.conductorExponent_eq_zero_iff]
    intro u hu
    have hval : Valued.v (u : v.adicCompletion F) = 1 :=
      (HeightOneSpectrum.mem_unitFiltration_zero_adicCompletion_iff v).mp hu
    let x : sIdeles F (S_f : Set (HeightOneSpectrum (𝓞 F))) :=
      ⟨IdeleGroup.ofAdicCompletion (𝓞 F) F v u, ofAdicCompletion_unit_mem_sIdeles hval⟩
    have hq_val : (q x : IdeleClassGroup (𝓞 F) F) =
        IdeleClassGroup.ofAdicCompletion (𝓞 F) F v u :=
      rfl
    apply Units.ext
    rw [HeckeCharacter.finiteComponent_apply, ← hq_val, hagree (q x)]
    change (χ_S_hom (q x) : ℂ) = 1
    rw [hχ_S_eq x]
    change (χ (sIdelesToSLocalIdele x) : ℂ) = 1
    rw [sIdelesToSLocalIdele_ofAdicCompletion_of_notMem hv hval, map_one, Circle.coe_one]

/-! ### Non-vacuity witness for `F = ℚ`, `S_f = ∅` -/

/-- Non-vacuity witness on `F = ℚ` with `S_f = ∅`: for any real frequency `t`, the continuous
unitary character `x ↦ |x|_{ℚ,∅}^{i t}` on `J_{ℚ,∅}` is trivial on global units `{±1}` and
extends to an everywhere-unramified unitary Hecke character `χ'` on `C_ℚ` matching its archimedean
component and with a finite `S'_f` satisfying `sIdeleClassSubgroup ℚ S'_f = ⊤`. -/
theorem exists_heckeCharacter_extension_rat_empty (t : ℝ) :
    ∃ (χ' : HeckeCharacter ℚ) (S'_f : Finset (HeightOneSpectrum (𝓞 ℚ))),
      (∀ c : IdeleClassGroup (𝓞 ℚ) ℚ, ‖(χ' c : ℂ)‖ = 1) ∧
      (∀ (w : InfinitePlace ℚ) (u : w.Completionˣ),
        (χ'.infiniteComponent w u : ℂ) =
          (Circle.exp (t * Real.log (completionNormalizedAbsValue w u)) : ℂ)) ∧
      (∀ v : HeightOneSpectrum (𝓞 ℚ), χ'.conductorExponent v = 0) ∧
      sIdeleClassSubgroup ℚ S'_f = ⊤ := by
  let χ : SLocalUnitaryChar ℚ ∅ :=
    { toFun x := Circle.exp (t * Real.log ((sLocalNorm x : ℝ≥0) : ℝ))
      map_one' := by simp
      map_mul' x y := by
        have hx : ((sLocalNorm x : ℝ≥0) : ℝ) ≠ 0 :=
          NNReal.coe_ne_zero.mpr (sLocalNorm x).ne_zero
        have hy : ((sLocalNorm y : ℝ≥0) : ℝ) ≠ 0 :=
          NNReal.coe_ne_zero.mpr (sLocalNorm y).ne_zero
        simp only [map_mul, Units.val_mul, NNReal.coe_mul, Real.log_mul hx hy, mul_add,
          Circle.exp_add]
      continuous_toFun := by
        have hpos : ∀ x : SLocalIdele ℚ ∅, ((sLocalNorm x : ℝ≥0) : ℝ) ≠ 0 :=
          fun x ↦ NNReal.coe_ne_zero.mpr (sLocalNorm x).ne_zero
        have hnorm : Continuous fun x : SLocalIdele ℚ ∅ ↦ ((sLocalNorm x : ℝ≥0) : ℝ) :=
          NNReal.continuous_coe.comp (Units.continuous_val.comp sLocalNorm.continuous)
        exact Circle.exp.continuous.comp (continuous_const.mul (hnorm.log hpos)) }
  have hunits : ∀ a : ℚˣ,
      ∀ ha : IdeleGroup.unitEmbedding (𝓞 ℚ) ℚ a ∈
        sIdeles ℚ ((∅ : Finset (HeightOneSpectrum (𝓞 ℚ))) : Set (HeightOneSpectrum (𝓞 ℚ))),
      χ (sIdelesToSLocalIdele ⟨IdeleGroup.unitEmbedding (𝓞 ℚ) ℚ a, ha⟩) = 1 := by
    intro a ha
    have hfin : ∀ v : HeightOneSpectrum (𝓞 ℚ),
        ‖(v.ideleFiniteCoord (IdeleGroup.unitEmbedding (𝓞 ℚ) ℚ a) : v.adicCompletion ℚ)‖ = 1 := by
      intro v
      have hval : Valued.v (v.ideleFiniteCoord (IdeleGroup.unitEmbedding (𝓞 ℚ) ℚ a) :
          v.adicCompletion ℚ) = 1 :=
        (mem_sIdeles_iff.mp ha) v (by simp)
      rw [FinitePlace.norm_def, hval, map_one, NNReal.coe_one]
    have hnorm : ((sLocalNorm (sIdelesToSLocalIdele
        (S_f := (∅ : Finset (HeightOneSpectrum (𝓞 ℚ))))
        ⟨IdeleGroup.unitEmbedding (𝓞 ℚ) ℚ a, ha⟩) : ℝ≥0) : ℝ) = 1 := by
      have hglob := congrArg (fun u : ℝ≥0ˣ ↦ ((u : ℝ≥0) : ℝ))
        (ideleNorm_unitEmbedding (K := ℚ) a)
      rw [coe_ideleNorm, finprod_congr hfin, finprod_one, mul_one, Units.val_one,
        NNReal.coe_one] at hglob
      rw [coe_sLocalNorm]
      simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, sIdelesToSLocalIdele_apply_fst]
      simpa only [InfinitePlace.coe_ideleInfiniteCoord] using hglob
    change Circle.exp (t * Real.log _) = 1
    rw [hnorm, Real.log_one, mul_zero, Circle.exp_zero]
  obtain ⟨χ', S'_f, -, hunitary, hinf, -, hunram, -, htop⟩ :=
    exists_heckeCharacter_extension_of_sLocalUnitaryChar χ hunits
  refine ⟨χ', S'_f, hunitary, fun w u ↦ ?_, fun v ↦ hunram v (Finset.notMem_empty v), htop⟩
  rw [hinf w u, SLocalUnitaryChar.infiniteComponent_apply]
  change (Circle.exp (t * Real.log ((sLocalNorm (ofInfinitePlace w u) : ℝ≥0) : ℝ)) : ℂ) = _
  rw [coe_sLocalNorm_ofInfinitePlace]

end SIdeleClassExtension

end IdelicZeta
