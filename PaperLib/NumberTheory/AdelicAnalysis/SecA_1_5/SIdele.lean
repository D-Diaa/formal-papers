/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.NumberTheory.NumberField.AdeleRing
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.RingTheory.DedekindDomain.SInteger
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Maps.OpenQuotient
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Basic
public import TauCeti.NumberTheory.NumberField.Global.Ideles.LocallyCompact
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Basic
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.One
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Splitting
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Basic
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Real
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.ClassGroup

import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.GroupWithZero
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import TauCeti.NumberTheory.NumberField.Global.Adeles.Basic
import TauCeti.NumberTheory.NumberField.Global.Adeles.Discrete
import TauCeti.NumberTheory.NumberField.Global.Ideles.FiniteIdeal
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Compact
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.LocalUnits
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Topology
import TauCeti.Topology.Algebra.ContinuousMonoidHom.KerProdEquiv
import TauCeti.Topology.Algebra.ContinuousMonoidHom.QuotientKerEquiv
import TauCeti.Topology.Algebra.Group.ClosedSubgroup

/-!
# The `S`-idele group, `S`-idele class group, and compactness of the norm-one subgroup

Let `K` be a number field and `S` a finite set of finite places of `K`.
This file develops the topological group theory of the `S`-ideles, the `S`-idelic norm, the
`S`-idele class group, and the compactness of the norm-one `S`-idele class group.

1. **The `S`-idele group `GL₁(A_{K,S})`**: defined as the unit group
   `NumberField.SIdeleGroup K S := (InfiniteAdeleRing K × ((v : S) → v.1.adicCompletion K))ˣ`.
   It is topologically isomorphic to the product of local unit groups
   `((w : InfinitePlace K) → w.Completionˣ) × ((v : S) → (v.1.adicCompletion K)ˣ)`
   (`NumberField.SIdeleGroup.localUnitsEquiv`), its units topology agrees with the subspace
   topology in `A_{K,S}` (`NumberField.SIdeleGroup.isEmbedding_val`), and it is a Hausdorff
   locally compact topological group.
2. **The `S`-idelic norm `|·|_{K,S}`**: the continuous open-quotient homomorphism
   `NumberField.sIdeleNorm K S : SIdeleGroup K S →* ℝ≥0ˣ` multiplying the normalized local
   absolute values at all infinite places and at all `v ∈ S`, with continuous section
   `NumberField.sIdeleNormSection` at any infinite place and closed norm-one kernel
   `NumberField.SIdeleGroup.normOne`.
3. **The `S`-integral ideles `I_{K,S}` and `S`-idele class group `C_{K,S}`**:
   `NumberField.sIntegralIdeles K S` is the clopen subgroup of full ideles that are local units
   outside `S`, topologically isomorphic via `NumberField.sIntegralIdelesEquiv` to
   `SIdeleGroup K S × ∏_{v ∉ S} 𝒪_vˣ`. The diagonal image `sIntegralIdeles.sUnitSubgroup K S`
   of the `S`-units `𝒪_{K,S}ˣ` is discrete and closed, and the quotient
   `NumberField.SIdeleClassGroup K S` is a Hausdorff locally compact abelian group that embeds as
   an open and closed subgroup of `IdeleClassGroup (𝓞 K) K`
   (`NumberField.sIdeleClassToIdeleClass`).
4. **The `S`-idelic norm on `C_{K,S}`, `C_{K,S}¹`, and compactness**:
   by the product formula on `𝒪_{K,S}ˣ`, the `S`-idelic norm descends uniquely to
   `NumberField.sIdeleClassNorm K S : SIdeleClassGroup K S →* ℝ≥0ˣ`, which agrees with the
   restriction of the full idele class norm, splits `SIdeleClassGroup K S ≃ₜ* C_{K,S}¹ × ℝ≥0ˣ`
   (`NumberField.sIdeleClassGroupNormOneProdEquiv`), identifies `C_{K,S}¹` with the quotients
   `I_{K,S}¹ / 𝒪_{K,S}ˣ` and `(GL₁(A_{K,S})¹ × ∏_{v ∉ S} 𝒪_vˣ) / 𝒪_{K,S}ˣ`
   (`NumberField.SIdeleClassGroup.normOneEquivQuotient`), and yields compactness and Hausdorffness
   of `C_{K,S}¹` (`NumberField.SIdeleClassGroup.isCompact_normOne`,
   `NumberField.SIdeleClassGroup.compactSpace_normOne`,
   `NumberField.SIdeleClassGroup.t2Space_normOne`).

## Main declarations

* `NumberField.SIdeleGroup`, `NumberField.SIdeleGroup.localUnitsEquiv`,
  `NumberField.SIdeleGroup.isEmbedding_val`
* `NumberField.sIdeleNorm`, `NumberField.coe_sIdeleNorm`, `NumberField.continuous_sIdeleNorm`,
  `NumberField.sIdeleNormSection`, `NumberField.sIdeleNorm_surjective`,
  `NumberField.isOpenQuotientMap_sIdeleNorm`, `NumberField.SIdeleGroup.normOne`
* `NumberField.sIntegralIdeles`, `NumberField.sIntegralIdelesToSIdeleGroup`,
  `NumberField.sIntegralIdelesEquiv`, `NumberField.sIntegralIdeles.sUnitEmbedding`,
  `NumberField.sIntegralIdeles.sUnitSubgroup`, `NumberField.SIdeleClassGroup`,
  `NumberField.sIdeleClassToIdeleClass`
* `NumberField.sIdeleClassNorm`, `NumberField.sIdeleClassNormSection`,
  `NumberField.SIdeleClassGroup.normOne`, `NumberField.sIdeleClassGroupNormOneProdEquiv`,
  `NumberField.sIntegralIdelesNormOneQuotientEquiv`,
  `NumberField.SIdeleClassGroup.normOneEquivQuotient`,
  `NumberField.SIdeleClassGroup.isCompact_normOne`,
  `NumberField.SIdeleClassGroup.compactSpace_normOne`,
  `NumberField.SIdeleClassGroup.t2Space_normOne`
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField.InfinitePlace Topology
open scoped NNReal

namespace NumberField

variable (K : Type*) [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K)))

/-! ### The `S`-idele group `GL₁(A_{K,S})` -/

/-- The **`S`-idele group** `GL₁(A_{K,S})` of a number field `K` and finite set `S` of finite
places: the unit group of `InfiniteAdeleRing K × ((v : S) → v.1.adicCompletion K)` with its
canonical units topology. -/
abbrev SIdeleGroup : Type _ :=
  (InfiniteAdeleRing K × ((v : S) → v.1.adicCompletion K))ˣ

namespace SIdeleGroup

/-- The canonical topological group isomorphism between `SIdeleGroup K S` and the product of the
local unit groups `K_wˣ` at the infinite places and `K_vˣ` at the places in `S`. -/
def localUnitsEquiv :
    SIdeleGroup K S ≃ₜ*
      ((w : InfinitePlace K) → w.Completionˣ) × ((v : S) → (v.1.adicCompletion K)ˣ) where
  toMulEquiv := MulEquiv.prodUnits.trans (MulEquiv.prodCongr MulEquiv.piUnits MulEquiv.piUnits)
  continuous_toFun :=
    (ContinuousMulEquiv.piUnits.continuous.prodMap ContinuousMulEquiv.piUnits.continuous).comp
      Homeomorph.prodUnits.continuous
  continuous_invFun :=
    Homeomorph.prodUnits.symm.continuous.comp
      (ContinuousMulEquiv.piUnits.symm.continuous.prodMap
        ContinuousMulEquiv.piUnits.symm.continuous)

variable {K S}

@[simp]
theorem coe_localUnitsEquiv_fst (g : SIdeleGroup K S) (w : InfinitePlace K) :
    ((localUnitsEquiv K S g).1 w : w.Completion) =
      (g : InfiniteAdeleRing K × ((v : S) → v.1.adicCompletion K)).1 w :=
  (rfl)

@[simp]
theorem coe_localUnitsEquiv_snd (g : SIdeleGroup K S) (v : S) :
    ((localUnitsEquiv K S g).2 v : v.1.adicCompletion K) =
      (g : InfiniteAdeleRing K × ((v : S) → v.1.adicCompletion K)).2 v :=
  (rfl)

@[simp]
theorem coe_localUnitsEquiv_symm_fst
    (p : ((w : InfinitePlace K) → w.Completionˣ) × ((v : S) → (v.1.adicCompletion K)ˣ))
    (w : InfinitePlace K) :
    (((localUnitsEquiv K S).symm p : SIdeleGroup K S) :
        InfiniteAdeleRing K × ((v : S) → v.1.adicCompletion K)).1 w =
      p.1 w :=
  (rfl)

@[simp]
theorem coe_localUnitsEquiv_symm_snd
    (p : ((w : InfinitePlace K) → w.Completionˣ) × ((v : S) → (v.1.adicCompletion K)ˣ))
    (v : S) :
    (((localUnitsEquiv K S).symm p : SIdeleGroup K S) :
        InfiniteAdeleRing K × ((v : S) → v.1.adicCompletion K)).2 v =
      p.2 v :=
  (rfl)

/-- Two `S`-ideles with the same local units at all infinite places and all places in `S` are
equal. -/
@[ext]
theorem ext {x y : SIdeleGroup K S}
    (hinf : ∀ w : InfinitePlace K, (localUnitsEquiv K S x).1 w = (localUnitsEquiv K S y).1 w)
    (hfin : ∀ v : S, (localUnitsEquiv K S x).2 v = (localUnitsEquiv K S y).2 v) : x = y := by
  apply (localUnitsEquiv K S).injective
  exact Prod.ext (funext hinf) (funext hfin)

variable (K S)

/-- The canonical units topology on `SIdeleGroup K S` agrees with the subspace topology inherited
from `InfiniteAdeleRing K × ((v : S) → v.1.adicCompletion K)`. -/
theorem isEmbedding_val :
    Topology.IsEmbedding
      (Units.val : SIdeleGroup K S → InfiniteAdeleRing K × ((v : S) → v.1.adicCompletion K)) := by
  have hval :
      (Units.val : SIdeleGroup K S → InfiniteAdeleRing K × ((v : S) → v.1.adicCompletion K)) =
        (Prod.map (Pi.map fun w : InfinitePlace K ↦ (Units.val : w.Completionˣ → w.Completion))
          (Pi.map fun v : S ↦ (Units.val : (v.1.adicCompletion K)ˣ → v.1.adicCompletion K))) ∘
          localUnitsEquiv K S := by
    ext g w <;> rfl
  rw [hval]
  have hinf : Topology.IsEmbedding
      (Pi.map fun w : InfinitePlace K ↦ (Units.val : w.Completionˣ → w.Completion)) :=
    Topology.IsEmbedding.piMap fun _ ↦ Units.isEmbedding_val₀
  have hfin : Topology.IsEmbedding
      (Pi.map fun v : S ↦ (Units.val : (v.1.adicCompletion K)ˣ → v.1.adicCompletion K)) :=
    Topology.IsEmbedding.piMap fun _ ↦ Units.isEmbedding_val₀
  exact (hinf.prodMap hfin).comp (localUnitsEquiv K S).toHomeomorph.isEmbedding

/-- The embedding of the units of the completion at an infinite place `w` into `SIdeleGroup K S`,
with coordinate `1` at every other infinite place and at every place in `S`. -/
def ofCompletion (w : InfinitePlace K) : w.Completionˣ →ₜ* SIdeleGroup K S where
  toMonoidHom :=
    Units.map ((MonoidHom.inl (InfiniteAdeleRing K) ((v : S) → v.1.adicCompletion K)).comp
      (InfiniteAdeleRing.ofCompletion w))
  continuous_toFun :=
    ((InfiniteAdeleRing.continuous_ofCompletion K w).prodMk continuous_const).units_map _

@[simp]
theorem localUnitsEquiv_ofCompletion_fst_self (w : InfinitePlace K) (u : w.Completionˣ) :
    (localUnitsEquiv K S (ofCompletion K S w u)).1 w = u := by
  classical
  apply Units.ext
  rw [coe_localUnitsEquiv_fst]
  exact (InfiniteAdeleRing.ofCompletion_apply w u w).trans (Pi.mulSingle_eq_same _ _)

@[simp]
theorem localUnitsEquiv_ofCompletion_fst_of_ne {w w' : InfinitePlace K} (h : w' ≠ w)
    (u : w.Completionˣ) :
    (localUnitsEquiv K S (ofCompletion K S w u)).1 w' = 1 := by
  classical
  apply Units.ext
  rw [coe_localUnitsEquiv_fst]
  exact (InfiniteAdeleRing.ofCompletion_apply w u w').trans (Pi.mulSingle_eq_of_ne h _)

@[simp]
theorem localUnitsEquiv_ofCompletion_snd (w : InfinitePlace K) (u : w.Completionˣ) (v : S) :
    (localUnitsEquiv K S (ofCompletion K S w u)).2 v = 1 :=
  Units.ext (rfl)

/-- `SIdeleGroup K S` is a topological group. -/
instance instIsTopologicalGroup : IsTopologicalGroup (SIdeleGroup K S) :=
  inferInstance

/-- `SIdeleGroup K S` is Hausdorff. -/
instance instT2Space : T2Space (SIdeleGroup K S) :=
  (isEmbedding_val K S).t2Space

/-- For a number field `K`, `SIdeleGroup K S` is locally compact. -/
instance instLocallyCompactSpace : LocallyCompactSpace (SIdeleGroup K S) := by
  let _ (v : S) : IsNonarchimedeanLocalField (v.1.adicCompletion K) := inferInstance
  let _ : LocallyCompactSpace (InfiniteAdeleRing K × ((v : S) → v.1.adicCompletion K)) :=
    inferInstance
  exact inferInstance

end SIdeleGroup

/-! ### The `S`-idelic norm `|·|_{K,S}` -/

private def sIdeleNormAux (g : SIdeleGroup K S) : ℝ :=
  (∏ w : InfinitePlace K,
      completionNormalizedAbsValue w ((SIdeleGroup.localUnitsEquiv K S g).1 w)) *
    ∏ v : S,
      ‖(((SIdeleGroup.localUnitsEquiv K S g).2 v : (v.1.adicCompletion K)ˣ) :
        v.1.adicCompletion K)‖

private lemma sIdeleNormAux_nonneg (g : SIdeleGroup K S) : 0 ≤ sIdeleNormAux K S g :=
  mul_nonneg
    (Finset.prod_nonneg fun w _ ↦ by simp [completionNormalizedAbsValue_apply])
    (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)

private lemma sIdeleNormAux_mul (g h : SIdeleGroup K S) :
    sIdeleNormAux K S (g * h) = sIdeleNormAux K S g * sIdeleNormAux K S h := by
  simp only [sIdeleNormAux, map_mul, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply, Units.val_mul,
    norm_mul, Finset.prod_mul_distrib]
  ring

/-- **The `S`-idelic norm** `|·|_{K,S}` on `SIdeleGroup K S`: the product of the normalized local
absolute values over all infinite places of `K` and all finite places in `S`. -/
def sIdeleNorm : SIdeleGroup K S →* ℝ≥0ˣ :=
  MonoidHom.toHomUnits
    { toFun g := (sIdeleNormAux K S g).toNNReal
      map_one' := by simp [sIdeleNormAux]
      map_mul' g h := by
        rw [sIdeleNormAux_mul, Real.toNNReal_mul (sIdeleNormAux_nonneg K S g)] }

/-- Explicit product formula for the `S`-idelic norm as a real number. -/
theorem coe_sIdeleNorm (g : SIdeleGroup K S) :
    ((sIdeleNorm K S g : ℝ≥0) : ℝ) =
      (∏ w : InfinitePlace K,
        completionNormalizedAbsValue w ((SIdeleGroup.localUnitsEquiv K S g).1 w)) *
      (∏ v : S,
        ‖(((SIdeleGroup.localUnitsEquiv K S g).2 v : (v.1.adicCompletion K)ˣ) :
          v.1.adicCompletion K)‖) :=
  Real.coe_toNNReal _ (sIdeleNormAux_nonneg K S g)

/-- The `S`-idelic norm is positive. -/
theorem coe_sIdeleNorm_pos (g : SIdeleGroup K S) :
    0 < ((sIdeleNorm K S g : ℝ≥0) : ℝ) :=
  NNReal.coe_pos.mpr (sIdeleNorm K S g).ne_zero.bot_lt

/-- The `S`-idelic norm is continuous. -/
@[continuity, fun_prop]
theorem continuous_sIdeleNorm : Continuous (sIdeleNorm K S) := by
  have haux : Continuous (sIdeleNormAux K S) := by
    refine Continuous.mul ?_ ?_
    · refine continuous_finsetProd _ fun w _ ↦ ?_
      exact (continuous_completionNormalizedAbsValue w).comp <|
        Units.continuous_val.comp <|
          (continuous_apply w).comp <|
            continuous_fst.comp (SIdeleGroup.localUnitsEquiv K S).continuous
    · refine continuous_finsetProd _ fun v _ ↦ ?_
      exact continuous_norm.comp <|
        Units.continuous_val.comp <|
          (continuous_apply v).comp <|
            continuous_snd.comp (SIdeleGroup.localUnitsEquiv K S).continuous
  have hnn : Continuous fun g : SIdeleGroup K S ↦ (sIdeleNorm K S g : ℝ≥0) :=
    continuous_real_toNNReal.comp haux
  exact Units.continuous_iff.mpr ⟨hnn, (hnn.comp continuous_inv).congr fun g ↦ by simp⟩

/-- The continuous homomorphic section of `sIdeleNorm K S` at an infinite place `w`, sending
`t : ℝ≥0ˣ` to the `S`-idele concentrated at `w` with coordinate `completionNormSection w t`. -/
def sIdeleNormSection (w : InfinitePlace K) : ℝ≥0ˣ →ₜ* SIdeleGroup K S :=
  (SIdeleGroup.ofCompletion K S w).comp (completionNormSection w)

/-- The section `sIdeleNormSection` is concentrated at the infinite place `w`. -/
theorem sIdeleNormSection_apply (w : InfinitePlace K) (t : ℝ≥0ˣ) :
    sIdeleNormSection K S w t = SIdeleGroup.ofCompletion K S w (completionNormSection w t) :=
  (rfl)

/-- The section at `w` is a right inverse to `sIdeleNorm K S`. -/
@[simp]
theorem sIdeleNorm_sIdeleNormSection (w : InfinitePlace K) (t : ℝ≥0ˣ) :
    sIdeleNorm K S (sIdeleNormSection K S w t) = t := by
  apply Units.ext
  apply NNReal.eq
  rw [coe_sIdeleNorm, sIdeleNormSection_apply]
  rw [Finset.prod_eq_single w
    (fun w' _ hw' ↦ by
      rw [SIdeleGroup.localUnitsEquiv_ofCompletion_fst_of_ne K S hw', Units.val_one, map_one])
    (by simp)]
  rw [SIdeleGroup.localUnitsEquiv_ofCompletion_fst_self,
    completionNormalizedAbsValue_completionNormSection]
  simp [SIdeleGroup.localUnitsEquiv_ofCompletion_snd]

/-- The `S`-idelic norm is surjective onto `ℝ≥0ˣ`. -/
theorem sIdeleNorm_surjective : Function.Surjective (sIdeleNorm K S) := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  exact Function.RightInverse.surjective (sIdeleNorm_sIdeleNormSection K S w)

/-- The `S`-idelic norm is an open quotient map onto `ℝ≥0ˣ`. -/
theorem isOpenQuotientMap_sIdeleNorm : IsOpenQuotientMap (sIdeleNorm K S) := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  exact MonoidHom.isOpenQuotientMap_of_isQuotientMap <|
    .of_inverse (sIdeleNormSection K S w).continuous (continuous_sIdeleNorm K S)
      (sIdeleNorm_sIdeleNormSection K S w)

namespace SIdeleGroup

/-- **The norm-one `S`-idele group** `GL₁(A_{K,S})¹`: the kernel of `sIdeleNorm K S`. -/
def normOne : Subgroup (SIdeleGroup K S) :=
  (sIdeleNorm K S).ker

variable {K S} in
@[simp]
theorem mem_normOne_iff {g : SIdeleGroup K S} :
    g ∈ normOne K S ↔ sIdeleNorm K S g = 1 :=
  MonoidHom.mem_ker

/-- The norm-one `S`-idele group is closed in `SIdeleGroup K S`. -/
theorem isClosed_normOne : IsClosed (normOne K S : Set (SIdeleGroup K S)) :=
  isClosed_singleton.preimage (continuous_sIdeleNorm K S)

end SIdeleGroup

/-! ### The `S`-integral ideles `I_{K,S}` and `S`-idele class group `C_{K,S}` -/

private lemma continuous_toFiniteIdele :
    Continuous (IdeleGroup.toFiniteIdele (𝓞 K) K) := by
  refine Units.continuous_iff.mpr ⟨?_, ?_⟩
  · exact (continuous_snd.comp Units.continuous_val).congr fun x ↦
      (IdeleGroup.coe_toFiniteIdele (𝓞 K) K x).symm
  · exact (continuous_snd.comp Units.continuous_coe_inv).congr fun x ↦ by
      rw [← map_inv, IdeleGroup.coe_toFiniteIdele]
      rfl

private lemma ideleFiniteCoord_eq_unitsProj (v : HeightOneSpectrum (𝓞 K))
    (x : IdeleGroup (𝓞 K) K) :
    v.ideleFiniteCoord x =
      FiniteAdeleRing.unitsProj K v (IdeleGroup.toFiniteIdele (𝓞 K) K x) := by
  apply Units.ext
  rw [HeightOneSpectrum.coe_ideleFiniteCoord, FiniteAdeleRing.coe_unitsProj_apply,
    IdeleGroup.coe_toFiniteIdele]

private lemma continuous_ideleFiniteCoord (v : HeightOneSpectrum (𝓞 K)) :
    Continuous (v.ideleFiniteCoord (K := K) (R := 𝓞 K)) :=
  ((FiniteAdeleRing.continuous_unitsProj v).comp (continuous_toFiniteIdele K)).congr fun x ↦
    (ideleFiniteCoord_eq_unitsProj K v x).symm

/-- **The `S`-integral ideles** `I_{K,S} = GL₁(A_{K,S} × ∏_{v ∉ S} 𝒪_v)`: the subgroup of full
ideles whose finite part is a local unit at every place outside `S`. -/
def sIntegralIdeles : Subgroup (IdeleGroup (𝓞 K) K) :=
  (FiniteAdeleRing.sIntegralUnits (𝓞 K) K (S : Set _)).comap (IdeleGroup.toFiniteIdele (𝓞 K) K)

variable {K S} in
theorem mem_sIntegralIdeles_iff {x : IdeleGroup (𝓞 K) K} :
    x ∈ sIntegralIdeles K S ↔
      ∀ v : HeightOneSpectrum (𝓞 K), v ∉ S → Valued.v ((x : AdeleRing (𝓞 K) K).2 v) = 1 := by
  simp [sIntegralIdeles]

/-- The `S`-integral ideles form an open subgroup of the idele group. -/
theorem isOpen_sIntegralIdeles : IsOpen (sIntegralIdeles K S : Set (IdeleGroup (𝓞 K) K)) := by
  rw [sIntegralIdeles, Subgroup.coe_comap]
  exact (TauCeti.isOpen_sIntegralUnits (𝓞 K) K (S : Set _)).preimage (continuous_toFiniteIdele K)

/-- The `S`-integral ideles form a closed subgroup of the idele group. -/
theorem isClosed_sIntegralIdeles : IsClosed (sIntegralIdeles K S : Set (IdeleGroup (𝓞 K) K)) :=
  Subgroup.isClosed_of_isOpen _ (isOpen_sIntegralIdeles K S)

/-- `sIntegralIdeles K S` is locally compact, being a closed subgroup of the locally compact
idele group. -/
instance instLocallyCompactSpace_sIntegralIdeles :
    LocallyCompactSpace (sIntegralIdeles K S) :=
  (isClosed_sIntegralIdeles K S).isClosedEmbedding_subtypeVal.locallyCompactSpace

/-- The canonical continuous projection `sIntegralIdeles K S →ₜ* SIdeleGroup K S` forgetting the
integral unit coordinates outside `S`. -/
def sIntegralIdelesToSIdeleGroup : sIntegralIdeles K S →ₜ* SIdeleGroup K S where
  toMonoidHom :=
    (SIdeleGroup.localUnitsEquiv K S).symm.toMulEquiv.toMonoidHom.comp <|
      (MonoidHom.pi fun w : InfinitePlace K ↦
          w.ideleInfiniteCoord.comp (sIntegralIdeles K S).subtype).prod
        (MonoidHom.pi fun v : S ↦
          v.1.ideleFiniteCoord.comp (sIntegralIdeles K S).subtype)
  continuous_toFun := by
    refine (SIdeleGroup.localUnitsEquiv K S).symm.continuous.comp ?_
    refine Continuous.prodMk ?_ ?_
    · refine continuous_pi fun w ↦ ?_
      have h : (fun x : sIntegralIdeles K S ↦ w.ideleInfiniteCoord x.1) =
          (fun p ↦ p.1 w) ∘ IdeleGroup.localUnitsEquiv (𝓞 K) K ∘ Subtype.val := by
        ext x
        simp
      exact (((continuous_apply w).comp continuous_fst).comp
        ((IdeleGroup.localUnitsEquiv (𝓞 K) K).continuous.comp continuous_subtype_val)).congr
        (congrFun h.symm)
    · refine continuous_pi fun v ↦ ?_
      exact (continuous_ideleFiniteCoord K v.1).comp continuous_subtype_val

@[simp]
theorem localUnitsEquiv_sIntegralIdelesToSIdeleGroup_fst (x : sIntegralIdeles K S)
    (w : InfinitePlace K) :
    (SIdeleGroup.localUnitsEquiv K S (sIntegralIdelesToSIdeleGroup K S x)).1 w =
      w.ideleInfiniteCoord x.1 := by
  simp [sIntegralIdelesToSIdeleGroup]

@[simp]
theorem localUnitsEquiv_sIntegralIdelesToSIdeleGroup_snd (x : sIntegralIdeles K S) (v : S) :
    (SIdeleGroup.localUnitsEquiv K S (sIntegralIdelesToSIdeleGroup K S x)).2 v =
      v.1.ideleFiniteCoord x.1 := by
  simp [sIntegralIdelesToSIdeleGroup]

/-- The local integral unit coordinate of an `S`-integral idele at a place `v ∉ S`. -/
private def sIntegralIdelesAwayCoord (v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S}) :
    sIntegralIdeles K S →* (Submonoid.ofClass (v.1.adicCompletionIntegers K)).units :=
  (v.1.ideleFiniteCoord.comp (sIntegralIdeles K S).subtype).codRestrict _ fun x ↦
    adicCompletionIntegers.mem_units_iff_valued_eq_one.mpr <| by
      simpa using mem_sIntegralIdeles_iff.mp x.2 v.1 v.2

private lemma continuous_sIntegralIdelesAwayCoord (v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S}) :
    Continuous (sIntegralIdelesAwayCoord K S v) :=
  ((continuous_ideleFiniteCoord K v.1).comp continuous_subtype_val).subtype_mk _

/-- Assemble an `S`-integral idele from an `S`-idele and local integral units outside `S`. -/
private def sIntegralIdelesOfProd
    (p : SIdeleGroup K S ×
      ((v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S}) →
        (Submonoid.ofClass (v.1.adicCompletionIntegers K)).units)) :
    sIntegralIdeles K S := by
  classical
  let zi (w : InfinitePlace K) : w.Completionˣ := (SIdeleGroup.localUnitsEquiv K S p.1).1 w
  let zf (v : HeightOneSpectrum (𝓞 K)) : (v.adicCompletion K)ˣ :=
    if hv : v ∈ S then (SIdeleGroup.localUnitsEquiv K S p.1).2 ⟨v, hv⟩
    else (p.2 ⟨v, hv⟩ : (v.adicCompletion K)ˣ)
  have hzf : ∀ᶠ v in Filter.cofinite, zf v ∈ (v.adicCompletionIntegers K).units :=
    S.eventually_cofinite_notMem.mono fun v hv ↦ by
      simp only [zf, hv, dite_false]
      exact (p.2 ⟨v, hv⟩).2
  refine ⟨TauCeti.GlobalNumberFields.ideleOfUnits zi zf hzf, mem_sIntegralIdeles_iff.mpr ?_⟩
  intro v hv
  rw [← HeightOneSpectrum.coe_ideleFiniteCoord,
    TauCeti.GlobalNumberFields.ideleFiniteCoord_ideleOfUnits]
  simp only [zf, hv, dite_false]
  exact adicCompletionIntegers.mem_units_iff_valued_eq_one.mp (p.2 ⟨v, hv⟩).2

private lemma ideleInfiniteCoord_sIntegralIdelesOfProd
    (p : SIdeleGroup K S ×
      ((v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S}) →
        (Submonoid.ofClass (v.1.adicCompletionIntegers K)).units))
    (w : InfinitePlace K) :
    w.ideleInfiniteCoord (sIntegralIdelesOfProd K S p : IdeleGroup (𝓞 K) K) =
      (SIdeleGroup.localUnitsEquiv K S p.1).1 w := by
  classical
  exact TauCeti.GlobalNumberFields.ideleInfiniteCoord_ideleOfUnits _ _ _ w

private lemma ideleFiniteCoord_sIntegralIdelesOfProd_of_mem
    (p : SIdeleGroup K S ×
      ((v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S}) →
        (Submonoid.ofClass (v.1.adicCompletionIntegers K)).units))
    {v : HeightOneSpectrum (𝓞 K)} (hv : v ∈ S) :
    v.ideleFiniteCoord (sIntegralIdelesOfProd K S p : IdeleGroup (𝓞 K) K) =
      (SIdeleGroup.localUnitsEquiv K S p.1).2 ⟨v, hv⟩ := by
  classical
  rw [sIntegralIdelesOfProd, TauCeti.GlobalNumberFields.ideleFiniteCoord_ideleOfUnits]
  simp [hv]

private lemma ideleFiniteCoord_sIntegralIdelesOfProd_of_notMem
    (p : SIdeleGroup K S ×
      ((v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S}) →
        (Submonoid.ofClass (v.1.adicCompletionIntegers K)).units))
    {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ S) :
    v.ideleFiniteCoord (sIntegralIdelesOfProd K S p : IdeleGroup (𝓞 K) K) =
      (p.2 ⟨v, hv⟩ : (v.adicCompletion K)ˣ) := by
  classical
  rw [sIntegralIdelesOfProd, TauCeti.GlobalNumberFields.ideleFiniteCoord_ideleOfUnits]
  simp [hv]

private lemma continuous_sIntegralIdelesOfProd : Continuous (sIntegralIdelesOfProd K S) := by
  -- Use `Homeomorph.prodUnits` to separate the infinite and finite coordinates, and
  -- `FiniteAdeleRing.isEmbedding_coe_sIntegralUnits` for continuity into the finite `S`-ideles.
  refine continuous_induced_rng.mpr ?_
  refine (Homeomorph.prodUnits (α := InfiniteAdeleRing K)
    (β := FiniteAdeleRing (𝓞 K) K)).isEmbedding.continuous_iff.mpr ?_
  refine Continuous.prodMk ?_ ?_
  · refine (ContinuousMulEquiv.piUnits.symm.continuous.comp <|
      continuous_fst.comp <|
        (SIdeleGroup.localUnitsEquiv K S).continuous.comp continuous_fst).congr fun p ↦ ?_
    apply Units.ext
    funext w
    simp only [Function.comp_apply, Units.coe_map, MonoidHom.coe_fst]
    rw [← InfinitePlace.coe_ideleInfiniteCoord, ideleInfiniteCoord_sIntegralIdelesOfProd]
    rfl
  · let fFin :
        SIdeleGroup K S ×
          ((v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S}) →
            (Submonoid.ofClass (v.1.adicCompletionIntegers K)).units) →
          FiniteAdeleRing.sIntegralUnits (𝓞 K) K (S : Set _) :=
      fun p ↦ ⟨IdeleGroup.toFiniteIdele (𝓞 K) K (sIntegralIdelesOfProd K S p).1,
        (sIntegralIdelesOfProd K S p).2⟩
    refine (continuous_subtype_val.comp (f := fFin) ?_).congr fun p ↦
      Units.ext (IdeleGroup.coe_toFiniteIdele (𝓞 K) K _)
    refine (FiniteAdeleRing.isEmbedding_coe_sIntegralUnits (R := 𝓞 K) (K := K)
      S.finite_toSet).continuous_iff.mpr ?_
    refine continuous_pi fun v ↦ ?_
    by_cases hv : v ∈ S
    · refine (((continuous_apply (⟨v, hv⟩ : S)).comp continuous_snd).comp <|
        (SIdeleGroup.localUnitsEquiv K S).continuous.comp continuous_fst).congr fun p ↦ ?_
      apply Units.ext
      simp only [Function.comp_apply, FiniteAdeleRing.coe_unitsContinuousMulEquiv_apply, fFin,
        IdeleGroup.coe_toFiniteIdele, ← HeightOneSpectrum.coe_ideleFiniteCoord,
        ideleFiniteCoord_sIntegralIdelesOfProd_of_mem K S p hv]
      rfl
    · refine (continuous_subtype_val.comp
        ((continuous_apply (⟨v, hv⟩ : {v : HeightOneSpectrum (𝓞 K) // v ∉ S})).comp
          continuous_snd)).congr fun p ↦ ?_
      apply Units.ext
      simp only [Function.comp_apply, FiniteAdeleRing.coe_unitsContinuousMulEquiv_apply, fFin,
        IdeleGroup.coe_toFiniteIdele, ← HeightOneSpectrum.coe_ideleFiniteCoord,
        ideleFiniteCoord_sIntegralIdelesOfProd_of_notMem K S p hv]

/-- **Topological product decomposition of the `S`-integral ideles**:
`I_{K,S} ≃ₜ* GL₁(A_{K,S}) × ∏_{v ∉ S} 𝒪_vˣ`. -/
def sIntegralIdelesEquiv :
    sIntegralIdeles K S ≃ₜ*
      SIdeleGroup K S ×
        ((v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S}) →
          (Submonoid.ofClass (v.1.adicCompletionIntegers K)).units) where
  toFun x := (sIntegralIdelesToSIdeleGroup K S x, fun v ↦ sIntegralIdelesAwayCoord K S v x)
  invFun := sIntegralIdelesOfProd K S
  left_inv x := by
    apply Subtype.ext
    refine IdeleGroup.ext (fun w ↦ ?_) (fun v ↦ ?_)
    · rw [ideleInfiniteCoord_sIntegralIdelesOfProd,
        localUnitsEquiv_sIntegralIdelesToSIdeleGroup_fst]
    · by_cases hv : v ∈ S
      · rw [ideleFiniteCoord_sIntegralIdelesOfProd_of_mem K S _ hv,
          localUnitsEquiv_sIntegralIdelesToSIdeleGroup_snd]
      · rw [ideleFiniteCoord_sIntegralIdelesOfProd_of_notMem K S _ hv]
        rfl
  right_inv p := by
    refine Prod.ext ?_ (funext fun v ↦ ?_)
    · refine SIdeleGroup.ext (fun w ↦ ?_) (fun v ↦ ?_)
      · rw [localUnitsEquiv_sIntegralIdelesToSIdeleGroup_fst,
          ideleInfiniteCoord_sIntegralIdelesOfProd]
      · rw [localUnitsEquiv_sIntegralIdelesToSIdeleGroup_snd,
          ideleFiniteCoord_sIntegralIdelesOfProd_of_mem K S p v.2]
    · apply Subtype.ext
      exact ideleFiniteCoord_sIntegralIdelesOfProd_of_notMem K S p v.2
  map_mul' x y := by
    refine Prod.ext (map_mul _ x y) (funext fun v ↦ map_mul _ x y)
  continuous_toFun :=
    (sIntegralIdelesToSIdeleGroup K S).continuous.prodMk
      (continuous_pi fun v ↦ continuous_sIntegralIdelesAwayCoord K S v)
  continuous_invFun := continuous_sIntegralIdelesOfProd K S

@[simp]
theorem sIntegralIdelesEquiv_fst (x : sIntegralIdeles K S) :
    (sIntegralIdelesEquiv K S x).1 = sIntegralIdelesToSIdeleGroup K S x :=
  (rfl)

@[simp]
theorem coe_sIntegralIdelesEquiv_snd (x : sIntegralIdeles K S)
    (v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S}) :
    ((sIntegralIdelesEquiv K S x).2 v : (v.1.adicCompletion K)ˣ) = v.1.ideleFiniteCoord x.1 :=
  (rfl)

@[simp]
theorem sIntegralIdelesToSIdeleGroup_symm_sIntegralIdelesEquiv
    (p : SIdeleGroup K S ×
      ((v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S}) →
        (Submonoid.ofClass (v.1.adicCompletionIntegers K)).units)) :
    sIntegralIdelesToSIdeleGroup K S ((sIntegralIdelesEquiv K S).symm p) = p.1 := by
  simpa only [sIntegralIdelesEquiv_fst] using
    congrArg Prod.fst ((sIntegralIdelesEquiv K S).apply_symm_apply p)

namespace sIntegralIdeles

/-- A principal idele lies in `sIntegralIdeles K S` exactly when it comes from an `S`-unit. -/
theorem unitEmbedding_mem_iff (u : Kˣ) :
    IdeleGroup.unitEmbedding (𝓞 K) K u ∈ sIntegralIdeles K S ↔
      u ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K := by
  rw [← FiniteAdeleRing.comap_unitEmbedding_sIntegralUnits (R := 𝓞 K) (K := K) (S : Set _),
    Subgroup.mem_comap, ← IdeleGroup.toFiniteIdele_unitEmbedding (𝓞 K) K u]
  rfl

/-- The diagonal embedding of the `S`-units `𝒪_{K,S}ˣ` into `sIntegralIdeles K S`. -/
def sUnitEmbedding :
    ((S : Set (HeightOneSpectrum (𝓞 K))).unit K) →* sIntegralIdeles K S :=
  ((IdeleGroup.unitEmbedding (𝓞 K) K).comp
      ((S : Set (HeightOneSpectrum (𝓞 K))).unit K).subtype).codRestrict
    (sIntegralIdeles K S) fun u ↦ (unitEmbedding_mem_iff K S u.1).mpr u.2

@[simp]
theorem coe_sUnitEmbedding (u : (S : Set (HeightOneSpectrum (𝓞 K))).unit K) :
    (sUnitEmbedding K S u : IdeleGroup (𝓞 K) K) = IdeleGroup.unitEmbedding (𝓞 K) K u.1 :=
  (rfl)

/-- The diagonal embedding of `𝒪_{K,S}ˣ` into `sIntegralIdeles K S` is injective. -/
theorem sUnitEmbedding_injective : Function.Injective (sUnitEmbedding K S) := fun u v h ↦ by
  apply Subtype.ext
  exact Units.map_injective (AdeleRing.algebraMap_injective (𝓞 K) K)
    (congrArg Subtype.val h)

/-- The subgroup of principal `S`-integral ideles, i.e., the diagonal image of `𝒪_{K,S}ˣ` in
`sIntegralIdeles K S`. -/
def sUnitSubgroup : Subgroup (sIntegralIdeles K S) :=
  (sUnitEmbedding K S).range

/-- The principal `S`-integral ideles are the preimage of `IdeleGroup.principalSubgroup` in
`sIntegralIdeles K S`. -/
theorem sUnitSubgroup_eq_comap :
    sUnitSubgroup K S =
      (IdeleGroup.principalSubgroup (𝓞 K) K).comap (sIntegralIdeles K S).subtype := by
  ext ⟨x, hx⟩
  simp only [sUnitSubgroup, Subgroup.mem_comap, Subgroup.subtype_apply]
  have hx' : ∀ v ∉ (S : Set (HeightOneSpectrum (𝓞 K))),
      Valued.v (v.ideleFiniteCoord x : v.adicCompletion K) = 1 := by
    intro v hv
    simpa using mem_sIntegralIdeles_iff.mp hx v (Finset.mem_coe.not.mp hv)
  rw [IdeleGroup.mem_principalSubgroup_iff_exists_mem_unit hx', MonoidHom.mem_range]
  constructor
  · rintro ⟨⟨a, ha⟩, hax⟩
    exact ⟨a, ha, congrArg Subtype.val hax⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⟨a, ha⟩, rfl⟩

/-- The diagonal image of `𝒪_{K,S}ˣ` in `sIntegralIdeles K S` is discrete. -/
instance discreteTopology_sUnitSubgroup : DiscreteTopology (sUnitSubgroup K S) := by
  -- Map `sUnitSubgroup K S` continuously and injectively into the discrete group `K ⊆ 𝔸_K`.
  let f : sUnitSubgroup K S → AdeleRing.principalSubgroup (𝓞 K) K := fun y ↦
    ⟨(y.1.1 : AdeleRing (𝓞 K) K),
      (IdeleGroup.mem_principalSubgroup_iff (𝓞 K) K y.1.1).mp <| by
        have hy : y.1 ∈ (IdeleGroup.principalSubgroup (𝓞 K) K).comap
            (sIntegralIdeles K S).subtype :=
          (sUnitSubgroup_eq_comap K S) ▸ y.2
        exact hy⟩
  have hf_cont : Continuous f :=
    (Units.continuous_val.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
  have hf_inj : Function.Injective f := fun y z h ↦
    Subtype.ext <| Subtype.ext <| Units.ext (congrArg Subtype.val h)
  rw [discreteTopology_iff_isOpen_singleton]
  intro y
  have hpre : f ⁻¹' {f y} = {y} := by
    ext z
    simp [hf_inj.eq_iff]
  rw [← hpre]
  exact (isOpen_discrete {f y}).preimage hf_cont

/-- The diagonal image of `𝒪_{K,S}ˣ` in `sIntegralIdeles K S` is closed. -/
theorem isClosed_sUnitSubgroup :
    IsClosed (sUnitSubgroup K S : Set (sIntegralIdeles K S)) := by
  rw [sUnitSubgroup_eq_comap]
  exact (IdeleGroup.isClosed_principalSubgroup K).preimage continuous_subtype_val

end sIntegralIdeles

/-- **The `S`-idele class group** `C_{K,S} := I_{K,S} / 𝒪_{K,S}ˣ`. -/
abbrev SIdeleClassGroup : Type _ :=
  sIntegralIdeles K S ⧸ sIntegralIdeles.sUnitSubgroup K S

namespace SIdeleClassGroup

/-- `SIdeleClassGroup K S` is commutative. -/
instance instCommGroup : CommGroup (SIdeleClassGroup K S) :=
  inferInstance

/-- `SIdeleClassGroup K S` is a topological group. -/
instance instIsTopologicalGroup : IsTopologicalGroup (SIdeleClassGroup K S) :=
  inferInstance

/-- `SIdeleClassGroup K S` is Hausdorff and regular. -/
instance instT3Space : T3Space (SIdeleClassGroup K S) := by
  let _ : IsClosed (sIntegralIdeles.sUnitSubgroup K S : Set (sIntegralIdeles K S)) :=
    sIntegralIdeles.isClosed_sUnitSubgroup K S
  infer_instance

/-- `SIdeleClassGroup K S` is locally compact. -/
instance instLocallyCompactSpace : LocallyCompactSpace (SIdeleClassGroup K S) :=
  inferInstance

end SIdeleClassGroup

/-- The canonical continuous homomorphism `C_{K,S} →ₜ* C_K` from the `S`-idele class group to
the full idele class group. -/
def sIdeleClassToIdeleClass : SIdeleClassGroup K S →ₜ* IdeleClassGroup (𝓞 K) K where
  toMonoidHom :=
    QuotientGroup.map (sIntegralIdeles.sUnitSubgroup K S)
      (IdeleGroup.principalSubgroup (𝓞 K) K) (sIntegralIdeles K S).subtype
      (sIntegralIdeles.sUnitSubgroup_eq_comap K S).le
  continuous_toFun :=
    (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr <|
      QuotientGroup.continuous_mk.comp continuous_subtype_val

@[simp]
theorem sIdeleClassToIdeleClass_mk (x : sIntegralIdeles K S) :
    sIdeleClassToIdeleClass K S (x : SIdeleClassGroup K S) =
      ((x : IdeleGroup (𝓞 K) K) : IdeleClassGroup (𝓞 K) K) :=
  (rfl)

/-- The canonical map `C_{K,S} → C_K` is injective. -/
theorem sIdeleClassToIdeleClass_injective :
    Function.Injective (sIdeleClassToIdeleClass K S) := by
  intro c₁ c₂ h
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective c₁
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective c₂
  rw [sIdeleClassToIdeleClass_mk, sIdeleClassToIdeleClass_mk, QuotientGroup.eq] at h
  rw [QuotientGroup.eq, sIntegralIdeles.sUnitSubgroup_eq_comap]
  exact h

/-- The canonical map `C_{K,S} → C_K` is an open embedding. -/
theorem isOpenEmbedding_sIdeleClassToIdeleClass :
    Topology.IsOpenEmbedding (sIdeleClassToIdeleClass K S) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (sIdeleClassToIdeleClass K S).continuous (sIdeleClassToIdeleClass_injective K S) ?_
  intro U hU
  have hcomp :
      (sIdeleClassToIdeleClass K S) '' U =
        (QuotientGroup.mk : IdeleGroup (𝓞 K) K → IdeleClassGroup (𝓞 K) K) ''
          ((Subtype.val : sIntegralIdeles K S → IdeleGroup (𝓞 K) K) ''
            ((QuotientGroup.mk : sIntegralIdeles K S → SIdeleClassGroup K S) ⁻¹' U)) := by
    ext c
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨d, hd, rfl⟩
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective d
      exact ⟨x.1, ⟨x, hd, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨(x : SIdeleClassGroup K S), hx, rfl⟩
  rw [hcomp]
  exact QuotientGroup.isOpenMap_coe _ <|
    (isOpen_sIntegralIdeles K S).isOpenMap_subtype_val _
      (hU.preimage QuotientGroup.continuous_mk)

/-- The canonical map `C_{K,S} → C_K` is a closed embedding. -/
theorem isClosedEmbedding_sIdeleClassToIdeleClass :
    Topology.IsClosedEmbedding (sIdeleClassToIdeleClass K S) where
  toIsEmbedding := (isOpenEmbedding_sIdeleClassToIdeleClass K S).isEmbedding
  isClosed_range :=
    Subgroup.isClosed_of_isOpen (sIdeleClassToIdeleClass K S).toMonoidHom.range
      (isOpenEmbedding_sIdeleClassToIdeleClass K S).isOpen_range

/-! ### The `S`-idelic norm on `C_{K,S}`, `C_{K,S}¹`, and compactness -/

/-- On an `S`-integral idele, the full idele norm equals the `S`-idelic norm of its projection to
`SIdeleGroup K S`. -/
theorem ideleNorm_eq_sIdeleNorm_toSIdeleGroup (x : sIntegralIdeles K S) :
    TauCeti.GlobalNumberFields.ideleNorm (x : IdeleGroup (𝓞 K) K) =
      sIdeleNorm K S (sIntegralIdelesToSIdeleGroup K S x) := by
  apply Units.ext
  apply NNReal.eq
  rw [TauCeti.GlobalNumberFields.coe_ideleNorm, coe_sIdeleNorm]
  refine congrArg₂ (· * ·) ?_ ?_
  · refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [localUnitsEquiv_sIntegralIdelesToSIdeleGroup_fst]
  · have hsupp :
        Function.mulSupport (fun v : HeightOneSpectrum (𝓞 K) ↦
          ‖(v.ideleFiniteCoord x.1 : v.adicCompletion K)‖) ⊆ (S : Set _) := by
      intro v hv
      by_contra hvS
      apply hv
      dsimp only
      have hval := mem_sIntegralIdeles_iff.mp x.2 v (Finset.mem_coe.not.mp hvS)
      rw [HeightOneSpectrum.coe_ideleFiniteCoord, FinitePlace.norm_def, hval, map_one,
        NNReal.coe_one]
    rw [finprod_eq_prod_of_mulSupport_subset _ (s := S) hsupp, ← Finset.prod_coe_sort (s := S)]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    rw [localUnitsEquiv_sIntegralIdelesToSIdeleGroup_snd]

/-- **Product formula on `𝒪_{K,S}ˣ`**: the `S`-idelic norm of any `S`-unit is `1`. -/
@[simp]
theorem sIdeleNorm_sUnitToSIdeleGroup (u : (S : Set (HeightOneSpectrum (𝓞 K))).unit K) :
    sIdeleNorm K S
      (sIntegralIdelesToSIdeleGroup K S (sIntegralIdeles.sUnitEmbedding K S u)) = 1 := by
  rw [← ideleNorm_eq_sIdeleNorm_toSIdeleGroup, sIntegralIdeles.coe_sUnitEmbedding]
  exact TauCeti.GlobalNumberFields.ideleNorm_unitEmbedding u.1

/-- The principal `S`-integral ideles lie in the kernel of the `S`-idelic norm on
`sIntegralIdeles K S`. -/
theorem sUnitSubgroup_le_ker_sIdeleNorm :
    sIntegralIdeles.sUnitSubgroup K S ≤
      ((sIdeleNorm K S).comp (sIntegralIdelesToSIdeleGroup K S).toMonoidHom).ker := by
  rintro _ ⟨u, rfl⟩
  exact sIdeleNorm_sUnitToSIdeleGroup K S u

/-- **The `S`-idelic norm on the `S`-idele class group** `C_{K,S} →* ℝ≥0ˣ`, obtained by
descending `sIdeleNorm K S` along the quotient by `𝒪_{K,S}ˣ`. -/
def sIdeleClassNorm : SIdeleClassGroup K S →* ℝ≥0ˣ :=
  QuotientGroup.lift _
    ((sIdeleNorm K S).comp (sIntegralIdelesToSIdeleGroup K S).toMonoidHom)
    (sUnitSubgroup_le_ker_sIdeleNorm K S)

@[simp]
theorem sIdeleClassNorm_mk (x : sIntegralIdeles K S) :
    sIdeleClassNorm K S (x : SIdeleClassGroup K S) =
      sIdeleNorm K S (sIntegralIdelesToSIdeleGroup K S x) :=
  QuotientGroup.lift_mk _ _ x

/-- The `S`-idelic norm on `C_{K,S}` agrees with the full idele class norm via the canonical
embedding `C_{K,S} ↪ C_K`. -/
theorem sIdeleClassNorm_eq_ideleClassNorm_comp (c : SIdeleClassGroup K S) :
    sIdeleClassNorm K S c =
      TauCeti.GlobalNumberFields.ideleClassNorm (sIdeleClassToIdeleClass K S c) := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective c
  rw [sIdeleClassNorm_mk, sIdeleClassToIdeleClass_mk,
    TauCeti.GlobalNumberFields.ideleClassNorm_mk, ideleNorm_eq_sIdeleNorm_toSIdeleGroup]

/-- Uniqueness of the descended `S`-idelic norm on `C_{K,S}`. -/
theorem sIdeleClassNorm_unique {f : SIdeleClassGroup K S →* ℝ≥0ˣ}
    (hf : ∀ x : sIntegralIdeles K S,
      f (x : SIdeleClassGroup K S) = sIdeleNorm K S (sIntegralIdelesToSIdeleGroup K S x)) :
    f = sIdeleClassNorm K S := by
  refine MonoidHom.ext fun c ↦ ?_
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective c
  rw [hf, sIdeleClassNorm_mk]

/-- The `S`-idelic norm on `C_{K,S}` is continuous. -/
@[continuity, fun_prop]
theorem continuous_sIdeleClassNorm : Continuous (sIdeleClassNorm K S) :=
  (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr <|
    (continuous_sIdeleNorm K S).comp (sIntegralIdelesToSIdeleGroup K S).continuous

/-- The continuous homomorphic section of `sIdeleClassNorm K S` at an infinite place `w`. -/
def sIdeleClassNormSection (w : InfinitePlace K) : ℝ≥0ˣ →ₜ* SIdeleClassGroup K S where
  toMonoidHom :=
    (QuotientGroup.mk' (sIntegralIdeles.sUnitSubgroup K S)).comp <|
      (TauCeti.GlobalNumberFields.ideleNormSection K w).toMonoidHom.codRestrict
        (sIntegralIdeles K S) fun t ↦ by
          rw [mem_sIntegralIdeles_iff]
          intro v _
          rw [← HeightOneSpectrum.coe_ideleFiniteCoord]
          change Valued.v
            (v.ideleFiniteCoord (TauCeti.GlobalNumberFields.ideleNormSection K w t) :
              v.adicCompletion K) = 1
          rw [TauCeti.GlobalNumberFields.ideleNormSection_apply,
            HeightOneSpectrum.ideleFiniteCoord_ofCompletion, Units.val_one, map_one]
  continuous_toFun :=
    QuotientGroup.continuous_mk.comp <|
      (TauCeti.GlobalNumberFields.ideleNormSection K w).continuous.subtype_mk _

@[simp]
theorem sIdeleClassToIdeleClass_sIdeleClassNormSection (w : InfinitePlace K) (t : ℝ≥0ˣ) :
    sIdeleClassToIdeleClass K S (sIdeleClassNormSection K S w t) =
      TauCeti.GlobalNumberFields.ideleClassNormSection K w t := by
  rw [TauCeti.GlobalNumberFields.ideleClassNormSection_apply]
  rfl

@[simp]
theorem sIdeleClassNorm_sIdeleClassNormSection (w : InfinitePlace K) (t : ℝ≥0ˣ) :
    sIdeleClassNorm K S (sIdeleClassNormSection K S w t) = t := by
  rw [sIdeleClassNorm_eq_ideleClassNorm_comp, sIdeleClassToIdeleClass_sIdeleClassNormSection,
    TauCeti.GlobalNumberFields.ideleClassNorm_ideleClassNormSection]

/-- The `S`-idelic norm on `C_{K,S}` is surjective onto `ℝ≥0ˣ`. -/
theorem sIdeleClassNorm_surjective : Function.Surjective (sIdeleClassNorm K S) := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  exact Function.RightInverse.surjective (sIdeleClassNorm_sIdeleClassNormSection K S w)

/-- The `S`-idelic norm on `C_{K,S}` is an open quotient map onto `ℝ≥0ˣ`. -/
theorem isOpenQuotientMap_sIdeleClassNorm : IsOpenQuotientMap (sIdeleClassNorm K S) := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  exact MonoidHom.isOpenQuotientMap_of_isQuotientMap <|
    .of_inverse (sIdeleClassNormSection K S w).continuous (continuous_sIdeleClassNorm K S)
      (sIdeleClassNorm_sIdeleClassNormSection K S w)

namespace SIdeleClassGroup

/-- **The norm-one `S`-idele class group** `C_{K,S}¹`: the kernel of `sIdeleClassNorm K S`. -/
def normOne : Subgroup (SIdeleClassGroup K S) :=
  (sIdeleClassNorm K S).ker

variable {K S} in
@[simp]
theorem mem_normOne_iff {c : SIdeleClassGroup K S} :
    c ∈ normOne K S ↔ sIdeleClassNorm K S c = 1 :=
  MonoidHom.mem_ker

variable {K S} in
theorem mk_mem_normOne_iff {x : sIntegralIdeles K S} :
    (x : SIdeleClassGroup K S) ∈ normOne K S ↔
      sIdeleNorm K S (sIntegralIdelesToSIdeleGroup K S x) = 1 := by
  rw [mem_normOne_iff, sIdeleClassNorm_mk]

/-- The norm-one `S`-idele class group is closed in `SIdeleClassGroup K S`. -/
theorem isClosed_normOne : IsClosed (normOne K S : Set (SIdeleClassGroup K S)) :=
  isClosed_singleton.preimage (continuous_sIdeleClassNorm K S)

end SIdeleClassGroup

/-- **Splitting of the `S`-idele class group**: fixing an infinite place `w` yields a topological
group isomorphism `C_{K,S} ≃ₜ* C_{K,S}¹ × ℝ≥0ˣ`. -/
def sIdeleClassGroupNormOneProdEquiv (w : InfinitePlace K) :
    SIdeleClassGroup K S ≃ₜ* SIdeleClassGroup.normOne K S × ℝ≥0ˣ :=
  let f : SIdeleClassGroup K S →ₜ* ℝ≥0ˣ :=
    .mk (sIdeleClassNorm K S) (continuous_sIdeleClassNorm K S)
  have hs : Function.RightInverse (sIdeleClassNormSection K S w) f :=
    sIdeleClassNorm_sIdeleClassNormSection K S w
  have hN (c : SIdeleClassGroup K S) : c ∈ SIdeleClassGroup.normOne K S ↔ f c = 1 :=
    SIdeleClassGroup.mem_normOne_iff
  ContinuousMulEquiv.kerProdOfRightInverse (G := SIdeleClassGroup K S) (H := ℝ≥0ˣ) f
    (sIdeleClassNormSection K S w) hs hN

@[simp]
theorem coe_sIdeleClassGroupNormOneProdEquiv_fst (w : InfinitePlace K)
    (c : SIdeleClassGroup K S) :
    ((sIdeleClassGroupNormOneProdEquiv K S w c).1 : SIdeleClassGroup K S) =
      c * (sIdeleClassNormSection K S w (sIdeleClassNorm K S c))⁻¹ := by
  rw [sIdeleClassGroupNormOneProdEquiv, ContinuousMulEquiv.coe_kerProdOfRightInverse_apply_fst]
  rfl

@[simp]
theorem sIdeleClassGroupNormOneProdEquiv_snd (w : InfinitePlace K)
    (c : SIdeleClassGroup K S) :
    (sIdeleClassGroupNormOneProdEquiv K S w c).2 = sIdeleClassNorm K S c := by
  rw [sIdeleClassGroupNormOneProdEquiv, ContinuousMulEquiv.kerProdOfRightInverse_apply_snd]
  rfl

@[simp]
theorem sIdeleClassGroupNormOneProdEquiv_symm_apply (w : InfinitePlace K)
    (p : SIdeleClassGroup.normOne K S × ℝ≥0ˣ) :
    (sIdeleClassGroupNormOneProdEquiv K S w).symm p =
      p.1 * sIdeleClassNormSection K S w p.2 := by
  rw [sIdeleClassGroupNormOneProdEquiv, ContinuousMulEquiv.kerProdOfRightInverse_symm_apply]

/-! ### Quotient descriptions of `C_{K,S}¹` -/

/-- The norm-one `S`-integral ideles `I_{K,S}¹`: the kernel of the `S`-idelic norm on
`sIntegralIdeles K S`. -/
def sIntegralIdelesNormOne : Subgroup (sIntegralIdeles K S) :=
  ((sIdeleNorm K S).comp (sIntegralIdelesToSIdeleGroup K S).toMonoidHom).ker

variable {K S} in
@[simp]
theorem mem_sIntegralIdelesNormOne_iff {x : sIntegralIdeles K S} :
    x ∈ sIntegralIdelesNormOne K S ↔ sIdeleNorm K S (sIntegralIdelesToSIdeleGroup K S x) = 1 :=
  MonoidHom.mem_ker

/-- The diagonal subgroup of `S`-units `𝒪_{K,S}ˣ` viewed inside `sIntegralIdelesNormOne K S`. -/
def sIntegralIdelesNormOneSUnitSubgroup : Subgroup (sIntegralIdelesNormOne K S) :=
  (sIntegralIdeles.sUnitSubgroup K S).subgroupOf (sIntegralIdelesNormOne K S)

variable {K S} in
@[simp]
theorem mem_sIntegralIdelesNormOneSUnitSubgroup_iff {x : sIntegralIdelesNormOne K S} :
    x ∈ sIntegralIdelesNormOneSUnitSubgroup K S ↔ x.1 ∈ sIntegralIdeles.sUnitSubgroup K S :=
  Iff.rfl

/-- The quotient projection from `sIntegralIdelesNormOne K S` onto
`SIdeleClassGroup.normOne K S`. -/
private def sIntegralIdelesNormOneToNormOne :
    sIntegralIdelesNormOne K S →* SIdeleClassGroup.normOne K S :=
  ((QuotientGroup.mk' (sIntegralIdeles.sUnitSubgroup K S)).comp
      (sIntegralIdelesNormOne K S).subtype).codRestrict
    (SIdeleClassGroup.normOne K S) fun x ↦
      SIdeleClassGroup.mk_mem_normOne_iff.mpr x.2

private lemma continuous_sIntegralIdelesNormOneToNormOne :
    Continuous (sIntegralIdelesNormOneToNormOne K S) :=
  (QuotientGroup.continuous_mk.comp continuous_subtype_val).subtype_mk _

private lemma surjective_sIntegralIdelesNormOneToNormOne :
    Function.Surjective (sIntegralIdelesNormOneToNormOne K S) := by
  rintro ⟨c, hc⟩
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective c
  exact ⟨⟨x, SIdeleClassGroup.mk_mem_normOne_iff.mp hc⟩, rfl⟩

private lemma isOpenMap_sIntegralIdelesNormOneToNormOne :
    IsOpenMap (sIntegralIdelesNormOneToNormOne K S) := by
  intro U hU
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hU
  have himg :
      (sIntegralIdelesNormOneToNormOne K S) ''
          ((Subtype.val : sIntegralIdelesNormOne K S → sIntegralIdeles K S) ⁻¹' V) =
        (Subtype.val : SIdeleClassGroup.normOne K S → SIdeleClassGroup K S) ⁻¹'
          ((QuotientGroup.mk : sIntegralIdeles K S → SIdeleClassGroup K S) '' V) := by
    ext ⟨c, hc⟩
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨x, hxV, hxc⟩
      exact ⟨x.1, hxV, congrArg Subtype.val hxc⟩
    · rintro ⟨x, hxV, rfl⟩
      exact ⟨⟨x, SIdeleClassGroup.mk_mem_normOne_iff.mp hc⟩, hxV, rfl⟩
  rw [himg]
  exact (QuotientGroup.isOpenMap_coe _ hV).preimage continuous_subtype_val

private lemma ker_sIntegralIdelesNormOneToNormOne :
    (sIntegralIdelesNormOneToNormOne K S).ker = sIntegralIdelesNormOneSUnitSubgroup K S := by
  ext x
  rw [MonoidHom.mem_ker, ← Subtype.coe_inj, Subgroup.coe_one,
    mem_sIntegralIdelesNormOneSUnitSubgroup_iff]
  exact QuotientGroup.eq_one_iff x.1

/-- **Canonical topological group isomorphism** `I_{K,S}¹ / 𝒪_{K,S}ˣ ≃ₜ* C_{K,S}¹`. -/
def sIntegralIdelesNormOneQuotientEquiv :
    sIntegralIdelesNormOne K S ⧸ sIntegralIdelesNormOneSUnitSubgroup K S ≃ₜ*
      SIdeleClassGroup.normOne K S :=
  ((ContinuousMulEquiv.refl _).quotientCongr _ _
      (Subgroup.ext fun x ↦ by
        simp [ker_sIntegralIdelesNormOneToNormOne])).trans <|
    ContinuousMulEquiv.quotientKerEquivOfSurjective
      (sIntegralIdelesNormOneToNormOne K S)
      ((isOpenMap_sIntegralIdelesNormOneToNormOne K S).isStrictMap
        (continuous_sIntegralIdelesNormOneToNormOne K S))
      (surjective_sIntegralIdelesNormOneToNormOne K S)

@[simp]
theorem coe_sIntegralIdelesNormOneQuotientEquiv_mk (x : sIntegralIdelesNormOne K S) :
    ((sIntegralIdelesNormOneQuotientEquiv K S
        (x : sIntegralIdelesNormOne K S ⧸ sIntegralIdelesNormOneSUnitSubgroup K S) :
        SIdeleClassGroup.normOne K S) : SIdeleClassGroup K S) =
      (x.1 : SIdeleClassGroup K S) := by
  rw [sIntegralIdelesNormOneQuotientEquiv, ContinuousMulEquiv.trans_apply,
    ContinuousMulEquiv.quotientCongr_mk,
    ContinuousMulEquiv.quotientKerEquivOfSurjective_apply_mk, ContinuousMulEquiv.refl_apply]
  rfl

/-- **Topological product decomposition of the norm-one `S`-integral ideles**:
`I_{K,S}¹ ≃ₜ* GL₁(A_{K,S})¹ × ∏_{v ∉ S} 𝒪_vˣ`. -/
def sIntegralIdelesNormOneEquiv :
    sIntegralIdelesNormOne K S ≃ₜ*
      SIdeleGroup.normOne K S ×
        ((v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S}) →
          (Submonoid.ofClass (v.1.adicCompletionIntegers K)).units) where
  toFun x :=
    (⟨(sIntegralIdelesEquiv K S x.1).1,
        SIdeleGroup.mem_normOne_iff.mpr (mem_sIntegralIdelesNormOne_iff.mp x.2)⟩,
      (sIntegralIdelesEquiv K S x.1).2)
  invFun p :=
    ⟨(sIntegralIdelesEquiv K S).symm (p.1.1, p.2),
      mem_sIntegralIdelesNormOne_iff.mpr <|
        (congrArg (sIdeleNorm K S)
          (sIntegralIdelesToSIdeleGroup_symm_sIntegralIdelesEquiv K S (p.1.1, p.2))).trans
          (SIdeleGroup.mem_normOne_iff.mp p.1.2)⟩
  left_inv x := Subtype.ext ((sIntegralIdelesEquiv K S).symm_apply_apply x.1)
  right_inv p := by
    have h := (sIntegralIdelesEquiv K S).apply_symm_apply (p.1.1, p.2)
    refine Prod.ext (Subtype.ext ?_) ?_
    · exact congrArg (Prod.fst (α := SIdeleGroup K S)) h
    · exact congrArg (Prod.snd (α := SIdeleGroup K S)) h
  map_mul' x y := by
    have h := map_mul (sIntegralIdelesEquiv K S) x.1 y.1
    refine Prod.ext (Subtype.ext ?_) ?_
    · exact congrArg (Prod.fst (α := SIdeleGroup K S)) h
    · exact congrArg (Prod.snd (α := SIdeleGroup K S)) h
  continuous_toFun :=
    ((continuous_fst.comp
        ((sIntegralIdelesEquiv K S).continuous.comp continuous_subtype_val)).subtype_mk _).prodMk
      (continuous_snd.comp ((sIntegralIdelesEquiv K S).continuous.comp continuous_subtype_val))
  continuous_invFun :=
    ((sIntegralIdelesEquiv K S).symm.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).subtype_mk _

@[simp]
theorem coe_sIntegralIdelesNormOneEquiv_fst (x : sIntegralIdelesNormOne K S) :
    ((sIntegralIdelesNormOneEquiv K S x).1 : SIdeleGroup K S) =
      sIntegralIdelesToSIdeleGroup K S x.1 :=
  (rfl)

@[simp]
theorem sIntegralIdelesNormOneEquiv_snd (x : sIntegralIdelesNormOne K S) :
    (sIntegralIdelesNormOneEquiv K S x).2 = (sIntegralIdelesEquiv K S x.1).2 :=
  (rfl)

/-- The diagonal embedding of the `S`-units `𝒪_{K,S}ˣ` into
`GL₁(A_{K,S})¹ × ∏_{v ∉ S} 𝒪_vˣ`. -/
def sUnitNormOneProdEmbedding :
    ((S : Set (HeightOneSpectrum (𝓞 K))).unit K) →*
      SIdeleGroup.normOne K S ×
        ((v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S}) →
          (Submonoid.ofClass (v.1.adicCompletionIntegers K)).units) :=
  (sIntegralIdelesNormOneEquiv K S).toMulEquiv.toMonoidHom.comp <|
    (sIntegralIdeles.sUnitEmbedding K S).codRestrict (sIntegralIdelesNormOne K S) fun u ↦
      mem_sIntegralIdelesNormOne_iff.mpr (sIdeleNorm_sUnitToSIdeleGroup K S u)

/-- The diagonal image of `𝒪_{K,S}ˣ` inside `GL₁(A_{K,S})¹ × ∏_{v ∉ S} 𝒪_vˣ`. -/
def sUnitNormOneProdSubgroup :
    Subgroup
      (SIdeleGroup.normOne K S ×
        ((v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S}) →
          (Submonoid.ofClass (v.1.adicCompletionIntegers K)).units)) :=
  (sUnitNormOneProdEmbedding K S).range

private lemma map_sUnitNormOneProdSubgroup_symm :
    (sUnitNormOneProdSubgroup K S).map
        (sIntegralIdelesNormOneEquiv K S).symm.toMulEquiv.toMonoidHom =
      sIntegralIdelesNormOneSUnitSubgroup K S := by
  ext x
  simp only [sUnitNormOneProdSubgroup, sUnitNormOneProdEmbedding, Subgroup.mem_map,
    MonoidHom.mem_range, mem_sIntegralIdelesNormOneSUnitSubgroup_iff,
    sIntegralIdeles.sUnitSubgroup]
  constructor
  · rintro ⟨_, ⟨u, rfl⟩, hux⟩
    refine ⟨u, ?_⟩
    have h :
        (⟨sIntegralIdeles.sUnitEmbedding K S u,
            mem_sIntegralIdelesNormOne_iff.mpr (sIdeleNorm_sUnitToSIdeleGroup K S u)⟩ :
          sIntegralIdelesNormOne K S) = x := by
      simpa using hux
    exact congrArg Subtype.val h
  · rintro ⟨u, hu⟩
    refine ⟨sIntegralIdelesNormOneEquiv K S x, ⟨u, ?_⟩, ?_⟩
    · apply congrArg (sIntegralIdelesNormOneEquiv K S)
      exact Subtype.ext hu
    · exact (sIntegralIdelesNormOneEquiv K S).symm_apply_apply x

namespace SIdeleClassGroup

/-- **Canonical topological group isomorphism**
`(GL₁(A_{K,S})¹ × ∏_{v ∉ S} 𝒪_vˣ) / 𝒪_{K,S}ˣ ≃ₜ* C_{K,S}¹`. -/
def normOneEquivQuotient :
    (SIdeleGroup.normOne K S ×
        ((v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S}) →
          (Submonoid.ofClass (v.1.adicCompletionIntegers K)).units)) ⧸
      sUnitNormOneProdSubgroup K S ≃ₜ* SIdeleClassGroup.normOne K S :=
  ((sIntegralIdelesNormOneEquiv K S).symm.quotientCongr
      (sUnitNormOneProdSubgroup K S) (sIntegralIdelesNormOneSUnitSubgroup K S)
      (map_sUnitNormOneProdSubgroup_symm K S)).trans
    (sIntegralIdelesNormOneQuotientEquiv K S)

@[simp]
theorem coe_normOneEquivQuotient_mk
    (p : SIdeleGroup.normOne K S ×
      ((v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S}) →
        (Submonoid.ofClass (v.1.adicCompletionIntegers K)).units)) :
    ((normOneEquivQuotient K S
        (p : (SIdeleGroup.normOne K S ×
            ((v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S}) →
              (Submonoid.ofClass (v.1.adicCompletionIntegers K)).units)) ⧸
          sUnitNormOneProdSubgroup K S) :
        SIdeleClassGroup.normOne K S) : SIdeleClassGroup K S) =
      (((sIntegralIdelesNormOneEquiv K S).symm p).1 : SIdeleClassGroup K S) := by
  rw [normOneEquivQuotient, ContinuousMulEquiv.trans_apply, ContinuousMulEquiv.quotientCongr_mk,
    coe_sIntegralIdelesNormOneQuotientEquiv_mk]

/-! ### Compactness and Hausdorffness of `C_{K,S}¹` -/

/-- **The norm-one `S`-idele class group `C_{K,S}¹` is compact** as a subset of `C_{K,S}`. -/
theorem isCompact_normOne : IsCompact (normOne K S : Set (SIdeleClassGroup K S)) := by
  have hpre : (normOne K S : Set (SIdeleClassGroup K S)) =
      (sIdeleClassToIdeleClass K S) ⁻¹'
        (TauCeti.GlobalNumberFields.IdeleClassGroup.normOne K :
          Set (IdeleClassGroup (𝓞 K) K)) := by
    ext c
    simp [sIdeleClassNorm_eq_ideleClassNorm_comp]
  rw [hpre]
  exact (isClosedEmbedding_sIdeleClassToIdeleClass K S).isCompact_preimage
    (TauCeti.GlobalNumberFields.IdeleClassGroup.isCompact_normOne K)

/-- **The norm-one `S`-idele class group `C_{K,S}¹` is a compact space.** -/
instance compactSpace_normOne : CompactSpace (normOne K S) :=
  isCompact_iff_compactSpace.mp (isCompact_normOne K S)

/-- **The norm-one `S`-idele class group `C_{K,S}¹` is Hausdorff.** -/
instance t2Space_normOne : T2Space (normOne K S) :=
  inferInstance

end SIdeleClassGroup

end NumberField
