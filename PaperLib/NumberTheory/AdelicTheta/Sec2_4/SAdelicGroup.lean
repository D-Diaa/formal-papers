module

public import Mathlib.NumberTheory.NumberField.AdeleRing
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Basic
public import TauCeti.NumberTheory.NumberField.Global.Adeles.LocallyCompact
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Basic
public import TauCeti.NumberTheory.NumberField.Global.Ideles.LocallyCompact
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Basic
public import TauCeti.NumberTheory.NumberField.Global.Places.Basic
public import TauCeti.NumberTheory.NumberField.SUnits.LogEmbedding
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.KerProdEquiv

import Mathlib.Analysis.Normed.Field.ProperSpace
import Mathlib.Topology.Algebra.OpenSubgroup
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import TauCeti.NumberTheory.NumberField.SUnits.Lattice
import TauCeti.Topology.Algebra.Group.Subgroup
import TauCeti.Topology.Algebra.Group.Units

/-!
# The S-Adele Ring, S-Idele Group, and S-Idele Class Group

For a number field `F` and a finite set `S` of finite places of `F` (height-one primes of `𝓞 F`),
this file develops the `S`-adele ring `𝔸_{F,S}`, the `S`-idele group `GL₁(𝔸_{F,S})`, the
`S`-idelic norm `|·|_{F,S}`, and the `S`-idele class group `J_{F,S} = GL₁(𝔸_{F,S}) / O_{F,S}ˣ`
together with its compact Hausdorff norm-one subgroup `J_{F,S}¹`.

## Main definitions

* `NumberField.AdelicTheta.SUnitDecay.finitePlaces`: the finite places extracted from a finite set
  of places `S : Finset (TauCeti.GlobalNumberFields.Place F)`.
* `NumberField.AdelicTheta.SUnitDecay.SFiniteAdeleRing`,
  `NumberField.AdelicTheta.SUnitDecay.SAdeleRing`: the finite `S`-adele ring `∏_{v ∈ S} F_v` (with
  diagonal embedding `sFiniteAdeleAlgebraMap`) and the `S`-adele ring
  `𝔸_{F,S} = F_∞ × ∏_{v ∈ S} F_v`, with diagonal embedding `sAdeleRingAlgebraMap` and continuous
  projection `sAdeleRingProj : 𝔸[F] →+* 𝔸_{F,S}`.
* `NumberField.AdelicTheta.SUnitDecay.SIdeleGroup`: the `S`-idele group
  `GL₁(𝔸_{F,S}) = (𝔸_{F,S})ˣ`, with archimedean/finite projections `sIdeleInfinitePart` and
  `sIdeleFinitePart`, placewise coordinate homomorphisms `sIdeleInfiniteCoord` and
  `sIdeleFiniteCoord`, local-units product decomposition `sIdeleLocalUnitsEquiv` (with
  `sIdeleOfLocalUnits` and `sIdeleOfInfiniteCoord`), continuous projection `sIdeleProj` and section
  `ofSIdele` relating it to the full idele group, and the diagonal embedding `sUnitEmbedding` of
  the `S`-units `O_{F,S}ˣ` with image `sUnitSubgroup`.
* `NumberField.AdelicTheta.SUnitDecay.sIdeleNorm`: the continuous `S`-idelic norm
  `|·|_{F,S} : GL₁(𝔸_{F,S}) →ₜ* ℝ≥0ˣ`, its norm-one subgroup `sIdeleNormOne`, its continuous
  section `sIdeleNormSection` at an infinite place `w`, and the splitting
  `sIdeleNormProdEquivOfSection` for any continuous homomorphic section.
* `NumberField.AdelicTheta.SUnitDecay.SIdeleClassGroup`: the `S`-idele class group
  `J_{F,S} = GL₁(𝔸_{F,S}) / O_{F,S}ˣ`, its descended norm `sIdeleClassNorm`, its norm-one subgroup
  `sIdeleClassNormOne`, its continuous section `sIdeleClassNormSection`, and its splitting
  `sIdeleClassNormProdEquivOfSection`.

## Main results

* `NumberField.AdelicTheta.SUnitDecay.sAdeleRingAlgebraMap_injective`: the diagonal embedding
  `F →+* 𝔸_{F,S}` is injective.
* `NumberField.AdelicTheta.SUnitDecay.locallyCompactSpace_sFiniteAdeleRing`,
  `NumberField.AdelicTheta.SUnitDecay.secondCountableTopology_sFiniteAdeleRing`,
  `NumberField.AdelicTheta.SUnitDecay.secondCountableTopology_infiniteAdeleRing`,
  `NumberField.AdelicTheta.SUnitDecay.locallyCompactSpace_sAdeleRing`,
  `NumberField.AdelicTheta.SUnitDecay.secondCountableTopology_sAdeleRing`,
  `NumberField.AdelicTheta.SUnitDecay.locallyCompactSpace_sIdeleGroup`,
  `NumberField.AdelicTheta.SUnitDecay.secondCountableTopology_sIdeleGroup`: local compactness and
  second countability of `𝔸_{F,S}`, its archimedean/finite factors, and `GL₁(𝔸_{F,S})`.
* `NumberField.AdelicTheta.SUnitDecay.sUnitEmbedding_injective`,
  `NumberField.AdelicTheta.SUnitDecay.isClosed_sUnitSubgroup`: the `S`-units embed as a closed
  discrete subgroup of `GL₁(𝔸_{F,S})`.
* `NumberField.AdelicTheta.SUnitDecay.sIdeleNorm_sUnitEmbedding`,
  `NumberField.AdelicTheta.SUnitDecay.log_sIdeleNorm`: the `S`-unit product formula and logarithmic
  expansion for the `S`-idelic norm.
* `NumberField.AdelicTheta.SUnitDecay.isCompact_sIdeleClassNormOne`,
  `NumberField.AdelicTheta.SUnitDecay.compactSpace_sIdeleClassNormOne`: the norm-one `S`-idele
  class group `J_{F,S}¹` is compact, proved via the cocompactness of the `S`-unit lattice.

## References

* J. T. Tate, *Fourier analysis in number fields, and Hecke's zeta-functions*, 1950 (reprinted in
  *Algebraic Number Theory*, eds. J. W. S. Cassels and A. Fröhlich, Academic Press, 1967).
* A. Weil, *Basic Number Theory*, Grundlehren der mathematischen Wissenschaften 144,
  Springer-Verlag, Berlin, 1967.
* D. Ramakrishnan and R. J. Valenza, *Fourier Analysis on Number Fields*, Graduate Texts in
  Mathematics 186, Springer, New York, 1999.
-/

public section
noncomputable section

open Finset IsDedekindDomain NumberField NumberField.InfinitePlace
open scoped NNReal Topology

namespace NumberField.AdelicTheta.SUnitDecay

variable {F : Type*} [Field F] [NumberField F]

/-! ### Finite places extracted from a finite set of places -/

section Places

/-- The finite set `S_f := Σ_{F,f} ∩ S` of all finite places contained in a finite set `S` of
places of a number field `F`. -/
def finitePlaces (S : Finset (TauCeti.GlobalNumberFields.Place F)) :
    Finset (HeightOneSpectrum (𝓞 F)) :=
  S.preimage Sum.inl (fun _ _ _ _ h ↦ Sum.inl.inj h)

omit [NumberField F] in
/-- Defining formula for `finitePlaces`. -/
theorem finitePlaces_def (S : Finset (TauCeti.GlobalNumberFields.Place F)) :
    finitePlaces S = S.preimage Sum.inl (fun _ _ _ _ h ↦ Sum.inl.inj h) :=
  (rfl)

omit [NumberField F] in
/-- A finite place `v` lies in `finitePlaces S` iff `Sum.inl v ∈ S`. -/
@[simp, grind =]
theorem mem_finitePlaces_iff {S : Finset (TauCeti.GlobalNumberFields.Place F)}
    {v : HeightOneSpectrum (𝓞 F)} :
    v ∈ finitePlaces S ↔ (Sum.inl v : TauCeti.GlobalNumberFields.Place F) ∈ S :=
  Finset.mem_preimage

end Places

/-! ### The S-adele ring -/

section SAdeleRing

variable (F) in
/-- The finite `S`-adele ring `𝔸_{F,S_f} = ∏_{v ∈ S} F_v` for a finite set `S` of finite
places of `F`. -/
abbrev SFiniteAdeleRing (S : Finset (HeightOneSpectrum (𝓞 F))) : Type _ :=
  ∀ v : S, v.1.adicCompletion F

variable (F) in
/-- The `S`-adele ring `𝔸_{F,S} = F_∞ × ∏_{v ∈ S} F_v` for a number field `F` and a finite set `S`
of finite places of `F`. -/
abbrev SAdeleRing (S : Finset (HeightOneSpectrum (𝓞 F))) : Type _ :=
  InfiniteAdeleRing F × SFiniteAdeleRing F S

variable (F) (S : Finset (HeightOneSpectrum (𝓞 F))) in
/-- The diagonal embedding `F →+* ∏_{v ∈ S} F_v` into the finite `S`-adele ring. -/
def sFiniteAdeleAlgebraMap : F →+* SFiniteAdeleRing F S :=
  RingHom.pi fun v : S ↦ algebraMap F (v.1.adicCompletion F)

variable (F) (S : Finset (HeightOneSpectrum (𝓞 F))) in
/-- Evaluation of `sFiniteAdeleAlgebraMap` at a finite place `v ∈ S`. -/
@[simp, grind =]
theorem sFiniteAdeleAlgebraMap_apply (x : F) (v : S) :
    sFiniteAdeleAlgebraMap F S x v = algebraMap F (v.1.adicCompletion F) x :=
  (rfl)

/-- The diagonal embedding `F →+* 𝔸_{F,S}` into the `S`-adele ring. -/
def sAdeleRingAlgebraMap {S : Finset (HeightOneSpectrum (𝓞 F))} : F →+* SAdeleRing F S :=
  RingHom.prod (algebraMap F (InfiniteAdeleRing F)) (sFiniteAdeleAlgebraMap F S)

@[simp]
theorem sAdeleRingAlgebraMap_fst (S : Finset (HeightOneSpectrum (𝓞 F))) (x : F) :
    (sAdeleRingAlgebraMap (F := F) (S := S) x).1 = algebraMap F (InfiniteAdeleRing F) x :=
  (rfl)

@[simp]
theorem sAdeleRingAlgebraMap_snd (S : Finset (HeightOneSpectrum (𝓞 F))) (x : F) (v : S) :
    (sAdeleRingAlgebraMap (F := F) (S := S) x).2 v =
      algebraMap F (v.1.adicCompletion F) x :=
  (rfl)

/-- The diagonal embedding `F →+* 𝔸_{F,S}` is injective for any number field `F`. -/
theorem sAdeleRingAlgebraMap_injective (S : Finset (HeightOneSpectrum (𝓞 F))) :
    Function.Injective (sAdeleRingAlgebraMap (F := F) (S := S)) := by
  intro x y h
  exact (algebraMap F (InfiniteAdeleRing F)).injective (congrArg Prod.fst h)

/-- The canonical projection from the full adele ring `𝔸_F` onto the `S`-adele ring `𝔸_{F,S}`. -/
def sAdeleRingProj {S : Finset (HeightOneSpectrum (𝓞 F))} :
    AdeleRing (𝓞 F) F →+* SAdeleRing F S where
  toFun a := (a.1, fun v : S ↦ a.2 v.1)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp]
theorem sAdeleRingProj_fst (S : Finset (HeightOneSpectrum (𝓞 F))) (a : AdeleRing (𝓞 F) F) :
    (sAdeleRingProj (S := S) a).1 = a.1 :=
  (rfl)

@[simp]
theorem sAdeleRingProj_snd (S : Finset (HeightOneSpectrum (𝓞 F))) (a : AdeleRing (𝓞 F) F)
    (v : S) :
    (sAdeleRingProj (S := S) a).2 v = a.2 v.1 :=
  (rfl)

/-- The projection `𝔸_F → 𝔸_{F,S}` is continuous. -/
@[continuity, fun_prop]
theorem continuous_sAdeleRingProj (S : Finset (HeightOneSpectrum (𝓞 F))) :
    Continuous (sAdeleRingProj (F := F) (S := S)) :=
  continuous_fst.prodMk
    (continuous_pi fun v : S ↦ (RestrictedProduct.continuous_eval v.1).comp continuous_snd)

/-- The projection `𝔸_F → 𝔸_{F,S}` intertwines the diagonal embeddings of `F`. -/
@[simp]
theorem sAdeleRingProj_algebraMap (S : Finset (HeightOneSpectrum (𝓞 F))) (x : F) :
    sAdeleRingProj (S := S) (algebraMap F (AdeleRing (𝓞 F) F) x) =
      sAdeleRingAlgebraMap (F := F) (S := S) x := by
  ext <;> rfl

/-- The infinite adele ring of a number field is second countable. -/
scoped instance instSecondCountableTopologyInfiniteAdeleRing :
    SecondCountableTopology (InfiniteAdeleRing F) :=
  (InfiniteAdeleRing.homeomorphMixedSpace F).secondCountableTopology

/-- Each finite adic completion `F_v` of a number field is second countable. -/
scoped instance instSecondCountableTopologyAdicCompletion (v : HeightOneSpectrum (𝓞 F)) :
    SecondCountableTopology (v.adicCompletion F) :=
  TauCeti.instSecondCountableTopologyOfIsNonarchimedeanLocalField

end SAdeleRing

/-! ### The S-idele group -/

section SIdeleGroup

variable (F) in
/-- The `S`-idele group `GL₁(𝔸_{F,S}) = (𝔸_{F,S})ˣ`. -/
abbrev SIdeleGroup (S : Finset (HeightOneSpectrum (𝓞 F))) : Type _ :=
  (SAdeleRing F S)ˣ

/-- The `S`-idele group is second countable, as it embeds in `𝔸_{F,S} × 𝔸_{F,S}ᵐᵒᵖ`. -/
scoped instance instSecondCountableTopologySIdeleGroup (S : Finset (HeightOneSpectrum (𝓞 F))) :
    SecondCountableTopology (SIdeleGroup F S) := by
  have : SecondCountableTopology (SAdeleRing F S)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.secondCountableTopology
  exact Units.isEmbedding_embedProduct.secondCountableTopology

/-- The infinite coordinate of an `S`-idele at an infinite place `w`. -/
def sIdeleInfiniteCoord {S : Finset (HeightOneSpectrum (𝓞 F))} (w : InfinitePlace F) :
    SIdeleGroup F S →* w.Completionˣ :=
  Units.map <| (Pi.evalMonoidHom _ w).comp
    (MonoidHom.fst (InfiniteAdeleRing F) ((v : S) → v.1.adicCompletion F))

/-- The finite coordinate of an `S`-idele at a finite place `v ∈ S`. -/
def sIdeleFiniteCoord {S : Finset (HeightOneSpectrum (𝓞 F))} (v : S) :
    SIdeleGroup F S →* (v.1.adicCompletion F)ˣ :=
  Units.map <| (Pi.evalMonoidHom _ v).comp
    (MonoidHom.snd (InfiniteAdeleRing F) ((v : S) → v.1.adicCompletion F))

@[simp]
theorem coe_sIdeleInfiniteCoord {S : Finset (HeightOneSpectrum (𝓞 F))} (w : InfinitePlace F)
    (g : SIdeleGroup F S) :
    (sIdeleInfiniteCoord w g : w.Completion) = (g : SAdeleRing F S).1 w :=
  (rfl)

@[simp]
theorem coe_sIdeleFiniteCoord {S : Finset (HeightOneSpectrum (𝓞 F))} (v : S)
    (g : SIdeleGroup F S) :
    (sIdeleFiniteCoord v g : v.1.adicCompletion F) = (g : SAdeleRing F S).2 v :=
  (rfl)

/-- The infinite coordinate homomorphism on `GL₁(𝔸_{F,S})` is continuous. -/
@[continuity, fun_prop]
theorem continuous_sIdeleInfiniteCoord {S : Finset (HeightOneSpectrum (𝓞 F))}
    (w : InfinitePlace F) :
    Continuous (sIdeleInfiniteCoord (F := F) (S := S) w) :=
  ((continuous_apply w).comp continuous_fst).units_map _

/-- The finite coordinate homomorphism on `GL₁(𝔸_{F,S})` is continuous. -/
@[continuity, fun_prop]
theorem continuous_sIdeleFiniteCoord {S : Finset (HeightOneSpectrum (𝓞 F))} (v : S) :
    Continuous (sIdeleFiniteCoord (F := F) (S := S) v) :=
  ((continuous_apply v).comp continuous_snd).units_map _

/-- Two `S`-ideles with the same coordinates at every infinite place and every finite place in `S`
are equal. -/
@[scoped ext]
theorem sIdeleGroup_ext {S : Finset (HeightOneSpectrum (𝓞 F))} {g₁ g₂ : SIdeleGroup F S}
    (hinf : ∀ w : InfinitePlace F, sIdeleInfiniteCoord w g₁ = sIdeleInfiniteCoord w g₂)
    (hfin : ∀ v : S, sIdeleFiniteCoord v g₁ = sIdeleFiniteCoord v g₂) : g₁ = g₂ := by
  refine Units.ext (Prod.ext (funext fun w ↦ ?_) (funext fun v ↦ ?_))
  · exact congrArg Units.val (hinf w)
  · exact congrArg Units.val (hfin v)

/-- The archimedean component of an `S`-idele, as a unit of `InfiniteAdeleRing F`. -/
def sIdeleInfinitePart {S : Finset (HeightOneSpectrum (𝓞 F))} :
    SIdeleGroup F S →* (InfiniteAdeleRing F)ˣ :=
  Units.map (MonoidHom.fst (InfiniteAdeleRing F) (SFiniteAdeleRing F S))

/-- The finite `S`-component of an `S`-idele, as a unit of `SFiniteAdeleRing F S`. -/
def sIdeleFinitePart {S : Finset (HeightOneSpectrum (𝓞 F))} :
    SIdeleGroup F S →* (SFiniteAdeleRing F S)ˣ :=
  Units.map (MonoidHom.snd (InfiniteAdeleRing F) (SFiniteAdeleRing F S))

@[simp, grind =]
theorem coe_sIdeleInfinitePart {S : Finset (HeightOneSpectrum (𝓞 F))} (g : SIdeleGroup F S) :
    (sIdeleInfinitePart g : InfiniteAdeleRing F) = (g : SAdeleRing F S).1 :=
  (rfl)

@[simp, grind =]
theorem coe_sIdeleFinitePart {S : Finset (HeightOneSpectrum (𝓞 F))} (g : SIdeleGroup F S) :
    (sIdeleFinitePart g : SFiniteAdeleRing F S) = (g : SAdeleRing F S).2 :=
  (rfl)

/-- The archimedean projection on `GL₁(𝔸_{F,S})` is continuous. -/
@[continuity, fun_prop]
theorem continuous_sIdeleInfinitePart {S : Finset (HeightOneSpectrum (𝓞 F))} :
    Continuous (sIdeleInfinitePart (F := F) (S := S)) :=
  continuous_fst.units_map _

/-- The finite `S`-projection on `GL₁(𝔸_{F,S})` is continuous. -/
@[continuity, fun_prop]
theorem continuous_sIdeleFinitePart {S : Finset (HeightOneSpectrum (𝓞 F))} :
    Continuous (sIdeleFinitePart (F := F) (S := S)) :=
  continuous_snd.units_map _

variable (F) in
/-- Topological group isomorphism identifying `GL₁(𝔸_{F,S})` with the finite product
`∏_{w ∣ ∞} F_wˣ × ∏_{v ∈ S} F_vˣ`. -/
def sIdeleLocalUnitsEquiv (S : Finset (HeightOneSpectrum (𝓞 F))) :
    SIdeleGroup F S ≃ₜ*
      (∀ w : InfinitePlace F, w.Completionˣ) × (∀ v : S, (v.1.adicCompletion F)ˣ) where
  toMulEquiv := MulEquiv.prodUnits.trans (MulEquiv.prodCongr MulEquiv.piUnits MulEquiv.piUnits)
  continuous_toFun :=
    (ContinuousMulEquiv.piUnits.continuous.prodMap ContinuousMulEquiv.piUnits.continuous).comp
      Homeomorph.prodUnits.continuous
  continuous_invFun := Homeomorph.prodUnits.symm.continuous.comp
    (ContinuousMulEquiv.piUnits.symm.continuous.prodMap
      ContinuousMulEquiv.piUnits.symm.continuous)

@[simp, grind =]
theorem sIdeleLocalUnitsEquiv_apply_fst {S : Finset (HeightOneSpectrum (𝓞 F))}
    (g : SIdeleGroup F S) (w : InfinitePlace F) :
    (sIdeleLocalUnitsEquiv F S g).1 w = sIdeleInfiniteCoord w g :=
  Units.ext rfl

@[simp, grind =]
theorem sIdeleLocalUnitsEquiv_apply_snd {S : Finset (HeightOneSpectrum (𝓞 F))}
    (g : SIdeleGroup F S) (v : S) :
    (sIdeleLocalUnitsEquiv F S g).2 v = sIdeleFiniteCoord v g :=
  Units.ext rfl

/-- Assemble an `S`-idele from prescribed local units at all infinite places and all `v ∈ S`. -/
def sIdeleOfLocalUnits {S : Finset (HeightOneSpectrum (𝓞 F))}
    (gi : ∀ w : InfinitePlace F, w.Completionˣ)
    (gf : ∀ v : S, (v.1.adicCompletion F)ˣ) : SIdeleGroup F S :=
  (sIdeleLocalUnitsEquiv F S).symm (gi, gf)

@[simp, grind =]
theorem sIdeleInfiniteCoord_sIdeleOfLocalUnits {S : Finset (HeightOneSpectrum (𝓞 F))}
    (gi : ∀ w : InfinitePlace F, w.Completionˣ)
    (gf : ∀ v : S, (v.1.adicCompletion F)ˣ) (w : InfinitePlace F) :
    sIdeleInfiniteCoord w (sIdeleOfLocalUnits gi gf) = gi w := by
  rw [← sIdeleLocalUnitsEquiv_apply_fst, sIdeleOfLocalUnits, ContinuousMulEquiv.apply_symm_apply]

@[simp, grind =]
theorem sIdeleFiniteCoord_sIdeleOfLocalUnits {S : Finset (HeightOneSpectrum (𝓞 F))}
    (gi : ∀ w : InfinitePlace F, w.Completionˣ)
    (gf : ∀ v : S, (v.1.adicCompletion F)ˣ) (v : S) :
    sIdeleFiniteCoord v (sIdeleOfLocalUnits gi gf) = gf v := by
  rw [← sIdeleLocalUnitsEquiv_apply_snd, sIdeleOfLocalUnits, ContinuousMulEquiv.apply_symm_apply]

variable (F) in
/-- The continuous embedding `F_wˣ →ₜ* GL₁(𝔸_{F,S})` at an infinite place `w`. -/
def sIdeleOfInfiniteCoord (S : Finset (HeightOneSpectrum (𝓞 F))) (w : InfinitePlace F) :
    w.Completionˣ →ₜ* SIdeleGroup F S where
  toMonoidHom := Units.map <| MonoidHom.prod (InfiniteAdeleRing.ofCompletion w) 1
  continuous_toFun :=
    ((InfiniteAdeleRing.continuous_ofCompletion F w).prodMk continuous_const).units_map _

@[simp, grind =]
theorem sIdeleInfiniteCoord_sIdeleOfInfiniteCoord_self {S : Finset (HeightOneSpectrum (𝓞 F))}
    (w : InfinitePlace F) (u : w.Completionˣ) :
    sIdeleInfiniteCoord (S := S) w (sIdeleOfInfiniteCoord F S w u) = u := by
  classical
  apply Units.ext
  exact (InfiniteAdeleRing.ofCompletion_apply w (u : w.Completion) w).trans
    (Pi.mulSingle_eq_same _ _)

@[simp, grind =]
theorem sIdeleInfiniteCoord_sIdeleOfInfiniteCoord_ne {S : Finset (HeightOneSpectrum (𝓞 F))}
    {w w' : InfinitePlace F} (h : w' ≠ w) (u : w.Completionˣ) :
    sIdeleInfiniteCoord (S := S) w' (sIdeleOfInfiniteCoord F S w u) = 1 := by
  classical
  apply Units.ext
  exact (InfiniteAdeleRing.ofCompletion_apply w (u : w.Completion) w').trans
    (Pi.mulSingle_eq_of_ne h _)

@[simp, grind =]
theorem sIdeleFiniteCoord_sIdeleOfInfiniteCoord {S : Finset (HeightOneSpectrum (𝓞 F))}
    (w : InfinitePlace F) (v : S) (u : w.Completionˣ) :
    sIdeleFiniteCoord v (sIdeleOfInfiniteCoord F S w u) = 1 :=
  Units.ext rfl

/-- The continuous projection from the full idele group onto the `S`-idele group. -/
def sIdeleProj {S : Finset (HeightOneSpectrum (𝓞 F))} :
    IdeleGroup (𝓞 F) F →ₜ* SIdeleGroup F S where
  toMonoidHom := Units.map (sAdeleRingProj (F := F) (S := S)).toMonoidHom
  continuous_toFun := (continuous_sAdeleRingProj (F := F) S).units_map _

@[simp, grind =]
theorem coe_sIdeleProj {S : Finset (HeightOneSpectrum (𝓞 F))} (x : IdeleGroup (𝓞 F) F) :
    (sIdeleProj (S := S) x : SAdeleRing F S) =
      sAdeleRingProj (S := S) (x : AdeleRing (𝓞 F) F) :=
  (rfl)

/-- The projection `GL₁(𝔸_F) → GL₁(𝔸_{F,S})` is continuous. -/
@[continuity, fun_prop]
theorem continuous_sIdeleProj {S : Finset (HeightOneSpectrum (𝓞 F))} :
    Continuous (sIdeleProj (F := F) (S := S)) :=
  (sIdeleProj (F := F) (S := S)).continuous

@[simp]
theorem sIdeleInfiniteCoord_sIdeleProj {S : Finset (HeightOneSpectrum (𝓞 F))}
    (w : InfinitePlace F) (x : IdeleGroup (𝓞 F) F) :
    sIdeleInfiniteCoord w (sIdeleProj (S := S) x) = w.ideleInfiniteCoord x := by
  apply Units.ext
  rw [coe_sIdeleInfiniteCoord, InfinitePlace.coe_ideleInfiniteCoord]
  rfl

@[simp]
theorem sIdeleFiniteCoord_sIdeleProj {S : Finset (HeightOneSpectrum (𝓞 F))} (v : S)
    (x : IdeleGroup (𝓞 F) F) :
    sIdeleFiniteCoord v (sIdeleProj (S := S) x) = v.1.ideleFiniteCoord x := by
  apply Units.ext
  rw [coe_sIdeleFiniteCoord, HeightOneSpectrum.coe_ideleFiniteCoord]
  rfl

/-- The continuous multiplicative section `𝔸_{F,S} → 𝔸_F` extending an `S`-adele by `1` at every
finite place outside `S`. -/
private def ofSAdeleMonoidHom (S : Finset (HeightOneSpectrum (𝓞 F))) :
    SAdeleRing F S →* AdeleRing (𝓞 F) F where
  toFun a :=
    (a.1, ∏ v ∈ S.attach, FiniteAdeleRing.ofAdicCompletion F v.1 (a.2 v))
  map_one' := by
    refine Prod.ext rfl ?_
    simp
  map_mul' a b := by
    refine Prod.ext rfl ?_
    simp only [Prod.snd_mul, Pi.mul_apply, map_mul, Finset.prod_mul_distrib]
    rfl

private theorem continuous_ofSAdeleMonoidHom (S : Finset (HeightOneSpectrum (𝓞 F))) :
    Continuous (ofSAdeleMonoidHom (F := F) S) := by
  refine continuous_fst.prodMk ?_
  exact continuous_finsetProd S.attach fun v _ ↦
    (FiniteAdeleRing.continuous_ofAdicCompletion F v.1).comp
      ((continuous_apply v).comp continuous_snd)

/-- The continuous homomorphic section `GL₁(𝔸_{F,S}) →ₜ* GL₁(𝔸_F)` putting `1` at every finite
place outside `S`. -/
def ofSIdele {S : Finset (HeightOneSpectrum (𝓞 F))} :
    SIdeleGroup F S →ₜ* IdeleGroup (𝓞 F) F where
  toMonoidHom := Units.map (ofSAdeleMonoidHom (F := F) S)
  continuous_toFun := (continuous_ofSAdeleMonoidHom (F := F) S).units_map _

@[simp]
theorem ideleInfiniteCoord_ofSIdele {S : Finset (HeightOneSpectrum (𝓞 F))}
    (w : InfinitePlace F) (g : SIdeleGroup F S) :
    w.ideleInfiniteCoord (ofSIdele (S := S) g) = sIdeleInfiniteCoord w g := by
  apply Units.ext
  rw [InfinitePlace.coe_ideleInfiniteCoord, coe_sIdeleInfiniteCoord]
  rfl

private lemma finset_prod_ofAdicCompletion_apply (S : Finset (HeightOneSpectrum (𝓞 F)))
    (a : (v : S) → v.1.adicCompletion F) (v : HeightOneSpectrum (𝓞 F)) :
    (∏ u ∈ S.attach, FiniteAdeleRing.ofAdicCompletion F u.1 (a u)) v =
      ∏ u ∈ S.attach, (FiniteAdeleRing.ofAdicCompletion F u.1 (a u)) v :=
  map_prod (RestrictedProduct.evalMonoidHom _ v) _ _

@[simp]
theorem ideleFiniteCoord_ofSIdele_of_mem {S : Finset (HeightOneSpectrum (𝓞 F))}
    (v : S) (g : SIdeleGroup F S) :
    v.1.ideleFiniteCoord (ofSIdele (S := S) g) = sIdeleFiniteCoord v g := by
  classical
  apply Units.ext
  rw [HeightOneSpectrum.coe_ideleFiniteCoord, coe_sIdeleFiniteCoord]
  change (∏ u ∈ S.attach, FiniteAdeleRing.ofAdicCompletion F u.1 ((g : SAdeleRing F S).2 u)) v.1 =
    (g : SAdeleRing F S).2 v
  rw [finset_prod_ofAdicCompletion_apply]
  have hsingle : ∀ u ∈ S.attach, u ≠ v →
      (FiniteAdeleRing.ofAdicCompletion F u.1 ((g : SAdeleRing F S).2 u)) v.1 = 1 := fun u _ hu ↦
    (FiniteAdeleRing.ofAdicCompletion_apply_coe F u.1 ((g : SAdeleRing F S).2 u) v.1).trans
      (Pi.mulSingle_eq_of_ne (fun h ↦ hu (Subtype.ext h.symm)) _)
  rw [Finset.prod_eq_single v hsingle (fun h ↦ (h (Finset.mem_attach _ _)).elim)]
  exact (FiniteAdeleRing.ofAdicCompletion_apply_coe F v.1 ((g : SAdeleRing F S).2 v) v.1).trans
    (Pi.mulSingle_eq_same _ _)

@[simp]
theorem ideleFiniteCoord_ofSIdele_of_notMem {S : Finset (HeightOneSpectrum (𝓞 F))}
    {v : HeightOneSpectrum (𝓞 F)} (hv : v ∉ S) (g : SIdeleGroup F S) :
    v.ideleFiniteCoord (ofSIdele (S := S) g) = 1 := by
  classical
  apply Units.ext
  rw [HeightOneSpectrum.coe_ideleFiniteCoord, Units.val_one]
  change (∏ u ∈ S.attach, FiniteAdeleRing.ofAdicCompletion F u.1 ((g : SAdeleRing F S).2 u)) v = 1
  rw [finset_prod_ofAdicCompletion_apply]
  refine Finset.prod_eq_one fun u _ ↦ ?_
  have hne : v ≠ u.1 := fun h ↦ hv (h ▸ u.2)
  exact (FiniteAdeleRing.ofAdicCompletion_apply_coe F u.1 ((g : SAdeleRing F S).2 u) v).trans
    (Pi.mulSingle_eq_of_ne hne _)

/-- Projecting `ofSIdele g` back to `GL₁(𝔸_{F,S})` recovers `g`. -/
@[simp]
theorem sIdeleProj_ofSIdele {S : Finset (HeightOneSpectrum (𝓞 F))} (g : SIdeleGroup F S) :
    sIdeleProj (S := S) (ofSIdele (S := S) g) = g := by
  refine sIdeleGroup_ext (fun w ↦ ?_) (fun v ↦ ?_)
  · rw [sIdeleInfiniteCoord_sIdeleProj, ideleInfiniteCoord_ofSIdele]
  · rw [sIdeleFiniteCoord_sIdeleProj, ideleFiniteCoord_ofSIdele_of_mem]

/-- The diagonal embedding of the `S`-units `O_{F,S}ˣ` into `GL₁(𝔸_{F,S})`. -/
def sUnitEmbedding {S : Finset (HeightOneSpectrum (𝓞 F))} :
    (S : Set (HeightOneSpectrum (𝓞 F))).unit F →* SIdeleGroup F S :=
  (Units.map (sAdeleRingAlgebraMap (F := F) (S := S)).toMonoidHom).comp
    ((S : Set (HeightOneSpectrum (𝓞 F))).unit F).subtype

variable (F) in
/-- The image of `O_{F,S}ˣ` inside `GL₁(𝔸_{F,S})`. -/
def sUnitSubgroup (S : Finset (HeightOneSpectrum (𝓞 F))) : Subgroup (SIdeleGroup F S) :=
  (sUnitEmbedding (F := F) (S := S)).range

/-- An `S`-idele belongs to `sUnitSubgroup F S` iff it is in the image of `sUnitEmbedding`. -/
theorem mem_sUnitSubgroup_iff {S : Finset (HeightOneSpectrum (𝓞 F))} {g : SIdeleGroup F S} :
    g ∈ sUnitSubgroup F S ↔
      ∃ u : (S : Set (HeightOneSpectrum (𝓞 F))).unit F, sUnitEmbedding u = g :=
  Iff.rfl

/-- The diagonal embedding of `S`-units into `GL₁(𝔸_{F,S})` is injective. -/
theorem sUnitEmbedding_injective {S : Finset (HeightOneSpectrum (𝓞 F))} :
    Function.Injective (sUnitEmbedding (F := F) (S := S)) := by
  intro u₁ u₂ h
  apply Subtype.ext
  apply Units.ext
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  have hw := congrArg (fun g : SIdeleGroup F S ↦ (sIdeleInfiniteCoord w g : w.Completion)) h
  exact (algebraMap F w.Completion).injective hw

/-- The infinite coordinate of an embedded `S`-unit is its image in `w.Completion`. -/
theorem coe_sIdeleInfiniteCoord_sUnitEmbedding {S : Finset (HeightOneSpectrum (𝓞 F))}
    (w : InfinitePlace F) (u : (S : Set (HeightOneSpectrum (𝓞 F))).unit F) :
    (sIdeleInfiniteCoord w (sUnitEmbedding u) : w.Completion) =
      algebraMap F w.Completion ((u : Fˣ) : F) :=
  (rfl)

/-- The finite coordinate of an embedded `S`-unit at `v ∈ S` is its image in `F_v`. -/
theorem coe_sIdeleFiniteCoord_sUnitEmbedding {S : Finset (HeightOneSpectrum (𝓞 F))}
    (v : S) (u : (S : Set (HeightOneSpectrum (𝓞 F))).unit F) :
    (sIdeleFiniteCoord v (sUnitEmbedding u) : v.1.adicCompletion F) =
      algebraMap F (v.1.adicCompletion F) ((u : Fˣ) : F) :=
  (rfl)

/-- The norm of an embedded `S`-unit at an infinite place `w` equals `w u`. -/
theorem norm_sIdeleInfiniteCoord_sUnitEmbedding {S : Finset (HeightOneSpectrum (𝓞 F))}
    (w : InfinitePlace F) (u : (S : Set (HeightOneSpectrum (𝓞 F))).unit F) :
    ‖(sIdeleInfiniteCoord w (sUnitEmbedding u) : w.Completion)‖ = w ((u : Fˣ) : F) := by
  rw [coe_sIdeleInfiniteCoord_sUnitEmbedding, Completion.norm_algebraMap]

/-- The norm of an embedded `S`-unit at a finite place `v ∈ S` equals `FinitePlace.mk v u`. -/
theorem norm_sIdeleFiniteCoord_sUnitEmbedding {S : Finset (HeightOneSpectrum (𝓞 F))}
    (v : S) (u : (S : Set (HeightOneSpectrum (𝓞 F))).unit F) :
    ‖(sIdeleFiniteCoord v (sUnitEmbedding u) : v.1.adicCompletion F)‖ =
      FinitePlace.mk v.1 ((u : Fˣ) : F) := by
  rw [coe_sIdeleFiniteCoord_sUnitEmbedding, FinitePlace.mk_apply,
    HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
    Algebra.algebraMap_self_apply, ← FinitePlace.embedding_apply]

end SIdeleGroup

/-! ### Topological properties of `𝔸_{F,S}` and `GL₁(𝔸_{F,S})` -/

section Topology

variable (F) (S : Finset (HeightOneSpectrum (𝓞 F)))

/-- The finite `S`-adele ring `∏_{v ∈ S} F_v` is locally compact. -/
theorem locallyCompactSpace_sFiniteAdeleRing :
    LocallyCompactSpace (SFiniteAdeleRing F S) :=
  inferInstance

/-- The finite `S`-adele ring `∏_{v ∈ S} F_v` is second countable. -/
theorem secondCountableTopology_sFiniteAdeleRing :
    SecondCountableTopology (SFiniteAdeleRing F S) :=
  inferInstance

omit S in
/-- The infinite adele ring `F_∞` is second countable. -/
theorem secondCountableTopology_infiniteAdeleRing :
    SecondCountableTopology (InfiniteAdeleRing F) :=
  inferInstance

/-- The `S`-adele ring `𝔸_{F,S}` is locally compact. -/
theorem locallyCompactSpace_sAdeleRing : LocallyCompactSpace (SAdeleRing F S) :=
  inferInstance

/-- The `S`-adele ring `𝔸_{F,S}` is second countable. -/
theorem secondCountableTopology_sAdeleRing : SecondCountableTopology (SAdeleRing F S) :=
  inferInstance

/-- The `S`-idele group `GL₁(𝔸_{F,S})` is locally compact. -/
theorem locallyCompactSpace_sIdeleGroup : LocallyCompactSpace (SIdeleGroup F S) :=
  inferInstance

/-- The `S`-idele group `GL₁(𝔸_{F,S})` is second countable. -/
theorem secondCountableTopology_sIdeleGroup : SecondCountableTopology (SIdeleGroup F S) :=
  inferInstance

end Topology

/-! ### The S-idelic norm and norm-one subgroup -/

section SIdeleNorm

/-- The raw real-valued `S`-idelic norm: the product of normalized local absolute values over all
infinite places and all finite places in `S`. -/
def sIdeleNormAux {S : Finset (HeightOneSpectrum (𝓞 F))} (g : SIdeleGroup F S) : ℝ :=
  (∏ w : InfinitePlace F, completionNormalizedAbsValue w (sIdeleInfiniteCoord w g)) *
    (∏ v : S, ‖(sIdeleFiniteCoord v g : v.1.adicCompletion F)‖)

/-- The raw real-valued `S`-idelic norm `sIdeleNormAux` is strictly positive. -/
theorem sIdeleNormAux_pos {S : Finset (HeightOneSpectrum (𝓞 F))} (g : SIdeleGroup F S) :
    0 < sIdeleNormAux g := by
  refine mul_pos (Finset.prod_pos fun w _ ↦ ?_) (Finset.prod_pos fun v _ ↦ ?_)
  · rw [completionNormalizedAbsValue_apply]
    exact pow_pos (norm_pos_iff.mpr (sIdeleInfiniteCoord w g).ne_zero) _
  · exact norm_pos_iff.mpr (sIdeleFiniteCoord v g).ne_zero

private lemma sIdeleNormAux_nonneg {S : Finset (HeightOneSpectrum (𝓞 F))} (g : SIdeleGroup F S) :
    0 ≤ sIdeleNormAux g :=
  (sIdeleNormAux_pos g).le

/-- The raw real-valued `S`-idelic norm `sIdeleNormAux` is multiplicative. -/
theorem sIdeleNormAux_mul {S : Finset (HeightOneSpectrum (𝓞 F))} (g₁ g₂ : SIdeleGroup F S) :
    sIdeleNormAux (g₁ * g₂) = sIdeleNormAux g₁ * sIdeleNormAux g₂ := by
  simp only [sIdeleNormAux, map_mul, Units.val_mul, norm_mul, Finset.prod_mul_distrib]
  ring

/-- The raw real-valued `S`-idelic norm `sIdeleNormAux` is continuous. -/
@[continuity, fun_prop]
theorem continuous_sIdeleNormAux (S : Finset (HeightOneSpectrum (𝓞 F))) :
    Continuous (sIdeleNormAux (F := F) (S := S)) := by
  refine Continuous.mul ?_ ?_
  · exact continuous_finsetProd _ fun w _ ↦
      (continuous_completionNormalizedAbsValue w).comp
        (Units.continuous_val.comp (continuous_sIdeleInfiniteCoord w))
  · exact continuous_finsetProd _ fun v _ ↦
      continuous_norm.comp (Units.continuous_val.comp (continuous_sIdeleFiniteCoord v))

/-- The underlying monoid homomorphism of the `S`-idelic norm. -/
private def sIdeleNormHom (S : Finset (HeightOneSpectrum (𝓞 F))) :
    SIdeleGroup F S →* ℝ≥0ˣ :=
  MonoidHom.toHomUnits
    { toFun g := (sIdeleNormAux g).toNNReal
      map_one' := by simp [sIdeleNormAux]
      map_mul' g₁ g₂ := by
        rw [sIdeleNormAux_mul, Real.toNNReal_mul (sIdeleNormAux_nonneg g₁)] }

/-- The continuous `S`-idelic norm homomorphism `|·|_{F,S} : GL₁(𝔸_{F,S}) →ₜ* ℝ≥0ˣ`. -/
def sIdeleNorm {S : Finset (HeightOneSpectrum (𝓞 F))} : SIdeleGroup F S →ₜ* ℝ≥0ˣ where
  toMonoidHom := sIdeleNormHom S
  continuous_toFun := by
    have h : Continuous fun g : SIdeleGroup F S ↦ (sIdeleNormHom S g : ℝ≥0) :=
      continuous_real_toNNReal.comp (continuous_sIdeleNormAux S)
    exact Units.continuous_iff.mpr ⟨h, (h.comp continuous_inv).congr fun g ↦ by simp⟩

/-- Formula for the real value of the `S`-idelic norm. -/
theorem coe_sIdeleNorm {S : Finset (HeightOneSpectrum (𝓞 F))} (g : SIdeleGroup F S) :
    ((sIdeleNorm g : ℝ≥0) : ℝ) =
      (∏ w : InfinitePlace F, completionNormalizedAbsValue w (sIdeleInfiniteCoord w g)) *
        (∏ v : S, ‖(sIdeleFiniteCoord v g : v.1.adicCompletion F)‖) :=
  Real.coe_toNNReal _ (sIdeleNormAux_nonneg g)

/-- The `S`-idelic norm is strictly positive. -/
theorem sIdeleNorm_pos {S : Finset (HeightOneSpectrum (𝓞 F))} (g : SIdeleGroup F S) :
    0 < ((sIdeleNorm g : ℝ≥0) : ℝ) := by
  rw [coe_sIdeleNorm]
  exact sIdeleNormAux_pos g

/-- The logarithm of the `S`-idelic norm splits as the weighted sum of local logarithms. -/
theorem log_sIdeleNorm {S : Finset (HeightOneSpectrum (𝓞 F))} (g : SIdeleGroup F S) :
    Real.log ((sIdeleNorm g : ℝ≥0) : ℝ) =
      (∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log ‖(sIdeleInfiniteCoord w g : w.Completion)‖) +
        (∑ v : S, Real.log ‖(sIdeleFiniteCoord v g : v.1.adicCompletion F)‖) := by
  have hinf_ne (w : InfinitePlace F) :
      completionNormalizedAbsValue w (sIdeleInfiniteCoord w g) ≠ 0 := by
    rw [completionNormalizedAbsValue_apply]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr (sIdeleInfiniteCoord w g).ne_zero)
  have hfin_ne (v : S) : ‖(sIdeleFiniteCoord v g : v.1.adicCompletion F)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (sIdeleFiniteCoord v g).ne_zero
  rw [coe_sIdeleNorm,
    Real.log_mul (Finset.prod_ne_zero_iff.mpr fun w _ ↦ hinf_ne w)
      (Finset.prod_ne_zero_iff.mpr fun v _ ↦ hfin_ne v),
    Real.log_prod (fun w _ ↦ hinf_ne w),
    Real.log_prod (fun v _ ↦ hfin_ne v)]
  congr 1
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [completionNormalizedAbsValue_apply, Real.log_pow]

/-- The `S`-idelic norm of any `S`-unit is `1` (the `S`-unit product formula). -/
@[simp]
theorem sIdeleNorm_sUnitEmbedding {S : Finset (HeightOneSpectrum (𝓞 F))}
    (u : (S : Set (HeightOneSpectrum (𝓞 F))).unit F) :
    sIdeleNorm (sUnitEmbedding u) = 1 := by
  apply Units.ext
  apply NNReal.eq
  have hpos := sIdeleNorm_pos (sUnitEmbedding u)
  have hlog : Real.log ((sIdeleNorm (sUnitEmbedding u) : ℝ≥0) : ℝ) = 0 := by
    rw [log_sIdeleNorm]
    simpa only [norm_sIdeleInfiniteCoord_sUnitEmbedding,
      norm_sIdeleFiniteCoord_sUnitEmbedding] using
      TauCeti.NumberField.SUnit.sum_mult_mul_log_add_sum_log_finitePlace S u
  exact Real.eq_one_of_pos_of_log_eq_zero hpos hlog

/-- The embedded `S`-units lie in the kernel of the `S`-idelic norm. -/
theorem sUnitSubgroup_le_ker_sIdeleNorm (S : Finset (HeightOneSpectrum (𝓞 F))) :
    sUnitSubgroup F S ≤ (sIdeleNorm (F := F) (S := S)).toMonoidHom.ker := by
  rintro _ ⟨u, rfl⟩
  exact sIdeleNorm_sUnitEmbedding u

variable (F) in
/-- The norm-one `S`-idele group `GL₁(𝔸_{F,S})¹ = ker |·|_{F,S}`. -/
def sIdeleNormOne (S : Finset (HeightOneSpectrum (𝓞 F))) :
    Subgroup (SIdeleGroup F S) :=
  (sIdeleNorm (F := F) (S := S)).toMonoidHom.ker

@[simp, grind =]
theorem mem_sIdeleNormOne_iff {S : Finset (HeightOneSpectrum (𝓞 F))} {g : SIdeleGroup F S} :
    g ∈ sIdeleNormOne F S ↔ sIdeleNorm g = 1 :=
  Iff.rfl

/-- The norm-one `S`-idele group is closed in `GL₁(𝔸_{F,S})`. -/
theorem isClosed_sIdeleNormOne (S : Finset (HeightOneSpectrum (𝓞 F))) :
    IsClosed (sIdeleNormOne F S : Set (SIdeleGroup F S)) := by
  have h : (sIdeleNormOne F S : Set (SIdeleGroup F S)) =
      (sIdeleNorm (F := F) (S := S)) ⁻¹' {(1 : ℝ≥0ˣ)} := by
    ext g
    simp
  rw [h]
  exact isClosed_singleton.preimage (sIdeleNorm (F := F) (S := S)).continuous

/-- The continuous section `ℝ≥0ˣ →ₜ* GL₁(𝔸_{F,S})` of the `S`-idelic norm concentrated at a
single infinite place `w`. -/
def sIdeleNormSection {S : Finset (HeightOneSpectrum (𝓞 F))} (w : InfinitePlace F) :
    ℝ≥0ˣ →ₜ* SIdeleGroup F S :=
  (sIdeleProj (F := F) (S := S)).comp (TauCeti.GlobalNumberFields.ideleNormSection F w)

@[simp]
theorem sIdeleInfiniteCoord_sIdeleNormSection_self {S : Finset (HeightOneSpectrum (𝓞 F))}
    (w : InfinitePlace F) (t : ℝ≥0ˣ) :
    sIdeleInfiniteCoord w (sIdeleNormSection (S := S) w t) = completionNormSection w t := by
  simp [sIdeleNormSection, TauCeti.GlobalNumberFields.ideleNormSection_apply]

@[simp]
theorem sIdeleInfiniteCoord_sIdeleNormSection_ne {S : Finset (HeightOneSpectrum (𝓞 F))}
    {w w' : InfinitePlace F} (hw : w' ≠ w) (t : ℝ≥0ˣ) :
    sIdeleInfiniteCoord w' (sIdeleNormSection (S := S) w t) = 1 := by
  simp [sIdeleNormSection, TauCeti.GlobalNumberFields.ideleNormSection_apply,
    w'.ideleInfiniteCoord_ofCompletion_of_ne hw]

@[simp]
theorem sIdeleFiniteCoord_sIdeleNormSection {S : Finset (HeightOneSpectrum (𝓞 F))}
    (w : InfinitePlace F) (v : S) (t : ℝ≥0ˣ) :
    sIdeleFiniteCoord v (sIdeleNormSection (S := S) w t) = 1 := by
  simp [sIdeleNormSection, TauCeti.GlobalNumberFields.ideleNormSection_apply]

/-- The section `sIdeleNormSection w` is right inverse to the `S`-idelic norm. -/
@[simp]
theorem sIdeleNorm_sIdeleNormSection {S : Finset (HeightOneSpectrum (𝓞 F))}
    (w : InfinitePlace F) (t : ℝ≥0ˣ) :
    sIdeleNorm (sIdeleNormSection (S := S) w t) = t := by
  apply Units.ext
  apply NNReal.eq
  rw [coe_sIdeleNorm]
  have hfin : ∏ v : S,
      ‖(sIdeleFiniteCoord v (sIdeleNormSection (S := S) w t) : v.1.adicCompletion F)‖ = 1 := by
    refine Finset.prod_eq_one fun v _ ↦ ?_
    simp [sIdeleNormSection, TauCeti.GlobalNumberFields.ideleNormSection_apply]
  have hinf : ∏ w' : InfinitePlace F,
      completionNormalizedAbsValue w'
        (sIdeleInfiniteCoord w' (sIdeleNormSection (S := S) w t)) = (t : ℝ≥0) := by
    rw [Finset.prod_eq_single w (fun w' _ hw' ↦ by
      simp [sIdeleNormSection, TauCeti.GlobalNumberFields.ideleNormSection_apply,
        w'.ideleInfiniteCoord_ofCompletion_of_ne hw']) (by simp)]
    have hcoord : sIdeleInfiniteCoord w (sIdeleNormSection (S := S) w t) =
        completionNormSection w t := by
      simp [sIdeleNormSection, TauCeti.GlobalNumberFields.ideleNormSection_apply]
    rw [hcoord, completionNormalizedAbsValue_completionNormSection]
  rw [hinf, hfin, mul_one]

/-- The `S`-idelic norm is surjective onto `ℝ≥0ˣ`. -/
theorem sIdeleNorm_surjective (S : Finset (HeightOneSpectrum (𝓞 F))) :
    Function.Surjective (sIdeleNorm (F := F) (S := S)) := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  exact Function.RightInverse.surjective (sIdeleNorm_sIdeleNormSection (S := S) w)

/-- Any continuous homomorphic section `τ : ℝ≥0ˣ →ₜ* GL₁(𝔸_{F,S})` of the `S`-idelic norm splits
`GL₁(𝔸_{F,S})` as `GL₁(𝔸_{F,S})¹ × ℝ≥0ˣ`. -/
def sIdeleNormProdEquivOfSection {S : Finset (HeightOneSpectrum (𝓞 F))}
    (τ : ℝ≥0ˣ →ₜ* SIdeleGroup F S) (hτ : Function.RightInverse τ (sIdeleNorm (F := F) (S := S))) :
    SIdeleGroup F S ≃ₜ* sIdeleNormOne F S × ℝ≥0ˣ :=
  ContinuousMulEquiv.kerProdOfRightInverse (sIdeleNorm (F := F) (S := S)) τ hτ
    (fun _ ↦ mem_sIdeleNormOne_iff)

@[simp]
theorem coe_sIdeleNormProdEquivOfSection_fst {S : Finset (HeightOneSpectrum (𝓞 F))}
    (τ : ℝ≥0ˣ →ₜ* SIdeleGroup F S) (hτ : Function.RightInverse τ (sIdeleNorm (F := F) (S := S)))
    (g : SIdeleGroup F S) :
    ((sIdeleNormProdEquivOfSection τ hτ g).1 : SIdeleGroup F S) =
      g * (τ (sIdeleNorm g))⁻¹ :=
  ContinuousMulEquiv.coe_kerProdOfRightInverse_apply_fst (sIdeleNorm (F := F) (S := S)) τ hτ
    (fun _ ↦ mem_sIdeleNormOne_iff) g

@[simp]
theorem sIdeleNormProdEquivOfSection_snd {S : Finset (HeightOneSpectrum (𝓞 F))}
    (τ : ℝ≥0ˣ →ₜ* SIdeleGroup F S) (hτ : Function.RightInverse τ (sIdeleNorm (F := F) (S := S)))
    (g : SIdeleGroup F S) :
    (sIdeleNormProdEquivOfSection τ hτ g).2 = sIdeleNorm g :=
  ContinuousMulEquiv.kerProdOfRightInverse_apply_snd (sIdeleNorm (F := F) (S := S)) τ hτ
    (fun _ ↦ mem_sIdeleNormOne_iff) g

@[simp]
theorem sIdeleNormProdEquivOfSection_symm_apply {S : Finset (HeightOneSpectrum (𝓞 F))}
    (τ : ℝ≥0ˣ →ₜ* SIdeleGroup F S) (hτ : Function.RightInverse τ (sIdeleNorm (F := F) (S := S)))
    (p : sIdeleNormOne F S × ℝ≥0ˣ) :
    (sIdeleNormProdEquivOfSection τ hτ).symm p = (p.1 : SIdeleGroup F S) * τ p.2 :=
  ContinuousMulEquiv.kerProdOfRightInverse_symm_apply (sIdeleNorm (F := F) (S := S)) τ hτ
    (fun _ ↦ mem_sIdeleNormOne_iff) p

end SIdeleNorm

/-! ### The S-idele class group and compactness of `J_{F,S}¹` -/

section SIdeleClassGroup

/-- An `S`-unit whose coordinates and their inverses in `GL₁(𝔸_{F,S})` all have norm at most `2`
has bounded logarithmic height. -/
private lemma logHeight₁_le_of_norm_le_two {S : Finset (HeightOneSpectrum (𝓞 F))}
    (u : (S : Set (HeightOneSpectrum (𝓞 F))).unit F)
    (hinf : ∀ w : InfinitePlace F,
      ‖(sIdeleInfiniteCoord w (sUnitEmbedding u) : w.Completion)‖ ≤ 2 ∧
      ‖(sIdeleInfiniteCoord w (sUnitEmbedding u)⁻¹ : w.Completion)‖ ≤ 2)
    (hfin : ∀ v : S,
      ‖(sIdeleFiniteCoord v (sUnitEmbedding u) : v.1.adicCompletion F)‖ ≤ 2 ∧
      ‖(sIdeleFiniteCoord v (sUnitEmbedding u)⁻¹ : v.1.adicCompletion F)‖ ≤ 2) :
    Height.logHeight₁ ((u : Fˣ) : F) ≤
      (NumberField.Units.rank F + S.card) * (2 * Real.log 2) := by
  classical
  refine (TauCeti.NumberField.SUnit.logHeight₁_le_mul_norm_logEmbedding S u).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
  rw [Real.norm_eq_abs]
  cases i with
  | inl w =>
    rw [TauCeti.NumberField.SUnit.logEmbedding_apply_inl, abs_mul, Nat.abs_cast]
    have hmult : (w.1.mult : ℝ) ≤ 2 := by
      rcases w.1.isReal_or_isComplex with hw | hw
      · rw [hw.mult_eq_one]
        norm_num
      · rw [hw.mult_eq_two]
        norm_num
    have hpos : 0 < w.1 ((u : Fˣ) : F) := InfinitePlace.pos_iff.mpr (u : Fˣ).ne_zero
    have hle : w.1 ((u : Fˣ) : F) ≤ 2 := by
      have h1 := (hinf w.1).1
      rwa [norm_sIdeleInfiniteCoord_sUnitEmbedding] at h1
    have hge : (2 : ℝ)⁻¹ ≤ w.1 ((u : Fˣ) : F) := by
      have hinv : (w.1 ((u : Fˣ) : F))⁻¹ ≤ 2 := by
        have h2 := (hinf w.1).2
        rwa [map_inv, Units.val_inv_eq_inv_val, norm_inv,
          norm_sIdeleInfiniteCoord_sUnitEmbedding] at h2
      simpa using inv_anti₀ (inv_pos.mpr hpos) hinv
    have habs : |Real.log (w.1 ((u : Fˣ) : F))| ≤ Real.log 2 := by
      rw [abs_le]
      refine ⟨?_, Real.log_le_log hpos hle⟩
      rw [← Real.log_inv]
      exact Real.log_le_log (by positivity) hge
    exact mul_le_mul hmult habs (abs_nonneg _) (by positivity)
  | inr v =>
    rw [TauCeti.NumberField.SUnit.logEmbedding_apply_inr]
    have hpos : 0 < FinitePlace.mk v.1 ((u : Fˣ) : F) :=
      FinitePlace.pos_iff.mpr (u : Fˣ).ne_zero
    have hle : FinitePlace.mk v.1 ((u : Fˣ) : F) ≤ 2 := by
      have h1 := (hfin v).1
      rwa [norm_sIdeleFiniteCoord_sUnitEmbedding] at h1
    have hge : (2 : ℝ)⁻¹ ≤ FinitePlace.mk v.1 ((u : Fˣ) : F) := by
      have hinv : (FinitePlace.mk v.1 ((u : Fˣ) : F))⁻¹ ≤ 2 := by
        have h2 := (hfin v).2
        rwa [map_inv, Units.val_inv_eq_inv_val, norm_inv,
          norm_sIdeleFiniteCoord_sUnitEmbedding] at h2
      simpa using inv_anti₀ (inv_pos.mpr hpos) hinv
    have habs : |Real.log (FinitePlace.mk v.1 ((u : Fˣ) : F))| ≤ Real.log 2 := by
      rw [abs_le]
      refine ⟨?_, Real.log_le_log hpos hle⟩
      rw [← Real.log_inv]
      exact Real.log_le_log (by positivity) hge
    linarith [Real.log_nonneg (one_le_two : (1 : ℝ) ≤ 2)]

/-- The embedded `S`-units form a discrete subgroup of `GL₁(𝔸_{F,S})`. -/
instance discreteTopology_sUnitSubgroup (S : Finset (HeightOneSpectrum (𝓞 F))) :
    DiscreteTopology (sUnitSubgroup F S) := by
  let W : Set (SIdeleGroup F S) :=
    (⋂ w : InfinitePlace F,
      {g | ‖(sIdeleInfiniteCoord w g : w.Completion)‖ < 2} ∩
      {g | ‖(sIdeleInfiniteCoord w g⁻¹ : w.Completion)‖ < 2}) ∩
    (⋂ v : S,
      {g | ‖(sIdeleFiniteCoord v g : v.1.adicCompletion F)‖ < 2} ∩
      {g | ‖(sIdeleFiniteCoord v g⁻¹ : v.1.adicCompletion F)‖ < 2})
  have hWopen : IsOpen W := by
    refine IsOpen.inter ?_ ?_
    · refine isOpen_iInter_of_finite fun w ↦ IsOpen.inter ?_ ?_
      · exact isOpen_lt
          (continuous_norm.comp (Units.continuous_val.comp (continuous_sIdeleInfiniteCoord w)))
          continuous_const
      · exact isOpen_lt
          (continuous_norm.comp
            (Units.continuous_val.comp ((continuous_sIdeleInfiniteCoord w).comp continuous_inv)))
          continuous_const
    · refine isOpen_iInter_of_finite fun v ↦ IsOpen.inter ?_ ?_
      · exact isOpen_lt
          (continuous_norm.comp (Units.continuous_val.comp (continuous_sIdeleFiniteCoord v)))
          continuous_const
      · exact isOpen_lt
          (continuous_norm.comp
            (Units.continuous_val.comp ((continuous_sIdeleFiniteCoord v).comp continuous_inv)))
          continuous_const
  have h1W : (1 : SIdeleGroup F S) ∈ W := by
    simp only [W, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, inv_one, map_one,
      Units.val_one, norm_one]
    exact ⟨fun _ ↦ ⟨one_lt_two, one_lt_two⟩, fun _ ↦ ⟨one_lt_two, one_lt_two⟩⟩
  have hfin : (sUnitEmbedding (F := F) (S := S) ⁻¹' W).Finite := by
    have hB : {u : (S : Set (HeightOneSpectrum (𝓞 F))).unit F |
        Height.logHeight₁ ((u : Fˣ) : F) ≤
          (NumberField.Units.rank F + S.card) * (2 * Real.log 2)}.Finite :=
      (NumberField.finite_setOfPred_logHeight₁_le (K := F) _).preimage
        (Units.val_injective.comp Subtype.val_injective).injOn
    refine hB.subset fun u hu ↦ ?_
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, W] at hu
    exact logHeight₁_le_of_norm_le_two u
      (fun w ↦ ⟨(hu.1 w).1.le, (hu.1 w).2.le⟩)
      (fun v ↦ ⟨(hu.2 v).1.le, (hu.2 v).2.le⟩)
  exact (sUnitEmbedding (F := F) (S := S)).discreteTopology_range_of_finite_preimage
    (hWopen.mem_nhds h1W) hfin

/-- The embedded `S`-units form a closed subgroup of `GL₁(𝔸_{F,S})`. -/
theorem isClosed_sUnitSubgroup (S : Finset (HeightOneSpectrum (𝓞 F))) :
    IsClosed (sUnitSubgroup F S : Set (SIdeleGroup F S)) :=
  Subgroup.isClosed_of_discreteTopology

variable (F) in
/-- The `S`-idele class group `J_{F,S} = GL₁(𝔸_{F,S}) / O_{F,S}ˣ`. -/
abbrev SIdeleClassGroup (S : Finset (HeightOneSpectrum (𝓞 F))) : Type _ :=
  SIdeleGroup F S ⧸ sUnitSubgroup F S

/-- The `S`-idele class group is Hausdorff (in fact `T3`). -/
instance instT3SpaceSIdeleClassGroup (S : Finset (HeightOneSpectrum (𝓞 F))) :
    T3Space (SIdeleClassGroup F S) := by
  have : IsClosed (sUnitSubgroup F S : Set (SIdeleGroup F S)) := isClosed_sUnitSubgroup S
  infer_instance

/-- The continuous `S`-idelic norm descended to the `S`-idele class group `J_{F,S}`. -/
def sIdeleClassNorm {S : Finset (HeightOneSpectrum (𝓞 F))} :
    SIdeleClassGroup F S →ₜ* ℝ≥0ˣ where
  toMonoidHom := QuotientGroup.lift (sUnitSubgroup F S)
    (sIdeleNorm (F := F) (S := S)).toMonoidHom (sUnitSubgroup_le_ker_sIdeleNorm S)
  continuous_toFun :=
    (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr
      (sIdeleNorm (F := F) (S := S)).continuous

@[simp]
theorem sIdeleClassNorm_mk {S : Finset (HeightOneSpectrum (𝓞 F))} (g : SIdeleGroup F S) :
    sIdeleClassNorm (g : SIdeleClassGroup F S) = sIdeleNorm g :=
  QuotientGroup.lift_mk (sUnitSubgroup F S) (sUnitSubgroup_le_ker_sIdeleNorm S) g

/-- The `S`-idele class norm is surjective onto `ℝ≥0ˣ`. -/
theorem sIdeleClassNorm_surjective (S : Finset (HeightOneSpectrum (𝓞 F))) :
    Function.Surjective (sIdeleClassNorm (F := F) (S := S)) :=
  QuotientGroup.lift_surjective_of_surjective (sUnitSubgroup F S)
    (sIdeleNorm (F := F) (S := S)).toMonoidHom (sIdeleNorm_surjective S)
    (sUnitSubgroup_le_ker_sIdeleNorm S)

variable (F) in
/-- The norm-one `S`-idele class group `J_{F,S}¹ = ker |·|_{F,S}`. -/
def sIdeleClassNormOne (S : Finset (HeightOneSpectrum (𝓞 F))) :
    Subgroup (SIdeleClassGroup F S) :=
  (sIdeleClassNorm (F := F) (S := S)).toMonoidHom.ker

@[simp, grind =]
theorem mem_sIdeleClassNormOne_iff {S : Finset (HeightOneSpectrum (𝓞 F))}
    {c : SIdeleClassGroup F S} :
    c ∈ sIdeleClassNormOne F S ↔ sIdeleClassNorm c = 1 :=
  Iff.rfl

/-- The norm-one `S`-idele class group is closed in `J_{F,S}`. -/
theorem isClosed_sIdeleClassNormOne (S : Finset (HeightOneSpectrum (𝓞 F))) :
    IsClosed (sIdeleClassNormOne F S : Set (SIdeleClassGroup F S)) := by
  have h : (sIdeleClassNormOne F S : Set (SIdeleClassGroup F S)) =
      (sIdeleClassNorm (F := F) (S := S)) ⁻¹' {(1 : ℝ≥0ˣ)} := by
    ext c
    simp
  rw [h]
  exact isClosed_singleton.preimage (sIdeleClassNorm (F := F) (S := S)).continuous

/-- The continuous section `ℝ≥0ˣ →ₜ* J_{F,S}` of the `S`-idele class norm at an infinite place
`w`. -/
def sIdeleClassNormSection {S : Finset (HeightOneSpectrum (𝓞 F))} (w : InfinitePlace F) :
    ℝ≥0ˣ →ₜ* SIdeleClassGroup F S where
  toMonoidHom := (QuotientGroup.mk' (sUnitSubgroup F S)).comp
    (sIdeleNormSection (F := F) (S := S) w).toMonoidHom
  continuous_toFun := continuous_quot_mk.comp (sIdeleNormSection (F := F) (S := S) w).continuous

/-- The section of the `S`-idele class norm at `w` is the class of the section of the `S`-idelic
norm. -/
theorem sIdeleClassNormSection_apply {S : Finset (HeightOneSpectrum (𝓞 F))}
    (w : InfinitePlace F) (t : ℝ≥0ˣ) :
    sIdeleClassNormSection (S := S) w t =
      (sIdeleNormSection (S := S) w t : SIdeleClassGroup F S) :=
  (rfl)

@[simp]
theorem sIdeleClassNorm_sIdeleClassNormSection {S : Finset (HeightOneSpectrum (𝓞 F))}
    (w : InfinitePlace F) (t : ℝ≥0ˣ) :
    sIdeleClassNorm (sIdeleClassNormSection (S := S) w t) = t := by
  rw [sIdeleClassNormSection_apply, sIdeleClassNorm_mk, sIdeleNorm_sIdeleNormSection]

/-- Any continuous homomorphic section `τ : ℝ≥0ˣ →ₜ* J_{F,S}` of the `S`-idele class norm splits
`J_{F,S}` as `J_{F,S}¹ × ℝ≥0ˣ`. -/
def sIdeleClassNormProdEquivOfSection {S : Finset (HeightOneSpectrum (𝓞 F))}
    (τ : ℝ≥0ˣ →ₜ* SIdeleClassGroup F S)
    (hτ : Function.RightInverse τ (sIdeleClassNorm (F := F) (S := S))) :
    SIdeleClassGroup F S ≃ₜ* sIdeleClassNormOne F S × ℝ≥0ˣ :=
  let f : SIdeleClassGroup F S →ₜ* ℝ≥0ˣ := sIdeleClassNorm (F := F) (S := S)
  have hN (c : SIdeleClassGroup F S) : c ∈ sIdeleClassNormOne F S ↔ f c = 1 :=
    mem_sIdeleClassNormOne_iff
  ContinuousMulEquiv.kerProdOfRightInverse (G := SIdeleClassGroup F S) (H := ℝ≥0ˣ) f τ hτ hN

@[simp]
theorem coe_sIdeleClassNormProdEquivOfSection_fst {S : Finset (HeightOneSpectrum (𝓞 F))}
    (τ : ℝ≥0ˣ →ₜ* SIdeleClassGroup F S)
    (hτ : Function.RightInverse τ (sIdeleClassNorm (F := F) (S := S)))
    (c : SIdeleClassGroup F S) :
    ((sIdeleClassNormProdEquivOfSection τ hτ c).1 : SIdeleClassGroup F S) =
      c * (τ (sIdeleClassNorm c))⁻¹ := by
  rw [sIdeleClassNormProdEquivOfSection, ContinuousMulEquiv.coe_kerProdOfRightInverse_apply_fst]

@[simp]
theorem sIdeleClassNormProdEquivOfSection_snd {S : Finset (HeightOneSpectrum (𝓞 F))}
    (τ : ℝ≥0ˣ →ₜ* SIdeleClassGroup F S)
    (hτ : Function.RightInverse τ (sIdeleClassNorm (F := F) (S := S)))
    (c : SIdeleClassGroup F S) :
    (sIdeleClassNormProdEquivOfSection τ hτ c).2 = sIdeleClassNorm c := by
  rw [sIdeleClassNormProdEquivOfSection, ContinuousMulEquiv.kerProdOfRightInverse_apply_snd]

@[simp]
theorem sIdeleClassNormProdEquivOfSection_symm_apply {S : Finset (HeightOneSpectrum (𝓞 F))}
    (τ : ℝ≥0ˣ →ₜ* SIdeleClassGroup F S)
    (hτ : Function.RightInverse τ (sIdeleClassNorm (F := F) (S := S)))
    (p : sIdeleClassNormOne F S × ℝ≥0ˣ) :
    (sIdeleClassNormProdEquivOfSection τ hτ).symm p =
      (p.1 : SIdeleClassGroup F S) * τ p.2 := by
  rw [sIdeleClassNormProdEquivOfSection, ContinuousMulEquiv.kerProdOfRightInverse_symm_apply]

omit [NumberField F] in
/-- Closed balls in an archimedean completion `F_w` are compact. -/
private lemma isCompact_closedBall_infiniteCompletion (w : InfinitePlace F) (M : ℝ) :
    IsCompact (Metric.closedBall (0 : w.Completion) M) := by
  have : ProperSpace w.Completion :=
    ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace w.Completion
  exact isCompact_closedBall (0 : w.Completion) M

/-- Closed balls in a finite adic completion `F_v` are compact. -/
private lemma isCompact_closedBall_adicCompletion (v : HeightOneSpectrum (𝓞 F)) (M : ℝ) :
    IsCompact (Metric.closedBall (0 : v.adicCompletion F) M) := by
  have hne : ∃ x : v.adicCompletion F, 1 < ‖x‖ := by
    obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer F
    refine ⟨(algebraMap F (v.adicCompletion F) π)⁻¹, ?_⟩
    rw [norm_inv, HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
      Algebra.algebraMap_self_apply, ← FinitePlace.embedding_apply, FinitePlace.norm_embedding',
      hπ, WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero, WithZero.log_exp,
      zpow_neg_one, NNReal.coe_inv, NNReal.coe_natCast, inv_inv]
    exact_mod_cast HeightOneSpectrum.one_lt_absNorm v
  let _ : NontriviallyNormedField (v.adicCompletion F) :=
    { (inferInstance : NormedField (v.adicCompletion F)) with non_trivial := hne }
  have : WeaklyLocallyCompactSpace (v.adicCompletion F) := inferInstance
  have : ProperSpace (v.adicCompletion F) :=
    ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace (v.adicCompletion F)
  exact isCompact_closedBall (0 : v.adicCompletion F) M

/-- A closed coordinatewise norm box in `𝔸_{F,S}` is compact. -/
private lemma isCompact_sAdeleBox (S : Finset (HeightOneSpectrum (𝓞 F))) (M : ℝ) :
    IsCompact ({a : SAdeleRing F S |
      (∀ w : InfinitePlace F, ‖a.1 w‖ ≤ M) ∧
        ∀ v : S, ‖a.2 v‖ ≤ M}) := by
  have h1 : IsCompact {x : InfiniteAdeleRing F | ∀ w : InfinitePlace F, ‖x w‖ ≤ M} := by
    have hset : {x : InfiniteAdeleRing F | ∀ w : InfinitePlace F, ‖x w‖ ≤ M} =
        Set.pi Set.univ (fun w : InfinitePlace F ↦ Metric.closedBall (0 : w.Completion) M) := by
      ext x
      change (∀ w : InfinitePlace F, ‖x w‖ ≤ M) ↔
        ∀ w ∈ (Set.univ : Set (InfinitePlace F)), x w ∈ Metric.closedBall (0 : w.Completion) M
      simp [Metric.mem_closedBall, dist_zero_right]
    rw [hset]
    exact isCompact_univ_pi fun w ↦ isCompact_closedBall_infiniteCompletion w M
  have h2 : IsCompact {y : (v : S) → v.1.adicCompletion F | ∀ v : S, ‖y v‖ ≤ M} := by
    have hset : {y : (v : S) → v.1.adicCompletion F | ∀ v : S, ‖y v‖ ≤ M} =
        Set.pi Set.univ (fun v : S ↦ Metric.closedBall (0 : v.1.adicCompletion F) M) := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_univ_pi, Metric.mem_closedBall, dist_zero_right]
    rw [hset]
    exact isCompact_univ_pi fun v ↦ isCompact_closedBall_adicCompletion v.1 M
  exact h1.prod h2

/-- **The norm-one `S`-idele class group `J_{F,S}¹` is compact.** By cocompactness of the `S`-unit
lattice, every norm-one `S`-idele can be translated by an `S`-unit into a fixed compact box in
`GL₁(𝔸_{F,S})`. -/
theorem isCompact_sIdeleClassNormOne (S : Finset (HeightOneSpectrum (𝓞 F))) :
    IsCompact (sIdeleClassNormOne F S : Set (SIdeleClassGroup F S)) := by
  classical
  obtain ⟨R, _, happrox⟩ := TauCeti.NumberField.SUnit.exists_forall_abs_log_sub_le (K := F) S
  set M : ℝ := Real.exp R
  set C : Set (SAdeleRing F S) :=
    {a | (∀ w : InfinitePlace F, ‖a.1 w‖ ≤ M) ∧ ∀ v : S, ‖a.2 v‖ ≤ M}
  have hC : IsCompact C := isCompact_sAdeleBox S M
  set W : Set (SIdeleGroup F S) :=
    {g | (g : SAdeleRing F S) ∈ C ∧ ((g⁻¹ : SIdeleGroup F S) : SAdeleRing F S) ∈ C}
  have hW : IsCompact W :=
    Units.isClosedEmbedding_embedProduct.isCompact_preimage
      (hC.prod (MulOpposite.opHomeomorph.symm.isCompact_preimage.mpr hC))
  have hq : Continuous (QuotientGroup.mk : SIdeleGroup F S → SIdeleClassGroup F S) :=
    continuous_quot_mk
  refine (hW.image hq).of_isClosed_subset (isClosed_sIdeleClassNormOne S) ?_
  intro c hc
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
  have hg1 : sIdeleNorm g = 1 := by
    have hc' : (g : SIdeleClassGroup F S) ∈ sIdeleClassNormOne F S := hc
    rwa [mem_sIdeleClassNormOne_iff, sIdeleClassNorm_mk] at hc'
  have hsum :
      (∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log ‖(sIdeleInfiniteCoord w g : w.Completion)‖) +
        ∑ v ∈ S, Real.log (if hv : v ∈ S then
          ‖(sIdeleFiniteCoord ⟨v, hv⟩ g : v.adicCompletion F)‖ else 1) = 0 := by
    have hlog := log_sIdeleNorm g
    rw [hg1, Units.val_one, NNReal.coe_one, Real.log_one] at hlog
    rw [← Finset.sum_coe_sort S]
    have hfin : ∑ v : S, Real.log (if hv : v.1 ∈ S then
        ‖(sIdeleFiniteCoord ⟨v.1, hv⟩ g : v.1.adicCompletion F)‖ else 1) =
        ∑ v : S, Real.log ‖(sIdeleFiniteCoord v g : v.1.adicCompletion F)‖ := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      simp [v.2]
    rw [hfin]
    exact hlog.symm
  obtain ⟨u, hu_inf, hu_fin⟩ := happrox
    (fun w ↦ (w.mult : ℝ) * Real.log ‖(sIdeleInfiniteCoord w g : w.Completion)‖)
    (fun v ↦ Real.log (if hv : v ∈ S then
      ‖(sIdeleFiniteCoord ⟨v, hv⟩ g : v.adicCompletion F)‖ else 1))
    hsum
  set g' : SIdeleGroup F S := g * (sUnitEmbedding u)⁻¹
  refine ⟨g', ?_, ?_⟩
  · have hinf_bound (w : InfinitePlace F) :
        ‖(sIdeleInfiniteCoord w g' : w.Completion)‖ ≤ M ∧
          ‖(sIdeleInfiniteCoord w g'⁻¹ : w.Completion)‖ ≤ M := by
      have hgw_pos : 0 < ‖(sIdeleInfiniteCoord w g : w.Completion)‖ :=
        norm_pos_iff.mpr (sIdeleInfiniteCoord w g).ne_zero
      have huw_pos : 0 < w ((u : Fˣ) : F) := InfinitePlace.pos_iff.mpr (u : Fˣ).ne_zero
      have hmult_ge : (1 : ℝ) ≤ (w.mult : ℝ) := by
        have hm : 1 ≤ w.mult := Nat.one_le_iff_ne_zero.mpr w.mult_ne_zero
        exact_mod_cast hm
      have habs_log : |Real.log ‖(sIdeleInfiniteCoord w g : w.Completion)‖ -
          Real.log (w ((u : Fˣ) : F))| ≤ R := by
        have h1 := hu_inf w
        rw [← mul_sub, abs_mul, Nat.abs_cast, abs_sub_comm] at h1
        exact le_trans (le_mul_of_one_le_left (abs_nonneg _) hmult_ge) h1
      have hnorm_g' : ‖(sIdeleInfiniteCoord w g' : w.Completion)‖ =
          ‖(sIdeleInfiniteCoord w g : w.Completion)‖ / w ((u : Fˣ) : F) := by
        rw [show sIdeleInfiniteCoord w g' =
          sIdeleInfiniteCoord w g * (sIdeleInfiniteCoord w (sUnitEmbedding u))⁻¹ from by
          simp [g', map_mul, map_inv],
          Units.val_mul, norm_mul, Units.val_inv_eq_inv_val, norm_inv,
          norm_sIdeleInfiniteCoord_sUnitEmbedding, div_eq_mul_inv]
      have hnorm_g'inv : ‖(sIdeleInfiniteCoord w g'⁻¹ : w.Completion)‖ =
          w ((u : Fˣ) : F) / ‖(sIdeleInfiniteCoord w g : w.Completion)‖ := by
        rw [map_inv, Units.val_inv_eq_inv_val, norm_inv, hnorm_g', inv_div]
      rw [hnorm_g', hnorm_g'inv]
      rw [abs_le] at habs_log
      refine ⟨?_, ?_⟩
      · rw [← Real.exp_log (div_pos hgw_pos huw_pos), Real.log_div hgw_pos.ne' huw_pos.ne']
        exact Real.exp_le_exp.mpr habs_log.2
      · rw [← Real.exp_log (div_pos huw_pos hgw_pos), Real.log_div huw_pos.ne' hgw_pos.ne']
        exact Real.exp_le_exp.mpr (by linarith)
    have hfin_bound (v : S) :
        ‖(sIdeleFiniteCoord v g' : v.1.adicCompletion F)‖ ≤ M ∧
          ‖(sIdeleFiniteCoord v g'⁻¹ : v.1.adicCompletion F)‖ ≤ M := by
      have hgv_pos : 0 < ‖(sIdeleFiniteCoord v g : v.1.adicCompletion F)‖ :=
        norm_pos_iff.mpr (sIdeleFiniteCoord v g).ne_zero
      have huv_pos : 0 < FinitePlace.mk v.1 ((u : Fˣ) : F) :=
        FinitePlace.pos_iff.mpr (u : Fˣ).ne_zero
      have habs_log : |Real.log ‖(sIdeleFiniteCoord v g : v.1.adicCompletion F)‖ -
          Real.log (FinitePlace.mk v.1 ((u : Fˣ) : F))| ≤ R := by
        have h1 := hu_fin v.1 v.2
        rw [dite_eq_left v.2] at h1
        rwa [abs_sub_comm] at h1
      have hnorm_g' : ‖(sIdeleFiniteCoord v g' : v.1.adicCompletion F)‖ =
          ‖(sIdeleFiniteCoord v g : v.1.adicCompletion F)‖ / FinitePlace.mk v.1 ((u : Fˣ) : F) := by
        rw [show sIdeleFiniteCoord v g' =
          sIdeleFiniteCoord v g * (sIdeleFiniteCoord v (sUnitEmbedding u))⁻¹ from by
          simp [g', map_mul, map_inv],
          Units.val_mul, norm_mul, Units.val_inv_eq_inv_val, norm_inv,
          norm_sIdeleFiniteCoord_sUnitEmbedding, div_eq_mul_inv]
      have hnorm_g'inv : ‖(sIdeleFiniteCoord v g'⁻¹ : v.1.adicCompletion F)‖ =
          FinitePlace.mk v.1 ((u : Fˣ) : F) / ‖(sIdeleFiniteCoord v g : v.1.adicCompletion F)‖ := by
        rw [map_inv, Units.val_inv_eq_inv_val, norm_inv, hnorm_g', inv_div]
      rw [hnorm_g', hnorm_g'inv]
      rw [abs_le] at habs_log
      refine ⟨?_, ?_⟩
      · rw [← Real.exp_log (div_pos hgv_pos huv_pos), Real.log_div hgv_pos.ne' huv_pos.ne']
        exact Real.exp_le_exp.mpr habs_log.2
      · rw [← Real.exp_log (div_pos huv_pos hgv_pos), Real.log_div huv_pos.ne' hgv_pos.ne']
        exact Real.exp_le_exp.mpr (by linarith)
    exact ⟨⟨fun w ↦ (hinf_bound w).1, fun v ↦ (hfin_bound v).1⟩,
      ⟨fun w ↦ (hinf_bound w).2, fun v ↦ (hfin_bound v).2⟩⟩
  · rw [QuotientGroup.eq]
    have hmul : g'⁻¹ * g = sUnitEmbedding u := by
      simp [g', mul_assoc]
    rw [hmul]
    exact ⟨u, rfl⟩

/-- **The norm-one `S`-idele class group `J_{F,S}¹` is a compact space.** -/
instance compactSpace_sIdeleClassNormOne (S : Finset (HeightOneSpectrum (𝓞 F))) :
    CompactSpace (sIdeleClassNormOne F S) :=
  isCompact_iff_compactSpace.mp (isCompact_sIdeleClassNormOne S)

section TopologyInstanceChecks

example (S : Finset (HeightOneSpectrum (𝓞 F))) : T2Space (SAdeleRing F S) := inferInstance

example (S : Finset (HeightOneSpectrum (𝓞 F))) : LocallyCompactSpace (SAdeleRing F S) :=
  inferInstance

example (S : Finset (HeightOneSpectrum (𝓞 F))) : SecondCountableTopology (SAdeleRing F S) :=
  inferInstance

example (S : Finset (HeightOneSpectrum (𝓞 F))) : T2Space (SIdeleGroup F S) := inferInstance

example (S : Finset (HeightOneSpectrum (𝓞 F))) : LocallyCompactSpace (SIdeleGroup F S) :=
  inferInstance

example (S : Finset (HeightOneSpectrum (𝓞 F))) : SecondCountableTopology (SIdeleGroup F S) :=
  inferInstance

example (S : Finset (HeightOneSpectrum (𝓞 F))) : T2Space (SIdeleClassGroup F S) := inferInstance

example (S : Finset (HeightOneSpectrum (𝓞 F))) : LocallyCompactSpace (SIdeleClassGroup F S) :=
  inferInstance

example (S : Finset (HeightOneSpectrum (𝓞 F))) : SecondCountableTopology (SIdeleClassGroup F S) :=
  inferInstance

example (S : Finset (HeightOneSpectrum (𝓞 F))) : T2Space (sIdeleClassNormOne F S) := inferInstance

example (S : Finset (HeightOneSpectrum (𝓞 F))) : CompactSpace (sIdeleClassNormOne F S) :=
  inferInstance

end TopologyInstanceChecks

end SIdeleClassGroup

end NumberField.AdelicTheta.SUnitDecay
