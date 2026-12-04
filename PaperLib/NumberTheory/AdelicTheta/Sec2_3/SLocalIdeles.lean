/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.NumberField.AdeleRing
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Algebra.Group.Units
public import TauCeti.NumberTheory.LocalField.Topology
public import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Basic
public import TauCeti.NumberTheory.NumberField.Global.Adeles.LocallyCompact
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Basic
public import TauCeti.NumberTheory.NumberField.Global.Ideles.GaloisAction
public import TauCeti.NumberTheory.NumberField.Global.Ideles.LocallyCompact
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Basic
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Compact
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.One
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Splitting
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Real
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
public import TauCeti.RingTheory.DedekindDomain.SInteger.Basic
public import TauCeti.RingTheory.DedekindDomain.SInteger.Unit

import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import TauCeti.NumberTheory.NumberField.Global.Adeles.Discrete
import TauCeti.NumberTheory.NumberField.Global.Places.Basic
import TauCeti.NumberTheory.NumberField.SUnits.Lattice

/-!
# `S`-Local Adeles, `S`-Local Ideles, and `S`-Idele Classes

For a number field `F` and a finite set `S` of finite places of `F` (so the full set of places
under consideration is `S` together with all archimedean places of `F`), this module constructs
the canonical `S`-local adelic and idelic objects on top of Mathlib and `TauCeti`:

- The **`S`-local adele ring** `A_{F,S} = F_∞ × ∏_{v ∈ S} F_v` (`SLocalAdeleRing F S`),
  a locally compact Hausdorff second-countable topological commutative ring, together with the
  diagonal embedding of the `S`-integers `𝒪_{F,S} ↪ A_{F,S}` (`sIntegerEmbedding F S`), proved to
  be a discrete closed subring of `A_{F,S}`.
- The **`S`-local idele group** `GL_1(A_{F,S}) = A_{F,S}ˣ` (`SLocalIdeleGroup F S`),
  the **norm homomorphism** `|·|_{F,S} : A_{F,S}ˣ →ₜ* ℝ>0` (`sLocalIdeleNorm F S`),
  the **norm-one subgroup** `GL_1(A_{F,S})^1` (`sLocalIdeleNormOne F S`),
  its continuous **splitting** `GL_1(A_{F,S}) ≃ₜ* GL_1(A_{F,S})^1 × ℝ>0`
  (`sLocalIdeleNormOneProdEquiv`), and the diagonal embedding of the `S`-units
  `𝒪_{F,S}ˣ ↪ GL_1(A_{F,S})^1` (`sUnitEmbedding F S`), proved to be discrete and closed.
- The **`S`-local idele class group** `J_{F,S} = GL_1(A_{F,S}) / 𝒪_{F,S}ˣ`
  (`SLocalIdeleClassGroup F S`) and its **norm-one subgroup**
  `J_{F,S}^1 = GL_1(A_{F,S})^1 / 𝒪_{F,S}ˣ` (`SLocalIdeleClassNormOne F S`).
- **Compactness and Hausdorffness of `J_{F,S}^1`**: `J_{F,S}^1` is compact Hausdorff (and
  second-countable), proved directly from `TauCeti`'s cocompactness of the `S`-unit lattice
  (`TauCeti.NumberField.SUnit.exists_forall_abs_log_sub_le`), the compactness of norm-one shells
  at the archimedean places and valuation spheres at the finite places `v ∈ S`, and the discrete
  closedness of `𝒪_{F,S}ˣ` in `GL_1(A_{F,S})^1`.

## Main declarations

- `NumberField.SLocalAdeleRing`, `NumberField.SLocalFiniteAdeleRing`,
  `NumberField.sIntegerEmbedding`, `NumberField.discreteTopology_sIntegerSubgroup`,
  `NumberField.isClosed_sIntegerSubgroup`
- `NumberField.SLocalIdeleGroup`, `NumberField.sLocalIdeleNorm`,
  `NumberField.sLocalIdeleNormOne`, `NumberField.sLocalIdeleNormSection`,
  `NumberField.sLocalIdeleNormOneProdEquiv`
- `NumberField.sUnitEmbedding`, `NumberField.sUnitSubgroup`, `NumberField.sUnitSubgroupNormOne`,
  `NumberField.isClosed_sUnitSubgroup`, `NumberField.isClosed_sUnitSubgroupNormOne`
- `NumberField.SLocalIdeleClassGroup`, `NumberField.SLocalIdeleClassNormOne`,
  `NumberField.sLocalIdeleClassNorm`, `NumberField.compactSpace_sLocalIdeleClassNormOne`,
  `NumberField.instT2SpaceSLocalIdeleClassNormOne`

## References

- J. W. S. Cassels and A. Fröhlich (eds.), *Algebraic Number Theory*, Chapter II, §§14–16.
- J. Neukirch, *Algebraic Number Theory*, Chapter VI, §§1–2.
- A. Weil, *Basic Number Theory*, Chapter IV.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField NumberField.InfinitePlace
  TauCeti TauCeti.GlobalNumberFields Topology
open scoped NNReal NumberField

namespace NumberField

variable (F : Type*) [Field F] [NumberField F]
variable (S : Finset (HeightOneSpectrum (𝓞 F)))

/-! ### `S`-Local Finite Adeles and `S`-Local Adeles -/

/-- The finite part `∏_{v ∈ S} F_v` of the `S`-local adele ring of `F`. -/
abbrev SLocalFiniteAdeleRing : Type _ :=
  ∀ v : S, v.1.adicCompletion F

/-- The **`S`-local adele ring** `A_{F,S} = F_∞ × ∏_{v ∈ S} F_v` of a number field `F` with
respect to a finite set `S` of finite places (together with all archimedean places of `F`). -/
abbrev SLocalAdeleRing : Type _ :=
  InfiniteAdeleRing F × SLocalFiniteAdeleRing F S

/-- The **`S`-local idele group** `GL_1(A_{F,S}) = A_{F,S}ˣ`, equipped with its topological-group
units topology. -/
abbrev SLocalIdeleGroup : Type _ :=
  (SLocalAdeleRing F S)ˣ

instance instLocallyCompactSpaceSLocalFiniteAdeleRing :
    LocallyCompactSpace (SLocalFiniteAdeleRing F S) :=
  Pi.locallyCompactSpace_of_finite

instance instLocallyCompactSpaceSLocalAdeleRing :
    LocallyCompactSpace (SLocalAdeleRing F S) :=
  inferInstance

instance instT2SpaceSLocalFiniteAdeleRing : T2Space (SLocalFiniteAdeleRing F S) :=
  inferInstance

instance instT2SpaceSLocalAdeleRing : T2Space (SLocalAdeleRing F S) :=
  inferInstance

instance instLocallyCompactSpaceSLocalIdeleGroup :
    LocallyCompactSpace (SLocalIdeleGroup F S) :=
  inferInstance

instance instT2SpaceSLocalIdeleGroup : T2Space (SLocalIdeleGroup F S) :=
  inferInstance

/-- The infinite adele ring of a number field is second countable, being homeomorphic to the
finite-dimensional Minkowski mixed space. -/
instance instSecondCountableTopologyInfiniteAdeleRing :
    SecondCountableTopology (InfiniteAdeleRing F) :=
  (InfiniteAdeleRing.homeomorphMixedSpace F).secondCountableTopology

instance instSecondCountableTopologySLocalFiniteAdeleRing :
    SecondCountableTopology (SLocalFiniteAdeleRing F S) :=
  inferInstance

instance instSecondCountableTopologySLocalAdeleRing :
    SecondCountableTopology (SLocalAdeleRing F S) :=
  inferInstance

instance instSecondCountableTopologySLocalIdeleGroup :
    SecondCountableTopology (SLocalIdeleGroup F S) := by
  have _ : SecondCountableTopology (SLocalAdeleRing F S)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.secondCountableTopology
  exact Units.isEmbedding_embedProduct.secondCountableTopology

/-! ### Coordinate projections and diagonal embeddings -/

variable {F S}

/-- The infinite coordinate of an `S`-local idele at an infinite place `w`. -/
def sLocalIdeleInfCoord (w : InfinitePlace F) :
    SLocalIdeleGroup F S →* w.Completionˣ :=
  Units.map ((Pi.evalMonoidHom _ w).comp
    (MonoidHom.fst (InfiniteAdeleRing F) (SLocalFiniteAdeleRing F S)))

/-- The finite coordinate of an `S`-local idele at a finite place `v ∈ S`. -/
def sLocalIdeleFinCoord (v : S) :
    SLocalIdeleGroup F S →* (v.1.adicCompletion F)ˣ :=
  Units.map ((Pi.evalMonoidHom _ v).comp
    (MonoidHom.snd (InfiniteAdeleRing F) (SLocalFiniteAdeleRing F S)))

@[simp]
theorem coe_sLocalIdeleInfCoord (w : InfinitePlace F) (g : SLocalIdeleGroup F S) :
    (sLocalIdeleInfCoord w g : w.Completion) = (g : SLocalAdeleRing F S).1 w :=
  (rfl)

@[simp]
theorem coe_sLocalIdeleFinCoord (v : S) (g : SLocalIdeleGroup F S) :
    (sLocalIdeleFinCoord v g : v.1.adicCompletion F) = (g : SLocalAdeleRing F S).2 v :=
  (rfl)

@[continuity, fun_prop]
theorem continuous_sLocalIdeleInfCoord (w : InfinitePlace F) :
    Continuous (sLocalIdeleInfCoord (F := F) (S := S) w) :=
  ((continuous_apply w).comp continuous_fst).units_map _

@[continuity, fun_prop]
theorem continuous_sLocalIdeleFinCoord (v : S) :
    Continuous (sLocalIdeleFinCoord (F := F) (S := S) v) :=
  ((continuous_apply v).comp continuous_snd).units_map _

/-- Two `S`-local ideles with the same coordinates at all infinite places and all places in `S`
are equal. -/
@[ext]
theorem SLocalIdeleGroup.ext {g₁ g₂ : SLocalIdeleGroup F S}
    (hinf : ∀ w : InfinitePlace F, sLocalIdeleInfCoord w g₁ = sLocalIdeleInfCoord w g₂)
    (hfin : ∀ v : S, sLocalIdeleFinCoord v g₁ = sLocalIdeleFinCoord v g₂) : g₁ = g₂ := by
  refine Units.ext (Prod.ext (funext fun w ↦ ?_) (funext fun v ↦ ?_))
  · exact congrArg Units.val (hinf w)
  · exact congrArg Units.val (hfin v)

variable (F S)

/-- The diagonal ring homomorphism from `F` into `A_{F,S} = F_∞ × ∏_{v ∈ S} F_v`. -/
def sLocalAdeleDiag : F →+* SLocalAdeleRing F S :=
  RingHom.prod (algebraMap F (InfiniteAdeleRing F))
    (RingHom.pi fun v : S ↦ algebraMap F (v.1.adicCompletion F))

@[simp]
theorem sLocalAdeleDiag_fst (x : F) (w : InfinitePlace F) :
    (sLocalAdeleDiag F S x).1 w = algebraMap F w.Completion x :=
  (rfl)

@[simp]
theorem sLocalAdeleDiag_snd (x : F) (v : S) :
    (sLocalAdeleDiag F S x).2 v = algebraMap F (v.1.adicCompletion F) x :=
  (rfl)

/-- The diagonal embedding of `F` into `A_{F,S}` is injective (already at any infinite place). -/
theorem sLocalAdeleDiag_injective : Function.Injective (sLocalAdeleDiag F S) := by
  intro x y hxy
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  have hw := congrFun (congrArg Prod.fst hxy) w
  exact (algebraMap F w.Completion).injective hw

/-- The diagonal ring embedding of the `S`-integers `𝒪_{F,S}` into `A_{F,S}`. -/
def sIntegerEmbedding : (S : Set (HeightOneSpectrum (𝓞 F))).integer F →+* SLocalAdeleRing F S :=
  (sLocalAdeleDiag F S).comp
    ((S : Set (HeightOneSpectrum (𝓞 F))).integer F).val.toRingHom

@[simp]
theorem sIntegerEmbedding_fst (x : (S : Set (HeightOneSpectrum (𝓞 F))).integer F)
    (w : InfinitePlace F) :
    (sIntegerEmbedding F S x).1 w = algebraMap F w.Completion (x : F) :=
  (rfl)

@[simp]
theorem sIntegerEmbedding_snd (x : (S : Set (HeightOneSpectrum (𝓞 F))).integer F) (v : S) :
    (sIntegerEmbedding F S x).2 v = algebraMap F (v.1.adicCompletion F) (x : F) :=
  (rfl)

theorem sIntegerEmbedding_fst_eq (x : (S : Set (HeightOneSpectrum (𝓞 F))).integer F) :
    (sIntegerEmbedding F S x).1 = algebraMap F (InfiniteAdeleRing F) (x : F) :=
  (rfl)

theorem sIntegerEmbedding_injective : Function.Injective (sIntegerEmbedding F S) :=
  (sLocalAdeleDiag_injective F S).comp Subtype.val_injective

/-- The additive subgroup of `A_{F,S}` given by the diagonal image of `𝒪_{F,S}`. -/
def sIntegerSubgroup : AddSubgroup (SLocalAdeleRing F S) :=
  (sIntegerEmbedding F S).toAddMonoidHom.range

/-- An `S`-integer whose absolute value is strictly less than `1` at every infinite place and at
most `1` at every finite place in `S` must be `0`. -/
theorem eq_zero_of_mem_sInteger_of_bounds {x : F}
    (hxS : x ∈ (S : Set (HeightOneSpectrum (𝓞 F))).integer F)
    (hinf : ∀ w : InfinitePlace F, ‖algebraMap F w.Completion x‖ < 1)
    (hfin : ∀ v : S, ‖algebraMap F (v.1.adicCompletion F) x‖ ≤ 1) : x = 0 := by
  have hint : ∀ v : HeightOneSpectrum (𝓞 F), v.valuation F x ≤ 1 := by
    intro v
    by_cases hv : v ∈ S
    · have hnorm : FinitePlace.mk v x ≤ 1 := by
        rw [FinitePlace.mk_apply]
        exact hfin ⟨v, hv⟩
      exact (FinitePlace.mk_apply_le_one_iff v x).mp hnorm
    · exact (Set.mem_integer_iff F (S : Set (HeightOneSpectrum (𝓞 F)))).mp hxS v hv
  obtain ⟨y, hy⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one F x hint
  refine eq_zero_of_forall_norm_lt_one_of_mem_integralAdeles (K := F) (fun w ↦ ?_) ?_
  · exact hinf w
  · rw [NumberField.AdeleRing.algebraMap_snd_def]
    exact (FiniteAdeleRing.algebraMap_mem_integralAdeles_iff (R := 𝓞 F) x).mpr ⟨y, hy⟩

/-- **`𝒪_{F,S}` is discrete in `A_{F,S}`.** An explicit open neighborhood of `0` meeting
`𝒪_{F,S}` only at `0` is `{a ∈ A_{F,S} | ∀ w | ∞, ‖a_w‖ < 1 ∧ ∀ v ∈ S, a_v ∈ 𝒪_v}`. -/
instance discreteTopology_sIntegerSubgroup :
    DiscreteTopology (sIntegerSubgroup F S) := by
  let U : Set (SLocalAdeleRing F S) :=
    (⋂ w : InfinitePlace F, {a | ‖a.1 w‖ < 1}) ∩
      (⋂ v : S, {a | a.2 v ∈ v.1.adicCompletionIntegers F})
  have hU : IsOpen U := by
    refine IsOpen.inter ?_ ?_
    · exact isOpen_iInter_of_finite fun w ↦
        isOpen_lt (continuous_norm.comp ((continuous_apply w).comp continuous_fst)) continuous_const
    · refine isOpen_iInter_of_finite fun v ↦ ?_
      have hopen : IsOpen (v.1.adicCompletionIntegers F : Set (v.1.adicCompletion F)) :=
        Valued.isOpen_integer (v.1.adicCompletion F)
      exact hopen.preimage ((continuous_apply v).comp continuous_snd)
  rw [discreteTopology_iff_isOpen_singleton_zero]
  convert hU.preimage continuous_subtype_val
  ext ⟨_, x, rfl⟩
  simp only [Set.mem_singleton_iff, Set.mem_preimage, Set.mem_inter_iff, Set.mem_iInter,
    Set.mem_ofPred_eq, U, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hx0 : x = 0 := sIntegerEmbedding_injective F S (by simpa using congrArg Subtype.val h)
    subst hx0
    exact ⟨fun w ↦ by rw [sIntegerEmbedding_fst]; simp,
      fun v ↦ by rw [sIntegerEmbedding_snd]; simp⟩
  · have hx0 : (x : F) = 0 := eq_zero_of_mem_sInteger_of_bounds F S x.2
      (fun w ↦ by simpa only [sIntegerEmbedding_fst] using h.1 w)
      (fun v ↦ by
        have hv : algebraMap F (v.1.adicCompletion F) (x : F) ∈ v.1.adicCompletionIntegers F :=
          h.2 v
        rw [← FinitePlace.mk_apply_le_one_iff_algebraMap_mem, FinitePlace.mk_apply] at hv
        exact hv)
    have : x = 0 := Subtype.ext hx0
    subst this
    apply Subtype.ext
    simp

/-- **`𝒪_{F,S}` is closed in `A_{F,S}`.** -/
theorem isClosed_sIntegerSubgroup :
    IsClosed (sIntegerSubgroup F S : Set (SLocalAdeleRing F S)) :=
  AddSubgroup.isClosed_of_discreteTopology

/-! ### `S`-Local Idele Norm and Norm-One Subgroup -/

/-- The raw real-valued `S`-local idele norm `|g|_{F,S} = ∏_{w | ∞} |g_w|_w · ∏_{v ∈ S} ‖g_v‖_v`. -/
private def sLocalIdeleNormAux (g : SLocalIdeleGroup F S) : ℝ :=
  (∏ w : InfinitePlace F, completionNormalizedAbsValue w (sLocalIdeleInfCoord w g)) *
    (∏ v : S, ‖(sLocalIdeleFinCoord v g : v.1.adicCompletion F)‖)

private lemma sLocalIdeleNormAux_pos (g : SLocalIdeleGroup F S) :
    0 < sLocalIdeleNormAux F S g := by
  refine mul_pos (Finset.prod_pos fun w _ ↦ ?_) (Finset.prod_pos fun v _ ↦ ?_)
  · rw [completionNormalizedAbsValue_apply]
    exact pow_pos (norm_pos_iff.mpr (sLocalIdeleInfCoord w g).ne_zero) _
  · exact norm_pos_iff.mpr (sLocalIdeleFinCoord v g).ne_zero

private lemma sLocalIdeleNormAux_mul (g₁ g₂ : SLocalIdeleGroup F S) :
    sLocalIdeleNormAux F S (g₁ * g₂) =
      sLocalIdeleNormAux F S g₁ * sLocalIdeleNormAux F S g₂ := by
  simp only [sLocalIdeleNormAux, map_mul, Units.val_mul, norm_mul, Finset.prod_mul_distrib]
  ring

private lemma continuous_sLocalIdeleNormAux : Continuous (sLocalIdeleNormAux F S) := by
  refine Continuous.mul ?_ ?_
  · refine continuous_finsetProd _ fun w _ ↦ ?_
    exact (continuous_completionNormalizedAbsValue w).comp
      (Units.continuous_val.comp (continuous_sLocalIdeleInfCoord w))
  · refine continuous_finsetProd _ fun v _ ↦ ?_
    exact continuous_norm.comp
      (Units.continuous_val.comp (continuous_sLocalIdeleFinCoord v))

/-- **The `S`-local idele norm** `|·|_{F,S} : GL_1(A_{F,S}) →ₜ* ℝ>0`, sending `g` to
`∏_{w | ∞} |g_w|_w · ∏_{v ∈ S} ‖g_v‖_v`. -/
def sLocalIdeleNorm : SLocalIdeleGroup F S →ₜ* ℝ≥0ˣ where
  toMonoidHom := MonoidHom.toHomUnits
    { toFun g := (sLocalIdeleNormAux F S g).toNNReal
      map_one' := by simp [sLocalIdeleNormAux]
      map_mul' g₁ g₂ := by
        rw [sLocalIdeleNormAux_mul, Real.toNNReal_mul (sLocalIdeleNormAux_pos F S g₁).le] }
  continuous_toFun := by
    have h : Continuous fun g : SLocalIdeleGroup F S ↦
        (sLocalIdeleNormAux F S g).toNNReal :=
      continuous_real_toNNReal.comp (continuous_sLocalIdeleNormAux F S)
    exact Units.continuous_iff.mpr ⟨h, (h.comp continuous_inv).congr fun g ↦ rfl⟩

/-- Real-valued formula for the `S`-local idele norm. -/
theorem coe_sLocalIdeleNorm (g : SLocalIdeleGroup F S) :
    ((sLocalIdeleNorm F S g : ℝ≥0) : ℝ) =
      (∏ w : InfinitePlace F, completionNormalizedAbsValue w (sLocalIdeleInfCoord w g)) *
        (∏ v : S, ‖(sLocalIdeleFinCoord v g : v.1.adicCompletion F)‖) :=
  Real.coe_toNNReal _ (sLocalIdeleNormAux_pos F S g).le

/-- Real-valued `S`-local idele norm, `g ↦ |g|_{F,S} ∈ (0, ∞)`. -/
def sLocalIdeleNormReal (g : SLocalIdeleGroup F S) : ℝ :=
  ((sLocalIdeleNorm F S g : ℝ≥0) : ℝ)

theorem sLocalIdeleNormReal_eq (g : SLocalIdeleGroup F S) :
    sLocalIdeleNormReal F S g = ((sLocalIdeleNorm F S g : ℝ≥0) : ℝ) :=
  (rfl)

@[simp]
theorem sLocalIdeleNormReal_one : sLocalIdeleNormReal F S 1 = 1 := by
  simp [sLocalIdeleNormReal]

@[simp]
theorem sLocalIdeleNormReal_mul (g₁ g₂ : SLocalIdeleGroup F S) :
    sLocalIdeleNormReal F S (g₁ * g₂) =
      sLocalIdeleNormReal F S g₁ * sLocalIdeleNormReal F S g₂ := by
  simp [sLocalIdeleNormReal]

@[simp]
theorem sLocalIdeleNormReal_inv (g : SLocalIdeleGroup F S) :
    sLocalIdeleNormReal F S g⁻¹ = (sLocalIdeleNormReal F S g)⁻¹ := by
  simp [sLocalIdeleNormReal]

theorem sLocalIdeleNormReal_pos (g : SLocalIdeleGroup F S) :
    0 < sLocalIdeleNormReal F S g :=
  NNReal.coe_pos.mpr (sLocalIdeleNorm F S g).ne_zero.bot_lt

@[continuity, fun_prop]
theorem continuous_sLocalIdeleNormReal : Continuous (sLocalIdeleNormReal F S) :=
  NNReal.continuous_coe.comp (Units.continuous_val.comp (sLocalIdeleNorm F S).continuous)

/-- **The norm-one `S`-local idele subgroup** `GL_1(A_{F,S})^1 = ker(|·|_{F,S})`. -/
def sLocalIdeleNormOne : Subgroup (SLocalIdeleGroup F S) :=
  (sLocalIdeleNorm F S).toMonoidHom.ker

@[simp]
theorem mem_sLocalIdeleNormOne_iff {g : SLocalIdeleGroup F S} :
    g ∈ sLocalIdeleNormOne F S ↔ sLocalIdeleNorm F S g = 1 :=
  MonoidHom.mem_ker

theorem mem_sLocalIdeleNormOne_iff_real {g : SLocalIdeleGroup F S} :
    g ∈ sLocalIdeleNormOne F S ↔ sLocalIdeleNormReal F S g = 1 := by
  rw [mem_sLocalIdeleNormOne_iff, sLocalIdeleNormReal]
  constructor
  · intro h; simp [h]
  · intro h; exact Units.ext (NNReal.eq h)

theorem isClosed_sLocalIdeleNormOne :
    IsClosed (sLocalIdeleNormOne F S : Set (SLocalIdeleGroup F S)) :=
  isClosed_singleton.preimage (sLocalIdeleNorm F S).continuous

/-- Continuous section of the `S`-local idele norm concentrated at an infinite place `w`. -/
def sLocalIdeleNormSection (w : InfinitePlace F) : ℝ≥0ˣ →ₜ* SLocalIdeleGroup F S where
  toMonoidHom :=
    (Units.map (MonoidHom.inl (InfiniteAdeleRing F) (SLocalFiniteAdeleRing F S))).comp
      ((Units.map (InfiniteAdeleRing.ofCompletion w)).comp (completionNormSection w).toMonoidHom)
  continuous_toFun := by
    have hcomp : Continuous fun t : ℝ≥0ˣ ↦
        (InfiniteAdeleRing.ofCompletion w (completionNormSection w t : w.Completion),
          (1 : SLocalFiniteAdeleRing F S)) :=
      ((InfiniteAdeleRing.continuous_ofCompletion F w).comp
        (Units.continuous_val.comp (completionNormSection w).continuous)).prodMk continuous_const
    exact Units.continuous_iff.mpr ⟨hcomp, (hcomp.comp continuous_inv).congr fun t ↦ by
      change (InfiniteAdeleRing.ofCompletion w (completionNormSection w t⁻¹ : w.Completion),
          (1 : SLocalFiniteAdeleRing F S)) =
        (((Units.map (MonoidHom.inl (InfiniteAdeleRing F) (SLocalFiniteAdeleRing F S))
            (Units.map (InfiniteAdeleRing.ofCompletion w) (completionNormSection w t)))⁻¹ :
          SLocalIdeleGroup F S) : SLocalAdeleRing F S)
      rw [← map_inv (Units.map (MonoidHom.inl (InfiniteAdeleRing F) (SLocalFiniteAdeleRing F S))),
        ← map_inv (Units.map (InfiniteAdeleRing.ofCompletion w)),
        ← map_inv (completionNormSection w)]
      rfl⟩

@[simp]
theorem sLocalIdeleInfCoord_sLocalIdeleNormSection_self (w : InfinitePlace F) (t : ℝ≥0ˣ) :
    sLocalIdeleInfCoord w (sLocalIdeleNormSection F S w t) = completionNormSection w t := by
  classical
  apply Units.ext
  change InfiniteAdeleRing.ofCompletion w (completionNormSection w t : w.Completion) w = _
  rw [InfiniteAdeleRing.ofCompletion_apply, Pi.mulSingle_eq_same]

@[simp]
theorem sLocalIdeleInfCoord_sLocalIdeleNormSection_of_ne {w w' : InfinitePlace F} (h : w' ≠ w)
    (t : ℝ≥0ˣ) :
    sLocalIdeleInfCoord w' (sLocalIdeleNormSection F S w t) = 1 := by
  classical
  apply Units.ext
  change InfiniteAdeleRing.ofCompletion w (completionNormSection w t : w.Completion) w' = 1
  rw [InfiniteAdeleRing.ofCompletion_apply, Pi.mulSingle_eq_of_ne h]

@[simp]
theorem sLocalIdeleFinCoord_sLocalIdeleNormSection (w : InfinitePlace F) (v : S) (t : ℝ≥0ˣ) :
    sLocalIdeleFinCoord v (sLocalIdeleNormSection F S w t) = 1 :=
  Units.ext rfl

/-- The section at `w` is a right inverse to `sLocalIdeleNorm`. -/
@[simp]
theorem sLocalIdeleNorm_sLocalIdeleNormSection (w : InfinitePlace F) (t : ℝ≥0ˣ) :
    sLocalIdeleNorm F S (sLocalIdeleNormSection F S w t) = t := by
  classical
  apply Units.ext; apply NNReal.eq
  rw [coe_sLocalIdeleNorm]
  have hfin : (∏ v : S, ‖(sLocalIdeleFinCoord v (sLocalIdeleNormSection F S w t) :
      v.1.adicCompletion F)‖) = 1 :=
    Finset.prod_eq_one fun v _ ↦ by simp
  rw [hfin, mul_one, Finset.prod_eq_single w
    (fun w' _ hw' ↦ by simp [sLocalIdeleInfCoord_sLocalIdeleNormSection_of_ne F S hw'])
    (by simp),
    sLocalIdeleInfCoord_sLocalIdeleNormSection_self,
    completionNormalizedAbsValue_completionNormSection]

/-- **Balanced archimedean scaling section** `δ : ℝ>0 →ₜ* GL_1(A_{F,S})`, placing the scalar
`t ^ (1 / [F : ℚ])` at every infinite place `w` and `1` at every finite place `v ∈ S`. Its
`S`-local idele norm is `t` (`sLocalIdeleNorm_sLocalIdeleBalancedScale`). -/
def sLocalIdeleBalancedScale : ℝ≥0ˣ →ₜ* SLocalIdeleGroup F S where
  toMonoidHom :=
    (Units.map (MonoidHom.inl (InfiniteAdeleRing F) (SLocalFiniteAdeleRing F S))).comp
      (Units.map (MonoidHom.pi fun w : InfinitePlace F ↦
        ((Completion.ofReal w).toMonoidHom.comp NNReal.toRealHom.toMonoidHom).comp
          (NNReal.rpowMonoidHom (Module.finrank ℚ F : ℝ)⁻¹)))
  continuous_toFun := by
    have hcomp : Continuous fun t : ℝ≥0ˣ ↦
        ((fun w : InfinitePlace F ↦
            Completion.ofReal w (((t : ℝ≥0) ^ (Module.finrank ℚ F : ℝ)⁻¹ : ℝ≥0) : ℝ)),
          (1 : SLocalFiniteAdeleRing F S)) :=
      (continuous_pi fun w ↦ (Completion.continuous_ofReal w).comp <|
        NNReal.continuous_coe.comp <|
          (NNReal.continuous_rpow_const (by positivity)).comp Units.continuous_val).prodMk
        continuous_const
    refine Units.continuous_iff.mpr ⟨hcomp, (hcomp.comp continuous_inv).congr fun t ↦ ?_⟩
    rfl

theorem coe_sLocalIdeleInfCoord_balancedScale (w : InfinitePlace F) (t : ℝ≥0ˣ) :
    (sLocalIdeleInfCoord w (sLocalIdeleBalancedScale F S t) : w.Completion) =
      Completion.ofReal w (((t : ℝ≥0) ^ (Module.finrank ℚ F : ℝ)⁻¹ : ℝ≥0) : ℝ) :=
  (rfl)

@[simp]
theorem sLocalIdeleFinCoord_balancedScale (v : S) (t : ℝ≥0ˣ) :
    sLocalIdeleFinCoord v (sLocalIdeleBalancedScale F S t) = 1 :=
  Units.ext rfl

/-- The balanced archimedean scaling `δ(t)` has `S`-local idele norm `t`. -/
@[simp]
theorem sLocalIdeleNorm_sLocalIdeleBalancedScale (t : ℝ≥0ˣ) :
    sLocalIdeleNorm F S (sLocalIdeleBalancedScale F S t) = t := by
  apply Units.ext; apply NNReal.eq
  rw [coe_sLocalIdeleNorm]
  have hfin : (∏ v : S, ‖(sLocalIdeleFinCoord v (sLocalIdeleBalancedScale F S t) :
      v.1.adicCompletion F)‖) = 1 :=
    Finset.prod_eq_one fun v _ ↦ by simp
  rw [hfin, mul_one]
  have hinf : ∀ w : InfinitePlace F,
      completionNormalizedAbsValue w (sLocalIdeleInfCoord w (sLocalIdeleBalancedScale F S t)) =
        (((t : ℝ≥0) ^ (Module.finrank ℚ F : ℝ)⁻¹ : ℝ≥0) : ℝ) ^ w.mult := fun w ↦ by
    rw [coe_sLocalIdeleInfCoord_balancedScale, completionNormalizedAbsValue_ofReal, NNReal.abs_eq]
  simp_rw [hinf]
  rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, ← NNReal.coe_pow,
    NNReal.rpow_inv_natCast_pow _ (Module.finrank_pos (R := ℚ) (M := F)).ne']

/-- The `S`-local idele norm is surjective onto `ℝ>0`. -/
theorem sLocalIdeleNorm_surjective : Function.Surjective (sLocalIdeleNorm F S) :=
  Function.RightInverse.surjective (sLocalIdeleNorm_sLocalIdeleBalancedScale F S)

/-- **Topological group splitting** `GL_1(A_{F,S}) ≃ₜ* GL_1(A_{F,S})^1 × ℝ>0` determined by an
infinite place `w`. -/
def sLocalIdeleNormOneProdEquiv (w : InfinitePlace F) :
    SLocalIdeleGroup F S ≃ₜ* sLocalIdeleNormOne F S × ℝ≥0ˣ :=
  ContinuousMulEquiv.kerProdOfRightInverse
    (sLocalIdeleNorm F S) (sLocalIdeleNormSection F S w)
    (sLocalIdeleNorm_sLocalIdeleNormSection F S w)
    (fun _ ↦ mem_sLocalIdeleNormOne_iff F S)

/-! ### `S`-Units in `GL_1(A_{F,S})^1` and `S`-Idele Classes -/

/-- The diagonal group homomorphism from `Fˣ` into `GL_1(A_{F,S})`. -/
def sLocalIdeleDiag : Fˣ →* SLocalIdeleGroup F S :=
  Units.map (sLocalAdeleDiag F S).toMonoidHom

/-- The diagonal embedding of the `S`-units `𝒪_{F,S}ˣ` into `GL_1(A_{F,S})`. -/
def sUnitEmbedding :
    (S : Set (HeightOneSpectrum (𝓞 F))).unit F →* SLocalIdeleGroup F S :=
  (sLocalIdeleDiag F S).comp (Subgroup.subtype _)

@[simp]
theorem coe_sUnitEmbedding_fst (u : (S : Set (HeightOneSpectrum (𝓞 F))).unit F)
    (w : InfinitePlace F) :
    ((sUnitEmbedding F S u : SLocalAdeleRing F S).1 w) = algebraMap F w.Completion ((u : Fˣ) : F) :=
  (rfl)

@[simp]
theorem coe_sUnitEmbedding_snd (u : (S : Set (HeightOneSpectrum (𝓞 F))).unit F) (v : S) :
    ((sUnitEmbedding F S u : SLocalAdeleRing F S).2 v) =
      algebraMap F (v.1.adicCompletion F) ((u : Fˣ) : F) :=
  (rfl)

theorem sUnitEmbedding_injective : Function.Injective (sUnitEmbedding F S) := by
  intro u₁ u₂ h
  apply Subtype.ext; apply Units.ext
  exact sLocalAdeleDiag_injective F S (congrArg Units.val h)

/-- **The product formula for `S`-units**: every `S`-unit has `S`-local idele norm `1`. -/
@[simp]
theorem sLocalIdeleNorm_sUnitEmbedding (u : (S : Set (HeightOneSpectrum (𝓞 F))).unit F) :
    sLocalIdeleNorm F S (sUnitEmbedding F S u) = 1 := by
  apply Units.ext; apply NNReal.eq
  rw [coe_sLocalIdeleNorm, Units.val_one, NNReal.coe_one]
  have hprod := TauCeti.NumberField.SUnit.sum_mult_mul_log_add_sum_log_finitePlace S u
  have hinf : ∀ w : InfinitePlace F,
      completionNormalizedAbsValue w (sLocalIdeleInfCoord w (sUnitEmbedding F S u)) =
        w ((u : Fˣ) : F) ^ w.mult := fun w ↦ by
    change completionNormalizedAbsValue w (algebraMap F w.Completion ((u : Fˣ) : F)) = _
    exact completionNormalizedAbsValue_algebraMap w _
  have hfin : ∀ v : S,
      ‖(sLocalIdeleFinCoord v (sUnitEmbedding F S u) : v.1.adicCompletion F)‖ =
        FinitePlace.mk v.1 ((u : Fˣ) : F) := fun v ↦ by
    rw [coe_sLocalIdeleFinCoord, coe_sUnitEmbedding_snd, FinitePlace.mk_apply]
    rfl
  simp_rw [hinf, hfin]
  have hpos_inf : ∀ w : InfinitePlace F, 0 < w ((u : Fˣ) : F) ^ w.mult :=
    fun w ↦ pow_pos (InfinitePlace.pos_iff.mpr (u : Fˣ).ne_zero) _
  have hpos_fin : ∀ v : S, 0 < FinitePlace.mk v.1 ((u : Fˣ) : F) :=
    fun v ↦ FinitePlace.pos_iff.mpr (u : Fˣ).ne_zero
  have hpos_prod : 0 < (∏ w : InfinitePlace F, w ((u : Fˣ) : F) ^ w.mult) *
      (∏ v : S, FinitePlace.mk v.1 ((u : Fˣ) : F)) :=
    mul_pos (Finset.prod_pos fun w _ ↦ hpos_inf w) (Finset.prod_pos fun v _ ↦ hpos_fin v)
  apply Real.log_injOn_pos hpos_prod one_pos
  rw [Real.log_one, Real.log_mul (Finset.prod_pos fun w _ ↦ hpos_inf w).ne'
      (Finset.prod_pos fun v _ ↦ hpos_fin v).ne',
    Real.log_prod (fun w _ ↦ (hpos_inf w).ne'),
    Real.log_prod (fun v _ ↦ (hpos_fin v).ne')]
  simp_rw [Real.log_pow]
  exact hprod

/-- The image of the `S`-units as a subgroup of `GL_1(A_{F,S})`. -/
def sUnitSubgroup : Subgroup (SLocalIdeleGroup F S) :=
  (sUnitEmbedding F S).range

theorem mem_sUnitSubgroup_iff_exists {g : SLocalIdeleGroup F S} :
    g ∈ sUnitSubgroup F S ↔ ∃ u, sUnitEmbedding F S u = g :=
  Iff.rfl

/-- Every element of `sUnitSubgroup F S` lies in `GL_1(A_{F,S})^1`. -/
theorem sUnitSubgroup_le_sLocalIdeleNormOne :
    sUnitSubgroup F S ≤ sLocalIdeleNormOne F S := by
  rintro _ ⟨u, rfl⟩
  exact (mem_sLocalIdeleNormOne_iff F S).mpr (sLocalIdeleNorm_sUnitEmbedding F S u)

/-- The `S`-units embedded into `GL_1(A_{F,S})^1`. -/
def sUnitEmbeddingNormOne :
    (S : Set (HeightOneSpectrum (𝓞 F))).unit F →* sLocalIdeleNormOne F S :=
  (sUnitEmbedding F S).codRestrict (sLocalIdeleNormOne F S)
    (fun u ↦ (mem_sLocalIdeleNormOne_iff F S).mpr (sLocalIdeleNorm_sUnitEmbedding F S u))

@[simp]
theorem coe_sUnitEmbeddingNormOne (u : (S : Set (HeightOneSpectrum (𝓞 F))).unit F) :
    (sUnitEmbeddingNormOne F S u : SLocalIdeleGroup F S) = sUnitEmbedding F S u :=
  (rfl)

/-- The image of the `S`-units as a subgroup of `GL_1(A_{F,S})^1`. -/
def sUnitSubgroupNormOne : Subgroup (sLocalIdeleNormOne F S) :=
  (sUnitEmbeddingNormOne F S).range

theorem mem_sUnitSubgroupNormOne_iff_exists {g : sLocalIdeleNormOne F S} :
    g ∈ sUnitSubgroupNormOne F S ↔ ∃ u, sUnitEmbeddingNormOne F S u = g :=
  Iff.rfl

/-- An `S`-local idele lies in `sUnitSubgroup F S` iff its underlying `S`-local adele lies in
`sIntegerSubgroup F S` and its inverse also lies in `sIntegerSubgroup F S`. -/
theorem mem_sUnitSubgroup_iff (g : SLocalIdeleGroup F S) :
    g ∈ sUnitSubgroup F S ↔
      (g : SLocalAdeleRing F S) ∈ sIntegerSubgroup F S ∧
      ((g⁻¹ : SLocalIdeleGroup F S) : SLocalAdeleRing F S) ∈ sIntegerSubgroup F S := by
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨⟨⟨((u : Fˣ) : F), fun v hv ↦ le_of_eq (Set.unit_valuation_eq_one _ _ u hv)⟩, ?_⟩,
      ⟨⟨(((u⁻¹ : (S : Set (HeightOneSpectrum (𝓞 F))).unit F) : Fˣ) : F),
        fun v hv ↦ le_of_eq (Set.unit_valuation_eq_one _ _ u⁻¹ hv)⟩, ?_⟩⟩
    · exact Prod.ext (funext fun _ ↦ rfl) (funext fun _ ↦ rfl)
    · rw [← map_inv (sUnitEmbedding F S)]
      exact Prod.ext (funext fun _ ↦ rfl) (funext fun _ ↦ rfl)
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    have ha' : sLocalAdeleDiag F S (a : F) = (g : SLocalAdeleRing F S) := ha
    have hb' : sLocalAdeleDiag F S (b : F) = ((g⁻¹ : SLocalIdeleGroup F S) : SLocalAdeleRing F S) :=
      hb
    have hab : (a : F) * (b : F) = 1 := by
      apply sLocalAdeleDiag_injective F S
      rw [map_mul, map_one, ha', hb']
      exact g.val_inv
    have ha0 : (a : F) ≠ 0 := left_ne_zero_of_mul_eq_one hab
    have hba : (b : F) = (a : F)⁻¹ := eq_inv_of_mul_eq_one_right hab
    let u : Fˣ := Units.mk0 (a : F) ha0
    have hu : u ∈ (S : Set (HeightOneSpectrum (𝓞 F))).unit F := by
      rw [Set.mem_unit_iff]
      intro v hv
      have h1 : v.valuation F (a : F) ≤ 1 := a.2 v hv
      have h2 : v.valuation F (b : F) ≤ 1 := b.2 v hv
      rw [hba, map_inv₀] at h2
      have hv0 : v.valuation F (a : F) ≠ 0 := (v.valuation F).ne_zero_iff.mpr ha0
      have hle : (1 : WithZero (Multiplicative ℤ)) ≤ v.valuation F (a : F) := by
        simpa [inv_le_one₀ (zero_lt_iff.mpr hv0)] using h2
      exact le_antisymm h1 hle
    refine ⟨⟨u, hu⟩, Units.ext ?_⟩
    exact ha'

/-- **`𝒪_{F,S}ˣ` is closed in `GL_1(A_{F,S})`.** -/
theorem isClosed_sUnitSubgroup :
    IsClosed (sUnitSubgroup F S : Set (SLocalIdeleGroup F S)) := by
  have hset : (sUnitSubgroup F S : Set (SLocalIdeleGroup F S)) =
      ((fun g : SLocalIdeleGroup F S ↦ (g : SLocalAdeleRing F S)) ⁻¹'
        (sIntegerSubgroup F S : Set (SLocalAdeleRing F S))) ∩
      ((fun g : SLocalIdeleGroup F S ↦ ((g⁻¹ : SLocalIdeleGroup F S) : SLocalAdeleRing F S)) ⁻¹'
        (sIntegerSubgroup F S : Set (SLocalAdeleRing F S))) := by
    ext g
    exact mem_sUnitSubgroup_iff F S g
  rw [hset]
  exact ((isClosed_sIntegerSubgroup F S).preimage Units.continuous_val).inter
    ((isClosed_sIntegerSubgroup F S).preimage Units.continuous_coe_inv)

/-- **`𝒪_{F,S}ˣ` is discrete in `GL_1(A_{F,S})`.** -/
instance discreteTopology_sUnitSubgroup : DiscreteTopology (sUnitSubgroup F S) := by
  let f : sUnitSubgroup F S → sIntegerSubgroup F S :=
    fun g ↦ ⟨(g.1 : SLocalAdeleRing F S), (mem_sUnitSubgroup_iff F S g.1).mp g.2 |>.1⟩
  have hf_cont : Continuous f :=
    (Units.continuous_val.comp continuous_subtype_val).subtype_mk _
  have hf_inj : Function.Injective f := fun g₁ g₂ h ↦
    Subtype.ext (Units.ext (congrArg Subtype.val h))
  rw [discreteTopology_iff_forall_isOpen]
  intro s
  have hpre : f ⁻¹' (f '' s) = s := Set.preimage_image_eq s hf_inj
  rw [← hpre]
  exact (isOpen_discrete _).preimage hf_cont

/-- **`𝒪_{F,S}ˣ` is closed in `GL_1(A_{F,S})^1`.** -/
theorem isClosed_sUnitSubgroupNormOne :
    IsClosed (sUnitSubgroupNormOne F S : Set (sLocalIdeleNormOne F S)) := by
  have hpre : (sUnitSubgroupNormOne F S : Set (sLocalIdeleNormOne F S)) =
      Subtype.val ⁻¹' (sUnitSubgroup F S : Set (SLocalIdeleGroup F S)) := by
    ext ⟨g, hg⟩
    simp only [SetLike.mem_coe, Set.mem_preimage, sUnitSubgroupNormOne, sUnitSubgroup,
      MonoidHom.mem_range]
    constructor
    · rintro ⟨u, hu⟩
      exact ⟨u, congrArg Subtype.val hu⟩
    · rintro ⟨u, hu⟩
      exact ⟨u, Subtype.ext hu⟩
  rw [hpre]
  exact (isClosed_sUnitSubgroup F S).preimage continuous_subtype_val

/-- The **`S`-local idele class group** `J_{F,S} = GL_1(A_{F,S}) / 𝒪_{F,S}ˣ`. -/
abbrev SLocalIdeleClassGroup : Type _ :=
  SLocalIdeleGroup F S ⧸ sUnitSubgroup F S

/-- The **norm-one `S`-local idele class group** `J_{F,S}^1 = GL_1(A_{F,S})^1 / 𝒪_{F,S}ˣ`. -/
abbrev SLocalIdeleClassNormOne : Type _ :=
  sLocalIdeleNormOne F S ⧸ sUnitSubgroupNormOne F S

instance instLocallyCompactSpaceSLocalIdeleClassGroup :
    LocallyCompactSpace (SLocalIdeleClassGroup F S) :=
  inferInstance

instance instT3SpaceSLocalIdeleClassGroup : T3Space (SLocalIdeleClassGroup F S) := by
  have _ : IsClosed (sUnitSubgroup F S : Set (SLocalIdeleGroup F S)) := isClosed_sUnitSubgroup F S
  infer_instance

instance instLocallyCompactSpaceSLocalIdeleNormOne :
    LocallyCompactSpace (sLocalIdeleNormOne F S) :=
  (isClosed_sLocalIdeleNormOne F S).isClosedEmbedding_subtypeVal.locallyCompactSpace

instance instSecondCountableTopologySLocalIdeleNormOne :
    SecondCountableTopology (sLocalIdeleNormOne F S) :=
  Topology.IsInducing.subtypeVal.secondCountableTopology

instance instLocallyCompactSpaceSLocalIdeleClassNormOne :
    LocallyCompactSpace (SLocalIdeleClassNormOne F S) :=
  inferInstance

instance instT3SpaceSLocalIdeleClassNormOne : T3Space (SLocalIdeleClassNormOne F S) := by
  have _ : IsClosed (sUnitSubgroupNormOne F S : Set (sLocalIdeleNormOne F S)) :=
    isClosed_sUnitSubgroupNormOne F S
  infer_instance

instance instT2SpaceSLocalIdeleClassNormOne : T2Space (SLocalIdeleClassNormOne F S) :=
  inferInstance

instance instSecondCountableTopologySLocalIdeleClassGroup :
    SecondCountableTopology (SLocalIdeleClassGroup F S) := by
  have hopen : IsOpenQuotientMap (QuotientGroup.mk : SLocalIdeleGroup F S →
      SLocalIdeleClassGroup F S) := QuotientGroup.isOpenQuotientMap_mk
  exact hopen.secondCountableTopology

instance instSecondCountableTopologySLocalIdeleClassNormOne :
    SecondCountableTopology (SLocalIdeleClassNormOne F S) := by
  have hopen : IsOpenQuotientMap (QuotientGroup.mk : sLocalIdeleNormOne F S →
      SLocalIdeleClassNormOne F S) := QuotientGroup.isOpenQuotientMap_mk
  exact hopen.secondCountableTopology

/-- The `S`-local idele norm descends to `J_{F,S} →ₜ* ℝ>0`. -/
def sLocalIdeleClassNorm : SLocalIdeleClassGroup F S →ₜ* ℝ≥0ˣ where
  toMonoidHom := QuotientGroup.lift (sUnitSubgroup F S) (sLocalIdeleNorm F S).toMonoidHom
    (fun _ hx ↦ sUnitSubgroup_le_sLocalIdeleNormOne F S hx)
  continuous_toFun :=
    (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr (sLocalIdeleNorm F S).continuous

@[simp]
theorem sLocalIdeleClassNorm_mk (g : SLocalIdeleGroup F S) :
    sLocalIdeleClassNorm F S (g : SLocalIdeleClassGroup F S) = sLocalIdeleNorm F S g :=
  QuotientGroup.lift_mk (sUnitSubgroup F S)
    (fun _ hx ↦ sUnitSubgroup_le_sLocalIdeleNormOne F S hx) g

/-! ### Compactness of `J_{F,S}^1 = GL_1(A_{F,S})^1 / 𝒪_{F,S}ˣ` -/

/-- A closed annulus `{x ∈ K_v | c ≤ ‖x‖ ≤ C}` in a nonarchimedean local field is compact. -/
private lemma isCompact_annulus_adicCompletion (v : HeightOneSpectrum (𝓞 F))
    {c C : ℝ} :
    IsCompact {x : v.adicCompletion F | c ≤ ‖x‖ ∧ ‖x‖ ≤ C} := by
  obtain ⟨k : ℕ, hk⟩ := exists_nat_gt (max C 1)
  have hpow_gt : C ≤ (v.asIdeal.absNorm : ℝ) ^ k := by
    have h1 : C ≤ (k : ℝ) := (le_max_left C 1).trans hk.le
    have hge : (2 : ℝ) ≤ v.asIdeal.absNorm := by
      exact_mod_cast (HeightOneSpectrum.one_lt_absNorm v)
    have hnat : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self.le
    exact h1.trans (hnat.trans (pow_le_pow_left₀ zero_le_two hge k))
  obtain ⟨a, ha⟩ := v.valuedAdicCompletion_surjective F (WithZero.exp (k : ℤ))
  have ha0 : a ≠ 0 := (Valued.v).ne_zero_iff.mp (by rw [ha]; exact WithZero.exp_ne_zero)
  have ha_norm : ‖a‖ = (v.asIdeal.absNorm : ℝ) ^ (k : ℤ) := by
    rw [FinitePlace.norm_adicCompletion_eq_absNorm_zpow v ha0, ha, WithZero.log_exp]
  have hcomp_int : IsCompact (v.adicCompletionIntegers F : Set (v.adicCompletion F)) :=
    isCompact_iff_compactSpace.mpr (HeightOneSpectrum.compactSpace_adicCompletionIntegers v)
  have hcomp_mul : IsCompact ((fun z : v.adicCompletion F ↦ a * z) ''
      (v.adicCompletionIntegers F : Set (v.adicCompletion F))) :=
    hcomp_int.image (continuous_const.mul continuous_id)
  refine hcomp_mul.of_isClosed_subset ?_ ?_
  · exact (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  · intro x hx
    refine ⟨a⁻¹ * x, ?_, mul_inv_cancel_left₀ ha0 x⟩
    change a⁻¹ * x ∈ v.adicCompletionIntegers F
    rw [HeightOneSpectrum.mem_adicCompletionIntegers]
    by_cases hx0 : x = 0
    · simp [hx0]
    · have hnorm_le : ‖a⁻¹ * x‖ ≤ 1 := by
        rw [norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr ha0), mul_one, ha_norm,
          zpow_natCast]
        exact hx.2.trans hpow_gt
      have hv_def := FinitePlace.norm_def (v := v) (x := a⁻¹ * x)
      rw [hv_def] at hnorm_le
      have hnn : (WithZeroMulInt.toNNReal (HeightOneSpectrum.one_lt_absNorm_nnreal v).ne_bot)
          (Valued.v (a⁻¹ * x)) ≤ 1 := by exact_mod_cast hnorm_le
      exact (WithZeroMulInt.toNNReal_le_one_iff
        (HeightOneSpectrum.one_lt_absNorm_nnreal v)).mp hnn

/-- **Compactness of `J_{F,S}^1`**: there is a compact subset `W ⊆ GL_1(A_{F,S})^1` meeting every
`𝒪_{F,S}ˣ`-coset of `GL_1(A_{F,S})^1`. This follows directly from Dirichlet's `S`-unit theorem
(`TauCeti.NumberField.SUnit.exists_forall_abs_log_sub_le`). -/
theorem exists_isCompact_sLocalIdeleNormOne_fundamental :
    ∃ W : Set (SLocalIdeleGroup F S), IsCompact W ∧
      W ⊆ (sLocalIdeleNormOne F S : Set (SLocalIdeleGroup F S)) ∧
      ∀ g : SLocalIdeleGroup F S, sLocalIdeleNorm F S g = 1 →
        ∃ u : (S : Set (HeightOneSpectrum (𝓞 F))).unit F,
          g * sUnitEmbedding F S u ∈ W := by
  classical
  obtain ⟨R, hR0, hR⟩ := TauCeti.NumberField.SUnit.exists_forall_abs_log_sub_le (K := F) S
  set c : ℝ := Real.exp (-R)
  set C : ℝ := Real.exp R
  have hc : 0 < c := Real.exp_pos _
  -- At each infinite place `w`, `c ≤ ‖x‖ ^ w.mult ≤ C` is compact.
  let Kinf : ∀ w : InfinitePlace F, Set w.Completion :=
    fun w ↦ {x | c ≤ completionNormalizedAbsValue w x ∧ completionNormalizedAbsValue w x ≤ C}
  have hKinf_compact (w : InfinitePlace F) : IsCompact (Kinf w) := by
    have _ : ProperSpace w.Completion :=
      ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace w.Completion
    have hsub : Kinf w ⊆ Metric.closedBall (0 : w.Completion) (max C 1) := by
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right]
      have h1 : ‖x‖ ^ w.mult ≤ C := by
        simpa [completionNormalizedAbsValue_apply] using hx.2
      rcases le_or_gt ‖x‖ 1 with hle | hgt
      · exact hle.trans (le_max_right _ _)
      · have hlepow : ‖x‖ ≤ ‖x‖ ^ w.mult := by
          simpa using pow_le_pow_right₀ hgt.le (Nat.one_le_iff_ne_zero.mpr w.mult_ne_zero)
        exact (hlepow.trans h1).trans (le_max_left _ _)
    refine (isCompact_closedBall (0 : w.Completion) (max C 1)).of_isClosed_subset ?_ hsub
    exact (isClosed_le continuous_const (continuous_completionNormalizedAbsValue w)).inter
      (isClosed_le (continuous_completionNormalizedAbsValue w) continuous_const)
  -- At each finite place `v ∈ S`, `c ≤ ‖x‖ ≤ C` is compact.
  let Kfin : ∀ v : S, Set (v.1.adicCompletion F) :=
    fun v ↦ {x | c ≤ ‖x‖ ∧ ‖x‖ ≤ C}
  have hKfin_compact (v : S) : IsCompact (Kfin v) :=
    isCompact_annulus_adicCompletion F v.1
  -- The product compact set in `A_{F,S}`, and its mirror for inverses (using `c⁻¹ = C`, `C⁻¹ = c`).
  let Aset : Set (SLocalAdeleRing F S) :=
    (Set.univ.pi Kinf) ×ˢ (Set.univ.pi Kfin)
  have hAset_compact : IsCompact Aset :=
    (isCompact_univ_pi hKinf_compact).prod (isCompact_univ_pi hKfin_compact)
  let W₀ : Set (SLocalIdeleGroup F S) :=
    {g | (g : SLocalAdeleRing F S) ∈ Aset ∧
      ((g⁻¹ : SLocalIdeleGroup F S) : SLocalAdeleRing F S) ∈ Aset}
  have hW₀_compact : IsCompact W₀ :=
    Units.isClosedEmbedding_embedProduct.isCompact_preimage
      (hAset_compact.prod (MulOpposite.opHomeomorph.symm.isCompact_preimage.mpr hAset_compact))
  let W : Set (SLocalIdeleGroup F S) := W₀ ∩ (sLocalIdeleNormOne F S : Set (SLocalIdeleGroup F S))
  have hW_compact : IsCompact W :=
    hW₀_compact.inter_right (isClosed_sLocalIdeleNormOne F S)
  refine ⟨W, hW_compact, Set.inter_subset_right, fun g hg ↦ ?_⟩
  -- Apply `hR` to `z w = -log(|g_w|_w)` and `z' v = -log(‖g_v‖_v)`.
  let z : InfinitePlace F → ℝ :=
    fun w ↦ -Real.log (completionNormalizedAbsValue w (sLocalIdeleInfCoord w g))
  let z' : HeightOneSpectrum (𝓞 F) → ℝ :=
    fun v ↦ if hv : v ∈ S then -Real.log ‖(sLocalIdeleFinCoord ⟨v, hv⟩ g : v.adicCompletion F)‖
      else 0
  have hpos_inf : ∀ w : InfinitePlace F,
      0 < completionNormalizedAbsValue w (sLocalIdeleInfCoord w g) := fun w ↦ by
    rw [completionNormalizedAbsValue_apply]
    exact pow_pos (norm_pos_iff.mpr (sLocalIdeleInfCoord w g).ne_zero) _
  have hpos_fin : ∀ v : S,
      0 < ‖(sLocalIdeleFinCoord v g : v.1.adicCompletion F)‖ := fun v ↦
    norm_pos_iff.mpr (sLocalIdeleFinCoord v g).ne_zero
  have hsum : ∑ w, z w + ∑ v ∈ S, z' v = 0 := by
    have hnorm1 : (∏ w : InfinitePlace F,
          completionNormalizedAbsValue w (sLocalIdeleInfCoord w g)) *
        (∏ v : S, ‖(sLocalIdeleFinCoord v g : v.1.adicCompletion F)‖) = 1 := by
      have := congrArg (fun x : ℝ≥0ˣ ↦ ((x : ℝ≥0) : ℝ)) hg
      simpa [coe_sLocalIdeleNorm] using this
    have hlog := congrArg Real.log hnorm1
    rw [Real.log_one, Real.log_mul (Finset.prod_pos fun w _ ↦ hpos_inf w).ne'
        (Finset.prod_pos fun v _ ↦ hpos_fin v).ne',
      Real.log_prod (fun w _ ↦ (hpos_inf w).ne'),
      Real.log_prod (fun v _ ↦ (hpos_fin v).ne')] at hlog
    have hz' : ∑ v ∈ S, z' v =
        -∑ v : S, Real.log ‖(sLocalIdeleFinCoord v g : v.1.adicCompletion F)‖ := by
      rw [← Finset.sum_coe_sort S, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun v _ ↦ by simp [z', v.2]
    have hz : ∑ w, z w =
        -∑ w : InfinitePlace F,
          Real.log (completionNormalizedAbsValue w (sLocalIdeleInfCoord w g)) := by
      simp [z, Finset.sum_neg_distrib]
    rw [hz, hz']
    linarith
  obtain ⟨u, hu_inf, hu_fin⟩ := hR z z' hsum
  have hinf_bounds (w : InfinitePlace F) :
      c ≤ completionNormalizedAbsValue w (sLocalIdeleInfCoord w (g * sUnitEmbedding F S u)) ∧
      completionNormalizedAbsValue w (sLocalIdeleInfCoord w (g * sUnitEmbedding F S u)) ≤ C := by
    have hval : completionNormalizedAbsValue w (sLocalIdeleInfCoord w (g * sUnitEmbedding F S u)) =
        completionNormalizedAbsValue w (sLocalIdeleInfCoord w g) * w ((u : Fˣ) : F) ^ w.mult := by
      rw [map_mul, Units.val_mul, map_mul]
      congr 1
      change completionNormalizedAbsValue w (algebraMap F w.Completion ((u : Fˣ) : F)) = _
      exact completionNormalizedAbsValue_algebraMap w _
    have hpos : 0 < completionNormalizedAbsValue w
        (sLocalIdeleInfCoord w (g * sUnitEmbedding F S u)) := by
      rw [hval]
      exact mul_pos (hpos_inf w) (pow_pos (InfinitePlace.pos_iff.mpr (u : Fˣ).ne_zero) _)
    have hlog_eq : Real.log (completionNormalizedAbsValue w
          (sLocalIdeleInfCoord w (g * sUnitEmbedding F S u))) =
        w.mult * Real.log (w ((u : Fˣ) : F)) - z w := by
      rw [hval, Real.log_mul (hpos_inf w).ne'
          (pow_pos (InfinitePlace.pos_iff.mpr (u : Fˣ).ne_zero) _).ne',
        Real.log_pow]
      simp only [z]
      ring
    have habs := hu_inf w
    rw [← hlog_eq, abs_le] at habs
    have h1 := Real.exp_le_exp.mpr habs.1
    have h2 := Real.exp_le_exp.mpr habs.2
    rw [Real.exp_log hpos] at h1 h2
    exact ⟨h1, h2⟩
  have hfin_bounds (v : S) :
      c ≤ ‖(sLocalIdeleFinCoord v (g * sUnitEmbedding F S u) : v.1.adicCompletion F)‖ ∧
      ‖(sLocalIdeleFinCoord v (g * sUnitEmbedding F S u) : v.1.adicCompletion F)‖ ≤ C := by
    have hval : ‖(sLocalIdeleFinCoord v (g * sUnitEmbedding F S u) : v.1.adicCompletion F)‖ =
        ‖(sLocalIdeleFinCoord v g : v.1.adicCompletion F)‖ * FinitePlace.mk v.1 ((u : Fˣ) : F) := by
      rw [map_mul, Units.val_mul, norm_mul]
      rfl
    have hpos :
        0 < ‖(sLocalIdeleFinCoord v (g * sUnitEmbedding F S u) : v.1.adicCompletion F)‖ := by
      rw [hval]
      exact mul_pos (hpos_fin v) (FinitePlace.pos_iff.mpr (u : Fˣ).ne_zero)
    have hlog_eq : Real.log ‖(sLocalIdeleFinCoord v (g * sUnitEmbedding F S u) :
          v.1.adicCompletion F)‖ =
        Real.log (FinitePlace.mk v.1 ((u : Fˣ) : F)) - z' v.1 := by
      rw [hval, Real.log_mul (hpos_fin v).ne' (FinitePlace.pos_iff.mpr (u : Fˣ).ne_zero).ne']
      simp only [z', v.2, dite_true]
      ring
    have habs := hu_fin v.1 v.2
    rw [← hlog_eq, abs_le] at habs
    have h1 := Real.exp_le_exp.mpr habs.1
    have h2 := Real.exp_le_exp.mpr habs.2
    rw [Real.exp_log hpos] at h1 h2
    exact ⟨h1, h2⟩
  have hcinv : C⁻¹ = c := by simp [c, C, Real.exp_neg]
  have hCinv : c⁻¹ = C := by simp [c, C, Real.exp_neg]
  refine ⟨u, ⟨⟨⟨fun w _ ↦ hinf_bounds w, fun v _ ↦ hfin_bounds v⟩,
    ⟨fun w _ ↦ ?_, fun v _ ↦ ?_⟩⟩, ?_⟩⟩
  · have hinv :
        completionNormalizedAbsValue w (sLocalIdeleInfCoord w (g * sUnitEmbedding F S u)⁻¹) =
        (completionNormalizedAbsValue w (sLocalIdeleInfCoord w (g * sUnitEmbedding F S u)))⁻¹ := by
      rw [map_inv, Units.val_inv_eq_inv_val, map_inv₀]
    change c ≤ completionNormalizedAbsValue w (sLocalIdeleInfCoord w (g * sUnitEmbedding F S u)⁻¹) ∧
      completionNormalizedAbsValue w (sLocalIdeleInfCoord w (g * sUnitEmbedding F S u)⁻¹) ≤ C
    rw [hinv]
    have hpos : 0 < completionNormalizedAbsValue w
        (sLocalIdeleInfCoord w (g * sUnitEmbedding F S u)) :=
      hc.trans_le (hinf_bounds w).1
    exact ⟨hcinv ▸ inv_anti₀ hpos (hinf_bounds w).2, hCinv ▸ inv_anti₀ hc (hinf_bounds w).1⟩
  · have hinv : ‖(sLocalIdeleFinCoord v (g * sUnitEmbedding F S u)⁻¹ : v.1.adicCompletion F)‖ =
        ‖(sLocalIdeleFinCoord v (g * sUnitEmbedding F S u) : v.1.adicCompletion F)‖⁻¹ := by
      rw [map_inv, Units.val_inv_eq_inv_val, norm_inv]
    change c ≤ ‖(sLocalIdeleFinCoord v (g * sUnitEmbedding F S u)⁻¹ : v.1.adicCompletion F)‖ ∧
      ‖(sLocalIdeleFinCoord v (g * sUnitEmbedding F S u)⁻¹ : v.1.adicCompletion F)‖ ≤ C
    rw [hinv]
    have hpos : 0 < ‖(sLocalIdeleFinCoord v (g * sUnitEmbedding F S u) : v.1.adicCompletion F)‖ :=
      hc.trans_le (hfin_bounds v).1
    exact ⟨hcinv ▸ inv_anti₀ hpos (hfin_bounds v).2, hCinv ▸ inv_anti₀ hc (hfin_bounds v).1⟩
  · rw [SetLike.mem_coe, mem_sLocalIdeleNormOne_iff, map_mul, hg,
      sLocalIdeleNorm_sUnitEmbedding, mul_one]

/-- **The norm-one `S`-local idele class group `J_{F,S}^1 = GL_1(A_{F,S})^1 / 𝒪_{F,S}ˣ` is
compact.** -/
instance compactSpace_sLocalIdeleClassNormOne :
    CompactSpace (SLocalIdeleClassNormOne F S) := by
  obtain ⟨W, hW_compact, hW_sub, hW_cover⟩ := exists_isCompact_sLocalIdeleNormOne_fundamental F S
  let W' : Set (sLocalIdeleNormOne F S) := Subtype.val ⁻¹' W
  have hW'_compact : IsCompact W' :=
    (isClosed_sLocalIdeleNormOne F S).isClosedEmbedding_subtypeVal.isCompact_preimage hW_compact
  let q : sLocalIdeleNormOne F S → SLocalIdeleClassNormOne F S := QuotientGroup.mk
  have hsurj : q '' W' = Set.univ := by
    ext x
    simp only [Set.mem_image, Set.mem_univ, iff_true]
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨u, hu⟩ := hW_cover g.1 ((mem_sLocalIdeleNormOne_iff F S).mp g.2)
    refine ⟨g * sUnitEmbeddingNormOne F S u, hu, ?_⟩
    change QuotientGroup.mk (g * sUnitEmbeddingNormOne F S u) = QuotientGroup.mk g
    rw [QuotientGroup.eq]
    have hmul : (g * sUnitEmbeddingNormOne F S u)⁻¹ * g = (sUnitEmbeddingNormOne F S u)⁻¹ := by
      group
    rw [hmul]
    exact inv_mem ⟨u, rfl⟩
  rw [← isCompact_univ_iff, ← hsurj]
  exact hW'_compact.image continuous_quot_mk

/-- The canonical continuous projection from the global `S`-ideles `I_{F,S}` onto the `S`-local
idele group `GL_1(A_{F,S})`, dropping all finite places outside `S`. -/
def sIdelesToSLocalIdeleGroup :
    TauCeti.GlobalNumberFields.sIdeles F (S : Set (HeightOneSpectrum (𝓞 F))) →ₜ*
      SLocalIdeleGroup F S where
  toMonoidHom :=
    Units.map (RingHom.prod
      (RingHom.fst (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F))
      (RingHom.pi fun v : S ↦
        (RestrictedProduct.evalRingHom _ v.1).comp
          (RingHom.snd (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F)))).toMonoidHom
      |>.comp (Subgroup.subtype _)
  continuous_toFun := by
    refine Continuous.units_map _ ?_ |>.comp continuous_subtype_val
    refine continuous_fst.prodMk (continuous_pi fun v ↦ ?_)
    exact (RestrictedProduct.continuous_eval v.1).comp continuous_snd

/-- The projection `I_{F,S} → GL_1(A_{F,S})` preserves the idele norm (since finite places
outside `S` are local units of norm `1`). -/
theorem sLocalIdeleNorm_sIdelesToSLocalIdeleGroup
    (x : TauCeti.GlobalNumberFields.sIdeles F (S : Set (HeightOneSpectrum (𝓞 F)))) :
    sLocalIdeleNorm F S (sIdelesToSLocalIdeleGroup F S x) =
      TauCeti.GlobalNumberFields.ideleNorm (x : IdeleGroup (𝓞 F) F) := by
  classical
  apply Units.ext; apply NNReal.eq
  rw [coe_sLocalIdeleNorm, TauCeti.GlobalNumberFields.coe_ideleNorm]
  have hsupp : Function.mulSupport (fun v : HeightOneSpectrum (𝓞 F) ↦
      ‖(v.ideleFiniteCoord (x : IdeleGroup (𝓞 F) F) : v.adicCompletion F)‖) ⊆ S := by
    intro v hv
    by_contra hvS
    have hunder : v.under (𝓞 F) = v := HeightOneSpectrum.ext (Ideal.comap_id _)
    have hv1 : Valued.v (v.ideleFiniteCoord (x : IdeleGroup (𝓞 F) F) : v.adicCompletion F) = 1 :=
      (TauCeti.GlobalNumberFields.mem_sIdeles_iff.mp x.2) v (hunder.symm ▸ hvS)
    have hnorm1 : ‖(v.ideleFiniteCoord (x : IdeleGroup (𝓞 F) F) : v.adicCompletion F)‖ = 1 := by
      rw [FinitePlace.norm_def, hv1, map_one, NNReal.coe_one]
    exact hv hnorm1
  refine congrArg₂ (· * ·) ?_ ?_
  · refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [coe_sLocalIdeleInfCoord, InfinitePlace.coe_ideleInfiniteCoord]
    rfl
  · rw [finprod_eq_prod_of_mulSupport_subset _ hsupp, ← Finset.prod_coe_sort S]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    rw [coe_sLocalIdeleFinCoord, HeightOneSpectrum.coe_ideleFiniteCoord]
    rfl

/-- The quotient homomorphism `GL_1(A_{F,S})^1 →ₜ* J_{F,S}^1`. -/
def sLocalIdeleNormOneQuot : sLocalIdeleNormOne F S →ₜ* SLocalIdeleClassNormOne F S where
  toMonoidHom := QuotientGroup.mk' (sUnitSubgroupNormOne F S)
  continuous_toFun := continuous_quot_mk

@[simp]
theorem sLocalIdeleNormOneQuot_apply (h : sLocalIdeleNormOne F S) :
    sLocalIdeleNormOneQuot F S h = (h : SLocalIdeleClassNormOne F S) :=
  (rfl)

theorem sLocalIdeleNormOneQuot_surjective :
    Function.Surjective (sLocalIdeleNormOneQuot F S) :=
  QuotientGroup.mk_surjective

end NumberField
