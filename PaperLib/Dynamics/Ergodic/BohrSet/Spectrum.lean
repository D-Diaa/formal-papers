module

public import PaperLib.Dynamics.Ergodic.BohrSet.Basic
public import PaperLib.Dynamics.LatticeDensity.ShiftSpace
public import PaperLib.RepresentationTheory.Compact.TorusUnitary.RationalSpectrum
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Group.AddCircle
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Topology.Instances.ZMod
public import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv
public import TauCeti.MeasureTheory.Function.Lp.Translation

import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Metrizable.Urysohn
import TauCeti.MeasureTheory.Group.ErgodicExtreme
import TauCeti.MeasureTheory.Measure.Regular

/-!
# Compact Group Rational Spectrum, Unique Ergodicity, and Bohr-Set Banach Density

This module develops the dynamical and spectral theory of compact topological abelian groups
`K` equipped with the additive `ℤ^N`-action `bohrShift τ a x = x - τ a` induced by a homomorphism
`τ : (Fin N → ℤ) →+ K` with dense range:

- The Bohr shift `PaperLib.Dynamics.bohrShift`, the action carrier synonym
  `PaperLib.Dynamics.BohrAction`, and the unitary Koopman representation
  `PaperLib.Dynamics.bohrKoopmanRep` on `Lp ℂ 2 m_K`.
- Trivial rational spectrum (`PaperLib.Dynamics.hasTrivialRationalSpectrum_bohrKoopmanRep`) for
  compact connected topological abelian groups, proved via strong continuity of `L²` translations
  and clopenness of finite-index closed subgroups.
- Unique invariance of normalized Haar measure under `bohrShift τ`
  (`PaperLib.Dynamics.eq_addHaarMeasure_of_bohrShift_invariant_of_regular`,
  `PaperLib.Dynamics.eq_addHaarMeasure_of_bohrShift_invariant`), ergodicity
  (`PaperLib.Dynamics.ergodicVAdd_bohrShift`), and identification of `invariantProj` and
  `rationalProj` with constant integration
  (`PaperLib.Dynamics.invariantProj_bohrKoopmanRep_eq_const`,
  `PaperLib.Dynamics.rationalProj_bohrKoopmanRep_eq_const`).
- Upper Banach density of Bohr sets
  (`PaperLib.Dynamics.upperBanachDensityZN_preimage_eq_measureReal`,
  `PaperLib.Dynamics.IsBohrSet.upperBanachDensityZN_pos`) and finite-intersection lower bounds
  (`PaperLib.Dynamics.measureReal_iInter_add_preimage_le_upperBanachDensityZN`,
  `PaperLib.Dynamics.measureReal_iInter_bohrShift_image_le_upperBanachDensityZN`) deduced directly
  from `PaperLib.Dynamics.LatticeDensity.ShiftSpace`.
- `[Nontrivial]` separation witnesses contrasting irrational rotations on `AddCircle (1 : ℝ)`
  (connected, trivial rational spectrum) with `ZMod 2` (disconnected, nontrivial rational spectrum).

## Main definitions

- `PaperLib.Dynamics.bohrShift`, `PaperLib.Dynamics.BohrAction`, `PaperLib.Dynamics.BohrAction.toK`,
  `PaperLib.Dynamics.BohrAction.ofK`, `PaperLib.Dynamics.bohrKoopmanRep`

## Main results

- `PaperLib.Dynamics.bohrShift_def`, `PaperLib.Dynamics.bohrShift_image_eq_preimage`,
  `PaperLib.Dynamics.continuous_bohrShift`, `PaperLib.Dynamics.measurePreserving_bohrShift`
- `PaperLib.Dynamics.vaddInvariantMeasure_bohrAction`,
  `PaperLib.Dynamics.hittingSet_bohrAction_zero`,
  `PaperLib.Dynamics.hittingSet_bohrAction_neg_zero`
- `PaperLib.Dynamics.bohrKoopmanRep_def`, `PaperLib.Dynamics.bohrKoopmanRep_apply_ae`,
  `PaperLib.Dynamics.bohrKoopmanRep_const`
- `PaperLib.Dynamics.hasTrivialRationalSpectrum_bohrKoopmanRep`,
  `PaperLib.Dynamics.rationalSubspace_bohrKoopmanRep_eq_invariantSubspace`,
  `PaperLib.Dynamics.rationalProj_bohrKoopmanRep_eq_invariantProj`
- `PaperLib.Dynamics.eq_addHaarMeasure_of_bohrShift_invariant_of_regular`,
  `PaperLib.Dynamics.eq_addHaarMeasure_of_bohrShift_invariant`,
  `PaperLib.Dynamics.ergodicVAdd_bohrShift`,
  `PaperLib.Dynamics.ae_eq_const_of_mem_invariantSubspace_bohrKoopmanRep`,
  `PaperLib.Dynamics.invariantProj_bohrKoopmanRep_eq_const`,
  `PaperLib.Dynamics.rationalProj_bohrKoopmanRep_eq_const`
- `PaperLib.Dynamics.measureReal_le_upperBanachDensityZN_preimage`,
  `PaperLib.Dynamics.upperBanachDensityZN_preimage_eq_measureReal`,
  `PaperLib.Dynamics.IsBohrSet.upperBanachDensityZN_pos`,
  `PaperLib.Dynamics.IsAperiodicBohrSet.upperBanachDensityZN_pos`,
  `PaperLib.Dynamics.IsAperiodicBohrZeroSet.upperBanachDensityZN_pos`,
  `PaperLib.Dynamics.measureReal_iInter_add_preimage_le_upperBanachDensityZN`,
  `PaperLib.Dynamics.measureReal_iInter_bohrShift_image_le_upperBanachDensityZN`
- `PaperLib.Dynamics.hasTrivialRationalSpectrum_bohrKoopmanRep_irrationalRotationPiHom`,
  `PaperLib.Dynamics.exists_hasTrivialRationalSpectrum_bohrKoopmanRep_nontrivial`,
  `PaperLib.Dynamics.not_hasTrivialRationalSpectrum_bohrKoopmanRep_zmodTwo`,
  `PaperLib.Dynamics.upperBanachDensityZN_irrationalRotationPiHom_ball_pos`

## References

- Harry Furstenberg, *Recurrence in Ergodic Theory and Combinatorial Number Theory*,
  Princeton University Press (1981), DOI `10.1515/9781400855162`.
- Manfred Einsiedler and Thomas Ward, *Ergodic Theory*, Springer London (2010),
  DOI `10.1007/978-0-85729-021-2`.
- Terence Tao and Van H. Vu, *Additive Combinatorics*, Cambridge University Press (2006),
  DOI `10.1017/cbo9780511755149`.
- Vitaly Bergelson, Hillel Furstenberg, and Benjamin Weiss, *Piecewise-Bohr Sets of Integers and
  Combinatorial Number Theory*, Topics in Discrete Mathematics, Springer (2007), pp. 13–37,
  DOI `10.1007/3-540-33700-8_2`.
- Renling Jin, *Nonstandard Methods for Upper Banach Density Problems*, Journal of Number Theory
  **91** (2001), no. 1, 20–38, DOI `10.1006/jnth.2001.2671`.
-/

public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace PaperLib Dynamics
open scoped ENNReal NNReal Pointwise Topology InnerProductSpace

namespace PaperLib.Dynamics

section BohrShiftAndAction

variable {N : ℕ} {K : Type*} [AddCommGroup K]

/-- The additive Bohr shift `a · x = x - τ a` on a commutative group `K` induced by a homomorphism
`τ : (Fin N → ℤ) →+ K`. -/
@[expose] def bohrShift (τ : (Fin N → ℤ) →+ K) (a : Fin N → ℤ) (x : K) : K :=
  x - τ a

/-- Definitional formula for `PaperLib.Dynamics.bohrShift`. -/
theorem bohrShift_def (τ : (Fin N → ℤ) →+ K) (a : Fin N → ℤ) (x : K) :
    bohrShift τ a x = x - τ a := rfl

@[simp, grind =]
theorem bohrShift_zero (τ : (Fin N → ℤ) →+ K) (x : K) : bohrShift τ 0 x = x := by
  simp [bohrShift_def]

@[simp, grind =]
theorem bohrShift_add (τ : (Fin N → ℤ) →+ K) (a b : Fin N → ℤ) (x : K) :
    bohrShift τ (a + b) x = bohrShift τ a (bohrShift τ b x) := by
  simp only [bohrShift_def, map_add]
  abel

@[simp, grind =]
theorem bohrShift_neg_apply (τ : (Fin N → ℤ) →+ K) (a : Fin N → ℤ) (x : K) :
    bohrShift τ (-a) x = x + τ a := by
  simp [bohrShift_def]

@[simp, grind =]
theorem bohrShift_zero_right (τ : (Fin N → ℤ) →+ K) (a : Fin N → ℤ) :
    bohrShift τ a 0 = -τ a := by
  simp [bohrShift_def]

@[simp, grind =]
theorem bohrShift_neg_hom (τ : (Fin N → ℤ) →+ K) (a : Fin N → ℤ) (x : K) :
    bohrShift (-τ) a x = x + τ a := by
  simp [bohrShift_def]

/-- The image of `U` under `bohrShift τ a` equals the preimage of `U` under `(· + τ a)`. -/
theorem bohrShift_image_eq_preimage (τ : (Fin N → ℤ) →+ K) (a : Fin N → ℤ) (U : Set K) :
    bohrShift τ a '' U = (fun x ↦ x + τ a) ⁻¹' U := by
  ext y
  simp only [Set.mem_image, Set.mem_preimage, bohrShift_def]
  exact ⟨by rintro ⟨x, hx, rfl⟩; simpa using hx, fun hy ↦ ⟨y + τ a, hy, by abel⟩⟩

/-- Each shift map `bohrShift τ a` is continuous on a topological additive group. -/
@[continuity, fun_prop]
theorem continuous_bohrShift [TopologicalSpace K] [IsTopologicalAddGroup K]
    (τ : (Fin N → ℤ) →+ K) (a : Fin N → ℤ) :
    Continuous (bohrShift τ a) :=
  continuous_id.sub continuous_const

/-- Each shift map `bohrShift τ a` preserves any right-invariant measure on `K`. -/
theorem measurePreserving_bohrShift [MeasurableSpace K] [MeasurableAdd K]
    (τ : (Fin N → ℤ) →+ K) (m_K : Measure K) [m_K.IsAddRightInvariant] (a : Fin N → ℤ) :
    MeasurePreserving (bohrShift τ a) m_K m_K :=
  measurePreserving_sub_right m_K (τ a)

/-- Type synonym for `K` carrying the `AddAction (Fin N → ℤ)` given by
`a +ᵥ x = bohrShift τ a x = x - τ a`. -/
@[expose] def BohrAction (_τ : (Fin N → ℤ) →+ K) : Type _ := K

namespace BohrAction

/-- Underlying element of `K` for a point of `BohrAction τ`. -/
@[expose] def toK {τ : (Fin N → ℤ) →+ K} (x : BohrAction τ) : K := x

/-- View an element of `K` as a point of `BohrAction τ`. -/
@[expose] def ofK (τ : (Fin N → ℤ) →+ K) (x : K) : BohrAction τ := x

@[simp, grind =]
theorem toK_ofK (τ : (Fin N → ℤ) →+ K) (x : K) : (ofK τ x).toK = x := rfl

@[simp, grind =]
theorem ofK_toK {τ : (Fin N → ℤ) →+ K} (x : BohrAction τ) : ofK τ x.toK = x := rfl

/-- The canonical additive `ℤ^N`-action `a +ᵥ x = x - τ a` on `BohrAction τ`. -/
instance instVAdd (τ : (Fin N → ℤ) →+ K) : VAdd (Fin N → ℤ) (BohrAction τ) where
  vadd a x := ofK τ (bohrShift τ a x.toK)

/-- `AddAction` instance on `BohrAction τ` for `bohrShift τ`. -/
instance instAddAction (τ : (Fin N → ℤ) →+ K) : AddAction (Fin N → ℤ) (BohrAction τ) where
  zero_vadd x := bohrShift_zero τ x.toK
  add_vadd a b x := bohrShift_add τ a b x.toK

/-- Topology on `BohrAction τ` inherited from `K`. -/
instance instTopologicalSpace [TopologicalSpace K] (τ : (Fin N → ℤ) →+ K) :
    TopologicalSpace (BohrAction τ) :=
  inferInstanceAs (TopologicalSpace K)

/-- Compactness of `BohrAction τ` inherited from `K`. -/
instance instCompactSpace [TopologicalSpace K] [CompactSpace K] (τ : (Fin N → ℤ) →+ K) :
    CompactSpace (BohrAction τ) :=
  inferInstanceAs (CompactSpace K)

/-- Hausdorff separation of `BohrAction τ` inherited from `K`. -/
instance instT2Space [TopologicalSpace K] [T2Space K] (τ : (Fin N → ℤ) →+ K) :
    T2Space (BohrAction τ) :=
  inferInstanceAs (T2Space K)

/-- Second-countability of `BohrAction τ` inherited from `K`. -/
instance instSecondCountableTopology [TopologicalSpace K] [SecondCountableTopology K]
    (τ : (Fin N → ℤ) →+ K) : SecondCountableTopology (BohrAction τ) :=
  inferInstanceAs (SecondCountableTopology K)

/-- Measurable space structure on `BohrAction τ` inherited from `K`. -/
instance instMeasurableSpace [MeasurableSpace K] (τ : (Fin N → ℤ) →+ K) :
    MeasurableSpace (BohrAction τ) :=
  inferInstanceAs (MeasurableSpace K)

/-- Borel space structure on `BohrAction τ` inherited from `K`. -/
instance instBorelSpace [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]
    (τ : (Fin N → ℤ) →+ K) : BorelSpace (BohrAction τ) :=
  inferInstanceAs (BorelSpace K)

/-- Continuity of constant shifts on `BohrAction τ`. -/
instance instContinuousConstVAdd [TopologicalSpace K] [IsTopologicalAddGroup K]
    (τ : (Fin N → ℤ) →+ K) : ContinuousConstVAdd (Fin N → ℤ) (BohrAction τ) where
  continuous_const_vadd a := continuous_bohrShift τ a

@[simp, grind =]
theorem vadd_apply (τ : (Fin N → ℤ) →+ K) (a : Fin N → ℤ) (x : BohrAction τ) :
    (a +ᵥ x).toK = bohrShift τ a x.toK := rfl

@[simp, grind =]
theorem vadd_ofK (τ : (Fin N → ℤ) →+ K) (a : Fin N → ℤ) (x : K) :
    a +ᵥ ofK τ x = ofK τ (bohrShift τ a x) := rfl

/-- Pointwise translation of a set in `BohrAction τ` equals the image under `bohrShift τ a`. -/
theorem vadd_set_eq (τ : (Fin N → ℤ) →+ K) (a : Fin N → ℤ) (U : Set (BohrAction τ)) :
    a +ᵥ U = bohrShift τ a '' (U : Set K) :=
  rfl

end BohrAction

/-- Any right-invariant measure on `K` is `VAddInvariantMeasure` for `BohrAction τ`. -/
theorem vaddInvariantMeasure_bohrAction [MeasurableSpace K] [MeasurableAdd K]
    (τ : (Fin N → ℤ) →+ K) (m_K : Measure K) [m_K.IsAddRightInvariant] :
    VAddInvariantMeasure (Fin N → ℤ) (BohrAction τ) m_K where
  measure_preimage_vadd a _ hs :=
    (measurePreserving_bohrShift τ m_K a).measure_preimage hs.nullMeasurableSet

/-- The hitting-time set of `U` at `0` under `BohrAction τ` is `τ ⁻¹' (-U)`. -/
@[simp]
theorem hittingSet_bohrAction_zero (τ : (Fin N → ℤ) →+ K) (U : Set K) :
    hittingSet (N := N) (X := BohrAction τ) U (BohrAction.ofK τ 0) = τ ⁻¹' (-U) := by
  ext a
  change bohrShift τ a 0 ∈ U ↔ a ∈ τ ⁻¹' (-U)
  simp

/-- The hitting-time set of `U` at `0` under `BohrAction (-τ)` is `τ ⁻¹' U`. -/
theorem hittingSet_bohrAction_neg_zero (τ : (Fin N → ℤ) →+ K) (U : Set K) :
    hittingSet (N := N) (X := BohrAction (-τ)) U (BohrAction.ofK (-τ) 0) = τ ⁻¹' U := by
  ext a
  change bohrShift (-τ) a 0 ∈ U ↔ a ∈ τ ⁻¹' U
  simp

end BohrShiftAndAction

section BohrKoopmanRep

variable {N : ℕ} {K : Type*} [AddCommGroup K] [MeasurableSpace K] [MeasurableAdd K]

/-- The unitary Koopman `ℤ^N`-representation on `Lp ℂ 2 m_K` associated with `bohrShift τ`:
at `a : Fin N → ℤ`, it sends `f` to `x ↦ f (x + τ a)` (precomposition by `bohrShift τ (-a)`). -/
def bohrKoopmanRep (τ : (Fin N → ℤ) →+ K) (m_K : Measure K) [m_K.IsAddRightInvariant] :
    UnitaryZNRep N (Lp ℂ 2 m_K) where
  toMonoidHom :=
    { toFun := fun a ↦
        Lp.compMeasurePreservingₗᵢEquiv ℂ
          (measurePreserving_add_right m_K (τ a.toAdd))
          (measurePreserving_add_right m_K (-(τ a.toAdd)))
          (EventuallyEq.of_eq (funext fun x ↦ by simp only [Function.comp_apply, id_eq]; abel))
      map_one' := LinearIsometryEquiv.ext fun f ↦ Lp.ext <| by
        filter_upwards [Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ
          (measurePreserving_add_right m_K (τ (1 : Multiplicative (Fin N → ℤ)).toAdd))
          (measurePreserving_add_right m_K (-(τ (1 : Multiplicative (Fin N → ℤ)).toAdd)))
          (EventuallyEq.of_eq (funext fun x ↦ by
            simp only [Function.comp_apply, id_eq]; abel)) f] with x hx
        simpa [toAdd_one] using hx
      map_mul' := fun a b ↦ LinearIsometryEquiv.ext fun f ↦ Lp.ext <| by
        have h1 := Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ
          (measurePreserving_add_right m_K (τ (a * b).toAdd))
          (measurePreserving_add_right m_K (-(τ (a * b).toAdd)))
          (EventuallyEq.of_eq (funext fun x ↦ by simp only [Function.comp_apply, id_eq]; abel)) f
        have h2 := Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ
          (measurePreserving_add_right m_K (τ a.toAdd))
          (measurePreserving_add_right m_K (-(τ a.toAdd)))
          (EventuallyEq.of_eq (funext fun x ↦ by simp only [Function.comp_apply, id_eq]; abel))
          (Lp.compMeasurePreservingₗᵢEquiv ℂ
            (measurePreserving_add_right m_K (τ b.toAdd))
            (measurePreserving_add_right m_K (-(τ b.toAdd)))
            (EventuallyEq.of_eq (funext fun x ↦ by
              simp only [Function.comp_apply, id_eq]; abel)) f)
        have h3 := (measurePreserving_add_right m_K (τ a.toAdd)).quasiMeasurePreserving.ae_eq_comp
          (Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ
            (measurePreserving_add_right m_K (τ b.toAdd))
            (measurePreserving_add_right m_K (-(τ b.toAdd)))
            (EventuallyEq.of_eq (funext fun x ↦ by
              simp only [Function.comp_apply, id_eq]; abel)) f)
        filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
        simp only [Function.comp_apply] at hx1 hx2 hx3
        change _ = (Lp.compMeasurePreservingₗᵢEquiv ℂ
            (measurePreserving_add_right m_K (τ a.toAdd))
            (measurePreserving_add_right m_K (-(τ a.toAdd)))
            (EventuallyEq.of_eq (funext fun x ↦ by simp only [Function.comp_apply, id_eq]; abel))
            (Lp.compMeasurePreservingₗᵢEquiv ℂ
              (measurePreserving_add_right m_K (τ b.toAdd))
              (measurePreserving_add_right m_K (-(τ b.toAdd)))
              (EventuallyEq.of_eq (funext fun x ↦ by
                simp only [Function.comp_apply, id_eq]; abel)) f)) x
        rw [hx1, hx2, hx3, toAdd_mul, map_add, add_assoc] }

/-- Definitional formula for `PaperLib.Dynamics.bohrKoopmanRep` at an integer vector `a`. -/
theorem bohrKoopmanRep_def (τ : (Fin N → ℤ) →+ K) (m_K : Measure K) [m_K.IsAddRightInvariant]
    (a : Fin N → ℤ) :
    bohrKoopmanRep τ m_K a =
      Lp.compMeasurePreservingₗᵢEquiv ℂ
        (measurePreserving_add_right m_K (τ a))
        (measurePreserving_add_right m_K (-(τ a)))
        (EventuallyEq.of_eq (funext fun x ↦ by
          simp only [Function.comp_apply, id_eq]; abel)) := by
  rfl

/-- Almost everywhere evaluation of `bohrKoopmanRep`:
`(bohrKoopmanRep τ m_K a f) x = f (x + τ a)`. -/
theorem bohrKoopmanRep_apply_ae (τ : (Fin N → ℤ) →+ K) (m_K : Measure K)
    [m_K.IsAddRightInvariant] (a : Fin N → ℤ) (f : Lp ℂ 2 m_K) :
    ⇑(bohrKoopmanRep τ m_K a f) =ᵐ[m_K] fun x ↦ f (x + τ a) :=
  Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ
    (measurePreserving_add_right m_K (τ a))
    (measurePreserving_add_right m_K (-(τ a)))
    (EventuallyEq.of_eq (funext fun x ↦ by simp only [Function.comp_apply, id_eq]; abel)) f

/-- `bohrKoopmanRep τ m_K a f` agrees with `m_K.translateLp 2 (τ a) f`. -/
theorem bohrKoopmanRep_apply_eq_translateLp (τ : (Fin N → ℤ) →+ K) (m_K : Measure K)
    [m_K.IsAddRightInvariant] (a : Fin N → ℤ) (f : Lp ℂ 2 m_K) :
    bohrKoopmanRep τ m_K a f = m_K.translateLp 2 (τ a) f :=
  Lp.ext ((bohrKoopmanRep_apply_ae τ m_K a f).trans (m_K.coeFn_translateLp (τ a) f).symm)

/-- Constant `L²` functions are fixed by `bohrKoopmanRep τ m_K`. -/
@[simp]
theorem bohrKoopmanRep_const (τ : (Fin N → ℤ) →+ K) (m_K : Measure K)
    [m_K.IsAddRightInvariant] [IsFiniteMeasure m_K] (a : Fin N → ℤ) (c : ℂ) :
    bohrKoopmanRep τ m_K a (Lp.const 2 m_K c) = Lp.const 2 m_K c := by
  apply Lp.ext
  filter_upwards [bohrKoopmanRep_apply_ae τ m_K a (Lp.const 2 m_K c),
    (measurePreserving_add_right m_K (τ a)).quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_const 2 m_K c),
    Lp.coeFn_const 2 m_K c] with x hx1 hx2 hx3
  simp only [Function.comp_apply, Function.const_apply] at hx2 hx3
  rw [hx1, hx2, hx3]

end BohrKoopmanRep

section TrivialRationalSpectrum

variable {N : ℕ} {K : Type*} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
  [CompactSpace K] [ConnectedSpace K] [MeasurableSpace K] [BorelSpace K]

omit [CompactSpace K] [MeasurableSpace K] [BorelSpace K] in
private lemma eq_univ_of_isClosed_addSubgroup_contains_zsmul {τ : (Fin N → ℤ) →+ K}
    (hτ : DenseRange τ) {H : AddSubgroup K} (hH_closed : IsClosed (H : Set K))
    {m : ℕ} (hm : 0 < m) (hH_mem : ∀ a : Fin N → ℤ, τ ((m : ℤ) • a) ∈ H) :
    (H : Set K) = Set.univ := by
  classical
  let R : Finset (Fin N → ℤ) := Fintype.piFinset fun _ : Fin N ↦ Finset.Ico (0 : ℤ) (m : ℤ)
  have hmZ : (0 : ℤ) < (m : ℤ) := Int.natCast_pos.mpr hm
  have hcoset_closed : ∀ r : Fin N → ℤ, IsClosed ((fun y ↦ τ r + y) '' (H : Set K)) := fun r ↦
    (Homeomorph.addLeft (τ r)).isClosed_image.mpr hH_closed
  have hcover : (Set.univ : Set K) ⊆ ⋃ r ∈ R, (fun y ↦ τ r + y) '' (H : Set K) := by
    have hrng : Set.range τ ⊆ ⋃ r ∈ R, (fun y ↦ τ r + y) '' (H : Set K) := by
      rintro _ ⟨a, rfl⟩
      let r : Fin N → ℤ := fun i ↦ a i % (m : ℤ)
      let q : Fin N → ℤ := fun i ↦ a i / (m : ℤ)
      have hrR : r ∈ R := Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Ico.mpr
        ⟨Int.emod_nonneg (a i) hmZ.ne', Int.emod_lt_of_pos (a i) hmZ⟩
      have ha_eq : a = r + (m : ℤ) • q := funext fun i ↦ by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, r, q]
        linarith [Int.emod_add_mul_ediv (a i) (m : ℤ)]
      refine Set.mem_biUnion hrR ⟨τ ((m : ℤ) • q), hH_mem q, ?_⟩
      dsimp only
      rw [← map_add, ← ha_eq]
    have hunion_closed : IsClosed (⋃ r ∈ R, (fun y ↦ τ r + y) '' (H : Set K)) :=
      R.finite_toSet.isClosed_biUnion fun r _ ↦ hcoset_closed r
    rw [← hτ.closure_eq]
    exact hunion_closed.closure_subset_iff.mpr hrng
  have hcompl_eq : (H : Set K)ᶜ =
      ⋃ r ∈ R.filter (fun r ↦ τ r ∉ H), (fun y ↦ τ r + y) '' (H : Set K) := by
    ext x
    simp only [Set.mem_compl_iff, SetLike.mem_coe, Set.mem_iUnion, Finset.mem_filter,
      Set.mem_image, exists_prop]
    constructor
    · intro hx
      obtain ⟨r, hrR, h, hhH, rfl⟩ := Set.mem_iUnion₂.mp (hcover (Set.mem_univ x))
      refine ⟨r, ⟨hrR, fun hτr ↦ hx (H.add_mem hτr hhH)⟩, h, hhH, rfl⟩
    · rintro ⟨r, ⟨_, hτr⟩, h, hhH, rfl⟩ hxH
      exact hτr (by simpa [add_sub_cancel_right] using H.sub_mem hxH hhH)
  have hH_open : IsOpen (H : Set K) := by
    rw [← isClosed_compl_iff, hcompl_eq]
    exact (R.filter (fun r ↦ τ r ∉ H)).finite_toSet.isClosed_biUnion fun r _ ↦ hcoset_closed r
  have hclopen : IsClopen (H : Set K) := ⟨hH_closed, hH_open⟩
  exact (isClopen_iff.mp hclopen).resolve_left (Set.nonempty_iff_ne_empty.mp ⟨0, H.zero_mem⟩)

/-- **Trivial rational spectrum for compact connected abelian group rotations**: if `K` is a
compact, connected topological additive abelian group with additive Haar measure `m_K` and
`τ : (Fin N → ℤ) →+ K` has dense range, then `bohrKoopmanRep τ m_K` has trivial rational
spectrum. -/
theorem hasTrivialRationalSpectrum_bohrKoopmanRep (m_K : Measure K) [m_K.IsAddHaarMeasure]
    {τ : (Fin N → ℤ) →+ K} (hτ : DenseRange τ) :
    (bohrKoopmanRep τ m_K).HasTrivialRationalSpectrum := by
  rw [UnitaryZNRep.hasTrivialRationalSpectrum_iff]
  intro χ hrat hne
  rw [Submodule.eq_bot_iff]
  intro f hf
  by_contra hf_ne
  obtain ⟨m, hm, hm_eval⟩ := (TorusChar.isRational_iff χ).mp hrat
  let H : AddSubgroup K :=
    { carrier := {k : K | m_K.translateLp 2 k f = f}
      zero_mem' := m_K.translateLp_zero f
      add_mem' := fun {k₁ k₂} hk₁ hk₂ ↦ by
        change m_K.translateLp 2 (k₁ + k₂) f = f
        rw [m_K.translateLp_add k₁ k₂, LinearIsometryEquiv.trans_apply, hk₂, hk₁]
      neg_mem' := fun {k} hk ↦ by
        change m_K.translateLp 2 (-k) f = f
        rw [← m_K.translateLp_symm k, LinearIsometryEquiv.symm_apply_eq]
        exact hk.symm }
  have hH_closed : IsClosed (H : Set K) :=
    isClosed_eq (m_K.continuous_translateLp (by simp) f) continuous_const
  have hH_mem : ∀ a : Fin N → ℤ, τ ((m : ℤ) • a) ∈ H := fun a ↦ by
    change m_K.translateLp 2 (τ ((m : ℤ) • a)) f = f
    rw [← bohrKoopmanRep_apply_eq_translateLp, (UnitaryZNRep.mem_charEigenspace_iff _ _ _).mp hf,
      hm_eval a, Circle.coe_one, one_smul]
  have hH_univ : (H : Set K) = Set.univ :=
    eq_univ_of_isClosed_addSubgroup_contains_zsmul hτ hH_closed hm hH_mem
  apply hne
  refine TorusChar.ext_eval fun a ↦ ?_
  have hfix : bohrKoopmanRep τ m_K a f = f := by
    rw [bohrKoopmanRep_apply_eq_translateLp]
    have hmem : τ a ∈ (H : Set K) := hH_univ.symm ▸ Set.mem_univ (τ a)
    exact hmem
  have heig : bohrKoopmanRep τ m_K a f = (χ.eval a : ℂ) • f :=
    (UnitaryZNRep.mem_charEigenspace_iff _ _ _).mp hf a
  have hsub : ((χ.eval a : ℂ) - 1) • f = 0 := by
    rw [sub_smul, one_smul, ← heig, hfix, sub_self]
  have h1 : (χ.eval a : ℂ) = 1 :=
    sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hf_ne)
  simpa using Circle.coe_eq_one.mp h1

/-- For a dense homomorphism `τ : (Fin N → ℤ) →+ K` into a compact connected topological abelian
group `K`, the rational subspace of `bohrKoopmanRep τ m_K` equals its invariant subspace. -/
theorem rationalSubspace_bohrKoopmanRep_eq_invariantSubspace (m_K : Measure K)
    [m_K.IsAddHaarMeasure] {τ : (Fin N → ℤ) →+ K} (hτ : DenseRange τ) :
    (bohrKoopmanRep τ m_K).rationalSubspace = (bohrKoopmanRep τ m_K).invariantSubspace := by
  rw [UnitaryZNRep.invariantSubspace_def]
  exact (UnitaryZNRep.hasTrivialRationalSpectrum_iff_rationalSubspace_eq _).mp
    (hasTrivialRationalSpectrum_bohrKoopmanRep m_K hτ)

/-- For a dense homomorphism `τ : (Fin N → ℤ) →+ K` into a compact connected topological abelian
group `K`, the rational projection of `bohrKoopmanRep τ m_K` equals its invariant projection. -/
theorem rationalProj_bohrKoopmanRep_eq_invariantProj (m_K : Measure K) [m_K.IsAddHaarMeasure]
    {τ : (Fin N → ℤ) →+ K} (hτ : DenseRange τ) :
    (bohrKoopmanRep τ m_K).rationalProj = (bohrKoopmanRep τ m_K).invariantProj := by
  have hinv : (bohrKoopmanRep τ m_K).invariantProj =
      (bohrKoopmanRep τ m_K).charEigenspaceProj 1 := by
    simp only [UnitaryZNRep.invariantProj_def, UnitaryZNRep.charEigenspaceProj_def,
      UnitaryZNRep.invariantSubspace_def]
  rw [hinv]
  exact (UnitaryZNRep.hasTrivialRationalSpectrum_iff_rationalProj_eq _).mp
    (hasTrivialRationalSpectrum_bohrKoopmanRep m_K hτ)

end TrivialRationalSpectrum

section UniqueInvarianceAndErgodicity

variable {N : ℕ} {K : Type*} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
  [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K]

omit [T2Space K] in
private lemma isProbabilityMeasure_addHaarMeasure_top :
    IsProbabilityMeasure (Measure.addHaarMeasure (⊤ : PositiveCompacts K)) :=
  ⟨by rw [← PositiveCompacts.coe_top]; exact Measure.addHaarMeasure_self⟩

/-- **Unique invariance of Haar measure (regular version)**: on a compact Hausdorff topological
additive abelian group `K`, if `τ : (Fin N → ℤ) →+ K` has dense range, then every regular Borel
probability measure `ν` preserved by `bohrShift τ a` for all `a` equals
`Measure.addHaarMeasure ⊤`. -/
theorem eq_addHaarMeasure_of_bohrShift_invariant_of_regular {τ : (Fin N → ℤ) →+ K}
    (hτ : DenseRange τ) (ν : Measure K) [IsProbabilityMeasure ν] [ν.Regular]
    (hν : ∀ a : Fin N → ℤ, MeasurePreserving (bohrShift τ a) ν ν) :
    ν = Measure.addHaarMeasure (⊤ : PositiveCompacts K) := by
  have hmap_sub : ∀ k : K, ν.map (· - k) = ν := by
    intro k
    have : (ν.map (· - k)).Regular := Measure.Regular.map (Homeomorph.subRight k)
    refine Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_
    have hcont : Continuous fun y : K ↦ ∫ x, f (x - y) ∂ν := by
      have hcomp : Continuous fun y : K ↦ ∫ x, (f ∘ Neg.neg) (-x + y) ∂ν :=
        continuous_integral_apply_neg_add (f.continuous.comp continuous_neg)
          (HasCompactSupport.of_compactSpace _)
      refine hcomp.congr fun y ↦ integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      simp only [Function.comp_apply, neg_add_rev, neg_neg, add_comm]
      rw [sub_eq_add_neg]
    have heq_range : (fun y : K ↦ ∫ x, f (x - y) ∂ν) ∘ τ =
        (fun _ : K ↦ ∫ x, f x ∂ν) ∘ τ := by
      ext a
      calc ∫ x, f (x - τ a) ∂ν
          = ∫ x, f x ∂(ν.map (bohrShift τ a)) :=
            (integral_map (continuous_bohrShift τ a).aemeasurable
              f.continuous.aestronglyMeasurable).symm
        _ = ∫ x, f x ∂ν := by rw [(hν a).map_eq]
    have hall : ∀ y : K, ∫ x, f (x - y) ∂ν = ∫ x, f x ∂ν :=
      congrFun (hτ.equalizer hcont continuous_const heq_range)
    calc ∫ x, f x ∂(ν.map (· - k))
        = ∫ x, f (x - k) ∂ν :=
          integral_map (continuous_id.sub continuous_const).aemeasurable
            f.continuous.aestronglyMeasurable
      _ = ∫ x, f x ∂ν := hall k
  have : ν.IsAddLeftInvariant := ⟨fun k ↦ by
    have hfn : (k + ·) = (· - (-k)) := funext fun x ↦ by abel
    rw [hfn]
    exact hmap_sub (-k)⟩
  have hprob_haar : IsProbabilityMeasure (Measure.addHaarMeasure (⊤ : PositiveCompacts K)) :=
    isProbabilityMeasure_addHaarMeasure_top
  have hsmul : ν = Measure.addHaarScalarFactor ν (Measure.addHaarMeasure ⊤) •
      Measure.addHaarMeasure (⊤ : PositiveCompacts K) :=
    Measure.isAddInvariant_eq_smul_of_compactSpace ν (Measure.addHaarMeasure ⊤)
  have hfac :
      Measure.addHaarScalarFactor ν (Measure.addHaarMeasure (⊤ : PositiveCompacts K)) = 1 := by
    have huniv := congrArg (fun μ : Measure K ↦ μ Set.univ) hsmul
    rw [measure_univ, smul_apply, measure_univ, ENNReal.smul_def, smul_eq_mul, mul_one] at huniv
    exact ENNReal.coe_eq_one.mp huniv.symm
  rw [hsmul, hfac, one_smul]

/-- **Unique invariance of Haar measure (second-countable version)**: on a compact Hausdorff
second-countable topological additive abelian group `K`, if `τ : (Fin N → ℤ) →+ K` has dense range,
then every Borel probability measure `ν` preserved by `bohrShift τ a` for all `a` equals
`Measure.addHaarMeasure ⊤`. -/
theorem eq_addHaarMeasure_of_bohrShift_invariant [SecondCountableTopology K]
    {τ : (Fin N → ℤ) →+ K} (hτ : DenseRange τ) (ν : Measure K) [IsProbabilityMeasure ν]
    (hν : ∀ a : Fin N → ℤ, MeasurePreserving (bohrShift τ a) ν ν) :
    ν = Measure.addHaarMeasure (⊤ : PositiveCompacts K) := by
  have : TopologicalSpace.MetrizableSpace K :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable K
  have : ν.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure ν
  exact eq_addHaarMeasure_of_bohrShift_invariant_of_regular hτ ν hν

/-- Unique invariance stated directly for `VAddInvariantMeasure` on `BohrAction τ`. -/
theorem eq_addHaarMeasure_of_vaddInvariantMeasure_bohrAction [SecondCountableTopology K]
    {τ : (Fin N → ℤ) →+ K} (hτ : DenseRange τ) (ν : Measure (BohrAction τ))
    [VAddInvariantMeasure (Fin N → ℤ) (BohrAction τ) ν] [IsProbabilityMeasure ν] :
    (ν : Measure K) = Measure.addHaarMeasure (⊤ : PositiveCompacts K) := by
  let νK : Measure K := ν
  have : IsProbabilityMeasure νK := ‹IsProbabilityMeasure ν›
  refine eq_addHaarMeasure_of_bohrShift_invariant hτ νK fun a ↦
    ⟨(continuous_bohrShift τ a).measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (continuous_bohrShift τ a).measurable hs]
  exact VAddInvariantMeasure.measure_preimage_vadd (M := Fin N → ℤ) (α := BohrAction τ)
    (μ := ν) a hs

/-- **Ergodicity of compact group rotations**: on a compact Hausdorff topological additive abelian
group `K` with additive Haar measure `m_K`, if `τ : (Fin N → ℤ) →+ K` has dense range, then `m_K`
is ergodic for the `BohrAction τ` action `a +ᵥ x = x - τ a`. -/
theorem ergodicVAdd_bohrShift (m_K : Measure K) [m_K.IsAddHaarMeasure]
    {τ : (Fin N → ℤ) →+ K} (hτ : DenseRange τ) :
    ErgodicVAdd (Fin N → ℤ) (BohrAction τ) m_K := by
  let μ : Measure K := Measure.addHaarMeasure (⊤ : PositiveCompacts K)
  have hprob_μ : IsProbabilityMeasure μ := isProbabilityMeasure_addHaarMeasure_top
  have herg_μ : ErgodicVAdd (Fin N → ℤ) (BohrAction τ) μ := by
    let G := Multiplicative (Fin N → ℤ)
    let : SMul G K := ⟨fun g x ↦ bohrShift τ g.toAdd x⟩
    let : MulAction G K :=
      { one_smul := fun x ↦ by
          change bohrShift τ (1 : G).toAdd x = x; simp [G, toAdd_one]
        mul_smul := fun g₁ g₂ x ↦ by
          change bohrShift τ (g₁ * g₂).toAdd x = bohrShift τ g₁.toAdd (bohrShift τ g₂.toAdd x)
          simp [G, toAdd_mul] }
    have : Countable G := Countable.of_equiv (Fin N → ℤ) Multiplicative.ofAdd
    have : MeasurableConstSMul G K := ⟨fun g ↦ (continuous_bohrShift τ g.toAdd).measurable⟩
    have hμ_ext : μ ∈ Set.extremePoints ℝ≥0∞
        (TauCeti.MeasureTheory.invariantMeasuresOfMeasureUnivEq G K 1) := by
      rw [mem_extremePoints_iff_left]
      simp only [TauCeti.MeasureTheory.mem_invariantMeasuresOfMeasureUnivEq_iff]
      refine ⟨⟨⟨fun g s hs ↦ (measurePreserving_bohrShift τ μ g.toAdd).measure_preimage
        hs.nullMeasurableSet⟩, measure_univ⟩, ?_⟩
      rintro ν₁ ⟨hinv₁, huniv₁⟩ ν₂ ⟨_, _⟩ ⟨a, b, ha, _, _, hcomb⟩
      have : IsProbabilityMeasure ν₁ := ⟨huniv₁⟩
      have hac : ν₁ ≪ μ := hcomb ▸ (Measure.absolutelyContinuous_smul ha.ne').add_right _
      have : ν₁.Regular := hac.regular
      refine eq_addHaarMeasure_of_bohrShift_invariant_of_regular hτ ν₁ fun c ↦
        ⟨(continuous_bohrShift τ c).measurable, ?_⟩
      ext s hs
      rw [Measure.map_apply (continuous_bohrShift τ c).measurable hs]
      exact hinv₁.measure_preimage_smul (Multiplicative.ofAdd c) hs
    have herg_smul : ErgodicSMul G K μ := ErgodicSMul.of_mem_extremePoints hμ_ext
    have hinv_μ : VAddInvariantMeasure (Fin N → ℤ) (BohrAction τ) μ :=
      vaddInvariantMeasure_bohrAction τ μ
    exact ⟨fun hs hpre ↦ herg_smul.aeconst_of_forall_preimage_smul_ae_eq hs fun g ↦ hpre g.toAdd⟩
  have hinv_m : VAddInvariantMeasure (Fin N → ℤ) (BohrAction τ) m_K :=
    vaddInvariantMeasure_bohrAction τ m_K
  let c : ℝ≥0 := Measure.addHaarScalarFactor m_K μ
  have hsmul : m_K = c • μ := Measure.isAddInvariant_eq_smul_of_compactSpace m_K μ
  have hc_ne : c ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hsmul
    have hpos : (0 : ℝ≥0∞) < m_K Set.univ := isOpen_univ.measure_pos m_K Set.univ_nonempty
    simp [hsmul] at hpos
  let mK : Measure (BohrAction τ) := m_K
  let μK : Measure (BohrAction τ) := μ
  have hae_eq : ae mK = ae μK := by
    have hsmul' : mK = c • μK := hsmul
    rw [hsmul', Measure.ae_smul_measure_eq hc_ne]
  refine ⟨fun {s} hs hpre ↦ ?_⟩
  change EventuallyEmptyOrUniv s (ae mK)
  rw [hae_eq]
  exact herg_μ.aeconst_of_forall_preimage_vadd_ae_eq hs fun a ↦ by
    have hprea : (fun x ↦ a +ᵥ x) ⁻¹' s =ᵐ[mK] s := hpre a
    have hprea' : (fun x ↦ a +ᵥ x) ⁻¹' s =ᵐ[μK] s := by
      simpa only [Filter.EventuallyEq, hae_eq] using hprea
    exact hprea'

/-- Every `bohrKoopmanRep`-invariant function in `Lp ℂ 2 m_K` is almost everywhere constant
(and equals `Lp.const 2 m_K (∫ x, f x ∂m_K)`). -/
theorem ae_eq_const_of_mem_invariantSubspace_bohrKoopmanRep (m_K : Measure K)
    [m_K.IsAddHaarMeasure] [IsProbabilityMeasure m_K] {τ : (Fin N → ℤ) →+ K} (hτ : DenseRange τ)
    {f : Lp ℂ 2 m_K} (hf : f ∈ (bohrKoopmanRep τ m_K).invariantSubspace) :
    f = Lp.const 2 m_K (∫ x, f x ∂m_K) := by
  have herg_vadd : ErgodicVAdd (Fin N → ℤ) (BohrAction τ) m_K := ergodicVAdd_bohrShift m_K hτ
  let G := Multiplicative (Fin N → ℤ)
  let : SMul G K := ⟨fun g x ↦ bohrShift τ g.toAdd x⟩
  have herg_smul : ErgodicSMul G K m_K :=
    { measure_preimage_smul := fun g s hs ↦
        (measurePreserving_bohrShift τ m_K g.toAdd).measure_preimage hs.nullMeasurableSet
      aeconst_of_forall_preimage_smul_ae_eq := fun hs hpre ↦
        herg_vadd.aeconst_of_forall_preimage_vadd_ae_eq hs fun a ↦ hpre (Multiplicative.ofAdd a) }
  have hmeas_mk := (Lp.aestronglyMeasurable f).measurable_mk
  have hae_mk := (Lp.aestronglyMeasurable f).ae_eq_mk
  let g : K → ℂ := (Lp.aestronglyMeasurable f).mk f
  have hg_inv : ∀ c : G, g ∘ (c • ·) =ᵐ[m_K] g := fun c ↦ by
    have hfix := (UnitaryZNRep.mem_invariantSubspace_iff _ _).mp hf (-c.toAdd)
    have h1 : ⇑(bohrKoopmanRep τ m_K (-c.toAdd) f) =ᵐ[m_K] fun x ↦ f (c • x) := by
      change ⇑(bohrKoopmanRep τ m_K (-c.toAdd) f) =ᵐ[m_K] fun x ↦ f (x - τ c.toAdd)
      simpa only [map_neg, ← sub_eq_add_neg] using bohrKoopmanRep_apply_ae τ m_K (-c.toAdd) f
    have h2 : (fun x ↦ f (c • x)) =ᵐ[m_K] f := by
      simpa only [hfix] using h1.symm
    have h3 : (fun x ↦ g (c • x)) =ᵐ[m_K] fun x ↦ f (c • x) :=
      (measurePreserving_bohrShift τ m_K c.toAdd).quasiMeasurePreserving.ae_eq_comp hae_mk.symm
    exact (h3.trans h2).trans hae_mk
  obtain ⟨c, hc⟩ := ErgodicSMul.ae_eq_const_of_forall_ae_eq_comp_smul₀ G hmeas_mk.nullMeasurable
    hg_inv
  have hf_const : f =ᵐ[m_K] Function.const K c := hae_mk.trans hc
  have hc_int : ∫ x, f x ∂m_K = c := by
    rw [integral_congr_ae hf_const]
    simp
  rw [hc_int]
  exact Lp.ext (hf_const.trans (Lp.coeFn_const 2 m_K c).symm)

/-- On a compact Hausdorff abelian group `K` with normalized Haar probability measure `m_K`, if
`τ : (Fin N → ℤ) →+ K` has dense range, then `invariantProj` maps every `f : Lp ℂ 2 m_K` to the
constant function `∫ x, f x ∂m_K`. -/
theorem invariantProj_bohrKoopmanRep_eq_const (m_K : Measure K) [m_K.IsAddHaarMeasure]
    [IsProbabilityMeasure m_K] {τ : (Fin N → ℤ) →+ K} (hτ : DenseRange τ) (f : Lp ℂ 2 m_K) :
    (bohrKoopmanRep τ m_K).invariantProj f = Lp.const 2 m_K (∫ x, f x ∂m_K) := by
  rw [UnitaryZNRep.invariantProj_def]
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (K := (bohrKoopmanRep τ m_K).invariantSubspace) ?_ fun u hu ↦ ?_
  · rw [UnitaryZNRep.mem_invariantSubspace_iff]
    intro a
    exact bohrKoopmanRep_const τ m_K a _
  · have hu_eq : u = Lp.const 2 m_K (∫ x, u x ∂m_K) :=
      ae_eq_const_of_mem_invariantSubspace_bohrKoopmanRep m_K hτ hu
    set c : ℂ := ∫ x, f x ∂m_K
    set d : ℂ := ∫ x, u x ∂m_K
    rw [hu_eq, L2.inner_def]
    have hf_int : Integrable (fun x ↦ f x) m_K := (Lp.memLp f).integrable one_le_two
    have hae : (fun x ↦ ⟪(f - Lp.const 2 m_K c) x, (Lp.const 2 m_K d) x⟫_ℂ) =ᵐ[m_K]
        fun x ↦ starRingEnd ℂ (f x - c) * d := by
      filter_upwards [Lp.coeFn_sub f (Lp.const 2 m_K c), Lp.coeFn_const 2 m_K c,
        Lp.coeFn_const 2 m_K d] with x hsub hc_ae hd_ae
      simp only [Pi.sub_apply, Function.const_apply] at hsub hc_ae hd_ae
      rw [hsub, hc_ae, hd_ae, RCLike.inner_apply', mul_comm]
    rw [integral_congr_ae hae, integral_mul_const]
    have hconj : ∫ x, starRingEnd ℂ (f x - c) ∂m_K = starRingEnd ℂ (∫ x, (f x - c) ∂m_K) :=
      integral_conj
    rw [hconj, integral_sub hf_int (integrable_const c), integral_const, probReal_univ, one_smul]
    simp [c]

/-- On a compact connected Hausdorff abelian group `K` with normalized Haar probability measure
`m_K`, if `τ : (Fin N → ℤ) →+ K` has dense range, then `rationalProj` maps every `f : Lp ℂ 2 m_K`
to the constant function `∫ x, f x ∂m_K`. -/
theorem rationalProj_bohrKoopmanRep_eq_const [ConnectedSpace K] (m_K : Measure K)
    [m_K.IsAddHaarMeasure] [IsProbabilityMeasure m_K] {τ : (Fin N → ℤ) →+ K}
    (hτ : DenseRange τ) (f : Lp ℂ 2 m_K) :
    (bohrKoopmanRep τ m_K).rationalProj f = Lp.const 2 m_K (∫ x, f x ∂m_K) := by
  rw [rationalProj_bohrKoopmanRep_eq_invariantProj m_K hτ]
  exact invariantProj_bohrKoopmanRep_eq_const m_K hτ f

end UniqueInvarianceAndErgodicity

section BohrBanachDensity

variable {N : ℕ} {K : Type*} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
  [CompactSpace K] [T2Space K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]

omit [IsTopologicalAddGroup K] [CompactSpace K] [T2Space K] [SecondCountableTopology K]
  [MeasurableSpace K] [BorelSpace K] in
private lemma dense_orbit_zero_bohrAction_neg {τ : (Fin N → ℤ) →+ K} (hτ : DenseRange τ) :
    Dense (Set.range fun a : Fin N → ℤ ↦ a +ᵥ BohrAction.ofK (-τ) 0) := by
  have hfun : (fun a : Fin N → ℤ ↦ a +ᵥ BohrAction.ofK (-τ) 0) =
      fun a ↦ BohrAction.ofK (-τ) (τ a) := funext fun a ↦ by
    change BohrAction.ofK (-τ) (bohrShift (-τ) a 0) = BohrAction.ofK (-τ) (τ a)
    simp
  rw [hfun]
  exact hτ

/-- For any open set `U ⊆ K`, dense homomorphism `τ : (Fin N → ℤ) →+ K`, and normalized Haar
probability measure `m_K`, `m_K.real U ≤ upperBanachDensityZN (τ ⁻¹' U)`. -/
theorem measureReal_le_upperBanachDensityZN_preimage (m_K : Measure K) [m_K.IsAddHaarMeasure]
    [IsProbabilityMeasure m_K] {τ : (Fin N → ℤ) →+ K} (hτ : DenseRange τ)
    {U : Set K} (hU : IsOpen U) :
    m_K.real U ≤ upperBanachDensityZN (τ ⁻¹' U) := by
  let mK : Measure (BohrAction (-τ)) := m_K
  let U' : Set (BohrAction (-τ)) := U
  have : VAddInvariantMeasure (Fin N → ℤ) (BohrAction (-τ)) mK :=
    vaddInvariantMeasure_bohrAction (-τ) m_K
  have : IsProbabilityMeasure mK := ‹IsProbabilityMeasure m_K›
  have hU' : IsOpen U' := hU
  have hhit : hittingSet (N := N) (X := BohrAction (-τ)) U' (BohrAction.ofK (-τ) 0) = τ ⁻¹' U :=
    hittingSet_bohrAction_neg_zero τ U
  have hbound := open_measure_le_upperBanachDensityZN_hittingSet (N := N) (X := BohrAction (-τ))
    hU' (dense_orbit_zero_bohrAction_neg hτ) mK
  rw [hhit] at hbound
  exact hbound

/-- **Upper Banach density of Bohr sets**: for a compact Hausdorff second-countable topological
additive abelian group `K` with normalized Haar probability measure `m_K`, a dense-range
homomorphism `τ : (Fin N → ℤ) →+ K`, and an open set `U ⊆ K` with `m_K (closure U) = m_K U`,
`upperBanachDensityZN (τ ⁻¹' U) = m_K.real U`. -/
theorem upperBanachDensityZN_preimage_eq_measureReal (m_K : Measure K) [m_K.IsAddHaarMeasure]
    [IsProbabilityMeasure m_K] {τ : (Fin N → ℤ) →+ K} (hτ : DenseRange τ)
    {U : Set K} (hU : IsOpen U) (hU_cl : m_K (closure U) = m_K U) :
    upperBanachDensityZN (τ ⁻¹' U) = m_K.real U := by
  have hprob_top : IsProbabilityMeasure (Measure.addHaarMeasure (⊤ : PositiveCompacts K)) :=
    isProbabilityMeasure_addHaarMeasure_top
  have hm_eq : m_K = Measure.addHaarMeasure (⊤ : PositiveCompacts K) :=
    Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure m_K _
  let mK : Measure (BohrAction (-τ)) := m_K
  let U' : Set (BohrAction (-τ)) := U
  have huniq : ∀ (ν : Measure (BohrAction (-τ))),
      [VAddInvariantMeasure (Fin N → ℤ) (BohrAction (-τ)) ν] →
      [IsProbabilityMeasure ν] → ν = mK := fun ν _ _ ↦ by
    have hτ_neg : DenseRange (-τ) := by
      change DenseRange ((Homeomorph.neg K) ∘ τ)
      exact (Homeomorph.neg K).surjective.denseRange.comp hτ (Homeomorph.neg K).continuous
    exact (eq_addHaarMeasure_of_vaddInvariantMeasure_bohrAction hτ_neg ν).trans hm_eq.symm
  have hU' : IsOpen U' := hU
  have hU_cl' : mK (closure U') = mK U' := hU_cl
  obtain ⟨ν, hν_erg, hν_prob, hν_eq⟩ :=
    exists_ergodic_vaddInvariant_measure_eq_upperBanachDensityZN (N := N) (X := BohrAction (-τ))
      (U := U') hU' (dense_orbit_zero_bohrAction_neg hτ) fun ν _ _ ↦ by
        rw [huniq ν, hU_cl']
  have hν_inv : VAddInvariantMeasure (Fin N → ℤ) (BohrAction (-τ)) ν :=
    hν_erg.toVAddInvariantMeasure
  have hhit : hittingSet (N := N) (X := BohrAction (-τ)) U' (BohrAction.ofK (-τ) 0) = τ ⁻¹' U :=
    hittingSet_bohrAction_neg_zero τ U
  rw [hhit] at hν_eq
  rw [hν_eq, huniq ν]
  rfl

/-- **Finite-intersection lower bound (additive-preimage form)**: for any open `U ⊆ K`, dense `τ`,
and finite set `F ⊆ Fin N → ℤ`,
`m_K.real (⋂ a ∈ F, (fun x ↦ x + τ a) ⁻¹' U) ≤ upperBanachDensityZN (⋂ a ∈ F, (τ ⁻¹' U) - {a})`. -/
theorem measureReal_iInter_add_preimage_le_upperBanachDensityZN (m_K : Measure K)
    [m_K.IsAddHaarMeasure] [IsProbabilityMeasure m_K] {τ : (Fin N → ℤ) →+ K} (hτ : DenseRange τ)
    {U : Set K} (hU : IsOpen U) (F : Finset (Fin N → ℤ)) :
    m_K.real (⋂ a ∈ F, (fun x ↦ x + τ a) ⁻¹' U) ≤
      upperBanachDensityZN (⋂ a ∈ F, ((τ ⁻¹' U) - {a})) := by
  let mK : Measure (BohrAction (-τ)) := m_K
  let U' : Set (BohrAction (-τ)) := U
  have : VAddInvariantMeasure (Fin N → ℤ) (BohrAction (-τ)) mK :=
    vaddInvariantMeasure_bohrAction (-τ) m_K
  have : IsProbabilityMeasure mK := ‹IsProbabilityMeasure m_K›
  have hU' : IsOpen U' := hU
  have hbound := iInter_neg_vadd_measure_le_upperBanachDensityZN (N := N) (X := BohrAction (-τ))
    (U := U') hU' (dense_orbit_zero_bohrAction_neg hτ) F mK
  have hhit : hittingSet (N := N) (X := BohrAction (-τ)) U' (BohrAction.ofK (-τ) 0) = τ ⁻¹' U :=
    hittingSet_bohrAction_neg_zero τ U
  rw [hhit] at hbound
  let V : Set (BohrAction (-τ)) := ⋂ a ∈ F, (fun x : K ↦ x + τ a) ⁻¹' U
  have hset : (⋂ a ∈ F, (-a) +ᵥ U') = V := by
    refine Set.iInter₂_congr fun a _ ↦ ?_
    change bohrShift (-τ) (-a) '' U = (fun x ↦ x + τ a) ⁻¹' U
    have hshift : bohrShift (-τ) (-a) = bohrShift τ a := funext fun x ↦ by
      simp [bohrShift_def]
    rw [hshift, bohrShift_image_eq_preimage]
  rw [hset] at hbound
  exact hbound

/-- **Finite-intersection lower bound (`bohrShift` image form)**: for any open `U ⊆ K`, dense `τ`,
and finite set `F ⊆ Fin N → ℤ`,
`m_K.real (⋂ a ∈ F, bohrShift τ a '' U) ≤ upperBanachDensityZN (⋂ a ∈ F, (τ ⁻¹' U) - {a})`. -/
theorem measureReal_iInter_bohrShift_image_le_upperBanachDensityZN (m_K : Measure K)
    [m_K.IsAddHaarMeasure] [IsProbabilityMeasure m_K] {τ : (Fin N → ℤ) →+ K} (hτ : DenseRange τ)
    {U : Set K} (hU : IsOpen U) (F : Finset (Fin N → ℤ)) :
    m_K.real (⋂ a ∈ F, bohrShift τ a '' U) ≤
      upperBanachDensityZN (⋂ a ∈ F, ((τ ⁻¹' U) - {a})) := by
  simp_rw [bohrShift_image_eq_preimage]
  exact measureReal_iInter_add_preimage_le_upperBanachDensityZN m_K hτ hU F

end BohrBanachDensity

section BohrSetPositivity

/-- Every Bohr set in `Fin N → ℤ` has strictly positive upper Banach density. -/
theorem IsBohrSet.upperBanachDensityZN_pos {N : ℕ} {E : Set (Fin N → ℤ)} (hE : IsBohrSet E) :
    0 < upperBanachDensityZN E := by
  rcases isBohrSet_iff.mp hE with
    ⟨K, _, _, _, _, _, _, _, _, τ, U, hτ, hU_ne, hU_open, _, rfl⟩
  let m_K : Measure K := Measure.addHaarMeasure (⊤ : PositiveCompacts K)
  have : IsProbabilityMeasure m_K := isProbabilityMeasure_addHaarMeasure_top
  have hpos : 0 < m_K.real U := by
    rw [Measure.real]
    exact ENNReal.toReal_pos (hU_open.measure_pos m_K hU_ne).ne' (measure_ne_top m_K U)
  exact lt_of_lt_of_le hpos (measureReal_le_upperBanachDensityZN_preimage m_K hτ hU_open)

/-- Every aperiodic Bohr set in `Fin N → ℤ` has strictly positive upper Banach density. -/
theorem IsAperiodicBohrSet.upperBanachDensityZN_pos {N : ℕ} {E : Set (Fin N → ℤ)}
    (hE : IsAperiodicBohrSet E) : 0 < upperBanachDensityZN E :=
  hE.isBohrSet.upperBanachDensityZN_pos

/-- Every aperiodic Bohr₀ set in `Fin N → ℤ` has strictly positive upper Banach density. -/
theorem IsAperiodicBohrZeroSet.upperBanachDensityZN_pos {N : ℕ} {B : Set (Fin N → ℤ)}
    (hB : IsAperiodicBohrZeroSet B) : 0 < upperBanachDensityZN B :=
  hB.isBohrSet.upperBanachDensityZN_pos

end BohrSetPositivity

section SeparationWitnesses

/-- Positive witness: for irrational `α : ℝ`, the Koopman representation of the product
irrational rotation on `Fin N → AddCircle (1 : ℝ)` has trivial rational spectrum. -/
theorem hasTrivialRationalSpectrum_bohrKoopmanRep_irrationalRotationPiHom (N : ℕ) {α : ℝ}
    (hα : Irrational α) :
    (bohrKoopmanRep (irrationalRotationPiHom N α)
      (volume : Measure (Fin N → AddCircle (1 : ℝ)))).HasTrivialRationalSpectrum :=
  hasTrivialRationalSpectrum_bohrKoopmanRep _ (denseRange_irrationalRotationPiHom N hα)

/-- Positive `[Nontrivial]` separation witness: on the nontrivial compact connected group
`AddCircle (1 : ℝ)`, the irrational rotation by `√2` has dense range and trivial rational
spectrum. -/
theorem exists_hasTrivialRationalSpectrum_bohrKoopmanRep_nontrivial (N : ℕ) [NeZero N] :
    ∃ (τ : (Fin N → ℤ) →+ AddCircle (1 : ℝ)),
      Nontrivial (AddCircle (1 : ℝ)) ∧ DenseRange τ ∧
        (bohrKoopmanRep τ (volume : Measure (AddCircle (1 : ℝ)))).HasTrivialRationalSpectrum := by
  let proj : (Fin N → ℤ) →+ ℤ := AddMonoidHom.mk' (fun a ↦ a 0) fun _ _ ↦ rfl
  let τ : (Fin N → ℤ) →+ AddCircle (1 : ℝ) := (irrationalRotationHom (Real.sqrt 2)).comp proj
  have hsurj : Function.Surjective proj := fun z ↦ ⟨fun _ ↦ z, rfl⟩
  have hτ : DenseRange τ := by
    simpa only [DenseRange, τ, AddMonoidHom.coe_comp, hsurj.range_comp] using
      denseRange_irrationalRotationHom irrational_sqrt_two
  have hnt : Nontrivial (AddCircle (1 : ℝ)) := by
    refine ⟨0, ((1 / 2 : ℝ) : AddCircle (1 : ℝ)), fun h ↦ ?_⟩
    have hmem : (1 / 2 : ℝ) ∈ AddSubgroup.zmultiples (1 : ℝ) :=
      (QuotientAddGroup.eq_zero_iff (1 / 2 : ℝ)).mp h.symm
    obtain ⟨k, hk⟩ := hmem
    have h2k : (2 * k : ℤ) = 1 := by
      have hk' : (k : ℝ) = 1 / 2 := by simpa [zsmul_eq_mul] using hk
      have : (2 : ℝ) * (k : ℝ) = 1 := by linarith
      exact_mod_cast this
    omega
  exact ⟨τ, hnt, hτ, hasTrivialRationalSpectrum_bohrKoopmanRep volume hτ⟩

/-- Negative `[Nontrivial]` separation witness: connectedness cannot be dropped in
`hasTrivialRationalSpectrum_bohrKoopmanRep`. For `N ≥ 1`, the canonical dense homomorphism
`a ↦ (a 0 : ZMod 2)` onto the disconnected compact Hausdorff abelian group `ZMod 2` fails
`HasTrivialRationalSpectrum`. -/
theorem not_hasTrivialRationalSpectrum_bohrKoopmanRep_zmodTwo (N : ℕ) [NeZero N] :
    ∃ (τ : (Fin N → ℤ) →+ ZMod 2),
      Nontrivial (ZMod 2) ∧ DenseRange τ ∧
        ¬ (bohrKoopmanRep τ
          (Measure.addHaarMeasure (⊤ : PositiveCompacts (ZMod 2)))).HasTrivialRationalSpectrum := by
  let proj : (Fin N → ℤ) →+ ℤ := AddMonoidHom.mk' (fun a ↦ a 0) fun _ _ ↦ rfl
  let τ : (Fin N → ℤ) →+ ZMod 2 := (Int.castAddHom (ZMod 2)).comp proj
  have hτ : DenseRange τ := fun y ↦ subset_closure ⟨fun _ ↦ (y.val : ℤ), by simp [τ, proj]⟩
  let m_K : Measure (ZMod 2) := Measure.addHaarMeasure (⊤ : PositiveCompacts (ZMod 2))
  refine ⟨τ, inferInstance, hτ, fun htriv ↦ ?_⟩
  let χ : TorusChar N := Pi.mulSingle 0 (-1 : Circle)
  have hχ_rat : χ.IsRational :=
    (TorusChar.isRational_iff_forall_pow_eq_one χ).mpr ⟨2, Nat.two_pos, fun i ↦ by
      by_cases hi : i = 0
      · subst hi; simp [χ]
      · simp [χ, Pi.mulSingle_eq_of_ne hi]⟩
  have hχ_ne : χ ≠ 1 := fun h ↦ by
    have h0 := congrArg (fun ψ : TorusChar N ↦ (ψ 0 : ℂ)) h
    simp only [χ, Pi.mulSingle_eq_same, Circle.coe_neg, Circle.coe_one, Pi.one_apply] at h0
    norm_num at h0
  let fFun : ZMod 2 → ℂ := fun x ↦ if x = 0 then 1 else -1
  have hf_mem : MemLp fFun 2 m_K :=
    MemLp.of_bound (Measurable.aestronglyMeasurable (measurable_of_finite fFun)) 1
      (Eventually.of_forall fun x ↦ by dsimp only [fFun]; split_ifs <;> norm_num)
  let f : Lp ℂ 2 m_K := hf_mem.toLp fFun
  have hf_eig : f ∈ (bohrKoopmanRep τ m_K).charEigenspace χ := by
    rw [UnitaryZNRep.mem_charEigenspace_iff]
    intro a
    have heval : (χ.eval a : ℂ) = (-1 : ℂ) ^ a 0 := by
      rw [TorusChar.eval_def]
      have hprod : (∏ i : Fin N, χ i ^ a i) = (-1 : Circle) ^ a 0 := by
        refine (Finset.prod_eq_single 0 (fun j _ hj ↦ ?_)
          (fun h ↦ (h (Finset.mem_univ 0)).elim)).trans ?_
        · simp [χ, Pi.mulSingle_eq_of_ne hj]
        · simp [χ]
      rw [hprod, Circle.coe_zpow, Circle.coe_neg, Circle.coe_one]
    apply Lp.ext
    filter_upwards [bohrKoopmanRep_apply_ae τ m_K a f,
      (measurePreserving_add_right m_K (τ a)).quasiMeasurePreserving.ae_eq_comp hf_mem.coeFn_toLp,
      Lp.coeFn_smul (χ.eval a : ℂ) f, hf_mem.coeFn_toLp] with x h1 h2 h3 h4
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul] at h2 h3
    rw [h1, h2, h3, h4, heval]
    have h2 : (2 : ZMod 2) = 0 := rfl
    rcases Int.even_or_odd (a 0) with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hτ0 : τ a = 0 := by
        change ((a 0 : ℤ) : ZMod 2) = 0
        rw [hk, ← two_mul]
        simp [h2]
      have hpow : (-1 : ℂ) ^ a 0 = 1 := by
        rw [hk, ← two_mul, zpow_mul]
        norm_num
      rw [hτ0, add_zero, hpow, one_mul]
    · have hτ1 : τ a = 1 := by
        change ((a 0 : ℤ) : ZMod 2) = 1
        rw [hk]
        simp [h2]
      have hpow : (-1 : ℂ) ^ a 0 = -1 := by
        rw [hk, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul]
        norm_num
      rw [hτ1, hpow]
      fin_cases x
      · change fFun ((0 : ZMod 2) + 1) = -1 * fFun (0 : ZMod 2)
        simp [fFun]
      · change fFun ((1 : ZMod 2) + 1) = -1 * fFun (1 : ZMod 2)
        have h11 : (1 : ZMod 2) + 1 = 0 := by decide
        have hne : (1 : ZMod 2) ≠ 0 := by decide
        simp [fFun, h11, hne]
  have hf_zero : f = 0 := by
    have hbot := (UnitaryZNRep.hasTrivialRationalSpectrum_iff _).mp htriv χ hχ_rat hχ_ne
    exact (Submodule.mem_bot ℂ).mp (hbot ▸ hf_eig)
  have h0_eq : fFun =ᵐ[m_K] (0 : ZMod 2 → ℂ) := by
    filter_upwards [hf_mem.coeFn_toLp, Lp.coeFn_zero ℂ 2 m_K] with x hx1 hx2
    have hx : f x = 0 := by rw [hf_zero]; exact hx2
    exact hx1.symm.trans hx
  have hmeas0 : m_K {0} = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_) h0_eq
    have hx0 : x = 0 := Set.mem_singleton_iff.mp hx
    subst hx0
    simp [fFun]
  have hpos : (0 : ℝ≥0∞) < m_K {0} :=
    (isOpen_discrete {0}).measure_pos m_K (Set.singleton_nonempty 0)
  exact hpos.ne' hmeas0

/-- Positive density witness: for irrational `α : ℝ` and `r > 0`, the box preimage under
`irrationalRotationPiHom N α` has strictly positive upper Banach density. -/
theorem upperBanachDensityZN_irrationalRotationPiHom_ball_pos (N : ℕ) {α : ℝ}
    (hα : Irrational α) {r : ℝ} (hr : 0 < r) :
    0 < upperBanachDensityZN
      (irrationalRotationPiHom N α ⁻¹'
        Set.pi Set.univ fun _ : Fin N ↦ Metric.ball (0 : AddCircle (1 : ℝ)) r) :=
  (isAperiodicBohrZeroSet_preimage_irrationalRotationPiHom_ball N hα hr).upperBanachDensityZN_pos

end SeparationWitnesses

end PaperLib.Dynamics

end
