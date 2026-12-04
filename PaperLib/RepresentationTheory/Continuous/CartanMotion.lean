/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Group.Circle
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import TauCeti.RepresentationTheory.Compact.Haar

import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Cartan Motion Groups, Haar Measure, and Orbital Integrals

This module develops the Cartan motion group `K ⋉ V` associated to a group `K` acting linearly on
an additive commutative group `V` under the right-handed semidirect group law
`(k₁, v₁) * (k₂, v₂) = (k₁ * k₂, k₂⁻¹ • v₁ + v₂)`, together with its product topology, Borel
structure, unimodular Haar measure for a compact group `K` acting isometrically on a
finite-dimensional real inner product space `V`, and orbital integrals along conjugacy classes of
rotational elements `⟨x, 0⟩`. All results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

When `x : K` acts regularly on `V` in the sense that `det(id - x) ≠ 0`, the orbital integral
satisfies the exact Jacobian reduction formula dividing by `|det(id - x)|`, and defines a trace on
the convolution product of compactly supported continuous functions on `CartanMotionGroup K V`.

## Main definitions

- `HarmonicAnalysis.CartanMotionGroup`: carrier `K × V` equipped with the right-handed Cartan
  motion group law, together with `HarmonicAnalysis.CartanMotionGroup.equivProd`,
  `HarmonicAnalysis.CartanMotionGroup.inl`, `HarmonicAnalysis.CartanMotionGroup.inr`, and
  `HarmonicAnalysis.CartanMotionGroup.fstHom`.
- `HarmonicAnalysis.CartanMotionGroup.homeomorphProd`,
  `HarmonicAnalysis.CartanMotionGroup.measurableEquivProd`,
  `HarmonicAnalysis.CartanMotionGroup.haarMeasure`: canonical product homeomorphism, measurable
  equivalence, and normalized product Haar measure on `CartanMotionGroup K V`.
- `HarmonicAnalysis.CartanMotionGroup.linAct`,
  `HarmonicAnalysis.CartanMotionGroup.orbitalIntegral`,
  `HarmonicAnalysis.CartanMotionGroup.conv`: orthogonal linear action, rotational orbital
  integral, and group convolution on `CartanMotionGroup K V`.

## Main results

- `HarmonicAnalysis.CartanMotionGroup.instGroup`, `HarmonicAnalysis.CartanMotionGroup.conj_inl`,
  `HarmonicAnalysis.CartanMotionGroup.instIsTopologicalGroup`,
  `HarmonicAnalysis.CartanMotionGroup.instBorelSpace`: group, conjugation, topological group, and
  Borel space structures on `CartanMotionGroup K V`.
- `HarmonicAnalysis.CartanMotionGroup.isHaarMeasure_haarMeasure`,
  `HarmonicAnalysis.CartanMotionGroup.isInvInvariant_haarMeasure`,
  `HarmonicAnalysis.CartanMotionGroup.isMulRightInvariant_haarMeasure`,
  `HarmonicAnalysis.CartanMotionGroup.integral_haarMeasure`: left-, inversion-, and
  right-invariance (unimodularity) and Fubini unfolding for `haarMeasure K V`.
- `HarmonicAnalysis.CartanMotionGroup.orbitalIntegral_eq_sub_conj`,
  `HarmonicAnalysis.CartanMotionGroup.orbitalIntegral_eq_det_inv_mul`: isometric change of
  variables and regular Jacobian reduction formula for orbital integrals.
- `HarmonicAnalysis.CartanMotionGroup.orbitalIntegral_conv_comm`: traciality of regular orbital
  integrals on convolution of functions in `C_c(CartanMotionGroup K V, ℂ)`.
- `HarmonicAnalysis.CartanMotionGroup.det_id_sub_linAct_circle_neg_one`,
  `HarmonicAnalysis.CartanMotionGroup.det_id_sub_linAct_one`,
  `HarmonicAnalysis.CartanMotionGroup.orbitalIntegral_circle_neg_one`: positive (`SE(2)` half-turn,
  `det = 4`), singular (`x = 1`, `det = 0`), and explicit integral benchmarks.

## References

- S. Helgason, *Groups and Geometric Analysis*, Mathematical Surveys and Monographs 83, American
  Mathematical Society, 2000, `doi:10.1090/surv/083`.
- G. B. Folland, *A Course in Abstract Harmonic Analysis*, 2nd ed., CRC Press, 2015,
  `doi:10.1201/b19172`.
- A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Progress in Mathematics 140,
  Birkhäuser, Boston, 2002, `ISBN 978-0-8176-4259-4`, `MR1920389`.
- R. Ranga Rao, *Orbital Integrals in Reductive Groups*, Annals of Mathematics 96 (1972),
  505–510, `doi:10.2307/1970822`.

## Tags

Cartan motion group, semidirect product, Haar measure, unimodular group, orbital integral
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped CompactlySupported ENNReal Pointwise Topology

namespace HarmonicAnalysis

/-- The **Cartan motion group** `K ⋉ V` associated to a group `K` acting on `V`, with underlying
carrier `K × V` and right-handed semidirect multiplication
`(k₁, v₁) * (k₂, v₂) = (k₁ * k₂, k₂⁻¹ • v₁ + v₂)`. -/
@[ext]
structure CartanMotionGroup (K V : Type*) where
  /-- The rotational (`K`) component of an element of `CartanMotionGroup K V`. -/
  fst : K
  /-- The translational (`V`) component of an element of `CartanMotionGroup K V`. -/
  snd : V

namespace CartanMotionGroup

section Carrier

variable (K V : Type*)

/-- Canonical set-level equivalence between `CartanMotionGroup K V` and `K × V`. -/
@[expose] def equivProd : CartanMotionGroup K V ≃ K × V where
  toFun g := (g.fst, g.snd)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable {K V}

@[simp, grind =]
theorem equivProd_apply (g : CartanMotionGroup K V) : equivProd K V g = (g.fst, g.snd) :=
  rfl

@[simp, grind =]
theorem equivProd_symm_apply (p : K × V) : (equivProd K V).symm p = ⟨p.1, p.2⟩ :=
  rfl

/-- `CartanMotionGroup K V` is nonempty whenever both `K` and `V` are nonempty. -/
instance instNonempty [Nonempty K] [Nonempty V] : Nonempty (CartanMotionGroup K V) :=
  Nonempty.map (equivProd K V).symm inferInstance

/-- `CartanMotionGroup K V` is a subsingleton whenever both `K` and `V` are subsingletons. -/
instance instSubsingleton [Subsingleton K] [Subsingleton V] :
    Subsingleton (CartanMotionGroup K V) :=
  (equivProd K V).injective.subsingleton

/-- Decidable equality on `CartanMotionGroup K V` inherited from `K` and `V`. -/
instance instDecidableEq [DecidableEq K] [DecidableEq V] : DecidableEq (CartanMotionGroup K V) :=
  (equivProd K V).injective.decidableEq

end Carrier

section One

variable {K V : Type*} [One K] [Zero V]

/-- Identity element `⟨1, 0⟩` of `CartanMotionGroup K V`. -/
instance instOne : One (CartanMotionGroup K V) where
  one := ⟨1, 0⟩

/-- Defining equation for `(1 : CartanMotionGroup K V)`. -/
theorem one_def : (1 : CartanMotionGroup K V) = ⟨1, 0⟩ :=
  rfl

@[simp, grind =]
theorem fst_one : (1 : CartanMotionGroup K V).fst = 1 :=
  rfl

@[simp, grind =]
theorem snd_one : (1 : CartanMotionGroup K V).snd = 0 :=
  rfl

end One

section Group

variable {K V : Type*} [Group K] [AddCommGroup V] [DistribMulAction K V]

/-- Right-handed Cartan motion multiplication `(k₁, v₁) * (k₂, v₂) = (k₁ * k₂, k₂⁻¹ • v₁ + v₂)`. -/
instance instMul : Mul (CartanMotionGroup K V) where
  mul g₁ g₂ := ⟨g₁.fst * g₂.fst, g₂.fst⁻¹ • g₁.snd + g₂.snd⟩

/-- Defining equation for multiplication in `CartanMotionGroup K V`. -/
theorem mul_def (g₁ g₂ : CartanMotionGroup K V) :
    g₁ * g₂ = ⟨g₁.fst * g₂.fst, g₂.fst⁻¹ • g₁.snd + g₂.snd⟩ :=
  rfl

@[simp, grind =]
theorem fst_mul (g₁ g₂ : CartanMotionGroup K V) : (g₁ * g₂).fst = g₁.fst * g₂.fst :=
  rfl

@[simp, grind =]
theorem snd_mul (g₁ g₂ : CartanMotionGroup K V) :
    (g₁ * g₂).snd = g₂.fst⁻¹ • g₁.snd + g₂.snd :=
  rfl

/-- Group inversion `⟨k, v⟩⁻¹ = ⟨k⁻¹, -(k • v)⟩` in `CartanMotionGroup K V`. -/
instance instInv : Inv (CartanMotionGroup K V) where
  inv g := ⟨g.fst⁻¹, -(g.fst • g.snd)⟩

/-- Defining equation for inversion in `CartanMotionGroup K V`. -/
theorem inv_def (g : CartanMotionGroup K V) : g⁻¹ = ⟨g.fst⁻¹, -(g.fst • g.snd)⟩ :=
  rfl

@[simp, grind =]
theorem fst_inv (g : CartanMotionGroup K V) : g⁻¹.fst = g.fst⁻¹ :=
  rfl

@[simp, grind =]
theorem snd_inv (g : CartanMotionGroup K V) : g⁻¹.snd = -(g.fst • g.snd) :=
  rfl

/-- `CartanMotionGroup K V` is a group under the right-handed semidirect product law. -/
instance instGroup : Group (CartanMotionGroup K V) where
  mul_assoc g₁ g₂ g₃ := by
    ext
    · exact mul_assoc g₁.fst g₂.fst g₃.fst
    · simp [smul_add, smul_smul, mul_inv_rev, add_assoc]
  one_mul g := by ext <;> simp
  mul_one g := by ext <;> simp
  inv_mul_cancel g := by ext <;> simp [smul_neg, inv_smul_smul]

@[simp, grind =]
theorem fst_div (g₁ g₂ : CartanMotionGroup K V) : (g₁ / g₂).fst = g₁.fst / g₂.fst := by
  simp [div_eq_mul_inv]

@[simp, grind =]
theorem snd_div (g₁ g₂ : CartanMotionGroup K V) :
    (g₁ / g₂).snd = g₂.fst • (g₁.snd - g₂.snd) := by
  simp [div_eq_mul_inv, sub_eq_add_neg]

/-- Conjugating a rotational element `⟨x, 0⟩` by `g : CartanMotionGroup K V` yields
`⟨g.fst * x * g.fst⁻¹, (g.fst * x⁻¹) • (g.snd - x • g.snd)⟩`. -/
theorem conj_inl (g : CartanMotionGroup K V) (x : K) :
    g * ⟨x, 0⟩ * g⁻¹ = ⟨g.fst * x * g.fst⁻¹, (g.fst * x⁻¹) • (g.snd - x • g.snd)⟩ := by
  ext
  · simp
  · simp [mul_smul, inv_smul_smul, sub_eq_add_neg]

/-- Expanded difference form of conjugation of `⟨x, 0⟩` in `CartanMotionGroup K V`. -/
theorem conj_inl_eq_sub (g : CartanMotionGroup K V) (x : K) :
    g * ⟨x, 0⟩ * g⁻¹ = ⟨g.fst * x * g.fst⁻¹, g.fst • x⁻¹ • g.snd - g.fst • g.snd⟩ := by
  ext
  · simp
  · simp [sub_eq_add_neg]

/-- Group monomorphism embedding `K` into `CartanMotionGroup K V` via `k ↦ ⟨k, 0⟩`. -/
@[expose] def inl : K →* CartanMotionGroup K V where
  toFun k := ⟨k, 0⟩
  map_one' := rfl
  map_mul' k₁ k₂ := by ext <;> simp

/-- Defining equation for `CartanMotionGroup.inl`. -/
theorem inl_def (k : K) : (inl k : CartanMotionGroup K V) = ⟨k, 0⟩ :=
  rfl

@[simp, grind =]
theorem fst_inl (k : K) : (inl (V := V) k).fst = k :=
  rfl

@[simp, grind =]
theorem snd_inl (k : K) : (inl (V := V) k).snd = 0 :=
  rfl

/-- Group monomorphism embedding `Multiplicative V` into `CartanMotionGroup K V` via
`v ↦ ⟨1, v.toAdd⟩`. -/
@[expose] def inr : Multiplicative V →* CartanMotionGroup K V where
  toFun v := ⟨1, v.toAdd⟩
  map_one' := rfl
  map_mul' v₁ v₂ := by ext <;> simp

/-- Defining equation for `CartanMotionGroup.inr`. -/
theorem inr_def (v : Multiplicative V) : (inr v : CartanMotionGroup K V) = ⟨1, v.toAdd⟩ :=
  rfl

@[simp, grind =]
theorem fst_inr (v : Multiplicative V) : (inr (K := K) v).fst = 1 :=
  rfl

@[simp, grind =]
theorem snd_inr (v : Multiplicative V) : (inr (K := K) v).snd = v.toAdd :=
  rfl

/-- Group epimorphism projecting `CartanMotionGroup K V` onto its rotational factor `K`. -/
@[expose] def fstHom : CartanMotionGroup K V →* K where
  toFun g := g.fst
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp, grind =]
theorem fstHom_apply (g : CartanMotionGroup K V) : fstHom g = g.fst :=
  rfl

@[simp]
theorem fstHom_comp_inl : (fstHom (K := K) (V := V)).comp inl = MonoidHom.id K := by
  ext k
  rfl

@[simp]
theorem fstHom_comp_inr : (fstHom (K := K) (V := V)).comp inr = 1 := by
  ext v
  simp

/-- Every element `⟨k, v⟩` factors uniquely as `inl k * inr (Multiplicative.ofAdd v)`. -/
@[simp]
theorem inl_mul_inr (k : K) (v : V) :
    (inl k : CartanMotionGroup K V) * inr (Multiplicative.ofAdd v) = ⟨k, v⟩ := by
  ext <;> simp [inl_def, inr_def]

end Group

section Topology

variable (K V : Type*) [TopologicalSpace K] [TopologicalSpace V]

/-- Product topology on `CartanMotionGroup K V` induced along `equivProd K V`. -/
instance instTopologicalSpace : TopologicalSpace (CartanMotionGroup K V) :=
  TopologicalSpace.induced (equivProd K V) inferInstance

/-- Canonical homeomorphism between `CartanMotionGroup K V` and `K × V`. -/
@[expose] def homeomorphProd : CartanMotionGroup K V ≃ₜ K × V :=
  (equivProd K V).toHomeomorphOfIsInducing ⟨rfl⟩

variable {K V}

@[simp, grind =]
theorem homeomorphProd_apply (g : CartanMotionGroup K V) :
    homeomorphProd K V g = (g.fst, g.snd) :=
  rfl

@[simp, grind =]
theorem homeomorphProd_symm_apply (p : K × V) :
    (homeomorphProd K V).symm p = ⟨p.1, p.2⟩ :=
  rfl

@[simp]
theorem coe_homeomorphProd : ⇑(homeomorphProd K V) = equivProd K V :=
  rfl

@[simp]
theorem coe_homeomorphProd_symm : ⇑(homeomorphProd K V).symm = (equivProd K V).symm :=
  rfl

/-- Projection `CartanMotionGroup.fst` is continuous. -/
@[fun_prop]
theorem continuous_fst : Continuous (fst : CartanMotionGroup K V → K) :=
  _root_.continuous_fst.comp (homeomorphProd K V).continuous

/-- Projection `CartanMotionGroup.snd` is continuous. -/
@[fun_prop]
theorem continuous_snd : Continuous (snd : CartanMotionGroup K V → V) :=
  _root_.continuous_snd.comp (homeomorphProd K V).continuous

/-- Constructing an element of `CartanMotionGroup K V` from continuous components is continuous. -/
@[fun_prop]
theorem continuous_mk {X : Type*} [TopologicalSpace X] {f : X → K} {g : X → V}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ (⟨f x, g x⟩ : CartanMotionGroup K V)) :=
  (homeomorphProd K V).symm.continuous.comp (hf.prodMk hg)

/-- `CartanMotionGroup K V` is Hausdorff when `K` and `V` are Hausdorff. -/
instance instT2Space [T2Space K] [T2Space V] : T2Space (CartanMotionGroup K V) :=
  (homeomorphProd K V).isEmbedding.t2Space

/-- `CartanMotionGroup K V` is locally compact when `K` and `V` are locally compact. -/
instance instLocallyCompactSpace [LocallyCompactSpace K] [LocallyCompactSpace V] :
    LocallyCompactSpace (CartanMotionGroup K V) :=
  (homeomorphProd K V).isClosedEmbedding.locallyCompactSpace

/-- `CartanMotionGroup K V` is σ-compact when `K` and `V` are σ-compact. -/
instance instSigmaCompactSpace [SigmaCompactSpace K] [SigmaCompactSpace V] :
    SigmaCompactSpace (CartanMotionGroup K V) :=
  (homeomorphProd K V).isClosedEmbedding.sigmaCompactSpace

/-- `CartanMotionGroup K V` is second-countable when `K` and `V` are second-countable. -/
instance instSecondCountableTopology [SecondCountableTopology K] [SecondCountableTopology V] :
    SecondCountableTopology (CartanMotionGroup K V) :=
  (homeomorphProd K V).secondCountableTopology

/-- `CartanMotionGroup K V` is a topological group when `K` is a topological group acting
continuously on a topological additive group `V`. -/
instance instIsTopologicalGroup [Group K] [IsTopologicalGroup K] [AddCommGroup V]
    [IsTopologicalAddGroup V] [DistribMulAction K V] [ContinuousSMul K V] :
    IsTopologicalGroup (CartanMotionGroup K V) where
  continuous_mul := by
    refine continuous_mk ?_ ?_
    · exact (continuous_fst.comp _root_.continuous_fst).mul
        (continuous_fst.comp _root_.continuous_snd)
    · exact (((continuous_fst.comp _root_.continuous_snd).inv).smul
        (continuous_snd.comp _root_.continuous_fst)).add
        (continuous_snd.comp _root_.continuous_snd)
  continuous_inv :=
    continuous_mk continuous_fst.inv (continuous_fst.smul continuous_snd).neg

end Topology

section Measurable

variable (K V : Type*) [MeasurableSpace K] [MeasurableSpace V]

/-- Product measurable space on `CartanMotionGroup K V` induced along `equivProd K V`. -/
instance instMeasurableSpace : MeasurableSpace (CartanMotionGroup K V) :=
  MeasurableSpace.comap (equivProd K V) inferInstance

/-- Canonical measurable equivalence between `CartanMotionGroup K V` and `K × V`. -/
@[expose] def measurableEquivProd : CartanMotionGroup K V ≃ᵐ K × V where
  toEquiv := equivProd K V
  measurable_toFun := comap_measurable (equivProd K V)
  measurable_invFun := by
    rw [measurable_iff_comap_le]
    change MeasurableSpace.comap (equivProd K V).symm
      (MeasurableSpace.comap (equivProd K V) Prod.instMeasurableSpace) ≤ Prod.instMeasurableSpace
    rw [MeasurableSpace.comap_comp]
    exact le_of_eq (by simp)

variable {K V}

@[simp, grind =]
theorem measurableEquivProd_apply (g : CartanMotionGroup K V) :
    measurableEquivProd K V g = (g.fst, g.snd) :=
  rfl

@[simp, grind =]
theorem measurableEquivProd_symm_apply (p : K × V) :
    (measurableEquivProd K V).symm p = ⟨p.1, p.2⟩ :=
  rfl

@[simp]
theorem coe_measurableEquivProd : ⇑(measurableEquivProd K V) = equivProd K V :=
  rfl

@[simp]
theorem coe_measurableEquivProd_symm :
    ⇑(measurableEquivProd K V).symm = (equivProd K V).symm :=
  rfl

/-- Projection `CartanMotionGroup.fst` is measurable. -/
@[fun_prop]
theorem measurable_fst : Measurable (fst : CartanMotionGroup K V → K) :=
  Measurable.fst (measurableEquivProd K V).measurable

/-- Projection `CartanMotionGroup.snd` is measurable. -/
@[fun_prop]
theorem measurable_snd : Measurable (snd : CartanMotionGroup K V → V) :=
  Measurable.snd (measurableEquivProd K V).measurable

/-- `CartanMotionGroup K V` is a Borel space whenever `K` and `V` are Borel spaces and at least one
factor is second-countable. -/
instance instBorelSpace [TopologicalSpace K] [TopologicalSpace V] [BorelSpace K] [BorelSpace V]
    [SecondCountableTopologyEither K V] : BorelSpace (CartanMotionGroup K V) where
  measurable_eq := by
    change MeasurableSpace.comap (equivProd K V) Prod.instMeasurableSpace =
      borel (CartanMotionGroup K V)
    rw [BorelSpace.measurable_eq (α := K × V), ← borel_comap]

end Measurable

section LinAct

variable (K V : Type*) [Group K] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [DistribMulAction K V] [SMulCommClass K ℝ V] [IsIsometricSMul K V]

/-- The orthogonal action of `k : K` on a real inner product space `V` bundled as a linear
isometric equivalence `V ≃ₗᵢ[ℝ] V`. -/
@[expose] def linAct (k : K) : V ≃ₗᵢ[ℝ] V where
  toLinearEquiv := DistribMulAction.toLinearEquiv ℝ V k
  norm_map' v := by simpa [dist_zero_right] using (isometry_smul V k).dist_eq v 0

variable {K V}

/-- Defining evaluation of `CartanMotionGroup.linAct`. -/
theorem linAct_def (k : K) :
    (linAct K V k).toLinearEquiv = DistribMulAction.toLinearEquiv ℝ V k :=
  rfl

@[simp, grind =]
theorem linAct_apply (k : K) (v : V) : linAct K V k v = k • v :=
  rfl

@[simp, grind =]
theorem linAct_symm (k : K) : (linAct K V k).symm = linAct K V k⁻¹ := by
  ext v
  rfl

@[simp]
theorem linAct_one : linAct K V (1 : K) = LinearIsometryEquiv.refl ℝ V := by
  ext v
  simp

@[simp]
theorem linAct_mul (k₁ k₂ : K) :
    linAct K V (k₁ * k₂) = (linAct K V k₂).trans (linAct K V k₁) := by
  ext v
  simp [mul_smul]

/-- Conjugating `x : K` by `k : K` leaves `det(id - linAct x)` invariant. -/
theorem det_id_sub_linAct_conj (k x : K) :
    LinearMap.det (LinearMap.id - (linAct K V (k * x * k⁻¹)).toLinearMap) =
      LinearMap.det (LinearMap.id - (linAct K V x).toLinearMap) := by
  let f : V →ₗ[ℝ] V := LinearMap.id - (linAct K V x).toLinearMap
  have hconj : LinearMap.id - (linAct K V (k * x * k⁻¹)).toLinearMap =
      ((linAct K V k).toLinearMap.comp f).comp (linAct K V k⁻¹).toLinearMap := by
    ext v
    simp [f, smul_sub]
  have hinv : (linAct K V k).toLinearMap.comp (linAct K V k⁻¹).toLinearMap = LinearMap.id := by
    ext v
    simp
  rw [hconj, LinearMap.det_comp, LinearMap.det_comp, mul_assoc, mul_left_comm,
    ← LinearMap.det_comp, hinv, LinearMap.det_id, mul_one]

/-- Preimage of any compact set in `CartanMotionGroup K V` under the conjugation map
`g ↦ g * ⟨x, 0⟩ * g⁻¹` is compact whenever `det(id - linAct K V x) ≠ 0`. -/
theorem isCompact_preimage_conj_inl [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
    [T2Space K] [FiniteDimensional ℝ V] [ContinuousSMul K V] {x : K}
    (hreg : LinearMap.det (LinearMap.id - (linAct K V x).toLinearMap) ≠ 0)
    {C : Set (CartanMotionGroup K V)} (hC : IsCompact C) :
    IsCompact ((fun g : CartanMotionGroup K V ↦ g * ⟨x, 0⟩ * g⁻¹) ⁻¹' C) := by
  let L : V →ₗ[ℝ] V := LinearMap.id - (linAct K V x).toLinearMap
  let T : V ≃L[ℝ] V := (L.equivOfDetNeZero hreg).toContinuousLinearEquiv
  have hCv : Bornology.IsBounded (snd '' C) :=
    (hC.image continuous_snd).isBounded
  obtain ⟨R, hR⟩ := hCv.subset_closedBall 0
  have hsub : (fun g : CartanMotionGroup K V ↦ g * ⟨x, 0⟩ * g⁻¹) ⁻¹' C ⊆
      (homeomorphProd K V).symm ''
        (univ ×ˢ Metric.closedBall (0 : V) (‖(T.symm : V →L[ℝ] V)‖ * R)) := by
    intro g hg
    refine ⟨(g.fst, g.snd), ⟨trivial, ?_⟩, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hnormC : ‖(g * ⟨x, 0⟩ * g⁻¹).snd‖ ≤ R := by
      have hmem : (g * ⟨x, 0⟩ * g⁻¹).snd ∈ Metric.closedBall (0 : V) R :=
        hR ⟨g * ⟨x, 0⟩ * g⁻¹, hg, rfl⟩
      rwa [Metric.mem_closedBall, dist_zero_right] at hmem
    have hiso : ‖(g * ⟨x, 0⟩ * g⁻¹).snd‖ = ‖T g.snd‖ := by
      rw [conj_inl]
      change ‖linAct K V (g.fst * x⁻¹) (T g.snd)‖ = ‖T g.snd‖
      exact (linAct K V (g.fst * x⁻¹)).norm_map (T g.snd)
    calc
      ‖g.snd‖ = ‖T.symm (T g.snd)‖ := by rw [T.symm_apply_apply]
      _ ≤ ‖(T.symm : V →L[ℝ] V)‖ * ‖T g.snd‖ := (T.symm : V →L[ℝ] V).le_opNorm (T g.snd)
      _ = ‖(T.symm : V →L[ℝ] V)‖ * ‖(g * ⟨x, 0⟩ * g⁻¹).snd‖ := by rw [hiso]
      _ ≤ ‖(T.symm : V →L[ℝ] V)‖ * R :=
        mul_le_mul_of_nonneg_left hnormC (ContinuousLinearMap.opNorm_nonneg _)
  have hbig : IsCompact
      ((homeomorphProd K V).symm ''
        (univ ×ˢ Metric.closedBall (0 : V) (‖(T.symm : V →L[ℝ] V)‖ * R))) :=
    (isCompact_univ.prod (isCompact_closedBall (0 : V) _)).image
      (homeomorphProd K V).symm.continuous
  have hclosed : IsClosed ((fun g : CartanMotionGroup K V ↦ g * ⟨x, 0⟩ * g⁻¹) ⁻¹' C) :=
    hC.isClosed.preimage (by fun_prop)
  exact hbig.of_isClosed_subset hclosed hsub

end LinAct

section HaarAndOrbital

variable (K V : Type*) [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- Normalized product Haar measure on `CartanMotionGroup K V`, pushing the product of the
probability Haar measure `TauCeti.haarProb K` and Lebesgue `volume` on `V` along
`(measurableEquivProd K V).symm`. -/
@[expose] noncomputable def haarMeasure : Measure (CartanMotionGroup K V) :=
  Measure.map (measurableEquivProd K V).symm ((TauCeti.haarProb K).prod volume)

variable {K V}

/-- Defining equation for `CartanMotionGroup.haarMeasure`. -/
theorem haarMeasure_def :
    haarMeasure K V =
      Measure.map (measurableEquivProd K V).symm ((TauCeti.haarProb K).prod volume) :=
  rfl

/-- `(measurableEquivProd K V)` is measure-preserving from `haarMeasure K V` to
`(TauCeti.haarProb K).prod volume`. -/
theorem measurePreserving_measurableEquivProd :
    MeasurePreserving (measurableEquivProd K V) (haarMeasure K V)
      ((TauCeti.haarProb K).prod volume) := by
  refine ⟨(measurableEquivProd K V).measurable, ?_⟩
  rw [haarMeasure_def, Measure.map_map (measurableEquivProd K V).measurable
    (measurableEquivProd K V).symm.measurable]
  simp

/-- `(measurableEquivProd K V).symm` is measure-preserving from
`(TauCeti.haarProb K).prod volume` to `haarMeasure K V`. -/
theorem measurePreserving_measurableEquivProd_symm :
    MeasurePreserving (measurableEquivProd K V).symm
      ((TauCeti.haarProb K).prod volume) (haarMeasure K V) :=
  ⟨(measurableEquivProd K V).symm.measurable, rfl⟩

/-- `haarMeasure K V` is a left-invariant Haar measure on `CartanMotionGroup K V`. -/
instance isHaarMeasure_haarMeasure [DistribMulAction K V] [ContinuousSMul K V] :
    Measure.IsHaarMeasure (haarMeasure K V) where
  map_mul_left_eq_self g := by
    have hmul : Measurable (g * · : CartanMotionGroup K V → CartanMotionGroup K V) :=
      (continuous_const_mul g).measurable
    let L : K × V → K × V := fun p ↦ (g.fst * p.1, p.1⁻¹ • g.snd + p.2)
    have hL : Measurable L := by
      fun_prop
    have hLmap : Measure.map L ((TauCeti.haarProb K).prod volume) =
        (TauCeti.haarProb K).prod volume := by
      ext s hs
      rw [Measure.map_apply hL hs, Measure.prod_apply (hL hs), Measure.prod_apply hs]
      have hfib (k : K) : volume (Prod.mk k ⁻¹' (L ⁻¹' s)) =
          volume (Prod.mk (g.fst * k) ⁻¹' s) := by
        change volume ((fun v ↦ k⁻¹ • g.snd + v) ⁻¹' (Prod.mk (g.fst * k) ⁻¹' s)) = _
        exact measure_preimage_add volume (k⁻¹ • g.snd) (Prod.mk (g.fst * k) ⁻¹' s)
      simp_rw [hfib]
      exact lintegral_mul_left_eq_self (fun k ↦ volume (Prod.mk k ⁻¹' s)) g.fst
    rw [haarMeasure_def, Measure.map_map hmul (measurableEquivProd K V).symm.measurable]
    have hcomm : (g * ·) ∘ ⇑(measurableEquivProd K V).symm =
        ⇑(measurableEquivProd K V).symm ∘ L := by
      ext ⟨k, v⟩ <;> rfl
    rw [hcomm, ← Measure.map_map (measurableEquivProd K V).symm.measurable hL, hLmap]
  lt_top_of_isCompact C hC := by
    rw [haarMeasure_def, coe_measurableEquivProd_symm, ← coe_homeomorphProd_symm]
    have : IsFiniteMeasureOnCompacts
        (Measure.map (homeomorphProd K V).symm ((TauCeti.haarProb K).prod volume)) :=
      Measure.IsFiniteMeasureOnCompacts.map _ (homeomorphProd K V).symm
    exact hC.measure_lt_top
  open_pos U hU hUne := by
    rw [haarMeasure_def, coe_measurableEquivProd_symm, ← coe_homeomorphProd_symm]
    have : Measure.IsOpenPosMeasure
        (Measure.map (homeomorphProd K V).symm ((TauCeti.haarProb K).prod volume)) :=
      (homeomorphProd K V).symm.continuous.isOpenPosMeasure_map (homeomorphProd K V).symm.surjective
    exact (hU.measure_pos _ hUne).ne'

/-- When `K` acts linearly and isometrically on `V`, `haarMeasure K V` is inversion-invariant
(hence `CartanMotionGroup K V` is unimodular). -/
instance isInvInvariant_haarMeasure [DistribMulAction K V] [SMulCommClass K ℝ V]
    [IsIsometricSMul K V] [ContinuousSMul K V] :
    Measure.IsInvInvariant (haarMeasure K V) where
  inv_eq_self := by
    change Measure.map Inv.inv (haarMeasure K V) = haarMeasure K V
    let J : K × V → K × V := fun p ↦ (p.1⁻¹, -(p.1 • p.2))
    have hJ : Measurable J := by
      fun_prop
    have hJmap : Measure.map J ((TauCeti.haarProb K).prod volume) =
        (TauCeti.haarProb K).prod volume := by
      ext s hs
      rw [Measure.map_apply hJ hs, Measure.prod_apply (hJ hs), Measure.prod_apply hs]
      have hfib (k : K) : volume (Prod.mk k ⁻¹' (J ⁻¹' s)) =
          volume (Prod.mk k⁻¹ ⁻¹' s) := by
        let e : V ≃ₗᵢ[ℝ] V := (linAct K V k).trans (LinearIsometryEquiv.neg ℝ)
        change volume (e ⁻¹' (Prod.mk k⁻¹ ⁻¹' s)) = _
        exact e.measurePreserving.measure_preimage
          (measurable_prodMk_left hs).nullMeasurableSet
      simp_rw [hfib]
      exact lintegral_inv_eq_self (fun k ↦ volume (Prod.mk k ⁻¹' s))
    rw [haarMeasure_def, Measure.map_map measurable_inv (measurableEquivProd K V).symm.measurable]
    have hcomm : (Inv.inv : CartanMotionGroup K V → CartanMotionGroup K V) ∘
        ⇑(measurableEquivProd K V).symm = ⇑(measurableEquivProd K V).symm ∘ J := by
      ext ⟨k, v⟩ <;> rfl
    rw [hcomm, ← Measure.map_map (measurableEquivProd K V).symm.measurable hJ, hJmap]

/-- When `K` acts linearly and isometrically on `V`, `haarMeasure K V` is right-invariant. -/
instance isMulRightInvariant_haarMeasure [DistribMulAction K V] [SMulCommClass K ℝ V]
    [IsIsometricSMul K V] [ContinuousSMul K V] :
    Measure.IsMulRightInvariant (haarMeasure K V) where
  map_mul_right_eq_self g := by
    have hcomp : (· * g : CartanMotionGroup K V → CartanMotionGroup K V) =
        Inv.inv ∘ (g⁻¹ * ·) ∘ Inv.inv :=
      funext fun h ↦ by simp only [Function.comp_apply, mul_inv_rev, inv_inv]
    have hinv : Measure.map Inv.inv (haarMeasure K V) = haarMeasure K V := by
      rw [← Measure.inv_def, Measure.inv_eq_self]
    rw [hcomp, ← Measure.map_map measurable_inv
      ((continuous_const_mul g⁻¹).measurable.comp measurable_inv),
      ← Measure.map_map (continuous_const_mul g⁻¹).measurable measurable_inv,
      hinv, map_mul_left_eq_self, hinv]

/-- Bochner integral against `haarMeasure K V` unfolds to the iterated integral over `K` and `V`
for integrable functions. -/
theorem integral_haarMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : CartanMotionGroup K V → E} (hf : Integrable f (haarMeasure K V)) :
    ∫ g, f g ∂(haarMeasure K V) =
      ∫ k : K, ∫ v : V, f ⟨k, v⟩ ∂volume ∂(TauCeti.haarProb K) := by
  have hf' : Integrable (fun p : K × V ↦ f ⟨p.1, p.2⟩) ((TauCeti.haarProb K).prod volume) := by
    rwa [haarMeasure_def,
      integrable_map_equiv (measurableEquivProd K V).symm] at hf
  rw [haarMeasure_def, integral_map_equiv (measurableEquivProd K V).symm]
  exact integral_prod (fun p : K × V ↦ f ⟨p.1, p.2⟩) hf'

/-- The **orbital integral** of `f : CartanMotionGroup K V → ℂ` along the conjugacy class of the
rotational element `⟨x, 0⟩`, integrated first over `v : V` and then over `k : K`. -/
@[expose] noncomputable def orbitalIntegral [DistribMulAction K V] (x : K)
    (f : CartanMotionGroup K V → ℂ) : ℂ :=
  ∫ k : K, ∫ v : V, f (⟨k, v⟩ * ⟨x, 0⟩ * ⟨k, v⟩⁻¹) ∂volume ∂(TauCeti.haarProb K)

/-- Defining equation for `CartanMotionGroup.orbitalIntegral`. -/
theorem orbitalIntegral_def [DistribMulAction K V] (x : K) (f : CartanMotionGroup K V → ℂ) :
    orbitalIntegral x f =
      ∫ k : K, ∫ v : V, f (⟨k, v⟩ * ⟨x, 0⟩ * ⟨k, v⟩⁻¹) ∂volume ∂(TauCeti.haarProb K) :=
  rfl

/-- When `g ↦ f (g * ⟨x, 0⟩ * g⁻¹)` is integrable with respect to `haarMeasure K V`, its integral
equals `orbitalIntegral x f`. -/
theorem orbitalIntegral_eq_integral_haarMeasure [DistribMulAction K V] (x : K)
    {f : CartanMotionGroup K V → ℂ}
    (hf : Integrable (fun g ↦ f (g * ⟨x, 0⟩ * g⁻¹)) (haarMeasure K V)) :
    orbitalIntegral x f = ∫ g, f (g * ⟨x, 0⟩ * g⁻¹) ∂(haarMeasure K V) :=
  (integral_haarMeasure hf).symm

/-- Linear-isometry change of variables `w = (k * x⁻¹) • v` in `orbitalIntegral x f`. -/
theorem orbitalIntegral_eq_sub_conj [DistribMulAction K V] [SMulCommClass K ℝ V]
    [IsIsometricSMul K V] (x : K) (f : CartanMotionGroup K V → ℂ) :
    orbitalIntegral x f =
      ∫ k : K, ∫ w : V, f ⟨k * x * k⁻¹, w - (k * x * k⁻¹) • w⟩ ∂volume ∂(TauCeti.haarProb K) := by
  rw [orbitalIntegral_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
  dsimp only
  have hinner (v : V) : (⟨k, v⟩ : CartanMotionGroup K V) * ⟨x, 0⟩ * ⟨k, v⟩⁻¹ =
      ⟨k * x * k⁻¹,
        linAct K V (k * x⁻¹) v - (k * x * k⁻¹) • linAct K V (k * x⁻¹) v⟩ := by
    rw [conj_inl_eq_sub]
    ext
    · rfl
    · simp [mul_smul, inv_smul_smul]
  simp_rw [hinner]
  exact MeasureTheory.integral_comp (linAct K V (k * x⁻¹))
    (fun w ↦ f ⟨k * x * k⁻¹, w - (k * x * k⁻¹) • w⟩)

/-- **Orbital integral Jacobian formula**: for every `x : K` whose action on `V` has regular
fixed-point complement `det(id - linAct K V x) ≠ 0`, the orbital integral of `f` factors into
`|det(id - linAct K V x)|⁻¹` times the decoupled integral of `f ⟨k * x * k⁻¹, v⟩`. -/
theorem orbitalIntegral_eq_det_inv_mul [DistribMulAction K V] [SMulCommClass K ℝ V]
    [IsIsometricSMul K V] {x : K}
    (hreg : LinearMap.det (LinearMap.id - (linAct K V x).toLinearMap) ≠ 0)
    (f : CartanMotionGroup K V → ℂ) :
    orbitalIntegral x f =
      ((|LinearMap.det (LinearMap.id - (linAct K V x).toLinearMap)| : ℝ) : ℂ)⁻¹ *
        ∫ k : K, ∫ v : V, f ⟨k * x * k⁻¹, v⟩ ∂volume ∂(TauCeti.haarProb K) := by
  rw [orbitalIntegral_eq_sub_conj, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
  dsimp only
  let L : V →ₗ[ℝ] V := LinearMap.id - (linAct K V (k * x * k⁻¹)).toLinearMap
  have hdet : LinearMap.det L = LinearMap.det (LinearMap.id - (linAct K V x).toLinearMap) :=
    det_id_sub_linAct_conj k x
  have hL : LinearMap.det L ≠ 0 := hdet ▸ hreg
  let e : V ≃ᵐ V := (L.equivOfDetNeZero hL).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have he (w : V) : e w = w - (k * x * k⁻¹) • w := rfl
  simp_rw [← he]
  rw [← integral_map_equiv e (fun v ↦ f ⟨k * x * k⁻¹, v⟩)]
  have hmap : Measure.map e volume = ENNReal.ofReal |(LinearMap.det L)⁻¹| • (volume : Measure V) :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume hL
  rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), hdet, abs_inv,
    Complex.real_smul, Complex.ofReal_inv]

/-- Unsigned specialization of `orbitalIntegral_eq_det_inv_mul` when
`0 ≤ LinearMap.det (LinearMap.id - (linAct K V x).toLinearMap)`. -/
theorem orbitalIntegral_eq_det_inv_mul_of_nonneg [DistribMulAction K V] [SMulCommClass K ℝ V]
    [IsIsometricSMul K V] {x : K}
    (hreg : LinearMap.det (LinearMap.id - (linAct K V x).toLinearMap) ≠ 0)
    (hnonneg : 0 ≤ LinearMap.det (LinearMap.id - (linAct K V x).toLinearMap))
    (f : CartanMotionGroup K V → ℂ) :
    orbitalIntegral x f =
      ((LinearMap.det (LinearMap.id - (linAct K V x).toLinearMap) : ℝ) : ℂ)⁻¹ *
        ∫ k : K, ∫ v : V, f ⟨k * x * k⁻¹, v⟩ ∂volume ∂(TauCeti.haarProb K) := by
  rw [orbitalIntegral_eq_det_inv_mul hreg f, abs_of_nonneg hnonneg]

/-- Group convolution `(conv f₁ f₂) g = ∫ h, f₁ h * f₂ (h⁻¹ * g) ∂(haarMeasure K V)` on
`CartanMotionGroup K V`. -/
@[expose] noncomputable def conv [DistribMulAction K V] (f₁ f₂ : CartanMotionGroup K V → ℂ)
    (g : CartanMotionGroup K V) : ℂ :=
  ∫ h, f₁ h * f₂ (h⁻¹ * g) ∂(haarMeasure K V)

/-- Defining equation for `CartanMotionGroup.conv`. -/
theorem conv_def [DistribMulAction K V] (f₁ f₂ : CartanMotionGroup K V → ℂ) :
    conv f₁ f₂ = fun g ↦ ∫ h, f₁ h * f₂ (h⁻¹ * g) ∂(haarMeasure K V) :=
  rfl

@[simp, grind =]
theorem conv_apply [DistribMulAction K V] (f₁ f₂ : CartanMotionGroup K V → ℂ)
    (g : CartanMotionGroup K V) :
    conv f₁ f₂ g = ∫ h, f₁ h * f₂ (h⁻¹ * g) ∂(haarMeasure K V) :=
  rfl

private lemma integrable_conj_mul_prod [T2Space K] [SecondCountableTopology K]
    [DistribMulAction K V] [SMulCommClass K ℝ V] [IsIsometricSMul K V] [ContinuousSMul K V]
    {x : K} (hreg : LinearMap.det (LinearMap.id - (linAct K V x).toLinearMap) ≠ 0)
    (f₁ f₂ : C_c(CartanMotionGroup K V, ℂ))
    {ψ : CartanMotionGroup K V → CartanMotionGroup K V → CartanMotionGroup K V}
    (hψ : Continuous (Function.uncurry ψ))
    {C : Set (CartanMotionGroup K V)} (hC : IsCompact C)
    (hsub : ∀ g h, h ∈ tsupport f₁ → ψ g h ∈ tsupport f₂ → g * ⟨x, 0⟩ * g⁻¹ ∈ C) :
    Integrable (Function.uncurry fun g h ↦ f₁ h * f₂ (ψ g h))
      ((haarMeasure K V).prod (haarMeasure K V)) := by
  refine Continuous.integrable_of_hasCompactSupport
    ((f₁.continuous.comp _root_.continuous_snd).mul (f₂.continuous.comp hψ)) ?_
  refine HasCompactSupport.of_support_subset_isCompact
    ((isCompact_preimage_conj_inl hreg hC).prod f₁.hasCompactSupport) ?_
  rintro ⟨g, h⟩ hgh
  rw [Function.mem_support, Function.uncurry_apply_pair] at hgh
  have ha : h ∈ tsupport f₁ := subset_tsupport f₁ (left_ne_zero_of_mul hgh)
  have hb : ψ g h ∈ tsupport f₂ := subset_tsupport f₂ (right_ne_zero_of_mul hgh)
  exact ⟨hsub g h ha hb, ha⟩

private lemma integral_mul_inv_right_eq_left {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.IsInvInvariant]
    (f₁ f₂ : G → ℂ) (a : G) :
    ∫ h, f₁ h * f₂ (a * h⁻¹) ∂μ = ∫ h, f₂ h * f₁ (h⁻¹ * a) ∂μ := by
  calc
    ∫ h, f₁ h * f₂ (a * h⁻¹) ∂μ
      = ∫ h, f₁ h⁻¹ * f₂ (a * h⁻¹⁻¹) ∂μ :=
        (integral_inv_eq_self (fun h ↦ f₁ h * f₂ (a * h⁻¹)) μ).symm
    _ = ∫ h, f₁ (a⁻¹ * h)⁻¹ * f₂ (a * (a⁻¹ * h)⁻¹⁻¹) ∂μ :=
        (integral_mul_left_eq_self (fun h ↦ f₁ h⁻¹ * f₂ (a * h⁻¹⁻¹)) a⁻¹).symm
    _ = ∫ h, f₂ h * f₁ (h⁻¹ * a) ∂μ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun h ↦ ?_)
        dsimp only
        rw [inv_inv, mul_inv_cancel_left, mul_inv_rev, inv_inv, mul_comm]

/-- **Traciality of regular orbital integrals on convolution**: for every `x : K` with
`det(id - linAct K V x) ≠ 0` and all compactly supported continuous functions
`f₁, f₂ : C_c(CartanMotionGroup K V, ℂ)` on a second-countable Hausdorff compact group `K`,
`orbitalIntegral x (conv f₁ f₂) = orbitalIntegral x (conv f₂ f₁)`. -/
theorem orbitalIntegral_conv_comm [T2Space K] [SecondCountableTopology K] [DistribMulAction K V]
    [SMulCommClass K ℝ V] [IsIsometricSMul K V] [ContinuousSMul K V] {x : K}
    (hreg : LinearMap.det (LinearMap.id - (linAct K V x).toLinearMap) ≠ 0)
    (f₁ f₂ : C_c(CartanMotionGroup K V, ℂ)) :
    orbitalIntegral x (conv f₁ f₂) = orbitalIntegral x (conv f₂ f₁) := by
  let μ := haarMeasure K V
  let Φ : CartanMotionGroup K V → CartanMotionGroup K V := fun g ↦ g * ⟨x, 0⟩ * g⁻¹
  have hpair₁ : Integrable (Function.uncurry fun g h ↦ f₁ h * f₂ (h⁻¹ * Φ g)) (μ.prod μ) := by
    refine integrable_conj_mul_prod hreg f₁ f₂ (by fun_prop)
      (f₁.hasCompactSupport.mul f₂.hasCompactSupport) fun g h ha hb ↦ ?_
    simpa only [mul_inv_cancel_left] using Set.mul_mem_mul ha hb
  have hpair₂ : Integrable (Function.uncurry fun g h ↦ f₁ h * f₂ (Φ g * h⁻¹)) (μ.prod μ) := by
    refine integrable_conj_mul_prod hreg f₁ f₂ (by fun_prop)
      (f₂.hasCompactSupport.mul f₁.hasCompactSupport) fun g h ha hb ↦ ?_
    simpa only [inv_mul_cancel_right] using Set.mul_mem_mul hb ha
  have hint₁ : Integrable (fun g ↦ conv f₁ f₂ (Φ g)) μ := by
    simpa [conv_apply] using hpair₁.integral_prod_left
  have hint₂ : Integrable (fun g ↦ conv f₂ f₁ (Φ g)) μ := by
    have hswap : (fun g ↦ conv f₂ f₁ (Φ g)) = fun g ↦ ∫ h, f₁ h * f₂ (Φ g * h⁻¹) ∂μ := by
      ext g
      rw [conv_apply]
      exact (integral_mul_inv_right_eq_left μ f₁ f₂ (Φ g)).symm
    rw [hswap]
    exact hpair₂.integral_prod_left
  rw [orbitalIntegral_eq_integral_haarMeasure x hint₁,
    orbitalIntegral_eq_integral_haarMeasure x hint₂]
  simp only [conv_apply]
  calc
    ∫ g, (∫ h, f₁ h * f₂ (h⁻¹ * Φ g) ∂μ) ∂μ
      = ∫ h, (∫ g, f₁ h * f₂ (h⁻¹ * Φ g) ∂μ) ∂μ := integral_integral_swap hpair₁
    _ = ∫ h, (∫ g, f₁ h * f₂ (Φ g * h⁻¹) ∂μ) ∂μ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun h ↦ ?_)
        dsimp only
        calc
          ∫ g, f₁ h * f₂ (h⁻¹ * Φ g) ∂μ
            = ∫ g, f₁ h * f₂ (h⁻¹ * Φ (h * g)) ∂μ :=
              (integral_mul_left_eq_self (fun g ↦ f₁ h * f₂ (h⁻¹ * Φ g)) h).symm
          _ = ∫ g, f₁ h * f₂ (Φ g * h⁻¹) ∂μ := by
              refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
              dsimp only [Φ]
              have hconj : h⁻¹ * (h * g * ⟨x, 0⟩ * (h * g)⁻¹) = g * ⟨x, 0⟩ * g⁻¹ * h⁻¹ := by
                simp [mul_assoc]
              rw [hconj]
    _ = ∫ g, (∫ h, f₁ h * f₂ (Φ g * h⁻¹) ∂μ) ∂μ := (integral_integral_swap hpair₂).symm
    _ = ∫ g, (∫ h, f₂ h * f₁ (h⁻¹ * Φ g) ∂μ) ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall fun g ↦
          integral_mul_inv_right_eq_left μ f₁ f₂ (Φ g))

end HaarAndOrbital

section Benchmarks

/-- **Singular benchmark**: at the identity element `x = 1`, `id - linAct K V 1 = 0`, so its
determinant vanishes on every nontrivial real inner product space `V`. -/
theorem det_id_sub_linAct_one {K V : Type*} [Group K] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V] [DistribMulAction K V]
    [SMulCommClass K ℝ V] [IsIsometricSMul K V] :
    LinearMap.det (LinearMap.id - (linAct K V (1 : K)).toLinearMap) = 0 := by
  have hpos : 0 < Module.finrank ℝ V := Module.finrank_pos
  have hzero : (LinearMap.id - (linAct K V (1 : K)).toLinearMap) =
      (0 : ℝ) • (LinearMap.id : V →ₗ[ℝ] V) := by
    ext v
    simp
  rw [hzero, LinearMap.det_smul, LinearMap.det_id, zero_pow hpos.ne', mul_one]

/-- **Regular benchmark on `SE(2) = Circle ⋉ ℂ`**: at the half-turn `(-1 : Circle)`,
`det(id - linAct Circle ℂ (-1)) = 4`, witnessing nonvanishing regularity in the Jacobian formula. -/
theorem det_id_sub_linAct_circle_neg_one :
    LinearMap.det (LinearMap.id - (linAct Circle ℂ (-1 : Circle)).toLinearMap) = (4 : ℝ) := by
  have htwo : (LinearMap.id - (linAct Circle ℂ (-1 : Circle)).toLinearMap) =
      (2 : ℝ) • (LinearMap.id : ℂ →ₗ[ℝ] ℂ) := by
    ext z
    change z - (-1 : Circle) • z = (2 : ℝ) • z
    rw [Circle.smul_def]
    simp [two_smul]
  rw [htwo, LinearMap.det_smul, LinearMap.det_id,
    Module.finrank_eq_card_basis Complex.basisOneI]
  norm_num

/-- **Explicit orbital integral evaluation on `SE(2)`**: at `(-1 : Circle)`, the orbital integral of
a rotationally independent function `⟨_, z⟩ ↦ g z` equals `4⁻¹ * ∫ z : ℂ, g z`. -/
theorem orbitalIntegral_circle_neg_one (g : ℂ → ℂ) :
    orbitalIntegral (-1 : Circle) (fun p : CartanMotionGroup Circle ℂ ↦ g p.snd) =
      (4 : ℂ)⁻¹ * ∫ z : ℂ, g z ∂volume := by
  have hreg : LinearMap.det (LinearMap.id - (linAct Circle ℂ (-1 : Circle)).toLinearMap) ≠ 0 := by
    rw [det_id_sub_linAct_circle_neg_one]
    norm_num
  rw [orbitalIntegral_eq_det_inv_mul hreg, det_id_sub_linAct_circle_neg_one]
  simp only [abs_of_pos (by norm_num : (0 : ℝ) < 4), Complex.ofReal_ofNat, integral_const]
  have hprob : (TauCeti.haarProb Circle).real univ = 1 := by
    simp [Measure.real]
  rw [hprob, one_smul]

end Benchmarks

end CartanMotionGroup

end HarmonicAnalysis
