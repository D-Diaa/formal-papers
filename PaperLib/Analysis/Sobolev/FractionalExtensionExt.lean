/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
public import PaperLib.Analysis.Sobolev.GagliardoWsp
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic

import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Analysis.Calculus.GraphFlattening
import TauCeti.Analysis.Sobolev.Trace.Reflection.Basic
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Fractional Sobolev Banach Spaces and Bounded Lipschitz Domain Extensions

Under standard Lean axioms, this module constructs the bundled fractional Gagliardo--Sobolev
Banach space `MeasureTheory.WspSpace` on measurable subsets of finite-dimensional real inner
product spaces, develops affine-isometry energy invariance, Lipschitz cutoff multiplication, and
separated zero-extension operators, and constructs bounded linear extension operators from bounded
Lipschitz domains to the whole ambient space with bounded support for `1 ≤ p < ∞` and `0 < s < 1`.

## Main declarations

* `MeasureTheory.WspSpace`, `MeasureTheory.MemWsp.toWspSpace`, `MeasureTheory.WspSpace.memWsp`,
  `MeasureTheory.WspSpace.toLpCLM`: bundled fractional Sobolev space `W^{s,p}(Ω)` with
  `NormedAddCommGroup`, `NormedSpace ℝ`, and `CompleteSpace` instances.
* `MeasureTheory.gagliardoEnergy_comp_affineIsometryEquiv`,
  `MeasureTheory.lipschitzWith_of_contDiff_hasCompactSupport`,
  `MeasureTheory.exists_wspCutoffMulCLM`, `MeasureTheory.exists_wspZeroExtendCLM`: affine-isometry
  invariance, smooth bump Lipschitz bounds, cutoff multiplication, and separated zero-extension on
  `WspSpace`.
* `MeasureTheory.exists_wspExtensionCLM_of_isLipschitzDomainWith`,
  `MeasureTheory.exists_wspExtensionCLM_of_isBoundedLipschitzDomain`: bounded linear extension
  operators `W^{s,p}(Ω) →L[ℝ] W^{s,p}(E)` with bounded support on bounded Lipschitz domains.
* `MeasureTheory.nontrivial_wspSpace_ball3`, `MeasureTheory.exists_wspExtensionCLM_ball3`,
  `MeasureTheory.not_exists_wspSpace_ae_eq_const_univ`: positive domain witnesses on the unit ball
  in `ℝ³` and whole-space constant-extension obstruction.
-/

@[expose] public noncomputable section

namespace MeasureTheory

open Filter Metric Module Set TauCeti TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

/-! ### 1. Bundled Fractional Sobolev Banach Space `WspSpace` -/

section WspBanach
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
local instance instFactOneLeOfRealFex {p : ℝ} [Fact (1 ≤ p)] : Fact (1 ≤ ENNReal.ofReal p) :=
  ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal Fact.out⟩

/-- The bundled fractional Gagliardo--Sobolev space `W^{s,p}(Ω)` of equivalence classes in
`L^p(Ω)` having finite Gagliardo energy `TauCeti.gagliardoEnergy p s Ω`. -/
structure WspSpace (p s : ℝ) [Fact (1 ≤ p)] (Ω : Set E) where
  /-- Underlying `L^p(Ω)` equivalence class. -/
  toLp : Lp ℝ (ENNReal.ofReal p) (volume.restrict Ω)
  /-- Finiteness of the fractional Gagliardo energy on `Ω`. -/
  gagliardoEnergy_ne_top : TauCeti.gagliardoEnergy p s Ω toLp ≠ ⊤

/-- Construct an element of `WspSpace p s Ω` from a function satisfying `TauCeti.MemWsp`. -/
def MemWsp.toWspSpace {p s : ℝ} [Fact (1 ≤ p)] {Ω : Set E} {u : E → ℝ}
    (hu : TauCeti.MemWsp p s Ω u) : WspSpace p s Ω :=
  ⟨hu.memLp.toLp u, (TauCeti.gagliardoEnergy_congr_ae (MemLp.coeFn_toLp hu.memLp)).trans_ne
    hu.gagliardoEnergy_ne_top⟩

namespace WspSpace
variable {p s : ℝ} [Fact (1 ≤ p)] {Ω : Set E}

/-- Coercion of an element of `WspSpace p s Ω` to a function `E → ℝ` via `toLp`. -/
instance instCoeFun : CoeFun (WspSpace p s Ω) (fun _ ↦ E → ℝ) := ⟨fun u ↦ (u.toLp : E → ℝ)⟩

theorem toLp_injective :
    Function.Injective (WspSpace.toLp : WspSpace p s Ω → Lp ℝ (ENNReal.ofReal p) _) := by
  rintro ⟨u, _⟩ ⟨v, _⟩ h; dsimp only at h; subst h; rfl

@[simp] theorem toLp_inj {u v : WspSpace p s Ω} : u.toLp = v.toLp ↔ u = v := toLp_injective.eq_iff

/-- Two elements of `WspSpace p s Ω` are equal iff they agree `volume.restrict Ω`-a.e. -/
@[ext] theorem ext {u v : WspSpace p s Ω} (h : (u : E → ℝ) =ᵐ[volume.restrict Ω] (v : E → ℝ)) :
    u = v := toLp_injective (Lp.ext h)

/-- Every element of `WspSpace p s Ω` satisfies `TauCeti.MemWsp p s Ω`. -/
theorem memWsp (u : WspSpace p s Ω) : TauCeti.MemWsp p s Ω u :=
  (TauCeti.memWsp_iff p s Ω u).mpr ⟨Lp.memLp u.toLp, u.gagliardoEnergy_ne_top⟩

theorem coeFn_toWspSpace {u : E → ℝ} (hu : TauCeti.MemWsp p s Ω u) :
    (MemWsp.toWspSpace hu : E → ℝ) =ᵐ[volume.restrict Ω] u := MemLp.coeFn_toLp hu.memLp

@[simp] theorem toLp_toWspSpace {u : E → ℝ} (hu : TauCeti.MemWsp p s Ω u) :
    (MemWsp.toWspSpace hu).toLp = hu.memLp.toLp u := rfl

@[simp] theorem toWspSpace_coeFn (u : WspSpace p s Ω) : MemWsp.toWspSpace u.memWsp = u :=
  ext (coeFn_toWspSpace u.memWsp)

private theorem p_pos : 0 < p := zero_lt_one.trans_le Fact.out

/-- Zero element of `WspSpace p s Ω`. -/
instance instZero : Zero (WspSpace p s Ω) := ⟨⟨0, by
  rw [TauCeti.gagliardoEnergy_congr_ae (Lp.coeFn_zero ℝ _ _),
    TauCeti.gagliardoEnergy_zero (zero_lt_one.trans_le (Fact.out : 1 ≤ p))]
  exact ENNReal.zero_ne_top⟩⟩

/-- Addition on `WspSpace p s Ω`. -/
instance instAdd : Add (WspSpace p s Ω) := ⟨fun u v ↦ ⟨u.toLp + v.toLp,
  (TauCeti.gagliardoEnergy_congr_ae (Lp.coeFn_add u.toLp v.toLp)).trans_ne
    (u.memWsp.add (Fact.out : 1 ≤ p) v.memWsp).gagliardoEnergy_ne_top⟩⟩

/-- Negation on `WspSpace p s Ω`. -/
instance instNeg : Neg (WspSpace p s Ω) := ⟨fun u ↦ ⟨-u.toLp, (TauCeti.gagliardoEnergy_congr_ae
  (Lp.coeFn_neg u.toLp)).trans_ne u.memWsp.neg.gagliardoEnergy_ne_top⟩⟩

/-- Subtraction on `WspSpace p s Ω`. -/
instance instSub : Sub (WspSpace p s Ω) := ⟨fun u v ↦ ⟨u.toLp - v.toLp,
  (TauCeti.gagliardoEnergy_congr_ae (Lp.coeFn_sub u.toLp v.toLp)).trans_ne
    (u.memWsp.sub (Fact.out : 1 ≤ p) v.memWsp).gagliardoEnergy_ne_top⟩⟩

/-- Scalar multiplication on `WspSpace p s Ω`. -/
instance instSMul : SMul ℝ (WspSpace p s Ω) := ⟨fun c u ↦ ⟨c • u.toLp,
  (TauCeti.gagliardoEnergy_congr_ae (Lp.coeFn_smul c u.toLp)).trans_ne
    (u.memWsp.smul (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).le c).gagliardoEnergy_ne_top⟩⟩

@[simp] theorem toLp_zero : (0 : WspSpace p s Ω).toLp = 0 := rfl

@[simp] theorem toLp_add (u v : WspSpace p s Ω) : (u + v).toLp = u.toLp + v.toLp := rfl

@[simp] theorem toLp_neg (u : WspSpace p s Ω) : (-u).toLp = -u.toLp := rfl

@[simp] theorem toLp_sub (u v : WspSpace p s Ω) : (u - v).toLp = u.toLp - v.toLp := rfl

@[simp] theorem toLp_smul (c : ℝ) (u : WspSpace p s Ω) : (c • u).toLp = c • u.toLp := rfl

theorem coeFn_zero : ((0 : WspSpace p s Ω) : E → ℝ) =ᵐ[volume.restrict Ω] 0 := Lp.coeFn_zero ℝ _ _

theorem coeFn_add (u v : WspSpace p s Ω) :
    ((u + v : WspSpace p s Ω) : E → ℝ) =ᵐ[volume.restrict Ω] u + v := Lp.coeFn_add u.toLp v.toLp

theorem coeFn_neg (u : WspSpace p s Ω) :
    ((-u : WspSpace p s Ω) : E → ℝ) =ᵐ[volume.restrict Ω] -u := Lp.coeFn_neg u.toLp

theorem coeFn_sub (u v : WspSpace p s Ω) :
    ((u - v : WspSpace p s Ω) : E → ℝ) =ᵐ[volume.restrict Ω] u - v := Lp.coeFn_sub u.toLp v.toLp

theorem coeFn_smul (c : ℝ) (u : WspSpace p s Ω) :
    ((c • u : WspSpace p s Ω) : E → ℝ) =ᵐ[volume.restrict Ω] c • (u : E → ℝ) := Lp.coeFn_smul c _

/-- Norm on `WspSpace p s Ω`: `‖u‖ = ‖u.toLp‖ + TauCeti.gagliardoSeminorm p s Ω u`. -/
instance instNorm : Norm (WspSpace p s Ω) := ⟨fun u ↦ ‖u.toLp‖ + TauCeti.gagliardoSeminorm p s Ω u⟩

theorem norm_def (u : WspSpace p s Ω) : ‖u‖ = ‖u.toLp‖ + TauCeti.gagliardoSeminorm p s Ω u := rfl

theorem norm_toLp_le (u : WspSpace p s Ω) : ‖u.toLp‖ ≤ ‖u‖ :=
  le_add_of_nonneg_right (TauCeti.gagliardoSeminorm_nonneg p s Ω u)

theorem gagliardoSeminorm_le_norm (u : WspSpace p s Ω) :
    TauCeti.gagliardoSeminorm p s Ω u ≤ ‖u‖ := le_add_of_nonneg_left (norm_nonneg u.toLp)

private def kernelMeasure (Ω : Set E) : Measure (E × E) :=
  ((volume.restrict Ω).prod (volume.restrict Ω)).withDensity
    (fun z : E × E ↦ ‖z.1 - z.2‖ₑ ^ (-(Module.finrank ℝ E : ℝ)))

private def diffQuot (s : ℝ) (u : E → ℝ) (z : E × E) : ℝ := (u z.1 - u z.2) / ‖z.1 - z.2‖ ^ s

private theorem diffQuot_congr_ae {u v : E → ℝ} (h : u =ᵐ[volume.restrict Ω] v) :
    diffQuot s u =ᵐ[kernelMeasure Ω] diffQuot s v :=
  withDensity_absolutelyContinuous _ _ (((Measure.quasiMeasurePreserving_fst.ae h).and
    (Measure.quasiMeasurePreserving_snd.ae h)).mono fun _ ⟨h1, h2⟩ ↦ by simp [diffQuot, h1, h2])

private theorem aestronglyMeasurable_diffQuot {u : E → ℝ}
    (hu : AEStronglyMeasurable u (volume.restrict Ω)) :
    AEStronglyMeasurable (diffQuot s u) (kernelMeasure Ω) :=
  let hmk := hu.stronglyMeasurable_mk.measurable
  (((hmk.comp measurable_fst).sub (hmk.comp measurable_snd)).div
    (((measurable_fst.sub measurable_snd).norm).pow_const s)).aestronglyMeasurable.congr
      (diffQuot_congr_ae hu.ae_eq_mk).symm

private theorem lintegral_diffQuot_eq_gagliardoEnergy {u : E → ℝ}
    (hu : AEStronglyMeasurable u (volume.restrict Ω)) :
    ∫⁻ z, ‖diffQuot s u z‖ₑ ^ p ∂kernelMeasure Ω = TauCeti.gagliardoEnergy p s Ω u := by
  rw [lintegral_congr_ae ((diffQuot_congr_ae (Ω := Ω) (s := s) hu.ae_eq_mk).mono fun _ hz ↦
      congrArg (fun t : ℝ ↦ ‖t‖ₑ ^ p) hz),
    TauCeti.gagliardoEnergy_congr_ae hu.ae_eq_mk]
  obtain ⟨v, hvm, hv⟩ : ∃ v : E → ℝ, Measurable v ∧ hu.mk u = v :=
    ⟨_, hu.stronglyMeasurable_mk.measurable, rfl⟩
  rw [hv]; unfold kernelMeasure
  have hdm : Measurable fun z : E × E ↦ ‖diffQuot s v z‖ₑ ^ p :=
    ((((hvm.comp measurable_fst).sub (hvm.comp measurable_snd)).div
      (((measurable_fst.sub measurable_snd).norm).pow_const s)).eNorm).pow_const p
  have hwm : Measurable fun z : E × E ↦ ‖z.1 - z.2‖ₑ ^ (-(Module.finrank ℝ E : ℝ)) :=
    ((measurable_fst.sub measurable_snd).eNorm).pow_const _
  rw [lintegral_withDensity_eq_lintegral_mul _ hwm hdm, lintegral_prod _ (hwm.mul hdm).aemeasurable,
    TauCeti.gagliardoEnergy_def]
  refine lintegral_congr fun x ↦ lintegral_congr fun y ↦ ?_
  dsimp only [Pi.mul_apply, diffQuot]; by_cases hxy : x = y
  · subst hxy; simp [ENNReal.zero_rpow_of_pos (p_pos (p := p))]
  · have hpos : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr hxy
    have hdiv : ‖(v x - v y) / ‖x - y‖ ^ s‖ₑ = ‖v x - v y‖ₑ * ‖x - y‖ₑ ^ (-s) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hpos.le, eNorm_mul, Real.eNorm_eq_ofReal
        (Real.rpow_nonneg hpos.le _), ← ENNReal.ofReal_rpow_of_pos hpos, ofReal_norm]
    rw [hdiv, ENNReal.mul_rpow_of_nonneg _ _ (p_pos (p := p)).le, ← ENNReal.rpow_mul, ← mul_assoc,
      mul_comm (‖x - y‖ₑ ^ _), mul_assoc, ← ENNReal.rpow_add _ _ (by simp [sub_eq_zero, hxy])
        eNorm_lt_top.ne, div_eq_mul_inv, ← ENNReal.rpow_neg]; congr 2; ring

private theorem memLp_diffQuot (u : WspSpace p s Ω) :
    MemLp (diffQuot s u) (ENNReal.ofReal p) (kernelMeasure Ω) := by
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr p_pos).ne'
      ENNReal.ofReal_ne_top (aestronglyMeasurable_diffQuot (Lp.aestronglyMeasurable u.toLp)),
    ENNReal.toReal_ofReal (p_pos (p := p)).le,
    lintegral_diffQuot_eq_gagliardoEnergy (Lp.aestronglyMeasurable u.toLp)]
  exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr (p_pos (p := p)).le)
    u.gagliardoEnergy_ne_top

private theorem norm_diffQuot_toLp (u : WspSpace p s Ω) :
    ‖(memLp_diffQuot u).toLp (diffQuot s u)‖ = TauCeti.gagliardoSeminorm p s Ω u := by
  rw [Lp.norm_toLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr p_pos).ne'
      ENNReal.ofReal_ne_top (aestronglyMeasurable_diffQuot (Lp.aestronglyMeasurable u.toLp)),
    ENNReal.toReal_ofReal (p_pos (p := p)).le,
    lintegral_diffQuot_eq_gagliardoEnergy (Lp.aestronglyMeasurable u.toLp),
    ← ENNReal.toReal_rpow, TauCeti.gagliardoSeminorm_def]

private abbrev ProdTarget (p : ℝ) (Ω : Set E) := WithLp 1
  (Lp ℝ (ENNReal.ofReal p) (volume.restrict Ω) × Lp ℝ (ENNReal.ofReal p) (kernelMeasure Ω))

private def toProdFun (u : WspSpace p s Ω) : ProdTarget p Ω :=
  WithLp.toLp 1 (u.toLp, (memLp_diffQuot u).toLp (diffQuot s u))

private theorem toProdFun_zero : toProdFun (0 : WspSpace p s Ω) = 0 := by
  apply WithLp.ofLp_injective 1; ext1; · exact toLp_zero (p := p) (s := s) (Ω := Ω)
  change ((memLp_diffQuot (0 : WspSpace p s Ω)).toLp _ : Lp ℝ _ _) = 0; apply Lp.ext
  filter_upwards [MemLp.coeFn_toLp (memLp_diffQuot (0 : WspSpace p s Ω)),
    Lp.coeFn_zero ℝ (ENNReal.ofReal p) (kernelMeasure Ω),
    diffQuot_congr_ae (s := s) (coeFn_zero (E := E) (p := p) (s := s) (Ω := Ω))] with z h1 h0 hd
  rw [h1, hd, h0]; simp [diffQuot]

private theorem toProdFun_add (u v : WspSpace p s Ω) :
    toProdFun (u + v) = toProdFun u + toProdFun v := by
  apply WithLp.ofLp_injective 1; ext1; · exact toLp_add u v
  change ((memLp_diffQuot (u + v)).toLp (diffQuot s (u + v)) : Lp ℝ _ _) =
    (memLp_diffQuot u).toLp (diffQuot s u) + (memLp_diffQuot v).toLp (diffQuot s v)
  apply Lp.ext; filter_upwards [MemLp.coeFn_toLp (memLp_diffQuot (u + v)),
    Lp.coeFn_add ((memLp_diffQuot u).toLp _) ((memLp_diffQuot v).toLp _),
    MemLp.coeFn_toLp (memLp_diffQuot u), MemLp.coeFn_toLp (memLp_diffQuot v),
    diffQuot_congr_ae (s := s) (coeFn_add u v)] with z h1 h2 hu hv hadd
  rw [h1, hadd, h2, Pi.add_apply, hu, hv]; simp only [diffQuot, Pi.add_apply]; ring

private theorem toProdFun_smul (c : ℝ) (u : WspSpace p s Ω) :
    toProdFun (c • u) = c • toProdFun u := by
  apply WithLp.ofLp_injective 1; ext1; · exact toLp_smul c u
  change ((memLp_diffQuot (c • u)).toLp (diffQuot s (c • u)) : Lp ℝ _ _) =
    c • (memLp_diffQuot u).toLp (diffQuot s u)
  apply Lp.ext; filter_upwards [MemLp.coeFn_toLp (memLp_diffQuot (c • u)),
    Lp.coeFn_smul c ((memLp_diffQuot u).toLp _), MemLp.coeFn_toLp (memLp_diffQuot u),
    diffQuot_congr_ae (s := s) (coeFn_smul c u)] with z h1 h2 hu hsmul
  rw [h1, hsmul, h2, Pi.smul_apply, hu]; simp only [diffQuot, Pi.smul_apply, smul_eq_mul]; ring

private theorem toProdFun_neg (u : WspSpace p s Ω) : toProdFun (-u) = -toProdFun u := by
  rw [← show (-1 : ℝ) • u = -u from toLp_injective (by simp), toProdFun_smul, neg_one_smul]

private theorem norm_toProdFun (u : WspSpace p s Ω) : ‖toProdFun u‖ = ‖u‖ := by
  rw [toProdFun, WithLp.prod_norm_eq_of_L1, WithLp.toLp_fst, WithLp.toLp_snd, norm_diffQuot_toLp,
    norm_def]

/-- `WspSpace p s Ω` is a normed abelian group under `‖u‖ = ‖u.toLp‖ + [u]_{W^{s,p}(Ω)}`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (WspSpace p s Ω) where
  add := (· + ·); zero := 0; neg := Neg.neg; sub := (· - ·)
  nsmul n u := (n : ℝ) • u; zsmul n u := (n : ℝ) • u
  add_assoc u v w := toLp_injective (add_assoc u.toLp v.toLp w.toLp)
  zero_add u := toLp_injective (zero_add u.toLp); add_zero u := toLp_injective (add_zero u.toLp)
  neg_add_cancel u := toLp_injective (neg_add_cancel u.toLp)
  add_comm u v := toLp_injective (add_comm u.toLp v.toLp)
  sub_eq_add_neg u v := toLp_injective (sub_eq_add_neg u.toLp v.toLp)
  nsmul_zero u := toLp_injective (by change ((0 : ℕ) : ℝ) • u.toLp = 0; simp)
  nsmul_succ n u := toLp_injective (by
    change (((n + 1 : ℕ) : ℝ) • u.toLp) = ((n : ℝ) • u.toLp) + u.toLp; push_cast; simp [add_smul])
  zsmul_zero' u := toLp_injective (by change ((0 : ℤ) : ℝ) • u.toLp = 0; simp)
  zsmul_succ' n u := toLp_injective (by
    change ((Nat.succ n : ℤ) : ℝ) • u.toLp = (((n : ℕ) : ℤ) : ℝ) • u.toLp + u.toLp
    push_cast; simp [add_smul])
  zsmul_neg' n u := toLp_injective (by
    change ((Int.negSucc n : ℤ) : ℝ) • u.toLp = -((((n.succ : ℕ) : ℤ) : ℝ) • u.toLp)
    push_cast; rw [neg_smul])
  norm := norm; dist u v := ‖-u + v‖; dist_eq _ _ := rfl
  dist_self u := by
    rw [show -u + u = 0 from toLp_injective (neg_add_cancel u.toLp), ← norm_toProdFun,
      toProdFun_zero, norm_zero]
  dist_comm u v := by
    rw [show -u + v = -(-v + u) from toLp_injective (by simp), ← norm_toProdFun, toProdFun_neg,
      norm_neg, norm_toProdFun]
  dist_triangle u v w := by
    rw [show -u + w = (-u + v) + (-v + w) from toLp_injective (by simp), ← norm_toProdFun,
      ← norm_toProdFun, ← norm_toProdFun, toProdFun_add]; exact norm_add_le _ _
  eq_of_dist_eq_zero {u v} h := toLp_injective <| neg_add_eq_zero.mp <| norm_eq_zero.mp <| by
    simpa using ((norm_toLp_le (-u + v)).trans_eq h).antisymm (norm_nonneg (-u + v).toLp)

/-- `WspSpace p s Ω` is a real normed space. -/
instance instNormedSpace : NormedSpace ℝ (WspSpace p s Ω) where
  one_smul u := toLp_injective (one_smul ℝ u.toLp); smul_zero a := toLp_injective (smul_zero a)
  mul_smul a b u := toLp_injective (mul_smul a b u.toLp)
  smul_add a u v := toLp_injective (smul_add a u.toLp v.toLp)
  add_smul a b u := toLp_injective (add_smul a b u.toLp)
  zero_smul u := toLp_injective (zero_smul ℝ u.toLp)
  norm_smul_le c u := by rw [← norm_toProdFun, ← norm_toProdFun, toProdFun_smul, norm_smul]

private def toProdLI : WspSpace p s Ω →ₗᵢ[ℝ] ProdTarget p Ω :=
  { toFun := toProdFun, map_add' := toProdFun_add, map_smul' := toProdFun_smul,
    norm_map' := norm_toProdFun }

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] in
/-- Every sequence converging in `L^q(μ)` (`1 ≤ q`) admits an almost-everywhere convergent
subsequence. -/
theorem exists_subseq_ae_tendsto_of_tendsto_Lp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {q : ℝ≥0∞} [Fact (1 ≤ q)] {f : ℕ → Lp ℝ q μ} {g : Lp ℝ q μ} (hfg : Tendsto f atTop (𝓝 g)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ x ∂μ, Tendsto (fun k ↦ f (φ k) x) atTop (𝓝 (g x)) := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ q)).ne'
  have hsub : Tendsto (fun n ↦ f n - g) atTop (𝓝 0) := by simpa using hfg.sub_const g
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm' (f := fun n ↦ f n - g) (f_lim := 0)] at hsub
  refine (tendstoInMeasure_of_tendsto_eLpNorm (f := fun n x ↦ (f n : α → ℝ) x)
    (g := fun x ↦ (g : α → ℝ) x) hq0 (hsub.congr' <| Eventually.of_forall fun n ↦
      eLpNorm_congr_ae ?_)).exists_seq_tendsto_ae
  filter_upwards [Lp.coeFn_sub (f n) g, Lp.coeFn_zero ℝ q μ] with x hx1 hx0
  rw [Pi.sub_apply, hx1, hx0, Pi.zero_apply, sub_zero]

/-- `WspSpace p s Ω` is a Banach space (`CompleteSpace`). -/
instance instCompleteSpace : CompleteSpace (WspSpace p s Ω) := by
  have hp0 : 0 < p := zero_lt_one.trans_le Fact.out
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨lim, hlim⟩ := cauchySeq_tendsto_of_complete
    (UniformContinuous.comp_cauchySeq toProdLI.isometry.uniformContinuous hu)
  obtain ⟨φ₁, hφ₁, hae₁⟩ := exists_subseq_ae_tendsto_of_tendsto_Lp
    ((((WithLp.prod_continuous_ofLp 1 _ _).fst).tendsto lim).comp hlim)
  obtain ⟨φ₂, hφ₂, hae₂⟩ := exists_subseq_ae_tendsto_of_tendsto_Lp
    (((((WithLp.prod_continuous_ofLp 1 _ _).snd).tendsto lim).comp hlim).comp hφ₁.tendsto_atTop)
  set ψ := φ₁ ∘ φ₂
  have hae_u : ∀ᵐ x ∂volume.restrict Ω,
      Tendsto (fun k ↦ (u (ψ k) : E → ℝ) x) atTop (𝓝 (((WithLp.ofLp lim).1 : E → ℝ) x)) :=
    hae₁.mono fun x hx ↦ hx.comp hφ₂.tendsto_atTop
  have hae_d1 : ∀ᵐ z : E × E ∂kernelMeasure Ω, Tendsto (fun k ↦ diffQuot s (u (ψ k)) z) atTop
      (𝓝 (diffQuot s ((WithLp.ofLp lim).1 : E → ℝ) z)) :=
    withDensity_absolutelyContinuous _ _ (((Measure.quasiMeasurePreserving_fst.ae hae_u).and
      (Measure.quasiMeasurePreserving_snd.ae hae_u)).mono fun z ⟨hz1, hz2⟩ ↦ by
        by_cases hxy : z.1 = z.2; · simp [diffQuot, hxy]
        · exact (hz1.sub hz2).div_const _)
  have hae_eq : ((WithLp.ofLp lim).2 : E × E → ℝ) =ᵐ[kernelMeasure Ω]
      diffQuot s ((WithLp.ofLp lim).1 : E → ℝ) := by
    filter_upwards [hae₂, hae_d1,
      ae_all_iff.mpr fun k ↦ MemLp.coeFn_toLp (memLp_diffQuot (u (ψ k)))] with z hz2 hzd hmk
    exact tendsto_nhds_unique hz2 (hzd.congr fun k ↦ (hmk k).symm)
  have hmem2 := (Lp.memLp (WithLp.ofLp lim).2).ae_eq hae_eq
  have hfin : TauCeti.gagliardoEnergy p s Ω ((WithLp.ofLp lim).1 : E → ℝ) ≠ ⊤ := by
    rw [← lintegral_diffQuot_eq_gagliardoEnergy (Lp.aestronglyMeasurable (WithLp.ofLp lim).1)]
    have hlt : eLpNorm (diffQuot s ((WithLp.ofLp lim).1 : E → ℝ)) (ENNReal.ofReal p)
        (kernelMeasure Ω) < ⊤ := hmem2
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
        ENNReal.ofReal_ne_top hmem2.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp0.le] at hlt
    intro htop; rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp0)] at hlt
    exact lt_irrefl ⊤ hlt
  let u_lim : WspSpace p s Ω := ⟨(WithLp.ofLp lim).1, hfin⟩
  have hlim_eq : toProdLI u_lim = lim := by
    apply WithLp.ofLp_injective 1; ext1; · rfl
    exact Lp.ext ((MemLp.coeFn_toLp (memLp_diffQuot u_lim)).trans hae_eq.symm)
  exact ⟨u_lim, toProdLI.isometry.tendsto_nhds_iff.mpr (hlim_eq ▸ hlim)⟩

/-- Continuous linear inclusion of `WspSpace p s Ω` into
`Lp ℝ (ENNReal.ofReal p) (volume.restrict Ω)`. -/
def toLpCLM : WspSpace p s Ω →L[ℝ] Lp ℝ (ENNReal.ofReal p) (volume.restrict Ω) :=
  LinearMap.mkContinuous { toFun := WspSpace.toLp, map_add' := toLp_add, map_smul' := toLp_smul }
    1 (fun u ↦ by rw [one_mul]; exact norm_toLp_le u)

@[simp] theorem toLpCLM_apply (u : WspSpace p s Ω) : toLpCLM u = u.toLp := rfl
end WspSpace
end WspBanach

/-! ### 2. Bounded Lipschitz Domain Extension `WspSpace p s Ω →L[ℝ] WspSpace p s Set.univ` -/

section LipschitzExtension
local instance instFactOneLeOfRealExtFex {p : ℝ} [Fact (1 ≤ p)] : Fact (1 ≤ ENNReal.ofReal p) :=
  ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal Fact.out⟩

section GeneralExtensionHelpers
private theorem wsp_enorm_add_rpow_le {p : ℝ} (hp : 0 ≤ p) (a b : ℝ) :
    ‖a + b‖ₑ ^ p ≤ (2 : ℝ≥0∞) ^ p * (‖a‖ₑ ^ p + ‖b‖ₑ ^ p) := by
  refine (ENNReal.rpow_le_rpow ((eNorm_add_le a b).trans ((add_le_add (le_max_left _ _)
    (le_max_right _ _)).trans_eq (two_mul _).symm)) hp).trans
    ((ENNReal.mul_rpow_of_nonneg _ _ hp).trans_le ?_)
  rcases le_total ‖a‖ₑ ‖b‖ₑ with h | h <;> [rw [max_eq_right h]; rw [max_eq_left h]] <;>
    exact mul_le_mul_right (by first | exact le_add_self | exact le_self_add) _

private theorem rpow_one_div_add_le {p : ℝ} (hp : 1 ≤ p) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ (1 / p) ≤ (2 : ℝ) ^ (1 / p) * (a ^ (1 / p) + b ^ (1 / p)) := by
  have h1 : a + b ≤ 2 * max a b := by
    rcases le_total a b with h | h <;> [rw [max_eq_right h]; rw [max_eq_left h]] <;> linarith
  refine (Real.rpow_le_rpow (add_nonneg ha hb) h1 (one_div_nonneg.mpr (zero_lt_one.trans_le hp).le)
    ).trans ((Real.mul_rpow zero_le_two (le_max_of_le_left ha)).trans_le
      (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg zero_le_two _)))
  rcases le_total a b with h | h <;> [rw [max_eq_right h]; rw [max_eq_left h]]
  · exact le_add_of_nonneg_left (Real.rpow_nonneg ha _)
  · exact le_add_of_nonneg_right (Real.rpow_nonneg hb _)

private theorem exists_wspCLM_of_energy_le {Z E₁ E₂ : Type*} [SeminormedAddCommGroup Z]
    [NormedSpace ℝ Z] [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [MeasurableSpace E₁] [BorelSpace E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    [FiniteDimensional ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂] {p s : ℝ} [Fact (1 ≤ p)]
    {Ω₁ : Set E₁} {Ω₂ : Set E₂} (S₀ : Z →L[ℝ] WspSpace p s Ω₁) (f : Z → E₂ → ℝ)
    (hadd : ∀ u v, f (u + v) =ᵐ[volume.restrict Ω₂] f u + f v)
    (hsmul : ∀ (c : ℝ) u, f (c • u) =ᵐ[volume.restrict Ω₂] c • f u)
    {M A B : ℝ≥0∞} (hM : M ≠ ⊤) (hA : A ≠ ⊤) (hB : B ≠ ⊤)
    (hlp : ∀ u, eLpNorm (f u) (ENNReal.ofReal p) (volume.restrict Ω₂) ≤ M * ‖(S₀ u).toLp‖ₑ)
    (hen : ∀ u, TauCeti.gagliardoEnergy p s Ω₂ (f u) ≤
      A * TauCeti.gagliardoEnergy p s Ω₁ (S₀ u) + B * ‖(S₀ u).toLp‖ₑ ^ p) :
    ∃ T : Z →L[ℝ] WspSpace p s Ω₂, ∀ u, (T u : E₂ → ℝ) =ᵐ[volume.restrict Ω₂] f u := by
  have hp1 : 1 ≤ p := Fact.out; have hp0 : 0 < p := zero_lt_one.trans_le hp1
  have hmem (u : Z) : TauCeti.MemWsp p s Ω₂ (f u) := (TauCeti.memWsp_iff p s Ω₂ _).mpr
    ⟨memLp_iff.mpr ((hlp u).trans_lt (ENNReal.mul_lt_top hM.lt_top eNorm_lt_top)),
      ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top hA
        (S₀ u).gagliardoEnergy_ne_top, ENNReal.mul_ne_top hB
          (ENNReal.rpow_ne_top_of_nonneg hp0.le eNorm_lt_top.ne)⟩) (hen u)⟩
  let toWsp (u : Z) : WspSpace p s Ω₂ := MemWsp.toWspSpace (hmem u)
  let L_map : Z →ₗ[ℝ] WspSpace p s Ω₂ :=
    { toFun := toWsp
      map_add' := fun u v ↦ WspSpace.ext <| by
        filter_upwards [WspSpace.coeFn_toWspSpace (hmem (u + v)), WspSpace.coeFn_add (toWsp u)
          (toWsp v), WspSpace.coeFn_toWspSpace (hmem u), WspSpace.coeFn_toWspSpace (hmem v),
          hadd u v] with x h1 h2 hu hv ha
        dsimp only [toWsp] at h2 ⊢; rw [h1, ha, h2, Pi.add_apply, Pi.add_apply, hu, hv]
      map_smul' := fun c u ↦ WspSpace.ext <| by
        filter_upwards [WspSpace.coeFn_toWspSpace (hmem (c • u)), WspSpace.coeFn_smul c (toWsp u),
          WspSpace.coeFn_toWspSpace (hmem u), hsmul c u] with x h1 h2 hu hs
        dsimp only [RingHom.id_apply, toWsp] at h2 ⊢
        rw [h1, hs, h2, Pi.smul_apply, Pi.smul_apply, hu] }
  set C₀ : ℝ := M.toReal + (2 : ℝ) ^ (1 / p) * (A.toReal ^ (1 / p) + B.toReal ^ (1 / p))
  refine ⟨L_map.mkContinuous (C₀ * ‖S₀‖) fun u ↦ ?_, fun u ↦ WspSpace.coeFn_toWspSpace (hmem u)⟩
  rw [WspSpace.norm_def]
  have hlp_n : ‖(L_map u).toLp‖ ≤ M.toReal * ‖(S₀ u).toLp‖ := by
    rw [show (L_map u).toLp = (hmem u).memLp.toLp _ from rfl, Lp.norm_toLp]
    simpa [ENNReal.toReal_mul, toReal_eNorm] using
      ENNReal.toReal_mono (ENNReal.mul_ne_top hM eNorm_lt_top.ne) (hlp u)
  have hsemi_n : TauCeti.gagliardoSeminorm p s Ω₂ (L_map u) ≤
      (2 : ℝ) ^ (1 / p) * (A.toReal ^ (1 / p) * TauCeti.gagliardoSeminorm p s Ω₁ (S₀ u) +
        B.toReal ^ (1 / p) * ‖(S₀ u).toLp‖) := by
    rw [show (L_map u : E₂ → ℝ) = (MemWsp.toWspSpace (hmem u) : E₂ → ℝ) from rfl,
      TauCeti.gagliardoSeminorm_congr_ae (WspSpace.coeFn_toWspSpace (hmem u)),
      TauCeti.gagliardoSeminorm_def]
    have hfA := ENNReal.mul_ne_top hA (S₀ u).gagliardoEnergy_ne_top
    have hfB := ENNReal.mul_ne_top hB
      (ENNReal.rpow_ne_top_of_nonneg hp0.le (eNorm_lt_top (x := (S₀ u).toLp)).ne)
    have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfA, hfB⟩) (hen u)
    rw [ENNReal.toReal_add hfA hfB] at htr
    refine (Real.rpow_le_rpow ENNReal.toReal_nonneg htr (one_div_pos.mpr hp0).le).trans
      ((rpow_one_div_add_le hp1 ENNReal.toReal_nonneg ENNReal.toReal_nonneg).trans
        (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (Real.rpow_nonneg zero_le_two _)))
    · rw [ENNReal.toReal_mul, Real.mul_rpow ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
        TauCeti.gagliardoSeminorm_def]
    · rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, toReal_eNorm, Real.mul_rpow
        ENNReal.toReal_nonneg (Real.rpow_nonneg (norm_nonneg _) _), ← Real.rpow_mul (norm_nonneg _),
        mul_one_div_cancel hp0.ne', Real.rpow_one]
  refine (add_le_add hlp_n hsemi_n).trans ((?_ : _ ≤ C₀ * ‖S₀ u‖).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (S₀.le_opNorm u) (by positivity)))
  dsimp only [C₀]; rw [add_mul, mul_assoc, add_mul]; gcongr
  exacts [WspSpace.norm_toLp_le (S₀ u), WspSpace.gagliardoSeminorm_le_norm (S₀ u),
    WspSpace.norm_toLp_le (S₀ u)]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem lintegral_enorm_rpow_eq_enorm_rpow_ofReal {p : ℝ} [Fact (1 ≤ p)] (Ω : Set E)
    (f : Lp ℝ (ENNReal.ofReal p) (volume.restrict Ω)) :
    ∫⁻ x in Ω, ‖f x‖ₑ ^ p ∂volume = ‖f‖ₑ ^ p := by
  have hp : 0 < p := zero_lt_one.trans_le Fact.out
  rw [Lp.eNorm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
      ENNReal.ofReal_ne_top (Lp.aestronglyMeasurable f), ENNReal.toReal_ofReal hp.le,
    ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]

/-- Precomposition with an affine isometry equivalence preserves the fractional Gagliardo energy
between a measurable set `T` and its preimage `g ⁻¹' T`. -/
theorem gagliardoEnergy_comp_affineIsometryEquiv {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (g : E ≃ᵃⁱ[ℝ] F) {p s : ℝ} (T : Set F) {v : F → ℝ} (hv : AEMeasurable v (volume.restrict T)) :
    TauCeti.gagliardoEnergy p s (g ⁻¹' T) (v ∘ g) = TauCeti.gagliardoEnergy p s T v := by
  have hgmp : MeasurePreserving g (volume.restrict (g ⁻¹' T)) (volume.restrict T) :=
    g.measurePreserving.restrict_preimage_emb g.toHomeomorph.measurableEmbedding T
  rw [TauCeti.gagliardoEnergy_congr_ae (hgmp.quasiMeasurePreserving.ae_eq_comp hv.ae_eq_mk),
    TauCeti.gagliardoEnergy_congr_ae hv.ae_eq_mk, TauCeti.gagliardoEnergy_def,
    TauCeti.gagliardoEnergy_def, g.linearIsometryEquiv.toLinearEquiv.finrank_eq]
  have hF_m : Measurable (fun z : F × F ↦
      ‖hv.mk v z.1 - hv.mk v z.2‖ₑ ^ p / ‖z.1 - z.2‖ₑ ^ ((Module.finrank ℝ F : ℝ) + p * s)) :=
    ((((hv.measurable_mk.comp measurable_fst).sub
      (hv.measurable_mk.comp measurable_snd)).eNorm).pow_const p).div
      (((measurable_fst.sub measurable_snd).eNorm).pow_const _)
  have hinner (x : E) : (∫⁻ y in g ⁻¹' T, ‖hv.mk v (g x) - hv.mk v (g y)‖ₑ ^ p /
        ‖x - y‖ₑ ^ ((Module.finrank ℝ F : ℝ) + p * s) ∂volume) =
      ∫⁻ z in T, ‖hv.mk v (g x) - hv.mk v z‖ₑ ^ p /
        ‖g x - z‖ₑ ^ ((Module.finrank ℝ F : ℝ) + p * s) ∂volume := by
    simp_rw [show ∀ y : E, ‖x - y‖ₑ = ‖g x - g y‖ₑ from fun y ↦ by
      rw [← eDist_eq_eNorm_sub, ← eDist_eq_eNorm_sub, g.isometry x y]]
    exact hgmp.lintegral_comp (hF_m.comp (measurable_const.prodMk measurable_id))
  dsimp only [Function.comp_apply]; rw [lintegral_congr hinner]
  exact hgmp.lintegral_comp (hF_m.lintegral_prod_right' (ν := volume.restrict T))

private theorem exists_wspPullbackCLM {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] (e : E ≃ᵃⁱ[ℝ] F)
    {p s : ℝ} [Fact (1 ≤ p)] {S₁ : Set E} {S₂ : Set F} (hsub : S₁ ⊆ e ⁻¹' S₂) :
    ∃ T : WspSpace p s S₂ →L[ℝ] WspSpace p s S₁,
      ∀ u : WspSpace p s S₂, (T u : E → ℝ) =ᵐ[volume.restrict S₁] u ∘ e := by
  have hmp : MeasurePreserving e (volume.restrict (e ⁻¹' S₂)) (volume.restrict S₂) :=
    e.measurePreserving.restrict_preimage_emb e.toHomeomorph.measurableEmbedding S₂
  exact exists_wspCLM_of_energy_le (ContinuousLinearMap.id ℝ _) (fun u ↦ u ∘ e)
    (fun u v ↦ ae_restrict_of_ae_restrict_of_subset hsub
      (hmp.quasiMeasurePreserving.ae_eq_comp (WspSpace.coeFn_add u v)))
    (fun c u ↦ ae_restrict_of_ae_restrict_of_subset hsub
      (hmp.quasiMeasurePreserving.ae_eq_comp (WspSpace.coeFn_smul c u)))
    ENNReal.one_ne_top ENNReal.one_ne_top ENNReal.zero_ne_top
    (fun u ↦ by
      rw [ContinuousLinearMap.id_apply, one_mul, Lp.eNorm_def,
        ← eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable u.toLp) hmp]
      exact eLpNorm_mono_measure _ (Measure.restrict_mono hsub le_rfl))
    (fun u ↦ by
      rw [ContinuousLinearMap.id_apply, one_mul, zero_mul, add_zero,
        ← gagliardoEnergy_comp_affineIsometryEquiv e S₂
          (Lp.aestronglyMeasurable u.toLp).aemeasurable]
      exact TauCeti.gagliardoEnergy_mono hsub _)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Every smooth real-valued function with compact support on a real inner product space is
globally Lipschitz. -/
theorem lipschitzWith_of_contDiff_hasCompactSupport {ψ : E → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hcpt : HasCompactSupport ψ) : ∃ K : ℝ≥0, LipschitzWith K ψ := by
  obtain ⟨K₀, hK₀⟩ := (hcpt.fderiv ℝ).exists_bound_of_continuous (hψ.continuous_fderiv (by simp))
  refine ⟨⟨max K₀ 0, le_max_right _ _⟩, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [Real.dist_eq, dist_eq_norm, ← Real.norm_eq_abs]
  exact convex_univ.norm_image_sub_le_of_norm_fderivWithin_le
    (fun z _ ↦ ((hψ.differentiable (by simp)) z).differentiableWithinAt)
    (fun z _ ↦ by rw [fderivWithin_univ]; exact (hK₀ z).trans (le_max_left _ _))
    (mem_univ y) (mem_univ x)

/-- Pointwise multiplication by a compactly supported Lipschitz function defines a continuous
linear endomorphism of `WspSpace p s Ω` (`1 ≤ p < ∞`, `s < 1`) on any bounded measurable `Ω`. -/
theorem exists_wspCutoffMulCLM {p s : ℝ} [Fact (1 ≤ p)] (hs1 : s < 1)
    {Ω : Set E} (hΩm : MeasurableSet Ω) (hb : Bornology.IsBounded Ω) {ψ : E → ℝ} {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) (hcpt : HasCompactSupport ψ) :
    ∃ T : WspSpace p s Ω →L[ℝ] WspSpace p s Ω,
      ∀ u : WspSpace p s Ω, (T u : E → ℝ) =ᵐ[volume.restrict Ω] fun x ↦ ψ x * u x := by
  have hp0 : 0 < p := zero_lt_one.trans_le Fact.out
  obtain ⟨M₀, hM₀⟩ := hcpt.exists_bound_of_continuous hψ.continuous
  set M : ℝ := max M₀ 0; have hM_nn : 0 ≤ M := le_max_right _ _
  have hψ_bdd (x : E) : |ψ x| ≤ M := (Real.norm_eq_abs _ ▸ hM₀ x).trans (le_max_left _ _)
  have hψ_lip (x y : E) : |ψ x - ψ y| ≤ K * ‖x - y‖ := by
    simpa [Real.dist_eq, dist_eq_norm] using hψ.dist_le_mul x y
  obtain ⟨R₀, hR₀⟩ := hb.subset_closedBall (0 : E); set R : ℝ := max R₀ 0
  have hΩ_sub (y : E) (hy : y ∈ Ω) : Ω ⊆ closedBall y (2 * R) := fun x hx ↦
    mem_closedBall.mpr <| (dist_eq_norm x y ▸ norm_sub_le x y).trans <| by
      linarith [(mem_closedBall_zero_iff.mp (hR₀ hx)).trans (le_max_left R₀ 0),
        (mem_closedBall_zero_iff.mp (hR₀ hy)).trans (le_max_left R₀ 0)]
  let N : ℝ := (Module.finrank ℝ E : ℝ); have hexp : -N < p - (N + p * s) := by
    nlinarith [(Fact.out : 1 ≤ p)]
  set C_ball : ℝ := N * (volume : Measure E).real (ball (0 : E) 1) *
    ((2 * R) ^ (N + (p - (N + p * s))) / (N + (p - (N + p * s))))
  have hball_int (y : E) (hy : y ∈ Ω) :
      ∫⁻ x in Ω, ‖x - y‖ₑ ^ p / ‖x - y‖ₑ ^ (N + p * s) ∂volume ≤ ENNReal.ofReal C_ball :=
    (lintegral_mono (g := fun x ↦ ‖y - x‖ₑ ^ (p - (N + p * s))) fun x ↦ by
      dsimp only; by_cases hxy : x = y
      · subst hxy; simp [ENNReal.zero_rpow_of_pos hp0]
      · rw [eNorm_sub_rev y x, div_eq_mul_inv, ← ENNReal.rpow_neg, ← ENNReal.rpow_add _ _
          (by simp [sub_eq_zero, hxy]) eNorm_lt_top.ne, ← sub_eq_add_neg]).trans
      ((lintegral_mono_set (hΩ_sub y hy)).trans_eq (setLIntegral_closedBall_enorm_sub_rpow
        (mu := volume) hexp (mul_nonneg zero_le_two (le_max_right R₀ 0)) y))
  set cA : ℝ≥0∞ := (2 : ℝ≥0∞) ^ p * ENNReal.ofReal M ^ p
  set cK : ℝ≥0∞ := (2 : ℝ≥0∞) ^ p * ENNReal.ofReal (K : ℝ) ^ p
  have h2p : (2 : ℝ≥0∞) ^ p ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofNat_ne_top
  have hcA : cA ≠ ⊤ := ENNReal.mul_ne_top h2p
    (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top)
  have hcK : cK ≠ ⊤ := ENNReal.mul_ne_top h2p
    (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top)
  exact exists_wspCLM_of_energy_le (Ω₂ := Ω) (M := ENNReal.ofReal M) (A := cA)
    (B := cK * ENNReal.ofReal C_ball) (ContinuousLinearMap.id ℝ (WspSpace p s Ω))
    (fun u x ↦ ψ x * u x)
    (fun u v ↦ (WspSpace.coeFn_add u v).mono fun x hx ↦ by
      simp only [Pi.add_apply] at hx ⊢; rw [hx]; ring)
    (fun c u ↦ (WspSpace.coeFn_smul c u).mono fun x hx ↦ by
      simp only [Pi.smul_apply, smul_eq_mul] at hx ⊢; rw [hx]; ring)
    ENNReal.ofReal_ne_top hcA (ENNReal.mul_ne_top hcK ENNReal.ofReal_ne_top)
    (fun u ↦ by
      rw [ContinuousLinearMap.id_apply, Lp.eNorm_def]
      refine (eLpNorm_mono (g := M • (u : E → ℝ))
        (hψ.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable u.toLp)) fun x ↦ by
          dsimp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hM_nn]
          exact mul_le_mul_of_nonneg_right (hψ_bdd x) (abs_nonneg _)).trans_eq ?_
      simpa [Real.eNorm_eq_ofReal hM_nn] using
        eLpNorm_const_smul M (u : E → ℝ) (p := ENNReal.ofReal p) (μ := volume.restrict Ω))
    (fun u ↦ by
      rw [ContinuousLinearMap.id_apply]
      obtain ⟨v, hvm, hueq⟩ : ∃ v : E → ℝ, Measurable v ∧ (u : E → ℝ) =ᵐ[volume.restrict Ω] v :=
        ⟨_, (Lp.aestronglyMeasurable u.toLp).stronglyMeasurable_mk.measurable,
          (Lp.aestronglyMeasurable u.toLp).ae_eq_mk⟩
      rw [TauCeti.gagliardoEnergy_congr_ae (hueq.mono fun x hx ↦ congrArg (ψ x * ·) hx),
        TauCeti.gagliardoEnergy_congr_ae hueq, TauCeti.gagliardoEnergy_def,
        TauCeti.gagliardoEnergy_def]
      have hF1 : Measurable fun z : E × E ↦ cA * (‖v z.1 - v z.2‖ₑ ^ p / ‖z.1 - z.2‖ₑ ^ (N + p * s)
        ) := measurable_const.mul (((((hvm.comp measurable_fst).sub
          (hvm.comp measurable_snd)).eNorm).pow_const p).div
          (((measurable_fst.sub measurable_snd).eNorm).pow_const _))
      have hF2 : Measurable fun z : E × E ↦
          cK * (‖v z.2‖ₑ ^ p * (‖z.1 - z.2‖ₑ ^ p / ‖z.1 - z.2‖ₑ ^ (N + p * s))) :=
        measurable_const.mul ((((hvm.comp measurable_snd).eNorm).pow_const p).mul
          ((((measurable_fst.sub measurable_snd).eNorm).pow_const p).div
            (((measurable_fst.sub measurable_snd).eNorm).pow_const _)))
      have hpt (x y : E) : ‖ψ x * v x - ψ y * v y‖ₑ ^ p / ‖x - y‖ₑ ^ (N + p * s) ≤
          cA * (‖v x - v y‖ₑ ^ p / ‖x - y‖ₑ ^ (N + p * s)) +
            cK * (‖v y‖ₑ ^ p * (‖x - y‖ₑ ^ p / ‖x - y‖ₑ ^ (N + p * s))) := by
        have h1 : ‖ψ x * (v x - v y)‖ₑ ≤ ENNReal.ofReal M * ‖v x - v y‖ₑ := by
          rw [eNorm_mul, Real.eNorm_eq_ofReal_abs]; gcongr; exact hψ_bdd x
        have h2 : ‖(ψ x - ψ y) * v y‖ₑ ≤ ENNReal.ofReal (K : ℝ) * ‖v y‖ₑ * ‖x - y‖ₑ := by
          rw [eNorm_mul, mul_right_comm]; gcongr
          rw [Real.eNorm_eq_ofReal_abs, ← ofReal_norm, ← ENNReal.ofReal_mul K.coe_nonneg]
          exact ENNReal.ofReal_le_ofReal (hψ_lip x y)
        have hpow : ‖ψ x * v x - ψ y * v y‖ₑ ^ p ≤ (2 : ℝ≥0∞) ^ p *
            (ENNReal.ofReal M ^ p * ‖v x - v y‖ₑ ^ p +
              ENNReal.ofReal (K : ℝ) ^ p * ‖v y‖ₑ ^ p * ‖x - y‖ₑ ^ p) := by
          rw [show ψ x * v x - ψ y * v y = ψ x * (v x - v y) + (ψ x - ψ y) * v y by ring]
          refine (wsp_enorm_add_rpow_le hp0.le _ _).trans ?_; gcongr
          · exact (ENNReal.rpow_le_rpow h1 hp0.le).trans_eq (ENNReal.mul_rpow_of_nonneg _ _ hp0.le)
          · exact (ENNReal.rpow_le_rpow h2 hp0.le).trans_eq (by
              rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ENNReal.mul_rpow_of_nonneg _ _ hp0.le])
        refine (ENNReal.div_le_div_right hpow _).trans_eq ?_; rw [mul_add, ENNReal.add_div]; congr 1
        · dsimp only [cA]; rw [← mul_assoc, mul_div_assoc]
        · dsimp only [cK]; rw [← mul_assoc, ← mul_assoc, mul_assoc (_ * _), mul_div_assoc,
            mul_div_assoc]
      refine ((lintegral_mono (μ := volume.restrict Ω) fun x ↦
          (lintegral_mono (μ := volume.restrict Ω) (hpt x)).trans_eq
            (lintegral_add_left (hF1.comp measurable_prodMk_left) _)).trans_eq
        (lintegral_add_left (hF1.lintegral_prod_right' (ν := volume.restrict Ω)) _)).trans
        (add_le_add (by simp_rw [lintegral_const_mul' _ _ hcA]; exact le_rfl) ?_)
      rw [lintegral_lintegral_swap hF2.aemeasurable]
      simp_rw [lintegral_const_mul' _ _ hcK, lintegral_const_mul' _ _
        (ENNReal.rpow_ne_top_of_nonneg hp0.le (eNorm_lt_top (x := v _)).ne)]
      have hv_lp : ∫⁻ y in Ω, ‖v y‖ₑ ^ p ∂volume = ‖u.toLp‖ₑ ^ p := by
        rw [← lintegral_enorm_rpow_eq_enorm_rpow_ofReal Ω u.toLp]
        exact lintegral_congr_ae (hueq.symm.mono fun y hy ↦ by dsimp only; rw [hy])
      exact (mul_le_mul_right ((lintegral_mono_ae ((ae_restrict_mem hΩm).mono fun y hy ↦
        mul_le_mul_right (hball_int y hy) _)).trans_eq
        (by rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, hv_lp, mul_comm])) cK).trans_eq
        (mul_assoc _ _ _).symm)

/-- Extending a continuous linear operator `T₀ : WspSpace p s Ω →L[ℝ] WspSpace p s A` by zero to a
larger measurable set `W ⊇ A` defines a continuous linear operator into `WspSpace p s W` (`0 < s`)
whenever `T₀ u` vanishes almost everywhere outside a measurable set `K` strictly separated from
`W \ A` by distance `δ > 0`. -/
theorem exists_wspZeroExtendCLM [Nontrivial E] {p s : ℝ} [Fact (1 ≤ p)] (hs0 : 0 < s)
    {Ω A W K : Set E} (hAm : MeasurableSet A) (hWm : MeasurableSet W) (hKm : MeasurableSet K)
    (hAW : A ⊆ W) {δ : ℝ} (hδ : 0 < δ) (hsep : ∀ x ∈ K, ∀ y ∈ W \ A, δ ≤ ‖x - y‖)
    (T₀ : WspSpace p s Ω →L[ℝ] WspSpace p s A)
    (hsupp : ∀ u : WspSpace p s Ω, ∀ᵐ x ∂volume.restrict A, x ∉ K → (T₀ u : E → ℝ) x = 0) :
    ∃ T : WspSpace p s Ω →L[ℝ] WspSpace p s W,
      (∀ u : WspSpace p s Ω, (T u : E → ℝ) =ᵐ[volume.restrict W] A.indicator (T₀ u : E → ℝ)) ∧
      (∀ u : WspSpace p s Ω, ∀ᵐ x ∂volume.restrict W, x ∉ A ∩ K → (T u : E → ℝ) x = 0) := by
  classical
  have hp0 : 0 < p := zero_lt_one.trans_le Fact.out; let N : ℝ := (Module.finrank ℝ E : ℝ)
  have hint_tail : IntegrableOn (fun h : E ↦ ‖h‖ ^ (-(N + p * s)))
      (closedBall (0 : E) (δ / 2))ᶜ (volume : Measure E) :=
    (integrableOn_norm_rpow_compl_closedBall_iff (E := E) (mu := volume) (half_pos hδ)).mpr
      (by nlinarith [mul_pos hp0 hs0])
  set I_tail : ℝ≥0∞ := ∫⁻ h in (closedBall (0 : E) (δ / 2))ᶜ, ‖h‖ₑ ^ (-(N + p * s)) ∂volume
  have hI_tail_lt : I_tail < ⊤ := (lintegral_congr_ae
    ((ae_restrict_mem isClosed_closedBall.measurableSet.compl).mono fun h hh ↦ by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos ((half_pos hδ).trans
        (by simpa [mem_closedBall_zero_iff] using hh))])).trans_lt
    ((ofReal_integral_eq_lintegral_ofReal hint_tail
      (ae_of_all _ fun h ↦ Real.rpow_nonneg (norm_nonneg h) _)) ▸ ENNReal.ofReal_lt_top)
  have htail_shift (x : E) :
      ∫⁻ y in (closedBall x (δ / 2))ᶜ, ‖x - y‖ₑ ^ (-(N + p * s)) ∂volume = I_tail := by
    let f_sh : E → E := (fun z ↦ x + z) ∘ Neg.neg
    have hpre : f_sh ⁻¹' (closedBall x (δ / 2))ᶜ = (closedBall (0 : E) (δ / 2))ᶜ := by
      ext h; simp [f_sh, mem_closedBall, dist_eq_norm, sub_eq_add_neg]
    have hmp : MeasurePreserving f_sh (volume.restrict (closedBall (0 : E) (δ / 2))ᶜ)
        (volume.restrict (closedBall x (δ / 2))ᶜ) := by
      simpa [f_sh, hpre] using ((measurePreserving_add_left volume x).comp
        (Measure.measurePreserving_neg volume)).restrict_preimage_emb
        ((Homeomorph.neg E).trans (Homeomorph.addLeft x)).measurableEmbedding
        (closedBall x (δ / 2))ᶜ
    exact ((hmp.lintegral_comp (f := fun y ↦ ‖x - y‖ₑ ^ (-(N + p * s)))
      (((measurable_const.sub measurable_id).eNorm).pow_const _)).symm).trans
      (lintegral_congr fun h ↦ by dsimp only [f_sh, Function.comp_apply]; simp)
  let extRaw (u : WspSpace p s Ω) : E → ℝ := (A ∩ K).indicator (T₀ u : E → ℝ)
  have hae_A (u : WspSpace p s Ω) : extRaw u =ᵐ[volume.restrict A] (T₀ u : E → ℝ) := by
    filter_upwards [ae_restrict_mem hAm, hsupp u] with x hxA hxu
    by_cases hxK : x ∈ K <;> simp [extRaw, hxA, hxK, hxu]
  have hae_W (u : WspSpace p s Ω) : extRaw u =ᵐ[volume.restrict W] A.indicator (T₀ u : E → ℝ) := by
    have hK_eq : K.indicator (T₀ u : E → ℝ) =ᵐ[volume.restrict A] (T₀ u : E → ℝ) := by
      filter_upwards [hsupp u] with x hxu; by_cases hxK : x ∈ K <;> simp [hxK, hxu]
    filter_upwards [ae_restrict_of_ae ((ae_eq_restrict_iff_indicator_ae_eq hAm).mp hK_eq)] with x hx
    by_cases hxA : x ∈ A <;> by_cases hxK : x ∈ K
    · simp [extRaw, hxA, hxK]
    · simpa only [extRaw, indicator_of_mem, indicator_of_notMem, mem_inter_iff, hxA, hxK,
        and_false, not_false_eq_true] using hx
    all_goals simp [extRaw, hxA, hxK]
  obtain ⟨T, hT⟩ := exists_wspCLM_of_energy_le (Ω₂ := W) (M := 1) (A := 1) (B := 2 * I_tail)
    T₀ extRaw
    (fun u v ↦ by
      have ha : (T₀ (u + v) : E → ℝ) =ᵐ[volume.restrict A] (T₀ u : E → ℝ) + (T₀ v : E → ℝ) := by
        rw [map_add]; exact WspSpace.coeFn_add (T₀ u) (T₀ v)
      filter_upwards [ae_restrict_of_ae ((ae_eq_restrict_iff_indicator_ae_eq hAm).mp ha)] with x hx
      by_cases hxA : x ∈ A <;> by_cases hxK : x ∈ K
      · simpa only [extRaw, indicator_of_mem, mem_inter_iff, hxA, hxK, and_self, Pi.add_apply]
          using hx
      all_goals simp [extRaw, hxA, hxK])
    (fun c u ↦ by
      have hs : (T₀ (c • u) : E → ℝ) =ᵐ[volume.restrict A] c • (T₀ u : E → ℝ) := by
        rw [map_smul]; exact WspSpace.coeFn_smul c (T₀ u)
      filter_upwards [ae_restrict_of_ae ((ae_eq_restrict_iff_indicator_ae_eq hAm).mp hs)] with x hx
      by_cases hxA : x ∈ A <;> by_cases hxK : x ∈ K
      · simpa only [extRaw, indicator_of_mem, mem_inter_iff, hxA, hxK, and_self, Pi.smul_apply]
          using hx
      all_goals simp [extRaw, hxA, hxK])
    ENNReal.one_ne_top ENNReal.one_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hI_tail_lt.ne)
    (fun u ↦ by
      rw [one_mul, Lp.eNorm_def, eLpNorm_congr_ae (hae_W u),
        eLpNorm_indicator_eq_eLpNorm_restrict hAm.nullMeasurableSet, Measure.restrict_restrict hAm,
        inter_eq_self_of_subset_left hAW])
    (fun u ↦ by
      rw [one_mul]
      obtain ⟨w₀, hw₀m, hmk_eq⟩ : ∃ w₀ : E → ℝ, Measurable w₀ ∧
          (T₀ u : E → ℝ) =ᵐ[volume.restrict A] w₀ :=
        ⟨_, (Lp.aestronglyMeasurable (T₀ u).toLp).stronglyMeasurable_mk.measurable,
          (Lp.aestronglyMeasurable (T₀ u).toLp).ae_eq_mk⟩
      let g : E → ℝ := (A ∩ K).indicator w₀
      have hgm : Measurable g := hw₀m.indicator (hAm.inter hKm)
      have hg_W : extRaw u =ᵐ[volume.restrict W] g := ae_restrict_of_ae <|
        (ae_eq_restrict_iff_indicator_ae_eq (hAm.inter hKm)).mp
          (ae_restrict_of_ae_restrict_of_subset inter_subset_left hmk_eq)
      have hg_A : g =ᵐ[volume.restrict A] (T₀ u : E → ℝ) :=
        EventuallyEq.trans (ae_restrict_of_ae_restrict_of_subset hAW hg_W.symm) (hae_A u)
      rw [TauCeti.gagliardoEnergy_congr_ae hg_W, ← TauCeti.gagliardoEnergy_congr_ae hg_A]
      have hF_m : Measurable fun z : E × E ↦ ‖g z.1 - g z.2‖ₑ ^ p / ‖z.1 - z.2‖ₑ ^ (N + p * s) :=
        ((((hgm.comp measurable_fst).sub (hgm.comp measurable_snd)).eNorm).pow_const p).div
          (((measurable_fst.sub measurable_snd).eNorm).pow_const _)
      have hg_lp : ∫⁻ x in A, ‖g x‖ₑ ^ p ∂volume = ‖(T₀ u).toLp‖ₑ ^ p := by
        rw [← lintegral_enorm_rpow_eq_enorm_rpow_ofReal A (T₀ u).toLp]
        exact lintegral_congr_ae (hg_A.mono fun x hx ↦ by dsimp only; rw [hx])
      have hcross : ∫⁻ x in A, ∫⁻ y in W \ A,
          ‖g x - g y‖ₑ ^ p / ‖x - y‖ₑ ^ (N + p * s) ∂volume ∂volume ≤
            I_tail * ‖(T₀ u).toLp‖ₑ ^ p := by
        refine (lintegral_mono (g := fun x ↦ ‖g x‖ₑ ^ p * I_tail) fun x ↦ ?_).trans_eq
          (by rw [lintegral_mul_const' _ _ hI_tail_lt.ne, hg_lp, mul_comm])
        by_cases hgx : x ∈ A ∩ K
        · have hsub_c : W \ A ⊆ (closedBall x (δ / 2))ᶜ := fun y hy hball ↦ by
            have h1 := hsep x hgx.2 y hy; have h2 := mem_closedBall.mp hball
            rw [dist_eq_norm, norm_sub_rev] at h2; linarith
          rw [setLIntegral_congr_fun (hWm.diff hAm) (g := fun y ↦ ‖g x‖ₑ ^ p *
                ‖x - y‖ₑ ^ (-(N + p * s))) fun y hy ↦ by
              rw [show g y = 0 from indicator_of_notMem (fun h : y ∈ A ∩ K ↦ hy.2 h.1) _,
                sub_zero, div_eq_mul_inv, ← ENNReal.rpow_neg],
            lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le eNorm_lt_top.ne)]
          dsimp only; gcongr; exact (lintegral_mono_set hsub_c).trans_eq (htail_shift x)
        · rw [setLIntegral_congr_fun (g := fun _ ↦ 0) (hWm.diff hAm) fun y hy ↦ by
              rw [show g x = 0 from indicator_of_notMem hgx _,
                show g y = 0 from indicator_of_notMem (fun h : y ∈ A ∩ K ↦ hy.2 h.1) _,
                sub_self, eNorm_zero, ENNReal.zero_rpow_of_pos hp0, ENNReal.zero_div],
            lintegral_zero]; exact zero_le
      have hzero_out : ∫⁻ x in W \ A, ∫⁻ y in W \ A,
          ‖g x - g y‖ₑ ^ p / ‖x - y‖ₑ ^ (N + p * s) ∂volume ∂volume = 0 :=
        (setLIntegral_congr_fun (g := fun _ ↦ 0) (hWm.diff hAm) fun x hx ↦
          (setLIntegral_congr_fun (g := fun _ ↦ 0) (hWm.diff hAm) fun y hy ↦ by
            rw [show g x = 0 from indicator_of_notMem (fun h : x ∈ A ∩ K ↦ hx.2 h.1) _,
              show g y = 0 from indicator_of_notMem (fun h : y ∈ A ∩ K ↦ hy.2 h.1) _,
              sub_self, eNorm_zero, ENNReal.zero_rpow_of_pos hp0, ENNReal.zero_div]).trans
          lintegral_zero).trans lintegral_zero
      have hcross_symm : ∫⁻ x in W \ A, ∫⁻ y in A,
          ‖g x - g y‖ₑ ^ p / ‖x - y‖ₑ ^ (N + p * s) ∂volume ∂volume =
          ∫⁻ y in A, ∫⁻ x in W \ A, ‖g y - g x‖ₑ ^ p / ‖y - x‖ₑ ^ (N + p * s) ∂volume ∂volume := by
        rw [lintegral_lintegral_swap hF_m.aemeasurable]
        exact lintegral_congr fun y ↦ lintegral_congr fun x ↦ by
          rw [eNorm_sub_rev (g y) (g x), eNorm_sub_rev y x]
      have hsplit_W (fn : E → ℝ≥0∞) :
          ∫⁻ y in W, fn y ∂volume = (∫⁻ y in A, fn y ∂volume) + ∫⁻ y in W \ A, fn y ∂volume := by
        rw [← lintegral_inter_add_sdiff fn W hAm, inter_eq_self_of_subset_right hAW]
      rw [TauCeti.gagliardoEnergy_def, TauCeti.gagliardoEnergy_def, lintegral_congr fun x ↦
        hsplit_W _, lintegral_add_left (hF_m.lintegral_prod_right' (ν := volume.restrict A)),
        hsplit_W, hsplit_W, hzero_out, add_zero, hcross_symm]
      exact (add_le_add (add_le_add le_rfl hcross) hcross).trans_eq
        (by rw [add_assoc, ← two_mul, mul_assoc]))
  exact ⟨T, fun u ↦ (hT u).trans (hae_W u),
    fun u ↦ (hT u).mono fun x hx hxAK ↦ hx.trans (indicator_of_notMem hxAK _)⟩
end GeneralExtensionHelpers

section ChartReflection

variable {E₀ : Type*} [NormedAddCommGroup E₀]

private def wspGraphRefl (φ : E₀ → ℝ) (z : WithLp 2 (ℝ × E₀)) : WithLp 2 (ℝ × E₀) :=
  WithLp.toLp 2 (2 * φ z.snd - z.fst, z.snd)

omit [NormedAddCommGroup E₀] in
private theorem wspGraphRefl_involutive (φ : E₀ → ℝ) (z : WithLp 2 (ℝ × E₀)) :
    wspGraphRefl φ (wspGraphRefl φ z) = z := by cases z; simp [wspGraphRefl]

private theorem continuous_wspGraphRefl {φ : E₀ → ℝ} (hφ : Continuous φ) :
    Continuous (wspGraphRefl φ) :=
  (WithLp.prod_continuous_toLp 2 ℝ E₀).comp <|
    ((continuous_const.mul (hφ.comp (WithLp.prod_continuous_ofLp 2 ℝ E₀).snd)).sub
      (WithLp.prod_continuous_ofLp 2 ℝ E₀).fst).prodMk (WithLp.prod_continuous_ofLp 2 ℝ E₀).snd

private def wspGraphReflHomeomorph {φ : E₀ → ℝ} (hφ : Continuous φ) :
    WithLp 2 (ℝ × E₀) ≃ₜ WithLp 2 (ℝ × E₀) :=
  ⟨⟨wspGraphRefl φ, wspGraphRefl φ, wspGraphRefl_involutive φ, wspGraphRefl_involutive φ⟩,
    continuous_wspGraphRefl hφ, continuous_wspGraphRefl hφ⟩

private theorem wspGraphRefl_mem_normalCylinder {L : ℝ≥0} {φ : E₀ → ℝ} (h0 : φ 0 = 0)
    (hφ : LipschitzWith L φ) {a b : ℝ} {z : WithLp 2 (ℝ × E₀)}
    (hz : z ∈ normalCylinder (a - 2 * L * b) b) : wspGraphRefl φ z ∈ normalCylinder a b := by
  rw [mem_normalCylinder] at hz ⊢; obtain ⟨h1, h2, h3⟩ := hz
  have h := hφ.dist_le_mul z.snd 0; rw [h0, Real.dist_eq, sub_zero, dist_zero_right] at h
  have hheight : |φ z.snd| ≤ L * b := h.trans (mul_le_mul_of_nonneg_left h3.le L.coe_nonneg)
  simp only [wspGraphRefl, WithLp.toLp_fst, WithLp.toLp_snd]
  exact ⟨by linarith [abs_le.mp hheight], by linarith [abs_le.mp hheight], h3⟩

private theorem norm_sub_le_wspGraphRefl_sub {L : ℝ≥0} {φ : E₀ → ℝ} (hφ : LipschitzWith L φ)
    (w₁ w₂ : WithLp 2 (ℝ × E₀)) :
    ‖w₁ - w₂‖ ≤ 2 * (1 + (L : ℝ)) * ‖wspGraphRefl φ w₁ - wspGraphRefl φ w₂‖ := by
  set z₁ := wspGraphRefl φ w₁; set z₂ := wspGraphRefl φ w₂
  rw [(wspGraphRefl_involutive φ w₁).symm, (wspGraphRefl_involutive φ w₂).symm]
  have hlip : |φ z₁.snd - φ z₂.snd| ≤ L * ‖z₁.snd - z₂.snd‖ := by
    simpa [Real.dist_eq, dist_eq_norm] using hφ.dist_le_mul z₁.snd z₂.snd
  have hf1 : |(z₁ - z₂).fst| ≤ ‖z₁ - z₂‖ := by
    simpa [Real.norm_eq_abs] using WithLp.norm_fst_le ℝ (z₁ - z₂)
  have hs1 : ‖z₁.snd - z₂.snd‖ ≤ ‖z₁ - z₂‖ := WithLp.norm_snd_le ℝ (z₁ - z₂)
  have hfst : |(wspGraphRefl φ z₁ - wspGraphRefl φ z₂).fst| ≤ (1 + 2 * (L : ℝ)) * ‖z₁ - z₂‖ := by
    rw [show (wspGraphRefl φ z₁ - wspGraphRefl φ z₂).fst =
      2 * (φ z₁.snd - φ z₂.snd) - (z₁ - z₂).fst by
        simp only [wspGraphRefl, WithLp.sub_fst, WithLp.toLp_fst]; ring]
    refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_of_nonneg zero_le_two]
    linarith [hlip.trans (mul_le_mul_of_nonneg_left hs1 L.coe_nonneg)]
  have hsnd : ‖(wspGraphRefl φ z₁ - wspGraphRefl φ z₂).snd‖ ≤ ‖z₁ - z₂‖ := by
    simpa [wspGraphRefl] using hs1
  have hsum : ‖wspGraphRefl φ z₁ - wspGraphRefl φ z₂‖ ≤
      |(wspGraphRefl φ z₁ - wspGraphRefl φ z₂).fst| +
        ‖(wspGraphRefl φ z₁ - wspGraphRefl φ z₂).snd‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs]
    nlinarith [abs_nonneg (wspGraphRefl φ z₁ - wspGraphRefl φ z₂).fst,
      norm_nonneg (wspGraphRefl φ z₁ - wspGraphRefl φ z₂).snd]
  nlinarith [L.coe_nonneg, norm_nonneg (z₁ - z₂)]

private theorem norm_sub_le_cross_wspGraphRefl {L : ℝ≥0} {φ : E₀ → ℝ} (hφ : LipschitzWith L φ)
    {w₁ w₂ : WithLp 2 (ℝ × E₀)} (hw₁ : φ w₁.snd < w₁.fst) (hw₂ : φ w₂.snd < w₂.fst) :
    ‖w₁ - w₂‖ ≤ 2 * (1 + (L : ℝ)) * ‖w₁ - wspGraphRefl φ w₂‖ := by
  set z₂ := wspGraphRefl φ w₂
  have hlip : |φ w₁.snd - φ w₂.snd| ≤ L * ‖w₁.snd - w₂.snd‖ := by
    simpa [Real.dist_eq, dist_eq_norm] using hφ.dist_le_mul w₁.snd w₂.snd
  have hf1 : |(w₁ - z₂).fst| ≤ ‖w₁ - z₂‖ := by
    simpa [Real.norm_eq_abs] using WithLp.norm_fst_le ℝ (w₁ - z₂)
  have hs1 : ‖w₁.snd - w₂.snd‖ ≤ ‖w₁ - z₂‖ := by
    simpa [z₂, wspGraphRefl] using WithLp.norm_snd_le ℝ (w₁ - z₂)
  have hfst : |(w₁ - w₂).fst| ≤ (1 + 2 * (L : ℝ)) * ‖w₁ - z₂‖ := by
    set A : ℝ := w₁.fst - φ w₁.snd; set B : ℝ := w₂.fst - φ w₂.snd
    have hAB : |A - B| ≤ A + B := abs_le.mpr ⟨by linarith, by linarith⟩
    have hsum_AB : A + B = (w₁ - z₂).fst - (φ w₁.snd - φ w₂.snd) := by
      simp only [A, B, z₂, wspGraphRefl, WithLp.sub_fst, WithLp.toLp_fst]; ring
    have hdiff : |(w₁ - w₂).fst| ≤ |A - B| + |φ w₁.snd - φ w₂.snd| := by
      rw [show (w₁ - w₂).fst = (A - B) + (φ w₁.snd - φ w₂.snd) by
        simp only [A, B, WithLp.sub_fst]; ring]
      exact abs_add_le _ _
    linarith [le_abs_self (w₁ - z₂).fst, neg_le_abs (φ w₁.snd - φ w₂.snd),
      hlip.trans (mul_le_mul_of_nonneg_left hs1 L.coe_nonneg)]
  have hsum : ‖w₁ - w₂‖ ≤ |(w₁ - w₂).fst| + ‖w₁.snd - w₂.snd‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), WithLp.prod_norm_sq_eq_of_L2,
      Real.norm_eq_abs, WithLp.sub_snd]
    nlinarith [abs_nonneg (w₁ - w₂).fst, norm_nonneg (w₁.snd - w₂.snd)]
  nlinarith [L.coe_nonneg, norm_nonneg (w₁ - z₂)]

variable [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀] [MeasurableSpace E₀] [BorelSpace E₀]

private theorem measurePreserving_wspGraphRefl {φ : E₀ → ℝ} (hφ : Continuous φ) :
    MeasurePreserving (wspGraphRefl φ) volume volume := by
  convert (measurePreserving_graphFlattening_symm φ hφ).comp
    ((measurePreserving_normalReflection (E := E₀) 0).comp
      (measurePreserving_graphFlattening φ hφ)) using 1
  funext z; simp only [wspGraphRefl, Function.comp_apply, normalReflection_apply,
    graphFlattening_apply, graphFlattening_symm_apply, WithLp.toLp_fst, WithLp.toLp_snd]
  congr 2; ring

private theorem volume_graph_eq_zero {φ : E₀ → ℝ} (hφ : Continuous φ) :
    (volume : Measure (WithLp 2 (ℝ × E₀))) {z | z.fst = φ z.snd} = 0 := by
  rw [show {z : WithLp 2 (ℝ × E₀) | z.fst = φ z.snd} =
      (graphFlattening φ hφ) ⁻¹' {w : WithLp 2 (ℝ × E₀) | w.ofLp.1 = 0} by
        ext z; simp [sub_eq_zero],
    (measurePreserving_graphFlattening φ hφ).measure_preimage
      (isClosed_eq (WithLp.prod_continuous_ofLp 2 ℝ E₀).fst continuous_const).nullMeasurableSet]
  exact Measure.addHaar_setOf_fst_eq (E := E₀) volume 0

private theorem exists_wspEpigraphReflectionCLM {L : ℝ≥0} {φ : E₀ → ℝ} (hφ : LipschitzWith L φ)
    {p s : ℝ} [Fact (1 ≤ p)] (hs0 : 0 < s) :
    ∃ Refl : WspSpace p s {z : WithLp 2 (ℝ × E₀) | φ z.snd < z.fst} →L[ℝ]
        WspSpace p s (Set.univ : Set (WithLp 2 (ℝ × E₀))),
      ∀ v : WspSpace p s {z : WithLp 2 (ℝ × E₀) | φ z.snd < z.fst},
        (Refl v : WithLp 2 (ℝ × E₀) → ℝ) =ᵐ[volume] fun z ↦
          if φ z.snd < z.fst then v z
          else if z.fst < φ z.snd then v (wspGraphRefl φ z) else 0 := by
  have hp0 : 0 < p := zero_lt_one.trans_le Fact.out; let F := WithLp 2 (ℝ × E₀)
  let Upos : Set F := {z | φ z.snd < z.fst}; let Uneg : Set F := {z | z.fst < φ z.snd}
  let Γ : Set F := {z | z.fst = φ z.snd}; have hφc : Continuous φ := hφ.continuous
  have hcfst : Continuous (fun z : F ↦ z.fst) := (WithLp.prod_continuous_ofLp 2 ℝ E₀).fst
  have hcsnd : Continuous (fun z : F ↦ z.snd) := (WithLp.prod_continuous_ofLp 2 ℝ E₀).snd
  have hUpos_open : IsOpen Upos := isOpen_lt (hφc.comp hcsnd) hcfst
  have hUneg_open : IsOpen Uneg := isOpen_lt hcfst (hφc.comp hcsnd)
  have hΓm : MeasurableSet Γ := (isClosed_eq hcfst (hφc.comp hcsnd)).measurableSet
  have hR_mp : MeasurePreserving (wspGraphRefl φ) volume volume :=
    measurePreserving_wspGraphRefl hφc
  have hR_pre : wspGraphRefl φ ⁻¹' Upos = Uneg := by
    ext z; change φ (wspGraphRefl φ z).snd < (wspGraphRefl φ z).fst ↔ z.fst < φ z.snd
    simp only [wspGraphRefl, WithLp.toLp_fst, WithLp.toLp_snd]; constructor <;> intro h <;> linarith
  have hR_mp_neg : MeasurePreserving (wspGraphRefl φ) (volume.restrict Uneg)
      (volume.restrict Upos) := by
    simpa [hR_pre] using hR_mp.restrict_preimage_emb
      (wspGraphReflHomeomorph hφc).measurableEmbedding Upos
  let reflRaw (f : F → ℝ) (z : F) : ℝ :=
    if φ z.snd < z.fst then f z else if z.fst < φ z.snd then f (wspGraphRefl φ z) else 0
  have hrefl_congr {f₁ f₂ : F → ℝ} (h12 : f₁ =ᵐ[volume.restrict Upos] f₂) :
      reflRaw f₁ =ᵐ[volume] reflRaw f₂ := by
    have h1 := (ae_restrict_iff' hUpos_open.measurableSet).mp h12
    have h2 : ∀ᵐ z ∂volume, z ∈ Uneg → _ = _ :=
      (hR_mp.quasiMeasurePreserving.ae h1).mono fun z hz hn ↦ hz (by rwa [← mem_preimage, hR_pre])
    filter_upwards [h1, h2] with z hz1 hz2
    dsimp only [reflRaw]; split_ifs with hp hn; exacts [hz1 hp, hz2 hn, rfl]
  let N : ℝ := (Module.finrank ℝ F : ℝ)
  have hNps_pos : 0 < N + p * s := by nlinarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ F), hp0]
  set J : ℝ := 2 * (1 + (L : ℝ)); have hJ_pos : 0 < J := by positivity
  set C_J : ℝ≥0∞ := ENNReal.ofReal J ^ (N + p * s)
  have hC_J_ne_top : C_J ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hNps_pos.le ENNReal.ofReal_ne_top
  have hsplit_univ (g : F → ℝ≥0∞) :
      ∫⁻ z : F, g z ∂volume = (∫⁻ z in Upos, g z ∂volume) + ∫⁻ z in Uneg, g z ∂volume := by
    have huniv : (Set.univ : Set F) = (Upos ∪ Uneg) ∪ Γ := by
      ext z; change True ↔ (φ z.snd < z.fst ∨ z.fst < φ z.snd) ∨ z.fst = φ z.snd
      simp only [true_iff]; rcases lt_trichotomy (φ z.snd) z.fst with h | h | h
      exacts [Or.inl (Or.inl h), Or.inr h.symm, Or.inl (Or.inr h)]
    have hdisj1 : Disjoint (Upos ∪ Uneg) Γ := Set.disjoint_left.mpr fun z h hγ ↦
      h.elim (fun hp ↦ (ne_of_lt hp) hγ.symm) (fun hn ↦ (ne_of_lt hn) hγ)
    have hdisj2 : Disjoint Upos Uneg := Set.disjoint_left.mpr fun z hp hn ↦
      not_lt.mpr (show φ z.snd < z.fst from hp).le hn
    rw [← setLIntegral_univ, huniv, lintegral_union hΓm hdisj1,
      setLIntegral_measure_zero _ _ (volume_graph_eq_zero hφc), add_zero,
      lintegral_union hUneg_open.measurableSet hdisj2]
  obtain ⟨Refl, hRefl⟩ := exists_wspCLM_of_energy_le (Ω₂ := (Set.univ : Set F))
    (M := (2 : ℝ≥0∞) ^ (1 / p)) (A := 1 + C_J + C_J + C_J) (B := 0)
    (ContinuousLinearMap.id ℝ (WspSpace p s Upos)) (fun v ↦ reflRaw v)
    (fun u v ↦ ae_restrict_of_ae <| (hrefl_congr (WspSpace.coeFn_add u v)).mono fun z hz ↦ by
      rw [hz]; dsimp only [reflRaw, Pi.add_apply]; split_ifs <;> ring)
    (fun c u ↦ ae_restrict_of_ae <| (hrefl_congr (WspSpace.coeFn_smul c u)).mono fun z hz ↦ by
      rw [hz]; dsimp only [reflRaw, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring)
    (ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.mpr hp0.le) ENNReal.ofNat_ne_top)
    (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
      ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hC_J_ne_top⟩, hC_J_ne_top⟩, hC_J_ne_top⟩)
    ENNReal.zero_ne_top
    (fun v ↦ by
      rw [ContinuousLinearMap.id_apply, Measure.restrict_univ, Lp.eNorm_def]
      obtain ⟨w, hwm, hmk_eq⟩ : ∃ w : F → ℝ, Measurable w ∧
          (v : F → ℝ) =ᵐ[volume.restrict Upos] w :=
        ⟨_, (Lp.aestronglyMeasurable v.toLp).stronglyMeasurable_mk.measurable,
          (Lp.aestronglyMeasurable v.toLp).ae_eq_mk⟩
      have hgm : Measurable (reflRaw w) := Measurable.ite hUpos_open.measurableSet hwm
        (Measurable.ite hUneg_open.measurableSet
          (hwm.comp (continuous_wspGraphRefl hφc).measurable) measurable_const)
      have hp0_e : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
      have h_up : ∫⁻ z in Upos, ‖reflRaw w z‖ₑ ^ p ∂volume = ∫⁻ z in Upos, ‖w z‖ₑ ^ p ∂volume :=
        setLIntegral_congr_fun hUpos_open.measurableSet fun z hz ↦ by
          have hz' : φ z.snd < z.fst := hz; simp [reflRaw, hz']
      have h_un : ∫⁻ z in Uneg, ‖reflRaw w z‖ₑ ^ p ∂volume =
          ∫⁻ z in Uneg, ‖w (wspGraphRefl φ z)‖ₑ ^ p ∂volume :=
        setLIntegral_congr_fun hUneg_open.measurableSet fun z hz ↦ by
          have hz' : z.fst < φ z.snd := hz; simp [reflRaw, not_lt.mpr hz'.le, hz']
      rw [eLpNorm_congr_ae (hrefl_congr hmk_eq), eLpNorm_congr_ae hmk_eq,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0_e ENNReal.ofReal_ne_top hgm.aestronglyMeasurable,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0_e ENNReal.ofReal_ne_top hwm.aestronglyMeasurable,
        ENNReal.toReal_ofReal hp0.le, hsplit_univ, h_up, h_un,
        hR_mp_neg.lintegral_comp ((hwm.eNorm).pow_const p), ← two_mul,
        ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp0.le)])
    (fun v ↦ by
      rw [ContinuousLinearMap.id_apply, zero_mul, add_zero]
      obtain ⟨w, hwm, hmk_eq⟩ : ∃ w : F → ℝ, Measurable w ∧
          (v : F → ℝ) =ᵐ[volume.restrict Upos] w :=
        ⟨_, (Lp.aestronglyMeasurable v.toLp).stronglyMeasurable_mk.measurable,
          (Lp.aestronglyMeasurable v.toLp).ae_eq_mk⟩
      obtain ⟨g, hgd, hgm⟩ : ∃ g : F → ℝ, g = reflRaw w ∧ Measurable g :=
        ⟨reflRaw w, rfl, Measurable.ite hUpos_open.measurableSet hwm
          (Measurable.ite hUneg_open.measurableSet
            (hwm.comp (continuous_wspGraphRefl hφc).measurable) measurable_const)⟩
      rw [TauCeti.gagliardoEnergy_congr_ae (ae_restrict_of_ae ((hrefl_congr hmk_eq).trans
          (Eventually.of_forall fun z ↦ (congrFun hgd z).symm))),
        TauCeti.gagliardoEnergy_congr_ae hmk_eq, TauCeti.gagliardoEnergy_def,
        TauCeti.gagliardoEnergy_def, Measure.restrict_univ]
      have hF_m : Measurable fun z : F × F ↦ ‖g z.1 - g z.2‖ₑ ^ p / ‖z.1 - z.2‖ₑ ^ (N + p * s) :=
        ((((hgm.comp measurable_fst).sub (hgm.comp measurable_snd)).eNorm).pow_const p).div
          (((measurable_fst.sub measurable_snd).eNorm).pow_const _)
      have hW_m : Measurable fun z : F × F ↦ ‖w z.1 - w z.2‖ₑ ^ p / ‖z.1 - z.2‖ₑ ^ (N + p * s) :=
        ((((hwm.comp measurable_fst).sub (hwm.comp measurable_snd)).eNorm).pow_const p).div
          (((measurable_fst.sub measurable_snd).eNorm).pow_const _)
      have hkernel_le {a b c d : F} (hbd : ‖a - b‖ ≤ J * ‖c - d‖) :
          ‖w a - w b‖ₑ ^ p / ‖c - d‖ₑ ^ (N + p * s) ≤
            C_J * (‖w a - w b‖ₑ ^ p / ‖a - b‖ₑ ^ (N + p * s)) := by
        by_cases hab : a = b
        · subst hab; simp [ENNReal.zero_rpow_of_pos hp0]
        · have hcd_pos : 0 < ‖c - d‖ := by
            by_contra hle; exact hab (sub_eq_zero.mp (norm_le_zero_iff.mp
              (hbd.trans_eq (by rw [le_antisymm (not_lt.mp hle) (norm_nonneg _), mul_zero]))))
          have hpow_le : ‖a - b‖ₑ ^ (N + p * s) ≤ C_J * ‖c - d‖ₑ ^ (N + p * s) :=
            (ENNReal.rpow_le_rpow (by
              rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hJ_pos.le]
              exact ENNReal.ofReal_le_ofReal hbd) hNps_pos.le).trans_eq
              (ENNReal.mul_rpow_of_nonneg _ _ hNps_pos.le)
          have hcd_ne0 : ‖c - d‖ₑ ^ (N + p * s) ≠ 0 :=
            (ENNReal.rpow_pos (eNorm_pos.mpr (norm_pos_iff.mp hcd_pos)) eNorm_lt_top.ne).ne'
          have hab_ne0 : ‖a - b‖ₑ ^ (N + p * s) ≠ 0 :=
            (ENNReal.rpow_pos (by simp [sub_eq_zero, hab]) eNorm_lt_top.ne).ne'
          have hcd_top := ENNReal.rpow_ne_top_of_nonneg hNps_pos.le (eNorm_lt_top (x := c - d)).ne
          have hab_top := ENNReal.rpow_ne_top_of_nonneg hNps_pos.le (eNorm_lt_top (x := a - b)).ne
          calc ‖w a - w b‖ₑ ^ p / ‖c - d‖ₑ ^ (N + p * s)
              = ‖w a - w b‖ₑ ^ p * (((‖c - d‖ₑ ^ (N + p * s))⁻¹ * ‖a - b‖ₑ ^ (N + p * s)) *
                  (‖a - b‖ₑ ^ (N + p * s))⁻¹) := by
                rw [div_eq_mul_inv, mul_assoc _ (‖a - b‖ₑ ^ _),
                  ENNReal.mul_inv_cancel hab_ne0 hab_top, mul_one]
            _ ≤ ‖w a - w b‖ₑ ^ p * (((‖c - d‖ₑ ^ (N + p * s))⁻¹ * (C_J * ‖c - d‖ₑ ^ (N + p * s))) *
                  (‖a - b‖ₑ ^ (N + p * s))⁻¹) := by gcongr
            _ = C_J * (‖w a - w b‖ₑ ^ p / ‖a - b‖ₑ ^ (N + p * s)) := by
                rw [← mul_assoc _ C_J, mul_comm _ C_J, mul_assoc C_J,
                  ENNReal.inv_mul_cancel hcd_ne0 hcd_top, mul_one, div_eq_mul_inv, mul_left_comm]
      have h_pp : ∫⁻ x in Upos, ∫⁻ y in Upos,
          ‖g x - g y‖ₑ ^ p / ‖x - y‖ₑ ^ (N + p * s) ∂volume ∂volume =
          ∫⁻ x in Upos, ∫⁻ y in Upos, ‖w x - w y‖ₑ ^ p / ‖x - y‖ₑ ^ (N + p * s) ∂volume ∂volume :=
        setLIntegral_congr_fun hUpos_open.measurableSet fun x hx ↦
          setLIntegral_congr_fun hUpos_open.measurableSet fun y hy ↦ by
            have hx' : φ x.snd < x.fst := hx; have hy' : φ y.snd < y.fst := hy
            simp [hgd, reflRaw, hx', hy']
      have hcomp_y (x : F) : ∫⁻ y in Uneg,
          ‖w x - w (wspGraphRefl φ y)‖ₑ ^ p / ‖x - wspGraphRefl φ y‖ₑ ^ (N + p * s) ∂volume =
          ∫⁻ y in Upos, ‖w x - w y‖ₑ ^ p / ‖x - y‖ₑ ^ (N + p * s) ∂volume :=
        hR_mp_neg.lintegral_comp (f := fun y ↦ ‖w x - w y‖ₑ ^ p / ‖x - y‖ₑ ^ (N + p * s))
          (hW_m.comp (measurable_const.prodMk measurable_id))
      have h_nn : ∫⁻ x in Uneg, ∫⁻ y in Uneg,
          ‖g x - g y‖ₑ ^ p / ‖x - y‖ₑ ^ (N + p * s) ∂volume ∂volume ≤
          C_J * ∫⁻ x in Upos, ∫⁻ y in Upos,
            ‖w x - w y‖ₑ ^ p / ‖x - y‖ₑ ^ (N + p * s) ∂volume ∂volume := by
        refine (setLIntegral_mono' hUneg_open.measurableSet fun x hx ↦
          setLIntegral_mono' hUneg_open.measurableSet
            (g := fun y ↦ C_J * (‖w (wspGraphRefl φ x) - w (wspGraphRefl φ y)‖ₑ ^ p /
              ‖wspGraphRefl φ x - wspGraphRefl φ y‖ₑ ^ (N + p * s))) fun y hy ↦ ?_).trans_eq ?_
        · have hx' : x.fst < φ x.snd := hx; have hy' : y.fst < φ y.snd := hy
          rw [hgd]; dsimp only [reflRaw]; split_ifs
          any_goals linarith
          have hbd := norm_sub_le_wspGraphRefl_sub hφ (wspGraphRefl φ x) (wspGraphRefl φ y)
          rw [wspGraphRefl_involutive, wspGraphRefl_involutive] at hbd; exact hkernel_le hbd
        · refine (lintegral_congr fun x ↦ (lintegral_const_mul' _ _ hC_J_ne_top).trans
            (congrArg (C_J * ·) (hcomp_y (wspGraphRefl φ x)))).trans ?_
          rw [lintegral_const_mul' _ _ hC_J_ne_top]
          exact congrArg (C_J * ·) (hR_mp_neg.lintegral_comp
            (f := fun x ↦ ∫⁻ y in Upos, ‖w x - w y‖ₑ ^ p / ‖x - y‖ₑ ^ (N + p * s) ∂volume)
            (hW_m.lintegral_prod_right' (ν := volume.restrict Upos)))
      have h_pn : ∫⁻ x in Upos, ∫⁻ y in Uneg,
          ‖g x - g y‖ₑ ^ p / ‖x - y‖ₑ ^ (N + p * s) ∂volume ∂volume ≤
          C_J * ∫⁻ x in Upos, ∫⁻ y in Upos,
            ‖w x - w y‖ₑ ^ p / ‖x - y‖ₑ ^ (N + p * s) ∂volume ∂volume := by
        refine (setLIntegral_mono' hUpos_open.measurableSet fun x hx ↦
          setLIntegral_mono' hUneg_open.measurableSet
            (g := fun y ↦ C_J * (‖w x - w (wspGraphRefl φ y)‖ₑ ^ p /
              ‖x - wspGraphRefl φ y‖ₑ ^ (N + p * s))) fun y hy ↦ ?_).trans_eq ?_
        · have hx' : φ x.snd < x.fst := hx; have hy' : y.fst < φ y.snd := hy
          rw [hgd]; dsimp only [reflRaw]; split_ifs
          · linarith
          · have hy_pos : wspGraphRefl φ y ∈ Upos := by rwa [← mem_preimage, hR_pre]
            have hbd := norm_sub_le_cross_wspGraphRefl hφ hx' hy_pos
            rw [wspGraphRefl_involutive] at hbd; exact hkernel_le hbd
        · exact (lintegral_congr fun x ↦ (lintegral_const_mul' _ _ hC_J_ne_top).trans
            (congrArg (C_J * ·) (hcomp_y x))).trans (lintegral_const_mul' _ _ hC_J_ne_top)
      have h_np : ∫⁻ x in Uneg, ∫⁻ y in Upos,
          ‖g x - g y‖ₑ ^ p / ‖x - y‖ₑ ^ (N + p * s) ∂volume ∂volume =
          ∫⁻ y in Upos, ∫⁻ x in Uneg,
            ‖g y - g x‖ₑ ^ p / ‖y - x‖ₑ ^ (N + p * s) ∂volume ∂volume := by
        rw [lintegral_lintegral_swap hF_m.aemeasurable]
        exact lintegral_congr fun y ↦ lintegral_congr fun x ↦ by
          rw [eNorm_sub_rev (g y) (g x), eNorm_sub_rev y x]
      rw [lintegral_congr fun x ↦ hsplit_univ _,
        lintegral_add_left (hF_m.lintegral_prod_right' (ν := volume.restrict Upos)),
        hsplit_univ, hsplit_univ, h_pp, h_np]
      exact (add_le_add (add_le_add le_rfl h_pn) (add_le_add h_pn h_nn)).trans_eq
        (by simp only [add_mul, one_mul, add_assoc]; rfl))
  exact ⟨Refl, fun v ↦ by simpa [Measure.restrict_univ] using hRefl v⟩

private theorem exists_wspChartExtensionCLM
    {Ω : Set (WithLp 2 (ℝ × E₀))} (hΩo : IsOpen Ω) {L : ℝ≥0}
    {e : WithLp 2 (ℝ × E₀) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E₀)} {φ : E₀ → ℝ} {a b : ℝ}
    (hc : Ω.IsLipschitzChartWith L e φ a b) {p s : ℝ} [Fact (1 ≤ p)] (hs0 : 0 < s) (hs1 : s < 1)
    {ψ : WithLp 2 (ℝ × E₀) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hs_supp : tsupport ψ ⊆ e ⁻¹' normalCylinder (a - 2 * L * b) b) :
    ∃ T : WspSpace p s Ω →L[ℝ] WspSpace p s (Set.univ : Set (WithLp 2 (ℝ × E₀))),
      (∀ u : WspSpace p s Ω,
        (T u : WithLp 2 (ℝ × E₀) → ℝ) =ᵐ[volume.restrict Ω] fun x ↦ ψ x * u x) ∧
      (∀ u : WspSpace p s Ω, ∀ᵐ x ∂volume,
        e x ∉ normalCylinder a b → (T u : WithLp 2 (ℝ × E₀) → ℝ) x = 0) := by
  let F := WithLp 2 (ℝ × E₀)
  have hNontriv : Nontrivial F := ⟨WithLp.toLp 2 (0, 0), WithLp.toLp 2 (1, 0),
    fun h ↦ by have := congrArg WithLp.fst h; norm_num at this⟩
  have hφ0 : φ 0 = 0 := hc.apply_zero; have hφlip : LipschitzWith L φ := hc.lipschitzWith
  have hb_pos : 0 < b := ((Set.isLipschitzChartWith_iff ..).mp hc).2.1
  let C_full : Set F := normalCylinder a b; let C_short : Set F := normalCylinder (a - 2 * L * b) b
  have hshort_sub : C_short ⊆ C_full :=
    normalCylinder_mono (by nlinarith [L.coe_nonneg, hb_pos]) le_rfl
  have hC_full_open : IsOpen C_full := isOpen_normalCylinder a b
  have hC_full_bdd : Bornology.IsBounded C_full := isBounded_normalCylinder a b
  have hcpt_ψ : HasCompactSupport ψ := isCompact_of_isClosed_isBounded (isClosed_tsupport ψ)
    ((e.isometry.antilipschitzWith.isBounded_preimage hC_full_bdd).subset
      (hs_supp.trans (preimage_mono hshort_sub)))
  obtain ⟨K_ψ, hlip_ψ⟩ := lipschitzWith_of_contDiff_hasCompactSupport hψ hcpt_ψ
  let Upos : Set F := {z | φ z.snd < z.fst}
  have hUpos_open : IsOpen Upos :=
    isOpen_lt (hφlip.continuous.comp (WithLp.prod_continuous_ofLp 2 ℝ E₀).snd)
      (WithLp.prod_continuous_ofLp 2 ℝ E₀).fst
  let A_chart : Set F := Upos ∩ C_full
  have hA_open : IsOpen A_chart := hUpos_open.inter hC_full_open
  let ψ_c : F → ℝ := ψ ∘ e.symm; have hlip_ψ_c := hlip_ψ.comp e.symm.isometry.lipschitzWith
  have hK₀_sub : tsupport ψ_c ⊆ C_short :=
    (tsupport_comp_subset_preimage ψ e.symm.continuous).trans fun z hz ↦ by
      have hze : e (e.symm z) ∈ C_short := hs_supp hz; rwa [e.apply_symm_apply] at hze
  have hcpt_ψ_c : HasCompactSupport ψ_c := isCompact_of_isClosed_isBounded (isClosed_tsupport ψ_c)
    (hC_full_bdd.subset (hK₀_sub.trans hshort_sub))
  obtain ⟨toChartCLM, htoChart_ae⟩ := exists_wspPullbackCLM e.symm (p := p) (s := s)
    (S₁ := A_chart) (S₂ := Ω) fun z hz ↦ by
      have hzC : e (e.symm z) ∈ normalCylinder a b := (e.apply_symm_apply z).symm ▸ hz.2
      have hzU : φ (e (e.symm z)).snd < (e (e.symm z)).fst := (e.apply_symm_apply z).symm ▸ hz.1
      exact (hc.mem_iff hzC).mpr hzU
  obtain ⟨CutCLM, hCut_ae⟩ := exists_wspCutoffMulCLM (p := p) (s := s) hs1
    hA_open.measurableSet (hC_full_bdd.subset inter_subset_right) hlip_ψ_c hcpt_ψ_c
  let T₀ : WspSpace p s Ω →L[ℝ] WspSpace p s A_chart := CutCLM.comp toChartCLM
  have hT₀_ae (u : WspSpace p s Ω) : (T₀ u : F → ℝ) =ᵐ[volume.restrict A_chart]
      fun z ↦ ψ_c z * u (e.symm z) := by
    filter_upwards [hCut_ae (toChartCLM u), htoChart_ae u] with z hz1 hz2
    rw [ContinuousLinearMap.comp_apply, hz1, hz2]; rfl
  obtain ⟨δ, hδ, hthick⟩ := hcpt_ψ_c.exists_thickening_subset_open hC_full_open
    (hK₀_sub.trans hshort_sub)
  obtain ⟨T_epi, hT_epi_ae, hT_epi_supp⟩ := exists_wspZeroExtendCLM (p := p) (s := s) hs0
    hA_open.measurableSet hUpos_open.measurableSet (isClosed_tsupport ψ_c).measurableSet
    inter_subset_left hδ (fun z hz y hy ↦ by
      by_contra hlt_d; exact hy.2 ⟨hy.1, hthick (mem_thickening_iff.mpr
        ⟨z, hz, by rw [dist_eq_norm, norm_sub_rev]; exact not_le.mp hlt_d⟩)⟩)
    T₀ (fun u ↦ (hT₀_ae u).mono fun z hz hnot ↦ by
      dsimp only at hz; rw [hz, image_eq_zero_of_notMem_tsupport hnot, zero_mul])
  obtain ⟨Refl, hRefl_ae⟩ := exists_wspEpigraphReflectionCLM hφlip (p := p) (s := s) hs0
  obtain ⟨fromUniv, hfromUniv_ae⟩ := exists_wspPullbackCLM e (p := p) (s := s)
    (S₁ := (Set.univ : Set F)) (S₂ := (Set.univ : Set F)) (subset_univ _)
  let T_final : WspSpace p s Ω →L[ℝ] WspSpace p s (Set.univ : Set F) :=
    (fromUniv.comp Refl).comp T_epi
  have h_univ (u : WspSpace p s Ω) :
      (T_final u : F → ℝ) =ᵐ[volume] (Refl (T_epi u) : F → ℝ) ∘ e := by
    simpa [T_final, Measure.restrict_univ] using hfromUniv_ae (Refl (T_epi u))
  have hout_ae (u : WspSpace p s Ω) :
      ∀ᵐ x ∂volume, e x ∉ C_full → (T_final u : F → ℝ) x = 0 := by
    have h_refl := e.measurePreserving.quasiMeasurePreserving.ae_eq_comp (hRefl_ae (T_epi u))
    have h_supp := (ae_restrict_iff' hUpos_open.measurableSet).mp (hT_epi_supp u)
    have hs1 := e.measurePreserving.quasiMeasurePreserving.ae h_supp
    have hs2 := ((measurePreserving_wspGraphRefl hφlip.continuous).comp
      e.measurePreserving).quasiMeasurePreserving.ae h_supp
    filter_upwards [h_univ u, h_refl, hs1, hs2] with x hx1 hx2 h1 h2 hxnot
    rw [hx1, hx2, Function.comp_apply]; split_ifs with hp hn
    · exact h1 hp fun hmem ↦ hxnot hmem.1.2
    · dsimp only [Function.comp_apply] at h2
      have hr_pos : wspGraphRefl φ (e x) ∈ Upos := by
        change φ (wspGraphRefl φ (e x)).snd < (wspGraphRefl φ (e x)).fst
        simp only [wspGraphRefl, WithLp.toLp_fst, WithLp.toLp_snd]; linarith
      refine h2 hr_pos fun hmem ↦ hxnot ?_
      have hmem_cyl := wspGraphRefl_mem_normalCylinder hφ0 hφlip (hK₀_sub hmem.2)
      rwa [wspGraphRefl_involutive] at hmem_cyl
    · rfl
  refine ⟨T_final, fun u ↦ ?_, hout_ae⟩
  have h_refl := e.measurePreserving.quasiMeasurePreserving.ae_eq_comp (hRefl_ae (T_epi u))
  have h_epi_val : ∀ᵐ z ∂volume, z ∈ Upos →
      (T_epi u : F → ℝ) z = A_chart.indicator (fun w ↦ ψ_c w * u (e.symm w)) z := by
    filter_upwards [(ae_restrict_iff' hUpos_open.measurableSet).mp (hT_epi_ae u),
      (ae_eq_restrict_iff_indicator_ae_eq hA_open.measurableSet).mp (hT₀_ae u)]
      with z hz1 hz2 hzU; rw [hz1 hzU, hz2]
  have he_val := e.measurePreserving.quasiMeasurePreserving.ae h_epi_val
  filter_upwards [ae_restrict_mem hΩo.measurableSet, (h_univ u).restrict, h_refl.restrict,
    ae_restrict_of_ae he_val, ae_restrict_of_ae (hout_ae u)] with x hxΩ hx1 hx2 hval hout
  by_cases hxC : e x ∈ C_full
  · have hxU : φ (e x).snd < (e x).fst := (hc.mem_iff hxC).mp hxΩ
    have hxA : e x ∈ A_chart := ⟨hxU, hxC⟩
    rw [hx1, hx2, Function.comp_apply]; split_ifs
    · rw [hval hxU, indicator_of_mem hxA]; simp [ψ_c]
    · exact absurd hxU ‹_›
  · rw [hout hxC, image_eq_zero_of_notMem_tsupport (fun hxt ↦ hxC (hshort_sub (hs_supp hxt))),
      zero_mul]

/-- **Bounded Lipschitz domain extension for `WspSpace`.** Every bounded Lipschitz domain
`Ω ⊆ WithLp 2 (ℝ × E₀)` admits a continuous linear extension operator
`Ext : WspSpace p s Ω →L[ℝ] WspSpace p s Set.univ` (`1 ≤ p < ∞`, `0 < s < 1`) agreeing almost
everywhere with the input on `Ω` and supported inside a fixed ball `Metric.ball 0 R₀`. -/
theorem exists_wspExtensionCLM_of_isLipschitzDomainWith
    {Ω : Set (WithLp 2 (ℝ × E₀))} {L : ℝ≥0} (hΩ : Ω.IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded Ω) {p s : ℝ} [Fact (1 ≤ p)] (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ (R₀ : ℝ) (_ : 0 < R₀)
      (Ext : WspSpace p s Ω →L[ℝ] WspSpace p s (Set.univ : Set (WithLp 2 (ℝ × E₀)))),
      (∀ u : WspSpace p s Ω,
        (Ext u : WithLp 2 (ℝ × E₀) → ℝ) =ᵐ[volume.restrict Ω] (u : WithLp 2 (ℝ × E₀) → ℝ)) ∧
      (∀ u : WspSpace p s Ω,
        ∀ᵐ x ∂volume.restrict (Metric.ball (0 : WithLp 2 (ℝ × E₀)) R₀)ᶜ,
          (Ext u : WithLp 2 (ℝ × E₀) → ℝ) x = 0) := by
  classical
  let F := WithLp 2 (ℝ × E₀)
  have hNontriv : Nontrivial F := ⟨WithLp.toLp 2 (0, 0), WithLp.toLp 2 (1, 0),
    fun h ↦ by have := congrArg WithLp.fst h; norm_num at this⟩
  have hΩo : IsOpen Ω := ((Set.isLipschitzDomainWith_iff ..).mp hΩ).1
  have hlocal : ∀ x ∈ closure Ω, ∃ (U B : Set F), IsOpen U ∧ x ∈ U ∧ Bornology.IsBounded U ∧
      Bornology.IsBounded B ∧ ∀ (ψ : F → ℝ), ContDiff ℝ ∞ ψ → tsupport ψ ⊆ U →
        ∃ T : WspSpace p s Ω →L[ℝ] WspSpace p s (Set.univ : Set F),
          (∀ u, (T u : F → ℝ) =ᵐ[volume.restrict Ω] fun y ↦ ψ y * u y) ∧
          (∀ u, ∀ᵐ y ∂volume, y ∉ B → (T u : F → ℝ) y = 0) := by
    intro x hx; by_cases hxΩ : x ∈ Ω
    · refine ⟨Ω ∩ ball x 1, Ω ∩ ball x 1, hΩo.inter isOpen_ball, ⟨hxΩ, mem_ball_self zero_lt_one⟩,
        isBounded_ball.subset inter_subset_right, isBounded_ball.subset inter_subset_right,
        fun ψ hψ hs ↦ ?_⟩
      have hcpt : HasCompactSupport ψ := isCompact_of_isClosed_isBounded (isClosed_tsupport ψ)
        ((isBounded_ball.subset inter_subset_right).subset hs)
      obtain ⟨K_ψ, hlip_ψ⟩ := lipschitzWith_of_contDiff_hasCompactSupport hψ hcpt
      obtain ⟨Cut, hCut⟩ := exists_wspCutoffMulCLM (p := p) (s := s) hs1 hΩo.measurableSet hb
        hlip_ψ hcpt
      obtain ⟨δ, hδ, hthick⟩ := hcpt.exists_thickening_subset_open hΩo (hs.trans inter_subset_left)
      obtain ⟨T, hT_ae, hT_supp⟩ := exists_wspZeroExtendCLM (p := p) (s := s) hs0
        hΩo.measurableSet MeasurableSet.univ (isClosed_tsupport ψ).measurableSet (subset_univ _)
        hδ (fun z hz y hy ↦ by
          by_contra hlt_d; exact hy.2 (hthick (mem_thickening_iff.mpr
            ⟨z, hz, by rw [dist_eq_norm, norm_sub_rev]; exact not_le.mp hlt_d⟩)))
        Cut (fun u ↦ (hCut u).mono fun y hy hnot ↦ by
          dsimp only at hy; rw [hy, image_eq_zero_of_notMem_tsupport hnot, zero_mul])
      refine ⟨T, fun u ↦ ?_, fun u ↦ ?_⟩
      · have h1 : (T u : F → ℝ) =ᵐ[volume] Ω.indicator (Cut u : F → ℝ) := by
          simpa [Measure.restrict_univ] using hT_ae u
        exact h1.restrict.trans
          ((indicator_ae_eq_restrict hΩo.measurableSet.nullMeasurableSet).trans (hCut u))
      · have h2 : ∀ᵐ y ∂volume, y ∉ Ω ∩ tsupport ψ → (T u : F → ℝ) y = 0 := by
          simpa [Measure.restrict_univ] using hT_supp u
        exact h2.mono fun y hy hnotB ↦ hy fun hmem ↦ hnotB (hs hmem.2)
    · have hxf : x ∈ frontier Ω := by rw [frontier, hΩo.interior_eq]; exact ⟨hx, hxΩ⟩
      obtain ⟨e, φ, a, b, hex, hc⟩ := (Set.isLipschitzDomainAtWith_iff ..).mp
        (((Set.isLipschitzDomainWith_iff ..).mp hΩ).2 x hxf)
      have ha := ((Set.isLipschitzChartWith_iff ..).mp hc).1
      have hb_pos := ((Set.isLipschitzChartWith_iff ..).mp hc).2.1
      set b' := min b (a / (4 * (L + 1)))
      have hb' : 0 < b' := lt_min hb_pos (div_pos ha (by positivity))
      have hmargin : 0 < a - 2 * L * b' := by
        have hprod := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (L + 1))).mp
          (min_le_right b (a / (4 * (L + 1))))
        nlinarith [L.coe_nonneg, ha]
      have hc' := hc.mono_radii ha hb' le_rfl (min_le_left _ _)
      refine ⟨e ⁻¹' normalCylinder (a - 2 * L * b') b', e ⁻¹' normalCylinder a b',
        (isOpen_normalCylinder _ _).preimage e.continuous,
        by simpa [hex] using zero_mem_normalCylinder (E := E₀) hmargin hb',
        e.isometry.antilipschitzWith.isBounded_preimage (isBounded_normalCylinder _ _),
        e.isometry.antilipschitzWith.isBounded_preimage (isBounded_normalCylinder _ _),
        fun ψ hψ hs ↦ ?_⟩
      obtain ⟨T, hT1, hT2⟩ := exists_wspChartExtensionCLM (p := p) (s := s) hΩo hc' hs0 hs1 hψ hs
      exact ⟨T, hT1, fun u ↦ (hT2 u).mono fun y hy hnot ↦ hy hnot⟩
  let K := closure Ω
  have hK : IsCompact K := isCompact_of_isClosed_isBounded isClosed_closure hb.closure
  choose U B ho hxU hU_bdd hB_bdd hloc using fun x : K ↦ hlocal x.1 x.2
  obtain ⟨t, hcover⟩ := hK.elim_finite_subcover U ho
    (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩)
  let V : t → Set F := fun i ↦ U i.1
  have hV : K ⊆ ⋃ i, V i := fun x hx ↦ by
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hcover hx); exact mem_iUnion.mpr ⟨⟨i, hi⟩, hxi⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓘(ℝ, F))
    isClosed_closure V (fun i ↦ ho i.1) hV
  have hdiff (i : t) : ContDiff ℝ ∞ (ρ i) := contMDiff_iff_contDiff.mp (ρ i).contMDiff
  choose T hT_Ω hT_out using fun i : t ↦ hloc i.1 (ρ i) (hdiff i) (hρ i)
  obtain ⟨R₁, hR₁⟩ := (Bornology.isBounded_iUnion.mpr fun i : t ↦ hB_bdd i.1).subset_ball (0 : F)
  set R₀ : ℝ := max R₁ 1; have hR₀_pos : 0 < R₀ := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hB_sub_ball (i : t) : B i.1 ⊆ ball (0 : F) R₀ := fun y hy ↦
    ball_subset_ball (le_max_left _ _) (hR₁ (mem_iUnion.mpr ⟨i, hy⟩))
  have hfinset_coeFn (s_fin : Finset t) (g : t → WspSpace p s (Set.univ : Set F)) :
      ((∑ i ∈ s_fin, g i : WspSpace p s (Set.univ : Set F)) : F → ℝ) =ᵐ[volume]
        fun x ↦ ∑ i ∈ s_fin, (g i : F → ℝ) x := by
    induction s_fin using Finset.cons_induction with
    | empty =>
      exact (by simpa [Measure.restrict_univ] using
        WspSpace.coeFn_zero (E := F) (p := p) (s := s) (Ω := Set.univ) :
          ((0 : WspSpace p s (Set.univ : Set F)) : F → ℝ) =ᵐ[volume] 0).trans
        (Eventually.of_forall fun _ ↦ rfl)
    | cons a s' ha ih =>
      simp only [Finset.sum_cons]
      have hadd_u : ((g a + ∑ i ∈ s', g i : WspSpace p s (Set.univ : Set F)) : F → ℝ) =ᵐ[volume]
          g a + ∑ i ∈ s', g i := by
        simpa [Measure.restrict_univ] using WspSpace.coeFn_add (g a) (∑ i ∈ s', g i)
      filter_upwards [hadd_u, ih] with x hx1 hx2; rw [hx1, Pi.add_apply, hx2]
  let Ext : WspSpace p s Ω →L[ℝ] WspSpace p s (Set.univ : Set F) := ∑ i : t, T i
  refine ⟨R₀, hR₀_pos, Ext, fun u ↦ ?_, fun u ↦ ?_⟩
  · filter_upwards [ae_restrict_mem hΩo.measurableSet,
      (hfinset_coeFn Finset.univ (fun i : t ↦ T i u)).restrict (s := Ω),
      ae_all_iff.mpr fun i : t ↦ hT_Ω i u] with x hxΩ hsum hi
    simp only [Ext, FunLike.coe_sum, Finset.sum_apply] at hsum ⊢
    rw [hsum, show ∑ i : t, (T i u : F → ℝ) x = (∑ i : t, ρ i x) * u x by
      simp_rw [hi, ← Finset.sum_mul]]
    have hone := ρ.sum_eq_one (subset_closure hxΩ)
    rw [finsum_eq_sum_of_fintype] at hone; rw [hone, one_mul]
  · filter_upwards [ae_restrict_mem isOpen_ball.measurableSet.compl,
      (hfinset_coeFn Finset.univ (fun i : t ↦ T i u)).restrict,
      ae_restrict_of_ae (ae_all_iff.mpr fun i ↦ hT_out i u)] with x hx_out hsum hi
    simp only [Ext, FunLike.coe_sum, Finset.sum_apply]; rw [hsum]
    exact Finset.sum_eq_zero fun i _ ↦ hi i fun hxB ↦ hx_out (hB_sub_ball i hxB)

end ChartReflection

section EuclideanExtension

/-- **Euclidean bounded Lipschitz domain extension for `WspSpace`.** On any bounded Lipschitz
domain `Ω ⊆ EuclideanSpace ℝ (Fin d)` (`0 < d`), for `1 ≤ p < ∞` and `0 < s < 1`, there exists a
continuous linear extension operator `WspSpace p s Ω →L[ℝ] WspSpace p s Set.univ` with bounded
support inside `Metric.ball 0 R₀`. -/
theorem exists_wspExtensionCLM_of_isBoundedLipschitzDomain {d : ℕ} (hd : 0 < d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsBoundedLipschitzDomain Ω)
    {p s : ℝ} [Fact (1 ≤ p)] (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ (R₀ : ℝ) (_ : 0 < R₀)
      (Ext : WspSpace p s Ω →L[ℝ] WspSpace p s (Set.univ : Set (EuclideanSpace ℝ (Fin d)))),
      (∀ u : WspSpace p s Ω,
        (Ext u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict Ω]
          (u : EuclideanSpace ℝ (Fin d) → ℝ)) ∧
      (∀ u : WspSpace p s Ω,
        ∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₀)ᶜ,
          (Ext u : EuclideanSpace ℝ (Fin d) → ℝ) x = 0) := by
  obtain ⟨L, hLD, hbdd⟩ := TauCeti.PDE.IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image
    hΩ hd
  let gL := TauCeti.PDE.euclideanSplitEquiv hd; let g := gL.toAffineIsometryEquiv
  obtain ⟨R₀, hR₀, Ext₀, hExt₀_Ω, hExt₀_out⟩ :=
    exists_wspExtensionCLM_of_isLipschitzDomainWith hLD hbdd (p := p) hs0 hs1
  obtain ⟨toImg, htoImg_ae⟩ := exists_wspPullbackCLM g.symm (p := p) (s := s)
    (S₁ := gL '' Ω) (S₂ := Ω) (by rintro _ ⟨x, hx, rfl⟩; change g.symm (g x) ∈ Ω; simpa using hx)
  obtain ⟨fromUniv, hfromUniv_ae⟩ := exists_wspPullbackCLM g (p := p) (s := s)
    (S₁ := (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) (S₂ := Set.univ) (subset_univ _)
  let Ext := fromUniv.comp (Ext₀.comp toImg)
  have h_univ (u : WspSpace p s Ω) : (Ext u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
      (Ext₀ (toImg u) : _ → ℝ) ∘ g := by
    simpa [Ext, Measure.restrict_univ] using hfromUniv_ae (Ext₀ (toImg u))
  refine ⟨R₀, hR₀, Ext, fun u ↦ ?_, fun u ↦ ?_⟩
  · have hpre_Ω : g ⁻¹' (gL '' Ω) = Ω := gL.injective.preimage_image Ω
    have hmp : MeasurePreserving g (volume.restrict Ω) (volume.restrict (gL '' Ω)) := by
      simpa [hpre_Ω] using g.measurePreserving.restrict_preimage_emb
        g.toHomeomorph.measurableEmbedding (gL '' Ω)
    exact (h_univ u).restrict.trans
      ((hmp.quasiMeasurePreserving.ae_eq_comp (hExt₀_Ω (toImg u))).trans
        ((hmp.quasiMeasurePreserving.ae_eq_comp (htoImg_ae u)).mono fun x hx ↦ by
          rw [hx, Function.comp_apply, Function.comp_apply, g.symm_apply_apply]))
  · have hpre_ball : g ⁻¹' (Metric.ball 0 R₀)ᶜ =
        (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₀)ᶜ := by
      ext x; simp only [mem_preimage, mem_compl_iff, mem_ball, dist_zero_right]
      change ¬ ‖gL x‖ < R₀ ↔ ¬ ‖x‖ < R₀; rw [gL.norm_map]
    have hmp_out : MeasurePreserving g
        (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₀)ᶜ)
        (volume.restrict (Metric.ball 0 R₀)ᶜ) := by
      simpa [hpre_ball] using g.measurePreserving.restrict_preimage_emb
        g.toHomeomorph.measurableEmbedding (Metric.ball 0 R₀)ᶜ
    filter_upwards [(h_univ u).restrict,
      hmp_out.quasiMeasurePreserving.ae (hExt₀_out (toImg u))] with x hx1 hx2
    exact hx1.trans hx2

end EuclideanExtension
end LipschitzExtension

/-! ### 3. Positive Domain Witnesses and Whole-Space Constant-Extension Obstruction -/

section ExtensionWitnesses

local instance instFactOneLeTwoRealFex : Fact ((1 : ℝ) ≤ 2) := ⟨one_le_two⟩

/-- Positive non-vacuity witness: `W^{1/2, 2}(B(0, 1))` on the unit ball in `ℝ³` is nontrivial. -/
theorem nontrivial_wspSpace_ball3 :
    Nontrivial (WspSpace 2 (1 / 2) (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)) := by
  let B := Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1
  have hmem : TauCeti.MemWsp 2 (1 / 2) B (fun _ ↦ (1 : ℝ)) :=
    TauCeti.memWsp_const_of_measure_lt_top (by norm_num) (1 / 2) measure_ball_lt_top 1
  refine ⟨0, MemWsp.toWspSpace hmem, fun h ↦ ?_⟩
  have hfn : ((0 : WspSpace 2 (1 / 2) B) : EuclideanSpace ℝ (Fin 3) → ℝ) =
      (MemWsp.toWspSpace hmem : EuclideanSpace ℝ (Fin 3) → ℝ) :=
    congrArg (fun u : WspSpace 2 (1 / 2) B ↦ (u : EuclideanSpace ℝ (Fin 3) → ℝ)) h
  have hae : (0 : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[volume.restrict B] fun _ ↦ (1 : ℝ) := by
    refine (WspSpace.coeFn_zero (E := EuclideanSpace ℝ (Fin 3)) (p := 2) (s := 1 / 2)
      (Ω := B)).symm.trans ?_
    rw [hfn]; exact WspSpace.coeFn_toWspSpace hmem
  have h0_ae : ∀ᵐ x ∂volume, x ∉ B :=
    ((ae_restrict_iff' measurableSet_ball).mp hae).mono fun x himp hxB ↦ zero_ne_one (himp hxB)
  have hvol0 : (volume : Measure (EuclideanSpace ℝ (Fin 3))) B = 0 :=
    measure_mono_null (fun x hxB ↦ not_not.mpr hxB) (ae_iff.mp h0_ae)
  exact (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin 3)) one_pos).ne' hvol0

/-- Concrete instantiation of `exists_wspExtensionCLM_of_isBoundedLipschitzDomain` on the unit ball
in `ℝ³` with `p = 2` and `s = 1 / 2`. -/
theorem exists_wspExtensionCLM_ball3 :
    ∃ (R₀ : ℝ) (_ : 0 < R₀)
      (Ext : WspSpace 2 (1 / 2) (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) →L[ℝ]
        WspSpace 2 (1 / 2) (Set.univ : Set (EuclideanSpace ℝ (Fin 3)))),
      (∀ u, (Ext u : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[
          volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)]
        (u : EuclideanSpace ℝ (Fin 3) → ℝ)) ∧
      (∀ u, ∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R₀)ᶜ,
        (Ext u : EuclideanSpace ℝ (Fin 3) → ℝ) x = 0) :=
  exists_wspExtensionCLM_of_isBoundedLipschitzDomain (by norm_num : 0 < 3)
    (isBoundedLipschitzDomain_ball3 0 one_pos) (p := 2) (s := 1 / 2) (by norm_num) (by norm_num)

/-- Sharpness witness for bounded-support extension: on any nontrivial ambient space `E`, no class
in `WspSpace p s Set.univ` agrees almost everywhere with a nonzero constant `c`, so whole-space
extensions of nonzero constants on bounded domains must modify the function outside the domain. -/
theorem not_exists_wspSpace_ae_eq_const_univ {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] {p s c : ℝ} [Fact (1 ≤ p)] (hc : c ≠ 0) :
    ¬ ∃ v : WspSpace p s (Set.univ : Set E), (v : E → ℝ) =ᵐ[volume] fun _ ↦ c := by
  rintro ⟨v, hv⟩
  exact TauCeti.not_memWsp_const_univ (zero_lt_one.trans_le Fact.out) hc
    (v.memWsp.congr_ae (by simpa [Measure.restrict_univ] using hv))

end ExtensionWitnesses

end MeasureTheory

end
