/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import PaperLib.Algebra.KTheory.BorelRegulator.BottTuForms
public import PaperLib.Algebra.KTheory.BorelRegulator.CartanPoincareGrowth
public import PaperLib.Algebra.KTheory.BorelRegulator.GardingEvalLift

import all PaperLib.Algebra.KTheory.BorelRegulator.BottTuDescent
import all PaperLib.Algebra.KTheory.BorelRegulator.CongruenceVoronoiBridge
import all PaperLib.Algebra.KTheory.BorelRegulator.SymmetricConeForms
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.DifferentialForm.Poincare
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-!
# Averaged Equivariant Poincaré Homotopy and Bott–Tu Recursion

Constructs under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), building on
`BottTuForms`, `BottTuDescent`, `CartanCoframe`, and `GardingEvalLift`, the `CongProdGroup`-action
on `ArchHermSpace F₀ N`, `piNormForm` invariance, and the `CongProdGroup`-equivariant averaged
Poincaré homotopy and Bott–Tu recursion `btFormAvg`, `btConstAvg`.
-/

public noncomputable section

open AffineMap Bundle Filter Function Matrix MeasureTheory Metric Module NumberField Set Topology
open PaperLib.NumberTheory.Iwasawa.VoronoiCellTorsion.PerfectFormCone
open PaperLib.NumberTheory.Iwasawa.SouleVoronoiNerve.ArchimedeanTraceCone
open PaperLib.Algebra.KTheory.BorelRegulator.BorelStableCohomology
open PaperLib.Algebra.KTheory.BorelRegulator.BottTuDescent
open PaperLib.Algebra.KTheory.BorelRegulator.BottTuForms
open PaperLib.Algebra.KTheory.BorelRegulator.CartanCoframe
open PaperLib.Algebra.KTheory.BorelRegulator.CartanPoincareGrowth
open PaperLib.Algebra.KTheory.BorelRegulator.CongruenceVoronoiBridge
open PaperLib.Algebra.KTheory.BorelRegulator.GardingDiff
open PaperLib.Algebra.KTheory.BorelRegulator.GardingEvalLift
open PaperLib.Algebra.KTheory.BorelRegulator.GardingRep
open PaperLib.Algebra.KTheory.BorelRegulator.PosDefPolar
open PaperLib.Algebra.KTheory.BorelRegulator.SymmetricConeForms
open PaperLib.Algebra.KTheory.BorelRegulator.VoronoiCechComplex
open PaperLib.Algebra.KTheory.BorelRegulator.VoronoiConvexCover
open PaperLib.Algebra.KTheory.BorelRegulator.VoronoiPartitionUnity
open PaperLib.Algebra.KTheory.GarlandSiegel.ArchimedeanProductSiegel
open PaperLib.Algebra.KTheory.GarlandSiegel.CongruenceRootLift
open PaperLib.Algebra.KTheory.VoronoiTorsion.RyshkovConeSpace
open PaperLib.Algebra.KTheory.VoronoiTorsion.VoronoiStarNerve
open TauCeti
open scoped BigOperators ContDiff ENNReal InnerProductSpace Manifold Matrix MatrixGroups
  Matrix.Norms.L2Operator NNReal NumberField Pointwise unitInterval
open scoped PaperLib.Algebra.KTheory.BorelRegulator.CongruenceVoronoiBridge
open scoped PaperLib.Algebra.KTheory.BorelRegulator.GardingRep
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.ArchimedeanProductSiegel
open scoped PaperLib.Algebra.KTheory.VoronoiTorsion.RyshkovConeSpace

attribute [local instance] Matrix.l2OpNormedAlgebraReal

namespace PaperLib.Algebra.KTheory.BorelRegulator.AvgPoincare

/-! ### 1. `CongProdGroup F₀ N` Cone Action and `piNormForm` Invariance -/

private lemma toRyshkovFamily_eq {F₀ : Type} [Field F₀] {N : ℕ}
    (H : ArchHermSpace F₀ N) (emb : F₀ →+* ℂ) :
    toRyshkovFamily H emb =
      @dite _ ((InfinitePlace.mk emb).IsReal) (Classical.propDecidable _)
        (fun hR ↦ ((H.1 ⟨InfinitePlace.mk emb, hR⟩).1).map Complex.ofReal)
        (fun hR ↦
          let w : ComplexPlace F₀ :=
            ⟨InfinitePlace.mk emb, InfinitePlace.not_isReal_iff_isComplex.mp hR⟩
          @ite _ (emb = cpxFieldHom w) (Classical.propDecidable _)
            (H.2 w).1 (((H.2 w).1).map star)) :=
  rfl

private lemma cechDiff_apply_eq {α : Type*} {r : ℕ} (a : (Fin (r + 1) → α) → ℝ)
    (S : Fin (r + 2) → α) :
    cechDiff a S = ∑ j : Fin (r + 2), (-1 : ℝ) ^ (j : ℕ) * a (S ∘ j.succAbove) :=
  rfl

section CongProdAction

variable {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ}

/-- Squared real-place norm of a level-`3` unit `u ∈ unitCongThree F₀`
(`\label{def:br-abt-act}`). -/
@[expose]
def unitScaleReal (u : unitCongThree F₀) (w : RealPlace F₀) : ℝ :=
  (realFieldHom w (algebraMap (𝓞 F₀) F₀ u.1.1)) ^ 2

/-- Squared complex-place modulus of a level-`3` unit `u ∈ unitCongThree F₀`
(`\label{def:br-abt-act}`). -/
@[expose]
def unitScaleCpx (u : unitCongThree F₀) (w : ComplexPlace F₀) : ℝ :=
  Complex.normSq (cpxFieldHom w (algebraMap (𝓞 F₀) F₀ u.1.1))

private theorem unit_alg_ne_zero (u : unitCongThree F₀) :
    algebraMap (𝓞 F₀) F₀ u.1.1 ≠ 0 := by
  intro h0
  have hu0 : (u.1 : 𝓞 F₀) = 0 :=
    (IsFractionRing.injective (𝓞 F₀) F₀) (h0.trans (map_zero _).symm)
  exact u.1.ne_zero hu0

theorem unitScaleReal_pos (u : unitCongThree F₀) (w : RealPlace F₀) :
    0 < unitScaleReal u w :=
  sq_pos_of_ne_zero (map_ne_zero_iff (realFieldHom w) (realFieldHom w).injective
    |>.mpr (unit_alg_ne_zero u))

theorem unitScaleCpx_pos (u : unitCongThree F₀) (w : ComplexPlace F₀) :
    0 < unitScaleCpx u w :=
  Complex.normSq_pos.mpr (map_ne_zero_iff (cpxFieldHom w) (cpxFieldHom w).injective
    |>.mpr (unit_alg_ne_zero u))

omit [NumberField F₀] in
@[simp]
theorem unitScaleReal_one (w : RealPlace F₀) :
    unitScaleReal (1 : unitCongThree F₀) w = 1 := by
  simp [unitScaleReal]

omit [NumberField F₀] in
@[simp]
theorem unitScaleCpx_one (w : ComplexPlace F₀) :
    unitScaleCpx (1 : unitCongThree F₀) w = 1 := by
  simp [unitScaleCpx]

omit [NumberField F₀] in
theorem unitScaleReal_mul (u₁ u₂ : unitCongThree F₀) (w : RealPlace F₀) :
    unitScaleReal (u₁ * u₂) w = unitScaleReal u₁ w * unitScaleReal u₂ w := by
  unfold unitScaleReal
  change (realFieldHom w (algebraMap (𝓞 F₀) F₀ (u₁.1.1 * u₂.1.1))) ^ 2 = _
  rw [map_mul, map_mul, mul_pow]

omit [NumberField F₀] in
theorem unitScaleCpx_mul (u₁ u₂ : unitCongThree F₀) (w : ComplexPlace F₀) :
    unitScaleCpx (u₁ * u₂) w = unitScaleCpx u₁ w * unitScaleCpx u₂ w := by
  unfold unitScaleCpx
  change Complex.normSq (cpxFieldHom w (algebraMap (𝓞 F₀) F₀ (u₁.1.1 * u₂.1.1))) = _
  rw [map_mul, map_mul, map_mul]

/-- Linear action of `CongProdGroup F₀ N` on `ArchHermSpace F₀ N` combining `archEmbed p.1` and
positive placewise unit scaling by `p.2` (`\label{def:br-abt-act}`). -/
@[expose]
def congProdHermAct (p : CongProdGroup F₀ N) :
    ArchHermSpace F₀ N →L[ℝ] ArchHermSpace F₀ N :=
  (archHermScaleCLM (unitScaleReal p.2) (unitScaleCpx p.2)).comp
    (archHermAct (archEmbed F₀ N p.1.1.1))

/-- Positive-cone restriction of `congProdHermAct` (`\label{def:br-abt-act}`). -/
@[expose]
def congProdConeAct (p : CongProdGroup F₀ N) (P : ArchPosCone F₀ N) : ArchPosCone F₀ N :=
  archConeScale (unitScaleReal p.2) (unitScaleCpx p.2)
    (unitScaleReal_pos p.2) (unitScaleCpx_pos p.2) (archConeAct (archEmbed F₀ N p.1.1.1) P)

@[simp]
theorem coe_congProdConeAct (p : CongProdGroup F₀ N) (P : ArchPosCone F₀ N) :
    (congProdConeAct p P).1 = congProdHermAct p P.1 := by
  change archHermScaleCLM (unitScaleReal p.2) (unitScaleCpx p.2)
      (archConeAct (archEmbed F₀ N p.1.1.1) P).1 =
    archHermScaleCLM (unitScaleReal p.2) (unitScaleCpx p.2)
      (archHermAct (archEmbed F₀ N p.1.1.1) P.1)
  rw [coe_archConeAct]

private theorem archHermScaleCLM_comm_archHermAct (cR : RealPlace F₀ → ℝ)
    (cC : ComplexPlace F₀ → ℝ) (g : ArchProd F₀ N) (H : ArchHermSpace F₀ N) :
    archHermAct g (archHermScaleCLM cR cC H) = archHermScaleCLM cR cC (archHermAct g H) := by
  refine Prod.ext (funext fun w ↦ Subtype.ext ?_) (funext fun w ↦ Subtype.ext ?_)
  · change (g.1 w).1 * (cR w • (H.1 w).1) * (g.1 w).1ᴴ =
      cR w • ((g.1 w).1 * (H.1 w).1 * (g.1 w).1ᴴ)
    rw [Matrix.mul_smul, Matrix.smul_mul]
  · change (g.2 w).1 * (cC w • (H.2 w).1) * (g.2 w).1ᴴ =
      cC w • ((g.2 w).1 * (H.2 w).1 * (g.2 w).1ᴴ)
    rw [Matrix.mul_smul, Matrix.smul_mul]

@[simp]
theorem congProdHermAct_one (H : ArchHermSpace F₀ N) :
    congProdHermAct (1 : CongProdGroup F₀ N) H = H := by
  unfold congProdHermAct
  have he : archEmbed F₀ N ((1 : CongProdGroup F₀ N).1.1.1) = 1 := map_one _
  rw [ContinuousLinearMap.comp_apply, he, archHermAct_one]
  exact Prod.ext (funext fun w ↦ by simp [archHermScaleCLM_fst])
    (funext fun w ↦ by simp [archHermScaleCLM_snd])

theorem congProdHermAct_mul (p q : CongProdGroup F₀ N) (H : ArchHermSpace F₀ N) :
    congProdHermAct (p * q) H = congProdHermAct p (congProdHermAct q H) := by
  unfold congProdHermAct
  simp only [ContinuousLinearMap.comp_apply]
  have h1 : archEmbed F₀ N (p * q).1.1.1 =
      archEmbed F₀ N p.1.1.1 * archEmbed F₀ N q.1.1.1 := map_mul _ _ _
  rw [h1, archHermAct_mul, archHermScaleCLM_comm_archHermAct]
  refine Prod.ext (funext fun w ↦ ?_) (funext fun w ↦ ?_)
  · simp only [archHermScaleCLM_fst, smul_smul, Prod.snd_mul, unitScaleReal_mul]
  · simp only [archHermScaleCLM_snd, smul_smul, Prod.snd_mul, unitScaleCpx_mul]

theorem congProdConeAct_mul (p q : CongProdGroup F₀ N) (P : ArchPosCone F₀ N) :
    congProdConeAct (p * q) P = congProdConeAct p (congProdConeAct q P) :=
  Subtype.ext (congProdHermAct_mul p q P.1)

/-- Exact compatibility of `archHermToRyshkov` with `congProdHermAct` and `hermDualAct`
(`\label{prop:br-abt-act}`). -/
theorem archHermToRyshkov_congProdHermAct (p : CongProdGroup F₀ N) (H : ArchHermSpace F₀ N) :
    archHermToRyshkov F₀ N (congProdHermAct p H) =
      hermDualAct F₀ (congProdToGL F₀ N p).1 (archHermToRyshkov F₀ N H) := by
  classical
  have hgl : (congProdToGL F₀ N p).1 = p.1.1.1.toGL * scalarUnitGL N p.2.1 := rfl
  have hcomm_gl : (congProdToGL F₀ N p).1 = scalarUnitGL N p.2.1 * p.1.1.1.toGL := by
    rw [hgl]; apply Units.ext
    change p.1.1.1.1 * Matrix.diagonal (fun _ ↦ (p.2.1 : 𝓞 F₀)) =
      Matrix.diagonal (fun _ ↦ (p.2.1 : 𝓞 F₀)) * p.1.1.1.1
    ext i j; simp [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]
  rw [hcomm_gl, hermDualAct_mul, ← archHermToRyshkov_archEmbed]
  set H₁ := archHermAct (archEmbed F₀ N p.1.1.1) H
  apply fromHerm_inj; funext emb
  rw [fromHerm_archHermToRyshkov, fromHerm_hermDualAct, fromHerm_archHermToRyshkov]
  dsimp only
  let φ : 𝓞 F₀ →+* ℂ := emb.comp (algebraMap (𝓞 F₀) F₀)
  have hmat : ((scalarUnitGL N p.2.1).val.map φ) = φ p.2.1.1 • (1 : Matrix (Fin N) (Fin N) ℂ) := by
    ext i j
    change φ (Matrix.diagonal (fun _ : Fin N ↦ (p.2.1 : 𝓞 F₀)) i j) = _
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  rw [hmat, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, smul_smul]
  have hnorm : star (φ p.2.1.1) * φ p.2.1.1 = ((Complex.normSq (φ p.2.1.1) : ℝ) : ℂ) := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj]
  rw [hnorm, toRyshkovFamily_eq, toRyshkovFamily_eq]
  unfold congProdHermAct
  simp only [ContinuousLinearMap.comp_apply]
  by_cases hR : (InfinitePlace.mk emb).IsReal
  · simp only [hR, ↓reduceDIte]
    let w : RealPlace F₀ := ⟨InfinitePlace.mk emb, hR⟩
    have hemb := emb_eq_realFieldHom emb hR
    have hφ : φ p.2.1.1 = (realFieldHom w (algebraMap (𝓞 F₀) F₀ p.2.1.1) : ℂ) := by
      change emb (algebraMap (𝓞 F₀) F₀ p.2.1.1) = _
      rw [hemb]; rfl
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, hφ, Complex.normSq_ofReal]
    change (((((archHermScaleCLM (unitScaleReal p.2) (unitScaleCpx p.2) H₁).1 w).1 i j) : ℝ) :
        ℂ) = _
    rw [archHermScaleCLM_fst]
    change (((unitScaleReal p.2 w * (H₁.1 w).1 i j) : ℝ) : ℂ) = _
    rw [unitScaleReal, sq]; push_cast; rfl
  · simp only [hR, ↓reduceDIte]
    let w : ComplexPlace F₀ := ⟨InfinitePlace.mk emb, InfinitePlace.not_isReal_iff_isComplex.mp hR⟩
    rcases emb_eq_cpxFieldHom_or_conj emb w.2 with hemb | hemb
    · change (if emb = cpxFieldHom w then
          ((archHermScaleCLM (unitScaleReal p.2) (unitScaleCpx p.2) H₁).2 w).1
        else ((archHermScaleCLM (unitScaleReal p.2) (unitScaleCpx p.2) H₁).2 w).1.map star) =
        ((Complex.normSq (φ p.2.1.1) : ℝ) : ℂ) •
          (if emb = cpxFieldHom w then (H₁.2 w).1 else (H₁.2 w).1.map star)
      rw [ite_eq_left hemb, ite_eq_left hemb]
      have hφ : φ p.2.1.1 = cpxFieldHom w (algebraMap (𝓞 F₀) F₀ p.2.1.1) := by
        change emb (algebraMap (𝓞 F₀) F₀ p.2.1.1) = _; rw [hemb]
      ext i j
      rw [archHermScaleCLM_snd]
      simp only [Matrix.smul_apply, smul_eq_mul, Submodule.coe_smul, hφ, unitScaleCpx]
      exact Complex.real_smul ..
    · have hne : emb ≠ cpxFieldHom w := by rw [hemb]; exact cpxFieldHom_ne_conj w
      have hnsq : Complex.normSq (φ p.2.1.1) = unitScaleCpx p.2 w := by
        change Complex.normSq (emb (algebraMap (𝓞 F₀) F₀ p.2.1.1)) = _
        rw [hemb, ComplexEmbedding.conjugate_coe_eq, Complex.normSq_conj]; rfl
      change (if emb = cpxFieldHom w then
          ((archHermScaleCLM (unitScaleReal p.2) (unitScaleCpx p.2) H₁).2 w).1
        else ((archHermScaleCLM (unitScaleReal p.2) (unitScaleCpx p.2) H₁).2 w).1.map star) =
        ((Complex.normSq (φ p.2.1.1) : ℝ) : ℂ) •
          (if emb = cpxFieldHom w then (H₁.2 w).1 else (H₁.2 w).1.map star)
      rw [ite_eq_right hne, ite_eq_right hne, hnsq, archHermScaleCLM_snd]
      ext i j
      simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Submodule.coe_smul]
      change (starRingEnd ℂ) (((unitScaleCpx p.2 w : ℝ) : ℂ) * (H₁.2 w).1 i j) = _
      rw [map_mul, Complex.conj_ofReal]; rfl

/-- Full `CongProdGroup F₀ N`-equivariance of `voronoiPoUCone` (`\label{prop:br-abt-act}`). -/
theorem voronoiPoUCone_congProd (hN : 1 ≤ N) (p : CongProdGroup F₀ N)
    (S : VoronoiFace F₀ N) (H : ArchHermSpace F₀ N) :
    voronoiPoUCone F₀ hN (p • S) (congProdHermAct p H) = voronoiPoUCone F₀ hN S H := by
  change voronoiPoU F₀ hN (p • S) (archHermToRyshkov F₀ N (congProdHermAct p H)) =
    voronoiPoU F₀ hN S (archHermToRyshkov F₀ N H)
  rw [archHermToRyshkov_congProdHermAct]
  exact voronoiPoU_smul hN p S _

/-- `piNorm` absorbs the unit-scaling factor of `congProdConeAct` (`\label{prop:br-abt-act}`). -/
theorem piNorm_congProdConeAct (hN : 1 ≤ N) (p : CongProdGroup F₀ N) (P : ArchPosCone F₀ N) :
    piNorm hN (congProdConeAct p P) =
      archConeAct (archEmbed F₀ N p.1.1.1) (piNorm hN P) := by
  unfold congProdConeAct
  rw [piNorm_archConeScale hN, piNorm_archConeAct hN]

/-- `piNormFormAmb` of any `C¹` `congElem`-invariant ambient form is automatically
`CongProdGroup F₀ N`-invariant (`\label{prop:br-abt-pinorm}`). -/
theorem piNormFormAmb_congProd_inv (hN : 1 ≤ N) {d : ℕ}
    {ωAmb : ArchHermSpace F₀ N → ArchHermSpace F₀ N [⋀^Fin d]→L[ℝ] ℝ}
    (hinv : ∀ (γ : congElem F₀ N) (P : ArchPosCone F₀ N),
      (ωAmb (archConeAct (archEmbed F₀ N γ.1.1) P).1).compContinuousLinearMap
        (archHermAct (archEmbed F₀ N γ.1.1)) = ωAmb P.1)
    (p : CongProdGroup F₀ N) (P : ArchPosCone F₀ N) :
    (piNormFormAmb ωAmb (congProdHermAct p P.1)).compContinuousLinearMap (congProdHermAct p) =
      piNormFormAmb ωAmb P.1 := by
  let g := archEmbed F₀ N p.1.1.1
  let A := congProdHermAct (F₀ := F₀) (N := N) p
  have hpi_eq : (fun x : ArchHermSpace F₀ N ↦ piNormAmb (A x)) =ᶠ[𝓝 P.1]
      fun x : ArchHermSpace F₀ N ↦ archHermAct g (piNormAmb x) :=
    Filter.eventually_of_mem ((archPosConeOpens F₀ N).isOpen.mem_nhds P.2) fun x hx ↦ by
      have h1 := congrArg Subtype.val (piNorm_congProdConeAct hN p ⟨x, hx⟩)
      simpa [A, g, coe_piNorm_eq_amb, coe_archConeAct] using h1
  have hdiff_pi : DifferentiableAt ℝ (piNormAmb (F₀ := F₀) (N := N)) P.1 :=
    (contDiffOn_piNormAmb.contDiffAt
      ((archPosConeOpens F₀ N).isOpen.mem_nhds P.2)).differentiableAt (by simp)
  have hdiff_piA : DifferentiableAt ℝ (piNormAmb (F₀ := F₀) (N := N)) (A P.1) :=
    (contDiffOn_piNormAmb.contDiffAt
      ((archPosConeOpens F₀ N).isOpen.mem_nhds (congProdConeAct p P).2)).differentiableAt (by simp)
  have hfd_comp : (fderiv ℝ (piNormAmb (F₀ := F₀) (N := N)) (A P.1)).comp A =
      (archHermAct g).comp (fderiv ℝ (piNormAmb (F₀ := F₀) (N := N)) P.1) := by
    have hL : HasFDerivAt (fun x ↦ piNormAmb (A x))
        ((fderiv ℝ (piNormAmb (F₀ := F₀) (N := N)) (A P.1)).comp A) P.1 :=
      hdiff_piA.hasFDerivAt.comp P.1 A.hasFDerivAt
    have hR : HasFDerivAt (fun x ↦ archHermAct g (piNormAmb x))
        ((archHermAct g).comp (fderiv ℝ (piNormAmb (F₀ := F₀) (N := N)) P.1)) P.1 :=
      (archHermAct g).hasFDerivAt.comp P.1 hdiff_pi.hasFDerivAt
    exact (hL.fderiv.symm.trans hpi_eq.fderiv_eq).trans hR.fderiv
  have hval_pi : piNormAmb (A P.1) = (archConeAct g (piNorm hN P)).1 := by
    have h1 := congrArg Subtype.val (piNorm_congProdConeAct hN p P)
    simpa [A, g, coe_piNorm_eq_amb] using h1
  ext v
  change ωAmb (piNormAmb (A P.1))
      (fun i ↦ fderiv ℝ (piNormAmb (F₀ := F₀) (N := N)) (A P.1) (A (v i))) =
    ωAmb (piNormAmb P.1) (fun i ↦ fderiv ℝ (piNormAmb (F₀ := F₀) (N := N)) P.1 (v i))
  rw [hval_pi]
  have hfun : (fun i ↦ fderiv ℝ (piNormAmb (F₀ := F₀) (N := N)) (A P.1) (A (v i))) =
      fun i ↦ archHermAct g (fderiv ℝ (piNormAmb (F₀ := F₀) (N := N)) P.1 (v i)) := funext fun i ↦
    congrArg (fun L : ArchHermSpace F₀ N →L[ℝ] ArchHermSpace F₀ N ↦ L (v i)) hfd_comp
  rw [hfun]
  have hi := congrArg (fun α : ArchHermSpace F₀ N [⋀^Fin d]→L[ℝ] ℝ ↦
      α (fun i ↦ fderiv ℝ (piNormAmb (F₀ := F₀) (N := N)) P.1 (v i)))
    (hinv p.1 (piNorm hN P))
  simpa [g, coe_piNorm_eq_amb, Function.comp_def] using hi

end CongProdAction

/-! ### 2. Averaged Equivariant Poincaré Homotopy and Bott–Tu Recursion -/

section AveragedPoincare

/-- Ambient dimension of `ArchHermSpace F₀ N` (`\label{def:br-abt-avg}`). -/
abbrev archHermDim (F₀ : Type) [Field F₀] (N : ℕ) : ℕ :=
  Module.finrank ℝ (ArchHermSpace F₀ N)

/-- Canonical continuous linear equivalence between `ArchHermSpace F₀ N` and
`EuclideanSpace ℝ (Fin (archHermDim F₀ N))` (`\label{def:br-abt-avg}`). -/
def archHermEquivEucl (F₀ : Type) [Field F₀] [NumberField F₀] (N : ℕ) :
    ArchHermSpace F₀ N ≃L[ℝ] EuclideanSpace ℝ (Fin (archHermDim F₀ N)) :=
  ((Module.finBasis ℝ (ArchHermSpace F₀ N)).equivFun.trans
    (EuclideanSpace.equiv (Fin (archHermDim F₀ N)) ℝ).symm.toLinearEquiv).toContinuousLinearEquiv

private theorem exists_avgRadius (F₀ : Type) [Field F₀] [NumberField F₀] (N : ℕ) :
    ∃ r : ℝ, 0 < r ∧
      (archHermEquivEucl F₀ N).symm ''
        Metric.closedBall (archHermEquivEucl F₀ N (archConeBasepoint F₀ N).1) r ⊆
          (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) := by
  let e := archHermEquivEucl F₀ N
  have hopen : IsOpen (e.symm ⁻¹' (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N))) :=
    (archPosConeOpens F₀ N).isOpen.preimage e.symm.continuous
  have hmem : e (archConeBasepoint F₀ N).1 ∈
      e.symm ⁻¹' (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) := by
    simp only [Set.mem_preimage, ContinuousLinearEquiv.symm_apply_apply]
    exact (archConeBasepoint F₀ N).2
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen _ hmem
  refine ⟨ε / 2, half_pos hε, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  exact hball (Metric.closedBall_subset_ball (half_lt_self hε) hu)

/-- Fixed strictly positive bump radius inside `archPosConeOpens F₀ N` around the basepoint
(`\label{def:br-abt-avg}`). -/
def avgRadius (F₀ : Type) [Field F₀] [NumberField F₀] (N : ℕ) : ℝ :=
  (exists_avgRadius F₀ N).choose

theorem avgRadius_pos {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ} :
    0 < avgRadius F₀ N := (exists_avgRadius F₀ N).choose_spec.1

/-- Compact averaging ball in Euclidean coordinates around `archConeBasepoint F₀ N`
(`\label{def:br-abt-avg}`). -/
@[expose]
def AvgBall (F₀ : Type) [Field F₀] [NumberField F₀] (N : ℕ) :
    Set (EuclideanSpace ℝ (Fin (archHermDim F₀ N))) :=
  Metric.closedBall (archHermEquivEucl F₀ N (archConeBasepoint F₀ N).1) (avgRadius F₀ N)

theorem avgBall_subset_cone {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ}
    {u : EuclideanSpace ℝ (Fin (archHermDim F₀ N))}
    (hu : u ∈ AvgBall F₀ N) :
    (archHermEquivEucl F₀ N).symm u ∈ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) :=
  (exists_avgRadius F₀ N).choose_spec.2 ⟨u, hu, rfl⟩

/-- Fixed smooth bump function supported in `AvgBall F₀ N` (`\label{def:br-abt-avg}`). -/
def avgBump (F₀ : Type) [Field F₀] [NumberField F₀] (N : ℕ) :
    ContDiffBump (archHermEquivEucl F₀ N (archConeBasepoint F₀ N).1) where
  rIn := avgRadius F₀ N / 2
  rOut := avgRadius F₀ N
  rIn_pos := half_pos avgRadius_pos
  rIn_lt_rOut := half_lt_self avgRadius_pos

/-- Normalized smooth probability density on `AvgBall F₀ N` (`\label{def:br-abt-avg}`). -/
@[expose]
def avgWeight (F₀ : Type) [Field F₀] [NumberField F₀] (N : ℕ) :
    EuclideanSpace ℝ (Fin (archHermDim F₀ N)) → ℝ :=
  (avgBump F₀ N).normed (volume : Measure (EuclideanSpace ℝ (Fin (archHermDim F₀ N))))

/-- Induced Lebesgue measure on the compact subtype `AvgBall F₀ N` (`\label{def:br-abt-avg}`). -/
@[expose]
def avgBallMeas (F₀ : Type) [Field F₀] [NumberField F₀] (N : ℕ) : Measure (AvgBall F₀ N) :=
  Measure.comap (Subtype.val : AvgBall F₀ N → EuclideanSpace ℝ (Fin (archHermDim F₀ N))) volume

variable {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ}

/-- Orbit-pushed averaging center `y_S(u) = congProdHermAct (faceOrbitElem S) (e⁻¹ u)`
(`\label{def:br-abt-avg}`). -/
@[expose]
def avgCenter (S : VoronoiFace F₀ N) (u : EuclideanSpace ℝ (Fin (archHermDim F₀ N))) :
    ArchHermSpace F₀ N :=
  congProdHermAct (faceOrbitElem S) ((archHermEquivEucl F₀ N).symm u)

theorem avgCenter_mem_cone (S : VoronoiFace F₀ N) {u : EuclideanSpace ℝ (Fin (archHermDim F₀ N))}
    (hu : u ∈ AvgBall F₀ N) :
    avgCenter S u ∈ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) :=
  (congProdConeAct (faceOrbitElem S) ⟨(archHermEquivEucl F₀ N).symm u, avgBall_subset_cone hu⟩).2

theorem avgCenter_smul (hN : 1 ≤ N) (p : CongProdGroup F₀ N) (S : VoronoiFace F₀ N)
    (u : EuclideanSpace ℝ (Fin (archHermDim F₀ N))) :
    avgCenter (p • S) u = congProdHermAct p (avgCenter S u) := by
  unfold avgCenter
  rw [faceOrbitElem_smul_left hN p S, congProdHermAct_mul]

/-- **Averaged Equivariant Poincaré Homotopy Operator** centered on the orbit-pushed ball of `S`
(`\label{def:br-abt-avg}`). -/
@[expose]
def poincareAvg {d : ℕ} (S : VoronoiFace F₀ N)
    (η : ArchHermSpace F₀ N → ArchHermSpace F₀ N [⋀^Fin (d + 1)]→L[ℝ] ℝ)
    (x : ArchHermSpace F₀ N) : ArchHermSpace F₀ N [⋀^Fin d]→L[ℝ] ℝ :=
  ∫ u : AvgBall F₀ N,
    avgWeight F₀ N u.1 • poincareHomotopy (avgCenter S u.1) η x ∂(avgBallMeas F₀ N)

theorem integrable_avgWeight_ball :
    Integrable (fun u : AvgBall F₀ N ↦ avgWeight F₀ N u.1) (avgBallMeas F₀ N) := by
  exact (integrableOn_iff_comap_subtypeVal measurableSet_closedBall).mp
    ((avgBump F₀ N).integrable_normed (μ := volume)).integrableOn

private theorem integral_avgWeight_ball :
    ∫ u : AvgBall F₀ N, avgWeight F₀ N u.1 ∂(avgBallMeas F₀ N) = 1 := by
  have h1 : ∫ u : AvgBall F₀ N, avgWeight F₀ N u.1 ∂(avgBallMeas F₀ N) =
      ∫ u in AvgBall F₀ N, avgWeight F₀ N u ∂volume :=
    MeasureTheory.integral_subtype_comap measurableSet_closedBall (avgWeight F₀ N)
  rw [h1]
  have h2 : ∫ u in AvgBall F₀ N, avgWeight F₀ N u ∂volume =
      ∫ u, avgWeight F₀ N u ∂volume := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu ↦ ?_
    exact image_eq_zero_of_notMem_tsupport (by
      rw [avgWeight, (avgBump F₀ N).tsupport_normed_eq]; exact hu)
  rw [h2, avgWeight]
  exact (avgBump F₀ N).integral_normed (μ := volume)

private theorem contDiffOn_poincareHomotopy_joint {d : ℕ}
    {η : ArchHermSpace F₀ N → ArchHermSpace F₀ N [⋀^Fin (d + 1)]→L[ℝ] ℝ}
    (hη : ContDiffOn ℝ 1 η (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N))) :
    ContDiffOn ℝ 1
      (fun p : ArchHermSpace F₀ N × ArchHermSpace F₀ N ↦ poincareHomotopy p.2 η p.1)
      ((archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) ×ˢ
        (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N))) := by
  let U : Set (ArchHermSpace F₀ N) := archPosConeOpens F₀ N
  have hopen : IsOpen U := (archPosConeOpens F₀ N).isOpen
  have hconv : Convex ℝ U := convex_archPosConeOpens F₀ N
  let W : Set ((ArchHermSpace F₀ N × ArchHermSpace F₀ N) × ℝ) :=
    { q | lineMap q.1.2 q.1.1 q.2 ∈ U }
  have hW_open : IsOpen W := hopen.preimage (by
    change Continuous (fun q : (ArchHermSpace F₀ N × ArchHermSpace F₀ N) × ℝ ↦
      q.2 • (q.1.1 - q.1.2) + q.1.2)
    fun_prop)
  let F : (ArchHermSpace F₀ N × ArchHermSpace F₀ N) × ℝ →
      ArchHermSpace F₀ N [⋀^Fin d]→L[ℝ] ℝ :=
    fun q ↦ (η (lineMap q.1.2 q.1.1 q.2)).curryLeft (q.1.1 - q.1.2)
  have hF_cd : ContDiffOn ℝ 1 F W := by
    have hline : ContDiff ℝ 1 (fun q : (ArchHermSpace F₀ N × ArchHermSpace F₀ N) × ℝ ↦
        lineMap q.1.2 q.1.1 q.2) := by
      change ContDiff ℝ 1 (fun q : (ArchHermSpace F₀ N × ArchHermSpace F₀ N) × ℝ ↦
        q.2 • (q.1.1 - q.1.2) + q.1.2)
      exact (contDiff_snd.smul ((contDiff_fst.comp contDiff_fst).sub
        (contDiff_snd.comp contDiff_fst))).add (contDiff_snd.comp contDiff_fst)
    have hcomp : ContDiffOn ℝ 1 (fun q ↦ η (lineMap q.1.2 q.1.1 q.2)) W :=
      hη.comp hline.contDiffOn fun _ hq ↦ hq
    exact ((ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := ArchHermSpace F₀ N) (F := ℝ)
      (n := d)).toContinuousLinearMap.contDiff.comp_contDiffOn hcomp).clm_apply
      (((contDiff_fst.comp contDiff_fst).sub (contDiff_snd.comp contDiff_fst)).contDiffOn)
  have hpow : Integrable (fun t : I ↦ (t : ℝ) ^ d) volume :=
    (continuous_subtype_val.pow d).integrable_of_hasCompactSupport (.of_compactSpace _)
  refine (contDiffOn_integral_smul_of_contDiffOn (μ := (volume : Measure I)) (U := U ×ˢ U) hpow
    continuous_subtype_val hW_open hF_cd fun p hp t ↦
      hconv.segment_subset hp.2 hp.1 (lineMap_mem_segment ℝ p.2 p.1 t.2)).congr fun p _ ↦ ?_
  rw [poincareHomotopy_apply, intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.setIntegral_congr_set Ioc_ae_eq_Icc]
  exact (MeasureTheory.integral_subtype_comap measurableSet_Icc
    (fun t : ℝ ↦ t ^ d • F (p, t))).symm

/-- `C¹` regularity of `poincareAvg S η` on `archPosConeOpens F₀ N`
(`\label{prop:br-abt-poincare}`). -/
theorem contDiffOn_poincareAvg {d : ℕ} (S : VoronoiFace F₀ N)
    {η : ArchHermSpace F₀ N → ArchHermSpace F₀ N [⋀^Fin (d + 1)]→L[ℝ] ℝ}
    (hη : ContDiffOn ℝ 1 η (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N))) :
    ContDiffOn ℝ 1 (poincareAvg S η)
      (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) := by
  have _ : CompactSpace (AvgBall F₀ N) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let U : Set (ArchHermSpace F₀ N) := archPosConeOpens F₀ N
  have hopen : IsOpen (U ×ˢ U) := (archPosConeOpens F₀ N).isOpen.prod (archPosConeOpens F₀ N).isOpen
  let ι : AvgBall F₀ N → ArchHermSpace F₀ N := fun u ↦ avgCenter S u.1
  have hι_c : Continuous ι :=
    (congProdHermAct (faceOrbitElem S)).continuous.comp
      ((archHermEquivEucl F₀ N).symm.continuous.comp continuous_subtype_val)
  exact contDiffOn_integral_smul_of_contDiffOn (μ := avgBallMeas F₀ N)
    integrable_avgWeight_ball hι_c hopen (contDiffOn_poincareHomotopy_joint hη)
    fun x hx u ↦ ⟨hx, avgCenter_mem_cone S u.2⟩

/-- Exact exterior-derivative identity `extDeriv (poincareAvg S η) x = η x` for closed `C¹` forms
(`\label{prop:br-abt-poincare}`). -/
theorem extDeriv_poincareAvg {d : ℕ} (S : VoronoiFace F₀ N)
    {η : ArchHermSpace F₀ N → ArchHermSpace F₀ N [⋀^Fin (d + 1)]→L[ℝ] ℝ}
    (hη : ContDiffOn ℝ 1 η (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)))
    (hcl : ∀ y ∈ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)), extDeriv η y = 0)
    {x : ArchHermSpace F₀ N}
    (hx : x ∈ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N))) :
    extDeriv (poincareAvg S η) x = η x := by
  have _ : CompactSpace (AvgBall F₀ N) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let U : Set (ArchHermSpace F₀ N) := archPosConeOpens F₀ N
  have hopen : IsOpen (U ×ˢ U) := (archPosConeOpens F₀ N).isOpen.prod (archPosConeOpens F₀ N).isOpen
  let ι : AvgBall F₀ N → ArchHermSpace F₀ N := fun u ↦ avgCenter S u.1
  have hι_c : Continuous ι :=
    (congProdHermAct (faceOrbitElem S)).continuous.comp
      ((archHermEquivEucl F₀ N).symm.continuous.comp continuous_subtype_val)
  have hF := contDiffOn_poincareHomotopy_joint hη
  have hfd := hasFDerivAt_integral_smul_of_contDiffOn (μ := avgBallMeas F₀ N)
    integrable_avgWeight_ball hι_c hopen hF (x₀ := x) fun u ↦ ⟨hx, avgCenter_mem_cone S u.2⟩
  have hint := integrable_smul_of_continuousOn (μ := avgBallMeas F₀ N)
    integrable_avgWeight_ball hι_c
    (ContDiffOn.fderiv_partial_of_isOpen (m := 0) (by simpa using hF) hopen).continuousOn
    (x := x) fun u ↦ ⟨hx, avgCenter_mem_cone S u.2⟩
  calc extDeriv (poincareAvg S η) x
      = ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (ArchHermSpace F₀ N) ℝ
          (∫ u : AvgBall F₀ N,
            avgWeight F₀ N u.1 • fderiv ℝ (fun z ↦ poincareHomotopy (ι u) η z) x
              ∂(avgBallMeas F₀ N)) := by
        rw [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply]
        exact congrArg _ hfd.fderiv
    _ = ∫ u : AvgBall F₀ N,
          ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (ArchHermSpace F₀ N) ℝ
            (avgWeight F₀ N u.1 • fderiv ℝ (fun z ↦ poincareHomotopy (ι u) η z) x)
            ∂(avgBallMeas F₀ N) :=
        (ContinuousLinearMap.integral_comp_comm _ hint).symm
    _ = ∫ u : AvgBall F₀ N, avgWeight F₀ N u.1 • η x ∂(avgBallMeas F₀ N) := by
        refine integral_congr_ae (.of_forall fun u ↦ ?_)
        dsimp only
        rw [map_smul]
        congr 1
        exact ((convex_archPosConeOpens F₀ N).starConvex
          (avgCenter_mem_cone S u.2)).extDeriv_poincareHomotopy
          (archPosConeOpens F₀ N).isOpen hη hcl hx
    _ = (∫ u : AvgBall F₀ N, avgWeight F₀ N u.1 ∂(avgBallMeas F₀ N)) • η x :=
        integral_smul_const _ _
    _ = η x := by rw [integral_avgWeight_ball, one_smul]

/-- Exact `CongProdGroup F₀ N`-equivariance of `poincareAvg` without Jacobians
(`\label{prop:br-abt-poincare}`). -/
theorem poincareAvg_congProd_equiv (hN : 1 ≤ N) {d : ℕ} (p : CongProdGroup F₀ N)
    (S : VoronoiFace F₀ N)
    {ω₁ ω₂ : ArchHermSpace F₀ N → ArchHermSpace F₀ N [⋀^Fin (d + 1)]→L[ℝ] ℝ}
    (hω₁ : ContDiffOn ℝ 1 ω₁ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)))
    (hrel : ∀ y ∈ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)),
      (ω₁ (congProdHermAct p y)).compContinuousLinearMap (congProdHermAct p) = ω₂ y)
    {x : ArchHermSpace F₀ N}
    (hx : x ∈ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N))) :
    (poincareAvg (p • S) ω₁ (congProdHermAct p x)).compContinuousLinearMap (congProdHermAct p) =
      poincareAvg S ω₂ x := by
  have _ : CompactSpace (AvgBall F₀ N) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let A := congProdHermAct (F₀ := F₀) (N := N) p
  let U : Set (ArchHermSpace F₀ N) := archPosConeOpens F₀ N
  have hopen : IsOpen (U ×ˢ U) := (archPosConeOpens F₀ N).isOpen.prod (archPosConeOpens F₀ N).isOpen
  let ι : AvgBall F₀ N → ArchHermSpace F₀ N := fun u ↦ avgCenter (p • S) u.1
  have hι_c : Continuous ι :=
    (congProdHermAct (faceOrbitElem (p • S))).continuous.comp
      ((archHermEquivEucl F₀ N).symm.continuous.comp continuous_subtype_val)
  have hint := integrable_smul_of_continuousOn (μ := avgBallMeas F₀ N)
    integrable_avgWeight_ball hι_c (contDiffOn_poincareHomotopy_joint hω₁).continuousOn
    (x := A x) fun u ↦ ⟨(congProdConeAct p ⟨x, hx⟩).2, avgCenter_mem_cone (p • S) u.2⟩
  rw [poincareAvg, ← ContinuousAlternatingMap.compContinuousLinearMapCLM_apply,
    ← ContinuousLinearMap.integral_comp_comm _ hint]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  dsimp only
  rw [map_smul, ContinuousAlternatingMap.compContinuousLinearMapCLM_apply]
  congr 1
  have hctr : avgCenter (p • S) u.1 = A (avgCenter S u.1) := avgCenter_smul hN p S u.1
  have hseg : segment ℝ (A (avgCenter S u.1)) (A x) ⊆ U :=
    (convex_archPosConeOpens F₀ N).segment_subset
      (hctr ▸ avgCenter_mem_cone (p • S) u.2) (congProdConeAct p ⟨x, hx⟩).2
  dsimp only [ι]
  rw [hctr, ← poincareHomotopy_pullback_apply A (hω₁.continuousOn.mono hseg)]
  exact poincareHomotopy_congr fun y hy ↦
    hrel y ((convex_archPosConeOpens F₀ N).segment_subset (avgCenter_mem_cone S u.2) hx hy)

/-- Recursive averaged Bott–Tu forms `btFormAvg ω₀ p d h S` (`p + d = m`)
(`\label{def:br-abt-btform}`). -/
@[expose]
def btFormAvg {m : ℕ}
    (ω₀ : ArchHermSpace F₀ N → ArchHermSpace F₀ N [⋀^Fin (m + 1)]→L[ℝ] ℝ)
    (p d : ℕ) (h : p + d = m)
    (S : Fin (p + 1) → VoronoiFace F₀ N) :
    ArchHermSpace F₀ N → ArchHermSpace F₀ N [⋀^Fin d]→L[ℝ] ℝ :=
  match p with
  | 0 => by
      have hd : d = m := by omega
      subst hd
      exact poincareAvg (S 0) ω₀
  | p + 1 =>
      poincareAvg (S (Fin.last (p + 1))) (cechDiffForm (btFormAvg ω₀ p (d + 1) (by omega)) S)

private lemma cechDiffForm_apply_eq {p d : ℕ}
    (β : (Fin (p + 1) → VoronoiFace F₀ N) →
      ArchHermSpace F₀ N → ArchHermSpace F₀ N [⋀^Fin d]→L[ℝ] ℝ)
    (S : Fin (p + 2) → VoronoiFace F₀ N) (x : ArchHermSpace F₀ N) :
    cechDiffForm β S x = ∑ j : Fin (p + 2), (-1 : ℝ) ^ (j : ℕ) • β (S ∘ j.succAbove) x :=
  rfl

/-- Joint `C¹`, exact `extDeriv`, and `CongProdGroup F₀ N`-equivariance properties of `btFormAvg`
(`\label{prop:br-abt-btform}`). -/
theorem btFormAvg_spec (hN : 1 ≤ N) {m : ℕ}
    {ω₀ : ArchHermSpace F₀ N → ArchHermSpace F₀ N [⋀^Fin (m + 1)]→L[ℝ] ℝ}
    (hω_cd : ContDiffOn ℝ 1 ω₀ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)))
    (hω_cl : ∀ y ∈ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)), extDeriv ω₀ y = 0)
    (hω_inv : ∀ (p : CongProdGroup F₀ N) (y : ArchHermSpace F₀ N),
      y ∈ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) →
        (ω₀ (congProdHermAct p y)).compContinuousLinearMap (congProdHermAct p) = ω₀ y) :
    ∀ (p d : ℕ) (h : p + d = m),
      (∀ S, ContDiffOn ℝ 1 (btFormAvg ω₀ p d h S)
        (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N))) ∧
      (∀ S x, x ∈ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) →
        extDeriv (btFormAvg ω₀ p d h S) x =
          match p, h with
          | 0, h0 => altDomCongr (finCongr (by omega)) (ω₀ x)
          | p' + 1, _ => cechDiffForm (btFormAvg ω₀ p' (d + 1) (by omega)) S x) ∧
      (∀ (g : CongProdGroup F₀ N) S x,
        x ∈ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) →
        (btFormAvg ω₀ p d h (fun i ↦ g • S i)
            (congProdHermAct g x)).compContinuousLinearMap (congProdHermAct g) =
          btFormAvg ω₀ p d h S x) := by
  intro p
  induction p with
  | zero =>
      intro d h
      have hd : d = m := by omega
      subst hd
      refine ⟨fun S ↦ contDiffOn_poincareAvg (S 0) hω_cd, fun S x hx ↦ ?_, fun g S x hx ↦ ?_⟩
      · have h1 := extDeriv_poincareAvg (S 0) hω_cd hω_cl hx
        ext v; exact congrArg (fun α : ArchHermSpace F₀ N [⋀^Fin (d + 1)]→L[ℝ] ℝ ↦ α v) h1
      · exact poincareAvg_congProd_equiv hN g (S 0) hω_cd (fun y hy ↦ hω_inv g y hy) hx
  | succ p ih =>
      intro d h
      obtain ⟨hcd_prev, hd_prev, heq_prev⟩ := ih (d + 1) (by omega)
      have hdiff_cd : ∀ S : Fin (p + 2) → VoronoiFace F₀ N,
          ContDiffOn ℝ 1 (cechDiffForm (btFormAvg ω₀ p (d + 1) (by omega)) S)
            (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) := fun S ↦
        ContDiffOn.sum fun j _ ↦
          (contDiffOn_const (c := (-1 : ℝ) ^ (j : ℕ))).smul (hcd_prev (S ∘ j.succAbove))
      have hdiff_cl : ∀ (S : Fin (p + 2) → VoronoiFace F₀ N) (x : ArchHermSpace F₀ N),
          x ∈ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) →
          extDeriv (cechDiffForm (btFormAvg ω₀ p (d + 1) (by omega)) S) x = 0 :=
        fun S x hx ↦ by
          rw [extDeriv_cechDiffForm hcd_prev S hx]
          cases p with
          | zero =>
              have h1 : ∀ j : Fin 2, extDeriv (btFormAvg ω₀ 0 (d + 1) (by omega)
                  (S ∘ j.succAbove)) x = altDomCongr (finCongr (by omega)) (ω₀ x) :=
                fun j ↦ hd_prev (S ∘ j.succAbove) x hx
              rw [cechDiffForm_apply_eq]; simp_rw [h1]; rw [Fin.sum_univ_two]; simp
          | succ p' =>
              have h1 : ∀ j : Fin (p' + 3),
                  extDeriv (btFormAvg ω₀ (p' + 1) (d + 1) (by omega) (S ∘ j.succAbove)) x =
                  cechDiffForm (btFormAvg ω₀ p' (d + 2) (by omega)) (S ∘ j.succAbove) x :=
                fun j ↦ hd_prev (S ∘ j.succAbove) x hx
              rw [cechDiffForm_apply_eq]; simp_rw [h1]; exact cechDiffForm_cechDiffForm _ S x
      refine ⟨fun S ↦ contDiffOn_poincareAvg _ (hdiff_cd S),
        fun S x hx ↦ extDeriv_poincareAvg _ (hdiff_cd S) (hdiff_cl S) hx,
        fun g S x hx ↦ ?_⟩
      refine poincareAvg_congProd_equiv hN g (S (Fin.last (p + 1))) (hdiff_cd _)
        (fun y hy ↦ ?_) hx
      rw [cechDiffForm_apply_eq, cechDiffForm_apply_eq]
      rw [← ContinuousAlternatingMap.compContinuousLinearMapCLM_apply, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, ContinuousAlternatingMap.compContinuousLinearMapCLM_apply]
      congr 1
      exact heq_prev g (S ∘ j.succAbove) y hy

/-- Top Čech coboundary scalar functional `btConstAvg ω₀ T` (`\label{def:br-abt-const}`). -/
@[expose]
def btConstAvg {m : ℕ}
    (ω₀ : ArchHermSpace F₀ N → ArchHermSpace F₀ N [⋀^Fin (m + 1)]→L[ℝ] ℝ)
    (T : Fin (m + 2) → VoronoiFace F₀ N) : ℝ :=
  cechDiffForm (btFormAvg ω₀ m 0 (Nat.add_zero m)) T (archConeBasepoint F₀ N).1 0

/-- Constancy of `cechDiffForm (btFormAvg ω₀ m 0 _) T` on `archPosConeOpens F₀ N`
(`\label{prop:br-abt-const}`). -/
theorem cechDiffForm_btFormAvg_top_const (hN : 1 ≤ N) {m : ℕ}
    {ω₀ : ArchHermSpace F₀ N → ArchHermSpace F₀ N [⋀^Fin (m + 1)]→L[ℝ] ℝ}
    (hω_cd : ContDiffOn ℝ 1 ω₀ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)))
    (hω_cl : ∀ y ∈ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)), extDeriv ω₀ y = 0)
    (hω_inv : ∀ (p : CongProdGroup F₀ N) (y : ArchHermSpace F₀ N),
      y ∈ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) →
        (ω₀ (congProdHermAct p y)).compContinuousLinearMap (congProdHermAct p) = ω₀ y)
    (T : Fin (m + 2) → VoronoiFace F₀ N) (P : ArchPosCone F₀ N) :
    cechDiffForm (btFormAvg ω₀ m 0 (Nat.add_zero m)) T P.1 =
      ContinuousAlternatingMap.constOfIsEmpty ℝ (ArchHermSpace F₀ N) (Fin 0)
        (btConstAvg ω₀ T) := by
  obtain ⟨hcd_m, hd_m, _⟩ := btFormAvg_spec hN hω_cd hω_cl hω_inv m 0 (Nat.add_zero m)
  let F : ArchHermSpace F₀ N → ArchHermSpace F₀ N [⋀^Fin 0]→L[ℝ] ℝ :=
    cechDiffForm (btFormAvg ω₀ m 0 (Nat.add_zero m)) T
  have hF_cd : ContDiffOn ℝ 1 F (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) :=
    ContDiffOn.sum fun j _ ↦
      (contDiffOn_const (c := (-1 : ℝ) ^ (j : ℕ))).smul (hcd_m (T ∘ j.succAbove))
  have hF_fd0 : ∀ y ∈ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)),
      fderivWithin ℝ F (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) y = 0 := fun y hy ↦ by
    rw [fderivWithin_of_isOpen (archPosConeOpens F₀ N).isOpen hy]
    have hed0 : extDeriv F y = 0 := by
      rw [extDeriv_cechDiffForm hcd_m T hy]
      cases m with
      | zero =>
          have h1 : ∀ j : Fin 2, extDeriv (btFormAvg ω₀ 0 0 (Nat.add_zero 0)
              (T ∘ j.succAbove)) y = altDomCongr (finCongr rfl) (ω₀ y) :=
            fun j ↦ hd_m (T ∘ j.succAbove) y hy
          rw [cechDiffForm_apply_eq]; simp_rw [h1]; rw [Fin.sum_univ_two]; simp
      | succ m' =>
          have h1 : ∀ j : Fin (m' + 3),
              extDeriv (btFormAvg ω₀ (m' + 1) 0 (Nat.add_zero (m' + 1)) (T ∘ j.succAbove)) y =
              cechDiffForm (btFormAvg ω₀ m' 1 (by omega)) (T ∘ j.succAbove) y :=
            fun j ↦ hd_m (T ∘ j.succAbove) y hy
          rw [cechDiffForm_apply_eq]; simp_rw [h1]; exact cechDiffForm_cechDiffForm _ T y
    refine ContinuousLinearMap.ext fun v ↦ ContinuousAlternatingMap.ext fun u ↦ ?_
    have h0 := congrArg (fun α : ArchHermSpace F₀ N [⋀^Fin 1]→L[ℝ] ℝ ↦ α ![v]) hed0
    rw [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_one] at h0
    simp only [Fin.val_zero, pow_zero, one_zsmul, Matrix.cons_val_zero] at h0
    have hu : (Fin.removeNth (0 : Fin 1) ![v]) = u := funext fun i ↦ Fin.elim0 i
    rw [hu] at h0
    exact h0
  have hconst := (convex_archPosConeOpens F₀ N).is_const_of_fderivWithin_eq_zero
    (hF_cd.differentiableOn one_ne_zero) hF_fd0 (archConeBasepoint F₀ N).2 P.2
  ext u
  have hu : u = 0 := funext fun i ↦ Fin.elim0 i
  rw [ContinuousAlternatingMap.constOfIsEmpty_apply, hu]
  exact congrArg (fun α : ArchHermSpace F₀ N [⋀^Fin 0]→L[ℝ] ℝ ↦ α 0) hconst.symm

/-- Exact `CongProdGroup F₀ N`-invariance of `btConstAvg` (`\label{prop:br-abt-const}`). -/
theorem btConstAvg_congProd_inv (hN : 1 ≤ N) {m : ℕ}
    {ω₀ : ArchHermSpace F₀ N → ArchHermSpace F₀ N [⋀^Fin (m + 1)]→L[ℝ] ℝ}
    (hω_cd : ContDiffOn ℝ 1 ω₀ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)))
    (hω_cl : ∀ y ∈ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)), extDeriv ω₀ y = 0)
    (hω_inv : ∀ (p : CongProdGroup F₀ N) (y : ArchHermSpace F₀ N),
      y ∈ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) →
        (ω₀ (congProdHermAct p y)).compContinuousLinearMap (congProdHermAct p) = ω₀ y)
    (g : CongProdGroup F₀ N) (T : Fin (m + 2) → VoronoiFace F₀ N) :
    btConstAvg ω₀ (fun i ↦ g • T i) = btConstAvg ω₀ T := by
  obtain ⟨_, _, heq_m⟩ := btFormAvg_spec hN hω_cd hω_cl hω_inv m 0 (Nat.add_zero m)
  have hc := congrArg (fun α : ArchHermSpace F₀ N [⋀^Fin 0]→L[ℝ] ℝ ↦ α 0)
    (cechDiffForm_btFormAvg_top_const hN hω_cd hω_cl hω_inv (fun i ↦ g • T i)
      (congProdConeAct g (archConeBasepoint F₀ N)))
  rw [ContinuousAlternatingMap.constOfIsEmpty_apply] at hc
  rw [← hc]
  unfold btConstAvg
  rw [cechDiffForm_apply_eq, cechDiffForm_apply_eq]
  simp only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  rw [coe_congProdConeAct]
  have h1 := congrArg (fun α : ArchHermSpace F₀ N [⋀^Fin 0]→L[ℝ] ℝ ↦ α 0)
    (heq_m g (T ∘ j.succAbove) (archConeBasepoint F₀ N).1 (archConeBasepoint F₀ N).2)
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    show (⇑(congProdHermAct g) ∘ (0 : Fin 0 → ArchHermSpace F₀ N)) = 0 from
      funext fun i ↦ Fin.elim0 i] at h1
  exact h1

/-- `btConstAvg ω₀` is a Čech cocycle (`\label{prop:br-abt-const}`). -/
theorem cechDiff_btConstAvg {m : ℕ}
    (ω₀ : ArchHermSpace F₀ N → ArchHermSpace F₀ N [⋀^Fin (m + 1)]→L[ℝ] ℝ) :
    cechDiff (btConstAvg ω₀) = 0 := by
  funext U
  have h0 := congrArg (fun α : ArchHermSpace F₀ N [⋀^Fin 0]→L[ℝ] ℝ ↦ α 0)
    (cechDiffForm_cechDiffForm (btFormAvg ω₀ m 0 (Nat.add_zero m)) U (archConeBasepoint F₀ N).1)
  simpa [cechDiff_apply_eq, btConstAvg, cechDiffForm_apply_eq] using h0

end AveragedPoincare


/-! ### 3. Ground Realization over `ℚ` at Rank `12` -/

/-- Ground witness over `ℚ` at rank `12` exercising `avgRadius_pos` and
`cechDiff_btConstAvg` (`\label{prop:br-ap-ground}`). -/
theorem ground_avg_poincare (φ : InvCartanForm ℚ 12 2) :
    0 < avgRadius ℚ 12 ∧
      cechDiff (btConstAvg (piNormFormAmb (invSmoothFormAmb φ))) = 0 :=
  ⟨avgRadius_pos, cechDiff_btConstAvg _⟩

end PaperLib.Algebra.KTheory.BorelRegulator.AvgPoincare

end
