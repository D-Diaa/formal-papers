/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.WeightedBanach.Bergman
public import PaperLib.Analysis.UnconditionalBasisRigidity.PolydiscHardy

import PaperLib.Analysis.UnconditionalBasisRigidity.PolydiscHardyCore
import PaperLib.Analysis.UnconditionalBasisRigidity.PolydiscTensor
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.Analysis.Complex.UniformLimit

/-!
# Unit-Disc Hardy Spaces $H^p(\mathbb{D})$ ($0 < p < \infty$), Möbius Kernels, and Montel Families

This module provides the one-dimensional Hardy space `Complex.UnitDiscHardySpace p` for all
`0 < p < \infty`, sharp interior point-evaluation and Cauchy derivative bounds valid across all
`0 < p < \infty`, unit-ball Möbius test kernels, and Montel's normal-families compactness theorem
on `Metric.ball (0 : ℂ) 1` together with Fatou/uniform closure across $H^\infty$, $A^{-\alpha}$,
$A_\alpha^p$, and $H^p$:

1. **Unit-disc Hardy spaces `Complex.UnitDiscHardySpace p`**: wraps `PolydiscHardy p 1` with
   `FunLike`, `@[ext]`, `AddCommGroup`, `Module ℂ`, `Norm`, `UniformSpace`, `IsUniformAddGroup`,
   `ContinuousAdd`, `ContinuousSMul ℂ`, `T2Space`, `Bornology`, unit-norm analytic monomials
   `UnitDiscHardySpace.monomial`, and nontriviality `UnitDiscHardySpace.instNontrivial`.
2. **Interior evaluation and derivative bounds for all `0 < p < \infty`**: proves
   `UnitDiscHardySpace.norm_eval_rpow_le_poisson`
   (`‖f z‖ ^ p ≤ ((1 + ‖z‖) / (1 - ‖z‖)) * ‖f‖ ^ p`),
   `UnitDiscHardySpace.norm_eval_le`
   (`‖f z‖ ≤ 4 ^ (1 / p) * ‖f‖ * (1 - ‖z‖ ^ 2) ^ (-(1 / p))`),
   `UnitDiscHardySpace.exists_norm_eval_le_on_compact`, and
   `UnitDiscHardySpace.norm_iteratedDeriv_le`.
3. **Hardy Möbius test functions**: constructs `UnitDiscHardySpace.kernelMoebiusPow hp k ha`
   representing $f_a(z) \sigma_a(z)^k = ((1 - |a|^2)/(1 - \bar{a}z)^2)^{1/p} \sigma_a(z)^k$
   with `‖UnitDiscHardySpace.kernelMoebiusPow hp k ha‖ ≤ 1`.
4. **Montel's normal-families theorem and space closure**: proves
   `Complex.exists_tendstoLocallyUniformlyOn_of_compact_bound` (every sequence of holomorphic
   functions on `Metric.ball (0 : ℂ) 1` uniformly bounded on compact subsets admits a subsequence
   converging locally uniformly on `Metric.ball (0 : ℂ) 1` to a holomorphic limit), together with
   locally uniform convergence to `0` of Möbius kernels
   (`tendstoLocallyUniformlyOn_diskKernelMoebiusPow_zero`), pointwise convergence from
   `DiskWeightedBanachSpace` convergence, and closed-ball closure under locally uniform convergence
   for `DiskHInftySpace`, `DiskGrowthSpace`, `NormalizedWeightedBergmanSpace`, and
   `UnitDiscHardySpace`.
-/

@[expose] public section

noncomputable section

open BoundedContinuousFunction Filter MeasureTheory Metric Set Topology
open scoped ENNReal Real Uniformity

namespace Complex

private lemma mem_unitPolydisc_finOne_iff {z : ℂ} :
    (fun _ : Fin 1 ↦ z) ∈ unitPolydisc 1 ↔ z ∈ ball (0 : ℂ) 1 := by
  simp [mem_unitPolydisc_iff]

private lemma integral_polydiscTorusMeasure_finOne {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {g : (Fin 1 → AddCircle (1 : ℝ)) → E}
    (hg : Integrable g (polydiscTorusMeasure 1)) :
    ∫ θ, g θ ∂(polydiscTorusMeasure 1) =
      ∫ ψ : AddCircle (1 : ℝ), g (fun _ ↦ ψ) ∂PolydiscHardyCore.unitCircleMeasure := by
  rw [PolydiscHardy.integral_polydiscTorusMeasure_succ hg]
  have hint_eq :
      (∫ t in (0 : ℝ)..1,
        ∫ θ', g (Fin.cons (t : AddCircle (1 : ℝ)) θ') ∂(polydiscTorusMeasure 0)) =
      ∫ t in (0 : ℝ)..1, g (fun _ : Fin 1 ↦ (t : AddCircle (1 : ℝ))) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [PolydiscHardy.integral_polydiscTorusMeasure_zero]
    congr 1
    ext i
    fin_cases i
    rfl
  rw [hint_eq]
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  change (∫ t in (0 : ℝ)..1, g (fun _ ↦ ((t : ℝ) : AddCircle (1 : ℝ)))) =
    ∫ ψ : AddCircle (1 : ℝ), g (fun _ ↦ ψ) ∂(@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩)
  rw [AddCircle.integral_haarAddCircle, inv_one, one_smul]
  simpa only [zero_add] using
    (AddCircle.intervalIntegral_preimage (T := (1 : ℝ)) 0
      (fun ψ : AddCircle (1 : ℝ) ↦ g (fun _ ↦ ψ)))

/-! ### Section 1: Unit-Disc Hardy Space `Complex.UnitDiscHardySpace` -/

/-- The unit-disc analytic Hardy space $H^p(\mathbb{D})$ ($0 < p < \infty$), wrapped over
`PolydiscHardy p 1` with complex evaluation `f z = f.toPolydisc (fun _ ↦ z)`. -/
structure UnitDiscHardySpace (p : ℝ) [Fact (0 < p)] where
  /-- The underlying `1`-dimensional polydisc Hardy function. -/
  toPolydisc : PolydiscHardy p 1

namespace UnitDiscHardySpace

instance instFunLike {p : ℝ} [Fact (0 < p)] : FunLike (UnitDiscHardySpace p) ℂ ℂ where
  coe f z := f.toPolydisc (fun _ ↦ z)
  coe_injective f g h := by
    rcases f with ⟨f⟩
    rcases g with ⟨g⟩
    congr 1
    exact PolydiscHardy.ext fun z _ ↦ by
      have hz0 : z = fun _ : Fin 1 ↦ z 0 := by
        ext i; fin_cases i; rfl
      rw [hz0]
      exact congrFun h (z 0)

section Constructors

/-- Construct an element of `UnitDiscHardySpace p` from a holomorphic function on
`Metric.ball (0 : ℂ) 1` with uniformly bounded radial $L^p$ means over `[0, 1)`. -/
def mkOfDifferentiableOn (p : ℝ) [Fact (0 < p)] (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hb : ∃ M : ℝ, ∀ r : ℝ, r ∈ Set.Ico (0 : ℝ) 1 →
      ∫ ψ : AddCircle (1 : ℝ),
        ‖f ((r : ℂ) * PolydiscHardyCore.circleChar ψ)‖ ^ p
          ∂PolydiscHardyCore.unitCircleMeasure ≤ M) :
    UnitDiscHardySpace p where
  toPolydisc := PolydiscHardy.mkOfDifferentiableOn (fun z : Fin 1 → ℂ ↦ f (z 0))
    (hf.comp (differentiable_apply 0).differentiableOn
      fun _ hz ↦ mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp hz 0))
    ((satisfiesPolydiscHardyBound_iff p 1 _).mpr <| by
      rcases hb with ⟨M, hM⟩
      refine ⟨max M 0, fun r hr ↦ ?_⟩
      have hr0 : r 0 ∈ Set.Ico (0 : ℝ) 1 := hr 0
      have hcont_g : Continuous (fun θ : Fin 1 → AddCircle (1 : ℝ) ↦
          ‖f (polydiscRadialPoint r θ 0)‖ ^ p) := by
        have hp : 0 < p := Fact.out
        refine ((hf.continuousOn.comp_continuous
          ((continuous_apply 0).comp (continuous_polydiscRadialPoint r))
          fun θ ↦ ?_).norm).rpow_const fun _ ↦ Or.inr hp.le
        have hmem := mem_unitPolydisc_iff.mp (polydiscRadialPoint_mem_unitPolydisc hr θ) 0
        simpa [mem_ball_zero_iff] using hmem
      have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
      have hint_g : Integrable (fun θ : Fin 1 → AddCircle (1 : ℝ) ↦
          ‖f (polydiscRadialPoint r θ 0)‖ ^ p)
          (polydiscTorusMeasure 1) :=
        hcont_g.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [polydiscRadialMean_def, integral_polydiscTorusMeasure_finOne hint_g]
      have hpt_eq : (fun ψ : AddCircle (1 : ℝ) ↦
          ‖f (polydiscRadialPoint r (fun _ ↦ ψ) 0)‖ ^ p) =
          fun ψ : AddCircle (1 : ℝ) ↦
            ‖f ((r 0 : ℂ) * PolydiscHardyCore.circleChar ψ)‖ ^ p := by
        ext ψ
        simp [polydiscRadialPoint_apply, PolydiscHardyCore.circleChar_def]
      rw [hpt_eq]
      exact (hM (r 0) hr0).trans (le_max_left M 0))

@[simp]
theorem mkOfDifferentiableOn_apply_of_mem (p : ℝ) [Fact (0 < p)] (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hb : ∃ M : ℝ, ∀ r : ℝ, r ∈ Set.Ico (0 : ℝ) 1 →
      ∫ ψ : AddCircle (1 : ℝ),
        ‖f ((r : ℂ) * PolydiscHardyCore.circleChar ψ)‖ ^ p
          ∂PolydiscHardyCore.unitCircleMeasure ≤ M)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    mkOfDifferentiableOn p f hf hb z = f z := by
  change PolydiscHardy.mkOfDifferentiableOn _ _ _ (fun _ : Fin 1 ↦ z) = f z
  rw [PolydiscHardy.mkOfDifferentiableOn_apply_of_mem _ _ (mem_unitPolydisc_finOne_iff.mpr hz)]

end Constructors

section Basic

variable {p : ℝ} [Fact (0 < p)]

@[ext]
theorem ext {f g : UnitDiscHardySpace p} (h : ∀ z ∈ ball (0 : ℂ) 1, f z = g z) : f = g := by
  rcases f with ⟨f⟩
  rcases g with ⟨g⟩
  congr 1
  refine PolydiscHardy.ext fun z hz ↦ ?_
  have hz0 : z = fun _ : Fin 1 ↦ z 0 := by
    ext i; fin_cases i; rfl
  rw [hz0]
  exact h (z 0) (mem_unitPolydisc_finOne_iff.mp (hz0 ▸ hz))

@[simp]
theorem toPolydisc_apply (f : UnitDiscHardySpace p) (z : ℂ) :
    f.toPolydisc (fun _ ↦ z) = f z := rfl

theorem eq_zero_of_notMem (f : UnitDiscHardySpace p) {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    f z = 0 :=
  f.toPolydisc.eq_zero_of_notMem (mt mem_unitPolydisc_finOne_iff.mp hz)

theorem differentiableOn (f : UnitDiscHardySpace p) : DifferentiableOn ℂ f (ball (0 : ℂ) 1) := by
  have hcomp : (⇑f) = ⇑f.toPolydisc ∘ (fun z : ℂ ↦ (fun _ : Fin 1 ↦ z)) := rfl
  rw [hcomp]
  exact f.toPolydisc.differentiableOn.comp
    (differentiable_pi.mpr fun _ ↦ differentiable_id).differentiableOn
    fun _ hz ↦ mem_unitPolydisc_finOne_iff.mpr hz

theorem continuousOn (f : UnitDiscHardySpace p) : ContinuousOn f (ball (0 : ℂ) 1) :=
  f.differentiableOn.continuousOn

instance instZero : Zero (UnitDiscHardySpace p) := ⟨⟨0⟩⟩

instance instAdd : Add (UnitDiscHardySpace p) := ⟨fun f g ↦ ⟨f.toPolydisc + g.toPolydisc⟩⟩

instance instNeg : Neg (UnitDiscHardySpace p) := ⟨fun f ↦ ⟨-f.toPolydisc⟩⟩

instance instSMulComplex : SMul ℂ (UnitDiscHardySpace p) := ⟨fun c f ↦ ⟨c • f.toPolydisc⟩⟩

instance instSMulReal : SMul ℝ (UnitDiscHardySpace p) := ⟨fun r f ↦ ⟨r • f.toPolydisc⟩⟩

@[simp, grind =]
theorem zero_apply (z : ℂ) : (0 : UnitDiscHardySpace p) z = 0 := rfl

@[simp, grind =]
theorem add_apply (f g : UnitDiscHardySpace p) (z : ℂ) : (f + g) z = f z + g z := rfl

@[simp, grind =]
theorem neg_apply (f : UnitDiscHardySpace p) (z : ℂ) : (-f) z = -f z := rfl

@[simp, grind =]
theorem smul_apply (c : ℂ) (f : UnitDiscHardySpace p) (z : ℂ) : (c • f) z = c * f z := rfl

instance instAddCommGroup : AddCommGroup (UnitDiscHardySpace p) where
  zero := 0
  add := (· + ·)
  neg := (- ·)
  sub f g := ⟨f.toPolydisc - g.toPolydisc⟩
  add_assoc a b c := DFunLike.ext _ _ fun z ↦ _root_.add_assoc (a z) (b z) (c z)
  zero_add a := DFunLike.ext _ _ fun z ↦ _root_.zero_add (a z)
  add_zero a := DFunLike.ext _ _ fun z ↦ _root_.add_zero (a z)
  neg_add_cancel a := DFunLike.ext _ _ fun z ↦ _root_.neg_add_cancel (a z)
  add_comm a b := DFunLike.ext _ _ fun z ↦ _root_.add_comm (a z) (b z)
  sub_eq_add_neg a b := DFunLike.ext _ _ fun z ↦ _root_.sub_eq_add_neg (a z) (b z)
  nsmul := nsmulRec
  zsmul := zsmulRec

@[simp, grind =]
theorem sub_apply (f g : UnitDiscHardySpace p) (z : ℂ) : (f - g) z = f z - g z := rfl

instance instModuleComplex : Module ℂ (UnitDiscHardySpace p) where
  one_smul f := DFunLike.ext _ _ fun z ↦ _root_.one_smul ℂ (f z)
  mul_smul a b f := DFunLike.ext _ _ fun z ↦ mul_smul a b (f z)
  smul_zero a := DFunLike.ext _ _ fun _ ↦ by simp
  smul_add a f g := DFunLike.ext _ _ fun z ↦ _root_.smul_add a (f z) (g z)
  add_smul a b f := DFunLike.ext _ _ fun z ↦ _root_.add_smul a b (f z)
  zero_smul f := DFunLike.ext _ _ fun z ↦ _root_.zero_smul ℂ (f z)

noncomputable instance instNorm : Norm (UnitDiscHardySpace p) where
  norm f := ‖f.toPolydisc‖

theorem norm_def (f : UnitDiscHardySpace p) : ‖f‖ = ‖f.toPolydisc‖ := rfl

theorem norm_nonneg (f : UnitDiscHardySpace p) : 0 ≤ ‖f‖ :=
  PolydiscHardy.norm_nonneg f.toPolydisc

@[simp]
theorem norm_zero : ‖(0 : UnitDiscHardySpace p)‖ = 0 :=
  PolydiscHardy.norm_zero

theorem norm_eq_zero {f : UnitDiscHardySpace p} : ‖f‖ = 0 ↔ f = 0 := by
  rw [norm_def, PolydiscHardy.norm_eq_zero]
  exact ⟨fun h ↦ by rcases f with ⟨f⟩; congr 1, fun h ↦ by subst h; rfl⟩

@[simp]
theorem norm_smul (c : ℂ) (f : UnitDiscHardySpace p) : ‖c • f‖ = ‖c‖ * ‖f‖ :=
  PolydiscHardy.norm_smul c f.toPolydisc

@[simp]
theorem norm_neg (f : UnitDiscHardySpace p) : ‖-f‖ = ‖f‖ :=
  PolydiscHardy.norm_neg f.toPolydisc

theorem norm_add_le_general (f g : UnitDiscHardySpace p) :
    ‖f + g‖ ≤ max 2 ((2 : ℝ) ^ (1 / p - 1)) * (‖f‖ + ‖g‖) :=
  PolydiscHardy.norm_add_le_general f.toPolydisc g.toPolydisc

noncomputable instance instUniformSpace : UniformSpace (UnitDiscHardySpace p) :=
  UniformSpace.comap UnitDiscHardySpace.toPolydisc inferInstance

private theorem isUniformInducing_toPolydisc :
    IsUniformInducing (UnitDiscHardySpace.toPolydisc (p := p)) :=
  ⟨rfl⟩

theorem uniformity_hasBasis :
    (𝓤 (UnitDiscHardySpace p)).HasBasis (fun ε : ℝ ↦ 0 < ε)
      (fun ε ↦ {x : UnitDiscHardySpace p × UnitDiscHardySpace p | ‖x.1 - x.2‖ < ε}) :=
  (PolydiscHardy.uniformity_hasBasis (p := p) (d := 1)).comap
    (Prod.map UnitDiscHardySpace.toPolydisc UnitDiscHardySpace.toPolydisc)

theorem nhds_hasBasis (f : UnitDiscHardySpace p) :
    (𝓝 f).HasBasis (fun ε : ℝ ↦ 0 < ε) (fun ε ↦ {g : UnitDiscHardySpace p | ‖f - g‖ < ε}) := by
  rw [nhds_eq_comap_uniformity]
  exact uniformity_hasBasis.comap (Prod.mk f)

instance instIsUniformAddGroup : IsUniformAddGroup (UnitDiscHardySpace p) where
  uniformContinuous_sub := by
    rw [isUniformInducing_toPolydisc.uniformContinuous_iff]
    exact uniformContinuous_sub.comp (isUniformInducing_toPolydisc.uniformContinuous.prodMap
      isUniformInducing_toPolydisc.uniformContinuous)

instance instContinuousAdd : ContinuousAdd (UnitDiscHardySpace p) :=
  ⟨uniformContinuous_add.continuous⟩

instance instContinuousSMulComplex : ContinuousSMul ℂ (UnitDiscHardySpace p) where
  continuous_smul := by
    rw [isUniformInducing_toPolydisc.isInducing.continuous_iff]
    exact continuous_smul.comp (continuous_fst.prodMk
      (isUniformInducing_toPolydisc.uniformContinuous.continuous.comp continuous_snd))

instance instT2Space : T2Space (UnitDiscHardySpace p) :=
  ({ toIsInducing := ⟨rfl⟩
     injective := fun f g h ↦ by rcases f with ⟨f⟩; rcases g with ⟨g⟩; congr 1 } :
    Topology.IsEmbedding (UnitDiscHardySpace.toPolydisc (p := p))).t2Space

noncomputable instance instBornology : Bornology (UnitDiscHardySpace p) :=
  Bornology.induced UnitDiscHardySpace.toPolydisc

theorem isBounded_iff {s : Set (UnitDiscHardySpace p)} :
    Bornology.IsBounded s ↔ ∃ C : ℝ, ∀ f ∈ s, ∀ g ∈ s, ‖f - g‖ ≤ C := by
  rw [Bornology.isBounded_induced, PolydiscHardy.isBounded_iff]
  simp only [Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  rfl

theorem exists_norm_le_of_isBounded {s : Set (UnitDiscHardySpace p)} (hs : Bornology.IsBounded s) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ f ∈ s, ‖f‖ ≤ M := by
  rcases isBounded_iff.mp hs with ⟨C, hC⟩
  rcases s.eq_empty_or_nonempty with rfl | ⟨f₀, hf₀⟩
  · exact ⟨0, le_rfl, fun _ h ↦ h.elim⟩
  set K : ℝ := max 2 ((2 : ℝ) ^ (1 / p - 1))
  have hK : 0 ≤ K := le_trans zero_le_two (le_max_left _ _)
  refine ⟨K * (C + ‖f₀‖), mul_nonneg hK (add_nonneg (by simpa using hC f₀ hf₀ f₀ hf₀)
    (norm_nonneg f₀)), fun f hf ↦ ?_⟩
  have htri : ‖f‖ ≤ K * (‖f - f₀‖ + ‖f₀‖) := by
    have heq : f = (f - f₀) + f₀ := by abel
    conv_lhs => rw [heq]
    exact norm_add_le_general (f - f₀) f₀
  exact htri.trans (mul_le_mul_of_nonneg_left (by linarith [hC f hf f₀ hf₀]) hK)

end Basic

section Monomials

/-- The analytic monomial $z \mapsto z^m$ in `UnitDiscHardySpace p`. -/
def monomial (p : ℝ) [Fact (0 < p)] (m : ℕ) : UnitDiscHardySpace p where
  toPolydisc := PolydiscHardy.monomial p 1 (fun _ ↦ m)

@[simp]
theorem monomial_apply_of_mem (p : ℝ) [Fact (0 < p)] (m : ℕ)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    monomial p m z = z ^ m := by
  change PolydiscHardy.monomial p 1 (fun _ ↦ m) (fun _ ↦ z) = z ^ m
  rw [PolydiscHardy.monomial_apply_of_mem _ (mem_unitPolydisc_finOne_iff.mpr hz)]
  simp

@[simp]
theorem monomial_apply_of_notMem (p : ℝ) [Fact (0 < p)] (m : ℕ)
    {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    monomial p m z = 0 :=
  (monomial p m).eq_zero_of_notMem hz

@[simp]
theorem norm_monomial (p : ℝ) [Fact (0 < p)] (m : ℕ) : ‖monomial p m‖ = 1 :=
  PolydiscHardy.norm_monomial p 1 (fun _ ↦ m)

instance instNontrivial (p : ℝ) [Fact (0 < p)] : Nontrivial (UnitDiscHardySpace p) :=
  ⟨⟨monomial p 0, 0, fun h ↦ one_ne_zero <| by
    have hnorm := congrArg norm h
    simpa only [norm_monomial, norm_zero] using hnorm⟩⟩

end Monomials

/-! ### Section 2: Point-Evaluation, Cauchy Derivative Bounds, and Möbius Kernels -/

section PointwiseAndKernels

private lemma radial_mul_circleChar_mem_ball {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (ψ : AddCircle (1 : ℝ)) :
    (r : ℂ) * PolydiscHardyCore.circleChar ψ ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
    PolydiscHardyCore.norm_circleChar, mul_one]
  exact hr1

/-- Sharp Poisson point-evaluation bound `‖f z‖ ^ p ≤ ((1 + ‖z‖) / (1 - ‖z‖)) * ‖f‖ ^ p`
valid for all `0 < p < ∞` and `f : UnitDiscHardySpace p` on `Metric.ball (0 : ℂ) 1`. -/
theorem norm_eval_rpow_le_poisson {p : ℝ} (hp : 0 < p) [Fact (0 < p)]
    (f : UnitDiscHardySpace p) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖f z‖ ^ p ≤ ((1 + ‖z‖) / (1 - ‖z‖)) * ‖f‖ ^ p := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hstep : ∀ s : ℝ, ‖z‖ < s → s < 1 →
      ‖f z‖ ^ p ≤ ((1 + ‖z‖ / s) / (1 - ‖z‖ / s)) * ‖f‖ ^ p := fun s hzs hs1 ↦ by
    have hs0 : 0 < s := (_root_.norm_nonneg z).trans_lt hzs
    let F : ℂ → ℂ := fun w ↦ f.toPolydisc (fun _ ↦ (s : ℂ) * w)
    have hF_diff : DifferentiableOn ℂ F (ball (0 : ℂ) s⁻¹) := by
      have hcomp : F = f.toPolydisc ∘ (fun w : ℂ ↦ (fun _ : Fin 1 ↦ (s : ℂ) * w)) := rfl
      rw [hcomp]
      have hlin : Differentiable ℂ (fun w : ℂ ↦ (fun _ : Fin 1 ↦ (s : ℂ) * w)) :=
        differentiable_pi.mpr fun _ ↦ (differentiable_const _).mul differentiable_id
      refine f.toPolydisc.differentiableOn.comp hlin.differentiableOn fun w hw ↦
        mem_unitPolydisc_iff.mpr fun _ ↦ ?_
      rw [mem_ball_zero_iff] at hw
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le]
      exact (mul_lt_mul_of_pos_left hw hs0).trans_eq (mul_inv_cancel₀ hs0.ne')
    let φ : AddCircle (1 : ℝ) := ((Complex.arg z / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ))
    have hchar : (‖z‖ : ℂ) * PolydiscHardyCore.circleChar φ = z := by
      rw [PolydiscHardyCore.circleChar_coe_real]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have harg : (2 * Real.pi * Complex.I * ((Complex.arg z / (2 * Real.pi) : ℝ) : ℂ)) =
          (Complex.arg z : ℂ) * Complex.I := by
        push_cast; field_simp [hpi]
      rw [harg]
      exact Complex.norm_mul_exp_arg_mul_I z
    set r : ℝ := ‖z‖ / s
    have hr0 : 0 ≤ r := div_nonneg (_root_.norm_nonneg z) hs0.le
    have hr1 : r < 1 := (div_lt_one hs0).mpr hzs
    have hF_eq : F ((r : ℂ) * PolydiscHardyCore.circleChar φ) = f z := by
      dsimp only [F, r]
      have hmul : (s : ℂ) * (((‖z‖ / s : ℝ) : ℂ) * PolydiscHardyCore.circleChar φ) = z := by
        calc (s : ℂ) * (((‖z‖ / s : ℝ) : ℂ) * PolydiscHardyCore.circleChar φ)
            = ((s * (‖z‖ / s) : ℝ) : ℂ) * PolydiscHardyCore.circleChar φ := by
              push_cast; ring
          _ = (‖z‖ : ℂ) * PolydiscHardyCore.circleChar φ := by rw [mul_div_cancel₀ _ hs0.ne']
          _ = z := hchar
      rw [hmul, toPolydisc_apply]
    have hpois := PolydiscHardyCore.norm_rpow_le_poissonIntegral_of_differentiableOn
      ((one_lt_inv₀ hs0).mpr hs1) hF_diff hp hr0 hr1 φ
    rw [hF_eq] at hpois
    have hcont_F : Continuous (fun ψ : AddCircle (1 : ℝ) ↦
        ‖f.toPolydisc (fun _ ↦ (s : ℂ) * PolydiscHardyCore.circleChar ψ)‖ ^ p) :=
      ((f.continuousOn.comp_continuous
        (continuous_const.mul PolydiscHardyCore.continuous_circleChar)
        (radial_mul_circleChar_mem_ball hs0.le hs1)).norm).rpow_const fun _ ↦ Or.inr hp.le
    have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
    have hint_F : Integrable (fun ψ : AddCircle (1 : ℝ) ↦
        ‖f.toPolydisc (fun _ ↦ (s : ℂ) * PolydiscHardyCore.circleChar ψ)‖ ^ p)
        PolydiscHardyCore.unitCircleMeasure :=
      hcont_F.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint_prod : Integrable (fun ψ : AddCircle (1 : ℝ) ↦
        PolydiscHardyCore.poissonKernel r (φ - ψ) *
          ‖f.toPolydisc (fun _ ↦ (s : ℂ) * PolydiscHardyCore.circleChar ψ)‖ ^ p)
        PolydiscHardyCore.unitCircleMeasure :=
      (((PolydiscHardyCore.continuous_poissonKernel hr0 hr1).comp
        (continuous_const.sub continuous_id)).mul hcont_F).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hmono :
        (∫ ψ, PolydiscHardyCore.poissonKernel r (φ - ψ) *
          ‖f.toPolydisc (fun _ ↦ (s : ℂ) * PolydiscHardyCore.circleChar ψ)‖ ^ p
            ∂PolydiscHardyCore.unitCircleMeasure) ≤
        ((1 + r) / (1 - r)) *
          ∫ ψ, ‖f.toPolydisc (fun _ ↦ (s : ℂ) * PolydiscHardyCore.circleChar ψ)‖ ^ p
            ∂PolydiscHardyCore.unitCircleMeasure := by
      rw [← integral_const_mul]
      refine integral_mono hint_prod (hint_F.const_mul _) fun ψ ↦ ?_
      exact mul_le_mul_of_nonneg_right (PolydiscHardyCore.poissonKernel_le hr0 hr1 (φ - ψ))
        (Real.rpow_nonneg (_root_.norm_nonneg _) p)
    have hmean_eq :
        (∫ ψ : AddCircle (1 : ℝ),
          ‖f.toPolydisc (fun _ ↦ (s : ℂ) * PolydiscHardyCore.circleChar ψ)‖ ^ p
            ∂PolydiscHardyCore.unitCircleMeasure) =
        polydiscRadialMean p f.toPolydisc (fun _ ↦ s) := by
      have hcont_1 : Continuous (fun θ : Fin 1 → AddCircle (1 : ℝ) ↦
          ‖f.toPolydisc (polydiscRadialPoint (fun _ ↦ s) θ)‖ ^ p) :=
        ((f.toPolydisc.continuousOn.comp_continuous
          (continuous_polydiscRadialPoint (fun _ ↦ s))
          (polydiscRadialPoint_mem_unitPolydisc
            fun _ ↦ ⟨hs0.le, hs1⟩)).norm).rpow_const fun _ ↦ Or.inr hp.le
      have hint_1 : Integrable (fun θ : Fin 1 → AddCircle (1 : ℝ) ↦
          ‖f.toPolydisc (polydiscRadialPoint (fun _ ↦ s) θ)‖ ^ p)
          (polydiscTorusMeasure 1) :=
        hcont_1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [polydiscRadialMean_def, integral_polydiscTorusMeasure_finOne hint_1]
      have hpt_eq : (fun ψ : AddCircle (1 : ℝ) ↦
          ‖f.toPolydisc (fun _ ↦ (s : ℂ) * PolydiscHardyCore.circleChar ψ)‖ ^ p) =
          fun ψ : AddCircle (1 : ℝ) ↦
            ‖f.toPolydisc (polydiscRadialPoint (fun _ ↦ s) (fun _ ↦ ψ))‖ ^ p := by
        ext ψ
        have hrad : polydiscRadialPoint (fun _ ↦ s) (fun _ ↦ ψ) =
            fun _ : Fin 1 ↦ (s : ℂ) * PolydiscHardyCore.circleChar ψ := by
          ext i; fin_cases i; simp [polydiscRadialPoint_apply, PolydiscHardyCore.circleChar_def]
        rw [hrad]
      rw [hpt_eq]
    have hmean_le : polydiscRadialMean p f.toPolydisc (fun _ ↦ s) ≤ ‖f‖ ^ p :=
      PolydiscHardy.polydiscRadialMean_le_norm_rpow f.toPolydisc fun _ ↦ ⟨hs0.le, hs1⟩
    exact hpois.trans (hmono.trans (by
      rw [hmean_eq]
      exact mul_le_mul_of_nonneg_left hmean_le
        (div_nonneg (by linarith) (sub_pos.mpr hr1).le)))
  have htend : Tendsto (fun s : ℝ ↦ ((1 + ‖z‖ / s) / (1 - ‖z‖ / s)) * ‖f‖ ^ p)
      (𝓝[<] (1 : ℝ)) (𝓝 (((1 + ‖z‖) / (1 - ‖z‖)) * ‖f‖ ^ p)) := by
    have hdiv : Tendsto (fun s : ℝ ↦ ‖z‖ / s) (𝓝[<] (1 : ℝ)) (𝓝 (‖z‖ / 1)) :=
      tendsto_const_nhds.div (continuous_id.tendsto 1 |>.mono_left nhdsWithin_le_nhds) one_ne_zero
    rw [div_one] at hdiv
    exact ((tendsto_const_nhds.add hdiv).div (tendsto_const_nhds.sub hdiv)
      (sub_pos.mpr hz1).ne').mul_const _
  refine ge_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsLT hz1] with s hs
  exact hstep s hs.1 hs.2

/-- Point-evaluation bound on `UnitDiscHardySpace p` (`0 < p < ∞`):
`‖f z‖ ≤ 4 ^ (1 / p) * ‖f‖ * (1 - ‖z‖ ^ 2) ^ (-(1 / p))`. -/
theorem norm_eval_le {p : ℝ} (hp : 0 < p) [Fact (0 < p)]
    (f : UnitDiscHardySpace p) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖f z‖ ≤ (4 : ℝ) ^ (1 / p) * ‖f‖ * (1 - ‖z‖ ^ 2) ^ (-(1 / p)) := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hz0 : 0 ≤ ‖z‖ := _root_.norm_nonneg z
  have h1z2 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith
  have hpois := norm_eval_rpow_le_poisson hp f hz
  have hquot : (1 + ‖z‖) / (1 - ‖z‖) ≤ 4 * (1 - ‖z‖ ^ 2)⁻¹ := by
    have h1z : 0 < 1 - ‖z‖ := sub_pos.mpr hz1
    have hsq : 1 - ‖z‖ ^ 2 = (1 + ‖z‖) * (1 - ‖z‖) := by ring
    rw [hsq, mul_inv, ← mul_assoc, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr h1z.le)
    nlinarith [inv_mul_cancel₀ (by linarith : (1 + ‖z‖) ≠ 0)]
  have hrpow : ‖f z‖ ^ p ≤ (4 * (1 - ‖z‖ ^ 2)⁻¹) * ‖f‖ ^ p :=
    hpois.trans (mul_le_mul_of_nonneg_right hquot (Real.rpow_nonneg (norm_nonneg f) p))
  calc ‖f z‖ = (‖f z‖ ^ p) ^ (1 / p) := by
        rw [← Real.rpow_mul (_root_.norm_nonneg (f z)), mul_one_div_cancel hp.ne', Real.rpow_one]
    _ ≤ ((4 * (1 - ‖z‖ ^ 2)⁻¹) * ‖f‖ ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow (Real.rpow_nonneg (_root_.norm_nonneg (f z)) p) hrpow (by positivity)
    _ = (4 : ℝ) ^ (1 / p) * (1 - ‖z‖ ^ 2) ^ (-(1 / p)) * ‖f‖ := by
        rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (norm_nonneg f) p),
          Real.mul_rpow zero_le_four (inv_nonneg.mpr h1z2.le),
          ← Real.rpow_neg_one (1 - ‖z‖ ^ 2), ← Real.rpow_mul h1z2.le,
          ← Real.rpow_mul (norm_nonneg f), mul_one_div_cancel hp.ne', Real.rpow_one]
        ring_nf
    _ = (4 : ℝ) ^ (1 / p) * ‖f‖ * (1 - ‖z‖ ^ 2) ^ (-(1 / p)) := by ring

/-- Uniform point-evaluation bound on compact subsets `K ⊆ Metric.ball (0 : ℂ) 1` for
`UnitDiscHardySpace p`. -/
theorem exists_norm_eval_le_on_compact {p : ℝ} (hp : 0 < p) [Fact (0 < p)]
    {K : Set ℂ} (hK : IsCompact K) (hKsub : K ⊆ ball (0 : ℂ) 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : UnitDiscHardySpace p, ∀ z ∈ K, ‖f z‖ ≤ C * ‖f‖ := by
  by_cases hne : K.Nonempty
  · have hcont : ContinuousOn (fun z : ℂ ↦ (1 - ‖z‖ ^ 2) ^ (-(1 / p))) K :=
      (continuous_const.sub (continuous_norm.pow 2)).continuousOn.rpow_const fun z hz ↦
        Or.inl (by
          have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp (hKsub hz)
          exact (by nlinarith [_root_.norm_nonneg z] : 0 < 1 - ‖z‖ ^ 2).ne')
    obtain ⟨z₀, hz₀, hmax⟩ := hK.exists_isMaxOn hne hcont
    have hC0 : 0 ≤ (4 : ℝ) ^ (1 / p) := Real.rpow_nonneg zero_le_four _
    have h1z₀ : 0 ≤ 1 - ‖z₀‖ ^ 2 := by
      have hz1 : ‖z₀‖ < 1 := mem_ball_zero_iff.mp (hKsub hz₀)
      nlinarith [_root_.norm_nonneg z₀]
    refine ⟨(4 : ℝ) ^ (1 / p) * (1 - ‖z₀‖ ^ 2) ^ (-(1 / p)),
        mul_nonneg hC0 (Real.rpow_nonneg h1z₀ _), fun f z hz ↦ ?_⟩
    calc ‖f z‖ ≤ (4 : ℝ) ^ (1 / p) * ‖f‖ * (1 - ‖z‖ ^ 2) ^ (-(1 / p)) :=
          norm_eval_le hp f (hKsub hz)
      _ ≤ (4 : ℝ) ^ (1 / p) * ‖f‖ * (1 - ‖z₀‖ ^ 2) ^ (-(1 / p)) :=
          mul_le_mul_of_nonneg_left (hmax hz) (mul_nonneg hC0 (norm_nonneg f))
      _ = ((4 : ℝ) ^ (1 / p) * (1 - ‖z₀‖ ^ 2) ^ (-(1 / p))) * ‖f‖ := by ring
  · rw [not_nonempty_iff_eq_empty] at hne
    exact ⟨0, le_rfl, fun _ _ hz ↦ (hne ▸ hz).elim⟩

/-- Cauchy derivative point-evaluation bound on `UnitDiscHardySpace p` (`0 < p < ∞`):
`‖iteratedDeriv k f z‖ ≤ k! * 4 ^ (k + 1 / p) * 4 ^ (1 / p) * ‖f‖ *
(1 - ‖z‖ ^ 2) ^ (-(k + 1 / p))`. -/
theorem norm_iteratedDeriv_le {p : ℝ} (hp : 0 < p) [Fact (0 < p)]
    (f : UnitDiscHardySpace p) (k : ℕ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖iteratedDeriv k f z‖ ≤
      (k.factorial : ℝ) * (4 : ℝ) ^ ((k : ℝ) + 1 / p) * (4 : ℝ) ^ (1 / p) *
        ‖f‖ * (1 - ‖z‖ ^ 2) ^ (-((k : ℝ) + 1 / p)) := by
  have hM : 0 ≤ (4 : ℝ) ^ (1 / p) * ‖f‖ :=
    mul_nonneg (Real.rpow_nonneg zero_le_four _) (norm_nonneg f)
  have h := norm_iteratedDeriv_le_of_rpow_bound f.differentiableOn hM (by positivity)
    (fun w hw ↦ norm_eval_le hp f hw) k hz
  refine h.trans_eq ?_
  ring

private lemma integral_circle_poisson_le_one {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∫ ψ : AddCircle (1 : ℝ),
      (1 - ‖a‖ ^ 2) / ‖1 - star a * ((r : ℂ) * PolydiscHardyCore.circleChar ψ)‖ ^ 2
        ∂PolydiscHardyCore.unitCircleMeasure ≤ 1 := by
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  by_cases hwa : r * ‖a‖ = 0
  · have hterm : ∀ ψ : AddCircle (1 : ℝ),
        (1 - ‖a‖ ^ 2) / ‖1 - star a * ((r : ℂ) * PolydiscHardyCore.circleChar ψ)‖ ^ 2 =
          1 - ‖a‖ ^ 2 := fun ψ ↦ by
      have h0n : ‖star a * ((r : ℂ) * PolydiscHardyCore.circleChar ψ)‖ = 0 := by
        rw [norm_mul, norm_mul, norm_star, Complex.norm_real,
          Real.norm_of_nonneg hr0, PolydiscHardyCore.norm_circleChar, mul_one, mul_comm, hwa]
      have h0c : star a * ((r : ℂ) * PolydiscHardyCore.circleChar ψ) = 0 :=
        _root_.norm_eq_zero.mp h0n
      rw [h0c, sub_zero, norm_one, one_pow, div_one]
    simp_rw [hterm, integral_const, MeasureTheory.probReal_univ, one_smul]
    nlinarith [_root_.norm_nonneg a]
  · set w : ℂ := ((r : ℂ)) * star a
    have hwnorm : ‖w‖ = r * ‖a‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, norm_star]
    have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (_root_.norm_nonneg w) (Ne.symm (hwnorm ▸ hwa))
    have hw_lt : ‖w‖ < 1 := by
      rw [hwnorm]
      nlinarith [_root_.norm_nonneg a]
    let φ : AddCircle (1 : ℝ) := ((Complex.arg w / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ))
    have hw_eq : w = (‖w‖ : ℂ) * PolydiscHardyCore.circleChar φ := by
      rw [PolydiscHardyCore.circleChar_coe_real]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have harg : (2 * Real.pi * Complex.I * ((Complex.arg w / (2 * Real.pi) : ℝ) : ℂ)) =
          (Complex.arg w : ℂ) * Complex.I := by
        push_cast; field_simp [hpi]
      rw [harg]
      exact (Complex.norm_mul_exp_arg_mul_I w).symm
    have hpt : ∀ ψ : AddCircle (1 : ℝ),
        (1 - ‖a‖ ^ 2) / ‖1 - star a * ((r : ℂ) * PolydiscHardyCore.circleChar ψ)‖ ^ 2 ≤
          PolydiscHardyCore.poissonKernel ‖w‖ ((-φ) - ψ) := fun ψ ↦ by
      have hmul_eq : star a * ((r : ℂ) * PolydiscHardyCore.circleChar ψ) =
          (‖w‖ : ℂ) * PolydiscHardyCore.circleChar (φ + ψ) := by
        calc star a * ((r : ℂ) * PolydiscHardyCore.circleChar ψ)
            = w * PolydiscHardyCore.circleChar ψ := by dsimp [w]; ring
          _ = ((‖w‖ : ℂ) * PolydiscHardyCore.circleChar φ) * PolydiscHardyCore.circleChar ψ := by
              nth_rw 1 [hw_eq]
          _ = (‖w‖ : ℂ) * (PolydiscHardyCore.circleChar φ * PolydiscHardyCore.circleChar ψ) := by
              ring
          _ = (‖w‖ : ℂ) * PolydiscHardyCore.circleChar (φ + ψ) := by
              rw [PolydiscHardyCore.circleChar_add]
      have hnorm_eq : ‖1 - star a * ((r : ℂ) * PolydiscHardyCore.circleChar ψ)‖ =
          ‖(1 : ℂ) - (‖w‖ : ℂ) * PolydiscHardyCore.circleChar ((-φ) - ψ)‖ := by
        rw [hmul_eq]
        have hneg : ((-φ) - ψ) = -(φ + ψ) := by abel
        rw [hneg, PolydiscHardyCore.circleChar_neg]
        have hconj : (1 : ℂ) - (‖w‖ : ℂ) * star (PolydiscHardyCore.circleChar (φ + ψ)) =
            star ((1 : ℂ) - (‖w‖ : ℂ) * PolydiscHardyCore.circleChar (φ + ψ)) := by
          simp [star_sub, star_mul, mul_comm]
        rw [hconj, norm_star]
      rw [hnorm_eq, PolydiscHardyCore.poissonKernel_def]
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
      rw [hwnorm]
      nlinarith [sq_nonneg ‖a‖, sq_nonneg r, show r ^ 2 ≤ 1 by nlinarith]
    have hcont_lhs : Continuous (fun ψ : AddCircle (1 : ℝ) ↦
        (1 - ‖a‖ ^ 2) / ‖1 - star a * ((r : ℂ) * PolydiscHardyCore.circleChar ψ)‖ ^ 2) := by
      refine continuous_const.div ?_ fun ψ ↦ pow_ne_zero 2 (norm_pos_iff.mpr ?_).ne'
      · have hsub : Continuous fun ψ : AddCircle (1 : ℝ) ↦
            1 - star a * ((r : ℂ) * PolydiscHardyCore.circleChar ψ) :=
          continuous_const.sub
            (continuous_const.mul (continuous_const.mul PolydiscHardyCore.continuous_circleChar))
        exact hsub.norm.pow 2
      · have hnorm_lt : ‖star a * ((r : ℂ) * PolydiscHardyCore.circleChar ψ)‖ < 1 := by
          rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_of_nonneg hr0,
            PolydiscHardyCore.norm_circleChar, mul_one, mul_comm, ← hwnorm]
          exact hw_lt
        exact sub_ne_zero.mpr (fun h1 ↦ by linarith [h1 ▸ hnorm_lt, norm_one (α := ℂ)])
    have hcont_rhs : Continuous (fun ψ : AddCircle (1 : ℝ) ↦
        PolydiscHardyCore.poissonKernel ‖w‖ ((-φ) - ψ)) :=
      (PolydiscHardyCore.continuous_poissonKernel hw_pos.le hw_lt).comp
        ((continuous_const : Continuous fun _ : AddCircle (1 : ℝ) ↦ -φ).sub continuous_id)
    have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
    have hint_lhs : Integrable (fun ψ : AddCircle (1 : ℝ) ↦
        (1 - ‖a‖ ^ 2) / ‖1 - star a * ((r : ℂ) * PolydiscHardyCore.circleChar ψ)‖ ^ 2)
        PolydiscHardyCore.unitCircleMeasure :=
      hcont_lhs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint_rhs : Integrable (fun ψ : AddCircle (1 : ℝ) ↦
        PolydiscHardyCore.poissonKernel ‖w‖ ((-φ) - ψ))
        PolydiscHardyCore.unitCircleMeasure :=
      hcont_rhs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    exact (integral_mono hint_lhs hint_rhs hpt).trans_eq
      (PolydiscHardyCore.integral_poissonKernel_sub hw_pos.le hw_lt (-φ))

private lemma norm_sq_diskKernelMoebiusPow_rpow_le {p : ℝ} (hp : 0 < p) (k : ℕ)
    {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖diskKernelMoebiusPow (1 / p) k a z‖ ^ p ≤
      (1 - ‖a‖ ^ 2) / ‖1 - star a * z‖ ^ 2 := by
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have h1a2 : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [_root_.norm_nonneg a]
  have hmoeb : ‖diskMoebius a z‖ ^ k ≤ 1 :=
    pow_le_one₀ (_root_.norm_nonneg _) (mem_ball_zero_iff.mp (mapsTo_ball_diskMoebius ha hz)).le
  have hker_nn : 0 ≤ ‖diskKernelPower (1 / p) a z‖ := by
    rw [norm_diskKernelPower (1 / p) ha hz]
    exact Real.rpow_nonneg (by positivity) _
  rw [diskKernelMoebiusPow_def, norm_mul, norm_pow,
    Real.mul_rpow hker_nn (pow_nonneg (_root_.norm_nonneg _) k)]
  have hpow_le : ‖diskKernelPower (1 / p) a z‖ ^ p * (‖diskMoebius a z‖ ^ k) ^ p ≤
      ‖diskKernelPower (1 / p) a z‖ ^ p * 1 := by
    gcongr
    exact Real.rpow_le_one (pow_nonneg (_root_.norm_nonneg _) k) hmoeb hp.le
  rw [mul_one] at hpow_le
  refine hpow_le.trans_eq ?_
  rw [norm_diskKernelPower (1 / p) ha hz, ← Real.rpow_mul (by positivity),
    one_div_mul_cancel hp.ne', Real.rpow_one]

/-- The Hardy Möbius kernel test function
$z \mapsto \left(\frac{1 - |a|^2}{(1 - \bar{a}z)^2}\right)^{1/p} \sigma_a(z)^k$
in `UnitDiscHardySpace p` (`0 < p < ∞`, `a ∈ Metric.ball (0 : ℂ) 1`, `k : ℕ`), with quasi-norm at
most `1`. -/
def kernelMoebiusPow {p : ℝ} (hp : 0 < p) [Fact (0 < p)] (k : ℕ)
    {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) : UnitDiscHardySpace p :=
  mkOfDifferentiableOn p (diskKernelMoebiusPow (1 / p) k a)
    (differentiableOn_diskKernelMoebiusPow (1 / p) k ha)
    (by
      refine ⟨1, fun r hr ↦ ?_⟩
      have hcont_lhs : Continuous (fun ψ : AddCircle (1 : ℝ) ↦
          ‖diskKernelMoebiusPow (1 / p) k a ((r : ℂ) * PolydiscHardyCore.circleChar ψ)‖ ^ p) :=
        (((differentiableOn_diskKernelMoebiusPow (1 / p) k ha).continuousOn.comp_continuous
          (continuous_const.mul PolydiscHardyCore.continuous_circleChar)
          (radial_mul_circleChar_mem_ball hr.1 hr.2)).norm).rpow_const fun _ ↦ Or.inr hp.le
      have hcont_rhs : Continuous (fun ψ : AddCircle (1 : ℝ) ↦
          (1 - ‖a‖ ^ 2) / ‖1 - star a * ((r : ℂ) * PolydiscHardyCore.circleChar ψ)‖ ^ 2) := by
        refine continuous_const.div ?_ fun ψ ↦ pow_ne_zero 2 (norm_pos_iff.mpr ?_).ne'
        · have hsub : Continuous fun ψ : AddCircle (1 : ℝ) ↦
              1 - star a * ((r : ℂ) * PolydiscHardyCore.circleChar ψ) :=
            continuous_const.sub
              (continuous_const.mul (continuous_const.mul PolydiscHardyCore.continuous_circleChar))
          exact hsub.norm.pow 2
        · exact one_sub_star_mul_ne_zero_of_mem_ball ha (radial_mul_circleChar_mem_ball hr.1 hr.2 ψ)
      have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
      have hint_lhs : Integrable (fun ψ : AddCircle (1 : ℝ) ↦
          ‖diskKernelMoebiusPow (1 / p) k a ((r : ℂ) * PolydiscHardyCore.circleChar ψ)‖ ^ p)
          PolydiscHardyCore.unitCircleMeasure :=
        hcont_lhs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hint_rhs : Integrable (fun ψ : AddCircle (1 : ℝ) ↦
          (1 - ‖a‖ ^ 2) / ‖1 - star a * ((r : ℂ) * PolydiscHardyCore.circleChar ψ)‖ ^ 2)
          PolydiscHardyCore.unitCircleMeasure :=
        hcont_rhs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      refine (integral_mono hint_lhs hint_rhs fun ψ ↦ ?_).trans
        (integral_circle_poisson_le_one ha hr.1 hr.2)
      exact norm_sq_diskKernelMoebiusPow_rpow_le hp k ha
        (radial_mul_circleChar_mem_ball hr.1 hr.2 ψ))

@[simp]
theorem kernelMoebiusPow_apply {p : ℝ} (hp : 0 < p) [Fact (0 < p)] (k : ℕ)
    {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    kernelMoebiusPow hp k ha z = diskKernelMoebiusPow (1 / p) k a z :=
  mkOfDifferentiableOn_apply_of_mem p _ _ _ hz

theorem norm_kernelMoebiusPow_le {p : ℝ} (hp : 0 < p) [Fact (0 < p)] (k : ℕ)
    {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    ‖kernelMoebiusPow hp k ha‖ ≤ 1 := by
  have hrpow : ‖kernelMoebiusPow hp k ha‖ ^ p ≤ 1 := by
    let _ : Nonempty {r : Fin 1 → ℝ // ∀ i, r i ∈ Set.Ico (0 : ℝ) 1} :=
      ⟨⟨0, fun _ ↦ ⟨le_rfl, zero_lt_one⟩⟩⟩
    rw [norm_def, PolydiscHardy.norm_rpow_eq_iSup]
    refine ciSup_le fun r ↦ ?_
    have hr0 := r.2 0
    have hcont_1 : Continuous (fun θ : Fin 1 → AddCircle (1 : ℝ) ↦
        ‖(kernelMoebiusPow hp k ha).toPolydisc (polydiscRadialPoint r.1 θ)‖ ^ p) :=
      (((kernelMoebiusPow hp k ha).toPolydisc.continuousOn.comp_continuous
        (continuous_polydiscRadialPoint r.1)
        (polydiscRadialPoint_mem_unitPolydisc r.2)).norm).rpow_const fun _ ↦ Or.inr hp.le
    have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
    have hint_1 : Integrable (fun θ : Fin 1 → AddCircle (1 : ℝ) ↦
        ‖(kernelMoebiusPow hp k ha).toPolydisc (polydiscRadialPoint r.1 θ)‖ ^ p)
        (polydiscTorusMeasure 1) :=
      hcont_1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [polydiscRadialMean_def, integral_polydiscTorusMeasure_finOne hint_1]
    have hrad_fn : (fun ψ : AddCircle (1 : ℝ) ↦
        ‖(kernelMoebiusPow hp k ha).toPolydisc
          (polydiscRadialPoint r.1 (fun _ ↦ ψ))‖ ^ p) =
        fun ψ : AddCircle (1 : ℝ) ↦
          ‖kernelMoebiusPow hp k ha ((r.1 0 : ℂ) * PolydiscHardyCore.circleChar ψ)‖ ^ p := by
      ext ψ
      have hrad : polydiscRadialPoint r.1 (fun _ ↦ ψ) =
          fun _ : Fin 1 ↦ (r.1 0 : ℂ) * PolydiscHardyCore.circleChar ψ := by
        ext i; fin_cases i; simp [polydiscRadialPoint_apply, PolydiscHardyCore.circleChar_def]
      rw [hrad, toPolydisc_apply]
    rw [hrad_fn]
    have hpt : ∀ ψ : AddCircle (1 : ℝ),
        ‖kernelMoebiusPow hp k ha ((r.1 0 : ℂ) * PolydiscHardyCore.circleChar ψ)‖ ^ p ≤
          (1 - ‖a‖ ^ 2) /
            ‖1 - star a * ((r.1 0 : ℂ) * PolydiscHardyCore.circleChar ψ)‖ ^ 2 := fun ψ ↦ by
      have hz := radial_mul_circleChar_mem_ball hr0.1 hr0.2 ψ
      rw [kernelMoebiusPow_apply hp k ha hz]
      exact norm_sq_diskKernelMoebiusPow_rpow_le hp k ha hz
    have hint_lhs : Integrable (fun ψ : AddCircle (1 : ℝ) ↦
        ‖kernelMoebiusPow hp k ha ((r.1 0 : ℂ) * PolydiscHardyCore.circleChar ψ)‖ ^ p)
        PolydiscHardyCore.unitCircleMeasure :=
      (((kernelMoebiusPow hp k ha).continuousOn.comp_continuous
        (continuous_const.mul PolydiscHardyCore.continuous_circleChar)
        (radial_mul_circleChar_mem_ball hr0.1 hr0.2)).norm.rpow_const
        fun _ ↦ Or.inr hp.le).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint_rhs : Integrable (fun ψ : AddCircle (1 : ℝ) ↦
        (1 - ‖a‖ ^ 2) / ‖1 - star a * ((r.1 0 : ℂ) * PolydiscHardyCore.circleChar ψ)‖ ^ 2)
        PolydiscHardyCore.unitCircleMeasure := by
      have hcont_rhs : Continuous fun ψ : AddCircle (1 : ℝ) ↦
          (1 - ‖a‖ ^ 2) / ‖1 - star a * ((r.1 0 : ℂ) * PolydiscHardyCore.circleChar ψ)‖ ^ 2 := by
        refine continuous_const.div ?_ fun ψ ↦ pow_ne_zero 2 (norm_pos_iff.mpr ?_).ne'
        · have hsub : Continuous fun ψ : AddCircle (1 : ℝ) ↦
              1 - star a * ((r.1 0 : ℂ) * PolydiscHardyCore.circleChar ψ) :=
            continuous_const.sub
              (continuous_const.mul (continuous_const.mul PolydiscHardyCore.continuous_circleChar))
          exact hsub.norm.pow 2
        · exact one_sub_star_mul_ne_zero_of_mem_ball ha
            (radial_mul_circleChar_mem_ball hr0.1 hr0.2 ψ)
      exact hcont_rhs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    exact (integral_mono hint_lhs hint_rhs hpt).trans
      (integral_circle_poisson_le_one ha hr0.1 hr0.2)
  calc ‖kernelMoebiusPow hp k ha‖
      = (‖kernelMoebiusPow hp k ha‖ ^ p) ^ (1 / p) := by
          rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one]
    _ ≤ (1 : ℝ) ^ (1 / p) :=
        Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) p) hrpow (by positivity)
    _ = 1 := Real.one_rpow _

end PointwiseAndKernels

end UnitDiscHardySpace

/-! ### Section 3: Montel Normal Families and Closure Under Locally Uniform Convergence -/

section MontelAndClosure

/-- For `γ > 0` and `k : ℕ`, if `‖a n‖ → 1` inside `Metric.ball (0 : ℂ) 1`, then the Möbius
test functions `diskKernelMoebiusPow γ k (a n)` converge locally uniformly to `0` on
`Metric.ball (0 : ℂ) 1`. -/
theorem tendstoLocallyUniformlyOn_diskKernelMoebiusPow_zero {γ : ℝ} (hγ : 0 < γ) (k : ℕ)
    {a : ℕ → ℂ} (ha_mem : ∀ n, a n ∈ ball (0 : ℂ) 1)
    (ha_tend : Tendsto (fun n ↦ ‖a n‖) atTop (𝓝 1)) :
    TendstoLocallyUniformlyOn (fun n z ↦ diskKernelMoebiusPow γ k (a n) z)
      (fun _ ↦ 0) atTop (ball (0 : ℂ) 1) := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
  intro K hKsub hK
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨r, _, hr1, hKr⟩ : ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ z ∈ K, ‖z‖ ≤ r := by
    by_cases hne : K.Nonempty
    · obtain ⟨z₀, hz₀, hmax⟩ := hK.exists_isMaxOn hne continuous_norm.continuousOn
      exact ⟨‖z₀‖, _root_.norm_nonneg z₀, mem_ball_zero_iff.mp (hKsub hz₀), hmax⟩
    · rw [not_nonempty_iff_eq_empty] at hne
      exact ⟨0, le_rfl, zero_lt_one, fun z hz ↦ (hne ▸ hz).elim⟩
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have htend_bound :
      Tendsto (fun n : ℕ ↦ ((1 - ‖a n‖ ^ 2) / (1 - r) ^ 2) ^ γ) atTop (𝓝 0) := by
    have hnum : Tendsto (fun n : ℕ ↦ (1 - ‖a n‖ ^ 2) / (1 - r) ^ 2) atTop
        (𝓝 ((1 - (1 : ℝ) ^ 2) / (1 - r) ^ 2)) :=
      ((tendsto_const_nhds.sub (ha_tend.pow 2)).div_const ((1 - r) ^ 2))
    rw [one_pow, sub_self, zero_div] at hnum
    have hrp : Tendsto (fun n : ℕ ↦ ((1 - ‖a n‖ ^ 2) / (1 - r) ^ 2) ^ γ) atTop
        (𝓝 ((0 : ℝ) ^ γ)) :=
      (continuous_id.rpow_const (p := γ) fun _ ↦ Or.inr hγ.le).tendsto 0 |>.comp hnum
    simpa [Real.zero_rpow hγ.ne'] using hrp
  filter_upwards [htend_bound.eventually (eventually_lt_nhds hε)] with n hn z hz
  rw [dist_zero_left]
  have hz_ball : z ∈ ball (0 : ℂ) 1 := hKsub hz
  have han1 : ‖a n‖ < 1 := mem_ball_zero_iff.mp (ha_mem n)
  have h1an2 : 0 < 1 - ‖a n‖ ^ 2 := by nlinarith [_root_.norm_nonneg (a n)]
  have hden_ge : 1 - r ≤ ‖1 - star (a n) * z‖ := by
    have h1 := norm_sub_norm_le (1 : ℂ) (star (a n) * z)
    rw [norm_one, norm_mul, norm_star] at h1
    have hmul_le : ‖a n‖ * ‖z‖ ≤ 1 * r :=
      mul_le_mul han1.le (hKr z hz) (_root_.norm_nonneg z) zero_le_one
    linarith
  have hker_nn : 0 ≤ ‖diskKernelPower γ (a n) z‖ := by
    rw [norm_diskKernelPower γ (ha_mem n) hz_ball]
    exact Real.rpow_nonneg (by positivity) _
  have hker_le : ‖diskKernelPower γ (a n) z‖ ≤ ((1 - ‖a n‖ ^ 2) / (1 - r) ^ 2) ^ γ := by
    rw [norm_diskKernelPower γ (ha_mem n) hz_ball]
    refine Real.rpow_le_rpow (by positivity) ?_ hγ.le
    exact div_le_div_of_nonneg_left h1an2.le (sq_pos_of_pos h1r)
      (sq_le_sq' (by linarith) hden_ge)
  have hmoeb : ‖diskMoebius (a n) z‖ ^ k ≤ 1 :=
    pow_le_one₀ (_root_.norm_nonneg _)
      (mem_ball_zero_iff.mp (mapsTo_ball_diskMoebius (ha_mem n) hz_ball)).le
  have hfull : ‖diskKernelMoebiusPow γ k (a n) z‖ ≤ ((1 - ‖a n‖ ^ 2) / (1 - r) ^ 2) ^ γ := by
    rw [diskKernelMoebiusPow_def, norm_mul, norm_pow]
    exact (mul_le_of_le_one_right hker_nn hmoeb).trans hker_le
  exact hfull.trans_lt hn

private lemma extract_uniform_subseq_on_closedBall {f : ℕ → ℂ → ℂ}
    (hf_diff : ∀ n, DifferentiableOn ℂ (f n) (ball (0 : ℂ) 1))
    (hf_bd : ∀ r : ℝ, 0 < r → r < 1 → ∃ M : ℝ, ∀ n (z : ℂ), ‖z‖ ≤ r → ‖f n z‖ ≤ M)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (ψ : ℕ → ℕ) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∃ g : ℂ → ℂ, TendstoUniformlyOn (fun m ↦ f (ψ (σ m))) g atTop (closedBall (0 : ℂ) r) := by
  classical
  set s : ℝ := (r + 1) / 2
  have hs0 : 0 < s := by dsimp [s]; linarith
  have hrs : r < s := by dsimp [s]; linarith
  have hs1 : s < 1 := by dsimp [s]; linarith
  obtain ⟨M, hM⟩ := hf_bd s hs0 hs1
  set M₀ : ℝ := max M 0
  have hM₀_nn : 0 ≤ M₀ := le_max_right M 0
  have hM₀ : ∀ n (z : ℂ), ‖z‖ ≤ s → ‖f n z‖ ≤ M₀ := fun n z hz ↦
    (hM n z hz).trans (le_max_left M 0)
  let K := closedBall (0 : ℂ) r
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 r)
  let F : ℕ → (K →ᵇ ℂ) := fun n ↦
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun z : K ↦ f (ψ n) z)
      ((hf_diff (ψ n)).continuousOn.mono (closedBall_subset_ball hr1)).domRestrict
      M₀ (fun z ↦ hM₀ (ψ n) z ((mem_closedBall_zero_iff.mp z.2).trans hrs.le))
  set δ : ℝ := (s - r) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  set L : ℝ := 2 * M₀ / δ
  have hL : 0 ≤ L := by positivity
  have hA : IsCompact (closure (Set.range F)) := by
    refine BoundedContinuousFunction.arzela_ascoli (closedBall (0 : ℂ) M₀)
      (isCompact_closedBall (0 : ℂ) M₀) (Set.range F) ?_ ?_
    · intro f' z ⟨n, hn⟩
      rw [← hn, mem_closedBall_zero_iff]
      exact hM₀ (ψ n) z ((mem_closedBall_zero_iff.mp z.2).trans hrs.le)
    · intro x
      refine equicontinuousAt_of_continuity_modulus (fun z : K ↦ L * dist z x) ?_ _ ?_
      · have hc : Continuous fun z : K ↦ L * dist z x := by fun_prop
        simpa using hc.tendsto x
      · refine Eventually.of_forall fun z ↦ ?_
        rintro ⟨f', n, rfl⟩
        change dist (f (ψ n) x) (f (ψ n) z) ≤ L * dist (z : ℂ) (x : ℂ)
        rw [dist_eq_norm, dist_eq_norm, norm_sub_rev (z : ℂ) (x : ℂ)]
        refine convex_closedBall (0 : ℂ) r |>.norm_image_sub_le_of_norm_deriv_le
          (fun c hc ↦ (hf_diff (ψ n)).differentiableAt
            (isOpen_ball.mem_nhds (closedBall_subset_ball hr1 hc)))
          (fun c hc ↦ ?_) z.2 x.2
        have hsub : ball c δ ⊆ closedBall (0 : ℂ) s := fun y hy ↦ by
          rw [mem_closedBall_zero_iff]
          have h1 : ‖y - c‖ < δ := by simpa [mem_ball, dist_eq_norm] using hy
          have h2 : ‖c‖ ≤ r := mem_closedBall_zero_iff.mp hc
          calc ‖y‖ = ‖(y - c) + c‖ := by ring_nf
            _ ≤ ‖y - c‖ + ‖c‖ := norm_add_le _ _
            _ ≤ δ + r := by linarith
            _ ≤ s := by dsimp [δ]; linarith
        have hfd := TauCeti.norm_fderiv_le_of_forall_mem_ball_norm_le
          ((hf_diff (ψ n)).mono (hsub.trans (closedBall_subset_ball hs1))) hδ
          (fun y hy ↦ hM₀ (ψ n) y (mem_closedBall_zero_iff.mp (hsub hy)))
        rwa [← norm_deriv_eq_norm_fderiv] at hfd
  obtain ⟨g₀, _, σ, hσ_mono, hσ_lim⟩ :=
    hA.isSeqCompact (fun n ↦ subset_closure (Set.mem_range_self n))
  refine ⟨σ, hσ_mono, fun z ↦ if hz : z ∈ K then g₀ ⟨z, hz⟩ else 0, ?_⟩
  have ht := Metric.tendstoUniformly_iff.mp
    (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hσ_lim)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht ε hε)
  refine eventually_atTop.mpr ⟨N, fun m hm z hz ↦ ?_⟩
  have h1 := hN m hm ⟨z, hz⟩
  have hfn : F (σ m) ⟨z, hz⟩ = f (ψ (σ m)) z := rfl
  simpa [K, hz, hfn] using h1

/-- **Montel's Normal Families Theorem on the open unit disc**: every sequence of holomorphic
functions on `Metric.ball (0 : ℂ) 1` uniformly bounded on compact subdiscs admits a strictly
increasing subsequence converging locally uniformly on `Metric.ball (0 : ℂ) 1` to a holomorphic
function. -/
theorem exists_tendstoLocallyUniformlyOn_of_compact_bound {f : ℕ → ℂ → ℂ}
    (hf_diff : ∀ n, DifferentiableOn ℂ (f n) (ball (0 : ℂ) 1))
    (hf_bd : ∀ r : ℝ, 0 < r → r < 1 → ∃ M : ℝ, ∀ n (z : ℂ), ‖z‖ ≤ r → ‖f n z‖ ≤ M) :
    ∃ (φ : ℕ → ℕ) (g : ℂ → ℂ),
      StrictMono φ ∧
      DifferentiableOn ℂ g (ball (0 : ℂ) 1) ∧
      TendstoLocallyUniformlyOn (fun n ↦ f (φ n)) g atTop (ball (0 : ℂ) 1) := by
  classical
  let rad : ℕ → ℝ := fun k ↦ 1 - ((k + 2 : ℕ) : ℝ)⁻¹
  have hrad0 : ∀ k, 0 ≤ rad k := fun k ↦ by
    dsimp [rad]
    have h1 : (1 : ℝ) ≤ (k + 2 : ℕ) := by exact_mod_cast (by omega : 1 ≤ k + 2)
    linarith [inv_le_one_of_one_le₀ h1]
  have hrad1 : ∀ k, rad k < 1 := fun k ↦ by
    dsimp [rad]
    have h0 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ)⁻¹ := inv_pos.mpr (by positivity)
    linarith
  have hstep : ∀ (k : ℕ) (ψ : ℕ → ℕ), ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∃ g : ℂ → ℂ,
        TendstoUniformlyOn (fun m ↦ f (ψ (σ m))) g atTop (closedBall (0 : ℂ) (rad k)) :=
    fun k ψ ↦ extract_uniform_subseq_on_closedBall hf_diff hf_bd (hrad0 k) (hrad1 k) ψ
  let subseq : ℕ → (ℕ → ℕ) := Nat.rec
    (Classical.choose (hstep 0 id))
    (fun k prev ↦ prev ∘ Classical.choose (hstep (k + 1) prev))
  have hsub_mono : ∀ k, StrictMono (subseq k) := by
    intro k
    induction k with
    | zero => exact (Classical.choose_spec (hstep 0 id)).1
    | succ k ih => exact ih.comp (Classical.choose_spec (hstep (k + 1) (subseq k))).1
  have hsub_tend : ∀ k, ∃ g : ℂ → ℂ,
      TendstoUniformlyOn (fun m ↦ f (subseq k m)) g atTop (closedBall (0 : ℂ) (rad k)) := by
    intro k
    cases k with
    | zero => exact (Classical.choose_spec (hstep 0 id)).2
    | succ k => exact (Classical.choose_spec (hstep (k + 1) (subseq k))).2
  let φ : ℕ → ℕ := fun n ↦ subseq n n
  have hφ_mono : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun n ↦ ?_
    change subseq n n < subseq (n + 1) (n + 1)
    set σ := Classical.choose (hstep (n + 1) (subseq n))
    have hσ : StrictMono σ := (Classical.choose_spec (hstep (n + 1) (subseq n))).1
    have hlt : n < σ (n + 1) := lt_of_le_of_lt (hσ.id_le n) (hσ (Nat.lt_succ_self n))
    exact hsub_mono n hlt
  have hsub_factor : ∀ k j : ℕ, k ≤ j → ∃ τ : ℕ → ℕ, subseq j = subseq k ∘ τ := by
    intro k j hkj
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkj
    clear hkj
    induction d with
    | zero => exact ⟨id, rfl⟩
    | succ d ih =>
      obtain ⟨τ, hτ⟩ := ih
      set σ := Classical.choose (hstep (k + d + 1) (subseq (k + d)))
      refine ⟨τ ∘ σ, ?_⟩
      change subseq (k + d) ∘ σ = subseq k ∘ (τ ∘ σ)
      rw [hτ]
      rfl
  have hφ_tail : ∀ k : ℕ, ∃ α : ℕ → ℕ,
      Tendsto α atTop atTop ∧ ∀ n : ℕ, φ (n + k) = subseq k (α n) := by
    intro k
    have hex : ∀ n : ℕ, ∃ m : ℕ, φ (n + k) = subseq k m := fun n ↦ by
      obtain ⟨τ, hτ⟩ := hsub_factor k (n + k) (Nat.le_add_left k n)
      exact ⟨τ (n + k), congrFun hτ (n + k)⟩
    choose α hα using hex
    refine ⟨α, ?_, hα⟩
    have hα_mono : StrictMono α := by
      refine strictMono_nat_of_lt_succ fun n ↦ ?_
      have hlt : φ (n + k) < φ (n + 1 + k) := hφ_mono (by omega)
      rw [hα n, hα (n + 1)] at hlt
      exact (hsub_mono k).lt_iff_lt.mp hlt
    exact hα_mono.tendsto_atTop
  have hcauchy : ∀ k : ℕ,
      UniformCauchySeqOn (fun n ↦ f (φ n)) atTop (closedBall (0 : ℂ) (rad k)) := by
    intro k
    obtain ⟨g_k, hg_k⟩ := hsub_tend k
    obtain ⟨α, hα_tend, hα_eq⟩ := hφ_tail k
    have ht_shift : TendstoUniformlyOn (fun n ↦ f (φ (n + k))) g_k atTop
        (closedBall (0 : ℂ) (rad k)) := by
      rw [Metric.tendstoUniformlyOn_iff] at hg_k ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hg_k ε hε)
      obtain ⟨M, hM⟩ := eventually_atTop.mp (hα_tend.eventually_ge_atTop N)
      refine eventually_atTop.mpr ⟨M, fun n hn z hz ↦ ?_⟩
      rw [hα_eq n]
      exact hN (α n) (hM n hn) z hz
    have hc_shift := ht_shift.uniformCauchySeqOn
    rw [Metric.uniformCauchySeqOn_iff] at hc_shift ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hc_shift ε hε
    refine ⟨N + k, fun m hm n hn z hz ↦ ?_⟩
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le hm
    obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le hn
    have hm' : N ≤ m' + N := Nat.le_add_left N m'
    have hn' : N ≤ n' + N := Nat.le_add_left N n'
    rw [show N + k + m' = (m' + N) + k by ring, show N + k + n' = (n' + N) + k by ring]
    exact hN (m' + N) hm' (n' + N) hn' z hz
  have hmem_rad : ∀ z ∈ ball (0 : ℂ) 1, ∃ k : ℕ, z ∈ closedBall (0 : ℂ) (rad k) := by
    intro z hz
    have hz1 : 0 < 1 - ‖z‖ := sub_pos.mpr (mem_ball_zero_iff.mp hz)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hz1
    refine ⟨k, mem_closedBall_zero_iff.mpr ?_⟩
    have hk' : ((k + 2 : ℕ) : ℝ)⁻¹ ≤ 1 - ‖z‖ := by
      have hle : ((k + 2 : ℕ) : ℝ)⁻¹ ≤ ((k + 1 : ℕ) : ℝ)⁻¹ :=
        inv_anti₀ (by positivity) (by exact_mod_cast (by omega : k + 1 ≤ k + 2))
      exact hle.trans (by simpa [one_div] using hk.le)
    dsimp [rad]
    linarith
  let g : ℂ → ℂ := (ball (0 : ℂ) 1).indicator (fun z ↦ limUnder atTop (fun n ↦ f (φ n) z))
  have hpt : ∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun n ↦ f (φ n) z) atTop (𝓝 (g z)) := by
    intro z hz
    obtain ⟨k, hzk⟩ := hmem_rad z hz
    dsimp only [g]
    rw [indicator_of_mem hz]
    exact ((hcauchy k).cauchySeq hzk).tendsto_limUnder
  have hloc : TendstoLocallyUniformlyOn (fun n ↦ f (φ n)) g atTop (ball (0 : ℂ) 1) := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
    intro K hKsub hK
    obtain ⟨k, hKk⟩ : ∃ k : ℕ, K ⊆ closedBall (0 : ℂ) (rad k) := by
      by_cases hne : K.Nonempty
      · obtain ⟨z₀, hz₀, hmax⟩ := hK.exists_isMaxOn hne continuous_norm.continuousOn
        obtain ⟨k, hk⟩ := hmem_rad z₀ (hKsub hz₀)
        exact ⟨k, fun z hz ↦ mem_closedBall_zero_iff.mpr
          ((hmax hz).trans (mem_closedBall_zero_iff.mp hk))⟩
      · rw [not_nonempty_iff_eq_empty] at hne
        exact ⟨0, by simp [hne]⟩
    exact ((hcauchy k).mono hKk).tendstoUniformlyOn_of_tendsto fun z hz ↦ hpt z (hKsub hz)
  exact ⟨φ, g, hφ_mono, hloc.differentiableOn (Eventually.of_forall fun n ↦ hf_diff (φ n))
    isOpen_ball, hloc⟩

/-- Norm convergence in `DiskWeightedBanachSpace ν` implies pointwise convergence at every point
of `Metric.ball (0 : ℂ) 1`. -/
theorem DiskWeightedBanachSpace.tendsto_eval_of_tendsto {ν : ℂ → ℝ} [IsDiskWeight ν]
    {g : ℕ → DiskWeightedBanachSpace ν} {g₀ : DiskWeightedBanachSpace ν}
    (hg : Tendsto g atTop (𝓝 g₀)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Tendsto (fun n ↦ g n z) atTop (𝓝 (g₀ z)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hν : 0 < ν z := IsDiskWeight.pos (ν := ν) hz
  have hbound : ∀ n, ‖g n z - g₀ z‖ ≤ (ν z)⁻¹ * ‖g n - g₀‖ := fun n ↦ by
    have h1 := DiskWeightedBanachSpace.norm_eval_le (g n - g₀) hz
    rwa [DiskWeightedBanachSpace.sub_apply] at h1
  have ht0 : Tendsto (fun n ↦ (ν z)⁻¹ * ‖g n - g₀‖) atTop (𝓝 0) := by
    have hnorm := tendsto_iff_norm_sub_tendsto_zero.mp hg
    simpa [mul_zero] using hnorm.const_mul (ν z)⁻¹
  exact squeeze_zero (fun _ ↦ _root_.norm_nonneg _) hbound ht0

/-- If a bounded sequence in `DiskHInftySpace` converges locally uniformly on
`Metric.ball (0 : ℂ) 1` to `g`, then `g` agrees on `Metric.ball (0 : ℂ) 1` with an element of
`DiskHInftySpace` of norm at most `M`. -/
theorem DiskHInftySpace.exists_of_tendstoLocallyUniformlyOn {f : ℕ → DiskHInftySpace} {M : ℝ}
    (_hM_nn : 0 ≤ M) (hf_bd : ∀ n, ‖f n‖ ≤ M) {g : ℂ → ℂ}
    (hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hg_loc : TendstoLocallyUniformlyOn (fun n ↦ ⇑(f n)) g atTop (ball (0 : ℂ) 1)) :
    ∃ g₀ : DiskHInftySpace, (∀ z ∈ ball (0 : ℂ) 1, g₀ z = g z) ∧ ‖g₀‖ ≤ M := by
  have hpt : ∀ z ∈ ball (0 : ℂ) 1, (1 : ℝ) * ‖g z‖ ≤ M := fun z hz ↦ by
    have ht : Tendsto (fun n ↦ (1 : ℝ) * ‖f n z‖) atTop (𝓝 ((1 : ℝ) * ‖g z‖)) :=
      (hg_loc.tendsto_at hz).norm.const_mul 1
    refine le_of_tendsto ht (Eventually.of_forall fun n ↦ ?_)
    exact ((f n).mul_norm_apply_le_norm hz).trans (hf_bd n)
  let g₀ : DiskHInftySpace :=
    DiskWeightedBanachSpace.mkOfDifferentiableOn (fun _ ↦ 1) g hg_diff (C := M) hpt
  have hg₀_eq : ∀ z ∈ ball (0 : ℂ) 1, g₀ z = g z := fun z hz ↦
    DiskWeightedBanachSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _ hz
  refine ⟨g₀, hg₀_eq, DiskWeightedBanachSpace.norm_le_of_forall_mem_ball g₀ fun z hz ↦ ?_⟩
  rw [hg₀_eq z hz]
  exact hpt z hz

/-- If a bounded sequence in `DiskGrowthSpace α` converges locally uniformly on
`Metric.ball (0 : ℂ) 1` to `g`, then `g` agrees on `Metric.ball (0 : ℂ) 1` with an element of
`DiskGrowthSpace α` of norm at most `M`. -/
theorem DiskGrowthSpace.exists_of_tendstoLocallyUniformlyOn {α : ℝ} (_hα : 0 ≤ α)
    {f : ℕ → DiskGrowthSpace α} {M : ℝ} (_hM_nn : 0 ≤ M) (hf_bd : ∀ n, ‖f n‖ ≤ M) {g : ℂ → ℂ}
    (hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hg_loc : TendstoLocallyUniformlyOn (fun n ↦ ⇑(f n)) g atTop (ball (0 : ℂ) 1)) :
    ∃ g₀ : DiskGrowthSpace α, (∀ z ∈ ball (0 : ℂ) 1, g₀ z = g z) ∧ ‖g₀‖ ≤ M := by
  have hpt : ∀ z ∈ ball (0 : ℂ) 1, (1 - ‖z‖ ^ 2) ^ α * ‖g z‖ ≤ M := fun z hz ↦ by
    have ht : Tendsto (fun n ↦ (1 - ‖z‖ ^ 2) ^ α * ‖f n z‖) atTop
        (𝓝 ((1 - ‖z‖ ^ 2) ^ α * ‖g z‖)) :=
      (hg_loc.tendsto_at hz).norm.const_mul _
    refine le_of_tendsto ht (Eventually.of_forall fun n ↦ ?_)
    exact ((f n).mul_norm_apply_le_norm hz).trans (hf_bd n)
  let g₀ : DiskGrowthSpace α :=
    DiskWeightedBanachSpace.mkOfDifferentiableOn (fun z : ℂ ↦ (1 - ‖z‖ ^ 2) ^ α)
      g hg_diff (C := M) hpt
  have hg₀_eq : ∀ z ∈ ball (0 : ℂ) 1, g₀ z = g z := fun z hz ↦
    DiskWeightedBanachSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _ hz
  refine ⟨g₀, hg₀_eq, DiskWeightedBanachSpace.norm_le_of_forall_mem_ball g₀ fun z hz ↦ ?_⟩
  rw [hg₀_eq z hz]
  exact hpt z hz

/-- If a bounded sequence in `NormalizedWeightedBergmanSpace p α` converges locally uniformly on
`Metric.ball (0 : ℂ) 1` to `g`, then `g` agrees on `Metric.ball (0 : ℂ) 1` with an element of
`NormalizedWeightedBergmanSpace p α` of quasi-norm at most `M`. -/
theorem NormalizedWeightedBergmanSpace.exists_of_tendstoLocallyUniformlyOn {p α : ℝ}
    (hp : 0 < p) (_hα : -1 < α)
    {f : ℕ → NormalizedWeightedBergmanSpace p α} {M : ℝ} (hM_nn : 0 ≤ M)
    (hf_bd : ∀ n, ‖f n‖ ≤ M) {g : ℂ → ℂ} (hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hg_loc : TendstoLocallyUniformlyOn (fun n ↦ ⇑(f n)) g atTop (ball (0 : ℂ) 1)) :
    ∃ g₀ : NormalizedWeightedBergmanSpace p α,
      (∀ z ∈ ball (0 : ℂ) 1, g₀ z = g z) ∧ ‖g₀‖ ≤ M := by
  let g_ind : ℂ → ℂ := (ball (0 : ℂ) 1).indicator g
  have hg_ind_diff : DifferentiableOn ℂ g_ind (ball (0 : ℂ) 1) :=
    hg_diff.congr fun z hz ↦ indicator_of_mem hz g
  have hpoint_all : ∀ z : ℂ, Tendsto (fun n ↦ f n z) atTop (𝓝 (g_ind z)) := by
    intro z
    by_cases hz : z ∈ ball (0 : ℂ) 1
    · dsimp only [g_ind]
      rw [indicator_of_mem hz]
      exact hg_loc.tendsto_at hz
    · dsimp only [g_ind]
      rw [indicator_of_notMem hz]
      have h0 : (fun n : ℕ ↦ f n z) = fun _ ↦ 0 :=
        funext fun n ↦ (f n).eq_zero_of_notMem hz
      rw [h0]
      exact tendsto_const_nhds
  have hfatou :
      (∫⁻ z, ‖g_ind z‖ₑ ^ p ∂normalizedWeightedDiskAreaMeasure α) ≤ ENNReal.ofReal (M ^ p) := by
    have hliminf :
        (fun z : ℂ ↦ ‖g_ind z‖ₑ ^ p) =
          fun z : ℂ ↦ Filter.liminf (fun n : ℕ ↦ ‖f n z‖ₑ ^ p) atTop := by
      ext z
      have h1 : Tendsto (fun n : ℕ ↦ ‖f n z‖ₑ) atTop (𝓝 ‖g_ind z‖ₑ) :=
        (continuous_eNorm.tendsto (g_ind z)).comp (hpoint_all z)
      have ht : Tendsto (fun n : ℕ ↦ ‖f n z‖ₑ ^ p) atTop (𝓝 (‖g_ind z‖ₑ ^ p)) :=
        (ENNReal.continuous_rpow_const.tendsto ‖g_ind z‖ₑ).comp h1
      exact ht.liminf_eq.symm
    rw [hliminf]
    refine (MeasureTheory.lintegral_liminf_le' fun n ↦
      ((f n).measurable.eNorm.pow_const p).aemeasurable).trans ?_
    refine liminf_le_of_frequently_le' (Eventually.of_forall fun n ↦ ?_).frequently
    rw [NormalizedWeightedBergmanSpace.lintegral_enorm_rpow_eq_ofReal_norm_rpow hp (f n)]
    exact ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow (NormalizedWeightedBergmanSpace.norm_nonneg (f n)) (hf_bd n) hp.le)
  have hbound : (∫⁻ z in ball (0 : ℂ) 1, guardedEnormRpow p (g_ind z)
      ∂normalizedWeightedDiskAreaMeasure α) < ⊤ := by
    have hsub : (∫⁻ z in ball (0 : ℂ) 1, guardedEnormRpow p (g_ind z)
        ∂normalizedWeightedDiskAreaMeasure α) ≤
        ∫⁻ z, ‖g_ind z‖ₑ ^ p ∂normalizedWeightedDiskAreaMeasure α := by
      simp_rw [guardedEnormRpow_of_pos hp]
      exact (lintegral_mono_set (subset_univ (ball (0 : ℂ) 1))).trans_eq (setLIntegral_univ _)
    exact (hsub.trans hfatou).trans_lt ENNReal.ofReal_lt_top
  let g₀ : NormalizedWeightedBergmanSpace p α :=
    NormalizedWeightedBergmanSpace.mkOfDifferentiableOn p α g_ind hg_ind_diff hbound
  have hg₀_eq : ∀ z ∈ ball (0 : ℂ) 1, g₀ z = g z := fun z hz ↦ by
    rw [NormalizedWeightedBergmanSpace.mkOfDifferentiableOn_apply_of_mem
      p α g_ind hg_ind_diff hbound hz]
    exact indicator_of_mem hz g
  refine ⟨g₀, hg₀_eq, ?_⟩
  have hg₀_all : ∀ z : ℂ, g₀ z = g_ind z := fun z ↦ by
    by_cases hz : z ∈ ball (0 : ℂ) 1
    · dsimp only [g_ind]; rw [hg₀_eq z hz, indicator_of_mem hz]
    · dsimp only [g_ind]; rw [g₀.eq_zero_of_notMem hz, indicator_of_notMem hz]
  have hle_enn : ENNReal.ofReal (‖g₀‖ ^ p) ≤ ENNReal.ofReal (M ^ p) := by
    rw [← NormalizedWeightedBergmanSpace.lintegral_enorm_rpow_eq_ofReal_norm_rpow hp g₀]
    simpa only [hg₀_all] using hfatou
  have hrpow_le : ‖g₀‖ ^ p ≤ M ^ p :=
    (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hM_nn p)).mp hle_enn
  calc ‖g₀‖ = (‖g₀‖ ^ p) ^ (1 / p) := by
        rw [← Real.rpow_mul (NormalizedWeightedBergmanSpace.norm_nonneg g₀),
          mul_one_div_cancel hp.ne', Real.rpow_one]
    _ ≤ (M ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow (Real.rpow_nonneg (NormalizedWeightedBergmanSpace.norm_nonneg g₀) p)
          hrpow_le (by positivity)
    _ = M := by
        rw [← Real.rpow_mul hM_nn, mul_one_div_cancel hp.ne', Real.rpow_one]

/-- If a bounded sequence in `UnitDiscHardySpace p` converges locally uniformly on
`Metric.ball (0 : ℂ) 1` to `g`, then `g` agrees on `Metric.ball (0 : ℂ) 1` with an element of
`UnitDiscHardySpace p` of quasi-norm at most `M`. -/
theorem UnitDiscHardySpace.exists_of_tendstoLocallyUniformlyOn {p : ℝ} (hp : 0 < p) [Fact (0 < p)]
    {f : ℕ → UnitDiscHardySpace p} {M : ℝ} (hM_nn : 0 ≤ M) (hf_bd : ∀ n, ‖f n‖ ≤ M) {g : ℂ → ℂ}
    (hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hg_loc : TendstoLocallyUniformlyOn (fun n ↦ ⇑(f n)) g atTop (ball (0 : ℂ) 1)) :
    ∃ g₀ : UnitDiscHardySpace p, (∀ z ∈ ball (0 : ℂ) 1, g₀ z = g z) ∧ ‖g₀‖ ≤ M := by
  have hmean_le : ∀ r : ℝ, r ∈ Set.Ico (0 : ℝ) 1 →
      ∫ ψ : AddCircle (1 : ℝ),
        ‖g ((r : ℂ) * PolydiscHardyCore.circleChar ψ)‖ ^ p
          ∂PolydiscHardyCore.unitCircleMeasure ≤ M ^ p := fun r hr ↦ by
    have hK : IsCompact (closedBall (0 : ℂ) r) := isCompact_closedBall 0 r
    have hKsub : closedBall (0 : ℂ) r ⊆ ball (0 : ℂ) 1 := closedBall_subset_ball hr.2
    have hunif := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp hg_loc
      _ hKsub hK
    have hcont_g : Continuous (fun ψ : AddCircle (1 : ℝ) ↦
        ‖g ((r : ℂ) * PolydiscHardyCore.circleChar ψ)‖ ^ p) :=
      ((hg_diff.continuousOn.comp_continuous
        (continuous_const.mul PolydiscHardyCore.continuous_circleChar)
        (UnitDiscHardySpace.radial_mul_circleChar_mem_ball hr.1 hr.2)).norm).rpow_const
        fun _ ↦ Or.inr hp.le
    have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
    have hint_g : Integrable (fun ψ : AddCircle (1 : ℝ) ↦
        ‖g ((r : ℂ) * PolydiscHardyCore.circleChar ψ)‖ ^ p)
        PolydiscHardyCore.unitCircleMeasure :=
      hcont_g.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hcont_f : ∀ n, Continuous (fun ψ : AddCircle (1 : ℝ) ↦
        ‖f n ((r : ℂ) * PolydiscHardyCore.circleChar ψ)‖ ^ p) := fun n ↦
      (((f n).continuousOn.comp_continuous
        (continuous_const.mul PolydiscHardyCore.continuous_circleChar)
        (UnitDiscHardySpace.radial_mul_circleChar_mem_ball hr.1 hr.2)).norm).rpow_const
        fun _ ↦ Or.inr hp.le
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hcont_g.continuousOn
    rw [Metric.tendstoUniformlyOn_iff] at hunif
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hunif 1 zero_lt_one)
    have htend_int : Tendsto (fun n : ℕ ↦
        ∫ ψ : AddCircle (1 : ℝ),
          ‖f (n + N) ((r : ℂ) * PolydiscHardyCore.circleChar ψ)‖ ^ p
            ∂PolydiscHardyCore.unitCircleMeasure)
        atTop
        (𝓝 (∫ ψ : AddCircle (1 : ℝ),
          ‖g ((r : ℂ) * PolydiscHardyCore.circleChar ψ)‖ ^ p
            ∂PolydiscHardyCore.unitCircleMeasure)) := by
      refine tendsto_integral_of_dominated_convergence
        (fun _ ↦ (B ^ (1 / p) + 1) ^ p) (fun n ↦ (hcont_f (n + N)).aestronglyMeasurable)
        (integrable_const _) ?_ ?_
      · intro n
        refine Eventually.of_forall fun ψ ↦ ?_
        have hmem_cb : (r : ℂ) * PolydiscHardyCore.circleChar ψ ∈ closedBall (0 : ℂ) r := by
          rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
            PolydiscHardyCore.norm_circleChar, mul_one]
        have hdist : ‖g ((r : ℂ) * PolydiscHardyCore.circleChar ψ) -
            f (n + N) ((r : ℂ) * PolydiscHardyCore.circleChar ψ)‖ < 1 := by
          simpa [dist_eq_norm] using hN (n + N) (Nat.le_add_left N n) _ hmem_cb
        have hg_psi : ‖g ((r : ℂ) * PolydiscHardyCore.circleChar ψ)‖ ≤ B ^ (1 / p) := by
          have h1 : ‖g ((r : ℂ) * PolydiscHardyCore.circleChar ψ)‖ ^ p ≤ B := by
            simpa [Real.norm_of_nonneg (Real.rpow_nonneg (_root_.norm_nonneg _) p)]
              using hB ψ trivial
          calc ‖g ((r : ℂ) * PolydiscHardyCore.circleChar ψ)‖
              = (‖g ((r : ℂ) * PolydiscHardyCore.circleChar ψ)‖ ^ p) ^ (1 / p) := by
                rw [← Real.rpow_mul (_root_.norm_nonneg _), mul_one_div_cancel hp.ne',
                  Real.rpow_one]
            _ ≤ B ^ (1 / p) :=
                Real.rpow_le_rpow (Real.rpow_nonneg (_root_.norm_nonneg _) p) h1 (by positivity)
        have hf_psi : ‖f (n + N) ((r : ℂ) * PolydiscHardyCore.circleChar ψ)‖ ≤
            B ^ (1 / p) + 1 := by
          have h1 : ‖f (n + N) ((r : ℂ) * PolydiscHardyCore.circleChar ψ)‖ =
              ‖g ((r : ℂ) * PolydiscHardyCore.circleChar ψ) -
                (g ((r : ℂ) * PolydiscHardyCore.circleChar ψ) -
                  f (n + N) ((r : ℂ) * PolydiscHardyCore.circleChar ψ))‖ := by
            congr 1; ring
          rw [h1]
          exact (norm_sub_le _ _).trans (by linarith)
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (_root_.norm_nonneg _) p)]
        exact Real.rpow_le_rpow (_root_.norm_nonneg _) hf_psi hp.le
      · refine Eventually.of_forall fun ψ ↦ ?_
        have hmem_b := UnitDiscHardySpace.radial_mul_circleChar_mem_ball hr.1 hr.2 ψ
        have ht := (hg_loc.tendsto_at hmem_b).comp (tendsto_add_atTop_nat N)
        exact ht.norm.rpow_const (Or.inr hp.le)
    refine le_of_tendsto htend_int (Eventually.of_forall fun n ↦ ?_)
    have hmean_eq :
        (∫ ψ : AddCircle (1 : ℝ),
          ‖f (n + N) ((r : ℂ) * PolydiscHardyCore.circleChar ψ)‖ ^ p
            ∂PolydiscHardyCore.unitCircleMeasure) =
        polydiscRadialMean p (f (n + N)).toPolydisc (fun _ ↦ r) := by
      have hcont_1 : Continuous (fun θ : Fin 1 → AddCircle (1 : ℝ) ↦
          ‖(f (n + N)).toPolydisc (polydiscRadialPoint (fun _ ↦ r) θ)‖ ^ p) :=
        (((f (n + N)).toPolydisc.continuousOn.comp_continuous
          (continuous_polydiscRadialPoint (fun _ ↦ r))
          (polydiscRadialPoint_mem_unitPolydisc
            fun _ ↦ hr)).norm).rpow_const fun _ ↦ Or.inr hp.le
      have hint_1 : Integrable (fun θ : Fin 1 → AddCircle (1 : ℝ) ↦
          ‖(f (n + N)).toPolydisc (polydiscRadialPoint (fun _ ↦ r) θ)‖ ^ p)
          (polydiscTorusMeasure 1) :=
        hcont_1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [polydiscRadialMean_def, integral_polydiscTorusMeasure_finOne hint_1]
      have hpt_eq : (fun ψ : AddCircle (1 : ℝ) ↦
          ‖f (n + N) ((r : ℂ) * PolydiscHardyCore.circleChar ψ)‖ ^ p) =
          fun ψ : AddCircle (1 : ℝ) ↦
            ‖(f (n + N)).toPolydisc (polydiscRadialPoint (fun _ ↦ r) (fun _ ↦ ψ))‖ ^ p := by
        ext ψ
        have hrad : polydiscRadialPoint (fun _ ↦ r) (fun _ ↦ ψ) =
            fun _ : Fin 1 ↦ (r : ℂ) * PolydiscHardyCore.circleChar ψ := by
          ext i; fin_cases i; simp [polydiscRadialPoint_apply, PolydiscHardyCore.circleChar_def]
        rw [hrad, UnitDiscHardySpace.toPolydisc_apply]
      rw [hpt_eq]
    rw [hmean_eq]
    calc polydiscRadialMean p (f (n + N)).toPolydisc (fun _ ↦ r)
        ≤ ‖f (n + N)‖ ^ p :=
          PolydiscHardy.polydiscRadialMean_le_norm_rpow (f (n + N)).toPolydisc fun _ ↦ hr
      _ ≤ M ^ p := Real.rpow_le_rpow (UnitDiscHardySpace.norm_nonneg (f (n + N)))
          (hf_bd (n + N)) hp.le
  let g₀ : UnitDiscHardySpace p :=
    UnitDiscHardySpace.mkOfDifferentiableOn p g hg_diff ⟨M ^ p, hmean_le⟩
  have hg₀_eq : ∀ z ∈ ball (0 : ℂ) 1, g₀ z = g z := fun z hz ↦
    UnitDiscHardySpace.mkOfDifferentiableOn_apply_of_mem p g hg_diff ⟨M ^ p, hmean_le⟩ hz
  refine ⟨g₀, hg₀_eq, ?_⟩
  have hrpow_le : ‖g₀‖ ^ p ≤ M ^ p := by
    let _ : Nonempty {r : Fin 1 → ℝ // ∀ i, r i ∈ Set.Ico (0 : ℝ) 1} :=
      ⟨⟨0, fun _ ↦ ⟨le_rfl, zero_lt_one⟩⟩⟩
    rw [UnitDiscHardySpace.norm_def, PolydiscHardy.norm_rpow_eq_iSup]
    refine ciSup_le fun r ↦ ?_
    have hcont_1 : Continuous (fun θ : Fin 1 → AddCircle (1 : ℝ) ↦
        ‖g₀.toPolydisc (polydiscRadialPoint r.1 θ)‖ ^ p) :=
      ((g₀.toPolydisc.continuousOn.comp_continuous
        (continuous_polydiscRadialPoint r.1)
        (polydiscRadialPoint_mem_unitPolydisc r.2)).norm).rpow_const fun _ ↦ Or.inr hp.le
    have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
    have hint_1 : Integrable (fun θ : Fin 1 → AddCircle (1 : ℝ) ↦
        ‖g₀.toPolydisc (polydiscRadialPoint r.1 θ)‖ ^ p)
        (polydiscTorusMeasure 1) :=
      hcont_1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [polydiscRadialMean_def, integral_polydiscTorusMeasure_finOne hint_1]
    have hpt : ∀ ψ : AddCircle (1 : ℝ),
        ‖g₀.toPolydisc (polydiscRadialPoint r.1 (fun _ ↦ ψ))‖ ^ p =
          ‖g ((r.1 0 : ℂ) * PolydiscHardyCore.circleChar ψ)‖ ^ p := fun ψ ↦ by
      have hmem := UnitDiscHardySpace.radial_mul_circleChar_mem_ball (r.2 0).1 (r.2 0).2 ψ
      have hrad : polydiscRadialPoint r.1 (fun _ ↦ ψ) =
          fun _ : Fin 1 ↦ (r.1 0 : ℂ) * PolydiscHardyCore.circleChar ψ := by
        ext i; fin_cases i; simp [polydiscRadialPoint_apply, PolydiscHardyCore.circleChar_def]
      rw [hrad, UnitDiscHardySpace.toPolydisc_apply, hg₀_eq _ hmem]
    simp_rw [hpt]
    exact hmean_le (r.1 0) (r.2 0)
  calc ‖g₀‖ = (‖g₀‖ ^ p) ^ (1 / p) := by
        rw [← Real.rpow_mul (UnitDiscHardySpace.norm_nonneg g₀),
          mul_one_div_cancel hp.ne', Real.rpow_one]
    _ ≤ (M ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow (Real.rpow_nonneg (UnitDiscHardySpace.norm_nonneg g₀) p) hrpow_le
          (by positivity)
    _ = M := by
        rw [← Real.rpow_mul hM_nn, mul_one_div_cancel hp.ne', Real.rpow_one]

end MontelAndClosure

end Complex
