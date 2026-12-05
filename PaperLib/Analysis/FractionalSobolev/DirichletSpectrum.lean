module

public import PaperLib.Analysis.FractionalSobolev.ExteriorDirichlet
public import PaperLib.Analysis.FractionalSobolev.Truncation
public import PaperLib.Analysis.Variational.DirectMethod
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Sequences
import TauCeti.Analysis.InnerProductSpace.Variational.Rayleigh
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Bounded-Domain Fractional Dirichlet Space, Compactness, Maximum Principle, and Principal Eigenpair

For a nontrivial finite-dimensional real inner product space `E`, fractional order `0 < s < 1`, and
a bounded domain `Ω ⊆ E`, this module constructs the homogeneous Dirichlet fractional Sobolev
Hilbert space `TauCeti.RealFracSobolev.DirichletSpace` (`H_0^s(Ω)`) and develops its compact
embedding, lattice/order, weak maximum principle, principal spectral, and smooth interior cutoff
theory:

1. **Homogeneous Dirichlet fractional Sobolev Hilbert space (`DirichletSpace`)**:
   elements `u : RealFracSobolev E s` vanishing a.e. outside `Ω`, with inner product
   `⟪u, v⟫_ℝ = u.val.fracDirichletForm v.val`, norm `‖u‖² = u.val.fracSeminormSq`, topological
   isomorphism `toZeroOutsideCLE : DirichletSpace hs₀ hs₁ hΩ ≃L[ℝ] zeroOutsideSubmodule E s Ω`,
   Hilbert completeness, continuous embeddings `toFracSobolevCLM`, `toL2CLM`, `toLpQCLM`, weak
   sequential compactness, strong `L²` / subcritical `L^q` weak-to-strong convergence, compact
   operators `toL2CLM` / `toLpQCLM`, and smooth compact-support lifts `ofCompactSupport`.
2. **Lattice operations, weak maximum principle, and nonnegative cone (`nonnegCone`)**:
   pointwise `abs`, level truncation `posPartSub`, positive/negative parts `posPart` / `negPart`,
   the weak maximum principle `nonneg_ae_of_inner_nonneg`, closedness/convexity/weak sequential
   closedness of `nonnegCone`, and empty norm interior `interior_nonnegCone_eq_empty` for nonempty
   open bounded `Ω` with `2 * s < dim E`.
3. **Principal Dirichlet eigenpair (`dirichletPrincipalEigval`, `dirichletPrincipalEigfun`)**:
   Rayleigh variational minimization yields `0 < λ₁^s(Ω)`, nonnegative `L²`-normalized `φ₁` solving
   `⟪φ₁, v⟫_ℝ = λ₁^s(Ω) * ⟪toL2CLM φ₁, toL2CLM v⟫_ℝ`, and strict pairing positivity
   `0 < ⟪toL2CLM v, toL2CLM φ₁⟫_ℝ` for every nonzero nonnegative `v`.
4. **Smooth compactly supported interior cutoff (`exists_smooth_cutoff_near_measure`)**:
   for open bounded `Ω` and `ε > 0`, constructs `w : DirichletSpace hs₀ hs₁ hΩ` with
   `0 ≤ w ≤ 1` a.e. and `volume.real {x ∈ Ω | w x ≠ 1} < ε`.

## Main declarations

* `TauCeti.RealFracSobolev.DirichletSpace`, `DirichletSpace.instAddCommGroup`,
  `DirichletSpace.instModuleReal`, `DirichletSpace.instNormedAddCommGroup`,
  `DirichletSpace.instInnerProductSpace`, `DirichletSpace.instCompleteSpace`,
  `DirichletSpace.inner_eq`, `DirichletSpace.norm_sq_eq`, `DirichletSpace.toZeroOutsideCLE`,
  `DirichletSpace.toFracSobolevCLM`, `DirichletSpace.toL2CLM`, `DirichletSpace.toLpQCLM`,
  `DirichletSpace.toLpQCLM_ae`, `DirichletSpace.ofCompactSupport`.
* `DirichletSpace.exists_weak_tendsto_subseq`, `DirichletSpace.tendsto_toFracSobolev_weak`,
  `DirichletSpace.tendsto_toL2_of_weak`, `DirichletSpace.isCompactOperator_toL2CLM`,
  `DirichletSpace.tendsto_toLpQ_of_weak`,
  `DirichletSpace.tendsto_setIntegral_abs_sub_rpow_zero_of_weak`,
  `DirichletSpace.isCompactOperator_toLpQCLM`.
* `DirichletSpace.abs`, `DirichletSpace.posPartSub`, `DirichletSpace.posPart`,
  `DirichletSpace.negPart`, `DirichletSpace.nonneg_ae_of_inner_nonneg`,
  `DirichletSpace.nonnegCone`, `DirichletSpace.isClosed_nonnegCone`,
  `DirichletSpace.convex_nonnegCone`, `DirichletSpace.isWeakSeqClosed_nonnegCone`,
  `DirichletSpace.zero_mem_nonnegCone`, `DirichletSpace.interior_nonnegCone_eq_empty`.
* `DirichletSpace.dirichletPrincipalEigval`, `DirichletSpace.dirichletPrincipalEigfun`,
  `DirichletSpace.dirichletPrincipalEigval_pos`,
  `DirichletSpace.dirichletPrincipalEigval_mul_norm_toL2_sq_le`,
  `DirichletSpace.norm_toL2_dirichletPrincipalEigfun`,
  `DirichletSpace.dirichletPrincipalEigfun_ne_zero`,
  `DirichletSpace.norm_dirichletPrincipalEigfun_sq`,
  `DirichletSpace.dirichletPrincipalEigfun_nonneg_ae`,
  `DirichletSpace.inner_dirichletPrincipalEigfun`,
  `DirichletSpace.inner_toL2_dirichletPrincipalEigfun_pos`,
  `DirichletSpace.exists_smooth_cutoff_near_measure`.
-/

public section

noncomputable section

open PaperLib (RealFracSobolev)
open PaperLib.RealFracSobolev
open PaperLib.FractionalSobolev
namespace TauCeti.RealFracSobolev

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Real Topology

/-! ### Part 1: Homogeneous Dirichlet Fractional Sobolev Space `DirichletSpace` -/

/-- The homogeneous Dirichlet fractional Sobolev Hilbert space `H_0^s(Ω)` for `0 < s < 1` on a
bounded set `Ω ⊆ E`, consisting of elements `val : RealFracSobolev E s` vanishing almost everywhere
outside `Ω` (`val ∈ zeroOutsideSubmodule E s Ω`). -/
@[ext]
structure DirichletSpace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) {Ω : Set E} (hΩ : Bornology.IsBounded Ω) where
  /-- The underlying global fractional Sobolev element in `RealFracSobolev E s`. -/
  val : RealFracSobolev E s
  /-- Proof that `val` vanishes almost everywhere outside `Ω`. -/
  mem : val ∈ zeroOutsideSubmodule E s Ω

namespace DirichletSpace

section Algebraic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {s : ℝ} {hs₀ : 0 < s} {hs₁ : s < 1} {Ω : Set E} {hΩ : Bornology.IsBounded Ω}

/-- Coercion to a pointwise representative `E → ℝ` via `u.val.toLp`. -/
instance : CoeFun (DirichletSpace hs₀ hs₁ hΩ) (fun _ ↦ E → ℝ) where coe u := u.val.toLp

/-- Evaluation of the coercion `u : E → ℝ` agrees with `u.val.toLp x`. -/
theorem coe_apply (u : DirichletSpace hs₀ hs₁ hΩ) (x : E) : u x = u.val.toLp x := by rfl

/-- The forgetful map `DirichletSpace.val` into `RealFracSobolev E s` is injective. -/
theorem val_injective :
    Function.Injective (val (E := E) (hs₀ := hs₀) (hs₁ := hs₁) (hΩ := hΩ)) :=
  fun _ _ h ↦ DirichletSpace.ext h

/-- Zero element of `DirichletSpace`. -/
instance : Zero (DirichletSpace hs₀ hs₁ hΩ) where
  zero := ⟨0, (zeroOutsideSubmodule E s Ω).zero_mem⟩

/-- Addition on `DirichletSpace`. -/
instance : Add (DirichletSpace hs₀ hs₁ hΩ) where
  add u v := ⟨u.val + v.val, (zeroOutsideSubmodule E s Ω).add_mem u.mem v.mem⟩

/-- Negation on `DirichletSpace`. -/
instance : Neg (DirichletSpace hs₀ hs₁ hΩ) where
  neg u := ⟨-u.val, (zeroOutsideSubmodule E s Ω).neg_mem u.mem⟩

/-- Subtraction on `DirichletSpace`. -/
instance : Sub (DirichletSpace hs₀ hs₁ hΩ) where
  sub u v := ⟨u.val - v.val, (zeroOutsideSubmodule E s Ω).sub_mem u.mem v.mem⟩

/-- Real scalar multiplication on `DirichletSpace`. -/
instance : SMul ℝ (DirichletSpace hs₀ hs₁ hΩ) where
  smul c u := ⟨c • u.val, (zeroOutsideSubmodule E s Ω).smul_mem c u.mem⟩

/-- Natural scalar multiplication on `DirichletSpace`. -/
instance : SMul ℕ (DirichletSpace hs₀ hs₁ hΩ) where
  smul n u := ⟨n • u.val, (zeroOutsideSubmodule E s Ω).toAddSubmonoid.nsmul_mem u.mem n⟩

/-- Integer scalar multiplication on `DirichletSpace`. -/
instance : SMul ℤ (DirichletSpace hs₀ hs₁ hΩ) where
  smul n u := ⟨n • u.val, (zeroOutsideSubmodule E s Ω).toAddSubgroup.zsmul_mem u.mem n⟩

@[simp] theorem val_zero : (0 : DirichletSpace hs₀ hs₁ hΩ).val = 0 := by rfl

@[simp] theorem val_add (u v : DirichletSpace hs₀ hs₁ hΩ) : (u + v).val = u.val + v.val := by rfl

@[simp] theorem val_neg (u : DirichletSpace hs₀ hs₁ hΩ) : (-u).val = -u.val := by rfl

@[simp] theorem val_sub (u v : DirichletSpace hs₀ hs₁ hΩ) : (u - v).val = u.val - v.val := by rfl

@[simp] theorem val_smul (c : ℝ) (u : DirichletSpace hs₀ hs₁ hΩ) :
    (c • u).val = c • u.val := by rfl

/-- Additive commutative group structure on `DirichletSpace`. -/
instance instAddCommGroup : AddCommGroup (DirichletSpace hs₀ hs₁ hΩ) :=
  fast_instance% val_injective.addCommGroup _ val_zero val_add val_neg val_sub
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Real vector space structure on `DirichletSpace`. -/
instance instModuleReal : Module ℝ (DirichletSpace hs₀ hs₁ hΩ) :=
  fast_instance% val_injective.module ℝ
    { toFun := val, map_zero' := val_zero, map_add' := val_add } val_smul

/-- Smooth compactly supported lift `C_c^∞(Ω) → DirichletSpace hs₀ hs₁ hΩ` whenever
`tsupport f ⊆ Ω`. -/
def ofCompactSupport (hs₀ : 0 < s) (hs₁ : s < 1) (hΩ : Bornology.IsBounded Ω)
    {f : E → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f) (hsupp : tsupport f ⊆ Ω) :
    DirichletSpace hs₀ hs₁ hΩ :=
  ⟨RealFracSobolev.ofCompactSupport hf hc,
    smoothCompactSubmodule_le_zeroOutsideSubmodule s Ω
      (ofCompactSupport_mem_smoothCompactSubmodule hf hc hsupp)⟩

@[simp]
theorem val_ofCompactSupport {f : E → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f)
    (hsupp : tsupport f ⊆ Ω) :
    (ofCompactSupport hs₀ hs₁ hΩ hf hc hsupp).val = RealFracSobolev.ofCompactSupport hf hc := by
  rfl

/-- The `L²` representative of `ofCompactSupport` agrees almost everywhere with `f`. -/
theorem ofCompactSupport_toLp_ae {f : E → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hc : HasCompactSupport f) (hsupp : tsupport f ⊆ Ω) :
    ((ofCompactSupport hs₀ hs₁ hΩ hf hc hsupp).val.toLp : E → ℝ) =ᵐ[volume] f :=
  RealFracSobolev.ofCompactSupport_toLp_ae hf hc

end Algebraic

section HilbertStructure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
  {s : ℝ} {hs₀ : 0 < s} {hs₁ : s < 1} {Ω : Set E} {hΩ : Bornology.IsBounded Ω}

/-- Real inner product space core on `DirichletSpace` induced by the homogeneous fractional
Dirichlet bilinear form `⟪u, v⟫_ℝ = u.val.fracDirichletForm v.val`. -/
abbrev innerCore : InnerProductSpace.Core ℝ (DirichletSpace hs₀ hs₁ hΩ) where
  inner u v := u.val.fracDirichletForm v.val
  conj_inner_symm u v := by simp only [conj_trivial, fracDirichletForm_symm]
  re_inner_nonneg u := by
    simp only [RCLike.re_to_real]
    exact fracSeminormSq_def u.val ▸ fracSeminormSq_nonneg u.val
  definite u hu :=
    val_injective (((fracSeminormSq_eq_zero_iff hs₀.le u.val).mp
      ((fracSeminormSq_def u.val).trans hu)).trans val_zero.symm)
  add_left u v w := fracDirichletForm_add_left u.val v.val w.val
  smul_left u v r := by simp only [val_smul, fracDirichletForm_smul_left, conj_trivial]

/-- Normed additive commutative group structure on `DirichletSpace`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (DirichletSpace hs₀ hs₁ hΩ) :=
  fast_instance% InnerProductSpace.Core.toNormedAddCommGroup (cd := innerCore)

/-- Real inner product space structure on `DirichletSpace`. -/
instance instInnerProductSpace : InnerProductSpace ℝ (DirichletSpace hs₀ hs₁ hΩ) :=
  fast_instance% InnerProductSpace.ofCore innerCore.toCore

/-- Explicit formula for the inner product on `DirichletSpace`. -/
theorem inner_eq (u v : DirichletSpace hs₀ hs₁ hΩ) :
    ⟪u, v⟫_ℝ = u.val.fracDirichletForm v.val := by rfl

/-- Explicit formula for the squared norm on `DirichletSpace`. -/
theorem norm_sq_eq (u : DirichletSpace hs₀ hs₁ hΩ) :
    ‖u‖ ^ 2 = u.val.fracSeminormSq := by
  rw [← real_inner_self_eq_norm_sq, inner_eq, fracSeminormSq_def]

/-- The homogeneous Dirichlet norm is bounded by the full `H^s(E)` norm: `‖u‖ ≤ ‖u.val‖`. -/
theorem norm_le_val (u : DirichletSpace hs₀ hs₁ hΩ) : ‖u‖ ≤ ‖u.val‖ :=
  le_of_sq_le_sq (by rw [norm_sq_eq]; exact fracSeminormSq_le_norm_sq u.val) (norm_nonneg u.val)

/-- Canonical continuous linear isomorphism
`DirichletSpace hs₀ hs₁ hΩ ≃L[ℝ] zeroOutsideSubmodule E s Ω` witnessing norm equivalence via the
unconditional bounded-domain fractional Poincaré inequality. -/
def toZeroOutsideCLE (hs₀ : 0 < s) (hs₁ : s < 1) (hΩ : Bornology.IsBounded Ω) :
    DirichletSpace hs₀ hs₁ hΩ ≃L[ℝ] zeroOutsideSubmodule E s Ω :=
  let hpoinc := exists_norm_sq_le_fracSeminormSq_of_isBounded (E := E) hs₀ hs₁ hΩ
  let C := hpoinc.choose
  let fwd : DirichletSpace hs₀ hs₁ hΩ →L[ℝ] zeroOutsideSubmodule E s Ω :=
    LinearMap.mkContinuous
      { toFun := fun u ↦ ⟨u.val, u.mem⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      (Real.sqrt C) fun u ↦ by
        have hsq : ‖(⟨u.val, u.mem⟩ : zeroOutsideSubmodule E s Ω)‖ ^ 2 ≤
            (Real.sqrt C * ‖u‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hpoinc.choose_spec.1.le, norm_sq_eq]
          exact hpoinc.choose_spec.2 u.val u.mem
        exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg u))
  let bwd : zeroOutsideSubmodule E s Ω →L[ℝ] DirichletSpace hs₀ hs₁ hΩ :=
    LinearMap.mkContinuous
      { toFun := fun w ↦ ⟨w.1, w.2⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      1 fun w ↦ by rw [one_mul]; exact norm_le_val (⟨w.1, w.2⟩ : DirichletSpace hs₀ hs₁ hΩ)
  ContinuousLinearEquiv.equivOfInverse fwd bwd (fun _ ↦ rfl) (fun _ ↦ rfl)

@[simp]
theorem toZeroOutsideCLE_apply (u : DirichletSpace hs₀ hs₁ hΩ) :
    (toZeroOutsideCLE hs₀ hs₁ hΩ u).1 = u.val := by rfl

@[simp]
theorem toZeroOutsideCLE_symm_apply (w : zeroOutsideSubmodule E s Ω) :
    ((toZeroOutsideCLE hs₀ hs₁ hΩ).symm w).val = w.1 := by rfl

/-- `DirichletSpace hs₀ hs₁ hΩ` is a complete real Hilbert space. -/
instance instCompleteSpace : CompleteSpace (DirichletSpace hs₀ hs₁ hΩ) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  let e := toZeroOutsideCLE hs₀ hs₁ hΩ
  obtain ⟨w₀, hw₀⟩ :=
    cauchySeq_tendsto_of_complete (e.toContinuousLinearMap.uniformContinuous.comp_cauchySeq hu)
  exact ⟨e.symm w₀,
    ((e.symm.continuous.tendsto w₀).comp hw₀).congr fun n ↦ e.symm_apply_apply (u n)⟩

/-- Continuous real-linear inclusion `DirichletSpace hs₀ hs₁ hΩ →L[ℝ] RealFracSobolev E s`. -/
def toFracSobolevCLM (hs₀ : 0 < s) (hs₁ : s < 1) (hΩ : Bornology.IsBounded Ω) :
    DirichletSpace hs₀ hs₁ hΩ →L[ℝ] RealFracSobolev E s :=
  (zeroOutsideSubmodule E s Ω).subtypeL.comp (toZeroOutsideCLE hs₀ hs₁ hΩ).toContinuousLinearMap

@[simp]
theorem toFracSobolevCLM_apply (u : DirichletSpace hs₀ hs₁ hΩ) :
    toFracSobolevCLM hs₀ hs₁ hΩ u = u.val := by rfl

/-- Continuous real-linear `L²` embedding `DirichletSpace hs₀ hs₁ hΩ →L[ℝ] Lp ℝ 2 volume`. -/
def toL2CLM (hs₀ : 0 < s) (hs₁ : s < 1) (hΩ : Bornology.IsBounded Ω) :
    DirichletSpace hs₀ hs₁ hΩ →L[ℝ] Lp ℝ 2 (volume : Measure E) :=
  RealFracSobolev.toLpCLM.comp (toFracSobolevCLM hs₀ hs₁ hΩ)

@[simp]
theorem toL2CLM_apply (u : DirichletSpace hs₀ hs₁ hΩ) :
    toL2CLM hs₀ hs₁ hΩ u = u.val.toLp := by
  simp only [toL2CLM, ContinuousLinearMap.comp_apply, toFracSobolevCLM_apply,
    RealFracSobolev.toLpCLM_apply]

/-- The `L²` embedding `toL2CLM` is injective. -/
theorem toL2CLM_injective : Function.Injective (toL2CLM (E := E) hs₀ hs₁ hΩ) :=
  fun _ _ h ↦ val_injective (RealFracSobolev.toLp_injective (by simpa only [toL2CLM_apply] using h))

/-- Continuous real-linear `L^q` embedding
`DirichletSpace hs₀ hs₁ hΩ →L[ℝ] Lp ℝ (ENNReal.ofReal q) volume` for `2 * s < dim E` and
`2 ≤ q ≤ critExp E s`. -/
def toLpQCLM (hs₀ : 0 < s) (hs₁ : s < 1) (hΩ : Bornology.IsBounded Ω)
    (hN : 2 * s < Module.finrank ℝ E) {q : ℝ} (hq2 : 2 ≤ q) (hqr : q ≤ critExp E s)
    [Fact (1 ≤ ENNReal.ofReal q)] :
    DirichletSpace hs₀ hs₁ hΩ →L[ℝ] Lp ℝ (ENNReal.ofReal q) (volume : Measure E) :=
  (RealFracSobolev.toLpQCLM hs₀ hN hq2 hqr).comp (toFracSobolevCLM hs₀ hs₁ hΩ)

@[simp]
theorem toLpQCLM_apply (hN : 2 * s < Module.finrank ℝ E) {q : ℝ} (hq2 : 2 ≤ q)
    (hqr : q ≤ critExp E s) [Fact (1 ≤ ENNReal.ofReal q)] (u : DirichletSpace hs₀ hs₁ hΩ) :
    toLpQCLM hs₀ hs₁ hΩ hN hq2 hqr u = RealFracSobolev.toLpQCLM hs₀ hN hq2 hqr u.val := by rfl

/-- The image of `u` under `toLpQCLM` agrees almost everywhere with `u.val.toLp`. -/
theorem toLpQCLM_ae (hN : 2 * s < Module.finrank ℝ E) {q : ℝ} (hq2 : 2 ≤ q)
    (hqr : q ≤ critExp E s) [Fact (1 ≤ ENNReal.ofReal q)] (u : DirichletSpace hs₀ hs₁ hΩ) :
    (toLpQCLM hs₀ hs₁ hΩ hN hq2 hqr u : E → ℝ) =ᵐ[volume] u.val.toLp :=
  RealFracSobolev.toLpQCLM_ae hs₀ hN hq2 hqr u.val

/-! ### Weak Compactness and Compact `L²` / Subcritical `L^q` Embeddings -/

/-- Weak sequential compactness: every norm-bounded sequence in `DirichletSpace` admits a weakly
convergent subsequence. -/
theorem exists_weak_tendsto_subseq {u : ℕ → DirichletSpace hs₀ hs₁ hΩ}
    (hbdd : ∃ B : ℝ, ∀ n, ‖u n‖ ≤ B) :
    ∃ (u₀ : DirichletSpace hs₀ hs₁ hΩ) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun n ↦ toWeakSpace ℝ (DirichletSpace hs₀ hs₁ hΩ) (u (φ n))) atTop
        (𝓝 (toWeakSpace ℝ (DirichletSpace hs₀ hs₁ hΩ) u₀)) := by
  obtain ⟨B, hB⟩ := hbdd
  have hcmp : IsCompact (toWeakSpace ℝ (DirichletSpace hs₀ hs₁ hΩ) ''
      closedBall (0 : DirichletSpace hs₀ hs₁ hΩ) B) :=
    isCompact_toWeakSpace_closedBall surjective_inclusionInDoubleDual_of_innerProductSpace 0 B
  obtain ⟨_, ⟨u₀, _, rfl⟩, φ, hφ, hlim⟩ := isSeqCompact_toWeakSpace_of_isCompact hcmp
    (x := fun n ↦ toWeakSpace ℝ (DirichletSpace hs₀ hs₁ hΩ) (u n))
    (fun n ↦ ⟨u n, mem_closedBall_zero_iff.mpr (hB n), rfl⟩)
  exact ⟨u₀, φ, hφ, hlim⟩

/-- Weak convergence in `DirichletSpace` implies weak convergence of `val` in
`RealFracSobolev E s`. -/
theorem tendsto_toFracSobolev_weak {u : ℕ → DirichletSpace hs₀ hs₁ hΩ}
    {u₀ : DirichletSpace hs₀ hs₁ hΩ}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ (DirichletSpace hs₀ hs₁ hΩ) (u n)) atTop
      (𝓝 (toWeakSpace ℝ (DirichletSpace hs₀ hs₁ hΩ) u₀))) :
    Tendsto (fun n ↦ toWeakSpace ℝ (RealFracSobolev E s) (u n).val) atTop
      (𝓝 (toWeakSpace ℝ (RealFracSobolev E s) u₀.val)) := by
  rw [tendsto_toWeakSpace_iff_forall_eval_tendsto] at hw ⊢
  intro f
  simpa only [ContinuousLinearMap.comp_apply, toFracSobolevCLM_apply] using
    hw (f.comp (toFracSobolevCLM hs₀ hs₁ hΩ))

/-- **Weak-to-strong convergence in `L²(E)`**: weak convergence `u n ⇀ u₀` in `DirichletSpace`
implies strong convergence `toL2CLM (u n) → toL2CLM u₀` in `Lp ℝ 2 volume` for all `0 < s < 1`. -/
theorem tendsto_toL2_of_weak {u : ℕ → DirichletSpace hs₀ hs₁ hΩ}
    {u₀ : DirichletSpace hs₀ hs₁ hΩ}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ (DirichletSpace hs₀ hs₁ hΩ) (u n)) atTop
      (𝓝 (toWeakSpace ℝ (DirichletSpace hs₀ hs₁ hΩ) u₀))) :
    Tendsto (fun n ↦ toL2CLM hs₀ hs₁ hΩ (u n)) atTop (𝓝 (toL2CLM hs₀ hs₁ hΩ u₀)) := by
  obtain ⟨R, hR⟩ := hΩ.subset_ball (0 : E)
  have hball := RealFracSobolev.tendsto_setIntegral_sq_sub_zero_of_weak hs₀ R
    (tendsto_toFracSobolev_weak hw)
  have hsq : ∀ n : ℕ, ‖toL2CLM hs₀ hs₁ hΩ (u n) - toL2CLM hs₀ hs₁ hΩ u₀‖ ^ 2 =
      ∫ x in ball (0 : E) R, ((u n).val.toLp x - u₀.val.toLp x) ^ 2 := fun n ↦ by
    have hcompl : ∀ᵐ x ∂volume, x ∉ ball (0 : E) R →
        ((u n).val.toLp x - u₀.val.toLp x) ^ 2 = 0 := by
      filter_upwards [mem_zeroOutsideSubmodule_iff.mp (u n).mem,
        mem_zeroOutsideSubmodule_iff.mp u₀.mem] with x h1 h2 hx
      rw [h1 fun h ↦ hx (hR h), h2 fun h ↦ hx (hR h), sub_self, zero_pow two_ne_zero]
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    calc (∫ x : E, ⟪(toL2CLM hs₀ hs₁ hΩ (u n) - toL2CLM hs₀ hs₁ hΩ u₀) x,
            (toL2CLM hs₀ hs₁ hΩ (u n) - toL2CLM hs₀ hs₁ hΩ u₀) x⟫_ℝ)
        = ∫ x : E, ((u n).val.toLp x - u₀.val.toLp x) ^ 2 := by
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_sub (u n).val.toLp u₀.val.toLp] with x hx
          simp only [toL2CLM_apply, RCLike.inner_apply, conj_trivial]
          change ((u n).val.toLp - u₀.val.toLp) x * ((u n).val.toLp - u₀.val.toLp) x = _
          rw [hx, Pi.sub_apply, sq]
      _ = ∫ x in ball (0 : E) R, ((u n).val.toLp x - u₀.val.toLp x) ^ 2 :=
          (setIntegral_eq_integral_of_ae_compl_eq_zero hcompl).symm
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsqrt : Tendsto (fun n ↦
      Real.sqrt (∫ x in ball (0 : E) R, ((u n).val.toLp x - u₀.val.toLp x) ^ 2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hball
  exact hsqrt.congr fun n ↦ by rw [← hsq n, Real.sqrt_sq (norm_nonneg _)]

private theorem isCompactOperator_of_weak_to_strong {H F : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {J : H →L[ℝ] F}
    (hJ : ∀ {u : ℕ → H} {u₀ : H},
      Tendsto (fun n ↦ toWeakSpace ℝ H (u n)) atTop (𝓝 (toWeakSpace ℝ H u₀)) →
      Tendsto (fun n ↦ J (u n)) atTop (𝓝 (J u₀))) : IsCompactOperator J := by
  refine (isCompactOperator_iff_isCompact_closure_image_closedBall J.toLinearMap zero_lt_one).mpr ?_
  have hw_closed : IsClosed (toWeakSpace ℝ H '' closedBall (0 : H) 1) := by
    have hc := (convex_closedBall (0 : H) 1).toWeakSpace_closure ℝ
    rw [isClosed_closedBall.closure_eq] at hc; rw [hc]; exact isClosed_closure
  have hex_sub : ∀ {u : ℕ → H}, (∀ n, u n ∈ closedBall (0 : H) 1) →
      ∃ (u₀ : H) (φ : ℕ → ℕ), StrictMono φ ∧
        Tendsto (fun n ↦ toWeakSpace ℝ H (u (φ n))) atTop (𝓝 (toWeakSpace ℝ H u₀)) := by
    intro u hu
    have hcmp : IsCompact (toWeakSpace ℝ H '' closedBall (0 : H) 1) :=
      isCompact_toWeakSpace_closedBall surjective_inclusionInDoubleDual_of_innerProductSpace 0 1
    obtain ⟨_, ⟨u₀, _, rfl⟩, φ, hφ, hlim⟩ := isSeqCompact_toWeakSpace_of_isCompact hcmp
      (x := fun n ↦ toWeakSpace ℝ H (u n)) (fun n ↦ ⟨u n, hu n, rfl⟩)
    exact ⟨u₀, φ, hφ, hlim⟩
  have hclosed : IsClosed ((J : _ → _) '' closedBall 0 1) := by
    refine IsSeqClosed.isClosed fun y y₀ hy hlim ↦ ?_
    choose u hu_ball huy using hy
    obtain ⟨u₀, φ, hφ, hu_weak⟩ := hex_sub hu_ball
    have heq : J u₀ = y₀ := tendsto_nhds_unique (hJ hu_weak)
      ((hlim.comp hφ.tendsto_atTop).congr fun k ↦ (huy (φ k)).symm)
    obtain ⟨w, hw_mem, hw_eq⟩ := hw_closed.mem_of_tendsto hu_weak
      (.of_forall fun k ↦ mem_image_of_mem _ (hu_ball (φ k)))
    exact ⟨u₀, ((toWeakSpace ℝ _).injective hw_eq) ▸ hw_mem, heq⟩
  change IsCompact (closure ((J : _ → _) '' closedBall 0 1))
  rw [hclosed.closure_eq]
  refine IsSeqCompact.isCompact fun y hy ↦ ?_
  have hy' := hy; choose u hu_ball huy using hy'
  obtain ⟨u₀, φ, hφ, hu_weak⟩ := hex_sub hu_ball
  have hJu : Tendsto (fun k ↦ y (φ k)) atTop (𝓝 (J u₀)) := (hJ hu_weak).congr fun k ↦ huy (φ k)
  exact ⟨J u₀, hclosed.mem_of_tendsto hJu (.of_forall fun k ↦ hy (φ k)), φ, hφ, hJu⟩

/-- **Compactness of the `L²` embedding `toL2CLM`** on any bounded set `Ω` (`0 < s < 1`). -/
theorem isCompactOperator_toL2CLM (hs₀ : 0 < s) (hs₁ : s < 1) (hΩ : Bornology.IsBounded Ω) :
    IsCompactOperator (toL2CLM (E := E) hs₀ hs₁ hΩ) :=
  isCompactOperator_of_weak_to_strong fun hw ↦ tendsto_toL2_of_weak hw

/-- **Weak-to-strong subcritical `L^q` convergence** (`2 * s < dim E`, `2 ≤ q < critExp E s`):
if `u n ⇀ u₀` weakly in `DirichletSpace`, then `toLpQCLM (u n) → toLpQCLM u₀` strongly in
`Lp ℝ (ENNReal.ofReal q) volume`. -/
theorem tendsto_toLpQ_of_weak (hN : 2 * s < Module.finrank ℝ E)
    {q : ℝ} (hq2 : 2 ≤ q) (hqr : q < critExp E s) [Fact (1 ≤ ENNReal.ofReal q)]
    {u : ℕ → DirichletSpace hs₀ hs₁ hΩ} {u₀ : DirichletSpace hs₀ hs₁ hΩ}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ (DirichletSpace hs₀ hs₁ hΩ) (u n)) atTop
      (𝓝 (toWeakSpace ℝ (DirichletSpace hs₀ hs₁ hΩ) u₀))) :
    Tendsto (fun n ↦ toLpQCLM hs₀ hs₁ hΩ hN hq2 hqr.le (u n)) atTop
      (𝓝 (toLpQCLM hs₀ hs₁ hΩ hN hq2 hqr.le u₀)) := by
  have hq_pos : 0 < q := by linarith
  have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq_pos).ne'
  have hq_to : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq_pos.le
  obtain ⟨R, hR⟩ := hΩ.subset_ball (0 : E)
  have hball := RealFracSobolev.tendsto_setIntegral_abs_sub_rpow_zero_of_weak hs₀ hN hq2 hqr R
    (tendsto_toFracSobolev_weak hw)
  have hrpow_eq : ∀ n : ℕ,
      ‖toLpQCLM hs₀ hs₁ hΩ hN hq2 hqr.le (u n) - toLpQCLM hs₀ hs₁ hΩ hN hq2 hqr.le u₀‖ ^ q =
        ∫ x in ball (0 : E) R, |(u n).val.toLp x - u₀.val.toLp x| ^ q := fun n ↦ by
    set g := toLpQCLM hs₀ hs₁ hΩ hN hq2 hqr.le (u n - u₀)
    rw [show toLpQCLM hs₀ hs₁ hΩ hN hq2 hqr.le (u n) -
      toLpQCLM hs₀ hs₁ hΩ hN hq2 hqr.le u₀ = g from (map_sub _ _ _).symm]
    have hg_ae : (g : E → ℝ) =ᵐ[volume] fun x ↦ (u n).val.toLp x - u₀.val.toLp x := by
      filter_upwards [toLpQCLM_ae hN hq2 hqr.le (u n - u₀),
        Lp.coeFn_sub (u n).val.toLp u₀.val.toLp] with x h1 h2
      rw [h1, val_sub, RealFracSobolev.toLp_sub, h2, Pi.sub_apply]
    have hint_g : Integrable (fun x : E ↦ |g x| ^ q) volume := by
      simpa only [hq_to, Real.norm_eq_abs] using
        (Lp.memLp g).integrable_norm_rpow hq0 ENNReal.ofReal_ne_top
    have heq_enn : eLpNorm g (ENNReal.ofReal q) volume ^ q =
        ∫⁻ x : E, ENNReal.ofReal (|g x| ^ q) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 ENNReal.ofReal_ne_top
        (Lp.aestronglyMeasurable g), hq_to, one_div, ← ENNReal.rpow_mul,
        inv_mul_cancel₀ hq_pos.ne', ENNReal.rpow_one]
      refine lintegral_congr fun x ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (_root_.abs_nonneg _) hq_pos.le]
    have hcompl : ∀ᵐ x ∂volume, x ∉ ball (0 : E) R →
        |(u n).val.toLp x - u₀.val.toLp x| ^ q = 0 := by
      filter_upwards [mem_zeroOutsideSubmodule_iff.mp (u n).mem,
        mem_zeroOutsideSubmodule_iff.mp u₀.mem] with x h1 h2 hx
      rw [h1 fun h ↦ hx (hR h), h2 fun h ↦ hx (hR h), sub_self, abs_zero,
        Real.zero_rpow hq_pos.ne']
    rw [Lp.norm_def, ENNReal.toReal_rpow, heq_enn,
      ← ofReal_integral_eq_lintegral_ofReal hint_g (.of_forall fun _ ↦ by positivity),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ by positivity),
      integral_congr_ae (hg_ae.mono fun _ hx ↦ congrArg (|·| ^ q) hx),
      ← setIntegral_eq_integral_of_ae_compl_eq_zero hcompl]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hinv_pos : 0 < q⁻¹ := inv_pos.mpr hq_pos
  have hlim : Tendsto (fun n ↦
      (∫ x in ball (0 : E) R, |(u n).val.toLp x - u₀.val.toLp x| ^ q) ^ q⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.zero_rpow hinv_pos.ne'] using
      (Real.continuous_rpow_const hinv_pos.le).continuousAt.tendsto.comp hball
  refine hlim.congr fun n ↦ ?_
  rw [← hrpow_eq n, ← Real.rpow_mul (norm_nonneg _), mul_inv_cancel₀ hq_pos.ne', Real.rpow_one]

/-- **Weak-to-strong subcritical `L^q(Ω)` integral convergence** (`2 * s < dim E`,
`2 ≤ q < critExp E s`): if `u n ⇀ u₀` weakly in `DirichletSpace`, then
`∫ x in Ω, |(u n).val.toLp x - u₀.val.toLp x| ^ q → 0`. -/
theorem tendsto_setIntegral_abs_sub_rpow_zero_of_weak (hN : 2 * s < Module.finrank ℝ E)
    {q : ℝ} (hq2 : 2 ≤ q) (hqr : q < critExp E s)
    {u : ℕ → DirichletSpace hs₀ hs₁ hΩ} {u₀ : DirichletSpace hs₀ hs₁ hΩ}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ (DirichletSpace hs₀ hs₁ hΩ) (u n)) atTop
      (𝓝 (toWeakSpace ℝ (DirichletSpace hs₀ hs₁ hΩ) u₀))) :
    Tendsto (fun n ↦ ∫ x in Ω, |(u n).val.toLp x - u₀.val.toLp x| ^ q) atTop (𝓝 0) := by
  have hq_pos : 0 < q := by linarith
  obtain ⟨R, hR⟩ := hΩ.subset_ball (0 : E)
  have hball := RealFracSobolev.tendsto_setIntegral_abs_sub_rpow_zero_of_weak hs₀ hN hq2 hqr R
    (tendsto_toFracSobolev_weak hw)
  refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ by positivity) (fun n ↦ ?_) hball
  have hmem : MemLp (fun x : E ↦ (u n).val.toLp x - u₀.val.toLp x) (ENNReal.ofReal q) volume :=
    (memLp_of_le_critExp hs₀ hN hq2 hqr.le (u n - u₀).val).ae_eq
      (val_sub (u n) u₀ ▸ RealFracSobolev.toLp_sub (u n).val u₀.val ▸
        Lp.coeFn_sub (u n).val.toLp u₀.val.toLp)
  have hint : Integrable (fun x : E ↦ |(u n).val.toLp x - u₀.val.toLp x| ^ q) volume := by
    simpa only [ENNReal.toReal_ofReal hq_pos.le, Real.norm_eq_abs] using
      hmem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hq_pos).ne' ENNReal.ofReal_ne_top
  exact setIntegral_mono_set hint.integrableOn (.of_forall fun _ ↦ by positivity)
    (.of_forall fun _ hx ↦ hR hx)

/-- **Compactness of the subcritical `L^q` embedding `toLpQCLM`** (`2 * s < dim E`,
`2 ≤ q < critExp E s`). -/
theorem isCompactOperator_toLpQCLM (hs₀ : 0 < s) (hs₁ : s < 1) (hΩ : Bornology.IsBounded Ω)
    (hN : 2 * s < Module.finrank ℝ E) {q : ℝ} (hq2 : 2 ≤ q) (hqr : q < critExp E s)
    [Fact (1 ≤ ENNReal.ofReal q)] :
    IsCompactOperator (toLpQCLM (E := E) hs₀ hs₁ hΩ hN hq2 hqr.le) :=
  isCompactOperator_of_weak_to_strong fun hw ↦ tendsto_toLpQ_of_weak hN hq2 hqr hw

end HilbertStructure

/-! ### Part 2: Lattice Operations, Weak Maximum Principle, and Nonnegative Cone -/

section Lattice

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {s : ℝ} {hs₀ : 0 < s} {hs₁ : s < 1} {Ω : Set E} {hΩ : Bornology.IsBounded Ω}

/-- Pointwise absolute value `|u|` in `DirichletSpace hs₀ hs₁ hΩ`. -/
def abs (u : DirichletSpace hs₀ hs₁ hΩ) : DirichletSpace hs₀ hs₁ hΩ :=
  ⟨RealFracSobolev.abs hs₀ hs₁ u.val, abs_mem_zeroOutsideSubmodule hs₀ hs₁ u.mem⟩

@[simp]
theorem val_abs (u : DirichletSpace hs₀ hs₁ hΩ) :
    u.abs.val = RealFracSobolev.abs hs₀ hs₁ u.val := by rfl

/-- The `L²` representative of `u.abs` agrees almost everywhere with `x ↦ |u.val.toLp x|`. -/
theorem abs_toLp_ae (u : DirichletSpace hs₀ hs₁ hΩ) :
    (u.abs.val.toLp : E → ℝ) =ᵐ[volume] fun x : E ↦ |u.val.toLp x| :=
  RealFracSobolev.abs_toLp_ae hs₀ hs₁ u.val

/-- `u.abs` is nonnegative almost everywhere. -/
theorem abs_nonneg_ae (u : DirichletSpace hs₀ hs₁ hΩ) :
    0 ≤ᵐ[volume] (u.abs.val.toLp : E → ℝ) :=
  (abs_toLp_ae u).mono fun _ hx ↦ hx ▸ _root_.abs_nonneg _

/-- Shifted positive-part level truncation `(u - c)_+` (`0 ≤ c`) in `DirichletSpace`. -/
def posPartSub (u : DirichletSpace hs₀ hs₁ hΩ) {c : ℝ} (hc : 0 ≤ c) :
    DirichletSpace hs₀ hs₁ hΩ :=
  ⟨RealFracSobolev.posPartSub hs₀ hs₁ hc u.val,
    mem_zeroOutsideSubmodule_iff.mpr
      (posPartSub_eq_zero_ae_of_eq_zero_ae hs₀ hs₁ hc (mem_zeroOutsideSubmodule_iff.mp u.mem))⟩

@[simp]
theorem val_posPartSub (u : DirichletSpace hs₀ hs₁ hΩ) {c : ℝ} (hc : 0 ≤ c) :
    (u.posPartSub hc).val = RealFracSobolev.posPartSub hs₀ hs₁ hc u.val := by rfl

/-- The `L²` representative of `u.posPartSub hc` agrees almost everywhere with
`x ↦ max (u.val.toLp x - c) 0`. -/
theorem posPartSub_toLp_ae (u : DirichletSpace hs₀ hs₁ hΩ) {c : ℝ} (hc : 0 ≤ c) :
    ((u.posPartSub hc).val.toLp : E → ℝ) =ᵐ[volume] fun x : E ↦ max (u.val.toLp x - c) 0 :=
  RealFracSobolev.posPartSub_toLp_ae hs₀ hs₁ hc u.val

/-- `u.posPartSub hc` is nonnegative almost everywhere. -/
theorem posPartSub_nonneg_ae (u : DirichletSpace hs₀ hs₁ hΩ) {c : ℝ} (hc : 0 ≤ c) :
    0 ≤ᵐ[volume] ((u.posPartSub hc).val.toLp : E → ℝ) :=
  RealFracSobolev.posPartSub_nonneg_ae hs₀ hs₁ hc u.val

/-- Pointwise positive part `u_+ = max u 0` in `DirichletSpace`. -/
def posPart (u : DirichletSpace hs₀ hs₁ hΩ) : DirichletSpace hs₀ hs₁ hΩ :=
  u.posPartSub le_rfl

/-- Definitional formula for `DirichletSpace.posPart`. -/
theorem posPart_def (u : DirichletSpace hs₀ hs₁ hΩ) : u.posPart = u.posPartSub le_rfl := by rfl

/-- The `L²` representative of `u.posPart` agrees almost everywhere with `x ↦ max (u x) 0`. -/
theorem posPart_toLp_ae (u : DirichletSpace hs₀ hs₁ hΩ) :
    (u.posPart.val.toLp : E → ℝ) =ᵐ[volume] fun x : E ↦ max (u.val.toLp x) 0 := by
  rw [posPart_def]
  exact (posPartSub_toLp_ae u le_rfl).mono fun _ hx ↦ by simpa only [sub_zero] using hx

/-- `u.posPart` is nonnegative almost everywhere. -/
theorem posPart_nonneg_ae (u : DirichletSpace hs₀ hs₁ hΩ) :
    0 ≤ᵐ[volume] (u.posPart.val.toLp : E → ℝ) := by
  rw [posPart_def]; exact posPartSub_nonneg_ae u le_rfl

/-- Pointwise negative part `u_- = max (-u) 0` in `DirichletSpace`. -/
def negPart (u : DirichletSpace hs₀ hs₁ hΩ) : DirichletSpace hs₀ hs₁ hΩ :=
  (-u).posPartSub le_rfl

/-- Definitional formula for `DirichletSpace.negPart`. -/
theorem negPart_def (u : DirichletSpace hs₀ hs₁ hΩ) : u.negPart = (-u).posPartSub le_rfl := by rfl

/-- The `L²` representative of `u.negPart` agrees almost everywhere with `x ↦ max (-u x) 0`. -/
theorem negPart_toLp_ae (u : DirichletSpace hs₀ hs₁ hΩ) :
    (u.negPart.val.toLp : E → ℝ) =ᵐ[volume] fun x : E ↦ max (-u.val.toLp x) 0 := by
  rw [negPart_def]
  filter_upwards [posPartSub_toLp_ae (-u) le_rfl, Lp.coeFn_neg u.val.toLp] with x h1 h2
  rw [h1, val_neg, RealFracSobolev.toLp_neg, h2, Pi.neg_apply, sub_zero]

/-- `u.negPart` is nonnegative almost everywhere. -/
theorem negPart_nonneg_ae (u : DirichletSpace hs₀ hs₁ hΩ) :
    0 ≤ᵐ[volume] (u.negPart.val.toLp : E → ℝ) := by
  rw [negPart_def]; exact posPartSub_nonneg_ae (-u) le_rfl

/-- The nonnegative cone `{u : DirichletSpace hs₀ hs₁ hΩ | 0 ≤ᵐ[volume] u.val.toLp}`. -/
def nonnegCone (hs₀ : 0 < s) (hs₁ : s < 1) (hΩ : Bornology.IsBounded Ω) :
    Set (DirichletSpace hs₀ hs₁ hΩ) :=
  {u | 0 ≤ᵐ[volume] (u.val.toLp : E → ℝ)}

/-- Definitional characterization of `DirichletSpace.nonnegCone`. -/
theorem nonnegCone_def (hs₀ : 0 < s) (hs₁ : s < 1) (hΩ : Bornology.IsBounded Ω) :
    nonnegCone hs₀ hs₁ hΩ = {u | 0 ≤ᵐ[volume] (u.val.toLp : E → ℝ)} := by rfl

@[simp, grind =]
theorem mem_nonnegCone_iff {u : DirichletSpace hs₀ hs₁ hΩ} :
    u ∈ nonnegCone hs₀ hs₁ hΩ ↔ 0 ≤ᵐ[volume] (u.val.toLp : E → ℝ) := Iff.rfl

/-- `0` belongs to `nonnegCone`. -/
theorem zero_mem_nonnegCone (hs₀ : 0 < s) (hs₁ : s < 1) (hΩ : Bornology.IsBounded Ω) :
    (0 : DirichletSpace hs₀ hs₁ hΩ) ∈ nonnegCone hs₀ hs₁ hΩ := by
  rw [mem_nonnegCone_iff]
  filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure E)] with x hx
  change 0 ≤ (0 : DirichletSpace hs₀ hs₁ hΩ).val.toLp x
  rw [val_zero, RealFracSobolev.toLp_zero, hx, Pi.zero_apply]

/-- `nonnegCone` is convex. -/
theorem convex_nonnegCone (hs₀ : 0 < s) (hs₁ : s < 1) (hΩ : Bornology.IsBounded Ω) :
    Convex ℝ (nonnegCone hs₀ hs₁ hΩ) := by
  intro u hu v hv a b ha hb _
  rw [mem_nonnegCone_iff] at hu hv ⊢
  filter_upwards [hu, hv, Lp.coeFn_add (a • u.val.toLp) (b • v.val.toLp),
    Lp.coeFn_smul a u.val.toLp, Lp.coeFn_smul b v.val.toLp] with x hux hvx hadd hae hbe
  change 0 ≤ (a • u + b • v).val.toLp x
  rw [val_add, val_smul, val_smul, RealFracSobolev.toLp_add, RealFracSobolev.toLp_smul,
    RealFracSobolev.toLp_smul, hadd, Pi.add_apply, hae, hbe, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul]
  exact add_nonneg (mul_nonneg ha hux) (mul_nonneg hb hvx)

end Lattice

section MaximumPrincipleAndConeGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
  {s : ℝ} {hs₀ : 0 < s} {hs₁ : s < 1} {Ω : Set E} {hΩ : Bornology.IsBounded Ω}

/-- Pointwise absolute value preserves the `L²` norm in `DirichletSpace`. -/
theorem norm_toL2_abs (u : DirichletSpace hs₀ hs₁ hΩ) :
    ‖toL2CLM hs₀ hs₁ hΩ u.abs‖ = ‖toL2CLM hs₀ hs₁ hΩ u‖ := by
  rw [toL2CLM_apply, toL2CLM_apply, val_abs]
  exact RealFracSobolev.norm_toLp_abs hs₀ hs₁ u.val

/-- Dirichlet norm contraction under pointwise absolute value: `‖u.abs‖ ≤ ‖u‖`. -/
theorem norm_abs_le (u : DirichletSpace hs₀ hs₁ hΩ) : ‖u.abs‖ ≤ ‖u‖ :=
  le_of_sq_le_sq
    (by rw [norm_sq_eq, norm_sq_eq, val_abs]; exact fracSeminormSq_abs_le hs₀ hs₁ u.val)
    (norm_nonneg u)

/-- Fractional Dirichlet form coercivity on level truncations:
`‖u.posPartSub hc‖ ^ 2 ≤ ⟪u, u.posPartSub hc⟫_ℝ`. -/
theorem norm_posPartSub_sq_le_inner (u : DirichletSpace hs₀ hs₁ hΩ) {c : ℝ} (hc : 0 ≤ c) :
    ‖u.posPartSub hc‖ ^ 2 ≤ ⟪u, u.posPartSub hc⟫_ℝ := by
  rw [norm_sq_eq, inner_eq, val_posPartSub]
  exact fracSeminormSq_posPartSub_le_fracDirichletForm hs₀ hs₁ hc u.val

/-- **Weak maximum principle for `(-Δ)^s`** on `DirichletSpace`: if `0 ≤ ⟪u, v⟫_ℝ` for every
almost-everywhere nonnegative test function `v : DirichletSpace hs₀ hs₁ hΩ`, then
`0 ≤ᵐ[volume] u.val.toLp`. -/
theorem nonneg_ae_of_inner_nonneg {u : DirichletSpace hs₀ hs₁ hΩ}
    (hu : ∀ v : DirichletSpace hs₀ hs₁ hΩ,
      (0 ≤ᵐ[volume] (v.val.toLp : E → ℝ)) → 0 ≤ ⟪u, v⟫_ℝ) :
    0 ≤ᵐ[volume] (u.val.toLp : E → ℝ) := by
  have h1 : 0 ≤ ⟪u, u.negPart⟫_ℝ := hu u.negPart (negPart_nonneg_ae u)
  have h2 : ‖u.negPart‖ ^ 2 ≤ -⟪u, u.negPart⟫_ℝ := by
    simpa only [negPart_def, inner_neg_left] using norm_posPartSub_sq_le_inner (-u) le_rfl
  have hnorm0 : ‖u.negPart‖ = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
  have hneg0 : RealFracSobolev.posPartSub hs₀ hs₁ le_rfl (-u).val = 0 := by
    simpa only [negPart_def, val_posPartSub, val_zero] using congrArg val (norm_eq_zero.mp hnorm0)
  filter_upwards [(posPartSub_eq_zero_iff_ae_le hs₀ hs₁ le_rfl (-u).val).mp hneg0,
    Lp.coeFn_neg u.val.toLp] with x hx hneg
  rw [val_neg, RealFracSobolev.toLp_neg, hneg, Pi.neg_apply] at hx
  exact neg_nonpos.mp hx

/-- `nonnegCone` is norm-closed in `DirichletSpace`. -/
theorem isClosed_nonnegCone (hs₀ : 0 < s) (hs₁ : s < 1) (hΩ : Bornology.IsBounded Ω) :
    IsClosed (nonnegCone hs₀ hs₁ hΩ) := by
  refine IsSeqClosed.isClosed fun u u₀ hu hlim ↦ ?_
  rw [mem_nonnegCone_iff]
  have htoL2 : Tendsto (fun n ↦ (u n).val.toLp) atTop (𝓝 u₀.val.toLp) := by
    simpa only [Function.comp_def, toL2CLM_apply] using
      ((toL2CLM hs₀ hs₁ hΩ).continuous.tendsto u₀).comp hlim
  obtain ⟨φ, -, hφ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp htoL2).exists_seq_tendsto_ae
  have hall : ∀ᵐ x ∂volume, ∀ k : ℕ, 0 ≤ (u (φ k)).val.toLp x :=
    ae_all_iff.mpr fun k ↦ mem_nonnegCone_iff.mp (hu (φ k))
  filter_upwards [hφ_ae, hall] with x hlim_x hnn_x
  exact ge_of_tendsto hlim_x (.of_forall hnn_x)

/-- `nonnegCone` is sequentially weakly closed in `DirichletSpace`. -/
theorem isWeakSeqClosed_nonnegCone (hs₀ : 0 < s) (hs₁ : s < 1) (hΩ : Bornology.IsBounded Ω) :
    IsWeakSeqClosed (nonnegCone hs₀ hs₁ hΩ) :=
  (isClosed_nonnegCone hs₀ hs₁ hΩ).isWeakSeqClosed_of_convex (convex_nonnegCone hs₀ hs₁ hΩ)

private theorem fracSeminormSq_eq_of_ae_translate (hs₀ : 0 < s) (hs₁ : s < 1)
    {w₁ w₂ : RealFracSobolev E s} (y : E)
    (hae : (w₁.toLp : E → ℝ) =ᵐ[volume] fun x : E ↦ w₂.toLp (x - y)) :
    w₁.fracSeminormSq = w₂.fracSeminormSq := by
  have hgag : gagliardoLIntegral s w₁.toLp = gagliardoLIntegral s w₂.toLp := by
    rw [gagliardoLIntegral_def, gagliardoLIntegral_def]
    refine lintegral_congr fun h ↦ congrArg _ ?_
    rw [← lintegral_sub_right_eq_self (μ := (volume : Measure E))
      (fun z : E ↦ ‖w₂.toLp (z + h) - w₂.toLp z‖ₑ ^ 2) y]
    refine lintegral_congr_ae ?_
    filter_upwards [hae,
      (measurePreserving_add_right volume h).quasiMeasurePreserving.ae_eq_comp hae] with x hx hxh
    simp only [Function.comp_apply] at hxh
    rw [hxh, hx, add_sub_right_comm]
  rw [gagliardoLIntegral_eq_mul_fracSeminormSq hs₀ hs₁ w₁,
    gagliardoLIntegral_eq_mul_fracSeminormSq hs₀ hs₁ w₂] at hgag
  have hof := (ENNReal.mul_right_inj (gagliardoConst_pos (E := E) s).ne'
    (gagliardoConst_ne_top hs₀ hs₁)).mp hgag
  exact (ENNReal.ofReal_eq_ofReal_iff (fracSeminormSq_nonneg w₁)
    (fracSeminormSq_nonneg w₂)).mp hof

/-- **Empty interior of `nonnegCone`**: for every nonempty open bounded domain `Ω ⊆ E` with
`2 * s < dim E`, the nonnegative cone `nonnegCone hs₀ hs₁ hΩ` has empty norm interior in
`DirichletSpace hs₀ hs₁ hΩ`. -/
theorem interior_nonnegCone_eq_empty (hs₀ : 0 < s) (hs₁ : s < 1) (hΩ : Bornology.IsBounded Ω)
    (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hN : 2 * s < Module.finrank ℝ E) :
    interior (nonnegCone hs₀ hs₁ hΩ) = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun u hu_int ↦ ?_
  obtain ⟨ε, hε, hball_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hu_int)
  obtain ⟨x₀, hx₀⟩ := hΩ_ne
  obtain ⟨r, hr, hball_Ω⟩ := Metric.isOpen_iff.mp hΩ_open x₀ hx₀
  set K : Set E := closedBall x₀ (r / 2)
  have hK_pos : 0 < volume K :=
    (measure_ball_pos volume x₀ (half_pos hr)).trans_le (measure_mono ball_subset_closedBall)
  have hex_M : ∃ M : ℕ, 0 < volume {x ∈ K | u.val.toLp x ≤ (M : ℝ)} := by
    by_contra hall; push Not at hall
    have hK_eq : K = ⋃ M : ℕ, {x ∈ K | u.val.toLp x ≤ (M : ℝ)} := by
      ext x; simp only [mem_iUnion, Set.mem_ofPred_eq]
      exact ⟨fun hx ↦ let ⟨M, hM⟩ := exists_nat_ge (u.val.toLp x); ⟨M, hx, hM⟩,
        fun ⟨_, hx, _⟩ ↦ hx⟩
    exact hK_pos.ne' (hK_eq ▸ measure_iUnion_null fun M ↦ nonpos_iff_eq_zero.mp (hall M))
  obtain ⟨M, hA_pos⟩ := hex_M
  set A : Set E := {x ∈ K | u.val.toLp x ≤ (M : ℝ)}
  let χ : ContDiffBump (0 : E) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let w₀ : RealFracSobolev E s := RealFracSobolev.ofCompactSupport χ.contDiff χ.hasCompactSupport
  set expN : ℝ := (Module.finrank ℝ E : ℝ) - 2 * s
  have hexpN : 0 < expN := sub_pos.mpr hN
  set C₀ : ℝ := ((M : ℝ) + 1) ^ 2 * w₀.fracSeminormSq + 1
  have hC₀_pos : 0 < C₀ := add_pos_of_nonneg_of_pos
    (mul_nonneg (sq_nonneg _) (fracSeminormSq_nonneg w₀)) zero_lt_one
  set δ : ℝ := min (r / 8) ((ε ^ 2 / (2 * C₀)) ^ (1 / expN))
  have hδ_pos : 0 < δ := lt_min (by positivity) (Real.rpow_pos_of_pos (by positivity) _)
  have hδ_r : 2 * δ < r / 2 := by linarith [min_le_left (r / 8) ((ε ^ 2 / (2 * C₀)) ^ (1 / expN))]
  have hδ_pow : δ ^ expN ≤ ε ^ 2 / (2 * C₀) := by
    calc δ ^ expN ≤ ((ε ^ 2 / (2 * C₀)) ^ (1 / expN)) ^ expN :=
          Real.rpow_le_rpow hδ_pos.le (min_le_right _ _) hexpN.le
      _ = ε ^ 2 / (2 * C₀) := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hexpN.ne', Real.rpow_one]
  obtain ⟨S, hK_cov⟩ := (isCompact_closedBall x₀ (r / 2)).elim_finite_subcover
    (fun y : K ↦ ball y.1 δ) (fun _ ↦ isOpen_ball)
    fun z hz ↦ mem_iUnion.mpr ⟨⟨z, hz⟩, mem_ball_self hδ_pos⟩
  have hex_y : ∃ y ∈ S, 0 < volume (A ∩ ball y.1 δ) := by
    by_contra hnone; push Not at hnone
    have hA_cov : A ⊆ ⋃ y ∈ S, (A ∩ ball y.1 δ) := fun x hx ↦ by
      obtain ⟨y, hyS, hxy⟩ := mem_iUnion₂.mp (hK_cov hx.1); exact mem_biUnion hyS ⟨hx, hxy⟩
    have hsum0 : ∑ y ∈ S, volume (A ∩ ball y.1 δ) = 0 :=
      Finset.sum_eq_zero fun y hy ↦ nonpos_iff_eq_zero.mp (hnone y hy)
    exact hA_pos.ne' (le_antisymm
      ((measure_mono hA_cov).trans ((measure_biUnion_finset_le S _).trans hsum0.le)) zero_le)
  obtain ⟨⟨y, hyK⟩, -, hyA_pos⟩ := hex_y
  let f : E → ℝ := fun x ↦ χ (δ⁻¹ • (x - y))
  have hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f :=
    χ.contDiff.comp ((contDiff_id.sub contDiff_const).const_smul δ⁻¹)
  have hf_supp_cb : Function.support f ⊆ closedBall y (2 * δ) := fun x hx ↦ by
    rw [mem_closedBall, dist_eq_norm]; by_contra hgt; push Not at hgt
    refine Function.mem_support.mp hx (χ.zero_of_le_dist ?_)
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hδ_pos).le,
      ← div_eq_inv_mul, le_div_iff₀ hδ_pos]; linarith
  have hcb_Ω : closedBall y (2 * δ) ⊆ Ω := fun x hx ↦ hball_Ω <| by
    rw [mem_ball]
    calc dist x x₀ ≤ dist x y + dist y x₀ := dist_triangle x y x₀
      _ ≤ 2 * δ + r / 2 := add_le_add (mem_closedBall.mp hx) (mem_closedBall.mp hyK)
      _ < r := by linarith
  have hf_tsupp : tsupport f ⊆ Ω :=
    (isClosed_closedBall.closure_subset_iff.mpr hf_supp_cb).trans hcb_Ω
  have hf_cs : HasCompactSupport f :=
    (isCompact_closedBall y (2 * δ)).of_isClosed_subset isClosed_closure
      (isClosed_closedBall.closure_subset_iff.mpr hf_supp_cb)
  let b : DirichletSpace hs₀ hs₁ hΩ := ofCompactSupport hs₀ hs₁ hΩ hf_smooth hf_cs hf_tsupp
  have hb_norm_sq : ‖b‖ ^ 2 = δ ^ expN * w₀.fracSeminormSq := by
    let wd : RealFracSobolev E s := dilate hs₀.le (inv_pos.mpr hδ_pos) w₀
    have hae_trans : (b.val.toLp : E → ℝ) =ᵐ[volume] fun x : E ↦ wd.toLp (x - y) := by
      have hqmp_sub : QuasiMeasurePreserving (fun x : E ↦ x - y) volume volume :=
        (measurePreserving_sub_right volume y).quasiMeasurePreserving
      have hqmp_smul : QuasiMeasurePreserving (fun x : E ↦ δ⁻¹ • (x - y)) volume volume := by
        refine (QuasiMeasurePreserving.mk
          (continuous_const_smul δ⁻¹).aemeasurable ?_).comp hqmp_sub
        rw [Measure.map_addHaar_smul (volume : Measure E) (inv_ne_zero hδ_pos.ne')]
        exact Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _
      filter_upwards [ofCompactSupport_toLp_ae hf_smooth hf_cs hf_tsupp,
        hqmp_sub.ae_eq_comp (dilate_toLp_ae hs₀.le (inv_pos.mpr hδ_pos) w₀),
        hqmp_smul.ae_eq_comp
          (RealFracSobolev.ofCompactSupport_toLp_ae (s := s) χ.contDiff χ.hasCompactSupport)]
        with x h1 h2 h3
      simp only [Function.comp_apply] at h2 h3; rw [h1, h2, h3]
    rw [norm_sq_eq, fracSeminormSq_eq_of_ae_translate hs₀ hs₁ y hae_trans,
      fracSeminormSq_dilate hs₀.le (inv_pos.mpr hδ_pos) w₀, Real.inv_rpow hδ_pos.le,
      ← Real.rpow_neg hδ_pos.le]
    congr 2; dsimp only [expN]; ring
  let v : DirichletSpace hs₀ hs₁ hΩ := u - ((M : ℝ) + 1) • b
  have hv_ball : v ∈ ball u ε := by
    rw [mem_ball, dist_eq_norm, show v - u = -(((M : ℝ) + 1) • b) by simp [v], norm_neg, norm_smul,
      Real.norm_of_nonneg (by positivity)]
    refine lt_of_pow_lt_pow_left₀ 2 hε.le ?_
    rw [mul_pow, hb_norm_sq]
    calc ((M : ℝ) + 1) ^ 2 * (δ ^ expN * w₀.fracSeminormSq)
        = δ ^ expN * (((M : ℝ) + 1) ^ 2 * w₀.fracSeminormSq) := by ring
      _ ≤ (ε ^ 2 / (2 * C₀)) * C₀ := mul_le_mul hδ_pow (by dsimp only [C₀]; linarith)
          (mul_nonneg (sq_nonneg _) (fracSeminormSq_nonneg w₀)) (by positivity)
      _ = ε ^ 2 / 2 := by field_simp [hC₀_pos.ne']
      _ < ε ^ 2 := by nlinarith
  have hv_nn : 0 ≤ᵐ[volume] (v.val.toLp : E → ℝ) := mem_nonnegCone_iff.mp (hball_sub hv_ball)
  have hnull : ∀ᵐ x ∂volume, x ∉ A ∩ ball y δ := by
    filter_upwards [hv_nn, Lp.coeFn_sub u.val.toLp (((M : ℝ) + 1) • b.val.toLp),
      Lp.coeFn_smul ((M : ℝ) + 1) b.val.toLp,
      ofCompactSupport_toLp_ae hf_smooth hf_cs hf_tsupp] with x hvx hsub hsmul hb_ae hx
    have hfb : f x = 1 := χ.one_of_mem_closedBall <| by
      rw [mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_pos.mpr hδ_pos).le, ← div_eq_inv_mul, div_le_one hδ_pos]
      simpa only [dist_eq_norm] using (mem_ball.mp hx.2).le
    have hv_eq : v.val.toLp x = u.val.toLp x - ((M : ℝ) + 1) * f x := by
      change (u - ((M : ℝ) + 1) • b).val.toLp x = _
      rw [val_sub, val_smul, RealFracSobolev.toLp_sub, RealFracSobolev.toLp_smul, hsub,
        Pi.sub_apply, hsmul, Pi.smul_apply, smul_eq_mul, hb_ae]
    have hv0 : 0 ≤ v.val.toLp x := hvx
    have huM : u.val.toLp x ≤ (M : ℝ) := hx.1.2
    rw [hv_eq, hfb, mul_one] at hv0; linarith
  exact hyA_pos.ne' (by simpa only [not_not, Set.ofPred_mem_eq] using ae_iff.mp hnull)

end MaximumPrincipleAndConeGeometry

/-! ### Part 3: Principal Dirichlet Eigenpair and Strict Pairing Positivity -/

section PrincipalEigenpair

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
  {s : ℝ} {hs₀ : 0 < s} {hs₁ : s < 1} {Ω : Set E} {hΩ : Bornology.IsBounded Ω}

/-- The principal Dirichlet eigenvalue
`λ₁^s(Ω) = inf {‖u‖² | u : DirichletSpace hs₀ hs₁ hΩ, ‖toL2CLM u‖² = 1}` of `(-Δ)^s` on `Ω`. -/
def dirichletPrincipalEigval (hs₀ : 0 < s) (hs₁ : s < 1) (hΩ : Bornology.IsBounded Ω) : ℝ :=
  sInf {r : ℝ | ∃ u : DirichletSpace hs₀ hs₁ hΩ, ‖toL2CLM hs₀ hs₁ hΩ u‖ ^ 2 = 1 ∧ ‖u‖ ^ 2 = r}

/-- Definitional formula for `dirichletPrincipalEigval`. -/
theorem dirichletPrincipalEigval_def (hs₀ : 0 < s) (hs₁ : s < 1) (hΩ : Bornology.IsBounded Ω) :
    dirichletPrincipalEigval hs₀ hs₁ hΩ =
      sInf {r : ℝ | ∃ u : DirichletSpace hs₀ hs₁ hΩ,
        ‖toL2CLM hs₀ hs₁ hΩ u‖ ^ 2 = 1 ∧ ‖u‖ ^ 2 = r} := by rfl

private theorem toL2CLM_ne_zero (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) :
    toL2CLM (E := E) hs₀ hs₁ hΩ ≠ 0 := by
  obtain ⟨w, hw_mem, hw_ne⟩ := exists_nonzero_mem_zeroOutsideSubmodule (s := s) hΩ_open hΩ_ne
  let u : DirichletSpace hs₀ hs₁ hΩ := ⟨w, hw_mem⟩
  exact fun h0 ↦ hw_ne <| congrArg val <|
    toL2CLM_injective ((DFunLike.congr_fun h0 u).trans (map_zero _).symm)

private theorem exists_dirichletPrincipalEigfun_aux (hJne : toL2CLM (E := E) hs₀ hs₁ hΩ ≠ 0) :
    (∃ φ : DirichletSpace hs₀ hs₁ hΩ,
      ‖toL2CLM hs₀ hs₁ hΩ φ‖ ^ 2 = 1 ∧
      (0 ≤ᵐ[volume] (φ.val.toLp : E → ℝ)) ∧
      ‖φ‖ ^ 2 = dirichletPrincipalEigval hs₀ hs₁ hΩ) ∧
    (∀ u : DirichletSpace hs₀ hs₁ hΩ,
      dirichletPrincipalEigval hs₀ hs₁ hΩ * ‖toL2CLM hs₀ hs₁ hΩ u‖ ^ 2 ≤ ‖u‖ ^ 2) := by
  let B : DirichletSpace hs₀ hs₁ hΩ →L[ℝ] StrongDual ℝ (DirichletSpace hs₀ hs₁ hΩ) := innerSL ℝ
  have hB_apply : ∀ a b : DirichletSpace hs₀ hs₁ hΩ, B a b = ⟪a, b⟫_ℝ := fun _ _ ↦ by
    dsimp only [B]; rw [innerSL_apply_apply]
  have hB : IsCoercive B :=
    ⟨1, zero_lt_one, fun u ↦ by rw [hB_apply, real_inner_self_eq_norm_sq]; nlinarith⟩
  let J := toL2CLM (E := E) hs₀ hs₁ hΩ
  have hsymm : ∀ a b : DirichletSpace hs₀ hs₁ hΩ, B a b = B b a := fun a b ↦ by
    rw [hB_apply, hB_apply, real_inner_comm]
  have hleast := hB.isLeast_rayleighQuotient (isCompactOperator_toL2CLM hs₀ hs₁ hΩ) hsymm hJne
  set lam₁ : ℝ := ‖hB.formSolutionOperator J‖⁻¹
  obtain ⟨u₀, hJu₀, hu₀_ray⟩ := hleast.1
  have hJu₀_pos : 0 < ‖J u₀‖ := norm_pos_iff.mpr hJu₀
  let φ : DirichletSpace hs₀ hs₁ hΩ := ‖J u₀‖⁻¹ • u₀.abs
  have hJφ : ‖J φ‖ = 1 := by
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hJu₀_pos),
      norm_toL2_abs, inv_mul_cancel₀ hJu₀_pos.ne']
  have hJφ_sq : ‖J φ‖ ^ 2 = 1 := by rw [hJφ, one_pow]
  have hφ_nn : 0 ≤ᵐ[volume] (φ.val.toLp : E → ℝ) := by
    filter_upwards [Lp.coeFn_smul ‖J u₀‖⁻¹ u₀.abs.val.toLp, abs_toLp_ae u₀] with x hsm habs
    rw [val_smul, RealFracSobolev.toLp_smul, hsm, Pi.smul_apply, habs, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr hJu₀_pos.le) (_root_.abs_nonneg _)
  have hlow : ∀ v : DirichletSpace hs₀ hs₁ hΩ, lam₁ * ‖J v‖ ^ 2 ≤ ‖v‖ ^ 2 := fun v ↦ by
    have h := hB.inv_norm_formSolutionOperator_mul_norm_apply_sq_le J hsymm v
    rwa [hB_apply, real_inner_self_eq_norm_sq] at h
  have hφ_le : ‖φ‖ ^ 2 ≤ lam₁ := by
    have hu₀_eq : ‖u₀‖ ^ 2 = lam₁ * ‖J u₀‖ ^ 2 := by
      have hr : ‖u₀‖ ^ 2 / ‖J u₀‖ ^ 2 = lam₁ := by
        simpa only [hB_apply, real_inner_self_eq_norm_sq] using hu₀_ray
      rwa [div_eq_iff (pow_ne_zero 2 hJu₀_pos.ne')] at hr
    calc ‖φ‖ ^ 2 = (‖J u₀‖⁻¹) ^ 2 * ‖u₀.abs‖ ^ 2 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hJu₀_pos), mul_pow]
      _ ≤ (‖J u₀‖⁻¹) ^ 2 * ‖u₀‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_abs_le u₀) 2)
            (sq_nonneg _)
      _ = (‖J u₀‖⁻¹) ^ 2 * (lam₁ * ‖J u₀‖ ^ 2) := by rw [hu₀_eq]
      _ = lam₁ := by field_simp [hJu₀_pos.ne']
  have hφ_eq : ‖φ‖ ^ 2 = lam₁ := le_antisymm hφ_le (by simpa [hJφ_sq] using hlow φ)
  have hLeast_sphere : IsLeast
      {r : ℝ | ∃ u : DirichletSpace hs₀ hs₁ hΩ, ‖J u‖ ^ 2 = 1 ∧ ‖u‖ ^ 2 = r} lam₁ :=
    ⟨⟨φ, hJφ_sq, hφ_eq⟩, by rintro r ⟨u, hu1, rfl⟩; simpa [hu1] using hlow u⟩
  have hlam_eq : dirichletPrincipalEigval hs₀ hs₁ hΩ = lam₁ := hLeast_sphere.csInf_eq
  exact ⟨⟨φ, hJφ_sq, hφ_nn, hφ_eq.trans hlam_eq.symm⟩, fun u ↦ hlam_eq ▸ hlow u⟩

/-- **Rayleigh--Poincaré lower bound**:
`dirichletPrincipalEigval hs₀ hs₁ hΩ * ‖toL2CLM hs₀ hs₁ hΩ u‖ ^ 2 ≤ ‖u‖ ^ 2` for every
`u : DirichletSpace hs₀ hs₁ hΩ`. -/
theorem dirichletPrincipalEigval_mul_norm_toL2_sq_le (u : DirichletSpace hs₀ hs₁ hΩ) :
    dirichletPrincipalEigval hs₀ hs₁ hΩ * ‖toL2CLM hs₀ hs₁ hΩ u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
  by_cases hJ : toL2CLM (E := E) hs₀ hs₁ hΩ = 0
  · simp [hJ]
  · exact (exists_dirichletPrincipalEigfun_aux hJ).2 u

/-- Canonical nonnegative `L²`-normalized principal Dirichlet eigenfunction `φ₁` of `(-Δ)^s` on a
nonempty open bounded set `Ω ⊆ E`. -/
def dirichletPrincipalEigfun (hs₀ : 0 < s) (hs₁ : s < 1) (hΩ : Bornology.IsBounded Ω)
    (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) : DirichletSpace hs₀ hs₁ hΩ :=
  (exists_dirichletPrincipalEigfun_aux (toL2CLM_ne_zero (hs₀ := hs₀) (hs₁ := hs₁) (hΩ := hΩ)
    hΩ_open hΩ_ne)).1.choose

/-- `‖toL2CLM dirichletPrincipalEigfun‖ ^ 2 = 1`. -/
theorem norm_toL2_dirichletPrincipalEigfun_sq (hs₀ : 0 < s) (hs₁ : s < 1)
    (hΩ : Bornology.IsBounded Ω) (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) :
    ‖toL2CLM hs₀ hs₁ hΩ (dirichletPrincipalEigfun hs₀ hs₁ hΩ hΩ_open hΩ_ne)‖ ^ 2 = 1 :=
  (exists_dirichletPrincipalEigfun_aux (toL2CLM_ne_zero (hs₀ := hs₀) (hs₁ := hs₁) (hΩ := hΩ)
    hΩ_open hΩ_ne)).1.choose_spec.1

/-- `‖toL2CLM dirichletPrincipalEigfun‖ = 1`. -/
theorem norm_toL2_dirichletPrincipalEigfun (hs₀ : 0 < s) (hs₁ : s < 1)
    (hΩ : Bornology.IsBounded Ω) (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) :
    ‖toL2CLM hs₀ hs₁ hΩ (dirichletPrincipalEigfun hs₀ hs₁ hΩ hΩ_open hΩ_ne)‖ = 1 := by
  have hsq := norm_toL2_dirichletPrincipalEigfun_sq hs₀ hs₁ hΩ hΩ_open hΩ_ne
  nlinarith [norm_nonneg (toL2CLM hs₀ hs₁ hΩ (dirichletPrincipalEigfun hs₀ hs₁ hΩ hΩ_open hΩ_ne))]

/-- `dirichletPrincipalEigfun ≠ 0`. -/
theorem dirichletPrincipalEigfun_ne_zero (hs₀ : 0 < s) (hs₁ : s < 1)
    (hΩ : Bornology.IsBounded Ω) (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) :
    dirichletPrincipalEigfun hs₀ hs₁ hΩ hΩ_open hΩ_ne ≠ 0 := by
  intro h0
  have h1 := norm_toL2_dirichletPrincipalEigfun hs₀ hs₁ hΩ hΩ_open hΩ_ne
  rw [h0, map_zero, norm_zero] at h1; norm_num at h1

/-- Nonnegativity almost everywhere of `dirichletPrincipalEigfun`. -/
theorem dirichletPrincipalEigfun_nonneg_ae (hs₀ : 0 < s) (hs₁ : s < 1)
    (hΩ : Bornology.IsBounded Ω) (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) :
    0 ≤ᵐ[volume] ((dirichletPrincipalEigfun hs₀ hs₁ hΩ hΩ_open hΩ_ne).val.toLp : E → ℝ) :=
  (exists_dirichletPrincipalEigfun_aux (toL2CLM_ne_zero (hs₀ := hs₀) (hs₁ := hs₁) (hΩ := hΩ)
    hΩ_open hΩ_ne)).1.choose_spec.2.1

/-- Attainment identity `‖dirichletPrincipalEigfun‖ ^ 2 = dirichletPrincipalEigval`. -/
theorem norm_dirichletPrincipalEigfun_sq (hs₀ : 0 < s) (hs₁ : s < 1)
    (hΩ : Bornology.IsBounded Ω) (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) :
    ‖dirichletPrincipalEigfun hs₀ hs₁ hΩ hΩ_open hΩ_ne‖ ^ 2 =
      dirichletPrincipalEigval hs₀ hs₁ hΩ :=
  (exists_dirichletPrincipalEigfun_aux (toL2CLM_ne_zero (hs₀ := hs₀) (hs₁ := hs₁) (hΩ := hΩ)
    hΩ_open hΩ_ne)).1.choose_spec.2.2

/-- Strict positivity `0 < dirichletPrincipalEigval hs₀ hs₁ hΩ` on nonempty open bounded `Ω`. -/
theorem dirichletPrincipalEigval_pos (hs₀ : 0 < s) (hs₁ : s < 1)
    (hΩ : Bornology.IsBounded Ω) (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) :
    0 < dirichletPrincipalEigval hs₀ hs₁ hΩ := by
  rw [← norm_dirichletPrincipalEigfun_sq hs₀ hs₁ hΩ hΩ_open hΩ_ne]
  exact pow_pos (norm_pos_iff.mpr (dirichletPrincipalEigfun_ne_zero hs₀ hs₁ hΩ hΩ_open hΩ_ne)) 2

/-- **Weak principal Dirichlet eigenfunction equation**: for every `v : DirichletSpace hs₀ hs₁ hΩ`,
`⟪φ₁, v⟫_ℝ = λ₁^s(Ω) * ⟪toL2CLM φ₁, toL2CLM v⟫_ℝ`. -/
theorem inner_dirichletPrincipalEigfun (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty)
    (v : DirichletSpace hs₀ hs₁ hΩ) :
    ⟪dirichletPrincipalEigfun hs₀ hs₁ hΩ hΩ_open hΩ_ne, v⟫_ℝ =
      dirichletPrincipalEigval hs₀ hs₁ hΩ *
        ⟪toL2CLM hs₀ hs₁ hΩ (dirichletPrincipalEigfun hs₀ hs₁ hΩ hΩ_open hΩ_ne),
          toL2CLM hs₀ hs₁ hΩ v⟫_ℝ := by
  set φ₁ := dirichletPrincipalEigfun hs₀ hs₁ hΩ hΩ_open hΩ_ne
  set lam₁ := dirichletPrincipalEigval hs₀ hs₁ hΩ
  set J := toL2CLM (E := E) hs₀ hs₁ hΩ
  set a : ℝ := ‖v‖ ^ 2 - lam₁ * ‖J v‖ ^ 2
  set b : ℝ := ⟪φ₁, v⟫_ℝ - lam₁ * ⟪J φ₁, J v⟫_ℝ
  have ha : 0 ≤ a := sub_nonneg.mpr (dirichletPrincipalEigval_mul_norm_toL2_sq_le v)
  have hφ : ‖φ₁‖ ^ 2 = lam₁ * ‖J φ₁‖ ^ 2 := by
    rw [norm_dirichletPrincipalEigfun_sq hs₀ hs₁ hΩ,
      norm_toL2_dirichletPrincipalEigfun_sq hs₀ hs₁ hΩ, mul_one]
  have hquad : ∀ t : ℝ, 0 ≤ 2 * t * b + t ^ 2 * a := fun t ↦ by
    have h1 := dirichletPrincipalEigval_mul_norm_toL2_sq_le (φ₁ + t • v)
    rw [norm_add_sq_real, map_add, map_smul, norm_add_sq_real, norm_smul, norm_smul,
      Real.norm_eq_abs, inner_smul_right, inner_smul_right, mul_pow, mul_pow, sq_abs] at h1
    dsimp only [a, b]; linarith
  have hb0 : b = 0 := by
    by_contra hne
    have hpos : 0 < b ^ 2 := sq_pos_of_ne_zero hne
    have hden : 0 < a + 1 := by linarith
    have hval := hquad (-b / (a + 1))
    rw [show 2 * (-b / (a + 1)) * b + (-b / (a + 1)) ^ 2 * a =
        -(b ^ 2 * (a + 2)) / (a + 1) ^ 2 by field_simp [hden.ne']; ring] at hval
    linarith [div_neg_of_neg_of_pos (by nlinarith : -(b ^ 2 * (a + 2)) < 0) (sq_pos_of_pos hden)]
  exact sub_eq_zero.mp hb0

/-- **Strict pairing positivity**: for every nonzero, almost-everywhere nonnegative
`v : DirichletSpace hs₀ hs₁ hΩ`, the `L²` inner product with the principal Dirichlet eigenfunction
is strictly positive: `0 < ⟪toL2CLM v, toL2CLM φ₁⟫_ℝ`. -/
theorem inner_toL2_dirichletPrincipalEigfun_pos (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty)
    {v : DirichletSpace hs₀ hs₁ hΩ} (hv_nn : 0 ≤ᵐ[volume] (v.val.toLp : E → ℝ)) (hv_ne : v ≠ 0) :
    0 < ⟪toL2CLM hs₀ hs₁ hΩ v,
      toL2CLM hs₀ hs₁ hΩ (dirichletPrincipalEigfun hs₀ hs₁ hΩ hΩ_open hΩ_ne)⟫_ℝ := by
  set φ₁ := dirichletPrincipalEigfun hs₀ hs₁ hΩ hΩ_open hΩ_ne
  set J := toL2CLM (E := E) hs₀ hs₁ hΩ
  have hφ_nn : 0 ≤ᵐ[volume] (φ₁.val.toLp : E → ℝ) :=
    dirichletPrincipalEigfun_nonneg_ae hs₀ hs₁ hΩ hΩ_open hΩ_ne
  have hint_mul : Integrable (fun x : E ↦ v.val.toLp x * φ₁.val.toLp x) volume :=
    (L2.integrable_inner (𝕜 := ℝ) (J v) (J φ₁)).congr
      (.of_forall fun _ ↦ by simp [J, toL2CLM_apply, RCLike.inner_apply, mul_comm])
  have hinner_eq : ⟪J v, J φ₁⟫_ℝ = ∫ x : E, v.val.toLp x * φ₁.val.toLp x := by
    rw [L2.inner_def]
    exact integral_congr_ae
      (.of_forall fun _ ↦ by simp [J, toL2CLM_apply, RCLike.inner_apply, mul_comm])
  have hmul_nn : ∀ᵐ x ∂volume, 0 ≤ v.val.toLp x * φ₁.val.toLp x := by
    filter_upwards [hv_nn, hφ_nn] with x hvx hφx; exact mul_nonneg hvx hφx
  have hge : 0 ≤ ⟪J v, J φ₁⟫_ℝ := hinner_eq ▸ integral_nonneg_of_ae hmul_nn
  refine hge.lt_of_ne' fun h0 ↦ ?_
  have hmul_zero : (fun x : E ↦ v.val.toLp x * φ₁.val.toLp x) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hmul_nn hint_mul).mp (hinner_eq.symm.trans h0)
  have hdir0 : φ₁.val.fracDirichletForm v.val = 0 := by
    have heq : ⟪φ₁, v⟫_ℝ = dirichletPrincipalEigval hs₀ hs₁ hΩ * ⟪J φ₁, J v⟫_ℝ :=
      inner_dirichletPrincipalEigfun hΩ_open hΩ_ne v
    rw [inner_eq, real_inner_comm (J v) (J φ₁), h0, mul_zero] at heq; exact heq
  set α : ℝ := (Module.finrank ℝ E : ℝ) + 2 * s
  have hgag0 : (∫ p : E × E,
      -((φ₁.val.toLp p.1 - φ₁.val.toLp p.2) * (v.val.toLp p.1 - v.val.toLp p.2) /
        ‖p.1 - p.2‖ ^ α) ∂(volume.prod volume)) = 0 := by
    rw [integral_neg, integral_gagliardo_mul_eq hs₀ hs₁ φ₁.val v.val, hdir0, mul_zero, neg_zero]
  have hprod_eq : (fun p : E × E ↦
      -((φ₁.val.toLp p.1 - φ₁.val.toLp p.2) * (v.val.toLp p.1 - v.val.toLp p.2) /
        ‖p.1 - p.2‖ ^ α)) =ᵐ[volume.prod volume]
      fun p : E × E ↦
        (φ₁.val.toLp p.1 * v.val.toLp p.2 + φ₁.val.toLp p.2 * v.val.toLp p.1) /
          ‖p.1 - p.2‖ ^ α := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hmul_zero,
      Measure.quasiMeasurePreserving_snd.ae hmul_zero] with p h1 h2
    have h1' : v.val.toLp p.1 * φ₁.val.toLp p.1 = 0 := h1
    have h2' : v.val.toLp p.2 * φ₁.val.toLp p.2 = 0 := h2
    rw [← neg_div]; congr 1; linear_combination -h1' - h2'
  have hcross_nn : ∀ᵐ p : E × E ∂(volume.prod volume),
      0 ≤ (φ₁.val.toLp p.1 * v.val.toLp p.2 + φ₁.val.toLp p.2 * v.val.toLp p.1) /
        ‖p.1 - p.2‖ ^ α := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hφ_nn,
      Measure.quasiMeasurePreserving_snd.ae hφ_nn, Measure.quasiMeasurePreserving_fst.ae hv_nn,
      Measure.quasiMeasurePreserving_snd.ae hv_nn] with p hφ1 hφ2 hv1 hv2
    exact div_nonneg (add_nonneg (mul_nonneg hφ1 hv2) (mul_nonneg hφ2 hv1))
      (Real.rpow_nonneg (norm_nonneg _) _)
  have hcross_zero : (fun p : E × E ↦
      (φ₁.val.toLp p.1 * v.val.toLp p.2 + φ₁.val.toLp p.2 * v.val.toLp p.1) /
        ‖p.1 - p.2‖ ^ α) =ᵐ[volume.prod volume] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hcross_nn
      ((integrable_gagliardo_mul hs₀ hs₁ φ₁.val v.val).neg.congr hprod_eq)).mp
      ((integral_congr_ae hprod_eq.symm).trans hgag0)
  have hprod_ne : ∀ᵐ p : E × E ∂(volume.prod volume), p.1 ≠ p.2 := by
    have h0' : ∀ᵐ h : E ∂volume, h ≠ 0 := by rw [ae_iff]; simp
    simpa [sub_ne_zero] using (quasiMeasurePreserving_sub volume volume).ae h0'
  have hprod_zero : ∀ᵐ p : E × E ∂(volume.prod volume),
      ENNReal.ofReal (φ₁.val.toLp p.1) * ENNReal.ofReal (v.val.toLp p.2) = 0 := by
    filter_upwards [hcross_zero, hprod_ne, Measure.quasiMeasurePreserving_fst.ae hφ_nn,
      Measure.quasiMeasurePreserving_snd.ae hφ_nn, Measure.quasiMeasurePreserving_fst.ae hv_nn,
      Measure.quasiMeasurePreserving_snd.ae hv_nn] with p hp hne hφ1 hφ2 hv1 hv2
    have hpow_pos : 0 < ‖p.1 - p.2‖ ^ α :=
      Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) α
    have hnum0 : φ₁.val.toLp p.1 * v.val.toLp p.2 + φ₁.val.toLp p.2 * v.val.toLp p.1 = 0 :=
      (div_eq_zero_iff.mp hp).resolve_right hpow_pos.ne'
    have hterm0 : φ₁.val.toLp p.1 * v.val.toLp p.2 = 0 := by
      linarith [mul_nonneg hφ1 hv2, mul_nonneg hφ2 hv1]
    rw [← ENNReal.ofReal_mul hφ1, hterm0, ENNReal.ofReal_zero]
  have hm_φ : AEMeasurable (fun x : E ↦ ENNReal.ofReal (φ₁.val.toLp x)) volume :=
    ENNReal.measurable_ofReal.comp_aemeasurable (Lp.aestronglyMeasurable φ₁.val.toLp).aemeasurable
  have hm_v : AEMeasurable (fun y : E ↦ ENNReal.ofReal (v.val.toLp y)) volume :=
    ENNReal.measurable_ofReal.comp_aemeasurable (Lp.aestronglyMeasurable v.val.toLp).aemeasurable
  have hm_prod : AEMeasurable (fun p : E × E ↦
      ENNReal.ofReal (φ₁.val.toLp p.1) * ENNReal.ofReal (v.val.toLp p.2)) (volume.prod volume) :=
    hm_φ.comp_fst.mul hm_v.comp_snd
  have hlint0 : (∫⁻ x : E, ENNReal.ofReal (φ₁.val.toLp x)) *
      (∫⁻ y : E, ENNReal.ofReal (v.val.toLp y)) = 0 := by
    have h0' : (∫⁻ p : E × E, ENNReal.ofReal (φ₁.val.toLp p.1) *
        ENNReal.ofReal (v.val.toLp p.2) ∂(volume.prod volume)) = 0 :=
      (lintegral_eq_zero_iff' hm_prod).mpr hprod_zero
    rw [lintegral_prod _ hm_prod] at h0'
    simp_rw [lintegral_const_mul'' _ hm_v] at h0'
    rwa [lintegral_mul_const'' _ hm_φ] at h0'
  rcases mul_eq_zero.mp hlint0 with hφ0 | hv0
  · refine dirichletPrincipalEigfun_ne_zero hs₀ hs₁ hΩ hΩ_open hΩ_ne (toL2CLM_injective ?_)
    rw [map_zero, toL2CLM_apply, Lp.eq_zero_iff_ae_eq_zero]
    filter_upwards [(lintegral_eq_zero_iff' hm_φ).mp hφ0, hφ_nn] with x hx hnn
    exact le_antisymm (ENNReal.ofReal_eq_zero.mp hx) hnn
  · refine hv_ne (toL2CLM_injective ?_)
    rw [map_zero, toL2CLM_apply, Lp.eq_zero_iff_ae_eq_zero]
    filter_upwards [(lintegral_eq_zero_iff' hm_v).mp hv0, hv_nn] with x hx hnn
    exact le_antisymm (ENNReal.ofReal_eq_zero.mp hx) hnn

end PrincipalEigenpair

/-! ### Part 4: Smooth Compactly Supported Interior Cutoff Approximation -/

section SmoothInteriorCutoff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {s : ℝ} {hs₀ : 0 < s} {hs₁ : s < 1} {Ω : Set E} {hΩ : Bornology.IsBounded Ω}

/-- **Smooth compactly supported interior cutoff approximation in measure**: for every open bounded
set `Ω ⊆ E` and every `ε > 0`, there exists `w : DirichletSpace hs₀ hs₁ hΩ` (arising from a smooth
compactly supported function in `Ω`) such that `0 ≤ w ≤ 1` almost everywhere and
`volume.real {x ∈ Ω | w.val.toLp x ≠ 1} < ε`. -/
theorem exists_smooth_cutoff_near_measure (hs₀ : 0 < s) (hs₁ : s < 1)
    (hΩ : Bornology.IsBounded Ω) (hΩ_open : IsOpen Ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : DirichletSpace hs₀ hs₁ hΩ,
      (∀ᵐ x ∂volume, 0 ≤ w.val.toLp x ∧ w.val.toLp x ≤ 1) ∧
      volume.real {x ∈ Ω | w.val.toLp x ≠ 1} < ε := by
  obtain ⟨K, hK_sub, hK_comp, hK_diff⟩ := hΩ_open.measurableSet.exists_isCompact_sdiff_lt
    (μ := (volume : Measure E)) hΩ.measure_lt_top.ne (ENNReal.ofReal_pos.mpr hε).ne'
  have hex_r : ∀ x : K, ∃ r : ℝ, 0 < r ∧ closedBall x.1 r ⊆ Ω := fun x ↦ by
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hΩ_open x.1 (hK_sub x.2)
    exact ⟨ρ / 2, half_pos hρ, (closedBall_subset_ball (half_lt_self hρ)).trans hball⟩
  choose r hr_pos hr_sub using hex_r
  let b : K → (E → ℝ) := fun x ↦
    (ContDiffBump.mk (c := x.1) (rIn := r x / 2) (rOut := r x)
      (half_pos (hr_pos x)) (half_lt_self (hr_pos x)))
  have hb_smooth : ∀ x : K, ContDiff ℝ (⊤ : ℕ∞) (b x) := fun _ ↦ ContDiffBump.contDiff _
  have hb_nn : ∀ (x : K) (z : E), 0 ≤ b x z := fun _ _ ↦ ContDiffBump.nonneg _
  have hb_le : ∀ (x : K) (z : E), b x z ≤ 1 := fun _ _ ↦ ContDiffBump.le_one _
  have hb_one : ∀ (x : K) {z : E}, z ∈ ball x.1 (r x / 2) → b x z = 1 := fun _ _ hz ↦
    ContDiffBump.one_of_mem_closedBall _ (ball_subset_closedBall hz)
  have hb_zero : ∀ (x : K) {z : E}, z ∉ closedBall x.1 (r x) → b x z = 0 := fun _ _ hz ↦
    ContDiffBump.zero_of_le_dist _ (le_of_not_ge (by simpa only [mem_closedBall] using hz))
  obtain ⟨S, hK_cov⟩ := hK_comp.elim_finite_subcover (fun x : K ↦ ball x.1 (r x / 2))
    (fun _ ↦ isOpen_ball) fun z hz ↦ mem_iUnion.mpr ⟨⟨z, hz⟩, mem_ball_self (half_pos (hr_pos _))⟩
  let f : E → ℝ := fun z ↦ 1 - ∏ x ∈ S, (1 - b x z)
  have hprod_smooth : ∀ T : Finset K, ContDiff ℝ (⊤ : ℕ∞) (fun z : E ↦ ∏ x ∈ T, (1 - b x z)) := by
    classical
    intro T
    refine Finset.induction (by simp [contDiff_const]) (fun a T ha ih ↦ ?_) T
    simpa only [Finset.prod_insert ha] using (contDiff_const.sub (hb_smooth a)).mul ih
  have hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f := contDiff_const.sub (hprod_smooth S)
  have hprod_bounds : ∀ (T : Finset K) (z : E),
      0 ≤ ∏ x ∈ T, (1 - b x z) ∧ ∏ x ∈ T, (1 - b x z) ≤ 1 := by
    classical
    intro T z
    refine Finset.induction (by simp) (fun a T ha ⟨h0, h1⟩ ↦ ?_) T
    rw [Finset.prod_insert ha]
    exact ⟨mul_nonneg (sub_nonneg.mpr (hb_le a z)) h0, by
      have ha1 : 1 - b a z ≤ 1 := sub_le_self 1 (hb_nn a z)
      have ha0 : 0 ≤ 1 - b a z := sub_nonneg.mpr (hb_le a z)
      nlinarith⟩
  have hf_bounds : ∀ z : E, 0 ≤ f z ∧ f z ≤ 1 := fun z ↦
    ⟨sub_nonneg.mpr (hprod_bounds S z).2, sub_le_self 1 (hprod_bounds S z).1⟩
  have hf_one : ∀ z ∈ K, f z = 1 := fun z hz ↦ by
    obtain ⟨x, hxS, hzx⟩ := mem_iUnion₂.mp (hK_cov hz)
    have hprod0 : ∏ y ∈ S, (1 - b y z) = 0 :=
      Finset.prod_eq_zero hxS (by rw [hb_one x hzx, sub_self])
    simp only [f, hprod0, sub_zero]
  set C : Set E := ⋃ x ∈ S, closedBall x.1 (r x)
  have hC_comp : IsCompact C := S.isCompact_biUnion fun _ _ ↦ isCompact_closedBall _ _
  have hC_closed : IsClosed C := hC_comp.isClosed
  have hf_supp : Function.support f ⊆ C := fun z hz ↦ by
    by_contra hnot
    have hprod1 : ∏ x ∈ S, (1 - b x z) = 1 := Finset.prod_eq_one fun x hxS ↦ by
      rw [hb_zero x fun hmem ↦ hnot (mem_biUnion hxS hmem), sub_zero]
    exact Function.mem_support.mp hz (by simp only [f, hprod1, sub_self])
  have hf_tsupp_C : tsupport f ⊆ C := hC_closed.closure_subset_iff.mpr hf_supp
  have hf_tsupp : tsupport f ⊆ Ω := hf_tsupp_C.trans (iUnion₂_subset fun x _ ↦ hr_sub x)
  have hf_cs : HasCompactSupport f := hC_comp.of_isClosed_subset isClosed_closure hf_tsupp_C
  let w : DirichletSpace hs₀ hs₁ hΩ := ofCompactSupport hs₀ hs₁ hΩ hf_smooth hf_cs hf_tsupp
  have hw_ae : (w.val.toLp : E → ℝ) =ᵐ[volume] f :=
    ofCompactSupport_toLp_ae hf_smooth hf_cs hf_tsupp
  refine ⟨w, hw_ae.mono fun z hz ↦ hz ▸ hf_bounds z, ?_⟩
  have hsub_exc : {x ∈ Ω | w.val.toLp x ≠ 1} ⊆ (Ω \ K) ∪ {x : E | w.val.toLp x ≠ f x} := by
    rintro x ⟨hxΩ, hx1⟩
    by_cases hxK : x ∈ K
    · exact Or.inr fun hEq ↦ hx1 (hEq.trans (hf_one x hxK))
    · exact Or.inl ⟨hxΩ, hxK⟩
  have hmeas_lt : volume {x ∈ Ω | w.val.toLp x ≠ 1} < ENNReal.ofReal ε := by
    calc volume {x ∈ Ω | w.val.toLp x ≠ 1}
        ≤ volume ((Ω \ K) ∪ {x : E | w.val.toLp x ≠ f x}) := measure_mono hsub_exc
      _ ≤ volume (Ω \ K) + volume {x : E | w.val.toLp x ≠ f x} := measure_union_le _ _
      _ = volume (Ω \ K) := by rw [ae_iff.mp hw_ae, add_zero]
      _ < ENNReal.ofReal ε := hK_diff
  rw [measureReal_def]
  exact (ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hmeas_lt).trans_eq
    (ENNReal.toReal_ofReal hε.le)

end SmoothInteriorCutoff

end DirichletSpace

end TauCeti.RealFracSobolev
