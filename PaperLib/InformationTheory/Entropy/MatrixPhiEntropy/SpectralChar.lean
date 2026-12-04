module

public import PaperLib.InformationTheory.Entropy.MatrixPhiEntropy.SpectralCalculus

import PaperLib.Analysis.Matrix.LiebConcavity
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Five-Way Equivalence and Arbitrary-Dimension Hessian Convexity for `MatrixPhiClass`

This module establishes the five-way spectral and Fréchet derivative characterization of
`MatrixPhiClass` (`matrixPhiClass_tfae`) and transfers Hessian joint convexity to arbitrary
finite index types and `RCLike` scalar fields (`MatrixPhiClass.convexOn_traceSpectralHessian`):

- `PaperLib.InformationTheory.matrixPhiClass_tfae`: equivalence of
  (i) operator concavity of $A \mapsto (\mathsf{D}\Phi'(A))^{-1}$ on $\{A > 0\}$,
  (ii) joint convexity of `matrixPhiDefect Φ t` on PSD pairs for all $t \in [0, 1]$,
  (iii) joint convexity of the matrix Bregman divergence
        $(A, B) \mapsto \mathrm{Re}\,\mathrm{tr}(\Phi(A + B) - \Phi(A) - \mathsf{D}\Phi(A)(B))$
        on $\{(A, B) : A > 0,\ A + B > 0\}$,
  (iv) joint convexity of
       $(A, B) \mapsto \mathrm{Re}\,\mathrm{tr}((\mathsf{D}\Phi(A + B) - \mathsf{D}\Phi(A))(B))$
       on $\{(A, B) : A > 0,\ A + B > 0\}$, and
  (v) joint convexity of the trace spectral Hessian
      $(A, B) \mapsto \mathrm{Re}\,\mathrm{tr}(\mathsf{D}^2\Phi(A)(B, B))$
      on $\{A > 0\} \times M_d^{\mathrm{sa}}$.
- `PaperLib.InformationTheory.MatrixPhiClass.convexOn_traceSpectralHessian`: joint convexity of
  $(A, B) \mapsto \mathrm{Re}\,\mathrm{tr}(\mathsf{D}^2\Phi(A)(B, B))$ on $\{A > 0\} \times
  M_\iota^{\mathrm{sa}}(\mathbb{k})$ for any $\Phi \in \mathscr{F}_M$, `[RCLike 𝕜]`, and
  `[Fintype ι]`.

## Main results

- `PaperLib.InformationTheory.matrixPhiClass_tfae`.
- `PaperLib.InformationTheory.MatrixPhiClass.convexOn_traceSpectralHessian`.

## References

- R. Y. Chen and J. A. Tropp, *Subadditivity of matrix $\varphi$-entropy and concentration of
  random matrices*, Electronic Journal of Probability 19 (2014), no. 27, 1–30,
  DOI: 10.1214/EJP.v19-2964.
- R. Bhatia, *Matrix Analysis*, Graduate Texts in Mathematics 169, Springer, 1997,
  DOI: 10.1007/978-1-4612-0653-8.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory Topology
open scoped BigOperators ComplexOrder InnerProductSpace MatrixOrder

namespace PaperLib.InformationTheory

namespace SpectralDetail

private lemma convex_bregmanSet (d : ℕ) :
    Convex ℝ {p : selfAdjoint (Matrix (Fin d) (Fin d) ℂ) × selfAdjoint (Matrix (Fin d) (Fin d) ℂ) |
      (p.1 : Matrix (Fin d) (Fin d) ℂ).PosDef ∧
      ((p.1 + p.2 : selfAdjoint (Matrix (Fin d) (Fin d) ℂ)) :
        Matrix (Fin d) (Fin d) ℂ).PosDef} := by
  rintro ⟨A₁, B₁⟩ ⟨hA₁, hAB₁⟩ ⟨A₂, B₂⟩ ⟨hA₂, hAB₂⟩ a b ha hb hab
  refine ⟨TauCeti.convex_setOfPred_posDef hA₁ hA₂ ha hb hab, ?_⟩
  have hsum : (((a • (A₁, B₁) + b • (A₂, B₂)).1 + (a • (A₁, B₁) + b • (A₂, B₂)).2 :
      selfAdjoint (Matrix (Fin d) (Fin d) ℂ)) : Matrix (Fin d) (Fin d) ℂ) =
      a • ((A₁ + B₁ : selfAdjoint (Matrix (Fin d) (Fin d) ℂ)) : Matrix (Fin d) (Fin d) ℂ) +
      b • ((A₂ + B₂ : selfAdjoint (Matrix (Fin d) (Fin d) ℂ)) : Matrix (Fin d) (Fin d) ℂ) := by
    simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, AddSubgroup.coe_add]
    have hcoe : ∀ (c : ℝ) (X : selfAdjoint (Matrix (Fin d) (Fin d) ℂ)),
        ((c • X : selfAdjoint (Matrix (Fin d) (Fin d) ℂ)) : Matrix (Fin d) (Fin d) ℂ) =
        c • (X : Matrix (Fin d) (Fin d) ℂ) := fun _ _ ↦ rfl
    simp only [hcoe]
    module
  rw [hsum]
  exact TauCeti.convex_setOfPred_posDef hAB₁ hAB₂ ha hb hab

private lemma tfae_ii_imp_iii {Φ : ℝ → ℝ} (hdiff : ContDiffOn ℝ 2 Φ (Set.Ioi 0))
    (hii : ∀ (d : ℕ) [NeZero d] {t : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 →
      ConvexOn ℝ ({A : Matrix (Fin d) (Fin d) ℂ | A.PosSemidef} ×ˢ
        {B : Matrix (Fin d) (Fin d) ℂ | B.PosSemidef})
        (fun p ↦ matrixPhiDefect Φ t p.1 p.2)) :
    ∀ (d : ℕ) [NeZero d],
      ConvexOn ℝ
        {p : selfAdjoint (Matrix (Fin d) (Fin d) ℂ) × selfAdjoint (Matrix (Fin d) (Fin d) ℂ) |
          (p.1 : Matrix (Fin d) (Fin d) ℂ).PosDef ∧
          ((p.1 + p.2 : selfAdjoint (Matrix (Fin d) (Fin d) ℂ)) : Matrix (Fin d) (Fin d) ℂ).PosDef}
        (fun p ↦ RCLike.re (cfc Φ ((p.1 + p.2 : selfAdjoint _) : Matrix _ _ ℂ) -
          cfc Φ (p.1 : Matrix _ _ ℂ) - (daleckiiKreinCLM Φ p.1 p.2 : Matrix _ _ ℂ)).trace) := by
  intro d _
  refine ⟨convex_bregmanSet d, ?_⟩
  rintro ⟨A₁, B₁⟩ ⟨hA₁, hAB₁⟩ ⟨A₂, B₂⟩ ⟨hA₂, hAB₂⟩ a b ha hb hab
  dsimp only
  set A := a • A₁ + b • A₂
  set B := a • B₁ + b • B₂
  have hA : (A : Matrix (Fin d) (Fin d) ℂ).PosDef :=
    TauCeti.convex_setOfPred_posDef hA₁ hA₂ ha hb hab
  have hlim : ∀ (X Y : selfAdjoint (Matrix (Fin d) (Fin d) ℂ)),
      (X : Matrix (Fin d) (Fin d) ℂ).PosDef →
      Tendsto (fun t : ℝ ↦ (d : ℝ) / t *
        matrixPhiDefect Φ t ((X + Y : selfAdjoint (Matrix (Fin d) (Fin d) ℂ)) :
          Matrix (Fin d) (Fin d) ℂ) (X : Matrix (Fin d) (Fin d) ℂ))
        (𝓝[>] 0)
        (𝓝 (RCLike.re (cfc Φ ((X + Y : selfAdjoint (Matrix (Fin d) (Fin d) ℂ)) :
          Matrix (Fin d) (Fin d) ℂ) -
          cfc Φ (X : Matrix (Fin d) (Fin d) ℂ) - daleckiiKreinCLM Φ X Y).trace)) := by
    intro X Y hX
    have hd_pos : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
    have heq : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        (d : ℝ) / t * matrixPhiDefect Φ t
          ((X + Y : selfAdjoint (Matrix (Fin d) (Fin d) ℂ)) : Matrix (Fin d) (Fin d) ℂ)
          (X : Matrix (Fin d) (Fin d) ℂ) =
        RCLike.re (cfc Φ ((X + Y : selfAdjoint (Matrix (Fin d) (Fin d) ℂ)) :
          Matrix (Fin d) (Fin d) ℂ) - cfc Φ (X : Matrix (Fin d) (Fin d) ℂ)).trace -
          (RCLike.re (cfc Φ ((X + t • Y : selfAdjoint (Matrix (Fin d) (Fin d) ℂ)) :
            Matrix (Fin d) (Fin d) ℂ)).trace -
            RCLike.re (cfc Φ (X : Matrix (Fin d) (Fin d) ℂ)).trace) / t := by
      intro t ht
      have hcomb :
          t • ((X + Y : selfAdjoint (Matrix (Fin d) (Fin d) ℂ)) : Matrix (Fin d) (Fin d) ℂ) +
            (1 - t) • (X : Matrix (Fin d) (Fin d) ℂ) =
          ((X + t • Y : selfAdjoint (Matrix (Fin d) (Fin d) ℂ)) : Matrix (Fin d) (Fin d) ℂ) := by
        simp only [AddSubgroup.coe_add]
        have hcoe : ((t • Y : selfAdjoint (Matrix (Fin d) (Fin d) ℂ)) : Matrix (Fin d) (Fin d) ℂ) =
            t • (Y : Matrix (Fin d) (Fin d) ℂ) := rfl
        rw [hcoe]
        module
      rw [matrixPhiDefect_def, hcomb, normTrace_def, Fintype.card_fin,
        trace_sub, trace_sub, trace_add, trace_smul, trace_smul, map_sub, map_sub, map_add,
        RCLike.smul_re, RCLike.smul_re]
      have ht0 : t ≠ 0 := ht.1.ne'
      field_simp [hd_pos, ht0]
      ring
    have hderiv := (hasDerivAt_re_traceSpectralFun hdiff hX Y).tendsto_slope_zero_right
    have hlim_sub : Tendsto (fun t : ℝ ↦
        RCLike.re (cfc Φ ((X + Y : selfAdjoint (Matrix (Fin d) (Fin d) ℂ)) :
          Matrix (Fin d) (Fin d) ℂ) - cfc Φ (X : Matrix (Fin d) (Fin d) ℂ)).trace -
          (RCLike.re (cfc Φ ((X + t • Y : selfAdjoint (Matrix (Fin d) (Fin d) ℂ)) :
            Matrix (Fin d) (Fin d) ℂ)).trace -
            RCLike.re (cfc Φ (X : Matrix (Fin d) (Fin d) ℂ)).trace) / t)
        (𝓝[>] 0)
        (𝓝 (RCLike.re (cfc Φ ((X + Y : selfAdjoint (Matrix (Fin d) (Fin d) ℂ)) :
          Matrix (Fin d) (Fin d) ℂ) -
          cfc Φ (X : Matrix (Fin d) (Fin d) ℂ) - daleckiiKreinCLM Φ X Y).trace)) := by
      have hderiv' : Tendsto (fun t : ℝ ↦
          (RCLike.re (cfc Φ ((X + t • Y : selfAdjoint (Matrix (Fin d) (Fin d) ℂ)) :
            Matrix (Fin d) (Fin d) ℂ)).trace -
            RCLike.re (cfc Φ (X : Matrix (Fin d) (Fin d) ℂ)).trace) / t)
          (𝓝[>] 0) (𝓝 (RCLike.re (daleckiiKreinCLM Φ X Y).trace)) := by
        simpa [div_eq_inv_mul, smul_eq_mul] using hderiv
      have h1 := (tendsto_const_nhds (x := RCLike.re (cfc Φ
          ((X + Y : selfAdjoint (Matrix (Fin d) (Fin d) ℂ)) :
            Matrix (Fin d) (Fin d) ℂ) - cfc Φ (X : Matrix (Fin d) (Fin d) ℂ)).trace)).sub hderiv'
      convert h1 using 2
      rw [trace_sub, map_sub]
    exact hlim_sub.congr'
      (eventuallyEq_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦ (heq t ht).symm)
  refine le_of_tendsto_of_tendsto (hlim A B hA)
    ((hlim A₁ B₁ hA₁).const_mul a |>.add ((hlim A₂ B₂ hA₂).const_mul b)) ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht01
  have hm1 : (((A₁ + B₁ : selfAdjoint (Matrix (Fin d) (Fin d) ℂ)) : Matrix (Fin d) (Fin d) ℂ),
      (A₁ : Matrix (Fin d) (Fin d) ℂ)) ∈
      ({A : Matrix (Fin d) (Fin d) ℂ | A.PosSemidef} ×ˢ
        {B : Matrix (Fin d) (Fin d) ℂ | B.PosSemidef}) :=
    ⟨hAB₁.posSemidef, hA₁.posSemidef⟩
  have hm2 : (((A₂ + B₂ : selfAdjoint (Matrix (Fin d) (Fin d) ℂ)) : Matrix (Fin d) (Fin d) ℂ),
      (A₂ : Matrix (Fin d) (Fin d) ℂ)) ∈
      ({A : Matrix (Fin d) (Fin d) ℂ | A.PosSemidef} ×ˢ
        {B : Matrix (Fin d) (Fin d) ℂ | B.PosSemidef}) :=
    ⟨hAB₂.posSemidef, hA₂.posSemidef⟩
  have hdef := (hii d (Set.Ioo_subset_Icc_self ht01)).2 hm1 hm2 ha hb hab
  have hp1 : (a • (((A₁ + B₁ : selfAdjoint (Matrix (Fin d) (Fin d) ℂ)) :
        Matrix (Fin d) (Fin d) ℂ), (A₁ : Matrix (Fin d) (Fin d) ℂ)) +
      b • (((A₂ + B₂ : selfAdjoint (Matrix (Fin d) (Fin d) ℂ)) :
        Matrix (Fin d) (Fin d) ℂ), (A₂ : Matrix (Fin d) (Fin d) ℂ))).1 =
      ((A + B : selfAdjoint (Matrix (Fin d) (Fin d) ℂ)) : Matrix (Fin d) (Fin d) ℂ) := by
    simp only [Prod.fst_add, Prod.smul_fst, A, B, AddSubgroup.coe_add]
    have hcoe : ∀ (c : ℝ) (X : selfAdjoint (Matrix (Fin d) (Fin d) ℂ)),
        ((c • X : selfAdjoint (Matrix (Fin d) (Fin d) ℂ)) : Matrix (Fin d) (Fin d) ℂ) =
        c • (X : Matrix (Fin d) (Fin d) ℂ) := fun _ _ ↦ rfl
    simp only [hcoe]
    module
  have hp2 : (a • (((A₁ + B₁ : selfAdjoint (Matrix (Fin d) (Fin d) ℂ)) :
        Matrix (Fin d) (Fin d) ℂ), (A₁ : Matrix (Fin d) (Fin d) ℂ)) +
      b • (((A₂ + B₂ : selfAdjoint (Matrix (Fin d) (Fin d) ℂ)) :
        Matrix (Fin d) (Fin d) ℂ), (A₂ : Matrix (Fin d) (Fin d) ℂ))).2 =
      (A : Matrix (Fin d) (Fin d) ℂ) := by
    simp [A]
  dsimp only at hdef
  rw [hp1, hp2] at hdef
  have hmul := mul_le_mul_of_nonneg_left hdef (div_nonneg (Nat.cast_nonneg d) ht01.1.le)
  simpa only [smul_eq_mul, mul_add, mul_left_comm] using hmul

private lemma tfae_iii_imp_iv {Φ : ℝ → ℝ}
    (hiii : ∀ (d : ℕ) [NeZero d],
      ConvexOn ℝ
        {p : selfAdjoint (Matrix (Fin d) (Fin d) ℂ) × selfAdjoint (Matrix (Fin d) (Fin d) ℂ) |
          (p.1 : Matrix (Fin d) (Fin d) ℂ).PosDef ∧
          ((p.1 + p.2 : selfAdjoint (Matrix (Fin d) (Fin d) ℂ)) : Matrix (Fin d) (Fin d) ℂ).PosDef}
        (fun p ↦ RCLike.re (cfc Φ ((p.1 + p.2 : selfAdjoint _) : Matrix _ _ ℂ) -
          cfc Φ (p.1 : Matrix _ _ ℂ) - (daleckiiKreinCLM Φ p.1 p.2 : Matrix _ _ ℂ)).trace)) :
    ∀ (d : ℕ) [NeZero d],
      ConvexOn ℝ
        {p : selfAdjoint (Matrix (Fin d) (Fin d) ℂ) × selfAdjoint (Matrix (Fin d) (Fin d) ℂ) |
          (p.1 : Matrix (Fin d) (Fin d) ℂ).PosDef ∧
          ((p.1 + p.2 : selfAdjoint (Matrix (Fin d) (Fin d) ℂ)) : Matrix (Fin d) (Fin d) ℂ).PosDef}
        (fun p ↦ RCLike.re (daleckiiKreinCLM Φ (p.1 + p.2) p.2 -
          daleckiiKreinCLM Φ p.1 p.2).trace) := by
  intro d _
  let H := selfAdjoint (Matrix (Fin d) (Fin d) ℂ)
  let L : (H × H) →ₗ[ℝ] (H × H) :=
    { toFun := fun p ↦ (p.1 + p.2, -p.2)
      map_add' := fun p q ↦ by ext <;> simp [add_add_add_comm, add_comm]
      map_smul' := fun r p ↦ by ext <;> simp [smul_add] }
  have hpre : L ⁻¹' {p : H × H | (p.1 : Matrix (Fin d) (Fin d) ℂ).PosDef ∧
      ((p.1 + p.2 : H) : Matrix (Fin d) (Fin d) ℂ).PosDef} =
      {p : H × H | (p.1 : Matrix (Fin d) (Fin d) ℂ).PosDef ∧
      ((p.1 + p.2 : H) : Matrix (Fin d) (Fin d) ℂ).PosDef} := by
    ext p
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, L, LinearMap.coe_mk, AddHom.coe_mk,
      add_neg_cancel_right]
    exact and_comm
  have hcomp := (hiii d).comp_linearMap L
  rw [hpre] at hcomp
  have hadd := (hiii d).add hcomp
  refine hadd.congr fun p _ ↦ ?_
  dsimp only [Pi.add_apply, Function.comp_apply, L, LinearMap.coe_mk, AddHom.coe_mk]
  rw [add_neg_cancel_right, map_neg, sub_neg_eq_add, trace_add, trace_sub, trace_sub, trace_sub,
    trace_sub, map_add, map_sub, map_sub, map_sub, map_sub]
  ring

private lemma tfae_iv_imp_v {Φ : ℝ → ℝ} (hdiff : ContDiffOn ℝ 2 Φ (Set.Ioi 0))
    (hiv : ∀ (d : ℕ) [NeZero d],
      ConvexOn ℝ
        {p : selfAdjoint (Matrix (Fin d) (Fin d) ℂ) × selfAdjoint (Matrix (Fin d) (Fin d) ℂ) |
          (p.1 : Matrix (Fin d) (Fin d) ℂ).PosDef ∧
          ((p.1 + p.2 : selfAdjoint (Matrix (Fin d) (Fin d) ℂ)) : Matrix (Fin d) (Fin d) ℂ).PosDef}
        (fun p ↦ RCLike.re (daleckiiKreinCLM Φ (p.1 + p.2) p.2 -
          daleckiiKreinCLM Φ p.1 p.2).trace)) :
    ∀ (d : ℕ) [NeZero d],
      ConvexOn ℝ
        ({A : selfAdjoint (Matrix (Fin d) (Fin d) ℂ) | (A : Matrix (Fin d) (Fin d) ℂ).PosDef} ×ˢ
          (Set.univ : Set (selfAdjoint (Matrix (Fin d) (Fin d) ℂ))))
        (fun p ↦ RCLike.re (traceSpectralHessianCLM Φ p.1 p.2 p.2)) := by
  intro d _
  have hconv_set : Convex ℝ
      ({A : selfAdjoint (Matrix (Fin d) (Fin d) ℂ) | (A : Matrix (Fin d) (Fin d) ℂ).PosDef} ×ˢ
        (Set.univ : Set (selfAdjoint (Matrix (Fin d) (Fin d) ℂ)))) := by
    refine Convex.prod ?_ convex_univ
    intro A₁ hA₁ A₂ hA₂ a b ha hb hab
    exact TauCeti.convex_setOfPred_posDef hA₁ hA₂ ha hb hab
  refine ⟨hconv_set, ?_⟩
  rintro ⟨A₁, B₁⟩ ⟨hA₁, -⟩ ⟨A₂, B₂⟩ ⟨hA₂, -⟩ a b ha hb hab
  dsimp only
  set A := a • A₁ + b • A₂
  set B := a • B₁ + b • B₂
  have hA : (A : Matrix (Fin d) (Fin d) ℂ).PosDef :=
    TauCeti.convex_setOfPred_posDef hA₁ hA₂ ha hb hab
  have hlim : ∀ (X Y : selfAdjoint (Matrix (Fin d) (Fin d) ℂ)),
      (X : Matrix (Fin d) (Fin d) ℂ).PosDef →
      Tendsto (fun ε : ℝ ↦ ε⁻¹ ^ 2 *
        RCLike.re (daleckiiKreinCLM Φ (X + ε • Y) (ε • Y) - daleckiiKreinCLM Φ X (ε • Y)).trace)
        (𝓝[>] 0)
        (𝓝 (RCLike.re (traceSpectralHessianCLM Φ X Y Y))) := by
    intro X Y hX
    open scoped Matrix.Norms.L2Operator in
    let : NormedAlgebra ℝ (Matrix (Fin d) (Fin d) ℂ) := Matrix.l2OpNormedAlgebraReal
    have hd1 : ContDiffOn ℝ 1 (deriv Φ) (Set.Ioi 0) :=
      hdiff.deriv_of_isOpen isOpen_Ioi (by norm_num)
    have hf0 : HasFDerivAt (spectralFun (deriv Φ)) (daleckiiKreinCLM (deriv Φ) X) X :=
      hasFDerivAt_spectralFun_of_contDiffOn isOpen_Ioi (convex_Ioi 0) hd1
        (spectrum_subset_Ioi_of_posDef hX)
    have hf : HasFDerivAt (spectralFun (deriv Φ)) (daleckiiKreinCLM (deriv Φ) X)
        (X + (0 : ℝ) • Y) := by
      rw [zero_smul, add_zero]
      exact hf0
    have hline : HasDerivAt (fun ε : ℝ ↦ X + ε • Y) Y 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const Y).const_add X
    have hderiv : HasDerivAt (spectralFun (deriv Φ) ∘ fun ε : ℝ ↦ X + ε • Y)
        (daleckiiKreinCLM (deriv Φ) X Y) 0 := hf.comp_hasDerivAt 0 hline
    have hslope := hderiv.tendsto_slope_zero_right
    have heq : ∀ ε : ℝ, ε ≠ 0 →
        ε⁻¹ ^ 2 * RCLike.re (daleckiiKreinCLM Φ (X + ε • Y) (ε • Y) -
          daleckiiKreinCLM Φ X (ε • Y)).trace =
        RCLike.re (((ε⁻¹ • (cfc (deriv Φ)
          ((X + ε • Y : selfAdjoint (Matrix (Fin d) (Fin d) ℂ)) : Matrix (Fin d) (Fin d) ℂ) -
          cfc (deriv Φ) (X : Matrix (Fin d) (Fin d) ℂ))) *
          (Y : Matrix (Fin d) (Fin d) ℂ)).trace) := by
      intro ε hε
      rw [trace_sub, trace_daleckiiKreinCLM, trace_daleckiiKreinCLM]
      have hcoe : ((ε • Y : selfAdjoint (Matrix (Fin d) (Fin d) ℂ)) : Matrix (Fin d) (Fin d) ℂ) =
          ε • (Y : Matrix (Fin d) (Fin d) ℂ) := rfl
      rw [hcoe, ← trace_sub, ← sub_mul]
      have hL : (cfc (deriv Φ)
          ((X + ε • Y : selfAdjoint (Matrix (Fin d) (Fin d) ℂ)) : Matrix (Fin d) (Fin d) ℂ) -
          cfc (deriv Φ) (X : Matrix (Fin d) (Fin d) ℂ)) *
          (ε • (Y : Matrix (Fin d) (Fin d) ℂ)) =
          ε • ((cfc (deriv Φ)
          ((X + ε • Y : selfAdjoint (Matrix (Fin d) (Fin d) ℂ)) : Matrix (Fin d) (Fin d) ℂ) -
          cfc (deriv Φ) (X : Matrix (Fin d) (Fin d) ℂ)) * (Y : Matrix (Fin d) (Fin d) ℂ)) :=
        mul_smul_comm _ _ _
      have hR : (ε⁻¹ • (cfc (deriv Φ)
          ((X + ε • Y : selfAdjoint (Matrix (Fin d) (Fin d) ℂ)) : Matrix (Fin d) (Fin d) ℂ) -
          cfc (deriv Φ) (X : Matrix (Fin d) (Fin d) ℂ))) * (Y : Matrix (Fin d) (Fin d) ℂ) =
          ε⁻¹ • ((cfc (deriv Φ)
          ((X + ε • Y : selfAdjoint (Matrix (Fin d) (Fin d) ℂ)) : Matrix (Fin d) (Fin d) ℂ) -
          cfc (deriv Φ) (X : Matrix (Fin d) (Fin d) ℂ)) * (Y : Matrix (Fin d) (Fin d) ℂ)) :=
        smul_mul_assoc _ _ _
      rw [hL, hR, trace_smul, trace_smul, RCLike.smul_re, RCLike.smul_re]
      field_simp [hε]
    have hlim_tr : Tendsto (fun ε : ℝ ↦
        RCLike.re (((ε⁻¹ • (cfc (deriv Φ)
          ((X + ε • Y : selfAdjoint (Matrix (Fin d) (Fin d) ℂ)) : Matrix (Fin d) (Fin d) ℂ) -
          cfc (deriv Φ) (X : Matrix (Fin d) (Fin d) ℂ))) *
          (Y : Matrix (Fin d) (Fin d) ℂ)).trace))
        (𝓝[>] 0)
        (𝓝 (RCLike.re ((daleckiiKreinCLM (deriv Φ) X Y *
          (Y : Matrix (Fin d) (Fin d) ℂ)).trace))) := by
      have htr : Continuous (fun M : Matrix (Fin d) (Fin d) ℂ ↦
          RCLike.re (M * (Y : Matrix (Fin d) (Fin d) ℂ)).trace) := by
        have hm : Continuous (fun M : Matrix (Fin d) (Fin d) ℂ ↦
            M * (Y : Matrix (Fin d) (Fin d) ℂ)) :=
          continuous_id.matrix_mul continuous_const
        have hsum_cont : ∀ s : Finset (Fin d),
            Continuous (fun M : Matrix (Fin d) (Fin d) ℂ ↦
              ∑ i ∈ s, (M * (Y : Matrix (Fin d) (Fin d) ℂ)) i i) := fun s ↦ by
          induction s using Finset.induction with
          | empty => simp [continuous_const]
          | @insert a s ha ih =>
            simp_rw [Finset.sum_insert ha]
            exact (hm.matrix_elem a a).add ih
        exact RCLike.reCLM.continuous.comp (hsum_cont Finset.univ)
      exact htr.continuousAt.tendsto.comp (by simpa using hslope)
    rw [traceSpectralHessianCLM_apply]
    exact hlim_tr.congr' (eventuallyEq_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦
      (heq ε hε.ne').symm)
  have hev1 : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ((A₁ + ε • B₁ : selfAdjoint (Matrix (Fin d) (Fin d) ℂ)) : Matrix (Fin d) (Fin d) ℂ).PosDef :=
    (posDef_add_smul_eventually hA₁ B₁).filter_mono nhdsWithin_le_nhds
  have hev2 : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ((A₂ + ε • B₂ : selfAdjoint (Matrix (Fin d) (Fin d) ℂ)) : Matrix (Fin d) (Fin d) ℂ).PosDef :=
    (posDef_add_smul_eventually hA₂ B₂).filter_mono nhdsWithin_le_nhds
  have hevA : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ((A + ε • B : selfAdjoint (Matrix (Fin d) (Fin d) ℂ)) : Matrix (Fin d) (Fin d) ℂ).PosDef :=
    (posDef_add_smul_eventually hA B).filter_mono nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto (hlim A B hA)
    ((hlim A₁ B₁ hA₁).const_mul a |>.add ((hlim A₂ B₂ hA₂).const_mul b)) ?_
  filter_upwards [hev1, hev2, hevA, self_mem_nhdsWithin] with ε h1 h2 _ (hε : 0 < ε)
  have hmem1 : (A₁, ε • B₁) ∈
      {p : selfAdjoint (Matrix (Fin d) (Fin d) ℂ) × selfAdjoint (Matrix (Fin d) (Fin d) ℂ) |
        (p.1 : Matrix (Fin d) (Fin d) ℂ).PosDef ∧
        ((p.1 + p.2 : selfAdjoint (Matrix (Fin d) (Fin d) ℂ)) :
          Matrix (Fin d) (Fin d) ℂ).PosDef} :=
    ⟨hA₁, h1⟩
  have hmem2 : (A₂, ε • B₂) ∈
      {p : selfAdjoint (Matrix (Fin d) (Fin d) ℂ) × selfAdjoint (Matrix (Fin d) (Fin d) ℂ) |
        (p.1 : Matrix (Fin d) (Fin d) ℂ).PosDef ∧
        ((p.1 + p.2 : selfAdjoint (Matrix (Fin d) (Fin d) ℂ)) :
          Matrix (Fin d) (Fin d) ℂ).PosDef} :=
    ⟨hA₂, h2⟩
  have hineq := (hiv d).2 hmem1 hmem2 ha hb hab
  have hp1 : (a • (A₁, ε • B₁) + b • (A₂, ε • B₂)).1 = A := rfl
  have hp2 : (a • (A₁, ε • B₁) + b • (A₂, ε • B₂)).2 = ε • B := by
    dsimp [B]; module
  dsimp only at hineq
  rw [hp1, hp2] at hineq
  have hmul := mul_le_mul_of_nonneg_left hineq (sq_nonneg ε⁻¹)
  simpa only [smul_eq_mul, mul_add, mul_left_comm] using hmul

private lemma tfae_v_imp_ii {Φ : ℝ → ℝ} (hcont : ContinuousOn Φ (Set.Ici 0))
    (hdiff : ContDiffOn ℝ 2 Φ (Set.Ioi 0))
    (hv : ∀ (d : ℕ) [NeZero d],
      ConvexOn ℝ
        ({A : selfAdjoint (Matrix (Fin d) (Fin d) ℂ) | (A : Matrix (Fin d) (Fin d) ℂ).PosDef} ×ˢ
          (Set.univ : Set (selfAdjoint (Matrix (Fin d) (Fin d) ℂ))))
        (fun p ↦ RCLike.re (traceSpectralHessianCLM Φ p.1 p.2 p.2))) :
    ∀ (d : ℕ) [NeZero d] {t : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 →
      ConvexOn ℝ ({A : Matrix (Fin d) (Fin d) ℂ | A.PosSemidef} ×ˢ
        {B : Matrix (Fin d) (Fin d) ℂ | B.PosSemidef})
        (fun p ↦ matrixPhiDefect Φ t p.1 p.2) := by
  intro d _ t ht
  have hconv_psd : Convex ℝ {A : Matrix (Fin d) (Fin d) ℂ | A.PosSemidef} :=
    fun X hX Y hY a b ha hb hab ↦ (hX.smul ha).add (hY.smul hb)
  refine ⟨Convex.prod hconv_psd hconv_psd, ?_⟩
  have hposdef_conv : ∀ {X₁ X₂ Y₁ Y₂ : Matrix (Fin d) (Fin d) ℂ},
      X₁.PosDef → X₂.PosDef → Y₁.PosDef → Y₂.PosDef →
      ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 →
      matrixPhiDefect Φ t (a • X₁ + b • X₂) (a • Y₁ + b • Y₂) ≤
        a * matrixPhiDefect Φ t X₁ Y₁ + b * matrixPhiDefect Φ t X₂ Y₂ := by
    intro X₁ X₂ Y₁ Y₂ hX₁ hX₂ hY₁ hY₂ a b ha hb hab
    have hXa : (a • X₁ + b • X₂).PosDef := TauCeti.convex_setOfPred_posDef hX₁ hX₂ ha hb hab
    have hYa : (a • Y₁ + b • Y₂).PosDef := TauCeti.convex_setOfPred_posDef hY₁ hY₂ ha hb hab
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
    refine le_of_mul_le_mul_left ?_ hd_pos
    rw [mul_add, mul_left_comm (d : ℝ) a, mul_left_comm (d : ℝ) b]
    rw [matrixPhiDefect_eq_integral_hessian hdiff hXa hYa ht,
      matrixPhiDefect_eq_integral_hessian hdiff hX₁ hY₁ ht,
      matrixPhiDefect_eq_integral_hessian hdiff hX₂ hY₂ ht]
    set X₁_sa : selfAdjoint (Matrix (Fin d) (Fin d) ℂ) :=
      ⟨X₁, isHermitian_iff_isSelfAdjoint.mp hX₁.isHermitian⟩
    set X₂_sa : selfAdjoint (Matrix (Fin d) (Fin d) ℂ) :=
      ⟨X₂, isHermitian_iff_isSelfAdjoint.mp hX₂.isHermitian⟩
    set Y₁_sa : selfAdjoint (Matrix (Fin d) (Fin d) ℂ) :=
      ⟨Y₁, isHermitian_iff_isSelfAdjoint.mp hY₁.isHermitian⟩
    set Y₂_sa : selfAdjoint (Matrix (Fin d) (Fin d) ℂ) :=
      ⟨Y₂, isHermitian_iff_isSelfAdjoint.mp hY₂.isHermitian⟩
    set Xa_sa : selfAdjoint (Matrix (Fin d) (Fin d) ℂ) :=
      ⟨a • X₁ + b • X₂, isHermitian_iff_isSelfAdjoint.mp hXa.isHermitian⟩
    set Ya_sa : selfAdjoint (Matrix (Fin d) (Fin d) ℂ) :=
      ⟨a • Y₁ + b • Y₂, isHermitian_iff_isSelfAdjoint.mp hYa.isHermitian⟩
    have hXa_eq : Xa_sa = a • X₁_sa + b • X₂_sa := rfl
    have hYa_eq : Ya_sa = a • Y₁_sa + b • Y₂_sa := rfl
    set M₁_sa := t • X₁_sa + (1 - t) • Y₁_sa
    set M₂_sa := t • X₂_sa + (1 - t) • Y₂_sa
    set Ma_sa := t • Xa_sa + (1 - t) • Ya_sa
    have hM₁ : (M₁_sa : Matrix (Fin d) (Fin d) ℂ).PosDef := by
      have hc : (M₁_sa : Matrix (Fin d) (Fin d) ℂ) = (1 - (1 - t)) • X₁ + (1 - t) • Y₁ := by
        simp [M₁_sa, X₁_sa, Y₁_sa]
      rw [hc]
      exact hX₁.one_sub_smul_add_smul hY₁ ⟨sub_nonneg.2 ht.2, by linarith [ht.1]⟩
    have hM₂ : (M₂_sa : Matrix (Fin d) (Fin d) ℂ).PosDef := by
      have hc : (M₂_sa : Matrix (Fin d) (Fin d) ℂ) = (1 - (1 - t)) • X₂ + (1 - t) • Y₂ := by
        simp [M₂_sa, X₂_sa, Y₂_sa]
      rw [hc]
      exact hX₂.one_sub_smul_add_smul hY₂ ⟨sub_nonneg.2 ht.2, by linarith [ht.1]⟩
    have hMa : (Ma_sa : Matrix (Fin d) (Fin d) ℂ).PosDef := by
      have hc : (Ma_sa : Matrix (Fin d) (Fin d) ℂ) =
          (1 - (1 - t)) • (a • X₁ + b • X₂) + (1 - t) • (a • Y₁ + b • Y₂) := by
        simp [Ma_sa, Xa_sa, Ya_sa]
      rw [hc]
      exact hXa.one_sub_smul_add_smul hYa ⟨sub_nonneg.2 ht.2, by linarith [ht.1]⟩
    have hint1 : IntervalIntegrable (fun s : ℝ ↦ (1 - s) * t * (1 - t) *
        ((1 - t) * RCLike.re (traceSpectralHessianCLM Φ ((1 - s) • M₁_sa + s • X₁_sa)
            (X₁_sa - Y₁_sa) (X₁_sa - Y₁_sa)) +
          t * RCLike.re (traceSpectralHessianCLM Φ ((1 - s) • M₁_sa + s • Y₁_sa)
            (X₁_sa - Y₁_sa) (X₁_sa - Y₁_sa)))) volume 0 1 :=
      (ContinuousOn.mul (by fun_prop) (ContinuousOn.add
        ((continuousOn_re_traceSpectralHessianCLM_segment hdiff hM₁ hX₁ _).const_mul (1 - t))
        ((continuousOn_re_traceSpectralHessianCLM_segment hdiff hM₁ hY₁ _).const_mul
          t))).intervalIntegrable_of_Icc zero_le_one
    have hint2 : IntervalIntegrable (fun s : ℝ ↦ (1 - s) * t * (1 - t) *
        ((1 - t) * RCLike.re (traceSpectralHessianCLM Φ ((1 - s) • M₂_sa + s • X₂_sa)
            (X₂_sa - Y₂_sa) (X₂_sa - Y₂_sa)) +
          t * RCLike.re (traceSpectralHessianCLM Φ ((1 - s) • M₂_sa + s • Y₂_sa)
            (X₂_sa - Y₂_sa) (X₂_sa - Y₂_sa)))) volume 0 1 :=
      (ContinuousOn.mul (by fun_prop) (ContinuousOn.add
        ((continuousOn_re_traceSpectralHessianCLM_segment hdiff hM₂ hX₂ _).const_mul (1 - t))
        ((continuousOn_re_traceSpectralHessianCLM_segment hdiff hM₂ hY₂ _).const_mul
          t))).intervalIntegrable_of_Icc zero_le_one
    have hinta : IntervalIntegrable (fun s : ℝ ↦ (1 - s) * t * (1 - t) *
        ((1 - t) * RCLike.re (traceSpectralHessianCLM Φ ((1 - s) • Ma_sa + s • Xa_sa)
            (Xa_sa - Ya_sa) (Xa_sa - Ya_sa)) +
          t * RCLike.re (traceSpectralHessianCLM Φ ((1 - s) • Ma_sa + s • Ya_sa)
            (Xa_sa - Ya_sa) (Xa_sa - Ya_sa)))) volume 0 1 :=
      (ContinuousOn.mul (by fun_prop) (ContinuousOn.add
        ((continuousOn_re_traceSpectralHessianCLM_segment hdiff hMa hXa _).const_mul (1 - t))
        ((continuousOn_re_traceSpectralHessianCLM_segment hdiff hMa hYa _).const_mul
          t))).intervalIntegrable_of_Icc zero_le_one
    rw [← intervalIntegral.integral_const_mul a, ← intervalIntegral.integral_const_mul b,
      ← intervalIntegral.integral_add (hint1.const_mul a) (hint2.const_mul b)]
    refine intervalIntegral.integral_mono_on zero_le_one hinta
      ((hint1.const_mul a).add (hint2.const_mul b)) fun s hs ↦ ?_
    have h1X : RCLike.re (traceSpectralHessianCLM Φ ((1 - s) • Ma_sa + s • Xa_sa)
        (Xa_sa - Ya_sa) (Xa_sa - Ya_sa)) ≤
        a * RCLike.re (traceSpectralHessianCLM Φ ((1 - s) • M₁_sa + s • X₁_sa)
          (X₁_sa - Y₁_sa) (X₁_sa - Y₁_sa)) +
        b * RCLike.re (traceSpectralHessianCLM Φ ((1 - s) • M₂_sa + s • X₂_sa)
          (X₂_sa - Y₂_sa) (X₂_sa - Y₂_sa)) := by
      have hp1 : (1 - s) • Ma_sa + s • Xa_sa =
          a • ((1 - s) • M₁_sa + s • X₁_sa) + b • ((1 - s) • M₂_sa + s • X₂_sa) := by
        dsimp only [Ma_sa, M₁_sa, M₂_sa]
        rw [hXa_eq, hYa_eq]
        module
      have hp2 : Xa_sa - Ya_sa = a • (X₁_sa - Y₁_sa) + b • (X₂_sa - Y₂_sa) := by
        rw [hXa_eq, hYa_eq]
        module
      have hm1 : ((1 - s) • M₁_sa + s • X₁_sa, X₁_sa - Y₁_sa) ∈
          ({A : selfAdjoint (Matrix (Fin d) (Fin d) ℂ) | (A : Matrix (Fin d) (Fin d) ℂ).PosDef} ×ˢ
            (Set.univ : Set (selfAdjoint (Matrix (Fin d) (Fin d) ℂ)))) :=
        ⟨hM₁.one_sub_smul_add_smul hX₁ hs, Set.mem_univ _⟩
      have hm2 : ((1 - s) • M₂_sa + s • X₂_sa, X₂_sa - Y₂_sa) ∈
          ({A : selfAdjoint (Matrix (Fin d) (Fin d) ℂ) | (A : Matrix (Fin d) (Fin d) ℂ).PosDef} ×ˢ
            (Set.univ : Set (selfAdjoint (Matrix (Fin d) (Fin d) ℂ)))) :=
        ⟨hM₂.one_sub_smul_add_smul hX₂ hs, Set.mem_univ _⟩
      have hcv := (hv d).2 hm1 hm2 ha hb hab
      dsimp only at hcv
      rwa [show a • ((1 - s) • M₁_sa + s • X₁_sa, X₁_sa - Y₁_sa) +
          b • ((1 - s) • M₂_sa + s • X₂_sa, X₂_sa - Y₂_sa) =
          ((1 - s) • Ma_sa + s • Xa_sa, Xa_sa - Ya_sa) from Prod.ext hp1.symm hp2.symm]
        at hcv
    have h1Y : RCLike.re (traceSpectralHessianCLM Φ ((1 - s) • Ma_sa + s • Ya_sa)
        (Xa_sa - Ya_sa) (Xa_sa - Ya_sa)) ≤
        a * RCLike.re (traceSpectralHessianCLM Φ ((1 - s) • M₁_sa + s • Y₁_sa)
          (X₁_sa - Y₁_sa) (X₁_sa - Y₁_sa)) +
        b * RCLike.re (traceSpectralHessianCLM Φ ((1 - s) • M₂_sa + s • Y₂_sa)
          (X₂_sa - Y₂_sa) (X₂_sa - Y₂_sa)) := by
      have hp1 : (1 - s) • Ma_sa + s • Ya_sa =
          a • ((1 - s) • M₁_sa + s • Y₁_sa) + b • ((1 - s) • M₂_sa + s • Y₂_sa) := by
        dsimp only [Ma_sa, M₁_sa, M₂_sa]
        rw [hXa_eq, hYa_eq]
        module
      have hp2 : Xa_sa - Ya_sa = a • (X₁_sa - Y₁_sa) + b • (X₂_sa - Y₂_sa) := by
        rw [hXa_eq, hYa_eq]
        module
      have hm1 : ((1 - s) • M₁_sa + s • Y₁_sa, X₁_sa - Y₁_sa) ∈
          ({A : selfAdjoint (Matrix (Fin d) (Fin d) ℂ) | (A : Matrix (Fin d) (Fin d) ℂ).PosDef} ×ˢ
            (Set.univ : Set (selfAdjoint (Matrix (Fin d) (Fin d) ℂ)))) :=
        ⟨hM₁.one_sub_smul_add_smul hY₁ hs, Set.mem_univ _⟩
      have hm2 : ((1 - s) • M₂_sa + s • Y₂_sa, X₂_sa - Y₂_sa) ∈
          ({A : selfAdjoint (Matrix (Fin d) (Fin d) ℂ) | (A : Matrix (Fin d) (Fin d) ℂ).PosDef} ×ˢ
            (Set.univ : Set (selfAdjoint (Matrix (Fin d) (Fin d) ℂ)))) :=
        ⟨hM₂.one_sub_smul_add_smul hY₂ hs, Set.mem_univ _⟩
      have hcv := (hv d).2 hm1 hm2 ha hb hab
      dsimp only at hcv
      rwa [show a • ((1 - s) • M₁_sa + s • Y₁_sa, X₁_sa - Y₁_sa) +
          b • ((1 - s) • M₂_sa + s • Y₂_sa, X₂_sa - Y₂_sa) =
          ((1 - s) • Ma_sa + s • Ya_sa, Xa_sa - Ya_sa) from Prod.ext hp1.symm hp2.symm]
        at hcv
    have hw_nn : 0 ≤ (1 - s) * t * (1 - t) :=
      mul_nonneg (mul_nonneg (sub_nonneg.2 hs.2) ht.1) (sub_nonneg.2 ht.2)
    have hinner :
        (1 - t) * RCLike.re (traceSpectralHessianCLM Φ ((1 - s) • Ma_sa + s • Xa_sa)
            (Xa_sa - Ya_sa) (Xa_sa - Ya_sa)) +
          t * RCLike.re (traceSpectralHessianCLM Φ ((1 - s) • Ma_sa + s • Ya_sa)
            (Xa_sa - Ya_sa) (Xa_sa - Ya_sa)) ≤
        a * ((1 - t) * RCLike.re (traceSpectralHessianCLM Φ ((1 - s) • M₁_sa + s • X₁_sa)
            (X₁_sa - Y₁_sa) (X₁_sa - Y₁_sa)) +
          t * RCLike.re (traceSpectralHessianCLM Φ ((1 - s) • M₁_sa + s • Y₁_sa)
            (X₁_sa - Y₁_sa) (X₁_sa - Y₁_sa))) +
        b * ((1 - t) * RCLike.re (traceSpectralHessianCLM Φ ((1 - s) • M₂_sa + s • X₂_sa)
            (X₂_sa - Y₂_sa) (X₂_sa - Y₂_sa)) +
          t * RCLike.re (traceSpectralHessianCLM Φ ((1 - s) • M₂_sa + s • Y₂_sa)
            (X₂_sa - Y₂_sa) (X₂_sa - Y₂_sa))) := by
      have ha1 := mul_le_mul_of_nonneg_left h1X (sub_nonneg.2 ht.2)
      have ha2 := mul_le_mul_of_nonneg_left h1Y ht.1
      linarith
    have houter := mul_le_mul_of_nonneg_left hinner hw_nn
    linarith
  rintro ⟨X₁, Y₁⟩ ⟨hX₁, hY₁⟩ ⟨X₂, Y₂⟩ ⟨hX₂, hY₂⟩ a b ha hb hab
  dsimp only
  have hXa : (a • X₁ + b • X₂).PosSemidef := (hX₁.smul ha).add (hX₂.smul hb)
  have hYa : (a • Y₁ + b • Y₂).PosSemidef := (hY₁.smul ha).add (hY₂.smul hb)
  have hlim_lhs := tendsto_matrixPhiDefect_add_smul_one hcont hXa hYa ht
  have hlim_rhs := (tendsto_matrixPhiDefect_add_smul_one hcont hX₁ hY₁ ht).const_mul a |>.add
    ((tendsto_matrixPhiDefect_add_smul_one hcont hX₂ hY₂ ht).const_mul b)
  refine le_of_tendsto_of_tendsto hlim_lhs hlim_rhs ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hineq := hposdef_conv
    (by simpa only [add_comm] using (PosDef.one.smul hε).add_posSemidef hX₁)
    (by simpa only [add_comm] using (PosDef.one.smul hε).add_posSemidef hX₂)
    (by simpa only [add_comm] using (PosDef.one.smul hε).add_posSemidef hY₁)
    (by simpa only [add_comm] using (PosDef.one.smul hε).add_posSemidef hY₂)
    ha hb hab
  have hx_eq : a • (X₁ + ε • 1) + b • (X₂ + ε • 1) = (a • X₁ + b • X₂) + ε • 1 := by
    calc a • (X₁ + ε • 1) + b • (X₂ + ε • 1)
        = (a • X₁ + b • X₂) + (a + b) • (ε • 1) := by module
      _ = (a • X₁ + b • X₂) + ε • 1 := by rw [hab, one_smul]
  have hy_eq : a • (Y₁ + ε • 1) + b • (Y₂ + ε • 1) = (a • Y₁ + b • Y₂) + ε • 1 := by
    calc a • (Y₁ + ε • 1) + b • (Y₂ + ε • 1)
        = (a • Y₁ + b • Y₂) + (a + b) • (ε • 1) := by module
      _ = (a • Y₁ + b • Y₂) + ε • 1 := by rw [hab, one_smul]
  rwa [hx_eq, hy_eq] at hineq

private lemma finOne_re_traceSpectralHessianCLM (Φ : ℝ → ℝ) (x y : ℝ) :
    RCLike.re (traceSpectralHessianCLM Φ (finOneSA x) (finOneSA y) (finOneSA y)) =
      deriv (deriv Φ) x * y ^ 2 := by
  rw [re_traceSpectralHessianCLM_self_eq_sum]
  dsimp only
  let hA : ((finOneSA x : selfAdjoint (Matrix (Fin 1) (Fin 1) ℂ)) :
      Matrix (Fin 1) (Fin 1) ℂ).IsHermitian :=
    isHermitian_iff_isSelfAdjoint.mpr (finOneSA x).2
  set U : Matrix (Fin 1) (Fin 1) ℂ := ↑hA.eigenvectorUnitary
  have hU1 : ‖U 0 0‖ = 1 := by
    have hUU : (Uᴴ * U) 0 0 = 1 := by
      have h : Uᴴ * U = 1 := by
        simpa [U, Unitary.coe_star, star_eq_conjTranspose] using
          Unitary.coe_star_mul_self hA.eigenvectorUnitary
      rw [h, Matrix.one_apply_eq]
    rw [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      conjTranspose_apply, RCLike.star_def, mul_comm, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, ← Complex.ofReal_one] at hUU
    have hsq : ‖U 0 0‖ ^ 2 = 1 := Complex.ofReal_injective hUU
    nlinarith [norm_nonneg (U 0 0)]
  have heig : hA.eigenvalues 0 = x := by
    have htr : ((finOneSA x : Matrix (Fin 1) (Fin 1) ℂ)).trace = (x : ℂ) := by simp [trace]
    rw [hA.trace_eq_sum_eigenvalues, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton] at htr
    exact Complex.ofReal_injective htr
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  change dslope (deriv Φ) (hA.eigenvalues 0) (hA.eigenvalues 0) *
      ‖(Uᴴ * (finOneSA y : Matrix (Fin 1) (Fin 1) ℂ) * U) 0 0‖ ^ 2 =
    deriv (deriv Φ) x * y ^ 2
  have hnorm : ‖(Uᴴ * (finOneSA y : Matrix (Fin 1) (Fin 1) ℂ) * U) 0 0‖ = |y| := by
    have hmat : (Uᴴ * (finOneSA y : Matrix (Fin 1) (Fin 1) ℂ) * U) 0 0 =
        (y : ℂ) * ((starRingEnd ℂ) (U 0 0) * U 0 0) := by
      simp [Matrix.mul_apply]
      ring
    rw [hmat, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_conj,
      hU1, mul_one, mul_one]
  rw [heig, dslope_same, hnorm, sq_abs]

private lemma deriv2_pos_of_hessian_convex {Φ : ℝ → ℝ}
    (hcont : ContinuousOn Φ (Set.Ici 0)) (hconv : ConvexOn ℝ (Set.Ici 0) Φ)
    (hdiff : ContDiffOn ℝ 2 Φ (Set.Ioi 0))
    (hnaff : ¬ ∃ a b : ℝ, ∀ x ∈ Set.Ici (0 : ℝ), Φ x = a * x + b)
    (hv : ∀ (d : ℕ) [NeZero d],
      ConvexOn ℝ
        ({A : selfAdjoint (Matrix (Fin d) (Fin d) ℂ) | (A : Matrix (Fin d) (Fin d) ℂ).PosDef} ×ˢ
          (Set.univ : Set (selfAdjoint (Matrix (Fin d) (Fin d) ℂ))))
        (fun p ↦ RCLike.re (traceSpectralHessianCLM Φ p.1 p.2 p.2))) :
    ∀ s ∈ Set.Ioi (0 : ℝ), 0 < deriv (deriv Φ) s := by
  have hnn : ∀ x > 0, 0 ≤ deriv (deriv Φ) x :=
    fun x hx ↦ deriv2_nonneg_of_convexOn hconv hdiff x hx
  have hhalf : ∀ x₀ > 0, deriv (deriv Φ) x₀ = 0 →
      ∀ y > x₀ / 2, deriv (deriv Φ) y = 0 := by
    intro x₀ hx₀ hdx₀ y hy
    have hy_pos : 0 < y := by linarith
    set v : ℝ := 2 * y - x₀
    have hv_pos : 0 < v := by linarith
    have h1 : (finOneSA x₀, finOneSA 2) ∈
        ({A : selfAdjoint (Matrix (Fin 1) (Fin 1) ℂ) | (A : Matrix (Fin 1) (Fin 1) ℂ).PosDef} ×ˢ
          Set.univ) := ⟨finOne_posDef_of_pos hx₀, Set.mem_univ _⟩
    have h2 : (finOneSA v, finOneSA 0) ∈
        ({A : selfAdjoint (Matrix (Fin 1) (Fin 1) ℂ) | (A : Matrix (Fin 1) (Fin 1) ℂ).PosDef} ×ˢ
          Set.univ) := ⟨finOne_posDef_of_pos hv_pos, Set.mem_univ _⟩
    have hcv := (hv 1).2 h1 h2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hp : (1 / 2 : ℝ) • (finOneSA x₀, finOneSA 2) + (1 / 2 : ℝ) • (finOneSA v, finOneSA 0) =
        (finOneSA y, finOneSA 1) := by
      have hcoe : ∀ (r : ℝ) (M : selfAdjoint (Matrix (Fin 1) (Fin 1) ℂ)),
          ((r • M : selfAdjoint (Matrix (Fin 1) (Fin 1) ℂ)) : Matrix (Fin 1) (Fin 1) ℂ) =
          r • (M : Matrix (Fin 1) (Fin 1) ℂ) := fun _ _ ↦ rfl
      ext i j
      · fin_cases i
        fin_cases j
        simp only [Prod.fst_add, Prod.smul_fst, finOneSA_coe, AddSubgroup.coe_add,
          Matrix.add_apply, Matrix.of_apply, hcoe, Matrix.smul_apply, Complex.real_smul]
        apply Complex.ext
        · simp; linarith
        · simp
      · fin_cases i
        fin_cases j
        simp only [Prod.snd_add, Prod.smul_snd, finOneSA_coe, AddSubgroup.coe_add,
          Matrix.add_apply, Matrix.of_apply, hcoe, Matrix.smul_apply, Complex.real_smul]
        apply Complex.ext <;> simp
    dsimp only at hcv
    rw [hp, finOne_re_traceSpectralHessianCLM, finOne_re_traceSpectralHessianCLM,
      finOne_re_traceSpectralHessianCLM, hdx₀] at hcv
    simp only [zero_mul, mul_zero, smul_eq_mul, one_pow, mul_one] at hcv
    have hle : deriv (deriv Φ) y ≤ 0 := by linarith
    exact le_antisymm hle (hnn y hy_pos)
  intro s hs
  by_contra hle
  push Not at hle
  have hs0 : deriv (deriv Φ) s = 0 := le_antisymm hle (hnn s hs)
  exact hnaff (eq_affine_of_deriv2_eq_zero_on_Ioi hcont hdiff
    (forall_eq_zero_of_half_eq_zero hhalf s hs hs0))

private lemma finOne_re_traceMulLeft_daleckiiKreinDerivInvCLM (Φ : ℝ → ℝ) (x : ℝ) :
    RCLike.re (traceMulLeftCLM (𝕜 := ℂ)
      (daleckiiKreinDerivInvCLM Φ (finOneSA x) (finOneSA 1)) (finOneSA 1)) =
      (deriv (deriv Φ) x)⁻¹ := by
  rw [re_traceMulLeft_daleckiiKreinDerivInvCLM_eq_sum]
  dsimp only
  let hA : ((finOneSA x : selfAdjoint (Matrix (Fin 1) (Fin 1) ℂ)) :
      Matrix (Fin 1) (Fin 1) ℂ).IsHermitian :=
    isHermitian_iff_isSelfAdjoint.mpr (finOneSA x).2
  set U : Matrix (Fin 1) (Fin 1) ℂ := ↑hA.eigenvectorUnitary
  have hU1 : ‖U 0 0‖ = 1 := by
    have hUU : (Uᴴ * U) 0 0 = 1 := by
      have h : Uᴴ * U = 1 := by
        simpa [U, Unitary.coe_star, star_eq_conjTranspose] using
          Unitary.coe_star_mul_self hA.eigenvectorUnitary
      rw [h, Matrix.one_apply_eq]
    rw [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      conjTranspose_apply, RCLike.star_def, mul_comm, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, ← Complex.ofReal_one] at hUU
    have hsq : ‖U 0 0‖ ^ 2 = 1 := Complex.ofReal_injective hUU
    nlinarith [norm_nonneg (U 0 0)]
  have heig : hA.eigenvalues 0 = x := by
    have htr : ((finOneSA x : Matrix (Fin 1) (Fin 1) ℂ)).trace = (x : ℂ) := by simp [trace]
    rw [hA.trace_eq_sum_eigenvalues, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton] at htr
    exact Complex.ofReal_injective htr
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  change (dslope (deriv Φ) (hA.eigenvalues 0) (hA.eigenvalues 0))⁻¹ *
      ‖(Uᴴ * (finOneSA 1 : Matrix (Fin 1) (Fin 1) ℂ) * U) 0 0‖ ^ 2 =
    (deriv (deriv Φ) x)⁻¹
  have hnorm : ‖(Uᴴ * (finOneSA 1 : Matrix (Fin 1) (Fin 1) ℂ) * U) 0 0‖ = 1 := by
    simp [Matrix.mul_apply, hU1]
  rw [heig, dslope_same, hnorm, one_pow, mul_one]

private lemma deriv2_pos_of_inv_concave {Φ : ℝ → ℝ}
    (hcont : ContinuousOn Φ (Set.Ici 0)) (hconv : ConvexOn ℝ (Set.Ici 0) Φ)
    (hdiff : ContDiffOn ℝ 2 Φ (Set.Ioi 0))
    (hnaff : ¬ ∃ a b : ℝ, ∀ x ∈ Set.Ici (0 : ℝ), Φ x = a * x + b)
    (hi : ∀ (d : ℕ) [NeZero d] (B : selfAdjoint (Matrix (Fin d) (Fin d) ℂ)),
      ConcaveOn ℝ
        {A : selfAdjoint (Matrix (Fin d) (Fin d) ℂ) | (A : Matrix (Fin d) (Fin d) ℂ).PosDef}
        (fun A ↦ RCLike.re (traceMulLeftCLM (𝕜 := ℂ) (daleckiiKreinDerivInvCLM Φ A B) B))) :
    ∀ s ∈ Set.Ioi (0 : ℝ), 0 < deriv (deriv Φ) s := by
  have hnn : ∀ x > 0, 0 ≤ deriv (deriv Φ) x :=
    fun x hx ↦ deriv2_nonneg_of_convexOn hconv hdiff x hx
  have hconc : ConcaveOn ℝ (Set.Ioi (0 : ℝ)) (fun x : ℝ ↦ (deriv (deriv Φ) x)⁻¹) := by
    refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hx' : 0 < x := hx
    have hy' : 0 < y := hy
    have hcv := (hi 1 (finOneSA 1)).2 (x := finOneSA x) (y := finOneSA y)
      (finOne_posDef_of_pos hx') (finOne_posDef_of_pos hy') ha hb hab
    have hcomb : a • finOneSA x + b • finOneSA y = finOneSA (a * x + b * y) := by
      ext i j; fin_cases i; fin_cases j; simp [Complex.real_smul]
    dsimp only at hcv ⊢
    rw [hcomb] at hcv
    simpa only [finOne_re_traceMulLeft_daleckiiKreinDerivInvCLM, smul_eq_mul] using hcv
  intro s hs
  by_contra hle
  push Not at hle
  have hs0 : deriv (deriv Φ) s = 0 := le_antisymm hle (hnn s hs)
  have hall : ∀ y > 0, deriv (deriv Φ) y = 0 := by
    intro y hy
    rcases lt_trichotomy y s with hlt | rfl | hgt
    · set z : ℝ := 2 * s - y
      have hy' : 0 < y := hy
      have hs' : 0 < s := hs
      have hz : 0 < z := by dsimp [z]; linarith
      have hineq := hconc.2 hy hz (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      have hmid : (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • z = s := by
        simp [smul_eq_mul, z]; ring
      dsimp only at hineq
      rw [hmid, hs0, _root_.inv_zero] at hineq
      have hy_inv_nn : 0 ≤ (deriv (deriv Φ) y)⁻¹ := inv_nonneg.2 (hnn y hy)
      have hz_inv_nn : 0 ≤ (deriv (deriv Φ) z)⁻¹ := inv_nonneg.2 (hnn z hz)
      simp only [smul_eq_mul] at hineq
      have hy_inv0 : (deriv (deriv Φ) y)⁻¹ = 0 := by linarith
      exact inv_eq_zero.1 hy_inv0
    · exact hs0
    · set z : ℝ := s / 2
      have hs_pos : 0 < s := hs
      have hy_pos : 0 < y := hy
      have hz : 0 < z := by dsimp [z]; linarith
      set a : ℝ := (s - z) / (y - z)
      set b : ℝ := 1 - a
      have hyz : 0 < y - z := by dsimp [z]; linarith
      have ha : 0 < a := div_pos (by dsimp [z]; linarith) hyz
      have hb : 0 ≤ b := by
        dsimp [b, a]
        rw [sub_nonneg, div_le_one hyz]
        dsimp [z]; linarith
      have hab : a + b = 1 := by ring
      have hcomb : a • y + b • z = s := by
        simp only [smul_eq_mul, a, b]
        field_simp [hyz.ne']
        ring
      have hineq := hconc.2 hy hz ha.le hb hab
      dsimp only at hineq
      rw [hcomb, hs0, _root_.inv_zero] at hineq
      have hy_inv_nn : 0 ≤ (deriv (deriv Φ) y)⁻¹ := inv_nonneg.2 (hnn y hy)
      have hz_inv_nn : 0 ≤ (deriv (deriv Φ) z)⁻¹ := inv_nonneg.2 (hnn z hz)
      simp only [smul_eq_mul] at hineq
      have hay0 : a * (deriv (deriv Φ) y)⁻¹ = 0 := by
        nlinarith
      rcases mul_eq_zero.1 hay0 with ha0 | hy0
      · exact absurd ha0 ha.ne'
      · exact inv_eq_zero.1 hy0
  exact hnaff (eq_affine_of_deriv2_eq_zero_on_Ioi hcont hdiff hall)

private def saInner {d : ℕ} (G H : selfAdjoint (Matrix (Fin d) (Fin d) ℂ)) : ℝ :=
  RCLike.re ((G : Matrix (Fin d) (Fin d) ℂ) * (H : Matrix (Fin d) (Fin d) ℂ)).trace

private lemma saInner_symm {d : ℕ} (G H : selfAdjoint (Matrix (Fin d) (Fin d) ℂ)) :
    saInner G H = saInner H G := by
  rw [saInner, saInner, trace_mul_comm]

private lemma saInner_add_left {d : ℕ} (G₁ G₂ H : selfAdjoint (Matrix (Fin d) (Fin d) ℂ)) :
    saInner (G₁ + G₂) H = saInner G₁ H + saInner G₂ H := by
  simp [saInner, AddSubgroup.coe_add, add_mul]

private lemma saInner_smul_left {d : ℕ} (r : ℝ) (G H : selfAdjoint (Matrix (Fin d) (Fin d) ℂ)) :
    saInner (r • G) H = r * saInner G H := by
  have hcoe : ((r • G : selfAdjoint (Matrix (Fin d) (Fin d) ℂ)) : Matrix (Fin d) (Fin d) ℂ) =
      r • (G : Matrix (Fin d) (Fin d) ℂ) := rfl
  simp [saInner, hcoe]

private lemma saInner_add_right {d : ℕ} (G H₁ H₂ : selfAdjoint (Matrix (Fin d) (Fin d) ℂ)) :
    saInner G (H₁ + H₂) = saInner G H₁ + saInner G H₂ := by
  rw [saInner_symm, saInner_add_left, saInner_symm H₁, saInner_symm H₂]

private lemma saInner_smul_right {d : ℕ} (r : ℝ) (G H : selfAdjoint (Matrix (Fin d) (Fin d) ℂ)) :
    saInner G (r • H) = r * saInner G H := by
  rw [saInner_symm, saInner_smul_left, saInner_symm]

private lemma saInner_sub_left {d : ℕ} (G₁ G₂ H : selfAdjoint (Matrix (Fin d) (Fin d) ℂ)) :
    saInner (G₁ - G₂) H = saInner G₁ H - saInner G₂ H := by
  rw [sub_eq_add_neg, saInner_add_left, ← neg_one_smul ℝ G₂, saInner_smul_left]
  ring

private lemma saInner_sub_right {d : ℕ} (G H₁ H₂ : selfAdjoint (Matrix (Fin d) (Fin d) ℂ)) :
    saInner G (H₁ - H₂) = saInner G H₁ - saInner G H₂ := by
  rw [saInner_symm, saInner_sub_left, saInner_symm H₁, saInner_symm H₂]

private def dkOp (Φ : ℝ → ℝ) {d : ℕ} (A : selfAdjoint (Matrix (Fin d) (Fin d) ℂ)) :
    selfAdjoint (Matrix (Fin d) (Fin d) ℂ) →ₗ[ℝ] selfAdjoint (Matrix (Fin d) (Fin d) ℂ) where
  toFun G := ⟨daleckiiKreinCLM (deriv Φ) A G, isSelfAdjoint_daleckiiKreinCLM (deriv Φ) A G⟩
  map_add' G₁ G₂ := by ext i j; simp [map_add]
  map_smul' r G := by ext i j; simp [map_smul]

private lemma saInner_dkOp_eq_hessian (Φ : ℝ → ℝ) {d : ℕ}
    (A B : selfAdjoint (Matrix (Fin d) (Fin d) ℂ)) :
    saInner B (dkOp Φ A B) = RCLike.re (traceSpectralHessianCLM Φ A B B) := by
  rw [saInner_symm, saInner, traceSpectralHessianCLM_apply]
  rfl

private lemma saInner_dkOp_self_symm (Φ : ℝ → ℝ) {d : ℕ}
    (A G H : selfAdjoint (Matrix (Fin d) (Fin d) ℂ)) :
    saInner G (dkOp Φ A H) = saInner (dkOp Φ A G) H := by
  set hAh : (A : Matrix (Fin d) (Fin d) ℂ).IsHermitian := isHermitian_iff_isSelfAdjoint.mpr A.2
  set U : Matrix (Fin d) (Fin d) ℂ := ↑hAh.eigenvectorUnitary
  set Γ : Matrix (Fin d) (Fin d) ℝ := dividedDiffMatrix (deriv Φ) (A : Matrix (Fin d) (Fin d) ℂ) hAh
  set MG : Matrix (Fin d) (Fin d) ℂ := Uᴴ * (G : Matrix (Fin d) (Fin d) ℂ) * U
  set MH : Matrix (Fin d) (Fin d) ℂ := Uᴴ * (H : Matrix (Fin d) (Fin d) ℂ) * U
  have hconj : ∀ (D X : Matrix (Fin d) (Fin d) ℂ),
      (U * D * Uᴴ * X).trace = (D * (Uᴴ * X * U)).trace := fun D X ↦ by
    rw [Matrix.mul_assoc U, Matrix.mul_assoc U, trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have hre_sum : ∀ f : Fin d → Fin d → ℂ,
      (∑ i, ∑ j, f i j).re = ∑ i, ∑ j, (f i j).re := fun f ↦ by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Complex.re_sum _ _
  have h1 : saInner G (dkOp Φ A H) =
      ∑ i : Fin d, ∑ j : Fin d, Γ i j * RCLike.re (MH i j * MG j i) := by
    rw [saInner_symm, saInner]
    dsimp [dkOp]
    rw [daleckiiKreinCLM_apply]
    dsimp only
    rw [hconj]
    have htr : (Γ.map (algebraMap ℝ ℂ) ⊙ MH * MG).trace =
        ∑ i : Fin d, ∑ j : Fin d, (Γ.map (algebraMap ℝ ℂ) ⊙ MH) i j * MG j i := by
      simp only [trace, diag_apply, Matrix.mul_apply]
    change (Γ.map (algebraMap ℝ ℂ) ⊙ MH * MG).trace.re = _
    rw [htr, hre_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [hadamard_apply, map_apply, RCLike.algebraMap_eq_ofReal, mul_assoc]
    exact Complex.re_ofReal_mul (Γ i j) (MH i j * MG j i)
  have h2 : saInner (dkOp Φ A G) H =
      ∑ i : Fin d, ∑ j : Fin d, Γ i j * RCLike.re (MG i j * MH j i) := by
    rw [saInner]
    dsimp [dkOp]
    rw [daleckiiKreinCLM_apply]
    dsimp only
    rw [hconj]
    have htr : (Γ.map (algebraMap ℝ ℂ) ⊙ MG * MH).trace =
        ∑ i : Fin d, ∑ j : Fin d, (Γ.map (algebraMap ℝ ℂ) ⊙ MG) i j * MH j i := by
      simp only [trace, diag_apply, Matrix.mul_apply]
    change (Γ.map (algebraMap ℝ ℂ) ⊙ MG * MH).trace.re = _
    rw [htr, hre_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [hadamard_apply, map_apply, RCLike.algebraMap_eq_ofReal, mul_assoc]
    exact Complex.re_ofReal_mul (Γ i j) (MG i j * MH j i)
  rw [h1, h2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hΓ : Γ j i = Γ i j := by
    have htrp := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M j i)
      (dividedDiffMatrix_transpose (deriv Φ) (A : Matrix (Fin d) (Fin d) ℂ) hAh)
    simpa only [Γ, dividedDiffMatrix_apply, transpose_apply] using htrp.symm
  rw [hΓ, mul_comm (MH j i) (MG i j)]

private lemma saInner_dkOp_nonneg {Φ : ℝ → ℝ}
    (hΦ_pos : ∀ s ∈ Set.Ioi (0 : ℝ), 0 < deriv (deriv Φ) s)
    (hdiff : ContDiffOn ℝ 2 Φ (Set.Ioi 0)) {d : ℕ}
    {A : selfAdjoint (Matrix (Fin d) (Fin d) ℂ)} (hA : (A : Matrix (Fin d) (Fin d) ℂ).PosDef)
    (X : selfAdjoint (Matrix (Fin d) (Fin d) ℂ)) :
    0 ≤ saInner X (dkOp Φ A X) := by
  rw [saInner_dkOp_eq_hessian, re_traceSpectralHessianCLM_self_eq_sum]
  dsimp only
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
  have hpos := dividedDiffMatrix_deriv_pos_of_posDef hΦ_pos hdiff hA i j
  rw [dividedDiffMatrix_apply] at hpos
  exact mul_nonneg hpos.le (sq_nonneg _)

private lemma saInner_sub_dkOp_sub {Φ : ℝ → ℝ}
    (hΦ_pos : ∀ s ∈ Set.Ioi (0 : ℝ), 0 < deriv (deriv Φ) s)
    (hdiff : ContDiffOn ℝ 2 Φ (Set.Ioi 0)) {d : ℕ}
    {A : selfAdjoint (Matrix (Fin d) (Fin d) ℂ)} (hA : (A : Matrix (Fin d) (Fin d) ℂ).PosDef)
    (B C : selfAdjoint (Matrix (Fin d) (Fin d) ℂ)) :
    0 ≤ saInner B (dkOp Φ A B) - 2 * saInner C B +
      RCLike.re (traceMulLeftCLM (𝕜 := ℂ) (daleckiiKreinDerivInvCLM Φ A C) C) := by
  set S : selfAdjoint (Matrix (Fin d) (Fin d) ℂ) := daleckiiKreinDerivInvCLM Φ A C
  have hdkS : dkOp Φ A S = C := by
    ext i j
    exact congrArg (fun M : Matrix (Fin d) (Fin d) ℂ ↦ M i j)
      (daleckiiKreinCLM_daleckiiKreinDerivInvCLM_of_pos hΦ_pos hdiff hA C)
  have hS_tr : RCLike.re (traceMulLeftCLM (𝕜 := ℂ) S C) = saInner C S := by
    rw [traceMulLeftCLM_apply, ← saInner, saInner_symm]
  have hnn := saInner_dkOp_nonneg hΦ_pos hdiff hA (B - S)
  rw [map_sub, saInner_sub_left, saInner_sub_right, saInner_sub_right, hdkS] at hnn
  have hsym1 : saInner S (dkOp Φ A B) = saInner C B := by
    rw [saInner_dkOp_self_symm, hdkS]
  have hsym2 : saInner S C = saInner C S := saInner_symm S C
  rw [hsym1, hsym2, ← hS_tr, saInner_symm B C] at hnn
  linarith

private lemma tfae_v_imp_i {Φ : ℝ → ℝ}
    (hcont : ContinuousOn Φ (Set.Ici 0)) (hconv : ConvexOn ℝ (Set.Ici 0) Φ)
    (hdiff : ContDiffOn ℝ 2 Φ (Set.Ioi 0))
    (hnaff : ¬ ∃ a b : ℝ, ∀ x ∈ Set.Ici (0 : ℝ), Φ x = a * x + b)
    (hv : ∀ (d : ℕ) [NeZero d],
      ConvexOn ℝ
        ({A : selfAdjoint (Matrix (Fin d) (Fin d) ℂ) | (A : Matrix (Fin d) (Fin d) ℂ).PosDef} ×ˢ
          (Set.univ : Set (selfAdjoint (Matrix (Fin d) (Fin d) ℂ))))
        (fun p ↦ RCLike.re (traceSpectralHessianCLM Φ p.1 p.2 p.2))) :
    ∀ (d : ℕ) [NeZero d] (B : selfAdjoint (Matrix (Fin d) (Fin d) ℂ)),
      ConcaveOn ℝ
        {A : selfAdjoint (Matrix (Fin d) (Fin d) ℂ) | (A : Matrix (Fin d) (Fin d) ℂ).PosDef}
        (fun A ↦ RCLike.re (traceMulLeftCLM (𝕜 := ℂ) (daleckiiKreinDerivInvCLM Φ A B) B)) := by
  have hΦ_pos := deriv2_pos_of_hessian_convex hcont hconv hdiff hnaff hv
  intro d _ C
  refine ⟨fun A₁ hA₁ A₂ hA₂ a b ha hb hab ↦ TauCeti.convex_setOfPred_posDef hA₁ hA₂ ha hb hab, ?_⟩
  intro A₁ hA₁ A₂ hA₂ a b ha hb hab
  dsimp only
  set A := a • A₁ + b • A₂
  have hA : (A : Matrix (Fin d) (Fin d) ℂ).PosDef :=
    TauCeti.convex_setOfPred_posDef hA₁ hA₂ ha hb hab
  set B₁ := daleckiiKreinDerivInvCLM Φ A₁ C
  set B₂ := daleckiiKreinDerivInvCLM Φ A₂ C
  set B := a • B₁ + b • B₂
  have hB₁_val : saInner B₁ (dkOp Φ A₁ B₁) =
      RCLike.re (traceMulLeftCLM (𝕜 := ℂ) (daleckiiKreinDerivInvCLM Φ A₁ C) C) := by
    have hdk : dkOp Φ A₁ B₁ = C := by
      ext i j
      exact congrArg (fun M : Matrix (Fin d) (Fin d) ℂ ↦ M i j)
        (daleckiiKreinCLM_daleckiiKreinDerivInvCLM_of_pos hΦ_pos hdiff hA₁ C)
    rw [hdk, traceMulLeftCLM_apply, ← saInner]
  have hB₂_val : saInner B₂ (dkOp Φ A₂ B₂) =
      RCLike.re (traceMulLeftCLM (𝕜 := ℂ) (daleckiiKreinDerivInvCLM Φ A₂ C) C) := by
    have hdk : dkOp Φ A₂ B₂ = C := by
      ext i j
      exact congrArg (fun M : Matrix (Fin d) (Fin d) ℂ ↦ M i j)
        (daleckiiKreinCLM_daleckiiKreinDerivInvCLM_of_pos hΦ_pos hdiff hA₂ C)
    rw [hdk, traceMulLeftCLM_apply, ← saInner]
  have hmem1 : (A₁, B₁) ∈
      ({X : selfAdjoint (Matrix (Fin d) (Fin d) ℂ) | (X : Matrix (Fin d) (Fin d) ℂ).PosDef} ×ˢ
        (Set.univ : Set (selfAdjoint (Matrix (Fin d) (Fin d) ℂ)))) :=
    ⟨hA₁, Set.mem_univ B₁⟩
  have hmem2 : (A₂, B₂) ∈
      ({X : selfAdjoint (Matrix (Fin d) (Fin d) ℂ) | (X : Matrix (Fin d) (Fin d) ℂ).PosDef} ×ˢ
        (Set.univ : Set (selfAdjoint (Matrix (Fin d) (Fin d) ℂ)))) :=
    ⟨hA₂, Set.mem_univ B₂⟩
  have hcv := (hv d).2 hmem1 hmem2 ha hb hab
  dsimp only at hcv
  rw [show a • (A₁, B₁) + b • (A₂, B₂) = (A, B) from rfl,
    ← saInner_dkOp_eq_hessian, ← saInner_dkOp_eq_hessian, ← saInner_dkOp_eq_hessian,
    hB₁_val, hB₂_val] at hcv
  have hquad := saInner_sub_dkOp_sub hΦ_pos hdiff hA B C
  have hCB : saInner C B =
      a * RCLike.re (traceMulLeftCLM (𝕜 := ℂ) (daleckiiKreinDerivInvCLM Φ A₁ C) C) +
      b * RCLike.re (traceMulLeftCLM (𝕜 := ℂ) (daleckiiKreinDerivInvCLM Φ A₂ C) C) := by
    rw [show B = a • B₁ + b • B₂ from rfl, saInner_add_right, saInner_smul_right,
      saInner_smul_right]
    simp only [B₁, B₂, traceMulLeftCLM_apply, saInner]
    rw [trace_mul_comm (C : Matrix (Fin d) (Fin d) ℂ),
      trace_mul_comm (C : Matrix (Fin d) (Fin d) ℂ)]
  simp only [smul_eq_mul] at hcv ⊢
  linarith

private lemma tfae_i_imp_v {Φ : ℝ → ℝ}
    (hcont : ContinuousOn Φ (Set.Ici 0)) (hconv : ConvexOn ℝ (Set.Ici 0) Φ)
    (hdiff : ContDiffOn ℝ 2 Φ (Set.Ioi 0))
    (hnaff : ¬ ∃ a b : ℝ, ∀ x ∈ Set.Ici (0 : ℝ), Φ x = a * x + b)
    (hi : ∀ (d : ℕ) [NeZero d] (B : selfAdjoint (Matrix (Fin d) (Fin d) ℂ)),
      ConcaveOn ℝ
        {A : selfAdjoint (Matrix (Fin d) (Fin d) ℂ) | (A : Matrix (Fin d) (Fin d) ℂ).PosDef}
        (fun A ↦ RCLike.re (traceMulLeftCLM (𝕜 := ℂ) (daleckiiKreinDerivInvCLM Φ A B) B))) :
    ∀ (d : ℕ) [NeZero d],
      ConvexOn ℝ
        ({A : selfAdjoint (Matrix (Fin d) (Fin d) ℂ) | (A : Matrix (Fin d) (Fin d) ℂ).PosDef} ×ˢ
          (Set.univ : Set (selfAdjoint (Matrix (Fin d) (Fin d) ℂ))))
        (fun p ↦ RCLike.re (traceSpectralHessianCLM Φ p.1 p.2 p.2)) := by
  have hΦ_pos := deriv2_pos_of_inv_concave hcont hconv hdiff hnaff hi
  intro d _
  refine ⟨Convex.prod (fun A₁ hA₁ A₂ hA₂ a b ha hb hab ↦
    TauCeti.convex_setOfPred_posDef hA₁ hA₂ ha hb hab) convex_univ, ?_⟩
  rintro ⟨A₁, B₁⟩ ⟨hA₁, -⟩ ⟨A₂, B₂⟩ ⟨hA₂, -⟩ a b ha hb hab
  dsimp only
  set A := a • A₁ + b • A₂
  set B := a • B₁ + b • B₂
  have hA : (A : Matrix (Fin d) (Fin d) ℂ).PosDef :=
    TauCeti.convex_setOfPred_posDef hA₁ hA₂ ha hb hab
  set C := dkOp Φ A B
  have hq1 := mul_le_mul_of_nonneg_left (saInner_sub_dkOp_sub hΦ_pos hdiff hA₁ B₁ C) ha
  have hq2 := mul_le_mul_of_nonneg_left (saInner_sub_dkOp_sub hΦ_pos hdiff hA₂ B₂ C) hb
  have hconc := (hi d C).2 hA₁ hA₂ ha hb hab
  dsimp only at hconc
  have hSC_val : RCLike.re (traceMulLeftCLM (𝕜 := ℂ) (daleckiiKreinDerivInvCLM Φ A C) C) =
      saInner B (dkOp Φ A B) := by
    have hinv : daleckiiKreinDerivInvCLM Φ A C = B :=
      daleckiiKreinDerivInvCLM_daleckiiKreinCLM_of_pos hΦ_pos hdiff hA B
    rw [hinv, traceMulLeftCLM_apply, ← saInner, saInner_symm]
  have hCB_val : a * saInner C B₁ + b * saInner C B₂ = saInner B (dkOp Φ A B) := by
    have h1 : a * saInner C B₁ + b * saInner C B₂ = saInner C B := by
      simp only [B, saInner_add_right, saInner_smul_right]
    rw [h1, saInner_symm]
  rw [show a • (A₁, B₁) + b • (A₂, B₂) = (A, B) from rfl,
    ← saInner_dkOp_eq_hessian, ← saInner_dkOp_eq_hessian, ← saInner_dkOp_eq_hessian]
  simp only [smul_eq_mul] at hconc ⊢
  linarith

end SpectralDetail

open SpectralDetail

/-- **Five-way spectral and Fréchet characterization of `MatrixPhiClass`**: for any
$\Phi : \mathbb{R} \to \mathbb{R}$ continuous and convex on $[0, \infty)$, twice continuously
differentiable on $(0, \infty)$, and non-affine on $[0, \infty)$, the following are equivalent:
(i) $A \mapsto (\mathsf{D}\Phi'(A))^{-1}$ is operator concave on $\{A > 0\}$;
(ii) $(A, B) \mapsto \mathrm{matrixPhiDefect}\,\Phi\,t\,A\,B$ is jointly convex on PSD pairs;
(iii) $(A, B) \mapsto \mathrm{Re}\,\mathrm{tr}(\Phi(A + B) - \Phi(A) - \mathsf{D}\Phi(A)(B))$
      is jointly convex on $\{(A, B) : A > 0,\ A + B > 0\}$;
(iv) $(A, B) \mapsto \mathrm{Re}\,\mathrm{tr}((\mathsf{D}\Phi(A + B) - \mathsf{D}\Phi(A))(B))$
      is jointly convex on $\{(A, B) : A > 0,\ A + B > 0\}$;
(v) $(A, B) \mapsto \mathrm{Re}\,\mathrm{tr}(\mathsf{D}^2\Phi(A)(B, B))$ is jointly convex on
    $\{A > 0\} \times M_d^{\mathrm{sa}}$. -/
theorem matrixPhiClass_tfae {Φ : ℝ → ℝ}
    (hcont : ContinuousOn Φ (Set.Ici 0)) (hconv : ConvexOn ℝ (Set.Ici 0) Φ)
    (hdiff : ContDiffOn ℝ 2 Φ (Set.Ioi 0))
    (hnaff : ¬ ∃ a b : ℝ, ∀ x ∈ Set.Ici (0 : ℝ), Φ x = a * x + b) :
    List.TFAE
      [∀ (d : ℕ) [NeZero d] (B : selfAdjoint (Matrix (Fin d) (Fin d) ℂ)),
        ConcaveOn ℝ
          {A : selfAdjoint (Matrix (Fin d) (Fin d) ℂ) | (A : Matrix (Fin d) (Fin d) ℂ).PosDef}
          (fun A ↦ RCLike.re (traceMulLeftCLM (𝕜 := ℂ) (daleckiiKreinDerivInvCLM Φ A B) B)),
       ∀ (d : ℕ) [NeZero d] {t : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 →
        ConvexOn ℝ ({A : Matrix (Fin d) (Fin d) ℂ | A.PosSemidef} ×ˢ
          {B : Matrix (Fin d) (Fin d) ℂ | B.PosSemidef})
          (fun p ↦ matrixPhiDefect Φ t p.1 p.2),
       ∀ (d : ℕ) [NeZero d],
        ConvexOn ℝ
          {p : selfAdjoint (Matrix (Fin d) (Fin d) ℂ) × selfAdjoint (Matrix (Fin d) (Fin d) ℂ) |
            (p.1 : Matrix (Fin d) (Fin d) ℂ).PosDef ∧
            ((p.1 + p.2 : selfAdjoint (Matrix (Fin d) (Fin d) ℂ)) :
              Matrix (Fin d) (Fin d) ℂ).PosDef}
          (fun p ↦ RCLike.re (cfc Φ ((p.1 + p.2 : selfAdjoint _) : Matrix _ _ ℂ) -
            cfc Φ (p.1 : Matrix _ _ ℂ) - (daleckiiKreinCLM Φ p.1 p.2 : Matrix _ _ ℂ)).trace),
       ∀ (d : ℕ) [NeZero d],
        ConvexOn ℝ
          {p : selfAdjoint (Matrix (Fin d) (Fin d) ℂ) × selfAdjoint (Matrix (Fin d) (Fin d) ℂ) |
            (p.1 : Matrix (Fin d) (Fin d) ℂ).PosDef ∧
            ((p.1 + p.2 : selfAdjoint (Matrix (Fin d) (Fin d) ℂ)) :
              Matrix (Fin d) (Fin d) ℂ).PosDef}
          (fun p ↦ RCLike.re (daleckiiKreinCLM Φ (p.1 + p.2) p.2 -
            daleckiiKreinCLM Φ p.1 p.2).trace),
       ∀ (d : ℕ) [NeZero d],
        ConvexOn ℝ
          ({A : selfAdjoint (Matrix (Fin d) (Fin d) ℂ) | (A : Matrix (Fin d) (Fin d) ℂ).PosDef} ×ˢ
            (Set.univ : Set (selfAdjoint (Matrix (Fin d) (Fin d) ℂ))))
          (fun p ↦ RCLike.re (traceSpectralHessianCLM Φ p.1 p.2 p.2))] := by
  tfae_have 2 → 3 := tfae_ii_imp_iii hdiff
  tfae_have 3 → 4 := tfae_iii_imp_iv
  tfae_have 4 → 5 := tfae_iv_imp_v hdiff
  tfae_have 5 → 2 := tfae_v_imp_ii hcont hdiff
  tfae_have 5 → 1 := tfae_v_imp_i hcont hconv hdiff hnaff
  tfae_have 1 → 5 := tfae_i_imp_v hcont hconv hdiff hnaff
  tfae_finish

private def toComplexScalar (𝕜 : Type*) [RCLike 𝕜] : 𝕜 →+* ℂ where
  toFun z := (RCLike.re z : ℂ) + (RCLike.im z : ℂ) * Complex.I
  map_one' := by simp
  map_mul' x y := by
    apply Complex.ext <;> simp [RCLike.mul_re, RCLike.mul_im]
  map_zero' := by simp
  map_add' x y := by
    apply Complex.ext <;> simp

private lemma re_toComplexScalar {𝕜 : Type*} [RCLike 𝕜] (z : 𝕜) :
    (toComplexScalar 𝕜 z).re = RCLike.re z := by
  simp [toComplexScalar]

private lemma toComplexScalar_star (𝕜 : Type*) [RCLike 𝕜] (z : 𝕜) :
    toComplexScalar 𝕜 (star z) = star (toComplexScalar 𝕜 z) := by
  apply Complex.ext <;> simp [toComplexScalar, RCLike.star_def]

private lemma toComplexScalar_ofReal {𝕜 : Type*} [RCLike 𝕜] (r : ℝ) :
    toComplexScalar 𝕜 (RCLike.ofReal r) = (r : ℂ) := by
  simp [toComplexScalar]

private def embedC (𝕜 ι : Type*) [RCLike 𝕜] [Fintype ι] [DecidableEq ι] :
    Matrix ι ι 𝕜 →+* Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℂ where
  toFun A i j := toComplexScalar 𝕜 (A ((Fintype.equivFin ι).symm i) ((Fintype.equivFin ι).symm j))
  map_one' := by
    ext i j
    simp only [Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  map_mul' A B := by
    ext i j
    simp only [Matrix.mul_apply, map_sum, map_mul]
    exact (Fintype.sum_equiv (Fintype.equivFin ι).symm _ _ fun _ ↦ rfl).symm
  map_zero' := by ext i j; simp
  map_add' A B := by
    ext i j
    rw [Matrix.add_apply, map_add]
    rfl

private lemma embedC_conjTranspose (𝕜 ι : Type*) [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι 𝕜) :
    embedC 𝕜 ι Aᴴ = (embedC 𝕜 ι A)ᴴ := by
  ext i j
  simp only [embedC, RingHom.coe_mk, MonoidHom.coe_mk, conjTranspose_apply]
  exact toComplexScalar_star 𝕜 (A ((Fintype.equivFin ι).symm j) ((Fintype.equivFin ι).symm i))

private lemma embedC_posSemidef {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι 𝕜} (hA : A.PosSemidef) : (embedC 𝕜 ι A).PosSemidef := by
  let U : Matrix ι ι 𝕜 := hA.1.eigenvectorUnitary
  let D : Matrix ι ι 𝕜 := diagonal (RCLike.ofReal (K := 𝕜) ∘ fun i ↦ Real.sqrt (hA.1.eigenvalues i))
  have hD_herm : D.IsHermitian := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [D]
    · simp [D, hij, Ne.symm hij]
  have hDD : D * D = diagonal (RCLike.ofReal (K := 𝕜) ∘ hA.1.eigenvalues) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [D, diagonal_mul_diagonal, Function.comp_apply, diagonal_apply_eq,
        ← RCLike.ofReal_mul, Real.mul_self_sqrt (hA.eigenvalues_nonneg i)]
    · simp [D, hij]
  have hspec : A = (U * D) * (U * D)ᴴ := by
    calc A = U * diagonal (RCLike.ofReal ∘ hA.1.eigenvalues) * Uᴴ := hA.1.spectral_theorem
      _ = U * (D * D) * Uᴴ := by rw [hDD]
      _ = (U * D) * (Dᴴ * Uᴴ) := by rw [hD_herm.eq]; simp only [Matrix.mul_assoc]
      _ = (U * D) * (U * D)ᴴ := by rw [conjTranspose_mul]
  rw [hspec, map_mul, embedC_conjTranspose]
  exact posSemidef_self_mul_conjTranspose (embedC 𝕜 ι (U * D))

private lemma embedC_posDef {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι 𝕜} (hA : A.PosDef) : (embedC 𝕜 ι A).PosDef := by
  set lam₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty hA.isHermitian.eigenvalues
  have hlam₀ : 0 < lam₀ :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun i _ ↦ hA.eigenvalues_pos i
  let U : Matrix ι ι 𝕜 := hA.isHermitian.eigenvectorUnitary
  let D : Matrix ι ι 𝕜 :=
    diagonal (fun i ↦ RCLike.ofReal (Real.sqrt (hA.isHermitian.eigenvalues i - lam₀)))
  have hD_herm : D.IsHermitian := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [D]
    · simp [D, hij, Ne.symm hij]
  have hDD : D * D = diagonal (fun i ↦ RCLike.ofReal (hA.isHermitian.eigenvalues i - lam₀)) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      have hnn : 0 ≤ hA.isHermitian.eigenvalues i - lam₀ :=
        sub_nonneg.2 (Finset.inf'_le _ (Finset.mem_univ i))
      simp only [D, diagonal_mul_diagonal, diagonal_apply_eq, ← RCLike.ofReal_mul,
        Real.mul_self_sqrt hnn]
    · simp [D, hij]
  have hUU' : U * Uᴴ = 1 := by
    simpa [U, Unitary.coe_star, star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hA.isHermitian.eigenvectorUnitary
  have hsub_eq : A - lam₀ • (1 : Matrix ι ι 𝕜) = (U * D) * (U * D)ᴴ := by
    have hdiag :
        diagonal (RCLike.ofReal (K := 𝕜) ∘ hA.isHermitian.eigenvalues) -
          lam₀ • (1 : Matrix ι ι 𝕜) = D * D := by
      rw [hDD]
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [RCLike.real_smul_eq_coe_mul]
      · simp [hij]
    have hspec : A = U * diagonal (RCLike.ofReal ∘ hA.isHermitian.eigenvalues) * Uᴴ := by
      simpa only [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def] using
        hA.isHermitian.spectral_theorem
    calc A - lam₀ • (1 : Matrix ι ι 𝕜)
        = U * diagonal (RCLike.ofReal ∘ hA.isHermitian.eigenvalues) * Uᴴ -
            U * (lam₀ • (1 : Matrix ι ι 𝕜)) * Uᴴ := by
          rw [← hspec, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU']
      _ = U * (diagonal (RCLike.ofReal ∘ hA.isHermitian.eigenvalues) -
            lam₀ • (1 : Matrix ι ι 𝕜)) * Uᴴ := by
          simp only [Matrix.mul_sub, Matrix.sub_mul]
      _ = U * (D * D) * Uᴴ := by rw [hdiag]
      _ = (U * D) * (Dᴴ * Uᴴ) := by rw [hD_herm.eq]; simp only [Matrix.mul_assoc]
      _ = (U * D) * (U * D)ᴴ := by rw [conjTranspose_mul]
  have hsub_psd : (A - lam₀ • (1 : Matrix ι ι 𝕜)).PosSemidef := by
    rw [hsub_eq]
    exact posSemidef_self_mul_conjTranspose (U * D)
  have hsplit : embedC 𝕜 ι A =
      embedC 𝕜 ι (A - lam₀ • (1 : Matrix ι ι 𝕜)) +
        lam₀ • (1 : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℂ) := by
    have hsm : embedC 𝕜 ι (lam₀ • (1 : Matrix ι ι 𝕜)) =
        lam₀ • (1 : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℂ) := by
      ext i j
      change toComplexScalar 𝕜 ((lam₀ • (1 : Matrix ι ι 𝕜))
        ((Fintype.equivFin ι).symm i) ((Fintype.equivFin ι).symm j)) =
        (lam₀ • (1 : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℂ)) i j
      by_cases hij : i = j
      · subst hij
        simp [RCLike.real_smul_eq_coe_mul, toComplexScalar_ofReal]
      · simp [hij]
    rw [map_sub, hsm, sub_add_cancel]
  rw [hsplit]
  simpa only [add_comm] using (PosDef.one.smul hlam₀).add_posSemidef (embedC_posSemidef hsub_psd)

private lemma embedC_aeval (𝕜 ι : Type*) [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι 𝕜) (q : Polynomial ℝ) :
    embedC 𝕜 ι (Polynomial.aeval A (q.map (algebraMap ℝ 𝕜))) =
      Polynomial.aeval (embedC 𝕜 ι A) (q.map (algebraMap ℝ ℂ)) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.map_add, map_add, hp, hq]
  | monomial n a =>
    simp only [Polynomial.map_monomial, Polynomial.aeval_monomial]
    have ha_eq : embedC 𝕜 ι (algebraMap 𝕜 (Matrix ι ι 𝕜) (algebraMap ℝ 𝕜 a)) =
        algebraMap ℂ (Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℂ)
          (algebraMap ℝ ℂ a) := by
      ext i j
      rw [Algebra.algebraMap_eq_smul_one (R := 𝕜) (A := Matrix ι ι 𝕜),
        Algebra.algebraMap_eq_smul_one (R := ℂ)
          (A := Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℂ)]
      change toComplexScalar 𝕜 (((algebraMap ℝ 𝕜 a) • (1 : Matrix ι ι 𝕜))
        ((Fintype.equivFin ι).symm i) ((Fintype.equivFin ι).symm j)) =
        ((algebraMap ℝ ℂ a) • (1 : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℂ)) i j
      by_cases hij : i = j
      · subst hij
        simp [RCLike.algebraMap_eq_ofReal, toComplexScalar_ofReal]
      · have hne : (Fintype.equivFin ι).symm i ≠ (Fintype.equivFin ι).symm j :=
          fun h ↦ hij ((Fintype.equivFin ι).symm.injective h)
        simp [hij, hne]
    rw [map_mul, ha_eq, map_pow]

private lemma embedC_cfc {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    embedC 𝕜 ι (cfc f A) = cfc f (embedC 𝕜 ι A) := by
  classical
  let A' := embedC 𝕜 ι A
  have hA' : A'.IsHermitian := by
    rw [IsHermitian, ← embedC_conjTranspose, hA.eq]
  let s : Finset ℝ := A.finite_real_spectrum.toFinset ∪ A'.finite_real_spectrum.toFinset
  let q : Polynomial ℝ := Lagrange.interpolate s id f
  have hq : ∀ t ∈ s, q.eval t = f t := fun t ht ↦
    Lagrange.eval_interpolate_at_node f (Set.injOn_id _) ht
  have h1 : cfc f A = Polynomial.aeval A (q.map (algebraMap ℝ 𝕜)) := by
    rw [Polynomial.aeval_map_algebraMap, ← cfc_polynomial q A hA.isSelfAdjoint]
    exact cfc_congr fun t ht ↦ (hq t (Finset.mem_union_left _
      (A.finite_real_spectrum.mem_toFinset.2 ht))).symm
  have h2 : cfc f A' = Polynomial.aeval A' (q.map (algebraMap ℝ ℂ)) := by
    rw [Polynomial.aeval_map_algebraMap, ← cfc_polynomial q A' hA'.isSelfAdjoint]
    exact cfc_congr fun t ht ↦ (hq t (Finset.mem_union_right _
      (A'.finite_real_spectrum.mem_toFinset.2 ht))).symm
  rw [h1, h2, embedC_aeval]

private def embedCSA (𝕜 ι : Type*) [RCLike 𝕜] [Fintype ι] [DecidableEq ι] :
    selfAdjoint (Matrix ι ι 𝕜) →ₗ[ℝ]
      selfAdjoint (Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℂ) where
  toFun A := ⟨embedC 𝕜 ι A, isHermitian_iff_isSelfAdjoint.mp (by
    rw [IsHermitian, ← embedC_conjTranspose, (isHermitian_iff_isSelfAdjoint.mpr A.2).eq])⟩
  map_add' A B := by ext i j; simp
  map_smul' r A := by
    ext i j
    let M : Matrix ι ι 𝕜 := A
    change toComplexScalar 𝕜
        ((r • M) ((Fintype.equivFin ι).symm i) ((Fintype.equivFin ι).symm j)) =
      (r • embedC 𝕜 ι M) i j
    simp only [Matrix.smul_apply, RCLike.real_smul_eq_coe_mul]
    have hcoe : (embedC 𝕜 ι M) i j =
        toComplexScalar 𝕜 (M ((Fintype.equivFin ι).symm i) ((Fintype.equivFin ι).symm j)) := rfl
    rw [hcoe]
    simp [toComplexScalar]
    ring

private lemma re_traceSpectralHessianCLM_embedCSA {Φ : ℝ → ℝ}
    (hdiff : ContDiffOn ℝ 2 Φ (Set.Ioi 0)) {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {A : selfAdjoint (Matrix ι ι 𝕜)} (hA : (A : Matrix ι ι 𝕜).PosDef)
    (B : selfAdjoint (Matrix ι ι 𝕜)) :
    RCLike.re (traceSpectralHessianCLM Φ (embedCSA 𝕜 ι A) (embedCSA 𝕜 ι B) (embedCSA 𝕜 ι B)) =
      RCLike.re (traceSpectralHessianCLM Φ A B B) := by
  set A' := embedCSA 𝕜 ι A
  set B' := embedCSA 𝕜 ι B
  have hA' : (A' : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℂ).PosDef :=
    embedC_posDef hA
  have hfun_eq : ∀ t : ℝ,
      RCLike.re (cfc Φ ((A' + t • B' : selfAdjoint
        (Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℂ)) :
        Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℂ)).trace =
      RCLike.re (cfc Φ ((A + t • B : selfAdjoint (Matrix ι ι 𝕜)) : Matrix ι ι 𝕜)).trace := by
    intro t
    have hcoe : ((A' + t • B' : selfAdjoint
        (Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℂ)) :
        Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℂ) =
        embedC 𝕜 ι ((A + t • B : selfAdjoint (Matrix ι ι 𝕜)) : Matrix ι ι 𝕜) := by
      have h1 : A' + t • B' = embedCSA 𝕜 ι (A + t • B) := by
        dsimp only [A', B']
        rw [map_add, map_smul]
      rw [h1]
      rfl
    have hHerm : ((A + t • B : selfAdjoint (Matrix ι ι 𝕜)) : Matrix ι ι 𝕜).IsHermitian :=
      isHermitian_iff_isSelfAdjoint.mpr (A + t • B).2
    rw [hcoe, ← embedC_cfc hHerm Φ]
    simp only [trace, diag_apply, map_sum, RCLike.re_to_complex]
    refine Fintype.sum_equiv (Fintype.equivFin ι).symm _ _ fun i ↦ ?_
    exact re_toComplexScalar ((cfc Φ ((A + t • B : selfAdjoint (Matrix ι ι 𝕜)) :
      Matrix ι ι 𝕜)) ((Fintype.equivFin ι).symm i) ((Fintype.equivFin ι).symm i))
  have hev_pos : ∀ᶠ t : ℝ in 𝓝 0,
      ((A + t • B : selfAdjoint (Matrix ι ι 𝕜)) : Matrix ι ι 𝕜).PosDef ∧
      ((A' + t • B' : selfAdjoint (Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℂ)) :
        Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℂ).PosDef :=
    (posDef_add_smul_eventually hA B).and (posDef_add_smul_eventually hA' B')
  have hd1_eq :
      (fun t : ℝ ↦ RCLike.re (daleckiiKreinCLM Φ (A' + t • B') B').trace) =ᶠ[𝓝 0]
      fun t : ℝ ↦ RCLike.re (daleckiiKreinCLM Φ (A + t • B) B).trace := by
    filter_upwards [hev_pos] with t ⟨ht, ht'⟩
    have hshift : ∀ (X Y : selfAdjoint (Matrix ι ι 𝕜)) (s : ℝ),
        X + (t + s) • Y = (X + t • Y) + s • Y := fun X Y s ↦ by module
    have hshift' : ∀ (X Y : selfAdjoint (Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℂ))
        (s : ℝ), X + (t + s) • Y = (X + t • Y) + s • Y := fun X Y s ↦ by module
    have hd := (hasDerivAt_re_traceSpectralFun hdiff ht B).comp_of_eq
      t ((hasDerivAt_id t).sub_const t) (by simp)
    have hd' := (hasDerivAt_re_traceSpectralFun hdiff ht' B').comp_of_eq
      t ((hasDerivAt_id t).sub_const t) (by simp)
    have hcon :
        (fun s : ℝ ↦ RCLike.re (cfc Φ (((A' + t • B') + (s - t) • B' :
          selfAdjoint (Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℂ)) :
          Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℂ)).trace) =
        fun s : ℝ ↦ RCLike.re (cfc Φ (((A + t • B) + (s - t) • B :
          selfAdjoint (Matrix ι ι 𝕜)) : Matrix ι ι 𝕜)).trace := by
      ext s
      rw [← hshift' A' B' (s - t), ← hshift A B (s - t)]
      have h1 : A' + (t + (s - t)) • B' = A' + s • B' := by module
      have h2 : A + (t + (s - t)) • B = A + s • B := by module
      rw [h1, h2]
      exact hfun_eq s
    have hd'_eq : HasDerivAt
        (fun s : ℝ ↦ RCLike.re (cfc Φ (((A + t • B) + (s - t) • B :
          selfAdjoint (Matrix ι ι 𝕜)) : Matrix ι ι 𝕜)).trace)
        (RCLike.re (daleckiiKreinCLM Φ (A' + t • B') B').trace) t := by
      convert hd' using 1
      · rw [← hcon]
        ext s
        simp [Function.comp_apply]
      · simp
    have hd_eq : HasDerivAt
        (fun s : ℝ ↦ RCLike.re (cfc Φ (((A + t • B) + (s - t) • B :
          selfAdjoint (Matrix ι ι 𝕜)) : Matrix ι ι 𝕜)).trace)
        (RCLike.re (daleckiiKreinCLM Φ (A + t • B) B).trace) t := by
      convert hd using 1
      · ext s
        simp [Function.comp_apply]
      · simp
    exact hd'_eq.unique hd_eq
  have hd2 := hasDerivAt_re_trace_daleckiiKreinCLM hdiff hA B
  have hd2' := (hasDerivAt_re_trace_daleckiiKreinCLM hdiff hA' B').congr_of_eventuallyEq hd1_eq.symm
  exact hd2'.unique hd2

/-- **Arbitrary-dimension and `RCLike`-field joint convexity of the trace spectral Hessian**:
for every $\Phi \in \mathscr{F}_M$, any `RCLike` scalar field `𝕜` (`ℝ` or `ℂ`), and any finite
index type `ι`, the trace spectral Hessian
$(A, B) \mapsto \mathrm{Re}\,\mathrm{tr}(\mathsf{D}^2\Phi(A)(B, B))$ is jointly convex on
$\{A > 0\} \times M_\iota^{\mathrm{sa}}(\mathbb{k})$. -/
theorem MatrixPhiClass.convexOn_traceSpectralHessian {Φ : ℝ → ℝ} (hΦ : MatrixPhiClass Φ)
    {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι] :
    ConvexOn ℝ
      ({A : selfAdjoint (Matrix ι ι 𝕜) | (A : Matrix ι ι 𝕜).PosDef} ×ˢ
        (Set.univ : Set (selfAdjoint (Matrix ι ι 𝕜))))
      (fun p ↦ RCLike.re (traceSpectralHessianCLM Φ p.1 p.2 p.2)) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hzero : (fun p : selfAdjoint (Matrix ι ι 𝕜) × selfAdjoint (Matrix ι ι 𝕜) ↦
        RCLike.re (traceSpectralHessianCLM Φ p.1 p.2 p.2)) = fun _ ↦ 0 := by
      ext p
      simp [traceSpectralHessianCLM_apply, trace]
    rw [hzero]
    refine convexOn_const 0 (Convex.prod ?_ convex_univ)
    intro A₁ hA₁ A₂ hA₂ a b ha hb hab
    exact TauCeti.convex_setOfPred_posDef hA₁ hA₂ ha hb hab
  let d : ℕ := Fintype.card ι
  have : NeZero d := ⟨Fintype.card_ne_zero⟩
  have hv_fin : ∀ (d : ℕ) [NeZero d],
      ConvexOn ℝ
        ({A : selfAdjoint (Matrix (Fin d) (Fin d) ℂ) | (A : Matrix (Fin d) (Fin d) ℂ).PosDef} ×ˢ
          (Set.univ : Set (selfAdjoint (Matrix (Fin d) (Fin d) ℂ))))
        (fun p ↦ RCLike.re (traceSpectralHessianCLM Φ p.1 p.2 p.2)) :=
    ((matrixPhiClass_tfae hΦ.continuousOn hΦ.convexOn hΦ.contDiffOn
      hΦ.not_affine).out 2 5).mp
      (fun (d : ℕ) [NeZero d] {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) ↦
        hΦ.convexOn_matrixPhiDefect_fin (d := d) ht)
  have hfin := hv_fin d
  let L : (selfAdjoint (Matrix ι ι 𝕜) × selfAdjoint (Matrix ι ι 𝕜)) →ₗ[ℝ]
      (selfAdjoint (Matrix (Fin d) (Fin d) ℂ) × selfAdjoint (Matrix (Fin d) (Fin d) ℂ)) :=
    LinearMap.prodMap (embedCSA 𝕜 ι) (embedCSA 𝕜 ι)
  have hcomp := hfin.comp_linearMap L
  have hsub :
      ({A : selfAdjoint (Matrix ι ι 𝕜) | (A : Matrix ι ι 𝕜).PosDef} ×ˢ
        (Set.univ : Set (selfAdjoint (Matrix ι ι 𝕜)))) ⊆
      L ⁻¹' ({A : selfAdjoint (Matrix (Fin d) (Fin d) ℂ) | (A : Matrix (Fin d) (Fin d) ℂ).PosDef} ×ˢ
        (Set.univ : Set (selfAdjoint (Matrix (Fin d) (Fin d) ℂ)))) := by
    rintro ⟨A, B⟩ ⟨hA, -⟩
    exact ⟨embedC_posDef hA, Set.mem_univ _⟩
  have hconv_dom : Convex ℝ
      ({A : selfAdjoint (Matrix ι ι 𝕜) | (A : Matrix ι ι 𝕜).PosDef} ×ˢ
        (Set.univ : Set (selfAdjoint (Matrix ι ι 𝕜)))) := by
    refine Convex.prod ?_ convex_univ
    intro A₁ hA₁ A₂ hA₂ a b ha hb hab
    exact TauCeti.convex_setOfPred_posDef hA₁ hA₂ ha hb hab
  have hmono : ConvexOn ℝ
      ({A : selfAdjoint (Matrix ι ι 𝕜) | (A : Matrix ι ι 𝕜).PosDef} ×ˢ
        (Set.univ : Set (selfAdjoint (Matrix ι ι 𝕜))))
      (fun p ↦ RCLike.re (traceSpectralHessianCLM Φ (L p).1 (L p).2 (L p).2)) :=
    ⟨hconv_dom, fun x hx y hy a b ha hb hab ↦ hcomp.2 (hsub hx) (hsub hy) ha hb hab⟩
  refine hmono.congr ?_
  rintro ⟨A, B⟩ ⟨hA, -⟩
  exact re_traceSpectralHessianCLM_embedCSA hΦ.contDiffOn hA B

end PaperLib.InformationTheory
