/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.KTheory.BorelRegulator.CartanHodgeComplex
public import PaperLib.Algebra.KTheory.BorelRegulator.MatsushimaCasimirGap

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Complete $H^1$ Cochain Space and Unconditional Relative Hodge Inversion

Develops under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), building on
`CartanHodgeComplex` and `MatsushimaCasimirGap`:

1. **Complete $H^1$ Hilbert Space (`CartanH1`)**:
   endows `C^1` relative $(\mathfrak{g}, K)$-cochains with the graph inner product
   `⟪α, β⟫_{H^1} = ⟪α, β⟫ + (q!)⁻¹ ∑_{a, J} ⟪dρ(X_a) α_J, dρ(X_a) β_J⟫`, proves completeness via
   `hasLieDeriv_closed` (`CartanH1.completeSpace_of_unitary`), and proves $H^1$-density of Gårding
   smooth cochains (`mollOpCochain_tendsto_H1`).
2. **Unconditional Relative Hodge Inversion**:
   solves `d η = ω` in `CartanH1` via Riesz representation on the coercive Hodge energy form
   (`exists_cartanDeriv_eq_of_closed`), yielding unconditional vanishing of relative
   $(\mathfrak{g}, K)$-cohomology in the Matsushima range for `SL(N, ℝ)` (`4 * (q + 1) < N + 2`,
   `exists_cartanDeriv_eq_of_closed_real`) and `SL(N, ℂ)` (`2 * (q + 1) < N`,
   `exists_cartanDeriv_eq_of_closed_complex`).
-/

public noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open PaperLib.Algebra.KTheory.BorelRegulator.CartanHodgeComplex
open PaperLib.Algebra.KTheory.BorelRegulator.MatsushimaCasimirGap
open PaperLib.Algebra.KTheory.GarlandSiegel.CartanSpaceBasis
open PaperLib.Algebra.KTheory.GarlandSiegel.SmoothLieAction
open PaperLib.Algebra.KTheory.GarlandSiegel.SmoothLieMollifier
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Matrix
open scoped PaperLib.Algebra.KTheory.BorelRegulator.CartanHodgeComplex.CartanCochain
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.CartanSpaceBasis.SymLie
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.CartanSpaceBasis.SkewLie
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.SmoothLieMollifier

namespace PaperLib.Algebra.KTheory.BorelRegulator.CartanH1Inversion

section HodgeInversion

variable {𝕜 : Type} [RCLike 𝕜] {N q : ℕ}
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
variable {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}

private lemma tendsto_sum_finset {α ι E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] {l : Filter α} {s : Finset ι} {f : ι → α → E} {g : ι → E}
    (h : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i t hit ih =>
      simp only [Finset.sum_insert hit]
      exact (h i (Finset.mem_insert_self i t)).add
        (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- Complete $H^1$ Hilbert space of `C^1` relative `q`-cochains (`\label{def:br-chi-h1}`). -/
@[ext]
structure CartanH1 (q : ℕ)
    (ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W) where
  /-- Underlying `L^2` cochain. -/
  val : CartanCochain q ρ
  /-- Differentiability witness `IsDiffCochain ρ val`. -/
  isDiff : IsDiffCochain ρ val

namespace CartanH1

/-- Zero differentiable Cartan `q`-cochain (`\label{def:br-chi-h1}`). -/
scoped instance : Zero (CartanH1 q ρ) := ⟨⟨0, fun _ ↦ isDiffVec_zero ρ⟩⟩

/-- Addition of differentiable Cartan `q`-cochains (`\label{def:br-chi-h1}`). -/
scoped instance : Add (CartanH1 q ρ) :=
  ⟨fun α β ↦ ⟨α.val + β.val, fun v ↦ isDiffVec_add (α.isDiff v) (β.isDiff v)⟩⟩

/-- Negation of a differentiable Cartan `q`-cochain (`\label{def:br-chi-h1}`). -/
scoped instance : Neg (CartanH1 q ρ) :=
  ⟨fun α ↦ ⟨-α.val, fun v ↦ by simpa [neg_one_smul] using isDiffVec_smul (-1 : ℝ) (α.isDiff v)⟩⟩

/-- Subtraction of differentiable Cartan `q`-cochains (`\label{def:br-chi-h1}`). -/
scoped instance : Sub (CartanH1 q ρ) :=
  ⟨fun α β ↦ ⟨α.val - β.val, fun v ↦ by
    simpa [sub_eq_add_neg, neg_one_smul] using
      isDiffVec_add (α.isDiff v) (isDiffVec_smul (-1 : ℝ) (β.isDiff v))⟩⟩

/-- Real scalar multiplication on differentiable Cartan `q`-cochains (`\label{def:br-chi-h1}`). -/
scoped instance : SMul ℝ (CartanH1 q ρ) :=
  ⟨fun c α ↦ ⟨c • α.val, fun v ↦ isDiffVec_smul c (α.isDiff v)⟩⟩

@[simp] theorem val_zero : (0 : CartanH1 q ρ).val = 0 := rfl

@[simp] theorem val_add (α β : CartanH1 q ρ) : (α + β).val = α.val + β.val := rfl

@[simp] theorem val_sub (α β : CartanH1 q ρ) : (α - β).val = α.val - β.val := rfl

@[simp] theorem val_neg (α : CartanH1 q ρ) : (-α).val = -α.val := rfl

@[simp] theorem val_smul (c : ℝ) (α : CartanH1 q ρ) : (c • α).val = c • α.val := rfl

/-- Additive commutative group structure on `CartanH1 q ρ` (`\label{def:br-chi-h1}`). -/
scoped instance : AddCommGroup (CartanH1 q ρ) where
  add_assoc a b c := CartanH1.ext (add_assoc a.val b.val c.val)
  zero_add a := CartanH1.ext (zero_add a.val)
  add_zero a := CartanH1.ext (add_zero a.val)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := CartanH1.ext (neg_add_cancel a.val)
  add_comm a b := CartanH1.ext (add_comm a.val b.val)
  sub_eq_add_neg a b := CartanH1.ext (sub_eq_add_neg a.val b.val)

/-- Real vector space structure on `CartanH1 q ρ` (`\label{def:br-chi-h1}`). -/
scoped instance : Module ℝ (CartanH1 q ρ) where
  one_smul a := CartanH1.ext (one_smul ℝ a.val)
  mul_smul r s a := CartanH1.ext (mul_smul r s a.val)
  smul_zero r := CartanH1.ext (smul_zero r)
  smul_add r a b := CartanH1.ext (smul_add r a.val b.val)
  add_smul r s a := CartanH1.ext (add_smul r s a.val)
  zero_smul a := CartanH1.ext (zero_smul ℝ a.val)

/-- $H^1$ inner-product core on `CartanH1 q ρ` (`\label{def:br-chi-h1}`). -/
scoped instance innerCore : InnerProductSpace.Core ℝ (CartanH1 q ρ) where
  inner α β := inner ℝ α.val β.val + ((q.factorial : ℝ)⁻¹) *
    ∑ a : Fin (Module.finrank ℝ (SymLie 𝕜 N)),
      ∑ J : Fin q → Fin (Module.finrank ℝ (SymLie 𝕜 N)),
        inner ℝ (lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr
            (α.val.toAlt (symBasis 𝕜 N ∘ J)))
          (lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr (β.val.toAlt (symBasis 𝕜 N ∘ J)))
  conj_inner_symm α β := by
    simp only [conj_trivial, real_inner_comm β.val α.val]; congr 1; congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ real_inner_comm _ _
  re_inner_nonneg α := add_nonneg real_inner_self_nonneg
    (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ real_inner_self_nonneg))
  definite α hα := by
    have hα' : inner ℝ α.val α.val + ((q.factorial : ℝ)⁻¹) * ∑ a, ∑ J,
        inner ℝ (lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr
            (α.val.toAlt (symBasis 𝕜 N ∘ J)))
          (lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr
            (α.val.toAlt (symBasis 𝕜 N ∘ J))) = 0 := hα
    have hnn : 0 ≤ ((q.factorial : ℝ)⁻¹) * ∑ a, ∑ J,
        inner ℝ (lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr
            (α.val.toAlt (symBasis 𝕜 N ∘ J)))
          (lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr
            (α.val.toAlt (symBasis 𝕜 N ∘ J))) :=
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ real_inner_self_nonneg)
    exact CartanH1.ext (inner_self_eq_zero (𝕜 := ℝ).mp
      (by linarith [real_inner_self_nonneg (x := α.val)]))
  add_left α β γ := by
    change inner ℝ (α.val + β.val) γ.val + _ = _
    rw [inner_add_left]
    have hsum : ∑ a, ∑ J, inner ℝ
          (lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr
            ((α + β).val.toAlt (symBasis 𝕜 N ∘ J)))
          (lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr (γ.val.toAlt (symBasis 𝕜 N ∘ J))) =
        (∑ a, ∑ J, inner ℝ (lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr
            (α.val.toAlt (symBasis 𝕜 N ∘ J)))
          (lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr
            (γ.val.toAlt (symBasis 𝕜 N ∘ J)))) +
        (∑ a, ∑ J, inner ℝ (lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr
            (β.val.toAlt (symBasis 𝕜 N ∘ J)))
          (lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr
            (γ.val.toAlt (symBasis 𝕜 N ∘ J)))) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun J _ ↦ ?_
      rw [val_add, CartanCochain.toAlt_add, add_apply, lieDeriv_vec_add (α.isDiff _) (β.isDiff _),
        inner_add_left]
    rw [hsum]; ring
  smul_left α β r := by
    change inner ℝ (r • α.val) β.val + _ = _
    rw [conj_trivial, real_inner_smul_left]
    have hsum : ∑ a, ∑ J, inner ℝ
          (lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr
            ((r • α).val.toAlt (symBasis 𝕜 N ∘ J)))
          (lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr (β.val.toAlt (symBasis 𝕜 N ∘ J))) =
        r * ∑ a, ∑ J, inner ℝ (lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr
            (α.val.toAlt (symBasis 𝕜 N ∘ J)))
          (lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr
            (β.val.toAlt (symBasis 𝕜 N ∘ J))) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun J _ ↦ ?_
      rw [val_smul, CartanCochain.toAlt_smul, smul_apply, lieDeriv_vec_smul r (α.isDiff _),
        real_inner_smul_left]
    rw [hsum]; ring

/-- Normed additive commutative group structure on `CartanH1 q ρ` (`\label{def:br-chi-h1}`). -/
scoped instance : NormedAddCommGroup (CartanH1 q ρ) :=
  (innerCore (q := q) (ρ := ρ)).toNormedAddCommGroup

/-- Real inner-product space structure on `CartanH1 q ρ` (`\label{def:br-chi-h1}`). -/
scoped instance : InnerProductSpace ℝ (CartanH1 q ρ) :=
  InnerProductSpace.ofCore (innerCore (q := q) (ρ := ρ)).toCore

theorem norm_sq_eq (α : CartanH1 q ρ) :
    ‖α‖ ^ 2 = ‖α.val‖ ^ 2 + ((q.factorial : ℝ)⁻¹) *
      ∑ a : Fin (Module.finrank ℝ (SymLie 𝕜 N)),
        ∑ J : Fin q → Fin (Module.finrank ℝ (SymLie 𝕜 N)),
          ‖lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr
            (α.val.toAlt (symBasis 𝕜 N ∘ J))‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]; change inner ℝ α.val α.val + _ = _
  rw [real_inner_self_eq_norm_sq]; congr 1; congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ real_inner_self_eq_norm_sq _

/-- Completeness of `CartanH1 q ρ` from closedness of `lieDeriv` (`\label{prop:br-chi-h1}`). -/
theorem completeSpace_of_unitary [CompleteSpace W] (hunit : ρ.IsUnitary)
    (hsc : ρ.IsJointlyContinuous) :
    CompleteSpace (CartanH1 q ρ) := by
  set b := symBasis 𝕜 N
  set aK := skewBasis 𝕜 N
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hfac : (0 : ℝ) < Real.sqrt (q.factorial : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos q))
  have hval_cau : CauchySeq fun n ↦ (u n).val := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε; obtain ⟨M, hM⟩ := hu ε hε
    refine ⟨M, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm]
    have hle : ‖(u m).val - (u n).val‖ ≤ ‖u m - u n‖ := by
      have hsq := norm_sq_eq (u m - u n)
      have hnn : 0 ≤ ((q.factorial : ℝ)⁻¹) * ∑ a, ∑ J,
          ‖lieDeriv ρ (b a).val (b a).tr (((u m - u n).val).toAlt (b ∘ J))‖ ^ 2 :=
        mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
          (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hsq' : ‖(u m).val - (u n).val‖ ^ 2 ≤ ‖u m - u n‖ ^ 2 := by
        change ‖(u m - u n).val‖ ^ 2 ≤ ‖u m - u n‖ ^ 2; linarith
      nlinarith [norm_nonneg ((u m).val - (u n).val), norm_nonneg (u m - u n)]
    exact hle.trans_lt (by simpa [dist_eq_norm] using hM m hm n hn)
  obtain ⟨α, hα_lim⟩ := cauchySeq_tendsto_of_complete hval_cau
  have hd_cau : ∀ a J, CauchySeq fun n ↦
      lieDeriv ρ (b a).val (b a).tr ((u n).val.toAlt (b ∘ J)) := fun a J ↦ by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε; obtain ⟨M, hM⟩ := hu (ε / Real.sqrt (q.factorial : ℝ)) (div_pos hε hfac)
    refine ⟨M, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm]
    have hsub : lieDeriv ρ (b a).val (b a).tr ((u m).val.toAlt (b ∘ J)) -
        lieDeriv ρ (b a).val (b a).tr ((u n).val.toAlt (b ∘ J)) =
        lieDeriv ρ (b a).val (b a).tr (((u m - u n).val).toAlt (b ∘ J)) := by
      have h1 : lieDeriv ρ (b a).val (b a).tr
          ((u m).val.toAlt (b ∘ J) + (-1 : ℝ) • (u n).val.toAlt (b ∘ J)) =
          lieDeriv ρ (b a).val (b a).tr ((u m).val.toAlt (b ∘ J)) +
          lieDeriv ρ (b a).val (b a).tr ((-1 : ℝ) • (u n).val.toAlt (b ∘ J)) :=
        lieDeriv_vec_add ((u m).isDiff (b ∘ J))
          (isDiffVec_smul (-1 : ℝ) ((u n).isDiff (b ∘ J)))
      rw [lieDeriv_vec_smul (-1 : ℝ) ((u n).isDiff (b ∘ J)), neg_one_smul, neg_one_smul] at h1
      simpa [sub_eq_add_neg] using h1.symm
    rw [hsub]
    have hle : ‖lieDeriv ρ (b a).val (b a).tr (((u m - u n).val).toAlt (b ∘ J))‖ ^ 2 ≤
        (Real.sqrt (q.factorial : ℝ) * ‖u m - u n‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), norm_sq_eq]
      have h1a : ‖lieDeriv ρ (b a).val (b a).tr (((u m - u n).val).toAlt (b ∘ J))‖ ^ 2 ≤
          ∑ J', ‖lieDeriv ρ (b a).val (b a).tr (((u m - u n).val).toAlt (b ∘ J'))‖ ^ 2 :=
        Finset.single_le_sum (f := fun J' ↦
          ‖lieDeriv ρ (b a).val (b a).tr (((u m - u n).val).toAlt (b ∘ J'))‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ J)
      have h1b : ∑ J', ‖lieDeriv ρ (b a).val (b a).tr (((u m - u n).val).toAlt (b ∘ J'))‖ ^ 2 ≤
          ∑ a', ∑ J', ‖lieDeriv ρ (b a').val (b a').tr (((u m - u n).val).toAlt (b ∘ J'))‖ ^ 2 :=
        Finset.single_le_sum (f := fun a' ↦
          ∑ J', ‖lieDeriv ρ (b a').val (b a').tr (((u m - u n).val).toAlt (b ∘ J'))‖ ^ 2)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ a)
      have h1 := h1a.trans h1b
      have h2 : (q.factorial : ℝ) * (((q.factorial : ℝ)⁻¹) *
          ∑ a', ∑ J', ‖lieDeriv ρ (b a').val (b a').tr (((u m - u n).val).toAlt (b ∘ J'))‖ ^ 2) =
          ∑ a', ∑ J', ‖lieDeriv ρ (b a').val (b a').tr (((u m - u n).val).toAlt (b ∘ J'))‖ ^ 2 := by
        field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)]
      nlinarith [sq_nonneg ‖(u m - u n).val‖, Nat.cast_nonneg (α := ℝ) q.factorial]
    have hle' : ‖lieDeriv ρ (b a).val (b a).tr (((u m - u n).val).toAlt (b ∘ J))‖ ≤
        Real.sqrt (q.factorial : ℝ) * ‖u m - u n‖ := by
      nlinarith [norm_nonneg (lieDeriv ρ (b a).val (b a).tr (((u m - u n).val).toAlt (b ∘ J))),
        mul_nonneg hfac.le (norm_nonneg (u m - u n))]
    have hd : ‖u m - u n‖ < ε / Real.sqrt (q.factorial : ℝ) := by
      simpa [dist_eq_norm] using hM m hm n hn
    calc _ ≤ Real.sqrt (q.factorial : ℝ) * ‖u m - u n‖ := hle'
      _ < Real.sqrt (q.factorial : ℝ) * (ε / Real.sqrt (q.factorial : ℝ)) :=
          mul_lt_mul_of_pos_left hd hfac
      _ = ε := mul_div_cancel₀ ε hfac.ne'
  choose w hw using fun a J ↦ cauchySeq_tendsto_of_complete (hd_cau a J)
  have hpt_lim : ∀ v : Fin q → SymLie 𝕜 N,
      Tendsto (fun n ↦ (u n).val.toAlt v) atTop (𝓝 (α.toAlt v)) := fun v ↦ by
    have hJ : ∀ J, Tendsto (fun n ↦ (u n).val.toAlt (b ∘ J)) atTop (𝓝 (α.toAlt (b ∘ J))) :=
      fun J ↦ by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        exact squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun n ↦ CartanCochain.basis_norm_le ((u n).val - α) J)
          (by simpa [mul_zero] using
            (tendsto_iff_norm_sub_tendsto_zero.mp hα_lim).const_mul (Real.sqrt (q.factorial : ℝ)))
    simp_rw [alt_expand_basis _ v]
    exact tendsto_sum_finset fun J _ ↦ (hJ J).const_smul _
  have hα_diff : IsDiffCochain ρ α := (isDiffCochain_iff_basis α).mpr fun J ↦ by
    let L : Matrix (Fin N) (Fin N) 𝕜 →ₗ[ℝ] W :=
      { toFun := fun Y ↦
          (∑ a, RCLike.re (Y * (b a).val).trace • w a J) +
          (∑ s, (-RCLike.re (Y * (aK s).val).trace) •
            (∑ j : Fin q, α.toAlt (Function.update (b ∘ J) j (bracketKP (aK s) (b (J j))))))
        map_add' := fun _ _ ↦ by
          simp only [Matrix.add_mul, Matrix.trace_add, map_add, neg_add, add_smul,
            Finset.sum_add_distrib]; abel
        map_smul' := fun _ _ ↦ by
          simp only [smul_mul_assoc, Matrix.trace_smul, RCLike.real_smul_eq_coe_mul,
            RCLike.re_ofReal_mul, RingHom.id_apply, smul_add, Finset.smul_sum, smul_smul]
          congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_neg] }
    refine ⟨L, fun Y hY ↦ ?_⟩
    have hlim_Y : Tendsto (fun n ↦ lieDeriv ρ Y hY ((u n).val.toAlt (b ∘ J))) atTop (𝓝 (L Y)) := by
      have hexp : ∀ n, lieDeriv ρ Y hY ((u n).val.toAlt (b ∘ J)) =
          (∑ a, RCLike.re (Y * (b a).val).trace •
            lieDeriv ρ (b a).val (b a).tr ((u n).val.toAlt (b ∘ J))) +
          (∑ s, (-RCLike.re (Y * (aK s).val).trace) •
            (∑ j : Fin q,
              (u n).val.toAlt (Function.update (b ∘ J) j (bracketKP (aK s) (b (J j)))))) :=
        fun n ↦ by
          obtain ⟨Ln, hLn⟩ := (u n).isDiff (b ∘ J)
          rw [(hLn Y hY).eq_lieDeriv]
          conv_lhs => rw [cartan_decomp Y hY]
          rw [map_add, map_sum, map_sum]; simp_rw [map_smul]; congr 1
          · refine Finset.sum_congr rfl fun a _ ↦ ?_
            change RCLike.re (Y * (b a).val).trace • Ln (b a).val = _
            rw [← (hLn _ (b a).tr).eq_lieDeriv]
          · refine Finset.sum_congr rfl fun s _ ↦ ?_
            change (-RCLike.re (Y * (aK s).val).trace) • Ln (aK s).val = _
            rw [← (hLn _ (aK s).tr).eq_lieDeriv,
              (hasLieDeriv_skew_of_cochain (u n).val (aK s) (b ∘ J)).eq_lieDeriv]; rfl
      simp_rw [hexp]
      exact (tendsto_sum_finset fun a _ ↦ (hw a J).const_smul _).add
        (tendsto_sum_finset fun _ _ ↦ (tendsto_sum_finset fun _ _ ↦ hpt_lim _).const_smul _)
    exact hasLieDeriv_closed hunit hsc Y hY
      (fun n ↦ isDiffVec_hasDeriv ((u n).isDiff (b ∘ J)) Y hY) (hpt_lim (b ∘ J)) hlim_Y
  let αH : CartanH1 q ρ := ⟨α, hα_diff⟩
  refine ⟨αH, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun n ↦ ‖u n - αH‖ ^ 2) atTop (𝓝 0) := by
    have hrew : (fun n ↦ ‖u n - αH‖ ^ 2) = fun n ↦
        ‖(u n).val - α‖ ^ 2 + ((q.factorial : ℝ)⁻¹) * ∑ a, ∑ J,
          ‖lieDeriv ρ (b a).val (b a).tr ((u n).val.toAlt (b ∘ J)) - w a J‖ ^ 2 := funext fun n ↦ by
      rw [norm_sq_eq]; congr 1; congr 1
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun J _ ↦ ?_
      have hwa : lieDeriv ρ (b a).val (b a).tr (α.toAlt (b ∘ J)) = w a J :=
        (hasLieDeriv_closed hunit hsc (b a).val (b a).tr
          (fun m ↦ isDiffVec_hasDeriv ((u m).isDiff (b ∘ J)) (b a).val (b a).tr)
          (hpt_lim (b ∘ J)) (hw a J)).eq_lieDeriv
      have hsub : lieDeriv ρ (b a).val (b a).tr (((u n - αH).val).toAlt (b ∘ J)) =
          lieDeriv ρ (b a).val (b a).tr ((u n).val.toAlt (b ∘ J)) - w a J := by
        have h1 : lieDeriv ρ (b a).val (b a).tr
            ((u n).val.toAlt (b ∘ J) + (-1 : ℝ) • αH.val.toAlt (b ∘ J)) =
            lieDeriv ρ (b a).val (b a).tr ((u n).val.toAlt (b ∘ J)) +
              lieDeriv ρ (b a).val (b a).tr ((-1 : ℝ) • αH.val.toAlt (b ∘ J)) :=
          lieDeriv_vec_add ((u n).isDiff (b ∘ J)) (isDiffVec_smul (-1 : ℝ) (αH.isDiff (b ∘ J)))
        rw [lieDeriv_vec_smul (-1 : ℝ) (αH.isDiff (b ∘ J)), neg_one_smul, neg_one_smul, hwa] at h1
        simpa [sub_eq_add_neg] using h1
      rw [hsub]
    rw [hrew]
    have h0 : (0 : ℝ) ^ 2 + ((q.factorial : ℝ)⁻¹) *
        ∑ _a : Fin (Module.finrank ℝ (SymLie 𝕜 N)),
          ∑ _J : Fin q → Fin (Module.finrank ℝ (SymLie 𝕜 N)), (0 : ℝ) ^ 2 = 0 := by simp
    conv_rhs => rw [← h0]
    exact ((tendsto_iff_norm_sub_tendsto_zero.mp hα_lim).pow 2).add
      ((tendsto_sum_finset fun a _ ↦ tendsto_sum_finset fun J _ ↦
        (tendsto_iff_norm_sub_tendsto_zero.mp (hw a J)).pow 2).const_mul _)
  simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using
    (Real.continuous_sqrt.tendsto 0).comp hsq

end CartanH1

open scoped CartanH1

theorem mollOpCochain_tendsto_H1 [CompleteSpace W] (hN : 3 ≤ N)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous) (α : CartanH1 q ρ) :
    Tendsto (fun r : ℝ ↦ if hr : 0 < r then
        (⟨mollOpCochain hN μ hsc hr α.val,
          isSmoothCochain_isDiff μ hunit hsc (mollOpCochain_smooth hN μ hsc hr α.val)⟩ :
            CartanH1 q ρ)
      else 0) (𝓝[>] 0) (𝓝 α) := by
  set b := symBasis 𝕜 N
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun r : ℝ ↦ ‖(if hr : 0 < r then
        (⟨mollOpCochain hN μ hsc hr α.val,
          isSmoothCochain_isDiff μ hunit hsc (mollOpCochain_smooth hN μ hsc hr α.val)⟩ :
            CartanH1 q ρ)
      else 0) - α‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have h0 : (0 : ℝ) ^ 2 + ((q.factorial : ℝ)⁻¹) *
        ∑ _a : Fin (Module.finrank ℝ (SymLie 𝕜 N)),
          ∑ _J : Fin q → Fin (Module.finrank ℝ (SymLie 𝕜 N)), (0 : ℝ) ^ 2 = 0 := by simp
    conv_rhs => rw [← h0]
    have hlim_rhs : Tendsto (fun r : ℝ ↦
        ‖(if hr : 0 < r then mollOpCochain hN μ hsc hr α.val else 0) - α.val‖ ^ 2 +
          ((q.factorial : ℝ)⁻¹) * ∑ a, ∑ J,
            ‖lieDeriv ρ (b a).val (b a).tr (mollOp μ ρ r (α.val.toAlt (b ∘ J))) -
              lieDeriv ρ (b a).val (b a).tr (α.val.toAlt (b ∘ J))‖ ^ 2)
        (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ 2 + ((q.factorial : ℝ)⁻¹) *
          ∑ _a : Fin (Module.finrank ℝ (SymLie 𝕜 N)),
            ∑ _J : Fin q → Fin (Module.finrank ℝ (SymLie 𝕜 N)), (0 : ℝ) ^ 2)) :=
      ((tendsto_iff_norm_sub_tendsto_zero.mp (mollOpCochain_tendsto hN μ hsc α.val)).pow 2).add
        ((tendsto_sum_finset fun a _ ↦ tendsto_sum_finset fun J _ ↦
          (tendsto_iff_norm_sub_tendsto_zero.mp
            (moll_deriv_tendsto μ hunit hsc (α.isDiff (b ∘ J)) (b a).val (b a).tr)).pow 2).const_mul
          _)
    refine hlim_rhs.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    simp only [Set.mem_Ioi.mp hr, ↓reduceDIte, CartanH1.norm_sq_eq]; congr 1; congr 1
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun J _ ↦ ?_
    have h1 : lieDeriv ρ (b a).val (b a).tr
        ((mollOpCochain hN μ hsc (Set.mem_Ioi.mp hr) α.val).toAlt (b ∘ J) +
          (-1 : ℝ) • α.val.toAlt (b ∘ J)) =
        lieDeriv ρ (b a).val (b a).tr
          ((mollOpCochain hN μ hsc (Set.mem_Ioi.mp hr) α.val).toAlt (b ∘ J)) +
        lieDeriv ρ (b a).val (b a).tr ((-1 : ℝ) • α.val.toAlt (b ∘ J)) :=
      lieDeriv_vec_add
        (isSmoothCochain_isDiff μ hunit hsc
          (mollOpCochain_smooth hN μ hsc (Set.mem_Ioi.mp hr) α.val) (b ∘ J))
        (isDiffVec_smul (-1 : ℝ) (α.isDiff (b ∘ J)))
    rw [lieDeriv_vec_smul (-1 : ℝ) (α.isDiff (b ∘ J)), neg_one_smul, neg_one_smul,
      mollOpCochain_apply] at h1
    simpa [b, sub_eq_add_neg, CartanCochain.toAlt_sub, sub_apply, mollOpCochain_apply] using
      congrArg (‖·‖) h1.symm
  simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using
    (Real.continuous_sqrt.tendsto 0).comp hsq

private lemma cartanDeriv_norm_le_H1 (α : CartanH1 q ρ) :
    ‖cartanDeriv ρ α.val α.isDiff‖ ^ 2 ≤ ((q + 1 : ℕ) : ℝ) * ‖α‖ ^ 2 := by
  let b := symBasis 𝕜 N
  rw [CartanCochain.norm_sq_eq, CartanH1.norm_sq_eq]
  have hJ : ∀ J : Fin (q + 1) → Fin (Module.finrank ℝ (SymLie 𝕜 N)),
      ‖(cartanDeriv ρ α.val α.isDiff).toAlt (b ∘ J)‖ ^ 2 ≤
      ((q + 1 : ℕ) : ℝ) * ∑ i : Fin (q + 1),
        ‖lieDeriv ρ (b (J i)).val (b (J i)).tr
          (α.val.toAlt (b ∘ J ∘ i.succAbove))‖ ^ 2 := fun J ↦ by
    rw [cartanDeriv_apply]
    have htri : ‖∑ i : Fin (q + 1), ((-1 : ℝ) ^ i.val) •
        lieDeriv ρ (b (J i)).val (b (J i)).tr (α.val.toAlt (b ∘ J ∘ i.succAbove))‖ ≤
        ∑ i : Fin (q + 1), (1 : ℝ) *
          ‖lieDeriv ρ (b (J i)).val (b (J i)).tr (α.val.toAlt (b ∘ J ∘ i.succAbove))‖ :=
      (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ by
        rw [norm_smul, Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow])
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (q + 1)))
      (fun _ ↦ (1 : ℝ))
      (fun i ↦ ‖lieDeriv ρ (b (J i)).val (b (J i)).tr
        (α.val.toAlt (b ∘ J ∘ i.succAbove))‖)
    simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one] at hcs
    exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hcs
  have hi : ∀ i : Fin (q + 1),
      ∑ J : Fin (q + 1) → Fin (Module.finrank ℝ (SymLie 𝕜 N)),
        ‖lieDeriv ρ (b (J i)).val (b (J i)).tr (α.val.toAlt (b ∘ J ∘ i.succAbove))‖ ^ 2 =
      ∑ a, ∑ K : Fin q → Fin (Module.finrank ℝ (SymLie 𝕜 N)),
        ‖lieDeriv ρ (b a).val (b a).tr (α.val.toAlt (b ∘ K))‖ ^ 2 := fun i ↦ by
    let e := splitFinEquiv (ι := Fin (Module.finrank ℝ (SymLie 𝕜 N))) i
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun K _ ↦ ?_
    obtain ⟨h1, h2⟩ := splitFinEquiv_symm_apply i a K
    rw [show b ∘ e.symm (a, K) ∘ i.succAbove = b ∘ K by rw [h2],
      lieDeriv_congr (congrArg (fun idx ↦ (b idx).val) h1) _]
  have hsum : ∑ J : Fin (q + 1) → Fin (Module.finrank ℝ (SymLie 𝕜 N)),
        ‖(cartanDeriv ρ α.val α.isDiff).toAlt (b ∘ J)‖ ^ 2 ≤
      ((q + 1 : ℕ) : ℝ) * ((q + 1 : ℕ) : ℝ) *
        ∑ a, ∑ K : Fin q → Fin (Module.finrank ℝ (SymLie 𝕜 N)),
          ‖lieDeriv ρ (b a).val (b a).tr (α.val.toAlt (b ∘ K))‖ ^ 2 := by
    calc ∑ J, ‖(cartanDeriv ρ α.val α.isDiff).toAlt (b ∘ J)‖ ^ 2
        ≤ ∑ J, ((q + 1 : ℕ) : ℝ) * ∑ i : Fin (q + 1),
            ‖lieDeriv ρ (b (J i)).val (b (J i)).tr (α.val.toAlt (b ∘ J ∘ i.succAbove))‖ ^ 2 :=
          Finset.sum_le_sum fun J _ ↦ hJ J
      _ = ((q + 1 : ℕ) : ℝ) * ∑ i : Fin (q + 1),
            ∑ J : Fin (q + 1) → Fin (Module.finrank ℝ (SymLie 𝕜 N)),
              ‖lieDeriv ρ (b (J i)).val (b (J i)).tr (α.val.toAlt (b ∘ J ∘ i.succAbove))‖ ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ = _ := by
          simp_rw [hi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hfac : ((q + 1).factorial : ℝ)⁻¹ * (((q + 1 : ℕ) : ℝ) * ((q + 1 : ℕ) : ℝ)) =
      ((q + 1 : ℕ) : ℝ) * (q.factorial : ℝ)⁻¹ := by
    rw [Nat.factorial_succ, Nat.cast_mul, mul_inv]
    field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero q)]
  have h1 := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg ((q + 1).factorial)))
  rw [← mul_assoc, hfac, mul_assoc] at h1
  nlinarith [sq_nonneg ‖α.val‖, Nat.cast_nonneg (α := ℝ) (q + 1)]

private lemma cartanCoderiv_norm_le_H1 (β : CartanH1 (q + 1) ρ) :
    ‖cartanCoderiv ρ β.val β.isDiff‖ ^ 2 ≤
      ((Module.finrank ℝ (SymLie 𝕜 N) : ℝ) * ((q + 1 : ℕ) : ℝ)) * ‖β‖ ^ 2 := by
  let b := symBasis 𝕜 N
  let d := Module.finrank ℝ (SymLie 𝕜 N)
  rw [CartanCochain.norm_sq_eq, CartanH1.norm_sq_eq]
  have hK : ∀ K : Fin q → Fin d,
      ‖(cartanCoderiv ρ β.val β.isDiff).toAlt (b ∘ K)‖ ^ 2 ≤
      (d : ℝ) * ∑ a : Fin d,
        ‖lieDeriv ρ (b a).val (b a).tr (β.val.toAlt (Fin.cons (b a) (b ∘ K)))‖ ^ 2 := fun K ↦ by
    rw [cartanCoderiv_apply, norm_neg]
    have htri : ‖∑ a : Fin d,
          lieDeriv ρ (b a).val (b a).tr (β.val.toAlt (Fin.cons (b a) (b ∘ K)))‖ ≤
        ∑ a : Fin d, (1 : ℝ) *
          ‖lieDeriv ρ (b a).val (b a).tr (β.val.toAlt (Fin.cons (b a) (b ∘ K)))‖ := by
      simp_rw [one_mul]; exact norm_sum_le _ _
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d)) (fun _ ↦ (1 : ℝ))
      (fun a ↦ ‖lieDeriv ρ (b a).val (b a).tr (β.val.toAlt (Fin.cons (b a) (b ∘ K)))‖)
    simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one] at hcs
    exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hcs
  have hsum : ∑ K : Fin q → Fin d, ‖(cartanCoderiv ρ β.val β.isDiff).toAlt (b ∘ K)‖ ^ 2 ≤
      (d : ℝ) * ∑ a : Fin d, ∑ J : Fin (q + 1) → Fin d,
        ‖lieDeriv ρ (b a).val (b a).tr (β.val.toAlt (b ∘ J))‖ ^ 2 := by
    calc ∑ K, ‖(cartanCoderiv ρ β.val β.isDiff).toAlt (b ∘ K)‖ ^ 2
        ≤ ∑ K, (d : ℝ) * ∑ a : Fin d,
            ‖lieDeriv ρ (b a).val (b a).tr (β.val.toAlt (Fin.cons (b a) (b ∘ K)))‖ ^ 2 :=
          Finset.sum_le_sum fun K _ ↦ hK K
      _ = (d : ℝ) * ∑ a : Fin d, ∑ K : Fin q → Fin d,
            ‖lieDeriv ρ (b a).val (b a).tr (β.val.toAlt (Fin.cons (b a) (b ∘ K)))‖ ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦ ?_) (Nat.cast_nonneg d)
          let f : (Fin q → Fin d) → (Fin (q + 1) → Fin d) := fun K ↦ Fin.cons a K
          have hf : Function.Injective f := fun _ _ h ↦ funext fun r ↦ by
            simpa [f] using congrFun h r.succ
          have himg : ∑ K : Fin q → Fin d,
                ‖lieDeriv ρ (b a).val (b a).tr (β.val.toAlt (Fin.cons (b a) (b ∘ K)))‖ ^ 2 =
              ∑ J ∈ Finset.univ.image f,
                ‖lieDeriv ρ (b a).val (b a).tr (β.val.toAlt (b ∘ J))‖ ^ 2 := by
            rw [Finset.sum_image (fun _ _ _ _ h ↦ hf h)]
            refine Finset.sum_congr rfl fun K _ ↦ ?_
            rw [show b ∘ f K = Fin.cons (b a) (b ∘ K) by
              funext r; rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨s, rfl⟩ <;> simp [f]]
          rw [himg]; exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  have h1 := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg q.factorial))
  have hfac : (q.factorial : ℝ)⁻¹ = ((q + 1 : ℕ) : ℝ) * ((q + 1).factorial : ℝ)⁻¹ := by
    rw [Nat.factorial_succ, Nat.cast_mul, mul_inv]
    field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero q)]
  have hgoal : (q.factorial : ℝ)⁻¹ * ∑ K : Fin q → Fin d,
        ‖(cartanCoderiv ρ β.val β.isDiff).toAlt (b ∘ K)‖ ^ 2 ≤
      ((d : ℝ) * ((q + 1 : ℕ) : ℝ)) *
        (‖β.val‖ ^ 2 + ((q + 1).factorial : ℝ)⁻¹ * ∑ a : Fin d, ∑ J : Fin (q + 1) → Fin d,
          ‖lieDeriv ρ (b a).val (b a).tr (β.val.toAlt (b ∘ J))‖ ^ 2) := by
    rw [hfac] at h1 ⊢
    have h2 : ((q + 1 : ℕ) : ℝ) * ((q + 1).factorial : ℝ)⁻¹ *
        ((d : ℝ) * ∑ a : Fin d, ∑ J : Fin (q + 1) → Fin d,
          ‖lieDeriv ρ (b a).val (b a).tr (β.val.toAlt (b ∘ J))‖ ^ 2) =
        ((d : ℝ) * ((q + 1 : ℕ) : ℝ)) * (((q + 1).factorial : ℝ)⁻¹ *
          ∑ a : Fin d, ∑ J : Fin (q + 1) → Fin d,
            ‖lieDeriv ρ (b a).val (b a).tr (β.val.toAlt (b ∘ J))‖ ^ 2) := by ring
    nlinarith [h1, h2, sq_nonneg ‖β.val‖,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (Nat.cast_nonneg (α := ℝ) (q + 1))]
  exact hgoal

@[ext]
private structure EnergyWrap (α : Type) where
  val : α

private lemma lax_milgram_symm {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (B : H → H → ℝ) {c₀ C : ℝ} (hc₀ : 0 < c₀) (hC_nn : 0 ≤ C)
    (hsymm : ∀ x y, B x y = B y x)
    (hadd : ∀ x y z, B (x + y) z = B x z + B y z)
    (hsmul : ∀ (r : ℝ) x y, B (r • x) y = r * B x y)
    (hcoerc : ∀ x, c₀ * ‖x‖ ^ 2 ≤ B x x)
    (hbound : ∀ x y, |B x y| ≤ C * ‖x‖ * ‖y‖)
    (φ : H →L[ℝ] ℝ) :
    ∃ η : H, ∀ ζ : H, B η ζ = φ ζ := by
  let : Zero (EnergyWrap H) := ⟨⟨0⟩⟩
  let : Add (EnergyWrap H) := ⟨fun a b ↦ ⟨a.val + b.val⟩⟩
  let : Neg (EnergyWrap H) := ⟨fun a ↦ ⟨-a.val⟩⟩
  let : Sub (EnergyWrap H) := ⟨fun a b ↦ ⟨a.val - b.val⟩⟩
  let : SMul ℝ (EnergyWrap H) := ⟨fun r a ↦ ⟨r • a.val⟩⟩
  let : AddCommGroup (EnergyWrap H) :=
    { add_assoc := fun a b c ↦ EnergyWrap.ext (add_assoc a.val b.val c.val)
      zero_add := fun a ↦ EnergyWrap.ext (zero_add a.val)
      add_zero := fun a ↦ EnergyWrap.ext (add_zero a.val)
      nsmul := nsmulRec, zsmul := zsmulRec
      neg_add_cancel := fun a ↦ EnergyWrap.ext (neg_add_cancel a.val)
      add_comm := fun a b ↦ EnergyWrap.ext (add_comm a.val b.val)
      sub_eq_add_neg := fun a b ↦ EnergyWrap.ext (sub_eq_add_neg a.val b.val) }
  let : Module ℝ (EnergyWrap H) :=
    { one_smul := fun a ↦ EnergyWrap.ext (one_smul ℝ a.val)
      mul_smul := fun r s a ↦ EnergyWrap.ext (mul_smul r s a.val)
      smul_zero := fun r ↦ EnergyWrap.ext (smul_zero r)
      smul_add := fun r a b ↦ EnergyWrap.ext (smul_add r a.val b.val)
      add_smul := fun r s a ↦ EnergyWrap.ext (add_smul r s a.val)
      zero_smul := fun a ↦ EnergyWrap.ext (zero_smul ℝ a.val) }
  let WCore : InnerProductSpace.Core ℝ (EnergyWrap H) :=
    { inner := fun a b ↦ B a.val b.val
      conj_inner_symm := fun a b ↦ by simp only [conj_trivial, hsymm]
      re_inner_nonneg := fun a ↦ (mul_nonneg hc₀.le (sq_nonneg ‖a.val‖)).trans (hcoerc a.val)
      definite := fun a ha ↦ EnergyWrap.ext <| by
        have hle := hcoerc a.val; rw [ha] at hle
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp
          (le_antisymm (nonpos_of_mul_nonpos_right hle hc₀) (sq_nonneg _)))
      add_left := fun a b c ↦ hadd a.val b.val c.val
      smul_left := fun a b r ↦ by simp only [conj_trivial]; exact hsmul r a.val b.val }
  let : NormedAddCommGroup (EnergyWrap H) := WCore.toNormedAddCommGroup
  let : InnerProductSpace ℝ (EnergyWrap H) := InnerProductSpace.ofCore WCore.toCore
  have hnorm_sq : ∀ x : EnergyWrap H, ‖x‖ ^ 2 = B x.val x.val := fun x ↦ by
    rw [← real_inner_self_eq_norm_sq]; rfl
  have hnorm_equiv : ∀ x : EnergyWrap H,
      c₀ * ‖x.val‖ ^ 2 ≤ ‖x‖ ^ 2 ∧ ‖x‖ ^ 2 ≤ C * ‖x.val‖ ^ 2 := fun x ↦ by
    rw [hnorm_sq x]; refine ⟨hcoerc x.val, ?_⟩
    have h := hbound x.val x.val
    have hnn : 0 ≤ B x.val x.val := (mul_nonneg hc₀.le (sq_nonneg _)).trans (hcoerc x.val)
    rw [abs_of_nonneg hnn] at h; nlinarith [sq ‖x.val‖]
  have _ : CompleteSpace (EnergyWrap H) := by
    refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
    have hu_H : CauchySeq fun n ↦ (u n).val := by
      rw [Metric.cauchySeq_iff] at hu ⊢
      intro ε hε; obtain ⟨M, hM⟩ := hu (Real.sqrt c₀ * ε) (mul_pos (Real.sqrt_pos.mpr hc₀) hε)
      refine ⟨M, fun m hm n hn ↦ ?_⟩
      have hd := hM m hm n hn; rw [dist_eq_norm] at hd; rw [dist_eq_norm]
      have hlt : c₀ * ‖(u m - u n).val‖ ^ 2 < (Real.sqrt c₀ * ε) ^ 2 :=
        (hnorm_equiv (u m - u n)).1.trans_lt (pow_lt_pow_left₀ hd (norm_nonneg _) (by norm_num))
      rw [mul_pow, Real.sq_sqrt hc₀.le] at hlt
      have hlt' := lt_of_mul_lt_mul_left hlt hc₀.le
      change ‖(u m - u n).val‖ < ε; nlinarith [norm_nonneg (u m - u n).val]
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hu_H
    refine ⟨⟨L⟩, ?_⟩
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa [mul_zero] using (tendsto_iff_norm_sub_tendsto_zero.mp hL).const_mul (Real.sqrt C))
    have h1 : ‖u n - ⟨L⟩‖ ^ 2 ≤ (Real.sqrt C * ‖(u n).val - L‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hC_nn]; exact (hnorm_equiv (u n - ⟨L⟩)).2
    exact le_of_sq_le_sq h1 (mul_nonneg (Real.sqrt_nonneg C) (norm_nonneg _))
  let ψ : EnergyWrap H →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun x ↦ φ x.val
        map_add' := fun a b ↦ φ.map_add a.val b.val
        map_smul' := fun r a ↦ φ.map_smul r a.val }
      (‖φ‖ / Real.sqrt c₀) (fun x ↦ by
        have h2 : ‖x.val‖ ≤ ‖x‖ / Real.sqrt c₀ := by
          rw [le_div_iff₀ (Real.sqrt_pos.mpr hc₀)]
          have h1 : (‖x.val‖ * Real.sqrt c₀) ^ 2 ≤ ‖x‖ ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hc₀.le, mul_comm]; exact (hnorm_equiv x).1
          exact le_of_sq_le_sq h1 (norm_nonneg x)
        calc ‖φ x.val‖ ≤ ‖φ‖ * ‖x.val‖ := φ.le_opNorm x.val
          _ ≤ ‖φ‖ * (‖x‖ / Real.sqrt c₀) := mul_le_mul_of_nonneg_left h2 (norm_nonneg φ)
          _ = (‖φ‖ / Real.sqrt c₀) * ‖x‖ := by ring)
  exact ⟨((InnerProductSpace.toDual ℝ (EnergyWrap H)).symm ψ).val, fun ζ ↦ by
    have h := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)
      (x := (⟨ζ⟩ : EnergyWrap H)) (y := ψ)
    exact h⟩

/-- **Unconditional Hodge Inversion Theorem** (`\label{thm:br-chi-hodge-inv}`):
given uniform coercivity constants `c₀, c₁ > 0` in degrees `q` and `q + 1` on a unitary strongly
continuous Hilbert representation `(ρ, W)` of `SL(N, 𝕜)` (`3 ≤ N`), every closed `C^1`
`(q + 1)`-cochain `ω` is exact: `∃ η : CartanH1 q ρ`, `cartanDeriv ρ η.val η.isDiff = ω.val`. -/
theorem exists_cartanDeriv_eq_of_closed [CompleteSpace W] (hN : 3 ≤ N)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hcoerc₀ : ∀ (α : CartanCochain q ρ) (hα : IsSmoothCochain μ ρ α),
      c₀ * ‖(⟨α, isSmoothCochain_isDiff μ hunit hsc hα⟩ : CartanH1 q ρ)‖ ^ 2 ≤
        ‖cartanDeriv ρ α (isSmoothCochain_isDiff μ hunit hsc hα)‖ ^ 2 +
          cartanCoderivNormSq α (isSmoothCochain_isDiff μ hunit hsc hα))
    (hcoerc₁ : ∀ (β : CartanCochain (q + 1) ρ) (hβ : IsSmoothCochain μ ρ β),
      c₁ * ‖β‖ ^ 2 ≤
        ‖cartanDeriv ρ β (isSmoothCochain_isDiff μ hunit hsc hβ)‖ ^ 2 +
          ‖cartanCoderiv ρ β (isSmoothCochain_isDiff μ hunit hsc hβ)‖ ^ 2)
    (ω : CartanH1 (q + 1) ρ) (hclosed : cartanDeriv ρ ω.val ω.isDiff = 0) :
    ∃ η : CartanH1 q ρ, cartanDeriv ρ η.val η.isDiff = ω.val := by
  have _ : CompleteSpace (CartanH1 q ρ) := CartanH1.completeSpace_of_unitary hunit hsc
  let dCLM : CartanH1 q ρ →L[ℝ] CartanCochain (q + 1) ρ :=
    LinearMap.mkContinuous
      { toFun := fun α ↦ cartanDeriv ρ α.val α.isDiff
        map_add' := fun α β ↦ by
          ext v; rw [CartanCochain.toAlt_add, add_apply, cartanDeriv_apply, cartanDeriv_apply,
            cartanDeriv_apply, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [CartanH1.val_add, CartanCochain.toAlt_add, add_apply,
            lieDeriv_vec_add (α.isDiff _) (β.isDiff _), smul_add]
        map_smul' := fun c α ↦ by
          ext v; simp only [RingHom.id_apply]
          rw [CartanCochain.toAlt_smul, smul_apply, cartanDeriv_apply, cartanDeriv_apply,
            Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [CartanH1.val_smul, CartanCochain.toAlt_smul, smul_apply,
            lieDeriv_vec_smul c (α.isDiff _), smul_comm] }
      (Real.sqrt (q + 1 : ℕ)) (fun α ↦ by
        have h1 : ‖cartanDeriv ρ α.val α.isDiff‖ ^ 2 ≤ (Real.sqrt (q + 1 : ℕ) * ‖α‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; exact cartanDeriv_norm_le_H1 α
        exact le_of_sq_le_sq h1 (mul_nonneg (Real.sqrt_nonneg (q + 1 : ℕ)) (norm_nonneg α)))
  let dsVal (α : CartanH1 q ρ) : ℝ := cartanCoderivNormSq α.val α.isDiff
  let dsInner (α β : CartanH1 q ρ) : ℝ :=
    match q with
    | 0 => 0
    | _ + 1 => inner ℝ (cartanCoderiv ρ α.val α.isDiff) (cartanCoderiv ρ β.val β.isDiff)
  have hE_coerc : ∀ α : CartanH1 q ρ, c₀ * ‖α‖ ^ 2 ≤ ‖dCLM α‖ ^ 2 + dsVal α := fun α ↦ by
    let αr (r : ℝ) : CartanH1 q ρ :=
      if hr : 0 < r then
        ⟨mollOpCochain hN μ hsc hr α.val,
          isSmoothCochain_isDiff μ hunit hsc (mollOpCochain_smooth hN μ hsc hr α.val)⟩
      else 0
    have hlim_α : Tendsto αr (𝓝[>] 0) (𝓝 α) := mollOpCochain_tendsto_H1 hN μ hunit hsc α
    have hlim_ds : Tendsto (fun r ↦ dsVal (αr r)) (𝓝[>] 0) (𝓝 (dsVal α)) := by
      cases q with
      | zero => exact tendsto_const_nhds
      | succ p =>
          let dsCLM : CartanH1 (p + 1) ρ →L[ℝ] CartanCochain p ρ :=
            LinearMap.mkContinuous
              { toFun := fun x ↦ cartanCoderiv ρ x.val x.isDiff
                map_add' := fun x y ↦ by
                  ext v; rw [CartanCochain.toAlt_add, add_apply, cartanCoderiv_apply,
                    cartanCoderiv_apply, cartanCoderiv_apply, ← neg_add, ← Finset.sum_add_distrib]
                  congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_
                  rw [CartanH1.val_add, CartanCochain.toAlt_add, add_apply,
                    lieDeriv_vec_add (x.isDiff _) (y.isDiff _)]
                map_smul' := fun c x ↦ by
                  ext v; simp only [RingHom.id_apply]
                  rw [CartanCochain.toAlt_smul, smul_apply, cartanCoderiv_apply,
                    cartanCoderiv_apply, smul_neg, Finset.smul_sum]
                  congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_
                  rw [CartanH1.val_smul, CartanCochain.toAlt_smul, smul_apply,
                    lieDeriv_vec_smul c (x.isDiff _)] }
              (Real.sqrt ((Module.finrank ℝ (SymLie 𝕜 N) : ℝ) * ((p + 1 : ℕ) : ℝ)))
              (fun x ↦ by
                have h1 : ‖cartanCoderiv ρ x.val x.isDiff‖ ^ 2 ≤
                    (Real.sqrt ((Module.finrank ℝ (SymLie 𝕜 N) : ℝ) * ((p + 1 : ℕ) : ℝ)) *
                      ‖x‖) ^ 2 := by
                  rw [mul_pow, Real.sq_sqrt (by positivity)]; exact cartanCoderiv_norm_le_H1 x
                exact le_of_sq_le_sq h1 (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x)))
          exact (((dsCLM.continuous.tendsto α).comp hlim_α).norm).pow 2
    refine le_of_tendsto_of_tendsto' (((hlim_α.norm).pow 2).const_mul c₀)
      (((((dCLM.continuous.tendsto α).comp hlim_α).norm).pow 2).add hlim_ds) fun r ↦ ?_
    by_cases hr : 0 < r
    · simp only [Function.comp_apply, αr, hr, ↓reduceDIte]
      exact hcoerc₀ (mollOpCochain hN μ hsc hr α.val) (mollOpCochain_smooth hN μ hsc hr α.val)
    · simp only [Function.comp_apply, αr, hr, ↓reduceDIte, norm_zero,
        zero_pow (by norm_num : 2 ≠ 0), mul_zero, dsVal]
      cases q with
      | zero => simp only [cartanCoderivNormSq_zero, add_zero]; positivity
      | succ _ => simp only [cartanCoderivNormSq_succ]; positivity
  let C : ℝ := ((q + 1 : ℕ) : ℝ) + (Module.finrank ℝ (SymLie 𝕜 N) : ℝ) * (q : ℝ)
  have hC_nn : 0 ≤ C := by positivity
  have hC : ∀ α β : CartanH1 q ρ, |inner ℝ (dCLM α) (dCLM β) + dsInner α β| ≤ C * ‖α‖ * ‖β‖ := by
    intro α β
    have hd_bd : |inner ℝ (dCLM α) (dCLM β)| ≤ ((q + 1 : ℕ) : ℝ) * ‖α‖ * ‖β‖ := by
      have ha : ‖dCLM α‖ ≤ Real.sqrt (q + 1 : ℕ) * ‖α‖ := by
        have h1 : ‖dCLM α‖ ^ 2 ≤ (Real.sqrt (q + 1 : ℕ) * ‖α‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; exact cartanDeriv_norm_le_H1 α
        exact le_of_sq_le_sq h1 (mul_nonneg (Real.sqrt_nonneg (q + 1 : ℕ)) (norm_nonneg α))
      have hb : ‖dCLM β‖ ≤ Real.sqrt (q + 1 : ℕ) * ‖β‖ := by
        have h1 : ‖dCLM β‖ ^ 2 ≤ (Real.sqrt (q + 1 : ℕ) * ‖β‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; exact cartanDeriv_norm_le_H1 β
        exact le_of_sq_le_sq h1 (mul_nonneg (Real.sqrt_nonneg (q + 1 : ℕ)) (norm_nonneg β))
      calc |inner ℝ (dCLM α) (dCLM β)| ≤ ‖dCLM α‖ * ‖dCLM β‖ := abs_real_inner_le_norm _ _
        _ ≤ (Real.sqrt (q + 1 : ℕ) * ‖α‖) * (Real.sqrt (q + 1 : ℕ) * ‖β‖) :=
            mul_le_mul ha hb (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
        _ = (Real.sqrt (q + 1 : ℕ) * Real.sqrt (q + 1 : ℕ)) * ‖α‖ * ‖β‖ := by ring
        _ = ((q + 1 : ℕ) : ℝ) * ‖α‖ * ‖β‖ := by rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]
    have hds_bd : |dsInner α β| ≤ ((Module.finrank ℝ (SymLie 𝕜 N) : ℝ) * (q : ℝ)) * ‖α‖ * ‖β‖ := by
      cases q with
      | zero => simp [dsInner]
      | succ p =>
          let K : ℝ := (Module.finrank ℝ (SymLie 𝕜 N) : ℝ) * ((p + 1 : ℕ) : ℝ)
          have ha : ‖cartanCoderiv ρ α.val α.isDiff‖ ≤ Real.sqrt K * ‖α‖ := by
            have h1 : ‖cartanCoderiv ρ α.val α.isDiff‖ ^ 2 ≤ (Real.sqrt K * ‖α‖) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (by positivity)]; exact cartanCoderiv_norm_le_H1 α
            nlinarith [norm_nonneg (cartanCoderiv ρ α.val α.isDiff),
              mul_nonneg (Real.sqrt_nonneg K) (norm_nonneg α)]
          have hb : ‖cartanCoderiv ρ β.val β.isDiff‖ ≤ Real.sqrt K * ‖β‖ := by
            have h1 : ‖cartanCoderiv ρ β.val β.isDiff‖ ^ 2 ≤ (Real.sqrt K * ‖β‖) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (by positivity)]; exact cartanCoderiv_norm_le_H1 β
            nlinarith [norm_nonneg (cartanCoderiv ρ β.val β.isDiff),
              mul_nonneg (Real.sqrt_nonneg K) (norm_nonneg β)]
          calc |dsInner α β| ≤ ‖cartanCoderiv ρ α.val α.isDiff‖ *
                ‖cartanCoderiv ρ β.val β.isDiff‖ := abs_real_inner_le_norm _ _
            _ ≤ (Real.sqrt K * ‖α‖) * (Real.sqrt K * ‖β‖) :=
                mul_le_mul ha hb (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
            _ = (Real.sqrt K * Real.sqrt K) * ‖α‖ * ‖β‖ := by ring
            _ = K * ‖α‖ * ‖β‖ := by rw [Real.mul_self_sqrt (by positivity)]
    calc |inner ℝ (dCLM α) (dCLM β) + dsInner α β|
        ≤ |inner ℝ (dCLM α) (dCLM β)| + |dsInner α β| := abs_add_le _ _
      _ ≤ _ := by dsimp only [C]; linarith
  have dsAdd : ∀ α₁ α₂ β : CartanH1 q ρ, dsInner (α₁ + α₂) β = dsInner α₁ β + dsInner α₂ β := by
    intro α₁ α₂ β; cases q with
    | zero => simp [dsInner]
    | succ _ =>
        dsimp only [dsInner]
        have hadd : cartanCoderiv ρ (α₁ + α₂).val (α₁ + α₂).isDiff =
            cartanCoderiv ρ α₁.val α₁.isDiff + cartanCoderiv ρ α₂.val α₂.isDiff := by
          ext v; rw [CartanCochain.toAlt_add, add_apply, cartanCoderiv_apply, cartanCoderiv_apply,
            cartanCoderiv_apply, ← neg_add, ← Finset.sum_add_distrib]; congr 1
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [CartanH1.val_add, CartanCochain.toAlt_add, add_apply,
            lieDeriv_vec_add (α₁.isDiff _) (α₂.isDiff _)]
        rw [hadd, inner_add_left]
  have dsSmul : ∀ (r : ℝ) (α β : CartanH1 q ρ), dsInner (r • α) β = r * dsInner α β := by
    intro r α β; cases q with
    | zero => simp [dsInner]
    | succ _ =>
        dsimp only [dsInner]
        have hsm : cartanCoderiv ρ (r • α).val (r • α).isDiff =
            r • cartanCoderiv ρ α.val α.isDiff := by
          ext v; rw [CartanCochain.toAlt_smul, smul_apply, cartanCoderiv_apply, cartanCoderiv_apply,
            smul_neg, Finset.smul_sum]; congr 1
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [CartanH1.val_smul, CartanCochain.toAlt_smul, smul_apply,
            lieDeriv_vec_smul r (α.isDiff _)]
        rw [hsm, real_inner_smul_left]
  let rhsVec : CartanCochain q ρ := cartanCoderiv ρ ω.val ω.isDiff
  have hex_η : ∃ η : CartanH1 q ρ, ∀ ζ : CartanH1 q ρ,
      inner ℝ (dCLM η) (dCLM ζ) + dsInner η ζ = inner ℝ rhsVec ζ.val := by
    let φ : CartanH1 q ρ →L[ℝ] ℝ :=
      LinearMap.mkContinuous
        { toFun := fun ζ ↦ inner ℝ rhsVec ζ.val
          map_add' := fun _ _ ↦ inner_add_right _ _ _
          map_smul' := fun r ζ ↦ by
            change inner ℝ rhsVec (r • ζ.val) = r * inner ℝ rhsVec ζ.val
            rw [real_inner_smul_right] }
        ‖rhsVec‖ (fun ζ ↦ by
          rw [Real.norm_eq_abs]
          have hval_le : ‖ζ.val‖ ≤ ‖ζ‖ := by
            have hsq := CartanH1.norm_sq_eq ζ
            have hnn : 0 ≤ ((q.factorial : ℝ)⁻¹) * ∑ a, ∑ J,
                ‖lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr
                  (ζ.val.toAlt (symBasis 𝕜 N ∘ J))‖ ^ 2 :=
              mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
                (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            nlinarith [norm_nonneg ζ.val, norm_nonneg ζ]
          exact (abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left hval_le (norm_nonneg _)))
    exact lax_milgram_symm (fun α β ↦ inner ℝ (dCLM α) (dCLM β) + dsInner α β) hc₀ hC_nn
      (fun α β ↦ by
        rw [real_inner_comm (dCLM α) (dCLM β)]; congr 1
        cases q with
        | zero => rfl
        | succ _ => exact real_inner_comm _ _)
      (fun α β γ ↦ by rw [map_add, inner_add_left, dsAdd]; ring)
      (fun r α β ↦ by rw [map_smul, real_inner_smul_left, dsSmul]; ring)
      (fun α ↦ by
        rw [real_inner_self_eq_norm_sq, show dsInner α α = dsVal α by
          cases q <;> simp [dsInner, dsVal]]
        exact hE_coerc α)
      hC φ
  obtain ⟨η, hη⟩ := hex_η
  refine ⟨η, ?_⟩
  let u : CartanCochain (q + 1) ρ := ω.val - cartanDeriv ρ η.val η.isDiff
  have hu_orth : ∀ (α : CartanCochain (q + 1) ρ) (hα : IsSmoothCochain μ ρ α),
      ∑ J : Fin (q + 1) → Fin (Module.finrank ℝ (SymLie 𝕜 N)),
        inner ℝ (u.toAlt (symBasis 𝕜 N ∘ J)) (casimirOp ρ (α.toAlt (symBasis 𝕜 N ∘ J))) = 0 := by
    intro α hα
    have hα_d := isSmoothCochain_isDiff μ hunit hsc hα
    have hdα_d := isSmoothCochain_isDiff μ hunit hsc (isSmoothCochain_cartanDeriv μ hunit hsc hα)
    have hdsα_d := isSmoothCochain_isDiff μ hunit hsc (isSmoothCochain_cartanCoderiv μ hunit hsc hα)
    have hsum_eq : ((q + 1).factorial : ℝ)⁻¹ *
          ∑ J : Fin (q + 1) → Fin (Module.finrank ℝ (SymLie 𝕜 N)),
            inner ℝ (u.toAlt (symBasis 𝕜 N ∘ J)) (casimirOp ρ (α.toAlt (symBasis 𝕜 N ∘ J))) =
        inner ℝ u (cartanCoderiv ρ (cartanDeriv ρ α hα_d) hdα_d) +
          inner ℝ u (cartanDeriv ρ (cartanCoderiv ρ α hα_d) hdsα_d) := by
      rw [← inner_add_right, CartanCochain.inner_def]; congr 1
      refine Finset.sum_congr rfl fun J _ ↦ ?_
      rw [CartanCochain.toAlt_add, add_apply, kuga_laplacian_succ μ hunit hsc α hα]
    have hterm1 : inner ℝ u (cartanCoderiv ρ (cartanDeriv ρ α hα_d) hdα_d) = 0 := by
      dsimp only [u]
      rw [inner_sub_left, ← inner_cartanDeriv_eq_cartanCoderiv hunit ω.val ω.isDiff _ hdα_d,
        hclosed, inner_zero_left, zero_sub, neg_eq_zero]
      have hlim := ((dCLM.continuous.tendsto η).comp
        (mollOpCochain_tendsto_H1 hN μ hunit hsc η)).inner (𝕜 := ℝ)
        (tendsto_const_nhds (x := cartanCoderiv ρ (cartanDeriv ρ α hα_d) hdα_d))
      have hev0 : (fun r : ℝ ↦ inner ℝ (dCLM (if hr : 0 < r then
          ⟨mollOpCochain hN μ hsc hr η.val,
            isSmoothCochain_isDiff μ hunit hsc (mollOpCochain_smooth hN μ hsc hr η.val)⟩
          else 0)) (cartanCoderiv ρ (cartanDeriv ρ α hα_d) hdα_d)) =ᶠ[𝓝[>] 0] fun _ ↦ 0 := by
        filter_upwards [self_mem_nhdsWithin] with r hr
        have hr' : 0 < r := Set.mem_Ioi.mp hr
        simp only [hr', ↓reduceDIte]
        have hsm := mollOpCochain_smooth hN μ hsc hr' η.val
        simp only [dCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
        rw [← inner_cartanDeriv_eq_cartanCoderiv hunit _
          (isSmoothCochain_isDiff μ hunit hsc (isSmoothCochain_cartanDeriv μ hunit hsc hsm))
          (cartanDeriv ρ α hα_d) hdα_d,
          cartanDeriv_cartanDeriv μ hunit hsc _ hsm, inner_zero_left]
      exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hev0.symm)
    have hterm2 : inner ℝ u (cartanDeriv ρ (cartanCoderiv ρ α hα_d) hdsα_d) = 0 := by
      dsimp only [u]
      let ζ : CartanH1 q ρ := ⟨cartanCoderiv ρ α hα_d, hdsα_d⟩
      have h1 : inner ℝ ω.val (cartanDeriv ρ ζ.val ζ.isDiff) = inner ℝ rhsVec ζ.val := by
        rw [real_inner_comm, inner_cartanDeriv_eq_cartanCoderiv hunit ζ.val ζ.isDiff ω.val ω.isDiff,
          real_inner_comm]
      have hds0 : dsInner η ζ = 0 := by
        cases q with
        | zero => rfl
        | succ p =>
            dsimp only [dsInner, ζ]
            have h0 : cartanCoderiv ρ (cartanCoderiv ρ α hα_d) hdsα_d = 0 := by
              refine ext_inner_right ℝ fun γ ↦ ?_
              rw [inner_zero_left]
              have hlim := (tendsto_const_nhds
                  (x := cartanCoderiv ρ (cartanCoderiv ρ α hα_d) hdsα_d)).inner (𝕜 := ℝ)
                (mollOpCochain_tendsto hN μ hsc γ)
              have hev0 : (fun r : ℝ ↦ inner ℝ
                    (cartanCoderiv ρ (cartanCoderiv ρ α hα_d) hdsα_d)
                    (if hr : 0 < r then mollOpCochain hN μ hsc hr γ else 0)) =ᶠ[𝓝[>] 0]
                  fun _ ↦ 0 := by
                filter_upwards [self_mem_nhdsWithin] with r hr
                have hr' : 0 < r := Set.mem_Ioi.mp hr
                simp only [hr', ↓reduceDIte]
                have hsm := mollOpCochain_smooth hN μ hsc hr' γ
                rw [real_inner_comm, ← inner_cartanDeriv_eq_cartanCoderiv hunit _
                    (isSmoothCochain_isDiff μ hunit hsc hsm) _ hdsα_d,
                  ← inner_cartanDeriv_eq_cartanCoderiv hunit _
                    (isSmoothCochain_isDiff μ hunit hsc
                      (isSmoothCochain_cartanDeriv μ hunit hsc hsm))
                    α hα_d, cartanDeriv_cartanDeriv μ hunit hsc _ hsm, inner_zero_left]
              exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hev0.symm)
            rw [h0, inner_zero_right]
      have hηζ := hη ζ; rw [hds0, add_zero] at hηζ
      rw [inner_sub_left, h1, ← hηζ]
      change inner ℝ (dCLM η) (dCLM ζ) - inner ℝ (dCLM η) (dCLM ζ) = 0; ring
    rw [hterm1, hterm2, add_zero] at hsum_eq
    exact (mul_eq_zero.mp hsum_eq).resolve_left
      (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (q + 1))))
  have hu_r0 : ∀ {r : ℝ} (hr : 0 < r), mollOpCochain hN μ hsc hr u = 0 := fun {r} hr ↦ by
    let ur := mollOpCochain hN μ hsc hr u
    have hur_s := mollOpCochain_smooth hN μ hsc hr u
    have h0 : ∑ J : Fin (q + 1) → Fin (Module.finrank ℝ (SymLie 𝕜 N)),
        inner ℝ (casimirOp ρ (ur.toAlt (symBasis 𝕜 N ∘ J))) (ur.toAlt (symBasis 𝕜 N ∘ J)) = 0 := by
      have heq : ∑ J : Fin (q + 1) → Fin (Module.finrank ℝ (SymLie 𝕜 N)),
            inner ℝ (casimirOp ρ (ur.toAlt (symBasis 𝕜 N ∘ J))) (ur.toAlt (symBasis 𝕜 N ∘ J)) =
          ∑ J : Fin (q + 1) → Fin (Module.finrank ℝ (SymLie 𝕜 N)),
            inner ℝ (u.toAlt (symBasis 𝕜 N ∘ J))
              (casimirOp ρ ((mollOpCochain hN μ hsc hr ur).toAlt (symBasis 𝕜 N ∘ J))) :=
        Finset.sum_congr rfl fun J _ ↦ by
          rw [real_inner_comm]
          dsimp only [ur]
          rw [mollOpCochain_apply, mollOpCochain_apply, mollOp_adj hN μ hunit hsc hr,
            casimir_comm_moll μ hunit hsc hr (hur_s _), ← mollOpCochain_apply hN μ hsc hr]
      rw [heq]; exact hu_orth _ (mollOpCochain_smooth hN μ hsc hr ur)
    have hE0 : ‖cartanDeriv ρ ur (isSmoothCochain_isDiff μ hunit hsc hur_s)‖ ^ 2 +
        ‖cartanCoderiv ρ ur (isSmoothCochain_isDiff μ hunit hsc hur_s)‖ ^ 2 = 0 := by
      simpa [h0] using kuga_energy_eq μ hunit hsc ur hur_s
    have hle := hcoerc₁ ur hur_s; rw [hE0] at hle
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (nonpos_of_mul_nonpos_right hle hc₁) (sq_nonneg _)))
  have hu0 : u = 0 := by
    have hev : (fun r : ℝ ↦ if hr : 0 < r then mollOpCochain hN μ hsc hr u else 0) =ᶠ[𝓝[>] 0]
        fun _ ↦ (0 : CartanCochain (q + 1) ρ) := by
      filter_upwards [self_mem_nhdsWithin] with r hr
      have hr' : 0 < r := Set.mem_Ioi.mp hr
      simp [hr', hu_r0 hr']
    exact tendsto_nhds_unique (mollOpCochain_tendsto hN μ hsc u)
      (tendsto_const_nhds.congr' hev.symm)
  exact (sub_eq_zero.mp hu0).symm

end HodgeInversion

/-- **Unconditional Real Hodge Inversion** (`3 ≤ N`, `4 * (q + 1) < N + 2`)
(`\label{thm:br-chi-hodge-inv}`). -/
theorem exists_cartanDeriv_eq_of_closed_real {N q : ℕ} (hN : 3 ≤ N) (hq : 4 * (q + 1) < N + 2)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) ℝ)) [μ.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) ℝ) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous) (hinv : ρ.invariants = ⊥)
    (ω : CartanH1 (q + 1) ρ) (hclosed : cartanDeriv ρ ω.val ω.isDiff = 0) :
    ∃ η : CartanH1 q ρ, cartanDeriv ρ η.val η.isDiff = ω.val := by
  let cK : ℝ := 3600 * (2 * (3 * Real.log 4) ^ 2 + 1)
  have hcK : 0 < cK := by dsimp only [cK]; positivity
  have hN2 : (0 : ℝ) < (N : ℝ) + 2 := by positivity
  let c₀ : ℝ := (((N : ℝ) + 2 - 4 * (q : ℝ)) / ((N : ℝ) + 2)) / (2 * cK + 1)
  let c₁ : ℝ := (((N : ℝ) + 2 - 4 * ((q + 1 : ℕ) : ℝ)) / ((N : ℝ) + 2)) / (2 * cK + 1)
  have hc₀ : 0 < c₀ := div_pos (div_pos (by
    have hq0 : (4 * q : ℝ) < (N : ℝ) + 2 := by exact_mod_cast (by omega : 4 * q < N + 2)
    linarith) hN2) (by linarith)
  have hc₁ : 0 < c₁ := div_pos (div_pos (by
    have hq1 : (4 * (q + 1) : ℝ) < (N : ℝ) + 2 := by exact_mod_cast hq
    push_cast; linarith) hN2) (by linarith)
  refine exists_cartanDeriv_eq_of_closed hN μ hunit hsc hc₀ hc₁
    (fun α hα ↦ by
      simpa only [CartanH1.norm_sq_eq] using
        cochain_coercive_real hN (by omega : 4 * q < N + 2) μ hunit hsc hinv α hα)
    (fun β hβ ↦ by
      have h := cochain_coercive_real hN hq μ hunit hsc hinv β hβ
      have hnn : 0 ≤ ((q + 1).factorial : ℝ)⁻¹ * ∑ k, ∑ J,
          ‖lieDeriv ρ (symBasis ℝ N k).val (symBasis ℝ N k).tr
            (β.toAlt (symBasis ℝ N ∘ J))‖ ^ 2 :=
        mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
          (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hnn) hc₁.le).trans h)
    ω hclosed

/-- **Unconditional Complex Hodge Inversion** (`3 ≤ N`, `2 * (q + 1) < N`)
(`\label{thm:br-chi-hodge-inv}`). -/
theorem exists_cartanDeriv_eq_of_closed_complex {N q : ℕ} (hN : 3 ≤ N) (hq : 2 * (q + 1) < N)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) ℂ)) [μ.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) ℂ) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous) (hinv : ρ.invariants = ⊥)
    (ω : CartanH1 (q + 1) ρ) (hclosed : cartanDeriv ρ ω.val ω.isDiff = 0) :
    ∃ η : CartanH1 q ρ, cartanDeriv ρ η.val η.isDiff = ω.val := by
  let cK : ℝ := 3600 * (2 * (3 * Real.log 4) ^ 2 + 1)
  have hcK : 0 < cK := by dsimp only [cK]; positivity
  have hN0 : (0 : ℝ) < (N : ℝ) := by positivity
  let c₀ : ℝ := (((N : ℝ) - 2 * (q : ℝ)) / (N : ℝ)) / (2 * cK + 1)
  let c₁ : ℝ := (((N : ℝ) - 2 * ((q + 1 : ℕ) : ℝ)) / (N : ℝ)) / (2 * cK + 1)
  have hc₀ : 0 < c₀ := div_pos (div_pos (by
    have hq0 : (2 * q : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 2 * q < N)
    linarith) hN0) (by linarith)
  have hc₁ : 0 < c₁ := div_pos (div_pos (by
    have hq1 : (2 * (q + 1) : ℝ) < (N : ℝ) := by exact_mod_cast hq
    push_cast; linarith) hN0) (by linarith)
  refine exists_cartanDeriv_eq_of_closed hN μ hunit hsc hc₀ hc₁
    (fun α hα ↦ by
      simpa only [CartanH1.norm_sq_eq] using
        cochain_coercive_complex hN (by omega : 2 * q < N) μ hunit hsc hinv α hα)
    (fun β hβ ↦ by
      have h := cochain_coercive_complex hN hq μ hunit hsc hinv β hβ
      have hnn : 0 ≤ ((q + 1).factorial : ℝ)⁻¹ * ∑ k, ∑ J,
          ‖lieDeriv ρ (symBasis ℂ N k).val (symBasis ℂ N k).tr
            (β.toAlt (symBasis ℂ N ∘ J))‖ ^ 2 :=
        mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
          (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hnn) hc₁.le).trans h)
    ω hclosed

end PaperLib.Algebra.KTheory.BorelRegulator.CartanH1Inversion

end
