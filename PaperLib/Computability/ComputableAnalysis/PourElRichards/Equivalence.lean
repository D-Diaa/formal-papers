/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.ComputableAnalysis.PourElRichards.Bounded
public import Mathlib.Analysis.Normed.Lp.lpSpace

import PaperLib.Computability.ComputableAnalysis.PourElRichards.Unbounded

/-!
# Four-Way Equivalence and Separation Witnesses for the Pour-El–Richards First Main Theorem

This module combines the bounded and unbounded halves of the Pour-El–Richards First Main Theorem
(`PaperLib.Computability.ComputableAnalysis.PourElRichards.Bounded` and `Unbounded`) into the full
four-way equivalence (`List.TFAE`) and pairwise equivalences characterizing when a closed linear
operator $T : X \to_{\mathrm{l.}} Y$ between computable real Banach spaces preserves computability,
together with positive and negative separation witnesses on $\mathbb{R}$ and
$\ell^\infty(\mathbb{N})$. All results in this module are proved unconditionally under standard
Lean axioms.

## Main results

- `PaperLib.Computability.ComputableAnalysis.pour_el_richards_tfae`: four-way `List.TFAE`
  equivalence between $(\delta_X, \delta_Y)$-computability of `T.toPFun`, computable-point
  preservation on `T.domain`, boundedness on `ratLinearSpan e`, and global domain
  $T.\mathrm{domain} = \top$ with a continuous linear representative $L : X \to_L[\mathbb{R}] Y$.
- `PaperLib.Computability.ComputableAnalysis.isComputableMap_toPFun_iff_isBoundedOnRatSpan`:
  pairwise equivalence between $(\delta_X, \delta_Y)$-computability of `T.toPFun` and boundedness
  on `ratLinearSpan e`.
- `PaperLib.Computability.ComputableAnalysis.forall_computablePoint_iff_isBoundedOnRatSpan`:
  pairwise equivalence between computable-point preservation on `T.domain` and boundedness on
  `ratLinearSpan e`.
- `PaperLib.Computability.ComputableAnalysis.exists_closed_isBoundedOnRatSpan_real`: positive
  non-vacuity witness on $\mathbb{R}$.
- `PaperLib.Computability.ComputableAnalysis.exists_closed_not_isBoundedOnRatSpan_lp`: negative
  non-tautology witness of an unbounded closed linear operator on $\ell^\infty(\mathbb{N})$.

## References

- M. B. Pour-El and J. I. Richards, *Computability in Analysis and Physics*, Perspectives in
  Mathematical Logic, Springer-Verlag, Berlin, 1989 (Chapter 3, First Main Theorem),
  doi:10.1007/978-3-662-21717-7.
- M. B. Pour-El and J. I. Richards, *Computability and Noncomputability in Classical Analysis*,
  Trans. Amer. Math. Soc. **275** (1983), 539–560, doi:10.1090/s0002-9947-1983-0682717-1.
- K. Weihrauch, *Computable Analysis: An Introduction*, Springer-Verlag, Berlin, 2000,
  ISBN 978-3-540-66817-6.

## Tags

computable analysis, Pour-El–Richards, closed linear operator, Banach space
-/

public section

open Computability
open Weihrauch
open scoped Topology

namespace PaperLib.Computability.ComputableAnalysis

/-! ### Full Four-Way Equivalence Corollary and Separation Witnesses -/

section EquivalenceAndWitnesses

/-- **Computability–Boundedness Equivalence for Closed Linear Operators
(Pour-El–Richards First Main Theorem)**:
for a closed linear operator $T : X \to_{\mathrm{l.}} Y$ between computable Banach spaces whose
domain contains an effective generating sequence $e$ such that $(T e_k)_{k \in \mathbb{N}}$ is a
computable sequence in $Y$, the following four assertions are equivalent (`List.TFAE`):
1. `T.toPFun` is `(banachCauchyRep he.dense, banachCauchyRep hf.dense)`-computable;
2. for every computable vector $x \in X$ with $hx : x \in T.\mathrm{domain}$, $T \langle x, hx
   \rangle$ is a computable vector in $Y$;
3. $T$ is bounded on `ratLinearSpan e` (`IsBoundedOnRatSpan e T hdom`);
4. $T.\mathrm{domain} = \top$ and there exists a continuous linear operator $L : X \to_L[\mathbb{R}]
   Y$ agreeing with $T$ on $T.\mathrm{domain}$. -/
theorem pour_el_richards_tfae
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {e : ℕ → X} {f : ℕ → Y}
    (he : IsEffectiveGeneratingSeq e) (hf : IsEffectiveGeneratingSeq f)
    {T : X →ₗ.[ℝ] Y} (hT_closed : T.IsClosed) (hdom : ∀ k : ℕ, e k ∈ T.domain)
    (hTe : IsComputableMap Representation.natRep (banachCauchyRep hf.dense)
      ((fun k : ℕ ↦ T ⟨e k, hdom k⟩) : ℕ →. Y)) :
    [IsComputableMap (banachCauchyRep he.dense) (banachCauchyRep hf.dense) T.toPFun,
      ∀ (x : X) (hx : x ∈ T.domain),
        (banachCauchyRep he.dense).IsComputablePoint x →
          (banachCauchyRep hf.dense).IsComputablePoint (T ⟨x, hx⟩),
      IsBoundedOnRatSpan e T hdom,
      T.domain = ⊤ ∧
        ∃ L : X →L[ℝ] Y, ∀ (x : X) (hx : x ∈ T.domain), L x = T ⟨x, hx⟩].TFAE := by
  tfae_have 1 → 2 := fun hcomp x hx hcx ↦
    hcomp.isComputablePoint_of_mem hcx (LinearPMap.mem_toPFun_iff.mpr ⟨hx, rfl⟩)
  tfae_have 2 → 3 := fun hpts ↦ by
    by_contra hunbdd
    obtain ⟨x, hx, hcx, hnot_cy⟩ := pour_el_richards_unbounded he hf hT_closed hdom hTe hunbdd
    exact hnot_cy (hpts x hx hcx)
  tfae_have 3 → 4 := fun hbdd ↦ by
    obtain ⟨hdom_top, ⟨L, ⟨hL_agree, _⟩, _⟩, -, -⟩ :=
      pour_el_richards_bounded he hf hT_closed hdom hTe hbdd
    exact ⟨hdom_top, L, hL_agree⟩
  tfae_have 4 → 3 := fun ⟨_, L, hL_agree⟩ ↦
    isBoundedOnRatSpan_iff.mpr ⟨‖L‖, norm_nonneg L, fun u hu ↦ by
      rw [← hL_agree u (ratSpanMemDomain hdom hu)]
      exact L.le_opNorm u⟩
  tfae_have 3 → 1 := fun hbdd ↦
    (pour_el_richards_bounded he hf hT_closed hdom hTe hbdd).2.2.1
  tfae_finish

/-- Pairwise equivalence: `T.toPFun` is computable iff `T` is bounded on `ratLinearSpan e`. -/
theorem isComputableMap_toPFun_iff_isBoundedOnRatSpan
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {e : ℕ → X} {f : ℕ → Y}
    (he : IsEffectiveGeneratingSeq e) (hf : IsEffectiveGeneratingSeq f)
    {T : X →ₗ.[ℝ] Y} (hT_closed : T.IsClosed) (hdom : ∀ k : ℕ, e k ∈ T.domain)
    (hTe : IsComputableMap Representation.natRep (banachCauchyRep hf.dense)
      ((fun k : ℕ ↦ T ⟨e k, hdom k⟩) : ℕ →. Y)) :
    IsComputableMap (banachCauchyRep he.dense) (banachCauchyRep hf.dense) T.toPFun ↔
      IsBoundedOnRatSpan e T hdom :=
  ⟨fun hcomp ↦ by
    by_contra hunbdd
    obtain ⟨x, hx, hcx, hnot_cy⟩ := pour_el_richards_unbounded he hf hT_closed hdom hTe hunbdd
    exact hnot_cy (hcomp.isComputablePoint_of_mem hcx
      (LinearPMap.mem_toPFun_iff.mpr ⟨hx, rfl⟩)),
    fun hbdd ↦ (pour_el_richards_bounded he hf hT_closed hdom hTe hbdd).2.2.1⟩

/-- Pairwise equivalence: `T` maps every computable vector in `T.domain` to a computable vector iff
`T` is bounded on `ratLinearSpan e`. -/
theorem forall_computablePoint_iff_isBoundedOnRatSpan
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {e : ℕ → X} {f : ℕ → Y}
    (he : IsEffectiveGeneratingSeq e) (hf : IsEffectiveGeneratingSeq f)
    {T : X →ₗ.[ℝ] Y} (hT_closed : T.IsClosed) (hdom : ∀ k : ℕ, e k ∈ T.domain)
    (hTe : IsComputableMap Representation.natRep (banachCauchyRep hf.dense)
      ((fun k : ℕ ↦ T ⟨e k, hdom k⟩) : ℕ →. Y)) :
    (∀ (x : X) (hx : x ∈ T.domain),
        (banachCauchyRep he.dense).IsComputablePoint x →
          (banachCauchyRep hf.dense).IsComputablePoint (T ⟨x, hx⟩)) ↔
      IsBoundedOnRatSpan e T hdom :=
  ⟨fun hpts ↦ by
    by_contra hunbdd
    obtain ⟨x, hx, hcx, hnot_cy⟩ := pour_el_richards_unbounded he hf hT_closed hdom hTe hunbdd
    exact hnot_cy (hpts x hx hcx),
    fun hbdd ↦ (pour_el_richards_bounded he hf hT_closed hdom hTe hbdd).2.2.2⟩

/-- Positive non-vacuity witness on $\mathbb{R}$: the identity operator `LinearMap.id.toPMap ⊤`
is a closed linear operator satisfying `IsBoundedOnRatSpan` for `fun _ ↦ (1 : ℝ)`. -/
theorem exists_closed_isBoundedOnRatSpan_real :
    ∃ (T : ℝ →ₗ.[ℝ] ℝ) (hdom : ∀ k : ℕ, (fun _ : ℕ ↦ (1 : ℝ)) k ∈ T.domain),
      T.IsClosed ∧ IsBoundedOnRatSpan (fun _ : ℕ ↦ (1 : ℝ)) T hdom := by
  let T : ℝ →ₗ.[ℝ] ℝ := (LinearMap.id : ℝ →ₗ[ℝ] ℝ).toPMap ⊤
  have hT_closed : T.IsClosed := by
    refine (T.isClosed_iff_seq).mpr fun x_seq hx x y htx hty ↦ ?_
    have heq : (fun n : ℕ ↦ T ⟨x_seq n, hx n⟩) = x_seq := funext fun _ ↦ rfl
    rw [heq] at hty
    exact ⟨Submodule.mem_top, tendsto_nhds_unique htx hty⟩
  refine ⟨T, fun _ ↦ Submodule.mem_top, hT_closed,
    isBoundedOnRatSpan_iff.mpr ⟨1, zero_le_one, fun u _ ↦ ?_⟩⟩
  rw [one_mul]
  exact le_rfl

private lemma tendsto_apply_of_tendsto_lp_top
    {u : ℕ → lp (fun _ : ℕ ↦ ℝ) ⊤} {z : lp (fun _ : ℕ ↦ ℝ) ⊤}
    (htu : Filter.Tendsto u Filter.atTop (𝓝 z)) (k : ℕ) :
    Filter.Tendsto (fun n : ℕ ↦ (u n : ℕ → ℝ) k) Filter.atTop (𝓝 ((z : ℕ → ℝ) k)) := by
  rw [Metric.tendsto_atTop] at htu ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := htu ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  have hdist := hN n hn
  rw [dist_eq_norm] at hdist ⊢
  exact (lp.norm_apply_le_norm ENNReal.top_ne_zero (u n - z) k).trans_lt hdist

private def natWeightedDomain : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) ⊤) where
  carrier := {x : lp (fun _ : ℕ ↦ ℝ) ⊤ | Memℓp (fun k : ℕ ↦ (k : ℝ) * (x : ℕ → ℝ) k) ⊤}
  zero_mem' := by
    have hz : (fun k : ℕ ↦ (k : ℝ) * ((0 : lp (fun _ : ℕ ↦ ℝ) ⊤) : ℕ → ℝ) k) =
        ((0 : lp (fun _ : ℕ ↦ ℝ) ⊤) : ℕ → ℝ) := by
      funext k
      simp only [lp.coeFn_zero, Pi.zero_apply, mul_zero]
    change Memℓp (fun k : ℕ ↦ (k : ℝ) * ((0 : lp (fun _ : ℕ ↦ ℝ) ⊤) : ℕ → ℝ) k) ⊤
    rw [hz]
    exact (0 : lp (fun _ : ℕ ↦ ℝ) ⊤).2
  add_mem' {x y} hx hy := by
    change Memℓp (fun k : ℕ ↦ (k : ℝ) * ((x + y : lp (fun _ : ℕ ↦ ℝ) ⊤) : ℕ → ℝ) k) ⊤
    have heq : (fun k : ℕ ↦ (k : ℝ) * ((x + y : lp (fun _ : ℕ ↦ ℝ) ⊤) : ℕ → ℝ) k) =
        (fun k : ℕ ↦ (k : ℝ) * (x : ℕ → ℝ) k) +
          fun k : ℕ ↦ (k : ℝ) * (y : ℕ → ℝ) k := by
      funext k
      change (k : ℝ) * ((x : ℕ → ℝ) k + (y : ℕ → ℝ) k) =
        (k : ℝ) * (x : ℕ → ℝ) k + (k : ℝ) * (y : ℕ → ℝ) k
      ring
    rw [heq]
    exact hx.add hy
  smul_mem' c x hx := by
    change Memℓp (fun k : ℕ ↦ (k : ℝ) * ((c • x : lp (fun _ : ℕ ↦ ℝ) ⊤) : ℕ → ℝ) k) ⊤
    have heq : (fun k : ℕ ↦ (k : ℝ) * ((c • x : lp (fun _ : ℕ ↦ ℝ) ⊤) : ℕ → ℝ) k) =
        c • fun k : ℕ ↦ (k : ℝ) * (x : ℕ → ℝ) k := by
      funext k
      change (k : ℝ) * (c * (x : ℕ → ℝ) k) = c * ((k : ℝ) * (x : ℕ → ℝ) k)
      ring
    rw [heq]
    exact hx.const_smul c

private def natWeightedDiagOp : lp (fun _ : ℕ ↦ ℝ) ⊤ →ₗ.[ℝ] lp (fun _ : ℕ ↦ ℝ) ⊤ where
  domain := natWeightedDomain
  toFun :=
    { toFun := fun x ↦ ⟨fun k : ℕ ↦ (k : ℝ) * (x.1 : ℕ → ℝ) k, x.2⟩
      map_add' := fun x y ↦ Subtype.ext (funext fun k ↦ by
        change (k : ℝ) * ((x.1 : ℕ → ℝ) k + (y.1 : ℕ → ℝ) k) =
          (k : ℝ) * (x.1 : ℕ → ℝ) k + (k : ℝ) * (y.1 : ℕ → ℝ) k
        ring)
      map_smul' := fun c x ↦ Subtype.ext (funext fun k ↦ by
        change (k : ℝ) * (c * (x.1 : ℕ → ℝ) k) = c * ((k : ℝ) * (x.1 : ℕ → ℝ) k)
        ring) }

private lemma natWeightedDiagOp_isClosed : natWeightedDiagOp.IsClosed := by
  refine (natWeightedDiagOp.isClosed_iff_seq).mpr fun x_seq hx x y htx hty ↦ ?_
  have hcoord : ∀ k : ℕ, (y : ℕ → ℝ) k = (k : ℝ) * (x : ℕ → ℝ) k := fun k ↦
    tendsto_nhds_unique (tendsto_apply_of_tendsto_lp_top hty k)
      ((tendsto_apply_of_tendsto_lp_top htx k).const_mul (k : ℝ))
  have hx_dom : x ∈ natWeightedDiagOp.domain := by
    change Memℓp (fun k : ℕ ↦ (k : ℝ) * (x : ℕ → ℝ) k) ⊤
    have heq : (fun k : ℕ ↦ (k : ℝ) * (x : ℕ → ℝ) k) = (y : ℕ → ℝ) :=
      funext fun k ↦ (hcoord k).symm
    rw [heq]
    exact y.2
  exact ⟨hx_dom, Subtype.ext (funext fun k ↦ (hcoord k).symm)⟩

/-- Negative non-tautology witness on $\ell^\infty(\mathbb{N})$: there exists a closed linear
operator `T` on the nontrivial Banach space `lp (fun _ : ℕ ↦ ℝ) ⊤` and a sequence `e` in
`T.domain` such that `T` is not bounded on `ratLinearSpan e`. -/
theorem exists_closed_not_isBoundedOnRatSpan_lp :
    ∃ (e : ℕ → lp (fun _ : ℕ ↦ ℝ) ⊤)
      (T : lp (fun _ : ℕ ↦ ℝ) ⊤ →ₗ.[ℝ] lp (fun _ : ℕ ↦ ℝ) ⊤)
      (hdom : ∀ k : ℕ, e k ∈ T.domain),
      Nontrivial (lp (fun _ : ℕ ↦ ℝ) ⊤) ∧
        T.IsClosed ∧ ¬ IsBoundedOnRatSpan e T hdom := by
  let X := lp (fun _ : ℕ ↦ ℝ) ⊤
  let e : ℕ → X := fun k ↦ lp.single (E := fun _ : ℕ ↦ ℝ) ⊤ k 1
  have hdom : ∀ k : ℕ, e k ∈ natWeightedDiagOp.domain := fun k ↦ by
    change Memℓp (fun j : ℕ ↦ (j : ℝ) * (e k : ℕ → ℝ) j) ⊤
    have heq : (fun j : ℕ ↦ (j : ℝ) * (e k : ℕ → ℝ) j) =
        (lp.single (E := fun _ : ℕ ↦ ℝ) ⊤ k (k : ℝ) : ℕ → ℝ) := by
      funext j
      simp only [e, lp.single_apply]
      by_cases hj : j = k
      · subst hj
        simp only [Pi.single_eq_same, mul_one]
      · simp only [Pi.single_eq_of_ne hj, mul_zero]
    rw [heq]
    exact (lp.single (E := fun _ : ℕ ↦ ℝ) ⊤ k (k : ℝ)).2
  have hnt : Nontrivial X := ⟨⟨0, e 0, fun h0 ↦ by
    have happ := congr_fun (congrArg Subtype.val h0) 0
    simp only [e, lp.coeFn_zero, Pi.zero_apply, lp.single_apply, Pi.single_eq_same,
      zero_ne_one] at happ⟩⟩
  refine ⟨e, natWeightedDiagOp, hdom, hnt, natWeightedDiagOp_isClosed,
    not_isBoundedOnRatSpan_iff.mpr fun M _ ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_gt M
  have hmem : e k ∈ ratLinearSpan e := apply_mem_ratLinearSpan e k
  refine ⟨e k, hmem, ?_⟩
  have he_norm : ‖e k‖ = 1 := by
    have h := lp.norm_single (E := fun _ : ℕ ↦ ℝ) (p := ⊤) ENNReal.zero_lt_top k (1 : ℝ)
    rwa [norm_one] at h
  have hle := lp.norm_apply_le_norm ENNReal.top_ne_zero
    (natWeightedDiagOp ⟨e k, ratSpanMemDomain hdom hmem⟩) k
  have happ : (natWeightedDiagOp ⟨e k, ratSpanMemDomain hdom hmem⟩ : ℕ → ℝ) k = (k : ℝ) := by
    change (k : ℝ) * (e k : ℕ → ℝ) k = (k : ℝ)
    simp only [e, lp.single_apply, Pi.single_eq_same, mul_one]
  rw [happ, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg k)] at hle
  rw [he_norm, mul_one]
  exact hk.trans_le hle

end EquivalenceAndWitnesses

end PaperLib.Computability.ComputableAnalysis
