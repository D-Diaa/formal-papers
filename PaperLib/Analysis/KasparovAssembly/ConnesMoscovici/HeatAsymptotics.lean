/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.KasparovAssembly.ConnesMoscovici.CyclicTrace

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Single-Step Heat-Kernel Commutator Taylor Asymptotics

Establishes the 1D integral Taylor remainder formula for sequences satisfying `F_j' = -F_{j+1}`,
defines the smooth differential-operator chain trace `diffOpChainTrace`, proves its boundary
fusing identity (`diffOpChainTrace_fuse_zero_head`) and differentiability (`hasDerivAt_nablaStep`),
and derives the single-step moving-heat-right Taylor expansion (`diffOpChainTrace_move_heat_right`)
with uniform `O((∑ τ)^{(N + 1 - d - s) / 2})` remainder.
-/

public section
noncomputable section

open Complex Filter Topology ContinuousLinearMap MeasureTheory PaperLib
open scoped InnerProductSpace BigOperators

namespace TauCeti
namespace ConnesMoscovici

section OneDimTaylor

/-- 1D integral Taylor expansion for a sequence `F : ℕ → ℝ → ℂ` satisfying `F_j'(w) = -F_{j+1}(w)`
on `(0, u)` and continuity on `[0, u]`. -/
theorem taylor_integral_remainder_of_hasDerivAt_neg {u : ℝ} (hu : 0 ≤ u)
    (F : ℕ → ℝ → ℂ) (N : ℕ)
    (hcont : ∀ j ≤ N + 1, ContinuousOn (F j) (Set.Icc 0 u))
    (hderiv : ∀ j ≤ N, ∀ w ∈ Set.Ioo (0 : ℝ) u, HasDerivAt (F j) (-F (j + 1) w) w) :
    F 0 u =
      (∑ j : Fin (N + 1),
        ((-1 : ℂ) ^ j.1 * ((u : ℂ) ^ j.1 / (j.1.factorial : ℂ))) * F j.1 0) +
      (-1 : ℂ) ^ (N + 1) *
        ∫ w in (0 : ℝ)..u, (((u - w : ℝ) : ℂ) ^ N / (N.factorial : ℂ)) * F (N + 1) w := by
  induction N with
  | zero =>
      have hint : IntervalIntegrable (fun w ↦ -F 1 w) volume 0 u :=
        ((hcont 1 le_rfl).neg).intervalIntegrable_of_Icc hu
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu
        (hcont 0 (Nat.zero_le 1)) (hderiv 0 le_rfl) hint
      rw [intervalIntegral.integral_neg] at hftc
      rw [Fin.sum_univ_one]
      simp only [Fin.val_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
      linear_combination -hftc
  | succ N ih =>
      have hprev := ih (fun j hj ↦ hcont j (by omega)) (fun j hj ↦ hderiv j (by omega))
      let G : ℝ → ℂ := fun w ↦
        -((((u - w : ℝ) : ℂ) ^ (N + 1) / ((N + 1).factorial : ℂ)) * F (N + 1) w)
      let G' : ℝ → ℂ := fun w ↦
        (((u - w : ℝ) : ℂ) ^ N / (N.factorial : ℂ)) * F (N + 1) w +
          (((u - w : ℝ) : ℂ) ^ (N + 1) / ((N + 1).factorial : ℂ)) * F (N + 2) w
      have hpoly1 : Continuous (fun w : ℝ ↦ (((u - w : ℝ) : ℂ) ^ N / (N.factorial : ℂ))) :=
        ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).pow N).div_const _
      have hpoly2 : Continuous (fun w : ℝ ↦
          (((u - w : ℝ) : ℂ) ^ (N + 1) / ((N + 1).factorial : ℂ))) :=
        ((Complex.continuous_ofReal.comp
          (continuous_const.sub continuous_id)).pow (N + 1)).div_const _
      have hG_cont : ContinuousOn G (Set.Icc 0 u) :=
        (hpoly2.continuousOn.mul (hcont (N + 1) (by omega))).neg
      have hG'_cont : ContinuousOn G' (Set.Icc 0 u) :=
        (hpoly1.continuousOn.mul (hcont (N + 1) (by omega))).add
          (hpoly2.continuousOn.mul (hcont (N + 2) le_rfl))
      have hG_deriv : ∀ w ∈ Set.Ioo (0 : ℝ) u, HasDerivAt G (G' w) w := fun w hw ↦ by
        have hsub : HasDerivAt (fun x : ℝ ↦ ((u - x : ℝ) : ℂ)) (-1 : ℂ) w := by
          have hr : HasDerivAt (fun x : ℝ ↦ u - x) (-1 : ℝ) w :=
            (hasDerivAt_id w).const_sub u
          simpa using hr.ofReal_comp
        have hpow : HasDerivAt (fun x : ℝ ↦ ((u - x : ℝ) : ℂ) ^ (N + 1))
            (((N + 1 : ℕ) : ℂ) * ((u - w : ℝ) : ℂ) ^ N * (-1 : ℂ)) w :=
          hsub.pow (N + 1)
        have hdiv : HasDerivAt
            (fun x : ℝ ↦ ((u - x : ℝ) : ℂ) ^ (N + 1) / ((N + 1).factorial : ℂ))
            (-(((u - w : ℝ) : ℂ) ^ N / (N.factorial : ℂ))) w := by
          have hd := hpow.div_const (((N + 1).factorial : ℂ))
          convert hd using 1
          rw [Nat.factorial_succ, Nat.cast_mul]
          have h1 : ((N + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
          have h2 : (N.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
          field_simp
        have hmul := (hdiv.mul (hderiv (N + 1) le_rfl w hw)).neg
        convert hmul using 1
        dsimp only [G']
        ring
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu hG_cont hG_deriv
        (hG'_cont.intervalIntegrable_of_Icc hu)
      have hG0 : G u - G 0 =
          ((u : ℂ) ^ (N + 1) / ((N + 1).factorial : ℂ)) * F (N + 1) 0 := by
        simp [G, zero_pow (Nat.succ_ne_zero N)]
      have hint1 : IntervalIntegrable
          (fun w ↦ (((u - w : ℝ) : ℂ) ^ N / (N.factorial : ℂ)) * F (N + 1) w) volume 0 u :=
        (hpoly1.continuousOn.mul (hcont (N + 1) (by omega))).intervalIntegrable_of_Icc hu
      have hint2 : IntervalIntegrable
          (fun w ↦ (((u - w : ℝ) : ℂ) ^ (N + 1) / ((N + 1).factorial : ℂ)) * F (N + 2) w)
          volume 0 u :=
        (hpoly2.continuousOn.mul (hcont (N + 2) le_rfl)).intervalIntegrable_of_Icc hu
      rw [hG0, intervalIntegral.integral_add hint1 hint2] at hftc
      rw [Fin.sum_univ_castSucc, hprev]
      simp only [Fin.val_castSucc, Fin.val_last]
      linear_combination (-1 : ℂ) ^ (N + 1) * hftc

end OneDimTaylor

section SingleStepPush

variable {A H : Type*} [NonUnitalNonAssocSemiring A] [Module ℂ A] [Star A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma hilbertBasis_ext {κ : Type*} (b : HilbertBasis κ ℂ H) {u v : H}
    (h : ∀ k : κ, ⟪b k, u⟫_ℂ = ⟪b k, v⟫_ℂ) : u = v :=
  b.repr.injective <| lp.ext <| funext fun k ↦ by
    rw [b.repr_apply_apply, b.repr_apply_apply, h k]

/-- Smooth differential-operator chain trace:
`∑_{j=0}^d cyclicChainTrace S b lam (Fin.cons (c j) Y) (Fin.cons j 0) τ`. -/
def diffOpChainTrace {κ : Type*} (S : SpectralTriple A H) (b : HilbertBasis κ ℂ H)
    (lam : κ → ℝ) {d m : ℕ} (c : Fin (d + 1) → (H →L[ℂ] H))
    (Y : Fin m → (H →L[ℂ] H)) (τ : Fin (m + 1) → ℝ) : ℂ :=
  ∑ j : Fin (d + 1), cyclicChainTrace S b lam (Fin.cons (c j) Y) (Fin.cons j.1 0) τ

theorem diffOpChainTrace_def {κ : Type*} (S : SpectralTriple A H) (b : HilbertBasis κ ℂ H)
    (lam : κ → ℝ) {d m : ℕ} (c : Fin (d + 1) → (H →L[ℂ] H))
    (Y : Fin m → (H →L[ℂ] H)) (τ : Fin (m + 1) → ℝ) :
    diffOpChainTrace S b lam c Y τ =
      ∑ j : Fin (d + 1), cyclicChainTrace S b lam (Fin.cons (c j) Y) (Fin.cons j.1 0) τ := by
  rw [diffOpChainTrace]

theorem diffOpChainTrace_zero_tail {κ : Type*} (S : SpectralTriple A H)
    (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ n, ∃ hn : b n ∈ S.dirac.domain, S.dirac ⟨b n, hn⟩ = (lam n : ℂ) • b n)
    (hfin : {k : κ | lam k = 0}.Finite) {s : ℝ} (hs : 0 ≤ s)
    (hsumm : Summable (fun k : κ ↦ if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s)))
    {d : ℕ} {c : Fin (d + 1) → (H →L[ℂ] H)}
    (hc : ∀ j, IsSmoothFor (PaperLib.SpectralTriple.absDirac S) (c j))
    (Y : Fin 0 → (H →L[ℂ] H)) {τ : Fin 1 → ℝ} (hτ : 0 < τ 0) :
    diffOpChainTrace S b lam c Y τ = hilbertTrace (diffOpHeat b lam d c (τ 0)) := by
  rw [diffOpChainTrace, diffOpHeat_def,
    hilbertTrace_sum Finset.univ fun j _ ↦
      isTraceClass_mul_left (c j) (isTraceClass_absDiracPowHeat b lam hfin hs hsumm j.1 hτ)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hX : ∀ i : Fin 1,
      IsSmoothFor (PaperLib.SpectralTriple.absDirac S)
        ((Fin.cons (c j) Y : Fin 1 → (H →L[ℂ] H)) i) := fun i ↦ by
    rw [Subsingleton.elim i 0, Fin.cons_zero]; exact hc j
  simpa using cyclicChainTrace_zero_dim S b lam heig hfin hs hsumm hX (Fin.cons j.1 0) hτ

theorem continuousOn_diffOpChainTrace {κ : Type*} (S : SpectralTriple A H)
    (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ n, ∃ hn : b n ∈ S.dirac.domain, S.dirac ⟨b n, hn⟩ = (lam n : ℂ) • b n)
    (hfin : {k : κ | lam k = 0}.Finite) {s : ℝ} (hs : 0 ≤ s)
    (hsumm : Summable (fun k : κ ↦ if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s)))
    {d m : ℕ} {c : Fin (d + 1) → (H →L[ℂ] H)}
    (hc : ∀ j, IsSmoothFor (PaperLib.SpectralTriple.absDirac S) (c j))
    {Y : Fin m → (H →L[ℂ] H)}
    (hY : ∀ i, IsSmoothFor (PaperLib.SpectralTriple.absDirac S) (Y i)) :
    ContinuousOn (fun τ : Fin (m + 1) → ℝ ↦ diffOpChainTrace S b lam c Y τ)
      {τ : Fin (m + 1) → ℝ | (∀ i, 0 ≤ τ i) ∧ 0 < ∑ i, τ i} := by
  refine continuousOn_finsetSum Finset.univ fun j _ ↦ ?_
  refine continuousOn_cyclicChainTrace S b lam heig hfin hs hsumm (fun i ↦ ?_) (Fin.cons j.1 0)
  cases i using Fin.cases with
  | zero => simpa using hc j
  | succ l => simpa using hY l

/-- Head binomial pushing at `τ 0 = 0`:
`X₀ |D|^{r₀} (B |D|^l) = ∑ C(r₀, p) (X₀ δ^{r₀ - p}(B)) |D|^{p + l}` inside `cyclicChainTrace`. -/
theorem cyclicChainTrace_push_head_pow {κ : Type*} (S : SpectralTriple A H)
    (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ n, ∃ hn : b n ∈ S.dirac.domain, S.dirac ⟨b n, hn⟩ = (lam n : ℂ) • b n)
    (hfin : {k : κ | lam k = 0}.Finite) {s : ℝ} (hs : 0 ≤ s)
    (hsumm : Summable (fun k : κ ↦ if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s)))
    {m : ℕ} {X₀ B : H →L[ℂ] H} (hX₀ : IsSmoothFor (PaperLib.SpectralTriple.absDirac S) X₀)
    (hB : IsSmoothFor (PaperLib.SpectralTriple.absDirac S) B) {Y : Fin m → (H →L[ℂ] H)}
    (hY : ∀ i, IsSmoothFor (PaperLib.SpectralTriple.absDirac S) (Y i)) (r₀ l : ℕ)
    {t₁ : ℝ} {τ_tail : Fin m → ℝ} (ht₁ : 0 ≤ t₁) (hτ_tail : ∀ i, 0 ≤ τ_tail i)
    (hsum : 0 < t₁ + ∑ i : Fin m, τ_tail i) :
    cyclicChainTrace S b lam (Fin.cons X₀ (Fin.cons B Y)) (Fin.cons r₀ (Fin.cons l 0))
        (Fin.cons 0 (Fin.cons t₁ τ_tail)) =
      ∑ p : Fin (r₀ + 1), (r₀.choose p.1 : ℂ) *
        cyclicChainTrace S b lam (Fin.cons (X₀ * smoothDerivIter S B (r₀ - p.1)) Y)
          (Fin.cons (p.1 + l) 0) (Fin.cons t₁ τ_tail) := by
  have hX_sm : ∀ i : Fin (m + 2),
      IsSmoothFor (PaperLib.SpectralTriple.absDirac S)
        ((Fin.cons X₀ (Fin.cons B Y) : Fin (m + 2) → (H →L[ℂ] H)) i) := by
    intro i; cases i using Fin.cases with
    | zero => simpa using hX₀
    | succ j => cases j using Fin.cases with
      | zero => simpa using hB
      | succ k => simpa using hY k
  have hτ_nn : ∀ i : Fin (m + 2),
      0 ≤ (Fin.cons (0 : ℝ) (Fin.cons t₁ τ_tail) : Fin (m + 2) → ℝ) i := by
    intro i; cases i using Fin.cases with
    | zero => simp
    | succ j => cases j using Fin.cases with
      | zero => simpa using ht₁
      | succ k => simpa using hτ_tail k
  have hsum_full : 0 < ∑ i : Fin (m + 2), Fin.cons (0 : ℝ) (Fin.cons t₁ τ_tail) i := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]; simpa using hsum
  have ht_lhs := tendsto_powHeatChain_cyclicChainTrace S b lam heig hfin hs hsumm hX_sm
    (Fin.cons r₀ (Fin.cons l 0)) hτ_nn hsum_full
  have ht_rhs_each : ∀ p : Fin (r₀ + 1),
      Tendsto (fun ε : ℝ ↦
          cyclicChainTrace S b lam (Fin.cons X₀ (Fin.cons (smoothDerivIter S B (r₀ - p.1)) Y))
            (Fin.cons 0 (Fin.cons (p.1 + l) 0))
            (fun i ↦ (Fin.cons (0 : ℝ) (Fin.cons t₁ τ_tail) : Fin (m + 2) → ℝ) i + ε))
        (𝓝[Set.Ioi (0 : ℝ)] 0)
        (𝓝 (cyclicChainTrace S b lam (Fin.cons (X₀ * smoothDerivIter S B (r₀ - p.1)) Y)
          (Fin.cons (p.1 + l) 0) (Fin.cons t₁ τ_tail))) := by
    intro p
    have hsm' : ∀ i : Fin (m + 2), IsSmoothFor (PaperLib.SpectralTriple.absDirac S)
        ((Fin.cons X₀ (Fin.cons (smoothDerivIter S B (r₀ - p.1)) Y) :
          Fin (m + 2) → (H →L[ℂ] H)) i) := fun i ↦ by
      cases i using Fin.cases with
      | zero => simpa using hX₀
      | succ j => cases j using Fin.cases with
        | zero => simpa using isSmoothFor_smoothDerivIter S hB (r₀ - p.1)
        | succ k => simpa using hY k
    have hlim := tendsto_powHeatChain_cyclicChainTrace S b lam heig hfin hs hsumm hsm'
      (Fin.cons 0 (Fin.cons (p.1 + l) 0)) hτ_nn hsum_full
    have hfuse := cyclicChainTrace_fuse_zero_head S b lam heig hfin hs hsumm hsm'
      (r := Fin.cons 0 (Fin.cons (p.1 + l) 0)) rfl hτ_nn rfl hsum_full
    have hup : Function.update
          (fun i : Fin (m + 1) ↦
            (Fin.cons X₀ (Fin.cons (smoothDerivIter S B (r₀ - p.1)) Y) :
              Fin (m + 2) → (H →L[ℂ] H)) i.succ)
          0 ((Fin.cons X₀ (Fin.cons (smoothDerivIter S B (r₀ - p.1)) Y) :
              Fin (m + 2) → (H →L[ℂ] H)) 0 *
            (Fin.cons X₀ (Fin.cons (smoothDerivIter S B (r₀ - p.1)) Y) :
              Fin (m + 2) → (H →L[ℂ] H)) 1) =
        (Fin.cons (X₀ * smoothDerivIter S B (r₀ - p.1)) Y : Fin (m + 1) → (H →L[ℂ] H)) := by
      ext i; cases i using Fin.cases with
      | zero => simp
      | succ k => simp
    rw [hup] at hfuse
    rw [hfuse] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hpos : ∀ i : Fin (m + 2),
        0 < (Fin.cons (0 : ℝ) (Fin.cons t₁ τ_tail) : Fin (m + 2) → ℝ) i + ε := fun i ↦ by
      linarith [hτ_nn i, Set.mem_Ioi.mp hε]
    exact (cyclicChainTrace_eq_powHeatChain S b lam heig hfin hs hsumm hsm' _ hpos).symm
  have ht_rhs := tendsto_finsetSum Finset.univ fun p _ ↦
    (tendsto_const_nhds (x := (r₀.choose p.1 : ℂ))).mul (ht_rhs_each p)
  have hev : (fun ε : ℝ ↦ hilbertTrace (powHeatChain b lam (Fin.cons X₀ (Fin.cons B Y))
        (Fin.cons r₀ (Fin.cons l 0))
        (fun i ↦ (Fin.cons (0 : ℝ) (Fin.cons t₁ τ_tail) : Fin (m + 2) → ℝ) i + ε))) =ᶠ[
      𝓝[Set.Ioi (0 : ℝ)] 0]
      fun ε : ℝ ↦ ∑ p : Fin (r₀ + 1), (r₀.choose p.1 : ℂ) *
        cyclicChainTrace S b lam (Fin.cons X₀ (Fin.cons (smoothDerivIter S B (r₀ - p.1)) Y))
          (Fin.cons 0 (Fin.cons (p.1 + l) 0))
          (fun i ↦ (Fin.cons (0 : ℝ) (Fin.cons t₁ τ_tail) : Fin (m + 2) → ℝ) i + ε) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hεp : 0 < ε := Set.mem_Ioi.mp hε
    have hpos : ∀ i : Fin (m + 2),
        0 < (Fin.cons (0 : ℝ) (Fin.cons t₁ τ_tail) : Fin (m + 2) → ℝ) i + ε := fun i ↦ by
      linarith [hτ_nn i]
    have ht1p : 0 < t₁ + ε := by linarith
    have hbin_op : absDiracPowHeat b lam r₀ ε * B * absDiracPowHeat b lam l (t₁ + ε) =
        ∑ p : Fin (r₀ + 1), (r₀.choose p.1 : ℂ) •
          (heatOp b lam ε * smoothDerivIter S B (r₀ - p.1) *
            absDiracPowHeat b lam (p.1 + l) (t₁ + ε)) := by
      ext x
      rw [sum_apply]
      have hy_sob : sobolevMem b lam (r₀ + l) (heatOp b lam (t₁ + ε) x) :=
        heatOp_mem_sobolevMem b lam (r₀ + l) ht1p x
      have h1 : (absDiracPowHeat b lam r₀ ε * B * absDiracPowHeat b lam l (t₁ + ε)) x =
          heatOp b lam ε (absDiracPowApply b lam r₀
            (B (absDiracPowApply b lam l (heatOp b lam (t₁ + ε) x)
              (sobolevMem_mono (Nat.le_add_left l r₀) hy_sob)))
            (sobolevMem_apply_of_isSmoothFor S b lam heig r₀ hB
              (sobolevMem_absDiracPowApply (m₁ := r₀) (m₂ := l) hy_sob))) := by
        rw [mul_apply_eq_comp, mul_apply_eq_comp,
          ← absDiracPowApply_heatOp b lam l ht1p x, ← absDiracPowApply_heatOp b lam r₀ hεp,
          absDiracPowApply_heatOp_comm b lam r₀ hεp.le]
      rw [h1, absDiracPowApply_smooth_binomial S b lam heig r₀ hB
        (sobolevMem_absDiracPowApply (m₁ := r₀) (m₂ := l) hy_sob), map_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [map_smul, smul_apply, mul_apply_eq_comp, mul_apply_eq_comp]
      congr 2
      rw [← absDiracPowApply_heatOp b lam (p.1 + l) ht1p x]
      congr 1
      refine hilbertBasis_ext b fun n ↦ ?_
      rw [inner_basis_absDiracPowApply, inner_basis_absDiracPowApply,
        inner_basis_absDiracPowApply, ← mul_assoc, ← Complex.ofReal_mul, ← pow_add]
    have hchain_eq : powHeatChain b lam (Fin.cons X₀ (Fin.cons B Y))
          (Fin.cons r₀ (Fin.cons l 0))
          (fun i ↦ (Fin.cons (0 : ℝ) (Fin.cons t₁ τ_tail) : Fin (m + 2) → ℝ) i + ε) =
        ∑ p : Fin (r₀ + 1), (r₀.choose p.1 : ℂ) •
          powHeatChain b lam (Fin.cons X₀ (Fin.cons (smoothDerivIter S B (r₀ - p.1)) Y))
            (Fin.cons 0 (Fin.cons (p.1 + l) 0))
            (fun i ↦ (Fin.cons (0 : ℝ) (Fin.cons t₁ τ_tail) : Fin (m + 2) → ℝ) i + ε) := by
      rw [powHeatChain_succ, powHeatChain_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, zero_add]
      rw [powHeatFactor_eq_absDiracPowHeat b lam r₀ hεp,
        powHeatFactor_eq_absDiracPowHeat b lam l ht1p]
      have hassoc : X₀ * absDiracPowHeat b lam r₀ ε *
            (B * absDiracPowHeat b lam l (t₁ + ε) *
              powHeatChain b lam Y 0 (fun i ↦ τ_tail i + ε)) =
          X₀ * (absDiracPowHeat b lam r₀ ε * B * absDiracPowHeat b lam l (t₁ + ε)) *
            powHeatChain b lam Y 0 (fun i ↦ τ_tail i + ε) := by
        simp only [mul_assoc]
      rw [hassoc, hbin_op, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [powHeatChain_succ, powHeatChain_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, zero_add]
      rw [powHeatFactor_eq_absDiracPowHeat b lam 0 hεp, absDiracPowHeat_zero_pow b lam hεp,
        powHeatFactor_eq_absDiracPowHeat b lam (p.1 + l) ht1p]
      simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
    rw [hchain_eq, hilbertTrace_sum Finset.univ fun p _ ↦ by
      refine isTraceClass_smul _ ?_
      rw [powHeatChain_succ]
      simp only [Fin.cons_zero, zero_add]
      rw [powHeatFactor_eq_absDiracPowHeat b lam 0 hεp]
      exact isTraceClass_mul_right
        (isTraceClass_mul_left _ (isTraceClass_absDiracPowHeat b lam hfin hs hsumm 0 hεp)) _]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hsm' : ∀ i : Fin (m + 2), IsSmoothFor (PaperLib.SpectralTriple.absDirac S)
        ((Fin.cons X₀ (Fin.cons (smoothDerivIter S B (r₀ - p.1)) Y) :
          Fin (m + 2) → (H →L[ℂ] H)) i) := fun i ↦ by
      cases i using Fin.cases with
      | zero => simpa using hX₀
      | succ j => cases j using Fin.cases with
        | zero => simpa using isSmoothFor_smoothDerivIter S hB (r₀ - p.1)
        | succ k => simpa using hY k
    rw [hilbertTrace_smul,
      cyclicChainTrace_eq_powHeatChain S b lam heig hfin hs hsumm hsm' _ hpos]
  exact tendsto_nhds_unique (ht_lhs.congr' hev) ht_rhs

/-- Fusing two differential operators at zero separating time produces `mulDiffOp`. -/
theorem diffOpChainTrace_fuse_zero_head {κ : Type*} (S : SpectralTriple A H)
    (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ n, ∃ hn : b n ∈ S.dirac.domain, S.dirac ⟨b n, hn⟩ = (lam n : ℂ) • b n)
    (hfin : {k : κ | lam k = 0}.Finite) {s : ℝ} (hs : 0 ≤ s)
    (hsumm : Summable (fun k : κ ↦ if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s)))
    {d₁ d₂ m : ℕ} {c₁ : Fin (d₁ + 1) → (H →L[ℂ] H)}
    (hc₁ : ∀ j, IsSmoothFor (PaperLib.SpectralTriple.absDirac S) (c₁ j))
    {c₂ : Fin (d₂ + 1) → (H →L[ℂ] H)}
    (hc₂ : ∀ j, IsSmoothFor (PaperLib.SpectralTriple.absDirac S) (c₂ j))
    {Y : Fin m → (H →L[ℂ] H)}
    (hY : ∀ i, IsSmoothFor (PaperLib.SpectralTriple.absDirac S) (Y i))
    {t₁ : ℝ} {τ_tail : Fin m → ℝ} (ht₁ : 0 ≤ t₁) (hτ_tail : ∀ i, 0 ≤ τ_tail i)
    (hsum : 0 < t₁ + ∑ i : Fin m, τ_tail i) :
    (∑ j₁ : Fin (d₁ + 1), ∑ j₂ : Fin (d₂ + 1),
      cyclicChainTrace S b lam (Fin.cons (c₁ j₁) (Fin.cons (c₂ j₂) Y))
        (Fin.cons j₁.1 (Fin.cons j₂.1 0)) (Fin.cons 0 (Fin.cons t₁ τ_tail))) =
      diffOpChainTrace S b lam (mulDiffOp S d₁ c₁ d₂ c₂) Y (Fin.cons t₁ τ_tail) := by
  have hτ_nn : ∀ i : Fin (m + 1), 0 ≤ (Fin.cons t₁ τ_tail : Fin (m + 1) → ℝ) i := fun i ↦ by
    cases i using Fin.cases with
    | zero => simpa using ht₁
    | succ k => simpa using hτ_tail k
  have hsum_red : 0 < ∑ i : Fin (m + 1), Fin.cons t₁ τ_tail i := by
    rw [Fin.sum_univ_succ]; simpa using hsum
  have hlin_sum : ∀ {ι : Type} (s_fin : Finset ι) (f : ι → (H →L[ℂ] H)),
      (∀ i ∈ s_fin, IsSmoothFor (PaperLib.SpectralTriple.absDirac S) (f i)) →
      ∀ r : ℕ,
        cyclicChainTrace S b lam (Fin.cons (∑ i ∈ s_fin, f i) Y) (Fin.cons r 0)
            (Fin.cons t₁ τ_tail) =
          ∑ i ∈ s_fin, cyclicChainTrace S b lam (Fin.cons (f i) Y) (Fin.cons r 0)
            (Fin.cons t₁ τ_tail) := by
    classical
    intro ι s_fin f hf r
    have hsm_sum : ∀ (t : Finset ι),
        (∀ i ∈ t, IsSmoothFor (PaperLib.SpectralTriple.absDirac S) (f i)) →
        IsSmoothFor (PaperLib.SpectralTriple.absDirac S) (∑ i ∈ t, f i) := by
      intro t
      induction t using Finset.induction_on with
      | empty =>
          intro _
          simpa using isSmoothFor_smul (0 : ℂ)
            (isSmoothFor_one (PaperLib.SpectralTriple.absDirac S))
      | insert a' t' ha' iht =>
          intro hft
          rw [Finset.sum_insert ha']
          exact isSmoothFor_add (hft a' (Finset.mem_insert_self a' t'))
            (iht fun i hi ↦ hft i (Finset.mem_insert_of_mem hi))
    have hupd : ∀ B : H →L[ℂ] H,
        (Fin.cons B Y : Fin (m + 1) → (H →L[ℂ] H)) =
          Function.update (Fin.cons (1 : H →L[ℂ] H) Y : Fin (m + 1) → (H →L[ℂ] H)) 0 B := by
      intro B; ext i; cases i using Fin.cases with
      | zero => simp
      | succ k => simp
    have h1Y : ∀ i : Fin (m + 1), IsSmoothFor (PaperLib.SpectralTriple.absDirac S)
        ((Fin.cons (1 : H →L[ℂ] H) Y : Fin (m + 1) → (H →L[ℂ] H)) i) := fun i ↦ by
      cases i using Fin.cases with
      | zero => simpa using isSmoothFor_one (PaperLib.SpectralTriple.absDirac S)
      | succ k => simpa using hY k
    induction s_fin using Finset.induction_on with
    | empty =>
        rw [Finset.sum_empty, Finset.sum_empty, hupd 0]
        exact cyclicChainTrace_update_zero S b lam heig hfin hs hsumm h1Y
          (Fin.cons r 0) hτ_nn hsum_red 0
    | insert a s_fin ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        have hsm_a : IsSmoothFor (PaperLib.SpectralTriple.absDirac S) (f a) :=
          hf a (Finset.mem_insert_self a s_fin)
        have hsm_rest : IsSmoothFor (PaperLib.SpectralTriple.absDirac S) (∑ i ∈ s_fin, f i) :=
          hsm_sum s_fin fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
        rw [hupd (f a + ∑ i ∈ s_fin, f i),
          cyclicChainTrace_update_add S b lam heig hfin hs hsumm h1Y
            (Fin.cons r 0) hτ_nn hsum_red 0 hsm_a hsm_rest,
          ← hupd (f a), ← hupd (∑ i ∈ s_fin, f i),
          ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]
  have hsm_term : ∀ (j₁ : Fin (d₁ + 1)) (j₂ : Fin (d₂ + 1)) (q : Fin (d₁ + d₂ + 1)),
      IsSmoothFor (PaperLib.SpectralTriple.absDirac S)
        (if j₂.1 ≤ q.1 ∧ q.1 - j₂.1 ≤ j₁.1 then
          (j₁.1.choose (q.1 - j₂.1) : ℂ) •
            (c₁ j₁ * smoothDerivIter S (c₂ j₂) (j₁.1 - (q.1 - j₂.1)))
        else 0) := fun j₁ j₂ q ↦ by
    split_ifs
    · exact isSmoothFor_smul _ (isSmoothFor_mul (hc₁ j₁) (isSmoothFor_smoothDerivIter S (hc₂ j₂) _))
    · simpa using isSmoothFor_smul (0 : ℂ) (isSmoothFor_one (PaperLib.SpectralTriple.absDirac S))
  have hsm_inner : ∀ (j₁ : Fin (d₁ + 1)) (q : Fin (d₁ + d₂ + 1)),
      IsSmoothFor (PaperLib.SpectralTriple.absDirac S) (∑ j₂ : Fin (d₂ + 1),
        if j₂.1 ≤ q.1 ∧ q.1 - j₂.1 ≤ j₁.1 then
          (j₁.1.choose (q.1 - j₂.1) : ℂ) •
            (c₁ j₁ * smoothDerivIter S (c₂ j₂) (j₁.1 - (q.1 - j₂.1)))
        else 0) := by
    intro j₁ q
    induction (Finset.univ : Finset (Fin (d₂ + 1))) using Finset.induction_on with
    | empty =>
        simpa using isSmoothFor_smul (0 : ℂ) (isSmoothFor_one (PaperLib.SpectralTriple.absDirac S))
    | insert a t ha iht =>
        rw [Finset.sum_insert ha]
        exact isSmoothFor_add (hsm_term j₁ a q) iht
  have hrhs : diffOpChainTrace S b lam (mulDiffOp S d₁ c₁ d₂ c₂) Y (Fin.cons t₁ τ_tail) =
      ∑ j₁ : Fin (d₁ + 1), ∑ j₂ : Fin (d₂ + 1), ∑ q : Fin (d₁ + d₂ + 1),
        if j₂.1 ≤ q.1 ∧ q.1 - j₂.1 ≤ j₁.1 then
          (j₁.1.choose (q.1 - j₂.1) : ℂ) *
            cyclicChainTrace S b lam
              (Fin.cons (c₁ j₁ * smoothDerivIter S (c₂ j₂) (j₁.1 - (q.1 - j₂.1))) Y)
              (Fin.cons q.1 0) (Fin.cons t₁ τ_tail)
        else 0 := by
    rw [diffOpChainTrace]
    have hupd : ∀ B : H →L[ℂ] H,
        (Fin.cons B Y : Fin (m + 1) → (H →L[ℂ] H)) =
          Function.update (Fin.cons (1 : H →L[ℂ] H) Y : Fin (m + 1) → (H →L[ℂ] H)) 0 B := by
      intro B; ext i; cases i using Fin.cases with
      | zero => simp
      | succ k => simp
    have h1Y : ∀ i : Fin (m + 1), IsSmoothFor (PaperLib.SpectralTriple.absDirac S)
        ((Fin.cons (1 : H →L[ℂ] H) Y : Fin (m + 1) → (H →L[ℂ] H)) i) := fun i ↦ by
      cases i using Fin.cases with
      | zero => simpa using isSmoothFor_one (PaperLib.SpectralTriple.absDirac S)
      | succ k => simpa using hY k
    have hstep : ∀ q : Fin (d₁ + d₂ + 1),
        cyclicChainTrace S b lam (Fin.cons (mulDiffOp S d₁ c₁ d₂ c₂ q) Y)
          (Fin.cons q.1 0) (Fin.cons t₁ τ_tail) =
        ∑ j₁ : Fin (d₁ + 1), ∑ j₂ : Fin (d₂ + 1),
          if j₂.1 ≤ q.1 ∧ q.1 - j₂.1 ≤ j₁.1 then
            (j₁.1.choose (q.1 - j₂.1) : ℂ) *
              cyclicChainTrace S b lam
                (Fin.cons (c₁ j₁ * smoothDerivIter S (c₂ j₂) (j₁.1 - (q.1 - j₂.1))) Y)
                (Fin.cons q.1 0) (Fin.cons t₁ τ_tail)
          else 0 := by
      intro q
      rw [mulDiffOp_def,
        hlin_sum (Finset.univ : Finset (Fin (d₁ + 1)))
          (fun j₁ ↦ ∑ j₂ : Fin (d₂ + 1),
            if j₂.1 ≤ q.1 ∧ q.1 - j₂.1 ≤ j₁.1 then
              (j₁.1.choose (q.1 - j₂.1) : ℂ) •
                (c₁ j₁ * smoothDerivIter S (c₂ j₂) (j₁.1 - (q.1 - j₂.1)))
            else 0)
          (fun j₁ _ ↦ hsm_inner j₁ q) q.1]
      refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
      rw [hlin_sum (Finset.univ : Finset (Fin (d₂ + 1)))
        (fun j₂ ↦ if j₂.1 ≤ q.1 ∧ q.1 - j₂.1 ≤ j₁.1 then
          (j₁.1.choose (q.1 - j₂.1) : ℂ) •
            (c₁ j₁ * smoothDerivIter S (c₂ j₂) (j₁.1 - (q.1 - j₂.1)))
          else 0)
        (fun j₂ _ ↦ hsm_term j₁ j₂ q) q.1]
      refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
      split_ifs with hcond
      · rw [hupd _, cyclicChainTrace_update_smul S b lam heig hfin hs hsumm h1Y
          (Fin.cons q.1 0) hτ_nn hsum_red 0 _
          (isSmoothFor_mul (hc₁ j₁) (isSmoothFor_smoothDerivIter S (hc₂ j₂) _)), ← hupd]
      · rw [hupd 0]
        exact cyclicChainTrace_update_zero S b lam heig hfin hs hsumm h1Y
          (Fin.cons q.1 0) hτ_nn hsum_red 0
    simp_rw [hstep]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [Finset.sum_comm]
  rw [hrhs]
  refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
  rw [cyclicChainTrace_push_head_pow S b lam heig hfin hs hsumm (hc₁ j₁) (hc₂ j₂) hY
    j₁.1 j₂.1 ht₁ hτ_tail hsum, ← Finset.sum_filter]
  refine Finset.sum_nbij'
    (fun p : Fin (j₁.1 + 1) ↦ (⟨p.1 + j₂.1, by omega⟩ : Fin (d₁ + d₂ + 1)))
    (fun q : Fin (d₁ + d₂ + 1) ↦ if h : q.1 - j₂.1 ≤ j₁.1 then
      ⟨q.1 - j₂.1, by omega⟩ else ⟨0, Nat.zero_lt_succ _⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro p _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  · intro q _; exact Finset.mem_univ _
  · intro p _; ext; dsimp only; split_ifs
    · simp
    · omega
  · intro q hq
    have hcond := (Finset.mem_filter.mp hq).2
    ext; dsimp only; split_ifs
    · simp [Nat.sub_add_cancel hcond.1]
    · omega
  · intro p _; simp

/-- Spectral identity for the heat-damped `∇`-derivative:
`e^{-t₁ D²} (∇^j(B) D² e^{-t₂ D²}) - (D² e^{-t₁ D²}) (∇^j(B) e^{-t₂ D²}) =`
`-e^{-t₁ D²} (∇^{j+1}(B) e^{-t₂ D²})`. -/
theorem heatOp_mul_nablaDiffOp_deriv_sub {κ : Type*} (S : SpectralTriple A H)
    (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ n, ∃ hn : b n ∈ S.dirac.domain, S.dirac ⟨b n, hn⟩ = (lam n : ℂ) • b n)
    {B : H →L[ℂ] H} (hB : IsSmoothFor (PaperLib.SpectralTriple.absDirac S) B) (j : ℕ) {t₁ t₂ : ℝ}
    (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) :
    heatOp b lam t₁ *
        (∑ l : Fin (j + 1), nablaDiffOp S B j l * absDiracPowHeat b lam (l.1 + 2) t₂) -
      absDiracPowHeat b lam 2 t₁ * diffOpHeat b lam j (nablaDiffOp S B j) t₂ =
      -(heatOp b lam t₁ * diffOpHeat b lam (j + 1) (nablaDiffOp S B (j + 1)) t₂) := by
  refine ext_on_hilbertBasis b fun n ↦ hilbertBasis_ext b fun m ↦ ?_
  obtain ⟨hnd_j, hval_j⟩ := nablaIter_apply_eq_evalDiffOp S b lam heig hB j
    (sobolevMem_basis b lam (2 * j) n)
  obtain ⟨hnd_j1, hval_j1⟩ := nablaIter_apply_eq_evalDiffOp S b lam heig hB (j + 1)
    (sobolevMem_basis b lam (2 * (j + 1)) n)
  set y : H := evalDiffOp b lam j (nablaDiffOp S B j) (b n) (sobolevMem_basis b lam j n)
  have hsum_apply :
      (∑ l : Fin (j + 1), nablaDiffOp S B j l * absDiracPowHeat b lam (l.1 + 2) t₂) (b n) =
        (((lam n ^ 2 : ℝ) * Real.exp (-t₂ * lam n ^ 2) : ℝ) : ℂ) • y := by
    rw [sum_apply, show y = evalDiffOp b lam j (nablaDiffOp S B j) (b n)
      (sobolevMem_basis b lam j n) from rfl, evalDiffOp_def, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [mul_apply_eq_comp, absDiracPowHeat_apply_basis b lam (l.1 + 2) ht₂ n,
      absDiracPowApply_basis b lam l.1 n _, map_smul, map_smul, smul_smul]
    congr 1
    rw [pow_add, sq_abs]
    push_cast; ring
  have hdiff_j : diffOpHeat b lam j (nablaDiffOp S B j) t₂ (b n) =
      (Real.exp (-t₂ * lam n ^ 2) : ℂ) • y :=
    diffOpHeat_apply_basis b lam j (nablaDiffOp S B j) ht₂ n
  have hdiff_j1 : diffOpHeat b lam (j + 1) (nablaDiffOp S B (j + 1)) t₂ (b n) =
      (Real.exp (-t₂ * lam n ^ 2) : ℂ) •
        PaperLib.SpectralTriple.nablaIter S (j + 1) ((B : H →ₗ[ℂ] H).toPMap ⊤) ⟨b n, hnd_j1⟩ := by
    rw [diffOpHeat_apply_basis b lam (j + 1) (nablaDiffOp S B (j + 1)) ht₂ n, hval_j1]
  have hy_sob2 : sobolevMem b lam 2 y := by
    simpa [y] using sobolevMem_evalDiffOp S b lam heig (nablaDiffOp_isSmooth S hB j) 2
      (sobolevMem_basis b lam (2 + j) n)
  have hy_lap : y ∈ (PaperLib.SpectralTriple.laplacian S).domain :=
    (mem_laplacian_domain_iff_sobolevMem_two S b lam heig y).mpr hy_sob2
  have hbn_lap : b n ∈ (PaperLib.SpectralTriple.laplacian S).domain :=
    (mem_laplacian_domain_iff_sobolevMem_two S b lam heig (b n)).mpr (sobolevMem_basis b lam 2 n)
  have hlap_bn :
      PaperLib.SpectralTriple.laplacian S ⟨b n, hbn_lap⟩ = ((lam n ^ 2 : ℝ) : ℂ) • b n := by
    rw [laplacian_eq_absDiracPowApply_two S b lam heig ⟨b n, hbn_lap⟩,
      absDiracPowApply_basis b lam 2 n _, sq_abs]
  have hbn_comp1 : b n ∈ (pmapMaxComp (PaperLib.SpectralTriple.laplacian S)
      (PaperLib.SpectralTriple.nablaIter S j ((B : H →ₗ[ℂ] H).toPMap ⊤))).domain :=
    mem_pmapMaxComp_domain.mpr ⟨hnd_j, by rwa [hval_j]⟩
  have hbn_comp2 : b n ∈ (pmapMaxComp
      (PaperLib.SpectralTriple.nablaIter S j ((B : H →ₗ[ℂ] H).toPMap ⊤))
      (PaperLib.SpectralTriple.laplacian S)).domain :=
    mem_pmapMaxComp_domain.mpr ⟨hbn_lap, by
      rw [hlap_bn]
      exact (PaperLib.SpectralTriple.nablaIter S j ((B : H →ₗ[ℂ] H).toPMap ⊤)).domain.smul_mem
        _ hnd_j⟩
  have hnabla_val :
      PaperLib.SpectralTriple.nablaIter S (j + 1) ((B : H →ₗ[ℂ] H).toPMap ⊤) ⟨b n, hnd_j1⟩ =
        PaperLib.SpectralTriple.laplacian S ⟨y, hy_lap⟩ - ((lam n ^ 2 : ℝ) : ℂ) • y := by
    have hsub_eq : PaperLib.SpectralTriple.nablaIter S (j + 1) ((B : H →ₗ[ℂ] H).toPMap ⊤) =
        pmapMaxComp (PaperLib.SpectralTriple.laplacian S)
            (PaperLib.SpectralTriple.nablaIter S j ((B : H →ₗ[ℂ] H).toPMap ⊤)) -
          pmapMaxComp (PaperLib.SpectralTriple.nablaIter S j ((B : H →ₗ[ℂ] H).toPMap ⊤))
            (PaperLib.SpectralTriple.laplacian S) := by
      rw [PaperLib.SpectralTriple.nablaIter_succ, PaperLib.SpectralTriple.nablaOp_def]
    have hpmap : ∀ {T₁ T₂ : H →ₗ.[ℂ] H}, T₁ = T₂ →
        ∀ {x : T₁.domain} {y : T₂.domain}, (x : H) = y → T₁ x = T₂ y := by
      rintro T₁ _ rfl x y hxy; congr 1; exact Subtype.ext hxy
    have heq :
        PaperLib.SpectralTriple.nablaIter S (j + 1) ((B : H →ₗ[ℂ] H).toPMap ⊤) ⟨b n, hnd_j1⟩ =
          pmapMaxComp (PaperLib.SpectralTriple.laplacian S)
              (PaperLib.SpectralTriple.nablaIter S j ((B : H →ₗ[ℂ] H).toPMap ⊤))
              ⟨b n, hbn_comp1⟩ -
            pmapMaxComp (PaperLib.SpectralTriple.nablaIter S j ((B : H →ₗ[ℂ] H).toPMap ⊤))
              (PaperLib.SpectralTriple.laplacian S) ⟨b n, hbn_comp2⟩ :=
      hpmap hsub_eq (y := ⟨b n, ⟨hbn_comp1, hbn_comp2⟩⟩) rfl
    rw [heq, pmapMaxComp_apply hnd_j (by rwa [hval_j]),
      pmapMaxComp_apply hbn_lap (by
        rw [hlap_bn]
        exact (PaperLib.SpectralTriple.nablaIter S j ((B : H →ₗ[ℂ] H).toPMap ⊤)).domain.smul_mem
          _ hnd_j)]
    congr 1
    · congr 1; exact Subtype.ext hval_j
    · have hsm : PaperLib.SpectralTriple.nablaIter S j ((B : H →ₗ[ℂ] H).toPMap ⊤)
          ⟨PaperLib.SpectralTriple.laplacian S ⟨b n, hbn_lap⟩, by
            rw [hlap_bn]
            exact (PaperLib.SpectralTriple.nablaIter S j
              ((B : H →ₗ[ℂ] H).toPMap ⊤)).domain.smul_mem _ hnd_j⟩ =
          ((lam n ^ 2 : ℝ) : ℂ) •
            PaperLib.SpectralTriple.nablaIter S j ((B : H →ₗ[ℂ] H).toPMap ⊤) ⟨b n, hnd_j⟩ := by
        have hsub : (⟨PaperLib.SpectralTriple.laplacian S ⟨b n, hbn_lap⟩, by
              rw [hlap_bn]
              exact (PaperLib.SpectralTriple.nablaIter S j
                ((B : H →ₗ[ℂ] H).toPMap ⊤)).domain.smul_mem _ hnd_j⟩ :
              (PaperLib.SpectralTriple.nablaIter S j ((B : H →ₗ[ℂ] H).toPMap ⊤)).domain) =
            ((lam n ^ 2 : ℝ) : ℂ) • ⟨b n, hnd_j⟩ := Subtype.ext hlap_bn
        rw [hsub, LinearPMap.map_smul]
      rw [hsm, hval_j]
  have hinner_lap : ⟪b m, PaperLib.SpectralTriple.laplacian S ⟨y, hy_lap⟩⟫_ℂ =
      ((lam m ^ 2 : ℝ) : ℂ) * ⟪b m, y⟫_ℂ := by
    rw [laplacian_eq_absDiracPowApply_two S b lam heig ⟨y, hy_lap⟩,
      inner_basis_absDiracPowApply, sq_abs]
  simp only [sub_apply, neg_apply, mul_apply_eq_comp, hsum_apply, hdiff_j, hdiff_j1, hnabla_val,
    map_smul, map_sub, inner_sub_right, inner_neg_right, inner_smul_right,
    inner_basis_heatOp b lam ht₁.le, inner_basis_absDiracPowHeat b lam 2 ht₁, hinner_lap, sq_abs]
  push_cast; ring

private lemma heatOp_zero_eq_one {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ) :
    heatOp b lam 0 = 1 := by
  refine ext_on_hilbertBasis b fun n ↦ ?_
  rw [heatOp_apply_basis b lam le_rfl n]
  simp

private lemma powHeatChain_zero_deg_snoc_zero {κ : Type*} (b : HilbertBasis κ ℂ H)
    (lam : κ → ℝ) :
    ∀ {n : ℕ} (Z : Fin (n + 1) → (H →L[ℂ] H)) (s_r : Fin (n + 1) → ℕ)
      (u_t : Fin (n + 1) → ℝ),
      s_r (Fin.last n) = 0 → u_t (Fin.last n) = 0 →
      (∀ i : Fin n, s_r i.castSucc = 0) → (∀ i : Fin n, 0 ≤ u_t i.castSucc) →
      powHeatChain b lam Z s_r u_t =
        chainOp b lam (fun i : Fin n ↦ Z i.castSucc) (fun i : Fin n ↦ u_t i.castSucc) *
          Z (Fin.last n)
  | 0, Z, s_r, u_t, hs0, hu0, _, _ => by
      rw [Fin.last_zero] at hs0 hu0 ⊢
      rw [powHeatChain_succ, powHeatChain_zero, mul_one, hs0, hu0, powHeatFactor_zero_zero,
        mul_one, chainOp_zero, one_mul]
  | n + 1, Z, s_r, u_t, hs0, hu0, hsc, hunn => by
      rw [powHeatChain_succ, chainOp_succ]
      have hsr0 : s_r 0 = 0 := hsc 0
      have hu0_nn : 0 ≤ u_t 0 := hunn 0
      have hf0 : powHeatFactor b lam (s_r 0) (u_t 0) = heatOp b lam (u_t 0) := by
        rw [hsr0]
        rcases lt_or_eq_of_le hu0_nn with hpos | heq
        · rw [powHeatFactor_eq_absDiracPowHeat b lam 0 hpos, absDiracPowHeat_zero_pow b lam hpos]
        · rw [← heq, powHeatFactor_zero_zero, heatOp_zero_eq_one]
      rw [hf0, Fin.castSucc_zero, mul_assoc (Z 0 * heatOp b lam (u_t 0))]
      congr 1
      simpa only [Fin.castSucc_succ, Fin.succ_last] using
        powHeatChain_zero_deg_snoc_zero b lam (fun i ↦ Z i.succ) (fun i ↦ s_r i.succ)
          (fun i ↦ u_t i.succ) (by simpa [Fin.succ_last] using hs0)
          (by simpa [Fin.succ_last] using hu0)
          (fun i ↦ by simpa [Fin.castSucc_succ] using hsc i.succ)
          (fun i ↦ by simpa [Fin.castSucc_succ] using hunn i.succ)

/-- Differentiability of `w ↦ ∑ j₁, ∑ l, cyclicChainTrace ... (w, u - w + v, τ_tail)` on
`(0, u)`. -/
theorem hasDerivAt_nablaStep {κ : Type*} (S : SpectralTriple A H) (b : HilbertBasis κ ℂ H)
    (lam : κ → ℝ)
    (heig : ∀ n, ∃ hn : b n ∈ S.dirac.domain, S.dirac ⟨b n, hn⟩ = (lam n : ℂ) • b n)
    (hfin : {k : κ | lam k = 0}.Finite) {s : ℝ} (hs : 0 ≤ s)
    (hsumm : Summable (fun k : κ ↦ if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s)))
    {d m : ℕ} {c : Fin (d + 1) → (H →L[ℂ] H)}
    (hc : ∀ j₁, IsSmoothFor (PaperLib.SpectralTriple.absDirac S) (c j₁))
    {B : H →L[ℂ] H} (hB : IsSmoothFor (PaperLib.SpectralTriple.absDirac S) B)
    {Y : Fin m → (H →L[ℂ] H)}
    (hY : ∀ i, IsSmoothFor (PaperLib.SpectralTriple.absDirac S) (Y i))
    {u v : ℝ} {τ_tail : Fin m → ℝ} (hv : 0 ≤ v) (hτ_tail : ∀ i, 0 ≤ τ_tail i)
    (j : ℕ) {w₀ : ℝ} (hw₀ : w₀ ∈ Set.Ioo (0 : ℝ) u) :
    HasDerivAt
      (fun w : ℝ ↦ ∑ j₁ : Fin (d + 1), ∑ l : Fin (j + 1),
        cyclicChainTrace S b lam (Fin.cons (c j₁) (Fin.cons (nablaDiffOp S B j l) Y))
          (Fin.cons j₁.1 (Fin.cons l.1 0)) (Fin.cons w (Fin.cons (u - w + v) τ_tail)))
      (-(∑ j₁ : Fin (d + 1), ∑ l : Fin (j + 2),
        cyclicChainTrace S b lam (Fin.cons (c j₁) (Fin.cons (nablaDiffOp S B (j + 1) l) Y))
          (Fin.cons j₁.1 (Fin.cons l.1 0)) (Fin.cons w₀ (Fin.cons (u - w₀ + v) τ_tail)))) w₀ := by
  rw [← Finset.sum_neg_distrib]
  refine HasDerivAt.fun_sum fun j₁ _ ↦ ?_
  have hw₀_pos : 0 < w₀ := hw₀.1
  have ht₂_pos : 0 < u - w₀ + v := by linarith [hw₀.2]
  let ε : ℝ := w₀ / 2
  have hε_pos : 0 < ε := by positivity
  let M : H →L[ℂ] H := chainOp b lam Y τ_tail * c j₁
  have hrepr : ∀ (q : ℕ) {w : ℝ}, 0 < w → 0 < u - w + v →
      (∑ l : Fin (q + 1),
        cyclicChainTrace S b lam (Fin.cons (c j₁) (Fin.cons (nablaDiffOp S B q l) Y))
          (Fin.cons j₁.1 (Fin.cons l.1 0)) (Fin.cons w (Fin.cons (u - w + v) τ_tail))) =
        hilbertTrace (diffOpHeat b lam q (nablaDiffOp S B q) (u - w + v) * M *
          absDiracPowHeat b lam j₁.1 w) := by
    intro q w hw hwu
    rw [diffOpHeat_def, Finset.sum_mul, Finset.sum_mul,
      hilbertTrace_sum Finset.univ fun l _ ↦ isTraceClass_mul_left _
        (isTraceClass_absDiracPowHeat b lam hfin hs hsumm j₁.1 hw)]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hsm : ∀ i : Fin (m + 2), IsSmoothFor (PaperLib.SpectralTriple.absDirac S)
        ((Fin.cons (c j₁) (Fin.cons (nablaDiffOp S B q l) Y) : Fin (m + 2) → (H →L[ℂ] H)) i) :=
      fun i ↦ by
        cases i using Fin.cases with
        | zero => simpa using hc j₁
        | succ k => cases k using Fin.cases with
          | zero => simpa using nablaDiffOp_isSmooth S hB q l
          | succ r => simpa using hY r
    have hτ_nn : ∀ i : Fin (m + 2),
        0 ≤ (Fin.cons w (Fin.cons (u - w + v) τ_tail) : Fin (m + 2) → ℝ) i := fun i ↦ by
      cases i using Fin.cases with
      | zero => simpa using hw.le
      | succ k => cases k using Fin.cases with
        | zero => simpa using hwu.le
        | succ r => simpa using hτ_tail r
    have hrot_last : (finRotate (m + 2) ^ 1 : Equiv.Perm (Fin (m + 2))) (Fin.last (m + 1)) = 0 := by
      simp [pow_one]
    have hrot_cast : ∀ i : Fin (m + 1),
        (finRotate (m + 2) ^ 1 : Equiv.Perm (Fin (m + 2))) i.castSucc = i.succ := fun i ↦ by
      rw [pow_one]
      apply Fin.ext
      rw [coe_finRotate_of_ne_last (Fin.castSucc_ne_last i)]
      simp
    rw [cyclicChainTrace_eq_cyclicPushOp_rot S b lam heig hfin hs hsumm hsm
      (Fin.cons j₁.1 (Fin.cons l.1 0)) hτ_nn 1 (by simpa [hrot_last] using hw)]
    let rot : Equiv.Perm (Fin (m + 2)) := finRotate (m + 2) ^ 1
    let Xr : Fin (m + 2) → (H →L[ℂ] H) :=
      fun i ↦ (Fin.cons (c j₁) (Fin.cons (nablaDiffOp S B q l) Y) :
        Fin (m + 2) → (H →L[ℂ] H)) (rot i)
    let rr : Fin (m + 2) → ℕ :=
      fun i ↦ (Fin.cons j₁.1 (Fin.cons l.1 0) : Fin (m + 2) → ℕ) (rot i)
    let τr : Fin (m + 2) → ℝ :=
      fun i ↦ (Fin.cons w (Fin.cons (u - w + v) τ_tail) : Fin (m + 2) → ℝ) (rot i)
    have hcond : ∀ i : Fin (m + 2),
        0 ≤ Function.update τr (Fin.last (m + 1)) 0 i ∧
          (Function.update rr (Fin.last (m + 1)) 0 i = 0 ∨
            0 < Function.update τr (Fin.last (m + 1)) 0 i) := by
      intro i
      by_cases hi : i = Fin.last (m + 1)
      · subst hi; simp
      · rw [Function.update_of_ne hi, Function.update_of_ne hi]
        refine ⟨hτ_nn (rot i), ?_⟩
        have hrot_ne0 : rot i ≠ 0 := fun h0 ↦ hi (rot.injective (h0.trans hrot_last.symm))
        cases hri : rot i using Fin.cases with
        | zero => exact absurd hri hrot_ne0
        | succ k => cases k using Fin.cases with
          | zero => right; dsimp only [τr]; rw [hri]; simpa using hwu
          | succ r => left; dsimp only [rr]; rw [hri]; simp
    have hpush := powHeatChain_mul_absDiracPowHeat_eq_pushAll S b lam heig
      (fun i ↦ hsm (rot i)) hcond (rr (Fin.last (m + 1))) (by simpa [τr, hrot_last] using hw)
    have hrr_last : rr (Fin.last (m + 1)) = j₁.1 := by simp [rr, rot]
    have hτr_last : τr (Fin.last (m + 1)) = w := by simp [τr, rot]
    rw [cyclicPushOp_def]
    change hilbertTrace (pushAllAbsDiracOp S b lam Xr
        (Function.update rr (Fin.last (m + 1)) 0) 0
        (Function.update τr (Fin.last (m + 1)) 0)
        (rr (Fin.last (m + 1))) (τr (Fin.last (m + 1)))) = _
    rw [hτr_last, ← hpush, hrr_last]
    congr 1
    rw [powHeatChain_succ]
    have h0ne : (0 : Fin (m + 2)) ≠ Fin.last (m + 1) := (Fin.succ_ne_zero (Fin.last m)).symm
    have hrot0 : rot 0 = 1 := hrot_cast 0
    have hXr0 : Xr 0 = nablaDiffOp S B q l := by simp [Xr, hrot0]
    have hrr0 : Function.update rr (Fin.last (m + 1)) 0 0 = l.1 := by
      rw [Function.update_of_ne h0ne]; simp [rr, hrot0]
    have hτr0 : Function.update τr (Fin.last (m + 1)) 0 0 = u - w + v := by
      rw [Function.update_of_ne h0ne]; simp [τr, hrot0]
    change (Xr 0 * powHeatFactor b lam (Function.update rr (Fin.last (m + 1)) 0 0)
          (Function.update τr (Fin.last (m + 1)) 0 0) *
        powHeatChain b lam (fun i ↦ Xr i.succ)
          (fun i ↦ Function.update rr (Fin.last (m + 1)) 0 i.succ)
          (fun i ↦ Function.update τr (Fin.last (m + 1)) 0 i.succ)) * _ = _
    rw [hXr0, hrr0, hτr0, powHeatFactor_eq_absDiracPowHeat b lam l.1 hwu]
    have htail_eq := powHeatChain_zero_deg_snoc_zero b lam (fun i : Fin (m + 1) ↦ Xr i.succ)
      (fun i : Fin (m + 1) ↦ Function.update rr (Fin.last (m + 1)) 0 i.succ)
      (fun i : Fin (m + 1) ↦ Function.update τr (Fin.last (m + 1)) 0 i.succ)
      (by simp [Fin.succ_last]) (by simp [Fin.succ_last])
      (fun i : Fin m ↦ by
        have hne : i.castSucc.succ ≠ Fin.last (m + 1) := by
          rw [← Fin.succ_last]; exact (Fin.succ_injective _).ne (Fin.castSucc_ne_last i)
        rw [Function.update_of_ne hne]
        have hrc : rot i.castSucc.succ = i.succ.succ := by
          rw [show i.castSucc.succ = i.succ.castSucc from rfl]
          exact hrot_cast i.succ
        simp [rr, hrc])
      (fun i : Fin m ↦ by
        have hne : i.castSucc.succ ≠ Fin.last (m + 1) := by
          rw [← Fin.succ_last]; exact (Fin.succ_injective _).ne (Fin.castSucc_ne_last i)
        rw [Function.update_of_ne hne]
        have hrc : rot i.castSucc.succ = i.succ.succ := by
          rw [show i.castSucc.succ = i.succ.castSucc from rfl]
          exact hrot_cast i.succ
        simp [τr, hrc, hτ_tail i])
    rw [htail_eq]
    have hZ_eq : (fun i : Fin m ↦ Xr i.castSucc.succ) = Y := funext fun i ↦ by
      have hrc : rot i.castSucc.succ = i.succ.succ := by
        rw [show i.castSucc.succ = i.succ.castSucc from rfl]; exact hrot_cast i.succ
      simp [Xr, hrc]
    have hu_eq : (fun i : Fin m ↦
        Function.update τr (Fin.last (m + 1)) 0 i.castSucc.succ) = τ_tail := funext fun i ↦ by
      have hne : i.castSucc.succ ≠ Fin.last (m + 1) := by
        rw [← Fin.succ_last]; exact (Fin.succ_injective _).ne (Fin.castSucc_ne_last i)
      rw [Function.update_of_ne hne]
      have hrc : rot i.castSucc.succ = i.succ.succ := by
        rw [show i.castSucc.succ = i.succ.castSucc from rfl]; exact hrot_cast i.succ
      simp [τr, hrc]
    have hXlast : Xr (Fin.last m).succ = c j₁ := by
      rw [Fin.succ_last]; simp [Xr, rot]
    rw [hZ_eq, hu_eq, hXlast, mul_assoc]
  let Φ : (H →L[ℂ] H) →L[ℝ] ℂ :=
    (traceAbsDiracPowHeatCLM b lam hfin hs hsumm 0 hε_pos).restrictScalars ℝ
  let g : ℝ → H →L[ℂ] H := fun w ↦
    diffOpHeat b lam j (nablaDiffOp S B j) (u - w + v) * M *
      absDiracPowHeat b lam j₁.1 (w - ε)
  have h1_deriv : HasDerivAt (fun w : ℝ ↦ diffOpHeat b lam j (nablaDiffOp S B j) (u - w + v))
      (∑ l : Fin (j + 1), nablaDiffOp S B j l * absDiracPowHeat b lam (l.1 + 2) (u - w₀ + v))
      w₀ := by
    have hlin : HasDerivAt (fun w : ℝ ↦ u - w + v) (-1 : ℝ) w₀ :=
      ((hasDerivAt_id w₀).const_sub u).add_const v
    have hcomp := (hasDerivAt_diffOpHeat b lam j (nablaDiffOp S B j) ht₂_pos).scomp w₀ hlin
    simpa only [Function.comp_def, neg_smul, one_smul, neg_neg] using hcomp
  have h2_deriv : HasDerivAt (fun w : ℝ ↦ absDiracPowHeat b lam j₁.1 (w - ε))
      (-absDiracPowHeat b lam (j₁.1 + 2) (w₀ - ε)) w₀ := by
    have hlin : HasDerivAt (fun w : ℝ ↦ w - ε) (1 : ℝ) w₀ :=
      (hasDerivAt_id w₀).sub_const ε
    have hwe : 0 < w₀ - ε := by dsimp [ε]; linarith
    have hcomp := (hasDerivAt_absDiracPowHeat b lam j₁.1 hwe).scomp w₀ hlin
    simpa only [Function.comp_def, one_smul] using hcomp
  have hg_deriv : HasDerivAt g
      ((∑ l : Fin (j + 1), nablaDiffOp S B j l * absDiracPowHeat b lam (l.1 + 2) (u - w₀ + v)) *
          M * absDiracPowHeat b lam j₁.1 (w₀ - ε) +
        diffOpHeat b lam j (nablaDiffOp S B j) (u - w₀ + v) * M *
          (-absDiracPowHeat b lam (j₁.1 + 2) (w₀ - ε))) w₀ := by
    have hM := h1_deriv.mul_const M
    exact hM.mul h2_deriv
  have hΦg : HasDerivAt (fun w ↦ Φ (g w))
      (Φ ((∑ l : Fin (j + 1), nablaDiffOp S B j l *
            absDiracPowHeat b lam (l.1 + 2) (u - w₀ + v)) * M *
            absDiracPowHeat b lam j₁.1 (w₀ - ε) +
          diffOpHeat b lam j (nablaDiffOp S B j) (u - w₀ + v) * M *
            (-absDiracPowHeat b lam (j₁.1 + 2) (w₀ - ε)))) w₀ :=
    Φ.hasFDerivAt.comp_hasDerivAt w₀ hg_deriv
  have hev_eq : (fun w : ℝ ↦ ∑ l : Fin (j + 1),
        cyclicChainTrace S b lam (Fin.cons (c j₁) (Fin.cons (nablaDiffOp S B j l) Y))
          (Fin.cons j₁.1 (Fin.cons l.1 0)) (Fin.cons w (Fin.cons (u - w + v) τ_tail))) =ᶠ[𝓝 w₀]
      fun w ↦ Φ (g w) := by
    have hmem : Set.Ioo ε (u + v) ∈ 𝓝 w₀ :=
      Ioo_mem_nhds (by dsimp [ε]; linarith) (by linarith [hw₀.2])
    filter_upwards [hmem] with w hw
    have hw_pos : 0 < w := lt_trans hε_pos hw.1
    have hwu_pos : 0 < u - w + v := by linarith [hw.2]
    have hwe_pos : 0 < w - ε := by linarith [hw.1]
    rw [hrepr j hw_pos hwu_pos]
    simp only [Φ, ContinuousLinearMap.coe_restrictScalars', traceAbsDiracPowHeatCLM_apply]
    dsimp only [g]
    rw [absDiracPowHeat_zero_pow b lam hε_pos,
      mul_assoc (diffOpHeat b lam j (nablaDiffOp S B j) (u - w + v) * M),
      absDiracPowHeat_mul_heatOp b lam j₁.1 hwe_pos hε_pos.le, sub_add_cancel]
  have hval_deriv :
      Φ ((∑ l : Fin (j + 1), nablaDiffOp S B j l *
            absDiracPowHeat b lam (l.1 + 2) (u - w₀ + v)) * M *
            absDiracPowHeat b lam j₁.1 (w₀ - ε) +
          diffOpHeat b lam j (nablaDiffOp S B j) (u - w₀ + v) * M *
            (-absDiracPowHeat b lam (j₁.1 + 2) (w₀ - ε))) =
      -(∑ l : Fin (j + 2),
        cyclicChainTrace S b lam (Fin.cons (c j₁) (Fin.cons (nablaDiffOp S B (j + 1) l) Y))
          (Fin.cons j₁.1 (Fin.cons l.1 0)) (Fin.cons w₀ (Fin.cons (u - w₀ + v) τ_tail))) := by
    rw [hrepr (j + 1) hw₀_pos ht₂_pos]
    simp only [Φ, ContinuousLinearMap.coe_restrictScalars', traceAbsDiracPowHeatCLM_apply]
    have hwe_eq : w₀ - ε = ε := by dsimp [ε]; ring
    have hw₀_eq : ε + ε = w₀ := by dsimp [ε]; ring
    rw [hwe_eq, absDiracPowHeat_zero_pow b lam hε_pos, add_mul, mul_neg, neg_mul]
    have htc1 : IsTraceClass ((∑ l : Fin (j + 1), nablaDiffOp S B j l *
        absDiracPowHeat b lam (l.1 + 2) (u - w₀ + v)) * M *
        absDiracPowHeat b lam j₁.1 ε * heatOp b lam ε) :=
      isTraceClass_mul_left _ (isTraceClass_heatOp b lam hfin hs hsumm hε_pos)
    have htc2 : IsTraceClass (-(diffOpHeat b lam j (nablaDiffOp S B j) (u - w₀ + v) * M *
        absDiracPowHeat b lam (j₁.1 + 2) ε * heatOp b lam ε)) :=
      isTraceClass_neg (isTraceClass_mul_left _ (isTraceClass_heatOp b lam hfin hs hsumm hε_pos))
    rw [hilbertTrace_add htc1 htc2, hilbertTrace_neg]
    have hterm1 : hilbertTrace ((∑ l : Fin (j + 1), nablaDiffOp S B j l *
          absDiracPowHeat b lam (l.1 + 2) (u - w₀ + v)) * M *
          absDiracPowHeat b lam j₁.1 ε * heatOp b lam ε) =
        hilbertTrace ((heatOp b lam ε * (∑ l : Fin (j + 1), nablaDiffOp S B j l *
          absDiracPowHeat b lam (l.1 + 2) (u - w₀ + v))) * (M * absDiracPowHeat b lam j₁.1 ε)) := by
      rw [hilbertTrace_mul_comm _ (isTraceClass_heatOp b lam hfin hs hsumm hε_pos)]
      simp only [mul_assoc]
    have hpow2 : absDiracPowHeat b lam (j₁.1 + 2) ε * heatOp b lam ε =
        absDiracPowHeat b lam j₁.1 ε * absDiracPowHeat b lam 2 ε := by
      rw [absDiracPowHeat_mul_heatOp b lam (j₁.1 + 2) hε_pos hε_pos.le,
        absDiracPowHeat_mul_absDiracPowHeat b lam j₁.1 2 hε_pos hε_pos]
    have hterm2 : hilbertTrace (diffOpHeat b lam j (nablaDiffOp S B j) (u - w₀ + v) * M *
          absDiracPowHeat b lam (j₁.1 + 2) ε * heatOp b lam ε) =
        hilbertTrace ((absDiracPowHeat b lam 2 ε *
          diffOpHeat b lam j (nablaDiffOp S B j) (u - w₀ + v)) *
          (M * absDiracPowHeat b lam j₁.1 ε)) := by
      rw [mul_assoc _ (absDiracPowHeat b lam (j₁.1 + 2) ε), hpow2, ← mul_assoc,
        hilbertTrace_mul_comm _ (isTraceClass_absDiracPowHeat b lam hfin hs hsumm 2 hε_pos)]
      simp only [mul_assoc]
    rw [hterm1, hterm2, ← sub_eq_add_neg,
      ← hilbertTrace_sub
        (isTraceClass_mul_left _ (isTraceClass_mul_left _
          (isTraceClass_absDiracPowHeat b lam hfin hs hsumm j₁.1 hε_pos)))
        (isTraceClass_mul_left _ (isTraceClass_mul_left _
          (isTraceClass_absDiracPowHeat b lam hfin hs hsumm j₁.1 hε_pos))),
      ← sub_mul, heatOp_mul_nablaDiffOp_deriv_sub S b lam heig hB j hε_pos ht₂_pos,
      neg_mul, hilbertTrace_neg]
    congr 1
    rw [show heatOp b lam ε * diffOpHeat b lam (j + 1) (nablaDiffOp S B (j + 1)) (u - w₀ + v) *
          (M * absDiracPowHeat b lam j₁.1 ε) =
        heatOp b lam ε * (diffOpHeat b lam (j + 1) (nablaDiffOp S B (j + 1)) (u - w₀ + v) *
          M * absDiracPowHeat b lam j₁.1 ε) by simp only [mul_assoc],
      ← hilbertTrace_mul_comm _ (isTraceClass_heatOp b lam hfin hs hsumm hε_pos)]
    rw [mul_assoc, mul_assoc, absDiracPowHeat_mul_heatOp b lam j₁.1 hε_pos hε_pos.le, hw₀_eq,
      ← mul_assoc]
  rw [← hval_deriv]
  exact hΦg.congr_of_eventuallyEq hev_eq

/-- **Single-step moving-heat-right Taylor expansion**:
pushes `e^{-u D²}` past a smooth operator `B` up to order `N` with uniform
`O((∑ τ)^{(N + 1 - d - s)/2})` remainder on `{τ | (∀ i, 0 ≤ τ i) ∧ 0 < ∑ τ ≤ 1}`. -/
theorem diffOpChainTrace_move_heat_right {κ : Type*} (S : SpectralTriple A H)
    (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ n, ∃ hn : b n ∈ S.dirac.domain, S.dirac ⟨b n, hn⟩ = (lam n : ℂ) • b n)
    (hfin : {k : κ | lam k = 0}.Finite) {s : ℝ} (hs : 0 ≤ s)
    (hsumm : Summable (fun k : κ ↦ if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s)))
    {d m : ℕ} {c : Fin (d + 1) → (H →L[ℂ] H)}
    (hc : ∀ j₁, IsSmoothFor (PaperLib.SpectralTriple.absDirac S) (c j₁))
    {B : H →L[ℂ] H} (hB : IsSmoothFor (PaperLib.SpectralTriple.absDirac S) B)
    {Y : Fin m → (H →L[ℂ] H)}
    (hY : ∀ i, IsSmoothFor (PaperLib.SpectralTriple.absDirac S) (Y i)) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u v : ℝ) (τ_tail : Fin m → ℝ),
      0 ≤ u → 0 ≤ v → (∀ i, 0 ≤ τ_tail i) →
      0 < u + v + ∑ i : Fin m, τ_tail i → u + v + ∑ i : Fin m, τ_tail i ≤ 1 →
      ‖diffOpChainTrace S b lam c (Fin.cons B Y) (Fin.cons u (Fin.cons v τ_tail)) -
        ∑ k : Fin (N + 1),
          ((-1 : ℂ) ^ k.1 * ((u : ℂ) ^ k.1 / (k.1.factorial : ℂ))) *
            diffOpChainTrace S b lam (mulDiffOp S d c k.1 (nablaDiffOp S B k.1)) Y
              (Fin.cons (u + v) τ_tail)‖ ≤
        C * (u + v + ∑ i : Fin m, τ_tail i) ^ (((N + 1 : ℝ) - (d : ℝ) - s) / 2) := by
  have hterm_bd : ∀ j₁ : Fin (d + 1), ∀ l : Fin (N + 2), ∃ Cjl : ℝ, 0 ≤ Cjl ∧
      ∀ (τ : Fin (m + 2) → ℝ), (∀ i, 0 ≤ τ i) → 0 < ∑ i, τ i → ∑ i, τ i ≤ 1 →
        ‖cyclicChainTrace S b lam (Fin.cons (c j₁) (Fin.cons (nablaDiffOp S B (N + 1) l) Y))
          (Fin.cons j₁.1 (Fin.cons l.1 0)) τ‖ ≤
          Cjl * (∑ i, τ i) ^ (-(((d + (N + 1) : ℕ) : ℝ) + s) / 2) := by
    intro j₁ l
    have hsm : ∀ i : Fin (m + 2), IsSmoothFor (PaperLib.SpectralTriple.absDirac S)
        ((Fin.cons (c j₁) (Fin.cons (nablaDiffOp S B (N + 1) l) Y) :
          Fin (m + 2) → (H →L[ℂ] H)) i) := fun i ↦ by
      cases i using Fin.cases with
      | zero => simpa using hc j₁
      | succ k => cases k using Fin.cases with
        | zero => simpa using nablaDiffOp_isSmooth S hB (N + 1) l
        | succ r => simpa using hY r
    obtain ⟨Cjl, hCjl0, hCjl⟩ := norm_cyclicChainTrace_le S b lam hfin hs hsumm hsm
      (Fin.cons j₁.1 (Fin.cons l.1 0))
    refine ⟨Cjl, hCjl0, fun τ hτ hsum hsum1 ↦ ?_⟩
    have hdeg_sum : ∑ i : Fin (m + 2), Fin.cons j₁.1 (Fin.cons l.1 (0 : Fin m → ℕ)) i =
        j₁.1 + l.1 := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]; simp
    have hdeg_le : j₁.1 + l.1 ≤ d + (N + 1) := by omega
    have hpow_le : (∑ i, τ i) ^ (-(((j₁.1 + l.1 : ℕ) : ℝ) + s) / 2) ≤
        (∑ i, τ i) ^ (-(((d + (N + 1) : ℕ) : ℝ) + s) / 2) := by
      refine Real.rpow_le_rpow_of_exponent_ge hsum hsum1 ?_
      have hcast : ((j₁.1 + l.1 : ℕ) : ℝ) ≤ ((d + (N + 1) : ℕ) : ℝ) := Nat.cast_le.mpr hdeg_le
      linarith
    have h1 := hCjl τ hτ hsum hsum1
    rw [hdeg_sum] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hpow_le hCjl0)
  choose Cmat hCmat0 hCmat using hterm_bd
  let Ctot : ℝ := (∑ j₁ : Fin (d + 1), ∑ l : Fin (N + 2), Cmat j₁ l) / ((N + 1).factorial : ℝ)
  have hCtot0 : 0 ≤ Ctot := by
    have hsum_nn : 0 ≤ ∑ j₁ : Fin (d + 1), ∑ l : Fin (N + 2), Cmat j₁ l :=
      Finset.sum_nonneg fun j₁ _ ↦ Finset.sum_nonneg fun l _ ↦ hCmat0 j₁ l
    positivity
  refine ⟨Ctot, hCtot0, fun u v τ_tail hu hv hτ_tail hsum hsum1 ↦ ?_⟩
  let F : ℕ → ℝ → ℂ := fun j w ↦
    ∑ j₁ : Fin (d + 1), ∑ l : Fin (j + 1),
      cyclicChainTrace S b lam (Fin.cons (c j₁) (Fin.cons (nablaDiffOp S B j l) Y))
        (Fin.cons j₁.1 (Fin.cons l.1 0)) (Fin.cons w (Fin.cons (u - w + v) τ_tail))
  have hF_cont : ∀ j ≤ N + 1, ContinuousOn (F j) (Set.Icc 0 u) := by
    intro j _
    refine continuousOn_finsetSum Finset.univ fun j₁ _ ↦
      continuousOn_finsetSum Finset.univ fun l _ ↦ ?_
    have hsm : ∀ i : Fin (m + 2), IsSmoothFor (PaperLib.SpectralTriple.absDirac S)
        ((Fin.cons (c j₁) (Fin.cons (nablaDiffOp S B j l) Y) :
          Fin (m + 2) → (H →L[ℂ] H)) i) := fun i ↦ by
      cases i using Fin.cases with
      | zero => simpa using hc j₁
      | succ k => cases k using Fin.cases with
        | zero => simpa using nablaDiffOp_isSmooth S hB j l
        | succ r => simpa using hY r
    have hmap : Continuous
        (fun w : ℝ ↦ (Fin.cons w (Fin.cons (u - w + v) τ_tail) : Fin (m + 2) → ℝ)) :=
      continuous_pi fun i ↦ by
        cases i using Fin.cases with
        | zero => simp only [Fin.cons_zero]; exact continuous_id'
        | succ k => cases k using Fin.cases with
          | zero =>
              simp only [Fin.cons_succ, Fin.cons_zero]
              exact (continuous_const.sub continuous_id').add continuous_const
          | succ r => simp only [Fin.cons_succ]; exact continuous_const
    refine (continuousOn_cyclicChainTrace S b lam heig hfin hs hsumm hsm _).comp
      hmap.continuousOn fun w hw ↦ ⟨fun i ↦ ?_, ?_⟩
    · cases i using Fin.cases with
      | zero => simpa using hw.1
      | succ k => cases k using Fin.cases with
        | zero => simp only [Fin.cons_succ, Fin.cons_zero]; linarith [hw.2]
        | succ r => simpa using hτ_tail r
    · rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      linarith
  have hF_deriv : ∀ j ≤ N, ∀ w ∈ Set.Ioo (0 : ℝ) u, HasDerivAt (F j) (-F (j + 1) w) w :=
    fun j _ _ hw ↦ hasDerivAt_nablaStep S b lam heig hfin hs hsumm hc hB hY hv hτ_tail j hw
  have htay := taylor_integral_remainder_of_hasDerivAt_neg hu F N hF_cont hF_deriv
  have hF0u : F 0 u =
      diffOpChainTrace S b lam c (Fin.cons B Y) (Fin.cons u (Fin.cons v τ_tail)) := by
    dsimp only [F]
    rw [diffOpChainTrace]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [Fin.sum_univ_one]
    have hnab0 : nablaDiffOp S B 0 0 = B := nablaDiffOp_zero_zero S hB
    have hsub : u - u + v = v := by ring
    have hz : Fin.cons (0 : ℕ) (0 : Fin m → ℕ) = (0 : Fin (m + 1) → ℕ) := by
      ext i; cases i using Fin.cases <;> rfl
    simp only [hnab0, hsub, Fin.val_zero, hz]
  have hFj0 : ∀ k : Fin (N + 1), F k.1 0 =
      diffOpChainTrace S b lam (mulDiffOp S d c k.1 (nablaDiffOp S B k.1)) Y
        (Fin.cons (u + v) τ_tail) := fun k ↦ by
    dsimp only [F]
    have hsub : u - 0 + v = u + v := by ring
    simp_rw [hsub]
    exact diffOpChainTrace_fuse_zero_head S b lam heig hfin hs hsumm hc
      (nablaDiffOp_isSmooth S hB k.1) hY (add_nonneg hu hv) hτ_tail (by linarith)
  rw [hF0u] at htay
  simp_rw [hFj0] at htay
  have hdiff : diffOpChainTrace S b lam c (Fin.cons B Y) (Fin.cons u (Fin.cons v τ_tail)) -
      ∑ k : Fin (N + 1),
        ((-1 : ℂ) ^ k.1 * ((u : ℂ) ^ k.1 / (k.1.factorial : ℂ))) *
          diffOpChainTrace S b lam (mulDiffOp S d c k.1 (nablaDiffOp S B k.1)) Y
            (Fin.cons (u + v) τ_tail) =
      (-1 : ℂ) ^ (N + 1) *
        ∫ w in (0 : ℝ)..u, (((u - w : ℝ) : ℂ) ^ N / (N.factorial : ℂ)) * F (N + 1) w := by
    linear_combination htay
  rw [hdiff, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  set T : ℝ := u + v + ∑ i : Fin m, τ_tail i
  set M_bd : ℝ := (∑ j₁ : Fin (d + 1), ∑ l : Fin (N + 2), Cmat j₁ l) *
    T ^ (-(((d + (N + 1) : ℕ) : ℝ) + s) / 2)
  have hF_bd : ∀ w ∈ Set.Icc (0 : ℝ) u, ‖F (N + 1) w‖ ≤ M_bd := by
    intro w hw
    dsimp only [F, M_bd]
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j₁ _ ↦ ?_)
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
    have hτw_nn : ∀ i : Fin (m + 2),
        0 ≤ (Fin.cons w (Fin.cons (u - w + v) τ_tail) : Fin (m + 2) → ℝ) i := fun i ↦ by
      cases i using Fin.cases with
      | zero => simpa using hw.1
      | succ k => cases k using Fin.cases with
        | zero => simp only [Fin.cons_succ, Fin.cons_zero]; linarith [hw.2]
        | succ r => simpa using hτ_tail r
    have hsum_w : ∑ i : Fin (m + 2), Fin.cons w (Fin.cons (u - w + v) τ_tail) i = T := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; dsimp [T]
      ring
    simpa only [hsum_w] using hCmat j₁ l _ hτw_nn (by rw [hsum_w]; exact hsum)
      (by rw [hsum_w]; exact hsum1)
  have hg_cont : ContinuousOn (fun w : ℝ ↦ (u - w) ^ N / (N.factorial : ℝ) * M_bd) (Set.Icc 0 u) :=
    ((((continuous_const.sub continuous_id).pow N).div_const _).mul_const _).continuousOn
  have hle_int := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hu
    (f := fun w ↦ (((u - w : ℝ) : ℂ) ^ N / (N.factorial : ℂ)) * F (N + 1) w)
    (g := fun w ↦ (u - w) ^ N / (N.factorial : ℝ) * M_bd)
    (Filter.Eventually.of_forall fun w hw ↦ by
      have hsub_nn : 0 ≤ u - w := sub_nonneg.mpr hw.2
      rw [norm_mul, norm_div, norm_pow, Complex.norm_real, Complex.norm_natCast,
        Real.norm_of_nonneg hsub_nn]
      exact mul_le_mul_of_nonneg_left (hF_bd w ⟨hw.1.le, hw.2⟩) (by positivity))
    (hg_cont.intervalIntegrable_of_Icc (μ := volume) hu)
  have hint_eval : (∫ w in (0 : ℝ)..u, (u - w) ^ N / (N.factorial : ℝ) * M_bd) =
      u ^ (N + 1) / ((N + 1).factorial : ℝ) * M_bd := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_div]
    have hcomp := intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ x ^ N) u (a := (0 : ℝ))
      (b := u)
    rw [sub_self, sub_zero, integral_pow, zero_pow (Nat.succ_ne_zero N), sub_zero] at hcomp
    rw [hcomp]
    have hfac : ((N + 1).factorial : ℝ) = ((N + 1 : ℕ) : ℝ) * (N.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    rw [hfac]
    have hN1 : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hNf : (N.factorial : ℝ) ≠ 0 := by positivity
    push_cast at hN1 ⊢
    field_simp
  have hu_le_T : u ≤ T := by
    have htail_nn : 0 ≤ ∑ i : Fin m, τ_tail i := Finset.sum_nonneg fun i _ ↦ hτ_tail i
    dsimp [T]; linarith
  have hM_nn : 0 ≤ M_bd := by
    have h1 : 0 ≤ ∑ j₁ : Fin (d + 1), ∑ l : Fin (N + 2), Cmat j₁ l :=
      Finset.sum_nonneg fun j₁ _ ↦ Finset.sum_nonneg fun l _ ↦ hCmat0 j₁ l
    have h2 : 0 ≤ T ^ (-(((d + (N + 1) : ℕ) : ℝ) + s) / 2) := Real.rpow_nonneg hsum.le _
    exact mul_nonneg h1 h2
  have hpow_le : u ^ (N + 1) / ((N + 1).factorial : ℝ) * M_bd ≤
      T ^ (N + 1) / ((N + 1).factorial : ℝ) * M_bd := by
    gcongr
  have hfinal_eq : T ^ (N + 1) / ((N + 1).factorial : ℝ) * M_bd =
      Ctot * T ^ (((N + 1 : ℝ) - (d : ℝ) - s) / 2) := by
    dsimp only [Ctot, M_bd]
    have hexp : T ^ (N + 1) * T ^ (-(((d + (N + 1) : ℕ) : ℝ) + s) / 2) =
        T ^ (((N + 1 : ℝ) - (d : ℝ) - s) / 2) := by
      rw [← Real.rpow_natCast T (N + 1), ← Real.rpow_add hsum]
      congr 1; push_cast; ring
    calc T ^ (N + 1) / ((N + 1).factorial : ℝ) *
          ((∑ j₁ : Fin (d + 1), ∑ l : Fin (N + 2), Cmat j₁ l) *
            T ^ (-(((d + (N + 1) : ℕ) : ℝ) + s) / 2))
        = (∑ j₁ : Fin (d + 1), ∑ l : Fin (N + 2), Cmat j₁ l) / ((N + 1).factorial : ℝ) *
          (T ^ (N + 1) * T ^ (-(((d + (N + 1) : ℕ) : ℝ) + s) / 2)) := by ring
      _ = _ := by rw [hexp]
  exact hle_int.trans (by rw [hint_eval]; exact hpow_le.trans_eq hfinal_eq)

end SingleStepPush


end ConnesMoscovici
end TauCeti
