/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.KasparovAssembly.ConnesMoscovici.MellinResidue

import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Mellin Residues of the Even JLO Cochain and Connes–Moscovici Local Formula

Connects the small-time Connes–Moscovici asymptotic expansion (`JloExpansion`) to the truncated
Mellin residue calculus (`MellinResidue`). For every even regular spectral triple `E` with discrete
dimension spectrum `spec` of spectral dimension `≤ p`:

* `hasMellinBound_jloBracket` and `hasMellinBound_jloCochain` establish polynomial small-time
  Mellin bounds on `(0, 1]`.
* `cmHigherSummand_eq_zero_of_gt`, `finite_support_cmHigherSummand`,
  `cmHigherTerm_eq_sum_boundedMultiIndices`, and `cmHigherTerm_eq_zero_of_gt` prove finiteness of
  the multi-index sum and vanishing above spectral dimension `p`.
* `hasMellinResidue_jloCochain_zero`, `hasMellinResidue_jloCochain_higher`, and
  `hasMellinResidue_jloCochain_of_gt` identify the Mellin residue at `z = 0` of `jloCochain` with
  `E.cmZeroTerm`, `E.cmHigherTerm`, and `0` (for `2q > p`), respectively.
-/

public section
noncomputable section

open Complex Filter Topology MeasureTheory ContinuousLinearMap InnerProductSpace PaperLib
open scoped ENNReal NNReal InnerProductSpace ComplexStarModule ComplexOrder lp

namespace TauCeti
namespace ConnesMoscovici

section JloMellinBounds

variable {A H : Type*} [NonUnitalNonAssocSemiring A] [Module ℂ A] [Star A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Polynomial Mellin bound on `(0, 1]` for `jloBracket`. -/
theorem hasMellinBound_jloBracket {κ : Type*} (S : SpectralTriple A H) (b : HilbertBasis κ ℂ H)
    (lam : κ → ℝ)
    (heig : ∀ n, ∃ hn : b n ∈ S.dirac.domain, S.dirac ⟨b n, hn⟩ = (lam n : ℂ) • b n)
    (hfin : {k : κ | lam k = 0}.Finite) {s : ℝ} (hs : 0 ≤ s)
    (hsumm : Summable (fun k : κ ↦ if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s)))
    {m : ℕ} {X : Fin (m + 1) → (H →L[ℂ] H)}
    (hX : ∀ i, IsSmoothFor (PaperLib.SpectralTriple.absDirac S) (X i)) :
    HasMellinBound (jloBracket S b lam X) := by
  obtain ⟨C, _, hC⟩ := norm_jloBracket_le S b lam heig hfin hs hsumm hX
  refine (hasMellinBound_iff _).mpr ⟨(continuousOn_jloBracket S b lam heig hfin hs hsumm hX).mono
    (fun _ ht ↦ ht.1), C, s / 2, fun t ht ↦ ?_⟩
  simpa only [neg_div] using hC ht.1 ht.2

/-- Polynomial Mellin bound on `(0, 1]` for `jloCochain`. -/
theorem hasMellinBound_jloCochain {κ : Type*} (E : EvenSpectralTriple A H)
    (hreg : PaperLib.SpectralTriple.IsRegular E.toSpectralTriple)
    (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ n, ∃ hn : b n ∈ E.dirac.domain, E.dirac ⟨b n, hn⟩ = (lam n : ℂ) • b n)
    (hfin : {k : κ | lam k = 0}.Finite) {s : ℝ} (hs : 0 ≤ s)
    (hsumm : Summable (fun k : κ ↦ if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s)))
    (q : ℕ) (a : Fin (2 * q + 1) → A) :
    HasMellinBound (fun t ↦ jloCochain E b lam t q a) := by
  obtain ⟨C, _, hC⟩ := norm_jloCochain_le E hreg b lam heig hfin hs hsumm q a
  refine (hasMellinBound_iff _).mpr
    ⟨(continuousOn_jloCochain E hreg b lam heig hfin hs hsumm q a).mono
      (fun _ ht ↦ ht.1), C, s / 2 - (q : ℝ), fun t ht ↦ ?_⟩
  have hexp : -(s / 2 - (q : ℝ)) = (q : ℝ) - s / 2 := by ring
  rw [hexp]
  exact hC ht.1 ht.2

end JloMellinBounds

section ConnesMoscoviciResidues

variable {A H : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Vanishing of `cmHigherSummand` whenever `p < 2q + |k|` (`q ≥ 1`). -/
theorem cmHigherSummand_eq_zero_of_gt (E : EvenSpectralTriple A H) {p : ℝ} {spec : Set ℂ}
    (hdisc : PaperLib.EvenSpectralTriple.HasDiscreteDimensionSpectrum E p spec)
    {q : ℕ} (hq : 1 ≤ q) (a : Fin (2 * q + 1) → A) {k : Fin (2 * q) → ℕ}
    (hgt : p < (2 * q : ℝ) + ((∑ i, k i : ℕ) : ℝ)) :
    PaperLib.EvenSpectralTriple.cmHigherSummand E q a k = 0 := by
  have hdiscS := (PaperLib.SpectralTriple.hasDiscreteDimensionSpectrum_iff _ _ _ _).mp
    ((PaperLib.EvenSpectralTriple.hasDiscreteDimensionSpectrum_iff _ _ _).mp hdisc)
  rw [PaperLib.EvenSpectralTriple.cmHigherSummand_def]
  set B : H →L[ℂ] H := E.grading * E.rep (a 0)
  set P : H →ₗ.[ℂ] H :=
    PaperLib.SpectralTriple.nablaCommutatorProd E.toSpectralTriple (2 * q) (fun i ↦ a i.succ) k
  set d : ℕ := ∑ i : Fin (2 * q), k i
  have hP := PaperLib.SpectralTriple.hasPsiOrderLe_nablaCommutatorProd E.toSpectralTriple
    {E.grading} (2 * q) (fun i ↦ a i.succ) k
  have hB : PaperLib.SpectralTriple.InSmoothCMAlgebra E.toSpectralTriple {E.grading} B :=
    PaperLib.SpectralTriple.InSmoothCMAlgebra.mul
      (PaperLib.SpectralTriple.InSmoothCMAlgebra.ofExtra (Set.mem_singleton E.grading))
      (PaperLib.SpectralTriple.InSmoothCMAlgebra.ofRep (a 0))
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hdR : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hzeta_an : AnalyticAt ℂ
      (fun z ↦ PaperLib.SpectralTriple.spectralZeta E.toSpectralTriple
        (pmapMaxComp ((B : H →ₗ[ℂ] H).toPMap ⊤) P)
        ((2 * (q : ℂ)) + 2 * (d : ℂ) + 2 * z)) 0 :=
    AnalyticAt.comp (g := PaperLib.SpectralTriple.spectralZeta E.toSpectralTriple _)
      (f := fun z ↦ (2 * (q : ℂ)) + 2 * (d : ℂ) + 2 * z)
      ((hdiscS.2.2.2.2 hP hB).2.2 _ (by
        simp only [mul_zero, add_zero, Complex.add_re, Complex.mul_re, Complex.natCast_re,
          Complex.natCast_im, Complex.re_ofNat, Complex.im_ofNat]
        linarith))
      (analyticAt_const.add (analyticAt_const.mul analyticAt_id))
  have hgam_an : AnalyticAt ℂ
      (fun z ↦ Complex.Gamma (z + (q : ℂ) + (d : ℂ))) 0 := by
    set w₀ : ℂ := (0 : ℂ) + (q : ℂ) + (d : ℂ)
    have hdiff : DifferentiableOn ℂ Complex.Gamma (Metric.ball w₀ (1 / 2)) := fun w hw ↦
      (Complex.differentiableAt_Gamma w fun m hm ↦ by
        rw [Metric.mem_ball, dist_eq_norm] at hw
        have hle : w₀.re - w.re ≤ ‖w - w₀‖ := by
          simpa [Complex.sub_re] using (neg_le_abs (w - w₀).re).trans (Complex.abs_re_le_norm _)
        have hmre : w.re = -(m : ℝ) := by simpa using congrArg Complex.re hm
        have hw0 : w₀.re = (q : ℝ) + (d : ℝ) := by simp [w₀]
        linarith [Nat.cast_nonneg (α := ℝ) m]).differentiableWithinAt
    exact AnalyticAt.comp (g := Complex.Gamma)
      (f := fun z ↦ z + (q : ℂ) + (d : ℂ))
      (hdiff.analyticAt (Metric.ball_mem_nhds w₀ (by norm_num)))
      ((analyticAt_id.add analyticAt_const).add analyticAt_const)
  have hres : Contour.residue (fun z ↦ Complex.Gamma (z + (q : ℂ) + (d : ℂ)) *
      PaperLib.SpectralTriple.spectralZeta E.toSpectralTriple
        (pmapMaxComp ((B : H →ₗ[ℂ] H).toPMap ⊤) P)
        ((2 * (q : ℂ)) + 2 * (d : ℂ) + 2 * z)) 0 = 0 :=
    Contour.residue_eq_zero_of_analyticAt (hgam_an.mul hzeta_an)
  dsimp only
  rw [hres, mul_zero]

/-- Finiteness of the support of `PaperLib.EvenSpectralTriple.cmHigherSummand E q a`
for `q ≥ 1`. -/
theorem finite_support_cmHigherSummand (E : EvenSpectralTriple A H) {p : ℝ} {spec : Set ℂ}
    (hdisc : PaperLib.EvenSpectralTriple.HasDiscreteDimensionSpectrum E p spec)
    {q : ℕ} (hq : 1 ≤ q) (a : Fin (2 * q + 1) → A) :
    (Function.support (PaperLib.EvenSpectralTriple.cmHigherSummand E q a)).Finite := by
  let M : ℕ := Nat.ceil p
  refine (boundedMultiIndices (2 * q) M).finite_toSet.subset fun k hk ↦ ?_
  rw [Finset.mem_coe, mem_boundedMultiIndices_iff]
  by_contra hnot
  have hgt_nat : M < ∑ i : Fin (2 * q), k i := lt_of_not_ge hnot
  have hM_ge : p ≤ (M : ℝ) := Nat.le_ceil p
  have hgt_r : (M : ℝ) < ((∑ i : Fin (2 * q), k i : ℕ) : ℝ) := by exact_mod_cast hgt_nat
  have hq0 : (0 : ℝ) ≤ (2 * q : ℝ) := by positivity
  exact hk (cmHigherSummand_eq_zero_of_gt E hdisc hq a (by linarith))

/-- Finite-sum representation of `PaperLib.EvenSpectralTriple.cmHigherTerm E q a` over
`boundedMultiIndices (2 * q) M` whenever `p ≤ 2q + M` (`q ≥ 1`). -/
theorem cmHigherTerm_eq_sum_boundedMultiIndices (E : EvenSpectralTriple A H) {p : ℝ} {spec : Set ℂ}
    (hdisc : PaperLib.EvenSpectralTriple.HasDiscreteDimensionSpectrum E p spec)
    {q : ℕ} (hq : 1 ≤ q) (a : Fin (2 * q + 1) → A) {M : ℕ}
    (hM : p ≤ (2 * q : ℝ) + (M : ℝ)) :
    PaperLib.EvenSpectralTriple.cmHigherTerm E q a =
      ∑ k ∈ boundedMultiIndices (2 * q) M,
        PaperLib.EvenSpectralTriple.cmHigherSummand E q a k := by
  rw [PaperLib.EvenSpectralTriple.cmHigherTerm_def]
  refine finsum_eq_sum_of_support_subset _ fun k hk ↦ ?_
  rw [Finset.mem_coe, mem_boundedMultiIndices_iff]
  by_contra hnot
  have hgt_nat : M < ∑ i : Fin (2 * q), k i := lt_of_not_ge hnot
  have hgt_r : (M : ℝ) < ((∑ i : Fin (2 * q), k i : ℕ) : ℝ) := by exact_mod_cast hgt_nat
  exact hk (cmHigherSummand_eq_zero_of_gt E hdisc hq a (by linarith))

/-- Vanishing of `PaperLib.EvenSpectralTriple.cmHigherTerm E q a` whenever `p < 2q` (`q ≥ 1`). -/
theorem cmHigherTerm_eq_zero_of_gt (E : EvenSpectralTriple A H) {p : ℝ} {spec : Set ℂ}
    (hdisc : PaperLib.EvenSpectralTriple.HasDiscreteDimensionSpectrum E p spec)
    {q : ℕ} (hq : 1 ≤ q) (hgt : p < (2 * q : ℝ)) (a : Fin (2 * q + 1) → A) :
    PaperLib.EvenSpectralTriple.cmHigherTerm E q a = 0 := by
  rw [PaperLib.EvenSpectralTriple.cmHigherTerm_def]
  have h0 : ∀ k : Fin (2 * q) → ℕ,
      PaperLib.EvenSpectralTriple.cmHigherSummand E q a k = 0 := fun k ↦
    cmHigherSummand_eq_zero_of_gt E hdisc hq a
      (lt_of_lt_of_le hgt (by linarith [Nat.cast_nonneg (α := ℝ) (∑ i : Fin (2 * q), k i)]))
  simp only [h0, finsum_zero]

/-- **Degree-`0` Mellin residue of the even JLO cochain**:
`HasMellinResidue (fun t ↦ jloCochain E b lam t 0 a)` with residue
`PaperLib.EvenSpectralTriple.cmZeroTerm E (a 0)`. -/
theorem hasMellinResidue_jloCochain_zero {κ : Type*} (E : EvenSpectralTriple A H)
    {p : ℝ} {spec : Set ℂ}
    (hdisc : PaperLib.EvenSpectralTriple.HasDiscreteDimensionSpectrum E p spec)
    (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ n, ∃ hn : b n ∈ E.dirac.domain, E.dirac ⟨b n, hn⟩ = (lam n : ℂ) • b n)
    (a : Fin 1 → A) :
    HasMellinResidue (fun t ↦ jloCochain E b lam t 0 a)
      (PaperLib.EvenSpectralTriple.cmZeroTerm E (a 0)) := by
  classical
  let S := E.toSpectralTriple
  have hdisc_to :
      PaperLib.SpectralTriple.HasDiscreteDimensionSpectrum S p spec {E.grading} :=
    (PaperLib.EvenSpectralTriple.hasDiscreteDimensionSpectrum_iff E p spec).mp hdisc
  have hdiscS :=
    (PaperLib.SpectralTriple.hasDiscreteDimensionSpectrum_iff S p spec {E.grading}).mp hdisc_to
  have hdim := (PaperLib.SpectralTriple.hasSpectralDimensionLe_iff S p).mp hdiscS.2.1
  have hreg : PaperLib.SpectralTriple.IsRegular S := hdiscS.1
  have hp0 : 0 ≤ p := hdim.1
  have hc : S.IsCompact := hdim.2.1
  have hfin : {k : κ | lam k = 0}.Finite :=
    (finite_abs_eigenvalues_le S hc b lam heig 0).subset fun k hk ↦ by
      have h0 : lam k = 0 := hk
      simp [h0]
  let s : ℝ := p + 1
  have hs0 : 0 ≤ s := by dsimp [s]; linarith
  have hsumm : Summable (fun k : κ ↦ if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s)) :=
    summable_eigenvalue_rpow_neg S hdisc_to b lam heig (by dsimp [s]; linarith)
  let B : H →L[ℂ] H := E.grading * E.rep (a 0)
  have hB_cm : PaperLib.SpectralTriple.InSmoothCMAlgebra S {E.grading} B :=
    PaperLib.SpectralTriple.InSmoothCMAlgebra.mul
      (PaperLib.SpectralTriple.InSmoothCMAlgebra.ofExtra (Set.mem_singleton E.grading))
      (PaperLib.SpectralTriple.InSmoothCMAlgebra.ofRep (a 0))
  have hP0 := PaperLib.SpectralTriple.hasPsiOrderLe_nablaCommutatorProd S {E.grading} 0
    Fin.elim0 Fin.elim0
  have hcont := (hdiscS.2.2.2.2 hP0 hB_cm).1
  have hmr := hasMellinResidue_diffOpHeat_nablaChain S hreg hc b lam heig hfin hs0 hsumm B 0 0
    Fin.elim0 Fin.elim0 hcont
  have hd0 : (∑ i : Fin 0, Fin.elim0 i : ℕ) = 0 := Fin.sum_univ_zero _
  have hQ0 : pmapMaxComp ((B : H →ₗ[ℂ] H).toPMap ⊤)
      (PaperLib.SpectralTriple.nablaCommutatorProd S 0 Fin.elim0 Fin.elim0) =
        ((B : H →ₗ[ℂ] H).toPMap ⊤) := by
    rw [PaperLib.SpectralTriple.nablaCommutatorProd_zero, pmapMaxComp_toPMap_top, mul_one]
  have hev0 : ∀ n : κ, evalDiffOp b lam (∑ i : Fin 0, Fin.elim0 i)
      (mulLeftDiffOp B (nablaChainDiffOp S 0 Fin.elim0 Fin.elim0))
      (b n) (sobolevMem_basis b lam _ n) = B (b n) := fun n ↦ by
    rw [evalDiffOp_mulLeftDiffOp, evalDiffOp_def]
    have hsum1 : ∀ f : Fin ((∑ i : Fin 0, Fin.elim0 i) + 1) → H,
        ∑ j, f j = f ⟨0, Nat.succ_pos _⟩ := fun f ↦ by
      rw [Finset.sum_eq_single ⟨0, Nat.succ_pos _⟩]
      · intro j _ hj; exfalso; apply hj; ext; simp at j ⊢; omega
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum1, absDiracPowApply_basis b lam 0 n _, nablaChainDiffOp_zero]
    simp
  have hker_eq : ∑ n ∈ hfin.toFinset,
      ⟪b n, evalDiffOp b lam (∑ i : Fin 0, Fin.elim0 i)
        (mulLeftDiffOp B (nablaChainDiffOp S 0 Fin.elim0 Fin.elim0))
        (b n) (sobolevMem_basis b lam _ n)⟫_ℂ =
      hilbertTrace (B * PaperLib.SpectralTriple.diracKernelProj S) := by
    rw [(hilbertTrace_mul_diracKernelProj S b lam heig hfin B).2]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [hev0 n]
  let d0 : ℕ := ∑ i : Fin 0, Fin.elim0 i
  have hval_eq :
      Contour.residue (fun z : ℂ ↦ Complex.Gamma (z + (0 : ℕ) + (d0 : ℂ)) *
        PaperLib.SpectralTriple.spectralZeta S (pmapMaxComp ((B : H →ₗ[ℂ] H).toPMap ⊤)
          (PaperLib.SpectralTriple.nablaCommutatorProd S 0 Fin.elim0 Fin.elim0))
          ((2 * (0 : ℕ) : ℂ) + 2 * (d0 : ℂ) + 2 * z)) 0 +
      (if 0 + d0 = 0 then
        ∑ n ∈ hfin.toFinset,
          ⟪b n, evalDiffOp b lam d0
            (mulLeftDiffOp B (nablaChainDiffOp S 0 Fin.elim0 Fin.elim0))
            (b n) (sobolevMem_basis b lam _ n)⟫_ℂ
      else 0) = PaperLib.EvenSpectralTriple.cmZeroTerm E (a 0) := by
    rw [PaperLib.EvenSpectralTriple.cmZeroTerm_def, hQ0, hker_eq]
    simp only [d0, hd0, Nat.cast_zero, add_zero, mul_zero, zero_add, ↓reduceIte]
    rfl
  dsimp only at hmr
  rw [hval_eq] at hmr
  refine hasMellinResidue_congr (fun t ht ↦ ?_) hmr
  rw [jloCochain_zero E hreg b lam heig hfin hs0 hsumm a ht.1]
  have hdiff0 : diffOpHeat b lam d0
      (mulLeftDiffOp B (nablaChainDiffOp S 0 Fin.elim0 Fin.elim0)) t = B * heatOp b lam t := by
    rw [diffOpHeat_mulLeftDiffOp, diffOpHeat_def]
    have hsum1 : ∀ f : Fin (d0 + 1) → (H →L[ℂ] H),
        ∑ j, f j = f ⟨0, Nat.succ_pos _⟩ := fun f ↦ by
      rw [Finset.sum_eq_single ⟨0, Nat.succ_pos _⟩]
      · intro j _ hj; exfalso; apply hj; ext; simp [d0] at j ⊢; omega
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum1, nablaChainDiffOp_zero, one_mul, absDiracPowHeat_zero_pow b lam ht.1]
  rw [hdiff0]
  simp only [hd0, add_zero, pow_zero, one_mul]
  rfl

/-- **Positive-degree Mellin residue of the even JLO cochain**: for `1 ≤ q`,
`HasMellinResidue (fun t ↦ jloCochain E b lam t q a)` with residue
`PaperLib.EvenSpectralTriple.cmHigherTerm E q a`. -/
theorem hasMellinResidue_jloCochain_higher {κ : Type*} (E : EvenSpectralTriple A H)
    {p : ℝ} {spec : Set ℂ}
    (hdisc : PaperLib.EvenSpectralTriple.HasDiscreteDimensionSpectrum E p spec)
    (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ n, ∃ hn : b n ∈ E.dirac.domain, E.dirac ⟨b n, hn⟩ = (lam n : ℂ) • b n)
    {q : ℕ} (hq : 1 ≤ q) (a : Fin (2 * q + 1) → A) :
    HasMellinResidue (fun t ↦ jloCochain E b lam t q a)
      (PaperLib.EvenSpectralTriple.cmHigherTerm E q a) := by
  classical
  let S := E.toSpectralTriple
  have hdisc_to :
      PaperLib.SpectralTriple.HasDiscreteDimensionSpectrum S p spec {E.grading} :=
    (PaperLib.EvenSpectralTriple.hasDiscreteDimensionSpectrum_iff E p spec).mp hdisc
  have hdiscS :=
    (PaperLib.SpectralTriple.hasDiscreteDimensionSpectrum_iff S p spec {E.grading}).mp hdisc_to
  have hdim := (PaperLib.SpectralTriple.hasSpectralDimensionLe_iff S p).mp hdiscS.2.1
  have hreg : PaperLib.SpectralTriple.IsRegular S := hdiscS.1
  have hp0 : 0 ≤ p := hdim.1
  have hc : S.IsCompact := hdim.2.1
  have hfin : {k : κ | lam k = 0}.Finite :=
    (finite_abs_eigenvalues_le S hc b lam heig 0).subset fun k hk ↦ by
      have h0 : lam k = 0 := hk
      simp [h0]
  let s : ℝ := p + 1
  have hs0 : 0 ≤ s := by dsimp [s]; linarith
  have hsumm : Summable (fun k : κ ↦ if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s)) :=
    summable_eigenvalue_rpow_neg S hdisc_to b lam heig (by dsimp [s]; linarith)
  let M : ℕ := Nat.ceil s + 1
  have hM_ge_s : s < (M : ℝ) := by
    have h1 : s ≤ (Nat.ceil s : ℝ) := Nat.le_ceil s
    dsimp [M]; push_cast; linarith
  have hM_ge_p : p ≤ (2 * q : ℝ) + (M : ℝ) := by
    have : (0 : ℝ) ≤ (2 * q : ℝ) := by positivity
    dsimp [s] at hM_ge_s; linarith
  let B : H →L[ℂ] H := E.grading * E.rep (a 0)
  have hB_cm : PaperLib.SpectralTriple.InSmoothCMAlgebra S {E.grading} B :=
    PaperLib.SpectralTriple.InSmoothCMAlgebra.mul
      (PaperLib.SpectralTriple.InSmoothCMAlgebra.ofExtra (Set.mem_singleton E.grading))
      (PaperLib.SpectralTriple.InSmoothCMAlgebra.ofRep (a 0))
  let term : (Fin (2 * q) → ℕ) → ℝ → ℂ := fun k t ↦
    ((-1 : ℂ) ^ (∑ i : Fin (2 * q), k i) * cmMultiIndexCoeff k) *
      ((t : ℂ) ^ (q + ∑ i : Fin (2 * q), k i) *
        hilbertTrace (diffOpHeat b lam (∑ i : Fin (2 * q), k i)
          (mulLeftDiffOp B (nablaChainDiffOp S (2 * q) (fun i ↦ a i.succ) k)) t))
  let S_main : ℝ → ℂ := fun t ↦ ∑ k ∈ boundedMultiIndices (2 * q) M, term k t
  let rem : ℝ → ℂ := fun t ↦ jloCochain E b lam t q a - S_main t
  have hterm_bd : ∀ k ∈ boundedMultiIndices (2 * q) M, HasMellinBound (term k) := fun k _ ↦
    hasMellinBound_const_mul _
      (hasMellinBound_rpow_mul_diffOpHeat b lam hfin hs0 hsumm _ _ _)
  have hterm_res : ∀ k ∈ boundedMultiIndices (2 * q) M,
      HasMellinResidue (term k) (PaperLib.EvenSpectralTriple.cmHigherSummand E q a k) :=
    fun k _ ↦ by
      have hP := PaperLib.SpectralTriple.hasPsiOrderLe_nablaCommutatorProd S {E.grading} (2 * q)
        (fun i ↦ a i.succ) k
      have hcont := (hdiscS.2.2.2.2 hP hB_cm).1
      have h1 := hasMellinResidue_diffOpHeat_nablaChain S hreg hc b lam heig hfin hs0 hsumm B
        q (2 * q) (fun i ↦ a i.succ) k hcont
      have hqd_ne : q + ∑ i : Fin (2 * q), k i ≠ 0 := by omega
      simp only [hqd_ne, ↓reduceIte, add_zero] at h1
      have h2 := hasMellinResidue_const_mul
        ((-1 : ℂ) ^ (∑ i : Fin (2 * q), k i) * cmMultiIndexCoeff k) h1
      simpa only [PaperLib.EvenSpectralTriple.cmHigherSummand_def, B, S] using h2
  have hS_bd : HasMellinBound S_main := hasMellinBound_finsetSum _ hterm_bd
  have hS_res : HasMellinResidue S_main (PaperLib.EvenSpectralTriple.cmHigherTerm E q a) := by
    rw [cmHigherTerm_eq_sum_boundedMultiIndices E hdisc hq a hM_ge_p]
    exact hasMellinResidue_finsetSum _ hterm_bd hterm_res
  obtain ⟨C, _, hC⟩ := jloCochain_asymptotic_expansion E hreg b lam heig hfin hs0 hsumm q a M
  have hδ_pos : 0 < (q : ℝ) + ((M + 1 : ℝ) - s) / 2 := by
    have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hrem_cont : ContinuousOn rem (Set.Ioc (0 : ℝ) 1) :=
    ((continuousOn_jloCochain E hreg b lam heig hfin hs0 hsumm q a).mono
      (fun _ (ht : _ ∈ Set.Ioc (0 : ℝ) 1) ↦ ht.1)).sub ((hasMellinBound_iff _).mp hS_bd).1
  have hrem_bd_pos : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      ‖rem t‖ ≤ C * t ^ ((q : ℝ) + ((M + 1 : ℝ) - s) / 2) := fun t ht ↦ by
    have hS_eq : S_main t = ∑ k ∈ boundedMultiIndices (2 * q) M,
        ((-1 : ℂ) ^ (∑ i : Fin (2 * q), k i) * cmMultiIndexCoeff k *
          (t : ℂ) ^ (q + ∑ i : Fin (2 * q), k i)) *
        hilbertTrace (diffOpHeat b lam (∑ i : Fin (2 * q), k i)
          (mulLeftDiffOp B (nablaChainDiffOp S (2 * q) (fun i ↦ a i.succ) k)) t) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [term]; ring
    dsimp only [rem]
    rw [hS_eq]
    exact hC ht.1 ht.2
  have hrem_res : HasMellinResidue rem 0 :=
    hasMellinResidue_of_bound hδ_pos hrem_cont hrem_bd_pos
  have hrem_bd : HasMellinBound rem :=
    hasMellinBound_sub (hasMellinBound_jloCochain E hreg b lam heig hfin hs0 hsumm q a) hS_bd
  have hsum := hasMellinResidue_add hS_bd hrem_bd hS_res hrem_res
  rw [add_zero] at hsum
  exact hasMellinResidue_congr (fun t _ ↦ by dsimp only [rem]; ring) hsum

/-- **Above-dimension vanishing of the Mellin residue of `jloCochain`**:
whenever `p < 2q`, `HasMellinResidue (fun t ↦ jloCochain E b lam t q a) 0`. -/
theorem hasMellinResidue_jloCochain_of_gt {κ : Type*} (E : EvenSpectralTriple A H)
    {p : ℝ} {spec : Set ℂ}
    (hdisc : PaperLib.EvenSpectralTriple.HasDiscreteDimensionSpectrum E p spec)
    (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ n, ∃ hn : b n ∈ E.dirac.domain, E.dirac ⟨b n, hn⟩ = (lam n : ℂ) • b n)
    {q : ℕ} (hgt : p < (2 * q : ℝ)) (a : Fin (2 * q + 1) → A) :
    HasMellinResidue (fun t ↦ jloCochain E b lam t q a) 0 := by
  have hdiscS := (PaperLib.SpectralTriple.hasDiscreteDimensionSpectrum_iff _ _ _ _).mp
    ((PaperLib.EvenSpectralTriple.hasDiscreteDimensionSpectrum_iff _ _ _).mp hdisc)
  have hp0 : 0 ≤ p := ((PaperLib.SpectralTriple.hasSpectralDimensionLe_iff _ _).mp hdiscS.2.1).1
  have hq : 1 ≤ q := by
    by_contra h0
    have hq0 : q = 0 := by omega
    subst hq0
    simp at hgt
    linarith
  have h := hasMellinResidue_jloCochain_higher E hdisc b lam heig hq a
  rwa [cmHigherTerm_eq_zero_of_gt E hdisc hq hgt a] at h

end ConnesMoscoviciResidues

end ConnesMoscovici
end TauCeti
