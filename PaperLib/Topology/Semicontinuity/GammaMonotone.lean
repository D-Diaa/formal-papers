/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Variational.MoscoConvergence

import Mathlib.Analysis.InnerProductSpace.l2Space
import PaperLib.Topology.Semicontinuity.Envelope
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Monotone `Γ`-Convergence and Monotone Mosco Variational Convergence

This module develops monotone `Γ`-convergence in general topological spaces together with monotone
Mosco convergence and variational minimizer convergence in real normed and reflexive normed spaces
(where the weak topology is generally not first-countable):

1. **Monotone and antitone `liminf` / `limsup` identities in complete lattices**:
   - For `Monotone u` (`u : ℕ → α`), `liminf u atTop = ⨆ n, u n` and `limsup u atTop = ⨆ n, u n`.
   - For `Antitone u` (`u : ℕ → α`), `liminf u atTop = ⨅ n, u n` and `limsup u atTop = ⨅ n, u n`.
2. **Topological monotone nondecreasing `Γ`-convergence** (`Monotone F`):
   - Unconditionally on any topological space `X`,
     `gammaLiminf F x = gammaLimsup F x = ⨆ n, gammaLiminf (fun _ ↦ F n) x`.
   - On any `[FirstCountableTopology X]`,
     `TendstoGamma F (fun x ↦ ⨆ n, gammaLiminf (fun _ ↦ F n) x)`.
   - When `∀ n, LowerSemicontinuous (F n)` (without any first-countability hypothesis),
     `TendstoGamma F (fun x ↦ ⨆ n, F n x)`.
3. **Topological monotone nonincreasing `Γ`-convergence** (`Antitone F`):
   - Unconditionally on any topological space `X`,
     `gammaLiminf F x = gammaLimsup F x = gammaLiminf (fun _ y ↦ ⨅ n, F n y) x`, which is the
     greatest lower semicontinuous minorant of `fun y ↦ ⨅ n, F n y`.
   - On any `[FirstCountableTopology X]`,
     `TendstoGamma F (gammaLiminf (fun _ y ↦ ⨅ n, F n y))`.
   - When `LowerSemicontinuous (fun y ↦ ⨅ n, F n y)` (without any first-countability hypothesis),
     `TendstoGamma F (fun y ↦ ⨅ n, F n y)`.
4. **Monotone Mosco convergence and reflexive minimizer convergence**:
   - `PaperLib.Semicontinuity.isWeakSeqLowerSemicontinuousOn_iSup` for indexed pointwise suprema on
     subsets `C ⊆ E`.
   - `PaperLib.Semicontinuity.tendstoMosco_of_monotone_of_isWeakSeqLowerSemicontinuous`: if
     `Monotone F` and each `F n` is sequentially weakly lower semicontinuous on a real seminormed
     space `E`, then `TendstoMosco F (fun x ↦ ⨆ n, F n x)` (even when `WeakSpace ℝ E` is not
     first-countable), with a convex-epigraph corollary and an antitone-constraint indicator version
     `PaperLib.Semicontinuity.tendstoMosco_ite_of_antitone` for `C n` sequentially weakly closed.
   - `PaperLib.Semicontinuity.isUniformNormCoercive_of_monotone`: `Monotone F` and
     `IsNormCoercive (F 0)` imply `IsUniformNormCoercive F`.
   - Reflexive minimizer and compact-embedding convergence theorems (both subsequential without
     uniqueness under feasibility `∃ z, (⨆ n, F n z) < ⊤`, and full-sequence under unique global
     minimizer).
5. **Examples and counterexamples**:
   - `PaperLib.Semicontinuity.tentSeq` on `ℝ`: `Antitone` and continuous, yet `⨅ n, tentSeq n`
     is discontinuous at `0` and strictly exceeds `gammaLiminf tentSeq` at `0` (`0 < 1`).
   - `PaperLib.Semicontinuity.bumpSeq` on `ℝ`: `Monotone` and fails to be lower semicontinuous at
     `0`, `Γ`-converging to `0` while `⨆ n, bumpSeq n 0 = 1`.
   - `PaperLib.Semicontinuity.l2PenaltySeq` on `ℓ²(ℕ) = lp (fun _ : ℕ ↦ ℝ) 2`: non-constant
     monotone sequence of convex, weakly sequentially LSC, coercive functionals on an
     infinite-dimensional Hilbert space whose Mosco limit uniquely attains its minimum at `0`, with
     unique minimizers converging to `0`.

## Main definitions

* `PaperLib.Semicontinuity.tentSeq`: shrinking antitone continuous tent sequence on `ℝ`.
* `PaperLib.Semicontinuity.bumpSeq`: monotone sequence of indicator bumps at `0` on `ℝ`.
* `PaperLib.Semicontinuity.l2PenaltySeq`: monotone quadratic penalty sequence on `ℓ²(ℕ)`.

## Main results

* `PaperLib.Semicontinuity.liminf_eq_iSup_of_monotone`,
  `PaperLib.Semicontinuity.limsup_eq_iSup_of_monotone`,
  `PaperLib.Semicontinuity.limsup_eq_iInf_of_antitone`,
  `PaperLib.Semicontinuity.liminf_eq_iInf_of_antitone`: complete-lattice `liminf`/`limsup`
  identities for monotone and antitone sequences.
* `PaperLib.Semicontinuity.gammaLiminf_eq_iSup_gammaLiminf_const`,
  `PaperLib.Semicontinuity.gammaLimsup_eq_iSup_gammaLiminf_const`,
  `PaperLib.Semicontinuity.gammaLiminf_eq_gammaLimsup_of_monotone`,
  `PaperLib.Semicontinuity.lowerSemicontinuous_iSup_gammaLiminf_const`,
  `PaperLib.Semicontinuity.tendstoGamma_of_monotone`,
  `PaperLib.Semicontinuity.gammaLiminf_eq_iSup_of_monotone_of_lowerSemicontinuous`,
  `PaperLib.Semicontinuity.gammaLimsup_eq_iSup_of_monotone_of_lowerSemicontinuous`,
  `PaperLib.Semicontinuity.tendstoGamma_of_monotone_of_lowerSemicontinuous`: topological monotone
  nondecreasing `Γ`-convergence with and without first-countability.
* `PaperLib.Semicontinuity.gammaLiminf_eq_gammaLiminf_const_iInf`,
  `PaperLib.Semicontinuity.gammaLimsup_eq_gammaLiminf_const_iInf`,
  `PaperLib.Semicontinuity.gammaLiminf_eq_gammaLimsup_of_antitone`,
  `PaperLib.Semicontinuity.isGreatest_gammaLiminf_of_antitone`,
  `PaperLib.Semicontinuity.tendstoGamma_of_antitone`,
  `PaperLib.Semicontinuity.gammaLiminf_eq_iInf_of_antitone_of_lowerSemicontinuous`,
  `PaperLib.Semicontinuity.gammaLimsup_eq_iInf_of_antitone_of_lowerSemicontinuous`,
  `PaperLib.Semicontinuity.tendstoGamma_of_antitone_of_lowerSemicontinuous`: topological antitone
  `Γ`-convergence and lower semicontinuous relaxation characterization.
* `PaperLib.Semicontinuity.isWeakSeqLowerSemicontinuousOn_iSup`,
  `PaperLib.Semicontinuity.tendstoMosco_of_monotone_of_isWeakSeqLowerSemicontinuous`,
  `PaperLib.Semicontinuity.tendstoMosco_of_monotone_of_convex_epigraph`,
  `PaperLib.Semicontinuity.isWeakSeqLowerSemicontinuous_ite_of_isWeakSeqClosed`,
  `PaperLib.Semicontinuity.tendstoMosco_ite_of_antitone`,
  `PaperLib.Semicontinuity.tendstoMosco_ite_const_of_antitone`,
  `PaperLib.Semicontinuity.isUniformNormCoercive_of_monotone`: monotone Mosco convergence and
  uniform coercivity.
* `PaperLib.Semicontinuity.exists_subseq_isMinOn_toWeakSpace_of_monotone`,
  `PaperLib.Semicontinuity.exists_subseq_map_isMinOn_of_monotone`,
  `PaperLib.Semicontinuity.exists_subseq_map_isMinOn_of_monotone_of_isNormCoercive`,
  `PaperLib.Semicontinuity.tendsto_toWeakSpace_of_monotone_of_unique_isMinOn`,
  `PaperLib.Semicontinuity.tendsto_map_of_monotone_of_unique_isMinOn`,
  `PaperLib.Semicontinuity.tendsto_map_of_monotone_of_unique_isMinOn_of_isNormCoercive`:
  subsequential and full-sequence minimizer convergence on reflexive normed spaces.
* `PaperLib.Semicontinuity.not_lowerSemicontinuousAt_iInf_tentSeq_zero`,
  `PaperLib.Semicontinuity.tendstoGamma_tentSeq_zero`,
  `PaperLib.Semicontinuity.gammaLiminf_tentSeq_zero_lt_iInf`,
  `PaperLib.Semicontinuity.not_lowerSemicontinuousAt_bumpSeq_zero`,
  `PaperLib.Semicontinuity.not_tendstoGamma_bumpSeq_iSup`,
  `PaperLib.Semicontinuity.tendstoMosco_l2PenaltySeq`,
  `PaperLib.Semicontinuity.tendsto_toWeakSpace_l2PenaltySeq_minimizers`,
  `PaperLib.Semicontinuity.not_finiteDimensional_l2`: sharpness counterexamples and an
  infinite-dimensional example on `ℓ²(ℕ)`.

## References

* G. Dal Maso, *An Introduction to $\Gamma$-Convergence*, Progress in Nonlinear Differential
  Equations and Their Applications **8**, Birkhäuser Boston, 1993,
  DOI: `10.1007/978-1-4612-0327-8`, ISBN `9781461203278`.
* A. Braides, *$\Gamma$-Convergence for Beginners*, Oxford Lecture Series in Mathematics and
  Its Applications **22**, Oxford University Press, 2002,
  DOI: `10.1093/acprof:oso/9780198507840.001.0001`, ISBN `9780198507840`.
* R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Grundlehren der mathematischen
  Wissenschaften **317**, Springer, Berlin, 1998, DOI: `10.1007/978-3-642-02431-3`,
  ISBN `9783642024313`.
* U. Mosco, *Convergence of convex sets and of solutions of variational inequalities*,
  Advances in Mathematics **3** (1969), 510–585, DOI: `10.1016/0001-8708(69)90009-7`.

## Tags

Gamma-convergence, Mosco convergence, monotone functionals, variational convergence,
lower semicontinuity
-/

public section

open Bornology Filter Function Metric Set TauCeti Topology
open scoped ENNReal InnerProductSpace

namespace PaperLib.Semicontinuity

/-! ### Monotone and antitone `liminf` / `limsup` identities in complete lattices -/

section CompleteLatticeSequences

variable {α : Type*} [CompleteLattice α]

/-- The `liminf` of a monotone sequence in a complete lattice equals its pointwise supremum. -/
theorem liminf_eq_iSup_of_monotone {u : ℕ → α} (hu : Monotone u) :
    liminf u atTop = ⨆ n, u n := by
  rw [liminf_eq_iSup_iInf_of_nat]
  refine iSup_congr fun n ↦ le_antisymm ?_ ?_
  · exact iInf₂_le n le_rfl
  · exact le_iInf₂ fun m hm ↦ hu hm

/-- The `limsup` of a monotone sequence in a complete lattice equals its pointwise supremum. -/
theorem limsup_eq_iSup_of_monotone {u : ℕ → α} (hu : Monotone u) :
    limsup u atTop = ⨆ n, u n :=
  le_antisymm limsup_le_iSup ((liminf_eq_iSup_of_monotone hu).symm.trans_le liminf_le_limsup)

/-- The `limsup` of an antitone sequence in a complete lattice equals its pointwise infimum. -/
theorem limsup_eq_iInf_of_antitone {u : ℕ → α} (hu : Antitone u) :
    limsup u atTop = ⨅ n, u n := by
  rw [limsup_eq_iInf_iSup_of_nat]
  refine iInf_congr fun n ↦ le_antisymm ?_ ?_
  · exact iSup₂_le fun m hm ↦ hu hm
  · exact le_iSup_of_le n (le_iSup_of_le le_rfl le_rfl)

/-- The `liminf` of an antitone sequence in a complete lattice equals its pointwise infimum. -/
theorem liminf_eq_iInf_of_antitone {u : ℕ → α} (hu : Antitone u) :
    liminf u atTop = ⨅ n, u n :=
  le_antisymm ((liminf_le_limsup (u := u)).trans (limsup_eq_iInf_of_antitone hu).le) iInf_le_liminf

end CompleteLatticeSequences

/-! ### Topological monotone nondecreasing `Γ`-convergence -/

section MonotoneGamma

private lemma monotone_biInf_of_monotone {X : Type*} {F : ℕ → X → EReal} (hF : Monotone F)
    (s : Set X) : Monotone fun n ↦ ⨅ y ∈ s, F n y :=
  fun _ _ hmn ↦ iInf₂_mono fun y _ ↦ hF hmn y

private lemma iSup_nhds_iSup_biInf_eq {X : Type*} [TopologicalSpace X]
    (F : ℕ → X → EReal) (x : X) :
    ⨆ s ∈ 𝓝 x, ⨆ n, ⨅ y ∈ s, F n y = ⨆ n, gammaLiminf (fun _ ↦ F n) x :=
  calc ⨆ s ∈ 𝓝 x, ⨆ n, ⨅ y ∈ s, F n y
      = ⨆ s, ⨆ n, ⨆ (_ : s ∈ 𝓝 x), ⨅ y ∈ s, F n y := iSup_congr fun _ ↦ iSup_comm
    _ = ⨆ n, ⨆ s ∈ 𝓝 x, ⨅ y ∈ s, F n y := iSup_comm
    _ = ⨆ n, gammaLiminf (fun _ ↦ F n) x :=
        iSup_congr fun n ↦ (_root_.gammaLiminf_const (F n) x).symm

variable {X : Type*} [TopologicalSpace X]

/-- **Dal Maso Proposition 5.4 (lower `Γ`-limit of a monotone increasing sequence).**
For any monotone nondecreasing sequence `F : ℕ → X → EReal` on an arbitrary topological space `X`,
`gammaLiminf F x = ⨆ n, gammaLiminf (fun _ ↦ F n) x`. -/
theorem gammaLiminf_eq_iSup_gammaLiminf_const {F : ℕ → X → EReal} (hF : Monotone F) (x : X) :
    gammaLiminf F x = ⨆ n, gammaLiminf (fun _ ↦ F n) x := by
  rw [gammaLiminf_def]
  simp_rw [liminf_eq_iSup_of_monotone (monotone_biInf_of_monotone hF _)]
  exact iSup_nhds_iSup_biInf_eq F x

/-- **Dal Maso Proposition 5.4 (upper `Γ`-limit of a monotone increasing sequence).**
For any monotone nondecreasing sequence `F : ℕ → X → EReal` on an arbitrary topological space `X`,
`gammaLimsup F x = ⨆ n, gammaLiminf (fun _ ↦ F n) x`. -/
theorem gammaLimsup_eq_iSup_gammaLiminf_const {F : ℕ → X → EReal} (hF : Monotone F) (x : X) :
    gammaLimsup F x = ⨆ n, gammaLiminf (fun _ ↦ F n) x := by
  rw [gammaLimsup_def]
  simp_rw [limsup_eq_iSup_of_monotone (monotone_biInf_of_monotone hF _)]
  exact iSup_nhds_iSup_biInf_eq F x

/-- For any monotone nondecreasing sequence `F : ℕ → X → EReal` on an arbitrary topological space
`X`, the lower and upper `Γ`-limits coincide. -/
theorem gammaLiminf_eq_gammaLimsup_of_monotone {F : ℕ → X → EReal} (hF : Monotone F) :
    gammaLiminf F = gammaLimsup F := by
  ext x
  rw [gammaLiminf_eq_iSup_gammaLiminf_const hF x, gammaLimsup_eq_iSup_gammaLiminf_const hF x]

/-- The pointwise supremum of constant-sequence `Γ`-relaxations
`x ↦ ⨆ n, gammaLiminf (fun _ ↦ F n) x` is always lower semicontinuous. -/
theorem lowerSemicontinuous_iSup_gammaLiminf_const (F : ℕ → X → EReal) :
    LowerSemicontinuous (fun x ↦ ⨆ n, gammaLiminf (fun _ ↦ F n) x) :=
  lowerSemicontinuous_iSup fun n ↦ lowerSemicontinuous_gammaLiminf (fun _ ↦ F n)

/-- On a first-countable topological space `X`, every monotone nondecreasing sequence
`F : ℕ → X → EReal` `Γ`-converges to `fun x ↦ ⨆ n, gammaLiminf (fun _ ↦ F n) x`. -/
theorem tendstoGamma_of_monotone [FirstCountableTopology X] {F : ℕ → X → EReal} (hF : Monotone F) :
    TendstoGamma F (fun x ↦ ⨆ n, gammaLiminf (fun _ ↦ F n) x) :=
  tendstoGamma_iff_gammaLiminf_eq_and_gammaLimsup_eq.2
    ⟨funext (gammaLiminf_eq_iSup_gammaLiminf_const hF),
      funext (gammaLimsup_eq_iSup_gammaLiminf_const hF)⟩

/-- If `F : ℕ → X → EReal` is monotone nondecreasing and each `F n` is lower semicontinuous, then
`gammaLiminf F x = ⨆ n, F n x` on any topological space `X`. -/
theorem gammaLiminf_eq_iSup_of_monotone_of_lowerSemicontinuous {F : ℕ → X → EReal} (hF : Monotone F)
    (hlsc : ∀ n, LowerSemicontinuous (F n)) :
    gammaLiminf F = fun x ↦ ⨆ n, F n x := by
  ext x
  rw [gammaLiminf_eq_iSup_gammaLiminf_const hF x]
  exact iSup_congr fun n ↦ _root_.gammaLiminf_const_eq_of_lowerSemicontinuousAt (hlsc n x)

/-- If `F : ℕ → X → EReal` is monotone nondecreasing and each `F n` is lower semicontinuous, then
`gammaLimsup F x = ⨆ n, F n x` on any topological space `X`. -/
theorem gammaLimsup_eq_iSup_of_monotone_of_lowerSemicontinuous {F : ℕ → X → EReal} (hF : Monotone F)
    (hlsc : ∀ n, LowerSemicontinuous (F n)) :
    gammaLimsup F = fun x ↦ ⨆ n, F n x := by
  rw [← gammaLiminf_eq_gammaLimsup_of_monotone hF]
  exact gammaLiminf_eq_iSup_of_monotone_of_lowerSemicontinuous hF hlsc

/-- **Monotone `Γ`-convergence without first-countability.** If `F : ℕ → X → EReal` is monotone
nondecreasing and each `F n` is lower semicontinuous on an arbitrary topological space `X` (not
assumed first-countable), then `TendstoGamma F (fun x ↦ ⨆ n, F n x)`. -/
theorem tendstoGamma_of_monotone_of_lowerSemicontinuous {F : ℕ → X → EReal} (hF : Monotone F)
    (hlsc : ∀ n, LowerSemicontinuous (F n)) :
    TendstoGamma F (fun x ↦ ⨆ n, F n x) := by
  refine ⟨fun x u hu ↦ ?_, fun x ↦ ⟨fun _ ↦ x, tendsto_const_nhds, ?_⟩⟩
  · have hinf : gammaLiminf F x ≤ liminf (fun n ↦ F n (u n)) atTop := gammaLiminf_le_liminf hu
    rwa [gammaLiminf_eq_iSup_of_monotone_of_lowerSemicontinuous hF hlsc] at hinf
  · rw [limsup_eq_iSup_of_monotone fun _ _ hmn ↦ hF hmn x]

end MonotoneGamma

/-! ### Topological monotone nonincreasing `Γ`-convergence -/

section AntitoneGamma

private lemma antitone_biInf_of_antitone {X : Type*} {F : ℕ → X → EReal} (hF : Antitone F)
    (s : Set X) : Antitone fun n ↦ ⨅ y ∈ s, F n y :=
  fun _ _ hmn ↦ iInf₂_mono fun y _ ↦ hF hmn y

private lemma iInf_nat_biInf_eq {X : Type*} (F : ℕ → X → EReal) (s : Set X) :
    (⨅ n, ⨅ y ∈ s, F n y) = ⨅ y ∈ s, ⨅ n, F n y := by
  rw [iInf_comm]
  exact iInf_congr fun _ ↦ iInf_comm

variable {X : Type*} [TopologicalSpace X]

/-- **Dal Maso Proposition 5.7 (lower `Γ`-limit of a monotone decreasing sequence).**
For any antitone sequence `F : ℕ → X → EReal` on an arbitrary topological space `X`,
`gammaLiminf F x = gammaLiminf (fun _ y ↦ ⨅ n, F n y) x`. -/
theorem gammaLiminf_eq_gammaLiminf_const_iInf {F : ℕ → X → EReal} (hF : Antitone F) (x : X) :
    gammaLiminf F x = gammaLiminf (fun _ y ↦ ⨅ n, F n y) x := by
  rw [gammaLiminf_def, _root_.gammaLiminf_const]
  refine iSup_congr fun s ↦ iSup_congr fun _ ↦ ?_
  rw [liminf_eq_iInf_of_antitone (antitone_biInf_of_antitone hF s), iInf_nat_biInf_eq]

/-- **Dal Maso Proposition 5.7 (upper `Γ`-limit of a monotone decreasing sequence).**
For any antitone sequence `F : ℕ → X → EReal` on an arbitrary topological space `X`,
`gammaLimsup F x = gammaLiminf (fun _ y ↦ ⨅ n, F n y) x`. -/
theorem gammaLimsup_eq_gammaLiminf_const_iInf {F : ℕ → X → EReal} (hF : Antitone F) (x : X) :
    gammaLimsup F x = gammaLiminf (fun _ y ↦ ⨅ n, F n y) x := by
  rw [gammaLimsup_def, _root_.gammaLiminf_const]
  refine iSup_congr fun s ↦ iSup_congr fun _ ↦ ?_
  rw [limsup_eq_iInf_of_antitone (antitone_biInf_of_antitone hF s), iInf_nat_biInf_eq]

/-- For any antitone sequence `F : ℕ → X → EReal` on an arbitrary topological space `X`, the lower
and upper `Γ`-limits coincide. -/
theorem gammaLiminf_eq_gammaLimsup_of_antitone {F : ℕ → X → EReal} (hF : Antitone F) :
    gammaLiminf F = gammaLimsup F := by
  ext x
  rw [gammaLiminf_eq_gammaLiminf_const_iInf hF x, gammaLimsup_eq_gammaLiminf_const_iInf hF x]

/-- On any topological space `X`, the common `Γ`-limit `gammaLiminf F` of an antitone sequence
`F : ℕ → X → EReal` is the greatest lower semicontinuous minorant of the pointwise infimum
`fun y ↦ ⨅ n, F n y`. -/
theorem isGreatest_gammaLiminf_of_antitone {F : ℕ → X → EReal} (hF : Antitone F) :
    IsGreatest {g : X → EReal | LowerSemicontinuous g ∧ g ≤ fun y ↦ ⨅ n, F n y}
      (gammaLiminf F) := by
  have heq : gammaLiminf F = gammaLiminf (fun _ y ↦ ⨅ n, F n y) :=
    funext (gammaLiminf_eq_gammaLiminf_const_iInf hF)
  exact heq ▸ _root_.isGreatest_gammaLiminf_const (fun y ↦ ⨅ n, F n y)

/-- On a first-countable topological space `X`, every antitone sequence `F : ℕ → X → EReal`
`Γ`-converges to `gammaLiminf (fun _ y ↦ ⨅ n, F n y)`. -/
theorem tendstoGamma_of_antitone [FirstCountableTopology X] {F : ℕ → X → EReal} (hF : Antitone F) :
    TendstoGamma F (gammaLiminf (fun _ y ↦ ⨅ n, F n y)) :=
  tendstoGamma_iff_gammaLiminf_eq_and_gammaLimsup_eq.2
    ⟨funext (gammaLiminf_eq_gammaLiminf_const_iInf hF),
      funext (gammaLimsup_eq_gammaLiminf_const_iInf hF)⟩

/-- If `F : ℕ → X → EReal` is antitone and its pointwise infimum `fun y ↦ ⨅ n, F n y` is lower
semicontinuous, then `gammaLiminf F = fun y ↦ ⨅ n, F n y` on any topological space `X`. -/
theorem gammaLiminf_eq_iInf_of_antitone_of_lowerSemicontinuous {F : ℕ → X → EReal} (hF : Antitone F)
    (hlsc : LowerSemicontinuous (fun y ↦ ⨅ n, F n y)) :
    gammaLiminf F = fun y ↦ ⨅ n, F n y := by
  ext x
  rw [gammaLiminf_eq_gammaLiminf_const_iInf hF x]
  exact _root_.gammaLiminf_const_eq_of_lowerSemicontinuousAt (hlsc x)

/-- If `F : ℕ → X → EReal` is antitone and its pointwise infimum `fun y ↦ ⨅ n, F n y` is lower
semicontinuous, then `gammaLimsup F = fun y ↦ ⨅ n, F n y` on any topological space `X`. -/
theorem gammaLimsup_eq_iInf_of_antitone_of_lowerSemicontinuous {F : ℕ → X → EReal} (hF : Antitone F)
    (hlsc : LowerSemicontinuous (fun y ↦ ⨅ n, F n y)) :
    gammaLimsup F = fun y ↦ ⨅ n, F n y := by
  rw [← gammaLiminf_eq_gammaLimsup_of_antitone hF]
  exact gammaLiminf_eq_iInf_of_antitone_of_lowerSemicontinuous hF hlsc

/-- **Antitone `Γ`-convergence without first-countability.** If `F : ℕ → X → EReal` is antitone on
an arbitrary topological space `X` and its pointwise infimum `fun y ↦ ⨅ n, F n y` is lower
semicontinuous, then `TendstoGamma F (fun y ↦ ⨅ n, F n y)`. -/
theorem tendstoGamma_of_antitone_of_lowerSemicontinuous {F : ℕ → X → EReal} (hF : Antitone F)
    (hlsc : LowerSemicontinuous (fun y ↦ ⨅ n, F n y)) :
    TendstoGamma F (fun y ↦ ⨅ n, F n y) := by
  refine ⟨fun x u hu ↦ ?_, fun x ↦ ⟨fun _ ↦ x, tendsto_const_nhds, ?_⟩⟩
  · have hinf : gammaLiminf F x ≤ liminf (fun n ↦ F n (u n)) atTop := gammaLiminf_le_liminf hu
    rwa [gammaLiminf_eq_iInf_of_antitone_of_lowerSemicontinuous hF hlsc] at hinf
  · rw [limsup_eq_iInf_of_antitone fun _ _ hmn ↦ hF hmn x]

end AntitoneGamma

/-! ### Monotone Mosco convergence and reflexive variational minimizers -/

section MonotoneMosco

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Arbitrary indexed pointwise suprema preserve sequential weak lower semicontinuity on any
subset `C ⊆ E`. -/
theorem isWeakSeqLowerSemicontinuousOn_iSup {ι : Type*} {C : Set E} {φ : ι → E → EReal}
    (hφ : ∀ i, IsWeakSeqLowerSemicontinuousOn (φ i) C) :
    IsWeakSeqLowerSemicontinuousOn (fun x ↦ ⨆ i, φ i x) C := by
  rw [isWeakSeqLowerSemicontinuousOn_iff]
  intro x hx u hu hlim
  exact (iSup_mono fun i ↦ (isWeakSeqLowerSemicontinuousOn_iff.1 (hφ i)) hx hu hlim).trans
    (iSup_liminf_le_liminf_iSup (u := fun i n ↦ φ i (u n)))

/-- **Monotone Mosco convergence without weak first-countability.** On any real seminormed space
`E`, if `F : ℕ → E → EReal` is monotone nondecreasing and every `F n` is sequentially weakly lower
semicontinuous, then `F` Mosco-converges to `fun x ↦ ⨆ n, F n x`. -/
theorem tendstoMosco_of_monotone_of_isWeakSeqLowerSemicontinuous {F : ℕ → E → EReal}
    (hF : Monotone F) (hlsc : ∀ n, IsWeakSeqLowerSemicontinuous (F n)) :
    TendstoMosco F (fun x ↦ ⨆ n, F n x) := by
  rw [tendstoMosco_iff]
  refine ⟨fun x u hu ↦ iSup_le fun k ↦ ?_, fun x ↦ ⟨fun _ ↦ x, tendsto_const_nhds, ?_⟩⟩
  · have hk : F k x ≤ liminf (fun n ↦ F k (u n)) atTop :=
      (isWeakSeqLowerSemicontinuous_iff.1 (hlsc k)) hu
    refine hk.trans (liminf_le_liminf ?_)
    filter_upwards [eventually_ge_atTop k] with n hn
    exact hF hn (u n)
  · rw [limsup_eq_iSup_of_monotone fun _ _ hmn ↦ hF hmn x]

/-- Convex norm-lower-semicontinuous specialization of monotone Mosco convergence: on any real
seminormed space `E`, if `F : ℕ → E → EReal` is monotone nondecreasing and every `F n` is norm
lower semicontinuous with convex real epigraph, then `F` Mosco-converges to `fun x ↦ ⨆ n, F n x`. -/
theorem tendstoMosco_of_monotone_of_convex_epigraph {F : ℕ → E → EReal} (hF : Monotone F)
    (hconv : ∀ n, Convex ℝ {p : E × ℝ | F n p.1 ≤ p.2})
    (hlsc : ∀ n, LowerSemicontinuous (F n)) :
    TendstoMosco F (fun x ↦ ⨆ n, F n x) :=
  tendstoMosco_of_monotone_of_isWeakSeqLowerSemicontinuous hF
    fun n ↦ (hlsc n).isWeakSeqLowerSemicontinuous_of_convex_epigraph (hconv n)

/-- Extending a sequentially weakly lower semicontinuous functional on a sequentially weakly closed
set `C ⊆ E` by `⊤` outside `C` yields a globally sequentially weakly lower semicontinuous
functional on `E`. -/
theorem isWeakSeqLowerSemicontinuous_ite_of_isWeakSeqClosed {C : Set E} [DecidablePred (· ∈ C)]
    {G : E → EReal} (hC : IsWeakSeqClosed C) (hG : IsWeakSeqLowerSemicontinuousOn G C) :
    IsWeakSeqLowerSemicontinuous (fun x ↦ if x ∈ C then G x else (⊤ : EReal)) := by
  rw [isWeakSeqLowerSemicontinuous_iff]
  intro x u hu
  let φ : E → EReal := fun y ↦ if y ∈ C then G y else ⊤
  by_contra! hlt
  obtain ⟨c, hlim_lt, hc_lt⟩ := exists_between hlt
  obtain ⟨σ, hσ, hσc⟩ :=
    extraction_of_frequently_atTop (frequently_lt_of_liminf_lt (by isBoundedDefault) hlim_lt)
  have hc_top : c < ⊤ := hc_lt.trans_le le_top
  have huσ_mem (k : ℕ) : u (σ k) ∈ C := by
    by_contra hnot
    have hlt_top : φ (u (σ k)) < ⊤ := (hσc k).trans hc_top
    dsimp only [φ] at hlt_top
    rw [ite_eq_right hnot] at hlt_top
    exact lt_irrefl ⊤ hlt_top
  have huσ_weak : Tendsto (fun k ↦ toWeakSpace ℝ E (u (σ k))) atTop (𝓝 (toWeakSpace ℝ E x)) :=
    hu.comp hσ.tendsto_atTop
  have hxC : x ∈ C := (isWeakSeqClosed_iff.1 hC) huσ_mem huσ_weak
  have hGx : G x ≤ liminf (fun k ↦ G (u (σ k))) atTop :=
    (isWeakSeqLowerSemicontinuousOn_iff.1 hG) hxC huσ_mem huσ_weak
  have hφx : φ x = G x := ite_eq_left hxC
  have hφu (k : ℕ) : φ (u (σ k)) = G (u (σ k)) := ite_eq_left (huσ_mem k)
  have hle_c : liminf (fun k ↦ φ (u (σ k))) atTop ≤ c :=
    (liminf_le_liminf (Eventually.of_forall fun k ↦ (hσc k).le)).trans_eq (liminf_const c)
  have hφ_le_c : φ x ≤ c := by
    calc φ x = G x := hφx
      _ ≤ liminf (fun k ↦ G (u (σ k))) atTop := hGx
      _ = liminf (fun k ↦ φ (u (σ k))) atTop := by simp_rw [hφu]
      _ ≤ c := hle_c
  exact hc_lt.not_ge hφ_le_c

/-- **Monotone Mosco convergence for nested constraint sets.** Let `C : ℕ → Set E` be an antitone
sequence of sequentially weakly closed subsets of `E`, and let `G : ℕ → E → EReal` be monotone
nondecreasing with each `G n` sequentially weakly lower semicontinuous on `C n`. Then the
constrained functionals `if x ∈ C n then G n x else ⊤` Mosco-converge to
`if x ∈ ⋂ n, C n then ⨆ n, G n x else ⊤`. -/
theorem tendstoMosco_ite_of_antitone {C : ℕ → Set E}
    [∀ n, DecidablePred (· ∈ C n)] [DecidablePred (· ∈ ⋂ n, C n)]
    (hC_anti : Antitone C) (hC_closed : ∀ n, IsWeakSeqClosed (C n))
    {G : ℕ → E → EReal} (hG_mono : Monotone G)
    (hG_lsc : ∀ n, IsWeakSeqLowerSemicontinuousOn (G n) (C n)) :
    TendstoMosco
      (fun n x ↦ if x ∈ C n then G n x else (⊤ : EReal))
      (fun x ↦ if x ∈ ⋂ n, C n then ⨆ n, G n x else (⊤ : EReal)) := by
  let F : ℕ → E → EReal := fun n x ↦ if x ∈ C n then G n x else ⊤
  have hF_mono : Monotone F := fun m n hmn x ↦ by
    by_cases hxn : x ∈ C n
    · have hxm : x ∈ C m := hC_anti hmn hxn
      simp only [F, hxn, hxm, ↓reduceIte]
      exact hG_mono hmn x
    · simp only [F, hxn, ↓reduceIte, le_top]
  have hF_lsc (n : ℕ) : IsWeakSeqLowerSemicontinuous (F n) :=
    isWeakSeqLowerSemicontinuous_ite_of_isWeakSeqClosed (hC_closed n) (hG_lsc n)
  have hsup_eq : (fun x ↦ ⨆ n, F n x) =
      (fun x ↦ if x ∈ ⋂ n, C n then ⨆ n, G n x else (⊤ : EReal)) := by
    ext x
    by_cases hx : x ∈ ⋂ n, C n
    · have hxn (n : ℕ) : x ∈ C n := mem_iInter.1 hx n
      simp only [hx, ↓reduceIte, F, hxn]
    · simp only [hx, ↓reduceIte]
      obtain ⟨n₀, hn₀⟩ := by simpa only [mem_iInter, not_forall] using hx
      have htop : F n₀ x = ⊤ := by simp only [F, hn₀, ↓reduceIte]
      exact top_le_iff.1 (htop ▸ le_iSup (fun n ↦ F n x) n₀)
  exact hsup_eq ▸ tendstoMosco_of_monotone_of_isWeakSeqLowerSemicontinuous hF_mono hF_lsc

/-- Specialization of `PaperLib.Semicontinuity.tendstoMosco_ite_of_antitone` to a fixed objective
`G : E → EReal` that is sequentially weakly lower semicontinuous on `C 0`. -/
theorem tendstoMosco_ite_const_of_antitone {C : ℕ → Set E}
    [∀ n, DecidablePred (· ∈ C n)] [DecidablePred (· ∈ ⋂ n, C n)]
    (hC_anti : Antitone C) (hC_closed : ∀ n, IsWeakSeqClosed (C n))
    {G : E → EReal} (hG_lsc : IsWeakSeqLowerSemicontinuousOn G (C 0)) :
    TendstoMosco
      (fun n x ↦ if x ∈ C n then G x else (⊤ : EReal))
      (fun x ↦ if x ∈ ⋂ n, C n then G x else (⊤ : EReal)) := by
  have hG_eq : (fun x ↦ if x ∈ ⋂ n, C n then ⨆ _ : ℕ, G x else (⊤ : EReal)) =
      fun x ↦ if x ∈ ⋂ n, C n then G x else (⊤ : EReal) := by
    ext x
    by_cases hx : x ∈ ⋂ n, C n
    · simp only [hx, ↓reduceIte, ciSup_const]
    · simp only [hx, ↓reduceIte]
  exact hG_eq ▸ tendstoMosco_ite_of_antitone hC_anti hC_closed (fun _ _ _ _ ↦ le_rfl)
    fun n ↦ hG_lsc.mono (hC_anti (Nat.zero_le n))

end MonotoneMosco

section MonotoneCoercivityAndMinimizers

/-- A monotone nondecreasing sequence `F : ℕ → E → EReal` whose initial term `F 0` is
norm-coercive is uniformly norm-coercive. -/
theorem isUniformNormCoercive_of_monotone {E : Type*} [SeminormedAddCommGroup E]
    {F : ℕ → E → EReal} (hF : Monotone F) (h0 : IsNormCoercive (F 0)) :
    IsUniformNormCoercive F :=
  (isUniformNormCoercive_const_iff.2 h0).mono fun n x ↦ hF (Nat.zero_le n) x

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma tendsto_apply_of_tendstoMosco_isMinOn
    (hE : Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {F : ℕ → E → EReal} (hM : TendstoMosco F (fun x ↦ ⨆ n, F n x))
    (hcoerc : IsUniformNormCoercive F)
    {x₀ : E} (hmin : IsMinOn (fun x ↦ ⨆ n, F n x) univ x₀)
    {u : ℕ → E} (hu : ∀ n, IsMinOn (F n) univ (u n)) :
    Tendsto (fun n ↦ F n (u n)) atTop (𝓝 (⨆ n, F n x₀)) := by
  have hFu (n : ℕ) : (⨅ x, F n x) = F n (u n) :=
    le_antisymm (iInf_le (F n) (u n)) (le_iInf fun y ↦ hu n (mem_univ y))
  have hf_eq : (⨅ x, ⨆ n, F n x) = ⨆ n, F n x₀ :=
    le_antisymm (iInf_le (fun x ↦ ⨆ n, F n x) x₀) (le_iInf fun y ↦ hmin (mem_univ y))
  simpa only [hFu, hf_eq] using hM.tendsto_iInf hE hcoerc

/-- **Minimizer subsequence convergence for monotone sequences on reflexive spaces (without
uniqueness).** Let `E` be reflexive, `F : ℕ → E → EReal` monotone nondecreasing with each `F n`
sequentially weakly lower semicontinuous, `F` uniformly norm-coercive, and feasible at some point
`(⨆ n, F n z) < ⊤`. Then any sequence `u n` of global minimizers of `F n` has a subsequence
converging weakly to a global minimizer `x₀` of `⨆ n, F n`, and the minimal values satisfy
`F n (u n) → ⨆ n, F n x₀`. -/
theorem exists_subseq_isMinOn_toWeakSpace_of_monotone
    (hE : Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {F : ℕ → E → EReal} (hF : Monotone F) (hlsc : ∀ n, IsWeakSeqLowerSemicontinuous (F n))
    (hcoerc : IsUniformNormCoercive F) (hfeas : ∃ z : E, (⨆ n, F n z) < ⊤)
    {u : ℕ → E} (hu : ∀ n, IsMinOn (F n) univ (u n)) :
    ∃ x₀ : E, ∃ σ : ℕ → ℕ, StrictMono σ ∧
      IsMinOn (fun x ↦ ⨆ n, F n x) univ x₀ ∧
      Tendsto (fun k ↦ toWeakSpace ℝ E (u (σ k))) atTop (𝓝 (toWeakSpace ℝ E x₀)) ∧
      Tendsto (fun n ↦ F n (u n)) atTop (𝓝 (⨆ n, F n x₀)) := by
  have hM : TendstoMosco F (fun x ↦ ⨆ n, F n x) :=
    tendstoMosco_of_monotone_of_isWeakSeqLowerSemicontinuous hF hlsc
  obtain ⟨z, hz⟩ := hfeas
  obtain ⟨t, hzt⟩ : ∃ t : ℝ, (⨆ n, F n z) ≤ (t : EReal) := by
    induction hfz : ⨆ n, F n z with
    | bot => exact ⟨0, bot_le⟩
    | coe r => exact ⟨r, le_rfl⟩
    | top => exact False.elim (lt_irrefl ⊤ (hfz ▸ hz))
  obtain ⟨R, hR⟩ := (isUniformNormCoercive_iff.1 hcoerc) t
  have hu_bdd : IsBounded (range u) := isBounded_iff_forall_norm_le.2 ⟨R, by
    rintro _ ⟨n, rfl⟩
    exact hR n (u n) (((hu n (mem_univ z)).trans (le_iSup (fun m ↦ F m z) n)).trans hzt)⟩
  obtain ⟨x₀, σ, hσ, hx₀_weak⟩ := TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure
    (TauCeti.isCompact_closure_toWeakSpace_of_isBounded hE hu_bdd) (fun n ↦ mem_range_self n)
  have hmin : IsMinOn (fun x ↦ ⨆ n, F n x) univ x₀ :=
    hM.isMinOn_of_tendsto_toWeakSpace hu hσ.tendsto_atTop hx₀_weak
  exact ⟨x₀, σ, hσ, hmin, hx₀_weak,
    tendsto_apply_of_tendstoMosco_isMinOn hE hM hcoerc hmin hu⟩

/-- **Compact-embedding minimizer subsequence convergence for monotone sequences.** Under the
hypotheses of `PaperLib.Semicontinuity.exists_subseq_isMinOn_toWeakSpace_of_monotone`, any map
`T : E → Y` sending weakly convergent sequences in `E` to convergent sequences in `Y` maps the
extracted subsequence `u (σ k)` to a sequence converging to `T x₀`. -/
theorem exists_subseq_map_isMinOn_of_monotone
    (hE : Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {F : ℕ → E → EReal} (hF : Monotone F) (hlsc : ∀ n, IsWeakSeqLowerSemicontinuous (F n))
    (hcoerc : IsUniformNormCoercive F) (hfeas : ∃ z : E, (⨆ n, F n z) < ⊤)
    {u : ℕ → E} (hu : ∀ n, IsMinOn (F n) univ (u n))
    {Y : Type*} [TopologicalSpace Y] {T : E → Y}
    (hT : ∀ ⦃x : E⦄ ⦃v : ℕ → E⦄,
      Tendsto (fun n ↦ toWeakSpace ℝ E (v n)) atTop (𝓝 (toWeakSpace ℝ E x)) →
      Tendsto (fun n ↦ T (v n)) atTop (𝓝 (T x))) :
    ∃ x₀ : E, ∃ σ : ℕ → ℕ, StrictMono σ ∧
      IsMinOn (fun x ↦ ⨆ n, F n x) univ x₀ ∧
      Tendsto (fun k ↦ toWeakSpace ℝ E (u (σ k))) atTop (𝓝 (toWeakSpace ℝ E x₀)) ∧
      Tendsto (fun k ↦ T (u (σ k))) atTop (𝓝 (T x₀)) ∧
      Tendsto (fun n ↦ F n (u n)) atTop (𝓝 (⨆ n, F n x₀)) := by
  obtain ⟨x₀, σ, hσ, hmin, hx₀_weak, hval⟩ :=
    exists_subseq_isMinOn_toWeakSpace_of_monotone hE hF hlsc hcoerc hfeas hu
  exact ⟨x₀, σ, hσ, hmin, hx₀_weak, hT hx₀_weak, hval⟩

/-- Specialization of `PaperLib.Semicontinuity.exists_subseq_map_isMinOn_of_monotone` assuming
norm coercivity of the initial functional `F 0`. -/
theorem exists_subseq_map_isMinOn_of_monotone_of_isNormCoercive
    (hE : Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {F : ℕ → E → EReal} (hF : Monotone F) (hlsc : ∀ n, IsWeakSeqLowerSemicontinuous (F n))
    (h0 : IsNormCoercive (F 0)) (hfeas : ∃ z : E, (⨆ n, F n z) < ⊤)
    {u : ℕ → E} (hu : ∀ n, IsMinOn (F n) univ (u n))
    {Y : Type*} [TopologicalSpace Y] {T : E → Y}
    (hT : ∀ ⦃x : E⦄ ⦃v : ℕ → E⦄,
      Tendsto (fun n ↦ toWeakSpace ℝ E (v n)) atTop (𝓝 (toWeakSpace ℝ E x)) →
      Tendsto (fun n ↦ T (v n)) atTop (𝓝 (T x))) :
    ∃ x₀ : E, ∃ σ : ℕ → ℕ, StrictMono σ ∧
      IsMinOn (fun x ↦ ⨆ n, F n x) univ x₀ ∧
      Tendsto (fun k ↦ toWeakSpace ℝ E (u (σ k))) atTop (𝓝 (toWeakSpace ℝ E x₀)) ∧
      Tendsto (fun k ↦ T (u (σ k))) atTop (𝓝 (T x₀)) ∧
      Tendsto (fun n ↦ F n (u n)) atTop (𝓝 (⨆ n, F n x₀)) :=
  exists_subseq_map_isMinOn_of_monotone hE hF hlsc (isUniformNormCoercive_of_monotone hF h0)
    hfeas hu hT

/-- **Full-sequence weak convergence toward a unique global minimizer for monotone sequences.**
On a reflexive real normed space `E`, if `F : ℕ → E → EReal` is monotone nondecreasing, each `F n`
is sequentially weakly lower semicontinuous, `F` is uniformly norm-coercive, `x₀` is the unique
global minimizer of `⨆ n, F n`, and `u n` globally minimizes `F n`, then `u n ⇀ x₀` weakly and
`F n (u n) → ⨆ n, F n x₀`. -/
theorem tendsto_toWeakSpace_of_monotone_of_unique_isMinOn
    (hE : Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {F : ℕ → E → EReal} (hF : Monotone F) (hlsc : ∀ n, IsWeakSeqLowerSemicontinuous (F n))
    (hcoerc : IsUniformNormCoercive F)
    {x₀ : E} (hmin : IsMinOn (fun x ↦ ⨆ n, F n x) univ x₀)
    (huniq : ∀ y, IsMinOn (fun x ↦ ⨆ n, F n x) univ y → y = x₀)
    {u : ℕ → E} (hu : ∀ n, IsMinOn (F n) univ (u n)) :
    Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E x₀)) ∧
      Tendsto (fun n ↦ F n (u n)) atTop (𝓝 (⨆ n, F n x₀)) := by
  have hM : TendstoMosco F (fun x ↦ ⨆ n, F n x) :=
    tendstoMosco_of_monotone_of_isWeakSeqLowerSemicontinuous hF hlsc
  exact ⟨hM.tendsto_toWeakSpace_of_unique_isMinOn hE hcoerc hmin huniq hu,
    tendsto_apply_of_tendstoMosco_isMinOn hE hM hcoerc hmin hu⟩

/-- **Full-sequence compact-embedding convergence toward a unique minimizer.** Under the hypotheses
of `PaperLib.Semicontinuity.tendsto_toWeakSpace_of_monotone_of_unique_isMinOn`, any map
`T : E → Y` sending weakly convergent sequences in `E` to convergent sequences in `Y` satisfies
`T (u n) → T x₀`. -/
theorem tendsto_map_of_monotone_of_unique_isMinOn
    (hE : Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {F : ℕ → E → EReal} (hF : Monotone F) (hlsc : ∀ n, IsWeakSeqLowerSemicontinuous (F n))
    (hcoerc : IsUniformNormCoercive F)
    {x₀ : E} (hmin : IsMinOn (fun x ↦ ⨆ n, F n x) univ x₀)
    (huniq : ∀ y, IsMinOn (fun x ↦ ⨆ n, F n x) univ y → y = x₀)
    {u : ℕ → E} (hu : ∀ n, IsMinOn (F n) univ (u n))
    {Y : Type*} [TopologicalSpace Y] {T : E → Y}
    (hT : ∀ ⦃x : E⦄ ⦃v : ℕ → E⦄,
      Tendsto (fun n ↦ toWeakSpace ℝ E (v n)) atTop (𝓝 (toWeakSpace ℝ E x)) →
      Tendsto (fun n ↦ T (v n)) atTop (𝓝 (T x))) :
    Tendsto (fun n ↦ T (u n)) atTop (𝓝 (T x₀)) ∧
      Tendsto (fun n ↦ F n (u n)) atTop (𝓝 (⨆ n, F n x₀)) := by
  obtain ⟨hweak, hval⟩ :=
    tendsto_toWeakSpace_of_monotone_of_unique_isMinOn hE hF hlsc hcoerc hmin huniq hu
  exact ⟨hT hweak, hval⟩

/-- Specialization of `PaperLib.Semicontinuity.tendsto_map_of_monotone_of_unique_isMinOn` assuming
norm coercivity of the initial functional `F 0`. -/
theorem tendsto_map_of_monotone_of_unique_isMinOn_of_isNormCoercive
    (hE : Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {F : ℕ → E → EReal} (hF : Monotone F) (hlsc : ∀ n, IsWeakSeqLowerSemicontinuous (F n))
    (h0 : IsNormCoercive (F 0))
    {x₀ : E} (hmin : IsMinOn (fun x ↦ ⨆ n, F n x) univ x₀)
    (huniq : ∀ y, IsMinOn (fun x ↦ ⨆ n, F n x) univ y → y = x₀)
    {u : ℕ → E} (hu : ∀ n, IsMinOn (F n) univ (u n))
    {Y : Type*} [TopologicalSpace Y] {T : E → Y}
    (hT : ∀ ⦃x : E⦄ ⦃v : ℕ → E⦄,
      Tendsto (fun n ↦ toWeakSpace ℝ E (v n)) atTop (𝓝 (toWeakSpace ℝ E x)) →
      Tendsto (fun n ↦ T (v n)) atTop (𝓝 (T x))) :
    Tendsto (fun n ↦ T (u n)) atTop (𝓝 (T x₀)) ∧
      Tendsto (fun n ↦ F n (u n)) atTop (𝓝 (⨆ n, F n x₀)) :=
  tendsto_map_of_monotone_of_unique_isMinOn hE hF hlsc (isUniformNormCoercive_of_monotone hF h0)
    hmin huniq hu hT

end MonotoneCoercivityAndMinimizers

/-! ### Examples and sharpness counterexamples -/

section Witnesses

/-! #### Example 1: Antitone continuous tent sequence with discontinuous pointwise infimum -/

/-- The shrinking continuous tent sequence `n ↦ x ↦ max 0 (1 - (n + 1) * |x|)` on `ℝ`. -/
@[expose] noncomputable def tentSeq (n : ℕ) (x : ℝ) : EReal :=
  ((max 0 (1 - ((n : ℝ) + 1) * |x|) : ℝ) : EReal)

/-- Pointwise evaluation formula for `tentSeq`. -/
theorem tentSeq_apply (n : ℕ) (x : ℝ) :
    tentSeq n x = ((max 0 (1 - ((n : ℝ) + 1) * |x|) : ℝ) : EReal) := rfl

/-- `tentSeq` is antitone in `n`. -/
theorem antitone_tentSeq : Antitone tentSeq := fun m n hmn x ↦ by
  simp only [tentSeq_apply, EReal.coe_le_coe_iff]
  have hcast : ((m : ℝ) + 1) * |x| ≤ ((n : ℝ) + 1) * |x| := by
    have hmnr : (m : ℝ) ≤ n := Nat.cast_le.2 hmn
    gcongr
  exact max_le_max_left 0 (sub_le_sub_left hcast 1)

/-- Each `tentSeq n` is continuous on `ℝ`. -/
theorem continuous_tentSeq (n : ℕ) : Continuous (tentSeq n) :=
  continuous_coe_real_ereal.comp
    (continuous_const.max (continuous_const.sub (continuous_const.mul continuous_abs)))

/-- Each `tentSeq n` is lower semicontinuous on `ℝ`. -/
theorem lowerSemicontinuous_tentSeq (n : ℕ) : LowerSemicontinuous (tentSeq n) :=
  (continuous_tentSeq n).lowerSemicontinuous

/-- The pointwise infimum of `tentSeq` is the upper semicontinuous indicator of `{0}`. -/
theorem iInf_tentSeq_eq_indicator :
    (fun x ↦ ⨅ n, tentSeq n x) = Set.indicator {0} (fun _ ↦ (1 : EReal)) := by
  ext x
  by_cases hx : x = 0
  · subst hx
    simp only [tentSeq_apply, abs_zero, mul_zero, sub_zero, max_eq_right zero_le_one,
      EReal.coe_one, iInf_const, Set.indicator_of_mem (mem_singleton (0 : ℝ))]
  · rw [Set.indicator_of_notMem (by simpa only [mem_singleton_iff] using hx)]
    have hx_pos : 0 < |x| := abs_pos.2 hx
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / |x|)
    have hN0 : tentSeq N x = 0 := by
      have hmul : 1 ≤ ((N : ℝ) + 1) * |x| := by
        have h1 : 1 < (N : ℝ) * |x| := (div_lt_iff₀ hx_pos).1 hN
        nlinarith
      simp only [tentSeq_apply, max_eq_left (sub_nonpos.2 hmul), EReal.coe_zero]
    refine le_antisymm (hN0 ▸ iInf_le (fun n ↦ tentSeq n x) N) (le_iInf fun n ↦ ?_)
    simp only [tentSeq_apply, EReal.coe_nonneg, le_max_iff, le_refl, true_or]

/-- The pointwise infimum of `tentSeq` fails to be lower semicontinuous at `0`. -/
theorem not_lowerSemicontinuousAt_iInf_tentSeq_zero :
    ¬ LowerSemicontinuousAt (fun x ↦ ⨅ n, tentSeq n x) 0 := fun hlsc ↦ by
  have hlsc' : LowerSemicontinuousAt (Set.indicator {(0 : ℝ)} (fun _ ↦ (1 : EReal))) 0 := by
    simpa only [iInf_tentSeq_eq_indicator] using hlsc
  have hnhds := hlsc' ((1 / 2 : ℝ) : EReal) (by
    dsimp only
    rw [Set.indicator_of_mem (mem_singleton (0 : ℝ)), ← EReal.coe_one, gt_iff_lt,
      EReal.coe_lt_coe_iff]
    norm_num)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hnhds
  have hy_mem : dist (r / 2) 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]
    exact half_lt_self hr
  have hy_ne : r / 2 ≠ 0 := (half_pos hr).ne'
  have hlt := hball hy_mem
  dsimp only at hlt
  rw [Set.indicator_of_notMem (by simpa only [mem_singleton_iff] using hy_ne)] at hlt
  have hnum : (1 / 2 : ℝ) < 0 := EReal.coe_lt_coe_iff.1 (by simpa only [EReal.coe_zero] using hlt)
  linarith

/-- The pointwise infimum of `tentSeq` is not lower semicontinuous on `ℝ`. -/
theorem not_lowerSemicontinuous_iInf_tentSeq :
    ¬ LowerSemicontinuous (fun x ↦ ⨅ n, tentSeq n x) :=
  fun hlsc ↦ not_lowerSemicontinuousAt_iInf_tentSeq_zero (hlsc 0)

/-- `tentSeq` `Γ`-converges to `0` everywhere on `ℝ`. -/
theorem tendstoGamma_tentSeq_zero : TendstoGamma tentSeq 0 := by
  refine ⟨fun x u _ ↦ ?_, fun x ↦ ?_⟩
  · refine (liminf_const (0 : EReal)).symm.trans_le (liminf_le_liminf ?_)
    exact Eventually.of_forall fun n ↦ by
      simp only [tentSeq_apply, EReal.coe_nonneg, le_max_iff, le_refl, true_or]
  · by_cases hx : x = 0
    · subst hx
      refine ⟨fun n ↦ 1 / ((n : ℝ) + 1), tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
      have hzero (n : ℕ) : tentSeq n (1 / ((n : ℝ) + 1)) = 0 := by
        have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        rw [tentSeq_apply, abs_of_pos (one_div_pos.2 hpos), mul_one_div_cancel hpos.ne',
          sub_self, max_self, EReal.coe_zero]
      simp only [hzero, limsup_const, Pi.zero_apply, le_refl]
    · refine ⟨fun _ ↦ x, tendsto_const_nhds, ?_⟩
      have hinf : (⨅ n, tentSeq n x) = 0 := by
        have h := congrFun iInf_tentSeq_eq_indicator x
        rwa [Set.indicator_of_notMem (by simpa only [mem_singleton_iff] using hx)] at h
      simp only [Pi.zero_apply]
      rw [limsup_eq_iInf_of_antitone fun _ _ hmn ↦ antitone_tentSeq hmn x, hinf]

/-- At `0`, the `Γ`-limit of `tentSeq` is strictly below its pointwise infimum (`0 < 1`). -/
theorem gammaLiminf_tentSeq_zero_lt_iInf :
    gammaLiminf tentSeq 0 < ⨅ n, tentSeq n 0 := by
  have hlim : gammaLiminf tentSeq 0 = 0 := by
    simpa only [Pi.zero_apply] using congrFun tendstoGamma_tentSeq_zero.gammaLiminf_eq 0
  have hinf : (⨅ n, tentSeq n 0) = 1 := by
    have h := congrFun iInf_tentSeq_eq_indicator 0
    rwa [Set.indicator_of_mem (mem_singleton (0 : ℝ))] at h
  rw [hlim, hinf, ← EReal.coe_zero, ← EReal.coe_one, EReal.coe_lt_coe_iff]
  exact zero_lt_one

/-! #### Example 2: Monotone non-LSC bump sequence showing relaxation gap -/

/-- A monotone nondecreasing sequence on `ℝ` equal to `(n + 1) / (n + 2)` at `0` and `0` away
from `0`. -/
noncomputable def bumpSeq (n : ℕ) (x : ℝ) : EReal :=
  Set.indicator {0} (fun _ ↦ ((((n : ℝ) + 1) / ((n : ℝ) + 2) : ℝ) : EReal)) x

/-- Evaluation of `bumpSeq` at `0`. -/
@[simp, grind =]
theorem bumpSeq_zero (n : ℕ) :
    bumpSeq n 0 = ((((n : ℝ) + 1) / ((n : ℝ) + 2) : ℝ) : EReal) :=
  Set.indicator_of_mem (mem_singleton (0 : ℝ)) _

/-- Evaluation of `bumpSeq` away from `0`. -/
@[simp, grind =]
theorem bumpSeq_of_ne (n : ℕ) {x : ℝ} (hx : x ≠ 0) : bumpSeq n x = 0 :=
  Set.indicator_of_notMem (by simpa only [mem_singleton_iff] using hx) _

/-- `bumpSeq` is monotone nondecreasing in `n`. -/
theorem monotone_bumpSeq : Monotone bumpSeq := fun m n hmn x ↦ by
  by_cases hx : x = 0
  · subst hx
    simp only [bumpSeq_zero, EReal.coe_le_coe_iff]
    have hmnr : (m : ℝ) ≤ n := Nat.cast_le.2 hmn
    have hm2 : (0 : ℝ) < m + 2 := by positivity
    have hn2 : (0 : ℝ) < n + 2 := by positivity
    rw [div_le_div_iff₀ hm2 hn2]
    nlinarith
  · simp only [bumpSeq_of_ne _ hx, le_refl]

/-- Every `bumpSeq n` fails to be lower semicontinuous at `0`. -/
theorem not_lowerSemicontinuousAt_bumpSeq_zero (n : ℕ) :
    ¬ LowerSemicontinuousAt (bumpSeq n) 0 := fun hlsc ↦ by
  have hpos : (0 : ℝ) < ((n : ℝ) + 1) / (2 * ((n : ℝ) + 2)) := by positivity
  have hlt0 : ((((n : ℝ) + 1) / (2 * ((n : ℝ) + 2)) : ℝ) : EReal) < bumpSeq n 0 := by
    rw [bumpSeq_zero, EReal.coe_lt_coe_iff]
    have hn2 : (0 : ℝ) < n + 2 := by positivity
    rw [div_lt_div_iff₀ (by positivity) hn2]
    nlinarith
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (hlsc _ hlt0)
  have hy_mem : dist (r / 2) 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]
    exact half_lt_self hr
  have hy_ne : r / 2 ≠ 0 := (half_pos hr).ne'
  have hlt := hball hy_mem
  dsimp only at hlt
  rw [bumpSeq_of_ne n hy_ne] at hlt
  have hlt' : ((n : ℝ) + 1) / (2 * ((n : ℝ) + 2)) < 0 :=
    EReal.coe_lt_coe_iff.1 (by simpa only [EReal.coe_zero] using hlt)
  linarith

/-- Every `bumpSeq n` fails to be lower semicontinuous on `ℝ`. -/
theorem not_lowerSemicontinuous_bumpSeq (n : ℕ) : ¬ LowerSemicontinuous (bumpSeq n) :=
  fun hlsc ↦ not_lowerSemicontinuousAt_bumpSeq_zero n (hlsc 0)

/-- The pointwise supremum of `bumpSeq` is the indicator of `{0}` with value `1`. -/
theorem iSup_bumpSeq_eq_indicator :
    (fun x ↦ ⨆ n, bumpSeq n x) = Set.indicator {0} (fun _ ↦ (1 : EReal)) := by
  ext x
  by_cases hx : x = 0
  · subst hx
    rw [Set.indicator_of_mem (mem_singleton (0 : ℝ))]
    refine le_antisymm (iSup_le fun n ↦ ?_) ?_
    · rw [bumpSeq_zero, ← EReal.coe_one, EReal.coe_le_coe_iff]
      have hn2 : (0 : ℝ) < n + 2 := by positivity
      exact (div_le_one hn2).2 (by linarith)
    · refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
      induction c with
      | bot => exact bot_le
      | top => exact False.elim (not_le_of_gt hc le_top)
      | coe r =>
        rw [← EReal.coe_one, EReal.coe_lt_coe_iff] at hc
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / (1 - r))
        refine le_iSup_of_le N ?_
        rw [bumpSeq_zero, EReal.coe_le_coe_iff]
        have hN2 : (0 : ℝ) < N + 2 := by positivity
        have h1r : 0 < 1 - r := sub_pos.2 hc
        have hlt1 : 1 < ((N : ℝ) + 2) * (1 - r) := by
          have h1 : 1 < (N : ℝ) * (1 - r) := (div_lt_iff₀ h1r).1 hN
          nlinarith
        rw [le_div_iff₀ hN2]
        linarith
  · rw [Set.indicator_of_notMem (by simpa only [mem_singleton_iff] using hx)]
    simp only [bumpSeq_of_ne _ hx, ciSup_const]

/-- Every `bumpSeq n` has constant-sequence `Γ`-relaxation identically `0`. -/
theorem gammaLiminf_const_bumpSeq (n : ℕ) : gammaLiminf (fun _ ↦ bumpSeq n) = 0 := by
  ext x
  refine le_antisymm ?_ ?_
  · rw [_root_.gammaLiminf_const]
    refine iSup₂_le fun s hs ↦ ?_
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hs
    by_cases hx : x = 0
    · subst hx
      have hy_mem : r / 2 ∈ s := hball (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]
        exact half_lt_self hr)
      exact (iInf₂_le (r / 2) hy_mem).trans (by simp only [bumpSeq_of_ne n (half_pos hr).ne',
        Pi.zero_apply, le_refl])
    · exact (iInf₂_le x (mem_of_mem_nhds hs)).trans
        (by simp only [bumpSeq_of_ne n hx, Pi.zero_apply, le_refl])
  · rw [_root_.gammaLiminf_const]
    simp only [Pi.zero_apply]
    refine le_iSup₂_of_le univ univ_mem (le_iInf₂ fun y _ ↦ ?_)
    by_cases hy : y = 0
    · subst hy; rw [bumpSeq_zero]; exact EReal.coe_nonneg.2 (by positivity)
    · rw [bumpSeq_of_ne n hy]

/-- `bumpSeq` `Γ`-converges to `0`, yet does not `Γ`-converge to its pointwise supremum. -/
theorem tendstoGamma_bumpSeq_zero : TendstoGamma bumpSeq 0 := by
  have h := tendstoGamma_of_monotone monotone_bumpSeq
  have heq : (fun x ↦ ⨆ n, gammaLiminf (fun _ ↦ bumpSeq n) x) = 0 := by
    ext x
    simp only [gammaLiminf_const_bumpSeq, Pi.zero_apply, ciSup_const]
  rwa [heq] at h

/-- `bumpSeq` does not `Γ`-converge to its pointwise supremum `fun x ↦ ⨆ n, bumpSeq n x`,
witnessing the necessity of lower semicontinuity (or `Γ`-relaxation) in monotone `Γ`-convergence. -/
theorem not_tendstoGamma_bumpSeq_iSup :
    ¬ TendstoGamma bumpSeq (fun x ↦ ⨆ n, bumpSeq n x) := fun h ↦ by
  have h0 : (⨆ n, bumpSeq n 0) = 0 := by
    have h1 := congrFun h.gammaLiminf_eq 0
    have h2 := congrFun tendstoGamma_bumpSeq_zero.gammaLiminf_eq 0
    exact h1.symm.trans h2
  have h1 : (⨆ n, bumpSeq n 0) = 1 := by
    have hi := congrFun iSup_bumpSeq_eq_indicator 0
    simpa only [Set.indicator_of_mem (mem_singleton (0 : ℝ))] using hi
  exact zero_ne_one (h0.symm.trans h1)

/-! #### Example 3: Infinite-dimensional monotone Mosco example on `ℓ²(ℕ)` -/

/-- A non-constant monotone sequence of convex, coercive, sequentially weakly lower semicontinuous
functionals on the infinite-dimensional Hilbert space `ℓ²(ℕ) = lp (fun _ : ℕ ↦ ℝ) 2`:
`l2PenaltySeq n x = (1 / 2) * ‖x - e₀‖² + (n / 2) * (x 0)²`. -/
@[expose] noncomputable def l2PenaltySeq (n : ℕ) (x : lp (fun _ : ℕ ↦ ℝ) 2) : EReal :=
  (((1 / 2 : ℝ) * ‖x - lp.single 2 0 (1 : ℝ)‖ ^ 2 + ((n : ℝ) / 2) * (x 0) ^ 2 : ℝ) : EReal)

/-- Pointwise evaluation formula for `l2PenaltySeq`. -/
theorem l2PenaltySeq_apply (n : ℕ) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    l2PenaltySeq n x =
      (((1 / 2 : ℝ) * ‖x - lp.single 2 0 (1 : ℝ)‖ ^ 2 + ((n : ℝ) / 2) * (x 0) ^ 2 : ℝ) : EReal) :=
  rfl

/-- `l2PenaltySeq` is monotone nondecreasing in `n`. -/
theorem monotone_l2PenaltySeq : Monotone l2PenaltySeq := fun m n hmn x ↦ by
  simp only [l2PenaltySeq_apply, EReal.coe_le_coe_iff]
  have hmnr : (m : ℝ) ≤ n := Nat.cast_le.2 hmn
  gcongr

/-- Consecutive terms of `l2PenaltySeq` are distinct (`l2PenaltySeq n ≠ l2PenaltySeq (n + 1)`). -/
theorem l2PenaltySeq_ne_succ (n : ℕ) : l2PenaltySeq n ≠ l2PenaltySeq (n + 1) := fun hEq ↦ by
  have hv := congrFun hEq (lp.single 2 0 (1 : ℝ))
  simp only [l2PenaltySeq_apply, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, lp.single_apply_self, one_pow, mul_one, zero_add, Nat.cast_add,
    Nat.cast_one, EReal.coe_eq_coe_iff] at hv
  linarith

/-- Each `l2PenaltySeq n` is sequentially weakly lower semicontinuous on `ℓ²(ℕ)`. -/
theorem isWeakSeqLowerSemicontinuous_l2PenaltySeq (n : ℕ) :
    IsWeakSeqLowerSemicontinuous (l2PenaltySeq n) := by
  let v₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
  let g : lp (fun _ : ℕ ↦ ℝ) 2 → ℝ :=
    fun x ↦ (1 / 2 : ℝ) * ‖x - v₀‖ ^ 2 + ((n : ℝ) / 2) * (x 0) ^ 2
  have hg_conv : ConvexOn ℝ univ g := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hdecomp : a • x + b • y - v₀ = a • (x - v₀) + b • (y - v₀) := by
      calc a • x + b • y - v₀ = a • x + b • y - (a + b) • v₀ := by rw [hab, one_smul]
        _ = a • (x - v₀) + b • (y - v₀) := by rw [add_smul, smul_sub, smul_sub]; abel
    have htri : ‖a • x + b • y - v₀‖ ≤ a * ‖x - v₀‖ + b * ‖y - v₀‖ := by
      rw [hdecomp]
      exact (norm_add_le _ _).trans (by rw [norm_smul_of_nonneg ha, norm_smul_of_nonneg hb])
    have hsq1 : ‖a • x + b • y - v₀‖ ^ 2 ≤ a * ‖x - v₀‖ ^ 2 + b * ‖y - v₀‖ ^ 2 := by
      have hsq_mono := pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hdiff : 0 ≤ a * b * (‖x - v₀‖ - ‖y - v₀‖) ^ 2 := by positivity
      nlinarith
    have hsq2 : (a * x 0 + b * y 0) ^ 2 ≤ a * (x 0) ^ 2 + b * (y 0) ^ 2 := by
      have hdiff : 0 ≤ a * b * (x 0 - y 0) ^ 2 := by positivity
      nlinarith
    have hn0 : (0 : ℝ) ≤ (n : ℝ) / 2 := by positivity
    dsimp only [g]
    simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith
  have hg_cont : Continuous g := by
    have heval : Continuous fun x : lp (fun _ : ℕ ↦ ℝ) 2 ↦ x 0 :=
      (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 0).continuous
    have hnorm : Continuous fun x : lp (fun _ : ℕ ↦ ℝ) 2 ↦ ‖x - v₀‖ ^ 2 :=
      ((continuous_id.sub continuous_const).norm).pow 2
    exact (continuous_const.mul hnorm).add (continuous_const.mul (heval.pow 2))
  have heq : l2PenaltySeq n = fun x ↦ (g x : EReal) := rfl
  rw [heq]
  exact isWeakSeqLowerSemicontinuousOn_univ.1
    (hg_conv.isWeakSeqLowerSemicontinuousOn_coe isClosed_univ
      (hg_cont.lowerSemicontinuous.lowerSemicontinuousOn univ))

/-- The initial functional `l2PenaltySeq 0` is norm-coercive on `ℓ²(ℕ)`. -/
theorem isNormCoercive_l2PenaltySeq_zero : IsNormCoercive (l2PenaltySeq 0) := by
  let v₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
  refine isNormCoercive_of_rpow_norm_le (α := 1 / 4) (β := (1 / 2 : ℝ) * ‖v₀‖ ^ 2) (p := 2)
    (by norm_num) (by norm_num) fun x ↦ ?_
  rw [Real.rpow_two, l2PenaltySeq_apply, Nat.cast_zero, zero_div, zero_mul, add_zero,
    EReal.coe_le_coe_iff]
  have h1 := pow_le_pow_left₀ (norm_nonneg x) (norm_le_insert' x v₀) 2
  nlinarith [sq_nonneg (‖x - v₀‖ - ‖v₀‖)]

/-- On `{x | x 0 = 0}`, the monotone limit `⨆ n, l2PenaltySeq n x` equals
`(1 / 2) * ‖x - lp.single 2 0 1‖²`. -/
theorem iSup_l2PenaltySeq_eq_of_zero {x : lp (fun _ : ℕ ↦ ℝ) 2} (hx : x 0 = 0) :
    (⨆ n, l2PenaltySeq n x) = (((1 / 2 : ℝ) * ‖x - lp.single 2 0 (1 : ℝ)‖ ^ 2 : ℝ) : EReal) := by
  simp only [l2PenaltySeq_apply, hx, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, add_zero, ciSup_const]

/-- Whenever `x 0 ≠ 0`, the monotone limit `⨆ n, l2PenaltySeq n x` equals `⊤`. -/
theorem iSup_l2PenaltySeq_eq_top_of_ne {x : lp (fun _ : ℕ ↦ ℝ) 2} (hx : x 0 ≠ 0) :
    (⨆ n, l2PenaltySeq n x) = ⊤ := by
  rw [eq_top_iff]
  refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
  induction c with
  | bot => exact bot_le
  | top => exact False.elim (lt_irrefl ⊤ hc)
  | coe r =>
    have hpos : 0 < (x 0) ^ 2 / 2 := by positivity
    obtain ⟨N, hN⟩ := exists_nat_gt (r / ((x 0) ^ 2 / 2))
    refine le_iSup_of_le N ?_
    rw [l2PenaltySeq_apply, EReal.coe_le_coe_iff]
    have hnr : r < (N : ℝ) * ((x 0) ^ 2 / 2) := (div_lt_iff₀ hpos).1 hN
    have hsq : 0 ≤ (1 / 2 : ℝ) * ‖x - lp.single 2 0 (1 : ℝ)‖ ^ 2 := by positivity
    linarith [show ((N : ℝ) / 2) * (x 0) ^ 2 = (N : ℝ) * ((x 0) ^ 2 / 2) by ring]

/-- `l2PenaltySeq` Mosco-converges to `fun x ↦ ⨆ n, l2PenaltySeq n x` on `ℓ²(ℕ)`. -/
theorem tendstoMosco_l2PenaltySeq :
    TendstoMosco l2PenaltySeq (fun x ↦ ⨆ n, l2PenaltySeq n x) :=
  tendstoMosco_of_monotone_of_isWeakSeqLowerSemicontinuous monotone_l2PenaltySeq
    isWeakSeqLowerSemicontinuous_l2PenaltySeq

private lemma l2PenaltySeq_decomp (n : ℕ) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    (1 / 2 : ℝ) * ‖x - lp.single 2 0 (1 : ℝ)‖ ^ 2 + ((n : ℝ) / 2) * (x 0) ^ 2 =
      (1 / 2 : ℝ) * ‖x - (x 0) • lp.single 2 0 (1 : ℝ)‖ ^ 2 +
        (((n : ℝ) + 1) / 2) * (x 0 - 1 / ((n : ℝ) + 1)) ^ 2 + (n : ℝ) / (2 * ((n : ℝ) + 1)) := by
  let v₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
  have hv₀_norm : ‖v₀‖ = 1 := by
    dsimp only [v₀]
    rw [lp.norm_single two_pos, norm_one]
  have hinner : ⟪v₀, x⟫_ℝ = x 0 := by
    have h := lp.inner_single_left (𝕜 := ℝ) 0 (1 : ℝ) x
    simpa only [v₀, RCLike.inner_apply, conj_trivial, mul_one] using h
  have hinner_sym : ⟪x, v₀⟫_ℝ = x 0 := by rw [real_inner_comm, hinner]
  have hy_sq : ‖x - (x 0) • v₀‖ ^ 2 = ‖x‖ ^ 2 - (x 0) ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, hinner_sym, norm_smul, hv₀_norm, Real.norm_eq_abs,
      mul_one, sq_abs]
    ring
  have hv_sq : ‖x - v₀‖ ^ 2 = ‖x‖ ^ 2 - 2 * (x 0) + 1 := by
    rw [norm_sub_sq_real, hinner_sym, hv₀_norm]
    ring
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  rw [hv_sq, hy_sq]
  field_simp
  ring

private lemma l2PenaltySeq_decomp_min (n : ℕ) :
    (1 / 2 : ℝ) * ‖((1 / ((n : ℝ) + 1)) • lp.single 2 0 (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2) -
        lp.single 2 0 (1 : ℝ)‖ ^ 2 +
        ((n : ℝ) / 2) *
          (((1 / ((n : ℝ) + 1)) • lp.single 2 0 (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2) 0) ^ 2 =
      (n : ℝ) / (2 * ((n : ℝ) + 1)) := by
  set u : lp (fun _ : ℕ ↦ ℝ) 2 := (1 / ((n : ℝ) + 1)) • lp.single 2 0 (1 : ℝ)
  have hu_coord : u 0 = 1 / ((n : ℝ) + 1) := by
    simp only [u, lp.coeFn_smul, Pi.smul_apply, lp.single_apply_self, smul_eq_mul, mul_one]
  have hu_norm : ‖u - (u 0) • lp.single 2 0 (1 : ℝ)‖ = 0 := by
    rw [hu_coord, sub_self, norm_zero]
  have hu_sub : u 0 - 1 / ((n : ℝ) + 1) = 0 := sub_eq_zero.2 hu_coord
  have h1 := l2PenaltySeq_decomp n u
  simpa only [hu_norm, hu_sub, zero_pow two_ne_zero, mul_zero, add_zero, zero_add] using h1

private lemma l2PenaltySeq_norm_sub_single_of_zero {x : lp (fun _ : ℕ ↦ ℝ) 2} (hx : x 0 = 0) :
    ‖x - lp.single 2 0 (1 : ℝ)‖ ^ 2 = ‖x‖ ^ 2 + 1 := by
  have hinner : ⟪x, lp.single 2 0 (1 : ℝ)⟫_ℝ = 0 := by
    rw [real_inner_comm]
    have h := lp.inner_single_left (𝕜 := ℝ) 0 (1 : ℝ) x
    simpa only [RCLike.inner_apply, conj_trivial, mul_one, hx] using h
  rw [norm_sub_sq_real, hinner, lp.norm_single two_pos, norm_one]
  ring

/-- The explicit global minimizer of `l2PenaltySeq n` is `((n + 1)⁻¹) • lp.single 2 0 1`. -/
theorem isMinOn_l2PenaltySeq (n : ℕ) :
    IsMinOn (l2PenaltySeq n) univ ((1 / ((n : ℝ) + 1)) • lp.single 2 0 (1 : ℝ)) := by
  rw [isMinOn_iff]
  intro y _
  simp only [l2PenaltySeq_apply, EReal.coe_le_coe_iff]
  have h1 := l2PenaltySeq_decomp_min n
  have h2 := l2PenaltySeq_decomp n y
  have hpos1 : 0 ≤ (1 / 2 : ℝ) * ‖y - (y 0) • lp.single 2 0 (1 : ℝ)‖ ^ 2 := by positivity
  have hpos2 : 0 ≤ (((n : ℝ) + 1) / 2) * (y 0 - 1 / ((n : ℝ) + 1)) ^ 2 := by positivity
  linarith

/-- The global minimizer `((n + 1)⁻¹) • lp.single 2 0 1` of `l2PenaltySeq n` is unique. -/
theorem eq_of_isMinOn_l2PenaltySeq {n : ℕ} {x : lp (fun _ : ℕ ↦ ℝ) 2}
    (hx : IsMinOn (l2PenaltySeq n) univ x) :
    x = (1 / ((n : ℝ) + 1)) • lp.single 2 0 (1 : ℝ) := by
  set u : lp (fun _ : ℕ ↦ ℝ) 2 := (1 / ((n : ℝ) + 1)) • lp.single 2 0 (1 : ℝ)
  have hle := isMinOn_iff.1 hx u (mem_univ u)
  simp only [l2PenaltySeq_apply, EReal.coe_le_coe_iff] at hle
  have h1 := l2PenaltySeq_decomp n x
  have h2 := l2PenaltySeq_decomp_min n
  have hpos1 : 0 ≤ (1 / 2 : ℝ) * ‖x - (x 0) • lp.single 2 0 (1 : ℝ)‖ ^ 2 := by positivity
  have hpos2 : 0 ≤ (((n : ℝ) + 1) / 2) * (x 0 - 1 / ((n : ℝ) + 1)) ^ 2 := by positivity
  have hnorm : ‖x - (x 0) • lp.single 2 0 (1 : ℝ)‖ = 0 := by
    nlinarith [norm_nonneg (x - (x 0) • lp.single 2 0 (1 : ℝ)),
      sq_nonneg ‖x - (x 0) • lp.single 2 0 (1 : ℝ)‖]
  have hx_eq : x = (x 0) • lp.single 2 0 (1 : ℝ) := sub_eq_zero.1 (norm_eq_zero.1 hnorm)
  have hpos : (0 : ℝ) < ((n : ℝ) + 1) / 2 := by positivity
  have hx0_sq : (x 0 - 1 / ((n : ℝ) + 1)) ^ 2 ≤ 0 :=
    nonpos_of_mul_nonpos_right (by linarith) hpos
  have hx0 : x 0 = 1 / ((n : ℝ) + 1) :=
    sub_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hx0_sq (sq_nonneg _)))
  rwa [hx0] at hx_eq

/-- `0` globally minimizes the Mosco limit `fun x ↦ ⨆ n, l2PenaltySeq n x`. -/
theorem isMinOn_iSup_l2PenaltySeq_zero :
    IsMinOn (fun x ↦ ⨆ n, l2PenaltySeq n x) univ 0 := by
  rw [isMinOn_iff]
  intro y _
  by_cases hy : y 0 = 0
  · rw [iSup_l2PenaltySeq_eq_of_zero rfl, iSup_l2PenaltySeq_eq_of_zero hy, EReal.coe_le_coe_iff,
      l2PenaltySeq_norm_sub_single_of_zero hy]
    simp only [zero_sub, norm_neg, lp.norm_single two_pos, norm_one, one_pow, mul_one]
    nlinarith [sq_nonneg ‖y‖]
  · rw [iSup_l2PenaltySeq_eq_top_of_ne hy]
    exact le_top

/-- `0` is the unique global minimizer of `fun x ↦ ⨆ n, l2PenaltySeq n x`. -/
theorem eq_zero_of_isMinOn_iSup_l2PenaltySeq {x : lp (fun _ : ℕ ↦ ℝ) 2}
    (hx : IsMinOn (fun y ↦ ⨆ n, l2PenaltySeq n y) univ x) : x = 0 := by
  have hle : (⨆ n, l2PenaltySeq n x) ≤ ⨆ n, l2PenaltySeq n 0 := isMinOn_iff.1 hx 0 (mem_univ 0)
  have hx0 : x 0 = 0 := by
    by_contra hne
    rw [iSup_l2PenaltySeq_eq_top_of_ne hne, iSup_l2PenaltySeq_eq_of_zero rfl] at hle
    exact (EReal.coe_lt_top _).not_ge hle
  rw [iSup_l2PenaltySeq_eq_of_zero hx0, iSup_l2PenaltySeq_eq_of_zero rfl,
    EReal.coe_le_coe_iff, l2PenaltySeq_norm_sub_single_of_zero hx0] at hle
  simp only [zero_sub, norm_neg, lp.norm_single two_pos, norm_one, one_pow, mul_one] at hle
  have hnorm0 : ‖x‖ = 0 := by nlinarith [norm_nonneg x, sq_nonneg ‖x‖]
  exact norm_eq_zero.1 hnorm0

/-- By `PaperLib.Semicontinuity.tendsto_toWeakSpace_of_monotone_of_unique_isMinOn`, the unique
minimizers `((n + 1)⁻¹) • lp.single 2 0 1` converge weakly to `0` in `ℓ²(ℕ)`. -/
theorem tendsto_toWeakSpace_l2PenaltySeq_minimizers :
    Tendsto (fun n : ℕ ↦ toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)
      ((1 / ((n : ℝ) + 1)) • lp.single 2 0 (1 : ℝ)))
      atTop (𝓝 (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) 0)) :=
  (tendsto_toWeakSpace_of_monotone_of_unique_isMinOn
    surjective_inclusionInDoubleDual_of_innerProductSpace
    monotone_l2PenaltySeq isWeakSeqLowerSemicontinuous_l2PenaltySeq
    (isUniformNormCoercive_of_monotone monotone_l2PenaltySeq isNormCoercive_l2PenaltySeq_zero)
    isMinOn_iSup_l2PenaltySeq_zero (fun _ hy ↦ eq_zero_of_isMinOn_iSup_l2PenaltySeq hy)
    isMinOn_l2PenaltySeq).1

/-- The minimal values `l2PenaltySeq n (((n + 1)⁻¹) • lp.single 2 0 1)` converge to
`⨆ n, l2PenaltySeq n 0 = 1 / 2`. -/
theorem tendsto_l2PenaltySeq_minimizer_values :
    Tendsto (fun n : ℕ ↦ l2PenaltySeq n ((1 / ((n : ℝ) + 1)) • lp.single 2 0 (1 : ℝ)))
      atTop (𝓝 (⨆ n, l2PenaltySeq n 0)) :=
  (tendsto_toWeakSpace_of_monotone_of_unique_isMinOn
    surjective_inclusionInDoubleDual_of_innerProductSpace
    monotone_l2PenaltySeq isWeakSeqLowerSemicontinuous_l2PenaltySeq
    (isUniformNormCoercive_of_monotone monotone_l2PenaltySeq isNormCoercive_l2PenaltySeq_zero)
    isMinOn_iSup_l2PenaltySeq_zero (fun _ hy ↦ eq_zero_of_isMinOn_iSup_l2PenaltySeq hy)
    isMinOn_l2PenaltySeq).2

/-- `ℓ²(ℕ) = lp (fun _ : ℕ ↦ ℝ) 2` is infinite-dimensional over `ℝ`. -/
theorem not_finiteDimensional_l2 : ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := fun hfin ↦ by
  let e : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun n ↦ lp.single 2 n (1 : ℝ)
  have he_mem (n : ℕ) : e n ∈ closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1 := by
    rw [mem_closedBall_zero_iff]
    simpa only [e, lp.norm_single two_pos, norm_one] using le_rfl
  obtain ⟨x, -, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1).tendsto_subseq
    he_mem
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hlim.cauchySeq 1 zero_lt_one
  have hdist : 1 ≤ dist (e (φ N)) (e (φ (N + 1))) := by
    have hval : (e (φ N) - e (φ (N + 1)) : lp (fun _ : ℕ ↦ ℝ) 2) (φ N) = 1 := by
      simp only [e, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_single, Pi.single_eq_same,
        Pi.single_eq_of_ne (hφ N.lt_succ_self).ne, sub_zero]
    rw [dist_eq_norm]
    simpa only [hval, Real.norm_eq_abs, abs_one] using
      lp.norm_apply_le_norm (p := 2) two_ne_zero (e (φ N) - e (φ (N + 1))) (φ N)
  have hlt := hN N le_rfl (N + 1) (Nat.le_succ N)
  dsimp only [Function.comp_def] at hlt
  linarith

end Witnesses

end PaperLib.Semicontinuity
