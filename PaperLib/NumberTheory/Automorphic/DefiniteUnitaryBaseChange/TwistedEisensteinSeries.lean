/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.Trace
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.ArchimedeanBorelWeight
public import
  PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.ArchimedeanPseudocoefficient

import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Twisted Eisenstein Intertwiners, Speh Residual Spectrum, and Arthur Discrete Coefficients

Canonical algebraic-spectral theory of Moeglin–Waldspurger Speh residual blocks, archimedean
regularity annihilation of non-tempered Speh blocks, $\theta$-twisted intertwining operators, and
Arthur's discrete-part twisted trace formula coefficients $a_{\mathrm{disc}}^G$ for
$\mathrm{GL}_n(\mathbb{A}_E) \rtimes \langle\theta\rangle$ under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):
1. **Speh residual blocks & segment exponents**: `SpehBlock`, `spehBlockArthurParity`, exact ladder
   `spehSegmentShift`, zero-sum, reversal, unit step gap, integrality parity (`Odd d`), cusp
   collapse (`d = 1`), and Casimir $L^2$-defect $d(d^2 - 1)/12$.
2. **Speh infinitesimal character collisions & regular $C$-algebraic annihilation**: `spehInfChar`,
   self-duality, mean preservation, even–even parity obstruction, unit-gap and bounded-gap
   collisions ($d \ge 2$), Lefschetz annihilation, and temperedness selection.
3. **Twisted intertwining operators & functional equation calculus**: `TwistedIntertwiner`,
   functional-equation invertibility, $\theta$-fixed commutation, complementary $\pm 1$-projectors,
   restricted-eigenspace trace difference, and derangement off-diagonal trace vanishing.
4. **Arthur's discrete-part twisted trace coefficients $a_{\mathrm{disc}}^G$**: trace-zero
   hyperplane `leviZeroSumSubspace`, `ellipticWeylDet`, transitive $r$-cycle characterization,
   charpoly $X^r - 1$, exact value $(-1)^{r - 1} r$, count $(r - 1)!$, `arthurDiscCoeff`, total
   weight $1 / r^2$, and ambient/cuspidal trace collapse.
5. **Concrete low-rank realizations ($n = 1, 2, 3, 4$) & sharpness counterexamples**.

## References

* J. Arthur and L. Clozel, Ann. of Math. Stud. **120** (1989), Ch. 2 (`MR1007299`, `Zbl 0682.10022`)
* L. Clozel, Perspect. Math. **10** (1990), pp. 77–159 (`MR1044819`, `Zbl 0705.11029`).
* J. D. Rogawski, Ann. of Math. Stud. **123** (1990) (`MR1081540`, `Zbl 0724.11031`).
* J.-P. Labesse, Ch. `[L.IV.A]`, pp. 429–470, in *On the Stabilization of the Trace Formula*
  (Vol. 1), International Press (2011), ISBN `978-1-57146-227-5` (`MR2856380`, `Zbl 1255.11027`).
* J. Arthur, AMS Colloq. Publ. **61** (2013), Ch. 3 (`MR3135650`, `Zbl 1310.22014`).
* C. P. Mok, Mem. AMS **235**, no. 1108 (2015), §§2.4–2.5 (`MR3338302`, `Zbl 1316.22018`).
-/

public noncomputable section

open scoped BigOperators Matrix

namespace PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange

/-! ### 1. Moeglin–Waldspurger Speh Residual Blocks and Segment Exponents -/

section SpehResidualBlocks

/-- A Moeglin–Waldspurger Speh residual block $\mathrm{Speh}(\pi, d)$ of cuspidal rank $m \ge 1$,
Speh length $d \ge 1$, and parity sign $\varepsilon \in \mathbb{Z}^\times$. -/
@[ext] structure SpehBlock where
  /-- Cuspidal rank $m \ge 1$. -/
  cuspRank : ℕ
  /-- Speh segment length $d \ge 1$. -/
  spehLen : ℕ
  /-- Conjugate-self-dual parity sign $\varepsilon \in \mathbb{Z}^\times$. -/
  paritySign : ℤˣ
  /-- Positivity of $m$. -/
  cuspRank_pos : 0 < cuspRank
  /-- Positivity of $d$. -/
  spehLen_pos : 0 < spehLen
  deriving DecidableEq

/-- Total ambient rank $m \cdot d$ of $\mathrm{Speh}(\pi, d)$ on $\mathrm{GL}_{md}$. -/
@[expose] def SpehBlock.totalRank (B : SpehBlock) : ℕ := B.cuspRank * B.spehLen
/-- Positivity of `SpehBlock.totalRank`. -/
theorem SpehBlock.totalRank_pos (B : SpehBlock) : 0 < B.totalRank :=
  Nat.mul_pos B.cuspRank_pos B.spehLen_pos
/-- Cuspidal (tempered) predicate $d = 1$. -/
abbrev SpehBlock.IsCuspidal (B : SpehBlock) : Prop := B.spehLen = 1
/-- Strictly residual (non-tempered) predicate $d \ge 2$. -/
abbrev SpehBlock.IsResidual (B : SpehBlock) : Prop := 2 ≤ B.spehLen
/-- Every `SpehBlock` is either cuspidal ($d = 1$) or strictly residual ($d \ge 2$). -/
theorem SpehBlock.isCuspidal_or_isResidual (B : SpehBlock) : B.IsCuspidal ∨ B.IsResidual := by
  have := B.spehLen_pos; unfold SpehBlock.IsCuspidal SpehBlock.IsResidual; omega
/-- A `SpehBlock` is cuspidal iff it is not strictly residual. -/
theorem SpehBlock.isCuspidal_iff_not_isResidual (B : SpehBlock) :
    B.IsCuspidal ↔ ¬ B.IsResidual := by
  have := B.spehLen_pos; unfold SpehBlock.IsCuspidal SpehBlock.IsResidual; omega
/-- For a cuspidal block ($d = 1$), `B.totalRank = B.cuspRank`. -/
theorem SpehBlock.totalRank_eq_cuspRank_of_isCuspidal {B : SpehBlock} (h : B.IsCuspidal) :
    B.totalRank = B.cuspRank := by unfold SpehBlock.totalRank; rw [h, mul_one]
/-- Cuspidal Speh block ($d = 1$) of rank $m > 0$ and parity sign $\varepsilon$. -/
@[expose] def SpehBlock.cuspidal (m : ℕ) (hm : 0 < m) (ε : ℤˣ) : SpehBlock :=
  ⟨m, 1, ε, hm, Nat.one_pos⟩
/-- One-dimensional Speh block $\mathrm{Speh}(\chi, d)$ ($m = 1$, length $d > 0$). -/
@[expose] def SpehBlock.charBlock (d : ℕ) (hd : 0 < d) (ε : ℤˣ) : SpehBlock :=
  ⟨1, d, ε, Nat.one_pos, hd⟩
/-- Effective Arthur–Mok parity sign $\varepsilon \cdot (-1)^{d - 1} \in \mathbb{Z}^\times$. -/
@[expose] def spehBlockArthurParity (B : SpehBlock) : ℤˣ :=
  B.paritySign * (-1 : ℤˣ) ^ (B.spehLen - 1)
/-- For a cuspidal block ($d = 1$), `spehBlockArthurParity B = B.paritySign`. -/
theorem spehBlockArthurParity_of_isCuspidal {B : SpehBlock} (h : B.IsCuspidal) :
    spehBlockArthurParity B = B.paritySign := by
  unfold spehBlockArthurParity; rw [h, Nat.sub_self, pow_zero, mul_one]
/-- Parity dichotomy for `spehBlockArthurParity`: preserves sign for odd $d$, negates for even. -/
theorem spehBlockArthurParity_parity (B : SpehBlock) :
    (Odd B.spehLen → spehBlockArthurParity B = B.paritySign) ∧
      (Even B.spehLen → spehBlockArthurParity B = -B.paritySign) := by
  unfold spehBlockArthurParity
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · rw [show B.spehLen - 1 = 2 * k by omega, Even.neg_one_pow ⟨k, by omega⟩, mul_one]
  · have := B.spehLen_pos
    rw [show B.spehLen - 1 = 2 * (k - 1) + 1 by omega, Odd.neg_one_pow ⟨k - 1, rfl⟩, mul_neg_one]
/-- Zelevinsky / Moeglin–Waldspurger Speh segment shift $\delta_d(j) = \frac{d - 1}{2} - j$. -/
@[expose] def spehSegmentShift (d : ℕ) (j : Fin d) : ℚ := ((d : ℚ) - 1) / 2 - (j.1 : ℚ)
/-- Exact doubled segment shift: $2 \delta_d(j) = d - 1 - 2 j \in \mathbb{Z}$. -/
theorem two_mul_spehSegmentShift (d : ℕ) (j : Fin d) :
    2 * spehSegmentShift d j = (((d : ℤ) - 1 - 2 * (j.1 : ℤ) : ℤ) : ℚ) := by
  unfold spehSegmentShift; push_cast; ring
/-- Reversal conjugate-self-duality: $\delta_d(\mathrm{Fin.rev}\,j) = -\delta_d(j)$. -/
theorem spehSegmentShift_rev (d : ℕ) (j : Fin d) :
    spehSegmentShift d (Fin.rev j) = -spehSegmentShift d j := by
  have hcast : ((Fin.rev j).1 : ℚ) = (d : ℚ) - 1 - (j.1 : ℚ) := by
    rw [Fin.val_rev, Nat.cast_sub j.2]; push_cast; ring
  unfold spehSegmentShift; rw [hcast]; ring
/-- Zero-sum identity (central character preservation): $\sum_{j} \delta_d(j) = 0$. -/
theorem sum_spehSegmentShift (d : ℕ) : (∑ j : Fin d, spehSegmentShift d j) = 0 := by
  have hrev := Equiv.sum_comp (Fin.revPerm (n := d)) (spehSegmentShift d)
  have hneg : (∑ j : Fin d, spehSegmentShift d (Fin.revPerm j)) =
      -(∑ j : Fin d, spehSegmentShift d j) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦ spehSegmentShift_rev d j
  linarith
/-- Exact difference $\delta_d(j_1) - \delta_d(j_2) = j_2 - j_1$. -/
theorem spehSegmentShift_sub (d : ℕ) (j₁ j₂ : Fin d) :
    spehSegmentShift d j₁ - spehSegmentShift d j₂ = (j₂.1 : ℚ) - (j₁.1 : ℚ) := by
  unfold spehSegmentShift; ring
/-- Unit step gap: $\delta_d(j) - \delta_d(j + 1) = 1$. -/
theorem spehSegmentShift_succ_step {d : ℕ} (j : Fin d) (hj : j.1 + 1 < d) :
    spehSegmentShift d j - spehSegmentShift d ⟨j.1 + 1, hj⟩ = 1 := by
  rw [spehSegmentShift_sub]; push_cast; ring
/-- Strict antitonicity of `spehSegmentShift d`. -/
theorem strictAnti_spehSegmentShift (d : ℕ) : StrictAnti (spehSegmentShift d) := fun j₁ j₂ hlt ↦ by
  have hq : (j₁.1 : ℚ) < (j₂.1 : ℚ) := Nat.cast_lt.mpr hlt
  linarith [spehSegmentShift_sub d j₁ j₂]
/-- Injectivity of `spehSegmentShift d`. -/
theorem spehSegmentShift_injective (d : ℕ) : Function.Injective (spehSegmentShift d) :=
  (strictAnti_spehSegmentShift d).injective
/-- Leading exponent $\delta_d(0) = \frac{d - 1}{2}$. -/
theorem spehSegmentShift_zero {d : ℕ} (hd : 0 < d) :
    spehSegmentShift d ⟨0, hd⟩ = ((d : ℚ) - 1) / 2 := by unfold spehSegmentShift; simp
/-- Trailing exponent $\delta_d(d - 1) = -\frac{d - 1}{2}$. -/
theorem spehSegmentShift_last {d : ℕ} (hd : 0 < d) :
    spehSegmentShift d ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ = -(((d : ℚ) - 1) / 2) := by
  have hcast : ((d - 1 : ℕ) : ℚ) = (d : ℚ) - 1 := by rw [Nat.cast_sub hd]; simp
  unfold spehSegmentShift; rw [hcast]; ring
/-- Temperedness-defect envelope: $-\frac{d - 1}{2} \le \delta_d(j) \le \frac{d - 1}{2}$. -/
theorem spehSegmentShift_bounds {d : ℕ} (j : Fin d) :
    -(((d : ℚ) - 1) / 2) ≤ spehSegmentShift d j ∧
      spehSegmentShift d j ≤ ((d : ℚ) - 1) / 2 := by
  have h0 : (0 : ℚ) ≤ (j.1 : ℚ) := Nat.cast_nonneg j.1
  have hlt : (j.1 : ℚ) + 1 ≤ (d : ℚ) := by exact_mod_cast j.2
  unfold spehSegmentShift; exact ⟨by linarith [hlt], sub_le_self _ h0⟩
/-- Exact integrality parity: $\delta_d(j) \in \mathbb{Z} \iff \mathrm{Odd}\,d$. -/
theorem spehSegmentShift_mem_range_intCast_iff {d : ℕ} (j : Fin d) :
    spehSegmentShift d j ∈ Set.range ((↑) : ℤ → ℚ) ↔ Odd d := by
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨k, hk⟩ ↦
    ⟨(k : ℤ) - (j.1 : ℤ), by subst hk; unfold spehSegmentShift; push_cast; ring⟩⟩
  have h2 : ((2 * k : ℤ) : ℚ) = (((d : ℤ) - 1 - 2 * (j.1 : ℤ) : ℤ) : ℚ) := by
    have hmul := two_mul_spehSegmentShift d j; rw [← hk] at hmul; push_cast at hmul ⊢; linarith
  have := Int.cast_injective h2; have := Nat.zero_lt_of_lt j.2; exact ⟨(d - 1) / 2, by omega⟩
/-- Exact half-integrality parity: $\delta_d(j) + \frac{1}{2} \in \mathbb{Z} \iff \mathrm{Even}\,d$.
-/
theorem spehSegmentShift_add_half_mem_range_intCast_iff {d : ℕ} (j : Fin d) :
    spehSegmentShift d j + (1 : ℚ) / 2 ∈ Set.range ((↑) : ℤ → ℚ) ↔ Even d := by
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨k, hk⟩ ↦
    ⟨(k : ℤ) - (j.1 : ℤ), by subst hk; unfold spehSegmentShift; push_cast; ring⟩⟩
  have h2 : ((2 * k : ℤ) : ℚ) = (((d : ℤ) - 2 * (j.1 : ℤ) : ℤ) : ℚ) := by
    have hmul := two_mul_spehSegmentShift d j; push_cast at hmul ⊢; linarith
  have := Int.cast_injective h2; exact ⟨d / 2, by omega⟩
/-- Exact cusp collapse: for $d > 0$, all segment shifts vanish iff $d = 1$. -/
theorem spehSegmentShift_eq_zero_iff_cuspidal {d : ℕ} (hd : 0 < d) :
    (∀ j : Fin d, spehSegmentShift d j = 0) ↔ d = 1 := by
  refine ⟨fun h ↦ ?_, fun h j ↦ by
    subst h; unfold spehSegmentShift; rw [show j.1 = 0 by omega]; norm_num⟩
  have h0 := h ⟨0, hd⟩; rw [spehSegmentShift_zero hd] at h0
  exact_mod_cast (by linarith : (d : ℚ) = 1)
/-- Identification of `spehSegmentShift d` with `hcInfChar (0 : TauCeti.DominantWeight d)`. -/
theorem spehSegmentShift_eq_hcInfChar_zero (d : ℕ) (j : Fin d) :
    spehSegmentShift d j = hcInfChar (0 : TauCeti.DominantWeight d) j := by rw [hcInfChar_zero]; rfl
/-- Casimir / $L^2$-defect identity: $\sum_{j} \delta_d(j)^2 = \frac{d (d^2 - 1)}{12}$. -/
theorem sum_spehSegmentShift_sq (d : ℕ) :
    (∑ j : Fin d, (spehSegmentShift d j) ^ 2) = ((d : ℚ) * ((d : ℚ) ^ 2 - 1)) / 12 := by
  induction d with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp_rw [show ∀ j : Fin n, spehSegmentShift (n + 1) j.castSucc =
        spehSegmentShift n j + (1 : ℚ) / 2 from fun j ↦ by
          unfold spehSegmentShift; rw [Fin.val_castSucc]; push_cast; ring,
      show spehSegmentShift (n + 1) (Fin.last n) = -((n : ℚ) / 2) from by
        unfold spehSegmentShift; simp only [Fin.val_last]; push_cast; ring]
    rw [Finset.sum_congr rfl fun j _ ↦ show (spehSegmentShift n j + (1 : ℚ) / 2) ^ 2 =
          (spehSegmentShift n j) ^ 2 + spehSegmentShift n j + (1 : ℚ) / 4 by ring,
      Finset.sum_add_distrib, Finset.sum_add_distrib, ih, sum_spehSegmentShift n,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
/-- For $d > 0$, the Speh $L^2$-defect vanishes iff $d = 1$ (cuspidal). -/
theorem sum_spehSegmentShift_sq_eq_zero_iff {d : ℕ} (hd : 0 < d) :
    (∑ j : Fin d, (spehSegmentShift d j) ^ 2) = 0 ↔ d = 1 := by
  rw [sum_spehSegmentShift_sq]
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; norm_num⟩
  have hsq : (d : ℚ) ^ 2 = 1 := by
    have := (mul_eq_zero.mp (by linarith : (d : ℚ) * ((d : ℚ) ^ 2 - 1) = 0)).resolve_left
      (Nat.cast_ne_zero.mpr hd.ne'); linarith
  nlinarith [Nat.cast_injective (R := ℚ) (by push_cast; linarith : ((d * d : ℕ) : ℚ) = 1)]
/-- Total rank $\sum_{a \in s} m_a d_a$ of a finite family of Speh blocks. -/
@[expose] def spehBlockTotalRankSum {ι : Type*} (s : Finset ι) (blocks : ι → SpehBlock) : ℕ :=
  ∑ a ∈ s, (blocks a).totalRank
/-- Total Casimir $L^2$-defect vanishes iff every block in the family is cuspidal ($d_a = 1$). -/
theorem sum_spehBlock_defect_eq_zero_iff_all_cuspidal {ι : Type*} (s : Finset ι)
    (blocks : ι → SpehBlock) :
    (∑ a ∈ s, ∑ j : Fin (blocks a).spehLen, (spehSegmentShift (blocks a).spehLen j) ^ 2) = 0 ↔
      ∀ a ∈ s, (blocks a).IsCuspidal := by
  rw [Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _]
  exact ⟨fun h a ha ↦ (sum_spehSegmentShift_sq_eq_zero_iff (blocks a).spehLen_pos).mp (h a ha),
    fun h a ha ↦ (sum_spehSegmentShift_sq_eq_zero_iff (blocks a).spehLen_pos).mpr (h a ha)⟩

end SpehResidualBlocks

/-! ### 2. Speh Infinitesimal Character Collisions and Regular $C$-Algebraic Annihilation -/

section SpehInfinitesimalCharacters

/-- Combined Harish-Chandra infinitesimal character of $\mathrm{Speh}(\pi, d)_\infty$:
$\lambda^{\mathrm{Speh}}(\mu, d)_{i, j} = \mu_i + \frac{d - 1}{2} - j \in \mathbb{Q}$. -/
@[expose] def spehInfChar {m : ℕ} (μ : Fin m → ℚ) (d : ℕ) (p : Fin m × Fin d) : ℚ :=
  μ p.1 + spehSegmentShift d p.2
/-- Flattened Harish-Chandra infinitesimal character `Fin (m * d) → ℚ` via `finProdFinEquiv`. -/
@[expose] def spehInfCharFlat {m d : ℕ} (μ : Fin m → ℚ) (k : Fin (m * d)) : ℚ :=
  spehInfChar μ d (finProdFinEquiv.symm k)
/-- **Conjugate-self-duality of `spehInfChar`**: if $\mu(\mathrm{Fin.rev}\,i) = -\mu(i)$, then
reversing both indices negates `spehInfChar`. -/
theorem spehInfChar_rev_neg {m d : ℕ} {μ : Fin m → ℚ}
    (hμ : ∀ i : Fin m, μ (Fin.rev i) = -μ i) (i : Fin m) (j : Fin d) :
    spehInfChar μ d (Fin.rev i, Fin.rev j) = -spehInfChar μ d (i, j) := by
  unfold spehInfChar; rw [hμ i, spehSegmentShift_rev d j]; ring
/-- **Mean preservation** for `spehInfChar`: $\sum_{i, j} \lambda^{\mathrm{Speh}}_{i, j} =
d \sum_i \mu_i$. -/
theorem sum_spehInfChar {m d : ℕ} (μ : Fin m → ℚ) :
    (∑ p : Fin m × Fin d, spehInfChar μ d p) = (d : ℚ) * ∑ i : Fin m, μ i := by
  rw [Fintype.sum_prod_type]
  simp only [spehInfChar, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, sum_spehSegmentShift d, add_zero, ← Finset.mul_sum]
/-- At Speh length $d = 1$ (cuspidal), `spehInfChar μ 1 (i, j) = μ i`. -/
theorem spehInfChar_cuspidal {m : ℕ} (μ : Fin m → ℚ) (i : Fin m) (j : Fin 1) :
    spehInfChar μ 1 (i, j) = μ i := by
  unfold spehInfChar
  rw [(spehSegmentShift_eq_zero_iff_cuspidal Nat.one_pos).mpr rfl j, add_zero]
/-- At Speh length $d = 1$, `spehInfChar μ 1` is injective iff $\mu$ is injective. -/
theorem spehInfChar_cuspidal_injective_iff {m : ℕ} (μ : Fin m → ℚ) :
    Function.Injective (spehInfChar μ 1) ↔ Function.Injective μ := by
  refine ⟨fun hinj i₁ i₂ h ↦ congrArg Prod.fst <| hinj (by
      rw [spehInfChar_cuspidal, spehInfChar_cuspidal, h] :
      spehInfChar μ 1 (i₁, 0) = spehInfChar μ 1 (i₂, 0)),
    fun hinj ⟨_, _⟩ ⟨_, _⟩ h ↦ by
      rw [spehInfChar_cuspidal, spehInfChar_cuspidal] at h
      exact Prod.ext (hinj h) (Subsingleton.elim _ _)⟩
/-- Injectivity equivalence between `spehInfChar μ d` and `spehInfCharFlat μ`. -/
theorem spehInfCharFlat_injective_iff {m d : ℕ} (μ : Fin m → ℚ) :
    Function.Injective (spehInfCharFlat (d := d) μ) ↔ Function.Injective (spehInfChar μ d) := by
  refine ⟨fun h p₁ p₂ hp ↦ finProdFinEquiv.injective <| h (by
      unfold spehInfCharFlat; simpa only [Equiv.symm_apply_apply] using hp),
    fun h _ _ hk ↦ finProdFinEquiv.symm.injective (h hk)⟩
/-- **Exact integrality criterion for `spehInfChar (hcInfChar dCusp) d`**: coordinates are
integral iff `Even (m + d)`. -/
theorem spehInfChar_hcInfChar_mem_range_intCast_iff {m d : ℕ}
    (dCusp : TauCeti.DominantWeight m) (i : Fin m) (j : Fin d) :
    spehInfChar (hcInfChar dCusp) d (i, j) ∈ Set.range ((↑) : ℤ → ℚ) ↔ Even (m + d) := by
  unfold spehInfChar
  rcases Nat.even_or_odd m with hm_ev | hm_odd <;> rcases Nat.even_or_odd d with hd_ev | hd_odd
  · obtain ⟨a, ha⟩ := (hcInfChar_add_half_mem_range_intCast_iff dCusp i).mpr hm_ev
    obtain ⟨b, hb⟩ := (spehSegmentShift_add_half_mem_range_intCast_iff j).mpr hd_ev
    exact iff_of_true ⟨a + b - 1, by push_cast; linarith⟩ (hm_ev.add hd_ev)
  · refine iff_of_false (fun ⟨c, hc⟩ ↦ (Nat.not_odd_iff_even.mpr hm_ev) <|
      (hcInfChar_mem_range_intCast_iff dCusp i).mp ⟨c -
        ((spehSegmentShift_mem_range_intCast_iff j).mpr hd_odd).choose, by
        have := ((spehSegmentShift_mem_range_intCast_iff j).mpr hd_odd).choose_spec
        push_cast; linarith⟩) (fun h ↦ (Nat.not_even_iff_odd.mpr (hm_ev.add_odd hd_odd)) h)
  · refine iff_of_false (fun ⟨c, hc⟩ ↦ (Nat.not_odd_iff_even.mpr hd_ev) <|
      (spehSegmentShift_mem_range_intCast_iff j).mp ⟨c -
        ((hcInfChar_mem_range_intCast_iff dCusp i).mpr hm_odd).choose, by
        have := ((hcInfChar_mem_range_intCast_iff dCusp i).mpr hm_odd).choose_spec
        push_cast; linarith⟩) (fun h ↦ (Nat.not_even_iff_odd.mpr (hm_odd.add_even hd_ev)) h)
  · obtain ⟨a, ha⟩ := (hcInfChar_mem_range_intCast_iff dCusp i).mpr hm_odd
    obtain ⟨b, hb⟩ := (spehSegmentShift_mem_range_intCast_iff j).mpr hd_odd
    exact iff_of_true ⟨a + b, by push_cast; linarith⟩ (hm_odd.add_odd hd_odd)
/-- Even–even $C$-algebraic parity obstruction: for positive even $m, d$, `spehInfChar` is
integral while every regular $C$-algebraic Harish-Chandra parameter of rank $m d$ is half-integral.
-/
theorem spehInfChar_hcInfChar_even_even_parity_obstruction {E : Type*} [Field E] {m d : ℕ}
    (hm : 0 < m) (hd : 0 < d) (hm_ev : Even m) (hd_ev : Even d)
    (dCusp : TauCeti.DominantWeight m) {a : (E →+* ℂ) → Fin (m * d) → ℤ}
    (ha : IsRegularCAlgebraicWeight a) (τ : E →+* ℂ)
    (e : Fin (m * d) ≃ Fin m × Fin d) :
    spehInfChar (hcInfChar dCusp) d ∘ e ≠ hcInfChar (dominantWeightOfCAlgebraic a ha τ) := fun heq ↦
  (Nat.not_odd_iff_even.mpr (hm_ev.mul_right d)) <|
    (hcInfChar_mem_range_intCast_iff _ ⟨0, Nat.mul_pos hm hd⟩).mp <| by
      rw [← congrFun heq ⟨0, Nat.mul_pos hm hd⟩]
      exact (spehInfChar_hcInfChar_mem_range_intCast_iff dCusp _ _).mpr (hm_ev.add hd_ev)
/-- Bounded-gap collision: if $1 \le k < d$ and $\mu_{i_1} - \mu_{i_2} = k$, `spehInfChar μ d`
collides at $(i_1, k) \neq (i_2, 0)$. -/
theorem spehInfChar_not_injective_of_gap_lt_len {m d : ℕ} {μ : Fin m → ℚ}
    (hgap : ∃ i₁ i₂ : Fin m, ∃ k : ℕ, 1 ≤ k ∧ k < d ∧ μ i₁ - μ i₂ = (k : ℚ)) :
    ¬ Function.Injective (spehInfChar μ d) := by
  obtain ⟨i₁, i₂, k, hk1, hkd, hij⟩ := hgap; intro hinj
  let j₀ : Fin d := ⟨0, by omega⟩; let jk : Fin d := ⟨k, hkd⟩
  have heq : spehInfChar μ d (i₁, jk) = spehInfChar μ d (i₂, j₀) := by
    have hsub := spehSegmentShift_sub d j₀ jk
    unfold spehInfChar; simp only [j₀, jk, Nat.cast_zero, sub_zero] at hsub ⊢; linarith
  have hj := congrArg (fun p : Fin m × Fin d ↦ p.2.1) (hinj heq); simp only [j₀, jk] at hj; omega
/-- Regularity obstruction ($d \ge 2$): if $\mu_{i_1} - \mu_{i_2} = 1$, `spehInfChar μ d`
collides at $(i_1, 1) \neq (i_2, 0)$ and is not injective. -/
theorem spehInfChar_not_injective_of_unit_gap {m d : ℕ} {μ : Fin m → ℚ}
    (hd : 2 ≤ d) (hgap : ∃ i₁ i₂ : Fin m, μ i₁ - μ i₂ = 1) :
    ¬ Function.Injective (spehInfChar μ d) :=
  let ⟨i₁, i₂, hij⟩ := hgap
  spehInfChar_not_injective_of_gap_lt_len ⟨i₁, i₂, 1, le_rfl, hd, by simpa using hij⟩
/-- Adjacent-equal dominant weight obstruction: $d_{\mathrm{cusp}}(i) = d_{\mathrm{cusp}}(i+1)$
and $d \ge 2$ force `spehInfChar (hcInfChar dCusp) d` to be non-injective. -/
theorem spehInfChar_hcInfChar_not_injective_of_adj_eq {m d : ℕ}
    (dCusp : TauCeti.DominantWeight m) (hd : 2 ≤ d)
    (i : Fin m) (hi : i.1 + 1 < m) (heq : dCusp.1 i = dCusp.1 ⟨i.1 + 1, hi⟩) :
    ¬ Function.Injective (spehInfChar (hcInfChar dCusp) d) :=
  spehInfChar_not_injective_of_unit_gap hd ⟨i, ⟨i.1 + 1, hi⟩, by
    rw [hcInfChar_sub, heq]; push_cast; ring⟩
/-- For $m \ge 2$ and $d \ge 2$, `spehInfChar (hcInfChar 0) d` is never injective. -/
theorem spehInfChar_hcInfChar_zero_not_injective {m d : ℕ} (hm : 2 ≤ m) (hd : 2 ≤ d) :
    ¬ Function.Injective (spehInfChar (hcInfChar (0 : TauCeti.DominantWeight m)) d) :=
  spehInfChar_hcInfChar_not_injective_of_adj_eq 0 hd ⟨0, by omega⟩ (show 0 + 1 < m by omega) rfl
/-- Non-injective Speh parameters are incompatible with every regular $C$-algebraic weight. -/
theorem spehInfChar_ne_regularCAlgebraic_of_not_injective {E : Type*} [Field E] {m d : ℕ}
    {μ : Fin m → ℚ} (hni : ¬ Function.Injective (spehInfChar μ d))
    {a : (E →+* ℂ) → Fin (m * d) → ℤ} (ha : IsRegularCAlgebraicWeight a)
    (τ : E →+* ℂ) (e : Fin (m * d) ≃ Fin m × Fin d) :
    (spehInfChar μ d ∘ e ≠ hcInfChar (dominantWeightOfCAlgebraic a ha τ)) ∧
      ((fun k ↦ 2 * spehInfChar μ d (e k)) ≠
        fun k ↦ (harishChandraDoubledParam a τ k : ℚ)) := by
  refine ⟨fun h ↦ hni fun _ _ hp ↦ e.symm.injective <|
      (h ▸ hcInfChar_injective_coord (dominantWeightOfCAlgebraic a ha τ))
        (by simp only [Function.comp_apply, Equiv.apply_symm_apply, hp]),
    fun h ↦ hni fun p₁ p₂ hp ↦ e.symm.injective <|
      (strictAnti_harishChandraDoubledParam ha τ).injective <| Int.cast_injective <| by
        have h1 := congrFun h (e.symm p₁); have h2 := congrFun h (e.symm p₂)
        simp only [Equiv.apply_symm_apply] at h1 h2; rw [← h1, ← h2, hp]⟩
/-- Archimedean Lefschetz annihilation of any Weyl-numerator character attached to an affine image
of a non-injective Speh parameter. -/
theorem twistedArchTrace_lefschetz_speh_collision_eq_zero {E : Type*} [Field E] {m d : ℕ}
    (a : (E →+* ℂ) → Fin (m * d) → ℤ) (ha : IsRegularCAlgebraicWeight a)
    (τ : E →+* ℂ) {μ : Fin m → ℚ} (hni : ¬ Function.Injective (spehInfChar μ d))
    (e : Fin (m * d) ≃ Fin m × Fin d) {c₁ c₀ : ℚ}
    {ν : Fin (m * d) → ℤ} (hν : ∀ k : Fin (m * d), (ν k : ℚ) = c₁ * spehInfChar μ d (e k) + c₀)
    {Θ : (Fin (m * d) → ℝ) → (Fin (m * d) → ℝ) → ℂ}
    (hΘ : ∀ θ₁ θ₂ : Fin (m * d) → ℝ,
      Θ θ₁ θ₂ * compactWeylNumerator (compactWeylShift (m * d)) (θ₁ - θ₂) =
        compactWeylNumerator ν (θ₁ - θ₂)) :
    twistedArchTrace (twistedGLLefschetzPseudocoeff a ha τ) Θ = 0 := by
  have hν_ni : ¬ Function.Injective ν := fun hinj ↦ hni fun _ _ hp ↦
    e.symm.injective <| hinj <| Int.cast_injective <| by
      rw [hν, hν, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hp]
  change twistedArchTrace (twistedLefschetzPseudocoeff (dominantWeightOfCAlgebraic a ha τ)) Θ = 0
  exact twistedArchTrace_lefschetz_singular_eq_zero (dominantWeightOfCAlgebraic a ha τ) hν_ni hΘ
/-- Finite discrete twisted trace decomposition $\sum_{i \in s} m_i \cdot T_i$. -/
@[expose] def twistedEisDiscreteSpecSum {ι : Type*} (s : Finset ι) (mult archTrace : ι → ℂ) : ℂ :=
  ∑ i ∈ s, mult i * archTrace i
/-- Temperedness selection under regular Lefschetz pseudocoefficients: annihilating colliding
residual blocks restricts `twistedEisDiscreteSpecSum` identically to cuspidal ($d = 1$) blocks. -/
theorem twistedEisDiscreteSpecSum_tempered_selection {ι : Type*} {n : ℕ}
    (s : Finset ι) (blocks : ι → SpehBlock) (infChar : ι → Fin n → ℚ)
    (mult archTrace : ι → ℂ)
    (hann : ∀ i ∈ s, ¬ Function.Injective (infChar i) → archTrace i = 0)
    (hres : ∀ i ∈ s, (blocks i).IsResidual → ¬ Function.Injective (infChar i)) :
    twistedEisDiscreteSpecSum s mult archTrace =
        twistedEisDiscreteSpecSum (s.filter fun i ↦ (blocks i).IsCuspidal) mult archTrace ∧
      ∀ i ∈ s, mult i * archTrace i ≠ 0 →
        (blocks i).IsCuspidal ∧ Function.Injective (infChar i) := by
  have hkill : ∀ i ∈ s, ¬ (blocks i).IsCuspidal → mult i * archTrace i = 0 := fun i hi hnc ↦ by
    rw [hann i hi (hres i hi (((blocks i).isCuspidal_or_isResidual).resolve_left hnc)), mul_zero]
  refine ⟨?_, fun i hi hnz ↦ ?_⟩
  · unfold twistedEisDiscreteSpecSum; symm
    exact Finset.sum_subset (Finset.filter_subset _ s) fun i hi hnot ↦
      hkill i hi fun hc ↦ hnot (Finset.mem_filter.mpr ⟨hi, hc⟩)
  · have htr_ne : archTrace i ≠ 0 := fun h0 ↦ hnz (by rw [h0, mul_zero])
    exact ⟨by by_contra hnc; exact hnz (hkill i hi hnc),
      by by_contra hni; exact htr_ne (hann i hi hni)⟩
/-- Regular $C$-algebraic weight selection on discrete Speh decompositions. -/
theorem twistedEisDiscreteSpecSum_regularWeight_selection {E ι : Type*} [Field E]
    {n : ℕ} (a : (E →+* ℂ) → Fin n → ℤ) (ha : IsRegularCAlgebraicWeight a)
    (τ : E →+* ℂ) (s : Finset ι) (infChar : ι → Fin n → ℚ) (mult archTrace : ι → ℂ)
    (hmatch : ∀ i ∈ s,
      (∀ σ : Equiv.Perm (Fin n),
        infChar i ∘ σ ≠ hcInfChar (dominantWeightOfCAlgebraic a ha τ)) → archTrace i = 0) :
    (∀ i ∈ s, ¬ Function.Injective (infChar i) → archTrace i = 0) ∧
      twistedEisDiscreteSpecSum s mult archTrace =
        twistedEisDiscreteSpecSum (s.filter fun i ↦ ∃ σ : Equiv.Perm (Fin n),
          infChar i ∘ σ = hcInfChar (dominantWeightOfCAlgebraic a ha τ)) mult archTrace ∧
      ∀ i ∈ s, mult i * archTrace i ≠ 0 → Function.Injective (infChar i) ∧
        ∃ σ : Equiv.Perm (Fin n),
          infChar i ∘ σ = hcInfChar (dominantWeightOfCAlgebraic a ha τ) := by
  have hni_zero : ∀ i ∈ s, ¬ Function.Injective (infChar i) → archTrace i = 0 :=
    fun i hi hni ↦ hmatch i hi fun σ hσ ↦ hni fun _ _ hxy ↦ σ.symm.injective <|
      (hσ ▸ hcInfChar_injective_coord (dominantWeightOfCAlgebraic a ha τ))
        (by simp only [Function.comp_apply, Equiv.apply_symm_apply, hxy])
  refine ⟨hni_zero, ?_, fun i hi hnz ↦ ?_⟩
  · unfold twistedEisDiscreteSpecSum; symm
    exact Finset.sum_subset (Finset.filter_subset _ s) fun i hi hnot ↦ by
      rw [hmatch i hi fun σ hσ ↦ hnot (Finset.mem_filter.mpr ⟨hi, σ, hσ⟩), mul_zero]
  · have htr_ne : archTrace i ≠ 0 := fun h0 ↦ hnz (by rw [h0, mul_zero])
    exact ⟨by by_contra hni; exact htr_ne (hni_zero i hi hni),
      by by_contra hno; exact htr_ne (hmatch i hi fun σ hσ ↦ hno ⟨σ, hσ⟩)⟩

end SpehInfinitesimalCharacters

/-! ### 3. Twisted Intertwining Operators and Functional Equation Calculus -/

section TwistedIntertwiningOperators

/-- A $\theta$-twisted intertwining pair $(M, I_\theta)$ with involutive $I_\theta^2 = \mathrm{id}$.
-/
structure TwistedIntertwiner (V : Type*) [AddCommGroup V] [Module ℂ V] where
  /-- Levi intertwining operator $M(w, \lambda)$. -/
  intertwiner : V →ₗ[ℂ] V
  /-- Involutive outer twist $I_\theta$. -/
  thetaOp : V →ₗ[ℂ] V
  /-- Involutivity $I_\theta^2 = \mathrm{id}_V$. -/
  thetaOp_involutive : thetaOp.comp thetaOp = LinearMap.id
/-- Composite $\theta$-twisted intertwining operator $I_\theta \circ M(w, \lambda)$. -/
@[expose] def TwistedIntertwiner.twistedOp {V : Type*} [AddCommGroup V] [Module ℂ V]
    (T : TwistedIntertwiner V) : V →ₗ[ℂ] V := T.thetaOp.comp T.intertwiner
/-- Linear equivalence built from mutually inverse intertwining operators. -/
@[expose] def twistedEisIntertwinerEquiv {V : Type*} [AddCommGroup V] [Module ℂ V]
    (M M_inv : V →ₗ[ℂ] V) (hr : M.comp M_inv = LinearMap.id) (hl : M_inv.comp M = LinearMap.id) :
    V ≃ₗ[ℂ] V := LinearEquiv.ofLinearMap M M_inv hr hl
/-- Langlands–Arthur functional-equation invertibility in finite dimensions. -/
theorem twistedEis_functionalEq_invertible {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {M M_inv : V →ₗ[ℂ] V} (hfe : M.comp M_inv = LinearMap.id) :
    M_inv.comp M = LinearMap.id ∧ IsUnit M ∧ Function.Bijective M := by
  have hsurj : Function.Surjective M := fun y ↦ ⟨M_inv y, LinearMap.congr_fun hfe y⟩
  have hinj : Function.Injective M := LinearMap.injective_iff_surjective.mpr hsurj
  have hleft : M_inv.comp M = LinearMap.id := LinearMap.ext fun x ↦ hinj <| by
    rw [LinearMap.comp_apply, LinearMap.id_apply]; exact LinearMap.congr_fun hfe (M x)
  exact ⟨hleft, ⟨⟨M, M_inv, hfe, hleft⟩, rfl⟩, hinj, hsurj⟩
/-- Twisted functional-equation compatibility: $(I_\theta M(\theta w))(I_\theta M(w^{-1})) =
\mathrm{id}$. -/
theorem twistedEis_twistedOp_functionalEq {V : Type*} [AddCommGroup V] [Module ℂ V]
    {I_θ M M_θ M_inv : V →ₗ[ℂ] V} (hsq : I_θ.comp I_θ = LinearMap.id)
    (hconj : I_θ.comp M = M_θ.comp I_θ) (hfe : M.comp M_inv = LinearMap.id) :
    (I_θ.comp M_θ).comp (I_θ.comp M_inv) = LinearMap.id := LinearMap.ext fun v ↦ by
  have h1 := LinearMap.congr_fun hconj (M_inv v); have h2 := LinearMap.congr_fun hsq (M (M_inv v))
  have h3 := LinearMap.congr_fun hfe v
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at h1 h2 h3 ⊢; rw [← h1, h2, h3]
/-- On the $\theta$-fixed locus ($I_\theta M = M I_\theta$), $I_\theta M$ commutes with $M$ and
$I_\theta$, and $(I_\theta M)^2 = M^2$. -/
theorem twistedEis_thetaFixed_commute {V : Type*} [AddCommGroup V] [Module ℂ V]
    (T : TwistedIntertwiner V)
    (hcomm : T.thetaOp.comp T.intertwiner = T.intertwiner.comp T.thetaOp) :
    T.twistedOp.comp T.intertwiner = T.intertwiner.comp T.twistedOp ∧
      T.twistedOp.comp T.thetaOp = T.thetaOp.comp T.twistedOp ∧
      T.twistedOp.comp T.twistedOp = T.intertwiner.comp T.intertwiner :=
  ⟨LinearMap.ext fun v ↦ LinearMap.congr_fun hcomm (T.intertwiner v),
   LinearMap.ext fun v ↦ congrArg T.thetaOp (LinearMap.congr_fun hcomm v).symm,
   LinearMap.ext fun v ↦ by
     have h1 := LinearMap.congr_fun hcomm (T.thetaOp (T.intertwiner v))
     have h2 := LinearMap.congr_fun T.thetaOp_involutive (T.intertwiner v)
     simp only [TwistedIntertwiner.twistedOp, LinearMap.comp_apply, LinearMap.id_apply] at h1 h2 ⊢
     rw [h1, h2]⟩
/-- Spectral projector $P_+ = \frac{1}{2}(\mathrm{id} + I_\theta)$ onto $V_+$. -/
@[expose] def twistedEisParityProjPos {V : Type*} [AddCommGroup V] [Module ℂ V]
    (I_θ : V →ₗ[ℂ] V) : V →ₗ[ℂ] V := ((2 : ℂ)⁻¹) • (LinearMap.id + I_θ)
/-- Spectral projector $P_- = \frac{1}{2}(\mathrm{id} - I_\theta)$ onto $V_-$. -/
@[expose] def twistedEisParityProjNeg {V : Type*} [AddCommGroup V] [Module ℂ V]
    (I_θ : V →ₗ[ℂ] V) : V →ₗ[ℂ] V := ((2 : ℂ)⁻¹) • (LinearMap.id - I_θ)
/-- The $+1$ eigenspace $V_+ = \ker(I_\theta - \mathrm{id})$. -/
@[expose] def twistedEisEvenSubmodule {V : Type*} [AddCommGroup V] [Module ℂ V]
    (I_θ : V →ₗ[ℂ] V) : Submodule ℂ V := LinearMap.ker (I_θ - LinearMap.id)
/-- The $-1$ eigenspace $V_- = \ker(I_\theta + \mathrm{id})$. -/
@[expose] def twistedEisOddSubmodule {V : Type*} [AddCommGroup V] [Module ℂ V]
    (I_θ : V →ₗ[ℂ] V) : Submodule ℂ V := LinearMap.ker (I_θ + LinearMap.id)
/-- Membership in $V_+$ iff $I_\theta v = v$. -/
theorem mem_twistedEisEvenSubmodule_iff {V : Type*} [AddCommGroup V] [Module ℂ V]
    (I_θ : V →ₗ[ℂ] V) (v : V) : v ∈ twistedEisEvenSubmodule I_θ ↔ I_θ v = v := by
  unfold twistedEisEvenSubmodule
  simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
/-- Membership in $V_-$ iff $I_\theta v = -v$. -/
theorem mem_twistedEisOddSubmodule_iff {V : Type*} [AddCommGroup V] [Module ℂ V]
    (I_θ : V →ₗ[ℂ] V) (v : V) : v ∈ twistedEisOddSubmodule I_θ ↔ I_θ v = -v := by
  unfold twistedEisOddSubmodule
  simp only [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply, add_eq_zero_iff_eq_neg]
/-- Complementary idempotent relations for $P_+$ and $P_-$. -/
theorem twistedEisParityProj_relations {V : Type*} [AddCommGroup V] [Module ℂ V]
    {I_θ : V →ₗ[ℂ] V} (hsq : I_θ.comp I_θ = LinearMap.id) :
    twistedEisParityProjPos I_θ + twistedEisParityProjNeg I_θ = LinearMap.id ∧
      twistedEisParityProjPos I_θ - twistedEisParityProjNeg I_θ = I_θ ∧
      (twistedEisParityProjPos I_θ).comp (twistedEisParityProjPos I_θ) =
        twistedEisParityProjPos I_θ ∧
      (twistedEisParityProjNeg I_θ).comp (twistedEisParityProjNeg I_θ) =
        twistedEisParityProjNeg I_θ ∧
      (twistedEisParityProjPos I_θ).comp (twistedEisParityProjNeg I_θ) = 0 ∧
      (twistedEisParityProjNeg I_θ).comp (twistedEisParityProjPos I_θ) = 0 := by
  have hI : ∀ v : V, I_θ (I_θ v) = v := fun v ↦ LinearMap.congr_fun hsq v
  have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
  have hh : (2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ * 2 = (2 : ℂ)⁻¹ := by norm_num
  refine ⟨LinearMap.ext fun v ↦ ?_, LinearMap.ext fun v ↦ ?_, LinearMap.ext fun v ↦ ?_,
    LinearMap.ext fun v ↦ ?_, LinearMap.ext fun v ↦ ?_, LinearMap.ext fun v ↦ ?_⟩ <;>
    simp only [twistedEisParityProjPos, twistedEisParityProjNeg, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
      LinearMap.zero_apply, map_smul, map_add, map_sub, hI v]
  · rw [← smul_add, show v + I_θ v + (v - I_θ v) = (2 : ℂ) • v by rw [two_smul]; abel,
      smul_smul, inv_mul_cancel₀ h2, one_smul]
  · rw [← smul_sub, show v + I_θ v - (v - I_θ v) = (2 : ℂ) • I_θ v by rw [two_smul]; abel,
      smul_smul, inv_mul_cancel₀ h2, one_smul]
  · rw [← smul_add, show v + I_θ v + (I_θ v + v) = (2 : ℂ) • (v + I_θ v) by rw [two_smul]; abel,
      smul_smul, smul_smul, hh]
  · rw [← smul_sub, show v - I_θ v - (I_θ v - v) = (2 : ℂ) • (v - I_θ v) by rw [two_smul]; abel,
      smul_smul, smul_smul, hh]
  · rw [← smul_sub, show v + I_θ v - (I_θ v + v) = 0 by abel, smul_zero, smul_zero]
  · rw [← smul_add, show v - I_θ v + (I_θ v - v) = 0 by abel, smul_zero, smul_zero]
/-- Complementary splitting $V = V_+ \oplus V_-$ for an involutive $\theta$-twist. -/
theorem isCompl_twistedEisEven_odd {V : Type*} [AddCommGroup V] [Module ℂ V]
    {I_θ : V →ₗ[ℂ] V} (hsq : I_θ.comp I_θ = LinearMap.id) :
    IsCompl (twistedEisEvenSubmodule I_θ) (twistedEisOddSubmodule I_θ) := by
  have hI : ∀ v : V, I_θ (I_θ v) = v := fun v ↦ LinearMap.congr_fun hsq v
  refine ⟨Submodule.disjoint_def.mpr fun v hv1 hv2 ↦ ?_,
    codisjoint_iff.mpr <| eq_top_iff.mpr fun v _ ↦ ?_⟩
  · have hneg : v = -v := ((mem_twistedEisEvenSubmodule_iff I_θ v).mp hv1).symm.trans
      ((mem_twistedEisOddSubmodule_iff I_θ v).mp hv2)
    have h2v : (2 : ℂ) • v = 0 := by rw [two_smul]; nth_rw 2 [hneg]; exact add_neg_cancel v
    exact (smul_eq_zero.mp h2v).resolve_left two_ne_zero
  · have hsum : twistedEisParityProjPos I_θ v + twistedEisParityProjNeg I_θ v = v := by
      simpa only [LinearMap.add_apply, LinearMap.id_apply] using
        LinearMap.congr_fun (twistedEisParityProj_relations hsq).1 v
    rw [← hsum]
    refine Submodule.add_mem_sup ?_ ?_
    · rw [mem_twistedEisEvenSubmodule_iff]; simp only [twistedEisParityProjPos,
        LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply, map_smul, map_add, hI v,
        add_comm]
    · rw [mem_twistedEisOddSubmodule_iff]; simp only [twistedEisParityProjNeg,
        LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply, map_smul, map_sub, hI v,
        ← smul_neg, neg_sub]
/-- When $I_\theta M = M I_\theta$, both $V_+$ and $V_-$ are $M$-invariant. -/
theorem twistedEisEven_odd_invariant {V : Type*} [AddCommGroup V] [Module ℂ V]
    {I_θ M : V →ₗ[ℂ] V} (hcomm : I_θ.comp M = M.comp I_θ) :
    (∀ v ∈ twistedEisEvenSubmodule I_θ, M v ∈ twistedEisEvenSubmodule I_θ) ∧
      (∀ v ∈ twistedEisOddSubmodule I_θ, M v ∈ twistedEisOddSubmodule I_θ) :=
  ⟨fun v hv ↦ (mem_twistedEisEvenSubmodule_iff I_θ _).mpr <| (LinearMap.congr_fun hcomm v).trans
      (by rw [LinearMap.comp_apply, (mem_twistedEisEvenSubmodule_iff I_θ v).mp hv]),
   fun v hv ↦ (mem_twistedEisOddSubmodule_iff I_θ _).mpr <| (LinearMap.congr_fun hcomm v).trans
      (by rw [LinearMap.comp_apply, (mem_twistedEisOddSubmodule_iff I_θ v).mp hv, map_neg])⟩
/-- Projector trace decomposition: $\mathrm{tr}(I_\theta M) = \mathrm{tr}(P_+ M) -
\mathrm{tr}(P_- M)$ and $\mathrm{tr}(M) = \mathrm{tr}(P_+ M) + \mathrm{tr}(P_- M)$. -/
theorem trace_twistedOp_eq_proj_sub {V : Type*} [AddCommGroup V] [Module ℂ V]
    (T : TwistedIntertwiner V) :
    LinearMap.trace ℂ V T.twistedOp =
        LinearMap.trace ℂ V ((twistedEisParityProjPos T.thetaOp).comp T.intertwiner) -
          LinearMap.trace ℂ V ((twistedEisParityProjNeg T.thetaOp).comp T.intertwiner) ∧
      LinearMap.trace ℂ V T.intertwiner =
        LinearMap.trace ℂ V ((twistedEisParityProjPos T.thetaOp).comp T.intertwiner) +
          LinearMap.trace ℂ V ((twistedEisParityProjNeg T.thetaOp).comp T.intertwiner) := by
  have hrel := twistedEisParityProj_relations T.thetaOp_involutive
  refine ⟨?_, ?_⟩
  · unfold TwistedIntertwiner.twistedOp
    conv_lhs => rw [← hrel.2.1]
    rw [LinearMap.sub_comp, map_sub]
  · conv_lhs => rw [← LinearMap.id_comp T.intertwiner, ← hrel.1]
    rw [LinearMap.add_comp, map_add]
/-- Restricted-eigenspace trace difference on the $\theta$-fixed locus:
$\mathrm{tr}_V(I_\theta M) = \mathrm{tr}_{V_+}(M|_{V_+}) - \mathrm{tr}_{V_-}(M|_{V_-})$ and
$\mathrm{tr}_V(M) = \mathrm{tr}_{V_+}(M|_{V_+}) + \mathrm{tr}_{V_-}(M|_{V_-})$. -/
theorem trace_twistedOp_eq_eigenspace_sub {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (T : TwistedIntertwiner V)
    (hcomm : T.thetaOp.comp T.intertwiner = T.intertwiner.comp T.thetaOp) :
    let hinv := twistedEisEven_odd_invariant hcomm
    let Mpos := T.intertwiner.restrict hinv.1
    let Mneg := T.intertwiner.restrict hinv.2
    LinearMap.trace ℂ V T.twistedOp =
        LinearMap.trace ℂ (twistedEisEvenSubmodule T.thetaOp) Mpos -
          LinearMap.trace ℂ (twistedEisOddSubmodule T.thetaOp) Mneg ∧
      LinearMap.trace ℂ V T.intertwiner =
        LinearMap.trace ℂ (twistedEisEvenSubmodule T.thetaOp) Mpos +
          LinearMap.trace ℂ (twistedEisOddSubmodule T.thetaOp) Mneg := by
  intro hinv Mpos Mneg
  let e := Submodule.prodEquivOfIsCompl (twistedEisEvenSubmodule T.thetaOp)
    (twistedEisOddSubmodule T.thetaOp) (isCompl_twistedEisEven_odd T.thetaOp_involutive)
  have htw : e.conj (LinearMap.prodMap Mpos (-Mneg)) = T.twistedOp := LinearMap.ext fun v ↦ by
    obtain ⟨⟨x, y⟩, rfl⟩ := e.surjective v
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply, LinearMap.prodMap_apply, LinearMap.neg_apply,
      TwistedIntertwiner.twistedOp]
    change (Mpos x : V) + (-(Mneg y) : V) = T.thetaOp (T.intertwiner ((x : V) + (y : V)))
    rw [map_add, map_add, (mem_twistedEisEvenSubmodule_iff T.thetaOp _).mp (hinv.1 x x.2),
      (mem_twistedEisOddSubmodule_iff T.thetaOp _).mp (hinv.2 y y.2)]; rfl
  have huntw : e.conj (LinearMap.prodMap Mpos Mneg) = T.intertwiner := LinearMap.ext fun v ↦ by
    obtain ⟨⟨x, y⟩, rfl⟩ := e.surjective v
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply, LinearMap.prodMap_apply]
    change (Mpos x : V) + (Mneg y : V) = T.intertwiner ((x : V) + (y : V)); rw [map_add]; rfl
  exact ⟨by rw [← htw, LinearMap.trace_conj', LinearMap.trace_prodMap', map_neg, sub_eq_add_neg],
    by rw [← huntw, LinearMap.trace_conj', LinearMap.trace_prodMap']⟩
/-- Levi-induced block-permutation intertwining operator on `ι → W`. -/
@[expose] def twistedEisPermBlockOp {ι W : Type*} [AddCommGroup W] [Module ℂ W]
    (w : Equiv.Perm ι) (f : ι → (W →ₗ[ℂ] W)) : (ι → W) →ₗ[ℂ] (ι → W) where
  toFun v i := f i (v (w i))
  map_add' _ _ := funext fun _ ↦ by simp only [Pi.add_apply, map_add]
  map_smul' _ _ := funext fun _ ↦ by simp only [Pi.smul_apply, map_smul, RingHom.id_apply]
/-- Levi-induced block-permutation intertwining operator on dependent summands `(i : ι) → W i`. -/
@[expose] def twistedEisDepBlockOp {ι : Type*} {W : ι → Type*}
    [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    (w : Equiv.Perm ι) (f : ∀ i : ι, W (w i) →ₗ[ℂ] W i) :
    ((i : ι) → W i) →ₗ[ℂ] ((i : ι) → W i) where
  toFun v i := f i (v (w i))
  map_add' _ _ := funext fun _ ↦ by simp only [Pi.add_apply, map_add]
  map_smul' _ _ := funext fun _ ↦ by simp only [Pi.smul_apply, map_smul, RingHom.id_apply]
/-- Composition law for `twistedEisPermBlockOp`. -/
theorem twistedEisPermBlockOp_comp {ι W : Type*} [AddCommGroup W] [Module ℂ W]
    (w₁ w₂ : Equiv.Perm ι) (f₁ f₂ : ι → (W →ₗ[ℂ] W)) :
    (twistedEisPermBlockOp w₁ f₁).comp (twistedEisPermBlockOp w₂ f₂) =
      twistedEisPermBlockOp (w₂ * w₁) (fun i ↦ (f₁ i).comp (f₂ (w₁ i))) := by
  ext v i; simp only [LinearMap.comp_apply, twistedEisPermBlockOp, LinearMap.coe_mk,
    AddHom.coe_mk, Equiv.Perm.coe_mul, Function.comp_apply]
private lemma pi_end_decomp_single_proj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    (T : ((i : ι) → W i) →ₗ[ℂ] ((i : ι) → W i)) :
    T = ∑ i : ι, T.comp ((LinearMap.single ℂ W i).comp (LinearMap.proj (R := ℂ) (φ := W) i)) :=
  LinearMap.ext fun v ↦ by
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.single_apply,
      LinearMap.proj_apply]
    rw [← map_sum]; congr 1; funext j; symm
    rw [Finset.sum_apply, Finset.sum_eq_single j (fun k _ hkj ↦ Pi.single_eq_of_ne' hkj (v k))
      (fun h ↦ absurd (Finset.mem_univ j) h), Pi.single_eq_same]
/-- Exact fixed-point trace formula: $\mathrm{tr}_{\iota \to W}(M_w) =
\sum_{i : w(i) = i} \mathrm{tr}_W(f_i)$. -/
theorem trace_twistedEisPermBlockOp_eq_sum_fixed {ι W : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (w : Equiv.Perm ι) (f : ι → (W →ₗ[ℂ] W)) :
    LinearMap.trace ℂ (ι → W) (twistedEisPermBlockOp w f) =
      ∑ i ∈ Finset.univ.filter (fun i : ι ↦ w i = i), LinearMap.trace ℂ W (f i) := by
  rw [pi_end_decomp_single_proj (W := fun _ : ι ↦ W) (twistedEisPermBlockOp w f), map_sum,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← LinearMap.comp_assoc, LinearMap.trace_comp_comm']
  by_cases hwi : w i = i
  · rw [ite_eq_left hwi]; congr 1
    exact LinearMap.ext fun x ↦ by
      simp only [LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.single_apply,
        twistedEisPermBlockOp, LinearMap.coe_mk, AddHom.coe_mk, hwi, Pi.single_eq_same]
  · rw [ite_eq_right hwi, show (LinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ W) i).comp
        ((twistedEisPermBlockOp w f).comp (LinearMap.single ℂ (fun _ : ι ↦ W) i)) = 0 from
      LinearMap.ext fun x ↦ by
        simp only [LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.single_apply,
          twistedEisPermBlockOp, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply,
          Pi.single_eq_of_ne hwi, map_zero], map_zero]
/-- Off-diagonal trace vanishing (uniform summands): if $\forall i, w(i) \neq i$, trace is $0$. -/
theorem trace_twistedEisPermBlockOp_eq_zero_of_derangement {ι W : Type*} [Finite ι]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {w : Equiv.Perm ι} (hw : ∀ i : ι, w i ≠ i) (f : ι → (W →ₗ[ℂ] W)) :
    LinearMap.trace ℂ (ι → W) (twistedEisPermBlockOp w f) = 0 := by
  classical
  have := Fintype.ofFinite ι
  rw [trace_twistedEisPermBlockOp_eq_sum_fixed]
  exact Finset.sum_eq_zero fun i hi ↦ absurd (Finset.mem_filter.mp hi).2 (hw i)
/-- Off-diagonal trace vanishing (dependent Levi summands): if $\forall i, w(i) \neq i$, trace is
$0$. -/
theorem trace_twistedEisDepBlockOp_eq_zero_of_derangement {ι : Type*} [Finite ι]
    {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    [∀ i, FiniteDimensional ℂ (W i)]
    {w : Equiv.Perm ι} (hw : ∀ i : ι, w i ≠ i) (f : ∀ i : ι, W (w i) →ₗ[ℂ] W i) :
    LinearMap.trace ℂ ((i : ι) → W i) (twistedEisDepBlockOp w f) = 0 := by
  classical
  have := Fintype.ofFinite ι
  rw [pi_end_decomp_single_proj (W := W) (twistedEisDepBlockOp w f), map_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [← LinearMap.comp_assoc, LinearMap.trace_comp_comm',
    show (LinearMap.proj (R := ℂ) (φ := W) i).comp
      ((twistedEisDepBlockOp w f).comp (LinearMap.single ℂ W i)) = 0 from
    LinearMap.ext fun x ↦ by
      simp only [LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.single_apply,
        twistedEisDepBlockOp, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply,
        Pi.single_eq_of_ne (hw i), map_zero], map_zero]

end TwistedIntertwiningOperators

/-! ### 4. Arthur's Discrete-Part Twisted Trace Formula Coefficients $a_{\mathrm{disc}}^G$ -/

section ArthurDiscreteCoefficients

/-- Coordinate-sum linear functional $x \mapsto \sum_{a : \mathrm{Fin}\,r} x_a$ on $\mathbb{Q}^r$.
-/
@[expose] def leviSumFunctional (r : ℕ) : (Fin r → ℚ) →ₗ[ℚ] ℚ where
  toFun x := ∑ a : Fin r, x a
  map_add' _ _ := Finset.sum_add_distrib
  map_smul' c x := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
/-- Trace-zero Levi hyperplane $\mathfrak{a}_M^G = \{x : \mathrm{Fin}\,r \to \mathbb{Q} \mid
\sum_a x_a = 0\}$ for an equal-block Levi $M \cong \mathrm{GL}_m^r \le \mathrm{GL}_{m r}$. -/
@[expose] def leviZeroSumSubspace (r : ℕ) : Submodule ℚ (Fin r → ℚ) :=
  LinearMap.ker (leviSumFunctional r)
/-- Membership in $\mathfrak{a}_M^G$ iff $\sum_a x_a = 0$. -/
theorem mem_leviZeroSumSubspace_iff (r : ℕ) (x : Fin r → ℚ) :
    x ∈ leviZeroSumSubspace r ↔ ∑ a : Fin r, x a = 0 := Iff.rfl
/-- Permutation endomorphism $x \mapsto x \circ w$ on $\mathbb{Q}^r$ given by `w.permMatrix ℚ`. -/
@[expose] def weylPermLin {r : ℕ} (w : Equiv.Perm (Fin r)) : (Fin r → ℚ) →ₗ[ℚ] (Fin r → ℚ) :=
  Matrix.toLin' (w.permMatrix ℚ)
/-- Linear map $x \mapsto (w - 1) x$ on $\mathbb{Q}^r$ given by `w.permMatrix ℚ - 1`. -/
@[expose] def weylPermSubOneLin {r : ℕ} (w : Equiv.Perm (Fin r)) : (Fin r → ℚ) →ₗ[ℚ] (Fin r → ℚ) :=
  Matrix.toLin' (w.permMatrix ℚ - 1)
private lemma weylPermLin_apply_aux {r : ℕ} (w : Equiv.Perm (Fin r)) (x : Fin r → ℚ) :
    weylPermLin w x = x ∘ w := by
  unfold weylPermLin; rw [Matrix.toLin'_apply, Matrix.permMatrix_mulVec]
private lemma weylPermSubOneLin_apply_aux {r : ℕ} (w : Equiv.Perm (Fin r)) (x : Fin r → ℚ) :
    weylPermSubOneLin w x = (x ∘ w) - x := by
  unfold weylPermSubOneLin
  rw [Matrix.toLin'_apply, Matrix.sub_mulVec, Matrix.permMatrix_mulVec, Matrix.one_mulVec]
private lemma weylPermLin_mem_leviZeroSum {r : ℕ} (w : Equiv.Perm (Fin r)) {x : Fin r → ℚ}
    (hx : x ∈ leviZeroSumSubspace r) : weylPermLin w x ∈ leviZeroSumSubspace r := by
  rw [mem_leviZeroSumSubspace_iff, weylPermLin_apply_aux]; exact (Equiv.sum_comp w x).trans hx
/-- Every vector in the image of `weylPermSubOneLin w` lies in $\mathfrak{a}_M^G$. -/
theorem weylPermSubOneLin_mem_leviZeroSum {r : ℕ} (w : Equiv.Perm (Fin r)) (x : Fin r → ℚ) :
    weylPermSubOneLin w x ∈ leviZeroSumSubspace r := by
  rw [mem_leviZeroSumSubspace_iff, weylPermSubOneLin_apply_aux]
  change (∑ a : Fin r, (x (w a) - x a)) = 0
  rw [Finset.sum_sub_distrib, Equiv.sum_comp w x, sub_self]
/-- Restriction of $(w - 1)$ to the trace-zero hyperplane $\mathfrak{a}_M^G$. -/
@[expose] def weylPermSubOneRestr {r : ℕ} (w : Equiv.Perm (Fin r)) :
    leviZeroSumSubspace r →ₗ[ℚ] leviZeroSumSubspace r :=
  (weylPermSubOneLin w).restrict fun x _ ↦ weylPermSubOneLin_mem_leviZeroSum w x
/-- **Elliptic Weyl Determinant** $\det((w - 1)|_{\mathfrak{a}_M^G}) \in \mathbb{Q}$ for
$w \in S_r$ (Arthur–Clozel 1989, Ch. 2; Labesse 2011, §4; Arthur 2013, §3.1). -/
@[expose] def ellipticWeylDet {r : ℕ} (w : Equiv.Perm (Fin r)) : ℚ :=
  LinearMap.det (weylPermSubOneRestr w)
/-- Conjugacy invariance of `ellipticWeylDet` in $S_r$. -/
theorem ellipticWeylDet_conj {r : ℕ} (g w : Equiv.Perm (Fin r)) :
    ellipticWeylDet (g * w * g⁻¹) = ellipticWeylDet w := by
  let u : leviZeroSumSubspace r →ₗ[ℚ] leviZeroSumSubspace r :=
    (weylPermLin g).restrict fun _ hx ↦ weylPermLin_mem_leviZeroSum g hx
  let uinv : leviZeroSumSubspace r →ₗ[ℚ] leviZeroSumSubspace r :=
    (weylPermLin g⁻¹).restrict fun _ hx ↦ weylPermLin_mem_leviZeroSum g⁻¹ hx
  have huv : uinv.comp u = LinearMap.id := LinearMap.ext fun x ↦ Subtype.ext <| funext fun a ↦ by
    change (weylPermLin g⁻¹ (weylPermLin g x.1)) a = x.1 a
    rw [weylPermLin_apply_aux, weylPermLin_apply_aux]; simp [Equiv.Perm.inv_def]
  have hconj : weylPermSubOneRestr (g * w * g⁻¹) = uinv.comp ((weylPermSubOneRestr w).comp u) :=
    LinearMap.ext fun x ↦ Subtype.ext <| by
      change weylPermSubOneLin (g * w * g⁻¹) x.1 =
        weylPermLin g⁻¹ (weylPermSubOneLin w (weylPermLin g x.1))
      rw [weylPermSubOneLin_apply_aux, weylPermLin_apply_aux, weylPermSubOneLin_apply_aux,
        weylPermLin_apply_aux]
      funext a; simp [Function.comp_apply, Pi.sub_apply]
  unfold ellipticWeylDet
  rw [hconj, LinearMap.det_comp, LinearMap.det_comp, ← mul_assoc, mul_comm (LinearMap.det uinv),
    mul_assoc, ← LinearMap.det_comp, huv, LinearMap.det_id, mul_one]
private lemma apply_zpow_eq_of_perm_inv_aux {α β : Type*} {w : Equiv.Perm α} {x : α → β}
    (hx : ∀ a, x (w a) = x a) (k : ℤ) : ∀ a : α, x ((w ^ k) a) = x a := by
  have hxinv : ∀ b, x (w⁻¹ b) = x b := fun b ↦ by
    have := hx (w⁻¹ b); simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at this
    exact this.symm
  refine Int.induction_on k (by simp) (fun n ih a ↦ ?_) (fun n ih a ↦ ?_)
  · rw [zpow_add_one, Equiv.Perm.mul_apply, ih (w a), hx a]
  · rw [zpow_sub_one, Equiv.Perm.mul_apply, ih (w⁻¹ a), hxinv a]
/-- **Exact Cycle-Length Characterization of Regular Elliptic Weyl Elements** (Arthur–Clozel 1989,
Ch. 2; Arthur 2013, §3.1): for $r \in \mathbb{N}$ and $w \in S_r$,
$\det((w - 1)|_{\mathfrak{a}_M^G}) \neq 0$ iff $w$ acts transitively on $\mathrm{Fin}\,r$. -/
theorem ellipticWeylDet_ne_zero_iff_transitive {r : ℕ} (w : Equiv.Perm (Fin r)) :
    ellipticWeylDet w ≠ 0 ↔ ∀ a b : Fin r, w.SameCycle a b := by
  classical
  rw [show (ellipticWeylDet w ≠ 0) ↔ LinearMap.ker (weylPermSubOneRestr w) = ⊥ from by
    unfold ellipticWeylDet; rw [ne_eq, LinearMap.det_eq_zero_iff_ker_ne_bot, not_not]]
  refine ⟨fun hker a₀ b₀ ↦ ?_, fun htrans ↦ ?_⟩
  · by_contra hns
    let O : Finset (Fin r) := Finset.univ.filter fun a ↦ w.SameCycle a₀ a
    have ha₀ : a₀ ∈ O := Finset.mem_filter.mpr ⟨Finset.mem_univ a₀, Equiv.Perm.SameCycle.rfl⟩
    have hb₀ : b₀ ∉ O := fun hm ↦ hns (Finset.mem_filter.mp hm).2
    have hcard_lt : O.card < r := by
      simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.subset_univ O, fun heq ↦ hb₀ (heq ▸ Finset.mem_univ b₀)⟩)
    let x : Fin r → ℚ := fun a ↦
      if a ∈ O then ((r - O.card : ℕ) : ℚ) else -((O.card : ℕ) : ℚ)
    have hx_sum : x ∈ leviZeroSumSubspace r := by
      rw [mem_leviZeroSumSubspace_iff, ← Finset.sum_add_sum_compl O x,
        show ∑ a ∈ O, x a = ∑ _a ∈ O, ((r - O.card : ℕ) : ℚ) from
          Finset.sum_congr rfl fun a ha ↦ by simp only [x, ite_eq_left ha],
        show ∑ a ∈ Oᶜ, x a = ∑ _a ∈ Oᶜ, -((O.card : ℕ) : ℚ) from
          Finset.sum_congr rfl fun a ha ↦ by simp only [x, ite_eq_right (Finset.mem_compl.mp ha)],
        Finset.sum_const, Finset.sum_const, Finset.card_compl, Fintype.card_fin, nsmul_eq_mul,
        nsmul_eq_mul]; ring
    have hiff : ∀ a, w a ∈ O ↔ a ∈ O := fun a ↦ by
      simp only [O, Finset.mem_filter, Finset.mem_univ, true_and]
      have hs : w.SameCycle a (w a) := ⟨1, by simp⟩
      exact ⟨fun h ↦ h.trans hs.symm, fun h ↦ h.trans hs⟩
    have hx_ker :
        (⟨x, hx_sum⟩ : leviZeroSumSubspace r) ∈ LinearMap.ker (weylPermSubOneRestr w) := by
      rw [LinearMap.mem_ker]; apply Subtype.ext; change weylPermSubOneLin w x = 0
      rw [weylPermSubOneLin_apply_aux]; funext a
      simp only [Pi.sub_apply, Function.comp_apply, Pi.zero_apply, x]
      by_cases ha : a ∈ O
      · rw [ite_eq_left ((hiff a).mpr ha), ite_eq_left ha, sub_self]
      · rw [ite_eq_right (fun hm ↦ ha ((hiff a).mp hm)), ite_eq_right ha, sub_self]
    rw [hker, Submodule.mem_bot] at hx_ker
    have hx0 : x a₀ = 0 := congrFun (congrArg Subtype.val hx_ker) a₀
    simp only [x, ite_eq_left ha₀] at hx0
    linarith [Nat.cast_pos (α := ℚ).mpr (Nat.sub_pos_of_lt hcard_lt)]
  · rw [Submodule.eq_bot_iff]; rintro ⟨x, hx_sum⟩ hx_ker
    have hinv : ∀ a : Fin r, x (w a) = x a := fun a ↦ by
      have h0 : (weylPermSubOneLin w x) a = 0 := congrFun (congrArg Subtype.val hx_ker) a
      rwa [weylPermSubOneLin_apply_aux, Pi.sub_apply, Function.comp_apply, sub_eq_zero] at h0
    refine Subtype.ext (funext fun b₀ ↦ ?_)
    have hconst : ∀ b : Fin r, x b = x b₀ := fun b ↦ by
      obtain ⟨k, hk⟩ := htrans b₀ b; rw [← hk, apply_zpow_eq_of_perm_inv_aux hinv k b₀]
    have hsum : (r : ℚ) * x b₀ = 0 := by
      have hs : ∑ b : Fin r, x b = 0 := hx_sum
      rwa [Finset.sum_congr rfl fun b _ ↦ hconst b, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul] at hs
    exact (mul_eq_zero.mp hsum).resolve_left (Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt b₀.2).ne')
/-- For $r \ge 2$, a permutation $w \in S_r$ is regular elliptic iff it is a full $r$-cycle
(`w.IsCycle ∧ w.support = Finset.univ`). -/
theorem ellipticWeylDet_ne_zero_iff_full_cycle {r : ℕ} (hr : 2 ≤ r) (w : Equiv.Perm (Fin r)) :
    ellipticWeylDet w ≠ 0 ↔ w.IsCycle ∧ w.support = Finset.univ := by
  rw [ellipticWeylDet_ne_zero_iff_transitive]
  refine ⟨fun htrans ↦ ?_, fun ⟨hcyc, hsupp⟩ a b ↦
    hcyc.sameCycle (Equiv.Perm.mem_support.mp (hsupp ▸ Finset.mem_univ a))
      (Equiv.Perm.mem_support.mp (hsupp ▸ Finset.mem_univ b))⟩
  have hder : ∀ a : Fin r, w a ≠ a := fun a hfix ↦
    let b : Fin r := if a.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    (fun heq ↦ by
      have hval := congrArg Fin.val heq; simp only [b] at hval; split_ifs at hval <;>
        (dsimp only at hval; omega)) ((htrans a b).eq_of_left hfix)
  exact ⟨(Equiv.Perm.isCycle_iff_sameCycle (hder ⟨0, by omega⟩)).mpr fun {y} ↦
      iff_of_true (htrans ⟨0, by omega⟩ y) (hder y),
    Finset.eq_univ_iff_forall.mpr fun a ↦ Equiv.Perm.mem_support.mpr (hder a)⟩
private lemma finRotate_pow_zero_val_aux (n : ℕ) :
    ∀ k : ℕ, k ≤ n → ((finRotate (n + 1) ^ k) 0).1 = k
  | 0, _ => rfl
  | k + 1, hk => by
    rw [pow_succ', Equiv.Perm.mul_apply,
      show (finRotate (n + 1) ^ k) 0 = ⟨k, by omega⟩ from
        Fin.ext (finRotate_pow_zero_val_aux n k (by omega)), finRotate_of_lt (by omega : k < n)]
private lemma finRotate_transitive_aux (n : ℕ) (a b : Fin (n + 1)) :
    (finRotate (n + 1)).SameCycle a b := by
  have h0 : ∀ x : Fin (n + 1), (finRotate (n + 1)).SameCycle 0 x := fun x ↦
    ⟨(x.1 : ℤ), by
      rw [zpow_natCast]
      exact Fin.ext (finRotate_pow_zero_val_aux n x.1 (Nat.lt_succ_iff.mp x.2))⟩
  exact (h0 a).symm.trans (h0 b)
/-- **Unique Conjugacy to `finRotate (n + 1)`**: every transitive permutation $w \in S_{n + 1}$ is
uniquely conjugate to `finRotate (n + 1)` by a permutation $g \in S_{n + 1}$ fixing $0$. -/
theorem existsUnique_conj_finRotate_of_transitive {n : ℕ} {w : Equiv.Perm (Fin (n + 1))}
    (htrans : ∀ a b : Fin (n + 1), w.SameCycle a b) :
    ∃! g : Equiv.Perm (Fin (n + 1)), g 0 = 0 ∧ w = g * finRotate (n + 1) * g⁻¹ := by
  have horb_surj : Function.Surjective (fun k : Fin (n + 1) ↦ (w ^ k.1) 0) := fun y ↦ by
    obtain ⟨m, hm_lt, hm_eq⟩ := (htrans 0 y).exists_pow_eq'
    have hord_le : orderOf w ≤ n + 1 := by
      have hinj : Function.Injective (fun i : Fin (orderOf w) ↦ (w ^ i.1) 0) := fun i j hij ↦ by
        dsimp only at hij; by_contra hne
        wlog hlt : i.1 < j.1 generalizing i j
        · exact this j i hij.symm (Ne.symm hne)
            (lt_of_le_of_ne (Nat.le_of_not_lt hlt) fun h ↦ hne (Fin.ext h.symm))
        let d := j.1 - i.1
        have hfix0 : (w ^ d) 0 = 0 := (w ^ i.1).injective <| by
          rw [← Equiv.Perm.mul_apply, ← pow_add, show i.1 + d = j.1 by omega, hij.symm]
        have hfix_all : w ^ d = 1 := Equiv.ext fun x ↦ by
          obtain ⟨t, ht⟩ := htrans 0 x
          rw [← ht, Equiv.Perm.one_apply, ← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_add,
            add_comm (d : ℤ) t, zpow_add, Equiv.Perm.mul_apply, zpow_natCast, hfix0]
        exact absurd (orderOf_le_of_pow_eq_one (by omega) hfix_all)
          (not_le_of_gt (by have := j.2; omega))
      simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ hinj
    exact ⟨⟨m, lt_of_lt_of_le hm_lt hord_le⟩, hm_eq⟩
  have hbij : Function.Bijective (fun k : Fin (n + 1) ↦ (w ^ k.1) 0) :=
    ⟨Finite.injective_iff_surjective.mpr horb_surj, horb_surj⟩
  let g : Equiv.Perm (Fin (n + 1)) := Equiv.ofBijective _ hbij
  have hg_apply : ∀ k : Fin (n + 1), g k = (w ^ k.1) 0 := fun _ ↦ rfl
  have hg0 : g 0 = 0 := by simp [hg_apply]
  have hpow_succ : (w ^ (n + 1)) 0 = 0 := by
    obtain ⟨k, hk⟩ := horb_surj ((w ^ (n + 1)) 0); dsimp only at hk
    by_cases hk0 : k.1 = 0
    · rw [← hk, hk0, pow_zero, Equiv.Perm.one_apply]
    · exfalso
      have h2 : (w ^ (k.1 - 1)) 0 = (w ^ n) 0 := w.injective <| by
        rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_succ', ← pow_succ',
          show k.1 - 1 + 1 = k.1 by omega]; exact hk
      exact (fun h ↦ by
        have := congrArg Fin.val h; simp only [Fin.val_last] at this; have := k.2; omega :
        (⟨k.1 - 1, by omega⟩ : Fin (n + 1)) ≠ Fin.last n) (hbij.1 h2)
  have hw_eq : w = g * finRotate (n + 1) * g⁻¹ := Equiv.ext fun y ↦ by
    obtain ⟨k, rfl⟩ := g.surjective y
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply]; rw [hg_apply k]
    by_cases hk : k.1 < n
    · rw [show finRotate (n + 1) k = ⟨k.1 + 1, Nat.succ_lt_succ hk⟩ from finRotate_of_lt hk,
        hg_apply, pow_succ', Equiv.Perm.mul_apply]
    · rw [show k = Fin.last n from Fin.ext (by simp only [Fin.val_last]; have := k.2; omega),
        finRotate_last, hg0, show (Fin.last n).1 = n from rfl,
        ← Equiv.Perm.mul_apply, ← pow_succ', hpow_succ]
  refine ⟨g, ⟨hg0, hw_eq⟩, fun g' ⟨hg'0, hw'⟩ ↦ ?_⟩
  have hcomm : (g'⁻¹ * g) * finRotate (n + 1) = finRotate (n + 1) * (g'⁻¹ * g) := by
    have h1 := congrArg (fun p ↦ g'⁻¹ * p * g) (hw'.symm.trans hw_eq)
    simp only [mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left] at h1; exact h1.symm
  have hfix : ∀ k : ℕ, (g'⁻¹ * g) ((finRotate (n + 1) ^ k) 0) = (finRotate (n + 1) ^ k) 0 := by
    intro k; induction k with
    | zero =>
      simp only [pow_zero, Equiv.Perm.one_apply, Equiv.Perm.mul_apply, hg0, Equiv.Perm.inv_def]
      exact (Equiv.symm_apply_eq g').mpr hg'0.symm
    | succ k ih =>
      have hstep : (g'⁻¹ * g) (finRotate (n + 1) ((finRotate (n + 1) ^ k) 0)) =
          finRotate (n + 1) ((g'⁻¹ * g) ((finRotate (n + 1) ^ k) 0)) :=
        congrFun (congrArg DFunLike.coe hcomm) ((finRotate (n + 1) ^ k) 0)
      rw [pow_succ', Equiv.Perm.mul_apply (finRotate (n + 1)), hstep, ih]
  exact inv_mul_eq_one.mp <| Equiv.ext fun x ↦ by
    have hx : x = (finRotate (n + 1) ^ x.1) 0 :=
      (Fin.ext (finRotate_pow_zero_val_aux n x.1 (Nat.lt_succ_iff.mp x.2))).symm
    conv_lhs => rw [hx]
    rw [hfix x.1, ← hx, Equiv.Perm.one_apply]
/-- Coordinate equivalence $\mathfrak{a}_M^G \simeq_{\mathbb{Q}} \mathbb{Q}^n$ ($r = n + 1$). -/
@[expose] def leviZeroSumEquiv (n : ℕ) : leviZeroSumSubspace (n + 1) ≃ₗ[ℚ] (Fin n → ℚ) where
  toFun x k := x.1 k.castSucc
  invFun y := ⟨Fin.snoc (α := fun _ ↦ ℚ) y (-∑ k : Fin n, y k), by
    rw [mem_leviZeroSumSubspace_iff, Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, add_neg_cancel]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := Subtype.ext <| funext fun i ↦ by
    refine Fin.lastCases ?_ (fun _ ↦ by simp only [Fin.snoc_castSucc]) i
    have : (∑ k : Fin n, x.1 k.castSucc) + x.1 (Fin.last n) = 0 := by
      rw [← Fin.sum_univ_castSucc]; exact x.2
    simp only [Fin.snoc_last]; linarith
  right_inv _ := funext fun _ ↦ by simp only [Fin.snoc_castSucc]
private lemma sum_fin_succ_eq_zero_add_last {R : Type*} [AddCommMonoid R] {m : ℕ}
    (f : Fin (m + 2) → R) (hmid : ∀ i : Fin (m + 2), i ≠ 0 → i ≠ Fin.last (m + 1) → f i = 0) :
    (∑ i : Fin (m + 2), f i) = f 0 + f (Fin.last (m + 1)) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, Finset.sum_eq_zero fun i _ ↦
      hmid i.castSucc.succ (Fin.succ_ne_zero _) fun heq ↦ by
        have := congrArg Fin.val heq
        simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_last] at this; have := i.2; omega,
    zero_add, show (Fin.last m).succ = Fin.last (m + 1) from Fin.ext (by simp)]
private def cyclicHyperplaneMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j ↦
    if i.1 + 1 = n then (if i = j then -2 else -1)
    else if i = j then -1 else if j.1 = i.1 + 1 then 1 else 0
private lemma det_cyclicHyperplaneMatrix_aux :
    ∀ n : ℕ, (cyclicHyperplaneMatrix n).det = (-1 : ℚ) ^ n * ((n : ℚ) + 1)
  | 0 => by simp [cyclicHyperplaneMatrix]
  | 1 => by rw [Matrix.det_fin_one]; simp [cyclicHyperplaneMatrix]; norm_num
  | m + 2 => by
    have ih := det_cyclicHyperplaneMatrix_aux (m + 1)
    rw [Matrix.det_succ_column_zero, sum_fin_succ_eq_zero_add_last _ fun i hi0 hil ↦ by
      have h1 : i.1 ≠ m + 1 := fun h ↦ hil (Fin.ext (by simp only [Fin.val_last]; omega))
      rw [show cyclicHyperplaneMatrix (m + 2) i 0 = 0 by
        simp [cyclicHyperplaneMatrix, h1, hi0], mul_zero, zero_mul]]
    have hsub0 : (cyclicHyperplaneMatrix (m + 2)).submatrix
        (0 : Fin (m + 2)).succAbove Fin.succ = cyclicHyperplaneMatrix (m + 1) := by
      ext a b; simp only [Matrix.submatrix_apply, Fin.succAbove_zero, cyclicHyperplaneMatrix,
        Matrix.of_apply, Fin.val_succ, add_left_inj, Fin.succ_inj]
    have hsubl_det : ((cyclicHyperplaneMatrix (m + 2)).submatrix
        (Fin.last (m + 1)).succAbove Fin.succ).det = 1 := by
      rw [Matrix.det_of_isLowerTriangular]
      · refine Finset.prod_eq_one fun a _ ↦ ?_
        have h1 : a.1 ≠ m + 1 := by have := a.2; omega
        have h2 : a.castSucc ≠ a.succ := fun h ↦ by
          have := congrArg Fin.val h; simp only [Fin.val_castSucc, Fin.val_succ] at this; omega
        simp [Matrix.submatrix_apply, Fin.succAbove_last, cyclicHyperplaneMatrix, h1, h2]
      · intro a b hab
        have hlt : a.1 < b.1 := hab
        have h1 : a.1 ≠ m + 1 := by have := a.2; omega
        have h2 : a.castSucc ≠ b.succ := fun h ↦ by
          have := congrArg Fin.val h; simp only [Fin.val_castSucc, Fin.val_succ] at this; omega
        simp [Matrix.submatrix_apply, Fin.succAbove_last, cyclicHyperplaneMatrix, h1, h2]; omega
    rw [show cyclicHyperplaneMatrix (m + 2) 0 0 = -1 by simp [cyclicHyperplaneMatrix],
      show cyclicHyperplaneMatrix (m + 2) (Fin.last (m + 1)) 0 = -1 by
        simp [cyclicHyperplaneMatrix, show Fin.last (m + 1) ≠ (0 : Fin (m + 2)) from fun h ↦ by
          have := congrArg Fin.val h; simp at this],
      hsub0, ih, hsubl_det, Fin.val_zero, Fin.val_last]; push_cast; ring
private lemma leviZeroSumEquiv_conj_finRotate_aux (n : ℕ) :
    (leviZeroSumEquiv n).conj (weylPermSubOneRestr (finRotate (n + 1))) =
      Matrix.toLin' (cyclicHyperplaneMatrix n) := LinearMap.ext fun y ↦ funext fun i ↦ by
  simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  change (weylPermSubOneLin (finRotate (n + 1)) ((leviZeroSumEquiv n).symm y).1) i.castSucc = _
  have hrot : finRotate (n + 1) i.castSucc = i.succ := finRotate_of_lt i.2
  rw [weylPermSubOneLin_apply_aux, Pi.sub_apply, Function.comp_apply, hrot]
  change (Fin.snoc (α := fun _ ↦ ℚ) y (-∑ k : Fin n, y k)) i.succ -
    (Fin.snoc (α := fun _ ↦ ℚ) y (-∑ k : Fin n, y k)) i.castSucc = _
  rw [Fin.snoc_castSucc]
  by_cases hlast : i.1 + 1 = n
  · rw [show i.succ = Fin.last n from Fin.ext (by simp [hlast]), Fin.snoc_last,
      show (∑ j : Fin n, cyclicHyperplaneMatrix n i j * y j) =
        ∑ j : Fin n, ((-1 : ℚ) * y j + if i = j then (-1 : ℚ) * y j else 0) from
        Finset.sum_congr rfl fun j _ ↦ by
          by_cases hij : i = j
          · subst hij; simp [cyclicHyperplaneMatrix, hlast]; ring
          · simp [cyclicHyperplaneMatrix, hlast, hij],
      Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ i),
      ← Finset.mul_sum]; ring
  · let i' : Fin n := ⟨i.1 + 1, by have := i.2; omega⟩
    have hne_ii' : i ≠ i' := fun h ↦ by have := congrArg Fin.val h; simp only [i'] at this; omega
    rw [show i.succ = i'.castSucc from Fin.ext rfl, Fin.snoc_castSucc,
      show (∑ j : Fin n, cyclicHyperplaneMatrix n i j * y j) =
        ∑ j : Fin n, ((if i = j then -y j else 0) + if i' = j then y j else 0) from
        Finset.sum_congr rfl fun j _ ↦ by
          by_cases hij : i = j
          · subst hij; simp [cyclicHyperplaneMatrix, hlast, hne_ii'.symm]
          · by_cases hi'j : i' = j
            · subst hi'j; simp [cyclicHyperplaneMatrix, hlast, hij, i']
            · have hji' : j.val ≠ i.val + 1 := fun h ↦ hi'j (Fin.ext h.symm)
              simp [cyclicHyperplaneMatrix, hlast, hij, hi'j, hji'],
      Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq,
      ite_eq_left (Finset.mem_univ i), ite_eq_left (Finset.mem_univ i')]; ring
/-- **Exact Elliptic Weyl Determinant for `finRotate r`**: for $r \ge 1$,
$\mathrm{ellipticWeylDet}(\mathrm{finRotate}\,r) = (-1)^{r - 1} r$. -/
theorem ellipticWeylDet_finRotate {r : ℕ} (hr : 1 ≤ r) :
    ellipticWeylDet (finRotate r) = (-1 : ℚ) ^ (r - 1) * (r : ℚ) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  rw [show ellipticWeylDet (finRotate (n + 1)) =
      LinearMap.det ((leviZeroSumEquiv n).conj (weylPermSubOneRestr (finRotate (n + 1)))) from
    (LinearMap.det_conj (weylPermSubOneRestr (finRotate (n + 1))) (leviZeroSumEquiv n)).symm,
    leviZeroSumEquiv_conj_finRotate_aux n, LinearMap.det_toLin', det_cyclicHyperplaneMatrix_aux n,
    Nat.succ_sub_one]; push_cast; rfl
/-- **Exact Elliptic Weyl Determinant for Every Regular Elliptic $r$-Cycle** (Arthur–Clozel 1989,
Ch. 2; Labesse 2011, §4; Arthur 2013, §3.1): for $r \ge 1$ and any $w \in S_r$ with
$\mathrm{ellipticWeylDet}\,w \neq 0$,
$\mathrm{ellipticWeylDet}\,w = (-1)^{r - 1} r$ and $|\mathrm{ellipticWeylDet}\,w| = r$. -/
theorem ellipticWeylDet_of_ne_zero {r : ℕ} (hr : 1 ≤ r) {w : Equiv.Perm (Fin r)}
    (hw : ellipticWeylDet w ≠ 0) :
    ellipticWeylDet w = (-1 : ℚ) ^ (r - 1) * (r : ℚ) ∧ |ellipticWeylDet w| = (r : ℚ) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  obtain ⟨g, ⟨_, rfl⟩, _⟩ := existsUnique_conj_finRotate_of_transitive
    ((ellipticWeylDet_ne_zero_iff_transitive w).mp hw)
  have hval : ellipticWeylDet (g * finRotate (n + 1) * g⁻¹) =
      (-1 : ℚ) ^ (n.succ - 1) * ((n.succ : ℕ) : ℚ) := by
    rw [ellipticWeylDet_conj, ellipticWeylDet_finRotate (Nat.succ_pos n)]
  exact ⟨hval, by rw [hval, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (Nat.cast_nonneg _)]⟩
private lemma charpoly_finRotate_aux :
    ∀ r : ℕ, 1 ≤ r → ((finRotate r).permMatrix ℚ).charpoly = Polynomial.X ^ r - 1
  | 0, hr => absurd hr (by omega)
  | 1, _ => by
    rw [finRotate_one, Matrix.permMatrix_refl, Matrix.charpoly_one, Fintype.card_fin, pow_one,
      pow_one]
  | m + 2, _ => by
    let P := (finRotate (m + 2)).permMatrix ℚ
    change P.charmatrix.det = Polynomial.X ^ (m + 2) - 1
    have hcm : ∀ i j : Fin (m + 2), P.charmatrix i j =
        (if i = j then Polynomial.X else 0) - if finRotate (m + 2) i = j then 1 else 0 :=
      fun i j ↦ by
        simp only [P, Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply,
          Matrix.diagonal_apply, Equiv.Perm.permMatrix]
        by_cases h : finRotate (m + 2) i = j <;> simp [h]
    have hrot_cast : ∀ a : Fin (m + 1), finRotate (m + 2) a.castSucc = a.succ :=
      fun a ↦ finRotate_of_lt a.2
    rw [Matrix.det_succ_column_zero, sum_fin_succ_eq_zero_add_last _ fun i hi0 hil ↦ by
      rw [hcm i 0, ite_eq_right hi0, ite_eq_right fun h ↦ hil <|
        (finRotate (m + 2)).injective (h.trans finRotate_last.symm), sub_self, mul_zero, zero_mul]]
    have hdet1 : (P.charmatrix.submatrix
        (0 : Fin (m + 2)).succAbove Fin.succ).det = Polynomial.X ^ (m + 1) := by
      rw [Matrix.det_of_isUpperTriangular]
      · have hdiag : ∀ a : Fin (m + 1), P.charmatrix a.succ a.succ = Polynomial.X := fun a ↦ by
          have hrot : finRotate (m + 2) a.succ ≠ a.succ := Equiv.Perm.mem_support.mp <|
            ((ellipticWeylDet_ne_zero_iff_full_cycle (by omega) (finRotate (m + 2))).mp
              ((ellipticWeylDet_ne_zero_iff_transitive _).mpr
                (finRotate_transitive_aux (m + 1)))).2 ▸ Finset.mem_univ a.succ
          rw [hcm, ite_eq_left rfl, ite_eq_right hrot, sub_zero]
        simp only [Matrix.submatrix_apply, Fin.succAbove_zero, hdiag, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin]
      · intro a b hab
        have hlt : b.1 < a.1 := hab
        have hne : a.succ ≠ b.succ := fun h ↦ by have := Fin.succ_injective _ h; omega
        have hrot : finRotate (m + 2) a.succ ≠ b.succ := by
          by_cases hal : a = Fin.last m
          · rw [hal, show (Fin.last m).succ = Fin.last (m + 1) from Fin.ext (by simp),
              finRotate_last]; exact (Fin.succ_ne_zero b).symm
          · have hltm : a.1 + 1 < m + 1 := by
              have := a.2; have : a.1 ≠ m := fun h ↦ hal (Fin.ext h); omega
            rw [show finRotate (m + 2) a.succ = ⟨a.1 + 2, by omega⟩ from finRotate_of_lt hltm]
            intro heq; have := congrArg Fin.val heq; simp only [Fin.val_succ] at this; omega
        simp only [Matrix.submatrix_apply, Fin.succAbove_zero, hcm, ite_eq_right hne,
          ite_eq_right hrot, sub_self]
    have hdet2 : (P.charmatrix.submatrix
        (Fin.last (m + 1)).succAbove Fin.succ).det = (-1 : Polynomial ℚ) ^ (m + 1) := by
      rw [Matrix.det_of_isLowerTriangular]
      · have hdiag : ∀ a : Fin (m + 1), P.charmatrix a.castSucc a.succ = -1 := fun a ↦ by
          have hne : a.castSucc ≠ a.succ := fun h ↦ by
            have := congrArg Fin.val h; simp only [Fin.val_castSucc, Fin.val_succ] at this; omega
          rw [hcm, ite_eq_right hne, ite_eq_left (hrot_cast a), zero_sub]
        simp only [Matrix.submatrix_apply, Fin.succAbove_last, hdiag, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin]
      · intro a b hab
        have hlt : a.1 < b.1 := hab
        have hne : a.castSucc ≠ b.succ := fun h ↦ by
          have := congrArg Fin.val h; simp only [Fin.val_castSucc, Fin.val_succ] at this; omega
        have hrot : finRotate (m + 2) a.castSucc ≠ b.succ := by
          rw [hrot_cast a]; intro h; have := Fin.succ_injective _ h; omega
        simp only [Matrix.submatrix_apply, Fin.succAbove_last, hcm, ite_eq_right hne,
          ite_eq_right hrot, sub_self]
    rw [show P.charmatrix 0 0 = Polynomial.X by
        rw [hcm 0 0, ite_eq_left rfl, ite_eq_right (by
          rw [finRotate_apply_zero]; intro h; have := congrArg Fin.val h; simp at this), sub_zero],
      show P.charmatrix (Fin.last (m + 1)) 0 = -1 by
        rw [hcm, ite_eq_right (fun h ↦ by have := congrArg Fin.val h; simp at this),
          ite_eq_left finRotate_last, zero_sub],
      hdet1, hdet2, Fin.val_zero, Fin.val_last, pow_zero, one_mul, ← pow_succ',
      show (-1 : Polynomial ℚ) ^ (m + 1) * (-1) * (-1) ^ (m + 1) = -1 from by
        rw [mul_comm ((-1 : Polynomial ℚ) ^ (m + 1)) (-1), mul_assoc, ← pow_add,
          show (m + 1) + (m + 1) = 2 * (m + 1) by omega, Even.neg_one_pow ⟨m + 1, by omega⟩,
          mul_one]]; ring
/-- **Characteristic Polynomial of an $r$-Cycle on $\mathbb{Q}^r$**: for $r \ge 1$ and every
regular elliptic $w \in S_r$,
$\mathrm{charpoly}(w|_{\mathbb{Q}^r}) = X^r - 1 = (X - 1)\sum_{k = 0}^{r - 1} X^k$. -/
theorem charpoly_permMatrix_of_ellipticWeylDet_ne_zero {r : ℕ} (hr : 1 ≤ r)
    {w : Equiv.Perm (Fin r)} (hw : ellipticWeylDet w ≠ 0) :
    (w.permMatrix ℚ).charpoly = Polynomial.X ^ r - 1 ∧
      (w.permMatrix ℚ).charpoly =
        (Polynomial.X - 1) * ∑ k ∈ Finset.range r, Polynomial.X ^ k := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  obtain ⟨g, ⟨_, rfl⟩, _⟩ := existsUnique_conj_finRotate_of_transitive
    ((ellipticWeylDet_ne_zero_iff_transitive w).mp hw)
  have hcp : ((g * finRotate (n + 1) * g⁻¹).permMatrix ℚ).charpoly =
      Polynomial.X ^ (n + 1) - 1 := by
    rw [Matrix.permMatrix_mul, Matrix.permMatrix_mul, ← Matrix.mul_assoc, Matrix.charpoly_mul_comm,
      ← Matrix.mul_assoc, ← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one,
      Matrix.one_mul, charpoly_finRotate_aux (n + 1) (Nat.succ_pos n)]
  exact ⟨hcp, hcp.trans (by rw [← geom_sum_mul Polynomial.X (n + 1), mul_comm])⟩
/-- Finite set of regular elliptic Weyl elements
$W_{\mathrm{reg}}(M) = \{w \in S_r \mid \mathrm{ellipticWeylDet}\,w \neq 0\}$. -/
@[expose] def regularEllipticWeylFinset (r : ℕ) : Finset (Equiv.Perm (Fin r)) :=
  Finset.univ.filter fun w ↦ ellipticWeylDet w ≠ 0
/-- Exact count of regular elliptic Weyl elements: $|W_{\mathrm{reg}}(M)| = (r - 1)!$ ($r \ge 1$).
-/
theorem card_regularEllipticWeylFinset {r : ℕ} (hr : 1 ≤ r) :
    (regularEllipticWeylFinset r).card = (r - 1).factorial := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0); rw [Nat.succ_sub_one]
  let φ : Equiv.Perm (Fin n) → Equiv.Perm (Fin (n + 1)) := fun σ ↦
    let g := Equiv.Perm.decomposeFin.symm (0, σ); g * finRotate (n + 1) * g⁻¹
  have hmem : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
      φ σ ∈ regularEllipticWeylFinset (n + 1) := fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    by dsimp only [φ]; rw [ellipticWeylDet_conj, ellipticWeylDet_ne_zero_iff_transitive]
       exact finRotate_transitive_aux n⟩
  have hinj : ∀ σ₁ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
      ∀ σ₂ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))), φ σ₁ = φ σ₂ → σ₁ = σ₂ :=
    fun σ₁ _ σ₂ _ hφ ↦ by
      obtain ⟨_, _, huniq⟩ := existsUnique_conj_finRotate_of_transitive
        ((ellipticWeylDet_ne_zero_iff_transitive (φ σ₁)).mp
          (Finset.mem_filter.mp (hmem σ₁ (Finset.mem_univ _))).2)
      exact congrArg Prod.snd <| Equiv.Perm.decomposeFin.symm.injective <|
        (huniq _ ⟨Equiv.Perm.decomposeFin_symm_apply_zero 0 σ₁, rfl⟩).trans
          (huniq _ ⟨Equiv.Perm.decomposeFin_symm_apply_zero 0 σ₂, hφ⟩).symm
  have hsurj : ∀ w ∈ regularEllipticWeylFinset (n + 1),
      ∃ σ, ∃ (_ : σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n)))), φ σ = w := fun w hw ↦ by
    obtain ⟨g, ⟨hg0, hwg⟩, _⟩ := existsUnique_conj_finRotate_of_transitive
      ((ellipticWeylDet_ne_zero_iff_transitive w).mp (Finset.mem_filter.mp hw).2)
    have hp1 : (Equiv.Perm.decomposeFin g).1 = 0 := by
      have := Equiv.Perm.decomposeFin_symm_apply_zero (Equiv.Perm.decomposeFin g).1
        (Equiv.Perm.decomposeFin g).2
      rwa [Equiv.symm_apply_apply, hg0, eq_comm] at this
    exact ⟨(Equiv.Perm.decomposeFin g).2, Finset.mem_univ _, by
      dsimp only [φ]; rw [← hp1, Equiv.symm_apply_apply, ← hwg]⟩
  rw [← Finset.card_bij (fun σ _ ↦ φ σ) hmem hinj hsurj, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin]
/-- Arthur's discrete coefficient $a_{\mathrm{disc}}(r) = (r! \cdot r)^{-1} \in \mathbb{Q}$. -/
@[expose] def arthurDiscCoeff (r : ℕ) : ℚ := ((r.factorial : ℚ) * (r : ℚ))⁻¹
/-- Per-element Arthur discrete weight $|W(M)|^{-1} |\det((w - 1)|_{\mathfrak{a}_M^G})|^{-1}$. -/
@[expose] def arthurWeylDiscWeight {r : ℕ} (w : Equiv.Perm (Fin r)) : ℚ :=
  if ellipticWeylDet w = 0 then 0 else ((r.factorial : ℚ) * |ellipticWeylDet w|)⁻¹
/-- At $r = 1$ ($M = G$), `arthurDiscCoeff 1 = 1`. -/
theorem arthurDiscCoeff_one : arthurDiscCoeff 1 = 1 := by unfold arthurDiscCoeff; norm_num
/-- Positivity and upper bound $0 < \mathrm{arthurDiscCoeff}\,r \le 1$ ($r \ge 1$). -/
theorem arthurDiscCoeff_pos_and_le_one {r : ℕ} (hr : 1 ≤ r) :
    0 < arthurDiscCoeff r ∧ arthurDiscCoeff r ≤ 1 := by
  unfold arthurDiscCoeff
  have h1 : (1 : ℚ) ≤ (r.factorial : ℚ) * (r : ℚ) := by
    nlinarith [Nat.one_le_cast (α := ℚ).mpr (Nat.factorial_pos r), Nat.one_le_cast (α := ℚ).mpr hr]
  exact ⟨inv_pos.mpr (by linarith), inv_le_one_of_one_le₀ h1⟩
/-- On regular elliptic $w \in S_r$ ($r \ge 1$), `arthurWeylDiscWeight w = arthurDiscCoeff r`. -/
theorem arthurWeylDiscWeight_eq_arthurDiscCoeff {r : ℕ} (hr : 1 ≤ r) {w : Equiv.Perm (Fin r)}
    (hw : ellipticWeylDet w ≠ 0) : arthurWeylDiscWeight w = arthurDiscCoeff r := by
  unfold arthurWeylDiscWeight arthurDiscCoeff
  rw [ite_eq_right hw, (ellipticWeylDet_of_ne_zero hr hw).2]
/-- Total regular-elliptic Arthur weight: $\sum_{w \in S_r} a_{\mathrm{disc}}(w) = 1 / r^2$. -/
theorem sum_arthurWeylDiscWeight {r : ℕ} (hr : 1 ≤ r) :
    (∑ w : Equiv.Perm (Fin r), arthurWeylDiscWeight w) = ((r : ℚ) ^ 2)⁻¹ := by
  have hsub : ∑ w : Equiv.Perm (Fin r), arthurWeylDiscWeight w =
      ∑ w ∈ regularEllipticWeylFinset r, arthurWeylDiscWeight w := by
    symm; refine Finset.sum_subset (Finset.subset_univ _) fun w _ hw ↦ ?_
    have h0 : ellipticWeylDet w = 0 := by
      by_contra hne; exact hw (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hne⟩)
    unfold arthurWeylDiscWeight; rw [ite_eq_left h0]
  have hconst : ∑ w ∈ regularEllipticWeylFinset r, arthurWeylDiscWeight w =
      ∑ _w ∈ regularEllipticWeylFinset r, arthurDiscCoeff r :=
    Finset.sum_congr rfl fun w hw ↦
      arthurWeylDiscWeight_eq_arthurDiscCoeff hr (Finset.mem_filter.mp hw).2
  rw [hsub, hconst, Finset.sum_const, card_regularEllipticWeylFinset hr, nsmul_eq_mul]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  rw [Nat.succ_sub_one]; unfold arthurDiscCoeff; rw [Nat.factorial_succ]
  have hfac : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hsucc : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  push_cast at hsucc ⊢; field_simp [hfac, hsucc]
/-- Single-Levi Arthur discrete trace term $\sum_{w \in S_r} a_{\mathrm{disc}}(w) T_r(w)$. -/
@[expose] def arthurDiscLeviTerm {r : ℕ} (wTrace : Equiv.Perm (Fin r) → ℂ) : ℂ :=
  ∑ w : Equiv.Perm (Fin r), (arthurWeylDiscWeight w : ℂ) * wTrace w
/-- Full Arthur discrete-part twisted trace sum
$\sum_{r \in R} \sum_{w \in S_r} a_{\mathrm{disc}}(w) T_r(w)$. -/
@[expose] def arthurDiscTwistedTraceSum (R : Finset ℕ)
    (leviTrace : (r : ℕ) → Equiv.Perm (Fin r) → ℂ) : ℂ :=
  ∑ r ∈ R, arthurDiscLeviTerm (leviTrace r)
/-- At $r = 1$ ($M = G$), `arthurDiscLeviTerm wTrace = wTrace 1`. -/
theorem arthurDiscLeviTerm_one (wTrace : Equiv.Perm (Fin 1) → ℂ) :
    arthurDiscLeviTerm wTrace = wTrace 1 := by
  unfold arthurDiscLeviTerm
  have hdet1 : ellipticWeylDet (1 : Equiv.Perm (Fin 1)) ≠ 0 := by
    rw [show (1 : Equiv.Perm (Fin 1)) = finRotate 1 from Subsingleton.elim _ _,
      ellipticWeylDet_finRotate le_rfl]; norm_num
  rw [show (Finset.univ : Finset (Equiv.Perm (Fin 1))) = {1} from by
      ext w; simp [Subsingleton.elim w 1], Finset.sum_singleton,
    arthurWeylDiscWeight_eq_arthurDiscCoeff le_rfl hdet1, arthurDiscCoeff_one, Rat.cast_one,
    one_mul]
/-- Only regular elliptic $r$-cycles contribute to `arthurDiscLeviTerm`. -/
theorem arthurDiscLeviTerm_eq_sum_regularElliptic {r : ℕ} (hr : 1 ≤ r)
    (wTrace : Equiv.Perm (Fin r) → ℂ) :
    arthurDiscLeviTerm wTrace =
      (arthurDiscCoeff r : ℂ) * ∑ w ∈ regularEllipticWeylFinset r, wTrace w := by
  unfold arthurDiscLeviTerm
  rw [show ∑ w : Equiv.Perm (Fin r), (arthurWeylDiscWeight w : ℂ) * wTrace w =
      ∑ w ∈ regularEllipticWeylFinset r, (arthurWeylDiscWeight w : ℂ) * wTrace w from by
    symm; refine Finset.sum_subset (Finset.subset_univ _) fun w _ hw ↦ ?_
    have h0 : ellipticWeylDet w = 0 := by
      by_contra hne; exact hw (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hne⟩)
    unfold arthurWeylDiscWeight; rw [ite_eq_left h0, Rat.cast_zero, zero_mul], Finset.mul_sum]
  exact Finset.sum_congr rfl fun w hw ↦ by
    rw [arthurWeylDiscWeight_eq_arthurDiscCoeff hr (Finset.mem_filter.mp hw).2]
/-- Constant regular-elliptic trace evaluation: `arthurDiscLeviTerm wTrace = ((r : ℂ) ^ 2)⁻¹ * c`.
-/
theorem arthurDiscLeviTerm_const {r : ℕ} (hr : 1 ≤ r) (wTrace : Equiv.Perm (Fin r) → ℂ)
    {c : ℂ} (hc : ∀ w ∈ regularEllipticWeylFinset r, wTrace w = c) :
    arthurDiscLeviTerm wTrace = (((r : ℂ) ^ 2)⁻¹) * c := by
  unfold arthurDiscLeviTerm
  have h : ∑ w : Equiv.Perm (Fin r), (arthurWeylDiscWeight w : ℂ) * wTrace w =
      (∑ w : Equiv.Perm (Fin r), (arthurWeylDiscWeight w : ℂ)) * c := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases h0 : ellipticWeylDet w = 0
    · unfold arthurWeylDiscWeight; rw [ite_eq_left h0, Rat.cast_zero, zero_mul, zero_mul]
    · rw [hc w (Finset.mem_filter.mpr ⟨Finset.mem_univ w, h0⟩)]
  rw [h, ← Rat.cast_sum, sum_arthurWeylDiscWeight hr]; push_cast; rfl
/-- **Collapse of Arthur's Discrete Twisted Trace to the Ambient $r = 1$ ($M = G$) Term**:
if $1 \in R$ and every proper equal-block Levi ($r \ge 2$) has vanishing twisted traces on
regular elliptic Weyl elements, then `arthurDiscTwistedTraceSum R leviTrace = leviTrace 1 1`. -/
theorem arthurDiscTwistedTraceSum_collapse_to_ambient {R : Finset ℕ} (h1 : 1 ∈ R)
    (hpos : ∀ r ∈ R, 1 ≤ r) (leviTrace : (r : ℕ) → Equiv.Perm (Fin r) → ℂ)
    (hproper : ∀ r ∈ R, 2 ≤ r → ∀ w ∈ regularEllipticWeylFinset r, leviTrace r w = 0) :
    arthurDiscTwistedTraceSum R leviTrace = leviTrace 1 1 := by
  unfold arthurDiscTwistedTraceSum
  rw [Finset.sum_eq_single 1]
  · exact arthurDiscLeviTerm_one (leviTrace 1)
  · intro r hr hne
    rw [arthurDiscLeviTerm_eq_sum_regularElliptic (hpos r hr),
      Finset.sum_eq_zero fun w hw ↦ hproper r hr (by have := hpos r hr; omega) w hw, mul_zero]
  · intro h; exact absurd h1 h
/-- **Combined Archimedean Lefschetz Collapse to Regular Cuspidal Spectrum**:
combining Section 2 and Section 4, under proper-Levi vanishing and archimedean annihilation of
colliding Speh parameters, `arthurDiscTwistedTraceSum` collapses identically to the $d = 1$
cuspidal trace sum. -/
theorem arthurDiscTwistedTraceSum_collapse_to_cuspidal {ι : Type*} {n : ℕ}
    {R : Finset ℕ} (h1 : 1 ∈ R) (hpos : ∀ r ∈ R, 1 ≤ r)
    (leviTrace : (r : ℕ) → Equiv.Perm (Fin r) → ℂ)
    (hproper : ∀ r ∈ R, 2 ≤ r → ∀ w ∈ regularEllipticWeylFinset r, leviTrace r w = 0)
    (s : Finset ι) (blocks : ι → SpehBlock) (infChar : ι → Fin n → ℚ)
    (mult archTrace : ι → ℂ)
    (hspec : leviTrace 1 1 = twistedEisDiscreteSpecSum s mult archTrace)
    (hann : ∀ i ∈ s, ¬ Function.Injective (infChar i) → archTrace i = 0)
    (hres : ∀ i ∈ s, (blocks i).IsResidual → ¬ Function.Injective (infChar i)) :
    arthurDiscTwistedTraceSum R leviTrace =
      twistedEisDiscreteSpecSum (s.filter fun i ↦ (blocks i).IsCuspidal) mult archTrace := by
  rw [arthurDiscTwistedTraceSum_collapse_to_ambient h1 hpos leviTrace hproper, hspec]
  exact (twistedEisDiscreteSpecSum_tempered_selection s blocks infChar mult archTrace hann hres).1

end ArthurDiscreteCoefficients

/-! ### 5. Concrete Low-Rank Realizations ($n = 1, 2, 3, 4$) and Sharpness Counterexamples -/

section ConcreteRealizationsAndSharpness

/-- Explicit Speh segment values and Casimir $L^2$-defects for $d = 1, 2, 3, 4$. -/
theorem concrete_spehSegmentShift_low_rank :
    (spehSegmentShift 1 0 = 0) ∧
      (spehSegmentShift 2 0 = (1 : ℚ) / 2 ∧ spehSegmentShift 2 1 = -(1 : ℚ) / 2 ∧
        (∑ j : Fin 2, (spehSegmentShift 2 j) ^ 2) = (1 : ℚ) / 2) ∧
      (spehSegmentShift 3 0 = 1 ∧ spehSegmentShift 3 1 = 0 ∧ spehSegmentShift 3 2 = -1 ∧
        (∑ j : Fin 3, (spehSegmentShift 3 j) ^ 2) = 2) ∧
      (spehSegmentShift 4 0 = (3 : ℚ) / 2 ∧ spehSegmentShift 4 1 = (1 : ℚ) / 2 ∧
        spehSegmentShift 4 2 = -(1 : ℚ) / 2 ∧ spehSegmentShift 4 3 = -(3 : ℚ) / 2 ∧
        (∑ j : Fin 4, (spehSegmentShift 4 j) ^ 2) = 5) := by
  simp only [sum_spehSegmentShift_sq]; unfold spehSegmentShift; norm_num
/-- Explicit $\mathrm{GL}_4$ Speh collision & parity obstruction ($\mathrm{Speh}(\pi, 2)$,
$m = d = 2$): collides at $(0, 1) \neq (1, 0)$ with value $0$ and matches no regular $C$-algebraic
weight of $\mathrm{GL}_4$. -/
theorem concrete_gl4_speh_two_two_collision {E : Type*} [Field E]
    {a : (E →+* ℂ) → Fin (2 * 2) → ℤ} (ha : IsRegularCAlgebraicWeight a)
    (τ : E →+* ℂ) (e : Fin (2 * 2) ≃ Fin 2 × Fin 2) :
    let μ := hcInfChar (0 : TauCeti.DominantWeight 2)
    spehInfChar μ 2 (0, 1) = 0 ∧ spehInfChar μ 2 (1, 0) = 0 ∧
      ¬ Function.Injective (spehInfChar μ 2) ∧
      (∀ p : Fin 2 × Fin 2, spehInfChar μ 2 p ∈ Set.range ((↑) : ℤ → ℚ)) ∧
      spehInfChar μ 2 ∘ e ≠ hcInfChar (dominantWeightOfCAlgebraic a ha τ) :=
  ⟨by unfold spehInfChar spehSegmentShift; rw [hcInfChar_zero]; norm_num,
    by unfold spehInfChar spehSegmentShift; rw [hcInfChar_zero]; norm_num,
    spehInfChar_hcInfChar_zero_not_injective le_rfl le_rfl,
    fun p ↦ (spehInfChar_hcInfChar_mem_range_intCast_iff 0 p.1 p.2).mpr ⟨2, rfl⟩,
    spehInfChar_hcInfChar_even_even_parity_obstruction (by norm_num) (by norm_num)
      ⟨1, rfl⟩ ⟨1, rfl⟩ 0 ha τ e⟩
/-- Sharpness 1 (unit-gap hypothesis): $\mathrm{Speh}(1, 3)$ on $\mathrm{GL}_3$ has $d = 3 \ge 2$
yet is injective and equals `hcInfChar (0 : TauCeti.DominantWeight 3)`. -/
theorem sharpness_gl3_triv_speh_injective :
    let B := SpehBlock.charBlock 3 (by norm_num) 1
    B.IsResidual ∧ Function.Injective (spehInfChar (fun _ : Fin 1 ↦ (0 : ℚ)) 3) ∧
      ∀ j : Fin 3, spehInfChar (fun _ : Fin 1 ↦ (0 : ℚ)) 3 (0, j) =
        hcInfChar (0 : TauCeti.DominantWeight 3) j :=
  ⟨by norm_num [SpehBlock.charBlock], fun ⟨i₁, _⟩ ⟨i₂, _⟩ h ↦ by
      unfold spehInfChar at h; simp only [zero_add] at h
      exact Prod.ext (Subsingleton.elim i₁ i₂) (spehSegmentShift_injective 3 h),
    fun _ ↦ by unfold spehInfChar; rw [zero_add, spehSegmentShift_eq_hcInfChar_zero]⟩
/-- Concrete low-rank elliptic determinants (`1, -2, 3, -4`) and Arthur discrete coefficients
($r = 1, 2, 3, 4$). -/
theorem concrete_ellipticWeylDet_and_arthurDiscCoeff_low_rank :
    (ellipticWeylDet (1 : Equiv.Perm (Fin 1)) = 1 ∧ arthurDiscCoeff 1 = 1) ∧
      (ellipticWeylDet (Equiv.swap (0 : Fin 2) 1) = -2 ∧ arthurDiscCoeff 2 = (1 : ℚ) / 4 ∧
        (∑ w : Equiv.Perm (Fin 2), arthurWeylDiscWeight w) = (1 : ℚ) / 4) ∧
      (ellipticWeylDet (finRotate 3) = 3 ∧ arthurDiscCoeff 3 = (1 : ℚ) / 18 ∧
        (∑ w : Equiv.Perm (Fin 3), arthurWeylDiscWeight w) = (1 : ℚ) / 9) ∧
      (ellipticWeylDet (finRotate 4) = -4 ∧ arthurDiscCoeff 4 = (1 : ℚ) / 96 ∧
        (∑ w : Equiv.Perm (Fin 4), arthurWeylDiscWeight w) = (1 : ℚ) / 16) := by
  have h1 : (1 : Equiv.Perm (Fin 1)) = finRotate 1 := Subsingleton.elim _ _
  have h2 : Equiv.swap (0 : Fin 2) 1 = finRotate 2 := by ext i; fin_cases i <;> simp
  rw [h1, h2, ellipticWeylDet_finRotate le_rfl, ellipticWeylDet_finRotate (by norm_num),
    ellipticWeylDet_finRotate (by norm_num), ellipticWeylDet_finRotate (by norm_num),
    sum_arthurWeylDiscWeight (by norm_num), sum_arthurWeylDiscWeight (by norm_num),
    sum_arthurWeylDiscWeight (by norm_num)]
  unfold arthurDiscCoeff; norm_num [Nat.factorial]
/-- Sharpness 2 (non-elliptic elements): $1 \in S_2$, $(0\,1) \in S_3$, and the derangement
$(0\,1)(2\,3) \in S_4$ all have `ellipticWeylDet = 0`. -/
theorem sharpness_nonElliptic_weyl_elements :
    ellipticWeylDet (1 : Equiv.Perm (Fin 2)) = 0 ∧
      ellipticWeylDet (Equiv.swap (0 : Fin 3) 1) = 0 ∧
      let d4 : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
      (∀ i : Fin 4, d4 i ≠ i) ∧ ellipticWeylDet d4 = 0 := by
  refine ⟨?_, ?_, fun i ↦ by fin_cases i <;> simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def], ?_⟩
  · by_contra hne
    obtain ⟨_, hk⟩ := ((ellipticWeylDet_ne_zero_iff_transitive _).mp hne) 0 1
    rw [one_zpow, Equiv.Perm.one_apply] at hk; have := congrArg Fin.val hk; simp at this
  · by_contra hne
    have h20 := ((ellipticWeylDet_ne_zero_iff_transitive _).mp hne) 2 0
    have hfix : Equiv.swap (0 : Fin 3) 1 2 = 2 := by simp [Equiv.swap_apply_def]
    have := congrArg Fin.val (h20.eq_of_left hfix); simp at this
  · by_contra hne
    let d4 : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
    obtain ⟨k, hk⟩ := ((ellipticWeylDet_ne_zero_iff_transitive d4).mp hne) 0 2
    have hinv : ∀ i : Fin 4, (d4 i).1 < 2 ↔ i.1 < 2 := fun i ↦ by
      fin_cases i <;> simp [d4, Equiv.Perm.mul_apply, Equiv.swap_apply_def]
    have hlt := apply_zpow_eq_of_perm_inv_aux (x := fun i : Fin 4 ↦ i.1 < 2)
      (fun i ↦ propext (hinv i)) k 0
    rw [hk] at hlt; have : (2 : ℕ) < 2 := hlt.mpr (by norm_num); omega
/-- Concrete realization & sharpness 3 on $\mathbb{C}^2$: swapping gives trace $0$, $w = 1$ gives
$8$, and with $I_\theta = \mathrm{diag}(1, -1)$ we get $\mathrm{tr}(I_\theta M) = -2$. -/
theorem concrete_finTwo_twistedIntertwiner_and_sharpness :
    let f : Fin 2 → (ℂ →ₗ[ℂ] ℂ) :=
      fun i ↦ if i = 0 then (3 : ℂ) • LinearMap.id else (5 : ℂ) • LinearMap.id
    let I_θ : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) :=
      twistedEisPermBlockOp 1 (fun i ↦ if i = 0 then LinearMap.id else -LinearMap.id)
    let M : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) := twistedEisPermBlockOp 1 f
    LinearMap.trace ℂ (Fin 2 → ℂ) (twistedEisPermBlockOp (Equiv.swap 0 1) f) = 0 ∧
      LinearMap.trace ℂ (Fin 2 → ℂ) M = 8 ∧
      I_θ.comp I_θ = LinearMap.id ∧ I_θ.comp M = M.comp I_θ ∧
      LinearMap.trace ℂ (Fin 2 → ℂ) (I_θ.comp M) = -2 := by
  intro f I_θ M
  have hfilt : Finset.univ.filter (fun i : Fin 2 ↦ (1 : Equiv.Perm (Fin 2)) i = i) =
      Finset.univ := Finset.filter_eq_self.mpr fun _ _ ↦ rfl
  refine ⟨trace_twistedEisPermBlockOp_eq_zero_of_derangement (fun i ↦ by fin_cases i <;> simp) f,
    ?_, LinearMap.ext fun _ ↦ funext fun i ↦ by fin_cases i <;> simp [I_θ, twistedEisPermBlockOp],
    LinearMap.ext fun _ ↦ funext fun i ↦ by fin_cases i <;> simp [I_θ, M, f, twistedEisPermBlockOp],
    ?_⟩
  · dsimp only [M]; rw [trace_twistedEisPermBlockOp_eq_sum_fixed, hfilt, Fin.sum_univ_two]
    simp only [f, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff, map_smul, LinearMap.trace_id,
      Module.finrank_self, Nat.cast_one, smul_eq_mul, mul_one]; norm_num
  · dsimp only [I_θ, M]
    rw [twistedEisPermBlockOp_comp, one_mul, trace_twistedEisPermBlockOp_eq_sum_fixed, hfilt,
      Fin.sum_univ_two]
    simp only [f, Equiv.Perm.one_apply, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff,
      LinearMap.id_comp, LinearMap.neg_comp, map_neg, map_smul, LinearMap.trace_id,
      Module.finrank_self, Nat.cast_one, smul_eq_mul, mul_one]; norm_num
/-- Sharpness 4 (proper-Levi vanishing): with $R = \{1, 2\}$, $T_1(1) = 7$, $T_2((0\,1)) = 4$,
`arthurDiscTwistedTraceSum` equals $7 + 1 = 8 \neq 7$. -/
theorem sharpness_arthurDiscTwistedTraceSum_proper_levi_needed :
    let R : Finset ℕ := {1, 2}
    let leviTrace : (r : ℕ) → Equiv.Perm (Fin r) → ℂ := fun r _ ↦
      if r = 1 then 7 else if r = 2 then 4 else 0
    arthurDiscTwistedTraceSum R leviTrace = 8 ∧
      arthurDiscTwistedTraceSum R leviTrace ≠ leviTrace 1 1 := by
  intro R leviTrace
  have hsum : arthurDiscTwistedTraceSum R leviTrace = 8 := by
    unfold arthurDiscTwistedTraceSum
    rw [Finset.sum_pair (by norm_num : (1 : ℕ) ≠ 2), arthurDiscLeviTerm_one,
      arthurDiscLeviTerm_const (r := 2) (by norm_num) (leviTrace 2) (c := 4)
        (fun _ _ ↦ by simp [leviTrace])]
    simp only [leviTrace, ↓reduceIte]; norm_num
  exact ⟨hsum, by rw [hsum]; simp only [leviTrace, ↓reduceIte]; norm_num⟩

end ConcreteRealizationsAndSharpness

end PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange
