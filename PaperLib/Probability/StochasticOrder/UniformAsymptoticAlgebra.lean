/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.StochasticOrder.UniformAsymptotic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Uniform Stochastic Order: Products, Quotients, and Coordinatewise Characterizations

This module extends `PaperLib.Probability.StochasticOrder.UniformAsymptotic` with
multiplicative, reciprocal/quotient, finite-product, and `EuclideanSpace` characterizations of the
uniform outer stochastic orders `ProbabilityTheory.IsUniformStochasticLittleO` ($o_{\mathcal{R}}$)
and `ProbabilityTheory.IsUniformStochasticBigO` ($O_{\mathcal{R}}$), all proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Scalar-vector and real product rules**: closure of $o_{\mathcal{R}}$ and $O_{\mathcal{R}}$
   under scalar multiplication and real multiplication ($o \cdot O = o$, $O \cdot o = o$,
   $O \cdot O = O$, and $o \cdot o = o$).
2. **Reciprocal stability under $1 + o_{\mathcal{R}}(1)$**: if $Y - 1 = o_{\mathcal{R}}(1)$, then
   $Y^{-1} = O_{\mathcal{R}}(1)$ and $Y^{-1} - 1 = o_{\mathcal{R}}(1)$, yielding quotient stability
   under dividing $O_{\mathcal{R}}(a)$ or $o_{\mathcal{R}}(a)$ by $Y$.
3. **Finite-product and `EuclideanSpace` characterizations**: equivalence of $o_{\mathcal{R}}(a)$
   and $O_{\mathcal{R}}(a)$ on finite products `∀ k : κ, E k` and `EuclideanSpace ℝ κ` with
   coordinatewise bounds.

## Main results

- `PaperLib.ProbabilityTheory.IsUniformStochasticLittleO.smul_isUniformStochasticBigO`,
  `PaperLib.ProbabilityTheory.IsUniformStochasticBigO.smul_isUniformStochasticLittleO`,
  `PaperLib.ProbabilityTheory.IsUniformStochasticBigO.smul`: scalar-vector product rules.
- `PaperLib.ProbabilityTheory.IsUniformStochasticLittleO.mul_isUniformStochasticBigO`,
  `PaperLib.ProbabilityTheory.IsUniformStochasticBigO.mul_isUniformStochasticLittleO`,
  `PaperLib.ProbabilityTheory.IsUniformStochasticBigO.mul`,
  `PaperLib.ProbabilityTheory.IsUniformStochasticLittleO.mul`: real-valued product rules.
- `PaperLib.ProbabilityTheory.isUniformStochasticBigO_inv_of_sub_one_littleO`,
  `PaperLib.ProbabilityTheory.isUniformStochasticLittleO_inv_sub_one_of_sub_one_littleO`,
  `PaperLib.ProbabilityTheory.IsUniformStochasticBigO.div_one_add_littleO`,
  `PaperLib.ProbabilityTheory.IsUniformStochasticLittleO.div_one_add_littleO`: reciprocal stability
  and quotient rules under $1 + o_{\mathcal{R}}(1)$.
- `PaperLib.ProbabilityTheory.isUniformStochasticLittleO_pi_iff`,
  `PaperLib.ProbabilityTheory.isUniformStochasticBigO_pi_iff`,
  `PaperLib.ProbabilityTheory.isUniformStochasticLittleO_euclideanSpace_iff`,
  `PaperLib.ProbabilityTheory.isUniformStochasticBigO_euclideanSpace_iff`: coordinatewise
  characterizations on finite products and `EuclideanSpace ℝ κ`.

## References

* A. W. van der Vaart and J. A. Wellner, *Weak Convergence and Empirical Processes: With
  Applications to Statistics* (1996), Springer-Verlag, New York, Ch. 1.2 & Ch. 2.1, ISBN
  0-387-94640-3.
* A. W. van der Vaart, *Asymptotic Statistics* (1998), Cambridge University Press, Section 2.2
  (Lemma 2.12), doi:10.1017/cbo9780511802256, ISBN 978-0-521-78450-4.
* [O. Kallenberg, *Foundations of Modern Probability*][kallenberg2021] (2021), Springer Nature
  Switzerland, Ch. 4 & Ch. 5, doi:10.1007/978-3-030-61871-1, ISBN 978-3-030-61871-1.

## Tags

uniform stochastic order, stochastic big-O, stochastic little-o, outer probability, Euclidean space
-/

public section

namespace PaperLib.ProbabilityTheory

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology
open _root_.ProbabilityTheory

section MultiplicativeAndDivision

variable {ι R : Type*} {Ω : ι → R → Type*} [∀ i r, MeasurableSpace (Ω i r)]

private theorem tendsto_iSup_of_le_const {l : Filter ι} (ℛ : Set R)
    {f : ι → ℛ → ℝ≥0∞} {g : ι → ℝ≥0∞} (hle : ∀ᶠ i in l, ∀ r : ℛ, f i r ≤ g i)
    (hg : Tendsto g l (𝓝 0)) :
    Tendsto (fun i ↦ ⨆ r : ℛ, f i r) l (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
    (Eventually.of_forall fun _ ↦ zero_le) (hle.mono fun _ hi ↦ iSup_le hi)

private theorem iSup_measure_union_le {Ω₀ : R → Type*} [∀ r, MeasurableSpace (Ω₀ r)]
    (ℛ : Set R) (P : ∀ r, Measure (Ω₀ r)) (A B C : ∀ r : ℛ, Set (Ω₀ r.1))
    (hsub : ∀ r : ℛ, A r ⊆ B r ∪ C r) :
    ⨆ r : ℛ, P r.1 (A r) ≤ (⨆ r : ℛ, P r.1 (B r)) + ⨆ r : ℛ, P r.1 (C r) :=
  iSup_le fun r ↦ ((measure_mono (hsub r)).trans (measure_union_le _ _)).trans
    (add_le_add (le_iSup (fun s : ℛ ↦ P s.1 (B s)) r) (le_iSup (fun s : ℛ ↦ P s.1 (C s)) r))

private theorem iSup_measure_union_le_ofReal {Ω₀ : R → Type*} [∀ r, MeasurableSpace (Ω₀ r)]
    (ℛ : Set R) (P : ∀ r, Measure (Ω₀ r)) (A B C : ∀ r : ℛ, Set (Ω₀ r.1))
    (hsub : ∀ r : ℛ, A r ⊆ B r ∪ C r) {ε : ℝ} (hε : 0 < ε)
    (hB : ⨆ r : ℛ, P r.1 (B r) ≤ ENNReal.ofReal (ε / 2))
    (hC : ⨆ r : ℛ, P r.1 (C r) ≤ ENNReal.ofReal (ε / 2)) :
    ⨆ r : ℛ, P r.1 (A r) ≤ ENNReal.ofReal ε := by
  calc
    ⨆ r : ℛ, P r.1 (A r) ≤ (⨆ r : ℛ, P r.1 (B r)) + ⨆ r : ℛ, P r.1 (C r) :=
      iSup_measure_union_le ℛ P A B C hsub
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add hB hC
    _ = ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

private theorem isUniformStochasticLittleO_mul_norm_aux
    {E₁ E₂ F : Type*} [SeminormedAddCommGroup E₁] [SeminormedAddCommGroup E₂]
    [SeminormedAddCommGroup F] {l : Filter ι} {ℛ : Set R} {P : ∀ i r, Measure (Ω i r)}
    {X : ∀ i r, Ω i r → E₁} {Y : ∀ i r, Ω i r → E₂} {Z : ∀ i r, Ω i r → F}
    {a b : ι → R → ℝ} (hZ : ∀ i r ω, ‖Z i r ω‖ ≤ ‖X i r ω‖ * ‖Y i r ω‖)
    (hX : IsUniformStochasticLittleO l ℛ P X a)
    (hY : IsUniformStochasticBigO l ℛ P Y b) :
    IsUniformStochasticLittleO l ℛ P Z (fun i r ↦ a i r * b i r) := by
  rw [isUniformStochasticLittleO_iff] at hX ⊢
  rw [isUniformStochasticBigO_iff] at hY
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  by_cases hδtop : δ = ⊤
  · subst hδtop; exact Eventually.of_forall fun _ ↦ le_top
  · have hηpos : 0 < δ.toReal / 2 := half_pos (ENNReal.toReal_pos hδ.ne' hδtop)
    obtain ⟨M, hM, hevY⟩ := hY (δ.toReal / 2) hηpos
    have hevX : ∀ᶠ i in l,
        (⨆ r : ℛ, P i r.1 {ω | (ε / M) * |a i r.1| < ‖X i r.1 ω‖}) ≤
          ENNReal.ofReal (δ.toReal / 2) :=
      (ENNReal.tendsto_nhds_zero.mp (hX (ε / M) (div_pos hε hM)))
        (ENNReal.ofReal (δ.toReal / 2)) (ENNReal.ofReal_pos.mpr hηpos)
    refine (hevY.and hevX).mono fun i ⟨hiY, hiX⟩ ↦ ?_
    have hsup : ⨆ r : ℛ, P i r.1 {ω | ε * |a i r.1 * b i r.1| < ‖Z i r.1 ω‖} ≤
        (⨆ r : ℛ, P i r.1 {ω | M * |b i r.1| < ‖Y i r.1 ω‖}) +
          (⨆ r : ℛ, P i r.1 {ω | (ε / M) * |a i r.1| < ‖X i r.1 ω‖}) := by
      refine iSup_measure_union_le ℛ (P i) _ _ _ fun r ω hω ↦ ?_
      by_contra hnot
      simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hnot
      have hprod : ‖Z i r.1 ω‖ ≤ ε * |a i r.1 * b i r.1| := (hZ i r.1 ω).trans <| by
        calc
          ‖X i r.1 ω‖ * ‖Y i r.1 ω‖ ≤ ((ε / M) * |a i r.1|) * (M * |b i r.1|) :=
            mul_le_mul hnot.2 hnot.1 (norm_nonneg _)
              (mul_nonneg (div_pos hε hM).le (abs_nonneg _))
          _ = ε * |a i r.1 * b i r.1| := by rw [abs_mul]; field_simp [hM.ne']
      exact not_lt_of_ge hprod hω
    calc
      ⨆ r : ℛ, P i r.1 {ω | ε * |a i r.1 * b i r.1| < ‖Z i r.1 ω‖}
          ≤ ENNReal.ofReal (δ.toReal / 2) + ENNReal.ofReal (δ.toReal / 2) :=
        hsup.trans (add_le_add hiY hiX)
      _ = δ := by
        rw [← ENNReal.ofReal_add hηpos.le hηpos.le, add_halves, ENNReal.ofReal_toReal hδtop]

private theorem half_le_abs_of_abs_sub_one_le {y δ : ℝ} (hδ : δ ≤ 1 / 2)
    (hy : |y - 1| ≤ δ) : (1 / 2 : ℝ) ≤ |y| := by
  have htri : |(1 : ℝ)| - |y| ≤ |1 - y| := abs_sub_abs_le_abs_sub 1 y
  rw [abs_sub_comm, abs_one] at htri
  linarith

/-- Scalar $O_{\mathcal{R}}(b)$ times vector $o_{\mathcal{R}}(a)$ is $o_{\mathcal{R}}(a b)$. -/
theorem IsUniformStochasticLittleO.smul_isUniformStochasticBigO
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ι} {ℛ : Set R} {P : ∀ i r, Measure (Ω i r)}
    {X : ∀ i r, Ω i r → E} {Y : ∀ i r, Ω i r → ℝ} {a b : ι → R → ℝ}
    (hX : IsUniformStochasticLittleO l ℛ P X a)
    (hY : IsUniformStochasticBigO l ℛ P Y b) :
    IsUniformStochasticLittleO l ℛ P
      (fun i r ω ↦ Y i r ω • X i r ω) (fun i r ↦ a i r * b i r) :=
  isUniformStochasticLittleO_mul_norm_aux
    (fun i r ω ↦ by rw [norm_smul, mul_comm]) hX hY

/-- Scalar $o_{\mathcal{R}}(b)$ times vector $O_{\mathcal{R}}(a)$ is $o_{\mathcal{R}}(a b)$. -/
theorem IsUniformStochasticBigO.smul_isUniformStochasticLittleO
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ι} {ℛ : Set R} {P : ∀ i r, Measure (Ω i r)}
    {X : ∀ i r, Ω i r → E} {Y : ∀ i r, Ω i r → ℝ} {a b : ι → R → ℝ}
    (hX : IsUniformStochasticBigO l ℛ P X a)
    (hY : IsUniformStochasticLittleO l ℛ P Y b) :
    IsUniformStochasticLittleO l ℛ P
      (fun i r ω ↦ Y i r ω • X i r ω) (fun i r ↦ a i r * b i r) := by
  simpa only [mul_comm (b _ _) (a _ _)] using
    isUniformStochasticLittleO_mul_norm_aux
      (fun i r ω ↦ by rw [norm_smul]) hY hX

/-- Scalar $O_{\mathcal{R}}(b)$ times vector $O_{\mathcal{R}}(a)$ is $O_{\mathcal{R}}(a b)$. -/
theorem IsUniformStochasticBigO.smul
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ι} {ℛ : Set R} {P : ∀ i r, Measure (Ω i r)}
    {X : ∀ i r, Ω i r → E} {Y : ∀ i r, Ω i r → ℝ} {a b : ι → R → ℝ}
    (hX : IsUniformStochasticBigO l ℛ P X a)
    (hY : IsUniformStochasticBigO l ℛ P Y b) :
    IsUniformStochasticBigO l ℛ P
      (fun i r ω ↦ Y i r ω • X i r ω) (fun i r ↦ a i r * b i r) := by
  rw [isUniformStochasticBigO_iff] at hX hY ⊢
  intro ε hε
  obtain ⟨MX, hMX, hevX⟩ := hX (ε / 2) (half_pos hε)
  obtain ⟨MY, hMY, hevY⟩ := hY (ε / 2) (half_pos hε)
  refine ⟨MY * MX, mul_pos hMY hMX, (hevX.and hevY).mono fun i ⟨hiX, hiY⟩ ↦ ?_⟩
  refine iSup_measure_union_le_ofReal ℛ (P i)
    (fun r ↦ {ω | (MY * MX) * |a i r.1 * b i r.1| < ‖Y i r.1 ω • X i r.1 ω‖})
    (fun r ↦ {ω | MX * |a i r.1| < ‖X i r.1 ω‖})
    (fun r ↦ {ω | MY * |b i r.1| < ‖Y i r.1 ω‖}) (fun r ω hω ↦ ?_) hε hiX hiY
  by_contra hnot
  simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hnot
  have hprod : ‖Y i r.1 ω • X i r.1 ω‖ ≤ (MY * MX) * |a i r.1 * b i r.1| := by
    rw [norm_smul]
    calc
      ‖Y i r.1 ω‖ * ‖X i r.1 ω‖ ≤ (MY * |b i r.1|) * (MX * |a i r.1|) :=
        mul_le_mul hnot.2 hnot.1 (norm_nonneg _) (mul_nonneg hMY.le (abs_nonneg _))
      _ = (MY * MX) * |a i r.1 * b i r.1| := by rw [abs_mul]; ring
  exact not_lt_of_ge hprod hω

/-- Product of real $o_{\mathcal{R}}(a)$ and $O_{\mathcal{R}}(b)$ is $o_{\mathcal{R}}(a b)$. -/
theorem IsUniformStochasticLittleO.mul_isUniformStochasticBigO
    {l : Filter ι} {ℛ : Set R} {P : ∀ i r, Measure (Ω i r)}
    {X Y : ∀ i r, Ω i r → ℝ} {a b : ι → R → ℝ}
    (hX : IsUniformStochasticLittleO l ℛ P X a)
    (hY : IsUniformStochasticBigO l ℛ P Y b) :
    IsUniformStochasticLittleO l ℛ P
      (fun i r ω ↦ X i r ω * Y i r ω) (fun i r ↦ a i r * b i r) := by
  simpa only [smul_eq_mul, mul_comm (Y _ _ _) (X _ _ _)] using
    IsUniformStochasticLittleO.smul_isUniformStochasticBigO hX hY

/-- Product of real $O_{\mathcal{R}}(a)$ and $o_{\mathcal{R}}(b)$ is $o_{\mathcal{R}}(a b)$. -/
theorem IsUniformStochasticBigO.mul_isUniformStochasticLittleO
    {l : Filter ι} {ℛ : Set R} {P : ∀ i r, Measure (Ω i r)}
    {X Y : ∀ i r, Ω i r → ℝ} {a b : ι → R → ℝ}
    (hX : IsUniformStochasticBigO l ℛ P X a)
    (hY : IsUniformStochasticLittleO l ℛ P Y b) :
    IsUniformStochasticLittleO l ℛ P
      (fun i r ω ↦ X i r ω * Y i r ω) (fun i r ↦ a i r * b i r) := by
  simpa only [smul_eq_mul, mul_comm (Y _ _ _) (X _ _ _)] using
    IsUniformStochasticBigO.smul_isUniformStochasticLittleO hX hY

/-- Product of two real $O_{\mathcal{R}}$ families is $O_{\mathcal{R}}(a b)$. -/
theorem IsUniformStochasticBigO.mul
    {l : Filter ι} {ℛ : Set R} {P : ∀ i r, Measure (Ω i r)}
    {X Y : ∀ i r, Ω i r → ℝ} {a b : ι → R → ℝ}
    (hX : IsUniformStochasticBigO l ℛ P X a)
    (hY : IsUniformStochasticBigO l ℛ P Y b) :
    IsUniformStochasticBigO l ℛ P
      (fun i r ω ↦ X i r ω * Y i r ω) (fun i r ↦ a i r * b i r) := by
  simpa only [smul_eq_mul, mul_comm (Y _ _ _) (X _ _ _)] using
    IsUniformStochasticBigO.smul hX hY

/-- Product of two real $o_{\mathcal{R}}$ families is $o_{\mathcal{R}}(a b)$. -/
theorem IsUniformStochasticLittleO.mul
    {l : Filter ι} {ℛ : Set R} {P : ∀ i r, Measure (Ω i r)}
    {X Y : ∀ i r, Ω i r → ℝ} {a b : ι → R → ℝ}
    (hX : IsUniformStochasticLittleO l ℛ P X a)
    (hY : IsUniformStochasticLittleO l ℛ P Y b) :
    IsUniformStochasticLittleO l ℛ P
      (fun i r ω ↦ X i r ω * Y i r ω) (fun i r ↦ a i r * b i r) :=
  IsUniformStochasticLittleO.mul_isUniformStochasticBigO hX hY.isUniformStochasticBigO

/-- If $Y - 1 = o_{\mathcal{R}}(1)$, then $Y^{-1} = O_{\mathcal{R}}(1)$. -/
theorem isUniformStochasticBigO_inv_of_sub_one_littleO
    {l : Filter ι} {ℛ : Set R} {P : ∀ i r, Measure (Ω i r)} {Y : ∀ i r, Ω i r → ℝ}
    (hY : IsUniformStochasticLittleO l ℛ P (fun i r ω ↦ Y i r ω - 1) (fun _ _ ↦ 1)) :
    IsUniformStochasticBigO l ℛ P (fun i r ω ↦ (Y i r ω)⁻¹) (fun _ _ ↦ 1) := by
  rw [isUniformStochasticBigO_iff]
  rw [isUniformStochasticLittleO_iff] at hY
  intro ε hε
  refine ⟨2, by norm_num, ?_⟩
  have hev : ∀ᶠ i in l,
      (⨆ r : ℛ, P i r.1 {ω | (1 / 2 : ℝ) * |(1 : ℝ)| < ‖Y i r.1 ω - 1‖}) ≤
        ENNReal.ofReal ε :=
    (ENNReal.tendsto_nhds_zero.mp (hY (1 / 2) (by norm_num)))
      (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)
  refine hev.mono fun i hi ↦ (iSup_le fun r ↦ ?_).trans hi
  have hsub : {ω | (2 : ℝ) * |(1 : ℝ)| < ‖(Y i r.1 ω)⁻¹‖} ⊆
      {ω | (1 / 2 : ℝ) * |(1 : ℝ)| < ‖Y i r.1 ω - 1‖} := fun ω hω ↦ by
    by_contra hnot
    simp only [mem_ofPred_eq, not_lt, abs_one, mul_one, Real.norm_eq_abs] at hω hnot
    have hlow : (1 / 2 : ℝ) ≤ |Y i r.1 ω| := half_le_abs_of_abs_sub_one_le le_rfl hnot
    have hinv : |(Y i r.1 ω)⁻¹| ≤ 2 := by
      rw [abs_inv, inv_le_comm₀ (by positivity) (by norm_num)]; linarith
    linarith
  exact (measure_mono hsub).trans
    (le_iSup (fun s : ℛ ↦ P i s.1 {ω | (1 / 2 : ℝ) * |(1 : ℝ)| < ‖Y i s.1 ω - 1‖}) r)

/-- If $Y - 1 = o_{\mathcal{R}}(1)$, then $Y^{-1} - 1 = o_{\mathcal{R}}(1)$. -/
theorem isUniformStochasticLittleO_inv_sub_one_of_sub_one_littleO
    {l : Filter ι} {ℛ : Set R} {P : ∀ i r, Measure (Ω i r)} {Y : ∀ i r, Ω i r → ℝ}
    (hY : IsUniformStochasticLittleO l ℛ P (fun i r ω ↦ Y i r ω - 1) (fun _ _ ↦ 1)) :
    IsUniformStochasticLittleO l ℛ P (fun i r ω ↦ (Y i r ω)⁻¹ - 1) (fun _ _ ↦ 1) := by
  rw [isUniformStochasticLittleO_iff] at hY ⊢
  intro ε hε
  let δ : ℝ := min (ε / 2) (1 / 2)
  have hδpos : 0 < δ := lt_min (half_pos hε) (by norm_num)
  refine tendsto_iSup_of_le_const ℛ (Eventually.of_forall fun i r ↦ ?_) (hY δ hδpos)
  have hsub : {ω | ε * |(1 : ℝ)| < ‖(Y i r.1 ω)⁻¹ - 1‖} ⊆
      {ω | δ * |(1 : ℝ)| < ‖Y i r.1 ω - 1‖} := fun ω hω ↦ by
    by_contra hnot
    simp only [mem_ofPred_eq, not_lt, abs_one, mul_one, Real.norm_eq_abs] at hω hnot
    have hlow : (1 / 2 : ℝ) ≤ |Y i r.1 ω| :=
      half_le_abs_of_abs_sub_one_le (min_le_right (ε / 2) (1 / 2)) hnot
    have hne : Y i r.1 ω ≠ 0 := abs_pos.mp (by linarith)
    have hdiff : |(Y i r.1 ω)⁻¹ - 1| = |Y i r.1 ω - 1| / |Y i r.1 ω| := by
      have heq : (Y i r.1 ω)⁻¹ - 1 = (1 - Y i r.1 ω) / Y i r.1 ω := by field_simp [hne]
      rw [heq, abs_div, abs_sub_comm]
    have hle : |(Y i r.1 ω)⁻¹ - 1| ≤ ε := by
      rw [hdiff, div_le_iff₀ (by positivity : 0 < |Y i r.1 ω|)]
      calc
        |Y i r.1 ω - 1| ≤ δ := hnot
        _ ≤ ε / 2 := min_le_left _ _
        _ = ε * (1 / 2) := by ring
        _ ≤ ε * |Y i r.1 ω| := mul_le_mul_of_nonneg_left hlow hε.le
    linarith
  exact (measure_mono hsub).trans
    (le_iSup (fun s : ℛ ↦ P i s.1 {ω | δ * |(1 : ℝ)| < ‖Y i s.1 ω - 1‖}) r)

/-- Dividing an $O_{\mathcal{R}}(a)$ family by $1 + o_{\mathcal{R}}(1)$ remains
$O_{\mathcal{R}}(a)$. -/
theorem IsUniformStochasticBigO.div_one_add_littleO
    {l : Filter ι} {ℛ : Set R} {P : ∀ i r, Measure (Ω i r)}
    {X Y : ∀ i r, Ω i r → ℝ} {a : ι → R → ℝ}
    (hX : IsUniformStochasticBigO l ℛ P X a)
    (hY : IsUniformStochasticLittleO l ℛ P (fun i r ω ↦ Y i r ω - 1) (fun _ _ ↦ 1)) :
    IsUniformStochasticBigO l ℛ P (fun i r ω ↦ X i r ω / Y i r ω) a := by
  simpa only [div_eq_mul_inv, mul_one] using
    IsUniformStochasticBigO.mul hX (isUniformStochasticBigO_inv_of_sub_one_littleO hY)

/-- Dividing an $o_{\mathcal{R}}(a)$ family by $1 + o_{\mathcal{R}}(1)$ remains
$o_{\mathcal{R}}(a)$. -/
theorem IsUniformStochasticLittleO.div_one_add_littleO
    {l : Filter ι} {ℛ : Set R} {P : ∀ i r, Measure (Ω i r)}
    {X Y : ∀ i r, Ω i r → ℝ} {a : ι → R → ℝ}
    (hX : IsUniformStochasticLittleO l ℛ P X a)
    (hY : IsUniformStochasticLittleO l ℛ P (fun i r ω ↦ Y i r ω - 1) (fun _ _ ↦ 1)) :
    IsUniformStochasticLittleO l ℛ P (fun i r ω ↦ X i r ω / Y i r ω) a := by
  simpa only [div_eq_mul_inv, mul_one] using
    IsUniformStochasticLittleO.mul_isUniformStochasticBigO hX
      (isUniformStochasticBigO_inv_of_sub_one_littleO hY)

/-- Finite-product $o_{\mathcal{R}}(a)$ holds if and only if each coordinate is
$o_{\mathcal{R}}(a)$. -/
theorem isUniformStochasticLittleO_pi_iff
    {κ : Type*} [Fintype κ] {E : κ → Type*} [∀ k, SeminormedAddCommGroup (E k)]
    {l : Filter ι} {ℛ : Set R} {P : ∀ i r, Measure (Ω i r)}
    {X : ∀ i r, Ω i r → ∀ k, E k} {a : ι → R → ℝ} :
    IsUniformStochasticLittleO l ℛ P X a ↔
      ∀ k : κ, IsUniformStochasticLittleO l ℛ P (fun i r ω ↦ X i r ω k) a := by
  constructor
  · intro h k
    exact h.of_norm_le_mul one_pos (Eventually.of_forall fun _ _ _ ω ↦ by
      rw [one_mul]; exact norm_le_pi_norm (X _ _ ω) k)
  · intro hk
    simp_rw [isUniformStochasticLittleO_iff] at hk ⊢
    intro ε hε
    have hsum : Tendsto
        (fun i ↦ ∑ k ∈ (Finset.univ : Finset κ),
          ⨆ r : ℛ, P i r.1 {ω | ε * |a i r.1| < ‖X i r.1 ω k‖}) l (𝓝 0) := by
      simpa using tendsto_finsetSum (Finset.univ : Finset κ) fun k _ ↦ hk k ε hε
    refine tendsto_iSup_of_le_const ℛ (Eventually.of_forall fun i r ↦ ?_) hsum
    have hsub : {ω | ε * |a i r.1| < ‖X i r.1 ω‖} ⊆
        ⋃ k : κ, {ω | ε * |a i r.1| < ‖X i r.1 ω k‖} := fun ω hω ↦ by
      by_contra hnot
      simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_lt] at hnot
      exact not_lt_of_ge ((pi_norm_le_iff_of_nonneg (mul_nonneg hε.le (abs_nonneg _))).mpr hnot) hω
    calc
      P i r.1 {ω | ε * |a i r.1| < ‖X i r.1 ω‖}
          ≤ P i r.1 (⋃ k : κ, {ω | ε * |a i r.1| < ‖X i r.1 ω k‖}) := measure_mono hsub
      _ ≤ ∑ k : κ, P i r.1 {ω | ε * |a i r.1| < ‖X i r.1 ω k‖} := measure_iUnion_fintype_le _ _
      _ ≤ ∑ k ∈ (Finset.univ : Finset κ),
            ⨆ s : ℛ, P i s.1 {ω | ε * |a i s.1| < ‖X i s.1 ω k‖} := Finset.sum_le_sum fun k _ ↦
        le_iSup (fun s : ℛ ↦ P i s.1 {ω | ε * |a i s.1| < ‖X i s.1 ω k‖}) r

/-- Finite-product $O_{\mathcal{R}}(a)$ holds if and only if each coordinate is
$O_{\mathcal{R}}(a)$. -/
theorem isUniformStochasticBigO_pi_iff
    {κ : Type*} [Fintype κ] {E : κ → Type*} [∀ k, SeminormedAddCommGroup (E k)]
    {l : Filter ι} {ℛ : Set R} {P : ∀ i r, Measure (Ω i r)}
    {X : ∀ i r, Ω i r → ∀ k, E k} {a : ι → R → ℝ} :
    IsUniformStochasticBigO l ℛ P X a ↔
      ∀ k : κ, IsUniformStochasticBigO l ℛ P (fun i r ω ↦ X i r ω k) a := by
  constructor
  · intro h k
    exact h.of_norm_le_mul one_pos (Eventually.of_forall fun _ _ _ ω ↦ by
      rw [one_mul]; exact norm_le_pi_norm (X _ _ ω) k)
  · intro hk
    simp_rw [isUniformStochasticBigO_iff] at hk ⊢
    intro ε hε
    by_cases hκ : IsEmpty κ
    · refine ⟨1, one_pos, Eventually.of_forall fun i ↦ iSup_le fun r ↦ ?_⟩
      have hempty : {ω | (1 : ℝ) * |a i r.1| < ‖X i r.1 ω‖} = ∅ := by
        ext ω; simp [Subsingleton.elim (X i r.1 ω) 0, not_lt.mpr (abs_nonneg (a i r.1))]
      rw [hempty, measure_empty]; exact zero_le
    · have hposκ : 0 < (Fintype.card κ : ℝ) := by
        rw [not_isEmpty_iff] at hκ; exact Nat.cast_pos.mpr Fintype.card_pos
      let εk : ℝ := ε / (Fintype.card κ : ℝ)
      choose M hM hevM using fun k : κ ↦ hk k εk (div_pos hε hposκ)
      let Mmax : ℝ := 1 + ∑ k : κ, M k
      have hMmax : 0 < Mmax := by
        have hsum0 : 0 ≤ ∑ k : κ, M k := Finset.sum_nonneg fun k _ ↦ (hM k).le
        linarith
      have hMle : ∀ k : κ, M k ≤ Mmax := fun k ↦ by
        have hsingle : M k ≤ ∑ j : κ, M j :=
          Finset.single_le_sum (fun j _ ↦ (hM j).le) (Finset.mem_univ k)
        linarith
      refine ⟨Mmax, hMmax, (eventually_all.mpr hevM).mono fun i hi ↦ iSup_le fun r ↦ ?_⟩
      have hsub : {ω | Mmax * |a i r.1| < ‖X i r.1 ω‖} ⊆
          ⋃ k : κ, {ω | M k * |a i r.1| < ‖X i r.1 ω k‖} := fun ω hω ↦ by
        by_contra hnot
        simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_lt] at hnot
        have hle : ‖X i r.1 ω‖ ≤ Mmax * |a i r.1| :=
          (pi_norm_le_iff_of_nonneg (mul_nonneg hMmax.le (abs_nonneg _))).mpr fun k ↦
            (hnot k).trans (mul_le_mul_of_nonneg_right (hMle k) (abs_nonneg _))
        exact not_lt_of_ge hle hω
      calc
        P i r.1 {ω | Mmax * |a i r.1| < ‖X i r.1 ω‖}
            ≤ P i r.1 (⋃ k : κ, {ω | M k * |a i r.1| < ‖X i r.1 ω k‖}) := measure_mono hsub
        _ ≤ ∑ k : κ, P i r.1 {ω | M k * |a i r.1| < ‖X i r.1 ω k‖} :=
          measure_iUnion_fintype_le _ _
        _ ≤ ∑ _k : κ, ENNReal.ofReal εk := Finset.sum_le_sum fun k _ ↦
          (le_iSup (fun s : ℛ ↦ P i s.1 {ω | M k * |a i s.1| < ‖X i s.1 ω k‖}) r).trans (hi k)
        _ = ENNReal.ofReal ε := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1; exact mul_div_cancel₀ ε hposκ.ne'

private theorem euclideanSpace_norm_le_mul_ofLp {κ : Type*} [Fintype κ]
    (x : EuclideanSpace ℝ κ) :
    ‖x‖ ≤ max (((Fintype.card κ : ℝ≥0) ^ (1 / (2 : ℝ≥0∞)).toReal : ℝ≥0) : ℝ) 1 * ‖x.ofLp‖ := by
  have h := (PiLp.lipschitzWith_toLp 2 (fun _ : κ ↦ ℝ)).dist_le_mul x.ofLp 0
  simp only [WithLp.toLp_ofLp, WithLp.toLp_zero, dist_zero_right] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

/-- Euclidean-space $o_{\mathcal{R}}(a)$ holds if and only if each coordinate is
$o_{\mathcal{R}}(a)$. -/
theorem isUniformStochasticLittleO_euclideanSpace_iff
    {κ : Type*} [Fintype κ] {l : Filter ι} {ℛ : Set R} {P : ∀ i r, Measure (Ω i r)}
    {X : ∀ i r, Ω i r → EuclideanSpace ℝ κ} {a : ι → R → ℝ} :
    IsUniformStochasticLittleO l ℛ P X a ↔
      ∀ k : κ, IsUniformStochasticLittleO l ℛ P (fun i r ω ↦ X i r ω k) a := by
  rw [← isUniformStochasticLittleO_pi_iff (X := fun i r ω ↦ (X i r ω).ofLp)]
  refine ⟨fun h ↦ h.of_norm_le_mul one_pos (Eventually.of_forall fun _ _ _ ω ↦ by
      simpa using (PiLp.lipschitzWith_ofLp 2 (fun _ : κ ↦ ℝ)).dist_le_mul (X _ _ ω) 0),
    fun h ↦ h.of_norm_le_mul (lt_of_lt_of_le one_pos (le_max_right _ 1))
      (Eventually.of_forall fun _ _ _ ω ↦ euclideanSpace_norm_le_mul_ofLp (X _ _ ω))⟩

/-- Euclidean-space $O_{\mathcal{R}}(a)$ holds if and only if each coordinate is
$O_{\mathcal{R}}(a)$. -/
theorem isUniformStochasticBigO_euclideanSpace_iff
    {κ : Type*} [Fintype κ] {l : Filter ι} {ℛ : Set R} {P : ∀ i r, Measure (Ω i r)}
    {X : ∀ i r, Ω i r → EuclideanSpace ℝ κ} {a : ι → R → ℝ} :
    IsUniformStochasticBigO l ℛ P X a ↔
      ∀ k : κ, IsUniformStochasticBigO l ℛ P (fun i r ω ↦ X i r ω k) a := by
  rw [← isUniformStochasticBigO_pi_iff (X := fun i r ω ↦ (X i r ω).ofLp)]
  refine ⟨fun h ↦ h.of_norm_le_mul one_pos (Eventually.of_forall fun _ _ _ ω ↦ by
      simpa using (PiLp.lipschitzWith_ofLp 2 (fun _ : κ ↦ ℝ)).dist_le_mul (X _ _ ω) 0),
    fun h ↦ h.of_norm_le_mul (lt_of_lt_of_le one_pos (le_max_right _ 1))
      (Eventually.of_forall fun _ _ _ ω ↦ euclideanSpace_norm_le_mul_ofLp (X _ _ ω))⟩

end MultiplicativeAndDivision

end PaperLib.ProbabilityTheory
