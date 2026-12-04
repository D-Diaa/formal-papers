module

public import PaperLib.NumericalAnalysis.FloatingPoint.UniformQuantization
public import Mathlib.NumberTheory.Real.Irrational

import PaperLib.NumberTheory.Real.Irrational
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Centered Modulo Folding, Forward Differences, and Co-Irrational Unfolding

Algebraic and analytic foundations for centered modulo range folding, discrete forward differences,
and dual-channel co-irrational residue unfolding in unlimited sampling.

## Main definitions

* `PaperLib.UnlimitedSampling.centeredModulo`: symmetric range-folding map
  `centeredModulo lam x = 2 * lam * (Int.fract (x / (2 * lam) + 1 / 2) - 1 / 2)` mapping `ℝ` into
  `[-lam, lam)` modulo `2 * lam` for `0 < lam`.
* `PaperLib.UnlimitedSampling.seqFwdDiff`: discrete forward difference operator
  `seqFwdDiff f n = f (n + 1) - f n` on sequences `ℕ → α`.
* `PaperLib.UnlimitedSampling.unfoldCoIrrationalDiff`: lattice-index selector returning the unique
  integer pair `(k₀, k₁) : ℤ × ℤ` satisfying `d = k₀ * (2 * lam₀) - k₁ * (2 * lam₁)` via
  `Classical.epsilon`.

## Main results

* Centered modulo and uniform quantizer decomposition:
  `centeredModulo_eq_sub_uniformQuantize`, `centeredModulo_add_uniformQuantize`,
  `uniformQuantize_add_centeredModulo`, `centeredModulo_mem_Ico`, `abs_centeredModulo_le`,
  `centeredModulo_eq_self_iff`, `centeredModulo_add_two_mul_int`,
  `centeredModulo_sub_two_mul_int`, `centeredModulo_two_mul_int`, `centeredModulo_idem`,
  `centeredModulo_eq_iff`.
* Discrete forward differences:
  `seqFwdDiff_const`, `seqFwdDiff_add`, `seqFwdDiff_sub`, `seqFwdDiff_neg`, `seqFwdDiff_smul`,
  `sum_range_seqFwdDiff`, `seqFwdDiff_eq_seqFwdDiff_centeredModulo_add_uniformQuantize`,
  `centeredModulo_seqFwdDiff`.
* Co-irrational dual-channel lattice injectivity and residue recovery:
  `coIrrational_lattice_injective`, `eq_of_centeredModulo_eq_of_irrational`,
  `seqFwdDiff_eq_of_seqFwdDiff_centeredModulo_eq_of_irrational`,
  `unfoldCoIrrationalDiff_spec`, `unfoldCoIrrationalDiff_pair`,
  `seqFwdDiff_eq_add_unfoldCoIrrationalDiff`.
* Concrete witnesses and sharpness counterexamples:
  `centeredModulo_one_five_halves`, `coIrrational_lattice_injective_one_sqrt_three`,
  `not_coIrrational_lattice_injective_rat`, `coIrrational_lattice_injective_iff`,
  `not_coIrrational_lattice_injective_one_two`,
  `exists_centeredModulo_zero_ne_sub_uniformQuantize`.

## References

* A. Bhandari, F. Krahmer, and R. Raskar, *On Unlimited Sampling and Reconstruction*, IEEE
  Transactions on Signal Processing (2020), DOI: `10.1109/tsp.2020.3041955`.
* A. Bhandari, F. Krahmer, and R. Raskar, *On unlimited sampling*, International Conference on
  Sampling Theory and Applications (2017), DOI: `10.1109/sampta.2017.8024471`.
* A. Bhandari, F. Krahmer, and T. Poskitt, *Unlimited Sampling From Theory to Practice:
  Fourier-Prony Recovery and Prototype ADC*, IEEE Transactions on Signal Processing (2021),
  DOI: `10.1109/tsp.2021.3113497`.
* G. H. Golub and G. Meurant, *Matrices, Moments and Quadrature with Applications*, Princeton
  University Press (2010), DOI: `10.1515/9781400833887`.
* J. Stoer and R. Bulirsch, *Introduction to Numerical Analysis*, Springer (2002),
  DOI: `10.1007/978-0-387-21738-3`.
-/

public section

namespace PaperLib.UnlimitedSampling

/-! ### 1. Centered Modulo Folding and Uniform Quantizer Decomposition -/

section CenteredModulo

/-- Centered modulo folding operator with folding threshold `lam`:
`centeredModulo lam x = 2 * lam * (Int.fract (x / (2 * lam) + 1 / 2) - 1 / 2)`.
For `0 < lam`, this folds `x` into `[-lam, lam)` modulo `2 * lam`. At `lam = 0`, division
totalization yields `0`. -/
noncomputable def centeredModulo (lam x : ℝ) : ℝ :=
  2 * lam * (Int.fract (x / (2 * lam) + 1 / 2) - 1 / 2)

/-- Definitional function-level expansion of `PaperLib.UnlimitedSampling.centeredModulo`. -/
theorem centeredModulo_def (lam : ℝ) :
    centeredModulo lam = fun x ↦ 2 * lam * (Int.fract (x / (2 * lam) + 1 / 2) - 1 / 2) := by
  rfl

/-- Pointwise evaluation formula for `PaperLib.UnlimitedSampling.centeredModulo`. -/
theorem centeredModulo_apply (lam x : ℝ) :
    centeredModulo lam x = 2 * lam * (Int.fract (x / (2 * lam) + 1 / 2) - 1 / 2) := by
  rfl

/-- Exact decomposition `centeredModulo lam x = x - FloatingPoint.uniformQuantize (2 * lam) x`
for every nonzero threshold `lam ≠ 0`. -/
theorem centeredModulo_eq_sub_uniformQuantize {lam : ℝ} (hlam : lam ≠ 0) (x : ℝ) :
    centeredModulo lam x = x - FloatingPoint.uniformQuantize (2 * lam) x := by
  rw [centeredModulo_apply, FloatingPoint.uniformQuantize_apply, ← Int.self_sub_floor]
  have h2 : 2 * lam ≠ 0 := mul_ne_zero two_ne_zero hlam
  calc 2 * lam * ((x / (2 * lam) + 1 / 2 - (⌊x / (2 * lam) + 1 / 2⌋ : ℝ)) - 1 / 2)
      = 2 * lam * (x / (2 * lam)) - 2 * lam * (⌊x / (2 * lam) + 1 / 2⌋ : ℝ) := by ring
    _ = x - 2 * lam * (⌊x / (2 * lam) + 1 / 2⌋ : ℝ) := by rw [mul_div_cancel₀ x h2]

/-- Additive reconstruction identity
`centeredModulo lam x + FloatingPoint.uniformQuantize (2 * lam) x = x` for `lam ≠ 0`. -/
theorem centeredModulo_add_uniformQuantize {lam : ℝ} (hlam : lam ≠ 0) (x : ℝ) :
    centeredModulo lam x + FloatingPoint.uniformQuantize (2 * lam) x = x := by
  rw [centeredModulo_eq_sub_uniformQuantize hlam x, sub_add_cancel]

/-- Commuted additive reconstruction identity
`FloatingPoint.uniformQuantize (2 * lam) x + centeredModulo lam x = x` for `lam ≠ 0`. -/
theorem uniformQuantize_add_centeredModulo {lam : ℝ} (hlam : lam ≠ 0) (x : ℝ) :
    FloatingPoint.uniformQuantize (2 * lam) x + centeredModulo lam x = x := by
  rw [add_comm, centeredModulo_add_uniformQuantize hlam x]

/-- Zero threshold collapses `centeredModulo 0 x` to `0`. -/
@[simp] theorem centeredModulo_zero_left (x : ℝ) : centeredModulo 0 x = 0 := by
  simp [centeredModulo_apply]

/-- Zero input is a fixed point `centeredModulo lam 0 = 0` for every `lam : ℝ`. -/
@[simp] theorem centeredModulo_zero_right (lam : ℝ) : centeredModulo lam 0 = 0 := by
  rw [centeredModulo_apply, zero_div, zero_add]
  have hfr : Int.fract (1 / 2 : ℝ) = 1 / 2 :=
    Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩
  rw [hfr, sub_self, mul_zero]

/-- Range enclosure: for `0 < lam`, `centeredModulo lam x` lies in `Set.Ico (-lam) lam`. -/
theorem centeredModulo_mem_Ico {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    centeredModulo lam x ∈ Set.Ico (-lam) lam := by
  rw [centeredModulo_apply, Set.mem_Ico]
  have h0 : 0 ≤ Int.fract (x / (2 * lam) + 1 / 2) := Int.fract_nonneg _
  have h1 : Int.fract (x / (2 * lam) + 1 / 2) < 1 := Int.fract_lt_one _
  exact ⟨by nlinarith, by nlinarith⟩

/-- Amplitude bound: for `0 < lam`, `|centeredModulo lam x| ≤ lam`. -/
theorem abs_centeredModulo_le {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    |centeredModulo lam x| ≤ lam := by
  have hmem := centeredModulo_mem_Ico hlam x
  exact abs_le.mpr ⟨hmem.1, hmem.2.le⟩

/-- Fixed-point characterization: for `0 < lam`, `centeredModulo lam x = x` if and only if
`x ∈ Set.Ico (-lam) lam`. -/
theorem centeredModulo_eq_self_iff {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    centeredModulo lam x = x ↔ x ∈ Set.Ico (-lam) lam := by
  rw [centeredModulo_eq_sub_uniformQuantize hlam.ne' x, sub_eq_self]
  have h0 : (0 : ℝ) = ((0 : ℤ) : ℝ) * (2 * lam) := by simp
  rw [h0, FloatingPoint.uniformQuantize_eq_int_mul_iff (by positivity : 0 < 2 * lam) x 0,
    Set.mem_Ico]
  simp only [Int.cast_zero, zero_sub, zero_add]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Periodicity under shifts by integer multiples of `2 * lam` for `0 < lam`. -/
theorem centeredModulo_add_two_mul_int {lam : ℝ} (hlam : 0 < lam) (x : ℝ) (k : ℤ) :
    centeredModulo lam (x + (k : ℝ) * (2 * lam)) = centeredModulo lam x := by
  rw [centeredModulo_eq_sub_uniformQuantize hlam.ne',
    centeredModulo_eq_sub_uniformQuantize hlam.ne',
    FloatingPoint.uniformQuantize_add_int_mul (by positivity : 0 < 2 * lam) x k]
  ring

/-- Periodicity under subtraction of integer multiples of `2 * lam` for `0 < lam`. -/
theorem centeredModulo_sub_two_mul_int {lam : ℝ} (hlam : 0 < lam) (x : ℝ) (k : ℤ) :
    centeredModulo lam (x - (k : ℝ) * (2 * lam)) = centeredModulo lam x := by
  have hsub : x - (k : ℝ) * (2 * lam) = x + ((-k : ℤ) : ℝ) * (2 * lam) := by
    push_cast
    ring
  rw [hsub, centeredModulo_add_two_mul_int hlam x (-k)]

/-- Every integer multiple `(k : ℝ) * (2 * lam)` folds to `0` for `0 < lam`. -/
theorem centeredModulo_two_mul_int {lam : ℝ} (hlam : 0 < lam) (k : ℤ) :
    centeredModulo lam ((k : ℝ) * (2 * lam)) = 0 := by
  have h := centeredModulo_add_two_mul_int hlam 0 k
  rwa [zero_add, centeredModulo_zero_right] at h

/-- Exact idempotence of `centeredModulo lam` for `0 < lam`. -/
theorem centeredModulo_idem {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    centeredModulo lam (centeredModulo lam x) = centeredModulo lam x :=
  (centeredModulo_eq_self_iff hlam (centeredModulo lam x)).mpr (centeredModulo_mem_Ico hlam x)

/-- Congruence characterization: for `0 < lam`, `centeredModulo lam x = centeredModulo lam y`
if and only if `x - y = (k : ℝ) * (2 * lam)` for some `k : ℤ`. -/
theorem centeredModulo_eq_iff {lam : ℝ} (hlam : 0 < lam) (x y : ℝ) :
    centeredModulo lam x = centeredModulo lam y ↔ ∃ k : ℤ, x - y = (k : ℝ) * (2 * lam) := by
  refine ⟨fun h ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · have hsub : x - FloatingPoint.uniformQuantize (2 * lam) x =
        y - FloatingPoint.uniformQuantize (2 * lam) y := by
      simpa only [centeredModulo_eq_sub_uniformQuantize hlam.ne'] using h
    refine ⟨⌊x / (2 * lam) + 1 / 2⌋ - ⌊y / (2 * lam) + 1 / 2⌋, ?_⟩
    rw [FloatingPoint.uniformQuantize_apply, FloatingPoint.uniformQuantize_apply] at hsub
    push_cast
    linarith
  · have hx : x = y + (k : ℝ) * (2 * lam) := by linarith
    rw [hx, centeredModulo_add_two_mul_int hlam y k]

end CenteredModulo

/-! ### 2. Discrete Forward Difference Operator -/

section ForwardDifference

/-- Discrete forward difference operator `(Δ f)[n] = f (n + 1) - f n` on sequences
`f : ℕ → α`. -/
def seqFwdDiff {α : Type*} [Sub α] (f : ℕ → α) (n : ℕ) : α := f (n + 1) - f n

/-- Definitional function-level expansion of `PaperLib.UnlimitedSampling.seqFwdDiff`. -/
theorem seqFwdDiff_def {α : Type*} [Sub α] (f : ℕ → α) :
    seqFwdDiff f = fun n ↦ f (n + 1) - f n := by rfl

/-- Pointwise evaluation formula for `PaperLib.UnlimitedSampling.seqFwdDiff`. -/
theorem seqFwdDiff_apply {α : Type*} [Sub α] (f : ℕ → α) (n : ℕ) :
    seqFwdDiff f n = f (n + 1) - f n := by rfl

/-- Forward difference of a constant sequence vanishes. -/
@[simp] theorem seqFwdDiff_const {α : Type*} [AddGroup α] (c : α) (n : ℕ) :
    seqFwdDiff (fun _k : ℕ ↦ c) n = 0 := by
  simp only [seqFwdDiff_apply, sub_self]

/-- Additivity of `seqFwdDiff` on `ℕ → α` for an additive commutative group `α`. -/
theorem seqFwdDiff_add {α : Type*} [AddCommGroup α] (f g : ℕ → α) (n : ℕ) :
    seqFwdDiff (f + g) n = seqFwdDiff f n + seqFwdDiff g n := by
  simp only [seqFwdDiff_apply, Pi.add_apply]
  exact add_sub_add_comm (f (n + 1)) (g (n + 1)) (f n) (g n)

/-- Subtraction compatibility of `seqFwdDiff` on `ℕ → α`. -/
theorem seqFwdDiff_sub {α : Type*} [AddCommGroup α] (f g : ℕ → α) (n : ℕ) :
    seqFwdDiff (f - g) n = seqFwdDiff f n - seqFwdDiff g n := by
  simp only [seqFwdDiff_apply, Pi.sub_apply]
  exact sub_sub_sub_comm (f (n + 1)) (g (n + 1)) (f n) (g n)

/-- Negation compatibility of `seqFwdDiff` on `ℕ → α`. -/
theorem seqFwdDiff_neg {α : Type*} [AddCommGroup α] (f : ℕ → α) (n : ℕ) :
    seqFwdDiff (-f) n = -seqFwdDiff f n := by
  simp only [seqFwdDiff_apply, Pi.neg_apply]
  abel

/-- Scalar homogeneity of `seqFwdDiff` under a distributive scalar action. -/
theorem seqFwdDiff_smul {R α : Type*} [AddGroup α] [DistribSMul R α]
    (c : R) (f : ℕ → α) (n : ℕ) :
    seqFwdDiff (c • f) n = c • seqFwdDiff f n := by
  simp only [seqFwdDiff_apply, Pi.smul_apply]
  exact (smul_sub c (f (n + 1)) (f n)).symm

/-- Telescoping summation of forward differences over `Finset.range n`:
`∑ k ∈ Finset.range n, seqFwdDiff f k = f n - f 0`. -/
theorem sum_range_seqFwdDiff {α : Type*} [AddCommGroup α] (f : ℕ → α) (n : ℕ) :
    ∑ k ∈ Finset.range n, seqFwdDiff f k = f n - f 0 := by
  simp only [seqFwdDiff_apply]
  exact Finset.sum_range_sub f n

private lemma seqFwdDiff_uniformQuantize_two_mul (lam : ℝ) (g : ℕ → ℝ) (n : ℕ) :
    seqFwdDiff (fun m ↦ FloatingPoint.uniformQuantize (2 * lam) (g m)) n =
      ((⌊g (n + 1) / (2 * lam) + 1 / 2⌋ - ⌊g n / (2 * lam) + 1 / 2⌋ : ℤ) : ℝ) *
        (2 * lam) := by
  simp only [seqFwdDiff_apply, FloatingPoint.uniformQuantize_apply]
  push_cast
  ring

/-- Modular-quantizer decomposition of forward differences: for `lam ≠ 0`,
`seqFwdDiff g n` splits into the forward difference of the `centeredModulo lam` samples plus the
forward difference of the `FloatingPoint.uniformQuantize (2 * lam)` samples. -/
theorem seqFwdDiff_eq_seqFwdDiff_centeredModulo_add_uniformQuantize {lam : ℝ} (hlam : lam ≠ 0)
    (g : ℕ → ℝ) (n : ℕ) :
    seqFwdDiff g n = seqFwdDiff (fun m ↦ centeredModulo lam (g m)) n +
      seqFwdDiff (fun m ↦ FloatingPoint.uniformQuantize (2 * lam) (g m)) n := by
  have hfun : g = (fun m ↦ centeredModulo lam (g m)) +
      (fun m ↦ FloatingPoint.uniformQuantize (2 * lam) (g m)) := by
    ext m
    exact (centeredModulo_add_uniformQuantize hlam (g m)).symm
  conv_lhs => rw [hfun]
  exact seqFwdDiff_add _ _ n

/-- Folding commutation for forward differences: for `0 < lam`,
`centeredModulo lam (seqFwdDiff g n)` equals
`centeredModulo lam (seqFwdDiff (fun m ↦ centeredModulo lam (g m)) n)`. -/
theorem centeredModulo_seqFwdDiff {lam : ℝ} (hlam : 0 < lam) (g : ℕ → ℝ) (n : ℕ) :
    centeredModulo lam (seqFwdDiff g n) =
      centeredModulo lam (seqFwdDiff (fun m ↦ centeredModulo lam (g m)) n) := by
  rw [seqFwdDiff_eq_seqFwdDiff_centeredModulo_add_uniformQuantize hlam.ne' g n,
    seqFwdDiff_uniformQuantize_two_mul, centeredModulo_add_two_mul_int hlam]

end ForwardDifference

/-! ### 3. Co-Irrational Dual-Channel Lattice Injectivity and Residue Recovery -/

section CoIrrationalUnfolding

private lemma coIrrational_lattice_fst_eq {lam₀ lam₁ : ℝ} (h₁ : 0 < lam₁)
    (hirr : Irrational (lam₀ / lam₁)) {k m : ℤ × ℤ}
    (hkm : (k.1 : ℝ) * (2 * lam₀) - (k.2 : ℝ) * (2 * lam₁) =
      (m.1 : ℝ) * (2 * lam₀) - (m.2 : ℝ) * (2 * lam₁)) :
    k.1 = m.1 := by
  have h2 : 2 * lam₁ ≠ 0 := by positivity
  have hcomb : (((-(k.2 - m.2) : ℤ) : ℚ) : ℝ) +
      (((k.1 - m.1 : ℤ) : ℚ) : ℝ) * (lam₀ / lam₁) = 0 := by
    push_cast
    calc -((k.2 : ℝ) - (m.2 : ℝ)) + ((k.1 : ℝ) - (m.1 : ℝ)) * (lam₀ / lam₁)
        = (((k.1 : ℝ) * (2 * lam₀) - (k.2 : ℝ) * (2 * lam₁)) -
            ((m.1 : ℝ) * (2 * lam₀) - (m.2 : ℝ) * (2 * lam₁))) / (2 * lam₁) := by
          field_simp [h2]
          ring
      _ = 0 := by rw [hkm, sub_self, zero_div]
  have h1eq := (hirr.ratCast_add_ratCast_mul_eq_zero_iff.mp hcomb).2
  have hz : (k.1 - m.1 : ℤ) = 0 := by exact_mod_cast h1eq
  omega

/-- Dual-channel lattice injectivity: if `0 < lam₀`, `0 < lam₁`, and `Irrational (lam₀ / lam₁)`,
then the integer lattice homomorphism `(k₀, k₁) ↦ k₀ * (2 * lam₀) - k₁ * (2 * lam₁)` on `ℤ × ℤ`
is injective. -/
theorem coIrrational_lattice_injective {lam₀ lam₁ : ℝ} (h₀ : 0 < lam₀) (h₁ : 0 < lam₁)
    (hirr : Irrational (lam₀ / lam₁)) :
    Function.Injective (fun k : ℤ × ℤ ↦ (k.1 : ℝ) * (2 * lam₀) - (k.2 : ℝ) * (2 * lam₁)) := by
  intro k m hkm
  dsimp only at hkm
  have hk1 : k.1 = m.1 := coIrrational_lattice_fst_eq h₁ hirr hkm
  have hkm' : (k.2 : ℝ) * (2 * lam₁) - (k.1 : ℝ) * (2 * lam₀) =
      (m.2 : ℝ) * (2 * lam₁) - (m.1 : ℝ) * (2 * lam₀) := by linarith
  have hirr' : Irrational (lam₁ / lam₀) := by simpa [inv_div] using hirr.inv
  have hk2 : k.2 = m.2 :=
    coIrrational_lattice_fst_eq (k := (k.2, k.1)) (m := (m.2, m.1)) h₀ hirr' hkm'
  exact Prod.ext hk1 hk2

/-- Pointwise dual-channel recovery: if `0 < lam₀`, `0 < lam₁`, `Irrational (lam₀ / lam₁)`, and
`x, y : ℝ` have identical residues under both `centeredModulo lam₀` and `centeredModulo lam₁`,
then `x = y`. -/
theorem eq_of_centeredModulo_eq_of_irrational {lam₀ lam₁ : ℝ} (h₀ : 0 < lam₀) (h₁ : 0 < lam₁)
    (hirr : Irrational (lam₀ / lam₁)) {x y : ℝ}
    (hm₀ : centeredModulo lam₀ x = centeredModulo lam₀ y)
    (hm₁ : centeredModulo lam₁ x = centeredModulo lam₁ y) : x = y := by
  obtain ⟨k₀, hk₀⟩ := (centeredModulo_eq_iff h₀ x y).mp hm₀
  obtain ⟨k₁, hk₁⟩ := (centeredModulo_eq_iff h₁ x y).mp hm₁
  have hlat : (k₀ : ℝ) * (2 * lam₀) - (k₁ : ℝ) * (2 * lam₁) =
      ((0 : ℤ) : ℝ) * (2 * lam₀) - ((0 : ℤ) : ℝ) * (2 * lam₁) := by
    rw [← hk₀, ← hk₁]
    simp
  have hkpair : (k₀, k₁) = (0, 0) :=
    coIrrational_lattice_injective h₀ h₁ hirr hlat
  have hk0zero : k₀ = 0 := congrArg Prod.fst hkpair
  rw [hk0zero, Int.cast_zero, zero_mul] at hk₀
  exact sub_eq_zero.mp hk₀

/-- Dual-channel forward-difference recovery: if `0 < lam₀`, `0 < lam₁`, and
`Irrational (lam₀ / lam₁)`, then equality of the folded forward differences
`seqFwdDiff (fun m ↦ centeredModulo lam₀ (g₁ m)) n =`
`  seqFwdDiff (fun m ↦ centeredModulo lam₀ (g₂ m)) n`
and
`seqFwdDiff (fun m ↦ centeredModulo lam₁ (g₁ m)) n =`
`  seqFwdDiff (fun m ↦ centeredModulo lam₁ (g₂ m)) n`
forces `seqFwdDiff g₁ n = seqFwdDiff g₂ n`. -/
theorem seqFwdDiff_eq_of_seqFwdDiff_centeredModulo_eq_of_irrational {lam₀ lam₁ : ℝ}
    (h₀ : 0 < lam₀) (h₁ : 0 < lam₁) (hirr : Irrational (lam₀ / lam₁))
    {g₁ g₂ : ℕ → ℝ} {n : ℕ}
    (hd₀ : seqFwdDiff (fun m ↦ centeredModulo lam₀ (g₁ m)) n =
      seqFwdDiff (fun m ↦ centeredModulo lam₀ (g₂ m)) n)
    (hd₁ : seqFwdDiff (fun m ↦ centeredModulo lam₁ (g₁ m)) n =
      seqFwdDiff (fun m ↦ centeredModulo lam₁ (g₂ m)) n) :
    seqFwdDiff g₁ n = seqFwdDiff g₂ n := by
  have hm₀ : centeredModulo lam₀ (seqFwdDiff g₁ n) =
      centeredModulo lam₀ (seqFwdDiff g₂ n) := by
    rw [centeredModulo_seqFwdDiff h₀ g₁ n, centeredModulo_seqFwdDiff h₀ g₂ n, hd₀]
  have hm₁ : centeredModulo lam₁ (seqFwdDiff g₁ n) =
      centeredModulo lam₁ (seqFwdDiff g₂ n) := by
    rw [centeredModulo_seqFwdDiff h₁ g₁ n, centeredModulo_seqFwdDiff h₁ g₂ n, hd₁]
  exact eq_of_centeredModulo_eq_of_irrational h₀ h₁ hirr hm₀ hm₁

/-- Co-irrational lattice unfolding map selecting the unique integer pair `(k₀, k₁) : ℤ × ℤ`
satisfying `d = k₀ * (2 * lam₀) - k₁ * (2 * lam₁)` via `Classical.epsilon`. -/
noncomputable def unfoldCoIrrationalDiff (lam₀ lam₁ d : ℝ) : ℤ × ℤ :=
  Classical.epsilon fun k : ℤ × ℤ ↦ d = (k.1 : ℝ) * (2 * lam₀) - (k.2 : ℝ) * (2 * lam₁)

/-- Definitional expansion of `PaperLib.UnlimitedSampling.unfoldCoIrrationalDiff`. -/
theorem unfoldCoIrrationalDiff_def (lam₀ lam₁ d : ℝ) :
    unfoldCoIrrationalDiff lam₀ lam₁ d =
      Classical.epsilon fun k : ℤ × ℤ ↦ d = (k.1 : ℝ) * (2 * lam₀) - (k.2 : ℝ) * (2 * lam₁) := by
  rfl

/-- Exact recovery specification for `unfoldCoIrrationalDiff`: whenever `0 < lam₀`, `0 < lam₁`,
`Irrational (lam₀ / lam₁)`, and `d = k₀ * (2 * lam₀) - k₁ * (2 * lam₁)`,
`unfoldCoIrrationalDiff lam₀ lam₁ d = (k₀, k₁)`. -/
theorem unfoldCoIrrationalDiff_spec {lam₀ lam₁ d : ℝ} (h₀ : 0 < lam₀) (h₁ : 0 < lam₁)
    (hirr : Irrational (lam₀ / lam₁)) {k₀ k₁ : ℤ}
    (hd : d = (k₀ : ℝ) * (2 * lam₀) - (k₁ : ℝ) * (2 * lam₁)) :
    unfoldCoIrrationalDiff lam₀ lam₁ d = (k₀, k₁) := by
  have hex : ∃ k : ℤ × ℤ, d = (k.1 : ℝ) * (2 * lam₀) - (k.2 : ℝ) * (2 * lam₁) :=
    ⟨(k₀, k₁), hd⟩
  have hspec := Classical.epsilon_spec hex
  exact coIrrational_lattice_injective h₀ h₁ hirr (hspec.symm.trans hd)

/-- Simp evaluation of `unfoldCoIrrationalDiff` on explicit lattice combinations. -/
@[simp] theorem unfoldCoIrrationalDiff_pair {lam₀ lam₁ : ℝ} (h₀ : 0 < lam₀) (h₁ : 0 < lam₁)
    (hirr : Irrational (lam₀ / lam₁)) (k₀ k₁ : ℤ) :
    unfoldCoIrrationalDiff lam₀ lam₁ ((k₀ : ℝ) * (2 * lam₀) - (k₁ : ℝ) * (2 * lam₁)) =
      (k₀, k₁) :=
  unfoldCoIrrationalDiff_spec h₀ h₁ hirr rfl

/-- Explicit constructive unfolding formula expressing `seqFwdDiff g n` solely in terms of the two
folded forward-difference channels `centeredModulo lam₀ ∘ g` and `centeredModulo lam₁ ∘ g` via
`unfoldCoIrrationalDiff`. -/
theorem seqFwdDiff_eq_add_unfoldCoIrrationalDiff {lam₀ lam₁ : ℝ} (h₀ : 0 < lam₀) (h₁ : 0 < lam₁)
    (hirr : Irrational (lam₀ / lam₁)) (g : ℕ → ℝ) (n : ℕ) :
    seqFwdDiff g n = seqFwdDiff (fun m ↦ centeredModulo lam₀ (g m)) n +
      ((unfoldCoIrrationalDiff lam₀ lam₁
        (seqFwdDiff (fun m ↦ centeredModulo lam₁ (g m)) n -
          seqFwdDiff (fun m ↦ centeredModulo lam₀ (g m)) n)).1 : ℝ) * (2 * lam₀) := by
  let q₀ : ℤ := ⌊g (n + 1) / (2 * lam₀) + 1 / 2⌋ - ⌊g n / (2 * lam₀) + 1 / 2⌋
  let q₁ : ℤ := ⌊g (n + 1) / (2 * lam₁) + 1 / 2⌋ - ⌊g n / (2 * lam₁) + 1 / 2⌋
  have hq₀ : seqFwdDiff g n =
      seqFwdDiff (fun m ↦ centeredModulo lam₀ (g m)) n + (q₀ : ℝ) * (2 * lam₀) := by
    rw [seqFwdDiff_eq_seqFwdDiff_centeredModulo_add_uniformQuantize h₀.ne' g n,
      seqFwdDiff_uniformQuantize_two_mul]
  have hq₁ : seqFwdDiff g n =
      seqFwdDiff (fun m ↦ centeredModulo lam₁ (g m)) n + (q₁ : ℝ) * (2 * lam₁) := by
    rw [seqFwdDiff_eq_seqFwdDiff_centeredModulo_add_uniformQuantize h₁.ne' g n,
      seqFwdDiff_uniformQuantize_two_mul]
  have hdiff : seqFwdDiff (fun m ↦ centeredModulo lam₁ (g m)) n -
      seqFwdDiff (fun m ↦ centeredModulo lam₀ (g m)) n =
      (q₀ : ℝ) * (2 * lam₀) - (q₁ : ℝ) * (2 * lam₁) := by
    linarith
  rw [unfoldCoIrrationalDiff_spec h₀ h₁ hirr hdiff]
  exact hq₀

end CoIrrationalUnfolding

/-! ### 4. Concrete Witnesses and Rational-Ratio Sharpness Counterexamples -/

section ConcreteWitnesses

/-- Concrete evaluation witness: `centeredModulo 1 (5 / 2) = 1 / 2`. -/
theorem centeredModulo_one_five_halves : centeredModulo 1 (5 / 2) = 1 / 2 := by
  rw [centeredModulo_apply]
  have harg : (5 / 2 : ℝ) / (2 * 1) + 1 / 2 = (1 : ℤ) + 3 / 4 := by norm_num
  rw [harg, Int.fract_intCast_add,
    Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩]
  norm_num

/-- Concrete co-irrational witness: since `1 / √3` is irrational, the lattice map on `ℤ × ℤ`
with thresholds `lam₀ = 1` and `lam₁ = √3` is injective. -/
theorem coIrrational_lattice_injective_one_sqrt_three :
    Function.Injective (fun k : ℤ × ℤ ↦ (k.1 : ℝ) * (2 * 1) - (k.2 : ℝ) * (2 * √3)) := by
  have hsqrt : 0 < √3 := Real.sqrt_pos.mpr (by norm_num)
  have hirr : Irrational (1 / √3) := by
    rw [one_div]
    exact Real.irrational_sqrt_three.inv
  exact coIrrational_lattice_injective zero_lt_one hsqrt hirr

/-- Rational-ratio sharpness counterexample: whenever `0 < lam₀` and `0 < lam₁` satisfy
`¬ Irrational (lam₀ / lam₁)`, the dual-channel lattice map on `ℤ × ℤ` fails to be injective. -/
theorem not_coIrrational_lattice_injective_rat {lam₀ lam₁ : ℝ} (h₀ : 0 < lam₀)
    (h₁ : 0 < lam₁) (hrat : ¬ Irrational (lam₀ / lam₁)) :
    ¬ Function.Injective (fun k : ℤ × ℤ ↦ (k.1 : ℝ) * (2 * lam₀) - (k.2 : ℝ) * (2 * lam₁)) := by
  intro hinj
  obtain ⟨q, hq⟩ := exists_rat_of_not_irrational hrat
  have hlam0 : lam₀ = (q : ℝ) * lam₁ := (div_eq_iff h₁.ne').mp hq
  have hq_ne : (q : ℝ) ≠ 0 := fun h0 ↦ h₀.ne' (by rw [hlam0, h0, zero_mul])
  let r : ℚ := q⁻¹
  have hr_pos : (0 : ℝ) < (r.den : ℝ) := Nat.cast_pos.mpr r.pos
  have hr_mul : ((r.num : ℝ) / (r.den : ℝ)) * lam₀ = lam₁ := by
    rw [← Rat.cast_def, show (r : ℝ) = (q : ℝ)⁻¹ by simp [r], hlam0, inv_mul_cancel_left₀ hq_ne]
  have hzero : (r.num : ℝ) * (2 * lam₀) - ((r.den : ℤ) : ℝ) * (2 * lam₁) =
      ((0 : ℤ) : ℝ) * (2 * lam₀) - ((0 : ℤ) : ℝ) * (2 * lam₁) := by
    rw [← hr_mul]
    simp only [Int.cast_natCast, Int.cast_zero, zero_mul, sub_zero]
    field_simp [hr_pos.ne']
    ring
  have hpair : (r.num, (r.den : ℤ)) = (0, 0) := hinj hzero
  have hden0 : r.den = 0 := Int.ofNat.inj (congrArg Prod.snd hpair)
  exact r.pos.ne' hden0

/-- Exact characterization of dual-channel lattice injectivity for positive thresholds `0 < lam₀`,
`0 < lam₁`: injectivity holds if and only if `Irrational (lam₀ / lam₁)`. -/
theorem coIrrational_lattice_injective_iff {lam₀ lam₁ : ℝ} (h₀ : 0 < lam₀) (h₁ : 0 < lam₁) :
    Function.Injective (fun k : ℤ × ℤ ↦ (k.1 : ℝ) * (2 * lam₀) - (k.2 : ℝ) * (2 * lam₁)) ↔
      Irrational (lam₀ / lam₁) := by
  refine ⟨fun hinj ↦ ?_, coIrrational_lattice_injective h₀ h₁⟩
  by_contra hrat
  exact not_coIrrational_lattice_injective_rat h₀ h₁ hrat hinj

/-- Concrete rational sharpness witness: at `lam₀ = 1` and `lam₁ = 2`, the lattice map fails to
be injective. -/
theorem not_coIrrational_lattice_injective_one_two :
    ¬ Function.Injective (fun k : ℤ × ℤ ↦ (k.1 : ℝ) * (2 * 1) - (k.2 : ℝ) * (2 * 2)) := by
  have hrat : ¬ Irrational ((1 : ℝ) / 2) := by
    rw [show (1 : ℝ) / 2 = ((1 / 2 : ℚ) : ℝ) by norm_num]
    exact Rat.not_irrational (1 / 2)
  exact not_coIrrational_lattice_injective_rat zero_lt_one zero_lt_two hrat

/-- Sharpness of `lam ≠ 0` in `centeredModulo_eq_sub_uniformQuantize`: at `lam = 0` and `x = 1`,
`centeredModulo 0 1 ≠ 1 - FloatingPoint.uniformQuantize (2 * 0) 1`. -/
theorem exists_centeredModulo_zero_ne_sub_uniformQuantize :
    ∃ x : ℝ, centeredModulo 0 x ≠ x - FloatingPoint.uniformQuantize (2 * 0) x := by
  refine ⟨1, ?_⟩
  rw [centeredModulo_zero_left, mul_zero, FloatingPoint.uniformQuantize_zero_step]
  norm_num

end ConcreteWitnesses

end PaperLib.UnlimitedSampling

end
