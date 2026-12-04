module

public import PaperLib.Probability.Malliavin.Rademacher.Divergence
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Constructions.Cylinders

/-!
# Discrete Rademacher Malliavin Calculus: Walsh–Rademacher Chaos Basis

Orthonormal Walsh–Rademacher chaos basis `W_S(x) = ∏ k ∈ S, Y_k(x)` on the discrete Rademacher
sequence space `(ℕ → ℝ, rademacherSeqLaw p)`, discrete Malliavin gradient and inverse
Ornstein–Uhlenbeck action on Walsh characters, `L²` completeness of the Walsh–Rademacher system,
and density of the discrete Malliavin–Sobolev domain `𝔻^{1,2}` in `L²(rademacherSeqLaw p)`.

## Main definitions

* `PaperLib.ProbabilityTheory.rademacherWalsh`: Walsh–Rademacher chaos character
  `W_S(x) = ∏ k ∈ S, Y_k(x)` indexed by finite subsets `S : Finset ℕ`.

## Main results

* `PaperLib.ProbabilityTheory.integral_rademacherWalsh_eq_zero`,
  `PaperLib.ProbabilityTheory.integral_rademacherWalsh_mul_rademacherWalsh`: centering and `L²`
  orthonormality of the Walsh–Rademacher characters.
* `PaperLib.ProbabilityTheory.rademacherGrad_rademacherWalsh`,
  `PaperLib.ProbabilityTheory.integral_rademacherWalsh_mul_rademacherGrad`,
  `PaperLib.ProbabilityTheory.integral_rademacherWalsh_mul_neg_rademacherPseudoInvOU`,
  `PaperLib.ProbabilityTheory.integral_rademacherWalsh_mul_neg_rademacherGrad_pseudoInvOU`,
  `PaperLib.ProbabilityTheory.integral_rademacherWalsh_mul_rademacherGrad2_neg_pseudoInvOU`:
  discrete gradient action, integration by parts, and spectral multiplier identities for `-L⁻¹`,
  `-D_k L⁻¹`, and `D_l(-D_k L⁻¹)` against Walsh characters.
* `PaperLib.ProbabilityTheory.ae_eq_zero_of_forall_integral_rademacherWalsh_mul_eq_zero`,
  `PaperLib.ProbabilityTheory.ae_eq_of_forall_integral_rademacherWalsh_mul_eq`,
  `PaperLib.ProbabilityTheory.sqrt_integral_sq_le_of_forall_sobolev_abs_integral_mul_le`: `L²`
  completeness of the Walsh–Rademacher system and `L²` norm bound by duality against
  `InRademacherSobolev p`.

## References

* P. Eichelsbacher, B. Rednoß, C. Thäle, and G. Zheng, *A simplified second-order Gaussian
  Poincaré inequality in discrete setting with applications*, Ann. Inst. H. Poincaré Probab. Stat.
  59(1), 271–302 (2023).
* N. Privault, *Stochastic Analysis in Discrete and Continuous Settings*, Lecture Notes in
  Mathematics 1982, Springer (2009).
-/

public section

noncomputable section

open Filter Finset Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Walsh–Rademacher Chaos Basis -/

/-- Walsh–Rademacher chaos character `W_S(x) = ∏ k ∈ S, Y_k(x)` indexed by `S : Finset ℕ`. -/
def rademacherWalsh (p : ℕ → ℝ) (S : Finset ℕ) (x : ℕ → ℝ) : ℝ :=
  ∏ k ∈ S, rademacherStdCoord p k x

/-- Definitional expansion of `PaperLib.ProbabilityTheory.rademacherWalsh`. -/
theorem rademacherWalsh_def (p : ℕ → ℝ) (S : Finset ℕ) :
    rademacherWalsh p S = fun x ↦ ∏ k ∈ S, rademacherStdCoord p k x := by rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.rademacherWalsh`. -/
@[simp, grind =]
theorem rademacherWalsh_apply (p : ℕ → ℝ) (S : Finset ℕ) (x : ℕ → ℝ) :
    rademacherWalsh p S x = ∏ k ∈ S, rademacherStdCoord p k x := by rfl

/-- The empty Walsh–Rademacher character is identically `1`. -/
theorem rademacherWalsh_empty (p : ℕ → ℝ) (x : ℕ → ℝ) :
    rademacherWalsh p ∅ x = 1 := by
  simp [rademacherWalsh_apply]

/-- The singleton Walsh–Rademacher character `{k}` coincides with `rademacherStdCoord p k`. -/
theorem rademacherWalsh_singleton (p : ℕ → ℝ) (k : ℕ) (x : ℕ → ℝ) :
    rademacherWalsh p {k} x = rademacherStdCoord p k x := by
  simp [rademacherWalsh_apply]

/-- Insertion formula `W_{insert k S}(x) = Y_k(x) * W_S(x)` for `k ∉ S`. -/
theorem rademacherWalsh_insert (p : ℕ → ℝ) {k : ℕ} {S : Finset ℕ} (hk : k ∉ S) (x : ℕ → ℝ) :
    rademacherWalsh p (insert k S) x = rademacherStdCoord p k x * rademacherWalsh p S x := by
  simp only [rademacherWalsh_apply, Finset.prod_insert hk]

/-- Updating a coordinate `k ∉ S` leaves `rademacherWalsh p S` unchanged. -/
theorem rademacherWalsh_update_of_notMem (p : ℕ → ℝ) {k : ℕ} {S : Finset ℕ} (hk : k ∉ S)
    (x : ℕ → ℝ) (c : ℝ) :
    rademacherWalsh p S (Function.update x k c) = rademacherWalsh p S x := by
  simp only [rademacherWalsh_apply]
  exact Finset.prod_congr rfl fun j hj ↦
    rademacherStdCoord_update_ne p (fun h : j = k ↦ hk (h ▸ hj)) x c

/-- Every Walsh–Rademacher character `rademacherWalsh p S` is measurable. -/
@[fun_prop]
theorem measurable_rademacherWalsh (p : ℕ → ℝ) (S : Finset ℕ) :
    Measurable (rademacherWalsh p S) := by
  rw [rademacherWalsh_def]
  exact Finset.measurable_prod S fun k _ ↦ measurable_rademacherStdCoord p k

/-- Every Walsh–Rademacher character lies in `L^q(rademacherSeqLaw p)` for every `q : ℝ≥0∞`. -/
theorem memLp_rademacherWalsh {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Icc 0 1) (S : Finset ℕ)
    (q : ℝ≥0∞) : MemLp (rademacherWalsh p S) q (rademacherSeqLaw p) := by
  have _ := isProbabilityMeasure_rademacherSeqMeasure hp
  let M : ℕ → ℝ := fun k ↦ (1 + |p k| + |1 - p k|) / |2 * Real.sqrt ((1 - p k) * p k)|
  refine MemLp.of_bound (measurable_rademacherWalsh p S).aestronglyMeasurable (∏ k ∈ S, M k) ?_
  have hall : ∀ᵐ x ∂(rademacherSeqLaw p), ∀ k : ℕ, x k = 1 ∨ x k = -1 :=
    ae_all_iff.mpr fun k ↦ ae_coord_eq_one_or_neg_one_rademacherSeqMeasure hp k
  filter_upwards [hall] with x hx
  rw [Real.norm_eq_abs, rademacherWalsh_apply, Finset.abs_prod]
  gcongr with k _
  rw [rademacherStdCoord_apply, abs_div]
  refine div_le_div_of_nonneg_right ?_ (abs_nonneg _)
  have hx1 : |x k| = 1 := by rcases hx k with h | h <;> simp [h]
  calc |x k - p k + (1 - p k)|
      ≤ |x k - p k| + |1 - p k| := abs_add_le _ _
    _ ≤ |x k| + |p k| + |1 - p k| := by gcongr; exact abs_sub _ _
    _ = 1 + |p k| + |1 - p k| := by rw [hx1]

/-- Every Walsh–Rademacher character belongs to the Malliavin–Sobolev domain `𝔻^{1,2}`. -/
theorem inRademacherSobolev_rademacherWalsh {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Ioo 0 1)
    (S : Finset ℕ) : InRademacherSobolev p (rademacherWalsh p S) := by
  have hpIcc : ∀ i, p i ∈ Set.Icc 0 1 := fun i ↦ ⟨(hp i).1.le, (hp i).2.le⟩
  refine (inRademacherSobolev_iff p (rademacherWalsh p S)).mpr
    ⟨memLp_rademacherWalsh hpIcc S 2, summable_of_ne_finset_zero (s := S) fun k hk ↦ ?_⟩
  have hzero : (fun x ↦ (rademacherGrad p k (rademacherWalsh p S) x) ^ 2) = 0 := by
    ext x
    simp only [Pi.zero_apply, rademacherGrad_apply, rademacherFlipPos_apply,
      rademacherFlipNeg_apply, rademacherWalsh_update_of_notMem p hk, sub_self, mul_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  rw [hzero]; simp

/-! ### 2. Coordinate Helpers, Orthonormality, and Malliavin Identities -/

private lemma rademacherStdCoord_update_one {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Ioo 0 1) (k : ℕ)
    (x : ℕ → ℝ) :
    rademacherStdCoord p k (Function.update x k 1) = (1 - p k) / Real.sqrt (p k * (1 - p k)) := by
  rw [rademacherStdCoord_apply, Function.update_self, mul_comm (1 - p k) (p k)]
  have hne : Real.sqrt (p k * (1 - p k)) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos (hp k).1 (sub_pos.mpr (hp k).2))).ne'
  field_simp [hne]; ring

private lemma rademacherStdCoord_update_neg_one {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Ioo 0 1) (k : ℕ)
    (x : ℕ → ℝ) :
    rademacherStdCoord p k (Function.update x k (-1)) = -p k / Real.sqrt (p k * (1 - p k)) := by
  rw [rademacherStdCoord_apply, Function.update_self, mul_comm (1 - p k) (p k)]
  have hne : Real.sqrt (p k * (1 - p k)) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos (hp k).1 (sub_pos.mpr (hp k).2))).ne'
  field_simp [hne]; ring

private lemma rademacherWalsh_update_of_mem (p : ℕ → ℝ) {k : ℕ} {S : Finset ℕ} (hk : k ∈ S)
    (x : ℕ → ℝ) (c : ℝ) :
    rademacherWalsh p S (Function.update x k c) =
      rademacherStdCoord p k (Function.update x k c) * rademacherWalsh p (S.erase k) x := by
  conv_lhs => rw [← Finset.insert_erase hk]
  rw [rademacherWalsh_insert p (Finset.notMem_erase k S),
    rademacherWalsh_update_of_notMem p (Finset.notMem_erase k S)]

private lemma integral_rademacherStdCoord_mul_of_update_inv {p : ℕ → ℝ}
    (hp : ∀ i, p i ∈ Set.Ioo 0 1) (k : ℕ) {g : (ℕ → ℝ) → ℝ}
    (hint : Integrable (fun x ↦ rademacherStdCoord p k x * g x) (rademacherSeqLaw p))
    (hinv : ∀ x c, g (Function.update x k c) = g x) :
    ∫ x, rademacherStdCoord p k x * g x ∂(rademacherSeqLaw p) = 0 := by
  have hpIcc : ∀ i, p i ∈ Set.Icc 0 1 := fun i ↦ ⟨(hp i).1.le, (hp i).2.le⟩
  rw [integral_rademacherSeqMeasure_eq_add_update hpIcc k hint]
  simp_rw [hinv, rademacherStdCoord_update_one hp k, rademacherStdCoord_update_neg_one hp k,
    integral_const_mul]
  have hne : Real.sqrt (p k * (1 - p k)) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos (hp k).1 (sub_pos.mpr (hp k).2))).ne'
  have h0 : p k * ((1 - p k) / Real.sqrt (p k * (1 - p k))) +
      (1 - p k) * (-p k / Real.sqrt (p k * (1 - p k))) = 0 := by field_simp [hne]; ring
  calc p k * (((1 - p k) / Real.sqrt (p k * (1 - p k))) * ∫ x, g x ∂(rademacherSeqLaw p)) +
        (1 - p k) * ((-p k / Real.sqrt (p k * (1 - p k))) * ∫ x, g x ∂(rademacherSeqLaw p))
      = (p k * ((1 - p k) / Real.sqrt (p k * (1 - p k))) +
          (1 - p k) * (-p k / Real.sqrt (p k * (1 - p k)))) *
          ∫ x, g x ∂(rademacherSeqLaw p) := by ring
    _ = 0 := by rw [h0, zero_mul]

/-- Every non-empty Walsh–Rademacher character has mean zero under `rademacherSeqLaw p`. -/
theorem integral_rademacherWalsh_eq_zero {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Ioo 0 1)
    {S : Finset ℕ} (hS : S.Nonempty) :
    ∫ x, rademacherWalsh p S x ∂(rademacherSeqLaw p) = 0 := by
  have hpIcc : ∀ i, p i ∈ Set.Icc 0 1 := fun i ↦ ⟨(hp i).1.le, (hp i).2.le⟩
  rcases hS with ⟨k, hk⟩
  have heq : rademacherWalsh p S = fun x ↦
      rademacherStdCoord p k x * rademacherWalsh p (S.erase k) x := by
    ext x; conv_lhs => rw [← Finset.insert_erase hk]
    exact rademacherWalsh_insert p (Finset.notMem_erase k S) x
  rw [heq]
  exact integral_rademacherStdCoord_mul_of_update_inv hp k
    ((memLp_rademacherStdCoord hpIcc k 2).integrable_mul
      (memLp_rademacherWalsh hpIcc (S.erase k) 2))
    fun x c ↦ rademacherWalsh_update_of_notMem p (Finset.notMem_erase k S) x c

private lemma integral_rademacherWalsh_sq_eq_one {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Ioo 0 1)
    (S : Finset ℕ) :
    ∫ x, rademacherWalsh p S x * rademacherWalsh p S x ∂(rademacherSeqLaw p) = 1 := by
  have hpIcc : ∀ i, p i ∈ Set.Icc 0 1 := fun i ↦ ⟨(hp i).1.le, (hp i).2.le⟩
  have _ := isProbabilityMeasure_rademacherSeqMeasure hpIcc
  induction S using Finset.induction_on with
  | empty => simp [rademacherWalsh_apply, probReal_univ]
  | insert k S hk ih =>
    have hint : Integrable (fun x ↦ rademacherWalsh p (insert k S) x *
        rademacherWalsh p (insert k S) x) (rademacherSeqLaw p) :=
      (memLp_rademacherWalsh hpIcc (insert k S) 2).integrable_mul
        (memLp_rademacherWalsh hpIcc (insert k S) 2)
    rw [integral_rademacherSeqMeasure_eq_add_update hpIcc k hint]
    have hdecomp (c : ℝ) (x : ℕ → ℝ) :
        rademacherWalsh p (insert k S) (Function.update x k c) *
          rademacherWalsh p (insert k S) (Function.update x k c) =
        (rademacherStdCoord p k (Function.update x k c)) ^ 2 *
          (rademacherWalsh p S x * rademacherWalsh p S x) := by
      rw [rademacherWalsh_insert p hk, rademacherWalsh_update_of_notMem p hk]; ring
    simp_rw [hdecomp, rademacherStdCoord_update_one hp k, rademacherStdCoord_update_neg_one hp k,
      integral_const_mul, ih, mul_one]
    have hpos : 0 < p k * (1 - p k) := mul_pos (hp k).1 (sub_pos.mpr (hp k).2)
    have hsq : Real.sqrt (p k * (1 - p k)) ^ 2 = p k * (1 - p k) := Real.sq_sqrt hpos.le
    have hne : Real.sqrt (p k * (1 - p k)) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    field_simp [hne]; rw [hsq]; ring

private lemma integral_rademacherWalsh_mul_eq_zero_of_mem_notMem {p : ℕ → ℝ}
    (hp : ∀ i, p i ∈ Set.Ioo 0 1) {S T : Finset ℕ} {k : ℕ} (hkS : k ∈ S) (hkT : k ∉ T) :
    ∫ x, rademacherWalsh p S x * rademacherWalsh p T x ∂(rademacherSeqLaw p) = 0 := by
  have hpIcc : ∀ i, p i ∈ Set.Icc 0 1 := fun i ↦ ⟨(hp i).1.le, (hp i).2.le⟩
  have heq : (fun x ↦ rademacherWalsh p S x * rademacherWalsh p T x) =
      fun x ↦ rademacherStdCoord p k x *
        (rademacherWalsh p (S.erase k) x * rademacherWalsh p T x) := by
    ext x; conv_lhs => rw [← Finset.insert_erase hkS]
    rw [rademacherWalsh_insert p (Finset.notMem_erase k S), mul_assoc]
  rw [heq]
  have hint : Integrable (fun x ↦ rademacherStdCoord p k x *
      (rademacherWalsh p (S.erase k) x * rademacherWalsh p T x)) (rademacherSeqLaw p) := by
    rw [← heq]
    exact (memLp_rademacherWalsh hpIcc S 2).integrable_mul (memLp_rademacherWalsh hpIcc T 2)
  exact integral_rademacherStdCoord_mul_of_update_inv hp k hint fun x c ↦ by
    rw [rademacherWalsh_update_of_notMem p (Finset.notMem_erase k S),
      rademacherWalsh_update_of_notMem p hkT]

/-- Orthonormality of the Walsh–Rademacher chaos characters in `L²(rademacherSeqLaw p)`. -/
theorem integral_rademacherWalsh_mul_rademacherWalsh {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Ioo 0 1)
    (S T : Finset ℕ) :
    ∫ x, rademacherWalsh p S x * rademacherWalsh p T x ∂(rademacherSeqLaw p) =
      if S = T then 1 else 0 := by
  by_cases hST : S = T
  · subst hST; simp only [↓reduceIte]; exact integral_rademacherWalsh_sq_eq_one hp S
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hST h).elim)]
    have hdiff : ∃ k, (k ∈ S ∧ k ∉ T) ∨ (k ∈ T ∧ k ∉ S) := by
      by_contra hall
      push Not at hall
      exact hST (Finset.ext fun k ↦ ⟨(hall k).1, (hall k).2⟩)
    rcases hdiff with ⟨k, ⟨hkS, hkT⟩ | ⟨hkT, hkS⟩⟩
    · exact integral_rademacherWalsh_mul_eq_zero_of_mem_notMem hp hkS hkT
    · simp_rw [mul_comm (rademacherWalsh p S _) (rademacherWalsh p T _)]
      exact integral_rademacherWalsh_mul_eq_zero_of_mem_notMem hp hkT hkS

/-- Action of the discrete gradient `D_k` on a Walsh–Rademacher character:
`D_k W_S = W_{S \ {k}}` if `k ∈ S`, and `0` otherwise. -/
theorem rademacherGrad_rademacherWalsh {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Ioo 0 1)
    (k : ℕ) (S : Finset ℕ) (x : ℕ → ℝ) :
    rademacherGrad p k (rademacherWalsh p S) x =
      if k ∈ S then rademacherWalsh p (S.erase k) x else 0 := by
  by_cases hk : k ∈ S
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h hk).elim), rademacherGrad_apply, rademacherFlipPos_apply,
      rademacherFlipNeg_apply, rademacherWalsh_update_of_mem p hk,
      rademacherWalsh_update_of_mem p hk, rademacherStdCoord_update_one hp k,
      rademacherStdCoord_update_neg_one hp k, ← sub_mul, ← mul_assoc]
    have hne : Real.sqrt (p k * (1 - p k)) ≠ 0 :=
      (Real.sqrt_pos.mpr (mul_pos (hp k).1 (sub_pos.mpr (hp k).2))).ne'
    have h1 : Real.sqrt (p k * (1 - p k)) *
        ((1 - p k) / Real.sqrt (p k * (1 - p k)) - -p k / Real.sqrt (p k * (1 - p k))) = 1 := by
      field_simp [hne]; ring
    rw [h1, one_mul]
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hk h).elim), rademacherGrad_apply, rademacherFlipPos_apply,
      rademacherFlipNeg_apply, rademacherWalsh_update_of_notMem p hk,
      rademacherWalsh_update_of_notMem p hk, sub_self, mul_zero]

/-- Integration by parts pairing a Walsh–Rademacher character with a discrete gradient `D_k H`. -/
theorem integral_rademacherWalsh_mul_rademacherGrad {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Ioo 0 1)
    (k : ℕ) (S : Finset ℕ) {H : (ℕ → ℝ) → ℝ} (hH : MemLp H 2 (rademacherSeqLaw p)) :
    ∫ x, rademacherWalsh p S x * rademacherGrad p k H x ∂(rademacherSeqLaw p) =
      if k ∈ S then 0 else ∫ x, rademacherWalsh p (insert k S) x * H x ∂(rademacherSeqLaw p) := by
  have hpIcc : ∀ i, p i ∈ Set.Icc 0 1 := fun i ↦ ⟨(hp i).1.le, (hp i).2.le⟩
  have _ := isProbabilityMeasure_rademacherSeqMeasure hpIcc
  by_cases hk : k ∈ S
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h hk).elim)]
    have heq : (fun x ↦ rademacherWalsh p S x * rademacherGrad p k H x) =
        fun x ↦ rademacherStdCoord p k x *
          (rademacherWalsh p (S.erase k) x * rademacherGrad p k H x) := by
      ext x; conv_lhs => rw [← Finset.insert_erase hk]
      rw [rademacherWalsh_insert p (Finset.notMem_erase k S), mul_assoc]
    rw [heq]
    have hint : Integrable (fun x ↦ rademacherStdCoord p k x *
        (rademacherWalsh p (S.erase k) x * rademacherGrad p k H x)) (rademacherSeqLaw p) := by
      rw [← heq]
      exact (memLp_rademacherWalsh hpIcc S 2).integrable_mul (memLp_rademacherGrad hp k hH)
    exact integral_rademacherStdCoord_mul_of_update_inv hp k hint fun x c ↦ by
      rw [rademacherWalsh_update_of_notMem p (Finset.notMem_erase k S), rademacherGrad_update_self]
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hk h).elim)]
    have hintR : Integrable (fun x ↦ rademacherWalsh p (insert k S) x * H x)
        (rademacherSeqLaw p) :=
      (memLp_rademacherWalsh hpIcc (insert k S) 2).integrable_mul hH
    rw [integral_rademacherSeqMeasure_eq_add_update hpIcc k hintR]
    have hdecomp (c : ℝ) (x : ℕ → ℝ) :
        rademacherWalsh p (insert k S) (Function.update x k c) * H (Function.update x k c) =
        rademacherStdCoord p k (Function.update x k c) *
          (rademacherWalsh p S x * H (Function.update x k c)) := by
      rw [rademacherWalsh_insert p hk, rademacherWalsh_update_of_notMem p hk, mul_assoc]
    have hpos : 0 < p k * (1 - p k) := mul_pos (hp k).1 (sub_pos.mpr (hp k).2)
    have hsq : Real.sqrt (p k * (1 - p k)) ^ 2 = p k * (1 - p k) := Real.sq_sqrt hpos.le
    have hne : Real.sqrt (p k * (1 - p k)) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have hpw : p k * ((1 - p k) / Real.sqrt (p k * (1 - p k))) = Real.sqrt (p k * (1 - p k)) := by
      field_simp [hne]; linarith
    have hnw : (1 - p k) * (-p k / Real.sqrt (p k * (1 - p k))) =
        -Real.sqrt (p k * (1 - p k)) := by field_simp [hne]; linarith
    simp_rw [hdecomp, rademacherStdCoord_update_one hp k, rademacherStdCoord_update_neg_one hp k,
      integral_const_mul, ← mul_assoc, hpw, hnw]
    have hi1 : Integrable (fun x ↦ rademacherWalsh p S x * rademacherFlipPos k H x)
        (rademacherSeqLaw p) :=
      (memLp_rademacherWalsh hpIcc S 2).integrable_mul (memLp_rademacherFlipPos hp k hH)
    have hi2 : Integrable (fun x ↦ rademacherWalsh p S x * rademacherFlipNeg k H x)
        (rademacherSeqLaw p) :=
      (memLp_rademacherWalsh hpIcc S 2).integrable_mul (memLp_rademacherFlipNeg hp k hH)
    simp only [← rademacherFlipPos_apply, ← rademacherFlipNeg_apply]
    rw [neg_mul, ← sub_eq_add_neg, ← mul_sub, ← integral_sub hi1 hi2, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [rademacherGrad_apply]; ring

/-- Spectral multiplier identity for `-L⁻¹` on non-empty Walsh–Rademacher chaos characters:
`∫ W_T (-L⁻¹ F) ∂μ = |T|⁻¹ ∫ W_T F ∂μ`. -/
theorem integral_rademacherWalsh_mul_neg_rademacherPseudoInvOU {p : ℕ → ℝ}
    (hp : ∀ i, p i ∈ Set.Ioo 0 1) {F : (ℕ → ℝ) → ℝ} (hF : MemLp F 2 (rademacherSeqLaw p))
    (hmean : ∫ x, F x ∂(rademacherSeqLaw p) = 0) {T : Finset ℕ} (hT : T.Nonempty) :
    ∫ x, rademacherWalsh p T x * (-rademacherPseudoInvOU p F x) ∂(rademacherSeqLaw p) =
      (T.card : ℝ)⁻¹ * ∫ x, rademacherWalsh p T x * F x ∂(rademacherSeqLaw p) := by
  have hL_mem : MemLp (fun y ↦ -rademacherPseudoInvOU p F y) 2 (rademacherSeqLaw p) :=
    ((inRademacherSobolev_iff p _).mp (inRademacherSobolev_rademacherPseudoInvOU hp hF)).1.neg
  have hdual := integral_mul_eq_tsum_rademacherPseudoInvOU hp hF hmean
    (inRademacherSobolev_rademacherWalsh hp T)
  have htsum : ∑' j : ℕ, ∫ x,
      rademacherGrad p j (rademacherWalsh p T) x *
        (-rademacherGrad p j (rademacherPseudoInvOU p F) x) ∂(rademacherSeqLaw p) =
      (T.card : ℝ) *
        ∫ x, rademacherWalsh p T x * (-rademacherPseudoInvOU p F x) ∂(rademacherSeqLaw p) := by
    rw [tsum_eq_sum (s := T) fun j hj ↦ by
      have hzero : (fun x ↦ rademacherGrad p j (rademacherWalsh p T) x *
          (-rademacherGrad p j (rademacherPseudoInvOU p F) x)) = 0 := by
        ext x
        rw [rademacherGrad_rademacherWalsh hp j T x,
          ite_eq_right_iff.mpr (fun h ↦ (hj h).elim), zero_mul]; rfl
      rw [hzero]; simp]
    have hterm : ∀ j ∈ T,
        ∫ x, rademacherGrad p j (rademacherWalsh p T) x *
          (-rademacherGrad p j (rademacherPseudoInvOU p F) x) ∂(rademacherSeqLaw p) =
        ∫ x, rademacherWalsh p T x * (-rademacherPseudoInvOU p F x) ∂(rademacherSeqLaw p) := by
      intro j hj
      have heq : (fun x ↦ rademacherGrad p j (rademacherWalsh p T) x *
          (-rademacherGrad p j (rademacherPseudoInvOU p F) x)) =
          fun x ↦ rademacherWalsh p (T.erase j) x *
            rademacherGrad p j (fun y ↦ -rademacherPseudoInvOU p F y) x := by
        ext x
        rw [rademacherGrad_rademacherWalsh hp j T x, ite_eq_left_iff.mpr (fun h ↦ (h hj).elim),
          rademacherGrad_neg]
      rw [heq, integral_rademacherWalsh_mul_rademacherGrad hp j (T.erase j) hL_mem,
        ite_eq_right_iff.mpr (fun h ↦ (Finset.notMem_erase j T h).elim), Finset.insert_erase hj]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hcard : (T.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hT).ne'
  rw [hdual, htsum, inv_mul_cancel_left₀ hcard]

/-- Spectral multiplier identity for `-D_k L⁻¹` against Walsh–Rademacher characters:
`∫ W_S (-D_k L⁻¹ F) ∂μ = (|S| + 1)⁻¹ ∫ W_S (D_k F) ∂μ`. -/
theorem integral_rademacherWalsh_mul_neg_rademacherGrad_pseudoInvOU {p : ℕ → ℝ}
    (hp : ∀ i, p i ∈ Set.Ioo 0 1) {F : (ℕ → ℝ) → ℝ} (hF : MemLp F 2 (rademacherSeqLaw p))
    (hmean : ∫ x, F x ∂(rademacherSeqLaw p) = 0) (k : ℕ) (S : Finset ℕ) :
    ∫ x, rademacherWalsh p S x * (-rademacherGrad p k (rademacherPseudoInvOU p F) x)
        ∂(rademacherSeqLaw p) =
      ((S.card + 1 : ℕ) : ℝ)⁻¹ *
        ∫ x, rademacherWalsh p S x * rademacherGrad p k F x ∂(rademacherSeqLaw p) := by
  have hL_mem : MemLp (fun y ↦ -rademacherPseudoInvOU p F y) 2 (rademacherSeqLaw p) :=
    ((inRademacherSobolev_iff p _).mp (inRademacherSobolev_rademacherPseudoInvOU hp hF)).1.neg
  have hneg : (fun x ↦ rademacherWalsh p S x *
        (-rademacherGrad p k (rademacherPseudoInvOU p F) x)) =
      fun x ↦ rademacherWalsh p S x *
        rademacherGrad p k (fun y ↦ -rademacherPseudoInvOU p F y) x := by
    ext x; rw [rademacherGrad_neg]
  rw [hneg, integral_rademacherWalsh_mul_rademacherGrad hp k S hL_mem,
    integral_rademacherWalsh_mul_rademacherGrad hp k S hF]
  by_cases hk : k ∈ S
  · simp [hk]
  · simp only [hk, ↓reduceIte]
    rw [integral_rademacherWalsh_mul_neg_rademacherPseudoInvOU hp hF hmean
      (Finset.insert_nonempty k S), Finset.card_insert_of_notMem hk]

/-- Second-order spectral multiplier identity for `D_l(-D_k L⁻¹)` against Walsh–Rademacher
characters: `∫ W_S D_l(-D_k L⁻¹ F) ∂μ = (|S| + 2)⁻¹ ∫ W_S (D_l D_k F) ∂μ`. -/
theorem integral_rademacherWalsh_mul_rademacherGrad2_neg_pseudoInvOU {p : ℕ → ℝ}
    (hp : ∀ i, p i ∈ Set.Ioo 0 1) {F : (ℕ → ℝ) → ℝ} (hF : MemLp F 2 (rademacherSeqLaw p))
    (hmean : ∫ x, F x ∂(rademacherSeqLaw p) = 0) (l k : ℕ) (S : Finset ℕ) :
    ∫ x, rademacherWalsh p S x *
        rademacherGrad p l (fun y ↦ -rademacherGrad p k (rademacherPseudoInvOU p F) y) x
        ∂(rademacherSeqLaw p) =
      ((S.card + 2 : ℕ) : ℝ)⁻¹ *
        ∫ x, rademacherWalsh p S x * rademacherGrad2 p l k F x ∂(rademacherSeqLaw p) := by
  have hL_mem : MemLp (rademacherPseudoInvOU p F) 2 (rademacherSeqLaw p) :=
    ((inRademacherSobolev_iff p _).mp (inRademacherSobolev_rademacherPseudoInvOU hp hF)).1
  have hDkL : MemLp (fun y ↦ -rademacherGrad p k (rademacherPseudoInvOU p F) y) 2
      (rademacherSeqLaw p) := (memLp_rademacherGrad hp k hL_mem).neg
  have hDkF : MemLp (rademacherGrad p k F) 2 (rademacherSeqLaw p) := memLp_rademacherGrad hp k hF
  have hgrad2 : (fun x ↦ rademacherWalsh p S x * rademacherGrad2 p l k F x) =
      fun x ↦ rademacherWalsh p S x * rademacherGrad p l (rademacherGrad p k F) x := by
    ext x; rw [rademacherGrad2_apply]
  rw [hgrad2, integral_rademacherWalsh_mul_rademacherGrad hp l S hDkL,
    integral_rademacherWalsh_mul_rademacherGrad hp l S hDkF]
  by_cases hl : l ∈ S
  · simp [hl]
  · simp only [hl, ↓reduceIte]
    rw [integral_rademacherWalsh_mul_neg_rademacherGrad_pseudoInvOU hp hF hmean k (insert l S),
      Finset.card_insert_of_notMem hl]

/-! ### 3. Completeness in `L²(rademacherSeqLaw p)` and Density of `InRademacherSobolev` -/

private def signPattern (S A : Finset ℕ) : (i : S) → ℝ :=
  fun i ↦ if i.1 ∈ A then 1 else -1

private def walshAtom (p : ℕ → ℝ) (S A : Finset ℕ) (x : ℕ → ℝ) : ℝ :=
  ∏ i ∈ S, ((if i ∈ A then p i else 1 - p i) +
    (if i ∈ A then Real.sqrt (p i * (1 - p i)) else -Real.sqrt (p i * (1 - p i))) *
      rademacherStdCoord p i x)

private lemma walshAtom_eq_sum_rademacherWalsh (p : ℕ → ℝ) (S A : Finset ℕ) (x : ℕ → ℝ) :
    walshAtom p S A x =
      ∑ U ∈ S.powerset,
        ((∏ i ∈ U, if i ∈ A then Real.sqrt (p i * (1 - p i)) else -Real.sqrt (p i * (1 - p i))) *
          (∏ i ∈ S \ U, if i ∈ A then p i else 1 - p i)) *
        rademacherWalsh p U x := by
  unfold walshAtom
  have hcomm : (∏ i ∈ S, ((if i ∈ A then p i else 1 - p i) +
      (if i ∈ A then Real.sqrt (p i * (1 - p i)) else -Real.sqrt (p i * (1 - p i))) *
        rademacherStdCoord p i x)) =
      ∏ i ∈ S, ((if i ∈ A then Real.sqrt (p i * (1 - p i)) else -Real.sqrt (p i * (1 - p i))) *
        rademacherStdCoord p i x + (if i ∈ A then p i else 1 - p i)) :=
    Finset.prod_congr rfl fun i _ ↦ add_comm _ _
  rw [hcomm, Finset.prod_add]
  refine Finset.sum_congr rfl fun U _ ↦ ?_
  rw [Finset.prod_mul_distrib, rademacherWalsh_apply]; ring

private lemma walshAtom_factor_eq_ite {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Ioo 0 1)
    (A : Finset ℕ) {i : ℕ} {x : ℕ → ℝ} (hx : x i = 1 ∨ x i = -1) :
    (if i ∈ A then p i else 1 - p i) +
      (if i ∈ A then Real.sqrt (p i * (1 - p i)) else -Real.sqrt (p i * (1 - p i))) *
        rademacherStdCoord p i x =
      if x i = (if i ∈ A then 1 else -1) then 1 else 0 := by
  have hne : Real.sqrt (p i * (1 - p i)) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos (hp i).1 (sub_pos.mpr (hp i).2))).ne'
  have hY : rademacherStdCoord p i x =
      if x i = 1 then (1 - p i) / Real.sqrt (p i * (1 - p i))
      else -p i / Real.sqrt (p i * (1 - p i)) := by
    rw [rademacherStdCoord_apply, mul_comm (1 - p i) (p i)]
    rcases hx with h1 | hm1
    · rw [h1, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]; field_simp [hne]; ring
    · rw [hm1, ite_eq_right_iff.mpr (fun h ↦ by norm_num at h)]; field_simp [hne]; ring
  rw [hY]
  by_cases hi : i ∈ A <;> rcases hx with h1 | hm1
  · simp only [hi, h1, ↓reduceIte]; field_simp [hne]; ring
  · simp only [hi, hm1, ↓reduceIte, show (-1 : ℝ) ≠ 1 by norm_num]; field_simp [hne]; ring
  · simp only [hi, h1, ↓reduceIte, show (1 : ℝ) ≠ -1 by norm_num]; field_simp [hne]; ring
  · simp only [hi, hm1, ↓reduceIte, show (-1 : ℝ) ≠ 1 by norm_num]; field_simp [hne]; ring

private lemma walshAtom_eq_ite_signPattern {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Ioo 0 1)
    (S A : Finset ℕ) {x : ℕ → ℝ} (hx : ∀ i ∈ S, x i = 1 ∨ x i = -1) :
    walshAtom p S A x = if S.restrict x = signPattern S A then 1 else 0 := by
  unfold walshAtom
  have hprod : (∏ i ∈ S, ((if i ∈ A then p i else 1 - p i) +
      (if i ∈ A then Real.sqrt (p i * (1 - p i)) else -Real.sqrt (p i * (1 - p i))) *
        rademacherStdCoord p i x)) =
      ∏ i ∈ S, (if x i = (if i ∈ A then 1 else -1) then (1 : ℝ) else 0) :=
    Finset.prod_congr rfl fun i hi ↦ walshAtom_factor_eq_ite hp A (hx i hi)
  rw [hprod]
  by_cases hres : S.restrict x = signPattern S A
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h hres).elim)]
    refine Finset.prod_eq_one fun i hi ↦ ?_
    have hxi : x i = (if i ∈ A then 1 else -1) := congrFun hres ⟨i, hi⟩
    simp [hxi]
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hres h).elim)]
    have hex : ∃ i ∈ S, x i ≠ (if i ∈ A then 1 else -1) := by
      by_contra hall; push Not at hall; exact hres (funext fun ⟨i, hi⟩ ↦ hall i hi)
    rcases hex with ⟨i, hi, hne⟩
    exact Finset.prod_eq_zero hi (by simp [hne])

private lemma cylinder_indicator_eq_sum_walshAtom {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Ioo 0 1)
    (S : Finset ℕ) (T : Set (S → ℝ)) [DecidablePred (· ∈ T)] {x : ℕ → ℝ}
    (hx : ∀ i ∈ S, x i = 1 ∨ x i = -1) :
    (cylinder S T).indicator (fun _ ↦ (1 : ℝ)) x =
      ∑ A ∈ S.powerset, (if signPattern S A ∈ T then (1 : ℝ) else 0) * walshAtom p S A x := by
  let A₀ : Finset ℕ := S.filter (fun i ↦ x i = 1)
  have hA₀_mem : A₀ ∈ S.powerset := Finset.mem_powerset.mpr (Finset.filter_subset _ S)
  have hA₀_eq : S.restrict x = signPattern S A₀ := by
    funext ⟨i, hi⟩
    change x i = if i ∈ A₀ then 1 else -1
    rcases hx i hi with h1 | hm1
    · simp [A₀, hi, h1]
    · have hnot : i ∉ A₀ := fun h ↦ by linarith [(Finset.mem_filter.mp h).2]
      simp [hnot, hm1]
  rw [Finset.sum_eq_single A₀]
  · rw [walshAtom_eq_ite_signPattern hp S A₀ hx,
      ite_eq_left_iff.mpr (fun h ↦ (h hA₀_eq).elim), mul_one, ← hA₀_eq]
    by_cases hmem : S.restrict x ∈ T <;> simp [Set.indicator, mem_cylinder, hmem]
  · intro A hA hne
    have hneq : S.restrict x ≠ signPattern S A := fun heq ↦ hne <| Finset.ext fun i ↦ by
      constructor
      · intro hiA
        have hiS : i ∈ S := Finset.mem_powerset.mp hA hiA
        have hxi : x i = 1 := by simpa [signPattern, hiA] using congrFun heq ⟨i, hiS⟩
        exact Finset.mem_filter.mpr ⟨hiS, hxi⟩
      · intro hiA₀
        rcases Finset.mem_filter.mp hiA₀ with ⟨hiS, hxi⟩
        by_contra hnot
        have := congrFun heq ⟨i, hiS⟩
        simp [signPattern, hnot, hxi] at this
        norm_num at this
    rw [walshAtom_eq_ite_signPattern hp S A hx,
      ite_eq_right_iff.mpr (fun h ↦ (hneq h).elim), mul_zero]
  · intro hnot; exact (hnot hA₀_mem).elim

/-- Completeness of the Walsh–Rademacher basis in `L²(rademacherSeqLaw p)`: any `f ∈ L²`
orthogonal to every Walsh–Rademacher character vanishes almost everywhere. -/
theorem ae_eq_zero_of_forall_integral_rademacherWalsh_mul_eq_zero {p : ℕ → ℝ}
    (hp : ∀ i, p i ∈ Set.Ioo 0 1) {f : (ℕ → ℝ) → ℝ} (hf : MemLp f 2 (rademacherSeqLaw p))
    (horth : ∀ S : Finset ℕ, ∫ x, rademacherWalsh p S x * f x ∂(rademacherSeqLaw p) = 0) :
    f =ᵐ[rademacherSeqLaw p] 0 := by
  let μ := rademacherSeqLaw p
  have hpIcc : ∀ i, p i ∈ Set.Icc 0 1 := fun i ↦ ⟨(hp i).1.le, (hp i).2.le⟩
  have _ := isProbabilityMeasure_rademacherSeqMeasure hpIcc
  have hf_int : Integrable f μ := hf.integrable one_le_two
  have hzero_int : Integrable (0 : (ℕ → ℝ) → ℝ) μ := integrable_zero _ _ _
  have huniv : ∫ x, f x ∂μ = 0 := by simpa [rademacherWalsh_empty] using horth ∅
  have hset : ∀ s : Set (ℕ → ℝ), MeasurableSet s → ∫ x in s, f x ∂μ = 0 := by
    intro s hs
    induction s, hs using MeasurableSpace.induction_on_inter
        generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders with
    | empty => simp
    | basic C hC =>
      classical
      rcases (mem_measurableCylinders C).mp hC with ⟨S, T, hT, rfl⟩
      have hexp (A : Finset ℕ) : (fun x ↦ walshAtom p S A x * f x) =
          fun x ↦ ∑ U ∈ S.powerset,
            (((∏ i ∈ U, if i ∈ A then Real.sqrt (p i * (1 - p i))
                  else -Real.sqrt (p i * (1 - p i))) *
              (∏ i ∈ S \ U, if i ∈ A then p i else 1 - p i)) *
            (rademacherWalsh p U x * f x)) := by
        ext x; rw [walshAtom_eq_sum_rademacherWalsh, Finset.sum_mul]
        exact Finset.sum_congr rfl fun U _ ↦ by ring
      have hUf_int (U : Finset ℕ) : Integrable (fun x ↦ rademacherWalsh p U x * f x) μ :=
        (memLp_rademacherWalsh hpIcc U 2).integrable_mul hf
      have hatom_integrable (A : Finset ℕ) : Integrable (fun x ↦ walshAtom p S A x * f x) μ := by
        rw [hexp A]
        exact integrable_finsetSum _ fun U _ ↦ (hUf_int U).const_mul _
      have hatom_int (A : Finset ℕ) : ∫ x, walshAtom p S A x * f x ∂μ = 0 := by
        rw [hexp A, integral_finsetSum _ fun U _ ↦ (hUf_int U).const_mul _]
        exact Finset.sum_eq_zero fun U _ ↦ by rw [integral_const_mul, horth U, mul_zero]
      have hall : ∀ᵐ x ∂μ, ∀ i : ℕ, x i = 1 ∨ x i = -1 :=
        ae_all_iff.mpr fun i ↦ ae_coord_eq_one_or_neg_one_rademacherSeqMeasure hpIcc i
      have hae : (fun x ↦ (cylinder S T).indicator f x) =ᵐ[μ]
          fun x ↦ ∑ A ∈ S.powerset,
            (if signPattern S A ∈ T then (1 : ℝ) else 0) * (walshAtom p S A x * f x) := by
        filter_upwards [hall] with x hx
        have h1 : (cylinder S T).indicator f x =
            (cylinder S T).indicator (fun _ ↦ (1 : ℝ)) x * f x := by
          by_cases hmem : x ∈ cylinder S T <;> simp [hmem]
        rw [h1, cylinder_indicator_eq_sum_walshAtom hp S T (fun i _ ↦ hx i), Finset.sum_mul]
        exact Finset.sum_congr rfl fun A _ ↦ by ring
      rw [← integral_indicator (MeasurableSet.cylinder S hT), integral_congr_ae hae,
        integral_finsetSum _ fun A _ ↦ (hatom_integrable A).const_mul _]
      exact Finset.sum_eq_zero fun A _ ↦ by rw [integral_const_mul, hatom_int A, mul_zero]
    | compl C hC ih => rw [setIntegral_compl hC hf_int, huniv, ih, sub_self]
    | iUnion g hdisj hgm ih => rw [integral_iUnion hgm hdisj hf_int.integrableOn]; simp [ih]
  exact Integrable.ae_eq_of_forall_setIntegral_eq f 0 hf_int hzero_int fun s hs _ ↦ by
    rw [hset s hs]; simp

/-- Uniqueness in `L²(rademacherSeqLaw p)` from Walsh–Rademacher chaos coefficients:
two `L²` observables with identical Walsh–Rademacher inner products agree almost everywhere. -/
theorem ae_eq_of_forall_integral_rademacherWalsh_mul_eq {p : ℕ → ℝ}
    (hp : ∀ i, p i ∈ Set.Ioo 0 1) {f g : (ℕ → ℝ) → ℝ}
    (hf : MemLp f 2 (rademacherSeqLaw p)) (hg : MemLp g 2 (rademacherSeqLaw p))
    (heq : ∀ S : Finset ℕ,
      ∫ x, rademacherWalsh p S x * f x ∂(rademacherSeqLaw p) =
        ∫ x, rademacherWalsh p S x * g x ∂(rademacherSeqLaw p)) :
    f =ᵐ[rademacherSeqLaw p] g := by
  have hpIcc : ∀ i, p i ∈ Set.Icc 0 1 := fun i ↦ ⟨(hp i).1.le, (hp i).2.le⟩
  have hdiff : (fun x ↦ f x - g x) =ᵐ[rademacherSeqLaw p] 0 := by
    refine ae_eq_zero_of_forall_integral_rademacherWalsh_mul_eq_zero hp (hf.sub hg) fun S ↦ ?_
    have h1 : Integrable (fun x ↦ rademacherWalsh p S x * f x) (rademacherSeqLaw p) :=
      (memLp_rademacherWalsh hpIcc S 2).integrable_mul hf
    have h2 : Integrable (fun x ↦ rademacherWalsh p S x * g x) (rademacherSeqLaw p) :=
      (memLp_rademacherWalsh hpIcc S 2).integrable_mul hg
    simp_rw [mul_sub]
    rw [integral_sub h1 h2, heq S, sub_self]
  filter_upwards [hdiff] with x hx
  exact sub_eq_zero.mp hx

/-- Density-based `L²` norm bound: if `|∫ G f ∂μ| ≤ C √(∫ G² ∂μ)` holds for every
`G ∈ InRademacherSobolev p`, then `√(∫ f² ∂μ) ≤ C`. -/
theorem sqrt_integral_sq_le_of_forall_sobolev_abs_integral_mul_le {p : ℕ → ℝ}
    (hp : ∀ i, p i ∈ Set.Ioo 0 1) {f : (ℕ → ℝ) → ℝ} (hf : MemLp f 2 (rademacherSeqLaw p))
    {C : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ G, InRademacherSobolev p G →
      |∫ x, G x * f x ∂(rademacherSeqLaw p)| ≤
        C * Real.sqrt (∫ x, G x ^ 2 ∂(rademacherSeqLaw p))) :
    Real.sqrt (∫ x, f x ^ 2 ∂(rademacherSeqLaw p)) ≤ C := by
  let μ := rademacherSeqLaw p
  have hpIcc : ∀ i, p i ∈ Set.Icc 0 1 := fun i ↦ ⟨(hp i).1.le, (hp i).2.le⟩
  have _ := isProbabilityMeasure_rademacherSeqMeasure hpIcc
  let Sset : Set (Lp ℝ 2 μ) :=
    Set.range fun S : Finset ℕ ↦ (memLp_rademacherWalsh hpIcc S 2).toLp (rademacherWalsh p S)
  let M : Submodule ℝ (Lp ℝ 2 μ) := Submodule.span ℝ Sset
  have horth_bot : Mᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro g hg
    have horth : ∀ S : Finset ℕ, ∫ x, rademacherWalsh p S x * g x ∂μ = 0 := fun S ↦ by
      have hinner : inner ℝ ((memLp_rademacherWalsh hpIcc S 2).toLp (rademacherWalsh p S)) g = 0 :=
        (Submodule.mem_orthogonal M g).mp hg _ (Submodule.subset_span ⟨S, rfl⟩)
      rw [L2.inner_def] at hinner
      have heq : ∫ x, inner ℝ
          ((memLp_rademacherWalsh hpIcc S 2).toLp (rademacherWalsh p S) x) (g x) ∂μ =
          ∫ x, rademacherWalsh p S x * g x ∂μ := integral_congr_ae <| by
        filter_upwards [MemLp.coeFn_toLp (memLp_rademacherWalsh hpIcc S 2)] with x hx
        rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]
      rw [← heq, hinner]
    ext1
    exact (ae_eq_zero_of_forall_integral_rademacherWalsh_mul_eq_zero hp (Lp.memLp g) horth).trans
      (Lp.coeFn_zero ℝ 2 μ).symm
  have hclosure : M.topologicalClosure = ⊤ :=
    (Submodule.topologicalClosure_eq_top_iff (K := M)).mpr horth_bot
  have hrep : ∀ g ∈ M, ∃ G : (ℕ → ℝ) → ℝ, InRademacherSobolev p G ∧ (g : (ℕ → ℝ) → ℝ) =ᵐ[μ] G := by
    intro g hg
    refine Submodule.span_induction (s := Sset)
      (p := fun g _ ↦ ∃ G, InRademacherSobolev p G ∧ (g : (ℕ → ℝ) → ℝ) =ᵐ[μ] G)
      ?_ ?_ ?_ ?_ (show g ∈ Submodule.span ℝ Sset from hg)
    · rintro _ ⟨S, rfl⟩
      exact ⟨rademacherWalsh p S, inRademacherSobolev_rademacherWalsh hp S,
        MemLp.coeFn_toLp (memLp_rademacherWalsh hpIcc S 2)⟩
    · exact ⟨fun _ ↦ 0, InRademacherSobolev.const hpIcc 0, Lp.coeFn_zero ℝ 2 μ⟩
    · rintro g₁ g₂ _ _ ⟨G₁, hG₁, h1⟩ ⟨G₂, hG₂, h2⟩
      refine ⟨fun x ↦ G₁ x + G₂ x, hG₁.add hp hG₂, ?_⟩
      filter_upwards [Lp.coeFn_add g₁ g₂, h1, h2] with x hadd hx1 hx2
      rw [hadd, Pi.add_apply, hx1, hx2]
    · rintro c g _ ⟨G, hG, h1⟩
      refine ⟨fun x ↦ c * G x, hG.const_mul c, ?_⟩
      filter_upwards [Lp.coeFn_smul c g, h1] with x hsmul hx
      rw [hsmul, Pi.smul_apply, smul_eq_mul, hx]
  have hnorm_eq (g : Lp ℝ 2 μ) {G : (ℕ → ℝ) → ℝ} (hgG : (g : (ℕ → ℝ) → ℝ) =ᵐ[μ] G) :
      ‖g‖ = Real.sqrt (∫ x, G x ^ 2 ∂μ) := by
    have hsq : ‖g‖ ^ 2 = ∫ x, G x ^ 2 ∂μ := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hgG] with x hx
      rw [hx, RCLike.inner_apply, conj_trivial, sq]
    rw [← hsq, Real.sqrt_sq (norm_nonneg g)]
  let K : Set (Lp ℝ 2 μ) := {g | |inner ℝ g (hf.toLp f)| ≤ C * ‖g‖}
  have hK_closed : IsClosed K :=
    isClosed_le (continuous_abs.comp (continuous_id.inner continuous_const))
      (continuous_const.mul continuous_norm)
  have hMK : (M : Set (Lp ℝ 2 μ)) ⊆ K := fun g hg ↦ by
    rcases hrep g hg with ⟨G, hG, hgG⟩
    have hinner : inner ℝ g (hf.toLp f) = ∫ x, G x * f x ∂μ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hgG, MemLp.coeFn_toLp hf] with x hx1 hx2
      rw [hx1, hx2, RCLike.inner_apply, conj_trivial, mul_comm]
    change |inner ℝ g (hf.toLp f)| ≤ C * ‖g‖
    rw [hinner, hnorm_eq g hgG]
    exact hbd G hG
  have hf_mem : hf.toLp f ∈ K :=
    closure_minimal hMK hK_closed (by
      have : (hf.toLp f : Lp ℝ 2 μ) ∈ M.topologicalClosure := by rw [hclosure]; trivial
      exact this)
  have hnorm_sq : ‖hf.toLp f‖ ^ 2 ≤ C * ‖hf.toLp f‖ := by
    have h1 : |inner ℝ (hf.toLp f) (hf.toLp f)| ≤ C * ‖hf.toLp f‖ := hf_mem
    rwa [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _)] at h1
  have hnorm_le : ‖hf.toLp f‖ ≤ C := by
    by_cases h0 : ‖hf.toLp f‖ = 0
    · rw [h0]; exact hC
    · have hpos : 0 < ‖hf.toLp f‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      nlinarith
  rwa [← hnorm_eq (hf.toLp f) (MemLp.coeFn_toLp hf)]

end PaperLib.ProbabilityTheory
