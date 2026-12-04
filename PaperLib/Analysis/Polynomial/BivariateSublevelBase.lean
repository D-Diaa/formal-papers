module

public import PaperLib.Optimization.IntegerProgramming.Farkas
public import PaperLib.RingTheory.Polynomial.BinaryDiscriminant
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Projective Root Multiplicities, Linear-Form Sublevel Bounds, and Farkas Pairings

This module provides the foundational infrastructure for sharp sublevel set measure estimates of
homogeneous binary forms (`PaperLib.Analysis.Polynomial.BivariateSublevel`):

## Main declarations

- `Polynomial.binaryFormRootMult`, `Polynomial.binaryFormRootMult_def`,
  `Polynomial.binaryFormRootMult_smul_pt`, `Polynomial.binaryFormRootMult_le`,
  `Polynomial.binaryFormRootMult_subst`: projective root multiplicity of a complex binary form at
  `[u : v] ∈ ℙ¹(ℂ)` and its `GL₂(ℂ)` equivariance.
- `Polynomial.exists_unit_linear_factorization`, `Polynomial.exists_unit_prodLinearForm`,
  `Polynomial.exists_canonical_root_classes`: unit-norm complex linear factorization
  $c \prod_{i=1}^d (a_i s + b_i t)$ with exact projective root multiplicity counting and canonical
  proportionality classes.
- `Polynomial.maxRootMult`, `Polynomial.maxComplexRootMult`, `Polynomial.le_maxRootMult_iff`,
  `Polynomial.exists_real_root_of_two_mul_rootMult_gt`: maximal projective root multiplicity and
  reality of roots of multiplicity strictly exceeding `d / 2` for real binary forms.
- `Polynomial.logPlus`, `Polynomial.volume_sublevel_one_linear_form`,
  `Polynomial.volume_sublevel_two_linear_forms`,
  `Polynomial.volume_sublevel_two_linear_forms_rpow`: explicit sublevel set bounds on `[-1, 1]²`
  for one and two complex linear forms.
- `Polynomial.exists_clustered_farkas_pairing`, `Polynomial.exists_symmetric_farkas_pairing`:
  nonnegative symmetric edge weights on multiplicity profiles via Farkas's lemma
  (`Matrix.exists_nonneg_mulVec_eq_iff`).
-/

@[expose] public section

open scoped BigOperators Matrix Polynomial ComplexConjugate
open MeasureTheory Set

namespace Polynomial

/-! ### Section 1: Projective Root Multiplicity and Complex Linear Factorization -/

section ProjectiveMultiplicity

/-- Projective root multiplicity of a degree-`d` complex binary form `f` at `[u : v] ∈ ℙ¹(ℂ)`,
returning `0` when `f = 0` or `(u, v) = (0, 0)`. When `f ≠ 0` and `u ≠ 0`, this is the
univariate root multiplicity of `v / u` in `binaryFormToPoly d f`; when `u = 0` and `v ≠ 0`, it
is the vanishing order at infinity `d - (binaryFormToPoly d f).natDegree`. -/
noncomputable def binaryFormRootMult (d : ℕ) (f : Fin (d + 1) → ℂ) (u v : ℂ) : ℕ :=
  let := Classical.decEq (Fin (d + 1) → ℂ)
  let := Classical.decEq ℂ
  if f = 0 ∨ (u = 0 ∧ v = 0) then 0
  else if u ≠ 0 then (binaryFormToPoly d f).rootMultiplicity (v / u)
  else d - (binaryFormToPoly d f).natDegree

lemma binaryFormRootMult_def (d : ℕ) (f : Fin (d + 1) → ℂ) (u v : ℂ) :
    binaryFormRootMult d f u v =
      let := Classical.decEq (Fin (d + 1) → ℂ)
      let := Classical.decEq ℂ
      if f = 0 ∨ (u = 0 ∧ v = 0) then 0
      else if u ≠ 0 then (binaryFormToPoly d f).rootMultiplicity (v / u)
      else d - (binaryFormToPoly d f).natDegree := rfl

@[simp, grind =]
lemma binaryFormRootMult_zero_form (d : ℕ) (u v : ℂ) :
    binaryFormRootMult d 0 u v = 0 := by
  classical simp [binaryFormRootMult_def]

@[simp, grind =]
lemma binaryFormRootMult_zero_pt (d : ℕ) (f : Fin (d + 1) → ℂ) :
    binaryFormRootMult d f 0 0 = 0 := by
  classical simp [binaryFormRootMult_def]

lemma binaryFormRootMult_of_u_ne_zero {d : ℕ} {f : Fin (d + 1) → ℂ} (hf : f ≠ 0)
    {u : ℂ} (hu : u ≠ 0) (v : ℂ) :
    binaryFormRootMult d f u v = (binaryFormToPoly d f).rootMultiplicity (v / u) := by
  classical simp [binaryFormRootMult_def, hf, hu]

lemma binaryFormRootMult_of_u_eq_zero {d : ℕ} {f : Fin (d + 1) → ℂ} (hf : f ≠ 0)
    {v : ℂ} (hv : v ≠ 0) :
    binaryFormRootMult d f 0 v = d - (binaryFormToPoly d f).natDegree := by
  classical simp [binaryFormRootMult_def, hf, hv]

lemma binaryFormRootMult_smul_pt (d : ℕ) (f : Fin (d + 1) → ℂ) {c : ℂ} (hc : c ≠ 0) (u v : ℂ) :
    binaryFormRootMult d f (c * u) (c * v) = binaryFormRootMult d f u v := by
  by_cases hf : f = 0
  · simp [hf]
  by_cases hu : u = 0
  · subst hu
    by_cases hv : v = 0
    · subst hv; simp
    · rw [mul_zero, binaryFormRootMult_of_u_eq_zero hf (mul_ne_zero hc hv),
        binaryFormRootMult_of_u_eq_zero hf hv]
  · rw [binaryFormRootMult_of_u_ne_zero hf (mul_ne_zero hc hu),
      binaryFormRootMult_of_u_ne_zero hf hu, mul_div_mul_left _ _ hc]

lemma binaryFormToPoly_smul {n : ℕ} (r : ℂ) (v : Fin (n + 1) → ℂ) :
    binaryFormToPoly n (r • v) = C r * binaryFormToPoly n v := by
  ext k
  rw [coeff_binaryFormToPoly, coeff_C_mul, coeff_binaryFormToPoly]
  split_ifs <;> simp

lemma evalBinaryForm_smul {R : Type*} [CommSemiring R] (d : ℕ) (c : R)
    (f : Fin (d + 1) → R) (u v : R) :
    AlgebraicGeometry.evalBinaryForm d (c • f) u v =
      c * AlgebraicGeometry.evalBinaryForm d f u v := by
  change (c • f) ⬝ᵥ AlgebraicGeometry.veroneseHom d u v =
    c * (f ⬝ᵥ AlgebraicGeometry.veroneseHom d u v)
  simp [dotProduct, Finset.mul_sum, mul_assoc]

lemma binaryFormRootMult_smul_form (d : ℕ) {c : ℂ} (hc : c ≠ 0) (f : Fin (d + 1) → ℂ)
    (u v : ℂ) :
    binaryFormRootMult d (c • f) u v = binaryFormRootMult d f u v := by
  by_cases hf : f = 0
  · simp [hf]
  have hcf : c • f ≠ 0 := smul_ne_zero hc hf
  by_cases hu : u = 0
  · subst hu
    by_cases hv : v = 0
    · subst hv; simp
    · rw [binaryFormRootMult_of_u_eq_zero hcf hv, binaryFormRootMult_of_u_eq_zero hf hv,
        binaryFormToPoly_smul, natDegree_C_mul hc]
  · rw [binaryFormRootMult_of_u_ne_zero hcf hu, binaryFormRootMult_of_u_ne_zero hf hu,
      binaryFormToPoly_smul,
      rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr hc)
        (fun h ↦ hf (binaryFormToPoly_injective d (by simpa [binaryFormToPoly_def] using h)))),
      rootMultiplicity_C, zero_add]

lemma binaryFormRootMult_le (d : ℕ) (f : Fin (d + 1) → ℂ) (u v : ℂ) :
    binaryFormRootMult d f u v ≤ d := by
  by_cases hf : f = 0
  · simp [hf]
  by_cases hu : u = 0
  · subst hu
    by_cases hv : v = 0
    · subst hv; simp
    · rw [binaryFormRootMult_of_u_eq_zero hf hv]; exact Nat.sub_le d _
  · rw [binaryFormRootMult_of_u_ne_zero hf hu]
    have hp_ne : binaryFormToPoly d f ≠ 0 := fun h ↦
      hf (binaryFormToPoly_injective d (by simpa [binaryFormToPoly_def] using h))
    have hdvd := pow_rootMultiplicity_dvd (binaryFormToPoly d f) (v / u)
    have hdeg := Polynomial.natDegree_le_of_dvd hdvd hp_ne
    rw [natDegree_pow, natDegree_X_sub_C, mul_one] at hdeg
    exact hdeg.trans (natDegree_binaryFormToPoly_le d f)

lemma binaryFormToPoly_ne_zero_iff (d : ℕ) (f : Fin (d + 1) → ℂ) :
    binaryFormToPoly d f ≠ 0 ↔ f ≠ 0 := by
  refine not_congr ⟨fun h ↦ binaryFormToPoly_injective d ?_, fun h ↦ ?_⟩
  · simpa [binaryFormToPoly_def] using h
  · simp [h, binaryFormToPoly_def]

private lemma exists_linear_factorization_raw :
    ∀ (d : ℕ) (f : Fin (d + 1) → ℂ), f ≠ 0 →
      ∃ (c : ℂ) (a b : Fin d → ℂ), c ≠ 0 ∧
        (∀ i, a i ≠ 0 ∨ b i ≠ 0) ∧
        f = c • prodLinearForm b a := by
  intro d
  induction d with
  | zero =>
    intro f hf
    have h0 : f 0 ≠ 0 := fun h ↦ hf (_root_.funext fun i ↦ by fin_cases i; exact h)
    refine ⟨f 0, Fin.elim0, Fin.elim0, h0, fun i ↦ Fin.elim0 i, ?_⟩
    ext i; fin_cases i; simp [prodLinearForm_apply]
  | succ m ih =>
    intro f hf
    let p := binaryFormToPoly (m + 1) f
    have hp_ne : p ≠ 0 := (binaryFormToPoly_ne_zero_iff (m + 1) f).mpr hf
    have hp_deg : p.natDegree ≤ m + 1 := natDegree_binaryFormToPoly_le (m + 1) f
    by_cases hdeg0 : p.natDegree = 0
    · have hc : p.coeff 0 ≠ 0 := fun h0 ↦ hp_ne (by
        rw [eq_C_of_natDegree_eq_zero hdeg0, h0, map_zero])
      refine ⟨p.coeff 0, fun _ ↦ 1, fun _ ↦ 0, hc, fun _ ↦ Or.inl one_ne_zero, ?_⟩
      apply binaryFormToPoly_injective (m + 1)
      rw [binaryFormToPoly_smul, binaryFormToPoly_prodLinearForm]
      simp only [map_zero, zero_mul, zero_add, map_one, Finset.prod_const_one, mul_one]
      exact eq_C_of_natDegree_eq_zero hdeg0
    · obtain ⟨α, hα⟩ := IsAlgClosed.exists_root p (by
        rw [degree_eq_natDegree hp_ne]; exact_mod_cast hdeg0)
      obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr hα
      have hq_ne : q ≠ 0 := fun h ↦ hp_ne (by rw [hq, h, mul_zero])
      have hq_deg : q.natDegree ≤ m := by
        have h1 : q.natDegree + 1 = p.natDegree := by
          rw [hq, natDegree_mul (X_sub_C_ne_zero α) hq_ne, natDegree_X_sub_C, add_comm]
        omega
      let g : Fin (m + 1) → ℂ := fun j ↦ q.coeff j.1
      have hg_poly : binaryFormToPoly m g = q := by
        ext k; rw [coeff_binaryFormToPoly]
        by_cases hk : k < m + 1
        · simp [hk, g]
        · simp only [hk, ↓reduceDIte]
          exact (coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq_deg (by omega))).symm
      have hg_ne : g ≠ 0 := (binaryFormToPoly_ne_zero_iff m g).mp (hg_poly.symm ▸ hq_ne)
      obtain ⟨c, a', b', hc, hab', hgf⟩ := ih g hg_ne
      refine ⟨c, Fin.cons (-α) a', Fin.cons 1 b', hc, ?_, ?_⟩
      · intro i; refine Fin.cases (Or.inr one_ne_zero) hab' i
      · apply binaryFormToPoly_injective (m + 1)
        rw [binaryFormToPoly_smul, binaryFormToPoly_prodLinearForm, Fin.prod_univ_succ]
        have hg_eq : q = C c * ∏ i : Fin m, (C (b' i) * X + C (a' i)) := by
          rw [← hg_poly, hgf, binaryFormToPoly_smul, binaryFormToPoly_prodLinearForm]
        change p = _
        rw [hq, hg_eq]
        simp only [Fin.cons_zero, Fin.cons_succ, map_one, one_mul, map_neg]
        ring

lemma rootMultiplicity_prod_linear {d : ℕ} {a b : Fin d → ℂ}
    (hab : ∀ i, a i ≠ 0 ∨ b i ≠ 0) {u v : ℂ} (huv : u ≠ 0 ∨ v ≠ 0) :
    binaryFormRootMult d (prodLinearForm b a) u v =
      (Finset.univ.filter fun i : Fin d ↦ a i * u + b i * v = 0).card := by
  have hlin_ne : ∀ i : Fin d, C (b i) * X + C (a i) ≠ 0 := by
    intro i h0
    rcases hab i with ha | hb
    · have := congrArg (fun p : ℂ[X] ↦ p.coeff 0) h0; simp [ha] at this
    · have := congrArg (fun p : ℂ[X] ↦ p.coeff 1) h0; simp [hb] at this
  have hf_ne : prodLinearForm b a ≠ 0 :=
    (binaryFormToPoly_ne_zero_iff d _).mp (by
      rw [binaryFormToPoly_prodLinearForm]
      exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hlin_ne i)
  by_cases hu : u = 0
  · subst hu
    have hv : v ≠ 0 := huv.resolve_left (not_not.mpr rfl)
    rw [binaryFormRootMult_of_u_eq_zero hf_ne hv, binaryFormToPoly_prodLinearForm,
      Polynomial.natDegree_prod _ _ (fun i _ ↦ hlin_ne i)]
    have hterm : ∀ i : Fin d, (C (b i) * X + C (a i)).natDegree = if b i = 0 then 0 else 1 := by
      intro i
      by_cases hb : b i = 0
      · simp [hb]
      · simp only [hb, ↓reduceIte]
        rw [natDegree_add_eq_left_of_natDegree_lt] <;> simp [natDegree_C_mul hb]
    have hsum_deg : ∑ i : Fin d, (C (b i) * X + C (a i)).natDegree =
        (Finset.univ.filter fun i : Fin d ↦ b i ≠ 0).card := by
      simp_rw [hterm]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin d ↦ b i = 0)]
      have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ b i = 0),
          (if b i = 0 then 0 else 1) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
      have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ ¬b i = 0),
          (if b i = 0 then 0 else 1) = (Finset.univ.filter fun i : Fin d ↦ b i ≠ 0).card := by
        trans ∑ _i ∈ Finset.univ.filter (fun i : Fin d ↦ ¬b i = 0), 1
        · exact Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
        · simp [Finset.sum_const]
      omega
    rw [hsum_deg]
    have hfilter : (Finset.univ.filter fun i : Fin d ↦ a i * 0 + b i * v = 0) =
        Finset.univ.filter fun i : Fin d ↦ b i = 0 := by
      ext i; simp [hv]
    rw [hfilter]
    have hcomp : (Finset.univ.filter fun i : Fin d ↦ b i = 0).card +
        (Finset.univ.filter fun i : Fin d ↦ b i ≠ 0).card = d := by
      have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin d)))
        (p := fun i : Fin d ↦ b i = 0)
      simpa [Finset.card_univ, Fintype.card_fin] using h
    omega
  · rw [binaryFormRootMult_of_u_ne_zero hf_ne hu, binaryFormToPoly_prodLinearForm]
    have hmult_prod : ∀ (s : Finset (Fin d)),
        (∏ i ∈ s, (C (b i) * X + C (a i))).rootMultiplicity (v / u) =
          ∑ i ∈ s, (C (b i) * X + C (a i)).rootMultiplicity (v / u) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        rw [Finset.prod_insert hi, Finset.sum_insert hi,
          rootMultiplicity_mul (mul_ne_zero (hlin_ne i)
            (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hlin_ne j)), ih]
    rw [hmult_prod]
    have hterm : ∀ i : Fin d,
        (C (b i) * X + C (a i)).rootMultiplicity (v / u) =
          if a i * u + b i * v = 0 then 1 else 0 := by
      intro i
      by_cases hzero : a i * u + b i * v = 0
      · simp only [hzero, ↓reduceIte]
        have hb_ne : b i ≠ 0 := by
          intro hb; rw [hb, zero_mul, add_zero] at hzero
          exact (hab i).elim (fun ha ↦ ha ((mul_eq_zero.mp hzero).resolve_right hu))
            (fun hb' ↦ hb' hb)
        have hfac : C (b i) * X + C (a i) = C (b i) * (X - C (v / u)) := by
          have ha_eq : a i = -(b i * (v / u)) := by
            field_simp [hu]; linear_combination hzero
          rw [ha_eq, mul_sub, ← map_mul, map_neg]; ring
        rw [hfac, rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr hb_ne) (X_sub_C_ne_zero _)),
          rootMultiplicity_C, zero_add, rootMultiplicity_X_sub_C]
        simp
      · simp only [hzero, ↓reduceIte]
        refine rootMultiplicity_eq_zero ?_
        simp only [IsRoot.def, eval_add, eval_mul, eval_C, eval_X]
        intro hev; apply hzero
        have := congrArg (· * u) hev
        field_simp [hu] at this
        linear_combination this
    simp_rw [hterm, Finset.sum_boole, Nat.cast_id]

/-- Two unit-norm vectors `(a₁, b₁)` and `(a₂, b₂)` in `ℂ²` with vanishing determinant
`a₁ * b₂ - a₂ * b₁ = 0` differ by a unit complex scalar. -/
lemma unit_linear_proportional_of_det_zero {a₁ b₁ a₂ b₂ : ℂ}
    (h1 : ‖a₁‖ ^ 2 + ‖b₁‖ ^ 2 = 1) (h2 : ‖a₂‖ ^ 2 + ‖b₂‖ ^ 2 = 1)
    (hdet : a₁ * b₂ - a₂ * b₁ = 0) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ a₁ = z * a₂ ∧ b₁ = z * b₂ := by
  by_cases ha2 : a₂ = 0
  · have hb2 : b₂ ≠ 0 := fun hb ↦ by simp [ha2, hb] at h2
    have ha1 : a₁ = 0 := by
      rw [ha2, zero_mul, sub_zero] at hdet; exact (mul_eq_zero.mp hdet).resolve_right hb2
    refine ⟨b₁ / b₂, ?_, by simp [ha1, ha2], by rw [div_mul_cancel₀ _ hb2]⟩
    rw [norm_div]
    have hb1n : ‖b₁‖ = 1 := by
      rw [ha1, norm_zero, zero_pow two_ne_zero, zero_add] at h1
      nlinarith [norm_nonneg b₁]
    have hb2n : ‖b₂‖ = 1 := by
      rw [ha2, norm_zero, zero_pow two_ne_zero, zero_add] at h2
      nlinarith [norm_nonneg b₂]
    rw [hb1n, hb2n, div_one]
  · let z : ℂ := a₁ / a₂
    have ha1 : a₁ = z * a₂ := (div_mul_cancel₀ _ ha2).symm
    have hb1 : b₁ = z * b₂ := by simp only [z]; field_simp [ha2]; linear_combination -hdet
    refine ⟨z, ?_, ha1, hb1⟩
    rw [ha1, hb1, norm_mul, norm_mul, mul_pow, mul_pow, ← mul_add, h2, mul_one] at h1
    nlinarith [norm_nonneg z]

/-- Every nonzero complex binary form of degree `d` factors in coefficient space as
`f = c • prodLinearForm b a` with `c ≠ 0` and `‖a i‖² + ‖b i‖² = 1`. -/
theorem exists_unit_prodLinearForm {d : ℕ} (f : Fin (d + 1) → ℂ) (hf : f ≠ 0) :
    ∃ (c : ℂ) (a b : Fin d → ℂ),
      c ≠ 0 ∧
      (∀ i, ‖a i‖ ^ 2 + ‖b i‖ ^ 2 = 1) ∧
      f = c • prodLinearForm b a := by
  obtain ⟨c₀, a₀, b₀, hc₀, hab₀, hf_eq⟩ := exists_linear_factorization_raw d f hf
  let r : Fin d → ℝ := fun i ↦ Real.sqrt (‖a₀ i‖ ^ 2 + ‖b₀ i‖ ^ 2)
  have hr_pos : ∀ i, 0 < r i := fun i ↦ by
    apply Real.sqrt_pos.mpr
    rcases hab₀ i with ha | hb
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr ha)) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (norm_pos_iff.mpr hb))
  have hr_ne : ∀ i, (r i : ℂ) ≠ 0 := fun i ↦ Complex.ofReal_ne_zero.mpr (hr_pos i).ne'
  let a : Fin d → ℂ := fun i ↦ a₀ i / (r i : ℂ)
  let b : Fin d → ℂ := fun i ↦ b₀ i / (r i : ℂ)
  let c : ℂ := c₀ * ∏ i : Fin d, (r i : ℂ)
  have hc_ne : c ≠ 0 := mul_ne_zero hc₀ (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hr_ne i)
  have hnorm : ∀ i, ‖a i‖ ^ 2 + ‖b i‖ ^ 2 = 1 := fun i ↦ by
    have hsq : r i ^ 2 = ‖a₀ i‖ ^ 2 + ‖b₀ i‖ ^ 2 :=
      Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
    simp only [a, b, norm_div, Complex.norm_real, Real.norm_of_nonneg (hr_pos i).le, div_pow]
    rw [← add_div, ← hsq, div_self (pow_ne_zero 2 (hr_pos i).ne')]
  have hprod_eq : f = c • prodLinearForm b a := by
    apply binaryFormToPoly_injective d
    rw [hf_eq, binaryFormToPoly_smul, binaryFormToPoly_smul,
      binaryFormToPoly_prodLinearForm, binaryFormToPoly_prodLinearForm]
    simp only [c, map_mul, map_prod, mul_assoc]
    congr 1
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hri := hr_ne i
    simp only [a, b]
    rw [mul_add, ← mul_assoc, ← map_mul, ← map_mul, mul_div_cancel₀ _ hri, mul_div_cancel₀ _ hri]
  exact ⟨c, a, b, hc_ne, hnorm, hprod_eq⟩

/-- Every nonzero complex binary form of degree `d` factors as
$c \prod_{i=1}^d (a_i s + b_i t)$ with $c \neq 0$, normalized linear forms
$\|a_i\|^2 + \|b_i\|^2 = 1$, and exact projective root multiplicity counting. -/
theorem exists_unit_linear_factorization {d : ℕ} (f : Fin (d + 1) → ℂ) (hf : f ≠ 0) :
    ∃ (c : ℂ) (a b : Fin d → ℂ),
      c ≠ 0 ∧
      (∀ i, ‖a i‖ ^ 2 + ‖b i‖ ^ 2 = 1) ∧
      (∀ s t : ℂ, AlgebraicGeometry.evalBinaryForm d f s t =
        c * ∏ i : Fin d, (a i * s + b i * t)) ∧
      (∀ u v : ℂ, (u, v) ≠ (0, 0) →
        binaryFormRootMult d f u v =
          (Finset.univ.filter fun i : Fin d ↦ a i * u + b i * v = 0).card) := by
  obtain ⟨c, a, b, hc_ne, hnorm, hprod_eq⟩ := exists_unit_prodLinearForm f hf
  refine ⟨c, a, b, hc_ne, hnorm, ?_, ?_⟩
  · intro s t
    rw [hprod_eq, evalBinaryForm_smul, evalBinaryForm_prodLinearForm]
  · intro u v huv
    have hab : ∀ i, a i ≠ 0 ∨ b i ≠ 0 := fun i ↦ by
      by_contra h; push Not at h
      have := hnorm i; simp [h.1, h.2] at this
    have huv' : u ≠ 0 ∨ v ≠ 0 := by
      by_contra h; push Not at h; exact huv (Prod.ext h.1 h.2)
    rw [hprod_eq, binaryFormRootMult_smul_form d hc_ne, rootMultiplicity_prod_linear hab huv']

/-- Canonical proportionality class assignment `cls : Fin d → Fin d` for unit-norm linear forms:
`cls i = cls j ↔ a i * b j - a j * b i = 0`, and `cls` is idempotent (`cls (cls i) = cls i`). -/
lemma exists_canonical_root_classes {d : ℕ} (a b : Fin d → ℂ)
    (hnorm : ∀ i, ‖a i‖ ^ 2 + ‖b i‖ ^ 2 = 1) :
    ∃ cls : Fin d → Fin d,
      (∀ i j, cls i = cls j ↔ a i * b j - a j * b i = 0) ∧
      (∀ i, cls (cls i) = cls i) := by
  classical
  let rel : Fin d → Fin d → Prop := fun i j ↦ a i * b j - a j * b i = 0
  have hrefl : ∀ i, rel i i := fun i ↦ sub_self _
  have hsymm : ∀ i j, rel i j → rel j i := fun i j h ↦ by
    simp only [rel] at h ⊢; linear_combination -h
  have htrans : ∀ i j k, rel i j → rel j k → rel i k := fun i j k hij hjk ↦ by
    simp only [rel] at hij hjk ⊢
    by_cases haj : a j = 0
    · have hbj : b j ≠ 0 := by
        intro hb; have := hnorm j; simp [haj, hb] at this
      have hai : a i = 0 := by
        rw [haj, zero_mul, sub_zero] at hij; exact (mul_eq_zero.mp hij).resolve_right hbj
      have hak : a k = 0 := by
        rw [haj, zero_mul, zero_sub, neg_eq_zero] at hjk
        exact (mul_eq_zero.mp hjk).resolve_right hbj
      simp [hai, hak]
    · exact mul_right_cancel₀ haj (by linear_combination a i * hjk + a k * hij)
  let cls : Fin d → Fin d := fun i ↦
    Finset.min' (Finset.univ.filter (fun j : Fin d ↦ rel i j))
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrefl i⟩⟩
  have hmem_self : ∀ x, rel x (cls x) := fun x ↦
    (Finset.mem_filter.mp (Finset.min'_mem _ _)).2
  have hiff : ∀ i j, cls i = cls j ↔ rel i j := fun i j ↦ by
    constructor
    · intro heq
      exact htrans i (cls i) j (hmem_self i) (hsymm j (cls i) (heq ▸ hmem_self j))
    · intro hij
      have hset : Finset.univ.filter (fun k : Fin d ↦ rel i k) =
          Finset.univ.filter (fun k : Fin d ↦ rel j k) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun hik ↦ htrans j i k (hsymm i j hij) hik, fun hjk ↦ htrans i j k hij hjk⟩
      simp only [cls, hset]
  exact ⟨cls, hiff, fun i ↦ (hiff (cls i) i).mpr (hsymm i (cls i) (hmem_self i))⟩

/-- $\mathrm{GL}_2(\mathbb{C})$-equivariance of projective root multiplicity under linear
substitution `Polynomial.binaryFormSubst`. -/
theorem binaryFormRootMult_subst {d : ℕ} (M : Matrix (Fin 2) (Fin 2) ℂ) (hM : M.det ≠ 0)
    (f : Fin (d + 1) → ℂ) (u v : ℂ) :
    binaryFormRootMult d (binaryFormSubst d M f) u v =
      binaryFormRootMult d f (M 0 0 * u + M 0 1 * v) (M 1 0 * u + M 1 1 * v) := by
  by_cases hf : f = 0
  · simp [hf]
  by_cases huv : (u, v) = (0, 0)
  · rcases Prod.mk.inj huv with ⟨rfl, rfl⟩; simp
  obtain ⟨c₀, a₀, b₀, hc₀, hab₀, hf_eq⟩ := exists_linear_factorization_raw d f hf
  have huv' : u ≠ 0 ∨ v ≠ 0 := by
    by_contra h; push Not at h; exact huv (Prod.ext h.1 h.2)
  have hMuv : M 0 0 * u + M 0 1 * v ≠ 0 ∨ M 1 0 * u + M 1 1 * v ≠ 0 := by
    by_contra h; push Not at h
    have hdet_eq : M.det = M 0 0 * M 1 1 - M 0 1 * M 1 0 := Matrix.det_fin_two M
    rcases huv' with hu | hv
    · apply hM; rw [hdet_eq]
      exact mul_right_cancel₀ hu (by linear_combination M 1 1 * h.1 - M 0 1 * h.2)
    · apply hM; rw [hdet_eq]
      exact mul_right_cancel₀ hv (by linear_combination -M 1 0 * h.1 + M 0 0 * h.2)
  let b' : Fin d → ℂ := fun i ↦ M 0 1 * a₀ i + M 1 1 * b₀ i
  let a' : Fin d → ℂ := fun i ↦ M 0 0 * a₀ i + M 1 0 * b₀ i
  have hab' : ∀ i, a' i ≠ 0 ∨ b' i ≠ 0 := fun i ↦ by
    by_contra h; push Not at h
    have hdet_eq : M.det = M 0 0 * M 1 1 - M 0 1 * M 1 0 := Matrix.det_fin_two M
    rcases hab₀ i with ha | hb
    · apply hM; rw [hdet_eq]
      exact mul_right_cancel₀ ha (by linear_combination M 1 1 * h.1 - M 1 0 * h.2)
    · apply hM; rw [hdet_eq]
      exact mul_right_cancel₀ hb (by linear_combination -M 0 1 * h.1 + M 0 0 * h.2)
  rw [hf_eq, binaryFormSubst_smul, binaryFormSubst_prodLinearForm,
    binaryFormRootMult_smul_form d hc₀, binaryFormRootMult_smul_form d hc₀,
    rootMultiplicity_prod_linear hab' huv', rootMultiplicity_prod_linear hab₀ hMuv]
  congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, a', b']
  constructor <;> intro h <;> linear_combination h

/-- Maximal projective root multiplicity of a degree-`d` complex binary form `f` over
`[u : v] ∈ ℙ¹(ℂ)` (defined as `0` when `f = 0`). -/
noncomputable def maxRootMult (d : ℕ) (f : Fin (d + 1) → ℂ) : ℕ :=
  sSup {m : ℕ | ∃ u v : ℂ, (u, v) ≠ (0, 0) ∧ binaryFormRootMult d f u v = m}

/-- Maximal complex projective root multiplicity of a real degree-`d` binary form `f`. -/
noncomputable def maxComplexRootMult (d : ℕ) (f : Fin (d + 1) → ℝ) : ℕ :=
  maxRootMult d (fun k ↦ (f k : ℂ))

lemma maxRootMult_def (d : ℕ) (f : Fin (d + 1) → ℂ) :
    maxRootMult d f =
      sSup {m : ℕ | ∃ u v : ℂ, (u, v) ≠ (0, 0) ∧ binaryFormRootMult d f u v = m} := rfl

lemma maxComplexRootMult_def (d : ℕ) (f : Fin (d + 1) → ℝ) :
    maxComplexRootMult d f = maxRootMult d (fun k ↦ (f k : ℂ)) := rfl

lemma binaryFormRootMult_le_maxRootMult (d : ℕ) (f : Fin (d + 1) → ℂ)
    {u v : ℂ} (huv : (u, v) ≠ (0, 0)) :
    binaryFormRootMult d f u v ≤ maxRootMult d f := by
  refine le_csSup ⟨d, ?_⟩ ⟨u, v, huv, rfl⟩
  rintro _ ⟨u', v', _, rfl⟩
  exact binaryFormRootMult_le d f u' v'

lemma maxRootMult_le (d : ℕ) (f : Fin (d + 1) → ℂ) : maxRootMult d f ≤ d := by
  refine csSup_le ⟨binaryFormRootMult d f 1 0, 1, 0, by simp, rfl⟩ ?_
  rintro _ ⟨u, v, _, rfl⟩
  exact binaryFormRootMult_le d f u v

/-- A binary form `f` has a projective root of multiplicity at least `m` if and only if
`m ≤ maxRootMult d f`. -/
theorem le_maxRootMult_iff {d : ℕ} (f : Fin (d + 1) → ℂ) (m : ℕ) :
    (∃ u v : ℂ, (u, v) ≠ (0, 0) ∧ m ≤ binaryFormRootMult d f u v) ↔ m ≤ maxRootMult d f := by
  constructor
  · rintro ⟨u, v, huv, hm⟩
    exact hm.trans (binaryFormRootMult_le_maxRootMult d f huv)
  · intro hm
    let S : Set ℕ := {k : ℕ | ∃ u v : ℂ, (u, v) ≠ (0, 0) ∧ binaryFormRootMult d f u v = k}
    have hne : S.Nonempty := ⟨binaryFormRootMult d f 1 0, 1, 0, by simp, rfl⟩
    have hbdd : BddAbove S := ⟨d, by rintro _ ⟨u, v, _, rfl⟩; exact binaryFormRootMult_le d f u v⟩
    have hmem : maxRootMult d f ∈ S := Nat.sSup_mem hne hbdd
    rcases hmem with ⟨u, v, huv, heq⟩
    exact ⟨u, v, huv, heq ▸ hm⟩

lemma binaryFormRootMult_conj {d : ℕ} (f : Fin (d + 1) → ℝ) (u v : ℂ) :
    binaryFormRootMult d (fun k ↦ (f k : ℂ)) (conj u) (conj v) =
      binaryFormRootMult d (fun k ↦ (f k : ℂ)) u v := by
  let fC : Fin (d + 1) → ℂ := fun k ↦ (f k : ℂ)
  by_cases hf : fC = 0
  · simp [fC, hf]
  have hmap : (binaryFormToPoly d fC).map (starRingEnd ℂ) = binaryFormToPoly d fC := by
    rw [map_binaryFormToPoly]; congr 1; ext k; simp [fC]
  by_cases hu : u = 0
  · subst hu
    by_cases hv : v = 0
    · subst hv; simp
    · rw [map_zero, binaryFormRootMult_of_u_eq_zero hf (by simpa using hv),
        binaryFormRootMult_of_u_eq_zero hf hv]
  · rw [binaryFormRootMult_of_u_ne_zero hf (by simpa using hu),
      binaryFormRootMult_of_u_ne_zero hf hu, ← map_div₀]
    have hpoly_ne : binaryFormToPoly d fC ≠ 0 := (binaryFormToPoly_ne_zero_iff d fC).mpr hf
    refine le_antisymm ?_ ?_
    · rw [le_rootMultiplicity_iff hpoly_ne]
      have hdvd := pow_rootMultiplicity_dvd (binaryFormToPoly d fC) ((starRingEnd ℂ) (v / u))
      have hdvd' := Polynomial.map_dvd (starRingEnd ℂ) hdvd
      rw [hmap, Polynomial.map_pow, Polynomial.map_sub, map_X, map_C, Complex.conj_conj] at hdvd'
      exact hdvd'
    · rw [le_rootMultiplicity_iff hpoly_ne]
      have hdvd := pow_rootMultiplicity_dvd (binaryFormToPoly d fC) (v / u)
      have hdvd' := Polynomial.map_dvd (starRingEnd ℂ) hdvd
      rw [hmap, Polynomial.map_pow, Polynomial.map_sub, map_X, map_C] at hdvd'
      exact hdvd'

/-- If a nonzero real degree-`d` binary form has a complex projective root `[u : v]` of
multiplicity strictly exceeding `d / 2`, then `[u : v]` is defined over `ℝ`: there exist real
`(u₀, v₀) ≠ (0, 0)` and nonzero `c : ℂ` with `u = c * u₀` and `v = c * v₀`. -/
theorem exists_real_root_of_two_mul_rootMult_gt {d : ℕ} (f : Fin (d + 1) → ℝ) (hf : f ≠ 0)
    {u v : ℂ} (huv : (u, v) ≠ (0, 0))
    (hgt : d < 2 * binaryFormRootMult d (fun k ↦ (f k : ℂ)) u v) :
    ∃ (u₀ v₀ : ℝ) (c : ℂ), (u₀, v₀) ≠ (0, 0) ∧ c ≠ 0 ∧ u = c * u₀ ∧ v = c * v₀ := by
  let fC : Fin (d + 1) → ℂ := fun k ↦ (f k : ℂ)
  have hfC : fC ≠ 0 := fun h ↦ hf (_root_.funext fun k ↦ Complex.ofReal_injective (congrFun h k))
  by_cases hu : u = 0
  · subst hu
    have hv : v ≠ 0 := fun h ↦ huv (Prod.ext rfl h)
    exact ⟨0, 1, v, by simp, hv, by simp, by simp⟩
  · have hconj_eq : (starRingEnd ℂ) (v / u) = v / u := by
      by_contra hne
      let p := binaryFormToPoly d fC
      have hp_ne : p ≠ 0 := (binaryFormToPoly_ne_zero_iff d fC).mpr hfC
      have h1 : p.rootMultiplicity (v / u) = binaryFormRootMult d fC u v :=
        (binaryFormRootMult_of_u_ne_zero hfC hu v).symm
      have h2 : p.rootMultiplicity ((starRingEnd ℂ) (v / u)) = binaryFormRootMult d fC u v := by
        rw [map_div₀, ← binaryFormRootMult_of_u_ne_zero hfC (by simpa using hu),
          binaryFormRootMult_conj]
      have hcop : IsCoprime (X - C (v / u)) (X - C ((starRingEnd ℂ) (v / u))) :=
        isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hne)))
      have hdvd : (X - C (v / u)) ^ binaryFormRootMult d fC u v *
          (X - C ((starRingEnd ℂ) (v / u))) ^ binaryFormRootMult d fC u v ∣ p :=
        (hcop.pow).mul_dvd (h1 ▸ pow_rootMultiplicity_dvd p _) (h2 ▸ pow_rootMultiplicity_dvd p _)
      have hdeg := Polynomial.natDegree_le_of_dvd hdvd hp_ne
      rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _)) (pow_ne_zero _ (X_sub_C_ne_zero _)),
        natDegree_pow, natDegree_pow, natDegree_X_sub_C, natDegree_X_sub_C, mul_one] at hdeg
      have hpd : p.natDegree ≤ d := natDegree_binaryFormToPoly_le d fC
      have hgt' : d < 2 * binaryFormRootMult d fC u v := hgt
      omega
    have him : (v / u).im = 0 := by
      have h := congrArg Complex.im hconj_eq
      simp only [Complex.conj_im] at h; linarith
    refine ⟨1, (v / u).re, u, by simp, hu, by simp, ?_⟩
    have hvu : v / u = ((v / u).re : ℂ) := Complex.ext rfl (by simp [him])
    rw [← hvu, mul_div_cancel₀ _ hu]

end ProjectiveMultiplicity

/-! ### Section 2: Sublevel Set Estimates for One and Two Linear Forms -/

section LinearFormSublevel

/-- Truncated positive logarithm $\log^+(x) = \max(1, \log x)$, uniformly bounded below by `1`. -/
noncomputable def logPlus (x : ℝ) : ℝ := max 1 (Real.log x)

lemma logPlus_def (x : ℝ) : logPlus x = max 1 (Real.log x) := rfl

lemma one_le_logPlus (x : ℝ) : 1 ≤ logPlus x := le_max_left 1 _

lemma logPlus_pos (x : ℝ) : 0 < logPlus x := lt_of_lt_of_le zero_lt_one (one_le_logPlus x)

lemma log_le_logPlus (x : ℝ) : Real.log x ≤ logPlus x := le_max_right 1 _

lemma logPlus_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : logPlus x ≤ logPlus y :=
  max_le_max_left 1 (Real.log_le_log hx hxy)

lemma logPlus_mul_le {A x : ℝ} (hA : 1 ≤ A) (hx : 0 < x) :
    logPlus (A * x) ≤ (1 + Real.log A) * logPlus x := by
  have hlogA : 0 ≤ Real.log A := Real.log_nonneg hA
  have hlp : 1 ≤ logPlus x := one_le_logPlus x
  rw [logPlus_def]
  refine max_le ?_ ?_
  · nlinarith
  · rw [Real.log_mul (lt_of_lt_of_le zero_lt_one hA).ne' hx.ne']
    have hxlog := log_le_logPlus x
    nlinarith

private lemma volume_sublevel_one_coord {M δ : ℝ} (hδ : 0 < δ) :
    volume {p : ℝ × ℝ | p.1 ∈ Icc (-M) M ∧ p.2 ∈ Icc (-M) M ∧ |p.1| ≤ δ} ≤
      ENNReal.ofReal (4 * M * δ) := by
  have hsub : {p : ℝ × ℝ | p.1 ∈ Icc (-M) M ∧ p.2 ∈ Icc (-M) M ∧ |p.1| ≤ δ} ⊆
      Icc (-δ) δ ×ˢ Icc (-M) M := fun p ⟨_, hp2, hp1⟩ ↦ ⟨abs_le.mp hp1, hp2⟩
  refine (measure_mono hsub).trans ?_
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
    ← ENNReal.ofReal_mul (by linarith)]
  refine ENNReal.ofReal_le_ofReal ?_
  linarith

lemma volume_preimage_linearMap_prod (T : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))
    (hT : LinearMap.det T ≠ 0) (s : Set (ℝ × ℝ)) :
    volume (T ⁻¹' s) = ENNReal.ofReal |(LinearMap.det T)⁻¹| * volume s := by
  have : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod]; infer_instance
  exact Measure.addHaar_preimage_linearMap volume hT s

lemma det_prod_linearMap (a b c d : ℝ) :
    LinearMap.det ({ toFun := fun p : ℝ × ℝ ↦ (a * p.1 + b * p.2, c * p.1 + d * p.2)
                     map_add' := fun p q ↦ by ext <;> simp <;> ring
                     map_smul' := fun r p ↦ by ext <;> simp <;> ring } :
        (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) = a * d - c * b := by
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ) _, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]
  ring

lemma exists_real_part_linear_form (a b : ℂ) :
    ∃ (c₁ c₂ : ℝ),
      (max ‖a‖ ‖b‖) / 2 ≤ max |c₁| |c₂| ∧
      |c₁| + |c₂| ≤ ‖a‖ + ‖b‖ ∧
      ∀ s t : ℝ, |c₁ * s + c₂ * t| ≤ ‖a * (s : ℂ) + b * (t : ℂ)‖ := by
  have hre_im : ∀ z : ℂ, ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im
  have hre_le : ∀ s t : ℝ, |a.re * s + b.re * t| ≤ ‖a * (s : ℂ) + b * (t : ℂ)‖ := fun s t ↦ by
    have hre : (a * (s : ℂ) + b * (t : ℂ)).re = a.re * s + b.re * t := by simp
    rw [← hre]; exact Complex.abs_re_le_norm _
  have him_le : ∀ s t : ℝ, |a.im * s + b.im * t| ≤ ‖a * (s : ℂ) + b * (t : ℂ)‖ := fun s t ↦ by
    have him : (a * (s : ℂ) + b * (t : ℂ)).im = a.im * s + b.im * t := by simp
    rw [← him]; exact Complex.abs_im_le_norm _
  have hsum_re : |a.re| + |b.re| ≤ ‖a‖ + ‖b‖ :=
    add_le_add (Complex.abs_re_le_norm a) (Complex.abs_re_le_norm b)
  have hsum_im : |a.im| + |b.im| ≤ ‖a‖ + ‖b‖ :=
    add_le_add (Complex.abs_im_le_norm a) (Complex.abs_im_le_norm b)
  by_cases hcmp : ‖b‖ ≤ ‖a‖
  · rw [max_eq_left hcmp]
    by_cases hri : |a.im| ≤ |a.re|
    · exact ⟨a.re, b.re, (by linarith [hre_im a] : ‖a‖ / 2 ≤ |a.re|).trans (le_max_left _ _),
        hsum_re, hre_le⟩
    · exact ⟨a.im, b.im, (by linarith [hre_im a] : ‖a‖ / 2 ≤ |a.im|).trans (le_max_left _ _),
        hsum_im, him_le⟩
  · push Not at hcmp
    rw [max_eq_right hcmp.le]
    by_cases hri : |b.im| ≤ |b.re|
    · exact ⟨a.re, b.re, (by linarith [hre_im b] : ‖b‖ / 2 ≤ |b.re|).trans (le_max_right _ _),
        hsum_re, hre_le⟩
    · exact ⟨a.im, b.im, (by linarith [hre_im b] : ‖b‖ / 2 ≤ |b.im|).trans (le_max_right _ _),
        hsum_im, him_le⟩

/-- Sublevel set bound on `[-1, 1]²` for a single nonzero complex linear form `a * s + b * t`. -/
theorem volume_sublevel_one_linear_form {a b : ℂ} (hab : (a, b) ≠ (0, 0)) {δ : ℝ} (hδ : 0 < δ) :
    volume {p : ℝ × ℝ | p.1 ∈ Icc (-1) 1 ∧ p.2 ∈ Icc (-1) 1 ∧
        ‖a * (p.1 : ℂ) + b * (p.2 : ℂ)‖ ≤ δ} ≤
      ENNReal.ofReal (16 * (max 1 (‖a‖ + ‖b‖)) / max ‖a‖ ‖b‖ * δ) := by
  have hmax_pos : 0 < max ‖a‖ ‖b‖ := by
    by_contra h; push Not at h
    have ha0 : a = 0 := norm_le_zero_iff.mp ((le_max_left _ _).trans h)
    have hb0 : b = 0 := norm_le_zero_iff.mp ((le_max_right _ _).trans h)
    exact hab (Prod.ext ha0 hb0)
  let M : ℝ := max 1 (‖a‖ + ‖b‖)
  have hM1 : 1 ≤ M := le_max_left 1 _
  obtain ⟨c₁, c₂, hmaxc, hsumc_raw, hle⟩ := exists_real_part_linear_form a b
  have hsumc : |c₁| + |c₂| ≤ M := hsumc_raw.trans (le_max_right 1 _)
  let u₂ : ℝ := if |c₂| ≤ |c₁| then 0 else 1
  let v₂ : ℝ := if |c₂| ≤ |c₁| then 1 else 0
  let T : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun p ↦ (c₁ * p.1 + c₂ * p.2, u₂ * p.1 + v₂ * p.2)
      map_add' := fun p q ↦ by ext <;> simp <;> ring
      map_smul' := fun r p ↦ by ext <;> simp <;> ring }
  have hdet : |LinearMap.det T| = max |c₁| |c₂| := by
    rw [det_prod_linearMap]
    by_cases h : |c₂| ≤ |c₁|
    · simp [u₂, v₂, h]
    · push Not at h; simp [u₂, v₂, h.not_ge, max_eq_right h.le]
  have hdet_pos : 0 < |LinearMap.det T| :=
    lt_of_lt_of_le (half_pos hmax_pos) (hdet ▸ hmaxc)
  have hdet_ne : LinearMap.det T ≠ 0 := abs_pos.mp hdet_pos
  have hsub : {p : ℝ × ℝ | p.1 ∈ Icc (-1) 1 ∧ p.2 ∈ Icc (-1) 1 ∧
      ‖a * (p.1 : ℂ) + b * (p.2 : ℂ)‖ ≤ δ} ⊆
      T ⁻¹' {q : ℝ × ℝ | q.1 ∈ Icc (-M) M ∧ q.2 ∈ Icc (-M) M ∧ |q.1| ≤ δ} := by
    intro p ⟨hp1, hp2, hnorm⟩
    have h1 : |p.1| ≤ 1 := abs_le.mpr hp1
    have h2 : |p.2| ≤ 1 := abs_le.mpr hp2
    have hlin : |c₁ * p.1 + c₂ * p.2| ≤ M := by
      calc |c₁ * p.1 + c₂ * p.2| ≤ |c₁ * p.1| + |c₂ * p.2| := abs_add_le _ _
        _ = |c₁| * |p.1| + |c₂| * |p.2| := by rw [abs_mul, abs_mul]
        _ ≤ |c₁| * 1 + |c₂| * 1 := add_le_add (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
            (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
        _ ≤ M := by linarith
    have hlin2 : |u₂ * p.1 + v₂ * p.2| ≤ M := by
      by_cases h : |c₂| ≤ |c₁|
      · simp only [u₂, v₂, h, ↓reduceIte, zero_mul, one_mul, zero_add]; exact h2.trans hM1
      · simp only [u₂, v₂, h, ↓reduceIte, one_mul, zero_mul, add_zero]; exact h1.trans hM1
    exact ⟨abs_le.mp hlin, abs_le.mp hlin2, (hle p.1 p.2).trans hnorm⟩
  refine (measure_mono hsub).trans ?_
  rw [volume_preimage_linearMap_prod T hdet_ne]
  refine (mul_le_mul_of_nonneg_left (volume_sublevel_one_coord hδ) bot_le).trans ?_
  rw [← ENNReal.ofReal_mul (abs_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [abs_inv, hdet]
  have h1 : (max |c₁| |c₂|)⁻¹ ≤ (max ‖a‖ ‖b‖ / 2)⁻¹ :=
    inv_anti₀ (half_pos hmax_pos) hmaxc
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have h2 : (max |c₁| |c₂|)⁻¹ * (4 * M * δ) ≤ (max ‖a‖ ‖b‖ / 2)⁻¹ * (4 * M * δ) :=
    mul_le_mul_of_nonneg_right h1 (by positivity)
  calc (max |c₁| |c₂|)⁻¹ * (4 * M * δ)
      ≤ (max ‖a‖ ‖b‖ / 2)⁻¹ * (4 * M * δ) := h2
    _ = 8 * (M / max ‖a‖ ‖b‖ * δ) := by field_simp [hmax_pos.ne']; ring
    _ ≤ 16 * (M / max ‖a‖ ‖b‖ * δ) := by
        have : 0 ≤ M / max ‖a‖ ‖b‖ * δ := by positivity
        linarith
    _ = 16 * M / max ‖a‖ ‖b‖ * δ := by ring

private lemma volume_hyperbola_box {M δ : ℝ} (hM : 0 < M) (hδ : 0 < δ) :
    volume {q : ℝ × ℝ | q.1 ∈ Icc (-M) M ∧ q.2 ∈ Icc (-M) M ∧ |q.1| * |q.2| ≤ δ} ≤
      ENNReal.ofReal (8 * δ * logPlus (M ^ 2 / δ)) := by
  by_cases hbig : M ^ 2 ≤ δ
  · have hsub : {q : ℝ × ℝ | q.1 ∈ Icc (-M) M ∧ q.2 ∈ Icc (-M) M ∧ |q.1| * |q.2| ≤ δ} ⊆
        Icc (-M) M ×ˢ Icc (-M) M := fun q hq ↦ ⟨hq.1, hq.2.1⟩
    refine (measure_mono hsub).trans ?_
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
      ← ENNReal.ofReal_mul (by linarith)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hlp := one_le_logPlus (M ^ 2 / δ)
    nlinarith
  · push Not at hbig
    let A : Set (ℝ × ℝ) := {q | q.1 ∈ Icc (-M) M ∧ q.2 ∈ Icc (-M) M ∧ |q.1| ≤ δ / M}
    let B : Set (ℝ × ℝ) := {q | q.1 ∈ Icc (-M) M ∧ δ / M < |q.1| ∧ |q.2| ≤ δ / |q.1|}
    have hcov : {q : ℝ × ℝ | q.1 ∈ Icc (-M) M ∧ q.2 ∈ Icc (-M) M ∧ |q.1| * |q.2| ≤ δ} ⊆ A ∪ B := by
      intro q ⟨hq1, hq2, hmul⟩
      by_cases hx : |q.1| ≤ δ / M
      · exact Or.inl ⟨hq1, hq2, hx⟩
      · push Not at hx
        refine Or.inr ⟨hq1, hx, ?_⟩
        have hxpos : 0 < |q.1| := lt_trans (div_pos hδ hM) hx
        exact (le_div_iff₀ hxpos).mpr (by rw [mul_comm]; exact hmul)
    have hA : volume A ≤ ENNReal.ofReal (4 * δ) := by
      have h1 := volume_sublevel_one_coord (M := M) (div_pos hδ hM)
      have heq : 4 * M * (δ / M) = 4 * δ := by field_simp [hM.ne']
      rwa [heq] at h1
    have hB_meas : MeasurableSet B :=
      (measurableSet_Icc.preimage measurable_fst).inter
        ((measurableSet_lt measurable_const (continuous_abs.measurable.comp measurable_fst)).inter
          (measurableSet_le (continuous_abs.measurable.comp measurable_snd)
            (measurable_const.div (continuous_abs.measurable.comp measurable_fst))))
    have hdm_pos : 0 < δ / M := div_pos hδ hM
    have hdm_lt : δ / M < M := (div_lt_iff₀ hM).mpr (by nlinarith)
    have hB : volume B ≤ ENNReal.ofReal (4 * δ * Real.log (M ^ 2 / δ)) := by
      rw [Measure.volume_eq_prod, Measure.prod_apply hB_meas]
      let g : ℝ → ENNReal := fun x ↦
        (Ioc (δ / M) M).indicator (fun x ↦ ENNReal.ofReal (2 * δ / x)) x +
        (Ico (-M) (-(δ / M))).indicator (fun x ↦ ENNReal.ofReal (2 * δ / (-x))) x
      have hslice : ∀ x : ℝ, volume {y : ℝ | (x, y) ∈ B} ≤ g x := by
        intro x
        by_cases hx : x ∈ Icc (-M) M ∧ δ / M < |x|
        · have hset : {y : ℝ | (x, y) ∈ B} = Icc (-(δ / |x|)) (δ / |x|) := by
            ext y; simp only [B, mem_ofPred_eq, mem_Icc, abs_le]
            exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hx.1, hx.2, h⟩⟩
          rw [hset, Real.volume_Icc, show δ / |x| - -(δ / |x|) = 2 * δ / |x| by ring]
          rcases le_or_gt 0 x with h0 | h0
          · have h1 : x ∈ Ioc (δ / M) M := by rw [abs_of_nonneg h0] at hx; exact ⟨hx.2, hx.1.2⟩
            have h2 : x ∉ Ico (-M) (-(δ / M)) := fun hc ↦ by linarith [hc.2, hdm_pos]
            simp only [g, indicator_of_mem h1, indicator_of_notMem h2, add_zero, abs_of_nonneg h0]
            exact le_rfl
          · have h2 : x ∈ Ico (-M) (-(δ / M)) := by
              rw [abs_of_neg h0] at hx; exact ⟨hx.1.1, by linarith⟩
            have h1 : x ∉ Ioc (δ / M) M := fun hc ↦ by linarith [hc.1, hdm_pos]
            simp only [g, indicator_of_notMem h1, indicator_of_mem h2, zero_add, abs_of_neg h0]
            exact le_rfl
        · have hemp : {y : ℝ | (x, y) ∈ B} = ∅ := by
            ext y; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
            rintro ⟨h1, h2, _⟩; exact hx ⟨h1, h2⟩
          rw [hemp, measure_empty]; exact bot_le
      refine (lintegral_mono hslice).trans ?_
      change ∫⁻ x, ((Ioc (δ / M) M).indicator (fun x ↦ ENNReal.ofReal (2 * δ / x)) x +
          (Ico (-M) (-(δ / M))).indicator (fun x ↦ ENNReal.ofReal (2 * δ / (-x))) x) ≤ _
      rw [lintegral_add_left (Measurable.indicator (by fun_prop) measurableSet_Ioc),
        lintegral_indicator measurableSet_Ioc, lintegral_indicator measurableSet_Ico]
      have hcalc : ∫ x in (δ / M)..M, 2 * δ / x = 2 * δ * Real.log (M ^ 2 / δ) := by
        have h1 : (fun x : ℝ ↦ 2 * δ / x) = fun x : ℝ ↦ (2 * δ) * x⁻¹ := by
          ext x; exact div_eq_mul_inv _ _
        rw [h1, intervalIntegral.integral_const_mul, integral_inv_of_pos hdm_pos hM]
        congr 2; field_simp [hM.ne', hδ.ne']
      have hint1 : ∫⁻ x in Ioc (δ / M) M, ENNReal.ofReal (2 * δ / x) =
          ENNReal.ofReal (2 * δ * Real.log (M ^ 2 / δ)) := by
        have hcont : ContinuousOn (fun x : ℝ ↦ 2 * δ / x) (Icc (δ / M) M) :=
          continuousOn_const.div continuousOn_id fun x hx ↦ (lt_of_lt_of_le hdm_pos hx.1).ne'
        have hint_on : IntegrableOn (fun x : ℝ ↦ 2 * δ / x) (Ioc (δ / M) M) volume :=
          hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
        rw [← ofReal_integral_eq_lintegral_ofReal hint_on
          (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦
            div_nonneg (by positivity) (lt_trans hdm_pos hx.1).le),
          ← intervalIntegral.integral_of_le hdm_lt.le, hcalc]
      have hint2 : ∫⁻ x in Ico (-M) (-(δ / M)), ENNReal.ofReal (2 * δ / (-x)) =
          ENNReal.ofReal (2 * δ * Real.log (M ^ 2 / δ)) := by
        rw [Measure.restrict_congr_set Ico_ae_eq_Ioc]
        have hcont : ContinuousOn (fun x : ℝ ↦ 2 * δ / (-x)) (Icc (-M) (-(δ / M))) :=
          continuousOn_const.div continuousOn_neg fun x hx ↦ by
            have : x ≤ -(δ / M) := hx.2; linarith
        have hint_on : IntegrableOn (fun x : ℝ ↦ 2 * δ / (-x)) (Ioc (-M) (-(δ / M))) volume :=
          hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
        rw [← ofReal_integral_eq_lintegral_ofReal hint_on
          (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦
            div_nonneg (by positivity) (by linarith [hx.2])),
          ← intervalIntegral.integral_of_le (by linarith : -M ≤ -(δ / M))]
        have hcomp : ∫ x in (-M)..(-(δ / M)), 2 * δ / (-x) = ∫ x in (δ / M)..M, 2 * δ / x := by
          rw [intervalIntegral.integral_comp_neg (a := -M) (b := -(δ / M))
            (f := fun x : ℝ ↦ 2 * δ / x), neg_neg, neg_neg]
        rw [hcomp, hcalc]
      have hlog_nn : 0 ≤ 2 * δ * Real.log (M ^ 2 / δ) :=
        mul_nonneg (by positivity) (Real.log_nonneg ((one_le_div hδ).mpr hbig.le))
      rw [hint1, hint2, ← ENNReal.ofReal_add hlog_nn hlog_nn]
      refine ENNReal.ofReal_le_ofReal ?_; linarith
    refine (measure_mono hcov).trans ((measure_union_le A B).trans ?_)
    refine (add_le_add hA hB).trans ?_
    have hlog_nn : 0 ≤ 4 * δ * Real.log (M ^ 2 / δ) :=
      mul_nonneg (by positivity) (Real.log_nonneg ((one_le_div hδ).mpr hbig.le))
    rw [← ENNReal.ofReal_add (by positivity) hlog_nn]
    refine ENNReal.ofReal_le_ofReal ?_
    have hlp1 := one_le_logPlus (M ^ 2 / δ)
    have hlp2 := log_le_logPlus (M ^ 2 / δ)
    nlinarith

private lemma exists_real_parts_det_ge (a₁ b₁ a₂ b₂ : ℂ) :
    ∃ (u₁ v₁ u₂ v₂ : ℝ),
      ‖a₁ * b₂ - a₂ * b₁‖ / 4 ≤ |u₁ * v₂ - u₂ * v₁| ∧
      |u₁| + |v₁| ≤ ‖a₁‖ + ‖b₁‖ ∧
      |u₂| + |v₂| ≤ ‖a₂‖ + ‖b₂‖ ∧
      (∀ s t : ℝ, |u₁ * s + v₁ * t| ≤ ‖a₁ * (s : ℂ) + b₁ * (t : ℂ)‖) ∧
      (∀ s t : ℝ, |u₂ * s + v₂ * t| ≤ ‖a₂ * (s : ℂ) + b₂ * (t : ℂ)‖) := by
  let d₁ : ℝ := a₁.re * b₂.re - a₂.re * b₁.re
  let d₂ : ℝ := a₁.im * b₂.im - a₂.im * b₁.im
  let d₃ : ℝ := a₁.re * b₂.im - a₂.im * b₁.re
  let d₄ : ℝ := a₁.im * b₂.re - a₂.re * b₁.im
  have hre : (a₁ * b₂ - a₂ * b₁).re = d₁ - d₂ := by
    simp only [d₁, d₂, Complex.sub_re, Complex.mul_re]; ring
  have him : (a₁ * b₂ - a₂ * b₁).im = d₃ + d₄ := by
    simp only [d₃, d₄, Complex.sub_im, Complex.mul_im]; ring
  have hnorm : ‖a₁ * b₂ - a₂ * b₁‖ ≤ |d₁| + |d₂| + |d₃| + |d₄| := by
    calc ‖a₁ * b₂ - a₂ * b₁‖
        ≤ |(a₁ * b₂ - a₂ * b₁).re| + |(a₁ * b₂ - a₂ * b₁).im| :=
          Complex.norm_le_abs_re_add_abs_im _
      _ = |d₁ - d₂| + |d₃ + d₄| := by rw [hre, him]
      _ ≤ (|d₁| + |d₂|) + (|d₃| + |d₄|) := add_le_add (abs_sub _ _) (abs_add_le _ _)
      _ = |d₁| + |d₂| + |d₃| + |d₄| := by ring
  have hbound : ∀ x₁ x₂ : ℂ, ∀ s t : ℝ,
      |x₁.re * s + x₂.re * t| ≤ ‖x₁ * (s : ℂ) + x₂ * (t : ℂ)‖ ∧
      |x₁.im * s + x₂.im * t| ≤ ‖x₁ * (s : ℂ) + x₂ * (t : ℂ)‖ := fun x₁ x₂ s t ↦ by
    constructor
    · have h : (x₁ * (s : ℂ) + x₂ * (t : ℂ)).re = x₁.re * s + x₂.re * t := by simp
      rw [← h]; exact Complex.abs_re_le_norm _
    · have h : (x₁ * (s : ℂ) + x₂ * (t : ℂ)).im = x₁.im * s + x₂.im * t := by simp
      rw [← h]; exact Complex.abs_im_le_norm _
  have hmax : ‖a₁ * b₂ - a₂ * b₁‖ / 4 ≤ max (max |d₁| |d₂|) (max |d₃| |d₄|) := by
    have h1 : |d₁| ≤ max (max |d₁| |d₂|) (max |d₃| |d₄|) :=
      (le_max_left _ _).trans (le_max_left _ _)
    have h2 : |d₂| ≤ max (max |d₁| |d₂|) (max |d₃| |d₄|) :=
      (le_max_right _ _).trans (le_max_left _ _)
    have h3 : |d₃| ≤ max (max |d₁| |d₂|) (max |d₃| |d₄|) :=
      (le_max_left _ _).trans (le_max_right _ _)
    have h4 : |d₄| ≤ max (max |d₁| |d₂|) (max |d₃| |d₄|) :=
      (le_max_right _ _).trans (le_max_right _ _)
    linarith
  rcases le_total (max |d₃| |d₄|) (max |d₁| |d₂|) with h12 | h34
  · rw [max_eq_left h12] at hmax
    rcases le_total |d₂| |d₁| with h1 | h2
    · rw [max_eq_left h1] at hmax
      exact ⟨a₁.re, b₁.re, a₂.re, b₂.re, hmax,
        add_le_add (Complex.abs_re_le_norm _) (Complex.abs_re_le_norm _),
        add_le_add (Complex.abs_re_le_norm _) (Complex.abs_re_le_norm _),
        fun s t ↦ (hbound a₁ b₁ s t).1, fun s t ↦ (hbound a₂ b₂ s t).1⟩
    · rw [max_eq_right h2] at hmax
      exact ⟨a₁.im, b₁.im, a₂.im, b₂.im, hmax,
        add_le_add (Complex.abs_im_le_norm _) (Complex.abs_im_le_norm _),
        add_le_add (Complex.abs_im_le_norm _) (Complex.abs_im_le_norm _),
        fun s t ↦ (hbound a₁ b₁ s t).2, fun s t ↦ (hbound a₂ b₂ s t).2⟩
  · rw [max_eq_right h34] at hmax
    rcases le_total |d₄| |d₃| with h3 | h4
    · rw [max_eq_left h3] at hmax
      exact ⟨a₁.re, b₁.re, a₂.im, b₂.im, hmax,
        add_le_add (Complex.abs_re_le_norm _) (Complex.abs_re_le_norm _),
        add_le_add (Complex.abs_im_le_norm _) (Complex.abs_im_le_norm _),
        fun s t ↦ (hbound a₁ b₁ s t).1, fun s t ↦ (hbound a₂ b₂ s t).2⟩
    · rw [max_eq_right h4] at hmax
      exact ⟨a₁.im, b₁.im, a₂.re, b₂.re, hmax,
        add_le_add (Complex.abs_im_le_norm _) (Complex.abs_im_le_norm _),
        add_le_add (Complex.abs_re_le_norm _) (Complex.abs_re_le_norm _),
        fun s t ↦ (hbound a₁ b₁ s t).2, fun s t ↦ (hbound a₂ b₂ s t).1⟩

/-- Explicit two-linear-form sublevel set estimate on `[-1, 1]²`: for linearly independent complex
linear forms $L_1(s, t) = a_1 s + b_1 t$ and $L_2(s, t) = a_2 s + b_2 t$ with
$D = a_1 b_2 - a_2 b_1 \neq 0$ and $M = \max(1, \|a_1\| + \|b_1\|, \|a_2\| + \|b_2\|)$,
$$|\{(s, t) \in [-1, 1]^2 : \|L_1(s, t)\| \cdot \|L_2(s, t)\| \le \delta\}|
  \le \frac{32}{\|D\|} \delta \log^+(M^2 / \delta).$$ -/
theorem volume_sublevel_two_linear_forms {a₁ b₁ a₂ b₂ : ℂ} (hD : a₁ * b₂ - a₂ * b₁ ≠ 0)
    {δ : ℝ} (hδ : 0 < δ) :
    volume {p : ℝ × ℝ | p.1 ∈ Icc (-1) 1 ∧ p.2 ∈ Icc (-1) 1 ∧
        ‖a₁ * (p.1 : ℂ) + b₁ * (p.2 : ℂ)‖ * ‖a₂ * (p.1 : ℂ) + b₂ * (p.2 : ℂ)‖ ≤ δ} ≤
      ENNReal.ofReal (32 / ‖a₁ * b₂ - a₂ * b₁‖ * δ *
        logPlus ((max 1 (max (‖a₁‖ + ‖b₁‖) (‖a₂‖ + ‖b₂‖))) ^ 2 / δ)) := by
  let M : ℝ := max 1 (max (‖a₁‖ + ‖b₁‖) (‖a₂‖ + ‖b₂‖))
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have hDpos : 0 < ‖a₁ * b₂ - a₂ * b₁‖ := norm_pos_iff.mpr hD
  obtain ⟨u₁, v₁, u₂, v₂, hdet_lb, hsum1, hsum2, hle1, hle2⟩ :=
    exists_real_parts_det_ge a₁ b₁ a₂ b₂
  let T : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun p ↦ (u₁ * p.1 + v₁ * p.2, u₂ * p.1 + v₂ * p.2)
      map_add' := fun p q ↦ by ext <;> simp <;> ring
      map_smul' := fun r p ↦ by ext <;> simp <;> ring }
  have hdet_eq : LinearMap.det T = u₁ * v₂ - u₂ * v₁ := det_prod_linearMap u₁ v₁ u₂ v₂
  have hdet_ne : LinearMap.det T ≠ 0 :=
    abs_pos.mp (by rw [hdet_eq]; exact lt_of_lt_of_le (by positivity) hdet_lb)
  have hsub : {p : ℝ × ℝ | p.1 ∈ Icc (-1) 1 ∧ p.2 ∈ Icc (-1) 1 ∧
      ‖a₁ * (p.1 : ℂ) + b₁ * (p.2 : ℂ)‖ * ‖a₂ * (p.1 : ℂ) + b₂ * (p.2 : ℂ)‖ ≤ δ} ⊆
      T ⁻¹' {q : ℝ × ℝ | q.1 ∈ Icc (-M) M ∧ q.2 ∈ Icc (-M) M ∧ |q.1| * |q.2| ≤ δ} := by
    intro p ⟨hp1, hp2, hprod⟩
    have h1 : |p.1| ≤ 1 := abs_le.mpr hp1
    have h2 : |p.2| ≤ 1 := abs_le.mpr hp2
    have hq1 : |u₁ * p.1 + v₁ * p.2| ≤ M := by
      calc |u₁ * p.1 + v₁ * p.2| ≤ |u₁| * |p.1| + |v₁| * |p.2| := by
            rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
        _ ≤ |u₁| * 1 + |v₁| * 1 := add_le_add (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
            (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
        _ ≤ ‖a₁‖ + ‖b₁‖ := by linarith
        _ ≤ M := (le_max_left _ _).trans (le_max_right 1 _)
    have hq2 : |u₂ * p.1 + v₂ * p.2| ≤ M := by
      calc |u₂ * p.1 + v₂ * p.2| ≤ |u₂| * |p.1| + |v₂| * |p.2| := by
            rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
        _ ≤ |u₂| * 1 + |v₂| * 1 := add_le_add (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
            (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
        _ ≤ ‖a₂‖ + ‖b₂‖ := by linarith
        _ ≤ M := (le_max_right _ _).trans (le_max_right 1 _)
    exact ⟨abs_le.mp hq1, abs_le.mp hq2,
      (mul_le_mul (hle1 p.1 p.2) (hle2 p.1 p.2) (abs_nonneg _) (norm_nonneg _)).trans hprod⟩
  refine (measure_mono hsub).trans ?_
  rw [volume_preimage_linearMap_prod T hdet_ne]
  refine (mul_le_mul_of_nonneg_left (volume_hyperbola_box hMpos hδ) bot_le).trans ?_
  rw [← ENNReal.ofReal_mul (abs_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [abs_inv, hdet_eq]
  have hinv : |u₁ * v₂ - u₂ * v₁|⁻¹ ≤ (‖a₁ * b₂ - a₂ * b₁‖ / 4)⁻¹ :=
    inv_anti₀ (by positivity) hdet_lb
  have hlp_nonneg : 0 ≤ 8 * δ * logPlus (M ^ 2 / δ) :=
    mul_nonneg (by positivity) (logPlus_pos _).le
  calc |u₁ * v₂ - u₂ * v₁|⁻¹ * (8 * δ * logPlus (M ^ 2 / δ))
      ≤ (‖a₁ * b₂ - a₂ * b₁‖ / 4)⁻¹ * (8 * δ * logPlus (M ^ 2 / δ)) :=
        mul_le_mul_of_nonneg_right hinv hlp_nonneg
    _ = 32 / ‖a₁ * b₂ - a₂ * b₁‖ * δ * logPlus (M ^ 2 / δ) := by
        field_simp [hDpos.ne']; ring

private lemma volume_asym_box {M μ ν δ : ℝ} (hM : 0 < M) (hν : 0 < ν) (hμν : ν < μ)
    (hδ : 0 < δ) :
    volume {q : ℝ × ℝ | q.1 ∈ Icc (-M) M ∧ q.2 ∈ Icc (-M) M ∧
        |q.1| ^ μ * |q.2| ^ ν ≤ δ} ≤
      ENNReal.ofReal (4 * M ^ (1 - ν / μ) * (1 + 1 / (1 - ν / μ)) * δ ^ (1 / μ)) := by
  have hμ : 0 < μ := lt_trans hν hμν
  have h1sub : 0 < 1 - ν / μ := sub_pos.mpr ((div_lt_one hμ).mpr hμν)
  let S : Set (ℝ × ℝ) := {q | q.1 ∈ Icc (-M) M ∧ q.2 ∈ Icc (-M) M ∧ |q.1| ^ μ * |q.2| ^ ν ≤ δ}
  have hS_meas : MeasurableSet S :=
    (measurableSet_Icc.preimage measurable_fst).inter
      ((measurableSet_Icc.preimage measurable_snd).inter
        (measurableSet_le
          (((continuous_abs.measurable.comp measurable_fst).pow_const μ).mul
            ((continuous_abs.measurable.comp measurable_snd).pow_const ν))
          measurable_const))
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm hS_meas]
  have hslice : ∀ y : ℝ, y ≠ 0 →
      volume {x : ℝ | (x, y) ∈ S} ≤
        if y ∈ Icc (-M) M then ENNReal.ofReal (2 * δ ^ (1 / μ) * |y| ^ (-(ν / μ))) else 0 := by
    intro y hy
    by_cases hyM : y ∈ Icc (-M) M
    · simp only [hyM, ↓reduceIte]
      have hy_pos : 0 < |y| := abs_pos.mpr hy
      have hsub : {x : ℝ | (x, y) ∈ S} ⊆
          Icc (-(δ ^ (1 / μ) * |y| ^ (-(ν / μ)))) (δ ^ (1 / μ) * |y| ^ (-(ν / μ))) := by
        intro x ⟨_, _, hmul⟩
        rw [mem_Icc, ← abs_le]
        have h1 : |x| ^ μ ≤ δ * |y| ^ (-ν) := by
          rw [Real.rpow_neg hy_pos.le, ← div_eq_mul_inv,
            le_div_iff₀ (Real.rpow_pos_of_pos hy_pos ν)]
          exact hmul
        have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg x) μ) h1
          (by positivity : (0 : ℝ) ≤ 1 / μ)
        rw [← Real.rpow_mul (abs_nonneg x), mul_one_div_cancel hμ.ne', Real.rpow_one,
          Real.mul_rpow hδ.le (Real.rpow_nonneg hy_pos.le _),
          ← Real.rpow_mul hy_pos.le, show -ν * (1 / μ) = -(ν / μ) by ring] at h2
        exact h2
      refine (measure_mono hsub).trans ?_
      rw [Real.volume_Icc]
      refine ENNReal.ofReal_le_ofReal ?_; ring_nf; rfl
    · simp only [hyM, ↓reduceIte]
      have hemp : {x : ℝ | (x, y) ∈ S} = ∅ := by
        ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rintro ⟨_, h2, _⟩; exact hyM h2
      rw [hemp, measure_empty]
  have hae : (fun y : ℝ ↦ volume {x : ℝ | (x, y) ∈ S}) ≤ᵐ[volume]
      fun y : ℝ ↦ if y ∈ Icc (-M) M then
        ENNReal.ofReal (2 * δ ^ (1 / μ) * |y| ^ (-(ν / μ))) else 0 := by
    have hzero : ∀ᵐ y : ℝ ∂volume, y ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hzero] with y hy; exact hslice y hy
  refine (lintegral_mono_ae hae).trans ?_
  have heq_ind : (fun y : ℝ ↦ if y ∈ Icc (-M) M then
        ENNReal.ofReal (2 * δ ^ (1 / μ) * |y| ^ (-(ν / μ))) else 0) =
      (Icc (-M) M).indicator (fun y ↦ ENNReal.ofReal (2 * δ ^ (1 / μ) * |y| ^ (-(ν / μ)))) := by
    ext y; by_cases h : y ∈ Icc (-M) M <;> simp [h]
  rw [heq_ind, lintegral_indicator measurableSet_Icc]
  have hIcc_split : ∫⁻ y in Icc (-M) M, ENNReal.ofReal (2 * δ ^ (1 / μ) * |y| ^ (-(ν / μ))) =
      (∫⁻ y in Ioc 0 M, ENNReal.ofReal (2 * δ ^ (1 / μ) * y ^ (-(ν / μ)))) +
      (∫⁻ y in Ioc (-M) 0, ENNReal.ofReal (2 * δ ^ (1 / μ) * (-y) ^ (-(ν / μ)))) := by
    have hunion : Ioc (-M) 0 ∪ Ioc 0 M = Ioc (-M) M := Ioc_union_Ioc_eq_Ioc (by linarith) hM.le
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm, ← hunion,
      lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl), add_comm]
    congr 1
    · exact setLIntegral_congr_fun measurableSet_Ioc fun y hy ↦ by rw [abs_of_pos hy.1]
    · exact setLIntegral_congr_fun measurableSet_Ioc fun y hy ↦ by rw [abs_of_nonpos hy.2]
  rw [hIcc_split]
  have hexp_eq : -(ν / μ) + 1 = 1 - ν / μ := by ring
  have hint_pos : ∫⁻ y in Ioc 0 M, ENNReal.ofReal (2 * δ ^ (1 / μ) * y ^ (-(ν / μ))) =
      ENNReal.ofReal (2 * δ ^ (1 / μ) * (M ^ (1 - ν / μ) / (1 - ν / μ))) := by
    have hint_rpow : IntervalIntegrable (fun y : ℝ ↦ y ^ (-(ν / μ))) volume 0 M :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have hint_on : IntegrableOn (fun y : ℝ ↦ 2 * δ ^ (1 / μ) * y ^ (-(ν / μ))) (Ioc 0 M) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hM.le).mp (hint_rpow.const_mul _)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_on
      (ae_restrict_of_forall_mem measurableSet_Ioc fun y hy ↦
        mul_nonneg (by positivity) (Real.rpow_nonneg hy.1.le _)),
      ← intervalIntegral.integral_of_le hM.le, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith)), hexp_eq, Real.zero_rpow h1sub.ne', sub_zero]
  have hint_neg : ∫⁻ y in Ioc (-M) 0, ENNReal.ofReal (2 * δ ^ (1 / μ) * (-y) ^ (-(ν / μ))) =
      ENNReal.ofReal (2 * δ ^ (1 / μ) * (M ^ (1 - ν / μ) / (1 - ν / μ))) := by
    have hneg_meas : Measure.map Neg.neg (volume : Measure ℝ) = volume :=
      Measure.IsNegInvariant.neg_eq_self
    have hpre : Neg.neg ⁻¹' Ioc 0 M = Ico (-M) 0 := by
      ext x; simp only [mem_preimage, mem_Ioc, mem_Ico]
      constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    have heq_neg : ∫⁻ y in Ioc (-M) 0, ENNReal.ofReal (2 * δ ^ (1 / μ) * (-y) ^ (-(ν / μ))) =
        ∫⁻ y in Ioc 0 M, ENNReal.ofReal (2 * δ ^ (1 / μ) * y ^ (-(ν / μ))) := by
      symm
      calc ∫⁻ y in Ioc 0 M, ENNReal.ofReal (2 * δ ^ (1 / μ) * y ^ (-(ν / μ)))
          = ∫⁻ y in Ioc 0 M, ENNReal.ofReal (2 * δ ^ (1 / μ) * y ^ (-(ν / μ)))
              ∂Measure.map Neg.neg volume := by rw [hneg_meas]
        _ = ∫⁻ x in Neg.neg ⁻¹' Ioc 0 M,
              ENNReal.ofReal (2 * δ ^ (1 / μ) * (-x) ^ (-(ν / μ))) :=
            setLIntegral_map measurableSet_Ioc (by fun_prop) measurable_neg
        _ = ∫⁻ x in Ioc (-M) 0, ENNReal.ofReal (2 * δ ^ (1 / μ) * (-x) ^ (-(ν / μ))) := by
            rw [hpre, Measure.restrict_congr_set Ico_ae_eq_Ioc]
    rw [heq_neg, hint_pos]
  rw [hint_pos, hint_neg, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : 0 ≤ M ^ (1 - ν / μ) * δ ^ (1 / μ) := by positivity
  have h2 : 2 * δ ^ (1 / μ) * (M ^ (1 - ν / μ) / (1 - ν / μ)) +
      2 * δ ^ (1 / μ) * (M ^ (1 - ν / μ) / (1 - ν / μ)) =
      4 * M ^ (1 - ν / μ) * (1 / (1 - ν / μ)) * δ ^ (1 / μ) := by ring
  linarith

/-- Asymmetric two-linear-form sublevel set estimate on `[-1, 1]²`: when `0 < ν < μ` and
$a_1 b_2 - a_2 b_1 \neq 0$, there is no logarithmic loss and the sublevel set
$\|L_1(s, t)\|^\mu \|L_2(s, t)\|^\nu \le \delta$ has measure $O(\delta^{1/\mu})$. -/
theorem volume_sublevel_two_linear_forms_rpow {a₁ b₁ a₂ b₂ : ℂ} (hD : a₁ * b₂ - a₂ * b₁ ≠ 0)
    {μ ν : ℝ} (hν : 0 < ν) (hμν : ν < μ) {δ : ℝ} (hδ : 0 < δ) :
    volume {p : ℝ × ℝ | p.1 ∈ Icc (-1) 1 ∧ p.2 ∈ Icc (-1) 1 ∧
        ‖a₁ * (p.1 : ℂ) + b₁ * (p.2 : ℂ)‖ ^ μ *
          ‖a₂ * (p.1 : ℂ) + b₂ * (p.2 : ℂ)‖ ^ ν ≤ δ} ≤
      ENNReal.ofReal (16 / ‖a₁ * b₂ - a₂ * b₁‖ *
        (max 1 (max (‖a₁‖ + ‖b₁‖) (‖a₂‖ + ‖b₂‖))) ^ (1 - ν / μ) *
        (1 + 1 / (1 - ν / μ)) * δ ^ (1 / μ)) := by
  let M : ℝ := max 1 (max (‖a₁‖ + ‖b₁‖) (‖a₂‖ + ‖b₂‖))
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have hμ : 0 < μ := lt_trans hν hμν
  have h1sub : 0 < 1 - ν / μ := sub_pos.mpr ((div_lt_one hμ).mpr hμν)
  have hDpos : 0 < ‖a₁ * b₂ - a₂ * b₁‖ := norm_pos_iff.mpr hD
  obtain ⟨u₁, v₁, u₂, v₂, hdet_lb, hsum1, hsum2, hle1, hle2⟩ :=
    exists_real_parts_det_ge a₁ b₁ a₂ b₂
  let T : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun p ↦ (u₁ * p.1 + v₁ * p.2, u₂ * p.1 + v₂ * p.2)
      map_add' := fun p q ↦ by ext <;> simp <;> ring
      map_smul' := fun r p ↦ by ext <;> simp <;> ring }
  have hdet_eq : LinearMap.det T = u₁ * v₂ - u₂ * v₁ := det_prod_linearMap u₁ v₁ u₂ v₂
  have hdet_ne : LinearMap.det T ≠ 0 :=
    abs_pos.mp (by rw [hdet_eq]; exact lt_of_lt_of_le (by positivity) hdet_lb)
  have hsub : {p : ℝ × ℝ | p.1 ∈ Icc (-1) 1 ∧ p.2 ∈ Icc (-1) 1 ∧
      ‖a₁ * (p.1 : ℂ) + b₁ * (p.2 : ℂ)‖ ^ μ *
        ‖a₂ * (p.1 : ℂ) + b₂ * (p.2 : ℂ)‖ ^ ν ≤ δ} ⊆
      T ⁻¹' {q : ℝ × ℝ | q.1 ∈ Icc (-M) M ∧ q.2 ∈ Icc (-M) M ∧
        |q.1| ^ μ * |q.2| ^ ν ≤ δ} := by
    intro p ⟨hp1, hp2, hprod⟩
    have h1 : |p.1| ≤ 1 := abs_le.mpr hp1
    have h2 : |p.2| ≤ 1 := abs_le.mpr hp2
    have hq1 : |u₁ * p.1 + v₁ * p.2| ≤ M := by
      calc |u₁ * p.1 + v₁ * p.2| ≤ |u₁| * |p.1| + |v₁| * |p.2| := by
            rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
        _ ≤ |u₁| * 1 + |v₁| * 1 := add_le_add (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
            (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
        _ ≤ ‖a₁‖ + ‖b₁‖ := by linarith
        _ ≤ M := (le_max_left _ _).trans (le_max_right 1 _)
    have hq2 : |u₂ * p.1 + v₂ * p.2| ≤ M := by
      calc |u₂ * p.1 + v₂ * p.2| ≤ |u₂| * |p.1| + |v₂| * |p.2| := by
            rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
        _ ≤ |u₂| * 1 + |v₂| * 1 := add_le_add (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
            (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
        _ ≤ ‖a₂‖ + ‖b₂‖ := by linarith
        _ ≤ M := (le_max_right _ _).trans (le_max_right 1 _)
    exact ⟨abs_le.mp hq1, abs_le.mp hq2,
      (mul_le_mul (Real.rpow_le_rpow (abs_nonneg _) (hle1 p.1 p.2) hμ.le)
        (Real.rpow_le_rpow (abs_nonneg _) (hle2 p.1 p.2) hν.le)
        (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _)).trans hprod⟩
  refine (measure_mono hsub).trans ?_
  rw [volume_preimage_linearMap_prod T hdet_ne]
  refine (mul_le_mul_of_nonneg_left (volume_asym_box hMpos hν hμν hδ) bot_le).trans ?_
  rw [← ENNReal.ofReal_mul (abs_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [abs_inv, hdet_eq]
  have hinv : |u₁ * v₂ - u₂ * v₁|⁻¹ ≤ (‖a₁ * b₂ - a₂ * b₁‖ / 4)⁻¹ :=
    inv_anti₀ (by positivity) hdet_lb
  have hpos_rhs : 0 ≤ 4 * M ^ (1 - ν / μ) * (1 + 1 / (1 - ν / μ)) * δ ^ (1 / μ) := by positivity
  calc |u₁ * v₂ - u₂ * v₁|⁻¹ * (4 * M ^ (1 - ν / μ) * (1 + 1 / (1 - ν / μ)) * δ ^ (1 / μ))
      ≤ (‖a₁ * b₂ - a₂ * b₁‖ / 4)⁻¹ *
          (4 * M ^ (1 - ν / μ) * (1 + 1 / (1 - ν / μ)) * δ ^ (1 / μ)) :=
        mul_le_mul_of_nonneg_right hinv hpos_rhs
    _ = 16 / ‖a₁ * b₂ - a₂ * b₁‖ * M ^ (1 - ν / μ) * (1 + 1 / (1 - ν / μ)) * δ ^ (1 / μ) := by
        field_simp [hDpos.ne']; ring

end LinearFormSublevel

/-! ### Section 3: Farkas Pairing Lemmas -/

section FarkasPairing

/-- **Clustered Farkas pairing lemma.** Given a finite vertex set `ι`, cluster assignment
`cls : ι → κ`, and nonnegative weights `w : ι → ℝ` whose total weight in every cluster is at most
half the total weight (`2 * ∑_{i ∈ cluster c} w i ≤ ∑_i w i`), there exist symmetric nonnegative
inter-cluster edge weights `α : ι → ι → ℝ` (`α i j = 0` whenever `cls i = cls j`) with row sums
`∑ j, α i j = w i`. -/
theorem exists_clustered_farkas_pairing {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (cls : ι → κ) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hbal : ∀ c : κ, 2 * ∑ i ∈ Finset.univ.filter (fun i ↦ cls i = c), w i ≤ ∑ i, w i) :
    ∃ α : ι → ι → ℝ,
      (∀ i j, 0 ≤ α i j) ∧
      (∀ i j, cls i = cls j → α i j = 0) ∧
      (∀ i j, α i j = α j i) ∧
      (∀ i, ∑ j, α i j = w i) := by
  classical
  let E := {p : ι × ι // cls p.1 ≠ cls p.2}
  let A : Matrix ι E ℝ := Matrix.of fun i e ↦
    (if i = e.1.1 then (1 : ℝ) else 0) + (if i = e.1.2 then 1 else 0)
  have hfeas : ∃ x : E → ℝ, 0 ≤ x ∧ A *ᵥ x = w := by
    rw [A.exists_nonneg_mulVec_eq_iff w]
    intro y hy
    have hpair : ∀ i j : ι, cls i ≠ cls j → 0 ≤ y i + y j := by
      intro i j hij
      let e : E := ⟨(i, j), hij⟩
      have he := hy e
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, A, Matrix.of_apply] at he
      have hsum : ∑ k : ι, ((if k = i then (1 : ℝ) else 0) + (if k = j then 1 else 0)) * y k =
          y i + y j := by simp [add_mul, Finset.sum_add_distrib]
      simpa [e, hsum] using he
    by_cases hall : ∀ i : ι, 0 ≤ y i
    · exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (hall i)
    · push Not at hall
      have hne : (Finset.univ : Finset ι).Nonempty := let ⟨i, _⟩ := hall; ⟨i, Finset.mem_univ i⟩
      obtain ⟨i₀, _, hi₀_min⟩ := Finset.exists_min_image Finset.univ y hne
      have hi₀_neg : y i₀ < 0 :=
        let ⟨i, hi⟩ := hall; lt_of_le_of_lt (hi₀_min i (Finset.mem_univ i)) hi
      let c₀ : κ := cls i₀
      have hother : ∀ j : ι, cls j ≠ c₀ → -y i₀ ≤ y j := fun j hj ↦ by
        linarith [hpair i₀ j (Ne.symm hj)]
      have hsplit : w ⬝ᵥ y =
          (∑ i ∈ Finset.univ.filter (fun i ↦ cls i = c₀), w i * y i) +
          (∑ i ∈ Finset.univ.filter (fun i ↦ cls i ≠ c₀), w i * y i) := by
        rw [dotProduct, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ cls i = c₀)]
      have h1 : (∑ i ∈ Finset.univ.filter (fun i ↦ cls i = c₀), w i) * y i₀ ≤
          ∑ i ∈ Finset.univ.filter (fun i ↦ cls i = c₀), w i * y i := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (hi₀_min i (Finset.mem_univ i)) (hw i)
      have h2 : (∑ i ∈ Finset.univ.filter (fun i ↦ cls i ≠ c₀), w i) * (-y i₀) ≤
          ∑ i ∈ Finset.univ.filter (fun i ↦ cls i ≠ c₀), w i * y i := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun i hi ↦
          mul_le_mul_of_nonneg_left (hother i (Finset.mem_filter.mp hi).2) (hw i)
      have htot : (∑ i ∈ Finset.univ.filter (fun i ↦ cls i = c₀), w i) +
          (∑ i ∈ Finset.univ.filter (fun i ↦ cls i ≠ c₀), w i) = ∑ i, w i :=
        Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ cls i = c₀) w
      have hbal₀ := hbal c₀
      rw [hsplit]
      nlinarith
  rcases hfeas with ⟨x, hx0, hAx⟩
  let α : ι → ι → ℝ := fun i j ↦
    if h : cls i ≠ cls j then x ⟨(i, j), h⟩ + x ⟨(j, i), h.symm⟩ else 0
  refine ⟨α, ?_, ?_, ?_, ?_⟩
  · intro i j
    dsimp only [α]; split_ifs with h
    · exact add_nonneg (hx0 _) (hx0 _)
    · exact le_rfl
  · intro i j h; simp [α, h]
  · intro i j
    dsimp only [α]; split_ifs with h1 h2 h2
    · ring
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · rfl
  · intro i
    have hi := congrFun hAx i
    rw [← hi]
    simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply]
    have hsum1 : ∑ e : E, (if i = e.1.1 then (1 : ℝ) else 0) * x e =
        ∑ j : ι, if h : cls i ≠ cls j then x ⟨(i, j), h⟩ else 0 := by
      have : ∀ e : E, (if i = e.1.1 then (1 : ℝ) else 0) * x e =
          if e.1.1 = i then x e else 0 := fun e ↦ by
        by_cases h : i = e.1.1 <;> simp [h, eq_comm]
      simp_rw [this, ← Finset.sum_filter]
      rw [← Finset.sum_filter_of_ne (p := fun j : ι ↦ cls i ≠ cls j) (fun j _ hj ↦ by
        intro hne; exact hj (by simp [hne]))]
      refine Finset.sum_bij (fun e _ ↦ e.1.2) ?_ ?_ ?_ ?_
      · intro e he
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2 ▸ e.2⟩
      · intro e₁ he₁ e₂ he₂ h2
        exact Subtype.ext (Prod.ext ((Finset.mem_filter.mp he₁).2.trans
          (Finset.mem_filter.mp he₂).2.symm) h2)
      · intro j hj
        exact ⟨⟨(i, j), (Finset.mem_filter.mp hj).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
      · intro e he
        have h1 : e.1.1 = i := (Finset.mem_filter.mp he).2
        have hne : cls i ≠ cls e.1.2 := h1 ▸ e.2
        rw [dite_eq_left hne]
        congr 1; exact Subtype.ext (Prod.ext h1 rfl)
    have hsum2 : ∑ e : E, (if i = e.1.2 then (1 : ℝ) else 0) * x e =
        ∑ j : ι, if h : cls i ≠ cls j then x ⟨(j, i), h.symm⟩ else 0 := by
      have : ∀ e : E, (if i = e.1.2 then (1 : ℝ) else 0) * x e =
          if e.1.2 = i then x e else 0 := fun e ↦ by
        by_cases h : i = e.1.2 <;> simp [h, eq_comm]
      simp_rw [this, ← Finset.sum_filter]
      rw [← Finset.sum_filter_of_ne (p := fun j : ι ↦ cls i ≠ cls j) (fun j _ hj ↦ by
        intro hne; exact hj (by simp [hne]))]
      refine Finset.sum_bij (fun e _ ↦ e.1.1) ?_ ?_ ?_ ?_
      · intro e he
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_filter.mp he).2 ▸ e.2).symm⟩
      · intro e₁ he₁ e₂ he₂ h1
        exact Subtype.ext (Prod.ext h1 ((Finset.mem_filter.mp he₁).2.trans
          (Finset.mem_filter.mp he₂).2.symm))
      · intro j hj
        exact ⟨⟨(j, i), (Finset.mem_filter.mp hj).2.symm⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
      · intro e he
        have h2 : e.1.2 = i := (Finset.mem_filter.mp he).2
        have hne : cls i ≠ cls e.1.1 := (h2 ▸ e.2).symm
        rw [dite_eq_left hne]
        congr 1; exact Subtype.ext (Prod.ext rfl h2)
    simp_rw [add_mul, Finset.sum_add_distrib, hsum1, hsum2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h : cls i ≠ cls j <;> simp [α, h]

/-- **Farkas pairing lemma for multiplicity profiles.** For `m : Fin N → ℕ` with `d = ∑ i, m i`
and `∀ i, 2 * m i ≤ d`, there exist symmetric nonnegative off-diagonal weights
`α : Fin N → Fin N → ℝ` with row sums `∑ j, α i j = m i`. -/
theorem exists_symmetric_farkas_pairing {N d : ℕ} (m : Fin N → ℕ)
    (hsum : ∑ i, m i = d) (hbal : ∀ i, 2 * m i ≤ d) :
    ∃ α : Fin N → Fin N → ℝ,
      (∀ i j, 0 ≤ α i j) ∧
      (∀ i, α i i = 0) ∧
      (∀ i j, α i j = α j i) ∧
      (∀ i, ∑ j, α i j = (m i : ℝ)) := by
  obtain ⟨α, h0, hdiag, hsym, hrow⟩ := exists_clustered_farkas_pairing
    (cls := id) (w := fun i : Fin N ↦ (m i : ℝ)) (fun i ↦ Nat.cast_nonneg _) (fun c ↦ by
      have hfilt : (Finset.univ.filter fun i : Fin N ↦ id i = c) = {c} := by ext i; simp
      rw [hfilt, Finset.sum_singleton]
      exact_mod_cast (hsum ▸ hbal c))
  exact ⟨α, h0, fun i ↦ hdiag i i rfl, hsym, hrow⟩

end FarkasPairing

end Polynomial
