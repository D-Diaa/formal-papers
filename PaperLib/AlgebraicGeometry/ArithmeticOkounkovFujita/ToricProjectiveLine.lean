module

public import PaperLib.AlgebraicGeometry.ArithmeticOkounkovFujita.LatticeVolumeLimit

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic

/-!
# Witness 1: Torically Metrized `𝒪(d)` on `ℙ¹_ℤ`

This module constructs an explicit, non-trivial norm-filtered graded algebra witnessing the
Boucksom–Chen–Yuan arithmetic volume formula in rank `1` over `ℚ`: the torically metrized line
bundle `𝒪(d)` on `ℙ¹_ℤ` (`toricProjLineBundle d`).

* **Canonical bundle `toricProjLineBundle d`**: graded linear series
  `series m = MvPolynomial.restrictTotalDegree (Fin 1) ℚ (d * m)` inside `MvPolynomial (Fin 1) ℚ`,
  integral sections `integralSections m = span_{𝓞 ℚ} {X₀^a | 0 ≤ a ≤ d * m}`, weighted `ℓ¹`
  archimedean sup-norm `max (∑ a ≤ dm, |c_a| exp(a - dm)) (∑ a ≤ dm, |c_a| exp(-a))`, and real
  scalar extension norm built via `TensorProduct.lift` coordinate projections.
* **Okounkov segment and piecewise-affine concave transform**: linear boundedness with constant `d`,
  identification of the Okounkov body with `[0, d] ⊆ Fin 1 → ℝ`, subgroup generation for `1 ≤ d`,
  and exact evaluation `concaveTransformReal = min (x 0) (d - x 0)` with corner at `d / 2`.
* **Direct box-counting vs. Boucksom–Chen integral**: direct box-count proof of
  `tendsto_h0Hat_toricProjLineBundle_direct`, computation of `2! * ∫_{[0, d]} max(G, 0) = d² / 2`,
  equivalence `arakelovVol 1 = 2! * ∫ Δ`, and concrete `d = 2` witness `arakelovVol 1 = 2`.

## Main declarations

* `AlgebraicGeometry.ArithmeticOkounkovFujita.toricProjLineBundle`,
  `AlgebraicGeometry.ArithmeticOkounkovFujita.mem_toricProjLineBundle_integralSections_iff`,
  `AlgebraicGeometry.ArithmeticOkounkovFujita.isLinearlyBounded_toricProjLineBundle`,
  `AlgebraicGeometry.ArithmeticOkounkovFujita.okounkovBody_toricProjLineBundle`,
  `AlgebraicGeometry.ArithmeticOkounkovFujita.hasBoundedBody_toricProjLineBundle`,
  `AlgebraicGeometry.ArithmeticOkounkovFujita.group_closure_semigroup_toricProjLineBundle`,
  `AlgebraicGeometry.ArithmeticOkounkovFujita.concaveTransformReal_toricProjLineBundle`,
  `AlgebraicGeometry.ArithmeticOkounkovFujita.tendsto_h0Hat_toricProjLineBundle_direct`,
  `AlgebraicGeometry.ArithmeticOkounkovFujita.arakelovVol_toricProjLineBundle_eq_integral`
  (plus `integral_max_concaveTransformReal_toricProjLineBundle`, `arakelovVol_toricProjLineBundle`,
  and `arakelovVol_toricProjLineBundle_two`).
-/

namespace AlgebraicGeometry.ArithmeticOkounkovFujita

open Filter MeasureTheory Module NumberField Set
open scoped NumberField TensorProduct Topology

public section

/-! ### 1. Univariate Polynomial Helpers and Weighted `ℓ¹` Norms -/

private lemma finOne_finsupp_eq_single (α : Fin 1 →₀ ℕ) : α = Finsupp.single 0 (α 0) :=
  Finsupp.ext fun i ↦ by rw [Fin.eq_zero i]; simp

private lemma le_of_coeff_single_ne_zero {n a : ℕ} {p : MvPolynomial (Fin 1) ℚ}
    (hp : p ∈ MvPolynomial.restrictTotalDegree (Fin 1) ℚ n)
    (ha : p.coeff (Finsupp.single 0 a) ≠ 0) : a ≤ n := by
  have hmem : Finsupp.single (0 : Fin 1) a ∈ p.support := MvPolynomial.mem_support_iff.mpr ha
  have hdeg := Finset.le_sup (f := fun s : Fin 1 →₀ ℕ ↦ s.sum fun _ e ↦ e) hmem
  rw [Finsupp.sum_single_index rfl] at hdeg
  exact hdeg.trans ((MvPolynomial.mem_restrictTotalDegree _ _ _).mp hp)

private lemma X_pow_mem_restrictTotalDegree {n a : ℕ} (ha : a ≤ n) :
    (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℚ) ^ a ∈
      MvPolynomial.restrictTotalDegree (Fin 1) ℚ n := by
  rw [MvPolynomial.mem_restrictTotalDegree, MvPolynomial.X_pow_eq_monomial]
  exact (MvPolynomial.totalDegree_monomial_le _ _).trans
    (by simpa [Finsupp.sum_single_index] using ha)

private noncomputable def toricMonom (n a : ℕ) (ha : a ≤ n) :
    MvPolynomial.restrictTotalDegree (Fin 1) ℚ n :=
  ⟨MvPolynomial.X 0 ^ a, X_pow_mem_restrictTotalDegree ha⟩

private lemma coeff_X_pow_single (a b : ℕ) :
    ((MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℚ) ^ a).coeff (Finsupp.single 0 b) =
      if a = b then 1 else 0 := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
  by_cases h : a = b
  · subst h; simp
  · simp [h]

private lemma restrictTotalDegree_eq_sum_range {n : ℕ} {p : MvPolynomial (Fin 1) ℚ}
    (hp : p ∈ MvPolynomial.restrictTotalDegree (Fin 1) ℚ n) :
    p = ∑ a ∈ Finset.range (n + 1),
      MvPolynomial.C (p.coeff (Finsupp.single 0 a)) * MvPolynomial.X (0 : Fin 1) ^ a := by
  ext α
  rw [finOne_finsupp_eq_single α, MvPolynomial.coeff_sum]
  have hterm : ∀ a ∈ Finset.range (n + 1),
      (MvPolynomial.C (p.coeff (Finsupp.single 0 a)) * MvPolynomial.X (0 : Fin 1) ^ a).coeff
        (Finsupp.single 0 (α 0)) =
      if a = α 0 then p.coeff (Finsupp.single 0 (α 0)) else 0 := fun a _ ↦ by
    rw [MvPolynomial.coeff_C_mul, coeff_X_pow_single]; split_ifs with h
    · rw [h, mul_one]
    · rw [mul_zero]
  rw [Finset.sum_congr rfl hterm]
  by_cases hlt : α 0 < n + 1
  · rw [Finset.sum_eq_single (α 0) (fun _ _ ha ↦ ite_eq_right_iff.mpr fun h ↦ absurd h ha)
      (fun h ↦ absurd (Finset.mem_range.mpr hlt) h), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  · have hzero : p.coeff (Finsupp.single 0 (α 0)) = 0 := by
      by_contra hne; exact hlt (Nat.lt_succ_of_le (le_of_coeff_single_ne_zero hp hne))
    rw [hzero]
    exact (Finset.sum_eq_zero fun a _ ↦ by split_ifs <;> rfl).symm

private lemma restrictTotalDegree_eq_sum_fin (n : ℕ)
    (x : MvPolynomial.restrictTotalDegree (Fin 1) ℚ n) :
    x = ∑ a : Fin (n + 1),
      (x.1.coeff (Finsupp.single 0 a)) • toricMonom n a (Nat.lt_succ_iff.mp a.2) := by
  apply Subtype.ext; rw [Submodule.coe_sum]
  conv_lhs => rw [restrictTotalDegree_eq_sum_range x.2, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  change MvPolynomial.C (x.1.coeff (Finsupp.single 0 a)) * MvPolynomial.X 0 ^ (a : ℕ) =
    x.1.coeff (Finsupp.single 0 a) • (MvPolynomial.X 0 ^ (a : ℕ))
  rw [MvPolynomial.smul_eq_C_mul]

private noncomputable def toricIntegralSections (d m : ℕ) :
    Submodule (𝓞 ℚ) (MvPolynomial.restrictTotalDegree (Fin 1) ℚ (d * m)) :=
  Submodule.span (𝓞 ℚ)
    (Set.range fun a : Fin (d * m + 1) ↦ toricMonom (d * m) a (Nat.lt_succ_iff.mp a.2))

private noncomputable def toricWeightedSum (n : ℕ) (α β : ℝ) (c : ℕ → ℝ) : ℝ :=
  ∑ a ∈ Finset.range (n + 1), |c a| * Real.exp (α * (a : ℝ) - β * (n : ℝ))

private lemma toricWeightedSum_nonneg (n : ℕ) (α β : ℝ) (c : ℕ → ℝ) :
    0 ≤ toricWeightedSum n α β c :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (Real.exp_pos _).le

private lemma toricWeightedSum_add_le (n : ℕ) (α β : ℝ) (c₁ c₂ : ℕ → ℝ) :
    toricWeightedSum n α β (fun a ↦ c₁ a + c₂ a) ≤
      toricWeightedSum n α β c₁ + toricWeightedSum n α β c₂ := by
  unfold toricWeightedSum; rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  calc |c₁ a + c₂ a| * Real.exp (α * (a : ℝ) - β * (n : ℝ))
      ≤ (|c₁ a| + |c₂ a|) * Real.exp (α * (a : ℝ) - β * (n : ℝ)) :=
        mul_le_mul_of_nonneg_right (abs_add_le _ _) (Real.exp_pos _).le
    _ = _ := add_mul _ _ _

private lemma toricWeightedSum_smul (n : ℕ) (α β r : ℝ) (c : ℕ → ℝ) :
    toricWeightedSum n α β (fun a ↦ r * c a) = |r| * toricWeightedSum n α β c := by
  unfold toricWeightedSum; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [abs_mul, mul_assoc]

private lemma toricWeightedSum_mul_le {n₁ n₂ : ℕ} (α β : ℝ) {p q : MvPolynomial (Fin 1) ℚ}
    (hp : p ∈ MvPolynomial.restrictTotalDegree (Fin 1) ℚ n₁)
    (hq : q ∈ MvPolynomial.restrictTotalDegree (Fin 1) ℚ n₂) :
    toricWeightedSum (n₁ + n₂) α β (fun c ↦ ((p * q).coeff (Finsupp.single 0 c) : ℝ)) ≤
      toricWeightedSum n₁ α β (fun a ↦ (p.coeff (Finsupp.single 0 a) : ℝ)) *
        toricWeightedSum n₂ α β (fun b ↦ (q.coeff (Finsupp.single 0 b) : ℝ)) := by
  have hpq_eq : p * q = ∑ a ∈ Finset.range (n₁ + 1), ∑ b ∈ Finset.range (n₂ + 1),
      MvPolynomial.C (p.coeff (Finsupp.single 0 a) * q.coeff (Finsupp.single 0 b)) *
        MvPolynomial.X (0 : Fin 1) ^ (a + b) := by
    conv_lhs => rw [restrictTotalDegree_eq_sum_range hp, restrictTotalDegree_eq_sum_range hq]
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [map_mul, pow_add]; ring
  have hcoeff_le : ∀ c : ℕ, |((p * q).coeff (Finsupp.single 0 c) : ℝ)| ≤
      ∑ a ∈ Finset.range (n₁ + 1), ∑ b ∈ Finset.range (n₂ + 1),
        if a + b = c then
          |(p.coeff (Finsupp.single 0 a) : ℝ)| * |(q.coeff (Finsupp.single 0 b) : ℝ)| else 0 :=
    fun c ↦ by
      rw [hpq_eq, MvPolynomial.coeff_sum]; simp only [MvPolynomial.coeff_sum, Rat.cast_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_)
      rw [MvPolynomial.coeff_C_mul, coeff_X_pow_single]; split_ifs <;> simp [abs_mul]
  unfold toricWeightedSum
  calc
    ∑ c ∈ Finset.range (n₁ + n₂ + 1), |((p * q).coeff (Finsupp.single 0 c) : ℝ)| *
          Real.exp (α * (c : ℝ) - β * ((n₁ + n₂ : ℕ) : ℝ))
      ≤ ∑ c ∈ Finset.range (n₁ + n₂ + 1), (∑ a ∈ Finset.range (n₁ + 1),
          ∑ b ∈ Finset.range (n₂ + 1), if a + b = c then
            |(p.coeff (Finsupp.single 0 a) : ℝ)| * |(q.coeff (Finsupp.single 0 b) : ℝ)| else 0) *
          Real.exp (α * (c : ℝ) - β * ((n₁ + n₂ : ℕ) : ℝ)) :=
        Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_right (hcoeff_le c) (Real.exp_pos _).le
    _ = ∑ c ∈ Finset.range (n₁ + n₂ + 1), ∑ a ∈ Finset.range (n₁ + 1),
          ∑ b ∈ Finset.range (n₂ + 1), if a + b = c then
            (|(p.coeff (Finsupp.single 0 a) : ℝ)| * Real.exp (α * (a : ℝ) - β * (n₁ : ℝ))) *
              (|(q.coeff (Finsupp.single 0 b) : ℝ)| * Real.exp (α * (b : ℝ) - β * (n₂ : ℝ)))
          else 0 := by
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ ↦ ?_
        split_ifs with h
        · subst h
          have hexp : Real.exp (α * ((a + b : ℕ) : ℝ) - β * ((n₁ + n₂ : ℕ) : ℝ)) =
              Real.exp (α * (a : ℝ) - β * (n₁ : ℝ)) * Real.exp (α * (b : ℝ) - β * (n₂ : ℝ)) := by
            rw [← Real.exp_add]; congr 1; push_cast; ring
          rw [hexp]; ring
        · ring
    _ = ∑ a ∈ Finset.range (n₁ + 1), ∑ b ∈ Finset.range (n₂ + 1),
          (|(p.coeff (Finsupp.single 0 a) : ℝ)| * Real.exp (α * (a : ℝ) - β * (n₁ : ℝ))) *
            (|(q.coeff (Finsupp.single 0 b) : ℝ)| * Real.exp (α * (b : ℝ) - β * (n₂ : ℝ))) := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a ha ↦ ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b hb ↦ ?_
        have hab : a + b ∈ Finset.range (n₁ + n₂ + 1) := by
          rw [Finset.mem_range] at ha hb ⊢; omega
        rw [Finset.sum_eq_single (a + b)
            (fun _ _ hc ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hc)
            (fun h ↦ absurd hab h),
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    _ = _ := (Finset.sum_mul_sum _ _ _ _).symm

/-! ### 2. Real Scalar Extension Seminorm via `TensorProduct.lift` -/

private noncomputable def toricCoordExt (d m a : ℕ) :
    (ℝ ⊗[ℤ] MvPolynomial.restrictTotalDegree (Fin 1) ℚ (d * m)) →ₗ[ℝ] ℝ :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun r ↦
        { toFun := fun x ↦ r * (x.1.coeff (Finsupp.single 0 a) : ℝ)
          map_add' := fun x y ↦ by simp [mul_add]
          map_smul' := fun n x ↦ by
            have hsmul : (n • x).1 = (n : ℚ) • x.1 := by
              change n • x.1 = (n : ℚ) • x.1; rw [← Int.cast_smul_eq_zsmul ℚ]
            simp only [RingHom.id_apply, hsmul, MvPolynomial.coeff_smul, smul_eq_mul,
              Rat.cast_mul, Rat.cast_intCast, zsmul_eq_mul]; ring }
      map_add' := fun r s ↦ by ext x; simp [add_mul]
      map_smul' := fun c r ↦ by ext x; simp [smul_eq_mul, mul_assoc] }

private noncomputable def toricRealExtensionNorm (d m : ℕ) :
    Seminorm ℝ (ℝ ⊗[ℤ] MvPolynomial.restrictTotalDegree (Fin 1) ℚ (d * m)) where
  toFun u := max
    (toricWeightedSum (d * m) 1 1 fun a ↦ toricCoordExt d m a u)
    (toricWeightedSum (d * m) (-1) 0 fun a ↦ toricCoordExt d m a u)
  map_zero' := by simp [toricWeightedSum]
  add_le' u v := max_le
    ((le_trans (by simp only [map_add]; exact le_rfl)
      (toricWeightedSum_add_le (d * m) 1 1 _ _)).trans
        (add_le_add (le_max_left _ _) (le_max_left _ _)))
    ((le_trans (by simp only [map_add]; exact le_rfl)
      (toricWeightedSum_add_le (d * m) (-1) 0 _ _)).trans
        (add_le_add (le_max_right _ _) (le_max_right _ _)))
  neg' u := by simp only [map_neg, toricWeightedSum, abs_neg]
  smul' r u := by
    simp only [map_smul, smul_eq_mul, toricWeightedSum_smul, Real.norm_eq_abs]
    rw [← mul_max_of_nonneg _ _ (abs_nonneg r)]

private lemma toricRealExtensionNorm_eq_zero_iff (d m : ℕ)
    (u : ℝ ⊗[ℤ] MvPolynomial.restrictTotalDegree (Fin 1) ℚ (d * m)) :
    toricRealExtensionNorm d m u = 0 ↔ u = 0 := by
  refine ⟨fun hu ↦ ?_, fun h ↦ by simp [h]⟩
  have hsum0 : toricWeightedSum (d * m) (-1) 0 (fun a ↦ toricCoordExt d m a u) = 0 :=
    le_antisymm ((le_max_right _ _).trans_eq hu) (toricWeightedSum_nonneg _ _ _ _)
  have hcoord0 : ∀ a : Fin (d * m + 1), toricCoordExt d m a u = 0 := fun a ↦ by
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
      mul_nonneg (abs_nonneg _) (Real.exp_pos _).le).mp hsum0 a (Finset.mem_range.mpr a.2)
    exact (mul_eq_zero.mp hterm).elim abs_eq_zero.mp (fun h ↦ absurd h (Real.exp_ne_zero _))
  let inv : (Fin (d * m + 1) → ℝ) →ₗ[ℝ]
      (ℝ ⊗[ℤ] MvPolynomial.restrictTotalDegree (Fin 1) ℚ (d * m)) :=
    { toFun := fun v ↦ ∑ a : Fin (d * m + 1),
        (v a) ⊗ₜ[ℤ] toricMonom (d * m) a (Nat.lt_succ_iff.mp a.2)
      map_add' := fun _ _ ↦ by simp [TensorProduct.add_tmul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [Finset.smul_sum, TensorProduct.smul_tmul'] }
  let proj : (ℝ ⊗[ℤ] MvPolynomial.restrictTotalDegree (Fin 1) ℚ (d * m)) →ₗ[ℝ]
      (Fin (d * m + 1) → ℝ) :=
    { toFun := fun w a ↦ toricCoordExt d m a w
      map_add' := fun _ _ ↦ funext fun _ ↦ map_add _ _ _
      map_smul' := fun _ _ ↦ funext fun _ ↦ map_smul _ _ _ }
  have hcomp : inv.comp proj = LinearMap.id := by
    refine TensorProduct.AlgebraTensorModule.ext fun r x ↦ ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq, inv, proj,
      LinearMap.coe_mk, AddHom.coe_mk]
    change ∑ a : Fin (d * m + 1), (r * (x.1.coeff (Finsupp.single 0 a) : ℝ)) ⊗ₜ[ℤ]
        toricMonom (d * m) a (Nat.lt_succ_iff.mp a.2) = r ⊗ₜ[ℤ] x
    let D : ℕ := ∏ a : Fin (d * m + 1), (x.1.coeff (Finsupp.single 0 a)).den
    have hD_pos : 0 < D := Finset.prod_pos fun a _ ↦ (x.1.coeff (Finsupp.single 0 a)).pos
    have hD_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
    let z : Fin (d * m + 1) → ℤ := fun a ↦ (x.1.coeff (Finsupp.single 0 a)).num *
      ∏ b ∈ Finset.univ.erase a, ((x.1.coeff (Finsupp.single 0 b)).den : ℤ)
    have hD_mul : ∀ a : Fin (d * m + 1),
        (D : ℚ) * x.1.coeff (Finsupp.single 0 a) = (z a : ℚ) := fun a ↦ by
      simp only [D, z, Nat.cast_prod, Int.cast_mul, Int.cast_prod, Int.cast_natCast]
      have hprod := (Finset.mul_prod_erase (Finset.univ : Finset (Fin (d * m + 1)))
        (fun b ↦ ((x.1.coeff (Finsupp.single 0 b)).den : ℚ)) (Finset.mem_univ a)).symm
      rw [hprod]
      calc _ = (∏ b ∈ Finset.univ.erase a, ((x.1.coeff (Finsupp.single 0 b)).den : ℚ)) *
            (x.1.coeff (Finsupp.single 0 a) * ((x.1.coeff (Finsupp.single 0 a)).den : ℚ)) := by ring
        _ = _ := by rw [Rat.mul_den_eq_num, mul_comm]
    have hDx : (D : ℤ) • x = ∑ a : Fin (d * m + 1),
        z a • toricMonom (d * m) a (Nat.lt_succ_iff.mp a.2) := by
      apply Subtype.ext; rw [Submodule.coe_sum]
      conv_lhs =>
        change (D : ℤ) • x.1
        rw [← Int.cast_smul_eq_zsmul ℚ,
          congrArg Subtype.val (restrictTotalDegree_eq_sum_fin (d * m) x),
          Submodule.coe_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      change ((D : ℤ) : ℚ) • (x.1.coeff (Finsupp.single 0 a) • (toricMonom (d * m) a _).1) =
        z a • (toricMonom (d * m) a _).1
      rw [smul_smul, Int.cast_natCast, hD_mul a, ← Int.cast_smul_eq_zsmul ℚ]
    calc
      ∑ a : Fin (d * m + 1), (r * (x.1.coeff (Finsupp.single 0 a) : ℝ)) ⊗ₜ[ℤ]
          toricMonom (d * m) a (Nat.lt_succ_iff.mp a.2)
        = ∑ a : Fin (d * m + 1), ((r / (D : ℝ)) * (z a : ℝ)) ⊗ₜ[ℤ]
            toricMonom (d * m) a (Nat.lt_succ_iff.mp a.2) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          have ha_eq : (x.1.coeff (Finsupp.single 0 a) : ℝ) = (z a : ℝ) / (D : ℝ) := by
            rw [eq_div_iff hD_ne]; simpa [mul_comm] using congrArg (Rat.cast : ℚ → ℝ) (hD_mul a)
          rw [ha_eq, div_mul_eq_mul_div, mul_div_assoc]
      _ = ∑ a : Fin (d * m + 1), (r / (D : ℝ)) ⊗ₜ[ℤ]
            (z a • toricMonom (d * m) a (Nat.lt_succ_iff.mp a.2)) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', zsmul_eq_mul,
            mul_comm (r / (D : ℝ))]
      _ = (r / (D : ℝ)) ⊗ₜ[ℤ] ((D : ℤ) • x) := by rw [← TensorProduct.tmul_sum, hDx]
      _ = ((D : ℤ) • (r / (D : ℝ))) ⊗ₜ[ℤ] x := by
          rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      _ = r ⊗ₜ[ℤ] x := by rw [zsmul_eq_mul, Int.cast_natCast, mul_div_cancel₀ r hD_ne]
  have hu_eq : u = inv (proj u) := (LinearMap.congr_fun hcomp u).symm
  rw [hu_eq, show proj u = 0 from funext hcoord0, map_zero]

/-! ### 3. Canonical Torically Metrized Bundle `toricProjLineBundle` -/

private lemma toricIntegralSections_mul_mem (d m n : ℕ)
    {x : MvPolynomial.restrictTotalDegree (Fin 1) ℚ (d * m)}
    {y : MvPolynomial.restrictTotalDegree (Fin 1) ℚ (d * n)}
    (hx : x ∈ toricIntegralSections d m) (hy : y ∈ toricIntegralSections d n) :
    (⟨x.1 * y.1, (MvPolynomial.instIsGradedLinearSeriesRestrictTotalDegreeMul (Fin 1) ℚ d).mul_mem
      x.2 y.2⟩ : MvPolynomial.restrictTotalDegree (Fin 1) ℚ (d * (m + n))) ∈
      toricIntegralSections d (m + n) := by
  let W m := MvPolynomial.restrictTotalDegree (Fin 1) ℚ (d * m)
  let mulS {p q : ℕ} (a : W p) (b : W q) : W (p + q) :=
    ⟨a.1 * b.1, (MvPolynomial.instIsGradedLinearSeriesRestrictTotalDegreeMul (Fin 1) ℚ d).mul_mem
      a.2 b.2⟩
  change mulS x y ∈ toricIntegralSections d (m + n)
  induction hx using Submodule.span_induction with
  | mem u hu =>
    rcases hu with ⟨a, rfl⟩
    induction hy using Submodule.span_induction with
    | mem v hv =>
      rcases hv with ⟨b, rfl⟩
      have hab : (a : ℕ) + (b : ℕ) ≤ d * (m + n) := by have := a.2; have := b.2; nlinarith
      have hmul : mulS (toricMonom (d * m) a (Nat.lt_succ_iff.mp a.2))
          (toricMonom (d * n) b (Nat.lt_succ_iff.mp b.2)) =
          toricMonom (d * (m + n)) (a + b) hab := by
        apply Subtype.ext; change MvPolynomial.X 0 ^ (a : ℕ) * MvPolynomial.X 0 ^ (b : ℕ) = _
        rw [← pow_add]; rfl
      rw [hmul]; exact Submodule.subset_span ⟨⟨(a : ℕ) + (b : ℕ), Nat.lt_succ_of_le hab⟩, rfl⟩
    | zero =>
      have h0 : mulS (toricMonom (d * m) a (Nat.lt_succ_iff.mp a.2)) (0 : W n) = 0 :=
        Subtype.ext (mul_zero _)
      rw [h0]; exact (toricIntegralSections d (m + n)).zero_mem
    | add u₁ u₂ _ _ ih₁ ih₂ =>
      have ha : mulS (toricMonom (d * m) a (Nat.lt_succ_iff.mp a.2)) (u₁ + u₂) =
          mulS (toricMonom (d * m) a (Nat.lt_succ_iff.mp a.2)) u₁ +
          mulS (toricMonom (d * m) a (Nat.lt_succ_iff.mp a.2)) u₂ := Subtype.ext (mul_add _ _ _)
      rw [ha]; exact (toricIntegralSections d (m + n)).add_mem ih₁ ih₂
    | smul c v _ ih =>
      refine Eq.mpr (congrArg (· ∈ toricIntegralSections d (m + n)) ?_)
        ((toricIntegralSections d (m + n)).smul_mem c ih)
      apply Subtype.ext
      change (MvPolynomial.X (0 : Fin 1) ^ (a : ℕ)) * (algebraMap (𝓞 ℚ) ℚ c • v.1) =
        algebraMap (𝓞 ℚ) ℚ c • ((MvPolynomial.X (0 : Fin 1) ^ (a : ℕ)) * v.1)
      exact Algebra.mul_smul_comm _ _ _
  | zero =>
    have h0 : mulS (0 : W m) y = 0 := Subtype.ext (zero_mul _)
    rw [h0]; exact (toricIntegralSections d (m + n)).zero_mem
  | add x₁ x₂ _ _ ih₁ ih₂ =>
    have ha : mulS (x₁ + x₂) y = mulS x₁ y + mulS x₂ y := Subtype.ext (add_mul _ _ _)
    rw [ha]; exact (toricIntegralSections d (m + n)).add_mem ih₁ ih₂
  | smul c u _ ih =>
    refine Eq.mpr (congrArg (· ∈ toricIntegralSections d (m + n)) ?_)
      ((toricIntegralSections d (m + n)).smul_mem c ih)
    apply Subtype.ext
    change (algebraMap (𝓞 ℚ) ℚ c • u.1) * y.1 = algebraMap (𝓞 ℚ) ℚ c • (u.1 * y.1)
    exact Algebra.smul_mul_assoc _ _ _

/-- Torically metrized line bundle `𝒪(d)` over `ℙ¹_ℤ` realized as a `NormFilteredGradedAlgebra`
inside `MvPolynomial (Fin 1) ℚ` with `H⁰(ℙ¹, 𝒪(dm))` given by polynomials of degree `≤ d * m`. -/
noncomputable def toricProjLineBundle (d : ℕ) :
    NormFilteredGradedAlgebra ℚ (MvPolynomial (Fin 1) ℚ) where
  series m := MvPolynomial.restrictTotalDegree (Fin 1) ℚ (d * m)
  isGraded := MvPolynomial.instIsGradedLinearSeriesRestrictTotalDegreeMul (Fin 1) ℚ d
  finiteDimensional _ := inferInstance
  integralSections m := toricIntegralSections d m
  one_mem_integral := by
    have h1 : (⟨1,
      (MvPolynomial.instIsGradedLinearSeriesRestrictTotalDegreeMul (Fin 1) ℚ d).one_mem_zero⟩ :
        MvPolynomial.restrictTotalDegree (Fin 1) ℚ (d * 0)) =
        toricMonom (d * 0) 0 (Nat.zero_le _) := Subtype.ext (by simp [toricMonom])
    change (⟨1, _⟩ : MvPolynomial.restrictTotalDegree (Fin 1) ℚ (d * 0)) ∈
      toricIntegralSections d 0
    rw [h1]; exact Submodule.subset_span ⟨0, rfl⟩
  mul_mem_integral {m n x y} hx hy := toricIntegralSections_mul_mem d m n hx hy
  finite_integral m := by
    change Module.Finite (𝓞 ℚ) (toricIntegralSections d m)
    exact Module.Finite.span_of_finite (𝓞 ℚ) (Set.finite_range _)
  span_integral_eq_top m := by
    rw [eq_top_iff]; intro x _
    rw [restrictTotalDegree_eq_sum_fin (d * m) x]
    exact Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _
      (Submodule.subset_span (Submodule.subset_span ⟨a, rfl⟩))
  placeNorm m _ x := max
    (toricWeightedSum (d * m) 1 1 fun a ↦ (x.1.coeff (Finsupp.single 0 a) : ℝ))
    (toricWeightedSum (d * m) (-1) 0 fun a ↦ (x.1.coeff (Finsupp.single 0 a) : ℝ))
  placeNorm_nonneg _ _ _ := le_max_of_le_left (toricWeightedSum_nonneg _ _ _ _)
  placeNorm_add_le m _ x y := max_le
    ((le_trans (by simp only [Submodule.coe_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        Rat.cast_add]; exact le_rfl)
      (toricWeightedSum_add_le (d * m) 1 1 _ _)).trans
        (add_le_add (le_max_left _ _) (le_max_left _ _)))
    ((le_trans (by simp only [Submodule.coe_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        Rat.cast_add]; exact le_rfl)
      (toricWeightedSum_add_le (d * m) (-1) 0 _ _)).trans
        (add_le_add (le_max_right _ _) (le_max_right _ _)))
  placeNorm_smul m w c x := by
    rw [Rat.infinitePlace_apply w c, Rat.cast_abs]
    have hcoeff : ∀ a : ℕ, ((c • x).1.coeff (Finsupp.single 0 a) : ℝ) =
        (c : ℝ) * (x.1.coeff (Finsupp.single 0 a) : ℝ) := fun a ↦ by simp
    simp_rw [hcoeff, toricWeightedSum_smul, ← mul_max_of_nonneg _ _ (abs_nonneg (c : ℝ))]
  placeNorm_one_le _ := by
    simp only [mul_zero, toricWeightedSum, zero_add, Finset.range_one, Finset.sum_singleton,
      Nat.cast_zero, sub_zero, Real.exp_zero, mul_one, Finsupp.single_zero]
    have hcoeff : ((1 : MvPolynomial (Fin 1) ℚ).coeff (0 : Fin 1 →₀ ℕ) : ℝ) = 1 := by simp
    change max |((1 : MvPolynomial (Fin 1) ℚ).coeff (0 : Fin 1 →₀ ℕ) : ℝ)|
      |((1 : MvPolynomial (Fin 1) ℚ).coeff (0 : Fin 1 →₀ ℕ) : ℝ)| ≤ 1
    rw [hcoeff, abs_one, max_self]
  placeNorm_mul_le m n _ x y := max_le
    (by have h := toricWeightedSum_mul_le (n₁ := d * m) (n₂ := d * n) 1 1 x.2 y.2
        rw [← mul_add] at h
        exact h.trans (mul_le_mul (le_max_left _ _) (le_max_left _ _)
          (toricWeightedSum_nonneg _ _ _ _) (le_max_of_le_left (toricWeightedSum_nonneg _ _ _ _))))
    (by have h := toricWeightedSum_mul_le (n₁ := d * m) (n₂ := d * n) (-1) 0 x.2 y.2
        rw [← mul_add] at h
        exact h.trans (mul_le_mul (le_max_right _ _) (le_max_right _ _)
          (toricWeightedSum_nonneg _ _ _ _) (le_max_of_le_right (toricWeightedSum_nonneg _ _ _ _))))
  realExtensionNorm m := toricRealExtensionNorm d m
  realExtensionNorm_tmul_one m x := by
    have : Nonempty (InfinitePlace ℚ) := ⟨Rat.infinitePlace⟩
    rw [ciSup_const]
    have hcoord : ∀ a : ℕ, toricCoordExt d m a ((1 : ℝ) ⊗ₜ[ℤ] x) =
        (x.1.coeff (Finsupp.single 0 a) : ℝ) := fun a ↦ by
      change (1 : ℝ) * (x.1.coeff (Finsupp.single 0 a) : ℝ) = _
      exact one_mul _
    change max (toricWeightedSum (d * m) 1 1 fun a ↦ toricCoordExt d m a ((1 : ℝ) ⊗ₜ[ℤ] x))
        (toricWeightedSum (d * m) (-1) 0 fun a ↦ toricCoordExt d m a ((1 : ℝ) ⊗ₜ[ℤ] x)) = _
    simp_rw [hcoord]
  realExtensionNorm_eq_zero_iff m u := toricRealExtensionNorm_eq_zero_iff d m u

theorem toricProjLineBundle_series_def (d : ℕ) :
    (toricProjLineBundle d).series =
      fun m ↦ MvPolynomial.restrictTotalDegree (Fin 1) ℚ (d * m) := by
  unfold toricProjLineBundle; rfl

@[simp]
theorem toricProjLineBundle_series_apply (d m : ℕ) :
    (toricProjLineBundle d).series m = MvPolynomial.restrictTotalDegree (Fin 1) ℚ (d * m) := by
  unfold toricProjLineBundle; rfl

private noncomputable def toricBundleMonom (d m a : ℕ) (ha : a ≤ d * m) :
    (toricProjLineBundle d).series m :=
  ⟨MvPolynomial.X 0 ^ a, by
    rw [toricProjLineBundle_series_apply]; exact X_pow_mem_restrictTotalDegree ha⟩

private lemma toricBundleSeries_eq_sum (d m : ℕ) (x : (toricProjLineBundle d).series m) :
    x = ∑ a : Fin (d * m + 1),
      (x.1.coeff (Finsupp.single 0 a)) • toricBundleMonom d m a (Nat.lt_succ_iff.mp a.2) := by
  apply Subtype.ext; rw [Submodule.coe_sum]
  have hx2 : x.1 ∈ MvPolynomial.restrictTotalDegree (Fin 1) ℚ (d * m) := by
    rw [← toricProjLineBundle_series_apply d m]; exact x.2
  conv_lhs => rw [restrictTotalDegree_eq_sum_range hx2, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  change MvPolynomial.C (x.1.coeff (Finsupp.single 0 a)) * MvPolynomial.X 0 ^ (a : ℕ) =
    x.1.coeff (Finsupp.single 0 a) • (MvPolynomial.X 0 ^ (a : ℕ))
  rw [MvPolynomial.smul_eq_C_mul]

@[simp]
theorem mem_toricProjLineBundle_integralSections_iff (d m : ℕ)
    (x : (toricProjLineBundle d).series m) :
    x ∈ (toricProjLineBundle d).integralSections m ↔
      ∀ a : ℕ, a ≤ d * m → ∃ z : ℤ, x.1.coeff (Finsupp.single 0 a) = (z : ℚ) := by
  have hint_eq : ∀ y : (toricProjLineBundle d).series m,
      y ∈ (toricProjLineBundle d).integralSections m ↔
        y ∈ Submodule.span (𝓞 ℚ) (Set.range fun a : Fin (d * m + 1) ↦
          toricBundleMonom d m a (Nat.lt_succ_iff.mp a.2)) := fun y ↦ by
    unfold toricProjLineBundle toricIntegralSections; rfl
  rw [hint_eq, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩ a ha
    refine ⟨Rat.ringOfIntegersEquiv (c ⟨a, Nat.lt_succ_of_le ha⟩), ?_⟩
    rw [Submodule.coe_sum, MvPolynomial.coeff_sum]
    have hterm : ∀ b : Fin (d * m + 1),
        ((c b • toricBundleMonom d m b (Nat.lt_succ_iff.mp b.2) :
            (toricProjLineBundle d).series m).1).coeff (Finsupp.single 0 a) =
        if (b : ℕ) = a then algebraMap (𝓞 ℚ) ℚ (c b) else 0 := fun b ↦ by
      change (algebraMap (𝓞 ℚ) ℚ (c b) • (MvPolynomial.X (0 : Fin 1) ^ (b : ℕ))).coeff
        (Finsupp.single 0 a) = _
      rw [MvPolynomial.coeff_smul, smul_eq_mul, coeff_X_pow_single]
      split_ifs
      · exact mul_one _
      · exact mul_zero _
    calc ∑ b : Fin (d * m + 1),
          ((c b • toricBundleMonom d m b (Nat.lt_succ_iff.mp b.2) :
              (toricProjLineBundle d).series m).1).coeff (Finsupp.single 0 a)
        = ∑ b : Fin (d * m + 1), if (b : ℕ) = a then algebraMap (𝓞 ℚ) ℚ (c b) else 0 :=
          Finset.sum_congr rfl fun b _ ↦ hterm b
      _ = (Rat.ringOfIntegersEquiv (c ⟨a, Nat.lt_succ_of_le ha⟩) : ℚ) := by
          rw [Finset.sum_eq_single ⟨a, Nat.lt_succ_of_le ha⟩
            (fun b _ hb ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hb)
            (fun h ↦ absurd (Finset.mem_univ _) h),
            ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Rat.ringOfIntegersEquiv_apply_coe]
  · intro hx
    choose z hzx using fun a : Fin (d * m + 1) ↦ hx a (Nat.lt_succ_iff.mp a.2)
    refine ⟨fun a ↦ Rat.ringOfIntegersEquiv.symm (z a), ?_⟩
    apply Subtype.ext; rw [Submodule.coe_sum]
    conv_rhs => rw [toricBundleSeries_eq_sum d m x, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Submodule.coe_smul_of_tower, ← algebraMap_smul ℚ,
      ← NumberField.RingOfIntegers.coe_eq_algebraMap, Rat.ringOfIntegersEquiv_symm_apply_coe,
      hzx a]
    rfl

@[simp]
theorem toricProjLineBundle_placeNorm_apply (d m : ℕ) (w : InfinitePlace ℚ)
    (x : (toricProjLineBundle d).series m) :
    (toricProjLineBundle d).placeNorm m w x =
      max
        (∑ a ∈ Finset.range (d * m + 1),
          |(x.1.coeff (Finsupp.single 0 a) : ℝ)| * Real.exp ((a : ℝ) - (d * m : ℝ)))
        (∑ a ∈ Finset.range (d * m + 1),
          |(x.1.coeff (Finsupp.single 0 a) : ℝ)| * Real.exp (-(a : ℝ))) := by
  unfold toricProjLineBundle
  simp only [toricWeightedSum, one_mul, zero_mul, sub_zero, neg_mul, Nat.cast_mul]

@[simp]
theorem toricProjLineBundle_sectionNorm_apply (d m : ℕ)
    (x : (toricProjLineBundle d).series m) :
    (toricProjLineBundle d).sectionNorm m x =
      max
        (∑ a ∈ Finset.range (d * m + 1),
          |(x.1.coeff (Finsupp.single 0 a) : ℝ)| * Real.exp ((a : ℝ) - (d * m : ℝ)))
        (∑ a ∈ Finset.range (d * m + 1),
          |(x.1.coeff (Finsupp.single 0 a) : ℝ)| * Real.exp (-(a : ℝ))) := by
  have : Nonempty (InfinitePlace ℚ) := ⟨Rat.infinitePlace⟩
  rw [(toricProjLineBundle d).sectionNorm_eq_iSup m x]
  simp_rw [toricProjLineBundle_placeNorm_apply]
  exact ciSup_const

/-! ### 4. Okounkov Segment and Piecewise-Affine Concave Transform -/

private lemma ofPolynomialFlag_apply (f : MvPolynomial (Fin 1) ℚ) :
    AdmissibleFlagValuation.ofPolynomialFlag ℚ 1 f =
      (MvPolynomial.lexFlagValuation ℚ 1 f).map (lexFinsuppOrderAddEquiv 1) :=
  rfl

private lemma ofPolynomialFlag_X_pow (a : ℕ) :
    AdmissibleFlagValuation.ofPolynomialFlag ℚ 1
        ((MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℚ) ^ a) =
      ((toLex (fun _ : Fin 1 ↦ (a : ℤ)) : Lex (Fin 1 → ℤ)) :
        WithTop (Lex (Fin 1 → ℤ))) := by
  rw [ofPolynomialFlag_apply,
    MvPolynomial.X_pow_eq_monomial, MvPolynomial.lexFlagValuation_monomial ℚ 1 _ one_ne_zero,
    WithTop.map_coe, WithTop.coe_eq_coe]
  apply ofLex.injective; funext i; rw [Fin.eq_zero i]
  have h0 : ofLex (lexFinsuppOrderAddEquiv 1 (MvPolynomial.lexExponent 1 (Finsupp.single 0 a))) 0 =
      (a : ℤ) := by
    rw [ofLex_lexFinsuppOrderAddEquiv_apply, MvPolynomial.ofLex_lexExponent_apply,
      Finsupp.single_eq_same]
  exact h0

private lemma coeff_ne_zero_of_ofPolynomialFlag_eq {d m : ℕ} {f : MvPolynomial (Fin 1) ℚ}
    (hf : f ∈ (toricProjLineBundle d).series m) {γ : Lex (Fin 1 → ℤ)}
    (hγ : AdmissibleFlagValuation.ofPolynomialFlag ℚ 1 f = (γ : WithTop (Lex (Fin 1 → ℤ)))) :
    ∃ a : ℕ, a ≤ d * m ∧ (a : ℤ) = ofLex γ 0 ∧ f.coeff (Finsupp.single 0 a) ≠ 0 := by
  have hf_ne : f ≠ 0 := by
    rw [← (AdmissibleFlagValuation.ofPolynomialFlag ℚ 1).toAlgebraValuation.map_ne_top_iff]
    exact hγ ▸ WithTop.coe_ne_top
  obtain ⟨α, hα_supp, hmin, _⟩ := MvPolynomial.exists_min_lexExponent ℚ 1 hf_ne
  have hγ_eq : lexFinsuppOrderAddEquiv 1 (MvPolynomial.lexExponent 1 α) = γ := by
    rw [ofPolynomialFlag_apply,
      MvPolynomial.lexFlagValuation_def, hmin, WithTop.map_coe, WithTop.coe_eq_coe] at hγ
    exact hγ
  have hcoeff : f.coeff (Finsupp.single 0 (α 0)) ≠ 0 := by
    rw [← finOne_finsupp_eq_single α]; exact MvPolynomial.mem_support_iff.mp hα_supp
  rw [toricProjLineBundle_series_apply] at hf
  refine ⟨α 0, le_of_coeff_single_ne_zero hf hcoeff, ?_, hcoeff⟩
  have h0 := congrArg (fun x : Lex (Fin 1 → ℤ) ↦ ofLex x 0) hγ_eq
  rw [ofLex_lexFinsuppOrderAddEquiv_apply, MvPolynomial.ofLex_lexExponent_apply] at h0
  exact h0

private lemma tendsto_floor_mul_div (d : ℕ) {x : Fin 1 → ℝ} (hx : 0 ≤ x 0 ∧ x 0 ≤ (d : ℝ)) :
    Tendsto (fun m : ℕ ↦
        (fun _ : Fin 1 ↦ ((min (Nat.floor ((m : ℝ) * x 0)) (d * m) : ℕ) : ℝ) / m))
      atTop (𝓝 x) := by
  have ha_eq : ∀ m : ℕ, min (Nat.floor ((m : ℝ) * x 0)) (d * m) = Nat.floor ((m : ℝ) * x 0) :=
    fun m ↦ min_eq_left (Nat.floor_le_of_le (by
      simpa [mul_comm] using mul_le_mul_of_nonneg_left hx.2 (Nat.cast_nonneg m)))
  rw [tendsto_pi_nhds]; intro i; rw [Fin.eq_zero i]
  have hlow : Tendsto (fun m : ℕ ↦ x 0 - 1 / (m : ℝ)) atTop (𝓝 (x 0)) := by
    simpa using (tendsto_const_nhds (x := x 0)).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    change x 0 - 1 / (m : ℝ) ≤ ((min (Nat.floor ((m : ℝ) * x 0)) (d * m) : ℕ) : ℝ) / m
    rw [ha_eq m, sub_le_iff_le_add, ← add_div, le_div_iff₀ hm_pos]
    nlinarith [Nat.lt_floor_add_one ((m : ℝ) * x 0)]
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    change ((min (Nat.floor ((m : ℝ) * x 0)) (d * m) : ℕ) : ℝ) / m ≤ x 0
    rw [ha_eq m, div_le_iff₀ hm_pos]
    exact (Nat.floor_le (mul_nonneg (Nat.cast_nonneg m) hx.1)).trans_eq (mul_comm _ _)

private lemma term_le_sectionNorm_left {d m a : ℕ} (ha : a ≤ d * m)
    (x : (toricProjLineBundle d).series m) :
    |(x.1.coeff (Finsupp.single 0 a) : ℝ)| * Real.exp ((a : ℝ) - (d * m : ℝ)) ≤
      (toricProjLineBundle d).sectionNorm m x := by
  rw [toricProjLineBundle_sectionNorm_apply]
  refine le_max_of_le_left (Finset.single_le_sum
    (f := fun b : ℕ ↦ |(x.1.coeff (Finsupp.single 0 b) : ℝ)| * Real.exp ((b : ℝ) - (d * m : ℝ)))
    (fun b _ ↦ mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le ha)))

private lemma term_le_sectionNorm_right {d m a : ℕ} (ha : a ≤ d * m)
    (x : (toricProjLineBundle d).series m) :
    |(x.1.coeff (Finsupp.single 0 a) : ℝ)| * Real.exp (-(a : ℝ)) ≤
      (toricProjLineBundle d).sectionNorm m x := by
  rw [toricProjLineBundle_sectionNorm_apply]
  refine le_max_of_le_right (Finset.single_le_sum
    (f := fun b : ℕ ↦ |(x.1.coeff (Finsupp.single 0 b) : ℝ)| * Real.exp (-(b : ℝ)))
    (fun b _ ↦ mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le ha)))

/-- Linear boundedness of `toricProjLineBundle d` with sharp constant `C = d`. -/
theorem isLinearlyBounded_toricProjLineBundle (d : ℕ) :
    (toricProjLineBundle d).IsLinearlyBounded := by
  refine ⟨(d : ℝ), Nat.cast_nonneg d, fun m hm x hx hx0 ↦ ?_⟩
  have hne : ∃ a : ℕ, a ≤ d * m ∧ x.1.coeff (Finsupp.single 0 a) ≠ 0 := by
    by_contra h0; push Not at h0; apply hx0; apply Subtype.ext
    rw [congrArg Subtype.val (toricBundleSeries_eq_sum d m x), Submodule.coe_sum]
    exact Finset.sum_eq_zero fun a _ ↦ by simp [h0 a (Nat.lt_succ_iff.mp a.2)]
  obtain ⟨a, ha, ha_ne⟩ := hne
  obtain ⟨z, hz⟩ := (mem_toricProjLineBundle_integralSections_iff d m x).mp hx a ha
  have hz_ge : (1 : ℝ) ≤ |(x.1.coeff (Finsupp.single 0 a) : ℝ)| := by
    rw [hz, Rat.cast_intCast, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (fun h ↦ ha_ne (by simpa [h] using hz))
  calc
    Real.exp (-(m : ℝ) * (d : ℝ))
      ≤ Real.exp (-(a : ℝ)) := Real.exp_le_exp.mpr (by
        have ha_r : (a : ℝ) ≤ (d : ℝ) * (m : ℝ) := by exact_mod_cast ha
        nlinarith)
    _ ≤ |(x.1.coeff (Finsupp.single 0 a) : ℝ)| * Real.exp (-(a : ℝ)) :=
        le_mul_of_one_le_left (Real.exp_pos _).le hz_ge
    _ ≤ (toricProjLineBundle d).sectionNorm m x := term_le_sectionNorm_right ha x

/-- The Okounkov body of `toricProjLineBundle d` is the interval `[0, d]` in `Fin 1 → ℝ`. -/
theorem okounkovBody_toricProjLineBundle (d : ℕ) :
    (toricProjLineBundle d).okounkovBody (AdmissibleFlagValuation.ofPolynomialFlag ℚ 1) =
      {x : Fin 1 → ℝ | 0 ≤ x 0 ∧ x 0 ≤ (d : ℝ)} := by
  let v := AdmissibleFlagValuation.ofPolynomialFlag ℚ 1
  rw [NormFilteredGradedAlgebra.okounkovBody_def, AlgebraValuation.seriesNewtonOkounkovBody_def,
    AddSubmonoid.newtonOkounkovBody_eq_closure_rescaledPoints]
  apply subset_antisymm
  · have hclosed : IsClosed {x : Fin 1 → ℝ | 0 ≤ x 0 ∧ x 0 ≤ (d : ℝ)} :=
      (isClosed_le continuous_const (continuous_apply 0)).inter
        (isClosed_le (continuous_apply 0) continuous_const)
    refine hclosed.closure_subset_iff.mpr fun y hy ↦ ?_
    rw [AddSubmonoid.mem_rescaledPoints_iff] at hy
    obtain ⟨m, hm, γ, hγ, rfl⟩ := hy
    rw [AddSubmonoid.mem_gradedLevel_iff, AlgebraValuation.mem_seriesSemigroup_iff] at hγ
    obtain ⟨f, hf, hvf⟩ := hγ
    obtain ⟨a, ha, ha_eq, _⟩ := coeff_ne_zero_of_ofPolynomialFlag_eq hf hvf
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, coordMap_apply, ← ha_eq,
      ← div_eq_inv_mul]
    exact ⟨div_nonneg (Nat.cast_nonneg a) hm_pos.le,
      (div_le_iff₀ hm_pos).mpr (by exact_mod_cast ha)⟩
  · intro x hx
    refine isClosed_closure.mem_of_tendsto (tendsto_floor_mul_div d hx) ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    refine subset_closure (AddSubmonoid.mem_rescaledPoints_iff.mpr ?_)
    let am := min (Nat.floor ((m : ℝ) * x 0)) (d * m)
    refine ⟨m, hm, toLex (fun _ : Fin 1 ↦ (am : ℤ)), ?_, ?_⟩
    · rw [AddSubmonoid.mem_gradedLevel_iff, AlgebraValuation.mem_seriesSemigroup_iff]
      exact ⟨(MvPolynomial.X 0) ^ am,
        (toricProjLineBundle_series_apply d m).symm ▸
          X_pow_mem_restrictTotalDegree (min_le_right _ _),
        ofPolynomialFlag_X_pow am⟩
    · ext i; rw [Fin.eq_zero i]
      change ((m : ℝ)⁻¹ * (am : ℝ)) = ((am : ℝ) / m)
      ring

/-- Boundedness of the Okounkov body of `toricProjLineBundle d`. -/
theorem hasBoundedBody_toricProjLineBundle (d : ℕ) :
    (toricProjLineBundle d).HasBoundedBody (AdmissibleFlagValuation.ofPolynomialFlag ℚ 1) := by
  rw [NormFilteredGradedAlgebra.hasBoundedBody_def]
  refine (isCompact_Icc (a := (0 : Fin 1 → ℝ)) (b := fun _ ↦ (d : ℝ))).isBounded.subset
    fun x hx ↦ ?_
  have hbody := AddSubmonoid.rescaledPoints_subset_newtonOkounkovBody _ _ hx
  rw [← AlgebraValuation.seriesNewtonOkounkovBody_def,
    ← NormFilteredGradedAlgebra.okounkovBody_def, okounkovBody_toricProjLineBundle d] at hbody
  exact ⟨fun i ↦ by rw [Fin.eq_zero i]; exact hbody.1,
    fun i ↦ by rw [Fin.eq_zero i]; exact hbody.2⟩

/-- For `1 ≤ d`, the valuation semigroup of `toricProjLineBundle d` generates
`Lex (Fin 1 → ℤ) × ℤ` as an additive subgroup. -/
theorem group_closure_semigroup_toricProjLineBundle {d : ℕ} (hd : 1 ≤ d) :
    AddSubgroup.closure (Prod.map id (Nat.cast : ℕ → ℤ) ''
      ((AdmissibleFlagValuation.ofPolynomialFlag ℚ 1).toAlgebraValuation.seriesSemigroup
        (toricProjLineBundle d).series : Set (Lex (Fin 1 → ℤ) × ℕ))) = ⊤ := by
  let v := AdmissibleFlagValuation.ofPolynomialFlag ℚ 1
  let H := AddSubgroup.closure (Prod.map id (Nat.cast : ℕ → ℤ) ''
    (v.toAlgebraValuation.seriesSemigroup (toricProjLineBundle d).series :
      Set (Lex (Fin 1 → ℤ) × ℕ)))
  change H = ⊤
  have h01 : ((0 : Lex (Fin 1 → ℤ)), (1 : ℤ)) ∈ H := by
    refine AddSubgroup.subset_closure ⟨(0, 1), ?_, rfl⟩
    rw [SetLike.mem_coe, AlgebraValuation.mem_seriesSemigroup_iff]
    exact ⟨1, (toricProjLineBundle_series_apply d 1).symm ▸
      X_pow_mem_restrictTotalDegree (by omega : 0 ≤ d * 1), v.toAlgebraValuation.map_one⟩
  have h11 : (toLex (fun _ : Fin 1 ↦ (1 : ℤ)), (1 : ℤ)) ∈ H := by
    refine AddSubgroup.subset_closure ⟨(toLex (fun _ : Fin 1 ↦ (1 : ℤ)), 1), ?_, rfl⟩
    rw [SetLike.mem_coe, AlgebraValuation.mem_seriesSemigroup_iff]
    exact ⟨MvPolynomial.X 0, (toricProjLineBundle_series_apply d 1).symm ▸ by
        simpa using X_pow_mem_restrictTotalDegree (a := 1) (n := d * 1) (by omega),
      by simpa using ofPolynomialFlag_X_pow 1⟩
  have h10 : (toLex (fun _ : Fin 1 ↦ (1 : ℤ)), (0 : ℤ)) ∈ H := by
    simpa [Prod.mk_sub_mk] using H.sub_mem h11 h01
  refine top_unique fun ⟨γ, z⟩ _ ↦ ?_
  have hγ_eq : (γ, z) = (ofLex γ 0) • (toLex (fun _ : Fin 1 ↦ (1 : ℤ)), (0 : ℤ)) +
      z • ((0 : Lex (Fin 1 → ℤ)), 1) := by
    refine Prod.ext ?_ (by simp)
    apply ofLex.injective; funext i; rw [Fin.eq_zero i]
    let eval0 : Lex (Fin 1 → ℤ) →+ ℤ :=
      { toFun := fun x ↦ ofLex x 0
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl }
    have hfst : ofLex ((ofLex γ 0) • (toLex (fun _ : Fin 1 ↦ (1 : ℤ)), (0 : ℤ)) +
        z • ((0 : Lex (Fin 1 → ℤ)), (1 : ℤ))).1 0 = ofLex γ 0 := by
      change eval0 ((ofLex γ 0) • toLex (fun _ : Fin 1 ↦ (1 : ℤ)) +
        z • (0 : Lex (Fin 1 → ℤ))) = ofLex γ 0
      rw [map_add, map_zsmul, map_zsmul, map_zero, smul_zero, add_zero]
      change (ofLex γ 0) • (1 : ℤ) = ofLex γ 0
      rw [smul_eq_mul, mul_one]
    exact hfst.symm
  rw [hγ_eq]
  exact H.add_mem (H.zsmul_mem h10 _) (H.zsmul_mem h01 _)

private lemma mem_thresholdIntegral_toricBundleMonom_iff {d m a : ℕ} (ha : a ≤ d * m) (t : ℝ) :
    toricBundleMonom d m a ha ∈ (toricProjLineBundle d).thresholdIntegral m ((m : ℝ) * t) ↔
      (m : ℝ) * t ≤ min (a : ℝ) ((d * m : ℝ) - (a : ℝ)) := by
  rw [NormFilteredGradedAlgebra.mem_thresholdIntegral_iff]
  have hint : toricBundleMonom d m a ha ∈ (toricProjLineBundle d).integralSections m := by
    rw [mem_toricProjLineBundle_integralSections_iff]
    intro b _
    change ∃ z : ℤ, ((MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℚ) ^ a).coeff
      (Finsupp.single 0 b) = (z : ℚ)
    rw [coeff_X_pow_single]; split_ifs
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
  have hnorm : (toricProjLineBundle d).sectionNorm m (toricBundleMonom d m a ha) =
      max (Real.exp ((a : ℝ) - (d * m : ℝ))) (Real.exp (-(a : ℝ))) := by
    rw [toricProjLineBundle_sectionNorm_apply]
    have hsum : ∀ f : ℕ → ℝ,
        (∑ b ∈ Finset.range (d * m + 1),
          |((toricBundleMonom d m a ha).1.coeff (Finsupp.single 0 b) : ℝ)| * f b) = f a :=
            fun f ↦ by
      have hmem : a ∈ Finset.range (d * m + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le ha)
      change ∑ b ∈ Finset.range (d * m + 1),
        |(((MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℚ) ^ a).coeff
          (Finsupp.single 0 b) : ℝ)| * f b = f a
      simp_rw [coeff_X_pow_single]
      rw [Finset.sum_eq_single a (fun _ _ hb ↦ by simp [hb.symm]) (fun h ↦ absurd hmem h)]
      simp
    rw [hsum, hsum]
  rw [hnorm]
  refine ⟨fun h ↦ le_min (by linarith [Real.exp_le_exp.mp ((le_max_right _ _).trans h.2)])
      (by linarith [Real.exp_le_exp.mp ((le_max_left _ _).trans h.2)]), fun h ↦ ⟨hint, ?_⟩⟩
  refine max_le (Real.exp_le_exp.mpr ?_) (Real.exp_le_exp.mpr ?_)
  · linarith [min_le_right (a : ℝ) ((d * m : ℝ) - (a : ℝ))]
  · linarith [min_le_left (a : ℝ) ((d * m : ℝ) - (a : ℝ))]

private lemma le_min_of_mem_okounkovSlice (d : ℕ) {t : ℝ} {x : Fin 1 → ℝ}
    (hx : x ∈ (toricProjLineBundle d).okounkovSlice
      (AdmissibleFlagValuation.ofPolynomialFlag ℚ 1) t) :
    t ≤ min (x 0) ((d : ℝ) - x 0) := by
  let v := AdmissibleFlagValuation.ofPolynomialFlag ℚ 1
  change x ∈ (toricProjLineBundle d).okounkovSlice v t at hx
  rw [NormFilteredGradedAlgebra.okounkovSlice_def, AlgebraValuation.seriesNewtonOkounkovBody_def,
    AddSubmonoid.newtonOkounkovBody_eq_closure_rescaledPoints] at hx
  have hclosed : IsClosed {y : Fin 1 → ℝ | t ≤ min (y 0) ((d : ℝ) - y 0)} :=
    isClosed_le continuous_const
      ((continuous_apply 0).min (continuous_const.sub (continuous_apply 0)))
  refine (hclosed.closure_subset_iff.mpr fun y hy ↦ ?_) hx
  rw [AddSubmonoid.mem_rescaledPoints_iff] at hy
  obtain ⟨m, hm, γ, hγ, rfl⟩ := hy
  rw [AddSubmonoid.mem_gradedLevel_iff, AlgebraValuation.mem_seriesSemigroup_iff] at hγ
  obtain ⟨f, hf_slice, hvf⟩ := hγ
  obtain ⟨a, ha, ha_eq, ha_ne⟩ :=
    coeff_ne_zero_of_ofPolynomialFlag_eq ((toricProjLineBundle d).slice_le_series t m hf_slice) hvf
  rcases hf_slice with ⟨u, hu_filt, rfl⟩
  have hu_ex : ∃ w ∈ (toricProjLineBundle d).thresholdIntegral m ((m : ℝ) * t),
      w.1.coeff (Finsupp.single 0 a) ≠ 0 := by
    by_contra h0; push Not at h0
    have hvan : ∀ z ∈ (toricProjLineBundle d).filtration m ((m : ℝ) * t),
        z.1.coeff (Finsupp.single 0 a) = 0 := fun z hz ↦ by
      rw [NormFilteredGradedAlgebra.filtration_def] at hz
      induction hz using Submodule.span_induction with
      | mem w hw => exact h0 w hw
      | zero => simp
      | add _ _ _ _ ih₁ ih₂ => simp [ih₁, ih₂]
      | smul _ _ _ ih => simp [ih]
    exact ha_ne (hvan u hu_filt)
  obtain ⟨w, hw, hw_ne⟩ := hu_ex
  rw [NormFilteredGradedAlgebra.mem_thresholdIntegral_iff] at hw
  obtain ⟨z, hz⟩ := (mem_toricProjLineBundle_integralSections_iff d m w).mp hw.1 a ha
  have hz_ge : (1 : ℝ) ≤ |(w.1.coeff (Finsupp.single 0 a) : ℝ)| := by
    rw [hz, Rat.cast_intCast, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (fun h ↦ hw_ne (by simpa [h] using hz))
  have hb1 : Real.exp ((a : ℝ) - (d * m : ℝ)) ≤ Real.exp (-((m : ℝ) * t)) :=
    (le_mul_of_one_le_left (Real.exp_pos _).le hz_ge).trans
      ((term_le_sectionNorm_left ha w).trans hw.2)
  have hb2 : Real.exp (-(a : ℝ)) ≤ Real.exp (-((m : ℝ) * t)) :=
    (le_mul_of_one_le_left (Real.exp_pos _).le hz_ge).trans
      ((term_le_sectionNorm_right ha w).trans hw.2)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, coordMap_apply, ← ha_eq,
    Int.cast_natCast, ← div_eq_inv_mul]
  refine le_min ((le_div_iff₀ hm_pos).mpr (by nlinarith [Real.exp_le_exp.mp hb2]))
    (le_sub_iff_add_le.mpr ?_)
  rw [add_div_eq_mul_add_div _ _ hm_pos.ne', div_le_iff₀ hm_pos]
  nlinarith [Real.exp_le_exp.mp hb1]

private lemma mem_okounkovSlice_of_lt_min (d : ℕ) {t : ℝ} {x : Fin 1 → ℝ}
    (hx : 0 ≤ x 0 ∧ x 0 ≤ (d : ℝ)) (ht : t < min (x 0) ((d : ℝ) - x 0)) :
    x ∈ (toricProjLineBundle d).okounkovSlice
      (AdmissibleFlagValuation.ofPolynomialFlag ℚ 1) t := by
  let v := AdmissibleFlagValuation.ofPolynomialFlag ℚ 1
  change x ∈ (toricProjLineBundle d).okounkovSlice v t
  let a : ℕ → ℕ := fun m ↦ min (Nat.floor ((m : ℝ) * x 0)) (d * m)
  have htend := tendsto_floor_mul_div d hx
  have htend_min : Tendsto (fun m : ℕ ↦ min ((a m : ℝ) / m) ((d : ℝ) - (a m : ℝ) / m))
      atTop (𝓝 (min (x 0) ((d : ℝ) - x 0))) :=
    ((tendsto_pi_nhds.mp htend) 0).min
      ((tendsto_const_nhds (x := (d : ℝ))).sub ((tendsto_pi_nhds.mp htend) 0))
  have hev_mem : ∀ᶠ m : ℕ in atTop,
      (fun _ : Fin 1 ↦ (a m : ℝ) / m) ∈ (toricProjLineBundle d).okounkovSlice v t := by
    filter_upwards [eventually_ge_atTop 1, htend_min.eventually (lt_mem_nhds ht)] with m hm htm
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hmt : (m : ℝ) * t ≤ min (a m : ℝ) ((d * m : ℝ) - (a m : ℝ)) := by
      refine le_min (by nlinarith [(le_div_iff₀ hm_pos).mp (htm.le.trans (min_le_left _ _))]) ?_
      have hmul := mul_le_mul_of_nonneg_left
        (le_sub_iff_add_le.mp (htm.le.trans (min_le_right _ _))) hm_pos.le
      rw [mul_add, mul_div_cancel₀ _ hm_pos.ne'] at hmul; linarith
    have hmon_mem : (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℚ) ^ a m ∈
        (toricProjLineBundle d).slice t m :=
      ⟨toricBundleMonom d m (a m) (min_le_right _ _), Submodule.subset_span
        ((mem_thresholdIntegral_toricBundleMonom_iff (min_le_right _ _) t).mpr hmt), rfl⟩
    rw [NormFilteredGradedAlgebra.okounkovSlice_def, AlgebraValuation.seriesNewtonOkounkovBody_def]
    refine AddSubmonoid.rescaledPoints_subset_newtonOkounkovBody _ _
      (AddSubmonoid.mem_rescaledPoints_iff.mpr ⟨m, hm, toLex (fun _ : Fin 1 ↦ (a m : ℤ)), ?_, ?_⟩)
    · rw [AddSubmonoid.mem_gradedLevel_iff, AlgebraValuation.mem_seriesSemigroup_iff]
      exact ⟨_, hmon_mem, ofPolynomialFlag_X_pow (a m)⟩
    · ext i; rw [Fin.eq_zero i]
      change ((m : ℝ)⁻¹ * (a m : ℝ)) = ((a m : ℝ) / m)
      ring
  exact ((toricProjLineBundle d).isClosed_okounkovSlice v t).mem_of_tendsto htend hev_mem

/-- Exact formula for the Boucksom–Chen concave transform of `toricProjLineBundle d`:
`G(x) = min (x 0) (d - x 0)` on `[0, d]`, a piecewise-affine tent with corner at `d / 2`. -/
theorem concaveTransformReal_toricProjLineBundle (d : ℕ) {x : Fin 1 → ℝ}
    (hx : 0 ≤ x 0 ∧ x 0 ≤ (d : ℝ)) :
    (toricProjLineBundle d).concaveTransformReal (AdmissibleFlagValuation.ofPolynomialFlag ℚ 1) x =
      min (x 0) ((d : ℝ) - x 0) := by
  let v := AdmissibleFlagValuation.ofPolynomialFlag ℚ 1
  change (toricProjLineBundle d).concaveTransformReal v x = min (x 0) ((d : ℝ) - x 0)
  have hx_zero : x ∈ (toricProjLineBundle d).okounkovSlice v 0 := by
    have hsub : (toricProjLineBundle d).okounkovBody v ⊆
        (toricProjLineBundle d).okounkovSlice v 0 := by
      rw [NormFilteredGradedAlgebra.okounkovBody_def, NormFilteredGradedAlgebra.okounkovSlice_def,
        AlgebraValuation.seriesNewtonOkounkovBody_def,
        AlgebraValuation.seriesNewtonOkounkovBody_def,
        AddSubmonoid.newtonOkounkovBody_eq_closure_rescaledPoints,
        AddSubmonoid.newtonOkounkovBody_eq_closure_rescaledPoints]
      refine closure_mono fun y hy ↦ ?_
      rw [AddSubmonoid.mem_rescaledPoints_iff] at hy ⊢
      obtain ⟨m, hm, γ, hγ, rfl⟩ := hy
      rw [AddSubmonoid.mem_gradedLevel_iff, AlgebraValuation.mem_seriesSemigroup_iff] at hγ
      obtain ⟨f, hf, hvf⟩ := hγ
      have hf_slice : f ∈ (toricProjLineBundle d).slice 0 m := by
        rw [NormFilteredGradedAlgebra.slice_def, mul_zero]
        have hf_sum := congrArg Subtype.val (toricBundleSeries_eq_sum d m ⟨f, hf⟩)
        rw [Submodule.coe_sum] at hf_sum; change f = _ at hf_sum; rw [hf_sum]
        refine Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ ?_
        refine ⟨toricBundleMonom d m a (Nat.lt_succ_iff.mp a.2), Submodule.subset_span ?_, rfl⟩
        rw [show (0 : ℝ) = (m : ℝ) * 0 from (mul_zero _).symm,
          mem_thresholdIntegral_toricBundleMonom_iff (Nat.lt_succ_iff.mp a.2) 0, mul_zero]
        exact le_min (Nat.cast_nonneg _)
          (sub_nonneg.mpr (by exact_mod_cast Nat.lt_succ_iff.mp a.2))
      exact ⟨m, hm, γ, (toricProjLineBundle d).mem_semigroupSlice_iff v |>.mpr ⟨f, hf_slice, hvf⟩,
        rfl⟩
    exact hsub ((okounkovBody_toricProjLineBundle d).symm ▸ hx)
  have hle : (toricProjLineBundle d).concaveTransformReal v x ≤ min (x 0) ((d : ℝ) - x 0) := by
    rw [← EReal.coe_le_coe_iff, (toricProjLineBundle d).coe_concaveTransformReal_of_mem_iUnion v
        (isLinearlyBounded_toricProjLineBundle d) (Set.mem_iUnion.mpr ⟨0, hx_zero⟩),
      NormFilteredGradedAlgebra.concaveTransform_def]
    exact sSup_le fun _ ⟨_, ht,
      h_eq⟩ ↦ h_eq ▸ EReal.coe_le_coe_iff.mpr (le_min_of_mem_okounkovSlice d ht)
  have hge : min (x 0) ((d : ℝ) - x 0) ≤ (toricProjLineBundle d).concaveTransformReal v x :=
    le_of_forall_pos_le_add fun ε hε ↦ by
      linarith [(toricProjLineBundle d).le_concaveTransformReal_of_mem_okounkovSlice v
        (isLinearlyBounded_toricProjLineBundle d)
        (mem_okounkovSlice_of_lt_min d hx (sub_lt_self _ hε))]
  exact le_antisymm hle hge

/-! ### 5. Direct Small-Section Box Counting -/

private noncomputable def toricWeight (d m a : ℕ) : ℝ :=
  min (a : ℝ) ((d * m : ℝ) - (a : ℝ))

private lemma toricWeight_nonneg {d m a : ℕ} (ha : a ≤ d * m) : 0 ≤ toricWeight d m a :=
  le_min (Nat.cast_nonneg a) (sub_nonneg.mpr (by exact_mod_cast ha))

private noncomputable def toricPolyOfInt (d m : ℕ) (c : Fin (d * m + 1) → ℤ) :
    (toricProjLineBundle d).series m :=
  ∑ a : Fin (d * m + 1), (c a : ℚ) • toricBundleMonom d m a (Nat.lt_succ_iff.mp a.2)

private lemma toricPolyOfInt_coeff (d m : ℕ) (c : Fin (d * m + 1) → ℤ) (a : Fin (d * m + 1)) :
    (toricPolyOfInt d m c).1.coeff (Finsupp.single 0 a) = (c a : ℚ) := by
  simp only [toricPolyOfInt, Submodule.coe_sum, MvPolynomial.coeff_sum]
  have hterm : ∀ b : Fin (d * m + 1),
      ((c b : ℚ) • toricBundleMonom d m b (Nat.lt_succ_iff.mp b.2) :
          (toricProjLineBundle d).series m).1.coeff (Finsupp.single 0 a) =
        if (b : ℕ) = a then (c b : ℚ) else 0 := fun b ↦ by
    change ((c b : ℚ) • (MvPolynomial.X (0 : Fin 1) ^ (b : ℕ))).coeff (Finsupp.single 0 a) = _
    rw [MvPolynomial.coeff_smul, coeff_X_pow_single, smul_eq_mul]
    split_ifs
    · exact mul_one _
    · exact mul_zero _
  calc ∑ b : Fin (d * m + 1),
        ((c b : ℚ) • toricBundleMonom d m b (Nat.lt_succ_iff.mp b.2) :
            (toricProjLineBundle d).series m).1.coeff (Finsupp.single 0 a)
      = ∑ b : Fin (d * m + 1), if (b : ℕ) = a then (c b : ℚ) else 0 :=
        Finset.sum_congr rfl fun b _ ↦ hterm b
    _ = (c a : ℚ) := by
        rw [Finset.sum_eq_single a (fun _ _ hb ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hb)
          (fun h ↦ absurd (Finset.mem_univ a) h)]
        exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h

private lemma toricPolyOfInt_injective (d m : ℕ) : Function.Injective (toricPolyOfInt d m) := by
  intro c₁ c₂ h; ext a
  have hc := congrArg (fun x : (toricProjLineBundle d).series m ↦
    x.1.coeff (Finsupp.single 0 a)) h
  rwa [toricPolyOfInt_coeff, toricPolyOfInt_coeff, Int.cast_inj] at hc

private lemma int_mem_Icc_nat_iff (z : ℤ) (B : ℕ) :
    z ∈ Finset.Icc (-(B : ℤ)) (B : ℤ) ↔ |(z : ℝ)| ≤ (B : ℝ) := by
  rw [Finset.mem_Icc, abs_le]
  simp only [← Int.cast_le (R := ℝ), Int.cast_neg, Int.cast_natCast]

private lemma card_Icc_neg_nat (B : ℕ) : (Finset.Icc (-(B : ℤ)) (B : ℤ)).card = 2 * B + 1 := by
  rw [Int.card_Icc]; omega

private lemma arithSectionCount_toricProjLineBundle_le (d m : ℕ) :
    (toricProjLineBundle d).arithSectionCount m ≤
      ∏ a : Fin (d * m + 1), (2 * ⌊Real.exp (toricWeight d m a)⌋₊ + 1) := by
  let B : Fin (d * m + 1) → ℕ := fun a ↦ ⌊Real.exp (toricWeight d m a)⌋₊
  let box : Finset (Fin (d * m + 1) → ℤ) :=
    Fintype.piFinset fun a ↦ Finset.Icc (-(B a : ℤ)) (B a : ℤ)
  have hsub : (toricProjLineBundle d).smallIntegralSections m ⊆
      toricPolyOfInt d m '' (box : Set (Fin (d * m + 1) → ℤ)) := by
    intro x hx
    rw [NormFilteredGradedAlgebra.mem_smallIntegralSections_iff] at hx
    choose c hc using fun a : Fin (d * m + 1) ↦
      (mem_toricProjLineBundle_integralSections_iff d m x).mp hx.1 a (Nat.lt_succ_iff.mp a.2)
    have hx_eq : toricPolyOfInt d m c = x := by
      apply Subtype.ext
      conv_rhs => rw [congrArg Subtype.val (toricBundleSeries_eq_sum d m x)]
      simp only [toricPolyOfInt, Submodule.coe_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [hc a]
    refine ⟨c, ?_, hx_eq⟩
    rw [Finset.mem_coe, Fintype.mem_piFinset]; intro a; rw [int_mem_Icc_nat_iff]
    have ha : (a : ℕ) ≤ d * m := Nat.lt_succ_iff.mp a.2
    have h1 : |(c a : ℝ)| * Real.exp ((a : ℝ) - (d * m : ℝ)) ≤ 1 := by
      calc |(c a : ℝ)| * Real.exp ((a : ℝ) - (d * m : ℝ))
          = |((x.1.coeff (Finsupp.single 0 a)) : ℝ)| * Real.exp ((a : ℝ) - (d * m : ℝ)) := by
              rw [hc a, Rat.cast_intCast]
        _ ≤ (toricProjLineBundle d).sectionNorm m x := term_le_sectionNorm_left ha x
        _ ≤ 1 := hx.2
    have h2 : |(c a : ℝ)| * Real.exp (-(a : ℝ)) ≤ 1 := by
      calc |(c a : ℝ)| * Real.exp (-(a : ℝ))
          = |((x.1.coeff (Finsupp.single 0 a)) : ℝ)| * Real.exp (-(a : ℝ)) := by
              rw [hc a, Rat.cast_intCast]
        _ ≤ (toricProjLineBundle d).sectionNorm m x := term_le_sectionNorm_right ha x
        _ ≤ 1 := hx.2
    have hle_exp : |(c a : ℝ)| ≤ Real.exp (toricWeight d m a) := by
      rcases le_total (a : ℝ) ((d * m : ℝ) - (a : ℝ)) with h | h
      · rw [toricWeight, min_eq_left h]
        have := (le_div_iff₀ (Real.exp_pos _)).mpr h2
        rwa [one_div, Real.exp_neg, inv_inv] at this
      · rw [toricWeight, min_eq_right h]
        have := (le_div_iff₀ (Real.exp_pos _)).mpr h1
        rwa [one_div, ← Real.exp_neg, neg_sub] at this
    have hnat_eq : ((c a).natAbs : ℤ) = |c a| := Int.natCast_natAbs (c a)
    have hle' : ((c a).natAbs : ℝ) ≤ Real.exp (toricWeight d m a) := by
      rw [← Int.cast_natCast (R := ℝ), hnat_eq, Int.cast_abs]
      exact hle_exp
    have hnat : (c a).natAbs ≤ B a := Nat.le_floor hle'
    change |(c a : ℝ)| ≤ (B a : ℝ)
    rw [← Int.cast_abs, ← hnat_eq]
    exact_mod_cast hnat
  calc
    (toricProjLineBundle d).arithSectionCount m
      = ((toricProjLineBundle d).smallIntegralSections m).ncard :=
        (toricProjLineBundle d).arithSectionCount_def m
    _ ≤ (toricPolyOfInt d m '' (box : Set (Fin (d * m + 1) → ℤ))).ncard :=
        Set.ncard_le_ncard hsub (Set.Finite.image _ box.finite_toSet)
    _ = box.card := by
        rw [Set.ncard_image_of_injective _ (toricPolyOfInt_injective d m), Set.ncard_coe_finset]
    _ = ∏ a : Fin (d * m + 1), (2 * B a + 1) := by
        rw [Fintype.card_piFinset]; exact Finset.prod_congr rfl fun a _ ↦ card_Icc_neg_nat (B a)

private lemma sum_weighted_box_le_one {d m : ℕ} (c : Fin (d * m + 1) → ℤ)
    (hc : ∀ a : Fin (d * m + 1), |(c a : ℝ)| ≤ Real.exp (toricWeight d m a) / ((d * m + 1 : ℕ) : ℝ))
    {f : ℕ → ℝ} (hf : ∀ a : Fin (d * m + 1), toricWeight d m a + f a ≤ 0) :
    ∑ a ∈ Finset.range (d * m + 1),
      |((toricPolyOfInt d m c).1.coeff (Finsupp.single 0 a) : ℝ)| * Real.exp (f a) ≤ 1 := by
  rw [← Fin.sum_univ_eq_sum_range]
  calc
    ∑ a : Fin (d * m + 1),
        |((toricPolyOfInt d m c).1.coeff (Finsupp.single 0 a) : ℝ)| * Real.exp (f a)
      ≤ ∑ _ : Fin (d * m + 1), (1 : ℝ) / ((d * m + 1 : ℕ) : ℝ) := by
        refine Finset.sum_le_sum fun a _ ↦ ?_
        rw [toricPolyOfInt_coeff, Rat.cast_intCast]
        have hexp : Real.exp (toricWeight d m a) * Real.exp (f a) ≤ 1 := by
          rw [← Real.exp_add, Real.exp_le_one_iff]; exact hf a
        calc |(c a : ℝ)| * Real.exp (f a)
            ≤ (Real.exp (toricWeight d m a) / ((d * m + 1 : ℕ) : ℝ)) * Real.exp (f a) :=
              mul_le_mul_of_nonneg_right (hc a) (Real.exp_pos _).le
          _ = (Real.exp (toricWeight d m a) * Real.exp (f a)) / ((d * m + 1 : ℕ) : ℝ) := by ring
          _ ≤ 1 / ((d * m + 1 : ℕ) : ℝ) := div_le_div_of_nonneg_right hexp (Nat.cast_nonneg _)
    _ = 1 := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, one_div,
          mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))]

private lemma le_arithSectionCount_toricProjLineBundle (d m : ℕ) :
    (∏ a : Fin (d * m + 1),
      (2 * ⌊Real.exp (toricWeight d m a) / ((d * m + 1 : ℕ) : ℝ)⌋₊ + 1)) ≤
      (toricProjLineBundle d).arithSectionCount m := by
  let B : Fin (d * m + 1) → ℕ := fun a ↦
    ⌊Real.exp (toricWeight d m a) / ((d * m + 1 : ℕ) : ℝ)⌋₊
  let box : Finset (Fin (d * m + 1) → ℤ) :=
    Fintype.piFinset fun a ↦ Finset.Icc (-(B a : ℤ)) (B a : ℤ)
  have hsub : toricPolyOfInt d m '' (box : Set (Fin (d * m + 1) → ℤ)) ⊆
      (toricProjLineBundle d).smallIntegralSections m := by
    rintro _ ⟨c, hc, rfl⟩
    rw [NormFilteredGradedAlgebra.mem_smallIntegralSections_iff]
    refine ⟨(mem_toricProjLineBundle_integralSections_iff d m _).mpr fun a ha ↦
        ⟨c ⟨a, Nat.lt_succ_of_le ha⟩, toricPolyOfInt_coeff d m c ⟨a, Nat.lt_succ_of_le ha⟩⟩, ?_⟩
    rw [Finset.mem_coe, Fintype.mem_piFinset] at hc
    have hcoeff_le : ∀ a : Fin (d * m + 1),
        |(c a : ℝ)| ≤ Real.exp (toricWeight d m a) / ((d * m + 1 : ℕ) : ℝ) := fun a ↦
      ((int_mem_Icc_nat_iff (c a) (B a)).mp (hc a)).trans
        (Nat.floor_le (div_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _)))
    rw [toricProjLineBundle_sectionNorm_apply]
    exact max_le
      (sum_weighted_box_le_one c hcoeff_le fun a ↦ by
        unfold toricWeight; linarith [min_le_right (a : ℝ) ((d * m : ℝ) - (a : ℝ))])
      (sum_weighted_box_le_one c hcoeff_le fun a ↦ by
        unfold toricWeight; linarith [min_le_left (a : ℝ) ((d * m : ℝ) - (a : ℝ))])
  calc
    ∏ a : Fin (d * m + 1), (2 * B a + 1)
      = box.card := by
        rw [Fintype.card_piFinset]
        exact Finset.prod_congr rfl fun a _ ↦ (card_Icc_neg_nat (B a)).symm
    _ = (toricPolyOfInt d m '' (box : Set (Fin (d * m + 1) → ℤ))).ncard := by
        rw [Set.ncard_image_of_injective _ (toricPolyOfInt_injective d m), Set.ncard_coe_finset]
    _ ≤ (toricProjLineBundle d).arithSectionCount m := by
        rw [(toricProjLineBundle d).arithSectionCount_def m]
        exact Set.ncard_le_ncard hsub ((toricProjLineBundle d).smallIntegralSections_finite m)

private lemma sum_min_sub_bounds (n : ℕ) :
    let S := ∑ a ∈ Finset.range (n + 1), min a (n - a)
    n ^ 2 ≤ 4 * S + 1 ∧ 4 * S ≤ n ^ 2 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | _ | k
    · decide
    · decide
    · have hstep : ∑ a ∈ Finset.range (k + 3), min a (k + 2 - a) =
          (∑ a ∈ Finset.range (k + 1), min a (k - a)) + (k + 1) := by
        rw [Finset.sum_range_succ, Nat.sub_self, min_zero, add_zero, Finset.sum_range_succ',
          Nat.sub_zero, Nat.zero_min, add_zero]
        have hterm : ∀ b ∈ Finset.range (k + 1), min (b + 1) (k + 2 - (b + 1)) =
            min b (k - b) + 1 := fun b hb ↦ by
          have hb' : b ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb); omega
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_range, smul_eq_mul, mul_one]
      obtain ⟨ih1, ih2⟩ := ih k (by omega)
      rw [hstep]; constructor <;> nlinarith

private lemma sum_toricWeight_bounds (d m : ℕ) :
    ((d : ℝ) ^ 2 * (m : ℝ) ^ 2 - 1) / 4 ≤
        ∑ a ∈ Finset.range (d * m + 1), toricWeight d m a ∧
      ∑ a ∈ Finset.range (d * m + 1), toricWeight d m a ≤
        (d : ℝ) ^ 2 * (m : ℝ) ^ 2 / 4 := by
  have heq : ∑ a ∈ Finset.range (d * m + 1), toricWeight d m a =
      ((∑ a ∈ Finset.range (d * m + 1), min a (d * m - a) : ℕ) : ℝ) := by
    push_cast
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have ha_le : a ≤ d * m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    rw [toricWeight, Nat.cast_sub ha_le, Nat.cast_mul]
  obtain ⟨hlow, hhigh⟩ := sum_min_sub_bounds (d * m)
  rw [heq]
  have h1 : ((d : ℝ) * (m : ℝ)) ^ 2 ≤
      4 * ((∑ a ∈ Finset.range (d * m + 1), min a (d * m - a) : ℕ) : ℝ) + 1 := by
        exact_mod_cast hlow
  have h2 : 4 * ((∑ a ∈ Finset.range (d * m + 1), min a (d * m - a) : ℕ) : ℝ) ≤
      ((d : ℝ) * (m : ℝ)) ^ 2 := by exact_mod_cast hhigh
  constructor <;> linarith [show ((d : ℝ) * (m : ℝ)) ^ 2 = (d : ℝ) ^ 2 * (m : ℝ) ^ 2 by ring]

/-- Direct small-section box-counting proof that
`ĥ⁰(toricProjLineBundle d, m) / (m² / 2) → d² / 2` as `m → ∞`. -/
theorem tendsto_h0Hat_toricProjLineBundle_direct (d : ℕ) :
    Tendsto (fun m : ℕ ↦ (toricProjLineBundle d).h0Hat m / ((m : ℝ) ^ 2 / 2))
      atTop (𝓝 ((d : ℝ) ^ 2 / 2)) := by
  have hupper_h0 : ∀ m : ℕ, (toricProjLineBundle d).h0Hat m ≤
      (∑ a ∈ Finset.range (d * m + 1), toricWeight d m a) +
        ((d * m + 1 : ℕ) : ℝ) * Real.log 3 := fun m ↦ by
    rw [NormFilteredGradedAlgebra.h0Hat_def]
    have hcard_pos : (0 : ℝ) < (toricProjLineBundle d).arithSectionCount m := by
      exact_mod_cast (toricProjLineBundle d).arithSectionCount_pos m
    have hcard_r : ((toricProjLineBundle d).arithSectionCount m : ℝ) ≤
        ∏ a : Fin (d * m + 1), ((2 * ⌊Real.exp (toricWeight d m a)⌋₊ + 1 : ℕ) : ℝ) := by
      exact_mod_cast arithSectionCount_toricProjLineBundle_le d m
    refine (Real.log_le_log hcard_pos hcard_r).trans ?_
    rw [Real.log_prod fun _ _ ↦ Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)]
    calc
      ∑ a : Fin (d * m + 1), Real.log ((2 * ⌊Real.exp (toricWeight d m a)⌋₊ + 1 : ℕ) : ℝ)
        ≤ ∑ a : Fin (d * m + 1), (toricWeight d m a + Real.log 3) := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          have hexp1 : 1 ≤ Real.exp (toricWeight d m a) :=
            Real.one_le_exp (toricWeight_nonneg (Nat.lt_succ_iff.mp a.2))
          have hfloor : (⌊Real.exp (toricWeight d m a)⌋₊ : ℝ) ≤ Real.exp (toricWeight d m a) :=
            Nat.floor_le (Real.exp_pos _).le
          calc Real.log ((2 * ⌊Real.exp (toricWeight d m a)⌋₊ + 1 : ℕ) : ℝ)
              ≤ Real.log (3 * Real.exp (toricWeight d m a)) :=
                Real.log_le_log (Nat.cast_pos.mpr (Nat.succ_pos _)) (by push_cast; linarith)
            _ = _ := by rw [Real.log_mul (by norm_num) (Real.exp_ne_zero _), Real.log_exp, add_comm]
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
            ← Fin.sum_univ_eq_sum_range]
  have hlower_h0 : ∀ m : ℕ, (∑ a ∈ Finset.range (d * m + 1), toricWeight d m a) -
        ((d * m + 1 : ℕ) : ℝ) * Real.log ((d * m + 1 : ℕ) : ℝ) ≤
        (toricProjLineBundle d).h0Hat m := fun m ↦ by
    rw [NormFilteredGradedAlgebra.h0Hat_def]
    have hcard_r : (∏ a : Fin (d * m + 1),
        ((2 * ⌊Real.exp (toricWeight d m a) / ((d * m + 1 : ℕ) : ℝ)⌋₊ + 1 : ℕ) : ℝ)) ≤
        ((toricProjLineBundle d).arithSectionCount m : ℝ) := by
      exact_mod_cast le_arithSectionCount_toricProjLineBundle d m
    have hprod_pos : (0 : ℝ) < ∏ a : Fin (d * m + 1),
        ((2 * ⌊Real.exp (toricWeight d m a) / ((d * m + 1 : ℕ) : ℝ)⌋₊ + 1 : ℕ) : ℝ) :=
      Finset.prod_pos fun _ _ ↦ Nat.cast_pos.mpr (Nat.succ_pos _)
    refine le_trans ?_ (Real.log_le_log hprod_pos hcard_r)
    rw [Real.log_prod fun _ _ ↦ Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)]
    calc
      (∑ a ∈ Finset.range (d * m + 1), toricWeight d m a) -
          ((d * m + 1 : ℕ) : ℝ) * Real.log ((d * m + 1 : ℕ) : ℝ)
        = ∑ a : Fin (d * m + 1), (toricWeight d m a - Real.log ((d * m + 1 : ℕ) : ℝ)) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
            ← Fin.sum_univ_eq_sum_range]
      _ ≤ ∑ a : Fin (d * m + 1),
            Real.log ((2 * ⌊Real.exp (toricWeight d m a) / ((d * m + 1 : ℕ) : ℝ)⌋₊ +
              1 : ℕ) : ℝ) := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          let X : ℝ := Real.exp (toricWeight d m a) / ((d * m + 1 : ℕ) : ℝ)
          have hX_le : X ≤ ((2 * ⌊X⌋₊ + 1 : ℕ) : ℝ) := by
            have hlt := Nat.lt_floor_add_one X; have hfn : (0 : ℝ) ≤ ⌊X⌋₊ := Nat.cast_nonneg _
            push_cast; linarith
          calc toricWeight d m a - Real.log ((d * m + 1 : ℕ) : ℝ)
              = Real.log X := by
                rw [Real.log_div (Real.exp_ne_zero _) (by positivity), Real.log_exp]
            _ ≤ Real.log ((2 * ⌊X⌋₊ + 1 : ℕ) : ℝ) :=
                Real.log_le_log (div_pos (Real.exp_pos _) (by positivity)) hX_le
  let U : ℕ → ℝ := fun m ↦
    (d : ℝ) ^ 2 / 2 + 2 * ((d : ℝ) / (m : ℝ) + 1 / (m : ℝ) ^ 2) * Real.log 3
  let L : ℕ → ℝ := fun m ↦ (d : ℝ) ^ 2 / 2 - 1 / (2 * (m : ℝ) ^ 2) -
    2 * ((d : ℝ) + 1) * (Real.log ((d : ℝ) + 1) / (m : ℝ) + Real.log (m : ℝ) / (m : ℝ))
  have hinv_lim : Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hinv2_lim : Tendsto (fun m : ℕ ↦ 1 / (m : ℝ) ^ 2) atTop (𝓝 0) := by
    simpa [one_div, inv_pow] using hinv_lim.pow 2
  have hlog_lim : Tendsto (fun m : ℕ ↦ Real.log (m : ℝ) / (m : ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hU_lim : Tendsto U atTop (𝓝 ((d : ℝ) ^ 2 / 2)) := by
    have h0 : Tendsto (fun m : ℕ ↦ (d : ℝ) / (m : ℝ) + 1 / (m : ℝ) ^ 2) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using ((tendsto_const_nhds (x := (d : ℝ))).mul hinv_lim).add hinv2_lim
    simpa [U] using (tendsto_const_nhds (x :=
      (d : ℝ) ^ 2 / 2)).add ((h0.const_mul 2).mul_const (Real.log 3))
  have hL_lim : Tendsto L atTop (𝓝 ((d : ℝ) ^ 2 / 2)) := by
    have h1 : Tendsto (fun m : ℕ ↦ 1 / (2 * (m : ℝ) ^ 2)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv, mul_comm] using hinv2_lim.const_mul (1 / 2 : ℝ)
    have h2 : Tendsto (fun m : ℕ ↦ Real.log ((d : ℝ) + 1) / (m : ℝ) +
        Real.log (m : ℝ) / (m : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        ((tendsto_const_nhds (x := Real.log ((d : ℝ) + 1))).mul hinv_lim).add hlog_lim
    simpa [L] using ((tendsto_const_nhds (x := (d : ℝ) ^ 2 / 2)).sub h1).sub
      (h2.const_mul (2 * ((d : ℝ) + 1)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL_lim hU_lim ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hm_pos : (0 : ℝ) < m := by linarith
    have hden_pos : 0 < (m : ℝ) ^ 2 / 2 := by positivity
    obtain ⟨hsum_low, _⟩ := sum_toricWeight_bounds d m
    have hdm_le : ((d * m + 1 : ℕ) : ℝ) ≤ ((d : ℝ) + 1) * (m : ℝ) := by push_cast; nlinarith
    have hlog_le : Real.log ((d * m + 1 : ℕ) : ℝ) ≤ Real.log ((d : ℝ) + 1) + Real.log (m : ℝ) :=
      (Real.log_le_log (by positivity) hdm_le).trans_eq (Real.log_mul (by positivity) hm_pos.ne')
    have herr_le : ((d * m + 1 : ℕ) : ℝ) * Real.log ((d * m + 1 : ℕ) : ℝ) ≤
        ((d : ℝ) + 1) * (m : ℝ) * (Real.log ((d : ℝ) + 1) + Real.log (m : ℝ)) :=
      mul_le_mul hdm_le hlog_le (Real.log_nonneg (by norm_cast; omega)) (by positivity)
    have hnum_le : ((d : ℝ) ^ 2 * (m : ℝ) ^ 2 - 1) / 4 -
        ((d : ℝ) + 1) * (m : ℝ) * (Real.log ((d : ℝ) + 1) + Real.log (m : ℝ)) ≤
        (toricProjLineBundle d).h0Hat m := by linarith [hlower_h0 m]
    refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right hnum_le hden_pos.le)
    dsimp [L]; field_simp [hm_pos.ne']; ring
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hden_pos : 0 < (m : ℝ) ^ 2 / 2 := by positivity
    obtain ⟨_, hsum_high⟩ := sum_toricWeight_bounds d m
    have hnum_le : (toricProjLineBundle d).h0Hat m ≤
        (d : ℝ) ^ 2 * (m : ℝ) ^ 2 / 4 + ((d * m + 1 : ℕ) : ℝ) * Real.log 3 := by
      linarith [hupper_h0 m]
    refine (div_le_div_of_nonneg_right hnum_le hden_pos.le).trans (le_of_eq ?_)
    dsimp [U]; push_cast; field_simp [hm_pos.ne']; ring

/-! ### 6. Boucksom–Chen Integral Comparison and `d = 2` Witness -/

/-- Exact Boucksom–Chen integral on `toricProjLineBundle d`:
`2! * ∫_{Δ} max(G(x), 0) dx = d² / 2`. -/
theorem integral_max_concaveTransformReal_toricProjLineBundle (d : ℕ) :
    (Nat.factorial 2 : ℝ) *
        ∫ x in (toricProjLineBundle d).okounkovBody (AdmissibleFlagValuation.ofPolynomialFlag ℚ 1),
          max ((toricProjLineBundle d).concaveTransformReal
            (AdmissibleFlagValuation.ofPolynomialFlag ℚ 1) x) 0 =
      (d : ℝ) ^ 2 / 2 := by
  let v := AdmissibleFlagValuation.ofPolynomialFlag ℚ 1
  change (Nat.factorial 2 : ℝ) * ∫ x in (toricProjLineBundle d).okounkovBody v,
      max ((toricProjLineBundle d).concaveTransformReal v x) 0 = (d : ℝ) ^ 2 / 2
  rw [okounkovBody_toricProjLineBundle d]
  have hm : MeasurableSet {x : Fin 1 → ℝ | 0 ≤ x 0 ∧ x 0 ≤ (d : ℝ)} :=
    ((isClosed_le continuous_const (continuous_apply 0)).inter
      (isClosed_le (continuous_apply 0) continuous_const)).measurableSet
  have hcongr : Set.EqOn
      (fun x : Fin 1 → ℝ ↦ max ((toricProjLineBundle d).concaveTransformReal v x) 0)
      (fun x : Fin 1 → ℝ ↦ min (MeasurableEquiv.funUnique (Fin 1) ℝ x)
        ((d : ℝ) - MeasurableEquiv.funUnique (Fin 1) ℝ x))
      {x : Fin 1 → ℝ | 0 ≤ x 0 ∧ x 0 ≤ (d : ℝ)} := fun x hx ↦ by
    dsimp only; rw [concaveTransformReal_toricProjLineBundle d hx, max_eq_left]
    · rfl
    · exact le_min hx.1 (sub_nonneg.mpr hx.2)
  have hset : {x : Fin 1 → ℝ | 0 ≤ x 0 ∧ x 0 ≤ (d : ℝ)} =
      (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Set.Icc (0 : ℝ) (d : ℝ) := by
    ext x; simp [Set.mem_Icc]
  have hpre :
      ∫ x in (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Set.Icc (0 : ℝ) (d : ℝ),
        min (MeasurableEquiv.funUnique (Fin 1) ℝ x)
          ((d : ℝ) - MeasurableEquiv.funUnique (Fin 1) ℝ x) =
      ∫ y in Set.Icc (0 : ℝ) (d : ℝ), min y ((d : ℝ) - y) :=
    (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).setIntegral_preimage_emb
      (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding
      (fun y : ℝ ↦ min y ((d : ℝ) - y)) (Set.Icc (0 : ℝ) (d : ℝ))
  rw [setIntegral_congr_fun hm hcongr, hset, hpre,
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (Nat.cast_nonneg d)]
  have hcont : Continuous (fun y : ℝ ↦ min y ((d : ℝ) - y)) :=
    continuous_id.min (continuous_const.sub continuous_id)
  have hsplit : ∫ y in (0 : ℝ)..(d : ℝ), min y ((d : ℝ) - y) =
      (∫ y in (0 : ℝ)..(d : ℝ) / 2, min y ((d : ℝ) - y)) +
        ∫ y in (d : ℝ) / 2..(d : ℝ), min y ((d : ℝ) - y) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 ((d : ℝ) / 2))
      (hcont.intervalIntegrable ((d : ℝ) / 2) (d : ℝ))).symm
  have hleft : ∫ y in (0 : ℝ)..(d : ℝ) / 2, min y ((d : ℝ) - y) = ((d : ℝ) / 2) ^ 2 / 2 := by
    have hEq : Set.EqOn (fun y : ℝ ↦ min y ((d : ℝ) - y)) (fun y : ℝ ↦ y)
        (Set.uIcc 0 ((d : ℝ) / 2)) := fun y hy ↦ by
      rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ (d : ℝ) / 2), Set.mem_Icc] at hy
      exact min_eq_left (by linarith)
    rw [intervalIntegral.integral_congr hEq, integral_id]; ring
  have hright : ∫ y in (d : ℝ) / 2..(d : ℝ), min y ((d : ℝ) - y) = (d : ℝ) ^ 2 / 8 := by
    have hEq : Set.EqOn (fun y : ℝ ↦ min y ((d : ℝ) - y)) (fun y : ℝ ↦ (d : ℝ) - y)
        (Set.uIcc ((d : ℝ) / 2) (d : ℝ)) := fun y hy ↦ by
      rw [Set.uIcc_of_le (by linarith [Nat.cast_nonneg (α := ℝ) d] : (d : ℝ) / 2 ≤ d),
        Set.mem_Icc] at hy
      exact min_eq_right (by linarith)
    rw [intervalIntegral.integral_congr hEq]
    have hderiv : ∀ y ∈ Set.uIcc ((d : ℝ) / 2) (d : ℝ),
        HasDerivAt (fun t : ℝ ↦ (d : ℝ) * t - t ^ 2 / 2) ((d : ℝ) - y) y := fun y _ ↦
      (by simpa using (hasDerivAt_id y).const_mul (d : ℝ) :
        HasDerivAt (fun t : ℝ ↦ (d : ℝ) * t) (d : ℝ) y).sub
        (by simpa using ((hasDerivAt_pow 2 y).div_const 2) :
          HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) y y)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_const.sub continuous_id).intervalIntegrable _ _)]
    ring
  rw [hsplit, hleft, hright, show (Nat.factorial 2 : ℝ) = 2 by norm_num]; ring

/-- Arakelov volume of `toricProjLineBundle d` equals `d² / 2`. -/
theorem arakelovVol_toricProjLineBundle (d : ℕ) :
    (toricProjLineBundle d).arakelovVol 1 = (d : ℝ) ^ 2 / 2 :=
  (toricProjLineBundle d).arakelovVol_eq_of_tendsto 1
    (by simpa [Nat.factorial] using tendsto_h0Hat_toricProjLineBundle_direct d)

/-- Consistency of direct box counting with the Boucksom–Chen–Yuan integral formula on
`toricProjLineBundle d`. -/
theorem arakelovVol_toricProjLineBundle_eq_integral (d : ℕ) :
    (toricProjLineBundle d).arakelovVol 1 =
      (Nat.factorial 2 : ℝ) *
        ∫ x in (toricProjLineBundle d).okounkovBody (AdmissibleFlagValuation.ofPolynomialFlag ℚ 1),
          max ((toricProjLineBundle d).concaveTransformReal
            (AdmissibleFlagValuation.ofPolynomialFlag ℚ 1) x) 0 :=
  (arakelovVol_toricProjLineBundle d).trans
    (integral_max_concaveTransformReal_toricProjLineBundle d).symm

/-- Instantiated witness for `d = 2`: `vol̂(𝒪(2)) = 2`. -/
theorem arakelovVol_toricProjLineBundle_two :
    (toricProjLineBundle 2).arakelovVol 1 = 2 := by
  rw [arakelovVol_toricProjLineBundle 2]; norm_num

end

end AlgebraicGeometry.ArithmeticOkounkovFujita
