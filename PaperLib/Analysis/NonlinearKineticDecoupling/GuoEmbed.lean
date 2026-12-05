module

public import PaperLib.Analysis.NonlinearKineticDecoupling.GuoParts
public import PaperLib.Analysis.NonlinearKineticDecoupling.GuoSpectral

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Sobolev Embeddings on $\mathbb{T}^d \times \mathbb{R}^d$

Lattice weight summability, Parseval Fourier-series Sobolev embedding on `UnitAddTorus (Fin d)`,
and the phase-space embeddings $H^{k_0}_x L^2_v \hookrightarrow L^\infty_x L^2_v$ and
$H^{k_0}_x L^2_\nu \hookrightarrow L^\infty_x L^2_\nu$ for $k_0 = d / 2 + 1$.

## Main results

- `MeasureTheory.summable_torusWeight_inv`: summability of inverse weights on $\mathbb{Z}^d$.
- `MeasureTheory.integral_phasePartialDeriv_sq_le`: $L^2$ bound for phase partial derivatives.
- `MeasureTheory.torus_pointwise_le_sobolev`: pointwise Sobolev embedding on $\mathbb{T}^d$.
- `MeasureTheory.integral_vel_sq_le_torus`: $H^{k_0}_x L^2_v \hookrightarrow L^\infty_x L^2_v$.
- `MeasureTheory.integral_nu_mul_sq_le_torus`:
  $H^{k_0}_x L^2_\nu \hookrightarrow L^\infty_x L^2_\nu$ Sobolev embedding.
-/

@[expose] public section

open Real Filter Set
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Topology

namespace MeasureTheory

/-! ### Section 1: Lattice Weight Summability and $L^2$ Sobolev Helpers -/

section LatticeWeight

/-- Torus Fourier multiplier weight $1 + \sum_{j} ((2\pi m_j)^k)^2$ on $\mathbb{Z}^d$. -/
noncomputable def torusWeight (d k : ℕ) (m : Fin d → ℤ) : ℝ :=
  1 + ∑ j : Fin d, ((2 * π * (m j : ℝ)) ^ k) ^ 2

/-- Every lattice weight is at least $1$. -/
lemma one_le_torusWeight (d k : ℕ) (m : Fin d → ℤ) : 1 ≤ torusWeight d k m := by
  unfold torusWeight
  have hsum : 0 ≤ ∑ j : Fin d, ((2 * π * (m j : ℝ)) ^ k) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

/-- Evaluating `torusWeight` at the zero frequency gives $1$ for positive derivative order. -/
@[simp]
lemma torusWeight_zero (d : ℕ) {k : ℕ} (hk : 0 < k) : torusWeight d k 0 = 1 := by
  simp [torusWeight, hk.ne']

/-- Every lattice weight is strictly positive. -/
lemma torusWeight_pos (d k : ℕ) (m : Fin d → ℤ) : 0 < torusWeight d k m :=
  zero_lt_one.trans_le (one_le_torusWeight d k m)

private lemma summable_one_div_one_add_int_rpow {p : ℝ} (hp : 1 < p) :
    Summable (fun n : ℤ ↦ (1 + |(n : ℝ)| ^ p)⁻¹) := by
  have hnat_succ : Summable (fun n : ℕ ↦ (1 + ((n + 1 : ℕ) : ℝ) ^ p)⁻¹) := by
    have hp_sum : Summable (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ p)⁻¹) :=
      (Real.summable_nat_rpow_inv.mpr hp).comp_injective Nat.succ_injective
    refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hp_sum
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ p := by positivity
    rw [inv_le_inv₀ (by linarith) hpos]
    linarith
  have hnat : Summable (fun n : ℕ ↦ (1 + (n : ℝ) ^ p)⁻¹) :=
    (summable_nat_add_iff 1).mp hnat_succ
  have hpos_int : Summable (fun n : ℕ ↦ (1 + |((n : ℤ) : ℝ)| ^ p)⁻¹) := by
    refine hnat.congr fun n ↦ ?_
    simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  have hneg_int : Summable (fun n : ℕ ↦ (1 + |((-n : ℤ) : ℝ)| ^ p)⁻¹) := by
    refine hnat.congr fun n ↦ ?_
    simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  exact summable_int_iff_summable_nat_and_neg.mpr ⟨hpos_int, hneg_int⟩

private lemma summable_prod_fin_int :
    ∀ (d : ℕ) {f : ℤ → ℝ}, (∀ n, 0 ≤ f n) → Summable f →
      Summable (fun m : Fin d → ℤ ↦ ∏ i : Fin d, f (m i))
  | 0, f, _, _ => by
      have : (fun m : Fin 0 → ℤ ↦ ∏ i : Fin 0, f (m i)) = fun _ ↦ 1 := by
        ext m; simp
      rw [this]
      exact (hasSum_fintype _).summable
  | n + 1, f, hf_nn, hf => by
      let e : (Fin (n + 1) → ℤ) ≃ ℤ × (Fin n → ℤ) :=
        { toFun := fun m ↦ (m 0, fun i ↦ m i.succ)
          invFun := fun q ↦ Fin.cons q.1 q.2
          left_inv := fun m ↦ by ext i; exact Fin.cases rfl (fun _ ↦ rfl) i
          right_inv := fun q ↦ by ext <;> rfl }
      have ih := summable_prod_fin_int n hf_nn hf
      have hprod : Summable (fun q : ℤ × (Fin n → ℤ) ↦ f q.1 * ∏ i : Fin n, f (q.2 i)) := by
        refine (summable_prod_of_nonneg fun q ↦ mul_nonneg (hf_nn q.1)
          (Finset.prod_nonneg fun _ _ ↦ hf_nn _)).2 ⟨fun x ↦ ih.mul_left (f x), ?_⟩
        simpa only [tsum_mul_left] using hf.mul_right (∑' m : Fin n → ℤ, ∏ i : Fin n, f (m i))
      refine (hprod.comp_injective e.injective).congr fun m ↦ ?_
      change f (m 0) * ∏ i : Fin n, f (m i.succ) = ∏ i : Fin (n + 1), f (m i)
      exact (Fin.prod_univ_succ fun i ↦ f (m i)).symm

private lemma torusWeight_dom_zero (d k₀ : ℕ) (p : ℝ) (hp_pos : 0 < p) (m : Fin d → ℤ)
    (hm_all : ∀ i : Fin d, m i = 0) :
    ∏ i : Fin d, (1 + |(m i : ℝ)| ^ p) ≤ (2 : ℝ) ^ d * torusWeight d k₀ m := by
  have hprod1 : (∏ i : Fin d, (1 + |(m i : ℝ)| ^ p)) = 1 :=
    Finset.prod_eq_one fun i _ ↦ by
      rw [hm_all i, Int.cast_zero, abs_zero, Real.zero_rpow hp_pos.ne', add_zero]
  have h2d : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
  have hw : (1 : ℝ) ≤ torusWeight d k₀ m := one_le_torusWeight d k₀ m
  rw [hprod1]
  simpa only [one_mul] using mul_le_mul h2d hw zero_le_one (by positivity)

private lemma torusWeight_dom_nonzero (d k₀ : ℕ) (p : ℝ) (hp_pos : 0 < p)
    (hpd : p * (d : ℝ) = ((d + 1 : ℕ) : ℝ)) (hdeg : d + 1 ≤ 2 * k₀)
    (m : Fin d → ℤ) (i₀ : Fin d) (hi₀ : ∀ i ∈ Finset.univ, |(m i : ℝ)| ≤ |(m i₀ : ℝ)|)
    (hm0 : m i₀ ≠ 0) :
    ∏ i : Fin d, (1 + |(m i : ℝ)| ^ p) ≤ (2 : ℝ) ^ d * torusWeight d k₀ m := by
  have hprod_le : ∏ i : Fin d, (1 + |(m i : ℝ)| ^ p) ≤ (1 + |(m i₀ : ℝ)| ^ p) ^ d := by
    calc ∏ i : Fin d, (1 + |(m i : ℝ)| ^ p)
        ≤ ∏ _i : Fin d, (1 + |(m i₀ : ℝ)| ^ p) :=
          Finset.prod_le_prod₀
            (fun _ _ ↦ add_nonneg zero_le_one (Real.rpow_nonneg (abs_nonneg _) _))
            fun i _ ↦ add_le_add (le_refl 1)
              (Real.rpow_le_rpow (abs_nonneg _) (hi₀ i (Finset.mem_univ i)) hp_pos.le)
      _ = (1 + |(m i₀ : ℝ)| ^ p) ^ d := by simp [Finset.prod_const]
  have hge1 : (1 : ℝ) ≤ |(m i₀ : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
  have hrpow1 : (1 : ℝ) ≤ |(m i₀ : ℝ)| ^ p := Real.one_le_rpow hge1 hp_pos.le
  have hstep1 : 1 + |(m i₀ : ℝ)| ^ p ≤ 2 * |(m i₀ : ℝ)| ^ p := by linarith
  have hpow_d : (1 + |(m i₀ : ℝ)| ^ p) ^ d ≤ (2 : ℝ) ^ d * (|(m i₀ : ℝ)| ^ p) ^ d := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (add_nonneg zero_le_one (Real.rpow_nonneg (abs_nonneg _) _)) hstep1 d
  have hpow_eq : (|(m i₀ : ℝ)| ^ p) ^ d = |(m i₀ : ℝ)| ^ (d + 1) := by
    rw [← Real.rpow_natCast (|(m i₀ : ℝ)| ^ p) d, ← Real.rpow_mul (abs_nonneg _),
      hpd, Real.rpow_natCast]
  have hpow_k : |(m i₀ : ℝ)| ^ (d + 1) ≤ |(m i₀ : ℝ)| ^ (2 * k₀) :=
    pow_le_pow_right₀ hge1 hdeg
  have hpi : (1 : ℝ) ≤ 2 * π := by linarith [Real.two_le_pi]
  have hterm : |(m i₀ : ℝ)| ^ (2 * k₀) ≤ ((2 * π * (m i₀ : ℝ)) ^ k₀) ^ 2 := by
    have h1 : |(m i₀ : ℝ)| ^ (2 * k₀) = (|(m i₀ : ℝ)| ^ k₀) ^ 2 := by
      rw [mul_comm, pow_mul]
    have h2 : |2 * π * (m i₀ : ℝ)| ^ k₀ = (2 * π) ^ k₀ * |(m i₀ : ℝ)| ^ k₀ := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * π), mul_pow]
    have h3 : (|(m i₀ : ℝ)| ^ k₀) ^ 2 ≤ ((2 * π) ^ k₀ * |(m i₀ : ℝ)| ^ k₀) ^ 2 := by
      refine pow_le_pow_left₀ (pow_nonneg (abs_nonneg _) _) ?_ 2
      exact le_mul_of_one_le_left (pow_nonneg (abs_nonneg _) _) (one_le_pow₀ hpi)
    rw [h1]
    refine h3.trans_eq ?_
    rw [← h2, ← abs_pow, sq_abs]
  have hsum_le : ((2 * π * (m i₀ : ℝ)) ^ k₀) ^ 2 ≤ torusWeight d k₀ m := by
    have hsingle : ((2 * π * (m i₀ : ℝ)) ^ k₀) ^ 2 ≤
        ∑ j : Fin d, ((2 * π * (m j : ℝ)) ^ k₀) ^ 2 :=
      Finset.single_le_sum (f := fun j : Fin d ↦ ((2 * π * (m j : ℝ)) ^ k₀) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀)
    unfold torusWeight; linarith
  calc ∏ i : Fin d, (1 + |(m i : ℝ)| ^ p)
      ≤ (1 + |(m i₀ : ℝ)| ^ p) ^ d := hprod_le
    _ ≤ (2 : ℝ) ^ d * (|(m i₀ : ℝ)| ^ p) ^ d := hpow_d
    _ = (2 : ℝ) ^ d * |(m i₀ : ℝ)| ^ (d + 1) := by rw [hpow_eq]
    _ ≤ (2 : ℝ) ^ d * torusWeight d k₀ m :=
        mul_le_mul_of_nonneg_left (hpow_k.trans (hterm.trans hsum_le)) (by positivity)

private lemma torusWeight_inv_le (d k₀ : ℕ) (hd : 0 < d) (p : ℝ)
    (hp_pos : 0 < p) (hpd : p * (d : ℝ) = ((d + 1 : ℕ) : ℝ)) (hdeg : d + 1 ≤ 2 * k₀)
    (m : Fin d → ℤ) :
    (torusWeight d k₀ m)⁻¹ ≤ (2 : ℝ) ^ d * ∏ i : Fin d, (1 + |(m i : ℝ)| ^ p)⁻¹ := by
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin d))
    (fun i ↦ |(m i : ℝ)|) hne
  have hbound_w : ∏ i : Fin d, (1 + |(m i : ℝ)| ^ p) ≤ (2 : ℝ) ^ d * torusWeight d k₀ m := by
    by_cases hm0 : m i₀ = 0
    · refine torusWeight_dom_zero d k₀ p hp_pos m fun i ↦ ?_
      have hle' := hi₀ i (Finset.mem_univ i)
      rw [hm0, Int.cast_zero, abs_zero] at hle'
      exact Int.cast_eq_zero.mp (abs_nonpos_iff.mp hle')
    · exact torusWeight_dom_nonzero d k₀ p hp_pos hpd hdeg m i₀ hi₀ hm0
  have hprod_pos : 0 < ∏ i : Fin d, (1 + |(m i : ℝ)| ^ p) :=
    Finset.prod_pos fun _ _ ↦
      add_pos_of_pos_of_nonneg zero_lt_one (Real.rpow_nonneg (abs_nonneg _) _)
  have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d := pow_pos (by norm_num) d
  have h1 : (torusWeight d k₀ m)⁻¹ ≤ (2 : ℝ) ^ d * (∏ i : Fin d, (1 + |(m i : ℝ)| ^ p))⁻¹ := by
    calc (torusWeight d k₀ m)⁻¹
        = (2 : ℝ) ^ d * ((2 : ℝ) ^ d * torusWeight d k₀ m)⁻¹ := by
            rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ h2d_pos.ne', one_mul]
      _ ≤ (2 : ℝ) ^ d * (∏ i : Fin d, (1 + |(m i : ℝ)| ^ p))⁻¹ :=
            mul_le_mul_of_nonneg_left (inv_anti₀ hprod_pos hbound_w) h2d_pos.le
  rwa [← Finset.prod_inv_distrib] at h1

private lemma summable_of_le_mul_left {β : Type*} (a : ℝ) {f g : β → ℝ}
    (hg : ∀ m, 0 ≤ g m) (hle : ∀ m, g m ≤ a * f m) (hf : Summable f) :
    Summable g :=
  Summable.of_nonneg_of_le hg hle (hf.mul_left a)

private lemma summable_torusWeight_inv_aux (d k₀ : ℕ) (hd : 0 < d) (p : ℝ)
    (hp_gt : 1 < p) (hpd : p * (d : ℝ) = ((d + 1 : ℕ) : ℝ)) (hdeg : d + 1 ≤ 2 * k₀) :
    Summable (fun m : Fin d → ℤ ↦ (torusWeight d k₀ m)⁻¹) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp_gt
  let f1 : ℤ → ℝ := fun z ↦ (1 + |(z : ℝ)| ^ p)⁻¹
  have hbase : Summable f1 := summable_one_div_one_add_int_rpow hp_gt
  have hnonneg : ∀ z : ℤ, 0 ≤ f1 z := fun z ↦
    inv_nonneg.mpr (add_nonneg zero_le_one (Real.rpow_nonneg (abs_nonneg _) _))
  let f : (Fin d → ℤ) → ℝ := fun m ↦ ∏ i : Fin d, f1 (m i)
  let g : (Fin d → ℤ) → ℝ := fun m ↦ (torusWeight d k₀ m)⁻¹
  have hprod : Summable f := summable_prod_fin_int d hnonneg hbase
  exact @summable_of_le_mul_left (Fin d → ℤ) ((2 : ℝ) ^ d) f g
    (fun m ↦ inv_nonneg.mpr (torusWeight_pos d k₀ m).le)
    (fun m ↦ torusWeight_inv_le d k₀ hd p hp_pos hpd hdeg m) hprod

/-- Inverse lattice weights `(torusWeight d (d / 2 + 1) m)⁻¹` are summable over `ℤᵈ`. -/
lemma summable_torusWeight_inv (d : ℕ) :
    Summable (fun m : Fin d → ℤ ↦ (torusWeight d (d / 2 + 1) m)⁻¹) := by
  by_cases hd0 : d = 0
  · subst hd0; exact HasSum.summable (hasSum_fintype _)
  · have hd_pos_nat : 0 < d := Nat.pos_of_ne_zero hd0
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos_nat
    have hp_gt : 1 < ((d : ℝ) + 1) / d := by rw [one_lt_div hd_pos]; linarith
    have hpd : (((d : ℝ) + 1) / d) * (d : ℝ) = ((d + 1 : ℕ) : ℝ) := by
      rw [div_mul_cancel₀ _ hd_pos.ne']; push_cast; ring
    exact summable_torusWeight_inv_aux d (d / 2 + 1) hd_pos_nat (((d : ℝ) + 1) / d)
      hp_gt hpd (by omega)

/-- Explicit Sobolev embedding constant on `UnitAddTorus (Fin d)`. -/
noncomputable def torusSobolevConst (d : ℕ) : ℝ :=
  ∑' m : Fin d → ℤ, (torusWeight d (d / 2 + 1) m)⁻¹

/-- Positivity of `torusSobolevConst d`. -/
lemma torusSobolevConst_pos (d : ℕ) : 0 < torusSobolevConst d := by
  have hsum := summable_torusWeight_inv d
  have h0 : (torusWeight d (d / 2 + 1) 0)⁻¹ ≤ torusSobolevConst d :=
    hsum.le_tsum 0 fun m _ ↦ inv_nonneg.mpr (torusWeight_pos d _ m).le
  have hval : (torusWeight d (d / 2 + 1) 0)⁻¹ = 1 := by
    simp [torusWeight]
  linarith

/-- Squared $L^2$ norm via `eLpNorm` for square-integrable functions. -/
lemma eLpNorm_two_toReal_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hm : AEStronglyMeasurable f μ) (_hsq : Integrable (fun x ↦ (f x) ^ 2) μ) :
    (eLpNorm f 2 μ).toReal ^ 2 = ∫ x, (f x) ^ 2 ∂μ := by
  have h2_ne : (2 : ℝ≥0) ≠ 0 := by norm_num
  have hlp := lpNorm_nnreal_eq_integral_norm_rpow (μ := μ) (f := f) h2_ne hm
  change lpNorm f (2 : ℝ≥0) μ = _ at hlp
  rw [← toReal_eLpNorm] at hlp
  change (eLpNorm f 2 μ).toReal = (∫ x, ‖f x‖ ^ (2 : ℝ) ∂μ) ^ ((2 : ℝ)⁻¹) at hlp
  rw [hlp]
  have hint_eq : (∫ x, ‖f x‖ ^ (2 : ℝ) ∂μ) = ∫ x, (f x) ^ 2 ∂μ :=
    integral_congr_ae (.of_forall fun x ↦ by
      dsimp only
      rw [Real.norm_eq_abs, Real.rpow_two, sq_abs])
  rw [hint_eq, ← Real.rpow_two, ← Real.rpow_mul (integral_nonneg fun _ ↦ sq_nonneg _)]
  norm_num

/-- Every partial derivative of order `≤ N` has squared $L^2$ integral bounded by
`(phaseSobolevNorm N h) ^ 2`. -/
lemma integral_phasePartialDeriv_sq_le {d N : ℕ}
    {h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : IsPhaseSmooth d N h) (hfin : phaseSobolevENorm N h < ⊤)
    {α β : Fin d → ℕ} (hdeg : ∑ i, α i + ∑ i, β i ≤ N) :
    Integrable (fun p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (phasePartialDeriv α β h p.1 p.2) ^ 2) (volume.prod volume) ∧
    (∫ p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      (phasePartialDeriv α β h p.1 p.2) ^ 2) ≤ (phaseSobolevNorm N h) ^ 2 := by
  have hmem_idx : (α, β) ∈ phaseMultiIndices d N := mem_phaseMultiIndices.mpr hdeg
  have hsm_ab : IsPhaseSmooth d 0 (phasePartialDeriv α β h) :=
    (hh.of_le (by exact_mod_cast (by omega : 0 + ∑ i, α i + ∑ i, β i ≤ N))).phasePartialDeriv_smooth
      α β
  have hae_ab : AEStronglyMeasurable (Function.uncurry (phasePartialDeriv α β h))
      (volume.prod volume) :=
    hsm_ab.continuous.aestronglyMeasurable
  have he_lt : ∀ p ∈ phaseMultiIndices d N,
      eLpNorm (Function.uncurry (phasePartialDeriv p.1 p.2 h)) 2 (volume.prod volume) < ⊤ := by
    intro p hp
    have hle : eLpNorm (Function.uncurry (phasePartialDeriv p.1 p.2 h)) 2 (volume.prod volume) ≤
        phaseSobolevENorm N h :=
      Finset.single_le_sum (f := fun q : (Fin d → ℕ) × (Fin d → ℕ) ↦
        eLpNorm (Function.uncurry (phasePartialDeriv q.1 q.2 h)) 2 (volume.prod volume))
        (fun _ _ ↦ zero_le) hp
    exact hle.trans_lt hfin
  have hmem_lp : MemLp (Function.uncurry (phasePartialDeriv α β h)) 2 (volume.prod volume) :=
    he_lt (α, β) hmem_idx
  have hsq_int : Integrable (fun p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (phasePartialDeriv α β h p.1 p.2) ^ 2) (volume.prod volume) :=
    (memLp_two_iff_integrable_sq hae_ab).mp hmem_lp
  refine ⟨hsq_int, ?_⟩
  have hsq_eq : (eLpNorm (Function.uncurry (phasePartialDeriv α β h)) 2
      (volume.prod volume)).toReal ^ 2 =
      ∫ p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        (phasePartialDeriv α β h p.1 p.2) ^ 2 ∂(volume.prod volume) :=
    eLpNorm_two_toReal_sq hae_ab hsq_int
  have hle_real : (eLpNorm (Function.uncurry (phasePartialDeriv α β h)) 2
      (volume.prod volume)).toReal ≤ phaseSobolevNorm N h := by
    rw [phaseSobolevNorm_def, phaseSobolevENorm_def,
      ENNReal.toReal_sum (fun q hq ↦ (he_lt q hq).ne)]
    exact Finset.single_le_sum (f := fun q : (Fin d → ℕ) × (Fin d → ℕ) ↦
      (eLpNorm (Function.uncurry (phasePartialDeriv q.1 q.2 h)) 2 (volume.prod volume)).toReal)
      (fun _ _ ↦ ENNReal.toReal_nonneg) hmem_idx
  rw [Measure.volume_eq_prod, ← hsq_eq]
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg hle_real 2

end LatticeWeight

/-! ### Section 2: Torus Fourier Embedding, $L^\infty_x L^2_v$, and $L^\infty_x L^2_\nu$ -/

section TorusSobolev

/-- Directional partial derivative on `UnitAddTorus (Fin d)`. -/
noncomputable def torusOnlyDeriv {d : ℕ} (j : Fin d)
    (φ : UnitAddTorus (Fin d) → ℝ) (x : UnitAddTorus (Fin d)) : ℝ :=
  deriv (fun s : ℝ ↦ φ (x + toUnitAddTorus (s • EuclideanSpace.single j 1))) 0

/-- Iterated `torusOnlyDeriv` on `x ↦ h x v` agrees with iterated `torusDeriv`. -/
lemma iterate_torusOnlyDeriv_eq {d : ℕ} (j : Fin d) (k : ℕ)
    (h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    (torusOnlyDeriv j)^[k] (fun y ↦ h y v) x = (torusDeriv j)^[k] h x v := by
  induction k generalizing h with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact ih (torusDeriv j h)

private lemma tsum_cauchy_schwarz {ι : Type*} {f g : ι → ℝ}
    (hf : Summable (fun i ↦ (f i) ^ 2)) (hg : Summable (fun i ↦ (g i) ^ 2)) :
    Summable (fun i ↦ |f i * g i|) ∧
      (∑' i, f i * g i) ^ 2 ≤ (∑' i, (f i) ^ 2) * (∑' i, (g i) ^ 2) := by
  have hprod_sum : Summable (fun i ↦ |f i * g i|) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun i ↦ ?_)
      ((hf.add hg).mul_left (1 / 2 : ℝ))
    rw [abs_mul]
    nlinarith [sq_nonneg (|f i| - |g i|), sq_abs (f i), sq_abs (g i)]
  have hfg : Summable (fun i ↦ f i * g i) := hprod_sum.of_abs
  refine ⟨hprod_sum, ?_⟩
  have hsum_bound : ∀ s : Finset ι,
      (∑ i ∈ s, f i * g i) ^ 2 ≤ (∑' i, (f i) ^ 2) * (∑' i, (g i) ^ 2) := fun s ↦ by
    have hfin := Finset.sum_mul_sq_le_sq_mul_sq s f g
    have hf_le : ∑ i ∈ s, (f i) ^ 2 ≤ ∑' i, (f i) ^ 2 :=
      hf.sum_le_tsum s (fun _ _ ↦ sq_nonneg _)
    have hg_le : ∑ i ∈ s, (g i) ^ 2 ≤ ∑' i, (g i) ^ 2 :=
      hg.sum_le_tsum s (fun _ _ ↦ sq_nonneg _)
    exact hfin.trans (mul_le_mul hf_le hg_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (tsum_nonneg fun _ ↦ sq_nonneg _))
  have hlim : Tendsto (fun s : Finset ι ↦ (∑ i ∈ s, f i * g i) ^ 2) atTop
      (𝓝 ((∑' i, f i * g i) ^ 2)) :=
    (continuous_pow 2).continuousAt.tendsto.comp hfg.hasSum
  exact le_of_tendsto hlim (.of_forall hsum_bound)

private lemma mFourier_toUnitAddTorus_single {d : ℕ} (m : Fin d → ℤ) (j : Fin d) (s : ℝ) :
    UnitAddTorus.mFourier m (toUnitAddTorus (s • EuclideanSpace.single j 1)) =
      fourier (m j) (s : UnitAddCircle) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk]
  have hprod := Finset.prod_mul_prod_compl ({j} : Finset (Fin d))
    (fun i ↦ fourier (m i) ((toUnitAddTorus (s • EuclideanSpace.single j 1)) i))
  rw [Finset.prod_singleton] at hprod
  have hcompl : ∏ i ∈ ({j} : Finset (Fin d))ᶜ,
      fourier (m i) ((toUnitAddTorus (s • EuclideanSpace.single j 1)) i) = 1 := by
    refine Finset.prod_eq_one fun i hi ↦ ?_
    have hne : i ≠ j := by simpa using hi
    have h0 : (toUnitAddTorus (s • EuclideanSpace.single j 1)) i = (0 : UnitAddCircle) := by
      rw [toUnitAddTorus_apply]
      simp [hne]
    rw [h0, fourier_eval_zero]
  rw [← hprod, hcompl, mul_one]
  have hj : (toUnitAddTorus (s • EuclideanSpace.single j 1)) j = (s : UnitAddCircle) := by
    rw [toUnitAddTorus_apply]
    simp
  rw [hj]

private lemma mFourier_add_eq_embed {d : ℕ} (m : Fin d → ℤ) (x y : UnitAddTorus (Fin d)) :
    UnitAddTorus.mFourier m (x + y) = UnitAddTorus.mFourier m x * UnitAddTorus.mFourier m y := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.add_apply, _root_.fourier_apply,
    zsmul_add, AddCircle.toCircle_add, Circle.coe_mul, Finset.prod_mul_distrib]

private lemma mFourier_neg_apply_embed {d : ℕ} (m : Fin d → ℤ) (x : UnitAddTorus (Fin d)) :
    UnitAddTorus.mFourier (-m) x = starRingEnd ℂ (UnitAddTorus.mFourier m x) :=
  UnitAddTorus.mFourier_neg

private lemma isPhaseSmooth_torusOnly {d k : ℕ} {φ : UnitAddTorus (Fin d) → ℝ}
    (hφ : ∀ x₀, ContDiff ℝ k (fun u : EuclideanSpace ℝ (Fin d) ↦ φ (x₀ + toUnitAddTorus u))) :
    IsPhaseSmooth d k (fun x _ ↦ φ x) := fun x₀ ↦
  (hφ x₀).comp contDiff_fst

private lemma torusDeriv_torusOnly {d : ℕ} (j : Fin d) (φ : UnitAddTorus (Fin d) → ℝ) :
    torusDeriv j (fun x (_ : EuclideanSpace ℝ (Fin d)) ↦ φ x) =
      fun x _ ↦ torusOnlyDeriv j φ x := rfl

private lemma mFourierCoeff_torusOnlyDeriv {d : ℕ} {φ : UnitAddTorus (Fin d) → ℝ}
    (hφ : ∀ x₀, ContDiff ℝ 1 (fun u : EuclideanSpace ℝ (Fin d) ↦ φ (x₀ + toUnitAddTorus u)))
    (j : Fin d) (m : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (fun x ↦ (torusOnlyDeriv j φ x : ℂ)) m =
      (2 * π * Complex.I * (m j : ℂ)) * UnitAddTorus.mFourierCoeff (fun x ↦ (φ x : ℂ)) m := by
  let h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ := fun x _ ↦ φ x
  have hh : IsPhaseSmooth d 1 h := isPhaseSmooth_torusOnly hφ
  have hφ_cont : Continuous φ :=
    hh.continuous.comp
      (continuous_id.prodMk (continuous_const (y := (0 : EuclideanSpace ℝ (Fin d)))))
  have hφ'_cont : Continuous (torusOnlyDeriv j φ) :=
    (hh.torusDeriv_smooth j).continuous.comp
      (continuous_id.prodMk (continuous_const (y := (0 : EuclideanSpace ℝ (Fin d)))))
  let F : ℝ → UnitAddTorus (Fin d) → ℂ := fun s x ↦
    UnitAddTorus.mFourier (-m) x * (φ (x + toUnitAddTorus (s • EuclideanSpace.single j 1)) : ℂ)
  let F' : ℝ → UnitAddTorus (Fin d) → ℂ := fun s x ↦
    UnitAddTorus.mFourier (-m) x *
      (torusOnlyDeriv j φ (x + toUnitAddTorus (s • EuclideanSpace.single j 1)) : ℂ)
  have hK_comp : IsCompact (Metric.closedBall (0 : ℝ) 1 ×ˢ
      (Set.univ : Set (UnitAddTorus (Fin d)))) :=
    (isCompact_closedBall 0 1).prod isCompact_univ
  have hF'_cont : Continuous (fun q : ℝ × UnitAddTorus (Fin d) ↦ F' q.1 q.2) := by
    have h1 : Continuous (fun q : ℝ × UnitAddTorus (Fin d) ↦ UnitAddTorus.mFourier (-m) q.2) :=
      (UnitAddTorus.mFourier (-m)).continuous.comp continuous_snd
    have h2 : Continuous (fun q : ℝ × UnitAddTorus (Fin d) ↦
        (torusOnlyDeriv j φ (q.2 + toUnitAddTorus (q.1 • EuclideanSpace.single j 1)) : ℂ)) :=
      Complex.continuous_ofReal.comp (hφ'_cont.comp (continuous_snd.add
        (continuous_toUnitAddTorus.comp (continuous_fst.smul continuous_const))))
    exact h1.mul h2
  obtain ⟨C, hC⟩ := hK_comp.exists_bound_of_continuousOn hF'_cont.continuousOn
  have hF_meas : ∀ᶠ s in 𝓝 (0 : ℝ), AEStronglyMeasurable (F s) volume :=
    .of_forall fun s ↦ by
      have hc : Continuous (F s) := ((UnitAddTorus.mFourier (-m)).continuous).mul
        (Complex.continuous_ofReal.comp (hφ_cont.comp (continuous_id.add continuous_const)))
      exact hc.aestronglyMeasurable
  have hF_int : Integrable (F 0) volume := by
    have hc : Continuous (F 0) := ((UnitAddTorus.mFourier (-m)).continuous).mul
      (Complex.continuous_ofReal.comp (hφ_cont.comp (continuous_id.add continuous_const)))
    exact hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hF'_meas : AEStronglyMeasurable (F' 0) volume :=
    (hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hbound : ∀ᵐ x ∂volume, ∀ s ∈ Metric.closedBall (0 : ℝ) 1, ‖F' s x‖ ≤ C :=
    .of_forall fun x s hs ↦ hC (s, x) ⟨hs, Set.mem_univ x⟩
  have hdiff : ∀ᵐ x ∂volume, ∀ s ∈ Metric.closedBall (0 : ℝ) 1,
      HasDerivAt (F · x) (F' s x) s := .of_forall fun x s _ ↦ by
    have hd_real : HasDerivAt
        (fun r : ℝ ↦ φ (x + toUnitAddTorus (r • EuclideanSpace.single j 1)))
        (torusOnlyDeriv j φ (x + toUnitAddTorus (s • EuclideanSpace.single j 1))) s :=
      hh.hasDerivAt_torus j x 0 s
    exact (hd_real.ofReal_comp).const_mul (UnitAddTorus.mFourier (-m) x)
  have hderiv_lhs := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.closedBall_mem_nhds 0 one_pos) hF_meas hF_int hF'_meas hbound
    (integrable_const C) hdiff).2
  have hshift_int : ∀ s : ℝ, (∫ x : UnitAddTorus (Fin d), F s x) =
      fourier (m j) (s : UnitAddCircle) * UnitAddTorus.mFourierCoeff (fun x ↦ (φ x : ℂ)) m := by
    intro s
    let y₀ : UnitAddTorus (Fin d) := toUnitAddTorus (s • EuclideanSpace.single j 1)
    have htrans := integral_add_right_eq_self (μ := (volume : Measure (UnitAddTorus (Fin d))))
      (fun y : UnitAddTorus (Fin d) ↦ UnitAddTorus.mFourier (-m) (y - y₀) * (φ y : ℂ)) y₀
    have heq_f : (fun x : UnitAddTorus (Fin d) ↦ F s x) =
        fun x ↦ UnitAddTorus.mFourier (-m) ((x + y₀) - y₀) * (φ (x + y₀) : ℂ) := by
      ext x; simp [F, y₀, add_sub_cancel_right]
    rw [heq_f, htrans]
    have hfac : ∀ y : UnitAddTorus (Fin d), UnitAddTorus.mFourier (-m) (y - y₀) * (φ y : ℂ) =
        fourier (m j) (s : UnitAddCircle) • (UnitAddTorus.mFourier (-m) y * (φ y : ℂ)) := by
      intro y
      rw [sub_eq_add_neg, mFourier_add_eq_embed, ← toUnitAddTorus_neg, ← neg_smul,
        mFourier_toUnitAddTorus_single, Pi.neg_apply, fourier_coe_apply, fourier_coe_apply,
        Int.cast_neg, Complex.ofReal_neg, smul_eq_mul]
      have hexp : Complex.exp (2 * ↑π * Complex.I * -↑(m j) * -↑s / ↑(1 : ℝ)) =
          Complex.exp (2 * ↑π * Complex.I * ↑(m j) * ↑s / ↑(1 : ℝ)) := by ring_nf
      rw [hexp]; ring
    simp_rw [hfac, integral_smul, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
      smul_eq_mul]
  have hderiv_rhs : HasDerivAt
      (fun s : ℝ ↦ fourier (m j) (s : UnitAddCircle) *
        UnitAddTorus.mFourierCoeff (fun x ↦ (φ x : ℂ)) m)
      ((2 * π * Complex.I * (m j : ℂ)) *
        UnitAddTorus.mFourierCoeff (fun x ↦ (φ x : ℂ)) m) 0 := by
    have hf := hasDerivAt_fourier (1 : ℝ) (m j) 0
    have hsim : (2 * ↑π * Complex.I * ↑(m j) / ((1 : ℝ) : ℂ) *
        fourier (m j) ((0 : ℝ) : AddCircle (1 : ℝ))) = 2 * ↑π * Complex.I * ↑(m j) := by
      rw [AddCircle.coe_zero, fourier_eval_zero, mul_one, Complex.ofReal_one, div_one]
    rw [hsim] at hf
    exact hf.mul_const _
  have heq_fun : (fun s : ℝ ↦ ∫ x : UnitAddTorus (Fin d), F s x) =
      fun s : ℝ ↦ fourier (m j) (s : UnitAddCircle) *
        UnitAddTorus.mFourierCoeff (fun x ↦ (φ x : ℂ)) m := funext hshift_int
  rw [heq_fun] at hderiv_lhs
  have huniq := hderiv_lhs.unique hderiv_rhs
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  simpa [F', smul_eq_mul] using huniq

private lemma mFourierCoeff_iterate_torusOnlyDeriv {d : ℕ} (k : ℕ)
    {φ : UnitAddTorus (Fin d) → ℝ}
    (hφ : ∀ x₀, ContDiff ℝ k (fun u : EuclideanSpace ℝ (Fin d) ↦ φ (x₀ + toUnitAddTorus u)))
    (j : Fin d) (m : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (fun x ↦ ((torusOnlyDeriv j)^[k] φ x : ℂ)) m =
      (2 * π * Complex.I * (m j : ℂ)) ^ k *
        UnitAddTorus.mFourierCoeff (fun x ↦ (φ x : ℂ)) m := by
  induction k generalizing φ with
  | zero => simp
  | succ k ih =>
    have hsm : IsPhaseSmooth d (k + 1 : ℕ) (fun x (_ : EuclideanSpace ℝ (Fin d)) ↦ φ x) :=
      isPhaseSmooth_torusOnly hφ
    have hφ1 : ∀ x₀, ContDiff ℝ 1 (fun u : EuclideanSpace ℝ (Fin d) ↦ φ (x₀ + toUnitAddTorus u)) :=
      fun x₀ ↦ (hφ x₀).of_le (by exact_mod_cast Nat.le_add_left 1 k)
    have hφ'_cd : ∀ x₀, ContDiff ℝ k (fun u : EuclideanSpace ℝ (Fin d) ↦
        torusOnlyDeriv j φ (x₀ + toUnitAddTorus u)) := fun x₀ ↦ by
      have ht := ((hsm.torusDeriv_smooth j) x₀).comp
        (contDiff_id.prodMk (contDiff_const (c := (0 : EuclideanSpace ℝ (Fin d)))))
      exact ht
    rw [Function.iterate_succ_apply, ih hφ'_cd, mFourierCoeff_torusOnlyDeriv hφ1 j m, pow_succ']
    ring

private lemma iterate_torusDeriv_smooth {d : ℕ} (j : Fin d) :
    ∀ (m n : ℕ) {h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
      IsPhaseSmooth d (m + n : ℕ) h → IsPhaseSmooth d m ((torusDeriv j)^[n] h)
  | _, 0, _, hh => by simpa using hh
  | m, n + 1, h, hh => by
    rw [Function.iterate_succ_apply]
    have h1 : IsPhaseSmooth d ((m + n : ℕ) + 1 : ℕ) h := by
      simpa [Nat.add_assoc] using hh
    exact iterate_torusDeriv_smooth j m n (h1.torusDeriv_smooth j)

private lemma ae_volume_of_ae_pi_haar {α : Type*} {d : ℕ} {f g : UnitAddTorus (Fin d) → α}
    (h : f =ᵐ[Measure.pi fun _ ↦ AddCircle.haarAddCircle] g) :
    f =ᵐ[volume] g := by
  rwa [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]

/-- Pointwise torus Sobolev embedding: for $k_0 = d / 2 + 1$, every smooth function on
$\mathbb{T}^d$ satisfies
$(\varphi(x))^2 \le C_d (\int \varphi^2 + \sum_j \int (\partial_{x_j}^{k_0} \varphi)^2)$. -/
theorem torus_pointwise_le_sobolev {d : ℕ} (φ : UnitAddTorus (Fin d) → ℝ)
    (hφ : ∀ x₀, ContDiff ℝ (d / 2 + 1 : ℕ)
      (fun u : EuclideanSpace ℝ (Fin d) ↦ φ (x₀ + toUnitAddTorus u)))
    (x : UnitAddTorus (Fin d)) :
    (φ x) ^ 2 ≤ torusSobolevConst d *
      ((∫ y : UnitAddTorus (Fin d), (φ y) ^ 2) +
        ∑ j : Fin d, ∫ y : UnitAddTorus (Fin d), ((torusOnlyDeriv j)^[d / 2 + 1] φ y) ^ 2) := by
  have hsm : IsPhaseSmooth d (d / 2 + 1 : ℕ) (fun y (_ : EuclideanSpace ℝ (Fin d)) ↦ φ y) :=
    isPhaseSmooth_torusOnly hφ
  have hφ_cont : Continuous φ :=
    hsm.continuous.comp
      (continuous_id.prodMk (continuous_const (y := (0 : EuclideanSpace ℝ (Fin d)))))
  let φC : C(UnitAddTorus (Fin d), ℂ) :=
    ⟨fun y ↦ (φ y : ℂ), Complex.continuous_ofReal.comp hφ_cont⟩
  let μH : Measure (UnitAddTorus (Fin d)) := Measure.pi fun _ ↦ AddCircle.haarAddCircle
  let φL2 : Lp ℂ 2 μH := φC.toLp 2 μH ℂ
  have hparseval_0 : HasSum (fun m : Fin d → ℤ ↦ ‖UnitAddTorus.mFourierCoeff φC m‖ ^ 2)
      (∫ y : UnitAddTorus (Fin d), (φ y) ^ 2) := by
    have hp := UnitAddTorus.hasSum_sq_mFourierCoeff φL2
    have hcoeff : (fun m : Fin d → ℤ ↦ ‖UnitAddTorus.mFourierCoeff (⇑φL2) m‖ ^ 2) =
        fun m ↦ ‖UnitAddTorus.mFourierCoeff φC m‖ ^ 2 := by
      ext m
      have hc : UnitAddTorus.mFourierCoeff (⇑φL2) m = UnitAddTorus.mFourierCoeff φC m := by
        simp only [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, smul_eq_mul]
        refine integral_congr_ae ?_
        have hae : (⇑φL2 : UnitAddTorus (Fin d) → ℂ) =ᵐ[volume] φC :=
          ae_volume_of_ae_pi_haar (φC.coeFn_toLp μH)
        filter_upwards [hae] with y hy
        rw [hy]
      rw [hc]
    have hint_eq : (∫ y : UnitAddTorus (Fin d), ‖φL2 y‖ ^ 2 ∂μH) =
        ∫ y : UnitAddTorus (Fin d), (φ y) ^ 2 := by
      have h1 : (∫ y : UnitAddTorus (Fin d), ‖φL2 y‖ ^ 2 ∂μH) =
          ∫ y : UnitAddTorus (Fin d), (φ y) ^ 2 ∂μH := by
        refine integral_congr_ae ?_
        have hae : (⇑φL2 : UnitAddTorus (Fin d) → ℂ) =ᵐ[μH] φC := φC.coeFn_toLp μH
        filter_upwards [hae] with y hy
        rw [hy]
        change ‖(φ y : ℂ)‖ ^ 2 = (φ y) ^ 2
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rw [h1]
      dsimp only [μH]
      rw [← TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
    rw [hcoeff] at hp
    exact hint_eq ▸ hp
  have hparseval_j : ∀ j : Fin d,
      HasSum (fun m : Fin d → ℤ ↦
          ((2 * π * (m j : ℝ)) ^ (d / 2 + 1)) ^ 2 * ‖UnitAddTorus.mFourierCoeff φC m‖ ^ 2)
        (∫ y : UnitAddTorus (Fin d), ((torusOnlyDeriv j)^[d / 2 + 1] φ y) ^ 2) := fun j ↦ by
    have hj_sm : IsPhaseSmooth d 0
        (fun y (_ : EuclideanSpace ℝ (Fin d)) ↦ (torusOnlyDeriv j)^[d / 2 + 1] φ y) := by
      have hit := iterate_torusDeriv_smooth j 0 (d / 2 + 1)
        (by simpa only [zero_add] using hsm)
      have heq : (fun y (_ : EuclideanSpace ℝ (Fin d)) ↦ (torusOnlyDeriv j)^[d / 2 + 1] φ y) =
          (torusDeriv j)^[d / 2 + 1] (fun y (_ : EuclideanSpace ℝ (Fin d)) ↦ φ y) := by
        ext y v; exact iterate_torusOnlyDeriv_eq j (d / 2 + 1) (fun y _ ↦ φ y) y v
      rw [heq]; exact hit
    have hj_cont : Continuous ((torusOnlyDeriv j)^[d / 2 + 1] φ) :=
      hj_sm.continuous.comp
        (continuous_id.prodMk (continuous_const (y := (0 : EuclideanSpace ℝ (Fin d)))))
    let ψC : C(UnitAddTorus (Fin d), ℂ) :=
      ⟨fun y ↦ ((torusOnlyDeriv j)^[d / 2 + 1] φ y : ℂ), Complex.continuous_ofReal.comp hj_cont⟩
    let ψL2 : Lp ℂ 2 μH := ψC.toLp 2 μH ℂ
    have hp := UnitAddTorus.hasSum_sq_mFourierCoeff ψL2
    have hcoeff : (fun m : Fin d → ℤ ↦ ‖UnitAddTorus.mFourierCoeff (⇑ψL2) m‖ ^ 2) =
        fun m ↦ ((2 * π * (m j : ℝ)) ^ (d / 2 + 1)) ^ 2 *
          ‖UnitAddTorus.mFourierCoeff φC m‖ ^ 2 := by
      ext m
      have hc : UnitAddTorus.mFourierCoeff (⇑ψL2) m = UnitAddTorus.mFourierCoeff ψC m := by
        simp only [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, smul_eq_mul]
        refine integral_congr_ae ?_
        have hae : (⇑ψL2 : UnitAddTorus (Fin d) → ℂ) =ᵐ[volume] ψC :=
          ae_volume_of_ae_pi_haar (ψC.coeFn_toLp μH)
        filter_upwards [hae] with y hy
        rw [hy]
      rw [hc]
      change ‖UnitAddTorus.mFourierCoeff
        (fun x ↦ ((torusOnlyDeriv j)^[d / 2 + 1] φ x : ℂ)) m‖ ^ 2 = _
      rw [mFourierCoeff_iterate_torusOnlyDeriv (d / 2 + 1) hφ j m, norm_mul, mul_pow, norm_pow,
        norm_mul, norm_mul, norm_mul]
      have hnorm_c : ‖(2 : ℂ)‖ * ‖(π : ℂ)‖ * ‖Complex.I‖ * ‖((m j : ℤ) : ℂ)‖ =
          |2 * π * (m j : ℝ)| := by
        rw [Complex.norm_I, mul_one, Complex.norm_ofNat,
          Complex.norm_real, Complex.norm_intCast, Real.norm_eq_abs,
          abs_of_nonneg Real.pi_pos.le, abs_mul,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * π)]
      rw [hnorm_c, ← abs_pow, sq_abs]
      rfl
    have hint_eq : (∫ y : UnitAddTorus (Fin d), ‖ψL2 y‖ ^ 2 ∂μH) =
        ∫ y : UnitAddTorus (Fin d), ((torusOnlyDeriv j)^[d / 2 + 1] φ y) ^ 2 := by
      have h1 : (∫ y : UnitAddTorus (Fin d), ‖ψL2 y‖ ^ 2 ∂μH) =
          ∫ y : UnitAddTorus (Fin d), ((torusOnlyDeriv j)^[d / 2 + 1] φ y) ^ 2 ∂μH := by
        refine integral_congr_ae ?_
        have hae : (⇑ψL2 : UnitAddTorus (Fin d) → ℂ) =ᵐ[μH] ψC := ψC.coeFn_toLp μH
        filter_upwards [hae] with y hy
        rw [hy]
        change ‖((torusOnlyDeriv j)^[d / 2 + 1] φ y : ℂ)‖ ^ 2 =
          ((torusOnlyDeriv j)^[d / 2 + 1] φ y) ^ 2
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rw [h1]
      dsimp only [μH]
      rw [← TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
    rw [hcoeff] at hp
    exact hint_eq ▸ hp
  have hsum_all : HasSum (fun m : Fin d → ℤ ↦
        torusWeight d (d / 2 + 1) m * ‖UnitAddTorus.mFourierCoeff φC m‖ ^ 2)
      ((∫ y : UnitAddTorus (Fin d), (φ y) ^ 2) +
        ∑ j : Fin d, ∫ y : UnitAddTorus (Fin d), ((torusOnlyDeriv j)^[d / 2 + 1] φ y) ^ 2) := by
    have hsj : HasSum (fun m : Fin d → ℤ ↦
          ∑ j : Fin d, ((2 * π * (m j : ℝ)) ^ (d / 2 + 1)) ^ 2 *
            ‖UnitAddTorus.mFourierCoeff φC m‖ ^ 2)
        (∑ j : Fin d, ∫ y : UnitAddTorus (Fin d), ((torusOnlyDeriv j)^[d / 2 + 1] φ y) ^ 2) :=
      hasSum_sum fun j _ ↦ hparseval_j j
    have hadd := hparseval_0.add hsj
    refine hadd.congr_fun fun m ↦ ?_
    unfold torusWeight
    rw [add_mul, one_mul, Finset.sum_mul]
  let u : (Fin d → ℤ) → ℝ := fun m ↦ (torusWeight d (d / 2 + 1) m)⁻¹ ^ (1 / 2 : ℝ)
  let v : (Fin d → ℤ) → ℝ := fun m ↦
    (torusWeight d (d / 2 + 1) m) ^ (1 / 2 : ℝ) * ‖UnitAddTorus.mFourierCoeff φC m‖
  have hu_sq : Summable (fun m ↦ (u m) ^ 2) := by
    refine (summable_torusWeight_inv d).congr fun m ↦ ?_
    dsimp only [u]
    rw [← Real.rpow_two, ← Real.rpow_mul (inv_nonneg.mpr (torusWeight_pos d (d / 2 + 1) m).le)]
    norm_num
  have hv_sq : Summable (fun m ↦ (v m) ^ 2) := by
    refine hsum_all.summable.congr fun m ↦ ?_
    dsimp only [v]
    rw [mul_pow, ← Real.rpow_two (torusWeight d (d / 2 + 1) m ^ (1 / 2 : ℝ)),
      ← Real.rpow_mul (torusWeight_pos d (d / 2 + 1) m).le]
    norm_num
  obtain ⟨hcs_abs, hcs_le⟩ := tsum_cauchy_schwarz hu_sq hv_sq
  have huv_eq : ∀ m, u m * v m = ‖UnitAddTorus.mFourierCoeff φC m‖ := fun m ↦ by
    dsimp only [u, v]
    have hpos := torusWeight_pos d (d / 2 + 1) m
    rw [← mul_assoc, ← Real.mul_rpow (inv_nonneg.mpr hpos.le) hpos.le,
      inv_mul_cancel₀ hpos.ne', Real.one_rpow, one_mul]
  have hnorm_sum : Summable (fun m ↦ ‖UnitAddTorus.mFourierCoeff φC m‖) := by
    refine hcs_abs.congr fun m ↦ ?_
    rw [huv_eq, abs_of_nonneg (norm_nonneg _)]
  have hcoeff_sum : Summable (UnitAddTorus.mFourierCoeff φC) :=
    hnorm_sum.of_norm
  have hfourier := UnitAddTorus.hasSum_mFourier_series_apply_of_summable hcoeff_sum x
  have hnorm_le : |φ x| ≤ ∑' m : Fin d → ℤ, ‖UnitAddTorus.mFourierCoeff φC m‖ := by
    have heq_abs : |φ x| = ‖φC x‖ := by
      change |φ x| = ‖(φ x : ℂ)‖
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [heq_abs, ← hfourier.tsum_eq]
    have hnorm_term : (fun m ↦ ‖UnitAddTorus.mFourierCoeff φC m • UnitAddTorus.mFourier m x‖) =
        fun m ↦ ‖UnitAddTorus.mFourierCoeff φC m‖ := by
      ext m
      rw [norm_smul]
      have h1 : ‖UnitAddTorus.mFourier m x‖ = 1 := by
        simp [UnitAddTorus.mFourier, Circle.norm_coe]
      rw [h1, mul_one]
    calc ‖∑' m, UnitAddTorus.mFourierCoeff φC m • UnitAddTorus.mFourier m x‖
        ≤ ∑' m, ‖UnitAddTorus.mFourierCoeff φC m • UnitAddTorus.mFourier m x‖ :=
          norm_tsum_le_tsum_norm (by rw [hnorm_term]; exact hnorm_sum)
      _ = ∑' m, ‖UnitAddTorus.mFourierCoeff φC m‖ := by rw [hnorm_term]
  have hu_tsum : (∑' m, (u m) ^ 2) = torusSobolevConst d := by
    unfold torusSobolevConst
    refine tsum_congr fun m ↦ ?_
    dsimp only [u]
    rw [← Real.rpow_two, ← Real.rpow_mul (inv_nonneg.mpr (torusWeight_pos d (d / 2 + 1) m).le)]
    norm_num
  have hv_tsum : (∑' m, (v m) ^ 2) =
      (∫ y : UnitAddTorus (Fin d), (φ y) ^ 2) +
        ∑ j : Fin d, ∫ y : UnitAddTorus (Fin d), ((torusOnlyDeriv j)^[d / 2 + 1] φ y) ^ 2 := by
    rw [← hsum_all.tsum_eq]
    refine tsum_congr fun m ↦ ?_
    dsimp only [v]
    rw [mul_pow, ← Real.rpow_two (torusWeight d (d / 2 + 1) m ^ (1 / 2 : ℝ)),
      ← Real.rpow_mul (torusWeight_pos d (d / 2 + 1) m).le]
    norm_num
  calc (φ x) ^ 2 = |φ x| ^ 2 := (sq_abs _).symm
    _ ≤ (∑' m, ‖UnitAddTorus.mFourierCoeff φC m‖) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hnorm_le 2
    _ = (∑' m, u m * v m) ^ 2 := by simp_rw [huv_eq]
    _ ≤ (∑' m, (u m) ^ 2) * (∑' m, (v m) ^ 2) := hcs_le
    _ = torusSobolevConst d *
        ((∫ y : UnitAddTorus (Fin d), (φ y) ^ 2) +
          ∑ j : Fin d, ∫ y : UnitAddTorus (Fin d), ((torusOnlyDeriv j)^[d / 2 + 1] φ y) ^ 2) := by
        rw [hu_tsum, hv_tsum]

/-- Pointwise bound `(h x v)^2 ≤ torusSobolevConst d * ...` at fixed velocity `v`. -/
lemma sq_apply_le_torus_integral {d : ℕ}
    {h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : IsPhaseSmooth d (d / 2 + 1 : ℕ) h)
    (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    (h x v) ^ 2 ≤ torusSobolevConst d *
      ((∫ y : UnitAddTorus (Fin d), (h y v) ^ 2) +
        ∑ j : Fin d, ∫ y : UnitAddTorus (Fin d), ((torusDeriv j)^[d / 2 + 1] h y v) ^ 2) := by
  have hφ : ∀ x₀, ContDiff ℝ (d / 2 + 1 : ℕ)
      (fun u : EuclideanSpace ℝ (Fin d) ↦ h (x₀ + toUnitAddTorus u) v) := fun x₀ ↦
    (hh x₀).comp (contDiff_id.prodMk (contDiff_const (c := v)))
  have hres := torus_pointwise_le_sobolev (fun y ↦ h y v) hφ x
  simpa only [iterate_torusOnlyDeriv_eq] using hres

private lemma integrable_finset_sum_torus {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a ↦ ∑ i ∈ s, f i a) μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have ha_int := hf a (Finset.mem_insert_self a s)
    have hs_int := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [heq]
    exact ha_int.add hs_int

private lemma integral_finset_sum_torus {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ a, ∑ i ∈ s, f i a ∂μ) = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have ha_int := hf a (Finset.mem_insert_self a s)
    have hs_int : ∀ i ∈ s, Integrable (f i) μ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum_int := integrable_finset_sum_torus s hs_int
    simp_rw [Finset.sum_insert ha]
    rw [integral_add ha_int hsum_int, ih hs_int]

/-- $L^\infty_x L^2_v$ Sobolev embedding: for any $x \in \mathbb{T}^d$,
$\int_{\mathbb{R}^d} h(x, v)^2\, dv \le C_d (\|h\|_{L^2}^2 +
\sum_j \|\partial_{x_j}^{k_0} h\|_{L^2}^2)$. -/
theorem integral_vel_sq_le_torus {d : ℕ}
    {h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : IsPhaseSmooth d (d / 2 + 1 : ℕ) h)
    (hint0 : Integrable (fun p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (h p.1 p.2) ^ 2) (volume.prod volume))
    (hintj : ∀ j : Fin d, Integrable (fun p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ((torusDeriv j)^[d / 2 + 1] h p.1 p.2) ^ 2) (volume.prod volume))
    (x : UnitAddTorus (Fin d)) :
    Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦ (h x v) ^ 2) volume ∧
    (∫ v : EuclideanSpace ℝ (Fin d), (h x v) ^ 2) ≤ torusSobolevConst d *
      ((∫ p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d), (h p.1 p.2) ^ 2) +
        ∑ j : Fin d, ∫ p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          ((torusDeriv j)^[d / 2 + 1] h p.1 p.2) ^ 2) := by
  let G : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦
    torusSobolevConst d * ((∫ y : UnitAddTorus (Fin d), (h y v) ^ 2) +
      ∑ j : Fin d, ∫ y : UnitAddTorus (Fin d), ((torusDeriv j)^[d / 2 + 1] h y v) ^ 2)
  have hI0 : Integrable (fun v ↦ ∫ y : UnitAddTorus (Fin d), (h y v) ^ 2) volume :=
    hint0.integral_prod_right
  have hIj : ∀ j : Fin d, Integrable
      (fun v ↦ ∫ y : UnitAddTorus (Fin d), ((torusDeriv j)^[d / 2 + 1] h y v) ^ 2) volume :=
    fun j ↦ (hintj j).integral_prod_right
  have hG_int : Integrable G volume :=
    (hI0.add (integrable_finset_sum_torus Finset.univ fun j _ ↦ hIj j)).const_mul
      (torusSobolevConst d)
  have hx_cont : Continuous (fun v : EuclideanSpace ℝ (Fin d) ↦ (h x v) ^ 2) :=
    (hh.continuous.comp (continuous_const.prodMk continuous_id)).pow 2
  have hx_int : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦ (h x v) ^ 2) volume := by
    refine hG_int.mono' hx_cont.aestronglyMeasurable (.of_forall fun v ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact sq_apply_le_torus_integral hh x v
  refine ⟨hx_int, ?_⟩
  have hmono : (∫ v, (h x v) ^ 2) ≤ ∫ v, G v :=
    integral_mono hx_int hG_int (fun v ↦ sq_apply_le_torus_integral hh x v)
  have hG_eq : (∫ v, G v) = torusSobolevConst d *
      ((∫ p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d), (h p.1 p.2) ^ 2) +
        ∑ j : Fin d, ∫ p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          ((torusDeriv j)^[d / 2 + 1] h p.1 p.2) ^ 2) := by
    dsimp only [G]
    rw [integral_const_mul,
      integral_add hI0 (integrable_finset_sum_torus Finset.univ fun j _ ↦ hIj j),
      integral_finset_sum_torus Finset.univ fun j _ ↦ hIj j]
    congr 2
    · rw [Measure.volume_eq_prod, integral_prod_symm _ hint0]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Measure.volume_eq_prod, integral_prod_symm _ (hintj j)]
  exact hmono.trans_eq hG_eq

/-- $L^\infty_x L^2_\nu$ Sobolev embedding: for any $x \in \mathbb{T}^d$,
$\int_{\mathbb{R}^d} \nu(v)\, h(x, v)^2\, dv \le C_d (\|\sqrt{\nu} h\|_{L^2}^2 +
\sum_j \|\sqrt{\nu} \partial_{x_j}^{k_0} h\|_{L^2}^2)$. -/
theorem integral_nu_mul_sq_le_torus {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : IsPhaseSmooth d (d / 2 + 1 : ℕ) h)
    (hint0 : Integrable (fun p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      guoCollisionFreq d γ b p.2 * (h p.1 p.2) ^ 2) (volume.prod volume))
    (hintj : ∀ j : Fin d, Integrable (fun p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      guoCollisionFreq d γ b p.2 * ((torusDeriv j)^[d / 2 + 1] h p.1 p.2) ^ 2)
      (volume.prod volume))
    (x : UnitAddTorus (Fin d)) :
    Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦ guoCollisionFreq d γ b v * (h x v) ^ 2)
      volume ∧
    (∫ v : EuclideanSpace ℝ (Fin d), guoCollisionFreq d γ b v * (h x v) ^ 2) ≤
      torusSobolevConst d *
        ((∫ p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            guoCollisionFreq d γ b p.2 * (h p.1 p.2) ^ 2) +
          ∑ j : Fin d, ∫ p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            guoCollisionFreq d γ b p.2 * ((torusDeriv j)^[d / 2 + 1] h p.1 p.2) ^ 2) := by
  obtain ⟨ν₀, _, hν₀_pos, _, hν_bounds⟩ := exists_guoCollisionFreq_bounds hd hγ₀ hγ₁ hb
  have hnu_nn : ∀ v, 0 ≤ guoCollisionFreq d γ b v := fun v ↦ by
    have h1 := (hν_bounds v).1
    have : 0 ≤ ν₀ * (1 + ‖v‖) ^ γ := mul_nonneg hν₀_pos.le (by positivity)
    exact this.trans h1
  have hnu_cont : Continuous (guoCollisionFreq d γ b) :=
    (contDiff_guoCollisionFreq hγ₀ hγ₁ b).continuous
  let G : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦
    torusSobolevConst d *
      ((∫ y : UnitAddTorus (Fin d), guoCollisionFreq d γ b v * (h y v) ^ 2) +
        ∑ j : Fin d, ∫ y : UnitAddTorus (Fin d),
          guoCollisionFreq d γ b v * ((torusDeriv j)^[d / 2 + 1] h y v) ^ 2)
  have hI0 : Integrable
      (fun v ↦ ∫ y : UnitAddTorus (Fin d), guoCollisionFreq d γ b v * (h y v) ^ 2) volume :=
    hint0.integral_prod_right
  have hIj : ∀ j : Fin d, Integrable (fun v ↦ ∫ y : UnitAddTorus (Fin d),
      guoCollisionFreq d γ b v * ((torusDeriv j)^[d / 2 + 1] h y v) ^ 2) volume :=
    fun j ↦ (hintj j).integral_prod_right
  have hG_int : Integrable G volume :=
    (hI0.add (integrable_finset_sum_torus Finset.univ fun j _ ↦ hIj j)).const_mul
      (torusSobolevConst d)
  have hx_cont : Continuous
      (fun v : EuclideanSpace ℝ (Fin d) ↦ guoCollisionFreq d γ b v * (h x v) ^ 2) :=
    hnu_cont.mul ((hh.continuous.comp (continuous_const.prodMk continuous_id)).pow 2)
  have hpt : ∀ v : EuclideanSpace ℝ (Fin d),
      guoCollisionFreq d γ b v * (h x v) ^ 2 ≤ G v := fun v ↦ by
    have hpt_v := sq_apply_le_torus_integral hh x v
    have heq1 : (∫ y : UnitAddTorus (Fin d), guoCollisionFreq d γ b v * (h y v) ^ 2) =
        guoCollisionFreq d γ b v * ∫ y : UnitAddTorus (Fin d), (h y v) ^ 2 :=
      integral_const_mul _ _
    have heqj : ∀ j : Fin d,
        (∫ y : UnitAddTorus (Fin d),
          guoCollisionFreq d γ b v * ((torusDeriv j)^[d / 2 + 1] h y v) ^ 2) =
        guoCollisionFreq d γ b v *
          ∫ y : UnitAddTorus (Fin d), ((torusDeriv j)^[d / 2 + 1] h y v) ^ 2 :=
      fun j ↦ integral_const_mul _ _
    dsimp only [G]
    rw [heq1]
    simp_rw [heqj]
    rw [← Finset.mul_sum, ← mul_add, mul_left_comm (torusSobolevConst d) (guoCollisionFreq d γ b v)]
    exact mul_le_mul_of_nonneg_left hpt_v (hnu_nn v)
  have hx_int : Integrable
      (fun v : EuclideanSpace ℝ (Fin d) ↦ guoCollisionFreq d γ b v * (h x v) ^ 2) volume := by
    refine hG_int.mono' hx_cont.aestronglyMeasurable (.of_forall fun v ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hnu_nn v) (sq_nonneg _))]
    exact hpt v
  refine ⟨hx_int, ?_⟩
  have hmono : (∫ v, guoCollisionFreq d γ b v * (h x v) ^ 2) ≤ ∫ v, G v :=
    integral_mono hx_int hG_int hpt
  have hG_eq : (∫ v, G v) = torusSobolevConst d *
      ((∫ p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          guoCollisionFreq d γ b p.2 * (h p.1 p.2) ^ 2) +
        ∑ j : Fin d, ∫ p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          guoCollisionFreq d γ b p.2 * ((torusDeriv j)^[d / 2 + 1] h p.1 p.2) ^ 2) := by
    dsimp only [G]
    rw [integral_const_mul,
      integral_add hI0 (integrable_finset_sum_torus Finset.univ fun j _ ↦ hIj j),
      integral_finset_sum_torus Finset.univ fun j _ ↦ hIj j]
    congr 2
    · rw [Measure.volume_eq_prod, integral_prod_symm _ hint0]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Measure.volume_eq_prod, integral_prod_symm _ (hintj j)]
  exact hmono.trans_eq hG_eq

end TorusSobolev

end MeasureTheory
