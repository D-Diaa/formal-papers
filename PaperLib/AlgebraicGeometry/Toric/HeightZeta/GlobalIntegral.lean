module

public import PaperLib.AlgebraicGeometry.Toric.HeightZeta.ArchimedeanFourier
public import PaperLib.AlgebraicGeometry.Toric.HeightZeta.EulerProduct
public import PaperLib.AlgebraicGeometry.Toric.HeightZeta.UniversalTorsor
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import PaperLib.AlgebraicGeometry.Toric.HeightZeta.ArchimedeanDecay
import PaperLib.AlgebraicGeometry.Toric.HeightZeta.FourierInversion
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Global Integral Representation of the Toric Height Zeta Function

Using the Fourier inversion formula for `y ↦ exp (-s * ψ_{-K}(y))` from
`PaperLib.AlgebraicGeometry.Toric.HeightZeta.FourierInversion` and the fan-coprime Euler product
identity from `PaperLib.AlgebraicGeometry.Toric.HeightZeta.EulerProduct`, this module derives
the global integral representation of `toricHeightZeta Φ hreg hcomp s` for `1 < s.re`.

## Main declarations

- `PaperLib.AlgebraicGeometry.Toric.toricHeightZeta_eq_integral`: global integral representation of
  `toricHeightZeta Φ hreg hcomp s` for `1 < s.re`.

All results are proved under standard Lean axioms.
-/

public section

namespace PaperLib.AlgebraicGeometry.Toric

open TauCeti.Toric MeasureTheory Complex Filter Topology
open scoped BigOperators Real

universe u v

variable {N : Type u} {V : Type v} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

private lemma integrable_toricArchimedeanFourier_ofReal (Φ : Fan i) (hreg : Φ.IsRegular)
    (hcomp : Φ.IsComplete) {m : ℕ} (hm : 1 ≤ m) (b : Module.Basis (Fin m) ℤ N)
    {s : ℂ} (hs : 0 < s.re) :
    Integrable (fun x : Fin m → ℝ ↦ toricArchimedeanFourier Φ b s (fun j ↦ (x j : ℂ))) volume := by
  obtain ⟨M, hM_int, _, hM_dom⟩ := exists_integrable_toricArchimedeanFourier_dom Φ hreg hcomp hm b
    hs (norm_nonneg s) zero_lt_one
  have hcont : Continuous (fun x : Fin m → ℝ ↦
      toricArchimedeanFourier Φ b s (fun j ↦ (x j : ℂ))) :=
    continuous_toricArchimedeanFourier_of_ne_zero Φ b continuous_const
      (fun j ↦ Complex.continuous_ofReal.comp (continuous_apply j)) fun x ρ h0 ↦ by
        have := toricRayShift_re_ofReal Φ b s x ρ; rw [h0, Complex.zero_re] at this; linarith
  refine hM_int.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
  have hdom := hM_dom s x 0 le_rfl fun ρ ↦ by rw [toricRayShift_re_add_im_smul]; simp
  have hfun : (fun j : Fin m ↦ (x j : ℂ) + ((0 : Fin m → ℝ) j : ℂ) * Complex.I) =
      fun j : Fin m ↦ (x j : ℂ) := by ext j; simp
  rw [hfun, Real.rpow_zero, one_mul] at hdom; exact hdom

/-! ### 5. Global Integral Representation of the Toric Height Zeta Function -/

private lemma finset_prod_natCast_cpow {ι : Type*} (s : Finset ι) (u : ι → ℕ) (w : ℂ) :
    ((∏ a ∈ s, (u a : ℝ) : ℝ) : ℂ) ^ w = ∏ a ∈ s, ((u a : ℕ) : ℂ) ^ w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _)
        (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _), ih]
    simp

private lemma toricTorsorHeight_cpow_eq_integral (Φ : Fan i) (hreg : Φ.IsRegular)
    (hcomp : Φ.IsComplete) {m : ℕ} (hm : 1 ≤ m) (b : Module.Basis (Fin m) ℤ N)
    {s : ℂ} (hs : 0 < s.re) (u : ToricTorsorTuple Φ) :
    ((toricTorsorHeight Φ hreg hcomp u.1 : ℝ) : ℂ) ^ (-s) =
      ∫ x : Fin m → ℝ,
        toricArchimedeanFourier Φ b s (fun j ↦ (x j : ℂ)) *
          ∏ᶠ ρ : Φ.Ray, ((u.1 ρ : ℕ) : ℂ) ^ (-(toricRayShift Φ b s (fun j ↦ (x j : ℂ)) ρ)) := by
  let _ : Fintype Φ.Ray := Fintype.ofFinite Φ.Ray
  have hu_pos_nat : ∀ ρ, 0 < u.1 ρ := ((mem_toricTorsorTuple_iff Φ).mp u.2).1
  let y_u : Fin m → ℝ := fun j ↦ -∑ ρ : Φ.Ray, Real.log (u.1 ρ : ℝ) * rayCoordVec Φ b ρ j
  have hy_vec : ∑ j : Fin m, y_u j • i (b j) =
      -∑ᶠ ρ : Φ.Ray, Real.log (u.1 ρ : ℝ) • i (Φ.rayGenerator ρ) := by
    rw [finsum_eq_sum_of_fintype, ← Finset.sum_neg_distrib]
    calc
      ∑ j : Fin m, y_u j • i (b j)
          = ∑ j, ∑ ρ : Φ.Ray, (-(Real.log (u.1 ρ : ℝ) * rayCoordVec Φ b ρ j)) • i (b j) :=
            Finset.sum_congr rfl fun _ _ ↦ by
              dsimp only [y_u]; rw [← Finset.sum_neg_distrib, Finset.sum_smul]
      _ = ∑ ρ : Φ.Ray, ∑ j : Fin m,
            (-Real.log (u.1 ρ : ℝ)) • (rayCoordVec Φ b ρ j • i (b j)) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ ↦
              Finset.sum_congr rfl fun _ _ ↦ by rw [← mul_smul, neg_mul]
      _ = _ := Finset.sum_congr rfl fun _ _ ↦ by
            rw [← Finset.smul_sum, sum_rayCoordVec_smul, neg_smul]
  have hH_split : ((toricTorsorHeight Φ hreg hcomp u.1 : ℝ) : ℂ) ^ (-s) =
      Complex.exp (-s * ((Φ.canonicalSupportFunction hreg)
          ⟨∑ j : Fin m, y_u j • i (b j), mem_support_of_isComplete hcomp _⟩ : ℂ)) *
        ∏ ρ : Φ.Ray, ((u.1 ρ : ℕ) : ℂ) ^ (-s) := by
    rw [toricTorsorHeight_def]
    have hprod_nn : 0 ≤ ∏ᶠ ρ : Φ.Ray, (u.1 ρ : ℝ) := by
      rw [finprod_eq_prod_of_fintype]; exact Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
    rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (Real.exp_pos _).le hprod_nn]
    congr 1
    · have hexp_pt : (⟨-∑ᶠ ρ : Φ.Ray, Real.log (u.1 ρ : ℝ) • i (Φ.rayGenerator ρ),
            (Φ.isComplete_iff.1 hcomp _).elim fun _ h ↦ Φ.subset_support h.1 h.2⟩ : Φ.support) =
          ⟨∑ j : Fin m, y_u j • i (b j), mem_support_of_isComplete hcomp _⟩ :=
        Subtype.ext hy_vec.symm
      rw [hexp_pt, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'),
        ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp, mul_comm]
    · rw [finprod_eq_prod_of_fintype, finset_prod_natCast_cpow]
  rw [hH_split, exp_neg_canonicalSupportFunction_eq_integral Φ hreg hcomp hm b hs y_u,
    ← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [mul_assoc, finprod_eq_prod_of_fintype]; congr 1
  have hphase : 2 * (Real.pi : ℂ) * Complex.I * ∑ j : Fin m, (x j : ℂ) * (y_u j : ℂ) =
      ∑ ρ : Φ.Ray, -(Real.log (u.1 ρ : ℝ) : ℂ) *
        (2 * (Real.pi : ℂ) * Complex.I * ∑ j : Fin m, (x j : ℂ) * (rayCoordVec Φ b ρ j : ℂ)) := by
    have hinner : ∑ j : Fin m, (x j : ℂ) * (y_u j : ℂ) =
        ∑ ρ : Φ.Ray, -(Real.log (u.1 ρ : ℝ) : ℂ) *
          ∑ j : Fin m, (x j : ℂ) * (rayCoordVec Φ b ρ j : ℂ) := by
      calc
        ∑ j : Fin m, (x j : ℂ) * (y_u j : ℂ)
            = ∑ j, ∑ ρ : Φ.Ray, -(Real.log (u.1 ρ : ℝ) : ℂ) *
                ((x j : ℂ) * (rayCoordVec Φ b ρ j : ℂ)) :=
              Finset.sum_congr rfl fun _ _ ↦ by
                dsimp only [y_u]; push_cast
                rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
                exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = ∑ ρ : Φ.Ray, ∑ j : Fin m,
              -(Real.log (u.1 ρ : ℝ) : ℂ) * ((x j : ℂ) * (rayCoordVec Φ b ρ j : ℂ)) :=
              Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
    rw [hinner, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hphase, Complex.exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun ρ _ ↦ ?_
  have hu_ne : ((u.1 ρ : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hu_pos_nat ρ).ne'
  have hlog_coe : Complex.log ((u.1 ρ : ℕ) : ℂ) = (Real.log (u.1 ρ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log (Nat.cast_nonneg _)]
  rw [Complex.cpow_def_of_ne_zero hu_ne, Complex.cpow_def_of_ne_zero hu_ne, hlog_coe,
    ← Complex.exp_add]
  congr 1; rw [toricRayShift_def]; ring

/-- Global integral representation of `toricHeightZeta Φ hreg hcomp s` for `1 < s.re`:
`Z(s) = ∫_{ℝ^m} I_∞(s, x) * E_reg(s + 2πi ⟨x, v_·⟩) * ∏_ρ ζ(s + 2πi ⟨x, v_ρ⟩) dx`. -/
theorem toricHeightZeta_eq_integral
    (Φ : Fan i) (hreg : Φ.IsRegular) (hcomp : Φ.IsComplete)
    {m : ℕ} (hm : 1 ≤ m) (b : Module.Basis (Fin m) ℤ N)
    {s : ℂ} (hs : 1 < s.re) :
    toricHeightZeta Φ hreg hcomp s =
      ∫ x : Fin m → ℝ,
        toricArchimedeanFourier Φ b s (fun j ↦ (x j : ℂ)) *
          toricRegEulerProduct Φ (toricRayShift Φ b s (fun j ↦ (x j : ℂ))) *
          ∏ᶠ ρ : Φ.Ray, riemannZeta (toricRayShift Φ b s (fun j ↦ (x j : ℂ)) ρ) := by
  let _ : Fintype Φ.Ray := Fintype.ofFinite Φ.Ray
  let _ : Countable Φ.Ray := Finite.to_countable
  have hs0 : 0 < s.re := by linarith
  have hF_int := integrable_toricArchimedeanFourier_ofReal Φ hreg hcomp hm b hs0
  let eqvU : ToricTorsorTuple Φ ≃ {u : Φ.Ray → ℕ | (∀ ρ, 0 < u ρ) ∧
      ∀ p : ℕ, p.Prime → ∃ σ ∈ Φ.cones, ∀ ρ, p ∣ u ρ → ρ.toCone.1 ≤ σ} :=
    Equiv.subtypeEquivRight fun _ ↦ mem_toricTorsorTuple_iff Φ
  let G : ToricTorsorTuple Φ → (Fin m → ℝ) → ℂ := fun u x ↦
    toricArchimedeanFourier Φ b s (fun j ↦ (x j : ℂ)) *
      ∏ᶠ ρ : Φ.Ray, ((u.1 ρ : ℕ) : ℂ) ^ (-(toricRayShift Φ b s (fun j ↦ (x j : ℂ)) ρ))
  have hG_norm : ∀ (u : ToricTorsorTuple Φ) (x : Fin m → ℝ),
      ‖G u x‖ = ‖toricArchimedeanFourier Φ b s (fun j ↦ (x j : ℂ))‖ *
        ∏ᶠ ρ : Φ.Ray, (u.1 ρ : ℝ) ^ (-s.re) := fun u x ↦ by
    dsimp only [G]
    rw [norm_mul, finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype, norm_prod]
    congr 1; refine Finset.prod_congr rfl fun ρ _ ↦ ?_
    rw [Complex.norm_natCast_cpow_of_pos (((mem_toricTorsorTuple_iff Φ).mp u.2).1 ρ),
      Complex.neg_re, toricRayShift_re_ofReal]
  have hG_int : ∀ u : ToricTorsorTuple Φ, Integrable (G u) volume := fun u ↦ by
    have hcont_prod : Continuous (fun x : Fin m → ℝ ↦
        ∏ᶠ ρ : Φ.Ray, ((u.1 ρ : ℕ) : ℂ) ^ (-(toricRayShift Φ b s (fun j ↦ (x j : ℂ)) ρ))) := by
      rw [show (fun x : Fin m → ℝ ↦ ∏ᶠ ρ : Φ.Ray, ((u.1 ρ : ℕ) : ℂ) ^
            (-(toricRayShift Φ b s (fun j ↦ (x j : ℂ)) ρ))) =
          fun x : Fin m → ℝ ↦ ∏ ρ : Φ.Ray, ((u.1 ρ : ℕ) : ℂ) ^
            (-(toricRayShift Φ b s (fun j ↦ (x j : ℂ)) ρ)) from
          funext fun _ ↦ finprod_eq_prod_of_fintype _]
      have hfac : ∀ ρ : Φ.Ray, Continuous (fun x : Fin m → ℝ ↦
          ((u.1 ρ : ℕ) : ℂ) ^ (-(toricRayShift Φ b s (fun j ↦ (x j : ℂ)) ρ))) := fun ρ ↦
        continuous_const.cpow (by simp_rw [toricRayShift_def]; fun_prop)
          (fun _ ↦ Or.inl (by
            rw [Complex.natCast_re]
            exact Nat.cast_pos.mpr (((mem_toricTorsorTuple_iff Φ).mp u.2).1 ρ)))
      fun_prop
    have hF_cont : Continuous (fun x : Fin m → ℝ ↦
        toricArchimedeanFourier Φ b s (fun j ↦ (x j : ℂ))) :=
      continuous_toricArchimedeanFourier_of_ne_zero Φ b continuous_const
        (fun j ↦ Complex.continuous_ofReal.comp (continuous_apply j)) fun x ρ h0 ↦ by
          have := toricRayShift_re_ofReal Φ b s x ρ; rw [h0, Complex.zero_re] at this; linarith
    exact (hF_int.norm.mul_const (∏ᶠ ρ : Φ.Ray, (u.1 ρ : ℝ) ^ (-s.re))).mono'
      (hF_cont.mul hcont_prod).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by rw [hG_norm u x])
  have hsum_real : Summable (fun u : ToricTorsorTuple Φ ↦
      ∏ᶠ ρ : Φ.Ray, (u.1 ρ : ℝ) ^ (-s.re)) := by
    have hC := (eqvU.summable_iff).mpr (summable_fanCoprime_prod_cpow Φ
      (z := fun _ : Φ.Ray ↦ (s.re : ℂ)) (fun _ ↦ by simpa using hs))
    refine (Complex.reCLM.summable hC).congr fun u ↦ ?_
    change (∏ᶠ ρ : Φ.Ray, ((u.1 ρ : ℕ) : ℂ) ^ (-(s.re : ℂ))).re = _
    rw [finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype]
    have hprod_ofReal : (∏ ρ : Φ.Ray, ((u.1 ρ : ℕ) : ℂ) ^ (-(s.re : ℂ))) =
        ((∏ ρ : Φ.Ray, (u.1 ρ : ℝ) ^ (-s.re) : ℝ) : ℂ) := by
      push_cast; refine Finset.prod_congr rfl fun ρ _ ↦ ?_
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg, Complex.ofReal_cpow (Nat.cast_nonneg _)]
    rw [hprod_ofReal, Complex.ofReal_re]
  have hsum_norm : Summable (fun u : ToricTorsorTuple Φ ↦ ∫ x : Fin m → ℝ, ‖G u x‖) := by
    have heq : (fun u : ToricTorsorTuple Φ ↦ ∫ x : Fin m → ℝ, ‖G u x‖) =
        fun u ↦ (∫ x : Fin m → ℝ, ‖toricArchimedeanFourier Φ b s (fun j ↦ (x j : ℂ))‖) *
          ∏ᶠ ρ : Φ.Ray, (u.1 ρ : ℝ) ^ (-s.re) :=
      funext fun u ↦ by simp_rw [hG_norm u]; exact integral_mul_const _ _
    rw [heq]; exact hsum_real.mul_left _
  have htsum_eq := (hasSum_integral_of_summable_integral_norm hG_int hsum_norm).tsum_eq
  rw [toricHeightZeta_def,
    show (fun u : ToricTorsorTuple Φ ↦ ((toricTorsorHeight Φ hreg hcomp u.1 : ℝ) : ℂ) ^ (-s)) =
      fun u ↦ ∫ x : Fin m → ℝ, G u x from
      funext fun u ↦ toricTorsorHeight_cpow_eq_integral Φ hreg hcomp hm b hs0 u, htsum_eq]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only [G]; rw [tsum_mul_left, mul_assoc]; congr 1
  exact (eqvU.tsum_eq (fun u ↦ ∏ᶠ ρ : Φ.Ray,
    ((u.1 ρ : ℕ) : ℂ) ^ (-(toricRayShift Φ b s (fun j ↦ (x j : ℂ)) ρ)))).trans
    (tsum_fanCoprime_eq_toricRegEulerProduct_mul_zeta Φ hcomp.nonempty_cones
      (fun ρ ↦ by rw [toricRayShift_re_ofReal]; exact hs))

end PaperLib.AlgebraicGeometry.Toric
