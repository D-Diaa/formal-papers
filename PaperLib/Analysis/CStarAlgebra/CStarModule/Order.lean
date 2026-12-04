/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.KasparovAssembly.Adjointable.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.Module.Constructions
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs

import Mathlib.Analysis.CStarAlgebra.Unitization
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order

/-!
# Spectral Order, Quadratic-Form Positivity, and Modulus on Hilbert `C*`-Modules

This module establishes the spectral order theory, quadratic-form positivity criteria, operator
modulus, and fractional-power kernel invariance for adjointable endomorphisms `AdjointableEnd A E`
on complete Hilbert `C*`-modules (`CStarModule A E`). All results are proved under standard Lean
axioms.

## Main definitions

* `PaperLib.CStarModule.AdjointableEnd.instPartialOrder` and
  `PaperLib.CStarModule.AdjointableEnd.instStarOrderedRing`: canonical spectral `PartialOrder` and
  `StarOrderedRing` instances on `AdjointableEnd A E`.
* `PaperLib.CStarModule.AdjointableEnd.diagEuclidean2` and
  `PaperLib.CStarModule.AdjointableEnd.shiftEuclidean2`: concrete diagonal and nilpotent shift
  operators on `EuclideanSpace ℂ (Fin 2)` used as benchmark witnesses.

## Main results

* `PaperLib.CStarAlgebra.norm_add_eq_max_of_mul_eq_zero`: in any nonunital `C*`-algebra `B`,
  orthogonal positive elements `0 ≤ a`, `0 ≤ b` (`a * b = 0`) satisfy `‖a + b‖ = max ‖a‖ ‖b‖`.
* `PaperLib.CStarAlgebra.le_of_forall_norm_sqrt_mul_le` and
  `PaperLib.CStarAlgebra.le_iff_forall_norm_sqrt_mul_le`: the Fang–Moslehian–Xu positive
  domination criterion `a ≤ b ↔ ∀ c ≥ 0, ‖√a * c‖ ≤ ‖√b * c‖` in any possibly nonunital
  `C*`-algebra `B`.
* `PaperLib.CStarModule.AdjointableEnd.isSelfAdjoint_iff_forall_isSelfAdjoint_inner` and
  `PaperLib.CStarModule.AdjointableEnd.nonneg_iff_forall_inner_nonneg`: complex polarization and
  Lance's quadratic-form positivity theorem `0 ≤ T ↔ ∀ x, 0 ≤ ⟪T x, x⟫_A`, together with
  `le_iff_forall_inner_le`, `norm_inner_self_le_of_le`, `star_mul_self_le_iff_forall_norm_le`,
  and `le_iff_forall_norm_sqrt_le`.
* `PaperLib.CStarModule.AdjointableEnd.inner_abs_apply`,
  `PaperLib.CStarModule.AdjointableEnd.norm_abs_apply`,
  `PaperLib.CStarModule.AdjointableEnd.abs_apply_eq_zero_iff`,
  `PaperLib.CStarModule.AdjointableEnd.abs_rpow_two`,
  `PaperLib.CStarModule.AdjointableEnd.rpow_one_half_eq_sqrt`,
  `PaperLib.CStarModule.AdjointableEnd.norm_sqrt_apply_sq`,
  `PaperLib.CStarModule.AdjointableEnd.sqrt_apply_eq_zero_iff`,
  `PaperLib.CStarModule.AdjointableEnd.nnrpow_apply_eq_zero_iff`,
  `PaperLib.CStarModule.AdjointableEnd.rpow_apply_eq_zero_iff`,
  `PaperLib.CStarModule.AdjointableEnd.ker_rpow_eq_ker`, and
  `PaperLib.CStarModule.AdjointableEnd.inner_rpow_le_of_le`: operator modulus and
  fractional-power identities and kernel invariance `ker (T ^ t) = ker T` for `0 ≤ T` and `0 < t`.
* `PaperLib.CStarModule.AdjointableEnd.diagEuclidean2_proj_nonneg_and_rpow_kernel_sharp`,
  `PaperLib.CStarModule.AdjointableEnd.diagEuclidean2_indefinite_not_nonneg_and_sqrt_sharp`, and
  `PaperLib.CStarModule.AdjointableEnd.shiftEuclidean2_not_isSelfAdjoint_and_abs_ne_abs_star`:
  concrete positive, indefinite, and nilpotent benchmark witnesses on `EuclideanSpace ℂ (Fin 2)`
  demonstrating non-vacuity and sharpness of positivity and exponent hypotheses.

## References

* E. C. Lance, *Hilbert `C*`-Modules: A Toolkit for Operator Algebraists*, London Math. Soc.
  Lecture Note Ser. 210, Cambridge Univ. Press, 1995, doi:10.1017/CBO9780511526206.
* W. L. Paschke, *Inner product modules over `B*`-algebras*, Trans. Amer. Math. Soc. 182 (1973),
  443–468, doi:10.1090/S0002-9947-1973-0355613-0.
* B. Blackadar, *Operator Algebras: Theory of `C*`-Algebras and von Neumann Algebras*, Springer,
  2006, doi:10.1007/3-540-28517-2.
* Q. Xu and L. Sheng, *Positive semi-definite matrices of adjointable operators on Hilbert
  `C*`-modules*, Linear Algebra Appl. 428 (2008), 992–1000, doi:10.1016/j.laa.2007.08.035.
* R. G. Douglas, *On majorization, factorization, and range inclusion of operators on Hilbert
  space*, Proc. Amer. Math. Soc. 17 (1966), 413–415, doi:10.1090/S0002-9939-1966-0203464-1.
* X.-M. Fang, M. S. Moslehian, and Q. Xu, *On majorization and range inclusion of operators on
  Hilbert `C*`-modules*, Linear Multilinear Algebra 66 (2018), 2493–2500.
-/

public section

open scoped InnerProductSpace ComplexOrder CStarAlgebra NNReal
open Filter Topology

/-! ### `C*`-Algebra Order and Norm Preliminaries -/

namespace PaperLib.CStarAlgebra
open _root_.CStarAlgebra

section NonUnital
variable {B : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- In a possibly nonunital `C*`-algebra, orthogonal nonnegative elements `0 ≤ a` and `0 ≤ b`
with `a * b = 0` satisfy `‖a + b‖ = max ‖a‖ ‖b‖`. -/
theorem norm_add_eq_max_of_mul_eq_zero {a b : B} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a * b = 0) :
    ‖a + b‖ = max ‖a‖ ‖b‖ := by
  have hba : b * a = 0 := by rw [← hb.star_eq, ← ha.star_eq, ← star_mul, hab, star_zero]
  have hsq : (a + b) * (a + b) = (a - b) * (a - b) := by
    simp only [add_mul, mul_add, sub_mul, mul_sub, hab, hba, add_zero, zero_add, sub_zero, zero_sub,
      sub_neg_eq_add]
  have hnorm : ‖a + b‖ = ‖a - b‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), sq, sq, ← CStarRing.norm_star_mul_self,
      ← CStarRing.norm_star_mul_self, (ha.isSelfAdjoint.add hb.isSelfAdjoint).star_eq,
      (ha.isSelfAdjoint.sub hb.isSelfAdjoint).star_eq, hsq]
  refine le_antisymm (hnorm.trans_le (norm_sub_le_max_of_nonneg ha hb)) (max_le ?_ ?_)
  · exact norm_le_norm_of_le_of_nonneg (le_add_of_nonneg_right hb) ha
  · exact norm_le_norm_of_le_of_nonneg (le_add_of_nonneg_left ha) hb

private lemma norm_mul_eq_norm_mul_sqrt_mul_star (u z : B) :
    ‖u * z‖ = ‖u * CFC.sqrt (z * star z)‖ := by
  set c := CFC.sqrt (z * star z)
  have hc_sa : star c = c := (CFC.sqrt_nonneg _).star_eq
  have hcc : c * c = z * star z := CFC.sqrt_mul_sqrt_self _ (mul_star_self_nonneg z)
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), sq, sq, ← CStarRing.norm_self_mul_star,
    ← CStarRing.norm_self_mul_star]
  have heq : (u * z) * star (u * z) = (u * c) * star (u * c) := by
    calc (u * z) * star (u * z)
        = u * (z * star z) * star u := by simp only [star_mul, mul_assoc]
      _ = u * (c * c) * star u := by rw [hcc]
      _ = (u * c) * star (u * c) := by simp only [star_mul, hc_sa, mul_assoc]
  rw [heq]

private lemma inr_le_add_algebraMap_of_forall_norm_sqrt_mul_le {a b : B}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : ∀ z : B, ‖CFC.sqrt a * z‖ ≤ ‖CFC.sqrt b * z‖)
    {ε : ℝ} (hε : 0 < ε) :
    (a : B⁺¹) ≤ (b : B⁺¹) + algebraMap ℝ B⁺¹ ε := by
  set s : B⁺¹ := (b : B⁺¹) + algebraMap ℝ B⁺¹ ε
  have hε_nonneg : (0 : B⁺¹) ≤ algebraMap ℝ B⁺¹ ε := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact smul_nonneg hε.le zero_le_one
  have hε_pos : IsStrictlyPositive (algebraMap ℝ B⁺¹ ε) := by
    rw [IsStrictlyPositive.iff_of_unital]
    exact ⟨hε_nonneg, (isUnit_iff_ne_zero.mpr hε.ne').map (algebraMap ℝ B⁺¹)⟩
  have hs_pos : IsStrictlyPositive s :=
    IsStrictlyPositive.nonneg_add (Unitization.inr_nonneg b hb) hε_pos
  set d : B⁺¹ := s ^ (-(1 / 2) : ℝ)
  have hd_nonneg : 0 ≤ d := CFC.rpow_nonneg
  have hd_sa : star d = d := hd_nonneg.star_eq
  set u : B⁺¹ := d * (a : B⁺¹) * d
  have hu_nonneg : 0 ≤ u := conjugate_nonneg_of_nonneg (Unitization.inr_nonneg a ha) hd_nonneg
  have hu_fst : u.fst = 0 := by simp [u]
  lift u to B using hu_fst with x hx
  have hx_nonneg : 0 ≤ x := Unitization.inr_nonneg_iff.mp (hx ▸ hu_nonneg)
  set w : B⁺¹ := d * ((CFC.sqrt x : B) : B⁺¹)
  have hw_fst : w.fst = 0 := by simp [w]
  lift w to B using hw_fst with z hz_eq
  have hxx : CFC.sqrt x * x * CFC.sqrt x = x * x := by
    have hmul : CFC.sqrt x * CFC.sqrt x = x := CFC.sqrt_mul_sqrt_self x hx_nonneg
    calc CFC.sqrt x * x * CFC.sqrt x
        = CFC.sqrt x * (CFC.sqrt x * CFC.sqrt x) * CFC.sqrt x := by rw [hmul]
      _ = (CFC.sqrt x * CFC.sqrt x) * (CFC.sqrt x * CFC.sqrt x) := by simp only [mul_assoc]
      _ = x * x := by rw [hmul]
  have haz_sq : ‖CFC.sqrt a * z‖ ^ 2 = ‖x‖ ^ 2 := by
    have hinr : ((CFC.sqrt a * z : B) : B⁺¹) = ((CFC.sqrt a : B) : B⁺¹) * (z : B⁺¹) :=
      Unitization.inr_mul ℂ (CFC.sqrt a) z
    rw [← Unitization.norm_inr (𝕜 := ℂ) (CFC.sqrt a * z), sq, ← CStarRing.norm_star_mul_self, hinr]
    have hprod : star (((CFC.sqrt a : B) : B⁺¹) * (z : B⁺¹)) *
        (((CFC.sqrt a : B) : B⁺¹) * (z : B⁺¹)) = ((x * x : B) : B⁺¹) := by
      rw [hz_eq]
      simp only [w, star_mul, hd_sa, ← Unitization.inr_star, (CFC.sqrt_nonneg x).star_eq,
        (CFC.sqrt_nonneg a).star_eq, ← mul_assoc]
      calc ((CFC.sqrt x : B) : B⁺¹) * d * ((CFC.sqrt a : B) : B⁺¹) * ((CFC.sqrt a : B) : B⁺¹) *
            d * ((CFC.sqrt x : B) : B⁺¹)
          = ((CFC.sqrt x : B) : B⁺¹) * (d * ((CFC.sqrt a * CFC.sqrt a : B) : B⁺¹) * d) *
              ((CFC.sqrt x : B) : B⁺¹) := by
            rw [Unitization.inr_mul ℂ (CFC.sqrt a) (CFC.sqrt a)]
            simp only [mul_assoc]
        _ = ((CFC.sqrt x : B) : B⁺¹) * (x : B⁺¹) * ((CFC.sqrt x : B) : B⁺¹) := by
            rw [CFC.sqrt_mul_sqrt_self a ha, hx]
        _ = ((CFC.sqrt x * x * CFC.sqrt x : B) : B⁺¹) := by
            rw [Unitization.inr_mul ℂ, Unitization.inr_mul ℂ]
        _ = ((x * x : B) : B⁺¹) := by rw [hxx]
    rw [hprod, Unitization.norm_inr]
    calc ‖x * x‖ = ‖star x * x‖ := by rw [hx_nonneg.star_eq]
      _ = ‖x‖ ^ 2 := by rw [CStarRing.norm_star_mul_self, sq]
  have hdbd_le : d * (b : B⁺¹) * d ≤ 1 := by
    have hble : (b : B⁺¹) ≤ s := le_add_of_nonneg_right hε_nonneg
    calc d * (b : B⁺¹) * d ≤ d * s * d := hd_nonneg.isSelfAdjoint.conjugate_le_conjugate hble
      _ = 1 := CFC.conjugate_rpow_neg_one_half s hs_pos
  have hbz_sq : ‖CFC.sqrt b * z‖ ^ 2 ≤ ‖x‖ := by
    have hinr : ((CFC.sqrt b * z : B) : B⁺¹) = ((CFC.sqrt b : B) : B⁺¹) * (z : B⁺¹) :=
      Unitization.inr_mul ℂ (CFC.sqrt b) z
    rw [← Unitization.norm_inr (𝕜 := ℂ) (CFC.sqrt b * z), sq, ← CStarRing.norm_star_mul_self, hinr]
    set q : B⁺¹ := ((CFC.sqrt x : B) : B⁺¹) * (d * (b : B⁺¹) * d) * ((CFC.sqrt x : B) : B⁺¹)
    have hprod : star (((CFC.sqrt b : B) : B⁺¹) * (z : B⁺¹)) *
        (((CFC.sqrt b : B) : B⁺¹) * (z : B⁺¹)) = q := by
      rw [hz_eq]
      simp only [w, q, star_mul, hd_sa, ← Unitization.inr_star, (CFC.sqrt_nonneg x).star_eq,
        (CFC.sqrt_nonneg b).star_eq]
      rw [show ((CFC.sqrt x : B) : B⁺¹) * d * ((CFC.sqrt b : B) : B⁺¹) *
          (((CFC.sqrt b : B) : B⁺¹) * (d * ((CFC.sqrt x : B) : B⁺¹))) =
        ((CFC.sqrt x : B) : B⁺¹) *
          (d * (((CFC.sqrt b : B) : B⁺¹) * ((CFC.sqrt b : B) : B⁺¹)) * d) *
          ((CFC.sqrt x : B) : B⁺¹) by simp only [mul_assoc]]
      rw [← Unitization.inr_mul ℂ (CFC.sqrt b) (CFC.sqrt b), CFC.sqrt_mul_sqrt_self b hb]
    have hsx_nonneg : (0 : B⁺¹) ≤ ((CFC.sqrt x : B) : B⁺¹) :=
      Unitization.inr_nonneg (CFC.sqrt x) (CFC.sqrt_nonneg x)
    have hq_nonneg : 0 ≤ q :=
      conjugate_nonneg_of_nonneg
        (conjugate_nonneg_of_nonneg (Unitization.inr_nonneg b hb) hd_nonneg) hsx_nonneg
    have hq_le : q ≤ (x : B⁺¹) := by
      calc q ≤ ((CFC.sqrt x : B) : B⁺¹) * 1 * ((CFC.sqrt x : B) : B⁺¹) :=
            hsx_nonneg.isSelfAdjoint.conjugate_le_conjugate hdbd_le
        _ = (x : B⁺¹) := by
            rw [mul_one, ← Unitization.inr_mul ℂ (CFC.sqrt x) (CFC.sqrt x),
              CFC.sqrt_mul_sqrt_self x hx_nonneg]
    rw [hprod, ← Unitization.norm_inr (𝕜 := ℂ) x]
    exact norm_le_norm_of_le_of_nonneg hq_le hq_nonneg
  have hx_le_one : ‖x‖ ≤ 1 := by
    have hle : ‖CFC.sqrt a * z‖ ^ 2 ≤ ‖CFC.sqrt b * z‖ ^ 2 := by
      gcongr
      exact hz z
    nlinarith [norm_nonneg x]
  rw [le_iff_norm_sqrt_mul_rpow (a : B⁺¹) s (Unitization.inr_nonneg a ha) hs_pos,
    ← sq_le_one_iff₀ (norm_nonneg _)]
  change ‖CFC.sqrt (a : B⁺¹) * d‖ ^ 2 ≤ 1
  rw [← CFC.IsSelfAdjoint.norm_mul_mul_self_of_nonneg d hd_nonneg.isSelfAdjoint
    (Unitization.inr_nonneg a ha)]
  change ‖u‖ ≤ 1
  rwa [← hx, Unitization.norm_inr]

/-- **Fang–Moslehian–Xu positive domination criterion** (sufficiency): in a possibly nonunital
`C*`-algebra `B`, if `0 ≤ a`, `0 ≤ b`, and `‖CFC.sqrt a * c‖ ≤ ‖CFC.sqrt b * c‖` for all
nonnegative `c : B`, then `a ≤ b`. -/
theorem le_of_forall_norm_sqrt_mul_le {a b : B} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ c : B, 0 ≤ c → ‖CFC.sqrt a * c‖ ≤ ‖CFC.sqrt b * c‖) : a ≤ b := by
  have hz : ∀ z : B, ‖CFC.sqrt a * z‖ ≤ ‖CFC.sqrt b * z‖ := fun z ↦ by
    rw [norm_mul_eq_norm_mul_sqrt_mul_star (CFC.sqrt a) z,
      norm_mul_eq_norm_mul_sqrt_mul_star (CFC.sqrt b) z]
    exact h _ (CFC.sqrt_nonneg _)
  rw [← Unitization.inr_le_inr_iff (A := B)]
  have hlim : Tendsto (fun n : ℕ ↦ (b : B⁺¹) + ((n : ℝ) + 1)⁻¹ • (1 : B⁺¹))
      atTop (𝓝 (b : B⁺¹)) := by
    have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) := by
      simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    simpa only [zero_smul, add_zero] using tendsto_const_nhds.add (h0.smul_const (1 : B⁺¹))
  refine le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Eventually.of_forall fun n ↦ ?_)
  dsimp only
  rw [← Algebra.algebraMap_eq_smul_one]
  exact inr_le_add_algebraMap_of_forall_norm_sqrt_mul_le ha hb hz (by positivity)

/-- **Fang–Moslehian–Xu positive domination criterion**: for nonnegative elements `0 ≤ a` and
`0 ≤ b` in a possibly nonunital `C*`-algebra `B`, `a ≤ b` holds if and only if
`‖CFC.sqrt a * c‖ ≤ ‖CFC.sqrt b * c‖` for every `0 ≤ c`. -/
theorem le_iff_forall_norm_sqrt_mul_le {a b : B} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ≤ b ↔ ∀ c : B, 0 ≤ c → ‖CFC.sqrt a * c‖ ≤ ‖CFC.sqrt b * c‖ := by
  refine ⟨fun hab c _ ↦ ?_, le_of_forall_norm_sqrt_mul_le ha hb⟩
  have hsq : ‖CFC.sqrt a * c‖ ^ 2 ≤ ‖CFC.sqrt b * c‖ ^ 2 := by
    rw [← CFC.norm_star_mul_mul_self_of_nonneg c ha, ← CFC.norm_star_mul_mul_self_of_nonneg c hb]
    exact norm_le_norm_of_le_of_nonneg (star_left_conjugate_le_conjugate hab c)
      (star_left_conjugate_nonneg ha c)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq

end NonUnital
end PaperLib.CStarAlgebra

/-! ### Canonical Spectral Order and Lance's Positivity Theorem on `AdjointableEnd A E` -/

namespace PaperLib.CStarModule
open _root_.CStarModule
namespace AdjointableEnd

section Polarization
variable {A E : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [_root_.CStarModule A E]

private lemma eq_zero_of_forall_inner_self_eq_zero {S : AdjointableEnd A E}
    (h : ∀ z : E, ⟪S z, z⟫_A = 0) : S = 0 := by
  refine AdjointableMap.ext fun x ↦ eq_zero_of_forall_inner_right A fun y ↦ ?_
  have hsum : ∀ u v : E, ⟪S u, v⟫_A + ⟪S v, u⟫_A = 0 := fun u v ↦ by
    have hp := h (u + v)
    simp only [map_add, CStarModule.inner_add_left, CStarModule.inner_add_right, h u, h v,
      zero_add, add_zero] at hp
    rwa [add_comm] at hp
  have hreal := hsum x y
  have himag := hsum (Complex.I • x) y
  rw [map_smul, inner_smul_left_complex, inner_smul_right_complex, Complex.star_def,
    Complex.conj_I, neg_smul] at himag
  have hdiff : ⟪S x, y⟫_A - ⟪S y, x⟫_A = 0 := by
    have hI := congrArg (Complex.I • ·) himag
    simp only [smul_add, smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg,
      smul_zero] at hI
    rwa [← sub_eq_add_neg] at hI
  have htwo : (2 : ℂ) • ⟪S x, y⟫_A = 0 := by
    rw [two_smul]
    have hadd := congrArg₂ (· + ·) hreal hdiff
    abel_nf at hadd ⊢
    exact hadd
  have hinv := congrArg ((2 : ℂ)⁻¹ • ·) htwo
  simpa [smul_smul] using hinv

/-- Complex polarization on a Hilbert `C*`-module: an adjointable endomorphism `T` is
self-adjoint if and only if `⟪T x, x⟫_A` is self-adjoint in `A` for every `x : E`. -/
theorem isSelfAdjoint_iff_forall_isSelfAdjoint_inner {T : AdjointableEnd A E} :
    IsSelfAdjoint T ↔ ∀ x : E, IsSelfAdjoint ⟪T x, x⟫_A := by
  refine ⟨fun hT x ↦ ?_, fun h ↦ ?_⟩
  · rw [IsSelfAdjoint, star_inner, T.inner_map_right, ← AdjointableMap.star_apply, hT.star_eq]
  · have hzero : star T - T = 0 := by
      refine eq_zero_of_forall_inner_self_eq_zero fun x ↦ ?_
      rw [AdjointableMap.sub_apply', AdjointableMap.star_apply, CStarModule.inner_sub_left,
        ← T.inner_map_right, ← star_inner, (h x).star_eq, sub_self]
    exact sub_eq_zero.mp hzero

/-- Right-slot complex polarization: `T` is self-adjoint if and only if `⟪x, T x⟫_A` is
self-adjoint in `A` for every `x : E`. -/
theorem isSelfAdjoint_iff_forall_isSelfAdjoint_inner_right {T : AdjointableEnd A E} :
    IsSelfAdjoint T ↔ ∀ x : E, IsSelfAdjoint ⟪x, T x⟫_A := by
  rw [isSelfAdjoint_iff_forall_isSelfAdjoint_inner]
  refine forall_congr' fun x ↦ ?_
  rw [← star_inner (A := A) (T x) x]
  exact ⟨fun h ↦ by rw [IsSelfAdjoint, star_star, h.star_eq],
    fun h ↦ by rw [IsSelfAdjoint] at h ⊢; rwa [star_star, eq_comm] at h⟩

private lemma inner_star_mul_self_apply (S : AdjointableEnd A E) (x : E) :
    ⟪(star S * S) x, x⟫_A = ⟪S x, S x⟫_A := by
  rw [AdjointableMap.mul_apply, (star S).inner_map_left, AdjointableMap.adjoint_star,
    AdjointableMap.toContinuousLinearMap_apply]

private lemma norm_apply_op_smul_eq_norm_sqrt_inner_mul [StarOrderedRing A]
    (S : AdjointableEnd A E) {c : A} (hc : 0 ≤ c) (w : E) :
    ‖S (c • w)‖ = ‖CFC.sqrt ⟪S w, S w⟫_A * c‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq A, S.map_op_smul,
    inner_op_smul_right, inner_op_smul_left, hc.star_eq, ← mul_assoc,
    CFC.IsSelfAdjoint.norm_mul_mul_self_of_nonneg c hc.isSelfAdjoint inner_self_nonneg]

end Polarization

section SpectralOrder
variable {A E : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [_root_.CStarModule A E] [CompleteSpace E]

/-- Canonical spectral `PartialOrder` on the unital `C*`-algebra `AdjointableEnd A E`. -/
noncomputable instance instPartialOrder : PartialOrder (AdjointableEnd A E) :=
  _root_.CStarAlgebra.spectralOrder (AdjointableEnd A E)

/-- Canonical `StarOrderedRing` structure on `AdjointableEnd A E` for the spectral order. -/
instance instStarOrderedRing : StarOrderedRing (AdjointableEnd A E) :=
  _root_.CStarAlgebra.spectralOrderedRing (AdjointableEnd A E)

/-- For a nonnegative adjointable operator `0 ≤ T`, the square root satisfies
`⟪CFC.sqrt T x, CFC.sqrt T y⟫_A = ⟪T x, y⟫_A`. -/
theorem inner_sqrt_apply {T : AdjointableEnd A E} (hT : 0 ≤ T) (x y : E) :
    ⟪CFC.sqrt T x, CFC.sqrt T y⟫_A = ⟪T x, y⟫_A := by
  rw [(CFC.sqrt T).inner_map_left, ← AdjointableMap.star_apply, (CFC.sqrt_nonneg T).star_eq,
    ← AdjointableMap.mul_apply, CFC.sqrt_mul_sqrt_self T hT, T.inner_map_right,
    ← AdjointableMap.star_apply, hT.star_eq]

/-- **Lance's quadratic-form positivity theorem**: an adjointable endomorphism `T` on a complete
Hilbert `C*`-module `E` is nonnegative in the `C*`-algebra `AdjointableEnd A E` if and only if
`0 ≤ ⟪T x, x⟫_A` for every `x : E`. -/
theorem nonneg_iff_forall_inner_nonneg {T : AdjointableEnd A E} :
    0 ≤ T ↔ ∀ x : E, 0 ≤ ⟪T x, x⟫_A := by
  refine ⟨fun hT x ↦ ?_, fun h ↦ ?_⟩
  · rw [← inner_sqrt_apply hT x x]
    exact inner_self_nonneg
  · have hT_sa : IsSelfAdjoint T :=
      isSelfAdjoint_iff_forall_isSelfAdjoint_inner.mpr fun x ↦ (h x).isSelfAdjoint
    have hneg_nonneg : 0 ≤ T⁻ := CFC.negPart_nonneg T
    have hpow_nonneg : 0 ≤ T⁻ ^ 3 := _root_.CStarAlgebra.pow_nonneg T⁻ 3 hneg_nonneg
    set R : AdjointableEnd A E := CFC.sqrt (T⁻ ^ 3)
    have hR_sa : star R = R := (CFC.sqrt_nonneg _).star_eq
    have hprod : T⁻ * T * T⁻ = -(R * R) := by
      calc T⁻ * T * T⁻
          = T⁻ * (T⁺ - T⁻) * T⁻ := by rw [CFC.posPart_sub_negPart T hT_sa]
        _ = (T⁻ * T⁺ - T⁻ * T⁻) * T⁻ := by rw [mul_sub]
        _ = -(T⁻ ^ 3) := by rw [CFC.negPart_mul_posPart, zero_sub, neg_mul, pow_three']
        _ = -(R * R) := by rw [CFC.sqrt_mul_sqrt_self (T⁻ ^ 3) hpow_nonneg]
    have hR_zero : R = 0 := by
      refine AdjointableMap.ext fun x ↦ inner_self (A := A).mp ?_
      refine le_antisymm ?_ inner_self_nonneg
      have hquad : ⟪T (T⁻ x), T⁻ x⟫_A = -⟪R x, R x⟫_A := by
        calc ⟪T (T⁻ x), T⁻ x⟫_A
            = ⟪(T⁻).adjoint (T (T⁻ x)), x⟫_A := T⁻.inner_map_right (T (T⁻ x)) x
          _ = ⟪(T⁻ * T * T⁻) x, x⟫_A := by
              rw [← AdjointableMap.star_apply, hneg_nonneg.star_eq, ← AdjointableMap.mul_apply,
                ← AdjointableMap.mul_apply, mul_assoc]
          _ = ⟪(-(R * R)) x, x⟫_A := by rw [hprod]
          _ = -⟪R x, R x⟫_A := by
              rw [AdjointableMap.neg_apply, CStarModule.inner_neg_left,
                AdjointableMap.mul_apply, R.inner_map_left, ← AdjointableMap.star_apply, hR_sa]
      have h0 : 0 ≤ -⟪R x, R x⟫_A := hquad ▸ h (T⁻ x)
      exact neg_nonneg.mp h0
    have hpow3 : T⁻ ^ 3 = 0 := (CFC.sqrt_eq_zero_iff (T⁻ ^ 3) hpow_nonneg).mp hR_zero
    have hpow4 : (T⁻ * T⁻) * (T⁻ * T⁻) = 0 := by
      calc (T⁻ * T⁻) * (T⁻ * T⁻) = T⁻ ^ 3 * T⁻ := by rw [pow_three', ← mul_assoc]
        _ = 0 := by rw [hpow3, zero_mul]
    have hsq_sa : star (T⁻ * T⁻) = T⁻ * T⁻ := by simp [hneg_nonneg.star_eq]
    have hnorm_sq : ‖T⁻ * T⁻‖ = 0 := by
      have h0 : ‖T⁻ * T⁻‖ * ‖T⁻ * T⁻‖ = 0 := by
        rw [← CStarRing.norm_star_mul_self, hsq_sa, hpow4, norm_zero]
      exact mul_self_eq_zero.mp h0
    have hneg_zero : T⁻ = 0 := by
      rw [← norm_eq_zero]
      have h0 : ‖T⁻‖ * ‖T⁻‖ = 0 := by
        rw [← CStarRing.norm_star_mul_self, hneg_nonneg.star_eq, hnorm_sq]
      exact mul_self_eq_zero.mp h0
    exact (CFC.negPart_eq_zero_iff T hT_sa).mp hneg_zero

/-- Right-slot variant of Lance's positivity theorem: `0 ≤ T ↔ ∀ x : E, 0 ≤ ⟪x, T x⟫_A`. -/
theorem nonneg_iff_forall_inner_right_nonneg {T : AdjointableEnd A E} :
    0 ≤ T ↔ ∀ x : E, 0 ≤ ⟪x, T x⟫_A := by
  rw [nonneg_iff_forall_inner_nonneg]
  refine forall_congr' fun x ↦ ?_
  rw [← star_inner (A := A) (T x) x]
  refine ⟨fun h ↦ by rwa [h.star_eq], fun h ↦ ?_⟩
  have hs := h.star_eq
  rw [star_star] at hs
  rwa [hs]

/-- Spectral order comparison on `AdjointableEnd A E` via `A`-valued quadratic forms:
`S ≤ T ↔ ∀ x : E, ⟪S x, x⟫_A ≤ ⟪T x, x⟫_A`. -/
theorem le_iff_forall_inner_le {S T : AdjointableEnd A E} :
    S ≤ T ↔ ∀ x : E, ⟪S x, x⟫_A ≤ ⟪T x, x⟫_A := by
  rw [← sub_nonneg, nonneg_iff_forall_inner_nonneg]
  refine forall_congr' fun x ↦ ?_
  rw [AdjointableMap.sub_apply', CStarModule.inner_sub_left, sub_nonneg]

/-- Right-slot spectral order comparison on `AdjointableEnd A E`:
`S ≤ T ↔ ∀ x : E, ⟪x, S x⟫_A ≤ ⟪x, T x⟫_A`. -/
theorem le_iff_forall_inner_right_le {S T : AdjointableEnd A E} :
    S ≤ T ↔ ∀ x : E, ⟪x, S x⟫_A ≤ ⟪x, T x⟫_A := by
  rw [← sub_nonneg, nonneg_iff_forall_inner_right_nonneg]
  refine forall_congr' fun x ↦ ?_
  rw [AdjointableMap.sub_apply', CStarModule.inner_sub_right, sub_nonneg]

/-- If `0 ≤ S` and `S ≤ T` in `AdjointableEnd A E`, then `‖⟪S x, x⟫_A‖ ≤ ‖⟪T x, x⟫_A‖` for all
`x : E`. -/
theorem norm_inner_self_le_of_le {S T : AdjointableEnd A E} (hS : 0 ≤ S) (hST : S ≤ T) (x : E) :
    ‖⟪S x, x⟫_A‖ ≤ ‖⟪T x, x⟫_A‖ :=
  _root_.CStarAlgebra.norm_le_norm_of_le_of_nonneg (le_iff_forall_inner_le.mp hST x)
    (nonneg_iff_forall_inner_nonneg.mp hS x)

/-- **Gram-square norm domination**: for adjointable endomorphisms `S` and `T` on a complete
Hilbert `C*`-module `E`, `star S * S ≤ star T * T` holds if and only if `‖S x‖ ≤ ‖T x‖` for
every `x : E`. -/
theorem star_mul_self_le_iff_forall_norm_le {S T : AdjointableEnd A E} :
    star S * S ≤ star T * T ↔ ∀ x : E, ‖S x‖ ≤ ‖T x‖ := by
  rw [le_iff_forall_inner_le]
  simp_rw [inner_star_mul_self_apply]
  refine ⟨fun h x ↦ ?_, fun h w ↦ ?_⟩
  · have hsq : ‖S x‖ ^ 2 ≤ ‖T x‖ ^ 2 := by
      rw [norm_sq_eq A, norm_sq_eq A]
      exact _root_.CStarAlgebra.norm_le_norm_of_le_of_nonneg (h x) inner_self_nonneg
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq
  · refine PaperLib.CStarAlgebra.le_of_forall_norm_sqrt_mul_le inner_self_nonneg inner_self_nonneg
      fun c hc ↦ ?_
    rw [← norm_apply_op_smul_eq_norm_sqrt_inner_mul S hc w,
      ← norm_apply_op_smul_eq_norm_sqrt_inner_mul T hc w]
    exact h (c • w)

/-- For nonnegative adjointable operators `0 ≤ S` and `0 ≤ T`, `S ≤ T` holds if and only if
`‖CFC.sqrt S x‖ ≤ ‖CFC.sqrt T x‖` for every `x : E`. -/
theorem le_iff_forall_norm_sqrt_le {S T : AdjointableEnd A E} (hS : 0 ≤ S) (hT : 0 ≤ T) :
    S ≤ T ↔ ∀ x : E, ‖CFC.sqrt S x‖ ≤ ‖CFC.sqrt T x‖ := by
  have hS_eq : star (CFC.sqrt S) * CFC.sqrt S = S := by
    rw [(CFC.sqrt_nonneg S).star_eq, CFC.sqrt_mul_sqrt_self S hS]
  have hT_eq : star (CFC.sqrt T) * CFC.sqrt T = T := by
    rw [(CFC.sqrt_nonneg T).star_eq, CFC.sqrt_mul_sqrt_self T hT]
  conv_lhs => rw [← hS_eq, ← hT_eq]
  exact star_mul_self_le_iff_forall_norm_le

/-! ### Operator Modulus `CFC.abs` and Fractional Powers `T ^ t` on `AdjointableEnd A E` -/

/-- The operator modulus `CFC.abs T = CFC.sqrt (star T * T)` preserves `A`-valued inner products:
`⟪CFC.abs T x, CFC.abs T y⟫_A = ⟪T x, T y⟫_A`. -/
@[simp, grind =] theorem inner_abs_apply (T : AdjointableEnd A E) (x y : E) :
    ⟪CFC.abs T x, CFC.abs T y⟫_A = ⟪T x, T y⟫_A := by
  rw [(CFC.abs T).inner_map_left, ← AdjointableMap.star_apply, (CFC.abs_nonneg T).star_eq,
    ← AdjointableMap.mul_apply, CFC.abs_mul_abs, AdjointableMap.mul_apply,
    AdjointableMap.star_apply, ← T.inner_map_left]

/-- Pointwise norm preservation `‖CFC.abs T x‖ = ‖T x‖` for the modulus of any adjointable
endomorphism `T`. -/
@[simp, grind =] theorem norm_abs_apply (T : AdjointableEnd A E) (x : E) :
    ‖CFC.abs T x‖ = ‖T x‖ := by
  rw [norm_eq_sqrt_norm_inner_self (A := A), norm_eq_sqrt_norm_inner_self (A := A) (x := T x),
    inner_abs_apply]

/-- Pointwise kernel invariance `CFC.abs T x = 0 ↔ T x = 0` for the operator modulus. -/
@[simp, grind =] theorem abs_apply_eq_zero_iff (T : AdjointableEnd A E) (x : E) :
    CFC.abs T x = 0 ↔ T x = 0 := by
  rw [← norm_eq_zero, norm_abs_apply, norm_eq_zero]

/-- Kernel equality `ker (CFC.abs T) = ker T` for any adjointable endomorphism `T`. -/
theorem ker_abs_eq_ker (T : AdjointableEnd A E) :
    LinearMap.ker ((CFC.abs T).toContinuousLinearMap : E →ₗ[ℂ] E) =
      LinearMap.ker (T.toContinuousLinearMap : E →ₗ[ℂ] E) := by
  ext x
  exact abs_apply_eq_zero_iff T x

/-- Real-power square identity `CFC.abs T ^ (2 : ℝ) = star T * T` on `AdjointableEnd A E`. -/
theorem abs_rpow_two (T : AdjointableEnd A E) :
    CFC.abs T ^ (2 : ℝ) = star T * T := by
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, CFC.rpow_natCast _ 2 (CFC.abs_nonneg T),
    CFC.abs_sq]

/-- Adjoint modulus square identity `CFC.abs (star T) ^ (2 : ℝ) = T * star T`. -/
theorem abs_star_rpow_two (T : AdjointableEnd A E) :
    CFC.abs (star T) ^ (2 : ℝ) = T * star T := by
  rw [abs_rpow_two, star_star]

/-- For a nonnegative adjointable operator `0 ≤ T`, the real fractional power `T ^ (1 / 2 : ℝ)`
coincides with `CFC.sqrt T`. -/
theorem rpow_one_half_eq_sqrt {T : AdjointableEnd A E} (hT : 0 ≤ T) :
    T ^ (1 / 2 : ℝ) = CFC.sqrt T := by
  rw [← CFC.sq_eq_sq_iff _ _ CFC.rpow_nonneg (CFC.sqrt_nonneg T), CFC.sq_sqrt T hT,
    ← CFC.rpow_natCast _ 2 CFC.rpow_nonneg, Nat.cast_ofNat,
    CFC.rpow_rpow_of_exponent_nonneg T (1 / 2) 2 (by positivity) (by positivity) hT]
  norm_num
  exact CFC.rpow_one T hT

/-- For `0 ≤ T`, the squared norm of `CFC.sqrt T x` equals `‖⟪T x, x⟫_A‖`. -/
theorem norm_sqrt_apply_sq {T : AdjointableEnd A E} (hT : 0 ≤ T) (x : E) :
    ‖CFC.sqrt T x‖ ^ 2 = ‖⟪T x, x⟫_A‖ := by
  rw [norm_sq_eq A, inner_sqrt_apply hT]

/-- For `0 ≤ T`, the squared norm of `(T ^ (1 / 2 : ℝ)) x` equals `‖⟪T x, x⟫_A‖`. -/
theorem norm_rpow_one_half_apply_sq {T : AdjointableEnd A E} (hT : 0 ≤ T) (x : E) :
    ‖(T ^ (1 / 2 : ℝ)) x‖ ^ 2 = ‖⟪T x, x⟫_A‖ := by
  rw [rpow_one_half_eq_sqrt hT, norm_sqrt_apply_sq hT]

/-- Pointwise kernel invariance `CFC.sqrt T x = 0 ↔ T x = 0` for a nonnegative adjointable
operator `0 ≤ T`. -/
theorem sqrt_apply_eq_zero_iff {T : AdjointableEnd A E} (hT : 0 ≤ T) (x : E) :
    CFC.sqrt T x = 0 ↔ T x = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
  · rw [← CFC.sqrt_mul_sqrt_self T hT, AdjointableMap.mul_apply, h0, map_zero]
  · rw [← norm_eq_zero, ← sq_eq_zero_iff, norm_sqrt_apply_sq hT, h0,
      CStarModule.inner_zero_left, norm_zero]

/-- Kernel equality `ker (CFC.sqrt T) = ker T` for any nonnegative operator `0 ≤ T`. -/
theorem ker_sqrt_eq_ker {T : AdjointableEnd A E} (hT : 0 ≤ T) :
    LinearMap.ker ((CFC.sqrt T).toContinuousLinearMap : E →ₗ[ℂ] E) =
      LinearMap.ker (T.toContinuousLinearMap : E →ₗ[ℂ] E) := by
  ext x
  exact sqrt_apply_eq_zero_iff hT x

private lemma nnrpow_half_pow_apply_eq_zero_iff {S : AdjointableEnd A E} (hS : 0 ≤ S) (k : ℕ)
    (x : E) : (S ^ ((1 / 2 : ℝ≥0) ^ k)) x = 0 ↔ S x = 0 := by
  induction k with
  | zero => rw [pow_zero, CFC.nnrpow_one S hS]
  | succ k ih =>
    rw [pow_succ, ← CFC.nnrpow_nnrpow, ← CFC.sqrt_eq_nnrpow,
      sqrt_apply_eq_zero_iff (T := S ^ ((1 / 2 : ℝ≥0) ^ k)) CFC.nnrpow_nonneg x, ih]

private lemma nnrpow_apply_eq_zero_of_eq_zero {S : AdjointableEnd A E} (hS : 0 ≤ S) {t : ℝ≥0}
    (ht : 0 < t) {x : E} (hx : S x = 0) : (S ^ t) x = 0 := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one ht (by norm_num : (1 / 2 : ℝ≥0) < 1)
  set u : ℝ≥0 := (1 / 2 : ℝ≥0) ^ k
  have hu : 0 < u := by positivity
  have htu : 0 < t - u := tsub_pos_of_lt hk
  have hux : (S ^ u) x = 0 := (nnrpow_half_pow_apply_eq_zero_iff hS k x).mpr hx
  rw [← tsub_add_cancel_of_le hk.le, CFC.nnrpow_add htu hu, AdjointableMap.mul_apply, hux,
    map_zero]

/-- **Fractional power kernel invariance (`ℝ≥0` exponent)**: for any nonnegative adjointable
operator `0 ≤ T` and strictly positive exponent `0 < t : ℝ≥0`, `(T ^ t) x = 0 ↔ T x = 0`. -/
theorem nnrpow_apply_eq_zero_iff {T : AdjointableEnd A E} (hT : 0 ≤ T) {t : ℝ≥0} (ht : 0 < t)
    (x : E) : (T ^ t) x = 0 ↔ T x = 0 := by
  refine ⟨fun h ↦ ?_, nnrpow_apply_eq_zero_of_eq_zero hT ht⟩
  have hinv := nnrpow_apply_eq_zero_of_eq_zero (S := T ^ t) CFC.nnrpow_nonneg (inv_pos.mpr ht) h
  rwa [CFC.nnrpow_nnrpow_inv T ht.ne' hT] at hinv

/-- **Fractional power kernel invariance (`ℝ` exponent)**: for any nonnegative adjointable
operator `0 ≤ T` and strictly positive exponent `0 < t : ℝ`, `(T ^ t) x = 0 ↔ T x = 0`. -/
theorem rpow_apply_eq_zero_iff {T : AdjointableEnd A E} (hT : 0 ≤ T) {t : ℝ} (ht : 0 < t)
    (x : E) : (T ^ t) x = 0 ↔ T x = 0 := by
  lift t to ℝ≥0 using ht.le
  have ht' : 0 < t := mod_cast ht
  rw [← CFC.nnrpow_eq_rpow ht']
  exact nnrpow_apply_eq_zero_iff hT ht' x

/-- Kernel invariance `ker (T ^ t) = ker T` for `0 ≤ T` and `0 < t : ℝ≥0`. -/
theorem ker_nnrpow_eq_ker {T : AdjointableEnd A E} (hT : 0 ≤ T) {t : ℝ≥0} (ht : 0 < t) :
    LinearMap.ker ((T ^ t).toContinuousLinearMap : E →ₗ[ℂ] E) =
      LinearMap.ker (T.toContinuousLinearMap : E →ₗ[ℂ] E) := by
  ext x
  exact nnrpow_apply_eq_zero_iff hT ht x

/-- **Fractional power kernel equality**: for any nonnegative adjointable operator `0 ≤ T` and
`0 < t : ℝ`, the linear kernel of `T ^ t` equals the linear kernel of `T`. -/
theorem ker_rpow_eq_ker {T : AdjointableEnd A E} (hT : 0 ≤ T) {t : ℝ} (ht : 0 < t) :
    LinearMap.ker ((T ^ t).toContinuousLinearMap : E →ₗ[ℂ] E) =
      LinearMap.ker (T.toContinuousLinearMap : E →ₗ[ℂ] E) := by
  ext x
  exact rpow_apply_eq_zero_iff hT ht x

/-- Löwner–Heinz quadratic-form monotonicity on `AdjointableEnd A E`: if `S ≤ T` and
`t ∈ Set.Icc (0 : ℝ) 1`, then `⟪(S ^ t) x, x⟫_A ≤ ⟪(T ^ t) x, x⟫_A` for every `x : E`. -/
theorem inner_rpow_le_of_le {S T : AdjointableEnd A E} (hST : S ≤ T) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (x : E) : ⟪(S ^ t) x, x⟫_A ≤ ⟪(T ^ t) x, x⟫_A :=
  le_iff_forall_inner_le.mp (CFC.rpow_le_rpow ht hST) x

end SpectralOrder

/-! ### Concrete Benchmark Witnesses on `EuclideanSpace ℂ (Fin 2)` -/

section Benchmarks

/-- Coordinatewise multiplication by `d : Fin 2 → ℂ` and `star d` form an adjoint pair on
`EuclideanSpace ℂ (Fin 2)`. -/
lemma isAdjointPair_diagEuclidean2 (d : Fin 2 → ℂ) :
    IsAdjointPair ℂ
      (fun x : EuclideanSpace ℂ (Fin 2) ↦ WithLp.toLp 2 fun i ↦ d i * x.ofLp i)
      (fun y : EuclideanSpace ℂ (Fin 2) ↦ WithLp.toLp 2 fun i ↦ star (d i) * y.ofLp i) := by
  intro x y
  simp only [PiLp.inner_apply, RCLike.inner_apply', map_mul, Complex.star_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Diagonal adjointable operator `(x₀, x₁) ↦ (d 0 * x₀, d 1 * x₁)` on
`EuclideanSpace ℂ (Fin 2)`, constructed via `AdjointableMap.ofIsAdjointPair`. -/
@[expose] noncomputable def diagEuclidean2 (d : Fin 2 → ℂ) :
    AdjointableEnd ℂ (EuclideanSpace ℂ (Fin 2)) :=
  AdjointableMap.ofIsAdjointPair
    (fun x ↦ WithLp.toLp 2 fun i ↦ d i * x.ofLp i)
    (fun y ↦ WithLp.toLp 2 fun i ↦ star (d i) * y.ofLp i)
    (isAdjointPair_diagEuclidean2 d)

lemma diagEuclidean2_def (d : Fin 2 → ℂ) :
    diagEuclidean2 d = AdjointableMap.ofIsAdjointPair
      (fun x : EuclideanSpace ℂ (Fin 2) ↦ WithLp.toLp 2 fun i ↦ d i * x.ofLp i)
      (fun y : EuclideanSpace ℂ (Fin 2) ↦ WithLp.toLp 2 fun i ↦ star (d i) * y.ofLp i)
      (isAdjointPair_diagEuclidean2 d) := rfl

@[simp, grind =] lemma diagEuclidean2_apply (d : Fin 2 → ℂ) (x : EuclideanSpace ℂ (Fin 2))
    (i : Fin 2) : (diagEuclidean2 d x).ofLp i = d i * x.ofLp i := rfl

@[simp, grind =] lemma star_diagEuclidean2 (d : Fin 2 → ℂ) :
    star (diagEuclidean2 d) = diagEuclidean2 (fun i ↦ star (d i)) := by
  ext x : 1
  exact WithLp.ofLp_injective 2 (funext fun _ ↦ rfl)

@[simp, grind =] lemma diagEuclidean2_mul (d₁ d₂ : Fin 2 → ℂ) :
    diagEuclidean2 d₁ * diagEuclidean2 d₂ = diagEuclidean2 (fun i ↦ d₁ i * d₂ i) := by
  ext x : 1
  exact WithLp.ofLp_injective 2 (funext fun i ↦ mul_assoc (d₁ i) (d₂ i) (x.ofLp i)).symm

/-- Forward and backward coordinate shifts on `EuclideanSpace ℂ (Fin 2)` form an adjoint pair. -/
lemma isAdjointPair_shiftEuclidean2 :
    IsAdjointPair ℂ (fun x : EuclideanSpace ℂ (Fin 2) ↦ !₂[(0 : ℂ), x.ofLp 0])
      (fun y : EuclideanSpace ℂ (Fin 2) ↦ !₂[y.ofLp 1, (0 : ℂ)]) := by
  intro x y
  simp [PiLp.inner_apply, Fin.sum_univ_two]

/-- Nilpotent shift operator `(x₀, x₁) ↦ (0, x₀)` on `EuclideanSpace ℂ (Fin 2)` with adjoint
`(y₀, y₁) ↦ (y₁, 0)`. -/
@[expose] noncomputable def shiftEuclidean2 : AdjointableEnd ℂ (EuclideanSpace ℂ (Fin 2)) :=
  AdjointableMap.ofIsAdjointPair
    (fun x ↦ !₂[(0 : ℂ), x.ofLp 0]) (fun y ↦ !₂[y.ofLp 1, (0 : ℂ)]) isAdjointPair_shiftEuclidean2

lemma shiftEuclidean2_def :
    shiftEuclidean2 = AdjointableMap.ofIsAdjointPair
      (fun x : EuclideanSpace ℂ (Fin 2) ↦ !₂[(0 : ℂ), x.ofLp 0])
      (fun y : EuclideanSpace ℂ (Fin 2) ↦ !₂[y.ofLp 1, (0 : ℂ)])
      isAdjointPair_shiftEuclidean2 := rfl

@[simp, grind =] lemma shiftEuclidean2_apply (x : EuclideanSpace ℂ (Fin 2)) :
    shiftEuclidean2 x = !₂[(0 : ℂ), x.ofLp 0] := rfl

@[simp, grind =] lemma adjoint_shiftEuclidean2_apply (y : EuclideanSpace ℂ (Fin 2)) :
    shiftEuclidean2.adjoint y = !₂[y.ofLp 1, (0 : ℂ)] := rfl

lemma star_shiftEuclidean2_apply (y : EuclideanSpace ℂ (Fin 2)) :
    (star shiftEuclidean2) y = !₂[y.ofLp 1, (0 : ℂ)] := rfl

/-- Positive benchmark witness on `EuclideanSpace ℂ (Fin 2)`: the rank-one coordinate projection
`P = diagEuclidean2 ![1, 0]` satisfies `0 ≤ P`, `P ≠ 0`, `P ≠ 1`, preserves its nontrivial kernel
under `P ^ t` for every `0 < t : ℝ`, and refutes `ker (P ^ 0) = ker P` at `t = 0`. -/
theorem diagEuclidean2_proj_nonneg_and_rpow_kernel_sharp :
    let P := diagEuclidean2 ![1, 0]
    0 ≤ P ∧ P ≠ 0 ∧ P ≠ 1 ∧
      (∀ t : ℝ, 0 < t → (P ^ t) !₂[(0 : ℂ), 1] = 0 ∧ (P ^ t) !₂[(1 : ℂ), 0] ≠ 0) ∧
      (P ^ (0 : ℝ)) !₂[(0 : ℂ), 1] ≠ 0 := by
  intro P
  have hP_nonneg : 0 ≤ P := by
    rw [nonneg_iff_forall_inner_nonneg]
    intro x
    have hinner : ⟪P x, x⟫_ℂ = star (x.ofLp 0) * x.ofLp 0 := by
      simp [P, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
    rw [hinner]
    exact star_mul_self_nonneg (x.ofLp 0)
  have he0 : P !₂[(1 : ℂ), 0] ≠ 0 := by
    intro h0
    have := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v.ofLp 0) h0
    simp [P] at this
  have he1_zero : P !₂[(0 : ℂ), 1] = 0 := by
    refine WithLp.ofLp_injective 2 (funext fun i ↦ ?_)
    fin_cases i <;> simp [P]
  have he1_ne : (!₂[(0 : ℂ), 1] : EuclideanSpace ℂ (Fin 2)) ≠ 0 := by
    intro h0
    have := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v.ofLp 1) h0
    simp at this
  refine ⟨hP_nonneg, ?_, ?_, ?_, ?_⟩
  · intro h0
    exact he0 (by simp [h0])
  · intro h1
    apply he1_ne
    have := DFunLike.congr_fun h1 !₂[(0 : ℂ), 1]
    simpa [he1_zero] using this.symm
  · intro t ht
    exact ⟨(rpow_apply_eq_zero_iff hP_nonneg ht _).mpr he1_zero,
      mt (rpow_apply_eq_zero_iff hP_nonneg ht _).mp he0⟩
  · rw [CFC.rpow_zero P hP_nonneg, AdjointableMap.one_apply]
    exact he1_ne

/-- Negative and hypothesis-sharpness benchmark witness on `EuclideanSpace ℂ (Fin 2)`: the
indefinite involution `J = diagEuclidean2 ![1, -1]` is self-adjoint, satisfies `¬ 0 ≤ J`, and
has `CFC.sqrt J !₂[1, 0] = 0` while `J !₂[1, 0] ≠ 0`, showing `0 ≤ T` is essential in
`sqrt_apply_eq_zero_iff`. -/
theorem diagEuclidean2_indefinite_not_nonneg_and_sqrt_sharp :
    let J := diagEuclidean2 ![1, -1]
    IsSelfAdjoint J ∧ ¬ 0 ≤ J ∧ CFC.sqrt J !₂[(1 : ℂ), 0] = 0 ∧ J !₂[(1 : ℂ), 0] ≠ 0 := by
  intro J
  have hJ_sa : IsSelfAdjoint J := by
    rw [IsSelfAdjoint, star_diagEuclidean2]
    congr 1; funext i; fin_cases i <;> simp
  have hJ_not_nonneg : ¬ 0 ≤ J := by
    rw [nonneg_iff_forall_inner_nonneg]
    intro h
    have h1 := h !₂[(0 : ℂ), 1]
    have hinner : ⟪J !₂[(0 : ℂ), 1], !₂[(0 : ℂ), 1]⟫_ℂ = -1 := by
      simp [J, PiLp.inner_apply, Fin.sum_univ_two]
    rw [hinner] at h1
    have hre : (0 : ℝ) ≤ (-1 : ℂ).re := (Complex.nonneg_iff.mp h1).1
    norm_num at hre
  refine ⟨hJ_sa, hJ_not_nonneg, ?_, ?_⟩
  · rw [CFC.sqrt_of_not_nonneg hJ_not_nonneg, AdjointableMap.zero_apply]
  · intro h0
    have := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v.ofLp 0) h0
    simp [J] at this

/-- Non-normal nilpotent benchmark witness on `EuclideanSpace ℂ (Fin 2)`: `shiftEuclidean2` is not
self-adjoint and satisfies `CFC.abs shiftEuclidean2 ≠ CFC.abs (star shiftEuclidean2)` while
`CFC.abs shiftEuclidean2 !₂[1, 0] ≠ 0` and `CFC.abs shiftEuclidean2 !₂[0, 1] = 0`. -/
theorem shiftEuclidean2_not_isSelfAdjoint_and_abs_ne_abs_star :
    ¬ IsSelfAdjoint shiftEuclidean2 ∧
      CFC.abs shiftEuclidean2 ≠ CFC.abs (star shiftEuclidean2) ∧
      CFC.abs shiftEuclidean2 !₂[(1 : ℂ), 0] ≠ 0 ∧
      CFC.abs shiftEuclidean2 !₂[(0 : ℂ), 1] = 0 := by
  have he0_ne : shiftEuclidean2 !₂[(1 : ℂ), 0] ≠ 0 := by
    intro h0
    have := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v.ofLp 1) h0
    simp at this
  have he1_zero : shiftEuclidean2 !₂[(0 : ℂ), 1] = 0 := by
    refine WithLp.ofLp_injective 2 (funext fun i ↦ ?_)
    fin_cases i <;> simp
  have hstar_e0_zero : (star shiftEuclidean2) !₂[(1 : ℂ), 0] = 0 := by
    rw [star_shiftEuclidean2_apply]
    refine WithLp.ofLp_injective 2 (funext fun i ↦ ?_)
    fin_cases i <;> simp
  refine ⟨?_, ?_, ?_, (abs_apply_eq_zero_iff shiftEuclidean2 _).mpr he1_zero⟩
  · intro hsa
    apply he0_ne
    rw [← hsa.star_eq]
    exact hstar_e0_zero
  · intro habs
    apply he0_ne
    rw [← abs_apply_eq_zero_iff shiftEuclidean2, habs, abs_apply_eq_zero_iff (star shiftEuclidean2)]
    exact hstar_e0_zero
  · exact mt (abs_apply_eq_zero_iff shiftEuclidean2 _).mp he0_ne

end Benchmarks

end AdjointableEnd
end PaperLib.CStarModule
