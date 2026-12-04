module

public import PaperLib.NumberTheory.ModularForms.RankinSelbergContinuation
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import TauCeti.NumberTheory.ModularForms.CharacterDecomp

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.NumberTheory.ModularForms.Discriminant
import TauCeti.Analysis.Complex.UpperHalfPlane.IdealRegion
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Translation
import TauCeti.Analysis.MellinTransform

/-!
# Rankin–Selberg Dirichlet-Series Unfolding and Entire Regularized Continuation

Under standard Lean axioms, this module proves the Rankin–Selberg Dirichlet-series unfolding
$R_f(s) = L(2 s, \mathbf{1}_N)\,D_f(s)$ on $\mathrm{Re}(s) > 1$ and constructs the entire
regularized continuation $(s - 1) R_f(s)$ on $\mathbb{C}$ for $f \in S_k(\Gamma_1(N), \chi)$
(Rankin 1939, Selberg 1940, Shimura 1975).

## Main declarations

* `ModularForm.rankinSelbergContinuation_eq_LFunction_mul_normSqCoeffLSeries`,
  `ModularForm.entireRankinSelbergReg`, `ModularForm.entireRankinSelbergReg_def`,
  `ModularForm.entireRankinSelbergReg_zero_cuspForm`,
  `ModularForm.differentiable_entireRankinSelbergReg`,
  `ModularForm.entireRankinSelbergReg_eq_sub_one_mul`,
  `ModularForm.exists_cuspForm_entireRankinSelbergReg_one_ne_zero`.

## Implementation notes
None.
-/
public section
noncomputable section

open Complex CongruenceSubgroup Filter MeasureTheory Set UpperHalfPlane
open Matrix.SpecialLinearGroup Matrix.ProjectiveSpecialLinearGroup PaperLib.ModularForm
open scoped MatrixGroups ModularForm NNReal ENNReal Pointwise Real Topology

namespace ModularForm

/-! ### 1. Rankin–Selberg Unfolding on $\mathrm{Re}(s) > 1$ -/
section Unfolding

private def natScaleH (M : ℕ) (hM : 0 < M) (w : ℍ) : ℍ :=
  ⟨(M : ℂ) * (w : ℂ), by simpa [mul_im] using mul_pos (Nat.cast_pos.mpr hM) w.im_pos⟩
private lemma natScaleH_im (M : ℕ) (hM : 0 < M) (w : ℍ) :
    (natScaleH M hM w).im = (M : ℝ) * w.im := by simp [natScaleH, ← UpperHalfPlane.coe_im]
private lemma natScaleH_coe (M : ℕ) (hM : 0 < M) (w : ℍ) :
    ((natScaleH M hM w : ℍ) : ℂ) = (M : ℂ) * (w : ℂ) := rfl
private lemma latticeTheta_term_eq (α : ℝ) (z : ℍ) (p : ℤ × ℤ) :
    Real.exp (-Real.pi * α * (‖(p.1 : ℂ) * (z : ℂ) + (p.2 : ℂ)‖ ^ 2 / z.im)) =
      Real.exp (-Real.pi * α * Complex.normSq ((p.1 : ℂ) * (z : ℂ) + (p.2 : ℂ)) / z.im) := by
  rw [← Complex.normSq_eq_norm_sq, mul_div_assoc']
private lemma normSq_zmod_unit_char {N : ℕ} [NeZero N] (χ : (ZMod N)ˣ →* ℂˣ) (u : (ZMod N)ˣ) :
    Complex.normSq (χ u : ℂ) = 1 := by
  have hpow : (χ u) ^ Fintype.card (ZMod N)ˣ = 1 := by rw [← map_pow, pow_card_eq_one, map_one]
  have hnp : ‖(χ u : ℂ)‖ ^ Fintype.card (ZMod N)ˣ = 1 := by
    rw [← norm_pow, ← Units.val_pow_eq_pow_val, hpow, Units.val_one, norm_one]
  rw [Complex.normSq_eq_norm_sq,
    (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_ne_zero).mp hnp, one_pow]
private lemma petersson_self_gamma0_smul {N : ℕ} [NeZero N] {k : ℤ} {χ : (ZMod N)ˣ →* ℂˣ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) (hfχ : f ∈ TauCeti.cuspFormCharSpace (N := N) k χ)
    {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) (w : ℍ) :
    Complex.normSq (f (γ • w)) * (γ • w).im ^ k = Complex.normSq (f w) * w.im ^ k := by
  let g : ↥(Gamma0 N) := ⟨γ, hγ⟩
  have hslash := (TauCeti.mem_cuspFormCharSpace_iff_nebentypus k χ f).mp hfχ g
  change ⇑f ∣[k] γ = _ at hslash
  have hpet := petersson_slash_SL k (⇑f) (⇑f) γ w
  rw [hslash, petersson_self_eq_ofReal, petersson_self_eq_ofReal] at hpet
  simpa [Pi.smul_apply, smul_eq_mul, Complex.normSq_mul,
    normSq_zmod_unit_char χ ((Gamma0Map N).toHomUnits g)] using (Complex.ofReal_injective hpet).symm
private lemma sl2_neg_mul (A B : SL(2, ℤ)) : (-A) * B = -(A * B) := Subtype.ext (Matrix.ext
  fun i j ↦ by simp [Matrix.mul_apply, Fin.sum_univ_two])
private lemma sl2_mul_neg (A B : SL(2, ℤ)) : A * (-B) = -(A * B) := Subtype.ext (Matrix.ext
  fun i j ↦ by simp [Matrix.mul_apply, Fin.sum_univ_two])
private lemma sl2_neg_inv (A : SL(2, ℤ)) : (-A)⁻¹ = -A⁻¹ :=
  inv_eq_of_mul_eq_one_right (by rw [sl2_neg_mul, sl2_mul_neg, neg_neg, mul_inv_cancel])
private lemma sl2_mul_entry (A B : SL(2, ℤ)) (i j : Fin 2) :
    (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j := by
  change ((A : Matrix (Fin 2) (Fin 2) ℤ) * (B : Matrix (Fin 2) (Fin 2) ℤ)) i j = _
  simp [Matrix.mul_apply, Fin.sum_univ_two]
private def G0Proj (N : ℕ) : Subgroup PSL(2, ℤ) :=
  (Gamma0 N).map (QuotientGroup.mk' (Subgroup.center SL(2, ℤ)))
private def mkG0Proj {N : ℕ} (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 N) : G0Proj N :=
  ⟨QuotientGroup.mk γ, Subgroup.mem_map.mpr ⟨γ, hγ, rfl⟩⟩
private def T_G0Proj (N : ℕ) : G0Proj N :=
  mkG0Proj ModularGroup.T (by simp [Gamma0_mem, ModularGroup.coe_T])
private def HInftyProj (N : ℕ) : Subgroup (G0Proj N) := Subgroup.zpowers (T_G0Proj N)
private lemma T_G0Proj_zpow_smul (N : ℕ) (n : ℤ) (w : ℍ) :
    ((((T_G0Proj N) ^ n : G0Proj N) : PSL(2, ℤ)) • w) = (n : ℝ) +ᵥ w := by
  have hcoe : (((T_G0Proj N) ^ n : G0Proj N) : PSL(2, ℤ)) =
      (QuotientGroup.mk (ModularGroup.T ^ n) : PSL(2, ℤ)) := by
    rw [Subgroup.coe_zpow, T_G0Proj, mkG0Proj, ← QuotientGroup.mk_zpow]
  rw [hcoe, ← UpperHalfPlane.psl2zToPSL2R_smul, psl2zToPSL2R_mk,
    TauCeti.UpperHalfPlane.sl2zToPSL2R_T_zpow, TauCeti.UpperHalfPlane.upperRightHom_smul]
private def openUnitStrip : Set ℍ := {w : ℍ | 0 < w.re ∧ w.re < 1}
private lemma measurableSet_openUnitStrip : MeasurableSet openUnitStrip :=
  (isOpen_lt continuous_const UpperHalfPlane.continuous_re).inter
    (isOpen_lt UpperHalfPlane.continuous_re continuous_const) |>.measurableSet
private lemma isFundamentalDomain_openUnitStrip (N : ℕ) :
    IsFundamentalDomain (HInftyProj N) openUnitStrip (volume : Measure ℍ) := by
  refine ⟨measurableSet_openUnitStrip.nullMeasurableSet, ?_, ?_⟩
  · have hnull : (volume : Measure ℍ) (⋃ m : ℤ, {w : ℍ | w.re = (m : ℝ)}) = 0 :=
      measure_iUnion_null fun m ↦ TauCeti.UpperHalfPlane.volume_setOf_re_eq (m : ℝ)
    filter_upwards [compl_mem_ae_iff.mpr hnull] with w hw
    let n : ℤ := -Int.floor w.re
    refine ⟨⟨(T_G0Proj N) ^ n, Subgroup.zpow_mem_zpowers _ n⟩, ?_⟩
    change (((T_G0Proj N) ^ n : G0Proj N) : PSL(2, ℤ)) • w ∈ openUnitStrip
    rw [T_G0Proj_zpow_smul]
    have hlo : (Int.floor w.re : ℝ) < w.re := lt_of_le_of_ne (Int.floor_le w.re)
      (fun heq ↦ hw (Set.mem_iUnion.mpr ⟨Int.floor w.re, heq.symm⟩))
    have hhi : w.re < (Int.floor w.re : ℝ) + 1 := Int.lt_floor_add_one w.re
    simp only [openUnitStrip, Set.mem_ofPred_eq, UpperHalfPlane.vadd_re, n, Int.cast_neg]
    exact ⟨by linarith, by linarith⟩
  · intro g₁ g₂ hne
    obtain ⟨n₁, hn₁⟩ := Subgroup.mem_zpowers_iff.mp g₁.2
    obtain ⟨n₂, hn₂⟩ := Subgroup.mem_zpowers_iff.mp g₂.2
    have hnne : n₁ ≠ n₂ := fun h ↦ hne (Subtype.ext (by rw [← hn₁, ← hn₂, h]))
    refine Disjoint.aedisjoint (Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_)
    obtain ⟨w₁, ⟨hw₁0, hw₁1⟩, rfl⟩ := hz₁
    obtain ⟨w₂, ⟨hw₂0, hw₂1⟩, heq⟩ := hz₂
    change (((g₂ : G0Proj N) : PSL(2, ℤ)) • w₂) = (((g₁ : G0Proj N) : PSL(2, ℤ)) • w₁) at heq
    rw [← hn₂, T_G0Proj_zpow_smul, ← hn₁, T_G0Proj_zpow_smul] at heq
    have hre := congrArg UpperHalfPlane.re heq
    simp only [UpperHalfPlane.vadd_re] at hre
    have hdiff : |(n₁ : ℝ) - (n₂ : ℝ)| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hint : (1 : ℝ) ≤ |(n₁ : ℝ) - (n₂ : ℝ)| := mod_cast Int.one_le_abs (sub_ne_zero.mpr hnne)
    linarith
private def gamma0Domain (N : ℕ) : Set ℍ :=
  ⋃ q : SL(2, ℤ) ⧸ (Gamma0 N).withCenter, ((q.out : SL(2, ℤ)))⁻¹ • (ModularGroup.fdo : Set ℍ)
private lemma measurableSet_gamma0Domain (N : ℕ) : MeasurableSet (gamma0Domain N) :=
  MeasurableSet.iUnion fun q ↦ (ModularGroup.isOpen_smul_fdo (q.out)⁻¹).measurableSet
private lemma pairwise_disjoint_gamma0Domain_pieces (N : ℕ) :
    Pairwise fun q₁ q₂ : SL(2, ℤ) ⧸ (Gamma0 N).withCenter ↦
      Disjoint (((q₁.out : SL(2, ℤ)))⁻¹ • (ModularGroup.fdo : Set ℍ))
        (((q₂.out : SL(2, ℤ)))⁻¹ • (ModularGroup.fdo : Set ℍ)) := by
  intro q₁ q₂ hne
  refine ModularGroup.disjoint_smul_fdo (fun h ↦ hne ?_) (fun h ↦ hne ?_)
  · rw [inv_inv] at h
    rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂, mul_inv_eq_one.mp h]
  · rw [inv_inv] at h
    have hq : q₁.out = -q₂.out := by
      calc q₁.out = q₁.out * (q₂.out)⁻¹ * q₂.out := by group
        _ = (-1 : SL(2, ℤ)) * q₂.out := by rw [h]
        _ = -q₂.out := by rw [sl2_neg_mul, one_mul]
    have hmem : (q₁.out)⁻¹ * q₂.out ∈ (Gamma0 N).withCenter := by
      rw [hq, sl2_neg_inv, sl2_neg_mul, inv_mul_cancel]
      exact Subgroup.mem_withCenter_iff_exists_eq_or_eq_neg.mpr ⟨1, (Gamma0 N).one_mem, Or.inr rfl⟩
    exact (Quotient.out_eq q₁).symm.trans ((QuotientGroup.eq.mpr hmem).trans (Quotient.out_eq q₂))
private lemma divPos {N d : ℕ} [NeZero N] (hd : d ∈ N.divisors) : 0 < N / d :=
  Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) (Nat.dvd_of_mem_divisors hd))
    (Nat.pos_of_mem_divisors hd)
private def moebiusThetaKernel (N : ℕ) [NeZero N] (t : ℝ) (w : ℍ) : ℝ :=
  ∑ d ∈ N.divisors.attach, (ArithmeticFunction.moebius d.1 : ℝ) *
    (Real.latticeTheta ((d.1 : ℝ) * t) (natScaleH (N / d.1) (divPos d.2) w) - 1)
private lemma latticeTheta_sub_one_eq_tsum_ite {α : ℝ} (hα : 0 < α) (z : ℍ) :
    Real.latticeTheta α z - 1 = ∑' p : ℤ × ℤ, if p = 0 then 0
      else Real.exp (-Real.pi * α * Complex.normSq ((p.1 : ℂ) * (z : ℂ) + (p.2 : ℂ)) / z.im) := by
  have hsum := (Real.summable_latticeTheta_term hα z).congr (latticeTheta_term_eq α z)
  let g : ℤ × ℤ → ℝ := fun p ↦ if p = 0 then 0
    else Real.exp (-Real.pi * α * Complex.normSq ((p.1 : ℂ) * (z : ℂ) + (p.2 : ℂ)) / z.im)
  have hg_sum : Summable g := Summable.of_nonneg_of_le
    (fun _ ↦ ite_nonneg le_rfl (Real.exp_pos _).le) (fun p ↦ by
      rcases eq_or_ne p 0 with rfl | hp
      · simp [g]
      · simp [g, hp]) hsum
  have hsplit : Real.latticeTheta α z = 1 + ∑' p : ℤ × ℤ, g p := by
    rw [Real.latticeTheta_def]
    simp_rw [latticeTheta_term_eq α z]
    have hcongr : (fun p : ℤ × ℤ ↦
        Real.exp (-Real.pi * α * Complex.normSq ((p.1 : ℂ) * (z : ℂ) + (p.2 : ℂ)) / z.im)) =
      fun p : ℤ × ℤ ↦ (if p = 0 then (1 : ℝ) else 0) + g p := funext fun p ↦ by
      rcases eq_or_ne p 0 with rfl | hp
      · simp [g]
      · simp [g, hp]
    rw [hcongr, (hasSum_ite_eq (0 : ℤ × ℤ) (1 : ℝ)).summable.tsum_add hg_sum, tsum_ite_eq]
  linarith

private lemma divisor_theta_sub_one_eq_tsum {N : ℕ} [NeZero N] {d : ℕ} (hd : d ∈ N.divisors)
    {t : ℝ} (ht : 0 < t) (w : ℍ) :
    Real.latticeTheta ((d : ℝ) * t) (natScaleH (N / d) (divPos hd) w) - 1 =
      ∑' p : ℤ × ℤ, if p = 0 then 0 else if (d : ℤ) ∣ p.2 then
        Real.exp (-Real.pi * t *
          Complex.normSq ((p.1 : ℂ) * (N : ℂ) * (w : ℂ) + (p.2 : ℂ)) / ((N : ℝ) * w.im))
        else 0 := by
  have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
  have hd_dvd : d ∣ N := Nat.dvd_of_mem_divisors hd
  have hdZ_ne : (d : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hd_pos.ne'
  rw [latticeTheta_sub_one_eq_tsum_ite (mul_pos (Nat.cast_pos.mpr hd_pos) ht) _]
  let emb : ℤ × ℤ → ℤ × ℤ := fun q ↦ (q.1, (d : ℤ) * q.2)
  have hemb : Function.Injective emb := fun q₁ q₂ h ↦
    Prod.ext (Prod.mk.inj h).1 (mul_left_cancel₀ hdZ_ne (Prod.mk.inj h).2)
  let H : ℤ × ℤ → ℝ := fun p ↦ if p = 0 then 0 else if (d : ℤ) ∣ p.2 then
    Real.exp (-Real.pi * t *
      Complex.normSq ((p.1 : ℂ) * (N : ℂ) * (w : ℂ) + (p.2 : ℂ)) / ((N : ℝ) * w.im)) else 0
  have hcomp : (fun q : ℤ × ℤ ↦ if q = 0 then 0
      else Real.exp (-Real.pi * ((d : ℝ) * t) *
        Complex.normSq ((q.1 : ℂ) * (natScaleH (N / d) (divPos hd) w : ℂ) + (q.2 : ℂ)) /
        (natScaleH (N / d) (divPos hd) w).im)) = H ∘ emb := funext fun q ↦ by
    simp only [Function.comp_apply, H]
    rcases eq_or_ne q 0 with rfl | hq
    · simp [emb]
    · have he0 : emb q ≠ 0 := fun h0 ↦ hq <| Prod.ext (Prod.mk.inj h0).1
        ((mul_eq_zero.mp (Prod.mk.inj h0).2).resolve_left hdZ_ne)
      simp only [hq, he0, ↓reduceIte, emb, dvd_mul_right]
      congr 1
      have hNd_nat : N / d * d = N := Nat.div_mul_cancel hd_dvd
      have hNd_real : ((N / d : ℕ) : ℝ) * (d : ℝ) = (N : ℝ) := mod_cast hNd_nat
      have hNd_c : ((N / d : ℕ) : ℂ) * (d : ℂ) = (N : ℂ) := mod_cast hNd_nat
      have hlin : (d : ℂ) * ((q.1 : ℂ) * (natScaleH (N / d) (divPos hd) w : ℂ) + (q.2 : ℂ)) =
          (q.1 : ℂ) * (N : ℂ) * (w : ℂ) + (((d : ℤ) * q.2 : ℤ) : ℂ) := by
        rw [natScaleH_coe]
        push_cast
        linear_combination (q.1 : ℂ) * (w : ℂ) * hNd_c
      have hnsq : (d : ℝ) ^ 2 *
          Complex.normSq ((q.1 : ℂ) * (natScaleH (N / d) (divPos hd) w : ℂ) + (q.2 : ℂ)) =
          Complex.normSq ((q.1 : ℂ) * (N : ℂ) * (w : ℂ) + (((d : ℤ) * q.2 : ℤ) : ℂ)) := by
        simpa [Complex.normSq_mul, Complex.normSq_natCast, sq] using congrArg Complex.normSq hlin
      rw [natScaleH_im, ← hNd_real, ← hnsq]
      field_simp [Nat.cast_ne_zero.mpr hd_pos.ne', Nat.cast_ne_zero.mpr (divPos hd).ne',
        w.im_ne_zero]
  rw [hcomp]
  refine Function.Injective.tsum_eq hemb fun p hp ↦ ?_
  rw [Function.mem_support] at hp
  have hp0 : p ≠ 0 := fun h0 ↦ hp (by simp [H, h0])
  have hdvd2 : (d : ℤ) ∣ p.2 := by
    by_contra hnd
    exact hp (by simp [H, hp0, hnd])
  obtain ⟨n, hn⟩ := hdvd2
  exact ⟨(p.1, n), Prod.ext rfl hn.symm⟩
private lemma sum_divisors_moebius_dvd_int {N : ℕ} [NeZero N] (r : ℤ) :
    (∑ d ∈ N.divisors, if (d : ℤ) ∣ r then (ArithmeticFunction.moebius d : ℝ) else 0) =
      if Nat.Coprime r.natAbs N then 1 else 0 := by
  let g : ℕ := Nat.gcd r.natAbs N
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right r.natAbs (NeZero.pos N)
  have hsub : g.divisors ⊆ N.divisors :=
    Nat.divisors_subset_of_dvd (NeZero.ne N) (Nat.gcd_dvd_right r.natAbs N)
  have hsum_eq : (∑ d ∈ N.divisors, if (d : ℤ) ∣ r then (ArithmeticFunction.moebius d : ℝ) else 0) =
      ∑ d ∈ g.divisors, (ArithmeticFunction.moebius d : ℝ) := by
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun d hd ↦ ?_
      simp [Int.natCast_dvd.mpr ((Nat.dvd_of_mem_divisors hd).trans (Nat.gcd_dvd_left r.natAbs N))]
    · intro d hd hnot
      simp [show ¬ (d : ℤ) ∣ r from fun hdr ↦ hnot (Nat.mem_divisors.mpr
        ⟨Nat.dvd_gcd (Int.natCast_dvd.mp hdr) (Nat.dvd_of_mem_divisors hd), hg_pos.ne'⟩)]
  rw [hsum_eq]
  have hmoeb : (∑ d ∈ g.divisors, ArithmeticFunction.moebius d) = if g = 1 then 1 else 0 := by
    rw [← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta,
      ArithmeticFunction.one_apply]
  have hcast := congrArg (Int.cast (R := ℝ)) hmoeb
  push_cast at hcast
  rw [hcast]
private lemma moebiusThetaKernel_eq_tsum_coprime {N : ℕ} [NeZero N] {t : ℝ} (ht : 0 < t) (w : ℍ) :
    moebiusThetaKernel N t w =
      ∑' p : {p : ℤ × ℤ // p ≠ 0 ∧ Nat.Coprime p.2.natAbs N},
        Real.exp (-Real.pi * t *
          Complex.normSq ((p.1.1 : ℂ) * (N : ℂ) * (w : ℂ) + (p.1.2 : ℂ)) / ((N : ℝ) * w.im)) := by
  unfold moebiusThetaKernel
  let base : ℤ × ℤ → ℝ := fun p ↦ Real.exp (-Real.pi * t *
    Complex.normSq ((p.1 : ℂ) * (N : ℂ) * (w : ℂ) + (p.2 : ℂ)) / ((N : ℝ) * w.im))
  have hbase_sum : Summable base :=
    (Real.summable_latticeTheta_term ht (natScaleH N (NeZero.pos N) w)).congr fun p ↦ by
      rw [latticeTheta_term_eq, natScaleH_coe, natScaleH_im, ← mul_assoc]
  have hd_sum : ∀ d ∈ N.divisors.attach, Summable fun p : ℤ × ℤ ↦
      (ArithmeticFunction.moebius (d : {x // x ∈ N.divisors}).1 : ℝ) *
        (if p = 0 then 0 else if ((d : {x // x ∈ N.divisors}).1 : ℤ) ∣ p.2 then base p else 0) :=
    fun d _ ↦ Summable.mul_left _ (Summable.of_nonneg_of_le
      (fun _ ↦ ite_nonneg le_rfl (ite_nonneg (Real.exp_pos _).le le_rfl)) (fun p ↦ by
        rcases eq_or_ne p 0 with rfl | hp
        · simp [base]
        · by_cases hdvd : (d.1 : ℤ) ∣ p.2
          · simp [hp, hdvd]
          · simp [hp, hdvd, base, (Real.exp_pos _).le]) hbase_sum)
  have hrw : ∀ d ∈ N.divisors.attach,
      (ArithmeticFunction.moebius (d : {x // x ∈ N.divisors}).1 : ℝ) *
        (Real.latticeTheta ((d.1 : ℝ) * t) (natScaleH (N / d.1) (divPos d.2) w) - 1) =
      ∑' p : ℤ × ℤ, (ArithmeticFunction.moebius d.1 : ℝ) *
        (if p = 0 then 0 else if (d.1 : ℤ) ∣ p.2 then base p else 0) := fun d _ ↦ by
    rw [divisor_theta_sub_one_eq_tsum d.2 ht w, ← tsum_mul_left]
  rw [Finset.sum_congr rfl hrw, ← Summable.tsum_finsetSum hd_sum]
  refine (tsum_congr fun p ↦ ?_).trans
    (tsum_subtype {p : ℤ × ℤ | p ≠ 0 ∧ Nat.Coprime p.2.natAbs N} base).symm
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  rcases eq_or_ne p 0 with rfl | hp0
  · simp
  · rw [Finset.sum_attach N.divisors fun d ↦ (ArithmeticFunction.moebius d : ℝ) *
      (if p = 0 then 0 else if (d : ℤ) ∣ p.2 then base p else 0),
      show (∑ d ∈ N.divisors, (ArithmeticFunction.moebius d : ℝ) *
          (if p = 0 then 0 else if (d : ℤ) ∣ p.2 then base p else 0)) =
        (∑ d ∈ N.divisors, if (d : ℤ) ∣ p.2 then (ArithmeticFunction.moebius d : ℝ) else 0) *
          base p by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        by_cases hdvd : (d : ℤ) ∣ p.2
        · simp [hp0, hdvd]
        · simp [hp0, hdvd],
      sum_divisors_moebius_dvd_int p.2]
    simp [hp0]
private lemma sl2_inv_entries (A : SL(2, ℤ)) :
    (A⁻¹ : SL(2, ℤ)) 0 0 = A 1 1 ∧ (A⁻¹ : SL(2, ℤ)) 0 1 = -A 0 1 ∧
      (A⁻¹ : SL(2, ℤ)) 1 0 = -A 1 0 ∧ (A⁻¹ : SL(2, ℤ)) 1 1 = A 0 0 := by
  let B : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![A 1 1, -A 0 1], ![-A 1 0, A 0 0]]
  have hdet := Matrix.SpecialLinearGroup.fin_two_mul_sub_mul_eq_one A
  have hmul : (A : Matrix (Fin 2) (Fin 2) ℤ) * B = 1 := Matrix.ext fun i j ↦ by
    fin_cases i
    · fin_cases j
      · simp [B, Matrix.mul_apply, Fin.sum_univ_two]
        linear_combination hdet
      · simp [B, Matrix.mul_apply, Fin.sum_univ_two]
        ring
    · fin_cases j
      · simp [B, Matrix.mul_apply, Fin.sum_univ_two]
        ring
      · simp [B, Matrix.mul_apply, Fin.sum_univ_two]
        linear_combination hdet
  have hBdet : B.det = 1 := by
    simp only [B, Matrix.det_fin_two_of]
    linear_combination hdet
  rw [show A⁻¹ = (⟨B, hBdet⟩ : SL(2, ℤ)) from inv_eq_of_mul_eq_one_right (Subtype.ext hmul)]
  exact ⟨rfl, rfl, rfl, rfl⟩
private lemma T_zpow_mul_row_one (m : ℤ) (X : SL(2, ℤ)) :
    (ModularGroup.T ^ m * X) 1 0 = X 1 0 ∧ (ModularGroup.T ^ m * X) 1 1 = X 1 1 := by
  have h10 : (ModularGroup.T ^ m) 1 0 = 0 := by simp [ModularGroup.coe_T_zpow]
  have h11 : (ModularGroup.T ^ m) 1 1 = 1 := by simp [ModularGroup.coe_T_zpow]
  rw [sl2_mul_entry, sl2_mul_entry, h10, h11]
  omega
private lemma eq_T_zpow_of_row_one {M : SL(2, ℤ)} (h10 : M 1 0 = 0) (h11 : M 1 1 = 1) :
    M = ModularGroup.T ^ (M 0 1) := by
  have hdet := Matrix.SpecialLinearGroup.fin_two_mul_sub_mul_eq_one M
  rw [h10, h11, mul_one, mul_zero, sub_zero] at hdet
  ext i j
  fin_cases i
  · fin_cases j
    · simp [ModularGroup.coe_T_zpow, hdet]
    · simp [ModularGroup.coe_T_zpow]
  · fin_cases j
    · simp [ModularGroup.coe_T_zpow, h10]
    · simp [ModularGroup.coe_T_zpow, h11]
private lemma mul_eq_T_zpow_of_inv_row_eq {X Z : SL(2, ℤ)}
    (hc : X 1 0 = Z⁻¹ 1 0) (hd : X 1 1 = Z⁻¹ 1 1) : X * Z = ModularGroup.T ^ ((X * Z) 0 1) := by
  obtain ⟨h00, h01, h10, h11⟩ := sl2_inv_entries Z⁻¹
  have hZ : Z = (Z⁻¹)⁻¹ := (inv_inv Z).symm
  have hdet := Matrix.SpecialLinearGroup.fin_two_mul_sub_mul_eq_one Z⁻¹
  refine eq_T_zpow_of_row_one ?_ ?_
  · rw [hZ, sl2_mul_entry, h00, h10, hc, hd]
    ring
  · rw [hZ, sl2_mul_entry, h01, h11, hc, hd]
    linear_combination hdet
private lemma quotient_HInftyProj_eq_iff_inv_row {N : ℕ} {γ₁ γ₂ : SL(2, ℤ)}
    (hγ₁ : γ₁ ∈ Gamma0 N) (hγ₂ : γ₂ ∈ Gamma0 N) :
    (QuotientGroup.mk (mkG0Proj γ₁ hγ₁) : G0Proj N ⧸ HInftyProj N) =
      QuotientGroup.mk (mkG0Proj γ₂ hγ₂) ↔
    (γ₁⁻¹ 1 0 = γ₂⁻¹ 1 0 ∧ γ₁⁻¹ 1 1 = γ₂⁻¹ 1 1) ∨
      (γ₁⁻¹ 1 0 = -γ₂⁻¹ 1 0 ∧ γ₁⁻¹ 1 1 = -γ₂⁻¹ 1 1) := by
  rw [QuotientGroup.eq, HInftyProj, Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨n, hn⟩
    have hval : (QuotientGroup.mk (γ₁⁻¹ * γ₂) : PSL(2, ℤ)) =
        QuotientGroup.mk (ModularGroup.T ^ n) := by
      have h1 := congrArg Subtype.val hn.symm
      rwa [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_zpow, T_G0Proj, mkG0Proj, mkG0Proj,
        mkG0Proj, ← QuotientGroup.mk_zpow, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul] at h1
    rcases Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mp
      (QuotientGroup.eq.mp hval) with h1 | hneg
    · have h3 : ModularGroup.T ^ n = γ₁⁻¹ * γ₂ := (eq_of_inv_mul_eq_one h1).symm
      have heq : γ₂⁻¹ = ModularGroup.T ^ (-n) * γ₁⁻¹ := by
        calc γ₂⁻¹ = (γ₁⁻¹ * γ₂)⁻¹ * γ₁⁻¹ := by group
          _ = ModularGroup.T ^ (-n) * γ₁⁻¹ := by rw [← h3, zpow_neg]
      have hrow := T_zpow_mul_row_one (-n) γ₁⁻¹
      exact Or.inl ⟨((congrArg (fun M : SL(2, ℤ) ↦ M 1 0) heq).trans hrow.1).symm,
        ((congrArg (fun M : SL(2, ℤ) ↦ M 1 1) heq).trans hrow.2).symm⟩
    · have h3 : -(γ₁⁻¹ * γ₂) = ModularGroup.T ^ n := by
        have hmul := (congrArg (γ₁⁻¹ * γ₂ * ·) hneg).symm
        rwa [← mul_assoc, mul_inv_cancel, one_mul, sl2_mul_neg, mul_one] at hmul
      have h4 : (γ₁⁻¹ * γ₂)⁻¹ = -(ModularGroup.T ^ (-n)) := by
        have hinv := congrArg Inv.inv h3
        rw [sl2_neg_inv, ← zpow_neg] at hinv
        exact neg_eq_iff_eq_neg.mp hinv
      have heq : γ₂⁻¹ = -(ModularGroup.T ^ (-n) * γ₁⁻¹) := by
        calc γ₂⁻¹ = (γ₁⁻¹ * γ₂)⁻¹ * γ₁⁻¹ := by group
          _ = -(ModularGroup.T ^ (-n) * γ₁⁻¹) := by rw [h4, sl2_neg_mul]
      have hrow := T_zpow_mul_row_one (-n) γ₁⁻¹
      have hc0 := (congrArg (fun M : SL(2, ℤ) ↦ M 1 0) heq).trans (congrArg Neg.neg hrow.1)
      have hd0 := (congrArg (fun M : SL(2, ℤ) ↦ M 1 1) heq).trans (congrArg Neg.neg hrow.2)
      exact Or.inr ⟨by omega, by omega⟩
  · rintro (⟨hc, hd⟩ | ⟨hc, hd⟩)
    · have hMT := mul_eq_T_zpow_of_inv_row_eq hc hd
      refine ⟨(γ₁⁻¹ * γ₂) 0 1, Subtype.ext ?_⟩
      rw [Subgroup.coe_zpow, T_G0Proj, mkG0Proj, ← QuotientGroup.mk_zpow, ← hMT]
      simp [mkG0Proj, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
    · let Y : SL(2, ℤ) := -γ₂
      have hY_inv : Y⁻¹ = -γ₂⁻¹ := sl2_neg_inv γ₂
      have hMT := mul_eq_T_zpow_of_inv_row_eq (X := γ₁⁻¹) (Z := Y)
        (hc.trans (congrArg (fun M : SL(2, ℤ) ↦ M 1 0) hY_inv.symm))
        (hd.trans (congrArg (fun M : SL(2, ℤ) ↦ M 1 1) hY_inv.symm))
      refine ⟨(γ₁⁻¹ * Y) 0 1, Subtype.ext ?_⟩
      rw [Subgroup.coe_zpow, T_G0Proj, mkG0Proj, ← QuotientGroup.mk_zpow, ← hMT]
      simp [mkG0Proj, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
        show (QuotientGroup.mk Y : PSL(2, ℤ)) = QuotientGroup.mk γ₂ from mk_neg γ₂]
private def sl2BezoutGamma0 {N : ℕ} (m r : ℤ)
    (hcop_mr : Nat.Coprime m.natAbs r.natAbs) (hcop_rN : Nat.Coprime r.natAbs N) : SL(2, ℤ) := by
  let c₀ : ℤ := m * (N : ℤ)
  have hcop : Nat.Coprime c₀.natAbs r.natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.Coprime.mul_left hcop_mr hcop_rN.symm
  have hgcd : (Int.gcd c₀ r : ℤ) = 1 := mod_cast (show Nat.gcd c₀.natAbs r.natAbs = 1 from hcop)
  refine ⟨Matrix.of ![![Int.gcdB c₀ r, -Int.gcdA c₀ r], ![c₀, r]], ?_⟩
  simp only [Matrix.det_fin_two_of]
  linear_combination (Int.gcd_eq_gcd_ab c₀ r).symm.trans hgcd
private lemma sl2BezoutGamma0_mem {N : ℕ} (m r : ℤ)
    (hcop_mr : Nat.Coprime m.natAbs r.natAbs) (hcop_rN : Nat.Coprime r.natAbs N) :
    sl2BezoutGamma0 m r hcop_mr hcop_rN ∈ Gamma0 N := by
  rw [Gamma0_mem]
  change ((m * (N : ℤ) : ℤ) : ZMod N) = 0
  simp
private def cosetRepSL2 {N : ℕ} (c : G0Proj N ⧸ HInftyProj N) : SL(2, ℤ) :=
  Classical.choose (Subgroup.mem_map.mp (c.out : G0Proj N).2)
private lemma cosetRepSL2_mem {N : ℕ} (c : G0Proj N ⧸ HInftyProj N) : cosetRepSL2 c ∈ Gamma0 N :=
  (Classical.choose_spec (Subgroup.mem_map.mp (c.out : G0Proj N).2)).1
private lemma cosetRepSL2_mk_eq {N : ℕ} (c : G0Proj N ⧸ HInftyProj N) :
    (QuotientGroup.mk (cosetRepSL2 c) : PSL(2, ℤ)) = (c.out : G0Proj N) :=
  (Classical.choose_spec (Subgroup.mem_map.mp (c.out : G0Proj N).2)).2
private lemma quotient_mkG0Proj_cosetRepSL2 {N : ℕ} (c : G0Proj N ⧸ HInftyProj N) :
    (QuotientGroup.mk (mkG0Proj (cosetRepSL2 c) (cosetRepSL2_mem c)) :
      G0Proj N ⧸ HInftyProj N) = c := by
  rw [show mkG0Proj (cosetRepSL2 c) (cosetRepSL2_mem c) = c.out from
    Subtype.ext (cosetRepSL2_mk_eq c)]
  exact QuotientGroup.out_eq' c
private lemma cosetRep_inv_coprime {N : ℕ} (c : G0Proj N ⧸ HInftyProj N) :
    let δ : SL(2, ℤ) := (cosetRepSL2 c)⁻¹
    ((δ 1 0 / (N : ℤ)) * (N : ℤ) = δ 1 0) ∧
      Nat.Coprime (δ 1 0 / (N : ℤ)).natAbs (δ 1 1).natAbs ∧
      Nat.Coprime (δ 1 1).natAbs N ∧ ((δ 1 0 / (N : ℤ), δ 1 1) ≠ (0, 0)) := by
  intro δ
  have hδ : δ ∈ Gamma0 N := (Gamma0 N).inv_mem (cosetRepSL2_mem c)
  have huN : (δ 1 0 / (N : ℤ)) * (N : ℤ) = δ 1 0 :=
    Int.ediv_mul_cancel ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hδ))
  have hdet := Matrix.SpecialLinearGroup.fin_two_mul_sub_mul_eq_one δ
  have hcop_prod : Nat.Coprime ((δ 1 0 / (N : ℤ)).natAbs * N) (δ 1 1).natAbs := by
    refine Nat.coprime_iff_gcd_eq_one.mpr (Nat.eq_one_of_dvd_one ?_)
    have heq_abs : (δ 1 0 / (N : ℤ)).natAbs * N = (δ 1 0).natAbs := by
      have h := congrArg Int.natAbs huN
      rwa [Int.natAbs_mul, Int.natAbs_natCast] at h
    rw [heq_abs, ← Int.natCast_dvd_natCast]
    have hd1 : (Nat.gcd (δ 1 0).natAbs (δ 1 1).natAbs : ℤ) ∣ δ 1 0 :=
      Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
    have hd2 : (Nat.gcd (δ 1 0).natAbs (δ 1 1).natAbs : ℤ) ∣ δ 1 1 :=
      Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
    have hd_comb := dvd_sub (dvd_mul_of_dvd_right hd2 (δ 0 0)) (dvd_mul_of_dvd_right hd1 (δ 0 1))
    rwa [show δ 0 0 * δ 1 1 - δ 0 1 * δ 1 0 = 1 from hdet] at hd_comb
  refine ⟨huN, hcop_prod.coprime_dvd_left (dvd_mul_right _ _),
    (hcop_prod.coprime_dvd_left (dvd_mul_left _ _)).symm, fun h0 ↦ ?_⟩
  obtain ⟨hu0, hv0⟩ := Prod.mk.inj h0
  have hd10 : δ 1 0 = 0 := by rw [← huN, hu0, zero_mul]
  rw [hd10, hv0, mul_zero, mul_zero, sub_zero] at hdet
  omega
private def sgnInt (b : Bool) (g : ℕ) : ℤ := if b then (g : ℤ) else -(g : ℤ)
@[simp] private lemma sgnInt_true (g : ℕ) : sgnInt true g = (g : ℤ) := rfl
@[simp] private lemma sgnInt_false (g : ℕ) : sgnInt false g = -(g : ℤ) := rfl
private lemma sgnInt_ne_zero (b : Bool) {g : ℕ} (hg : 0 < g) : sgnInt b g ≠ 0 := by
  cases b
  · exact neg_ne_zero.mpr (Int.natCast_ne_zero.mpr hg.ne')
  · exact Int.natCast_ne_zero.mpr hg.ne'
private lemma natAbs_sgnInt (b : Bool) (g : ℕ) : (sgnInt b g).natAbs = g := by
  cases b
  · simp
  · simp
private def cosetRayMap (N : ℕ)
    (x : Bool × {g : ℕ // 0 < g ∧ Nat.Coprime g N} × (G0Proj N ⧸ HInftyProj N)) :
    {p : ℤ × ℤ // p ≠ 0 ∧ Nat.Coprime p.2.natAbs N} := by
  let δ : SL(2, ℤ) := (cosetRepSL2 x.2.2)⁻¹
  obtain ⟨_, _, hcop_vN, huv_ne⟩ := cosetRep_inv_coprime x.2.2
  refine ⟨(sgnInt x.1 x.2.1.1 * (δ 1 0 / (N : ℤ)), sgnInt x.1 x.2.1.1 * (δ 1 1)),
    fun h0 ↦ ?_, ?_⟩
  · have h0' : (sgnInt x.1 x.2.1.1 * (δ 1 0 / (N : ℤ)), sgnInt x.1 x.2.1.1 * (δ 1 1)) = (0, 0) := h0
    obtain ⟨h1, h2⟩ := Prod.mk.inj h0'
    have hs := sgnInt_ne_zero x.1 x.2.1.2.1
    exact huv_ne (Prod.ext ((mul_eq_zero.mp h1).resolve_left hs)
      ((mul_eq_zero.mp h2).resolve_left hs))
  · rw [Int.natAbs_mul, natAbs_sgnInt]
    exact Nat.Coprime.mul_left x.2.1.2.2 hcop_vN

private noncomputable def cosetRayEquiv (N : ℕ) [NeZero N] :
    Bool × {g : ℕ // 0 < g ∧ Nat.Coprime g N} × (G0Proj N ⧸ HInftyProj N) ≃
      {p : ℤ × ℤ // p ≠ 0 ∧ Nat.Coprime p.2.natAbs N} := by
  refine Equiv.ofBijective (cosetRayMap N) ⟨?_, ?_⟩
  · rintro ⟨b₁, g₁, c₁⟩ ⟨b₂, g₂, c₂⟩ heq
    obtain ⟨hm_eq, hr_eq⟩ := Prod.mk.inj (Subtype.ext_iff.mp heq)
    let δ₁ : SL(2, ℤ) := (cosetRepSL2 c₁)⁻¹
    let δ₂ : SL(2, ℤ) := (cosetRepSL2 c₂)⁻¹
    obtain ⟨huN₁, hcop₁, _, huv_ne₁⟩ := cosetRep_inv_coprime c₁
    obtain ⟨huN₂, hcop₂, _, _⟩ := cosetRep_inv_coprime c₂
    have hg_eq : g₁.1 = g₂.1 := by
      have hg₁ : Nat.gcd (sgnInt b₁ g₁.1 * (δ₁ 1 0 / (N : ℤ))).natAbs
          (sgnInt b₁ g₁.1 * (δ₁ 1 1)).natAbs = g₁.1 := by
        rw [Int.natAbs_mul, Int.natAbs_mul, natAbs_sgnInt, Nat.gcd_mul_left, hcop₁.gcd_eq_one,
          mul_one]
      have hg₂ : Nat.gcd (sgnInt b₂ g₂.1 * (δ₂ 1 0 / (N : ℤ))).natAbs
          (sgnInt b₂ g₂.1 * (δ₂ 1 1)).natAbs = g₂.1 := by
        rw [Int.natAbs_mul, Int.natAbs_mul, natAbs_sgnInt, Nat.gcd_mul_left, hcop₂.gcd_eq_one,
          mul_one]
      exact hg₁.symm.trans
        ((congrArg₂ (fun a b : ℤ ↦ Nat.gcd a.natAbs b.natAbs) hm_eq hr_eq).trans hg₂)
    have hg_sub : g₁ = g₂ := Subtype.ext hg_eq
    subst hg_sub
    have hs_ne := sgnInt_ne_zero b₁ g₁.2.1
    by_cases hb : b₁ = b₂
    · subst hb
      have hu_eq : δ₁ 1 0 / (N : ℤ) = δ₂ 1 0 / (N : ℤ) := mul_left_cancel₀ hs_ne hm_eq
      have hv_eq : δ₁ 1 1 = δ₂ 1 1 := mul_left_cancel₀ hs_ne hr_eq
      have hc10 : δ₁ 1 0 = δ₂ 1 0 := by rw [← huN₁, hu_eq, huN₂]
      have hc_eq : c₁ = c₂ := by
        rw [← quotient_mkG0Proj_cosetRepSL2 c₁, ← quotient_mkG0Proj_cosetRepSL2 c₂]
        exact (quotient_HInftyProj_eq_iff_inv_row (cosetRepSL2_mem c₁) (cosetRepSL2_mem c₂)).mpr
          (Or.inl ⟨hc10, hv_eq⟩)
      subst hc_eq
      rfl
    · have hs_neg : sgnInt b₂ g₁.1 = -sgnInt b₁ g₁.1 := by
        cases b₁
        · cases b₂
          · exact False.elim (hb rfl)
          · simp
        · cases b₂
          · simp
          · exact False.elim (hb rfl)
      change sgnInt b₁ g₁.1 * (δ₁ 1 0 / (N : ℤ)) = sgnInt b₂ g₁.1 * (δ₂ 1 0 / (N : ℤ)) at hm_eq
      change sgnInt b₁ g₁.1 * (δ₁ 1 1) = sgnInt b₂ g₁.1 * (δ₂ 1 1) at hr_eq
      rw [hs_neg, neg_mul] at hm_eq hr_eq
      have hu_neg : δ₁ 1 0 / (N : ℤ) = -(δ₂ 1 0 / (N : ℤ)) := mul_left_cancel₀ hs_ne (by linarith)
      have hv_neg : δ₁ 1 1 = -(δ₂ 1 1) := mul_left_cancel₀ hs_ne (by linarith)
      have hc10 : δ₁ 1 0 = -(δ₂ 1 0) := by
        rw [← huN₁, hu_neg, neg_mul, huN₂]
      have hc_eq : c₁ = c₂ := by
        rw [← quotient_mkG0Proj_cosetRepSL2 c₁, ← quotient_mkG0Proj_cosetRepSL2 c₂]
        exact (quotient_HInftyProj_eq_iff_inv_row (cosetRepSL2_mem c₁) (cosetRepSL2_mem c₂)).mpr
          (Or.inr ⟨hc10, hv_neg⟩)
      subst hc_eq
      have hu0 : (cosetRepSL2 c₁)⁻¹ 1 0 / (N : ℤ) =
          -((cosetRepSL2 c₁)⁻¹ 1 0 / (N : ℤ)) := hu_neg
      have hv0 : (cosetRepSL2 c₁)⁻¹ 1 1 = -((cosetRepSL2 c₁)⁻¹ 1 1) := hv_neg
      exact False.elim (huv_ne₁ (Prod.ext (by omega) (by omega)))
  · intro p
    let g : ℕ := Nat.gcd p.1.1.natAbs p.1.2.natAbs
    have hg_pos : 0 < g := by
      by_cases hm : p.1.1 = 0
      · exact Nat.gcd_pos_of_pos_right _ (Int.natAbs_pos.mpr fun hr ↦ p.2.1 (Prod.ext hm hr))
      · exact Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr hm)
    have hg_cop : Nat.Coprime g N := p.2.2.coprime_dvd_left (Nat.gcd_dvd_right _ _)
    let m' : ℤ := p.1.1 / (g : ℤ)
    let r' : ℤ := p.1.2 / (g : ℤ)
    have hm_eq : (g : ℤ) * m' = p.1.1 :=
      Int.mul_ediv_cancel' (Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _))
    have hr_eq : (g : ℤ) * r' = p.1.2 :=
      Int.mul_ediv_cancel' (Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _))
    have hcop_mr : Nat.Coprime m'.natAbs r'.natAbs := by
      have h1 : g * Nat.gcd m'.natAbs r'.natAbs = g := by
        rw [← Nat.gcd_mul_left,
          show g * m'.natAbs = p.1.1.natAbs by rw [← hm_eq, Int.natAbs_mul, Int.natAbs_natCast],
          show g * r'.natAbs = p.1.2.natAbs by rw [← hr_eq, Int.natAbs_mul, Int.natAbs_natCast]]
      exact Nat.coprime_iff_gcd_eq_one.mpr
        (Nat.eq_of_mul_eq_mul_left hg_pos (h1.trans (mul_one g).symm))
    have hcop_rN : Nat.Coprime r'.natAbs N := p.2.2.coprime_dvd_left <| by
      rw [← hr_eq, Int.natAbs_mul, Int.natAbs_natCast]
      exact dvd_mul_left _ _
    let γ₀ : SL(2, ℤ) := sl2BezoutGamma0 m' r' hcop_mr hcop_rN
    have hγ₀_inv : γ₀⁻¹ ∈ Gamma0 N :=
      (Gamma0 N).inv_mem (sl2BezoutGamma0_mem m' r' hcop_mr hcop_rN)
    let c : G0Proj N ⧸ HInftyProj N := QuotientGroup.mk (mkG0Proj γ₀⁻¹ hγ₀_inv)
    have hrow := (quotient_HInftyProj_eq_iff_inv_row hγ₀_inv (cosetRepSL2_mem c)).mp
      (quotient_mkG0Proj_cosetRepSL2 c).symm
    rw [inv_inv, show γ₀ 1 0 = m' * (N : ℤ) from rfl, show γ₀ 1 1 = r' from rfl] at hrow
    have hN0 : (N : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (NeZero.ne N)
    rcases hrow with ⟨hc10, hc11⟩ | ⟨hc10, hc11⟩
    · refine ⟨(true, ⟨g, hg_pos, hg_cop⟩, c), Subtype.ext ?_⟩
      dsimp only [cosetRayMap, sgnInt_true]
      rw [show (cosetRepSL2 c)⁻¹ 1 0 / (N : ℤ) = m' by rw [← hc10, Int.mul_ediv_cancel _ hN0],
        ← hc11]
      exact Prod.ext hm_eq hr_eq
    · refine ⟨(false, ⟨g, hg_pos, hg_cop⟩, c), Subtype.ext ?_⟩
      dsimp only [cosetRayMap, sgnInt_false]
      have hu : (cosetRepSL2 c)⁻¹ 1 0 / (N : ℤ) = -m' := by
        rw [show (cosetRepSL2 c)⁻¹ 1 0 = (-m') * (N : ℤ) by linarith, Int.mul_ediv_cancel _ hN0]
      rw [hu, show (cosetRepSL2 c)⁻¹ 1 1 = -r' by linarith]
      exact Prod.ext (by linarith [hm_eq]) (by linarith [hr_eq])
private lemma half_moebiusThetaKernel_eq_tsum_cosets {N : ℕ} [NeZero N] {t : ℝ} (ht : 0 < t)
    (w : ℍ) : ENNReal.ofReal ((2 : ℝ)⁻¹ * moebiusThetaKernel N t w) =
      ∑' g : {g : ℕ // 0 < g ∧ Nat.Coprime g N}, ∑' c : G0Proj N ⧸ HInftyProj N,
        ENNReal.ofReal (Real.exp (-Real.pi * (g.1 : ℝ) ^ 2 * t /
          ((N : ℝ) * ((((c.out : G0Proj N)⁻¹ : G0Proj N) : PSL(2, ℤ)) • w).im))) := by
  let term : {p : ℤ × ℤ // p ≠ 0 ∧ Nat.Coprime p.2.natAbs N} → ℝ := fun p ↦
    Real.exp (-Real.pi * t *
      Complex.normSq ((p.1.1 : ℂ) * (N : ℂ) * (w : ℂ) + (p.1.2 : ℂ)) / ((N : ℝ) * w.im))
  have hsum_term : Summable term :=
    ((Real.summable_latticeTheta_term ht (natScaleH N (NeZero.pos N) w)).comp_injective
      Subtype.val_injective).congr fun p ↦ by
        simp only [Function.comp_apply, term]
        rw [latticeTheta_term_eq, natScaleH_coe, natScaleH_im, ← mul_assoc]
  rw [moebiusThetaKernel_eq_tsum_coprime ht w,
    ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹),
    ENNReal.ofReal_tsum_of_nonneg (fun p ↦ (Real.exp_pos _).le) hsum_term,
    ← (cosetRayEquiv N).tsum_eq, tsum_prod', tsum_bool]
  have hbool : ∀ (b : Bool) (gc : {g : ℕ // 0 < g ∧ Nat.Coprime g N} × (G0Proj N ⧸ HInftyProj N)),
      ENNReal.ofReal (term ((cosetRayEquiv N) (b, gc))) =
        ENNReal.ofReal (Real.exp (-Real.pi * (gc.1.1 : ℝ) ^ 2 * t /
          ((N : ℝ) * ((((gc.2.out : G0Proj N)⁻¹ : G0Proj N) : PSL(2, ℤ)) • w).im))) := by
    intro b ⟨g, c⟩
    let δ : SL(2, ℤ) := (cosetRepSL2 c)⁻¹
    obtain ⟨huN, _, _, _⟩ := cosetRep_inv_coprime c
    have hsgn_sq : Complex.normSq (sgnInt b g.1 : ℂ) = (g.1 : ℝ) ^ 2 := by
      cases b
      · simp [Complex.normSq_neg, Complex.normSq_natCast, sq]
      · simp [Complex.normSq_natCast, sq]
    have hden_eq : ((δ 1 0 / (N : ℤ) : ℤ) : ℂ) * (N : ℂ) * (w : ℂ) + ((δ 1 1 : ℤ) : ℂ) =
        denom δ w := by
      rw [show ((δ 1 0 / (N : ℤ) : ℤ) : ℂ) * (N : ℂ) = ((δ 1 0 : ℤ) : ℂ) by exact_mod_cast huN]
      simp [denom]
    have hcout_inv : (((c.out : G0Proj N)⁻¹ : G0Proj N) : PSL(2, ℤ)) = QuotientGroup.mk δ := by
      rw [Subgroup.coe_inv, ← cosetRepSL2_mk_eq c, ← QuotientGroup.mk_inv]
    have hden_ne : Complex.normSq (denom δ w) ≠ 0 := by
      have him_pos : 0 < (δ • w).im := (δ • w).im_pos
      rw [ModularGroup.im_smul_eq_div_normSq] at him_pos
      exact fun h0 ↦ by simp [h0] at him_pos
    have hnsq : Complex.normSq (((sgnInt b g.1 * (δ 1 0 / (N : ℤ)) : ℤ) : ℂ) * (N : ℂ) * (w : ℂ) +
        ((sgnInt b g.1 * (δ 1 1) : ℤ) : ℂ)) =
        (g.1 : ℝ) ^ 2 * (w.im / ((((c.out : G0Proj N)⁻¹ : G0Proj N) : PSL(2, ℤ)) • w).im) := by
      rw [show (((sgnInt b g.1 * (δ 1 0 / (N : ℤ)) : ℤ) : ℂ) * (N : ℂ) * (w : ℂ) +
          ((sgnInt b g.1 * (δ 1 1) : ℤ) : ℂ)) = (sgnInt b g.1 : ℂ) *
            (((δ 1 0 / (N : ℤ) : ℤ) : ℂ) * (N : ℂ) * (w : ℂ) + ((δ 1 1 : ℤ) : ℂ)) by
          push_cast
          ring,
        Complex.normSq_mul, hsgn_sq, hden_eq, hcout_inv, UpperHalfPlane.pslMk_smul,
        ModularGroup.im_smul_eq_div_normSq]
      field_simp [hden_ne, w.im_ne_zero]
    change ENNReal.ofReal (Real.exp (-Real.pi * t *
      Complex.normSq (((sgnInt b g.1 * (δ 1 0 / (N : ℤ)) : ℤ) : ℂ) * (N : ℂ) * (w : ℂ) +
        ((sgnInt b g.1 * (δ 1 1) : ℤ) : ℂ)) / ((N : ℝ) * w.im))) = _
    rw [hnsq]
    congr 2
    field_simp [Nat.cast_ne_zero.mpr (NeZero.ne N), w.im_ne_zero, UpperHalfPlane.im_ne_zero _]
  rw [tsum_congr (hbool false), tsum_congr (hbool true), ← two_mul, ← mul_assoc]
  have h2cancel : ENNReal.ofReal (2 : ℝ)⁻¹ * (2 : ℝ≥0∞) = 1 := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by positivity)]
    norm_num
  rw [h2cancel, one_mul, tsum_prod']
private lemma lintegral_ofReal_rpow_mul_exp_neg {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (a - 1) * Real.exp (-(r * t)))) =
      ENNReal.ofReal (r ^ (-a) * Real.Gamma a) := by
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ (a - 1) * Real.exp (-(r * t))) (Ioi 0) :=
    IntegrableOn.congr_fun
      (TauCeti.mellinConvergent_exp_neg_mul hr (z := (a : ℂ)) (by simpa using ha)).norm
      (fun t (ht : 0 < t) ↦ by
        dsimp only
        rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le]
        simp) measurableSet_Ioi
  rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) ↦ by positivity),
    Real.integral_rpow_mul_exp_neg_mul_Ioi ha hr, one_div, Real.inv_rpow hr.le,
    ← Real.rpow_neg hr.le]
private def mkReIm (x : ℝ) {y : ℝ} (hy : 0 < y) : ℍ :=
  ⟨(x : ℂ) + (y : ℂ) * Complex.I, by simpa using hy⟩
private lemma continuous_mkReIm {y : ℝ} (hy : 0 < y) : Continuous fun x : ℝ ↦ mkReIm x hy := by
  refine UpperHalfPlane.isOpenEmbedding_coe.continuous_iff.mpr ?_
  change Continuous fun x : ℝ ↦ (x : ℂ) + (y : ℂ) * Complex.I
  fun_prop
private lemma strip_lintegral_normSq_im_rpow {N : ℕ} [NeZero N] {k : ℕ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) (k : ℤ)) {σ : ℝ} (hσ : 1 < σ) :
    ∫⁻ z in openUnitStrip,
        ENNReal.ofReal (Complex.normSq (f z) * z.im ^ (σ + (k : ℝ))) ∂(volume : Measure ℍ) =
      ENNReal.ofReal ((4 * Real.pi) ^ (-(σ + (k : ℝ) - 1)) * Real.Gamma (σ + (k : ℝ) - 1) *
        ∑' n : ℕ, ‖(qExpansion 1 f).coeff n‖ ^ 2 * (n : ℝ) ^ (-(σ + (k : ℝ) - 1))) := by
  have h1per : (1 : ℝ) ∈ ((Gamma1 N).map (mapGL ℝ)).strictPeriods := by
    have h := ((Gamma1 N).map (mapGL ℝ)).strictWidthInfty_mem_strictPeriods
    rwa [CongruenceSubgroup.strictWidthInfty_Gamma1] at h
  have hcoeff0 := CuspFormClass.qExpansion_coeff_zero f zero_lt_one h1per
  let Spos : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.2}
  let mkH : Spos → ℍ := fun p ↦ mkReIm p.1.1 p.2
  have hmkH_cont : Continuous mkH := by
    refine UpperHalfPlane.isOpenEmbedding_coe.continuous_iff.mpr ?_
    change Continuous fun p : Spos ↦ (p.1.1 : ℂ) + (p.1.2 : ℂ) * Complex.I
    fun_prop
  let Fprod : ℝ × ℝ → ℝ≥0∞ := fun p ↦ if hp : p ∈ Spos then
    ENNReal.ofReal (‖f (mkH ⟨p, hp⟩)‖ ^ 2 * p.2 ^ (σ + (k : ℝ) - 2)) else 0
  have hFprod_meas : Measurable Fprod := by
    have hf_sub : Measurable fun p : {p : ℝ × ℝ | 0 < p.2} ↦
        ENNReal.ofReal (‖f (mkH p)‖ ^ 2 * p.1.2 ^ (σ + (k : ℝ) - 2)) := by
      have hy_cont : Continuous fun p : Spos ↦ p.1.2 :=
        continuous_snd.comp (continuous_subtype_val (p := fun q : ℝ × ℝ ↦ 0 < q.2))
      exact ENNReal.measurable_ofReal.comp ((((ModularFormClass.continuous f).comp
        hmkH_cont).norm.pow 2).mul (hy_cont.rpow_const fun p ↦ Or.inl p.2.ne')).measurable
    exact Measurable.dite hf_sub measurable_const
      (isOpen_lt (continuous_const : Continuous fun _ : ℝ × ℝ ↦ (0 : ℝ))
        continuous_snd).measurableSet
  have hdens_eq : ∀ z : ℍ,
      (((1 / NNReal.mk z.im z.im_pos.le) ^ 2 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (z.im ^ (-2 : ℝ)) :=
    fun z ↦ by
      rw [← ENNReal.ofReal_coe_nnreal]
      congr 1
      rw [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one, NNReal.coe_mk, one_div, inv_pow,
        ← Real.rpow_natCast, ← Real.rpow_neg z.im_pos.le]
      norm_num
  have hmeas_dens :
      Measurable (fun z : ℍ ↦ (((1 / NNReal.mk z.im z.im_pos.le) ^ 2 : ℝ≥0) : ℝ≥0∞)) := by
    rw [funext hdens_eq]
    exact ENNReal.measurable_ofReal.comp
      (UpperHalfPlane.continuous_im.rpow_const fun z ↦ Or.inl z.im_ne_zero).measurable
  have hmeas_int :
      Measurable (fun z : ℍ ↦ ENNReal.ofReal (Complex.normSq (f z) * z.im ^ (σ + (k : ℝ)))) :=
    ENNReal.measurable_ofReal.comp
      ((Complex.continuous_normSq.comp (ModularFormClass.continuous f)).mul
        (UpperHalfPlane.continuous_im.rpow_const fun z ↦ Or.inl z.im_ne_zero)).measurable
  have hvol : ∫⁻ z in openUnitStrip,
        ENNReal.ofReal (Complex.normSq (f z) * z.im ^ (σ + (k : ℝ))) ∂(volume : Measure ℍ) =
      ∫⁻ p in Ioo (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ), Fprod p ∂(volume : Measure (ℝ × ℝ)) := by
    rw [UpperHalfPlane.volume_def, setLIntegral_withDensity_eq_setLIntegral_mul _ hmeas_dens
      hmeas_int measurableSet_openUnitStrip]
    let hmp : MeasurePreserving UpperHalfPlane.coe (volume.comap UpperHalfPlane.coe)
        (volume.restrict (Set.range UpperHalfPlane.coe)) :=
      ⟨UpperHalfPlane.measurable_coe,
        by rw [UpperHalfPlane.isOpenEmbedding_coe.measurableEmbedding.map_comap]⟩
    let Φ : ℂ → ℝ≥0∞ := fun z ↦ Fprod (Complex.measurableEquivRealProd z)
    have hpt : ∀ z : ℍ, (((1 / NNReal.mk z.im z.im_pos.le) ^ 2 : ℝ≥0) : ℝ≥0∞) *
        ENNReal.ofReal (Complex.normSq (f z) * z.im ^ (σ + (k : ℝ))) = Φ (z : ℂ) := fun z ↦ by
      have hy : 0 < z.im := z.im_pos
      have hz_mem : (z.re, z.im) ∈ Spos := hy
      have hz_eq : mkH ⟨(z.re, z.im), hz_mem⟩ = z := UpperHalfPlane.ext (UpperHalfPlane.re_add_im z)
      rw [hdens_eq z, ← ENNReal.ofReal_mul (by positivity)]
      simp only [Φ, Fprod, Complex.measurableEquivRealProd_apply, UpperHalfPlane.coe_re,
        UpperHalfPlane.coe_im, hz_mem, ↓reduceDIte, hz_eq, Complex.normSq_eq_norm_sq]
      congr 1
      rw [show z.im ^ (-2 : ℝ) * (‖f z‖ ^ 2 * z.im ^ (σ + (k : ℝ))) =
          ‖f z‖ ^ 2 * (z.im ^ (-2 : ℝ) * z.im ^ (σ + (k : ℝ))) by ring, ← Real.rpow_add hy]
      congr 2
      ring
    trans ∫⁻ z in openUnitStrip, Φ (z : ℂ) ∂(volume.comap UpperHalfPlane.coe)
    · exact lintegral_congr hpt
    rw [hmp.setLIntegral_comp_emb UpperHalfPlane.isOpenEmbedding_coe.measurableEmbedding
        Φ openUnitStrip,
      Measure.restrict_restrict
        (UpperHalfPlane.isOpenEmbedding_coe.measurableEmbedding.measurableSet_image.mpr
          measurableSet_openUnitStrip),
      Set.inter_eq_self_of_subset_left (Set.image_subset_range _ _),
      show UpperHalfPlane.coe '' openUnitStrip =
        Complex.measurableEquivRealProd ⁻¹' (Ioo (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ)) from
        Set.ext fun z ↦ ⟨fun ⟨τ, hτ, hcoe⟩ ↦ hcoe ▸ ⟨hτ, τ.im_pos⟩,
          fun hz ↦ ⟨⟨z, hz.2⟩, hz.1, rfl⟩⟩]
    exact Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_preimage_emb
      Complex.measurableEquivRealProd.measurableEmbedding Fprod _
  rw [hvol, Measure.volume_eq_prod, setLIntegral_prod_symm _ hFprod_meas.aemeasurable]
  have hinner : ∀ y ∈ Ioi (0 : ℝ), ∫⁻ x in Ioo (0 : ℝ) 1, Fprod (x, y) =
      ENNReal.ofReal (y ^ (σ + (k : ℝ) - 2)) * ∑' n : ℕ, ENNReal.ofReal
        (‖(qExpansion 1 f).coeff n‖ ^ 2 * Real.exp (-(4 * Real.pi * (n : ℝ) * y))) := by
    intro y (hy : 0 < y)
    have hcont_x : Continuous fun x : ℝ ↦ ‖f (mkReIm x hy)‖ ^ 2 :=
      ((ModularFormClass.continuous f).comp (continuous_mkReIm hy)).norm.pow 2
    have hcongr_x : ∀ x : ℝ, Fprod (x, y) =
        ENNReal.ofReal (y ^ (σ + (k : ℝ) - 2)) * ENNReal.ofReal (‖f (mkReIm x hy)‖ ^ 2) := by
      intro x
      have hmem : (x, y) ∈ Spos := hy
      simp only [Fprod, hmem, ↓reduceDIte, mkH]
      rw [← ENNReal.ofReal_mul (by positivity), mul_comm]
    simp_rw [hcongr_x]
    rw [lintegral_const_mul (ENNReal.ofReal (y ^ (σ + (k : ℝ) - 2)))
      (f := fun x : ℝ ↦ ENNReal.ofReal (‖f (mkReIm x hy)‖ ^ 2))
      (ENNReal.measurable_ofReal.comp hcont_x.measurable)]
    congr 1
    rw [setLIntegral_congr Ioo_ae_eq_Ioc,
      ← ofReal_integral_eq_lintegral_ofReal hcont_x.integrableOn_Ioc
        (ae_of_all _ fun _ ↦ sq_nonneg _),
      ← intervalIntegral.integral_of_le zero_le_one]
    have hparseval := UpperHalfPlane.hasSum_norm_sq_qExpansion_coeff_mul_exp (f := f)
      zero_lt_one (SlashInvariantFormClass.periodic_comp_ofComplex f h1per)
      (ModularFormClass.holo f) (ModularFormClass.bdd_at_infty f) hy
    simp only [inv_one, one_mul, div_one] at hparseval
    have hmk_eq : (∫ x in (0 : ℝ)..1, ‖f (mkReIm x hy)‖ ^ 2) =
        ∫ x in (0 : ℝ)..1, ‖f ⟨(x : ℂ) + (y : ℂ) * UpperHalfPlane.I, by simpa using hy⟩‖ ^ 2 := rfl
    rw [hmk_eq, ← hparseval.tsum_eq,
      ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hparseval.summable]
  rw [setLIntegral_congr_fun measurableSet_Ioi fun y hy ↦ hinner y hy]
  have hpull : ∀ y ∈ Ioi (0 : ℝ), ENNReal.ofReal (y ^ (σ + (k : ℝ) - 2)) *
        (∑' n : ℕ, ENNReal.ofReal
          (‖(qExpansion 1 f).coeff n‖ ^ 2 * Real.exp (-(4 * Real.pi * (n : ℝ) * y)))) =
      ∑' n : ℕ, ENNReal.ofReal (‖(qExpansion 1 f).coeff n‖ ^ 2 *
        (y ^ (σ + (k : ℝ) - 2) * Real.exp (-(4 * Real.pi * (n : ℝ) * y)))) := by
    intro y (hy : 0 < y)
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hy.le _)]
    congr 1
    ring
  rw [setLIntegral_congr_fun measurableSet_Ioi fun y hy ↦ hpull y hy,
    lintegral_tsum fun n ↦ by fun_prop]
  have hsk_pos : 0 < σ + (k : ℝ) - 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hmode : ∀ n : ℕ, (∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (‖(qExpansion 1 f).coeff n‖ ^ 2 *
        (y ^ (σ + (k : ℝ) - 2) * Real.exp (-(4 * Real.pi * (n : ℝ) * y))))) =
      ENNReal.ofReal (((4 * Real.pi) ^ (-(σ + (k : ℝ) - 1)) * Real.Gamma (σ + (k : ℝ) - 1)) *
        (‖(qExpansion 1 f).coeff n‖ ^ 2 * (n : ℝ) ^ (-(σ + (k : ℝ) - 1)))) := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [hcoeff0]
    · have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have h4pi : 0 < 4 * Real.pi := by positivity
      have hr : 0 < 4 * Real.pi * (n : ℝ) := by positivity
      simp_rw [show σ + (k : ℝ) - 2 = (σ + (k : ℝ) - 1) - 1 by ring,
        ENNReal.ofReal_mul (sq_nonneg _)]
      rw [lintegral_const_mul (ENNReal.ofReal (‖(qExpansion 1 f).coeff n‖ ^ 2))
        (f := fun y : ℝ ↦ ENNReal.ofReal
          (y ^ ((σ + (k : ℝ) - 1) - 1) * Real.exp (-(4 * Real.pi * (n : ℝ) * y)))) (by fun_prop),
        lintegral_ofReal_rpow_mul_exp_neg hsk_pos hr, ← ENNReal.ofReal_mul (sq_nonneg _),
        Real.mul_rpow h4pi.le hn_pos.le]
      congr 1
      ring
  rw [tsum_congr hmode]
  have hsum_ls : Summable fun n : ℕ ↦
      ‖(qExpansion 1 f).coeff n‖ ^ 2 * (n : ℝ) ^ (-(σ + (k : ℝ) - 1)) := by
    have hw : (k : ℝ) < ((σ + (k : ℝ) - 1 : ℝ) : ℂ).re := by
      simp only [ofReal_re]
      linarith
    refine (LSeriesSummable_norm_sq_qExpansion_coeff f hw).norm.congr fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [hcoeff0]
    · rw [LSeries.norm_term_eq]
      simp only [hn, ↓reduceIte, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _),
        ofReal_re, Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (hsum_ls.mul_left _), tsum_mul_left]

private lemma completedRankinSelberg_real_gt_one {N : ℕ} [NeZero N] {k : ℕ}
    {χ : (ZMod N)ˣ →* ℂˣ} (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) (k : ℤ))
    (hfχ : f ∈ TauCeti.cuspFormCharSpace (N := N) (k : ℤ) χ) {σ : ℝ} (hσ : 1 < σ) :
    completedRankinSelberg f (σ : ℂ) =
      rankinSelbergArchFactor k (σ : ℂ) * (1 : DirichletCharacter ℂ N).LFunction (2 * (σ : ℂ)) *
        normSqCoeffLSeries f (σ : ℂ) := by
  have hσ_pos : 0 < σ := zero_lt_one.trans hσ
  have h1per : (1 : ℝ) ∈ ((Gamma1 N).map (mapGL ℝ)).strictPeriods := by
    have h := ((Gamma1 N).map (mapGL ℝ)).strictWidthInfty_mem_strictPeriods
    rwa [CongruenceSubgroup.strictWidthInfty_Gamma1] at h
  let gd : {x // x ∈ N.divisors} → ℝ → ℝ := fun d t ↦ ∑ q : SL(2, ℤ) ⧸ (Gamma0 N).withCenter,
    ∫ τ in ModularGroup.fd, Complex.normSq ((⇑f ∣[(k : ℤ)] (q.out)⁻¹) τ) * τ.im ^ (k : ℤ) *
      (Real.latticeTheta ((d.1 : ℝ) * t) (natScaleH (N / d.1) (divPos d.2) ((q.out)⁻¹ • τ)) - 1)
  have hgd_eq : ∀ (d : {x // x ∈ N.divisors}) {t : ℝ} (ht : 0 < t),
      scaledLatticeThetaIntegral f (N / d.1) ((d.1 : ℝ) * t) - gamma0PeterssonSelf f =
        (gd d t : ℂ) := fun d {t} ht ↦ scaledLatticeThetaIntegral_sub_eq_sum_setIntegral f
    (divPos d.2) (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_mem_divisors d.2)) ht)
  have hmellin_d : ∀ d : {x // x ∈ N.divisors},
      (d.1 : ℂ) ^ (-(σ : ℂ)) * (thetaWeakFEPair f (N / d.1) (divPos d.2)).Λ (σ : ℂ) =
        ((∫ t in Ioi (0 : ℝ), t ^ (σ - 1) * gd d t : ℝ) : ℂ) := fun d ↦ by
    let P := thetaWeakFEPair f (N / d.1) (divPos d.2)
    have hm := P.hasMellin (s := (σ : ℂ)) (by simp [P, hσ])
    have hcomp := mellin_comp_mul_left (fun t ↦ P.f t - P.f₀) (σ : ℂ)
      (Nat.cast_pos.mpr (Nat.pos_of_mem_divisors d.2))
    rw [hm.2, Complex.ofReal_natCast, smul_eq_mul] at hcomp
    rw [← hcomp, mellin]
    refine (setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_).trans integral_ofReal
    simp only [P, thetaWeakFEPair_f, thetaWeakFEPair_f₀, hgd_eq d ht, smul_eq_mul,
      ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_cpow ht.le, ← Complex.ofReal_mul]
    rfl
  have hint_d : ∀ d ∈ N.divisors.attach, IntegrableOn
      (fun t : ℝ ↦ (ArithmeticFunction.moebius (d : {x // x ∈ N.divisors}).1 : ℝ) *
        (t ^ (σ - 1) * gd d t)) (Ioi 0) volume := fun d _ ↦ by
    let P := thetaWeakFEPair f (N / d.1) (divPos d.2)
    have hmc := (MellinConvergent.comp_mul_left (f := fun u ↦ P.f u - P.f₀)
      (Nat.cast_pos.mpr (Nat.pos_of_mem_divisors d.2))).mpr
      (P.hasMellin (s := (σ : ℂ)) (by simp [P, hσ])).1
    exact Integrable.const_mul (IntegrableOn.congr_fun hmc.re (fun t (ht : 0 < t) ↦ by
      simp only [P, thetaWeakFEPair_f, thetaWeakFEPair_f₀, hgd_eq d ht, smul_eq_mul,
        ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_cpow ht.le,
        ← Complex.ofReal_mul, RCLike.re_eq_complex_re, Complex.ofReal_re]) measurableSet_Ioi) _
  let G : ℝ → ℝ := fun t ↦ ∑ d ∈ N.divisors.attach, (ArithmeticFunction.moebius d.1 : ℝ) * gd d t
  have hsum_int : (∑ d ∈ N.divisors.attach, (ArithmeticFunction.moebius d.1 : ℂ) *
        (d.1 : ℂ) ^ (-(σ : ℂ)) * (thetaWeakFEPair f (N / d.1) (divPos d.2)).Λ (σ : ℂ)) =
      ((∫ t in Ioi (0 : ℝ), t ^ (σ - 1) * G t : ℝ) : ℂ) := by
    have hrw : ∀ d ∈ N.divisors.attach,
        (ArithmeticFunction.moebius (d : {x // x ∈ N.divisors}).1 : ℂ) * (d.1 : ℂ) ^ (-(σ : ℂ)) *
          (thetaWeakFEPair f (N / d.1) (divPos d.2)).Λ (σ : ℂ) =
        ((∫ t in Ioi (0 : ℝ), (ArithmeticFunction.moebius d.1 : ℝ) * (t ^ (σ - 1) * gd d t) :
          ℝ) : ℂ) := fun d _ ↦ by
      rw [mul_assoc, hmellin_d d, ← Complex.ofReal_intCast, ← Complex.ofReal_mul,
        ← MeasureTheory.integral_const_mul]
    rw [Finset.sum_congr rfl hrw, ← Complex.ofReal_sum, ← MeasureTheory.integral_finsetSum _ hint_d]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
      simp only [G, Finset.mul_sum]
      exact Finset.sum_congr rfl fun d _ ↦ by ring
  have hGt_eq : ∀ {t : ℝ} (ht : 0 < t), 0 ≤ G t ∧ ENNReal.ofReal ((2 : ℝ)⁻¹ * G t) =
      ∫⁻ w in gamma0Domain N, ENNReal.ofReal
        (Complex.normSq (f w) * w.im ^ (k : ℤ) * ((2 : ℝ)⁻¹ * moebiusThetaKernel N t w)) := by
    intro t ht
    let K : ℍ → ℝ := fun w ↦
      Complex.normSq (f w) * w.im ^ (k : ℤ) * ((2 : ℝ)⁻¹ * moebiusThetaKernel N t w)
    have hker_nn : ∀ w : ℍ, 0 ≤ moebiusThetaKernel N t w := fun w ↦ by
      rw [moebiusThetaKernel_eq_tsum_coprime ht w]
      exact tsum_nonneg fun _ ↦ (Real.exp_pos _).le
    have hK_nn : ∀ w : ℍ, 0 ≤ K w := fun w ↦
      mul_nonneg (mul_nonneg (Complex.normSq_nonneg _) (zpow_nonneg w.im_pos.le _))
        (mul_nonneg (by positivity) (hker_nn w))
    have hq_all : ∀ q : SL(2, ℤ) ⧸ (Gamma0 N).withCenter,
        IntegrableOn (fun τ : ℍ ↦ K ((q.out)⁻¹ • τ)) ModularGroup.fd volume ∧
        (2 : ℝ)⁻¹ * (∑ d ∈ N.divisors.attach, (ArithmeticFunction.moebius d.1 : ℝ) *
          ∫ τ in ModularGroup.fd, Complex.normSq ((⇑f ∣[(k : ℤ)] (q.out)⁻¹) τ) * τ.im ^ (k : ℤ) *
            (Real.latticeTheta ((d.1 : ℝ) * t)
              (natScaleH (N / d.1) (divPos d.2) ((q.out)⁻¹ • τ)) - 1)) =
        ∫ τ in ModularGroup.fd, K ((q.out)⁻¹ • τ) := fun q ↦ by
      have hint_q : ∀ d ∈ N.divisors.attach, IntegrableOn
          (fun τ : ℍ ↦ (2 : ℝ)⁻¹ * ((ArithmeticFunction.moebius
            (d : {x // x ∈ N.divisors}).1 : ℝ) *
            (Complex.normSq ((⇑f ∣[(k : ℤ)] (q.out)⁻¹) τ) * τ.im ^ (k : ℤ) *
              (Real.latticeTheta ((d.1 : ℝ) * t)
                (natScaleH (N / d.1) (divPos d.2) ((q.out)⁻¹ • τ)) - 1))))
          ModularGroup.fd volume := fun d _ ↦
        ((integrableOn_coset_theta_sub_one f (q.out)⁻¹ (divPos d.2)
          (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_mem_divisors d.2)) ht)).const_mul _).const_mul _
      have hpt_eq : ∀ τ : ℍ, (∑ d ∈ N.divisors.attach,
          (2 : ℝ)⁻¹ * ((ArithmeticFunction.moebius d.1 : ℝ) *
            (Complex.normSq ((⇑f ∣[(k : ℤ)] (q.out)⁻¹) τ) * τ.im ^ (k : ℤ) *
              (Real.latticeTheta ((d.1 : ℝ) * t)
                (natScaleH (N / d.1) (divPos d.2) ((q.out)⁻¹ • τ)) - 1)))) =
          K ((q.out)⁻¹ • τ) := fun τ ↦ by
        have hpet : Complex.normSq ((⇑f ∣[(k : ℤ)] (q.out)⁻¹) τ) * τ.im ^ (k : ℤ) =
            Complex.normSq (f ((q.out)⁻¹ • τ)) * ((q.out)⁻¹ • τ).im ^ (k : ℤ) := by
          have h := petersson_slash_SL (k : ℤ) (⇑f) (⇑f) (q.out)⁻¹ τ
          rw [petersson_self_eq_ofReal, petersson_self_eq_ofReal] at h
          exact Complex.ofReal_injective h
        simp only [K, moebiusThetaKernel, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [hpet]
        ring
      refine ⟨IntegrableOn.congr_fun (integrable_finsetSum _ hint_q) (fun τ _ ↦ hpt_eq τ)
        ModularGroup.isClosed_fd.measurableSet, ?_⟩
      rw [Finset.mul_sum, Finset.sum_congr rfl fun d _ ↦ by
        rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul],
        ← MeasureTheory.integral_finsetSum _ hint_q]
      exact setIntegral_congr_fun ModularGroup.isClosed_fd.measurableSet fun τ _ ↦ hpt_eq τ
    have hG_q : (2 : ℝ)⁻¹ * G t = ∑ q : SL(2, ℤ) ⧸ (Gamma0 N).withCenter,
        ∫ τ in ModularGroup.fd, K ((q.out)⁻¹ • τ) := by
      simp only [G, gd, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun q _ ↦ by simpa only [Finset.mul_sum] using (hq_all q).2
    have hhalf_nn : 0 ≤ (2 : ℝ)⁻¹ * G t := by
      rw [hG_q]
      exact Finset.sum_nonneg fun q _ ↦
        setIntegral_nonneg ModularGroup.isClosed_fd.measurableSet fun τ _ ↦ hK_nn _
    refine ⟨by linarith, ?_⟩
    rw [hG_q, ENNReal.ofReal_sum_of_nonneg fun q _ ↦
      setIntegral_nonneg ModularGroup.isClosed_fd.measurableSet fun τ _ ↦ hK_nn _]
    have hq_lint : ∀ q : SL(2, ℤ) ⧸ (Gamma0 N).withCenter,
        ENNReal.ofReal (∫ τ in ModularGroup.fd, K ((q.out)⁻¹ • τ)) =
          ∫⁻ w in ((q.out : SL(2, ℤ)))⁻¹ • (ModularGroup.fdo : Set ℍ), ENNReal.ofReal (K w) :=
      fun q ↦ by
        rw [ofReal_integral_eq_lintegral_ofReal (hq_all q).1 (ae_of_all _ fun _ ↦ hK_nn _),
          setLIntegral_congr ModularGroup.fd_ae_eq_fdo,
          (measurePreserving_smul ((q.out : SL(2, ℤ)))⁻¹ (volume : Measure ℍ)).setLIntegral_comp_emb
            (measurableEmbedding_const_smul _) (fun w ↦ ENNReal.ofReal (K w)) ModularGroup.fdo,
          Set.image_smul]
    rw [Finset.sum_congr rfl fun q _ ↦ hq_lint q,
      ← lintegral_biUnion_finset
        (s := (Finset.univ : Finset (SL(2, ℤ) ⧸ (Gamma0 N).withCenter)))
        ((pairwise_disjoint_gamma0Domain_pieces N).set_pairwise _)
        (fun q _ ↦ (ModularGroup.isOpen_smul_fdo (q.out)⁻¹).measurableSet),
      show (⋃ q ∈ (Finset.univ : Finset (SL(2, ℤ) ⧸ (Gamma0 N).withCenter)),
        ((q.out : SL(2, ℤ)))⁻¹ • (ModularGroup.fdo : Set ℍ)) = gamma0Domain N by
        simp [gamma0Domain]]
  let Ψ : {g : ℕ // 0 < g ∧ Nat.Coprime g N} → ℝ → ℍ → ℝ≥0∞ := fun g t z ↦
    ENNReal.ofReal (Complex.normSq (f z) * z.im ^ (k : ℤ) *
      Real.exp (-Real.pi * (g.1 : ℝ) ^ 2 * t / ((N : ℝ) * z.im)))
  have hΨ_cont : ∀ g : {g : ℕ // 0 < g ∧ Nat.Coprime g N}, Continuous fun tz : ℝ × ℍ ↦
      Complex.normSq (f tz.2) * tz.2.im ^ (k : ℤ) *
        Real.exp (-Real.pi * (g.1 : ℝ) ^ 2 * tz.1 / ((N : ℝ) * tz.2.im)) := fun g ↦
    ((Complex.continuous_normSq.comp ((ModularFormClass.continuous f).comp continuous_snd)).mul
      ((UpperHalfPlane.continuous_im.comp continuous_snd).zpow₀ _ fun tz ↦
        Or.inl tz.2.im_ne_zero)).mul
      (Real.continuous_exp.comp ((continuous_const.mul continuous_fst).div
        (continuous_const.mul (UpperHalfPlane.continuous_im.comp continuous_snd)) fun tz ↦
          mul_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne N)) tz.2.im_ne_zero))
  have hΨ_meas : ∀ g,
      Measurable (fun tz : ℝ × ℍ ↦ ENNReal.ofReal (tz.1 ^ (σ - 1)) * Ψ g tz.1 tz.2) :=
    fun g ↦ (ENNReal.measurable_ofReal.comp (by fun_prop)).mul
      (ENNReal.measurable_ofReal.comp (hΨ_cont g).measurable)
  have hΨ_meas_z : ∀ g t, Measurable (Ψ g t) := fun g t ↦ ENNReal.measurable_ofReal.comp
    ((hΨ_cont g).comp (continuous_const.prodMk continuous_id)).measurable
  have hunfold_t : ∀ {t : ℝ} (ht : 0 < t), ENNReal.ofReal ((2 : ℝ)⁻¹ * G t) =
      ∑' g : {g : ℕ // 0 < g ∧ Nat.Coprime g N}, ∫⁻ z in openUnitStrip, Ψ g t z := fun {t} ht ↦ by
    rw [(hGt_eq ht).2]
    have hpt : ∀ w : ℍ, ENNReal.ofReal (Complex.normSq (f w) * w.im ^ (k : ℤ) *
          ((2 : ℝ)⁻¹ * moebiusThetaKernel N t w)) =
        ∑' g : {g : ℕ // 0 < g ∧ Nat.Coprime g N}, ∑' c : G0Proj N ⧸ HInftyProj N,
          Ψ g t ((((c.out : G0Proj N)⁻¹ : G0Proj N) : PSL(2, ℤ)) • w) := fun w ↦ by
      rw [ENNReal.ofReal_mul (mul_nonneg (Complex.normSq_nonneg _) (zpow_nonneg w.im_pos.le _)),
        half_moebiusThetaKernel_eq_tsum_cosets ht w, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun g ↦ ?_
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun c ↦ ?_
      obtain ⟨γ, hγ_mem, hγ_mk⟩ := Subgroup.mem_map.mp ((c.out : G0Proj N)⁻¹ : G0Proj N).2
      dsimp only [Ψ]
      rw [← ENNReal.ofReal_mul (mul_nonneg (Complex.normSq_nonneg _) (zpow_nonneg w.im_pos.le _)),
        show ((((c.out : G0Proj N)⁻¹ : G0Proj N) : PSL(2, ℤ)) • w) = γ • w by
          rw [← hγ_mk]
          exact UpperHalfPlane.pslMk_smul γ w,
        petersson_self_gamma0_smul f hfχ hγ_mem w]
    simp_rw [hpt]
    have hmeas_gc : ∀ (g : {g : ℕ // 0 < g ∧ Nat.Coprime g N}) (c : G0Proj N ⧸ HInftyProj N),
        Measurable fun w : ℍ ↦ Ψ g t ((((c.out : G0Proj N)⁻¹ : G0Proj N) : PSL(2, ℤ)) • w) :=
      fun g c ↦ (hΨ_meas_z g t).comp (measurable_const_smul _)
    rw [lintegral_tsum fun g ↦ (Measurable.tsum fun c ↦ hmeas_gc g c).aemeasurable]
    refine tsum_congr fun g ↦ ?_
    rw [lintegral_tsum fun c ↦ (hmeas_gc g c).aemeasurable]
    let hFD_G0 : IsFundamentalDomain (G0Proj N) (gamma0Domain N) (volume : Measure ℍ) :=
      ModularGroup.isFundamentalDomain_iUnion_out_inv_smul_fdo_withCenter (Gamma0 N)
    have hc_emb : ∀ c : G0Proj N ⧸ HInftyProj N,
        ∫⁻ w in gamma0Domain N, Ψ g t ((((c.out : G0Proj N)⁻¹ : G0Proj N) : PSL(2, ℤ)) • w) =
          ∫⁻ z in ((c.out : G0Proj N))⁻¹ • gamma0Domain N, Ψ g t z := fun c ↦ by
      change ∫⁻ w in gamma0Domain N, Ψ g t (((c.out : G0Proj N)⁻¹ : G0Proj N) • w) = _
      rw [(measurePreserving_smul ((c.out : G0Proj N))⁻¹
        (volume : Measure ℍ)).setLIntegral_comp_emb
        (measurableEmbedding_const_smul _) (Ψ g t) (gamma0Domain N), Set.image_smul]
    simp_rw [hc_emb]
    have haedisj : Pairwise fun c₁ c₂ : G0Proj N ⧸ HInftyProj N ↦ AEDisjoint (volume : Measure ℍ)
        (((c₁.out : G0Proj N))⁻¹ • gamma0Domain N) (((c₂.out : G0Proj N))⁻¹ • gamma0Domain N) :=
      fun c₁ c₂ hne ↦ hFD_G0.aedisjoint fun hinv ↦ hne <| by
        rw [← QuotientGroup.out_eq' c₁, ← QuotientGroup.out_eq' c₂, inv_injective hinv]
    rw [← lintegral_iUnion₀
      (fun c ↦ (measurableSet_gamma0Domain N).nullMeasurableSet.smul _) haedisj]
    refine (hFD_G0.subgroup_iUnion_out_inv_smul (HInftyProj N)).setLIntegral_eq
      (isFundamentalDomain_openUnitStrip N) (Ψ g t) fun h z ↦ ?_
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp h.2
    change Ψ g t ((((h : G0Proj N) : PSL(2, ℤ)) • z)) = Ψ g t z
    rw [← hn, T_G0Proj_zpow_smul]
    let A : SL(2, ℤ) := ModularGroup.T ^ n
    have hA : (A : Matrix (Fin 2) (Fin 2) ℤ) = Matrix.of ![![1, n], ![0, 1]] :=
      ModularGroup.coe_T_zpow n
    have hTn : A ∈ Gamma1 N := by simp [Gamma1_mem, hA]
    have hf_per : f ((n : ℝ) +ᵥ z) = f z := by
      have hslash := SlashInvariantFormClass.slash_action_eq f (mapGL ℝ A)
        (Subgroup.mem_map_of_mem (mapGL ℝ) hTn)
      change ⇑f ∣[(k : ℤ)] A = ⇑f at hslash
      have h1 := congrFun hslash z
      have hsm : A • z = (n : ℝ) +ᵥ z := by
        rw [← UpperHalfPlane.pslMk_smul, ← UpperHalfPlane.psl2zToPSL2R_smul, psl2zToPSL2R_mk,
          TauCeti.UpperHalfPlane.sl2zToPSL2R_T_zpow, TauCeti.UpperHalfPlane.upperRightHom_smul]
      rw [ModularForm.SL_slash_apply, hsm,
        show denom (A : GL (Fin 2) ℝ) z = 1 by simp [denom, hA], one_zpow, mul_one] at h1
      exact h1
    simp [Ψ, hf_per, UpperHalfPlane.vadd_im]
  have hint_halfG : IntegrableOn (fun t : ℝ ↦ (2 : ℝ)⁻¹ * (t ^ (σ - 1) * G t)) (Ioi 0) volume :=
    IntegrableOn.congr_fun ((integrable_finsetSum _ hint_d).const_mul (2 : ℝ)⁻¹) (fun t _ ↦ by
      simp only [G, Finset.mul_sum]
      exact Finset.sum_congr rfl fun d _ ↦ by ring) measurableSet_Ioi
  have hlhs_nn : 0 ≤ ∫ t in Ioi (0 : ℝ), (2 : ℝ)⁻¹ * (t ^ (σ - 1) * G t) :=
    setIntegral_nonneg measurableSet_Ioi fun t (ht : 0 < t) ↦
      mul_nonneg (by positivity) (mul_nonneg (Real.rpow_nonneg ht.le _) (hGt_eq ht).1)
  have hG1 := Real.Gamma_pos_of_pos hσ_pos
  have hG2 := Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k] : 0 < σ + (k : ℝ) - 1)
  have hlint_eq : ENNReal.ofReal (∫ t in Ioi (0 : ℝ), (2 : ℝ)⁻¹ * (t ^ (σ - 1) * G t)) =
      ENNReal.ofReal ((N : ℝ) ^ σ * Real.pi ^ (-σ) * Real.Gamma σ *
        (4 * Real.pi) ^ (-(σ + (k : ℝ) - 1)) * Real.Gamma (σ + (k : ℝ) - 1) *
        (∑' g : {g : ℕ // 0 < g ∧ Nat.Coprime g N}, (g.1 : ℝ) ^ (-(2 * σ))) *
        (∑' n : ℕ, ‖(qExpansion 1 f).coeff n‖ ^ 2 * (n : ℝ) ^ (-(σ + (k : ℝ) - 1)))) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_halfG
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) ↦
        mul_nonneg (by positivity) (mul_nonneg (Real.rpow_nonneg ht.le _) (hGt_eq ht).1)),
      setLIntegral_congr_fun (g := fun t ↦ ∑' g : {g : ℕ // 0 < g ∧ Nat.Coprime g N},
        ∫⁻ z in openUnitStrip, ENNReal.ofReal (t ^ (σ - 1)) * Ψ g t z) measurableSet_Ioi
        fun t (ht : 0 < t) ↦ by
          rw [show (2 : ℝ)⁻¹ * (t ^ (σ - 1) * G t) = t ^ (σ - 1) * ((2 : ℝ)⁻¹ * G t) by ring,
            ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _), hunfold_t ht, ← ENNReal.tsum_mul_left]
          exact tsum_congr fun g ↦
            (lintegral_const_mul (ENNReal.ofReal (t ^ (σ - 1))) (hΨ_meas_z g t)).symm,
      lintegral_tsum fun g ↦ (hΨ_meas g).lintegral_prod_right'.aemeasurable]
    have hg_eval : ∀ g : {g : ℕ // 0 < g ∧ Nat.Coprime g N},
        (∫⁻ t in Ioi (0 : ℝ), ∫⁻ z in openUnitStrip, ENNReal.ofReal (t ^ (σ - 1)) * Ψ g t z) =
          ENNReal.ofReal ((N : ℝ) ^ σ * Real.pi ^ (-σ) * Real.Gamma σ * (g.1 : ℝ) ^ (-(2 * σ)) *
            ((4 * Real.pi) ^ (-(σ + (k : ℝ) - 1)) * Real.Gamma (σ + (k : ℝ) - 1) *
              ∑' n : ℕ, ‖(qExpansion 1 f).coeff n‖ ^ 2 * (n : ℝ) ^ (-(σ + (k : ℝ) - 1)))) :=
      fun g ↦ by
        rw [lintegral_lintegral_swap (hΨ_meas g).aemeasurable]
        have hz_eval : ∀ z : ℍ, (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (σ - 1)) * Ψ g t z) =
            ENNReal.ofReal ((N : ℝ) ^ σ * Real.pi ^ (-σ) * Real.Gamma σ * (g.1 : ℝ) ^ (-(2 * σ))) *
              ENNReal.ofReal (Complex.normSq (f z) * z.im ^ (σ + (k : ℝ))) := fun z ↦ by
          let r : ℝ := Real.pi * (g.1 : ℝ) ^ 2 / ((N : ℝ) * z.im)
          have hg_pos : 0 < (g.1 : ℝ) := Nat.cast_pos.mpr g.2.1
          have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
          have hr_pos : 0 < r := by positivity
          have hmeas_rexp : Measurable (fun t : ℝ ↦
              ENNReal.ofReal (t ^ (σ - 1) * Real.exp (-(r * t)))) :=
            ENNReal.measurable_ofReal.comp (by fun_prop)
          rw [setLIntegral_congr_fun (g := fun t ↦
                ENNReal.ofReal (Complex.normSq (f z) * z.im ^ (k : ℤ)) *
                  ENNReal.ofReal (t ^ (σ - 1) * Real.exp (-(r * t))))
              measurableSet_Ioi fun t (ht : 0 < t) ↦ by
                dsimp only [Ψ, r]
                rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _), ← ENNReal.ofReal_mul
                  (mul_nonneg (Complex.normSq_nonneg _) (zpow_nonneg z.im_pos.le _))]
                congr 1
                rw [show -Real.pi * (g.1 : ℝ) ^ 2 * t / ((N : ℝ) * z.im) =
                  -(Real.pi * (g.1 : ℝ) ^ 2 / ((N : ℝ) * z.im) * t) by ring]
                ring,
            lintegral_const_mul _ hmeas_rexp,
            lintegral_ofReal_rpow_mul_exp_neg hσ_pos hr_pos,
            ← ENNReal.ofReal_mul (mul_nonneg (Complex.normSq_nonneg _) (zpow_nonneg z.im_pos.le _)),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have h1r : r ^ (-σ) =
              (N : ℝ) ^ σ * z.im ^ σ * Real.pi ^ (-σ) * (g.1 : ℝ) ^ (-(2 * σ)) := by
            rw [Real.rpow_neg hr_pos.le, ← Real.inv_rpow hr_pos.le,
              show r⁻¹ = (N : ℝ) * z.im * (Real.pi⁻¹ * ((g.1 : ℝ) ^ 2)⁻¹) by
                dsimp only [r]
                field_simp [Real.pi_ne_zero, hg_pos.ne', hN_pos.ne', z.im_ne_zero],
              Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow hN_pos.le z.im_pos.le, Real.mul_rpow (by positivity) (by positivity),
              Real.inv_rpow Real.pi_pos.le, ← Real.rpow_neg Real.pi_pos.le,
              Real.inv_rpow (sq_nonneg _), ← Real.rpow_natCast (g.1 : ℝ) 2,
              ← Real.rpow_mul hg_pos.le, ← Real.rpow_neg hg_pos.le]
            push_cast
            ring
          rw [show Complex.normSq (f z) * z.im ^ (k : ℤ) * (r ^ (-σ) * Real.Gamma σ) =
              r ^ (-σ) * Real.Gamma σ * Complex.normSq (f z) * z.im ^ (k : ℤ) by ring, h1r,
            show (N : ℝ) ^ σ * z.im ^ σ * Real.pi ^ (-σ) * (g.1 : ℝ) ^ (-(2 * σ)) * Real.Gamma σ *
                Complex.normSq (f z) * z.im ^ (k : ℤ) =
              (N : ℝ) ^ σ * Real.pi ^ (-σ) * Real.Gamma σ * (g.1 : ℝ) ^ (-(2 * σ)) *
                (Complex.normSq (f z) * (z.im ^ (k : ℤ) * z.im ^ σ)) by ring,
            ← Real.rpow_intCast z.im (k : ℤ), Int.cast_natCast, ← Real.rpow_add z.im_pos, add_comm]
        simp_rw [hz_eval]
        have hmeas_z : Measurable (fun z : ℍ ↦
            ENNReal.ofReal (Complex.normSq (f z) * z.im ^ (σ + (k : ℝ)))) :=
          ENNReal.measurable_ofReal.comp
            ((Complex.continuous_normSq.comp (ModularFormClass.continuous f)).mul
              (UpperHalfPlane.continuous_im.rpow_const fun z ↦ Or.inl z.im_ne_zero)).measurable
        rw [lintegral_const_mul _ hmeas_z, strip_lintegral_normSq_im_rpow f hσ,
          ← ENNReal.ofReal_mul (by positivity)]
    rw [tsum_congr hg_eval]
    have hsum_g : Summable fun g : {g : ℕ // 0 < g ∧ Nat.Coprime g N} ↦
        (g.1 : ℝ) ^ (-(2 * σ)) := by
      have hp : Summable fun n : ℕ ↦ ((n : ℝ) ^ (2 * σ))⁻¹ :=
        Real.summable_nat_rpow_inv.mpr (by linarith)
      exact (hp.comp_injective Subtype.val_injective).congr fun g ↦ by
        simp [Function.comp_apply, Real.rpow_neg (Nat.cast_nonneg g.1)]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
      ((hsum_g.mul_left ((N : ℝ) ^ σ * Real.pi ^ (-σ) * Real.Gamma σ)).mul_right _)]
    congr 1
    simp_rw [mul_assoc ((N : ℝ) ^ σ * Real.pi ^ (-σ) * Real.Gamma σ)]
    rw [tsum_mul_left, tsum_mul_right]
    ring
  have hrhs_nn : 0 ≤ (N : ℝ) ^ σ * Real.pi ^ (-σ) * Real.Gamma σ *
      (4 * Real.pi) ^ (-(σ + (k : ℝ) - 1)) * Real.Gamma (σ + (k : ℝ) - 1) *
      (∑' g : {g : ℕ // 0 < g ∧ Nat.Coprime g N}, (g.1 : ℝ) ^ (-(2 * σ))) *
      (∑' n : ℕ, ‖(qExpansion 1 f).coeff n‖ ^ 2 * (n : ℝ) ^ (-(σ + (k : ℝ) - 1))) :=
    mul_nonneg (mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ by positivity))
      (tsum_nonneg fun _ ↦ by positivity)
  have hreal_eq := (ENNReal.ofReal_eq_ofReal_iff hlhs_nn hrhs_nn).mp hlint_eq
  have hLF_eq : (((∑' g : {g : ℕ // 0 < g ∧ Nat.Coprime g N}, (g.1 : ℝ) ^ (-(2 * σ))) : ℝ) : ℂ) =
      (1 : DirichletCharacter ℂ N).LFunction (2 * (σ : ℂ)) := by
    have h2σ : 1 < (2 * (σ : ℂ)).re := by
      simp only [mul_re, re_ofNat, ofReal_re, im_ofNat, ofReal_im, mul_zero, sub_zero]
      linarith
    rw [DirichletCharacter.LFunction_eq_LSeries _ h2σ, LSeries, Complex.ofReal_tsum]
    change (∑' x : ↑{g : ℕ | 0 < g ∧ Nat.Coprime g N}, (((x.1 : ℝ) ^ (-(2 * σ)) : ℝ) : ℂ)) = _
    rw [tsum_subtype {g : ℕ | 0 < g ∧ Nat.Coprime g N}
      (fun g : ℕ ↦ (((g : ℝ) ^ (-(2 * σ)) : ℝ) : ℂ))]
    refine tsum_congr fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
      rw [LSeries.term_of_ne_zero hn]
      by_cases hcop : Nat.Coprime n N
      · rw [Set.indicator_of_mem (s := {g : ℕ | 0 < g ∧ Nat.Coprime g N}) ⟨hn_pos, hcop⟩,
          show (1 : DirichletCharacter ℂ N) n = 1 from
            MulChar.one_apply ((ZMod.isUnit_iff_coprime n N).mpr hcop), one_div,
          Complex.ofReal_cpow (Nat.cast_nonneg n)]
        push_cast
        rw [Complex.cpow_neg]
      · simp [hn_pos, hcop, show (1 : DirichletCharacter ℂ N) n = 0 from
          MulChar.map_nonunit _ fun hu ↦ hcop ((ZMod.isUnit_iff_coprime n N).mp hu)]
  have hNS_eq : (((∑' n : ℕ, ‖(qExpansion 1 f).coeff n‖ ^ 2 *
      (n : ℝ) ^ (-(σ + (k : ℝ) - 1))) : ℝ) : ℂ) = normSqCoeffLSeries f (σ : ℂ) := by
    rw [normSqCoeffLSeries_def, LSeries, Complex.ofReal_tsum]
    refine tsum_congr fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [CuspFormClass.qExpansion_coeff_zero f zero_lt_one h1per]
    · rw [LSeries.term_of_ne_zero hn, Complex.ofReal_mul,
        Complex.ofReal_cpow (Nat.cast_nonneg n), div_eq_mul_inv]
      push_cast
      rw [Complex.cpow_neg]
  have harch_eq : (((Real.pi ^ (-σ) * Real.Gamma σ *
      (4 * Real.pi) ^ (-(σ + (k : ℝ) - 1)) * Real.Gamma (σ + (k : ℝ) - 1)) : ℝ) : ℂ) =
      rankinSelbergArchFactor k (σ : ℂ) := by
    rw [rankinSelbergArchFactor_def]
    simp only [Complex.ofReal_mul]
    rw [Complex.ofReal_cpow Real.pi_pos.le, ← Complex.Gamma_ofReal,
      Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ 4 * Real.pi), ← Complex.Gamma_ofReal]
    push_cast
    rfl
  have hN_cancel : (N : ℂ) ^ (-(σ : ℂ)) * (((N : ℝ) ^ σ : ℝ) : ℂ) = 1 := by
    rw [Complex.ofReal_cpow (Nat.cast_nonneg N), Complex.ofReal_natCast,
      ← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr (NeZero.ne N)), neg_add_cancel,
      Complex.cpow_zero]
  rw [completedRankinSelberg_def, hsum_int, mul_right_comm ((2 : ℂ)⁻¹),
    show (2 : ℂ)⁻¹ * ((∫ t in Ioi (0 : ℝ), t ^ (σ - 1) * G t : ℝ) : ℂ) =
      ((∫ t in Ioi (0 : ℝ), (2 : ℝ)⁻¹ * (t ^ (σ - 1) * G t) : ℝ) : ℂ) by
      rw [MeasureTheory.integral_const_mul]
      push_cast
      rfl,
    hreal_eq, ← harch_eq]
  simp only [Complex.ofReal_mul]
  rw [hLF_eq, hNS_eq]
  linear_combination
    (((Real.pi ^ (-σ) : ℝ) : ℂ) * (Real.Gamma σ : ℂ) *
      (((4 * Real.pi) ^ (-(σ + (k : ℝ) - 1)) : ℝ) : ℂ) * (Real.Gamma (σ + (k : ℝ) - 1) : ℂ) *
      (1 : DirichletCharacter ℂ N).LFunction (2 * (σ : ℂ)) * normSqCoeffLSeries f (σ : ℂ)) *
      hN_cancel

/-- **Rankin–Selberg Dirichlet-series unfolding**: for any cusp form
$f \in S_k(\Gamma_1(N), \chi)$ of weight $k \ge 1$ and nebentypus $\chi$, and any
$s \in \mathbb{C}$ with $\mathrm{Re}(s) > 1$,
$$R_f(s) = L(2 s, \mathbf{1}_N) \sum_{n = 1}^{\infty} \frac{\|a_n(f)\|^2}{n^{s + k - 1}}.$$ -/
theorem rankinSelbergContinuation_eq_LFunction_mul_normSqCoeffLSeries
    {N : ℕ} [NeZero N] {k : ℕ} (hk : 1 ≤ k) {χ : (ZMod N)ˣ →* ℂˣ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) (k : ℤ))
    (hfχ : f ∈ TauCeti.cuspFormCharSpace (N := N) (k : ℤ) χ) {s : ℂ} (hs : 1 < s.re) :
    rankinSelbergContinuation f s =
      (1 : DirichletCharacter ℂ N).LFunction (2 * s) * normSqCoeffLSeries f s := by
  let U : Set ℂ := {z : ℂ | 1 < z.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conv : Convex ℝ U := fun x hx y hy a b ha hb hab ↦ by
    simp only [U, Set.mem_ofPred_eq, add_re, real_smul, mul_re, ofReal_re, ofReal_im,
      zero_mul, sub_zero] at hx hy ⊢
    rcases ha.eq_or_lt with rfl | ha_pos
    · rw [zero_add] at hab
      subst hab
      linarith
    · linarith [lt_mul_of_one_lt_right ha_pos hx, le_mul_of_one_le_right hb hy.le]
  have hdiff_lhs : DifferentiableOn ℂ (rankinSelbergContinuation f) U := fun z hz ↦
    (differentiableAt_rankinSelbergContinuation hk f (zero_lt_one.trans hz)
      (fun h1 ↦ by simp [U, h1] at hz)).differentiableWithinAt
  have hdiff_L : DifferentiableOn ℂ
      (fun z : ℂ ↦ (1 : DirichletCharacter ℂ N).LFunction (2 * z)) U := fun z hz ↦ by
    have hdiff_W : DifferentiableOn ℂ (1 : DirichletCharacter ℂ N).LFunction U :=
      ((LSeries_differentiableOn _).mono fun w hw ↦
        (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy ↦
          ZMod.LSeriesSummable_of_one_lt_re (1 : DirichletCharacter ℂ N)
            (by simpa using hy)).trans_lt (EReal.coe_lt_coe_iff.mpr hw)).congr
        fun w hw ↦ DirichletCharacter.LFunction_eq_LSeries _ hw
    have h2z : 2 * z ∈ U := by
      simp only [U, Set.mem_ofPred_eq, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero]
      linarith [show 1 < z.re from hz]
    exact ((hdiff_W.differentiableAt (hU_open.mem_nhds h2z)).comp z
      (differentiableAt_id.const_mul 2)).differentiableWithinAt
  have hdiff_rhs : DifferentiableOn ℂ
      (fun z : ℂ ↦ (1 : DirichletCharacter ℂ N).LFunction (2 * z) * normSqCoeffLSeries f z) U :=
    hdiff_L.mul fun z hz ↦ (differentiableAt_normSqCoeffLSeries f hz).differentiableWithinAt
  have hfreq : ∃ᶠ z in 𝓝[≠] (2 : ℂ), rankinSelbergContinuation f z =
      (1 : DirichletCharacter ℂ N).LFunction (2 * z) * normSqCoeffLSeries f z := by
    let u : ℕ → ℂ := fun m ↦ (((2 : ℝ) + 1 / ((m : ℝ) + 1) : ℝ) : ℂ)
    have hu_tend : Tendsto u atTop (𝓝[≠] (2 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun m ↦ ?_⟩
      · have hc := (Complex.continuous_ofReal.tendsto 2).comp
          (show Tendsto (fun m : ℕ ↦ (2 : ℝ) + 1 / ((m : ℝ) + 1)) atTop (𝓝 2) by
            simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
        rwa [Complex.ofReal_ofNat] at hc
      · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, u]
        exact_mod_cast (by linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity] :
          (2 : ℝ) < (2 : ℝ) + 1 / ((m : ℝ) + 1)).ne'
    refine hu_tend.frequently ((Eventually.of_forall fun m : ℕ ↦ ?_).frequently)
    let σ : ℝ := (2 : ℝ) + 1 / ((m : ℝ) + 1)
    have hσ : 1 < σ := by linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity]
    have harch_ne := rankinSelbergArchFactor_ne_zero (s := (σ : ℂ)) hk
      (by simpa using zero_lt_one.trans hσ)
    change rankinSelbergContinuation f (σ : ℂ) =
      (1 : DirichletCharacter ℂ N).LFunction (2 * (σ : ℂ)) * normSqCoeffLSeries f (σ : ℂ)
    rw [rankinSelbergContinuation_def, completedRankinSelberg_real_gt_one f hfχ hσ,
      mul_assoc, mul_comm (rankinSelbergArchFactor k (σ : ℂ)), mul_div_assoc,
      div_self harch_ne, mul_one]
  exact (hdiff_lhs.analyticOnNhd hU_open).eqOn_of_preconnected_of_frequently_eq
    (hdiff_rhs.analyticOnNhd hU_open) hU_conv.isPreconnected (by simp [U] : (2 : ℂ) ∈ U) hfreq hs
end Unfolding

/-! ### 2. Entire Regularized Pole Extension -/

section EntireReg
/-- Entire extension of $(s - 1) R_f(s)$ to all of $\mathbb{C}$, canceling the kinematic Mellin
pole at $s = 0$ against the simple zero of `Complex.Gamma⁻¹` via
$\frac{1}{s \Gamma(s)} = \frac{1}{\Gamma(s + 1)}$. -/
def entireRankinSelbergReg {N : ℕ} [NeZero N] {k : ℕ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) (k : ℤ)) (s : ℂ) : ℂ :=
  (2 : ℂ)⁻¹ * (N : ℂ) ^ (-s) * (Real.pi : ℂ) ^ s * (4 * Real.pi : ℂ) ^ (s + (k : ℂ) - 1) *
    (Complex.Gamma (s + (k : ℂ) - 1))⁻¹ * ∑ d ∈ N.divisors.attach,
      (ArithmeticFunction.moebius d.1 : ℂ) * (d.1 : ℂ) ^ (-s) *
        (((s - 1) * (thetaWeakFEPair f (N / d.1)
            (Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) (Nat.dvd_of_mem_divisors d.2))
              (Nat.pos_of_mem_divisors d.2))).Λ₀ s + gamma0PeterssonSelf f) * (Complex.Gamma s)⁻¹ -
          (s - 1) * gamma0PeterssonSelf f * (Complex.Gamma (s + 1))⁻¹)
/-- Definitional unfolding of `ModularForm.entireRankinSelbergReg`. -/
theorem entireRankinSelbergReg_def {N : ℕ} [NeZero N] {k : ℕ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) (k : ℤ)) (s : ℂ) :
    entireRankinSelbergReg f s =
      (2 : ℂ)⁻¹ * (N : ℂ) ^ (-s) * (Real.pi : ℂ) ^ s * (4 * Real.pi : ℂ) ^ (s + (k : ℂ) - 1) *
        (Complex.Gamma (s + (k : ℂ) - 1))⁻¹ * ∑ d ∈ N.divisors.attach,
          (ArithmeticFunction.moebius d.1 : ℂ) * (d.1 : ℂ) ^ (-s) *
            (((s - 1) * (thetaWeakFEPair f (N / d.1)
                (Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) (Nat.dvd_of_mem_divisors d.2))
                  (Nat.pos_of_mem_divisors d.2))).Λ₀ s + gamma0PeterssonSelf f) *
                (Complex.Gamma s)⁻¹ -
              (s - 1) * gamma0PeterssonSelf f * (Complex.Gamma (s + 1))⁻¹) := by
  unfold entireRankinSelbergReg
  rfl
/-- At the zero cusp form $f = 0$, `entireRankinSelbergReg 0 s = 0` identically. -/
@[simp]
theorem entireRankinSelbergReg_zero_cuspForm {N : ℕ} [NeZero N] {k : ℕ} (s : ℂ) :
    entireRankinSelbergReg (0 : CuspForm ((Gamma1 N).map (mapGL ℝ)) (k : ℤ)) s = 0 := by
  let zf : CuspForm ((Gamma1 N).map (mapGL ℝ)) (k : ℤ) := 0
  have hpet0 : gamma0PeterssonSelf zf = 0 := by simp [zf, gamma0PeterssonSelf_def]
  have hΛ0 : ∀ (M : ℕ) (hM : 0 < M), (thetaWeakFEPair zf M hM).Λ₀ s = 0 := fun M hM ↦ by
    let P := thetaWeakFEPair zf M hM
    have hP_f : ∀ {t : ℝ}, 0 < t → P.f t = 0 := fun {t} ht ↦ by
      rw [thetaWeakFEPair_f, scaledLatticeThetaIntegral_of_pos zf hM ht]
      simp [zf]
    rw [WeakFEPair.Λ₀, mellin]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t (ht : 0 < t) ↦ ?_
    rw [WeakFEPair.f_modif, Pi.add_apply, Set.indicator_apply, Set.indicator_apply,
      hP_f ht, thetaWeakFEPair_f₀, thetaWeakFEPair_g₀, hpet0]
    simp
  rw [entireRankinSelbergReg_def]
  suffices hsum : (∑ d ∈ N.divisors.attach,
      (ArithmeticFunction.moebius d.1 : ℂ) * (d.1 : ℂ) ^ (-s) *
        (((s - 1) * (thetaWeakFEPair zf (N / d.1) (divPos d.2)).Λ₀ s + gamma0PeterssonSelf zf) *
          (Complex.Gamma s)⁻¹ - (s - 1) * gamma0PeterssonSelf zf * (Complex.Gamma (s + 1))⁻¹)) =
      0 by
    change _ * _ = 0
    rw [hsum, mul_zero]
  exact Finset.sum_eq_zero fun d _ ↦ by simp [hΛ0 _ (divPos d.2), hpet0]
private lemma differentiable_pos_cpow {c : ℝ} (hc : 0 < c) {g : ℂ → ℂ} (hg : Differentiable ℂ g) :
    Differentiable ℂ fun s : ℂ ↦ (c : ℂ) ^ (g s) := by
  rw [show (fun s : ℂ ↦ (c : ℂ) ^ (g s)) = fun s : ℂ ↦ Complex.exp (Complex.log c * g s) from
    funext fun s ↦ Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hc.ne') (g s)]
  exact ((differentiable_const _).mul hg).cexp
/-- `ModularForm.entireRankinSelbergReg f` is entire (`Differentiable ℂ`) on all of $\mathbb{C}$. -/
theorem differentiable_entireRankinSelbergReg {N : ℕ} [NeZero N] {k : ℕ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) (k : ℤ)) :
    Differentiable ℂ (entireRankinSelbergReg f) := by
  have hN : Differentiable ℂ fun s : ℂ ↦ (N : ℂ) ^ (-s) := by
    simpa using differentiable_pos_cpow (Nat.cast_pos.mpr (NeZero.pos N)) differentiable_id.neg
  have hπ := differentiable_pos_cpow Real.pi_pos differentiable_id
  have h4π : Differentiable ℂ fun s : ℂ ↦ (4 * Real.pi : ℂ) ^ (s + (k : ℂ) - 1) := by
    rw [show (fun s : ℂ ↦ (4 * Real.pi : ℂ) ^ (s + (k : ℂ) - 1)) =
      fun s : ℂ ↦ ((4 * Real.pi : ℝ) : ℂ) ^ (s + (k : ℂ) - 1) by
        push_cast
        rfl]
    exact differentiable_pos_cpow (by positivity) ((differentiable_id.add_const _).sub_const _)
  have hGsk := Complex.differentiable_one_div_Gamma.comp
    ((differentiable_id.add_const (k : ℂ)).sub_const 1)
  have hGs := Complex.differentiable_one_div_Gamma
  have hGs1 := Complex.differentiable_one_div_Gamma.comp (differentiable_id.add_const 1)
  refine (((((differentiable_const _).mul hN).mul hπ).mul h4π).mul hGsk).mul
    (Differentiable.fun_sum fun d _ ↦ ?_)
  have hd : Differentiable ℂ fun s : ℂ ↦ (d.1 : ℂ) ^ (-s) := by
    simpa using differentiable_pos_cpow
      (Nat.cast_pos.mpr (Nat.pos_of_mem_divisors d.2)) differentiable_id.neg
  let P := thetaWeakFEPair f (N / d.1) (divPos d.2)
  exact ((differentiable_const _).mul hd).mul
    (((((differentiable_id.sub_const 1).mul P.differentiable_Λ₀).add_const _).mul hGs).sub
      (((differentiable_id.sub_const 1).mul_const _).mul hGs1))
/-- Away from $\{0, 1\}$, `entireRankinSelbergReg f s` equals $(s - 1) R_f(s)$. -/
theorem entireRankinSelbergReg_eq_sub_one_mul {N : ℕ} [NeZero N] {k : ℕ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) (k : ℤ)) {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    entireRankinSelbergReg f s = (s - 1) * rankinSelbergContinuation f s := by
  have h1s : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  rw [entireRankinSelbergReg_def, rankinSelbergContinuation_def, completedRankinSelberg_def,
    rankinSelbergArchFactor_def, div_eq_mul_inv]
  have hGs1 : (Complex.Gamma (s + 1))⁻¹ = s⁻¹ * (Complex.Gamma s)⁻¹ := by
    rw [Complex.Gamma_add_one s hs0, mul_inv]
  have hπ_inv : ((Real.pi : ℂ) ^ (-s))⁻¹ = (Real.pi : ℂ) ^ s := by rw [Complex.cpow_neg, inv_inv]
  have h4π_inv : ((4 * Real.pi : ℂ) ^ (-(s + (k : ℂ) - 1)))⁻¹ =
      (4 * Real.pi : ℂ) ^ (s + (k : ℂ) - 1) := by rw [Complex.cpow_neg, inv_inv]
  simp only [mul_inv, hπ_inv, h4π_inv, hGs1]
  have hsum : (∑ d ∈ N.divisors.attach, (ArithmeticFunction.moebius d.1 : ℂ) * (d.1 : ℂ) ^ (-s) *
        (((s - 1) * (thetaWeakFEPair f (N / d.1) (divPos d.2)).Λ₀ s + gamma0PeterssonSelf f) *
          (Complex.Gamma s)⁻¹ - (s - 1) * gamma0PeterssonSelf f * (s⁻¹ * (Complex.Gamma s)⁻¹))) =
      (s - 1) * (∑ d ∈ N.divisors.attach, (ArithmeticFunction.moebius d.1 : ℂ) * (d.1 : ℂ) ^ (-s) *
        (thetaWeakFEPair f (N / d.1) (divPos d.2)).Λ s) * (Complex.Gamma s)⁻¹ := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    let P := thetaWeakFEPair f (N / d.1) (divPos d.2)
    have hΛ : P.Λ s = P.Λ₀ s - s⁻¹ * gamma0PeterssonSelf f -
        (1 / (1 - s)) * gamma0PeterssonSelf f := by
      simp [WeakFEPair.Λ, P, thetaWeakFEPair_f₀, thetaWeakFEPair_g₀, thetaWeakFEPair_k,
        thetaWeakFEPair_ε, one_div]
    change (ArithmeticFunction.moebius d.1 : ℂ) * (d.1 : ℂ) ^ (-s) *
        (((s - 1) * P.Λ₀ s + gamma0PeterssonSelf f) * (Complex.Gamma s)⁻¹ -
          (s - 1) * gamma0PeterssonSelf f * (s⁻¹ * (Complex.Gamma s)⁻¹)) =
      (s - 1) * ((ArithmeticFunction.moebius d.1 : ℂ) * (d.1 : ℂ) ^ (-s) * P.Λ s) *
        (Complex.Gamma s)⁻¹
    rw [hΛ]
    field_simp [hs0, h1s]
    ring
  rw [hsum]
  ring
/-- Concrete level-$1$, weight-$12$ non-vacuity witness: there exists a nonzero cusp form
$f \in S_{12}(\Gamma_1(1))$ whose entire regularized Rankin–Selberg continuation is nonzero at
$s = 1$. -/
theorem exists_cuspForm_entireRankinSelbergReg_one_ne_zero :
    ∃ f : CuspForm ((Gamma1 1).map (mapGL ℝ)) (12 : ℤ),
      f ≠ 0 ∧ entireRankinSelbergReg (N := 1) (k := 12) f 1 ≠ 0 := by
  let f : CuspForm ((Gamma1 1).map (mapGL ℝ)) (12 : ℤ) :=
    CuspForm.discriminant.restrict (Subgroup.map_le_range (mapGL ℝ) (Gamma1 1))
  have hf_ne : f ≠ 0 := fun h0 ↦ ModularForm.discriminant_ne_zero UpperHalfPlane.I
    (by simpa [f] using congrArg (fun g : CuspForm ((Gamma1 1).map (mapGL ℝ)) (12 : ℤ) ↦
      g UpperHalfPlane.I) h0)
  refine ⟨f, hf_ne, ?_⟩
  have hGamma0 : Gamma0 1 = Gamma1 1 := Subgroup.ext fun γ ↦ by
    simp [Gamma1_mem, Subsingleton.elim (γ 0 0 : ZMod 1) 1,
      Subsingleton.elim (γ 1 1 : ZMod 1) 1, Subsingleton.elim (γ 1 0 : ZMod 1) 0]
  have hpet_eq : gamma0PeterssonSelf f = CuspForm.peterssonInnerCosets f f := by
    rw [gamma0PeterssonSelf_def, CuspForm.peterssonInnerCosets_def, Complex.ofReal_sum]
    have hcongr : ∀ (Γ₁ Γ₂ : Subgroup SL(2, ℤ)) [Γ₁.FiniteIndex] [Γ₂.FiniteIndex] (_ : Γ₁ = Γ₂),
        (∑ q : SL(2, ℤ) ⧸ Γ₁.withCenter, ((∫ τ in ModularGroup.fd,
          Complex.normSq ((⇑f ∣[(12 : ℤ)] (q.out)⁻¹) τ) * τ.im ^ (12 : ℤ) : ℝ) : ℂ)) =
        ∑ q : SL(2, ℤ) ⧸ Γ₂.withCenter, UpperHalfPlane.peterssonInner (12 : ℤ) ModularGroup.fd
          (⇑f ∣[(12 : ℤ)] (q.out)⁻¹) (⇑f ∣[(12 : ℤ)] (q.out)⁻¹) := by
      rintro Γ₁ _ _ _ rfl
      exact Finset.sum_congr rfl fun q _ ↦
        (UpperHalfPlane.peterssonInner_self_eq_ofReal (12 : ℤ) ModularGroup.fd _).symm
    exact hcongr (Gamma0 1) (Gamma1 1) hGamma0
  have hpet_ne : gamma0PeterssonSelf f ≠ 0 :=
    fun h0 ↦ hf_ne (CuspForm.peterssonInnerCosets_definite f (hpet_eq ▸ h0))
  have hatt : (1 : ℕ).divisors.attach = {⟨1, by simp⟩} := Finset.ext fun x ↦ by
    simp only [Finset.mem_attach, Finset.mem_singleton, Subtype.ext_iff, true_iff]
    simpa [Nat.divisors_one] using x.2
  rw [entireRankinSelbergReg_def, hatt, Finset.sum_singleton]
  simp only [Nat.cast_one, Complex.one_cpow, sub_self, zero_mul, zero_add, sub_zero,
    Complex.Gamma_one, inv_one, mul_one, ArithmeticFunction.moebius_apply_one, Int.cast_one,
    one_mul]
  have hπ_ne : (Real.pi : ℂ) ^ (1 : ℂ) ≠ 0 := by
    rw [Complex.cpow_one]
    exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h4π_ne : (4 * Real.pi : ℂ) ^ ((1 : ℂ) + (12 : ℂ) - 1) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero ((show (4 * Real.pi : ℂ) = ((4 * Real.pi : ℝ) : ℂ) by
      push_cast
      rfl) ▸ Complex.ofReal_ne_zero.mpr (by positivity))]
    exact Complex.exp_ne_zero _
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (inv_ne_zero two_ne_zero) hπ_ne) h4π_ne)
    (inv_ne_zero (Complex.Gamma_ne_zero_of_re_pos (by norm_num)))) hpet_ne
end EntireReg
end ModularForm
