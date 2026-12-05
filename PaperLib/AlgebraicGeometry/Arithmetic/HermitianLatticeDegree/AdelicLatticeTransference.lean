/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.Arithmetic.HermitianLatticeDegree.BostMorphismSlope
public import PaperLib.AlgebraicGeometry.Arithmetic.HermitianLatticeDegree.MinkowskiSuccessiveMinima

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dual.Lemmas
import PaperLib.NumberTheory.GeometryOfNumbers.BanaszczykTransference
import TauCeti.Algebra.Module.ZLattice.Covolume

/-!
# Adelic Dual-Lattice Transference Inequalities over Number Fields

For an adelic Hermitian lattice $\overline{E}$ of rank $r = \dim_K V > 0$ over a number field $K$
of degree $d = [K : \mathbb{Q}]$ and discriminant $\Delta_K$, we prove:
1. **Dual Slope & Minima Comparison**: $-\log \lambda_0(\overline{E}) \le
   \widehat{\mu}_{K,\max}(\overline{E}) = -\widehat{\mu}_{K,\min}(\overline{E}^\vee) \le
   \log \lambda_{r-1}(\overline{E}^\vee)$ and the Bost–Gaudron upper gap bound.
2. **Adelic Banaszczyk–Gaudron Transference**: with $C(K) := d\lvert\Delta_K\rvert^{3/(2d)}$
   (so $C(\mathbb{Q}) = 1$), $1 \le \lambda_k(\overline{E})\lambda_{r-1-k}(\overline{E}^\vee) \le
   C(K) r$ for all $0 \le k < r$, in particular $1 \le \lambda_0(\overline{E})
   \lambda_{r-1}(\overline{E}^\vee) \le C(K) r$.
3. **Exact Dual Families, Sharpness Counterexamples, and Ground Realizations** over $\mathbb{Q}$,
   $\mathbb{Q}(i)$, and $\mathbb{Q}(\zeta_3)$.

## References

* E. Bombieri and J. D. Vaaler, *On Siegel's lemma*, Invent. Math. **73** (1983), 11--32.
* W. Banaszczyk, *New bounds in some transference theorems in the geometry of numbers*,
  Math. Ann. **296** (1993), 625--635.
* J.-B. Bost, *Intrinsic heights of stable varieties and abelian varieties*, Duke Math. J.
  **82** (1996), 21--70.
* É. Gaudron, *Géométrie des nombres adélique et lemmes de Siegel généralisés*,
  Manuscripta Math. **130** (2009), 159--182.
-/

noncomputable section

public section

open IsDedekindDomain MeasureTheory Module NumberField NumberField.InfinitePlace
open scoped Pointwise RealInnerProductSpace nonZeroDivisors TensorProduct

namespace PaperLib.AlgebraicGeometry.Hermitian

/-- Explicit Banaszczyk–Gaudron adelic transference field constant
$C(K) := [K:\mathbb{Q}] \cdot \lvert \Delta_K \rvert^{3 / (2 [K:\mathbb{Q}])}$. -/
@[expose] def banaszczykGaudronConstant (K : Type*) [Field K] [NumberField K] : ℝ :=
  (Module.finrank ℚ K : ℝ) *
    |(NumberField.discr K : ℝ)| ^ ((3 : ℝ) / (2 * (Module.finrank ℚ K : ℝ)))

/-- Over $\mathbb{Q}$, `banaszczykGaudronConstant ℚ = 1` (recovering Banaszczyk's exact factor). -/
@[simp] theorem banaszczykGaudronConstant_rat : banaszczykGaudronConstant ℚ = 1 := by
  rw [banaszczykGaudronConstant, Module.finrank_self, NumberField.discr_rat]; norm_num

/-- Strict positivity of `banaszczykGaudronConstant K`. -/
theorem banaszczykGaudronConstant_pos (K : Type*) [Field K] [NumberField K] :
    0 < banaszczykGaudronConstant K :=
  mul_pos (Nat.cast_pos.mpr Module.finrank_pos)
    (Real.rpow_pos_of_pos (by exact_mod_cast abs_pos.mpr (NumberField.discr_ne_zero K)) _)

private def castArchIso {K V : Type*} [Field K] [NumberField K] [AddCommGroup V] [Module K V]
    {M₁ M₂ : HermitianMetric K V} (h : M₁ = M₂) :
    ambientArchSpace M₁ ≃ₗᵢ[ℝ] ambientArchSpace M₂ := by
  subst h; exact LinearIsometryEquiv.refl ℝ _

private lemma castArchIso_apply {K V : Type*} [Field K] [NumberField K] [AddCommGroup V]
    [Module K V] {M₁ M₂ : HermitianMetric K V} (h : M₁ = M₂) (x : ambientArchSpace M₁) :
    castArchIso h x = cast (congrArg ambientArchSpace h) x := by
  subst h; rfl

private lemma exists_different_nonzero_sup_le (K : Type*) [Field K] [NumberField K] :
    ∃ δ : K, δ ≠ 0 ∧
      δ ∈ (((HermitianLattice.inverseDifferentIdeal K)⁻¹ :
        (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) ∧
      (Finset.univ.sup' Finset.univ_nonempty fun w : InfinitePlace K ↦ w δ) ≤
        |(NumberField.discr K : ℝ)| ^ ((3 : ℝ) / (2 * (Module.finrank ℚ K : ℝ))) := by
  let I : (FractionalIdeal (𝓞 K)⁰ K)ˣ := HermitianLattice.inverseDifferentIdeal K
  let D : HermitianLattice K K := (HermitianLattice.trivial K).smulFractionalIdeal I⁻¹
  have hI_norm : -Real.log (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) =
      Real.log |(NumberField.discr K : ℝ)| := by
    have h1 := (HermitianLattice.trivial K).arakelovDeg_serreDual
    rw [HermitianLattice.serreDual_def, HermitianLattice.arakelovDeg_smulFractionalIdeal,
      HermitianLattice.arakelovDeg_dual, show (HermitianLattice.trivial K).dual.rank = 1 by
        rw [HermitianLattice.rank_def, Subspace.dual_finrank_eq, Module.finrank_self],
      show (HermitianLattice.trivial K).rank = 1 by
        rw [HermitianLattice.rank_def, Module.finrank_self], Nat.cast_one, one_mul, one_mul] at h1
    linarith
  have hI_inv_norm : Real.log (FractionalIdeal.absNorm
      ((I⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) : ℝ) =
      Real.log |(NumberField.discr K : ℝ)| := by
    have hmul : (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) *
        (FractionalIdeal.absNorm
          ((I⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) : ℝ) = 1 := by
      exact_mod_cast (map_mul FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K)
        ((I⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K)).symm.trans
        (by rw [← Units.val_mul, mul_inv_cancel]; simp)
    have hpos : ∀ J : (FractionalIdeal (𝓞 K)⁰ K)ˣ,
        (0 : ℝ) < (FractionalIdeal.absNorm (J : FractionalIdeal (𝓞 K)⁰ K) : ℝ) := fun J ↦ by
      exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _)
        (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.ne.mpr (Units.ne_zero J)))
    have hlog := congrArg Real.log hmul
    rw [Real.log_mul (hpos I).ne' (hpos I⁻¹).ne', Real.log_one] at hlog; linarith
  have hD_deg : D.arakelovDeg = -Real.log |(NumberField.discr K : ℝ)| := by
    rw [HermitianLattice.arakelovDeg_smulFractionalIdeal, HermitianLattice.arakelovDeg_trivial,
      show (HermitianLattice.trivial K).rank = 1 by
        rw [HermitianLattice.rank_def, Module.finrank_self], Nat.cast_one, one_mul, hI_inv_norm]
    ring
  have hmink := D.prod_adelicSuccessiveMin_pow_le
  have hrk1 : D.rank = 1 := by rw [HermitianLattice.rank_def, Module.finrank_self]
  let e1 : Fin 1 ≃ Fin (Module.finrank K K) := finCongr (Module.finrank_self K).symm
  have hprod : ∏ i : Fin (Module.finrank K K), D.adelicSuccessiveMin i ^ Module.finrank ℚ K =
      D.adelicSuccessiveMin ⟨0, by rw [Module.finrank_self]; decide⟩ ^ Module.finrank ℚ K := by
    rw [← Fintype.prod_equiv e1 _ _ fun _ ↦ rfl, Fin.prod_univ_one]; rfl
  have hΔ_pos : (0 : ℝ) < |(NumberField.discr K : ℝ)| := by
    exact_mod_cast abs_pos.mpr (NumberField.discr_ne_zero K)
  rw [hprod, hrk1, mul_one, hD_deg, neg_neg, Real.exp_log hΔ_pos] at hmink
  have hpow_le : D.adelicSuccessiveMin ⟨0, by rw [Module.finrank_self]; decide⟩ ^
      Module.finrank ℚ K ≤ |(NumberField.discr K : ℝ)| ^ ((3 : ℝ) / 2) := by
    have hrhs : |(NumberField.discr K : ℝ)| * |(NumberField.discr K : ℝ)| ^ ((1 : ℝ) / 2) =
        |(NumberField.discr K : ℝ)| ^ ((3 : ℝ) / 2) := by
      rw [show |(NumberField.discr K : ℝ)| * |(NumberField.discr K : ℝ)| ^ ((1 : ℝ) / 2) =
        |(NumberField.discr K : ℝ)| ^ (1 : ℝ) * |(NumberField.discr K : ℝ)| ^ ((1 : ℝ) / 2) by
        rw [Real.rpow_one], ← Real.rpow_add hΔ_pos]; norm_num
    refine hmink.trans (by
      simpa only [Nat.cast_one, one_mul, hrhs] using
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (two_pow_div_polydiscVolumeFactor_one_le K) hΔ_pos.le)
          (Real.rpow_nonneg hΔ_pos.le ((1 : ℝ) / 2)))
  have hd_pos : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hlam_le : D.adelicSuccessiveMin ⟨0, by rw [Module.finrank_self]; decide⟩ ≤
      |(NumberField.discr K : ℝ)| ^ ((3 : ℝ) / (2 * (Module.finrank ℚ K : ℝ))) := by
    have hnn := D.adelicSuccessiveMin_nonneg ⟨0, by rw [Module.finrank_self]; decide⟩
    have hrp := Real.rpow_le_rpow (pow_nonneg hnn _) hpow_le (inv_nonneg.mpr hd_pos.le)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnn, mul_inv_cancel₀ hd_pos.ne', Real.rpow_one,
      ← Real.rpow_mul hΔ_pos.le, show (3 : ℝ) / 2 * (Module.finrank ℚ K : ℝ)⁻¹ =
        (3 : ℝ) / (2 * (Module.finrank ℚ K : ℝ)) by ring] at hrp
    exact hrp
  obtain ⟨δ, hδL, hδ0, hδn⟩ := (D.adelicSuccessiveMin_zero_le_iff
    (by rw [Module.finrank_self]; decide) (Real.rpow_nonneg hΔ_pos.le _)).mp hlam_le
  have hδ_mem : δ ∈ ((I⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) := by
    rw [HermitianLattice.smulFractionalIdeal_lattice, HermitianLattice.trivial_def,
      HermitianLattice.ofArakelovDivisor_lattice, ArakelovDivisor.fractionalIdeal_zero,
      Units.val_one] at hδL
    have hmul1 : ((I⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule •
        (1 : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule =
        ((I⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule := by
      change ((I⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule *
        (1 : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule = _
      rw [← FractionalIdeal.coeSubmoduleHom_apply, ← FractionalIdeal.coeSubmoduleHom_apply,
        ← map_mul, mul_one, FractionalIdeal.coeSubmoduleHom_apply]
    rwa [hmul1, FractionalIdeal.mem_coeToSubmodule] at hδL
  have hsup_le : (Finset.univ.sup' Finset.univ_nonempty fun w : InfinitePlace K ↦ w δ) ≤
      D.supPlaceNorm δ := Finset.sup'_le _ _ fun w _ ↦ by
    have h1 := D.placeNorm_le_supPlaceNorm w δ
    rwa [HermitianLattice.placeNorm_smulFractionalIdeal, HermitianLattice.trivial_def,
      HermitianLattice.placeNorm_ofArakelovDivisor, ArakelovDivisor.zero_archNormAt] at h1
  exact ⟨δ, hδ0, hδ_mem, hsup_le.trans hδn⟩

namespace HermitianLattice

section DualSlopeAndMinima

variable {K V : Type*} [Field K] [NumberField K]
variable [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]

/-- Maximal slope duality: $\widehat{\mu}_{\max}(\overline{E}) =
-\widehat{\mu}_{\min}(\overline{E}^\vee)$. -/
theorem muMax_eq_neg_muMin_dual (E : HermitianLattice K V) : E.muMax = -E.dual.muMin := by
  rw [E.muMin_dual, neg_neg]

/-- Field-normalized maximal slope duality:
$\widehat{\mu}_{K,\max}(\overline{E}) = -\widehat{\mu}_{K,\min}(\overline{E}^\vee)$. -/
theorem normMuMax_eq_neg_normMuMin_dual (E : HermitianLattice K V) :
    E.normMuMax = -E.dual.normMuMin := by rw [normMuMax_def, normMuMin_def, E.muMin_dual]; ring

/-- Minimal slope duality: $\widehat{\mu}_{\min}(\overline{E}) =
-\widehat{\mu}_{\max}(\overline{E}^\vee)$. -/
theorem muMin_eq_neg_muMax_dual (E : HermitianLattice K V) : E.muMin = -E.dual.muMax := by
  rw [E.muMax_dual, neg_neg]

/-- Field-normalized minimal slope duality:
$\widehat{\mu}_{K,\min}(\overline{E}) = -\widehat{\mu}_{K,\max}(\overline{E}^\vee)$. -/
theorem normMuMin_eq_neg_normMuMax_dual (E : HermitianLattice K V) :
    E.normMuMin = -E.dual.normMuMax := by rw [normMuMin_def, normMuMax_def, E.muMax_dual]; ring

/-- **First-Minimum Lower Bound from Maximal Slope**:
$-[K:\mathbb{Q}] \log \lambda_0(\overline{E}) \le \widehat{\mu}_{\max}(\overline{E})$. -/
theorem neg_finrank_mul_log_adelicSuccessiveMin_zero_le_muMax (E : HermitianLattice K V)
    (hrk : 0 < Module.finrank K V) :
    -(Module.finrank ℚ K : ℝ) * Real.log (E.adelicSuccessiveMin ⟨0, hrk⟩) ≤ E.muMax := by
  obtain ⟨v, hvL, hv0, hvn⟩ :=
    (E.adelicSuccessiveMin_zero_le_iff hrk (E.adelicSuccessiveMin_nonneg ⟨0, hrk⟩)).mp le_rfl
  let U : Submodule K V := K ∙ v
  have hU_ne : U ≠ ⊥ := fun h ↦
    hv0 ((Submodule.mem_bot K).mp (h ▸ Submodule.mem_span_singleton_self v))
  have hU_rk : (E.subspace U).rank = 1 := by rw [rank_def]; exact finrank_span_singleton hv0
  have hmu : (E.subspace U).arakelovDeg ≤ E.muMax := by
    simpa only [muHat_def, hU_rk, Nat.cast_one, div_one] using E.subspace_muHat_le_muMax hU_ne
  let u : U := ⟨v, Submodule.mem_span_singleton_self v⟩
  have hpow : Real.exp (-(E.subspace U).arakelovDeg) ≤
      E.adelicSuccessiveMin ⟨0, hrk⟩ ^ Module.finrank ℚ K :=
    ((E.subspace U).exp_neg_arakelovDeg_le_prod_placeNorm_of_rank_one hU_rk
        ((E.mem_subspace_lattice U u).mpr hvL) (fun h ↦ hv0 (congrArg Subtype.val h))).trans
      (((E.subspace U).prod_placeNorm_le_supPlaceNorm_pow u).trans
        (by rw [E.supPlaceNorm_subspace U u]
            exact pow_le_pow_left₀ (E.supPlaceNorm_nonneg v) hvn _))
  have hlog := Real.log_le_log (Real.exp_pos _) hpow
  rw [Real.log_exp, Real.log_pow] at hlog; linarith

/-- Field-normalized first-minimum lower bound:
$-\log \lambda_0(\overline{E}) \le \widehat{\mu}_{K,\max}(\overline{E})$. -/
theorem neg_log_adelicSuccessiveMin_zero_le_normMuMax (E : HermitianLattice K V)
    (hrk : 0 < Module.finrank K V) :
    -Real.log (E.adelicSuccessiveMin ⟨0, hrk⟩) ≤ E.normMuMax := by
  have hd : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have h := mul_le_mul_of_nonneg_left
    (E.neg_finrank_mul_log_adelicSuccessiveMin_zero_le_muMax hrk) (inv_nonneg.mpr hd.le)
  rw [normMuMax_def, one_div]
  rwa [show (Module.finrank ℚ K : ℝ)⁻¹ *
      (-(Module.finrank ℚ K : ℝ) * Real.log (E.adelicSuccessiveMin ⟨0, hrk⟩)) =
      -Real.log (E.adelicSuccessiveMin ⟨0, hrk⟩) by field_simp [hd.ne']] at h

/-- **First-Minimum Upper Bound from Maximal Slope (Bost–Gaudron)**:
$[K:\mathbb{Q}] \log \lambda_0(\overline{E}) + \widehat{\mu}_{\max}(\overline{E}) \le
\frac{[K:\mathbb{Q}]}{2}\log r + \frac{1}{2}\log\lvert \Delta_K \rvert$. -/
theorem finrank_mul_log_adelicSuccessiveMin_zero_add_muMax_le (E : HermitianLattice K V)
    (hrk : 0 < Module.finrank K V) :
    (Module.finrank ℚ K : ℝ) * Real.log (E.adelicSuccessiveMin ⟨0, hrk⟩) + E.muMax ≤
      (Module.finrank ℚ K : ℝ) / 2 * Real.log (E.rank : ℝ) +
        (1 / 2 : ℝ) * Real.log |(NumberField.discr K : ℝ)| := by
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  obtain ⟨U, hU_ne, hU_mu⟩ := E.exists_subspace_muHat_eq_muMax (by rwa [E.rank_def])
  have hs_pos : 0 < Module.finrank K U := Submodule.one_le_finrank_iff.mpr hU_ne
  have hs_rk : 0 < (E.subspace U).rank := by rwa [rank_def]
  have hs_le : (E.subspace U).rank ≤ E.rank := by
    rw [rank_def, rank_def]; exact Submodule.finrank_le U
  have hmink := ((E.subspace U).adelic_minkowski_second_theorem_gaudron_unnorm hs_rk).2
  have hsum_ge :
      ((E.subspace U).rank : ℝ) * Real.log (E.adelicSuccessiveMin ⟨0, hrk⟩) ≤
        ∑ i : Fin (Module.finrank K U), Real.log ((E.subspace U).adelicSuccessiveMin i) := by
    calc _ = ∑ _i : Fin (Module.finrank K U), Real.log (E.adelicSuccessiveMin ⟨0, hrk⟩) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, rank_def]
      _ ≤ _ := Finset.sum_le_sum fun i _ ↦ Real.log_le_log (E.adelicSuccessiveMin_pos _)
          ((E.adelicSuccessiveMin_le_subspace U ⟨0, hs_pos⟩).trans
            ((E.subspace U).monotone_adelicSuccessiveMin (show ⟨0, hs_pos⟩ ≤ i from Nat.zero_le _)))
  have hsR : (0 : ℝ) < ((E.subspace U).rank : ℝ) := Nat.cast_pos.mpr hs_rk
  have hdeg : (E.subspace U).arakelovDeg = ((E.subspace U).rank : ℝ) * E.muMax := by
    rw [← hU_mu, (E.subspace U).rank_mul_muHat hs_rk]
  refine le_of_mul_le_mul_left ?_ hsR
  rw [gaudronConstant_def, Nat.cast_mul] at hmink
  have h1 := mul_le_mul_of_nonneg_left hsum_ge (Nat.cast_nonneg (Module.finrank ℚ K))
  have h2 := mul_le_mul_of_nonneg_left (Real.log_le_log hsR (Nat.cast_le.mpr hs_le))
    (show 0 ≤ (Module.finrank ℚ K : ℝ) * ((E.subspace U).rank : ℝ) / 2 by positivity)
  linarith

/-- Field-normalized first-minimum upper bound from maximal slope (Bost–Gaudron):
$\log \lambda_0(\overline{E}) + \widehat{\mu}_{K,\max}(\overline{E}) \le
\frac{1}{2}\log r + \frac{1}{2[K:\mathbb{Q}]}\log\lvert \Delta_K \rvert$. -/
theorem log_adelicSuccessiveMin_zero_add_normMuMax_le (E : HermitianLattice K V)
    (hrk : 0 < Module.finrank K V) :
    Real.log (E.adelicSuccessiveMin ⟨0, hrk⟩) + E.normMuMax ≤
      (1 / 2 : ℝ) * Real.log (E.rank : ℝ) +
        1 / (2 * (Module.finrank ℚ K : ℝ)) * Real.log |(NumberField.discr K : ℝ)| := by
  have hd : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have h := mul_le_mul_of_nonneg_left
    (E.finrank_mul_log_adelicSuccessiveMin_zero_add_muMax_le hrk) (inv_nonneg.mpr hd.le)
  rw [normMuMax_def, one_div]
  have h1 : (Module.finrank ℚ K : ℝ)⁻¹ *
      ((Module.finrank ℚ K : ℝ) * Real.log (E.adelicSuccessiveMin ⟨0, hrk⟩) + E.muMax) =
      Real.log (E.adelicSuccessiveMin ⟨0, hrk⟩) + (Module.finrank ℚ K : ℝ)⁻¹ * E.muMax := by
    field_simp [hd.ne']
  have h2 : (Module.finrank ℚ K : ℝ)⁻¹ *
      ((Module.finrank ℚ K : ℝ) / 2 * Real.log (E.rank : ℝ) +
        (1 / 2 : ℝ) * Real.log |(NumberField.discr K : ℝ)|) =
      (1 / 2 : ℝ) * Real.log (E.rank : ℝ) +
        1 / (2 * (Module.finrank ℚ K : ℝ)) * Real.log |(NumberField.discr K : ℝ)| := by
    field_simp [hd.ne']
  linarith

/-- **Last-Minimum Lower Bound on Minimal Slope**:
$-[K:\mathbb{Q}] \log \lambda_{r-1}(\overline{E}) \le \widehat{\mu}_{\min}(\overline{E})$. -/
theorem neg_finrank_mul_log_adelicSuccessiveMin_last_le_muMin (E : HermitianLattice K V)
    (hrk : 0 < Module.finrank K V) :
    -(Module.finrank ℚ K : ℝ) *
        Real.log (E.adelicSuccessiveMin ⟨Module.finrank K V - 1, Nat.sub_lt hrk one_pos⟩) ≤
      E.muMin := by
  classical
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  obtain ⟨U, hU_lt, hU_mu⟩ := E.exists_quotient_muHat_eq_muMin (by rwa [E.rank_def])
  let Q := E.quotient U
  have hs_pos : 0 < Module.finrank K (V ⧸ U) := by
    have hadd := Submodule.finrank_quotient_add_finrank U
    have hlt : Module.finrank K U < Module.finrank K V := by
      simpa only [finrank_top] using Submodule.finrank_lt_finrank_of_lt hU_lt
    omega
  obtain ⟨v, hv_li, hv_eq⟩ := E.exists_linearIndependent_supPlaceNorm_eq_adelicSuccessiveMin
  have hv_span : Submodule.span K (Set.range fun i ↦ (v i : V)) = ⊤ :=
    Submodule.eq_top_of_finrank_eq ((finrank_span_eq_card hv_li).trans (Fintype.card_fin _))
  let S : Set (V ⧸ U) := Set.range fun i ↦ U.mkQ (v i : V)
  have hS_span : Submodule.span K S = ⊤ := by
    rw [show S = U.mkQ '' (Set.range fun i ↦ (v i : V)) by ext; simp [S],
      ← Submodule.map_span, hv_span, Submodule.map_top, LinearMap.range_eq_top.mpr U.mkQ_surjective]
  obtain ⟨I, hIS, hI_span, hI_li⟩ := exists_linearIndependent K S
  have hI_top : Submodule.span K I = ⊤ := hI_span.trans hS_span
  have hI_fin : I.Finite := (Set.finite_range _).subset hIS
  let _ : Fintype I := hI_fin.fintype
  let bI : Module.Basis I K (V ⧸ U) := Module.Basis.mk hI_li (by
    simpa only [Subtype.range_coe_subtype, Set.ofPred_mem_eq] using hI_top.ge)
  have hcardI : Fintype.card I = Module.finrank K (V ⧸ U) := by
    rw [Module.finrank_eq_card_basis bI]
  let b : Module.Basis (Fin (Module.finrank K (V ⧸ U))) K (V ⧸ U) :=
    bI.reindex (Fintype.equivFinOfCardEq hcardI)
  have hb_mem : ∀ j, ∃ i : Fin (Module.finrank K V), b j = U.mkQ (v i : V) := fun j ↦ by
    have hmem : (b j : V ⧸ U) ∈ I := by
      rw [Module.Basis.reindex_apply, Module.Basis.coe_mk]
      exact ((Fintype.equivFinOfCardEq hcardI).symm j).2
    obtain ⟨i, hi⟩ := hIS hmem
    exact ⟨i, hi.symm⟩
  have hhad := covolume_le_prod_placeNorm_of_basis (Module.finrank K (V ⧸ U)) Q b fun j ↦ by
    obtain ⟨i, hi⟩ := hb_mem j
    exact (E.mem_quotient_lattice U _).mpr ⟨(v i : V), (v i).2, hi.symm⟩
  let lamLast := E.adelicSuccessiveMin ⟨Module.finrank K V - 1, Nat.sub_lt hrk one_pos⟩
  have hprod_le :
      (∏ j : Fin (Module.finrank K (V ⧸ U)),
          ∏ w : InfinitePlace K, Q.placeNorm w (b j) ^ w.mult) ≤
        lamLast ^ (Module.finrank ℚ K * Module.finrank K (V ⧸ U)) := by
    calc _ ≤ ∏ _j : Fin (Module.finrank K (V ⧸ U)), lamLast ^ Module.finrank ℚ K :=
          Finset.prod_le_prod₀
            (fun j _ ↦ Finset.prod_nonneg fun w _ ↦ pow_nonneg (Q.placeNorm_nonneg w _) _)
            fun j _ ↦ by
              obtain ⟨i, hi⟩ := hb_mem j
              refine (Q.prod_placeNorm_le_supPlaceNorm_pow (b j)).trans
                (pow_le_pow_left₀ (Q.supPlaceNorm_nonneg _) ?_ _)
              rw [hi]
              exact ((E.supPlaceNorm_quotient_le U (v i : V)).trans_eq (hv_eq i)).trans
                (E.monotone_adelicSuccessiveMin (Nat.le_sub_one_of_lt i.isLt))
      _ = _ := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
  have hΔ : (0 : ℝ) < Real.sqrt |(NumberField.discr K : ℝ)| ^ Module.finrank K (V ⧸ U) :=
    pow_pos (Real.sqrt_pos.mpr (by exact_mod_cast abs_pos.mpr (NumberField.discr_ne_zero K))) _
  have hexp : Real.exp (-Q.arakelovDeg) ≤
      lamLast ^ (Module.finrank ℚ K * Module.finrank K (V ⧸ U)) :=
    le_of_mul_le_mul_left (by
      calc Real.sqrt |(NumberField.discr K : ℝ)| ^ Module.finrank K (V ⧸ U) *
              Real.exp (-Q.arakelovDeg) = Q.covolume := by
            rw [Q.covolume_eq_exp_neg_arakelovDeg, Q.rank_def, mul_comm]
        _ ≤ _ := hhad.trans (mul_le_mul_of_nonneg_left hprod_le hΔ.le)) hΔ
  have hlog := Real.log_le_log (Real.exp_pos _) hexp
  rw [Real.log_exp, Real.log_pow, Nat.cast_mul] at hlog
  have hsR : (0 : ℝ) < (Q.rank : ℝ) := by rw [Q.rank_def]; exact Nat.cast_pos.mpr hs_pos
  have hdeg : Q.arakelovDeg = (Q.rank : ℝ) * E.muMin := by
    rw [← hU_mu, Q.rank_mul_muHat (by rwa [Q.rank_def])]
  refine le_of_mul_le_mul_left ?_ hsR
  rw [Q.rank_def] at hdeg ⊢; nlinarith

/-- Field-normalized last-minimum lower bound on minimal slope:
$-\log \lambda_{r-1}(\overline{E}) \le \widehat{\mu}_{K,\min}(\overline{E})$. -/
theorem neg_log_adelicSuccessiveMin_last_le_normMuMin (E : HermitianLattice K V)
    (hrk : 0 < Module.finrank K V) :
    -Real.log (E.adelicSuccessiveMin ⟨Module.finrank K V - 1, Nat.sub_lt hrk one_pos⟩) ≤
      E.normMuMin := by
  have hd : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have h := mul_le_mul_of_nonneg_left
    (E.neg_finrank_mul_log_adelicSuccessiveMin_last_le_muMin hrk) (inv_nonneg.mpr hd.le)
  rw [normMuMin_def, one_div]
  rwa [show (Module.finrank ℚ K : ℝ)⁻¹ * (-(Module.finrank ℚ K : ℝ) *
      Real.log (E.adelicSuccessiveMin ⟨Module.finrank K V - 1, Nat.sub_lt hrk one_pos⟩)) =
      -Real.log (E.adelicSuccessiveMin ⟨Module.finrank K V - 1, Nat.sub_lt hrk one_pos⟩) by
    field_simp [hd.ne']] at h

/-- **Adelic Dual Slope–Minima Transference (Unnormalized)**:
comparing $\widehat{\mu}_{\max}(\overline{E}) = -\widehat{\mu}_{\min}(\overline{E}^\vee)$ with
$-[K:\mathbb{Q}] \log \lambda_0(\overline{E})$ and
$[K:\mathbb{Q}] \log \lambda_{r-1}(\overline{E}^\vee)$, together with the Bost–Gaudron gap bound.
-/
theorem dual_slope_minima_comparison (E : HermitianLattice K V) (hrk : 0 < Module.finrank K V) :
    have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
    have hrkD : 0 < Module.finrank K (Module.Dual K V) := by rwa [Subspace.dual_finrank_eq]
    E.muMax = -E.dual.muMin ∧
      -(Module.finrank ℚ K : ℝ) * Real.log (E.adelicSuccessiveMin ⟨0, hrk⟩) ≤ E.muMax ∧
      -E.dual.muMin ≤ (Module.finrank ℚ K : ℝ) * Real.log (E.dual.adelicSuccessiveMin
        ⟨Module.finrank K (Module.Dual K V) - 1, Nat.sub_lt hrkD one_pos⟩) ∧
      (Module.finrank ℚ K : ℝ) * Real.log (E.adelicSuccessiveMin ⟨0, hrk⟩) + E.muMax ≤
        (Module.finrank ℚ K : ℝ) / 2 * Real.log (E.rank : ℝ) +
          (1 / 2 : ℝ) * Real.log |(NumberField.discr K : ℝ)| := by
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  have hrkD : 0 < Module.finrank K (Module.Dual K V) := by rwa [Subspace.dual_finrank_eq]
  have hlast := E.dual.neg_finrank_mul_log_adelicSuccessiveMin_last_le_muMin hrkD
  exact ⟨E.muMax_eq_neg_muMin_dual, E.neg_finrank_mul_log_adelicSuccessiveMin_zero_le_muMax hrk,
    by linarith, E.finrank_mul_log_adelicSuccessiveMin_zero_add_muMax_le hrk⟩

/-- **Adelic Dual Slope–Minima Transference (Field-Normalized)**:
$-\log \lambda_0(\overline{E}) \le \widehat{\mu}_{K,\max}(\overline{E}) =
-\widehat{\mu}_{K,\min}(\overline{E}^\vee) \le \log \lambda_{r-1}(\overline{E}^\vee)$, plus the
field-normalized Bost–Gaudron upper bound. -/
theorem norm_dual_slope_minima_comparison (E : HermitianLattice K V)
    (hrk : 0 < Module.finrank K V) :
    have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
    have hrkD : 0 < Module.finrank K (Module.Dual K V) := by rwa [Subspace.dual_finrank_eq]
    E.normMuMax = -E.dual.normMuMin ∧
      -Real.log (E.adelicSuccessiveMin ⟨0, hrk⟩) ≤ E.normMuMax ∧
      -E.dual.normMuMin ≤ Real.log (E.dual.adelicSuccessiveMin
        ⟨Module.finrank K (Module.Dual K V) - 1, Nat.sub_lt hrkD one_pos⟩) ∧
      Real.log (E.adelicSuccessiveMin ⟨0, hrk⟩) + E.normMuMax ≤
        (1 / 2 : ℝ) * Real.log (E.rank : ℝ) +
          1 / (2 * (Module.finrank ℚ K : ℝ)) * Real.log |(NumberField.discr K : ℝ)| := by
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  have hrkD : 0 < Module.finrank K (Module.Dual K V) := by rwa [Subspace.dual_finrank_eq]
  have hlast := E.dual.neg_log_adelicSuccessiveMin_last_le_normMuMin hrkD
  exact ⟨E.normMuMax_eq_neg_normMuMin_dual, E.neg_log_adelicSuccessiveMin_zero_le_normMuMax hrk,
    by linarith, E.log_adelicSuccessiveMin_zero_add_normMuMax_le hrk⟩

end DualSlopeAndMinima

section LowerTransference

variable {K V : Type*} [Field K] [NumberField K]
variable [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]

/-- **Index-Reversed Adelic Lower Transference**: for every pair of complementary indices
`k + k' + 1 = dim_K V`,
$1 \le \lambda_k(\overline{E}) \cdot \lambda_{k'}(\overline{E}^\vee)$. -/
theorem one_le_adelicSuccessiveMin_mul_dual_rev (E : HermitianLattice K V)
    (k : Fin (Module.finrank K V)) (k' : Fin (Module.finrank K (Module.Dual K V)))
    (hsum : (k : ℕ) + (k' : ℕ) + 1 = Module.finrank K V) :
    1 ≤ E.adelicSuccessiveMin k * E.dual.adelicSuccessiveMin k' := by
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  obtain ⟨v, hv_li, hvn⟩ := E.exists_linearIndependent_supPlaceNorm_le_adelicSuccessiveMin k
  obtain ⟨f, hf_li, hfn⟩ := E.dual.exists_linearIndependent_supPlaceNorm_le_adelicSuccessiveMin k'
  let S : Submodule K V := Submodule.span K (Set.range fun a ↦ (v a : V))
  have hS_dim : Module.finrank K S = (k : ℕ) + 1 :=
    (finrank_span_eq_card hv_li).trans (Fintype.card_fin _)
  have hAnn_dim : Module.finrank K S.dualAnnihilator = (k' : ℕ) := by
    have h := Subspace.finrank_add_finrank_dualAnnihilator_eq S; omega
  have ⟨b, hb_not⟩ : ∃ b : Fin ((k' : ℕ) + 1), (f b : Module.Dual K V) ∉ S.dualAnnihilator := by
    by_contra hall; push Not at hall
    have hle := Submodule.finrank_mono (Submodule.span_le.mpr (Set.range_subset_iff.mpr hall))
    rw [finrank_span_eq_card hf_li, Fintype.card_fin, hAnn_dim] at hle; omega
  have ⟨a, hab_ne⟩ : ∃ a : Fin ((k : ℕ) + 1), (f b : Module.Dual K V) (v a : V) ≠ 0 := by
    by_contra hall; push Not at hall; apply hb_not
    rw [Submodule.mem_dualAnnihilator]; intro x hx
    refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
      (fun _ _ _ _ h1 h2 ↦ by simp [h1, h2]) (fun c _ _ h1 ↦ by simp [h1]) hx
    obtain ⟨a, rfl⟩ := hy; exact hall a
  obtain ⟨r, hr⟩ := (E.mem_dual_lattice (f b : Module.Dual K V)).mp (f b).2 (v a : V) (v a).2
  have htriv : (f b : Module.Dual K V) (v a : V) ∈ (HermitianLattice.trivial K).lattice := by
    rw [HermitianLattice.trivial_def, HermitianLattice.ofArakelovDivisor_lattice,
      ArakelovDivisor.fractionalIdeal_zero, Units.val_one, FractionalIdeal.mem_coeToSubmodule,
      FractionalIdeal.mem_one_iff]
    exact ⟨r, hr⟩
  refine (one_le_sup_place_of_mem_trivial htriv hab_ne).trans (Finset.sup'_le _ _ fun w _ ↦ ?_)
  calc w ((f b : Module.Dual K V) (v a : V))
      ≤ E.dual.placeNorm w (f b : Module.Dual K V) * E.placeNorm w (v a : V) :=
        E.apply_placeNorm_le_dual w (f b : Module.Dual K V) (v a : V)
    _ ≤ E.dual.adelicSuccessiveMin k' * E.adelicSuccessiveMin k :=
        mul_le_mul ((E.dual.placeNorm_le_supPlaceNorm w _).trans (hfn b))
          ((E.placeNorm_le_supPlaceNorm w _).trans (hvn a))
          (E.placeNorm_nonneg w _) (E.dual.adelicSuccessiveMin_nonneg k')
    _ = E.adelicSuccessiveMin k * E.dual.adelicSuccessiveMin k' := mul_comm _ _

/-- **First-and-Last Adelic Lower Transference**:
$1 \le \lambda_0(\overline{E}) \cdot \lambda_{r-1}(\overline{E}^\vee)$. -/
theorem one_le_adelicSuccessiveMin_zero_mul_dual_last (E : HermitianLattice K V)
    (hrk : 0 < Module.finrank K V) :
    have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
    have hrkD : 0 < Module.finrank K (Module.Dual K V) := by rwa [Subspace.dual_finrank_eq]
    1 ≤ E.adelicSuccessiveMin ⟨0, hrk⟩ *
      E.dual.adelicSuccessiveMin
        ⟨Module.finrank K (Module.Dual K V) - 1, Nat.sub_lt hrkD one_pos⟩ :=
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  E.one_le_adelicSuccessiveMin_mul_dual_rev ⟨0, hrk⟩
    ⟨Module.finrank K (Module.Dual K V) - 1,
      Nat.sub_lt (by rwa [Subspace.dual_finrank_eq]) one_pos⟩
    (by simp only [Subspace.dual_finrank_eq]; omega)

end LowerTransference

section UpperBanaszczykGaudron

variable {K V : Type*} [Field K] [NumberField K]
variable [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]

private lemma adelicSuccessiveMin_le_euclidean_mul_finrank (E : HermitianLattice K V)
    {m : ℕ} (e : ambientArchSpace E.metric ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m))
    (k : Fin (Module.finrank K V)) :
    let L : Submodule ℤ (EuclideanSpace ℝ (Fin m)) :=
      ZLattice.comap ℝ E.realLattice e.symm.toLinearEquiv.toLinearMap
    have hlt : Module.finrank ℚ K * (k : ℕ) < Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) := by
      have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
      rw [← e.toLinearEquiv.finrank_eq, E.finrank_ambientArchSpace, E.rank_def]
      exact Nat.mul_lt_mul_of_pos_left k.isLt Module.finrank_pos
    E.adelicSuccessiveMin k ≤
      ZLattice.successiveMin L (ConvexBody.euclideanUnitBall m)
        ⟨Module.finrank ℚ K * (k : ℕ), hlt⟩ := by
  classical
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  have hm_eq : m = Module.finrank ℚ K * Module.finrank K V := by
    have h1 := e.toLinearEquiv.finrank_eq
    rw [finrank_euclideanSpace_fin, E.finrank_ambientArchSpace, E.rank_def] at h1
    exact h1.symm
  let L : Submodule ℤ (EuclideanSpace ℝ (Fin m)) :=
    ZLattice.comap ℝ E.realLattice e.symm.toLinearEquiv.toLinearMap
  have _ : DiscreteTopology L :=
    ZLattice.comap_discreteTopology ℝ E.realLattice e.symm.continuous e.symm.injective
  have _ : IsZLattice ℝ L :=
    ⟨ZLattice.comap_span_top ℝ E.realLattice IsZLattice.span_top (fun y _ ↦ ⟨e y, by simp⟩)⟩
  have hlt : Module.finrank ℚ K * (k : ℕ) < Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) := by
    rw [finrank_euclideanSpace_fin, hm_eq]
    exact Nat.mul_lt_mul_of_pos_left k.isLt Module.finrank_pos
  let idx : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin m))) :=
    ⟨Module.finrank ℚ K * (k : ℕ), hlt⟩
  let μ : ℝ := ZLattice.successiveMin L (ConvexBody.euclideanUnitBall m) idx
  have hμ_nn : 0 ≤ μ := ZLattice.successiveMin_nonneg L _ idx
  obtain ⟨x, hx_li, hx_mem⟩ := (ZLattice.successiveMin_le_iff L
    (K := ConvexBody.euclideanUnitBall m)
    (ConvexBody.zero_mem_interior_euclideanUnitBall m) (i := idx) hμ_nn).mp le_rfl
  have hx_real : ∀ j, e.symm (x j) ∈ E.realLattice := fun j ↦ (hx_mem j).1
  choose v hvL hv_eq using fun j ↦ (E.mem_realLattice (e.symm (x j))).mp (hx_real j)
  have hvn : ∀ j, E.supPlaceNorm (v j) ≤ μ := fun j ↦ by
    have hnorm : ‖x j‖ ≤ μ := by
      have hsm := (hx_mem j).2
      rw [Set.mem_smul_set] at hsm
      obtain ⟨y, hy, hyx⟩ := hsm
      rw [← hyx, norm_smul, Real.norm_of_nonneg hμ_nn]
      exact mul_le_of_le_one_right hμ_nn (ConvexBody.mem_euclideanUnitBall.mp hy)
    calc E.supPlaceNorm (v j) ≤ ‖E.archEmbed (v j)‖ := E.supPlaceNorm_le_norm_archEmbed (v j)
      _ = ‖e.symm (x j)‖ := by rw [hv_eq j]
      _ = ‖x j‖ := e.symm.norm_map (x j)
      _ ≤ μ := hnorm
  let _ : Module ℚ V := Module.compHom V (algebraMap ℚ K)
  have _ : IsScalarTower ℚ K V := ⟨fun q a y ↦ by
    change (q • a) • y = algebraMap ℚ K q • (a • y)
    rw [Algebra.smul_def, mul_smul]⟩
  have hv_liQ : LinearIndependent ℚ v := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    let N : ℕ := ∏ j : Fin (Module.finrank ℚ K * (k : ℕ) + 1), (g j).den
    have hN_ne : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.prod_pos fun j _ ↦ (g j).pos).ne'
    have hdiv : ∀ j, ∃ c : ℤ, (c : ℚ) = (N : ℚ) * g j := fun j ↦ by
      obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem (fun j ↦ (g j).den) (Finset.mem_univ j)
      refine ⟨(g j).num * (q : ℤ), ?_⟩
      have hden_ne : ((g j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (g j).pos.ne'
      have hgj : ((g j).den : ℚ) * g j = (g j).num := by
        rw [← mul_div_cancel₀ ((g j).num : ℚ) hden_ne, Rat.num_div_den]
      dsimp only [N]; rw [hq, Nat.cast_mul, mul_comm ((g j).den : ℚ), mul_assoc, hgj]
      push_cast; ring
    choose c hc using hdiv
    have hsumZ : ∑ j, c j • v j = 0 := by
      have hscaled : ∑ j, ((N : ℚ) * g j) • v j = 0 := by
        simp_rw [mul_smul, ← Finset.smul_sum, hg, smul_zero]
      exact (Finset.sum_congr rfl fun j _ ↦ by
        rw [← Int.cast_smul_eq_zsmul ℚ (c j) (v j), hc j]).trans hscaled
    have hsumR : ∑ j, (c j : ℝ) • x j = 0 := by
      apply e.symm.injective; rw [map_sum, map_zero]
      have harch := congrArg E.archEmbed hsumZ; rw [map_sum, map_zero] at harch
      simpa only [map_smul, map_zsmul, hv_eq, Int.cast_smul_eq_zsmul ℝ] using harch
    have hc0 := Fintype.linearIndependent_iff.mp hx_li (fun j ↦ (c j : ℝ)) hsumR
    intro j
    have hcj : (c j : ℚ) = 0 := by exact_mod_cast (Int.cast_eq_zero (α := ℝ)).mp (hc0 j)
    exact (mul_eq_zero.mp (hc j ▸ hcj)).resolve_left hN_ne
  let W : Submodule K V := Submodule.span K (Set.range v)
  have _ : FiniteDimensional ℚ W := FiniteDimensional.trans ℚ K W
  have hW_dimQ : Module.finrank ℚ K * (k : ℕ) + 1 ≤ Module.finrank ℚ W := by
    let vW : Fin (Module.finrank ℚ K * (k : ℕ) + 1) → W :=
      fun j ↦ ⟨v j, Submodule.subset_span ⟨j, rfl⟩⟩
    have hvW_li : LinearIndependent ℚ vW :=
      (LinearMap.linearIndependent_iff (W.subtype.restrictScalars ℚ)
        (LinearMap.ker_eq_bot.mpr W.subtype_injective)).mp hv_liQ
    have hle := Submodule.finrank_le (Submodule.span ℚ (Set.range vW))
    rw [finrank_span_eq_card hvW_li, Fintype.card_fin] at hle; exact hle
  have hW_dimK : (k : ℕ) + 1 ≤ Module.finrank K W := by
    have hmul := Module.finrank_mul_finrank ℚ K W
    have hd : 0 < Module.finrank ℚ K := Module.finrank_pos; nlinarith
  obtain ⟨I, hI_sub, hI_span, hI_li⟩ := exists_linearIndependent K (Set.range v)
  have hI_fin : I.Finite := (Set.finite_range v).subset hI_sub
  let _ : Fintype I := hI_fin.fintype
  have hcardI : Module.finrank K W = Fintype.card I := by
    rw [show W = Submodule.span K (Set.range ((↑) : I → V)) by
      rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq]; exact hI_span.symm,
      finrank_span_eq_card hI_li]
  have hk_le : (k : ℕ) + 1 ≤ Fintype.card I := hcardI ▸ hW_dimK
  let eI : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  let w : Fin ((k : ℕ) + 1) → E.lattice := fun j ↦
    let y := eI (Fin.castLE hk_le j)
    ⟨y.1, by obtain ⟨t, ht⟩ := hI_sub y.2; exact ht ▸ hvL t⟩
  have hw_li : LinearIndependent K (fun j ↦ (w j : V)) :=
    (hI_li.comp eI eI.injective).comp (Fin.castLE hk_le) (Fin.castLE_injective hk_le)
  refine E.adelicSuccessiveMin_le k hμ_nn hw_li fun j ↦ ?_
  obtain ⟨t, ht⟩ := hI_sub (eI (Fin.castLE hk_le j)).2
  change E.supPlaceNorm (eI (Fin.castLE hk_le j)).1 ≤ μ
  rw [← ht]; exact hvn t

/-- **Serre-Dual Adelic Banaszczyk Transference**: for every complementary pair
`k + k' + 1 = dim_K V`,
$\lambda_k(\overline{E}) \cdot \lambda_{k'}(\overline{E}^{\mathrm{Serre}}) \le [K:\mathbb{Q}] r$.
-/
theorem adelicSuccessiveMin_mul_serreDual_rev_le (E : HermitianLattice K V)
    (k : Fin (Module.finrank K V)) (k' : Fin (Module.finrank K (Module.Dual K V)))
    (hsum : (k : ℕ) + (k' : ℕ) + 1 = Module.finrank K V) :
    E.adelicSuccessiveMin k * E.serreDual.adelicSuccessiveMin k' ≤
      (Module.finrank ℚ K : ℝ) * (E.rank : ℝ) := by
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  let m : ℕ := Module.finrank ℝ (ambientArchSpace E.metric)
  have hm_eq : m = Module.finrank ℚ K * Module.finrank K V := by
    dsimp only [m]; rw [E.finrank_ambientArchSpace, E.rank_def]
  let e : ambientArchSpace E.metric ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) :=
    (stdOrthonormalBasis ℝ (ambientArchSpace E.metric)).repr
  let Φ := HermitianMetric.dualArchIsometry E.metric
  let e' : ambientArchSpace E.serreDual.metric ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) :=
    ((castArchIso E.serreDual_metric).trans Φ).trans e
  let L : Submodule ℤ (EuclideanSpace ℝ (Fin m)) :=
    ZLattice.comap ℝ E.realLattice e.symm.toLinearEquiv.toLinearMap
  let L' : Submodule ℤ (EuclideanSpace ℝ (Fin m)) :=
    ZLattice.comap ℝ E.serreDual.realLattice e'.symm.toLinearEquiv.toLinearMap
  have hL'_eq : L' = ZLattice.dual L := by
    ext x
    rw [ZLattice.dual_comap E.realLattice e.symm]
    change e'.symm x ∈ E.serreDual.realLattice ↔ e.symm x ∈ ZLattice.dual E.realLattice
    have hmap := E.serreDual_realLattice_eq_comap_dual
    have hmem : (castArchIso E.serreDual_metric) (e'.symm x) ∈
        Submodule.map (((LinearEquiv.cast (R := ℝ) (M := ambientArchSpace)
          E.serreDual_metric).toLinearMap).restrictScalars ℤ) E.serreDual.realLattice ↔
        e'.symm x ∈ E.serreDual.realLattice := by
      rw [Submodule.mem_map]; constructor
      · rintro ⟨z, hz, hzx⟩
        have hz' : z = e'.symm x := (castArchIso E.serreDual_metric).injective (by
          rw [castArchIso_apply]; exact hzx)
        rwa [← hz']
      · intro hx; exact ⟨e'.symm x, hx, (castArchIso_apply E.serreDual_metric _).symm⟩
    rw [← hmem, hmap, ZLattice.mem_comap]
    have hΦ : Φ ((castArchIso E.serreDual_metric) (e'.symm x)) = e.symm x := by
      simp [e']
    change Φ ((castArchIso E.serreDual_metric) (e'.symm x)) ∈ ZLattice.dual E.realLattice ↔ _
    rw [hΦ]
  have _ : DiscreteTopology L :=
    ZLattice.comap_discreteTopology ℝ E.realLattice e.symm.continuous e.symm.injective
  have _ : IsZLattice ℝ L :=
    ⟨ZLattice.comap_span_top ℝ E.realLattice IsZLattice.span_top (fun y _ ↦ ⟨e y, by simp⟩)⟩
  have hlt1 : Module.finrank ℚ K * (k : ℕ) < Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) := by
    rw [finrank_euclideanSpace_fin, hm_eq]
    exact Nat.mul_lt_mul_of_pos_left k.isLt Module.finrank_pos
  have hlt2 : Module.finrank ℚ K * (k' : ℕ) < Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) := by
    rw [finrank_euclideanSpace_fin, hm_eq, ← Subspace.dual_finrank_eq (K := K) (V := V)]
    exact Nat.mul_lt_mul_of_pos_left k'.isLt Module.finrank_pos
  have h1 := E.adelicSuccessiveMin_le_euclidean_mul_finrank e k
  have h2 := E.serreDual.adelicSuccessiveMin_le_euclidean_mul_finrank e' k'
  change E.adelicSuccessiveMin k ≤ ZLattice.successiveMin L _ _ at h1
  change E.serreDual.adelicSuccessiveMin k' ≤ ZLattice.successiveMin L' _ _ at h2
  rw [hL'_eq] at h2
  let j1 : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin m))) :=
    ⟨Module.finrank ℚ K * (k : ℕ), hlt1⟩
  let j2 : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin m))) :=
    ⟨Module.finrank ℚ K * (k' : ℕ), hlt2⟩
  have hj_le : j2 ≤ j1.rev := by
    change Module.finrank ℚ K * (k' : ℕ) ≤
      Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) - (Module.finrank ℚ K * (k : ℕ) + 1)
    rw [finrank_euclideanSpace_fin, hm_eq]
    have hd : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
    exact Nat.le_sub_of_add_le (by nlinarith)
  have hban := (ZLattice.banaszczyk_transference_euclideanUnitBall L j1).2
  have hmono := ZLattice.monotone_successiveMin (ZLattice.dual L)
    (ConvexBody.zero_mem_interior_euclideanUnitBall m) hj_le
  calc E.adelicSuccessiveMin k * E.serreDual.adelicSuccessiveMin k'
      ≤ ZLattice.successiveMin L (ConvexBody.euclideanUnitBall m) j1 *
          ZLattice.successiveMin (ZLattice.dual L) (ConvexBody.euclideanUnitBall m) j1.rev :=
        mul_le_mul h1 (h2.trans hmono) (E.serreDual.adelicSuccessiveMin_nonneg k')
          (ZLattice.successiveMin_nonneg L _ j1)
    _ ≤ (m : ℝ) := hban
    _ = (Module.finrank ℚ K : ℝ) * (E.rank : ℝ) := by rw [hm_eq, E.rank_def, Nat.cast_mul]

/-- **Different-Ideal Transport Bound**: comparing `E.dual` and `E.serreDual` successive minima:
$\lambda_i(\overline{E}^\vee) \le \lvert \Delta_K \rvert^{3 / (2 [K:\mathbb{Q}])}
\lambda_i(\overline{E}^{\mathrm{Serre}})$. -/
theorem adelicSuccessiveMin_dual_le_mul_serreDual (E : HermitianLattice K V)
    (i : Fin (Module.finrank K (Module.Dual K V))) :
    E.dual.adelicSuccessiveMin i ≤
      |(NumberField.discr K : ℝ)| ^ ((3 : ℝ) / (2 * (Module.finrank ℚ K : ℝ))) *
        E.serreDual.adelicSuccessiveMin i := by
  obtain ⟨δ, hδ0, hδI, hδsup⟩ := exists_different_nonzero_sup_le K
  let I : (FractionalIdeal (𝓞 K)⁰ K)ˣ := HermitianLattice.inverseDifferentIdeal K
  have hsmul : ∀ f ∈ E.serreDual.lattice, δ • f ∈ E.dual.lattice := fun f hf ↦ by
    rw [E.serreDual_def, smulFractionalIdeal_lattice] at hf
    refine Submodule.smul_induction_on hf (fun a ha g hg ↦ ?_)
      (fun x y hx hy ↦ by rw [smul_add]; exact E.dual.lattice.add_mem hx hy)
    have hδa : δ * a ∈ (1 : FractionalIdeal (𝓞 K)⁰ K) := by
      have h1 : δ * a ∈ ((I⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) *
          (I : FractionalIdeal (𝓞 K)⁰ K) :=
        FractionalIdeal.mul_mem_mul hδI (FractionalIdeal.mem_coeToSubmodule.mp ha)
      rwa [← Units.val_mul, inv_mul_cancel, Units.val_one] at h1
    obtain ⟨r, hr⟩ := (FractionalIdeal.mem_one_iff _).mp hδa
    rw [smul_smul, ← hr, algebraMap_smul]; exact E.dual.lattice.smul_mem r hg
  have hmet : E.serreDual.metric = E.dual.metric := by rw [E.serreDual_metric, E.dual_metric]
  exact (adelicSuccessiveMin_le_of_smul_mem hmet hδ0 hsmul i).trans
    (mul_le_mul_of_nonneg_right hδsup (E.serreDual.adelicSuccessiveMin_nonneg i))

/-- **Adelic Banaszczyk–Gaudron Index-Reversed Transference Theorem**: for every adelic Hermitian
lattice $\overline{E}$ over $K$ and complementary indices $k + k' + 1 = \dim_K V$,
$1 \le \lambda_k(\overline{E}) \cdot \lambda_{k'}(\overline{E}^\vee) \le C(K) \cdot r$. -/
theorem adelic_banaszczyk_gaudron_index_transference (E : HermitianLattice K V)
    (k : Fin (Module.finrank K V)) (k' : Fin (Module.finrank K (Module.Dual K V)))
    (hsum : (k : ℕ) + (k' : ℕ) + 1 = Module.finrank K V) :
    1 ≤ E.adelicSuccessiveMin k * E.dual.adelicSuccessiveMin k' ∧
      E.adelicSuccessiveMin k * E.dual.adelicSuccessiveMin k' ≤
        banaszczykGaudronConstant K * (E.rank : ℝ) := by
  refine ⟨E.one_le_adelicSuccessiveMin_mul_dual_rev k k' hsum, ?_⟩
  let CΔ : ℝ := |(NumberField.discr K : ℝ)| ^ ((3 : ℝ) / (2 * (Module.finrank ℚ K : ℝ)))
  calc E.adelicSuccessiveMin k * E.dual.adelicSuccessiveMin k'
      ≤ E.adelicSuccessiveMin k * (CΔ * E.serreDual.adelicSuccessiveMin k') :=
        mul_le_mul_of_nonneg_left (E.adelicSuccessiveMin_dual_le_mul_serreDual k')
          (E.adelicSuccessiveMin_nonneg k)
    _ = CΔ * (E.adelicSuccessiveMin k * E.serreDual.adelicSuccessiveMin k') := by ring
    _ ≤ CΔ * ((Module.finrank ℚ K : ℝ) * (E.rank : ℝ)) := mul_le_mul_of_nonneg_left
        (E.adelicSuccessiveMin_mul_serreDual_rev_le k k' hsum) (Real.rpow_nonneg (abs_nonneg _) _)
    _ = banaszczykGaudronConstant K * (E.rank : ℝ) := by rw [banaszczykGaudronConstant]; ring

/-- **Adelic Banaszczyk–Gaudron Transference Theorem**: for every positive-rank adelic Hermitian
lattice $\overline{E}$ over $K$,
$1 \le \lambda_0(\overline{E}) \cdot \lambda_{r-1}(\overline{E}^\vee) \le C(K) \cdot r$. -/
theorem adelic_banaszczyk_gaudron_transference (E : HermitianLattice K V)
    (hrk : 0 < Module.finrank K V) :
    have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
    have hrkD : 0 < Module.finrank K (Module.Dual K V) := by rwa [Subspace.dual_finrank_eq]
    1 ≤ E.adelicSuccessiveMin ⟨0, hrk⟩ * E.dual.adelicSuccessiveMin
        ⟨Module.finrank K (Module.Dual K V) - 1, Nat.sub_lt hrkD one_pos⟩ ∧
      E.adelicSuccessiveMin ⟨0, hrk⟩ * E.dual.adelicSuccessiveMin
        ⟨Module.finrank K (Module.Dual K V) - 1, Nat.sub_lt hrkD one_pos⟩ ≤
        banaszczykGaudronConstant K * (E.rank : ℝ) :=
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  E.adelic_banaszczyk_gaudron_index_transference ⟨0, hrk⟩
    ⟨Module.finrank K (Module.Dual K V) - 1,
      Nat.sub_lt (by rwa [Subspace.dual_finrank_eq]) one_pos⟩
    (by simp only [Subspace.dual_finrank_eq]; omega)

/-- **Rational Specialization (Sharp Banaszczyk Constant `C(ℚ) = 1`)**: over $\mathbb{Q}$,
$1 \le \lambda_0(\overline{E}) \cdot \lambda_{r-1}(\overline{E}^\vee) \le r$. -/
theorem adelic_banaszczyk_transference_rat {W : Type*} [AddCommGroup W] [Module ℚ W]
    [Module (𝓞 ℚ) W] [IsScalarTower (𝓞 ℚ) ℚ W] (E : HermitianLattice ℚ W)
    (hrk : 0 < Module.finrank ℚ W) :
    have _ : FiniteDimensional ℚ W := Module.Finite.of_isFullLattice E.lattice
    have hrkD : 0 < Module.finrank ℚ (Module.Dual ℚ W) := by rwa [Subspace.dual_finrank_eq]
    1 ≤ E.adelicSuccessiveMin ⟨0, hrk⟩ * E.dual.adelicSuccessiveMin
        ⟨Module.finrank ℚ (Module.Dual ℚ W) - 1, Nat.sub_lt hrkD one_pos⟩ ∧
      E.adelicSuccessiveMin ⟨0, hrk⟩ * E.dual.adelicSuccessiveMin
        ⟨Module.finrank ℚ (Module.Dual ℚ W) - 1, Nat.sub_lt hrkD one_pos⟩ ≤ (E.rank : ℝ) := by
  simpa only [banaszczykGaudronConstant_rat, one_mul] using
    E.adelic_banaszczyk_gaudron_transference hrk
end UpperBanaszczykGaudron
end HermitianLattice
section ExactDualFamiliesAndSharpness

private lemma arakelovDeg_eq_of_lattice_eq_placeNorm_eq {K V : Type*} [Field K] [NumberField K]
    [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
    {E₁ E₂ : HermitianLattice K V} (hl : E₁.lattice = E₂.lattice)
    (hp : ∀ (w : InfinitePlace K) (v : V), E₁.placeNorm w v = E₂.placeNorm w v) :
    E₁.arakelovDeg = E₂.arakelovDeg := by
  classical
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E₁.lattice
  have hnorm : ∀ v : V, ‖E₁.archEmbed v‖ = ‖E₂.archEmbed v‖ := fun v ↦ by
    have hsq : ‖E₁.archEmbed v‖ ^ 2 = ‖E₂.archEmbed v‖ ^ 2 := by
      rw [E₁.norm_archEmbed_sq, E₂.norm_archEmbed_sq, E₁.globalNormSq_def, E₂.globalNormSq_def]
      exact Finset.sum_congr rfl fun w _ ↦ by rw [hp w v]
    nlinarith [norm_nonneg (E₁.archEmbed v), norm_nonneg (E₂.archEmbed v)]
  have hinner : ∀ u v : V,
      inner ℝ (E₁.archEmbed u) (E₁.archEmbed v) = inner ℝ (E₂.archEmbed u) (E₂.archEmbed v) :=
    fun u v ↦ by
      have h1 := norm_add_sq_real (E₁.archEmbed u) (E₁.archEmbed v)
      have h2 := norm_add_sq_real (E₂.archEmbed u) (E₂.archEmbed v)
      rw [← map_add, hnorm (u + v), hnorm u, hnorm v, map_add] at h1; linarith
  let b1 := Free.chooseBasis ℤ E₁.realLattice
  let eL : E₁.lattice ≃ₗ[ℤ] E₂.lattice :=
    { toFun := fun x ↦ ⟨x.1, hl ▸ x.2⟩, invFun := fun x ↦ ⟨x.1, hl.symm ▸ x.2⟩,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let b2 := b1.map ((E₁.archEmbedEquivRealLattice.symm.trans eL).trans E₂.archEmbedEquivRealLattice)
  have hcov_sq : E₁.covolume ^ 2 = E₂.covolume ^ 2 := by
    rw [E₁.covolume_def, E₂.covolume_def, HermitianLattice.ambientVolume_def E₁.metric,
      HermitianLattice.ambientVolume_def E₂.metric,
      ZLattice.covolume_sq_eq_det_gram E₁.realLattice b1,
      ZLattice.covolume_sq_eq_det_gram E₂.realLattice b2]
    congr 1; ext i j
    simp only [Matrix.gram_apply, b2, Module.Basis.map_apply, LinearEquiv.trans_apply]
    set x := E₁.archEmbedEquivRealLattice.symm (b1 i)
    set y := E₁.archEmbedEquivRealLattice.symm (b1 j)
    have hxy : ∀ z : E₁.realLattice, (z : ambientArchSpace E₁.metric) =
        E₁.archEmbed (E₁.archEmbedEquivRealLattice.symm z).1 := fun z ↦ by
      simpa only [HermitianLattice.archEmbedEquivRealLattice_apply] using
        congrArg Subtype.val (E₁.archEmbedEquivRealLattice.apply_symm_apply z).symm
    rw [HermitianLattice.archEmbedEquivRealLattice_apply,
      HermitianLattice.archEmbedEquivRealLattice_apply, hxy (b1 i), hxy (b1 j)]
    exact hinner x.1 y.1
  have hcov : E₁.covolume = E₂.covolume := by nlinarith [E₁.covolume_pos, E₂.covolume_pos]
  rw [E₁.arakelovDeg_def, E₂.arakelovDeg_def, E₁.chiHat_def, E₂.chiHat_def, hcov,
    E₁.rank_def, E₂.rank_def]

private lemma diagRankTwo_dual_placeNorm_fst_snd (K : Type*) [Field K] [NumberField K]
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (w : InfinitePlace K) :
    (diagRankTwo K r₁ r₂ hr₁ hr₂).dual.placeNorm w (LinearMap.fst K K K) = r₁⁻¹ ∧
      (diagRankTwo K r₁ r₂ hr₁ hr₂).dual.placeNorm w (LinearMap.snd K K K) = r₂⁻¹ := by
  let E := diagRankTwo K r₁ r₂ hr₁ hr₂
  have hnorm_p : ∀ (u : InfinitePlace K) (x y : K),
      E.placeNorm u (x, y) ^ 2 = (r₁ * u x) ^ 2 + (r₂ * u y) ^ 2 := fun u x y ↦ by
    dsimp only [E]
    rw [diagRankTwo_def, HermitianLattice.placeNorm_orthSum_sq,
      HermitianLattice.placeNorm_scaleMetric, HermitianLattice.placeNorm_scaleMetric,
      HermitianLattice.trivial_def, HermitianLattice.placeNorm_ofArakelovDivisor,
      ArakelovDivisor.zero_archNormAt, HermitianLattice.placeNorm_ofArakelovDivisor,
      ArakelovDivisor.zero_archNormAt]
  have hmem_L : ∀ p : K × K, p ∈ E.lattice ↔
      p.1 ∈ (HermitianLattice.trivial K).lattice ∧ p.2 ∈ (HermitianLattice.trivial K).lattice :=
    fun p ↦ by
      dsimp only [E]
      rw [diagRankTwo_def, HermitianLattice.orthSum_lattice, Submodule.mem_prod,
        HermitianLattice.scaleMetric_lattice, HermitianLattice.scaleMetric_lattice]
  have htriv_iff : ∀ a : K, a ∈ (HermitianLattice.trivial K).lattice ↔
      ∃ r : 𝓞 K, algebraMap (𝓞 K) K r = a := fun a ↦ by
    rw [HermitianLattice.trivial_def, HermitianLattice.ofArakelovDivisor_lattice,
      ArakelovDivisor.fractionalIdeal_zero, Units.val_one, FractionalIdeal.mem_coeToSubmodule,
      FractionalIdeal.mem_one_iff]
  have h1_triv : (1 : K) ∈ (HermitianLattice.trivial K).lattice :=
    (htriv_iff 1).mpr ⟨1, by simp⟩
  have hsub_deg : ∀ (ι : K →ₗ[K] K × K) (hι : Function.Injective ι) (s : ℝ) (hs : 0 < s),
      (∀ a, ι a ∈ E.lattice ↔ a ∈ (HermitianLattice.trivial K).lattice) →
      (∀ u a, E.placeNorm u (ι a) = s * u a) →
      (E.subspace (LinearMap.range ι)).arakelovDeg = -((Module.finrank ℚ K : ℝ) * Real.log s) := by
    intro ι hι s hs hlat hpn
    let eι : K ≃ₗ[K] LinearMap.range ι := LinearEquiv.ofInjective ι hι
    rw [← (E.subspace (LinearMap.range ι)).arakelovDeg_comapEquiv eι]
    have heq := arakelovDeg_eq_of_lattice_eq_placeNorm_eq
      (E₁ := (E.subspace (LinearMap.range ι)).comapEquiv eι)
      (E₂ := (HermitianLattice.trivial K).scaleMetric (fun _ ↦ s) (fun _ ↦ hs))
      (by ext a; simp only [HermitianLattice.comapEquiv_lattice, Submodule.mem_comap,
          LinearMap.coe_restrictScalars, LinearEquiv.coe_coe,
          HermitianLattice.mem_subspace_lattice, HermitianLattice.scaleMetric_lattice]
          exact hlat a)
      (fun u a ↦ by
        simp only [HermitianLattice.placeNorm_comapEquiv, HermitianLattice.placeNorm_subspace,
          HermitianLattice.placeNorm_scaleMetric, HermitianLattice.trivial_def,
          HermitianLattice.placeNorm_ofArakelovDivisor, ArakelovDivisor.zero_archNormAt]
        exact hpn u a)
    rw [heq, HermitianLattice.arakelovDeg_scaleMetric, HermitianLattice.arakelovDeg_trivial,
      show (HermitianLattice.trivial K).rank = 1 by
        rw [HermitianLattice.rank_def, Module.finrank_self], Nat.cast_one, one_mul,
      ← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq, zero_sub]
  have h_dual_eq : ∀ (f₀ : Module.Dual K (K × K)) (S : Submodule K (K × K)) (r : ℝ) (hr : 0 < r),
      (E.dual.subspace S.dualAnnihilator).arakelovDeg = (Module.finrank ℚ K : ℝ) * Real.log r →
      (∀ g : Module.Dual K (K × K), g ∈ S.dualAnnihilator ↔ ∃ a : K, a • f₀ = g) →
      (∀ a : K, a • f₀ ∈ E.dual.lattice ↔ a ∈ (HermitianLattice.trivial K).lattice) →
      (∀ u : InfinitePlace K, r⁻¹ ≤ E.dual.placeNorm u f₀) →
      E.dual.placeNorm w f₀ = r⁻¹ := by
    intro f₀ S r hr hAnnDeg hAnn hmem_f hge
    have hf₀_ne : f₀ ≠ 0 := fun h0 ↦ by
      have h := hge w; rw [h0, E.dual.placeNorm_zero] at h; linarith [inv_pos.mpr hr]
    let eA : K ≃ₗ[K] S.dualAnnihilator := LinearEquiv.ofBijective
      { toFun := fun a ↦ ⟨a • f₀, (hAnn _).mpr ⟨a, rfl⟩⟩
        map_add' := fun _ _ ↦ Subtype.ext (add_smul _ _ _)
        map_smul' := fun _ _ ↦ Subtype.ext (mul_smul _ _ _) }
      ⟨fun _ _ hab ↦ smul_left_injective K hf₀_ne (congrArg Subtype.val hab),
        fun g ↦ let ⟨a, ha⟩ := (hAnn g.1).mp g.2; ⟨a, Subtype.ext ha⟩⟩
    let L₁ := (E.dual.subspace S.dualAnnihilator).comapEquiv eA
    let T' := (HermitianLattice.trivial K).scaleMetric
      (fun u ↦ E.dual.placeNorm u f₀) (fun u ↦ (inv_pos.mpr hr).trans_le (hge u))
    have hL₁_eq_T' : L₁.arakelovDeg = T'.arakelovDeg :=
      arakelovDeg_eq_of_lattice_eq_placeNorm_eq
        (by ext a; simp only [L₁, T', HermitianLattice.comapEquiv_lattice, Submodule.mem_comap,
            LinearMap.coe_restrictScalars, LinearEquiv.coe_coe,
            HermitianLattice.mem_subspace_lattice, HermitianLattice.scaleMetric_lattice]
            exact hmem_f a)
        (fun u a ↦ by
          simp only [L₁, T', HermitianLattice.placeNorm_comapEquiv,
            HermitianLattice.placeNorm_subspace, HermitianLattice.placeNorm_scaleMetric,
            HermitianLattice.trivial_def, HermitianLattice.placeNorm_ofArakelovDivisor,
            ArakelovDivisor.zero_archNormAt]
          change E.dual.placeNorm u (a • f₀) = E.dual.placeNorm u f₀ * u a
          rw [E.dual.placeNorm_smul, mul_comm])
    have hT'_deg : T'.arakelovDeg = -∑ u : InfinitePlace K,
        (u.mult : ℝ) * Real.log (E.dual.placeNorm u f₀) := by
      rw [HermitianLattice.arakelovDeg_scaleMetric, HermitianLattice.arakelovDeg_trivial,
        show (HermitianLattice.trivial K).rank = 1 by
          rw [HermitianLattice.rank_def, Module.finrank_self], Nat.cast_one, one_mul, zero_sub]
    have hL₁_deg : L₁.arakelovDeg = (Module.finrank ℚ K : ℝ) * Real.log r := by
      rw [HermitianLattice.arakelovDeg_comapEquiv, hAnnDeg]
    have hsum_eq : ∑ u : InfinitePlace K, (u.mult : ℝ) * Real.log (r⁻¹) =
        ∑ u : InfinitePlace K, (u.mult : ℝ) * Real.log (E.dual.placeNorm u f₀) := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq, Real.log_inv]; linarith
    have hlog_eq := (Finset.sum_eq_sum_iff_of_le fun u _ ↦ mul_le_mul_of_nonneg_left
      (Real.log_le_log (inv_pos.mpr hr) (hge u)) (Nat.cast_nonneg _)).mp hsum_eq w
      (Finset.mem_univ w)
    have hmult_pos : (0 : ℝ) < (w.mult : ℝ) := by
      rcases w.isReal_or_isComplex with hr' | hc'
      · rw [InfinitePlace.mult_isReal ⟨w, hr'⟩]; norm_num
      · rw [InfinitePlace.mult_isComplex ⟨w, hc'⟩]; norm_num
    exact (Real.log_injOn_pos (inv_pos.mpr hr) ((inv_pos.mpr hr).trans_le (hge w))
      (mul_left_cancel₀ hmult_pos.ne' hlog_eq)).symm
  have hE_deg : E.arakelovDeg =
      -(Module.finrank ℚ K : ℝ) * (Real.log r₁ + Real.log r₂) :=
    arakelovDeg_diagRankTwo K r₁ r₂ hr₁ hr₂
  refine ⟨?_, ?_⟩
  · refine h_dual_eq (LinearMap.fst K K K) (LinearMap.range (LinearMap.inr K K K)) r₁ hr₁ ?_ ?_ ?_
      fun u ↦ ?_
    · have hadd := E.arakelovDeg_add (LinearMap.range (LinearMap.inr K K K))
      have hdeg₂ := hsub_deg (LinearMap.inr K K K) LinearMap.inr_injective r₂ hr₂
        (fun a ↦ by simp [hmem_L]) (fun u a ↦ by
          change E.placeNorm u (0, a) = r₂ * u a; have hsq := hnorm_p u 0 a
          simp only [map_zero, mul_zero, zero_pow two_ne_zero, zero_add] at hsq
          nlinarith [E.placeNorm_nonneg u (0, a), mul_nonneg hr₂.le (apply_nonneg u a)])
      rw [E.arakelovDeg_dual_subspace_dualAnnihilator]; linarith
    · intro g; rw [Submodule.mem_dualAnnihilator]; constructor
      · intro hg; refine ⟨g (1, 0), LinearMap.ext fun ⟨x, y⟩ ↦ ?_⟩
        have hy : g (0, y) = 0 := hg (0, y) ⟨y, rfl⟩
        have hxy : (x, y) = x • (1, 0) + (0, y) := by simp
        conv_rhs => rw [hxy, map_add, map_smul, hy, add_zero]
        simp [mul_comm]
      · rintro ⟨a, rfl⟩ _ ⟨y, rfl⟩; simp
    · intro a; rw [E.mem_dual_lattice, htriv_iff]; constructor
      · intro h; simpa using h (1, 0) ((hmem_L (1, 0)).mpr ⟨h1_triv, Submodule.zero_mem _⟩)
      · rintro ⟨r, rfl⟩ p hp
        obtain ⟨s, hs⟩ := (htriv_iff p.1).mp ((hmem_L p).mp hp).1
        exact ⟨r * s, by simp [map_mul, hs, Algebra.smul_def]⟩
    · have h10 : E.placeNorm u (1, 0) = r₁ := by
        have hsq := hnorm_p u 1 0
        simp only [map_one, mul_one, map_zero, mul_zero, zero_pow two_ne_zero, add_zero] at hsq
        nlinarith [E.placeNorm_nonneg u (1, 0)]
      have hcs := E.apply_placeNorm_le_dual u (LinearMap.fst K K K) (1, 0)
      rw [LinearMap.fst_apply, map_one, h10] at hcs
      exact (inv_le_iff_one_le_mul₀ hr₁).mpr (by linarith)
  · refine h_dual_eq (LinearMap.snd K K K) (LinearMap.range (LinearMap.inl K K K)) r₂ hr₂ ?_ ?_ ?_
      fun u ↦ ?_
    · have hadd := E.arakelovDeg_add (LinearMap.range (LinearMap.inl K K K))
      have hdeg₁ := hsub_deg (LinearMap.inl K K K) LinearMap.inl_injective r₁ hr₁
        (fun a ↦ by simp [hmem_L]) (fun u a ↦ by
          change E.placeNorm u (a, 0) = r₁ * u a; have hsq := hnorm_p u a 0
          simp only [map_zero, mul_zero, zero_pow two_ne_zero, add_zero] at hsq
          nlinarith [E.placeNorm_nonneg u (a, 0), mul_nonneg hr₁.le (apply_nonneg u a)])
      rw [E.arakelovDeg_dual_subspace_dualAnnihilator]; linarith
    · intro g; rw [Submodule.mem_dualAnnihilator]; constructor
      · intro hg; refine ⟨g (0, 1), LinearMap.ext fun ⟨x, y⟩ ↦ ?_⟩
        have hx : g (x, 0) = 0 := hg (x, 0) ⟨x, rfl⟩
        have hxy : (x, y) = (x, 0) + y • (0, 1) := by simp
        conv_rhs => rw [hxy, map_add, map_smul, hx, zero_add]
        simp [mul_comm]
      · rintro ⟨a, rfl⟩ _ ⟨x, rfl⟩; simp
    · intro a; rw [E.mem_dual_lattice, htriv_iff]; constructor
      · intro h; simpa using h (0, 1) ((hmem_L (0, 1)).mpr ⟨Submodule.zero_mem _, h1_triv⟩)
      · rintro ⟨r, rfl⟩ p hp
        obtain ⟨s, hs⟩ := (htriv_iff p.2).mp ((hmem_L p).mp hp).2
        exact ⟨r * s, by simp [map_mul, hs, Algebra.smul_def]⟩
    · have h01 : E.placeNorm u (0, 1) = r₂ := by
        have hsq := hnorm_p u 0 1
        simp only [map_one, mul_one, map_zero, mul_zero, zero_pow two_ne_zero, zero_add] at hsq
        nlinarith [E.placeNorm_nonneg u (0, 1)]
      have hcs := E.apply_placeNorm_le_dual u (LinearMap.snd K K K) (0, 1)
      rw [LinearMap.snd_apply, map_one, h01] at hcs
      exact (inv_le_iff_one_le_mul₀ hr₂).mpr (by linarith)

/-- Exact first dual successive minimum of `diagRankTwo K r₁ r₂ hr₁ hr₂` (`r₁ ≤ r₂`):
$\lambda_0(\overline{E}^\vee) = r_2^{-1}$. -/
theorem adelicSuccessiveMin_dual_diagRankTwo_zero (K : Type*) [Field K] [NumberField K]
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hle : r₁ ≤ r₂) :
    (diagRankTwo K r₁ r₂ hr₁ hr₂).dual.adelicSuccessiveMin
        ⟨0, by rw [Subspace.dual_finrank_eq, Module.finrank_prod, Module.finrank_self]; decide⟩ =
      r₂⁻¹ := by
  let E := diagRankTwo K r₁ r₂ hr₁ hr₂
  have hrkD : 0 < Module.finrank K (Module.Dual K (K × K)) := by
    rw [Subspace.dual_finrank_eq, Module.finrank_prod, Module.finrank_self]; decide
  refine le_antisymm ?_ ?_
  · rw [E.dual.adelicSuccessiveMin_zero_le_iff hrkD (inv_pos.mpr hr₂).le]
    refine ⟨LinearMap.snd K K K, (E.mem_dual_lattice _).mpr fun p hp ↦ ?_, fun h ↦ by
        have := congrArg (fun f : Module.Dual K (K × K) ↦ f (0, 1)) h; simp at this,
      (E.dual.supPlaceNorm_le_iff _).mpr fun w ↦
        (diagRankTwo_dual_placeNorm_fst_snd K hr₁ hr₂ w).2.le⟩
    dsimp only [E] at hp
    rw [diagRankTwo_def, HermitianLattice.orthSum_lattice, Submodule.mem_prod,
      HermitianLattice.scaleMetric_lattice, HermitianLattice.scaleMetric_lattice,
      HermitianLattice.trivial_def, HermitianLattice.ofArakelovDivisor_lattice,
      ArakelovDivisor.fractionalIdeal_zero, Units.val_one, FractionalIdeal.mem_coeToSubmodule] at hp
    exact (FractionalIdeal.mem_one_iff _).mp hp.2
  · have hlow := E.one_le_adelicSuccessiveMin_mul_dual_rev
      ⟨1, by rw [Module.finrank_prod, Module.finrank_self]; decide⟩ ⟨0, hrkD⟩
      (by
        change 1 + 0 + 1 = Module.finrank K (K × K); rw [Module.finrank_prod, Module.finrank_self])
    rw [adelicSuccessiveMin_diagRankTwo_one K hr₁ hr₂ hle] at hlow
    exact (inv_le_iff_one_le_mul₀ hr₂).mpr (by linarith)

/-- Exact second dual successive minimum of `diagRankTwo K r₁ r₂ hr₁ hr₂` (`r₁ ≤ r₂`):
$\lambda_1(\overline{E}^\vee) = r_1^{-1}$. -/
theorem adelicSuccessiveMin_dual_diagRankTwo_one (K : Type*) [Field K] [NumberField K]
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hle : r₁ ≤ r₂) :
    (diagRankTwo K r₁ r₂ hr₁ hr₂).dual.adelicSuccessiveMin
        ⟨1, by rw [Subspace.dual_finrank_eq, Module.finrank_prod, Module.finrank_self]; decide⟩ =
      r₁⁻¹ := by
  let E := diagRankTwo K r₁ r₂ hr₁ hr₂
  have hrkD : 1 < Module.finrank K (Module.Dual K (K × K)) := by
    rw [Subspace.dual_finrank_eq, Module.finrank_prod, Module.finrank_self]; decide
  refine le_antisymm ?_ ?_
  · have hmem_fs : LinearMap.fst K K K ∈ E.dual.lattice ∧ LinearMap.snd K K K ∈ E.dual.lattice := by
      constructor <;> refine (E.mem_dual_lattice _).mpr fun p hp ↦ ?_ <;>
        (dsimp only [E] at hp
         rw [diagRankTwo_def, HermitianLattice.orthSum_lattice, Submodule.mem_prod,
           HermitianLattice.scaleMetric_lattice, HermitianLattice.scaleMetric_lattice,
           HermitianLattice.trivial_def, HermitianLattice.ofArakelovDivisor_lattice,
           ArakelovDivisor.fractionalIdeal_zero, Units.val_one,
           FractionalIdeal.mem_coeToSubmodule] at hp
         first | exact (FractionalIdeal.mem_one_iff _).mp hp.1
               | exact (FractionalIdeal.mem_one_iff _).mp hp.2)
    let b : Fin 2 → E.dual.lattice := ![⟨LinearMap.fst K K K, hmem_fs.1⟩,
      ⟨LinearMap.snd K K K, hmem_fs.2⟩]
    have hb_li : LinearIndependent K (fun j ↦ (b j : Module.Dual K (K × K))) := by
      rw [Fintype.linearIndependent_iff]; intro g hg; rw [Fin.sum_univ_two] at hg
      intro j; fin_cases j
      · simpa [b] using congrArg (fun f : Module.Dual K (K × K) ↦ f (1, 0)) hg
      · simpa [b] using congrArg (fun f : Module.Dual K (K × K) ↦ f (0, 1)) hg
    refine E.dual.adelicSuccessiveMin_le ⟨1, hrkD⟩ (inv_pos.mpr hr₁).le hb_li fun j ↦
      (E.dual.supPlaceNorm_le_iff _).mpr fun w ↦ ?_
    fin_cases j
    · exact (diagRankTwo_dual_placeNorm_fst_snd K hr₁ hr₂ w).1.le
    · exact ((diagRankTwo_dual_placeNorm_fst_snd K hr₁ hr₂ w).2.le).trans
        (inv_anti₀ hr₁ hle)
  · have hlow := E.one_le_adelicSuccessiveMin_mul_dual_rev
      ⟨0, by rw [Module.finrank_prod, Module.finrank_self]; decide⟩ ⟨1, hrkD⟩
      (by
        change 0 + 1 + 1 = Module.finrank K (K × K); rw [Module.finrank_prod, Module.finrank_self])
    rw [adelicSuccessiveMin_diagRankTwo_zero K hr₁ hr₂ hle] at hlow
    exact (inv_le_iff_one_le_mul₀ hr₁).mpr (by linarith)

/-- **Exact Sharpness of Complementary Products on Diagonal Lattices**:
for every `0 < r₁ ≤ r₂`, both complementary products equal `1`. -/
theorem adelicSuccessiveMin_mul_dual_diagRankTwo (K : Type*) [Field K] [NumberField K]
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hle : r₁ ≤ r₂) :
    let E := diagRankTwo K r₁ r₂ hr₁ hr₂
    E.adelicSuccessiveMin ⟨0, by rw [Module.finrank_prod, Module.finrank_self]; decide⟩ *
        E.dual.adelicSuccessiveMin
          ⟨1, by rw [Subspace.dual_finrank_eq, Module.finrank_prod, Module.finrank_self]; decide⟩ =
        1 ∧
      E.adelicSuccessiveMin ⟨1, by rw [Module.finrank_prod, Module.finrank_self]; decide⟩ *
        E.dual.adelicSuccessiveMin
          ⟨0, by rw [Subspace.dual_finrank_eq, Module.finrank_prod, Module.finrank_self]; decide⟩ =
        1 := by
  dsimp only
  rw [adelicSuccessiveMin_diagRankTwo_zero K hr₁ hr₂ hle,
    adelicSuccessiveMin_diagRankTwo_one K hr₁ hr₂ hle,
    adelicSuccessiveMin_dual_diagRankTwo_zero K hr₁ hr₂ hle,
    adelicSuccessiveMin_dual_diagRankTwo_one K hr₁ hr₂ hle,
    mul_inv_cancel₀ hr₁.ne', mul_inv_cancel₀ hr₂.ne']
  exact ⟨rfl, rfl⟩

/-- **Necessity of Index Reversal (Parametric Sharpness Counterexample)**:
for every `ε > 0` and every `B : ℝ`, there exists a diagonal lattice `E` over `K` whose
same-index products violate BOTH sides of transference:
$\lambda_0(\overline{E})\lambda_0(\overline{E}^\vee) < \varepsilon$ and
$B < \lambda_1(\overline{E})\lambda_1(\overline{E}^\vee)$. -/
theorem exists_diagRankTwo_unpaired_product_sharpness (K : Type*) [Field K] [NumberField K]
    {ε : ℝ} (hε : 0 < ε) (B : ℝ) :
    ∃ (r₁ r₂ : ℝ) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂), r₁ ≤ r₂ ∧
      let E := diagRankTwo K r₁ r₂ hr₁ hr₂
      E.adelicSuccessiveMin ⟨0, by rw [Module.finrank_prod, Module.finrank_self]; decide⟩ *
          E.dual.adelicSuccessiveMin
            ⟨0, by
              rw [Subspace.dual_finrank_eq, Module.finrank_prod, Module.finrank_self]; decide⟩ <
          ε ∧
        B < E.adelicSuccessiveMin ⟨1, by rw [Module.finrank_prod, Module.finrank_self]; decide⟩ *
          E.dual.adelicSuccessiveMin
            ⟨1, by
              rw [Subspace.dual_finrank_eq, Module.finrank_prod, Module.finrank_self]; decide⟩ := by
  let M : ℝ := max (max (ε⁻¹ + 1) (B + 1)) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have h1_le_M : (1 : ℝ) ≤ M := le_max_right _ _
  have hB_lt_M : B < M := lt_of_lt_of_le (by linarith)
    ((le_max_right _ _).trans (le_max_left _ _))
  have hinv_lt : M⁻¹ < ε := by
    have hεM : ε⁻¹ < M := lt_of_lt_of_le (by linarith)
      ((le_max_left _ _).trans (le_max_left _ _))
    exact (inv_lt_comm₀ hM_pos hε).mpr hεM
  refine ⟨1, M, zero_lt_one, hM_pos, h1_le_M, ?_⟩
  dsimp only
  rw [adelicSuccessiveMin_diagRankTwo_zero K zero_lt_one hM_pos h1_le_M,
    adelicSuccessiveMin_diagRankTwo_one K zero_lt_one hM_pos h1_le_M,
    adelicSuccessiveMin_dual_diagRankTwo_zero K zero_lt_one hM_pos h1_le_M,
    adelicSuccessiveMin_dual_diagRankTwo_one K zero_lt_one hM_pos h1_le_M,
    one_mul, inv_one, mul_one]
  exact ⟨hinv_lt, hB_lt_M⟩

/-- Exact dual adelic successive minima of `hexagonalRatRankTwo`: both equal `2 / √3`. -/
theorem adelicSuccessiveMin_dual_hexagonalRatRankTwo
    (i : Fin (Module.finrank ℚ (Module.Dual ℚ (ℚ × ℚ)))) :
    hexagonalRatRankTwo.dual.adelicSuccessiveMin i = 2 / Real.sqrt 3 := by
  have hdimD : Module.finrank ℚ (Module.Dual ℚ (ℚ × ℚ)) = 2 := by
    rw [Subspace.dual_finrank_eq, Module.finrank_prod, Module.finrank_self]
  let E := hexagonalRatRankTwo
  let e : (ℚ × ℚ) ≃ₗ[ℚ] Module.Dual ℚ (ℚ × ℚ) :=
    { toFun := fun ab ↦ ab.1 • LinearMap.fst ℚ ℚ ℚ + ab.2 • LinearMap.snd ℚ ℚ ℚ
      invFun := fun f ↦ (f (1, 0), f (0, 1))
      map_add' := fun _ _ ↦ LinearMap.ext fun ⟨x, y⟩ ↦ by simp; ring
      map_smul' := fun _ _ ↦ LinearMap.ext fun ⟨x, y⟩ ↦ by simp; ring
      left_inv := fun ⟨a, b⟩ ↦ by ext <;> simp
      right_inv := fun f ↦ LinearMap.ext fun ⟨x, y⟩ ↦ by
        have hxy : (x, y) = x • (1, 0) + y • (0, 1) := by simp
        conv_rhs => rw [hxy, map_add, map_smul, map_smul]
        simp [mul_comm] }
  have he_norm : ∀ (w : InfinitePlace ℚ) (p : ℚ × ℚ),
      E.dual.placeNorm w (e p) ^ 2 =
        (4 / 3 : ℝ) * ((p.1 : ℝ) ^ 2 - (p.1 : ℝ) * (p.2 : ℝ) + (p.2 : ℝ) ^ 2) := by
    intro w p
    have hsum1 : ∑ u : InfinitePlace ℚ, u.mult = 1 := by
      rw [InfinitePlace.sum_mult_eq, Module.finrank_self]
    have hmult_pos : ∀ u : InfinitePlace ℚ, 1 ≤ u.mult := fun u ↦ by
      rcases u.isReal_or_isComplex with hr | hc
      · rw [InfinitePlace.mult_isReal ⟨u, hr⟩]
      · rw [InfinitePlace.mult_isComplex ⟨u, hc⟩]; decide
    have huniq : ∀ u : InfinitePlace ℚ, u = w := fun u ↦ by
      by_contra hne
      have h2 := Finset.add_le_sum (f := fun t : InfinitePlace ℚ ↦ t.mult)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ u) (Finset.mem_univ w) hne
      linarith [hmult_pos u, hmult_pos w]
    have hw_eq : E.dual.placeNorm w (e p) ^ 2 = ‖E.dual.archEmbed (e p)‖ ^ 2 := by
      rw [E.dual.norm_archEmbed_sq, E.dual.globalNormSq_def,
        Finset.sum_eq_single w (fun u _ hne ↦ absurd (huniq u) hne)
          (fun h ↦ absurd (Finset.mem_univ w) h)]
      rw [Finset.sum_eq_single w (fun u _ hne ↦ absurd (huniq u) hne)
        (fun h ↦ absurd (Finset.mem_univ w) h)] at hsum1
      rw [hsum1, Nat.cast_one, one_mul]
    let u : ℚ × ℚ := ((4 / 3 : ℚ) * p.1 - (2 / 3 : ℚ) * p.2,
      -(2 / 3 : ℚ) * p.1 + (4 / 3 : ℚ) * p.2)
    have hΦ_eq : HermitianMetric.dualArchIsometry E.metric
        (cast (congrArg ambientArchSpace E.dual_metric) (E.dual.archEmbed (e p))) =
        E.archEmbed u := by
      apply ext_inner_left ℝ; intro z
      have hspan : z ∈ Submodule.span ℝ (E.realLattice : Set (ambientArchSpace E.metric)) := by
        rw [IsZLattice.span_top]; trivial
      refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
        (fun _ _ _ _ h1 h2 ↦ by rw [inner_add_left, inner_add_left, h1, h2])
        (fun c _ _ h1 ↦ by rw [inner_smul_left, inner_smul_left, h1]) hspan
      obtain ⟨q, -, rfl⟩ := (E.mem_realLattice y).mp hy
      rw [E.inner_archEmbed_dualArchIsometry q (e p), inner_archEmbed_hexagonalRatRankTwo]
      have htr : Algebra.trace ℚ ℚ (e p q) = p.1 * q.1 + p.2 * q.2 := by
        simp [e, Algebra.trace_self]
      rw [htr]; dsimp only [u]; push_cast; ring
    have hiso : ‖E.dual.archEmbed (e p)‖ = ‖E.archEmbed u‖ := by
      rw [← hΦ_eq, (HermitianMetric.dualArchIsometry E.metric).norm_map,
        ← castArchIso_apply E.dual_metric, (castArchIso E.dual_metric).norm_map]
    rw [hw_eq, hiso, ← real_inner_self_eq_norm_sq, inner_archEmbed_hexagonalRatRankTwo]
    dsimp only [u]; push_cast; ring
  have hmem_e : ∀ p : ℚ × ℚ, e p ∈ E.dual.lattice ↔
      (∃ a : ℤ, (a : ℚ) = p.1) ∧ (∃ b : ℤ, (b : ℚ) = p.2) := fun p ↦ by
    rw [E.mem_dual_lattice]; constructor
    · intro h
      obtain ⟨r1, hr1⟩ := h (1, 0) ((mem_hexagonalRatRankTwo_lattice _).mpr
        ⟨⟨1, by norm_num⟩, ⟨0, by norm_num⟩⟩)
      obtain ⟨r2, hr2⟩ := h (0, 1) ((mem_hexagonalRatRankTwo_lattice _).mpr
        ⟨⟨0, by norm_num⟩, ⟨1, by norm_num⟩⟩)
      obtain ⟨a, ha⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ℤ) (K := ℚ)).mp r1.2
      obtain ⟨b, hb⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ℤ) (K := ℚ)).mp r2.2
      exact ⟨⟨a, by simpa [e] using ha.trans hr1⟩, ⟨b, by simpa [e] using hb.trans hr2⟩⟩
    · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ q hq
      obtain ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ := (mem_hexagonalRatRankTwo_lattice q).mp hq
      exact ⟨((a * c + b * d : ℤ) : 𝓞 ℚ), by simp [e, ← ha, ← hb, ← hc, ← hd]⟩
  have h2sq : (2 / Real.sqrt 3) ^ 2 = 4 / 3 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h2pos : 0 < 2 / Real.sqrt 3 := div_pos zero_lt_two (Real.sqrt_pos.mpr (by norm_num))
  refine le_antisymm ?_ ?_
  · refine (E.dual.monotone_adelicSuccessiveMin
      (show i ≤ ⟨1, by rw [hdimD]; decide⟩ from Nat.le_of_lt_succ (i.isLt.trans_eq hdimD))).trans ?_
    let b : Fin 2 → E.dual.lattice :=
      ![⟨e (1, 0), (hmem_e (1, 0)).mpr ⟨⟨1, by norm_num⟩, ⟨0, by norm_num⟩⟩⟩,
        ⟨e (0, 1), (hmem_e (0, 1)).mpr ⟨⟨0, by norm_num⟩, ⟨1, by norm_num⟩⟩⟩]
    have hb_li : LinearIndependent ℚ (fun j ↦ (b j : Module.Dual ℚ (ℚ × ℚ))) := by
      rw [Fintype.linearIndependent_iff]; intro g hg; rw [Fin.sum_univ_two] at hg
      intro j; fin_cases j
      · simpa [b, e] using congrArg (fun f : Module.Dual ℚ (ℚ × ℚ) ↦ f (1, 0)) hg
      · simpa [b, e] using congrArg (fun f : Module.Dual ℚ (ℚ × ℚ) ↦ f (0, 1)) hg
    refine E.dual.adelicSuccessiveMin_le ⟨1, by rw [hdimD]; decide⟩ h2pos.le hb_li fun j ↦
      (E.dual.supPlaceNorm_le_iff _).mpr fun w ↦ ?_
    fin_cases j
    · change E.dual.placeNorm w (e (1, 0)) ≤ 2 / Real.sqrt 3
      have hsq := he_norm w (1, 0); norm_num at hsq
      nlinarith [h2sq, E.dual.placeNorm_nonneg w (e (1, 0))]
    · change E.dual.placeNorm w (e (0, 1)) ≤ 2 / Real.sqrt 3
      have hsq := he_norm w (0, 1); norm_num at hsq
      nlinarith [h2sq, E.dual.placeNorm_nonneg w (e (0, 1))]
  · have hposD : 0 < Module.finrank ℚ (Module.Dual ℚ (ℚ × ℚ)) := by rw [hdimD]; decide
    refine le_trans ?_
      (E.dual.monotone_adelicSuccessiveMin (show ⟨0, hposD⟩ ≤ i from Nat.zero_le _))
    obtain ⟨f, hfL, hf0, hfn⟩ := (E.dual.adelicSuccessiveMin_zero_le_iff hposD
      (E.dual.adelicSuccessiveMin_nonneg ⟨0, hposD⟩)).mp le_rfl
    let p := e.symm f; have hfp : e p = f := e.apply_symm_apply f
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := (hmem_e p).mp (hfp.symm ▸ hfL)
    have hab_ne : a ≠ 0 ∨ b ≠ 0 := by
      by_contra h; push Not at h; apply hf0; rw [← hfp]
      rw [show p = 0 from Prod.ext (by simp [← ha, h.1]) (by simp [← hb, h.2]), map_zero]
    have hint : (1 : ℤ) ≤ a ^ 2 - a * b + b ^ 2 := by
      rcases hab_ne with ha0 | hb0
      · nlinarith [Int.one_le_abs ha0, sq_abs a, sq_nonneg (a - b), sq_nonneg (2 * b - a)]
      · nlinarith [Int.one_le_abs hb0, sq_abs b, sq_nonneg (a - b), sq_nonneg (2 * a - b)]
    obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace ℚ))
    have hsq := he_norm w p; rw [hfp, ← ha, ← hb, Rat.cast_intCast, Rat.cast_intCast] at hsq
    have hintR : (1 : ℝ) ≤ (a : ℝ) ^ 2 - (a : ℝ) * (b : ℝ) + (b : ℝ) ^ 2 := by exact_mod_cast hint
    nlinarith [h2sq, (E.dual.placeNorm_le_supPlaceNorm w f).trans hfn, E.dual.placeNorm_nonneg w f]
end ExactDualFamiliesAndSharpness
section GroundRealizations
local instance instTransExtFour : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) := by
  convert CyclotomicField.isCyclotomicExtension 4 ℚ; exact Subsingleton.elim _ _

local instance instTransExtThree : IsCyclotomicExtension {3} ℚ (CyclotomicField 3 ℚ) := by
  convert CyclotomicField.isCyclotomicExtension 3 ℚ; exact Subsingleton.elim _ _

/-- **Diagonal Integer Lattice Ground Transference Witness over $\mathbb{Q}$**:
for `diagRankTwo ℚ (1/2) 2`, verifies exact dual minima `1/2, 2`, exact dual slope identity
`muMax = -dual.muMin = log 2`, exact complementary products `= 1`, and `C(ℚ) = 1`. -/
theorem diagRatRankTwo_transference_exact :
    let E := diagRankTwo ℚ (1 / 2) 2 (by norm_num) (by norm_num)
    E.dual.adelicSuccessiveMin
        ⟨0, by rw [Subspace.dual_finrank_eq, Module.finrank_prod, Module.finrank_self]; decide⟩ =
        1 / 2 ∧
      E.dual.adelicSuccessiveMin
        ⟨1, by rw [Subspace.dual_finrank_eq, Module.finrank_prod, Module.finrank_self]; decide⟩ =
        2 ∧
      E.muMax = -E.dual.muMin ∧
      E.muMax = Real.log 2 ∧
      E.adelicSuccessiveMin ⟨0, by rw [Module.finrank_prod, Module.finrank_self]; decide⟩ *
        E.dual.adelicSuccessiveMin
          ⟨1, by rw [Subspace.dual_finrank_eq, Module.finrank_prod, Module.finrank_self]; decide⟩ =
        1 ∧
      banaszczykGaudronConstant ℚ = 1 := by
  dsimp only
  let E := diagRankTwo ℚ (1 / 2) 2 (by norm_num) (by norm_num)
  have hmu : E.muMax = Real.log 2 := by
    rw [muMax_diagRankTwo_of_lt ℚ (r₁ := 1 / 2) (r₂ := 2) (by norm_num) (by norm_num)
      (by norm_num), Module.finrank_self, Nat.cast_one, neg_one_mul, one_div, Real.log_inv, neg_neg]
  refine ⟨?_, ?_, E.muMax_eq_neg_muMin_dual, hmu, ?_, banaszczykGaudronConstant_rat⟩
  · simpa [one_div] using adelicSuccessiveMin_dual_diagRankTwo_zero ℚ (r₁ := 1 / 2) (r₂ := 2)
      (by norm_num) (by norm_num) (by norm_num)
  · simpa using adelicSuccessiveMin_dual_diagRankTwo_one ℚ (r₁ := 1 / 2) (r₂ := 2)
      (by norm_num) (by norm_num) (by norm_num)
  · exact (adelicSuccessiveMin_mul_dual_diagRankTwo ℚ (r₁ := 1 / 2) (r₂ := 2)
      (by norm_num) (by norm_num) (by norm_num)).1

/-- **Imaginary Quadratic Ground Transference Witness over $\mathbb{Q}(i)$**:
for `gaussianUnstableRankTwo`, verifies exact dual minima `1/2, 2`, exact dual slope identity
`muMax = -dual.muMin = 2 log 2`, exact product `= 1`, and Banaszczyk–Gaudron upper bound. -/
theorem gaussianUnstableRankTwo_transference_exact :
    gaussianUnstableRankTwo.dual.adelicSuccessiveMin
        ⟨0, by rw [Subspace.dual_finrank_eq, Module.finrank_prod, Module.finrank_self]; decide⟩ =
        1 / 2 ∧
      gaussianUnstableRankTwo.dual.adelicSuccessiveMin
        ⟨1, by rw [Subspace.dual_finrank_eq, Module.finrank_prod, Module.finrank_self]; decide⟩ =
        2 ∧
      gaussianUnstableRankTwo.muMax = -gaussianUnstableRankTwo.dual.muMin ∧
      gaussianUnstableRankTwo.muMax = 2 * Real.log 2 ∧
      gaussianUnstableRankTwo.adelicSuccessiveMin
          ⟨0, by rw [Module.finrank_prod, Module.finrank_self]; decide⟩ *
        gaussianUnstableRankTwo.dual.adelicSuccessiveMin
          ⟨1, by rw [Subspace.dual_finrank_eq, Module.finrank_prod, Module.finrank_self]; decide⟩ =
        1 ∧
      banaszczykGaudronConstant (CyclotomicField 4 ℚ) = 2 * (4 : ℝ) ^ ((3 : ℝ) / 4) := by
  have hfin : Module.finrank ℚ (CyclotomicField 4 ℚ) = 2 := by
    rw [IsCyclotomicExtension.Rat.finrank 4 (CyclotomicField 4 ℚ)]; decide
  refine ⟨?_, ?_, gaussianUnstableRankTwo.muMax_eq_neg_muMin_dual,
    muMax_gaussianUnstableRankTwo, ?_, by
      rw [banaszczykGaudronConstant, hfin, abs_discr_cyclotomicField_four]; norm_num⟩
  · rw [gaussianUnstableRankTwo_def]
    simpa [one_div] using adelicSuccessiveMin_dual_diagRankTwo_zero (CyclotomicField 4 ℚ)
      (r₁ := 1 / 2) (r₂ := 2) (by norm_num) (by norm_num) (by norm_num)
  · rw [gaussianUnstableRankTwo_def]
    simpa using adelicSuccessiveMin_dual_diagRankTwo_one (CyclotomicField 4 ℚ)
      (r₁ := 1 / 2) (r₂ := 2) (by norm_num) (by norm_num) (by norm_num)
  · rw [gaussianUnstableRankTwo_def]
    exact (adelicSuccessiveMin_mul_dual_diagRankTwo (CyclotomicField 4 ℚ)
      (r₁ := 1 / 2) (r₂ := 2) (by norm_num) (by norm_num) (by norm_num)).1

/-- **Eisenstein Ground Transference Witness over $\mathbb{Q}(\zeta_3)$**:
for `eisensteinUnstableRankTwo`, verifies exact dual minima `1/2, 2`, exact dual slope identity
`muMax = -dual.muMin = 2 log 2`, exact product `= 1`, and explicit field constant. -/
theorem eisensteinUnstableRankTwo_transference_exact :
    eisensteinUnstableRankTwo.dual.adelicSuccessiveMin
        ⟨0, by rw [Subspace.dual_finrank_eq, Module.finrank_prod, Module.finrank_self]; decide⟩ =
        1 / 2 ∧
      eisensteinUnstableRankTwo.dual.adelicSuccessiveMin
        ⟨1, by rw [Subspace.dual_finrank_eq, Module.finrank_prod, Module.finrank_self]; decide⟩ =
        2 ∧
      eisensteinUnstableRankTwo.muMax = -eisensteinUnstableRankTwo.dual.muMin ∧
      eisensteinUnstableRankTwo.muMax = 2 * Real.log 2 ∧
      eisensteinUnstableRankTwo.adelicSuccessiveMin
          ⟨0, by rw [Module.finrank_prod, Module.finrank_self]; decide⟩ *
        eisensteinUnstableRankTwo.dual.adelicSuccessiveMin
          ⟨1, by rw [Subspace.dual_finrank_eq, Module.finrank_prod, Module.finrank_self]; decide⟩ =
        1 ∧
      banaszczykGaudronConstant (CyclotomicField 3 ℚ) = 2 * (3 : ℝ) ^ ((3 : ℝ) / 4) := by
  have hfin : Module.finrank ℚ (CyclotomicField 3 ℚ) = 2 := by
    rw [IsCyclotomicExtension.Rat.finrank 3 (CyclotomicField 3 ℚ)]; decide
  refine ⟨?_, ?_, eisensteinUnstableRankTwo.muMax_eq_neg_muMin_dual,
    muMax_eisensteinUnstableRankTwo, ?_, by
      rw [banaszczykGaudronConstant, hfin, abs_discr_cyclotomicField_three]; norm_num⟩
  · rw [eisensteinUnstableRankTwo_def]
    simpa [one_div] using adelicSuccessiveMin_dual_diagRankTwo_zero (CyclotomicField 3 ℚ)
      (r₁ := 1 / 2) (r₂ := 2) (by norm_num) (by norm_num) (by norm_num)
  · rw [eisensteinUnstableRankTwo_def]
    simpa using adelicSuccessiveMin_dual_diagRankTwo_one (CyclotomicField 3 ℚ)
      (r₁ := 1 / 2) (r₂ := 2) (by norm_num) (by norm_num) (by norm_num)
  · rw [eisensteinUnstableRankTwo_def]
    exact (adelicSuccessiveMin_mul_dual_diagRankTwo (CyclotomicField 3 ℚ)
      (r₁ := 1 / 2) (r₂ := 2) (by norm_num) (by norm_num) (by norm_num)).1

/-- **Rank-2 Strict-Gap Transference Witness ($A_2$ Hexagonal Lattice)**:
`hexagonalRatRankTwo` attains dual minima `2 / √3` and transference product `2 / √3` strictly
inside `(1, 2)`, showing that the lower bound `1` is strict for non-orthogonal lattices while the
rational Banaszczyk upper bound `r = 2` holds strictly. -/
theorem hexagonalRatRankTwo_transference_strict_gt_one :
    hexagonalRatRankTwo.dual.adelicSuccessiveMin
        ⟨0, by rw [Subspace.dual_finrank_eq, Module.finrank_prod, Module.finrank_self]; decide⟩ =
        2 / Real.sqrt 3 ∧
      hexagonalRatRankTwo.dual.adelicSuccessiveMin
        ⟨1, by rw [Subspace.dual_finrank_eq, Module.finrank_prod, Module.finrank_self]; decide⟩ =
        2 / Real.sqrt 3 ∧
      hexagonalRatRankTwo.adelicSuccessiveMin
          ⟨0, by rw [Module.finrank_prod, Module.finrank_self]; decide⟩ *
        hexagonalRatRankTwo.dual.adelicSuccessiveMin
          ⟨1, by rw [Subspace.dual_finrank_eq, Module.finrank_prod, Module.finrank_self]; decide⟩ =
        2 / Real.sqrt 3 ∧
      1 < 2 / Real.sqrt 3 ∧ 2 / Real.sqrt 3 < 2 := by
  have hsq3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hpos3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨adelicSuccessiveMin_dual_hexagonalRatRankTwo _,
    adelicSuccessiveMin_dual_hexagonalRatRankTwo _, by
      rw [adelicSuccessiveMin_hexagonalRatRankTwo, adelicSuccessiveMin_dual_hexagonalRatRankTwo,
        one_mul],
    (one_lt_div hpos3).mpr (by nlinarith), (div_lt_iff₀ hpos3).mpr (by nlinarith)⟩

/-- **Rank-1 Dual Endpoint Sharpness**: for `ozBundle (Real.log 2)`, the rational transference
inequality `1 ≤ λ₀(E) * λ₀(E^∨) ≤ 1` collapses to exact equality `1` with dual slope identity
`muMax = -dual.muMin = log 2`. -/
theorem ozBundle_transference_endpoint_sharpness :
    (ozBundle (Real.log 2)).muMax = -(ozBundle (Real.log 2)).dual.muMin ∧
      (ozBundle (Real.log 2)).muMax = Real.log 2 ∧
      (ozBundle (Real.log 2)).adelicSuccessiveMin
          ⟨0, by rw [Module.finrank_self]; decide⟩ *
        (ozBundle (Real.log 2)).dual.adelicSuccessiveMin
          ⟨0, by rw [Subspace.dual_finrank_eq, Module.finrank_self]; decide⟩ = 1 := by
  have hban := (ozBundle (Real.log 2)).adelic_banaszczyk_transference_rat
    (by rw [Module.finrank_self]; decide)
  rw [rank_ozBundle, Nat.cast_one] at hban; dsimp only at hban
  rw [show (⟨Module.finrank ℚ (Module.Dual ℚ ℚ) - 1, Nat.sub_lt
      (by rw [Subspace.dual_finrank_eq, Module.finrank_self]; decide) one_pos⟩ :
      Fin (Module.finrank ℚ (Module.Dual ℚ ℚ))) =
      ⟨0, by rw [Subspace.dual_finrank_eq, Module.finrank_self]; decide⟩ from
    Fin.ext (by simp [Subspace.dual_finrank_eq])] at hban
  exact ⟨(ozBundle (Real.log 2)).muMax_eq_neg_muMin_dual, muMax_ozBundle _,
    le_antisymm hban.2 hban.1⟩

end GroundRealizations

end PaperLib.AlgebraicGeometry.Hermitian
