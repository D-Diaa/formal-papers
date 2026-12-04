module

public import PaperLib.Analysis.SeveralComplexVariablesDbar.HodgeH1Loc

import PaperLib.Analysis.SeveralComplexVariablesDbar.CompactSupport
import TauCeti.Analysis.Complex.Wirtinger.LeviForm

/-!
# Distributional Hodge–Laplacian Identity for Minimal-Norm `∂̄`-Solutions

This module proves the distributional Hodge–Laplacian identity for Kohn minimal-norm `∂̄`-solutions
with smooth weight `φ ∈ C^∞(U, ℝ)` and `C¹` right-hand side `v`, together with `C^∞` regularity
helpers for coordinate Wirtinger derivatives `Complex.wderivC` and `Complex.dbarC`.

## Main declarations

* `Complex.contDiff_wderivC_of_contDiff`, `Complex.contDiff_dbarC_of_contDiff`,
  `Complex.contDiffOn_wderivC_of_contDiffOn`, `Complex.contDiffOn_dbarC_of_contDiffOn`:
  smoothness preservation for coordinate Wirtinger derivatives.
* `Complex.weak_hodge_laplacian_identity`: distributional Hodge–Laplacian identity expressing
  `∑_j ∫ u_K · ∂̄_j ∂_j ξ` via forcing `∂_j v`, zero-th order Levi-weight terms, and first-order
  `∂̄_k u` couplings with exact cross-term cancellation.
-/

@[expose] public section

open ComplexConjugate ContinuousLinearMap Filter Finset MeasureTheory Metric Set TauCeti
  TopologicalSpace
open scoped ContDiff ENNReal NNReal Topology

namespace Complex

/-! ### Distributional Hodge–Laplacian Identity -/

section WeakHodgeLaplacian

private lemma neg_one_pow_cross_sign_add_eq_zero {ι : Type*} [LinearOrder ι]
    {K : Finset ι} {k j : ι} (hk : k ∈ K) (hj : j ∉ K) :
    (-1 : ℂ) ^ #{i ∈ K | i < j} * (-1 : ℂ) ^ #{i ∈ insert j K | i < k} +
      (-1 : ℂ) ^ #{i ∈ K | i < k} * (-1 : ℂ) ^ #{i ∈ K.erase k | i < j} = 0 := by
  have hne : j ≠ k := fun h ↦ hj (h ▸ hk)
  rcases lt_or_gt_of_ne hne with hjk | hkj
  · have h1 : #{i ∈ insert j K | i < k} = #{i ∈ K | i < k} + 1 := by
      simp [Finset.filter_insert, hjk, hj]
    have h2 : #{i ∈ K.erase k | i < j} = #{i ∈ K | i < j} := by
      congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_erase, and_congr_left_iff]
      intro hij
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨(hij.trans hjk).ne, h⟩⟩
    rw [h1, h2, pow_succ]; ring
  · have h1 : #{i ∈ insert j K | i < k} = #{i ∈ K | i < k} := by
      simp [Finset.filter_insert, not_lt.2 hkj.le]
    have h2 : #{i ∈ K | i < j} = #{i ∈ K.erase k | i < j} + 1 := by
      have heq : {i ∈ K | i < j} = insert k {i ∈ K.erase k | i < j} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨hiK, hij⟩
          by_cases hik : i = k
          · exact Or.inl hik
          · exact Or.inr ⟨⟨hik, hiK⟩, hij⟩
        · rintro (rfl | ⟨⟨_, hiK⟩, hij⟩)
          · exact ⟨hk, hkj⟩
          · exact ⟨hiK, hij⟩
      rw [heq, Finset.card_insert_of_notMem]
      simp
    rw [h1, h2, pow_succ]; ring

/-- Smoothness of the coordinate holomorphic Wirtinger derivative `Complex.wderivC`. -/
theorem contDiff_wderivC_of_contDiff {n : ℕ} {f : (Fin n → ℂ) → ℂ} (hf : ContDiff ℝ ∞ f)
    (j : Fin n) : ContDiff ℝ ∞ (wderivC f j) := by
  have hdf : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have heq : wderivC f j = fun z ↦
      (2 : ℂ)⁻¹ • (fderiv ℝ f z (Pi.single j 1) -
        Complex.I • fderiv ℝ f z (Complex.I • Pi.single j 1)) :=
    funext fun z ↦ by rw [wderivC_def, wirtingerDeriv_apply]
  rw [heq]
  exact (((hdf.clm_apply contDiff_const).sub
    ((hdf.clm_apply contDiff_const).const_smul Complex.I)).const_smul (2 : ℂ)⁻¹)

/-- Smoothness of the coordinate antiholomorphic Wirtinger derivative `Complex.dbarC`. -/
theorem contDiff_dbarC_of_contDiff {n : ℕ} {f : (Fin n → ℂ) → ℂ} (hf : ContDiff ℝ ∞ f)
    (j : Fin n) : ContDiff ℝ ∞ (dbarC f j) := by
  have hdf : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have heq : dbarC f j = fun z ↦
      (2 : ℂ)⁻¹ • (fderiv ℝ f z (Pi.single j 1) +
        Complex.I • fderiv ℝ f z (Complex.I • Pi.single j 1)) :=
    funext fun z ↦ by rw [dbarC_def, conjWirtingerDeriv_apply]
  rw [heq]
  exact (((hdf.clm_apply contDiff_const).add
    ((hdf.clm_apply contDiff_const).const_smul Complex.I)).const_smul (2 : ℂ)⁻¹)

/-- Local smoothness of `Complex.wderivC` on an open set. -/
theorem contDiffOn_wderivC_of_contDiffOn {n : ℕ} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    {f : (Fin n → ℂ) → ℂ} (hf : ContDiffOn ℝ ∞ f U) (j : Fin n) :
    ContDiffOn ℝ ∞ (wderivC f j) U := by
  have hdf : ContDiffOn ℝ ∞ (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (by simp)
  have heq : wderivC f j = fun z ↦
      (2 : ℂ)⁻¹ • (fderiv ℝ f z (Pi.single j 1) -
        Complex.I • fderiv ℝ f z (Complex.I • Pi.single j 1)) :=
    funext fun z ↦ by rw [wderivC_def, wirtingerDeriv_apply]
  rw [heq]
  exact (((hdf.clm_apply contDiffOn_const).sub
    ((hdf.clm_apply contDiffOn_const).const_smul Complex.I)).const_smul (2 : ℂ)⁻¹)

/-- Local smoothness of `Complex.dbarC` on an open set. -/
theorem contDiffOn_dbarC_of_contDiffOn {n : ℕ} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    {f : (Fin n → ℂ) → ℂ} (hf : ContDiffOn ℝ ∞ f U) (j : Fin n) :
    ContDiffOn ℝ ∞ (dbarC f j) U := by
  have hdf : ContDiffOn ℝ ∞ (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (by simp)
  have heq : dbarC f j = fun z ↦
      (2 : ℂ)⁻¹ • (fderiv ℝ f z (Pi.single j 1) +
        Complex.I • fderiv ℝ f z (Complex.I • Pi.single j 1)) :=
    funext fun z ↦ by rw [dbarC_def, conjWirtingerDeriv_apply]
  rw [heq]
  exact (((hdf.clm_apply contDiffOn_const).add
    ((hdf.clm_apply contDiffOn_const).const_smul Complex.I)).const_smul (2 : ℂ)⁻¹)

private lemma conj_wderivC_ofReal {n : ℕ} {ξ : (Fin n → ℂ) → ℝ} (hξ : ContDiff ℝ ∞ ξ)
    (k : Fin n) (z : Fin n → ℂ) :
    conj (wderivC (fun y ↦ (ξ y : ℂ)) k z) = dbarC (fun y ↦ (ξ y : ℂ)) k z := by
  have hfd : HasFDerivAt (fun y ↦ (ξ y : ℂ))
      (Complex.ofRealCLM.comp (fderiv ℝ ξ z)) z :=
    Complex.ofRealCLM.hasFDerivAt.comp z (hξ.differentiable (by simp) z).hasFDerivAt
  rw [wderivC_def, dbarC_def, wirtingerDeriv_apply, conjWirtingerDeriv_apply, hfd.fderiv]
  apply Complex.ext <;> simp

private lemma conj_dbarC_apply {n : ℕ} {g : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hg : DifferentiableAt ℝ g z) (j : Fin n) :
    conj (dbarC g j z) = wderivC (fun y ↦ conj (g y)) j z := by
  have hfd : HasFDerivAt (fun y ↦ conj (g y))
      (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ g z)) z :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp z hg.hasFDerivAt
  rw [dbarC_def, wderivC_def, conjWirtingerDeriv_apply, wirtingerDeriv_apply, hfd.fderiv]
  apply Complex.ext <;> simp <;> ring

private lemma conj_dbarC_wderivC_ofReal {n : ℕ} {ξ : (Fin n → ℂ) → ℝ} (hξ : ContDiff ℝ ∞ ξ)
    (j k : Fin n) (z : Fin n → ℂ) :
    conj (dbarC (wderivC (fun y ↦ (ξ y : ℂ)) k) j z) =
      dbarC (wderivC (fun y ↦ (ξ y : ℂ)) j) k z := by
  have hw_sm : ContDiff ℝ ∞ (wderivC (fun y ↦ (ξ y : ℂ)) k) :=
    contDiff_wderivC_of_contDiff (Complex.ofRealCLM.contDiff.comp hξ) k
  rw [conj_dbarC_apply (hw_sm.differentiable (by simp) z) j]
  have hcongr : (fun y ↦ conj (wderivC (fun t ↦ (ξ t : ℂ)) k y)) =
      dbarC (fun t ↦ (ξ t : ℂ)) k := funext fun y ↦ conj_wderivC_ofReal hξ k y
  rw [hcongr]
  have hξ2 : ContDiffAt ℝ 2 ξ z := (hξ.of_le (by simp)).contDiffAt
  have h1 := TauCeti.wirtingerDeriv_conjWirtingerDeriv_eq_leviForm hξ2
    (Pi.single k 1) (Pi.single j 1)
  have h2 := TauCeti.conjWirtingerDeriv_wirtingerDeriv_eq_leviForm hξ2
    (Pi.single k 1) (Pi.single j 1)
  exact h1.trans h2.symm

/-- **Distributional Hodge–Laplacian identity** on an open set `U ⊆ Fin n → ℂ`: if `u` solves
`∂̄ u = v` (`v ∈ C¹(U)`), satisfies `ϑ_φ u = 0` for a smooth weight `φ ∈ C^∞(U, ℝ)` whenever
`q = q' + 1`, and has weak Wirtinger derivatives `wb, w ∈ L²_loc(U)`, then for every real test
function `ξ ∈ C^∞_c(U, ℝ)` and every `K ∈ powersetCard q univ`, `∑_j ∫ u_K · ∂̄_j ∂_j ξ` equals
the explicit forcing plus zero-th and first-order curvature/weight couplings. -/
theorem weak_hodge_laplacian_identity {n q : ℕ} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    {φ : (Fin n → ℂ) → ℝ} (hφ : ContDiffOn ℝ ∞ φ U)
    {u v : Finset (Fin n) → (Fin n → ℂ) → ℂ}
    {wb : Finset (Fin n) → Fin n → (Fin n → ℂ) → ℂ}
    (hv_c1 : ∀ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)), ContDiffOn ℝ 1 (v I) U)
    (hu_weak : HasWeakDelBarFormOn (piMeasure n) U q u v)
    (hu_adj : ∀ q' : ℕ, q = q' + 1 → HasWeakDelBarAdjOn (piMeasure n) U φ q' u 0)
    (hwb_loc : ∀ K ∈ powersetCard q (Finset.univ : Finset (Fin n)), ∀ j : Fin n,
      LocallyIntegrableOn (wb K j) U (piMeasure n))
    (hwb_ibp : ∀ K ∈ powersetCard q (Finset.univ : Finset (Fin n)), ∀ j : Fin n,
      ∀ η : (Fin n → ℂ) → ℂ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ U →
        ∫ z, u K z * dbarC η j z ∂(piMeasure n) = -∫ z, wb K j z * η z ∂(piMeasure n))
    {K : Finset (Fin n)} (hK : K ∈ powersetCard q (Finset.univ : Finset (Fin n)))
    {ξ : (Fin n → ℂ) → ℝ} (hξ : ContDiff ℝ ∞ ξ) (hξc : HasCompactSupport ξ)
    (hξs : tsupport ξ ⊆ U) :
    let μ := piMeasure n
    let ξC : (Fin n → ℂ) → ℂ := fun z ↦ (ξ z : ℂ)
    let φC : (Fin n → ℂ) → ℂ := fun z ↦ (φ z : ℂ)
    ∑ j : Fin n, ∫ z, u K z * dbarC (wderivC ξC j) j z ∂μ =
      ∑ j ∈ Finset.univ \ K, (-1 : ℂ) ^ #{i ∈ K | i < j} *
          ∫ z, wderivC (v (insert j K)) j z * ξC z ∂μ +
        ∑ k ∈ K, (-1 : ℂ) ^ #{i ∈ K | i < k} *
          ∑ m ∈ Finset.univ \ (K.erase k), (-1 : ℂ) ^ #{i ∈ K.erase k | i < m} *
            ∫ z, (dbarC (wderivC φC m) k z * u (insert m (K.erase k)) z +
              wderivC φC m z * wb (insert m (K.erase k)) k z) * ξC z ∂μ := by
  classical
  intro μ ξC φC
  have hξC_sm : ContDiff ℝ ∞ ξC := Complex.ofRealCLM.contDiff.comp hξ
  have hξC_cpt : HasCompactSupport ξC := hξc.comp_left Complex.ofReal_zero
  have hξC_sub : tsupport ξC ⊆ U := (tsupport_comp_subset Complex.ofReal_zero ξ).trans hξs
  have hφC_sm : ContDiffOn ℝ ∞ φC U := Complex.ofRealCLM.contDiff.comp_contDiffOn hφ
  have hsplit :
      ∑ j : Fin n, ∫ z, u K z * dbarC (wderivC ξC j) j z ∂μ =
        ∑ j ∈ Finset.univ \ K, ∫ z, u K z * dbarC (wderivC ξC j) j z ∂μ +
          ∑ k ∈ K, ∫ z, u K z * dbarC (wderivC ξC k) k z ∂μ :=
    (Finset.sum_sdiff (Finset.subset_univ K)).symm
  -- Term A (`j ∈ univ \ K`): extract from `HasWeakDelBarFormOn` at `insert j K`.
  have htermA (j : Fin n) (hj : j ∈ Finset.univ \ K) :
      ∫ z, u K z * dbarC (wderivC ξC j) j z ∂μ =
        (-1 : ℂ) ^ #{i ∈ K | i < j} * ∫ z, wderivC (v (insert j K)) j z * ξC z ∂μ -
          ∑ k ∈ K, (-1 : ℂ) ^ #{i ∈ K | i < j} * (-1 : ℂ) ^ #{i ∈ insert j K | i < k} *
            ∫ z, u (insert j (K.erase k)) z * dbarC (wderivC ξC j) k z ∂μ := by
    have hjK : j ∉ K := (Finset.mem_sdiff.1 hj).2
    have hI : insert j K ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)) :=
      Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by
        rw [Finset.card_insert_of_notMem hjK, (Finset.mem_powersetCard.1 hK).2]⟩
    have hw_sm : ContDiff ℝ ∞ (wderivC ξC j) := contDiff_wderivC_of_contDiff hξC_sm j
    have hw_cpt : HasCompactSupport (wderivC ξC j) := hasCompactSupport_wirtingerDeriv' hξC_cpt _
    have hw_sub : tsupport (wderivC ξC j) ⊆ U :=
      (tsupport_wirtingerDeriv_subset' ξC _).trans hξC_sub
    have hweak := hu_weak.2.2 (wderivC ξC j) hw_sm hw_cpt hw_sub (insert j K) hI
    rw [Finset.sum_insert hjK] at hweak
    have herase_j : (insert j K).erase j = K := Finset.erase_insert hjK
    have hfilt_j : #{i ∈ insert j K | i < j} = #{i ∈ K | i < j} := by
      simp [Finset.filter_insert]
    rw [herase_j, hfilt_j] at hweak
    have hsumK :
        ∑ k ∈ K, (-1 : ℂ) ^ #{i ∈ insert j K | i < k} *
            ∫ z, u ((insert j K).erase k) z *
              conjWirtingerDeriv (wderivC ξC j) z (Pi.single k 1) ∂μ =
          ∑ k ∈ K, (-1 : ℂ) ^ #{i ∈ insert j K | i < k} *
            ∫ z, u (insert j (K.erase k)) z * dbarC (wderivC ξC j) k z ∂μ := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hjk : j ≠ k := fun h ↦ hjK (h ▸ hk)
      simp only [Finset.erase_insert_of_ne hjk, dbarC_def]
    rw [hsumK] at hweak
    have hibp : ∫ z, v (insert j K) z * wderivC ξC j z ∂μ =
        -∫ z, wderivC (v (insert j K)) j z * ξC z ∂μ := by
      rw [integral_wderivC_mul_eq_neg_on hU (hv_c1 _ hI) (hξC_sm.of_le (by simp))
        hξC_cpt hξC_sub j, neg_neg]
    rw [hibp] at hweak
    simp_rw [← dbarC_def] at hweak
    set s := (-1 : ℂ) ^ #{i ∈ K | i < j}
    have hs2 : s * s = 1 := by simp [s, ← pow_add, ← two_mul, pow_mul]
    have hmul : s * (s * ∫ z, u K z * dbarC (wderivC ξC j) j z ∂μ) =
        s * (∫ z, wderivC (v (insert j K)) j z * ξC z ∂μ -
          ∑ k ∈ K, (-1 : ℂ) ^ #{i ∈ insert j K | i < k} *
            ∫ z, u (insert j (K.erase k)) z * dbarC (wderivC ξC j) k z ∂μ) := by
      congr 1; linear_combination hweak
    calc ∫ z, u K z * dbarC (wderivC ξC j) j z ∂μ
        = (s * s) * ∫ z, u K z * dbarC (wderivC ξC j) j z ∂μ := by rw [hs2, one_mul]
      _ = s * (s * ∫ z, u K z * dbarC (wderivC ξC j) j z ∂μ) := by ring
      _ = s * (∫ z, wderivC (v (insert j K)) j z * ξC z ∂μ -
            ∑ k ∈ K, (-1 : ℂ) ^ #{i ∈ insert j K | i < k} *
              ∫ z, u (insert j (K.erase k)) z * dbarC (wderivC ξC j) k z ∂μ) := hmul
      _ = s * ∫ z, wderivC (v (insert j K)) j z * ξC z ∂μ -
            ∑ k ∈ K, s * (-1 : ℂ) ^ #{i ∈ insert j K | i < k} *
              ∫ z, u (insert j (K.erase k)) z * dbarC (wderivC ξC j) k z ∂μ := by
          rw [mul_sub, Finset.mul_sum]; congr 1
          refine Finset.sum_congr rfl fun k _ ↦ by ring
  -- Term B (`k ∈ K`): when `q = 0`, `K = ∅`; when `q = q' + 1`, use `ϑ_φ u = 0` + weight shift.
  cases q with
  | zero =>
    have hK_empty : K = ∅ := Finset.card_eq_zero.1 (Finset.mem_powersetCard.1 hK).2
    rw [hsplit, Finset.sum_congr rfl htermA]
    simp [hK_empty]
  | succ q' =>
    have hadj_φ : HasWeakDelBarAdjOn μ U φ q' u 0 := hu_adj q' rfl
    have hφ2 : ContDiffOn ℝ 2 φ U := hφ.of_le (by simp)
    have hadj_0_raw := hasWeakDelBarAdjOn_add_weight hU hφ.continuousOn hφ2.neg hadj_φ
    have hφ_cancel : (fun z ↦ φ z + -φ z) = 0 := funext fun z ↦ add_neg_cancel (φ z)
    rw [hφ_cancel] at hadj_0_raw
    let θ₀ : Finset (Fin n) → (Fin n → ℂ) → ℂ := fun L z ↦
      ∑ m ∈ Finset.univ \ L, (-1 : ℂ) ^ #{i ∈ L | i < m} *
        wderivC (fun t ↦ ((-φ t : ℝ) : ℂ)) m z * u (insert m L) z
    have htermB (k : Fin n) (hk : k ∈ K) :
        ∫ z, u K z * dbarC (wderivC ξC k) k z ∂μ =
          (-1 : ℂ) ^ #{i ∈ K | i < k} *
            ∑ m ∈ Finset.univ \ (K.erase k), (-1 : ℂ) ^ #{i ∈ K.erase k | i < m} *
              ∫ z, (dbarC (wderivC φC m) k z * u (insert m (K.erase k)) z +
                wderivC φC m z * wb (insert m (K.erase k)) k z) * ξC z ∂μ -
          ∑ j ∈ Finset.univ \ K, (-1 : ℂ) ^ #{i ∈ K | i < k} *
              (-1 : ℂ) ^ #{i ∈ K.erase k | i < j} *
            ∫ z, u (insert j (K.erase k)) z * dbarC (wderivC ξC j) k z ∂μ := by
      have hL : K.erase k ∈ powersetCard q' (Finset.univ : Finset (Fin n)) :=
        Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by
          rw [Finset.card_erase_of_mem hk, (Finset.mem_powersetCard.1 hK).2]; rfl⟩
      have hw_sm : ContDiff ℝ ∞ (wderivC ξC k) := contDiff_wderivC_of_contDiff hξC_sm k
      have hw_cpt : HasCompactSupport (wderivC ξC k) := hasCompactSupport_wirtingerDeriv' hξC_cpt _
      have hw_sub : tsupport (wderivC ξC k) ⊆ U :=
        (tsupport_wirtingerDeriv_subset' ξC _).trans hξC_sub
      have hadj_k := hadj_0_raw.2.2 (K.erase k) hL (wderivC ξC k) (hw_sm.of_le (by simp))
        hw_cpt hw_sub
      simp only [Pi.zero_apply, neg_zero, Real.exp_zero, Complex.ofReal_one, mul_one,
        zero_add] at hadj_k
      have hsdiff_eq : Finset.univ \ (K.erase k) = insert k (Finset.univ \ K) := by
        ext j; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_erase,
          Finset.mem_insert, not_and]
        by_cases hjk : j = k
        · subst hjk; simp [hk]
        · simp [hjk]
      have hk_not_sdiff : k ∉ Finset.univ \ K := by simp [hk]
      have hLHS_rew :
          ∑ j ∈ Finset.univ \ (K.erase k), (-1 : ℂ) ^ #{i ∈ K.erase k | i < j} *
              ∫ z, conj (conjWirtingerDeriv (wderivC ξC k) z (Pi.single j 1)) *
                u (insert j (K.erase k)) z ∂μ =
            (-1 : ℂ) ^ #{i ∈ K | i < k} * ∫ z, u K z * dbarC (wderivC ξC k) k z ∂μ +
              ∑ j ∈ Finset.univ \ K, (-1 : ℂ) ^ #{i ∈ K.erase k | i < j} *
                ∫ z, u (insert j (K.erase k)) z * dbarC (wderivC ξC j) k z ∂μ := by
        have hcongr : ∀ j ∈ Finset.univ \ (K.erase k),
            ∫ z, conj (conjWirtingerDeriv (wderivC ξC k) z (Pi.single j 1)) *
                u (insert j (K.erase k)) z ∂μ =
              ∫ z, u (insert j (K.erase k)) z * dbarC (wderivC ξC j) k z ∂μ := fun j _ ↦ by
          refine integral_congr_ae (.of_forall fun z ↦ ?_)
          dsimp only
          have hcj : conj (conjWirtingerDeriv (wderivC ξC k) z (Pi.single j 1)) =
              dbarC (wderivC ξC j) k z := conj_dbarC_wderivC_ofReal hξ j k z
          rw [hcj, mul_comm]
        rw [Finset.sum_congr rfl fun j hj ↦ by rw [hcongr j hj],
          hsdiff_eq, Finset.sum_insert hk_not_sdiff, Finset.insert_erase hk]
        congr 2
        congr 2; ext i; simp only [Finset.mem_filter, Finset.mem_erase, and_congr_left_iff]
        intro hik; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hik.ne, h⟩⟩
      -- Expand RHS `∫ conj (wderivC ξC k) * θ₀ (K.erase k)` and integrate `∂̄_k` by parts.
      have hneg_w (m : Fin n) : ∀ z ∈ U,
          wderivC (fun t ↦ ((-φ t : ℝ) : ℂ)) m z = -wderivC φC m z := fun z _ ↦ by
        have hfn : (fun t ↦ ((-φ t : ℝ) : ℂ)) = -φC := by ext t; simp [φC]
        rw [hfn, wderivC_def, wirtingerDeriv_apply, fderiv_neg]
        simp only [neg_apply, smul_neg, wderivC_def, wirtingerDeriv_apply]
        ring
      have hRHS_rew :
          ∫ z, conj (wderivC ξC k z) * θ₀ (K.erase k) z ∂μ =
            ∑ m ∈ Finset.univ \ (K.erase k), (-1 : ℂ) ^ #{i ∈ K.erase k | i < m} *
              ∫ z, (dbarC (wderivC φC m) k z * u (insert m (K.erase k)) z +
                wderivC φC m z * wb (insert m (K.erase k)) k z) * ξC z ∂μ := by
        have hpt (z : Fin n → ℂ) :
            conj (wderivC ξC k z) * θ₀ (K.erase k) z =
              ∑ m ∈ Finset.univ \ (K.erase k), (-1 : ℂ) ^ #{i ∈ K.erase k | i < m} *
                (u (insert m (K.erase k)) z *
                  (wderivC (fun t ↦ ((-φ t : ℝ) : ℂ)) m z * dbarC ξC k z)) := by
          simp only [θ₀, Finset.mul_sum]
          have hcj : conj (wderivC ξC k z) = dbarC ξC k z := conj_wderivC_ofReal hξ k z
          rw [hcj]
          refine Finset.sum_congr rfl fun m _ ↦ by ring
        simp_rw [hpt]
        have hint_m (m : Fin n) (hm : m ∈ Finset.univ \ (K.erase k)) :
            Integrable (fun z ↦ (-1 : ℂ) ^ #{i ∈ K.erase k | i < m} *
              (u (insert m (K.erase k)) z *
                (wderivC (fun t ↦ ((-φ t : ℝ) : ℂ)) m z * dbarC ξC k z))) μ := by
          have hI : insert m (K.erase k) ∈ powersetCard (q' + 1) (Finset.univ : Finset (Fin n)) :=
            Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by
              rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.1 hm).2,
                (Finset.mem_powersetCard.1 hL).2]⟩
          have hd_sm : ContDiff ℝ ∞ (dbarC ξC k) := contDiff_dbarC_of_contDiff hξC_sm k
          have hd_cpt : HasCompactSupport (dbarC ξC k) :=
            hasCompactSupport_conjWirtingerDeriv' hξC_cpt _
          have hd_sub : tsupport (dbarC ξC k) ⊆ U :=
            (tsupport_conjWirtingerDeriv_subset' ξC _).trans hξC_sub
          have ha_c : Continuous fun z ↦ wderivC (fun t ↦ ((-φ t : ℝ) : ℂ)) m z * dbarC ξC k z := by
            have ha_on : ContinuousOn (wderivC (fun t ↦ ((-φ t : ℝ) : ℂ)) m) U :=
              (contDiffOn_wderivC_of_contDiffOn hU
                (Complex.ofRealCLM.contDiff.comp_contDiffOn hφ.neg) m).continuousOn
            rw [continuous_iff_continuousAt]
            intro z
            by_cases hz : z ∈ U
            · exact (ha_on.continuousAt (hU.mem_nhds hz)).mul hd_sm.continuous.continuousAt
            · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
              have h0 : dbarC ξC k =ᶠ[𝓝 z] 0 :=
                notMem_tsupport_iff_eventuallyEq.1 fun h' ↦ hz (hd_sub h')
              filter_upwards [h0] with y hy; simp [hy]
          exact (locallyIntegrableOn_integrable_mul_right (hu_weak.1 _ hI) ha_c hd_cpt.mul_left
            (tsupport_mul_subset_right.trans hd_sub)).const_mul _
        rw [integral_finsetSum _ hint_m]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [integral_const_mul]; congr 1
        have hI : insert m (K.erase k) ∈ powersetCard (q' + 1) (Finset.univ : Finset (Fin n)) :=
          Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by
            rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.1 hm).2,
              (Finset.mem_powersetCard.1 hL).2]⟩
        -- Apply weak `∂̄_k` IBP to the smooth test function `η = wderivC φC m * ξC`.
        let a : (Fin n → ℂ) → ℂ := wderivC φC m
        have ha_sm : ContDiffOn ℝ ∞ a U := contDiffOn_wderivC_of_contDiffOn hU hφC_sm m
        let η : (Fin n → ℂ) → ℂ := fun z ↦ a z * ξC z
        have hη_sm : ContDiff ℝ ∞ η := by
          rw [contDiff_iff_contDiffAt]
          intro z
          by_cases hz : z ∈ U
          · exact (ha_sm.contDiffAt (hU.mem_nhds hz)).mul hξC_sm.contDiffAt
          · have h0 : ξC =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.1 fun h' ↦ hz (hξC_sub h')
            exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
              (h0.mono fun y hy ↦ by simp [η, hy])
        have hη_cpt : HasCompactSupport η := hξC_cpt.mul_left
        have hη_sub : tsupport η ⊆ U := tsupport_mul_subset_right.trans hξC_sub
        have hprod (z : Fin n → ℂ) :
            u (insert m (K.erase k)) z * (wderivC (fun t ↦ ((-φ t : ℝ) : ℂ)) m z * dbarC ξC k z) =
              u (insert m (K.erase k)) z * (dbarC a k z * ξC z) -
                u (insert m (K.erase k)) z * dbarC η k z := by
          by_cases hz : z ∈ U
          · have ha_at := (ha_sm.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
            have hξ_at := hξC_sm.differentiable (by simp) z
            have hleib : dbarC η k z = a z * dbarC ξC k z + dbarC a k z * ξC z := by
              simpa only [dbarC_def, smul_eq_mul] using
                TauCeti.conjWirtingerDeriv_smul_apply ha_at hξ_at (Pi.single k 1)
            rw [hneg_w m z hz, hleib]; simp only [a]; ring
          · have h0 : ξC =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.1 fun h' ↦ hz (hξC_sub h')
            have hη0 : η =ᶠ[𝓝 z] 0 := h0.mono fun y hy ↦ by simp [η, hy]
            have hξz : ξC z = 0 := h0.self_of_nhds
            simp [dbarC_def, h0.conjWirtingerDeriv_eq, hη0.conjWirtingerDeriv_eq, hξz]
        have hi_da : Integrable (fun z ↦ u (insert m (K.erase k)) z * (dbarC a k z * ξC z)) μ := by
          have hda_c : Continuous fun z ↦ dbarC a k z * ξC z := by
            have hda_on : ContinuousOn (dbarC a k) U :=
              (contDiffOn_dbarC_of_contDiffOn hU ha_sm k).continuousOn
            rw [continuous_iff_continuousAt]
            intro z
            by_cases hz : z ∈ U
            · exact (hda_on.continuousAt (hU.mem_nhds hz)).mul hξC_sm.continuous.continuousAt
            · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
              have h0 : ξC =ᶠ[𝓝 z] 0 :=
                notMem_tsupport_iff_eventuallyEq.1 fun h' ↦ hz (hξC_sub h')
              filter_upwards [h0] with y hy; simp [hy]
          exact locallyIntegrableOn_integrable_mul_right (hu_weak.1 _ hI) hda_c hξC_cpt.mul_left
            (tsupport_mul_subset_right.trans hξC_sub)
        have hi_dη : Integrable (fun z ↦ u (insert m (K.erase k)) z * dbarC η k z) μ :=
          locallyIntegrableOn_integrable_mul_right (hu_weak.1 _ hI)
            (continuous_conjWirtingerDeriv_c1 (hη_sm.of_le (by simp)) (Pi.single k 1))
            (hasCompactSupport_conjWirtingerDeriv' hη_cpt (Pi.single k 1))
            ((tsupport_conjWirtingerDeriv_subset' η (Pi.single k 1)).trans hη_sub)
        have hi_wb : Integrable (fun z ↦ wb (insert m (K.erase k)) k z * η z) μ :=
          locallyIntegrableOn_integrable_mul_right (hwb_loc _ hI k) hη_sm.continuous hη_cpt hη_sub
        simp_rw [hprod]
        rw [integral_sub hi_da hi_dη, hwb_ibp _ hI k η hη_sm hη_cpt hη_sub, sub_neg_eq_add,
          ← integral_add hi_da hi_wb]
        refine integral_congr_ae (.of_forall fun z ↦ ?_)
        simp only [η, a]; ring
      change _ = ∫ z, conj (wderivC ξC k z) * θ₀ (K.erase k) z ∂μ at hadj_k
      rw [hLHS_rew, hRHS_rew] at hadj_k
      set s := (-1 : ℂ) ^ #{i ∈ K | i < k}
      have hs2 : s * s = 1 := by simp [s, ← pow_add, ← two_mul, pow_mul]
      have hmul : s * (s * ∫ z, u K z * dbarC (wderivC ξC k) k z ∂μ) =
          s * (∑ m ∈ Finset.univ \ (K.erase k), (-1 : ℂ) ^ #{i ∈ K.erase k | i < m} *
                ∫ z, (dbarC (wderivC φC m) k z * u (insert m (K.erase k)) z +
                  wderivC φC m z * wb (insert m (K.erase k)) k z) * ξC z ∂μ -
            ∑ j ∈ Finset.univ \ K, (-1 : ℂ) ^ #{i ∈ K.erase k | i < j} *
              ∫ z, u (insert j (K.erase k)) z * dbarC (wderivC ξC j) k z ∂μ) := by
        congr 1; linear_combination hadj_k
      calc ∫ z, u K z * dbarC (wderivC ξC k) k z ∂μ
          = (s * s) * ∫ z, u K z * dbarC (wderivC ξC k) k z ∂μ := by rw [hs2, one_mul]
        _ = s * (s * ∫ z, u K z * dbarC (wderivC ξC k) k z ∂μ) := by ring
        _ = s * _ := hmul
        _ = s * ∑ m ∈ Finset.univ \ (K.erase k), (-1 : ℂ) ^ #{i ∈ K.erase k | i < m} *
              ∫ z, (dbarC (wderivC φC m) k z * u (insert m (K.erase k)) z +
                wderivC φC m z * wb (insert m (K.erase k)) k z) * ξC z ∂μ -
            ∑ j ∈ Finset.univ \ K, s * (-1 : ℂ) ^ #{i ∈ K.erase k | i < j} *
              ∫ z, u (insert j (K.erase k)) z * dbarC (wderivC ξC j) k z ∂μ := by
            rw [mul_sub]; congr 1
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
    -- Sum Term A over `j ∉ K` and Term B over `k ∈ K`; all cross terms cancel identically!
    rw [hsplit, Finset.sum_congr rfl htermA, Finset.sum_congr rfl htermB,
      Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    have hcross :
        (∑ j ∈ Finset.univ \ K, ∑ k ∈ K,
          (-1 : ℂ) ^ #{i ∈ K | i < j} * (-1 : ℂ) ^ #{i ∈ insert j K | i < k} *
            ∫ z, u (insert j (K.erase k)) z * dbarC (wderivC ξC j) k z ∂μ) +
        (∑ k ∈ K, ∑ j ∈ Finset.univ \ K,
          (-1 : ℂ) ^ #{i ∈ K | i < k} * (-1 : ℂ) ^ #{i ∈ K.erase k | i < j} *
            ∫ z, u (insert j (K.erase k)) z * dbarC (wderivC ξC j) k z ∂μ) = 0 := by
      rw [Finset.sum_comm (s := K) (t := Finset.univ \ K), ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [← add_mul, neg_one_pow_cross_sign_add_eq_zero hk (Finset.mem_sdiff.1 hj).2, zero_mul]
    linear_combination -hcross

end WeakHodgeLaplacian

end Complex
