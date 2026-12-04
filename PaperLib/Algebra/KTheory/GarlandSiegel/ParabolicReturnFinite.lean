/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.Algebra.KTheory.GarlandSiegel.SiegelRatioEnvelope

/-!
# Parabolic Return Finiteness and Linear Unipotent Envelope Bounds

Develops under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), building on
`SiegelRatioEnvelope`, the parabolic return structure on cross-place balanced Siegel domains over an
arbitrary number field `F₀`:

1. **Bounded-Denominator Product-Formula Vanishing and Profile Step Bounds**:
   proves `zero_of_denom_small` and `profile_step_bounds` controlling consecutive ratios across and
   within `gapBlocks t R` classes.
2. **Parabolic Return Finiteness and Linear Unipotent Bounds (`exists_parabolic_return`)**:
   shows that compact perturbations between balanced Siegel translates preserve global profiles up
   to a uniform factor `Λ ≥ 1` and factor every return matrix `δ_b γ δ_a⁻¹ = m * u` with `m` in a
   finite Levi set and `u` bounded linearly in `1 + archEnv s`.
-/

public noncomputable section

open Filter Function IsDedekindDomain MeasureTheory NumberField Set Topology
open PaperLib.Algebra.KTheory.GarlandSiegel.SteinbergBarComplex
open PaperLib.Algebra.KTheory.GarlandSiegel.UnipotentCocycleGrowth
open PaperLib.Algebra.KTheory.GarlandSiegel.ProjectiveHaarBox
open PaperLib.Algebra.KTheory.GarlandSiegel.SiegelShellMoment
open PaperLib.Algebra.KTheory.GarlandSiegel.ArchimedeanProductSiegel
open PaperLib.Algebra.KTheory.GarlandSiegel.RationalCuspLift
open PaperLib.Algebra.KTheory.GarlandSiegel.BalancedSiegelCover
open PaperLib.Algebra.KTheory.GarlandSiegel.SiegelRatioEnvelope
open scoped BigOperators ENNReal Matrix MatrixGroups NNReal Pointwise

namespace PaperLib.Algebra.KTheory.GarlandSiegel.ParabolicReturnFinite

/-! ### 1. Product-Formula Vanishing and Profile Gap Step Bounds -/

/-- Bounded-denominator elements of `F₀` with uniformly small archimedean valuations vanish by the
product formula (`\label{lem:gs-prf-step}`). -/
theorem zero_of_denom_small {F₀ : Type*} [Field F₀] [NumberField F₀]
    {D : 𝓞 F₀} (hD : D ≠ 0) {x : F₀}
    (hx_int : ∃ y : 𝓞 F₀, algebraMap (𝓞 F₀) F₀ D * x = algebraMap (𝓞 F₀) F₀ y)
    (hsmall : ∀ w : InfinitePlace F₀,
      w x < (1 + ∑ v : InfinitePlace F₀, v (algebraMap (𝓞 F₀) F₀ D))⁻¹) :
    x = 0 := by
  classical
  by_contra hx0
  rcases hx_int with ⟨y, hy⟩
  have hD_ne : algebraMap (𝓞 F₀) F₀ D ≠ 0 :=
    fun h0 ↦ hD ((IsFractionRing.injective (𝓞 F₀) F₀) (h0.trans (map_zero _).symm))
  have hy_ne : algebraMap (𝓞 F₀) F₀ y ≠ 0 := by
    rw [← hy]
    exact mul_ne_zero hD_ne hx0
  let inlPlace : InfinitePlace F₀ → Dynamics.NumberFieldPlace F₀ := Sum.inl
  let S_inf : Finset (Dynamics.NumberFieldPlace F₀) := Finset.univ.image inlPlace
  have hS_inf : ∀ w : InfinitePlace F₀, (Sum.inl w : Dynamics.NumberFieldPlace F₀) ∈ S_inf :=
    fun w ↦ Finset.mem_image_of_mem inlPlace (Finset.mem_univ w)
  have hy_mem : algebraMap (𝓞 F₀) F₀ y ∈ (Dynamics.finitePlacesOf (S_inf : Set _)).integer F₀ :=
    fun p _ ↦ p.valuation_le_one y
  have hge1 := Dynamics.one_le_prod_localScalarNorm_of_mem_sInteger hS_inf hy_mem hy_ne
  let MD : ℝ := 1 + ∑ v : InfinitePlace F₀, v (algebraMap (𝓞 F₀) F₀ D)
  have hMD_pos : 0 < MD :=
    lt_of_lt_of_le one_pos
      (le_add_of_nonneg_right (Finset.sum_nonneg fun v _ ↦ apply_nonneg v _))
  have hw_lt : ∀ w : InfinitePlace F₀, w (algebraMap (𝓞 F₀) F₀ y) < 1 := fun w ↦ by
    have hwD : w (algebraMap (𝓞 F₀) F₀ D) ≤ MD := by
      have h1 : w (algebraMap (𝓞 F₀) F₀ D) ≤
          ∑ v : InfinitePlace F₀, v (algebraMap (𝓞 F₀) F₀ D) :=
        Finset.single_le_sum (f := fun v : InfinitePlace F₀ ↦ v (algebraMap (𝓞 F₀) F₀ D))
          (fun v _ ↦ apply_nonneg v _) (Finset.mem_univ w)
      dsimp [MD]
      linarith
    rw [← hy, map_mul]
    calc w (algebraMap (𝓞 F₀) F₀ D) * w x
        ≤ MD * w x := mul_le_mul_of_nonneg_right hwD (apply_nonneg w x)
      _ < MD * MD⁻¹ := mul_lt_mul_of_pos_left (hsmall w) hMD_pos
      _ = 1 := mul_inv_cancel₀ hMD_pos.ne'
  let yF : F₀ := algebraMap (𝓞 F₀) F₀ y
  obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace F₀))
  let v₀ : S_inf := ⟨Sum.inl w₀, hS_inf w₀⟩
  have hv_lt : ∀ v : S_inf,
      Dynamics.localScalarNorm v.1 (Dynamics.toNumberFieldCompletion F₀ v.1 yF) < 1 := by
    rintro ⟨v, hv⟩
    rcases Finset.mem_image.mp hv with ⟨w, _, rfl⟩
    change ‖algebraMap F₀ w.Completion yF‖ ^ w.mult < 1
    rw [AbsoluteValue.Completion.algebraMap_def, AbsoluteValue.Completion.norm_coe]
    exact pow_lt_one₀ (apply_nonneg w yF) (hw_lt w) InfinitePlace.mult_ne_zero
  have hprod_lt : (∏ v : S_inf,
      Dynamics.localScalarNorm v.1 (Dynamics.toNumberFieldCompletion F₀ v.1 yF)) < 1 := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v₀)]
    have hrest : (∏ v ∈ Finset.univ.erase v₀,
        Dynamics.localScalarNorm v.1 (Dynamics.toNumberFieldCompletion F₀ v.1 yF)) ≤ 1 :=
      (Finset.prod_le_prod₀ (fun v _ ↦ Dynamics.localScalarNorm_nonneg v.1 _)
        fun v _ ↦ (hv_lt v).le).trans_eq Finset.prod_const_one
    have hv₀_pos : 0 <
        Dynamics.localScalarNorm v₀.1 (Dynamics.toNumberFieldCompletion F₀ v₀.1 yF) :=
      Dynamics.localScalarNorm_pos fun h0 ↦
        hy_ne ((Dynamics.toNumberFieldCompletion F₀ v₀.1).injective
          (h0.trans (map_zero _).symm))
    calc Dynamics.localScalarNorm v₀.1 (Dynamics.toNumberFieldCompletion F₀ v₀.1 yF) *
          ∏ v ∈ Finset.univ.erase v₀,
            Dynamics.localScalarNorm v.1 (Dynamics.toNumberFieldCompletion F₀ v.1 yF)
        ≤ Dynamics.localScalarNorm v₀.1 (Dynamics.toNumberFieldCompletion F₀ v₀.1 yF) * 1 :=
          mul_le_mul_of_nonneg_left hrest hv₀_pos.le
      _ < 1 := by linarith [hv_lt v₀]
  linarith

/-- Consecutive lower bounds and gap-block ratio estimates for a `c₀`-reduced profile `t`
(`\label{lem:gs-prf-step}`). -/
theorem profile_step_bounds {N : ℕ} {c₀ R : ℝ} (hc₀ : 0 < c₀) (hR : 1 ≤ R)
    {t : Fin N → ℝ} (ht_pos : ∀ i, 0 < t i)
    (ht_rat : ∀ (i : ℕ) (hi : i + 1 < N), c₀ * t ⟨i + 1, hi⟩ ≤ t ⟨i, Nat.lt_of_succ_lt hi⟩) :
    let cMin : ℝ := min c₀ 1
    (∀ {i j : Fin N}, i ≤ j → (cMin ^ N) * t j ≤ t i) ∧
    (∀ {i j : Fin N}, gapBlocks t R j < gapBlocks t R i →
      t i / t j < R⁻¹ * (cMin ^ N)⁻¹) ∧
    (∀ {i j : Fin N}, gapBlocks t R i = gapBlocks t R j →
      t i / t j ≤ max (R ^ N) ((cMin ^ N)⁻¹)) := by
  intro cMin
  have hcMin_pos : 0 < cMin := lt_min hc₀ one_pos
  have hcMin_le1 : cMin ≤ 1 := min_le_right c₀ 1
  have hcMin_le_c : cMin ≤ c₀ := min_le_left c₀ 1
  have hstep_c : ∀ d : ℕ, ∀ i j : Fin N, j.1 = i.1 + d → (cMin ^ d) * t j ≤ t i := by
    intro d
    induction d with
    | zero =>
      intro i j hji
      have hij_eq : i = j := Fin.ext (by omega)
      subst hij_eq
      simp
    | succ d ih =>
      intro i j hji
      let p : Fin N := ⟨i.1 + d, by omega⟩
      have hpj : cMin * t j ≤ t p := by
        have hmN : (i.1 + d) + 1 < N := by omega
        have hj_eq : j = ⟨(i.1 + d) + 1, hmN⟩ := Fin.ext (by omega)
        rw [hj_eq]
        exact (mul_le_mul_of_nonneg_right hcMin_le_c (ht_pos _).le).trans
          (ht_rat (i.1 + d) hmN)
      calc (cMin ^ (d + 1)) * t j
          = (cMin ^ d) * (cMin * t j) := by
            rw [pow_succ]
            ring
        _ ≤ (cMin ^ d) * t p := mul_le_mul_of_nonneg_left hpj (pow_pos hcMin_pos d).le
        _ ≤ t i := ih i p rfl
  have hle_ij : ∀ {i j : Fin N}, i ≤ j → (cMin ^ N) * t j ≤ t i := fun {i j} hij ↦ by
    have hd_le : j.1 - i.1 ≤ N := by omega
    have hpow_le : cMin ^ N ≤ cMin ^ (j.1 - i.1) :=
      pow_le_pow_of_le_one hcMin_pos.le hcMin_le1 hd_le
    exact (mul_le_mul_of_nonneg_right hpow_le (ht_pos j).le).trans
      (hstep_c (j.1 - i.1) i j (by omega))
  refine ⟨hle_ij, fun {i j} hlt_gb ↦ ?_, fun {i j} heq_gb ↦ ?_⟩
  · have hsub_not : ¬ (((Finset.univ : Finset (Fin N)).filter fun m : Fin N ↦
        ∃ hm : m.1 + 1 < N, R < t m / t ⟨m.1 + 1, hm⟩ ∧ m.1 < i.1) ⊆
      ((Finset.univ : Finset (Fin N)).filter fun m : Fin N ↦
        ∃ hm : m.1 + 1 < N, R < t m / t ⟨m.1 + 1, hm⟩ ∧ m.1 < j.1)) := by
      intro hsub
      exact not_le_of_gt hlt_gb (Finset.card_le_card hsub)
    obtain ⟨m, hm_i, hm_not_j⟩ := Finset.not_subset.mp hsub_not
    rw [Finset.mem_filter] at hm_i hm_not_j
    rcases hm_i with ⟨_, hmN, hR_m, hmi⟩
    have hjm : j.1 ≤ m.1 := by
      by_contra hlt_mj
      exact hm_not_j ⟨Finset.mem_univ m, hmN, hR_m, not_le.mp hlt_mj⟩
    let mNext : Fin N := ⟨m.1 + 1, hmN⟩
    have h1 := hstep_c (m.1 - j.1) j m (by omega)
    have h2 := hstep_c (i.1 - mNext.1) mNext i (by
      dsimp [mNext]
      omega)
    have hpow_prod : cMin ^ N ≤ cMin ^ (m.1 - j.1) * cMin ^ (i.1 - mNext.1) := by
      rw [← pow_add]
      exact pow_le_pow_of_le_one hcMin_pos.le hcMin_le1 (by
        dsimp [mNext]
        omega)
    have htm_gt : R * t mNext < t m := (lt_div_iff₀ (ht_pos mNext)).mp hR_m
    have htj_gt : (cMin ^ N) * R * t i < t j := by
      calc (cMin ^ N) * R * t i
          ≤ (cMin ^ (m.1 - j.1) * cMin ^ (i.1 - mNext.1)) * R * t i :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hpow_prod (by positivity)) (ht_pos i).le
        _ = (cMin ^ (m.1 - j.1)) * R * ((cMin ^ (i.1 - mNext.1)) * t i) := by ring
        _ ≤ (cMin ^ (m.1 - j.1)) * R * t mNext :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (cMin ^ (m.1 - j.1)) * (R * t mNext) := by ring
        _ < (cMin ^ (m.1 - j.1)) * t m :=
            mul_lt_mul_of_pos_left htm_gt (pow_pos hcMin_pos _)
        _ ≤ t j := h1
    rw [div_lt_iff₀ (ht_pos j)]
    have hpos_r : 0 < R := lt_of_lt_of_le one_pos hR
    have hpos_cn : 0 < cMin ^ N := pow_pos hcMin_pos N
    have hmul := mul_lt_mul_of_pos_left htj_gt (inv_pos.mpr (mul_pos hpos_cn hpos_r))
    have hlhs : ((cMin ^ N) * R)⁻¹ * ((cMin ^ N) * R * t i) = t i :=
      inv_mul_cancel_left₀ (mul_ne_zero hpos_cn.ne' hpos_r.ne') (t i)
    rw [hlhs, mul_inv, mul_comm (cMin ^ N)⁻¹ R⁻¹] at hmul
    exact hmul
  · rcases le_or_gt i j with hij | hji
    · have hno_m : ∀ (m : Fin N) (hmN : m.1 + 1 < N), i.1 ≤ m.1 → m.1 < j.1 →
          t m ≤ R * t ⟨m.1 + 1, hmN⟩ := by
        intro m hmN him hmj
        by_contra hnot
        have hR_lt : R < t m / t ⟨m.1 + 1, hmN⟩ :=
          (lt_div_iff₀ (ht_pos ⟨m.1 + 1, hmN⟩)).mpr (not_le.mp hnot)
        have hsub : ((Finset.univ : Finset (Fin N)).filter fun l : Fin N ↦
            ∃ hl : l.1 + 1 < N, R < t l / t ⟨l.1 + 1, hl⟩ ∧ l.1 < i.1) ⊆
          ((Finset.univ : Finset (Fin N)).filter fun l : Fin N ↦
            ∃ hl : l.1 + 1 < N, R < t l / t ⟨l.1 + 1, hl⟩ ∧ l.1 < j.1) := fun l hl ↦ by
          rw [Finset.mem_filter] at hl ⊢
          rcases hl with ⟨hu, hlN, hRl, hli⟩
          exact ⟨hu, hlN, hRl, lt_of_lt_of_le hli hij⟩
        have heq_s := Finset.eq_of_subset_of_card_le hsub (le_of_eq heq_gb.symm)
        have hm_in : m ∈ ((Finset.univ : Finset (Fin N)).filter fun l : Fin N ↦
            ∃ hl : l.1 + 1 < N, R < t l / t ⟨l.1 + 1, hl⟩ ∧ l.1 < j.1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ m, hmN, hR_lt, hmj⟩
        rw [← heq_s, Finset.mem_filter] at hm_in
        rcases hm_in with ⟨_, _, _, hmi⟩
        omega
      have hstep_R : ∀ d : ℕ, ∀ q : Fin N, q.1 = i.1 + d →
          (∀ (m : Fin N) (hmN : m.1 + 1 < N), i.1 ≤ m.1 → m.1 < q.1 →
            t m ≤ R * t ⟨m.1 + 1, hmN⟩) →
          t i ≤ (R ^ d) * t q := by
        intro d
        induction d with
        | zero =>
          intro q hqi _
          have hiq : i = q := Fin.ext (by omega)
          subst hiq
          simp
        | succ d ih =>
          intro q hqi hm_all
          let p : Fin N := ⟨i.1 + d, by omega⟩
          have hp_le := ih p rfl (fun m hmN him hmp ↦ hm_all m hmN him (by
            dsimp [p] at hmp
            omega))
          have hpq : t p ≤ R * t q := by
            have hmN : p.1 + 1 < N := by
              dsimp [p]
              omega
            have hq_eq : q = ⟨p.1 + 1, hmN⟩ := Fin.ext (by
              dsimp [p]
              omega)
            rw [hq_eq]
            exact hm_all p hmN (by
              dsimp [p]
              omega) (by
              dsimp [p]
              omega)
          calc t i ≤ (R ^ d) * t p := hp_le
            _ ≤ (R ^ d) * (R * t q) := mul_le_mul_of_nonneg_left hpq (pow_nonneg (by linarith) d)
            _ = (R ^ (d + 1)) * t q := by
                rw [pow_succ]
                ring
      have hti_le := hstep_R (j.1 - i.1) j (by omega) hno_m
      have hd_le : R ^ (j.1 - i.1) ≤ R ^ N := pow_le_pow_right₀ hR (by omega)
      have hdiv_le : t i / t j ≤ R ^ N :=
        (div_le_iff₀ (ht_pos j)).mpr (hti_le.trans (mul_le_mul_of_nonneg_right hd_le (ht_pos j).le))
      exact hdiv_le.trans (le_max_left _ _)
    · have hji_le := hle_ij hji.le
      have hdiv_le : t i / t j ≤ (cMin ^ N)⁻¹ := by
        rw [div_le_iff₀ (ht_pos j)]
        have hm := mul_le_mul_of_nonneg_left hji_le (inv_pos.mpr (pow_pos hcMin_pos N)).le
        rwa [inv_mul_cancel_left₀ (pow_pos hcMin_pos N).ne'] at hm
      exact hdiv_le.trans (le_max_right _ _)

/-! ### 2. Parabolic Return Finiteness and Linear Unipotent Envelope Bounds -/

/-- **Parabolic Return Finiteness and Linear Unipotent Bounds (`1 ≤ N`)**: compact perturbations
between balanced Siegel cusp translates preserve global profiles within `Λ ≥ 1`, bound `1 + archEnv
s'` linearly by `1 + archEnv s`, and for every threshold `R ≥ R₀` factor `δ_b γ δ_a⁻¹ = m * u` with
`m` in a finite Levi set `F_R` and `u` strictly block-upper-unitriangular with archimedean
valuations bounded by `C_lin * R ^ N * (1 + archEnv s)` (`\label{thm:gs-prf-return}`). -/
theorem exists_parabolic_return {F₀ : Type*} [Field F₀] [NumberField F₀] {N : ℕ} (hN : 1 ≤ N)
    (C : CuspCover F₀ N) {Ω : Set (ArchProd F₀ N)} (hΩ : IsCompact Ω) :
    ∃ (Λ R₀ C_lin : ℝ), 1 ≤ Λ ∧ 1 ≤ R₀ ∧ 0 ≤ C_lin ∧
      (∀ (a b : Fin C.numCusps) (γ : Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀))
        {s s' h : ArchProd F₀ N} {t t' : Fin N → ℝ},
        h ∈ Ω →
        s' = C.archMat b * archEmbed F₀ N γ * (C.archMat a)⁻¹ * s * h →
        HasBalProfile F₀ N C.ratioParam C.unipParam C.balParam s t →
        HasBalProfile F₀ N C.ratioParam C.unipParam C.balParam s' t' →
        (∀ k : Fin N, Λ⁻¹ * t k ≤ t' k ∧ t' k ≤ Λ * t k) ∧
          1 + archEnv s' ≤ C_lin * (1 + archEnv s)) ∧
      (∀ {R : ℝ}, R₀ ≤ R →
        ∃ F_levi : Set (GL (Fin N) F₀), F_levi.Finite ∧
          ∀ (a b : Fin C.numCusps) (γ : Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀))
            {s s' h : ArchProd F₀ N} {t t' : Fin N → ℝ},
            h ∈ Ω →
            s' = C.archMat b * archEmbed F₀ N γ * (C.archMat a)⁻¹ * s * h →
            HasBalProfile F₀ N C.ratioParam C.unipParam C.balParam s t →
            HasBalProfile F₀ N C.ratioParam C.unipParam C.balParam s' t' →
            ∃ (mLevi uRad : GL (Fin N) F₀),
              mLevi ∈ F_levi ∧
              C.ratMat b * Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) γ.toGL *
                  (C.ratMat a)⁻¹ = mLevi * uRad ∧
              IsLeviBlock (gapBlocks t R) (mLevi : Matrix (Fin N) (Fin N) F₀) ∧
              IsLeviBlock (gapBlocks t R)
                (((mLevi⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀)) ∧
              IsUnipRad (gapBlocks t R) (uRad : Matrix (Fin N) (Fin N) F₀) ∧
              ∀ (w : InfinitePlace F₀) (i j : Fin N),
                w ((uRad : Matrix (Fin N) (Fin N) F₀) i j) ≤
                  C_lin * (R ^ N) * (1 + archEnv s)) := by
  classical
  let entrySum (x : ArchProd F₀ N) : ℝ :=
    (∑ w : RealPlace F₀, ∑ i : Fin N, ∑ j : Fin N,
      (‖(x.1 w).1 i j‖ + ‖((x⁻¹).1 w).1 i j‖)) +
    (∑ w : ComplexPlace F₀, ∑ i : Fin N, ∑ j : Fin N,
      (‖(x.2 w).1 i j‖ + ‖((x⁻¹).2 w).1 i j‖)) + 1
  have hc_cont : Continuous entrySum := by
    dsimp [entrySum]
    fun_prop
  obtain ⟨Ch₀, hCh₀⟩ := hΩ.exists_bound_of_continuousOn hc_cont.continuousOn
  let Ch : ℝ := max Ch₀ 1
  have hCh_pos : 0 < Ch := lt_of_lt_of_le one_pos (le_max_right Ch₀ 1)
  have hh_entry : ∀ h ∈ Ω,
      (∀ (w : RealPlace F₀) (i j : Fin N),
        ‖(h.1 w).1 i j‖ ≤ Ch ∧ ‖((h⁻¹).1 w).1 i j‖ ≤ Ch) ∧
      (∀ (w : ComplexPlace F₀) (i j : Fin N),
        ‖(h.2 w).1 i j‖ ≤ Ch ∧ ‖((h⁻¹).2 w).1 i j‖ ≤ Ch) := by
    intro h hh
    have hnn_R : ∀ w : RealPlace F₀,
        0 ≤ ∑ i : Fin N, ∑ j : Fin N, (‖(h.1 w).1 i j‖ + ‖((h⁻¹).1 w).1 i j‖) :=
      fun _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        add_nonneg (norm_nonneg _) (norm_nonneg _)
    have hnn_C : ∀ w : ComplexPlace F₀,
        0 ≤ ∑ i : Fin N, ∑ j : Fin N, (‖(h.2 w).1 i j‖ + ‖((h⁻¹).2 w).1 i j‖) :=
      fun _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        add_nonneg (norm_nonneg _) (norm_nonneg _)
    have hpos_sum : 0 < entrySum h := by
      dsimp only [entrySum]
      linarith [Finset.sum_nonneg fun w (_ : w ∈ Finset.univ) ↦ hnn_R w,
        Finset.sum_nonneg fun w (_ : w ∈ Finset.univ) ↦ hnn_C w]
    have hle : entrySum h ≤ Ch := by
      have hn := hCh₀ h hh
      rw [Real.norm_eq_abs, abs_of_pos hpos_sum] at hn
      exact hn.trans (le_max_left Ch₀ 1)
    refine ⟨fun w i j ↦ ?_, fun w i j ↦ ?_⟩
    · have hj_le := Finset.single_le_sum
        (f := fun q : Fin N ↦ ‖(h.1 w).1 i q‖ + ‖((h⁻¹).1 w).1 i q‖)
        (fun _ _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)) (Finset.mem_univ j)
      have hi_le := hj_le.trans (Finset.single_le_sum
        (f := fun p : Fin N ↦ ∑ q : Fin N, (‖(h.1 w).1 p q‖ + ‖((h⁻¹).1 w).1 p q‖))
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _))
        (Finset.mem_univ i))
      have hw_le := hi_le.trans (Finset.single_le_sum
        (f := fun v : RealPlace F₀ ↦ ∑ p : Fin N, ∑ q : Fin N,
          (‖(h.1 v).1 p q‖ + ‖((h⁻¹).1 v).1 p q‖))
        (fun v _ ↦ hnn_R v) (Finset.mem_univ w))
      have htot : ‖(h.1 w).1 i j‖ + ‖((h⁻¹).1 w).1 i j‖ ≤ Ch := by
        dsimp only [entrySum] at hle
        linarith [Finset.sum_nonneg fun v (_ : v ∈ Finset.univ) ↦ hnn_C v]
      exact ⟨by linarith [norm_nonneg (((h⁻¹).1 w).1 i j)],
        by linarith [norm_nonneg ((h.1 w).1 i j)]⟩
    · have hj_le := Finset.single_le_sum
        (f := fun q : Fin N ↦ ‖(h.2 w).1 i q‖ + ‖((h⁻¹).2 w).1 i q‖)
        (fun _ _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)) (Finset.mem_univ j)
      have hi_le := hj_le.trans (Finset.single_le_sum
        (f := fun p : Fin N ↦ ∑ q : Fin N, (‖(h.2 w).1 p q‖ + ‖((h⁻¹).2 w).1 p q‖))
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _))
        (Finset.mem_univ i))
      have hw_le := hi_le.trans (Finset.single_le_sum
        (f := fun v : ComplexPlace F₀ ↦ ∑ p : Fin N, ∑ q : Fin N,
          (‖(h.2 v).1 p q‖ + ‖((h⁻¹).2 v).1 p q‖))
        (fun v _ ↦ hnn_C v) (Finset.mem_univ w))
      have htot : ‖(h.2 w).1 i j‖ + ‖((h⁻¹).2 w).1 i j‖ ≤ Ch := by
        dsimp only [entrySum] at hle
        linarith [Finset.sum_nonneg fun v (_ : v ∈ Finset.univ) ↦ hnn_R v]
      exact ⟨by linarith [norm_nonneg (((h⁻¹).2 w).1 i j)],
        by linarith [norm_nonneg ((h.2 w).1 i j)]⟩
  let S_scale : ℝ := 1 +
    ∑ a : Fin C.numCusps, ∑ b : Fin C.numCusps, ∑ i : Fin N, ∑ j : Fin N,
      ((∑ w : RealPlace F₀, ‖((C.realScale b w i)⁻¹ : ℝ) * (C.realScale a w j : ℝ)‖) +
       (∑ w : ComplexPlace F₀, ‖((C.cpxScale b w i)⁻¹ : ℂ) * (C.cpxScale a w j : ℂ)‖))
  have hS_pos : 1 ≤ S_scale :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ add_nonneg
        (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
  have hscale_bound : ∀ (a b : Fin C.numCusps) (γ : Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀))
      (w : InfinitePlace F₀) (i j : Fin N),
      w (((C.ratMat b * Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) γ.toGL *
        (C.ratMat a)⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀) i j) ≤
        S_scale *
          (if hw : w.IsReal then
            ‖((C.archMat b * archEmbed F₀ N γ * (C.archMat a)⁻¹).1 ⟨w, hw⟩).1 i j‖
          else
            ‖((C.archMat b * archEmbed F₀ N γ * (C.archMat a)⁻¹).2
              ⟨w, InfinitePlace.not_isReal_iff_isComplex.mp hw⟩).1 i j‖) := by
    intro a b γ w i j
    set x := ((C.ratMat b * Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) γ.toGL *
      (C.ratMat a)⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀) i j
    let cellVal (a' b' : Fin C.numCusps) (i' j' : Fin N) : ℝ :=
      (∑ wR : RealPlace F₀, ‖((C.realScale b' wR i')⁻¹ : ℝ) * (C.realScale a' wR j' : ℝ)‖) +
      (∑ wC : ComplexPlace F₀, ‖((C.cpxScale b' wC i')⁻¹ : ℂ) * (C.cpxScale a' wC j' : ℂ)‖)
    have hcell_nn : ∀ a' b' i' j', 0 ≤ cellVal a' b' i' j' := fun _ _ _ _ ↦
      add_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    have hterm_le : ((∑ wR : RealPlace F₀,
          ‖((C.realScale b wR i)⁻¹ : ℝ) * (C.realScale a wR j : ℝ)‖) +
        (∑ wC : ComplexPlace F₀,
          ‖((C.cpxScale b wC i)⁻¹ : ℂ) * (C.cpxScale a wC j : ℂ)‖)) ≤ S_scale := by
      have h4 := Finset.single_le_sum (f := fun j' : Fin N ↦ cellVal a b i j')
        (fun j' _ ↦ hcell_nn a b i j') (Finset.mem_univ j)
      have h3 := h4.trans (Finset.single_le_sum
        (f := fun i' : Fin N ↦ ∑ j' : Fin N, cellVal a b i' j')
        (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ hcell_nn a b i' j') (Finset.mem_univ i))
      have h2 := h3.trans (Finset.single_le_sum
        (f := fun b' : Fin C.numCusps ↦ ∑ i' : Fin N, ∑ j' : Fin N, cellVal a b' i' j')
        (fun b' _ ↦ Finset.sum_nonneg fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦
          hcell_nn a b' i' j') (Finset.mem_univ b))
      have h1 := h2.trans (Finset.single_le_sum
        (f := fun a' : Fin C.numCusps ↦ ∑ b' : Fin C.numCusps, ∑ i' : Fin N, ∑ j' : Fin N,
          cellVal a' b' i' j')
        (fun a' _ ↦ Finset.sum_nonneg fun b' _ ↦ Finset.sum_nonneg fun i' _ ↦
          Finset.sum_nonneg fun j' _ ↦ hcell_nn a' b' i' j') (Finset.mem_univ a))
      change cellVal a b i j ≤ 1 + ∑ a' : Fin C.numCusps, ∑ b' : Fin C.numCusps,
        ∑ i' : Fin N, ∑ j' : Fin N, cellVal a' b' i' j'
      linarith
    by_cases hw : w.IsReal
    · simp only [hw, ↓reduceDIte]
      let wR : RealPlace F₀ := ⟨w, hw⟩
      have hent := C.realEntry a b γ wR i j
      have hsol : realFieldHom wR x = ((C.realScale b wR i)⁻¹ : ℝ) *
          (C.realScale a wR j : ℝ) *
          ((C.archMat b * archEmbed F₀ N γ * (C.archMat a)⁻¹).1 wR).1 i j := by
        rw [hent]
        have hb0 := (C.realScale b wR i).ne_zero
        have ha0 := (C.realScale a wR j).ne_zero
        field_simp [hb0, ha0]
        ring
      rw [← realFieldHom_norm wR x, hsol, norm_mul]
      have hs_le : ‖((C.realScale b wR i)⁻¹ : ℝ) * (C.realScale a wR j : ℝ)‖ ≤ S_scale := by
        have hsingle := Finset.single_le_sum
          (f := fun v : RealPlace F₀ ↦ ‖((C.realScale b v i)⁻¹ : ℝ) * (C.realScale a v j : ℝ)‖)
          (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ wR)
        linarith [Finset.sum_nonneg fun v (_ : v ∈ Finset.univ) ↦
          norm_nonneg (((C.cpxScale b v i)⁻¹ : ℂ) * (C.cpxScale a v j : ℂ))]
      exact mul_le_mul_of_nonneg_right hs_le (norm_nonneg _)
    · simp only [hw, ↓reduceDIte]
      let wC : ComplexPlace F₀ := ⟨w, InfinitePlace.not_isReal_iff_isComplex.mp hw⟩
      have hent := C.cpxEntry a b γ wC i j
      have hsol : cpxFieldHom wC x = ((C.cpxScale b wC i)⁻¹ : ℂ) *
          (C.cpxScale a wC j : ℂ) *
          ((C.archMat b * archEmbed F₀ N γ * (C.archMat a)⁻¹).2 wC).1 i j := by
        rw [hent]
        have hb0 := (C.cpxScale b wC i).ne_zero
        have ha0 := (C.cpxScale a wC j).ne_zero
        field_simp [hb0, ha0]
        ring
      rw [← cpxFieldHom_norm wC x, hsol, norm_mul]
      have hs_le : ‖((C.cpxScale b wC i)⁻¹ : ℂ) * (C.cpxScale a wC j : ℂ)‖ ≤ S_scale := by
        have hsingle := Finset.single_le_sum
          (f := fun v : ComplexPlace F₀ ↦ ‖((C.cpxScale b v i)⁻¹ : ℂ) * (C.cpxScale a v j : ℂ)‖)
          (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ wC)
        linarith [Finset.sum_nonneg fun v (_ : v ∈ Finset.univ) ↦
          norm_nonneg (((C.realScale b v i)⁻¹ : ℝ) * (C.realScale a v j : ℝ))]
      exact mul_le_mul_of_nonneg_right hs_le (norm_nonneg _)
  let D_all : 𝓞 F₀ := ∏ a : Fin C.numCusps, C.denom a
  have hD_all_ne : D_all ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a _ ↦ C.denomNe a
  let D_sq : 𝓞 F₀ := D_all ^ 2
  have hD_sq_ne : D_sq ≠ 0 := pow_ne_zero 2 hD_all_ne
  have hη_clear : ∀ (a b : Fin C.numCusps) (γ : Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀))
      (i j : Fin N),
      ∃ y : 𝓞 F₀, algebraMap (𝓞 F₀) F₀ D_sq *
        ((C.ratMat b * Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) γ.toGL *
          (C.ratMat a)⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀) i j =
          algebraMap (𝓞 F₀) F₀ y := by
    intro a b γ i j
    rcases Finset.dvd_prod_of_mem C.denom (Finset.mem_univ b) with ⟨qb, hqb⟩
    rcases Finset.dvd_prod_of_mem C.denom (Finset.mem_univ a) with ⟨qa, hqa⟩
    choose P hP using fun p q : Fin N ↦ (C.denomClear b p q).1
    choose Q hQ using fun p q : Fin N ↦ (C.denomClear a p q).2
    refine ⟨qb * qa * ∑ k : Fin N, ∑ l : Fin N, P i k * γ.1 k l * Q l j, ?_⟩
    have hD2 : algebraMap (𝓞 F₀) F₀ D_sq =
        algebraMap (𝓞 F₀) F₀ (qb * qa) *
          (algebraMap (𝓞 F₀) F₀ (C.denom b) * algebraMap (𝓞 F₀) F₀ (C.denom a)) := by
      have hprod : D_sq = (C.denom b * qb) * (C.denom a * qa) := by
        dsimp only [D_sq]
        rw [pow_two]
        exact congrArg₂ (· * ·) hqb hqa
      rw [hprod]
      simp only [map_mul]
      ring
    symm
    rw [map_mul, map_sum, Finset.mul_sum]
    have hrhs_sum : algebraMap (𝓞 F₀) F₀ D_sq *
        ((C.ratMat b * Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) γ.toGL *
          (C.ratMat a)⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀) i j =
        ∑ k : Fin N, ∑ l : Fin N,
          algebraMap (𝓞 F₀) F₀ (qb * qa) * algebraMap (𝓞 F₀) F₀ (P i k * γ.1 k l * Q l j) := by
      rw [hD2, Units.val_mul, Units.val_mul, Matrix.mul_apply]
      simp_rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      have hγkl : ((Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) γ.toGL :
          GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀) k l = algebraMap (𝓞 F₀) F₀ (γ.1 k l) := rfl
      rw [hγkl, map_mul, map_mul, map_mul, ← hP i k, ← hQ l j]
      ring
    rw [hrhs_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_sum, Finset.mul_sum]
  let ε_min : ℝ := (1 + ∑ w : InfinitePlace F₀, w (algebraMap (𝓞 F₀) F₀ D_sq))⁻¹
  have hε_pos : 0 < ε_min := inv_pos.mpr
    (lt_of_lt_of_le one_pos
      (le_add_of_nonneg_right (Finset.sum_nonneg fun w _ ↦ apply_nonneg w _)))
  let cMin : ℝ := min C.ratioParam 1
  have hcMin_pos : 0 < cMin := lt_min C.posRatio one_pos
  let C_tot : ℝ := S_scale *
    ((N : ℝ) ^ 4 * (1 + C.unipParam) ^ (2 * N) * C.balParam ^ 2 * Ch * (cMin ^ N)⁻¹ ^ 2)
  have hCtot_pos : 0 < C_tot := by
    have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
    have hM := C.nonnegUnip
    have hB := C.oneLeBal
    positivity
  let cLow : ℝ := ε_min / C_tot
  have hcLow_pos : 0 < cLow := div_pos hε_pos hCtot_pos
  let Λ : ℝ := max 1 ((cMin ^ N)⁻¹ ^ 2 * cLow⁻¹)
  have hΛ_ge1 : 1 ≤ Λ := le_max_left _ _
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le one_pos hΛ_ge1
  let R₀ : ℝ := max 1 ((C_tot * Λ / ε_min) * (cMin ^ N)⁻¹ + 1)
  have hR₀_ge1 : 1 ≤ R₀ := le_max_left _ _
  obtain ⟨C_env, hCenv_ge1, hCenv_spec⟩ := siegel_ratio_le F₀ N C.nonnegUnip C.oneLeBal
  let C_lin : ℝ := 1 + C_env ^ 2 * (N : ℝ) ^ 2 * Λ ^ 2 +
    (N : ℝ) * (C_tot * Λ * (1 + (cMin ^ N)⁻¹)) * (C_tot * Λ * C_env)
  have hClin_nn : 0 ≤ C_lin := by positivity
  have hfwd_val : ∀ (a b : Fin C.numCusps) (γ : Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀))
      {s s' z : ArchProd F₀ N} {t t' : Fin N → ℝ},
      (∀ (w : RealPlace F₀) (p q : Fin N), ‖(z.1 w).1 p q‖ ≤ Ch) →
      (∀ (w : ComplexPlace F₀) (p q : Fin N), ‖(z.2 w).1 p q‖ ≤ Ch) →
      s' * z = (C.archMat b * archEmbed F₀ N γ * (C.archMat a)⁻¹) * s →
      HasBalProfile F₀ N C.ratioParam C.unipParam C.balParam s t →
      HasBalProfile F₀ N C.ratioParam C.unipParam C.balParam s' t' →
      ∀ (w : InfinitePlace F₀) (i j : Fin N),
        w (((C.ratMat b * Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) γ.toGL *
          (C.ratMat a)⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀) i j) ≤
          C_tot * (t' i / t j) := by
    intro a b γ s s' z t t' hzR hzC hrel_z ⟨ht, ht_rat, _, hsR, hsC⟩ ⟨ht', ht'_rat, _, hs'R, hs'C⟩
      w i j
    obtain ⟨ht_step, _, _⟩ := profile_step_bounds C.posRatio (le_refl (1 : ℝ)) ht ht_rat
    obtain ⟨ht'_step, _, _⟩ := profile_step_bounds C.posRatio (le_refl (1 : ℝ)) ht' ht'_rat
    let L := C.archMat b * archEmbed F₀ N γ * (C.archMat a)⁻¹
    have hsc := hscale_bound a b γ w i j
    by_cases hw : w.IsReal
    · simp only [hw, ↓reduceDIte] at hsc
      let wR : RealPlace F₀ := ⟨w, hw⟩
      obtain ⟨u, d, k, hu, huM, hd, _, hdb, hk, hs_w⟩ := hsR wR
      obtain ⟨u', d', k', hu', hu'M, _, _, hd'b, hk', hs'_w⟩ := hs'R wR
      have hmat_rel : (u' : Matrix (Fin N) (Fin N) ℝ) * Matrix.diagonal (fun l ↦ d' l) *
          (k' : Matrix (Fin N) (Fin N) ℝ) * (z.1 wR).1 =
          (L.1 wR).1 * ((u : Matrix (Fin N) (Fin N) ℝ) * Matrix.diagonal (fun l ↦ d l) *
            (k : Matrix (Fin N) (Fin N) ℝ)) := by
        have hw_eq := congrArg (fun x : ArchProd F₀ N ↦ (x.1 wR).1) hrel_z
        change (s'.1 wR).1 * (z.1 wR).1 = (L.1 wR).1 * (s.1 wR).1 at hw_eq
        rwa [hs'_w, hs_w] at hw_eq
      have hsand := iwasawa_sandwich_le C.nonnegUnip C.oneLeBal hCh_pos.le
        hu huM hu' hu'M hd ht ht' hcMin_pos ht_step ht'_step hdb hd'b hk hk'
        (hzR wR) hmat_rel i j
      exact hsc.trans ((mul_le_mul_of_nonneg_left hsand (zero_le_one.trans hS_pos)).trans_eq
        (mul_assoc S_scale _ _).symm)
    · simp only [hw, ↓reduceDIte] at hsc
      let wC : ComplexPlace F₀ := ⟨w, InfinitePlace.not_isReal_iff_isComplex.mp hw⟩
      obtain ⟨u, d, k, hu, huM, hd, _, hdb, hk, hs_w⟩ := hsC wC
      obtain ⟨u', d', k', hu', hu'M, _, _, hd'b, hk', hs'_w⟩ := hs'C wC
      have hmat_rel : (u' : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal (fun l ↦ (d' l : ℂ)) *
          (k' : Matrix (Fin N) (Fin N) ℂ) * (z.2 wC).1 =
          (L.2 wC).1 * ((u : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal (fun l ↦ (d l : ℂ)) *
            (k : Matrix (Fin N) (Fin N) ℂ)) := by
        have hw_eq := congrArg (fun x : ArchProd F₀ N ↦ (x.2 wC).1) hrel_z
        change (s'.2 wC).1 * (z.2 wC).1 = (L.2 wC).1 * (s.2 wC).1 at hw_eq
        rwa [hs'_w, hs_w] at hw_eq
      have hsand := iwasawa_sandwich_le C.nonnegUnip C.oneLeBal hCh_pos.le
        hu huM hu' hu'M hd ht ht' hcMin_pos ht_step ht'_step hdb hd'b hk hk'
        (hzC wC) hmat_rel i j
      exact hsc.trans ((mul_le_mul_of_nonneg_left hsand (zero_le_one.trans hS_pos)).trans_eq
        (mul_assoc S_scale _ _).symm)
  have hcore : ∀ (a b : Fin C.numCusps) (γ : Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀))
      {s s' h : ArchProd F₀ N} {t t' : Fin N → ℝ},
      h ∈ Ω →
      s' = C.archMat b * archEmbed F₀ N γ * (C.archMat a)⁻¹ * s * h →
      HasBalProfile F₀ N C.ratioParam C.unipParam C.balParam s t →
      HasBalProfile F₀ N C.ratioParam C.unipParam C.balParam s' t' →
      (∀ (w : InfinitePlace F₀) (i j : Fin N),
        w (((C.ratMat b * Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) γ.toGL *
          (C.ratMat a)⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀) i j) ≤
          C_tot * (t' i / t j)) ∧
      (∀ (w : InfinitePlace F₀) (i j : Fin N),
        w (((((C.ratMat b * Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) γ.toGL *
          (C.ratMat a)⁻¹)⁻¹ : GL (Fin N) F₀)) : Matrix (Fin N) (Fin N) F₀) i j) ≤
          C_tot * (t i / t' j)) ∧
      (∀ k : Fin N, Λ⁻¹ * t k ≤ t' k ∧ t' k ≤ Λ * t k) ∧
      1 + archEnv s' ≤ C_lin * (1 + archEnv s) := by
    intro a b γ s s' h t t' hh hs'_eq hs hs'
    have ht := hs.1
    have ht_rat := hs.2.1
    have ht' := hs'.1
    have ht'_rat := hs'.2.1
    obtain ⟨ht_step, _, _⟩ := profile_step_bounds C.posRatio (le_refl (1 : ℝ)) ht ht_rat
    obtain ⟨ht'_step, _, _⟩ := profile_step_bounds C.posRatio (le_refl (1 : ℝ)) ht' ht'_rat
    obtain ⟨hhR, hhC⟩ := hh_entry h hh
    let η : GL (Fin N) F₀ :=
      C.ratMat b * Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) γ.toGL * (C.ratMat a)⁻¹
    have hη_inv : η⁻¹ =
        C.ratMat a * Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) (γ⁻¹).toGL *
          (C.ratMat b)⁻¹ := by
      dsimp [η]
      rw [map_inv, map_inv]
      group
    have hval_fwd : ∀ (w : InfinitePlace F₀) (i j : Fin N),
        w ((η : Matrix (Fin N) (Fin N) F₀) i j) ≤ C_tot * (t' i / t j) :=
      hfwd_val a b γ (fun w p q ↦ (hhR w p q).2) (fun w p q ↦ (hhC w p q).2)
        (by
          rw [hs'_eq]
          group) hs hs'
    have hval_bwd : ∀ (w : InfinitePlace F₀) (i j : Fin N),
        w (((η⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀) i j) ≤ C_tot * (t i / t' j) := by
      intro w i j
      rw [hη_inv]
      exact hfwd_val b a γ⁻¹ (fun v p q ↦ (hhR v p q).1) (fun v p q ↦ (hhC v p q).1)
        (by
          rw [hs'_eq, map_inv]
          group) hs' hs w i j
    have hpigeon : ∀ (A : GL (Fin N) F₀) {p q : Fin N → ℝ},
        (∀ i, 0 < p i) → (∀ i, 0 < q i) →
        (∀ {i j : Fin N}, i ≤ j → (cMin ^ N) * p j ≤ p i) →
        (∀ {i j : Fin N}, i ≤ j → (cMin ^ N) * q j ≤ q i) →
        (∀ i j : Fin N, ∃ y : 𝓞 F₀,
          algebraMap (𝓞 F₀) F₀ D_sq * (A : Matrix (Fin N) (Fin N) F₀) i j =
            algebraMap (𝓞 F₀) F₀ y) →
        (∀ (w : InfinitePlace F₀) (i j : Fin N),
          w ((A : Matrix (Fin N) (Fin N) F₀) i j) ≤ C_tot * (q i / p j)) →
        ∀ k : Fin N, Λ⁻¹ * p k ≤ q k := by
      intro A p q hp hq hp_st hq_st hA_int hA_val k
      have hdet_ne : (A : Matrix (Fin N) (Fin N) F₀).det ≠ 0 :=
        ((Matrix.isUnit_iff_isUnit_det _).mp A.isUnit).ne_zero
      rw [Matrix.det_apply] at hdet_ne
      obtain ⟨σ₀, _, hσ₀_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hdet_ne
      have hprod_ne : (∏ j : Fin N, (A : Matrix (Fin N) (Fin N) F₀) (σ₀ j) j) ≠ 0 :=
        fun h0 ↦ hσ₀_ne (by rw [h0, smul_zero])
      let σ : Equiv.Perm (Fin N) := σ₀.symm
      have hent_ne : ∀ i : Fin N, (A : Matrix (Fin N) (Fin N) F₀) i (σ i) ≠ 0 := fun i ↦ by
        have hj := (Finset.prod_ne_zero_iff.mp hprod_ne) (σ i) (Finset.mem_univ _)
        rwa [σ₀.apply_symm_apply i] at hj
      have hrat_ge : ∀ i : Fin N, cLow ≤ q i / p (σ i) := fun i ↦ by
        by_contra hlt
        have hlt' : q i / p (σ i) < cLow := not_le.mp hlt
        have hsmall : ∀ w : InfinitePlace F₀,
            w ((A : Matrix (Fin N) (Fin N) F₀) i (σ i)) < ε_min := fun w ↦
          (hA_val w i (σ i)).trans_lt (by
            have hm := mul_lt_mul_of_pos_left hlt' hCtot_pos
            dsimp [cLow] at hm
            rwa [mul_div_cancel₀ _ hCtot_pos.ne'] at hm)
        exact hent_ne i (zero_of_denom_small hD_sq_ne (hA_int i (σ i)) hsmall)
      let S_ge := (Finset.univ : Finset (Fin N)).filter fun i : Fin N ↦ k ≤ i
      let T_gt := (Finset.univ : Finset (Fin N)).filter fun j : Fin N ↦ k < j
      have hnot_sub : ¬ (S_ge.image σ ⊆ T_gt) := by
        intro hsub
        have hcard_eq : (S_ge.image σ).card = S_ge.card :=
          Finset.card_image_of_injective S_ge σ.injective
        have hk_mem : k ∈ S_ge := Finset.mem_filter.mpr ⟨Finset.mem_univ k, le_rfl⟩
        have hsub_t : T_gt ⊆ S_ge.erase k := fun j hj ↦
          Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hj).2.ne',
            Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2.le⟩⟩
        have hle1 : (S_ge.image σ).card ≤ (S_ge.erase k).card :=
          (Finset.card_le_card hsub).trans (Finset.card_le_card hsub_t)
        have hlt_card : (S_ge.erase k).card < S_ge.card := Finset.card_erase_lt_of_mem hk_mem
        omega
      obtain ⟨y, hy_img, hy_not⟩ := Finset.not_subset.mp hnot_sub
      rcases Finset.mem_image.mp hy_img with ⟨i₁, hi₁, rfl⟩
      have hki₁ : k ≤ i₁ := (Finset.mem_filter.mp hi₁).2
      have hσ_le : σ i₁ ≤ k := not_lt.mp fun hgt ↦
        hy_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
      have h1 := hq_st hki₁
      have h2 := hp_st hσ_le
      have h3 := (le_div_iff₀ (hp (σ i₁))).mp (hrat_ge i₁)
      have hqk_ge : (cMin ^ N) ^ 2 * cLow * p k ≤ q k := by
        calc (cMin ^ N) ^ 2 * cLow * p k
            = (cMin ^ N) * cLow * ((cMin ^ N) * p k) := by ring
          _ ≤ (cMin ^ N) * cLow * p (σ i₁) := mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = (cMin ^ N) * (cLow * p (σ i₁)) := by ring
          _ ≤ (cMin ^ N) * q i₁ := mul_le_mul_of_nonneg_left h3 (pow_pos hcMin_pos N).le
          _ ≤ q k := h1
      have hΛ_inv_le : Λ⁻¹ ≤ (cMin ^ N) ^ 2 * cLow := by
        have hle_max : (cMin ^ N)⁻¹ ^ 2 * cLow⁻¹ ≤ Λ := le_max_right _ _
        have hpos_rhs : 0 < (cMin ^ N) ^ 2 * cLow := by positivity
        rw [inv_le_iff_one_le_mul₀ hΛ_pos]
        have hm := mul_le_mul_of_nonneg_right hle_max hpos_rhs.le
        have hcanc : (cMin ^ N)⁻¹ ^ 2 * cLow⁻¹ * ((cMin ^ N) ^ 2 * cLow) = 1 := by
          field_simp [(pow_pos hcMin_pos N).ne', hcLow_pos.ne']
        rw [hcanc, mul_comm] at hm
        exact hm
      exact (mul_le_mul_of_nonneg_right hΛ_inv_le (hp k).le).trans hqk_ge
    have hprof_lb := hpigeon η ht ht' ht_step ht'_step (hη_clear a b γ) hval_fwd
    have hη_inv_clear : ∀ i j : Fin N, ∃ y : 𝓞 F₀,
        algebraMap (𝓞 F₀) F₀ D_sq * ((η⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀) i j =
          algebraMap (𝓞 F₀) F₀ y := fun i j ↦ by
      rw [hη_inv]
      exact hη_clear b a γ⁻¹ i j
    have hprof_ub_inv := hpigeon η⁻¹ ht' ht ht'_step ht_step hη_inv_clear hval_bwd
    have hprof_both : ∀ k : Fin N, Λ⁻¹ * t k ≤ t' k ∧ t' k ≤ Λ * t k := fun k ↦ by
      refine ⟨hprof_lb k, ?_⟩
      have hm := mul_le_mul_of_nonneg_left (hprof_ub_inv k) hΛ_pos.le
      rwa [mul_inv_cancel_left₀ hΛ_pos.ne'] at hm
    have hs_spec := hCenv_spec hs
    have hs'_spec := hCenv_spec hs'
    have henv_le : 1 + archEnv s' ≤ C_lin * (1 + archEnv s) := by
      have hrat' : ∀ i j : Fin N, t' i / t' j ≤ Λ ^ 2 * C_env * (1 + archEnv s) := fun i j ↦ by
        have htj' : (t' j)⁻¹ ≤ Λ * (t j)⁻¹ := by
          rw [inv_le_iff_one_le_mul₀ (ht' j)]
          have hm := mul_le_mul_of_nonneg_left (hprof_both j).1 hΛ_pos.le
          rw [mul_inv_cancel_left₀ hΛ_pos.ne'] at hm
          have hm2 := mul_le_mul_of_nonneg_right hm (inv_pos.mpr (ht j)).le
          rw [mul_inv_cancel₀ (ht j).ne'] at hm2
          linarith [show Λ * (t j)⁻¹ * t' j = Λ * t' j * (t j)⁻¹ by ring]
        calc t' i / t' j
            = t' i * (t' j)⁻¹ := div_eq_mul_inv _ _
          _ ≤ (Λ * t i) * (Λ * (t j)⁻¹) :=
              mul_le_mul (hprof_both i).2 htj' (inv_pos.mpr (ht' j)).le
                (mul_nonneg hΛ_pos.le (ht i).le)
          _ = Λ ^ 2 * (t i / t j) := by
              rw [div_eq_mul_inv]
              ring
          _ ≤ Λ ^ 2 * (C_env * (1 + archEnv s)) :=
              mul_le_mul_of_nonneg_left (hs_spec.1 i j) (sq_nonneg Λ)
          _ = Λ ^ 2 * C_env * (1 + archEnv s) := by ring
      have hsum_t' : ∑ i : Fin N, ∑ j : Fin N, t' i / t' j ≤
          (N : ℝ) ^ 2 * Λ ^ 2 * C_env * (1 + archEnv s) := by
        calc ∑ i : Fin N, ∑ j : Fin N, t' i / t' j
            ≤ ∑ _i : Fin N, ∑ _j : Fin N, (Λ ^ 2 * C_env * (1 + archEnv s)) :=
              Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hrat' i j
          _ = (N : ℝ) ^ 2 * Λ ^ 2 * C_env * (1 + archEnv s) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              ring
      have ha_le : archEnv s' ≤ C_env ^ 2 * (N : ℝ) ^ 2 * Λ ^ 2 * (1 + archEnv s) := by
        calc archEnv s'
            ≤ C_env * ((N : ℝ) ^ 2 * Λ ^ 2 * C_env * (1 + archEnv s)) :=
              hs'_spec.2.trans (mul_le_mul_of_nonneg_left hsum_t' (by linarith))
          _ = C_env ^ 2 * (N : ℝ) ^ 2 * Λ ^ 2 * (1 + archEnv s) := by ring
      have hrem_nn : 0 ≤ (N : ℝ) * (C_tot * Λ * (1 + (cMin ^ N)⁻¹)) * (C_tot * Λ * C_env) := by
        positivity
      have h1s : 0 ≤ archEnv s := archEnv_nonneg s
      have hrem_prod :
          0 ≤ ((N : ℝ) * (C_tot * Λ * (1 + (cMin ^ N)⁻¹)) * (C_tot * Λ * C_env)) *
            (1 + archEnv s) :=
        mul_nonneg hrem_nn (by linarith)
      dsimp only [C_lin]
      linarith
    exact ⟨hval_fwd, hval_bwd, hprof_both, henv_le⟩
  refine ⟨Λ, R₀, C_lin, hΛ_ge1, hR₀_ge1, hClin_nn,
    fun a b γ {s s' h t t'} hh hs'_eq hs hs' ↦ ?_,
    fun {R} hR_ge ↦ ?_⟩
  · have hc := hcore a b γ hh hs'_eq hs hs'
    exact ⟨hc.2.2.1, hc.2.2.2⟩
  · have hR_ge1 : 1 ≤ R := hR₀_ge1.trans hR_ge
    let R_levi : ℝ := C_tot * Λ * (R ^ N + (cMin ^ N)⁻¹)
    let R_box : ℝ := (1 + ∑ w : InfinitePlace F₀, w (algebraMap (𝓞 F₀) F₀ D_sq)) * R_levi
    let B_int : Set (𝓞 F₀) := { y : 𝓞 F₀ | ∀ w : InfinitePlace F₀,
      w (algebraMap (𝓞 F₀) F₀ y) ≤ R_box }
    have hB_fin : B_int.Finite := finite_bounded_int F₀ R_box
    let dSqF : F₀ := algebraMap (𝓞 F₀) F₀ D_sq
    have hdSq_ne : dSqF ≠ 0 :=
      fun h0 ↦ hD_sq_ne ((IsFractionRing.injective (𝓞 F₀) F₀) (h0.trans (map_zero _).symm))
    let matFromInt (Y : Fin N → Fin N → 𝓞 F₀) : Matrix (Fin N) (Fin N) F₀ :=
      Matrix.of fun i j ↦ algebraMap (𝓞 F₀) F₀ (Y i j) / dSqF
    let S_pair : Set ((Fin N → Fin N → 𝓞 F₀) × (Fin N → Fin N → 𝓞 F₀)) :=
      (Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ B_int) ×ˢ
        (Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ B_int)
    have hSpair_fin : S_pair.Finite :=
      (Set.Finite.pi fun _ ↦ Set.Finite.pi fun _ ↦ hB_fin).prod
        (Set.Finite.pi fun _ ↦ Set.Finite.pi fun _ ↦ hB_fin)
    let F_levi : Set (GL (Fin N) F₀) :=
      { g : GL (Fin N) F₀ | ∃ p ∈ S_pair,
          (g : Matrix (Fin N) (Fin N) F₀) = matFromInt p.1 ∧
            ((g⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀) = matFromInt p.2 }
    have hF_fin : F_levi.Finite := by
      let S_good := { p : (Fin N → Fin N → 𝓞 F₀) × (Fin N → Fin N → 𝓞 F₀) |
        p ∈ S_pair ∧ matFromInt p.1 * matFromInt p.2 = 1 ∧ matFromInt p.2 * matFromInt p.1 = 1 }
      have hSg_fin : S_good.Finite := hSpair_fin.subset fun _ hp ↦ hp.1
      have _ : Finite S_good := hSg_fin.to_subtype
      let toGL_good (p : S_good) : GL (Fin N) F₀ :=
        ⟨matFromInt p.1.1, matFromInt p.1.2, p.2.2.1, p.2.2.2⟩
      refine (Set.finite_range toGL_good).subset fun g ⟨p, hpS, hg1, hg2⟩ ↦ ?_
      have hp_good : p ∈ S_good := ⟨hpS, by
        rw [← hg1, ← hg2, ← Units.val_mul, mul_inv_cancel, Units.val_one], by
        rw [← hg2, ← hg1, ← Units.val_mul, inv_mul_cancel, Units.val_one]⟩
      refine ⟨⟨p, hp_good⟩, ?_⟩
      ext i j
      exact (congrFun (congrFun hg1 i) j).symm
    refine ⟨F_levi, hF_fin, fun a b γ {s s' h t t'} hh hs'_eq hs hs' ↦ ?_⟩
    obtain ⟨hval_fwd, hval_bwd, hprof, _⟩ := hcore a b γ hh hs'_eq hs hs'
    have ht := hs.1
    have ht' := hs'.1
    obtain ⟨_, hstep_lt, hstep_eq⟩ := profile_step_bounds C.posRatio hR_ge1 ht hs.2.1
    let η : GL (Fin N) F₀ :=
      C.ratMat b * Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) γ.toGL * (C.ratMat a)⁻¹
    let bPar := gapBlocks t R
    have hmat_tri_box : ∀ (A : Matrix (Fin N) (Fin N) F₀),
        (∀ i j : Fin N, ∃ y : 𝓞 F₀, dSqF * A i j = algebraMap (𝓞 F₀) F₀ y) →
        (∀ (w : InfinitePlace F₀) (i j : Fin N), w (A i j) ≤ C_tot * Λ * (t i / t j)) →
        (∀ {i j : Fin N}, bPar j < bPar i → A i j = 0) ∧
        (∀ i j : Fin N, ∃ y : 𝓞 F₀, y ∈ B_int ∧
          (if bPar i = bPar j then A i j else 0) = algebraMap (𝓞 F₀) F₀ y / dSqF) := by
      intro A hA_int hA_ub
      refine ⟨fun {i j} hlt_b ↦ ?_, fun i j ↦ ?_⟩
      · apply zero_of_denom_small hD_sq_ne (hA_int i j)
        intro w
        have hlt_rat := hstep_lt hlt_b
        have hR_gt : (C_tot * Λ / ε_min) * (cMin ^ N)⁻¹ < R := by
          have h1 : (C_tot * Λ / ε_min) * (cMin ^ N)⁻¹ + 1 ≤ R₀ := le_max_right _ _
          linarith
        have hprod_lt : R⁻¹ * (cMin ^ N)⁻¹ < ε_min / (C_tot * Λ) := by
          have hR_pos : 0 < R := lt_of_lt_of_le one_pos hR_ge1
          have hm := mul_lt_mul_of_pos_right hR_gt (mul_pos hε_pos (inv_pos.mpr hR_pos))
          have hlhs : (C_tot * Λ / ε_min) * (cMin ^ N)⁻¹ * (ε_min * R⁻¹) =
              R⁻¹ * (cMin ^ N)⁻¹ * (C_tot * Λ) := by field_simp [hε_pos.ne']
          have hrhs : R * (ε_min * R⁻¹) = ε_min := by field_simp [hR_pos.ne']
          rw [hlhs, hrhs] at hm
          exact (lt_div_iff₀ (mul_pos hCtot_pos hΛ_pos)).mpr hm
        calc w (A i j)
            < C_tot * Λ * (R⁻¹ * (cMin ^ N)⁻¹) :=
              lt_of_le_of_lt (hA_ub w i j)
                (mul_lt_mul_of_pos_left hlt_rat (mul_pos hCtot_pos hΛ_pos))
          _ < C_tot * Λ * (ε_min / (C_tot * Λ)) :=
              mul_lt_mul_of_pos_left hprod_lt (mul_pos hCtot_pos hΛ_pos)
          _ = ε_min := mul_div_cancel₀ _ (mul_pos hCtot_pos hΛ_pos).ne'
      · by_cases hbij : bPar i = bPar j
        · simp only [hbij, ↓reduceIte]
          obtain ⟨y, hy⟩ := hA_int i j
          refine ⟨y, fun w ↦ ?_, by rw [← hy, mul_div_cancel_left₀ _ hdSq_ne]⟩
          rw [← hy, map_mul]
          have h2 : t i / t j ≤ R ^ N + (cMin ^ N)⁻¹ :=
            (hstep_eq hbij).trans (max_le_add_of_nonneg (by positivity) (by positivity))
          have hw_A : w (A i j) ≤ R_levi :=
            (hA_ub w i j).trans (mul_le_mul_of_nonneg_left h2 (by positivity))
          have hw_D : w dSqF ≤ 1 + ∑ v : InfinitePlace F₀, v dSqF := by
            have hs_v := Finset.single_le_sum (f := fun v : InfinitePlace F₀ ↦ v dSqF)
              (fun v _ ↦ apply_nonneg v dSqF) (Finset.mem_univ w)
            linarith
          exact mul_le_mul hw_D hw_A (apply_nonneg w _) (by positivity)
        · simp only [hbij, ↓reduceIte]
          refine ⟨0, fun w ↦ ?_, by simp⟩
          rw [map_zero, map_zero]
          positivity
    have hη_ub_t : ∀ (w : InfinitePlace F₀) (i j : Fin N),
        w ((η : Matrix (Fin N) (Fin N) F₀) i j) ≤ C_tot * Λ * (t i / t j) := fun w i j ↦ by
      calc w ((η : Matrix (Fin N) (Fin N) F₀) i j)
          ≤ C_tot * (t' i / t j) := hval_fwd w i j
        _ ≤ C_tot * ((Λ * t i) / t j) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right (hprof i).2 (ht j).le) hCtot_pos.le
        _ = C_tot * Λ * (t i / t j) := by ring
    have hηinv_ub_t : ∀ (w : InfinitePlace F₀) (i j : Fin N),
        w (((η⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀) i j) ≤
          C_tot * Λ * (t i / t j) := fun w i j ↦ by
      have ht'j_inv : (t' j)⁻¹ ≤ Λ * (t j)⁻¹ := by
        rw [inv_le_iff_one_le_mul₀ (ht' j)]
        have hm := mul_le_mul_of_nonneg_left (hprof j).1 hΛ_pos.le
        rw [mul_inv_cancel_left₀ hΛ_pos.ne'] at hm
        have hm2 := mul_le_mul_of_nonneg_right hm (inv_pos.mpr (ht j)).le
        rw [mul_inv_cancel₀ (ht j).ne'] at hm2
        linarith [show Λ * (t j)⁻¹ * t' j = Λ * t' j * (t j)⁻¹ by ring]
      calc w (((η⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀) i j)
          ≤ C_tot * (t i / t' j) := hval_bwd w i j
        _ = C_tot * (t i * (t' j)⁻¹) := by rw [div_eq_mul_inv]
        _ ≤ C_tot * (t i * (Λ * (t j)⁻¹)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht'j_inv (ht i).le) hCtot_pos.le
        _ = C_tot * Λ * (t i / t j) := by
            rw [div_eq_mul_inv]
            ring
    have hη_inv_clear : ∀ i j : Fin N, ∃ y : 𝓞 F₀,
        dSqF * ((η⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀) i j =
          algebraMap (𝓞 F₀) F₀ y := fun i j ↦ by
      have hη_inv_eq : η⁻¹ =
          C.ratMat a * Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) (γ⁻¹).toGL *
            (C.ratMat b)⁻¹ := by
        dsimp [η]
        rw [map_inv, map_inv]
        group
      rw [hη_inv_eq]
      exact hη_clear b a γ⁻¹ i j
    obtain ⟨hη_tri, hM_int⟩ := hmat_tri_box (η : Matrix (Fin N) (Fin N) F₀) (hη_clear a b γ) hη_ub_t
    obtain ⟨hη_inv_tri, hN_int⟩ :=
      hmat_tri_box ((η⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀) hη_inv_clear hηinv_ub_t
    let M₀ : Matrix (Fin N) (Fin N) F₀ :=
      Matrix.of fun i j ↦ if bPar i = bPar j then (η : Matrix (Fin N) (Fin N) F₀) i j else 0
    let N₀ : Matrix (Fin N) (Fin N) F₀ :=
      Matrix.of fun i j ↦
        if bPar i = bPar j then ((η⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀) i j else 0
    have hdiag_prod : ∀ (A B : Matrix (Fin N) (Fin N) F₀),
        (∀ {p q : Fin N}, bPar q < bPar p → A p q = 0) →
        (∀ {p q : Fin N}, bPar q < bPar p → B p q = 0) →
        A * B = 1 →
        (Matrix.of fun p q ↦ if bPar p = bPar q then A p q else 0) *
          (Matrix.of fun p q ↦ if bPar p = bPar q then B p q else 0) = 1 := by
      intro A B hAt hBt hAB
      ext i j
      rw [Matrix.mul_apply]
      by_cases hbij : bPar i = bPar j
      · have hterm : ∀ k : Fin N,
            (if bPar i = bPar k then A i k else 0) * (if bPar k = bPar j then B k j else 0) =
              A i k * B k j := fun k ↦ by
          by_cases hbik : bPar i = bPar k
          · have hbkj : bPar k = bPar j := hbik.symm.trans hbij
            simp only [hbik, hbkj, ↓reduceIte]
          · simp only [hbik, ↓reduceIte, zero_mul]
            rcases lt_or_gt_of_ne hbik with hlt | hgt
            · rw [hBt (hbij ▸ hlt), mul_zero]
            · rw [hAt hgt, zero_mul]
        change (∑ k : Fin N, (if bPar i = bPar k then A i k else 0) *
          (if bPar k = bPar j then B k j else 0)) = _
        simp_rw [hterm]
        change (A * B) i j = _
        rw [hAB]
      · rw [Matrix.one_apply_ne fun heq ↦ hbij (congrArg bPar heq)]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        change (if bPar i = bPar k then A i k else 0) *
          (if bPar k = bPar j then B k j else 0) = 0
        by_cases hbik : bPar i = bPar k
        · have hbkj : bPar k ≠ bPar j := fun heq ↦ hbij (hbik.trans heq)
          simp [hbik, hbkj]
        · simp [hbik]
    have hMN : M₀ * N₀ = 1 := hdiag_prod _ _ hη_tri hη_inv_tri
      (by rw [← Units.val_mul, mul_inv_cancel, Units.val_one])
    have hNM : N₀ * M₀ = 1 := hdiag_prod _ _ hη_inv_tri hη_tri
      (by rw [← Units.val_mul, inv_mul_cancel, Units.val_one])
    let mLevi : GL (Fin N) F₀ := ⟨M₀, N₀, hMN, hNM⟩
    let uRad : GL (Fin N) F₀ := mLevi⁻¹ * η
    have hm_mem : mLevi ∈ F_levi := by
      choose YM hYM_mem hYM_eq using hM_int
      choose YN hYN_mem hYN_eq using hN_int
      refine ⟨(YM, YN), ⟨fun i _ j _ ↦ hYM_mem i j, fun i _ j _ ↦ hYN_mem i j⟩, ?_, ?_⟩
      · ext i j
        exact hYM_eq i j
      · ext i j
        exact hYN_eq i j
    have hu_rad : IsUnipRad bPar (uRad : Matrix (Fin N) (Fin N) F₀) := by
      have hu_val : (uRad : Matrix (Fin N) (Fin N) F₀) = N₀ * (η : Matrix (Fin N) (Fin N) F₀) :=
        rfl
      refine ⟨fun i ↦ ?_, fun i j hji hij ↦ ?_⟩
      · rw [hu_val, Matrix.mul_apply]
        have hterm : ∀ k : Fin N, N₀ i k * (η : Matrix (Fin N) (Fin N) F₀) k i =
            ((η⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀) i k *
              (η : Matrix (Fin N) (Fin N) F₀) k i := fun k ↦ by
          dsimp [N₀]
          by_cases hbik : bPar i = bPar k
          · simp only [hbik, ↓reduceIte]
          · simp only [hbik, ↓reduceIte, zero_mul]
            rcases lt_or_gt_of_ne hbik with hlt | hgt
            · rw [hη_tri hlt, mul_zero]
            · rw [hη_inv_tri hgt, zero_mul]
        simp_rw [hterm]
        change (((η⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀) *
          (η : Matrix (Fin N) (Fin N) F₀)) i i = 1
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_apply_eq]
      · rw [hu_val, Matrix.mul_apply]
        by_cases hbij : bPar i = bPar j
        · have hterm : ∀ k : Fin N, N₀ i k * (η : Matrix (Fin N) (Fin N) F₀) k j =
              ((η⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀) i k *
                (η : Matrix (Fin N) (Fin N) F₀) k j := fun k ↦ by
            dsimp [N₀]
            by_cases hbik : bPar i = bPar k
            · simp only [hbik, ↓reduceIte]
            · simp only [hbik, ↓reduceIte, zero_mul]
              rcases lt_or_gt_of_ne hbik with hlt | hgt
              · rw [hη_tri (hbij ▸ hlt), mul_zero]
              · rw [hη_inv_tri hgt, zero_mul]
          simp_rw [hterm]
          change (((η⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀) *
            (η : Matrix (Fin N) (Fin N) F₀)) i j = 0
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_apply_ne hij]
        · have hlt_ji : bPar j < bPar i := lt_of_le_of_ne hji (Ne.symm hbij)
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          dsimp [N₀]
          by_cases hbik : bPar i = bPar k
          · simp only [hbik, ↓reduceIte]
            rw [hη_tri (hbik ▸ hlt_ji), mul_zero]
          · simp only [hbik, ↓reduceIte, zero_mul]
    refine ⟨mLevi, uRad, hm_mem, (mul_inv_cancel_left mLevi η).symm,
      fun i j hne ↦ by
        change (if bPar i = bPar j then _ else 0) = 0
        exact ite_eq_right_iff.mpr fun h ↦ False.elim (hne h),
      fun i j hne ↦ by
        change (if bPar i = bPar j then _ else 0) = 0
        exact ite_eq_right_iff.mpr fun h ↦ False.elim (hne h),
      hu_rad, fun w i j ↦ ?_⟩
    change w ((N₀ * (η : Matrix (Fin N) (Fin N) F₀)) i j) ≤ _
    rw [Matrix.mul_apply]
    have hRN_ge1 : (1 : ℝ) ≤ R ^ N := one_le_pow₀ hR_ge1
    have hN₀_ub : ∀ p q : Fin N, w (N₀ p q) ≤
        C_tot * Λ * (1 + (cMin ^ N)⁻¹) * (R ^ N) := fun p q ↦ by
      dsimp [N₀]
      by_cases hbpq : bPar p = bPar q
      · simp only [hbpq, ↓reduceIte]
        have h2 : t p / t q ≤ (1 + (cMin ^ N)⁻¹) * (R ^ N) := by
          have hm := (hstep_eq hbpq).trans (max_le_add_of_nonneg (by positivity) (by positivity))
          have hc_le : (cMin ^ N)⁻¹ ≤ (cMin ^ N)⁻¹ * (R ^ N) :=
            le_mul_of_one_le_right (by positivity) hRN_ge1
          linarith
        exact (hηinv_ub_t w p q).trans
          ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (by ring))
      · simp only [hbpq, ↓reduceIte, map_zero]
        positivity
    have hs_spec := hCenv_spec hs
    have hη_ub : ∀ k : Fin N, w ((η : Matrix (Fin N) (Fin N) F₀) k j) ≤
        C_tot * Λ * C_env * (1 + archEnv s) := fun k ↦ by
      calc w ((η : Matrix (Fin N) (Fin N) F₀) k j)
          ≤ C_tot * Λ * (t k / t j) := hη_ub_t w k j
        _ ≤ C_tot * Λ * (C_env * (1 + archEnv s)) :=
            mul_le_mul_of_nonneg_left (hs_spec.1 k j) (by positivity)
        _ = C_tot * Λ * C_env * (1 + archEnv s) := by ring
    have hw_sum_le : ∀ (S : Finset (Fin N)) (f : Fin N → F₀),
        w (∑ k ∈ S, f k) ≤ ∑ k ∈ S, w (f k) := by
      classical
      intro S f
      induction S using Finset.induction_on with
      | empty => simp
      | insert x S hx ih =>
        rw [Finset.sum_insert hx, Finset.sum_insert hx]
        have htri : w (f x + ∑ k ∈ S, f k) ≤ w (f x) + w (∑ k ∈ S, f k) := by
          rw [← w.norm_embedding_eq, ← w.norm_embedding_eq, ← w.norm_embedding_eq, map_add]
          exact norm_add_le _ _
        exact htri.trans (add_le_add le_rfl ih)
    calc w (∑ k : Fin N, N₀ i k * (η : Matrix (Fin N) (Fin N) F₀) k j)
        ≤ ∑ _k : Fin N, ((C_tot * Λ * (1 + (cMin ^ N)⁻¹) * (R ^ N)) *
            (C_tot * Λ * C_env * (1 + archEnv s))) := by
          refine (hw_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
          rw [map_mul]
          exact mul_le_mul (hN₀_ub i k) (hη_ub k) (apply_nonneg w _) (by positivity)
      _ = ((N : ℝ) * (C_tot * Λ * (1 + (cMin ^ N)⁻¹)) * (C_tot * Λ * C_env)) *
            (R ^ N) * (1 + archEnv s) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
      _ ≤ C_lin * (R ^ N) * (1 + archEnv s) := by
          have h1 : 0 ≤ 1 + C_env ^ 2 * (N : ℝ) ^ 2 * Λ ^ 2 := by positivity
          have h2 : 0 ≤ (R ^ N) * (1 + archEnv s) :=
            mul_nonneg (by positivity) (by linarith [archEnv_nonneg s])
          have h3 : 0 ≤ (1 + C_env ^ 2 * (N : ℝ) ^ 2 * Λ ^ 2) * ((R ^ N) * (1 + archEnv s)) :=
            mul_nonneg h1 h2
          dsimp only [C_lin]
          linarith

/-! ### 3. Ground Realization over `ℚ` at Rank `12` -/

/-- Ground witness exercising `exists_parabolic_return` over `ℚ` at rank `12`
(`\label{prop:gs-prf-ground}`). -/
theorem ground_parabolic_return :
    ∃ (Λ R₀ C_lin : ℝ), 1 ≤ Λ ∧ 1 ≤ R₀ ∧ 0 ≤ C_lin := by
  obtain ⟨Λ, R₀, C_lin, hΛ, hR₀, hC, _, _⟩ :=
    exists_parabolic_return (F₀ := ℚ) (by omega : 1 ≤ 12) (cuspCover ℚ (by omega : 1 ≤ 12))
      (isCompact_singleton (x := (1 : ArchProd ℚ 12)))
  exact ⟨Λ, R₀, C_lin, hΛ, hR₀, hC⟩

end PaperLib.Algebra.KTheory.GarlandSiegel.ParabolicReturnFinite

end
