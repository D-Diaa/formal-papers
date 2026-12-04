module

public import PaperLib.Analysis.Spectral.CanonicalSystem.Herglotz
public import PaperLib.Analysis.Spectral.CanonicalSystem.MoebiusSphere
public import PaperLib.Analysis.Spectral.CanonicalSystem.Rational
public import PaperLib.Analysis.Spectral.CanonicalSystem.SymplecticProjection
public import PaperLib.Analysis.Spectral.CanonicalSystem.TransferMatrix

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.List.Chain

/-!
# Polynomial Transfer Matrices, Uniqueness, and Comparability

This module establishes the structure, uniqueness, comparability, and constancy theory of
normalized transfer matrices with real polynomial entries for two-dimensional canonical systems
(following C. Remling, *Spectral Theory of Canonical Systems*, de Gruyter, 2018, Lemma 5.9):

1. **Polynomial transfer-matrix characterization and uniqueness**:
   A normalized transfer matrix $T$ has real polynomial entries if and only if $T$ equals
   `CanonicalSystem.linearSingularProd factors` for a unique reduced factor list `factors`
   (`CanonicalSystem.isTransferMatrixFun_and_hasRealPolyEntries_iff`,
   `CanonicalSystem.eq_of_isReducedLinearSingularList_of_linearSingularProd_eq`, and
   `CanonicalSystem.existsUnique_isReducedLinearSingularList_of_isTransferMatrixFun_poly`).
2. **Unconditional polynomial transfer-matrix comparability and singular-interval constancy**:
   Divisibility comparability of intertwining polynomial transfer matrices
   (`CanonicalSystem.polynomial_transferMatrix_comparability`) and constancy on singular
   intervals (`CanonicalSystem.eq_linearSingularFactor_of_transferMatrix_poly_inv_act_eq_const`).

## Main declarations

* `CanonicalSystem.isTransferMatrixFun_and_hasRealPolyEntries_iff`
* `CanonicalSystem.eq_of_isReducedLinearSingularList_of_linearSingularProd_eq`
* `CanonicalSystem.existsUnique_isReducedLinearSingularList_of_isTransferMatrixFun_poly`
* `CanonicalSystem.polynomial_transferMatrix_comparability`
* `CanonicalSystem.eq_linearSingularFactor_of_transferMatrix_poly_inv_act_eq_const`
-/

public section

open Filter Matrix Set Topology
open scoped Manifold OnePoint

namespace CanonicalSystem

private lemma mat2_ext {α : Type*} {A B : Matrix (Fin 2) (Fin 2) α}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  rw [← Matrix.ext_iff]; simp only [Fin.forall_fin_two]; exact ⟨⟨h00, h01⟩, ⟨h10, h11⟩⟩

private lemma tendsto_inv_ofReal_atTop : Tendsto (fun y : ℝ ↦ (y : ℂ)⁻¹) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact tendsto_inv_atTop_zero.congr'
    (eventually_gt_atTop (0 : ℝ) |>.mono fun y hy ↦ by simp [abs_of_pos hy])

private lemma tendsto_inv_imagAxis_atTop :
    Tendsto (fun y : ℝ ↦ ((y : ℂ) * Complex.I)⁻¹) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact tendsto_inv_atTop_zero.congr'
    (eventually_gt_atTop (0 : ℝ) |>.mono fun y hy ↦ by simp [abs_of_pos hy])

private lemma tendsto_finset_sum_atTop {s : Finset ℕ} {f : ℕ → ℝ → ℂ} {c : ℕ → ℂ}
    (h : ∀ k ∈ s, Tendsto (f k) atTop (𝓝 (c k))) :
    Tendsto (fun y : ℝ ↦ ∑ k ∈ s, f k y) atTop (𝓝 (∑ k ∈ s, c k)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun k hk ↦ h k (Finset.mem_insert_of_mem hk))

private lemma tendsto_aeval_imagAxis_div_pow (p : Polynomial ℝ) {m : ℕ} (hm : p.natDegree ≤ m) :
    Tendsto (fun y : ℝ ↦
        Polynomial.aeval ((y : ℂ) * Complex.I) p / ((y : ℂ) * Complex.I) ^ m)
      atTop (𝓝 (p.coeff m : ℂ)) := by
  have hsum : ∀ k ∈ Finset.range (m + 1),
      Tendsto (fun y : ℝ ↦
          (p.coeff k : ℂ) * ((y : ℂ) * Complex.I) ^ k / ((y : ℂ) * Complex.I) ^ m)
        atTop (𝓝 (if k = m then (p.coeff m : ℂ) else 0)) := fun k hk ↦ by
    rw [Finset.mem_range, Nat.lt_succ_iff] at hk
    rcases eq_or_lt_of_le hk with rfl | hlt
    · simp only [↓reduceIte]
      refine tendsto_const_nhds.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun y hy ↦ ?_)
      have hz := mul_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne') Complex.I_ne_zero
      dsimp only; rw [mul_div_assoc, div_self (pow_ne_zero _ hz), mul_one]
    · simp only [hlt.ne, ↓reduceIte]
      have hpow0 : Tendsto (fun y : ℝ ↦ (((y : ℂ) * Complex.I)⁻¹) ^ (m - k)) atTop (𝓝 0) := by
        simpa [zero_pow (Nat.sub_ne_zero_of_lt hlt)] using tendsto_inv_imagAxis_atTop.pow (m - k)
      have hmul0 := (tendsto_const_nhds (x := (p.coeff k : ℂ))).mul hpow0; rw [mul_zero] at hmul0
      refine hmul0.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun y hy ↦ ?_)
      have hz := mul_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne') Complex.I_ne_zero
      have hsplit : ((y : ℂ) * Complex.I) ^ m =
          ((y : ℂ) * Complex.I) ^ k * ((y : ℂ) * Complex.I) ^ (m - k) := by
        rw [← pow_add, Nat.add_sub_of_le hlt.le]
      dsimp only; rw [hsplit, inv_pow]; field_simp [pow_ne_zero _ hz]
  have htot := tendsto_finset_sum_atTop hsum
  simp only [Finset.sum_ite_eq', Finset.mem_range, lt_add_iff_pos_right, zero_lt_one,
    ↓reduceIte] at htot
  refine htot.congr fun y ↦ ?_
  rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hm), Finset.sum_div]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [Algebra.smul_def, Complex.coe_algebraMap]

private lemma eq_zero_of_forall_uhp_aeval_eq_zero {p : Polynomial ℝ}
    (h : ∀ τ : UpperHalfPlane, Polynomial.aeval (τ : ℂ) p = 0) : p = 0 := by
  by_contra hp
  have h0 : Tendsto (fun y : ℝ ↦
        Polynomial.aeval ((y : ℂ) * Complex.I) p / ((y : ℂ) * Complex.I) ^ p.natDegree)
      atTop (𝓝 (0 : ℂ)) :=
    tendsto_const_nhds.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun y hy ↦ by
      dsimp only; rw [← coe_imagAxis_of_pos hy, h (imagAxis y), zero_div])
  exact Polynomial.leadingCoeff_ne_zero.mpr hp
    (Complex.ofReal_eq_zero.mp (tendsto_nhds_unique (tendsto_aeval_imagAxis_div_pow p le_rfl) h0))

private lemma poly_eq_of_forall_aeval_eq {p q : Polynomial ℝ}
    (h : ∀ z : ℂ, Polynomial.aeval z p = Polynomial.aeval z q) : p = q :=
  sub_eq_zero.mp (eq_zero_of_forall_uhp_aeval_eq_zero fun τ ↦ by simp [map_sub, h])

/-! ### Polynomial transfer-matrix characterization and uniqueness -/

private lemma singularFactor_orthProjVec_e2 (p : Polynomial ℝ) (z : ℂ) :
    singularFactor p (orthProjVec ![0, 1]) z =
      Matrix.of ![![1, -Polynomial.aeval z p], ![0, 1]] := by
  rw [singularFactor_def]; apply mat2_ext <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma isRankOneProj_conjSignReal {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : IsRankOneProj P) :
    IsRankOneProj (signMatrixReal * P * signMatrixReal) := by
  obtain ⟨hPT, hPsq, hPtr⟩ := (isRankOneProj_iff P).mp hP
  rw [isRankOneProj_iff]
  refine ⟨by rw [Matrix.transpose_mul, Matrix.transpose_mul, signMatrixReal_transpose, hPT,
    mul_assoc], ?_, by simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
      ← Matrix.trace_fin_two P, hPtr]⟩
  calc (signMatrixReal * P * signMatrixReal) * (signMatrixReal * P * signMatrixReal)
      = signMatrixReal * (P * (signMatrixReal * signMatrixReal) * P) * signMatrixReal := by
        simp only [mul_assoc]
    _ = signMatrixReal * P * signMatrixReal := by rw [signMatrixReal_sq, mul_one, hPsq]

private lemma signMatrix_mul_linearSingularFactor_mul_signMatrix (L : ℝ)
    (P : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ) :
    signMatrix * linearSingularFactor L P z * signMatrix =
      linearSingularFactor (-L) (signMatrixReal * P * signMatrixReal) z := by
  apply mat2_ext <;> simp [linearSingularFactor_def, Matrix.mul_apply, Fin.sum_univ_two]

private lemma conjSign_inv_inv {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.det = 1) :
    (signMatrix * A⁻¹ * signMatrix)⁻¹ = signMatrix * A * signMatrix := by
  have hu : IsUnit A.det := by simp [hA]
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, signMatrix_inv, Matrix.nonsing_inv_nonsing_inv _ hu,
    ← mul_assoc]

/-- **Remling Lemma 5.9 (part 2 — polynomial transfer-matrix characterization)**: A matrix
function $T : \mathbb{C} \to M_2(\mathbb{C})$ belongs to `IsTransferMatrixFun` and has real
polynomial entries if and only if $T$ equals `linearSingularProd factors` for a reduced linear
singular list `factors`. -/
theorem isTransferMatrixFun_and_hasRealPolyEntries_iff (T : ℂ → Matrix (Fin 2) (Fin 2) ℂ) :
    IsTransferMatrixFun T ∧ HasRealPolyEntries T ↔
      ∃ factors : List (ℝ × Matrix (Fin 2) (Fin 2) ℝ),
        IsReducedLinearSingularList factors ∧ T = linearSingularProd factors := by
  refine ⟨?_, fun ⟨factors, hf, hT⟩ ↦
    ⟨hT ▸ hf.isTransferMatrixFun, hT ▸ hasRealPolyEntries_linearSingularProd factors⟩⟩
  rintro ⟨hT, hPT⟩
  obtain ⟨hTent, hT0, _⟩ := (isTransferMatrixFun_iff T).mp hT
  obtain ⟨_, hTdet, _⟩ := (isEntireRealSL2_iff T).mp hTent
  obtain ⟨MT, hMT⟩ := hasRealPolyEntries_iff.mp hPT
  have hTinv_inf : ∀ τ : UpperHalfPlane, moebiusAct (T τ)⁻¹ ∞ =
      projSphere ![Polynomial.aeval (τ : ℂ) (MT 1 1),
        Polynomial.aeval (τ : ℂ) (-MT 1 0)] := fun τ ↦ by
    have hinv : (T τ)⁻¹ = Matrix.of ![![T τ 1 1, -T τ 0 1], ![-T τ 1 0, T τ 0 0]] := by
      rw [inv_eq_symplecticJ_conj_of_det_eq_one (hTdet τ)]
      apply mat2_ext <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [moebiusAct_infty, hinv]; simp [hMT]
  have hnoz_T : ∀ τ : UpperHalfPlane,
      Polynomial.aeval (τ : ℂ) (MT 1 1) ≠ 0 ∨ Polynomial.aeval (τ : ℂ) (-MT 1 0) ≠ 0 := by
    intro τ; by_contra! h0; have hdet := hTdet τ
    rw [Matrix.det_fin_two, hMT τ 0 0, hMT τ 1 1, hMT τ 0 1, hMT τ 1 0] at hdet
    rw [map_neg, neg_eq_zero] at h0; simp [h0.1, h0.2] at hdet
  have hF1_herg : IsHerglotz (fun τ : UpperHalfPlane ↦
      projSphere ![Polynomial.aeval (τ : ℂ) (MT 1 1), Polynomial.aeval (τ : ℂ) (-MT 1 0)]) := by
    simpa only [← hTinv_inf] using
      (isHerglotz_const infty_mem_closedUpperHalfSphere).moebiusAct_transferMatrix_inv hT
  obtain ⟨factors₁, y, hval₁, hy_ext, hact₁⟩ :=
    exists_linearSingularProd_of_herglotz_projSphere_poly hnoz_T hF1_herg
  let S₁ := linearSingularProd factors₁
  have hS₁_det : ∀ z : ℂ, (S₁ z).det = 1 :=
    det_linearSingularProd (fun q hq ↦ ((isReducedLinearSingularList_iff.mp hval₁).1 q hq).2)
  let B : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun z ↦ S₁ z * (T z)⁻¹
  have hB0 : B 0 = 1 := by simp [B, S₁, hT0]
  have hB_det : ∀ z : ℂ, (B z).det = 1 := fun z ↦ by simp [B, Matrix.det_mul, hS₁_det z, hTdet z]
  obtain ⟨MB, hMB₀⟩ := hasRealPolyEntries_iff.mp
    ((hasRealPolyEntries_linearSingularProd factors₁).mul (hPT.inv hTdet))
  have hMB : ∀ z : ℂ, ∀ i j : Fin 2, B z i j = Polynomial.aeval z (MB i j) := hMB₀
  have hB_inf : ∀ τ : UpperHalfPlane, moebiusAct (B τ) ∞ = y := fun τ ↦ by
    have hS₁_ne : (S₁ τ).det ≠ 0 := by simp [hS₁_det τ]
    rw [show B τ = S₁ τ * (T τ)⁻¹ from rfl, moebiusAct_mul hS₁_ne (by simp [hTdet τ]),
      hTinv_inf τ, hact₁ τ, moebiusAct_moebiusAct_inv hS₁_ne]
  have hy_inf : y = ∞ := by
    induction y using OnePoint.rec with
    | infty => rfl
    | coe c =>
      exfalso
      have hc_re : ((c.re : ℝ) : ℂ) = c :=
        Complex.ext rfl ((coe_mem_extendedReals_iff c).mp hy_ext).symm
      have hq_uhp : ∀ τ : UpperHalfPlane,
          Polynomial.aeval (τ : ℂ) (MB 0 0 - Polynomial.C c.re * MB 1 0) = 0 := fun τ ↦ by
        have h := hB_inf τ; rw [moebiusAct_infty] at h
        by_cases h10 : B τ 1 0 = 0
        · simp [projSphere_def, h10] at h
        · simp only [projSphere_def, Matrix.cons_val_one, h10, ↓reduceIte, Matrix.cons_val_zero,
            OnePoint.coe_eq_coe, div_eq_iff h10] at h
          rw [map_sub, map_mul, Polynomial.aeval_C, Complex.coe_algebraMap, hc_re,
            ← hMB τ 0 0, ← hMB τ 1 0, h, sub_self]
      have h0 := congrArg (Polynomial.aeval (0 : ℂ)) (eq_zero_of_forall_uhp_aeval_eq_zero hq_uhp)
      rw [map_sub, map_mul, map_zero, Polynomial.aeval_C, Complex.coe_algebraMap,
        ← hMB 0 0 0, ← hMB 0 1 0, hB0] at h0
      norm_num at h0
  subst hy_inf
  have hMB10 : MB 1 0 = 0 := eq_zero_of_forall_uhp_aeval_eq_zero fun τ ↦ by
    have h := hB_inf τ; rw [moebiusAct_infty] at h
    by_contra h10; rw [← hMB τ 1 0] at h10
    rw [projSphere_of_snd_ne_zero h10] at h; exact OnePoint.coe_ne_infty _ h
  have hMB_prod : MB 0 0 * MB 1 1 = 1 := poly_eq_of_forall_aeval_eq fun z ↦ by
    have hd := hB_det z
    rw [Matrix.det_fin_two, hMB z 0 0, hMB z 1 1, hMB z 0 1, hMB z 1 0, hMB10, map_zero,
      mul_zero, sub_zero] at hd
    simpa using hd
  have hMB00_deg : (MB 0 0).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit
    ⟨⟨MB 0 0, MB 1 1, hMB_prod, by rw [mul_comm, hMB_prod]⟩, rfl⟩
  have hMB00 : MB 0 0 = 1 := by
    have h00 := hMB 0 0 0
    rw [hB0, Matrix.one_apply_eq, Polynomial.eq_C_of_natDegree_eq_zero hMB00_deg,
      Polynomial.aeval_C, Complex.coe_algebraMap] at h00
    rw [Polynomial.eq_C_of_natDegree_eq_zero hMB00_deg, Complex.ofReal_eq_one.mp h00.symm, map_one]
  have hMB11 : MB 1 1 = 1 := by simpa [hMB00] using hMB_prod
  let Pe2 := orthProjVec ![0, 1]
  have hPe2 : IsRankOneProj Pe2 := isRankOneProj_orthProjVec (fun h ↦ one_ne_zero (congrFun h 1))
  let p := MB 0 1
  have hp0 : p.eval 0 = 0 := by
    have h01 := hMB 0 0 1
    rw [hB0, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1), Polynomial.aeval_def,
      Polynomial.eval₂_at_zero, Complex.coe_algebraMap] at h01
    rw [← Polynomial.coeff_zero_eq_eval_zero]; exact Complex.ofReal_eq_zero.mp h01.symm
  have hB_eq : ∀ z : ℂ, B z = singularFactor (-p) Pe2 z := fun z ↦ by
    rw [singularFactor_orthProjVec_e2]
    exact mat2_ext (by rw [hMB z 0 0, hMB00]; simp) (by rw [hMB z 0 1]; simp [p])
      (by rw [hMB z 1 0, hMB10]; simp) (by rw [hMB z 1 1, hMB11]; simp)
  have hT_split1 : ∀ z : ℂ, T z = singularFactor p Pe2 z * S₁ z := fun z ↦ by
    have hTunit : IsUnit (T z).det := by simp [hTdet z]
    have hp_unit : IsUnit (singularFactor p Pe2 z).det := by
      rw [((isEntireRealSL2_iff _).mp (isEntireRealSL2_singularFactor p hPe2)).2.1 z]
      exact isUnit_one
    calc T z = singularFactor p Pe2 z * singularFactor (-p) Pe2 z * T z := by
          rw [← singularFactor_inv p hPe2 z, Matrix.mul_nonsing_inv _ hp_unit, one_mul]
      _ = singularFactor p Pe2 z * (S₁ z * ((T z)⁻¹ * T z)) := by
          rw [← hB_eq z]; simp only [B, mul_assoc]
      _ = singularFactor p Pe2 z * S₁ z := by rw [Matrix.nonsing_inv_mul _ hTunit, mul_one]
  obtain ⟨q, f', hqf'_eq, hq0, hf'_val, hf'_head⟩ :
      ∃ (q : Polynomial ℝ) (f' : List (ℝ × Matrix (Fin 2) (Fin 2) ℝ)),
        (∀ z : ℂ, T z = singularFactor q Pe2 z * linearSingularProd f' z) ∧
        q.eval 0 = 0 ∧ IsReducedLinearSingularList f' ∧ ∀ r ∈ f'.head?, r.2 ≠ Pe2 := by
    obtain ⟨hpos₁, hchain₁⟩ := isReducedLinearSingularList_iff.mp hval₁
    cases factors₁ with
    | nil => exact ⟨p, [], hT_split1, hp0, isReducedLinearSingularList_nil, by simp⟩
    | cons r₁ rest =>
      by_cases hr₁ : r₁.2 = Pe2
      · refine ⟨p + Polynomial.C r₁.1 * Polynomial.X, rest, fun z ↦ ?_,
          by simp [hp0], isReducedLinearSingularList_iff.mpr ⟨fun s hs ↦
            hpos₁ s (List.mem_cons_of_mem r₁ hs), List.IsChain.tail hchain₁⟩, ?_⟩
        · rw [hT_split1 z, show S₁ z = linearSingularFactor r₁.1 r₁.2 z *
            linearSingularProd rest z from linearSingularProd_cons r₁ rest z, hr₁, ← mul_assoc,
            linearSingularFactor_eq_singularFactor, singularFactor_mul_same p _ hPe2]
        · cases rest with
          | nil => simp
          | cons r₂ _ => rintro _ ⟨rfl⟩; exact hr₁ ▸ (List.isChain_cons_cons.mp hchain₁).1.symm
      · exact ⟨p, r₁ :: rest, hT_split1, hp0, hval₁, by rintro _ ⟨rfl⟩; exact hr₁⟩
  let T_dual : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun z ↦ signMatrix * (T z)⁻¹ * signMatrix
  have hT_dual : IsTransferMatrixFun T_dual := isTransferMatrixFun_conjSign_inv hT
  have hT_dual_inv : ∀ z : ℂ, (T_dual z)⁻¹ = signMatrix * T z * signMatrix :=
    fun z ↦ conjSign_inv_inv (hTdet z)
  have hsq_Pe2 : ∀ z : ℂ, signMatrix * singularFactor q Pe2 z * signMatrix =
      Matrix.of ![![1, Polynomial.aeval z q], ![0, 1]] := fun z ↦ by
    rw [singularFactor_orthProjVec_e2]; apply mat2_ext <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  obtain ⟨M_fun, hH_chart, hM_slope0⟩ :
      ∃ M_fun : UpperHalfPlane → OnePoint ℂ,
        (∀ τ : UpperHalfPlane,
          moebiusAct (T_dual τ)⁻¹ (Complex.I : OnePoint ℂ) =
            ((OnePoint.affineChart (M_fun τ) + Polynomial.aeval (τ : ℂ) q : ℂ) : OnePoint ℂ)) ∧
        Tendsto (fun y : ℝ ↦ -Complex.I * OnePoint.affineChart (M_fun (imagAxis y)) / (y : ℂ))
          atTop (𝓝 (0 : ℂ)) := by
    cases f' with
    | nil =>
      refine ⟨fun _ ↦ (Complex.I : OnePoint ℂ), fun τ ↦ ?_,
        tendsto_inv_ofReal_atTop.congr fun y ↦ by simp [div_eq_mul_inv]⟩
      rw [hT_dual_inv τ, hqf'_eq τ, linearSingularProd_nil, mul_one, hsq_Pe2 τ, moebiusAct_coe]
      simp [projSphere_def]
    | cons r₁ rest =>
      obtain ⟨hf'_pos, _⟩ := isReducedLinearSingularList_iff.mp hf'_val
      obtain ⟨hr₁L, hr₁P⟩ := hf'_pos r₁ List.mem_cons_self
      let P1_tilde := signMatrixReal * r₁.2 * signMatrixReal
      have hP1_tilde : IsRankOneProj P1_tilde := isRankOneProj_conjSignReal hr₁P
      have hP1_tilde_ne : P1_tilde ≠ Pe2 := fun heq ↦ hf'_head r₁ rfl <| by
        have hPe2_fix : signMatrixReal * Pe2 * signMatrixReal = Pe2 := by
          apply mat2_ext <;> simp [Pe2, Matrix.mul_apply, Fin.sum_univ_two]
        calc r₁.2 = (signMatrixReal * signMatrixReal) * r₁.2 *
              (signMatrixReal * signMatrixReal) := by simp [signMatrixReal_sq]
          _ = signMatrixReal * P1_tilde * signMatrixReal := by simp only [P1_tilde, mul_assoc]
          _ = Pe2 := by rw [heq, hPe2_fix]
      obtain ⟨v_tilde, hv_tilde, hv_tilde_eq⟩ := isRankOneProj_iff_exists_orthProjVec.mp hP1_tilde
      have hv0_ne : v_tilde 0 ≠ 0 := fun hv0 ↦ by
        have hv1_ne : v_tilde 1 ≠ 0 := fun hv1 ↦
          hv_tilde (funext fun i ↦ by fin_cases i <;> assumption)
        have hvec : v_tilde = v_tilde 1 • ![0, 1] := by ext i; fin_cases i <;> simp [hv0]
        exact hP1_tilde_ne (by rw [hv_tilde_eq, hvec, orthProjVec_smul hv1_ne])
      let U_rest : ℂ → Matrix (Fin 2) (Fin 2) ℂ :=
        fun z ↦ signMatrix * (linearSingularProd rest z)⁻¹ * signMatrix
      have hU_rest_tm : IsTransferMatrixFun U_rest := isTransferMatrixFun_conjSign_inv
        (isTransferMatrixFun_linearSingularProd fun s hs ↦
          ⟨(hf'_pos s (List.mem_cons_of_mem r₁ hs)).1.le,
            (hf'_pos s (List.mem_cons_of_mem r₁ hs)).2⟩)
      have hrest_det : ∀ z : ℂ, (linearSingularProd rest z).det = 1 :=
        det_linearSingularProd (fun s hs ↦ (hf'_pos s (List.mem_cons_of_mem r₁ hs)).2)
      have hU_rest_inv : ∀ z : ℂ, (U_rest z)⁻¹ =
          signMatrix * linearSingularProd rest z * signMatrix :=
        fun z ↦ conjSign_inv_inv (hrest_det z)
      let G₀ : UpperHalfPlane → OnePoint ℂ :=
        fun τ ↦ moebiusAct (U_rest τ)⁻¹ (Complex.I : OnePoint ℂ)
      have hG₀_herg : IsHerglotz G₀ := by
        have hI : (Complex.I : OnePoint ℂ) ∈ closedUpperHalfSphere := by simp
        exact (isHerglotz_const hI).moebiusAct_transferMatrix_inv hU_rest_tm
      let M_fun : UpperHalfPlane → OnePoint ℂ :=
        fun τ ↦ moebiusAct (linearSingularFactor (-r₁.1) P1_tilde τ) (G₀ τ)
      have hM_herg : IsHerglotz M_fun := by
        simpa only [M_fun, ← linearSingularFactor_inv r₁.1 hP1_tilde] using
          hG₀_herg.moebiusAct_transferMatrix_inv
            ((isTransferMatrixFun_linearSingularFactor_iff hP1_tilde).mpr hr₁L.le)
      let c₀ : ℂ := ((-v_tilde 1 / v_tilde 0 : ℝ) : ℂ)
      have hM_lim : Tendsto (fun y : ℝ ↦ M_fun (imagAxis y)) atTop (𝓝 (c₀ : OnePoint ℂ)) := by
        have hlim := hG₀_herg.tendsto_linearSingularFactor_neg_act_imagAxis hr₁L hv_tilde
        have hproj : projSphere (Complex.ofReal ∘ (symplecticJReal *ᵥ v_tilde)) =
            (c₀ : OnePoint ℂ) := by simp [projSphere_def, hv0_ne, c₀]
        simpa only [M_fun, hv_tilde_eq, hproj] using hlim
      have hM_fin : ∀ τ : UpperHalfPlane, M_fun τ ≠ ∞ :=
        hM_herg.ne_infty_of_not_const_infty fun hall ↦
          OnePoint.coe_ne_infty c₀ (tendsto_nhds_unique hM_lim (by simp [hall]))
      refine ⟨M_fun, fun τ ↦ ?_, ?_⟩
      · have hmat : (T_dual τ)⁻¹ =
            Matrix.of ![![1, Polynomial.aeval (τ : ℂ) q], ![0, 1]] *
              linearSingularFactor (-r₁.1) P1_tilde τ * (U_rest τ)⁻¹ := by
          rw [hT_dual_inv τ, hqf'_eq τ, linearSingularProd_cons, ← hsq_Pe2 τ,
            ← signMatrix_mul_linearSingularFactor_mul_signMatrix r₁.1 r₁.2 τ, hU_rest_inv τ]
          calc signMatrix * (singularFactor q Pe2 τ *
                (linearSingularFactor r₁.1 r₁.2 τ * linearSingularProd rest τ)) * signMatrix
              = signMatrix * singularFactor q Pe2 τ * (signMatrix * signMatrix) *
                  linearSingularFactor r₁.1 r₁.2 τ * (signMatrix * signMatrix) *
                  linearSingularProd rest τ * signMatrix := by
                simp only [signMatrix_sq, mul_one, mul_assoc]
            _ = (signMatrix * singularFactor q Pe2 τ * signMatrix) *
                  (signMatrix * linearSingularFactor r₁.1 r₁.2 τ * signMatrix) *
                  (signMatrix * linearSingularProd rest τ * signMatrix) := by
                simp only [mul_assoc]
        have hd1 : (Matrix.of ![![1, Polynomial.aeval (τ : ℂ) q], ![0, 1]]).det ≠ 0 := by
          simp [Matrix.det_fin_two]
        have hd2 : (linearSingularFactor (-r₁.1) P1_tilde τ).det ≠ 0 := by
          simp [det_linearSingularFactor (-r₁.1) hP1_tilde τ]
        have hd3 : (U_rest τ)⁻¹.det ≠ 0 := by
          rw [hU_rest_inv τ]; simp [Matrix.det_mul, hrest_det τ]
        rw [hmat, moebiusAct_mul (by rw [Matrix.det_mul]; exact mul_ne_zero hd1 hd2) hd3,
          moebiusAct_mul hd1 hd2]
        change moebiusAct (Matrix.of ![![1, Polynomial.aeval (τ : ℂ) q], ![0, 1]]) (M_fun τ) = _
        obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.mp (hM_fin τ)
        rw [← hw, OnePoint.affineChart_coe, moebiusAct_coe]; simp [projSphere_def]
      · have hsrc : (c₀ : OnePoint ℂ) ∈ OnePoint.affineChart.source := by
          rw [OnePoint.affineChart_source]; exact OnePoint.coe_ne_infty c₀
        have hchart_lim : Tendsto
            (fun y : ℝ ↦ OnePoint.affineChart (M_fun (imagAxis y))) atTop (𝓝 c₀) := by
          have h := (OnePoint.affineChart.continuousAt hsrc).tendsto.comp hM_lim
          rwa [OnePoint.affineChart_coe] at h
        have hprod := ((tendsto_const_nhds (x := -Complex.I)).mul hchart_lim).mul
          tendsto_inv_ofReal_atTop
        rw [mul_zero] at hprod
        exact hprod.congr fun y ↦ (div_eq_mul_inv _ _).symm
  let H_fun : UpperHalfPlane → OnePoint ℂ :=
    fun τ ↦ moebiusAct (T_dual τ)⁻¹ (Complex.I : OnePoint ℂ)
  have hH_herg : IsHerglotz H_fun := by
    have hI : (Complex.I : OnePoint ℂ) ∈ closedUpperHalfSphere := by simp
    exact (isHerglotz_const hI).moebiusAct_transferMatrix_inv hT_dual
  have hH_not_inf : ¬ ∀ τ : UpperHalfPlane, H_fun τ = ∞ := fun hall ↦
    OnePoint.coe_ne_infty _ ((hH_chart UpperHalfPlane.I).symm.trans (hall UpperHalfPlane.I))
  obtain ⟨bH, hbH_nonneg, hH_slope, _⟩ := hH_herg.exists_tendsto_slope_imagAxis hH_not_inf
  have hq_slope : Tendsto
      (fun y : ℝ ↦ Polynomial.aeval ((y : ℂ) * Complex.I) q / ((y : ℂ) * Complex.I))
      atTop (𝓝 (bH : ℂ)) := by
    have hdiff := hH_slope.sub hM_slope0; rw [sub_zero] at hdiff
    refine hdiff.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun y hy ↦ ?_)
    dsimp only [H_fun]
    rw [hH_chart (imagAxis y), OnePoint.affineChart_coe, coe_imagAxis_of_pos hy,
      div_eq_mul_inv _ ((y : ℂ) * Complex.I),
      show ((y : ℂ) * Complex.I)⁻¹ = -Complex.I / (y : ℂ) by
        rw [mul_inv, Complex.inv_I, div_eq_mul_inv, mul_comm]]
    ring
  have hq_deg_le : q.natDegree ≤ 1 := by
    by_contra! hgt
    have hlim_m := tendsto_aeval_imagAxis_div_pow q le_rfl
    have hinv : Tendsto (fun y : ℝ ↦ (((y : ℂ) * Complex.I)⁻¹) ^ (q.natDegree - 1))
        atTop (𝓝 0) := by
      simpa [zero_pow (by omega : q.natDegree - 1 ≠ 0)] using
        tendsto_inv_imagAxis_atTop.pow (q.natDegree - 1)
    have hzero_lim := hq_slope.mul hinv; rw [mul_zero] at hzero_lim
    have hzero_lim' : Tendsto
        (fun y : ℝ ↦
          Polynomial.aeval ((y : ℂ) * Complex.I) q / ((y : ℂ) * Complex.I) ^ q.natDegree)
        atTop (𝓝 (0 : ℂ)) := by
      refine hzero_lim.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun y hy ↦ ?_)
      have hz := mul_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne') Complex.I_ne_zero
      have hsplit : ((y : ℂ) * Complex.I) ^ q.natDegree =
          ((y : ℂ) * Complex.I) * ((y : ℂ) * Complex.I) ^ (q.natDegree - 1) := by
        conv_lhs => rw [show q.natDegree = 1 + (q.natDegree - 1) by omega]
        rw [pow_add, pow_one]
      dsimp only; rw [hsplit, inv_pow]; field_simp [hz, pow_ne_zero _ hz]
    exact Polynomial.leadingCoeff_ne_zero.mpr (fun h0 ↦ by simp [h0] at hgt)
      (Complex.ofReal_eq_zero.mp (tendsto_nhds_unique hlim_m hzero_lim'))
  have hq_form : q = Polynomial.C bH * Polynomial.X := by
    have hlim1 := tendsto_aeval_imagAxis_div_pow q hq_deg_le
    simp only [pow_one] at hlim1
    have hq1_eq : q.coeff 1 = bH :=
      Complex.ofReal_injective (tendsto_nhds_unique hlim1 hq_slope)
    ext k; rcases k with _ | _ | k
    · simp [Polynomial.coeff_zero_eq_eval_zero, hq0]
    · simp [hq1_eq]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hq_deg_le.trans_lt (by omega))]; simp
  rcases eq_or_lt_of_le hbH_nonneg with rfl | hbH_pos
  · exact ⟨f', hf'_val, funext fun z ↦ by rw [hqf'_eq z, hq_form]; simp [singularFactor_def]⟩
  · refine ⟨(bH, Pe2) :: f', isReducedLinearSingularList_iff.mpr ⟨?_, ?_⟩, funext fun z ↦ ?_⟩
    · obtain ⟨hf'_pos, _⟩ := isReducedLinearSingularList_iff.mp hf'_val
      intro s hs; rcases List.mem_cons.mp hs with rfl | hs'
      · exact ⟨hbH_pos, hPe2⟩
      · exact hf'_pos s hs'
    · obtain ⟨_, hf'_chain⟩ := isReducedLinearSingularList_iff.mp hf'_val
      refine List.IsChain.cons hf'_chain ?_
      cases f' with
      | nil => simp
      | cons r₁ _ =>
        simp only [List.map_cons, List.head?_cons, Option.mem_def, Option.some.injEq]
        rintro _ rfl; exact (hf'_head r₁ rfl).symm
    · rw [hqf'_eq z, hq_form, ← linearSingularFactor_eq_singularFactor, linearSingularProd_cons]

private lemma ofReal_comp_symplecticJReal_mulVec_ne_zero {v : Fin 2 → ℝ} (hv : v ≠ 0) :
    (Complex.ofReal ∘ (symplecticJReal *ᵥ v)) ≠ 0 :=
  fun h0 ↦ hv <| funext fun i ↦ by
    fin_cases i
    · simpa using Complex.ofReal_eq_zero.mp (congrFun h0 1)
    · have h := Complex.ofReal_eq_zero.mp (congrFun h0 0); simpa using h

private lemma orthProjVec_eq_of_projSphere_symplecticJReal_eq {v₁ v₂ : Fin 2 → ℝ}
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0)
    (hproj : projSphere (Complex.ofReal ∘ (symplecticJReal *ᵥ v₁)) =
      projSphere (Complex.ofReal ∘ (symplecticJReal *ᵥ v₂))) :
    orthProjVec v₁ = orthProjVec v₂ := by
  let w₂ := symplecticJReal *ᵥ v₂
  obtain ⟨c, hc_ne, hc_eq⟩ := (projSphere_eq_projSphere_iff
    (ofReal_comp_symplecticJReal_mulVec_ne_zero hv₁)
    (ofReal_comp_symplecticJReal_mulVec_ne_zero hv₂)).mp hproj
  have hc_im : c.im = 0 := by
    by_cases hw₂0 : w₂ 0 = 0
    · have hw₂1 : w₂ 1 ≠ 0 := fun h1 ↦ ofReal_comp_symplecticJReal_mulVec_ne_zero hv₂ <|
        funext fun i ↦ by
          fin_cases i
          · exact Complex.ofReal_eq_zero.mpr hw₂0
          · exact Complex.ofReal_eq_zero.mpr h1
      have h1 := congrArg Complex.im (congrFun hc_eq 1)
      simp only [Function.comp_apply, Complex.ofReal_im, Complex.ofReal_re, Pi.smul_apply,
        smul_eq_mul, Complex.mul_im, mul_zero, zero_add] at h1
      exact (mul_eq_zero.mp h1.symm).resolve_right hw₂1
    · have h0 := congrArg Complex.im (congrFun hc_eq 0)
      simp only [Function.comp_apply, Complex.ofReal_im, Complex.ofReal_re, Pi.smul_apply,
        smul_eq_mul, Complex.mul_im, mul_zero, zero_add] at h0
      exact (mul_eq_zero.mp h0.symm).resolve_right hw₂0
  have hcr_ne : c.re ≠ 0 := fun hr0 ↦ hc_ne (Complex.ext hr0 hc_im)
  have hv_smul : v₁ = c.re • v₂ := by
    ext i
    have h0 := congrArg Complex.re (congrFun hc_eq 0)
    have h1 := congrArg Complex.re (congrFun hc_eq 1)
    simp only [Function.comp_apply, Complex.ofReal_re, Pi.smul_apply, smul_eq_mul,
      Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero,
      symplecticJReal_mulVec_zero, symplecticJReal_mulVec_one] at h0 h1
    fin_cases i
    · simpa using h1
    · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul]; linarith
  rw [hv_smul, orthProjVec_smul hcr_ne]

private lemma isReducedLinearSingularList_snoc_inv {init : List (ℝ × Matrix (Fin 2) (Fin 2) ℝ)}
    {q : ℝ × Matrix (Fin 2) (Fin 2) ℝ} (h : IsReducedLinearSingularList (init ++ [q])) :
    IsReducedLinearSingularList init ∧ 0 < q.1 ∧ IsRankOneProj q.2 ∧
      ∀ r ∈ init.getLast?, r.2 ≠ q.2 := by
  obtain ⟨hpos, hchain⟩ := isReducedLinearSingularList_iff.mp h
  rw [List.map_append, List.map_singleton, List.isChain_append] at hchain
  exact ⟨isReducedLinearSingularList_iff.mpr ⟨fun s hs ↦ hpos s (List.mem_append_left _ hs),
    hchain.1⟩, (hpos q (by simp)).1, (hpos q (by simp)).2,
    fun r hr ↦ hchain.2.2 r.2 (by rw [List.getLast?_map, hr]; rfl) q.2 (by simp)⟩

private lemma tendsto_linearSingularProd_snoc_inv_I {init : List (ℝ × Matrix (Fin 2) (Fin 2) ℝ)}
    (hinit : ∀ s ∈ init, 0 ≤ s.1 ∧ IsRankOneProj s.2) {L : ℝ} (hL : 0 < L)
    {v : Fin 2 → ℝ} (hv : v ≠ 0) :
    Tendsto (fun y : ℝ ↦
        moebiusAct (linearSingularProd (init ++ [(L, orthProjVec v)]) (imagAxis y))⁻¹
          (Complex.I : OnePoint ℂ))
      atTop (𝓝 (projSphere (Complex.ofReal ∘ (symplecticJReal *ᵥ v)))) := by
  have hG_herg : IsHerglotz (fun τ : UpperHalfPlane ↦
      moebiusAct (linearSingularProd init τ)⁻¹ (Complex.I : OnePoint ℂ)) := by
    have hI : (Complex.I : OnePoint ℂ) ∈ closedUpperHalfSphere := by simp
    exact (isHerglotz_const hI).moebiusAct_transferMatrix_inv
      (isTransferMatrixFun_linearSingularProd hinit)
  refine (hG_herg.tendsto_linearSingularFactor_neg_act_imagAxis hL hv).congr fun y ↦ ?_
  have hPv : IsRankOneProj (orthProjVec v) := isRankOneProj_orthProjVec hv
  have hd_init := det_linearSingularProd (fun s hs ↦ (hinit s hs).2) (imagAxis y)
  have hd_neg := det_linearSingularFactor (-L) hPv (imagAxis y)
  rw [linearSingularProd_append, linearSingularProd_singleton, Matrix.mul_inv_rev,
    linearSingularFactor_inv L hPv, moebiusAct_mul (by simp [hd_neg]) (by simp [hd_init])]

private lemma false_of_linearSingularProd_nil_eq_snoc
    {init : List (ℝ × Matrix (Fin 2) (Fin 2) ℝ)} {q : ℝ × Matrix (Fin 2) (Fin 2) ℝ}
    (hinit : ∀ s ∈ init, 0 ≤ s.1 ∧ IsRankOneProj s.2) (hL : 0 < q.1) (hP : IsRankOneProj q.2)
    (heq : linearSingularProd [] = linearSingularProd (init ++ [q])) : False := by
  obtain ⟨v, hv, hPv⟩ := isRankOneProj_iff_exists_orthProjVec.mp hP
  have hlimR := tendsto_linearSingularProd_snoc_inv_I hinit hL hv
  rw [show (q.1, orthProjVec v) = q from Prod.ext rfl hPv.symm, ← heq] at hlimR
  have hlimL : Tendsto (fun y : ℝ ↦
        moebiusAct (linearSingularProd [] (imagAxis y))⁻¹ (Complex.I : OnePoint ℂ))
      atTop (𝓝 (Complex.I : OnePoint ℂ)) := by simp [projSphere_def]
  exact disjoint_openUpperHalfSphere_extendedReals.ne_of_mem
    (by simp : (Complex.I : OnePoint ℂ) ∈ openUpperHalfSphere)
    (projSphere_ofReal_mem_extendedReals _) (tendsto_nhds_unique hlimL hlimR)

private lemma not_lt_last_of_reduced_snoc_eq {init₁ init₂ : List (ℝ × Matrix (Fin 2) (Fin 2) ℝ)}
    {q₁ q₂ : ℝ × Matrix (Fin 2) (Fin 2) ℝ} (hf₁ : IsReducedLinearSingularList (init₁ ++ [q₁]))
    (hf₂ : IsReducedLinearSingularList (init₂ ++ [q₂])) (hP_eq : q₁.2 = q₂.2)
    (heq : linearSingularProd (init₁ ++ [q₁]) = linearSingularProd (init₂ ++ [q₂])) :
    ¬ q₁.1 < q₂.1 := by
  intro hlt
  obtain ⟨hinit₁, _, hP₁, hlast₁⟩ := isReducedLinearSingularList_snoc_inv hf₁
  obtain ⟨hinit₂, _, _, _⟩ := isReducedLinearSingularList_snoc_inv hf₂
  obtain ⟨hpos₂, _⟩ := isReducedLinearSingularList_iff.mp hinit₂
  have hsub_eq : linearSingularProd init₁ =
      linearSingularProd (init₂ ++ [(q₂.1 - q₁.1, q₁.2)]) := funext fun z ↦ by
    calc linearSingularProd init₁ z
        = linearSingularProd (init₁ ++ [q₁]) z * linearSingularFactor (-q₁.1) q₁.2 z := by
          rw [linearSingularProd_append, linearSingularProd_singleton, mul_assoc,
            linearSingularFactor_mul_same _ _ hP₁, add_neg_cancel]; simp [linearSingularFactor_def]
      _ = linearSingularProd (init₂ ++ [(q₂.1 - q₁.1, q₁.2)]) z := by
          rw [congrFun heq z, linearSingularProd_append, linearSingularProd_singleton, ← hP_eq,
            mul_assoc, linearSingularFactor_mul_same _ _ hP₁, ← sub_eq_add_neg,
            linearSingularProd_append, linearSingularProd_singleton]
  induction init₁ using List.reverseRecOn with
  | nil =>
    exact false_of_linearSingularProd_nil_eq_snoc (q := (q₂.1 - q₁.1, q₁.2))
      (fun s hs ↦ ⟨(hpos₂ s hs).1.le, (hpos₂ s hs).2⟩) (sub_pos.mpr hlt) hP₁ hsub_eq
  | append_singleton pre₁ r₁ _ =>
    obtain ⟨hpre₁, hr₁L, hr₁P, _⟩ := isReducedLinearSingularList_snoc_inv hinit₁
    obtain ⟨u₁, hu₁, hPu₁⟩ := isRankOneProj_iff_exists_orthProjVec.mp hr₁P
    obtain ⟨v₁, hv₁, hPv₁⟩ := isRankOneProj_iff_exists_orthProjVec.mp hP₁
    obtain ⟨hpre_pos, _⟩ := isReducedLinearSingularList_iff.mp hpre₁
    have hlim_pre := tendsto_linearSingularProd_snoc_inv_I
      (fun s hs ↦ ⟨(hpre_pos s hs).1.le, (hpre_pos s hs).2⟩) hr₁L hu₁
    have hlim_rem := tendsto_linearSingularProd_snoc_inv_I
      (fun s hs ↦ ⟨(hpos₂ s hs).1.le, (hpos₂ s hs).2⟩) (sub_pos.mpr hlt) hv₁
    rw [show (r₁.1, orthProjVec u₁) = r₁ from Prod.ext rfl hPu₁.symm] at hlim_pre
    rw [← hPv₁, ← hsub_eq] at hlim_rem
    exact hlast₁ r₁ (by simp) (by
      rw [hPu₁, hPv₁]
      exact orthProjVec_eq_of_projSphere_symplecticJReal_eq hu₁ hv₁
        (tendsto_nhds_unique hlim_pre hlim_rem))

/-- Uniqueness of the reduced linear singular-factor representation: two reduced factor lists
with the same product `linearSingularProd` are equal. -/
theorem eq_of_isReducedLinearSingularList_of_linearSingularProd_eq :
    ∀ {f₁ f₂ : List (ℝ × Matrix (Fin 2) (Fin 2) ℝ)},
      IsReducedLinearSingularList f₁ → IsReducedLinearSingularList f₂ →
      linearSingularProd f₁ = linearSingularProd f₂ → f₁ = f₂ := by
  intro f₁; induction f₁ using List.reverseRecOn with
  | nil =>
    intro f₂ _ hf₂ heq; induction f₂ using List.reverseRecOn with
    | nil => rfl
    | append_singleton init₂ q₂ _ =>
      obtain ⟨hinit₂, hL₂, hP₂, _⟩ := isReducedLinearSingularList_snoc_inv hf₂
      obtain ⟨hpos₂, _⟩ := isReducedLinearSingularList_iff.mp hinit₂
      exact (false_of_linearSingularProd_nil_eq_snoc
        (fun s hs ↦ ⟨(hpos₂ s hs).1.le, (hpos₂ s hs).2⟩) hL₂ hP₂ heq).elim
  | append_singleton init₁ q₁ ih =>
    intro f₂ hf₁ hf₂ heq
    obtain ⟨hinit₁, hL₁, hP₁, _⟩ := isReducedLinearSingularList_snoc_inv hf₁
    obtain ⟨hpos₁, _⟩ := isReducedLinearSingularList_iff.mp hinit₁
    induction f₂ using List.reverseRecOn with
    | nil =>
      exact (false_of_linearSingularProd_nil_eq_snoc
        (fun s hs ↦ ⟨(hpos₁ s hs).1.le, (hpos₁ s hs).2⟩) hL₁ hP₁ heq.symm).elim
    | append_singleton init₂ q₂ _ =>
      obtain ⟨hinit₂, hL₂, hP₂, _⟩ := isReducedLinearSingularList_snoc_inv hf₂
      obtain ⟨v₁, hv₁, hPv₁⟩ := isRankOneProj_iff_exists_orthProjVec.mp hP₁
      obtain ⟨v₂, hv₂, hPv₂⟩ := isRankOneProj_iff_exists_orthProjVec.mp hP₂
      obtain ⟨hpos₂, _⟩ := isReducedLinearSingularList_iff.mp hinit₂
      have hlim₁ := tendsto_linearSingularProd_snoc_inv_I
        (fun s hs ↦ ⟨(hpos₁ s hs).1.le, (hpos₁ s hs).2⟩) hL₁ hv₁
      have hlim₂ := tendsto_linearSingularProd_snoc_inv_I
        (fun s hs ↦ ⟨(hpos₂ s hs).1.le, (hpos₂ s hs).2⟩) hL₂ hv₂
      rw [show (q₁.1, orthProjVec v₁) = q₁ from Prod.ext rfl hPv₁.symm, heq] at hlim₁
      rw [show (q₂.1, orthProjVec v₂) = q₂ from Prod.ext rfl hPv₂.symm] at hlim₂
      have hP_eq : q₁.2 = q₂.2 := by
        rw [hPv₁, hPv₂]
        exact orthProjVec_eq_of_projSphere_symplecticJReal_eq hv₁ hv₂
          (tendsto_nhds_unique hlim₁ hlim₂)
      have hL_eq : q₁.1 = q₂.1 := le_antisymm
        (not_lt.mp (not_lt_last_of_reduced_snoc_eq hf₂ hf₁ hP_eq.symm heq.symm))
        (not_lt.mp (not_lt_last_of_reduced_snoc_eq hf₁ hf₂ hP_eq heq))
      have hq_eq : q₁ = q₂ := Prod.ext hL_eq hP_eq; subst hq_eq
      have hinit_eq : linearSingularProd init₁ = linearSingularProd init₂ := funext fun z ↦ by
        calc linearSingularProd init₁ z
            = linearSingularProd (init₁ ++ [q₁]) z * linearSingularFactor (-q₁.1) q₁.2 z := by
              rw [linearSingularProd_append, linearSingularProd_singleton, mul_assoc,
                linearSingularFactor_mul_same _ _ hP₁, add_neg_cancel]
              simp [linearSingularFactor_def]
          _ = linearSingularProd init₂ z := by
              rw [congrFun heq z, linearSingularProd_append, linearSingularProd_singleton,
                mul_assoc, linearSingularFactor_mul_same _ _ hP₁, add_neg_cancel]
              simp [linearSingularFactor_def]
      rw [ih hinit₁ hinit₂ hinit_eq]

/-- Every polynomial transfer matrix admits a **unique** reduced linear singular-factor list. -/
theorem existsUnique_isReducedLinearSingularList_of_isTransferMatrixFun_poly
    {T : ℂ → Matrix (Fin 2) (Fin 2) ℂ} (hT : IsTransferMatrixFun T) (hP : HasRealPolyEntries T) :
    ∃! factors : List (ℝ × Matrix (Fin 2) (Fin 2) ℝ),
      IsReducedLinearSingularList factors ∧ T = linearSingularProd factors := by
  obtain ⟨factors, hval, rfl⟩ := (isTransferMatrixFun_and_hasRealPolyEntries_iff T).mp ⟨hT, hP⟩
  exact ⟨factors, ⟨hval, rfl⟩, fun f' ⟨hval', hf'⟩ ↦
    eq_of_isReducedLinearSingularList_of_linearSingularProd_eq hval' hval hf'.symm⟩

/-! ### Polynomial transfer-matrix comparability and singular-interval constancy -/

private lemma linearSingularProd_snoc_mul_snoc_inv
    (init₁ init₂ : List (ℝ × Matrix (Fin 2) (Fin 2) ℝ))
    (L₁ L₂ : ℝ) {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : IsRankOneProj P) (z : ℂ) :
    linearSingularProd (init₁ ++ [(L₁, P)]) z * (linearSingularProd (init₂ ++ [(L₂, P)]) z)⁻¹ =
      linearSingularProd init₁ z * linearSingularFactor (L₁ - L₂) P z *
        (linearSingularProd init₂ z)⁻¹ := by
  rw [linearSingularProd_append, linearSingularProd_singleton,
    linearSingularProd_append, linearSingularProd_singleton,
    Matrix.mul_inv_rev, linearSingularFactor_inv L₂ hP]
  calc linearSingularProd init₁ z * linearSingularFactor L₁ P z *
        (linearSingularFactor (-L₂) P z * (linearSingularProd init₂ z)⁻¹)
      = linearSingularProd init₁ z *
          (linearSingularFactor L₁ P z * linearSingularFactor (-L₂) P z) *
          (linearSingularProd init₂ z)⁻¹ := by simp only [mul_assoc]
    _ = linearSingularProd init₁ z * linearSingularFactor (L₁ - L₂) P z *
          (linearSingularProd init₂ z)⁻¹ := by
        rw [linearSingularFactor_mul_same _ _ hP, sub_eq_add_neg]

private lemma comparability_snoc_lt_eqs
    (init₁ init₂ : List (ℝ × Matrix (Fin 2) (Fin 2) ℝ))
    {L₁ L₂ : ℝ} {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : IsRankOneProj P) (hlt : L₁ < L₂)
    (hinit₂ : ∀ s ∈ init₂, 0 < s.1 ∧ IsRankOneProj s.2) :
    (∀ s ∈ init₂ ++ [(L₂ - L₁, P)], 0 < s.1 ∧ IsRankOneProj s.2) ∧
    (∀ z : ℂ, linearSingularProd (init₁ ++ [(L₁, P)]) z *
      (linearSingularProd (init₂ ++ [(L₂, P)]) z)⁻¹ =
      linearSingularProd init₁ z * (linearSingularProd (init₂ ++ [(L₂ - L₁, P)]) z)⁻¹) ∧
    (∀ z : ℂ, linearSingularProd (init₂ ++ [(L₂, P)]) z *
      (linearSingularProd (init₁ ++ [(L₁, P)]) z)⁻¹ =
      linearSingularProd (init₂ ++ [(L₂ - L₁, P)]) z * (linearSingularProd init₁ z)⁻¹) := by
  refine ⟨fun s hs ↦ ?_, fun z ↦ ?_, fun z ↦ ?_⟩
  · rcases List.mem_append.mp hs with hs0 | hs1
    · exact hinit₂ s hs0
    · rw [List.mem_singleton] at hs1; subst hs1; exact ⟨sub_pos.mpr hlt, hP⟩
  · rw [linearSingularProd_snoc_mul_snoc_inv _ _ _ _ hP, linearSingularProd_append,
      linearSingularProd_singleton, Matrix.mul_inv_rev, linearSingularFactor_inv (L₂ - L₁) hP,
      show L₁ - L₂ = -(L₂ - L₁) by ring, mul_assoc]
  · rw [linearSingularProd_snoc_mul_snoc_inv _ _ _ _ hP, linearSingularProd_append,
      linearSingularProd_singleton]

private lemma linearSingularProd_snoc_mul_snoc_inv_same
    (init₁ init₂ : List (ℝ × Matrix (Fin 2) (Fin 2) ℝ))
    (L : ℝ) {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : IsRankOneProj P) (z : ℂ) :
    linearSingularProd (init₁ ++ [(L, P)]) z * (linearSingularProd (init₂ ++ [(L, P)]) z)⁻¹ =
      linearSingularProd init₁ z * (linearSingularProd init₂ z)⁻¹ := by
  rw [linearSingularProd_snoc_mul_snoc_inv _ _ _ _ hP, sub_self]
  simp [linearSingularFactor_def]

private theorem linearSingularProd_comparability_aux :
    ∀ (n : ℕ) {f₁ f₂ : List (ℝ × Matrix (Fin 2) (Fin 2) ℝ)},
      f₁.length + f₂.length ≤ n →
      (∀ q ∈ f₁, 0 < q.1 ∧ IsRankOneProj q.2) → (∀ q ∈ f₂, 0 < q.1 ∧ IsRankOneProj q.2) →
      ∀ {F G : UpperHalfPlane → OnePoint ℂ}, IsHerglotz F → IsHerglotz G →
      (∀ τ : UpperHalfPlane,
        moebiusAct (linearSingularProd f₁ τ * (linearSingularProd f₂ τ)⁻¹) (F τ) = G τ) →
      IsTransferMatrixFun (fun z ↦ linearSingularProd f₁ z * (linearSingularProd f₂ z)⁻¹) ∨
        IsTransferMatrixFun (fun z ↦ linearSingularProd f₂ z * (linearSingularProd f₁ z)⁻¹)
  | n, f₁, f₂, hlen, hf₁, hf₂, F, G, hF, hG, hFG => by
    induction f₁ using List.reverseRecOn with
    | nil =>
      exact Or.inr (by simpa only [linearSingularProd_nil, inv_one, mul_one] using
        isTransferMatrixFun_linearSingularProd (fun q hq ↦ ⟨(hf₂ q hq).1.le, (hf₂ q hq).2⟩))
    | append_singleton init₁ q₁ _ =>
      induction f₂ using List.reverseRecOn with
      | nil =>
        exact Or.inl (by simpa only [linearSingularProd_nil, inv_one, mul_one] using
          isTransferMatrixFun_linearSingularProd (fun q hq ↦ ⟨(hf₁ q hq).1.le, (hf₁ q hq).2⟩))
      | append_singleton init₂ q₂ _ =>
        cases n with
        | zero => simp at hlen
        | succ m =>
          have hinit₁ : ∀ s ∈ init₁, 0 < s.1 ∧ IsRankOneProj s.2 :=
            fun s hs ↦ hf₁ s (List.mem_append_left _ hs)
          have hinit₂ : ∀ s ∈ init₂, 0 < s.1 ∧ IsRankOneProj s.2 :=
            fun s hs ↦ hf₂ s (List.mem_append_left _ hs)
          obtain ⟨hq₁L, hq₁P⟩ := hf₁ q₁ (by simp)
          obtain ⟨hq₂L, hq₂P⟩ := hf₂ q₂ (by simp)
          obtain ⟨v₁, hv₁, hPv₁⟩ := isRankOneProj_iff_exists_orthProjVec.mp hq₁P
          obtain ⟨v₂, hv₂, hPv₂⟩ := isRankOneProj_iff_exists_orthProjVec.mp hq₂P
          let G₀ : UpperHalfPlane → OnePoint ℂ :=
            fun τ ↦ moebiusAct (linearSingularProd init₁ τ)⁻¹ (G τ)
          let F₀ : UpperHalfPlane → OnePoint ℂ :=
            fun τ ↦ moebiusAct (linearSingularProd init₂ τ)⁻¹ (F τ)
          have hG₀ : IsHerglotz G₀ := hG.moebiusAct_transferMatrix_inv
            (isTransferMatrixFun_linearSingularProd fun s hs ↦
              ⟨(hinit₁ s hs).1.le, (hinit₁ s hs).2⟩)
          have hF₀ : IsHerglotz F₀ := hF.moebiusAct_transferMatrix_inv
            (isTransferMatrixFun_linearSingularProd fun s hs ↦
              ⟨(hinit₂ s hs).1.le, (hinit₂ s hs).2⟩)
          have hpeel_act : ∀ τ : UpperHalfPlane,
              moebiusAct (linearSingularFactor (-q₂.1) q₂.2 τ) (F₀ τ) =
                moebiusAct (linearSingularFactor (-q₁.1) q₁.2 τ) (G₀ τ) := fun τ ↦ by
            have hd_f₁ := det_linearSingularProd (fun s hs ↦ (hf₁ s hs).2) τ
            have hd_f₂ := det_linearSingularProd (fun s hs ↦ (hf₂ s hs).2) τ
            have hd_i₁ := det_linearSingularProd (fun s hs ↦ (hinit₁ s hs).2) τ
            have hd_i₂ := det_linearSingularProd (fun s hs ↦ (hinit₂ s hs).2) τ
            have hd_q₁ := det_linearSingularFactor (-q₁.1) hq₁P τ
            have hd_q₂ := det_linearSingularFactor (-q₂.1) hq₂P τ
            have hact := congrArg (moebiusAct (linearSingularProd (init₁ ++ [q₁]) τ)⁻¹) (hFG τ)
            rw [moebiusAct_mul (by simp [hd_f₁]) (by simp [hd_f₂]),
              moebiusAct_inv_moebiusAct (by simp [hd_f₁]),
              linearSingularProd_append, linearSingularProd_singleton,
              linearSingularProd_append, linearSingularProd_singleton,
              Matrix.mul_inv_rev, Matrix.mul_inv_rev,
              linearSingularFactor_inv _ hq₁P, linearSingularFactor_inv _ hq₂P,
              moebiusAct_mul (by simp [hd_q₂]) (by simp [hd_i₂]),
              moebiusAct_mul (by simp [hd_q₁]) (by simp [hd_i₁])] at hact
            exact hact
          have hP_eq : q₁.2 = q₂.2 := by
            have hlim₁ := hG₀.tendsto_linearSingularFactor_neg_act_imagAxis hq₁L hv₁
            have hlim₂ := hF₀.tendsto_linearSingularFactor_neg_act_imagAxis hq₂L hv₂
            rw [← hPv₁] at hlim₁
            rw [← hPv₂, show (fun y : ℝ ↦
                moebiusAct (linearSingularFactor (-q₂.1) q₂.2 (imagAxis y)) (F₀ (imagAxis y))) =
              fun y : ℝ ↦
                moebiusAct (linearSingularFactor (-q₁.1) q₁.2 (imagAxis y)) (G₀ (imagAxis y)) from
              funext fun y ↦ hpeel_act (imagAxis y)] at hlim₂
            rw [hPv₁, hPv₂]
            exact orthProjVec_eq_of_projSphere_symplecticJReal_eq hv₁ hv₂
              (tendsto_nhds_unique hlim₁ hlim₂)
          rcases q₁ with ⟨L₁, P⟩; rcases q₂ with ⟨L₂, P₂⟩
          dsimp only at hP_eq hq₁L hq₁P hq₂L hq₂P hpeel_act; subst hP_eq
          rcases lt_trichotomy L₁ L₂ with hlt | rfl | hgt
          · obtain ⟨hf₂', hq₁, hq₂⟩ := comparability_snoc_lt_eqs init₁ init₂ hq₁P hlt hinit₂
            have hlen' : init₁.length + (init₂ ++ [(L₂ - L₁, P)]).length ≤ m := by
              simp only [List.length_append, List.length_singleton] at hlen ⊢; omega
            simpa only [hq₁, hq₂] using linearSingularProd_comparability_aux m hlen' hinit₁ hf₂'
              hF hG fun τ ↦ by rw [← hq₁ τ]; exact hFG τ
          · have hq₁ := linearSingularProd_snoc_mul_snoc_inv_same init₁ init₂ L₁ hq₁P
            have hq₂ := linearSingularProd_snoc_mul_snoc_inv_same init₂ init₁ L₁ hq₁P
            have hlen' : init₁.length + init₂.length ≤ m := by
              simp only [List.length_append, List.length_singleton] at hlen; omega
            simpa only [hq₁, hq₂] using linearSingularProd_comparability_aux m hlen' hinit₁ hinit₂
              hF hG fun τ ↦ by rw [← hq₁ τ]; exact hFG τ
          · obtain ⟨hf₁', hq₂, hq₁⟩ := comparability_snoc_lt_eqs init₂ init₁ hq₁P hgt hinit₁
            have hlen' : (init₁ ++ [(L₁ - L₂, P)]).length + init₂.length ≤ m := by
              simp only [List.length_append, List.length_singleton] at hlen ⊢; omega
            simpa only [hq₁, hq₂] using linearSingularProd_comparability_aux m hlen' hf₁' hinit₂
              hF hG fun τ ↦ by rw [← hq₁ τ]; exact hFG τ

/-- **Unconditional polynomial transfer-matrix comparability**: if polynomial transfer matrices
$T_1, T_2$ intertwine two generalized Herglotz functions via
$(T_1(\tau) T_2(\tau)^{-1}) \cdot F(\tau) = G(\tau)$, then either $T_1 T_2^{-1}$ or
$T_2 T_1^{-1}$ belongs to `IsTransferMatrixFun`. -/
theorem polynomial_transferMatrix_comparability {T₁ T₂ : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hT₁ : IsTransferMatrixFun T₁) (hP₁ : HasRealPolyEntries T₁)
    (hT₂ : IsTransferMatrixFun T₂) (hP₂ : HasRealPolyEntries T₂)
    {F G : UpperHalfPlane → OnePoint ℂ} (hF : IsHerglotz F) (hG : IsHerglotz G)
    (hFG : ∀ τ : UpperHalfPlane, moebiusAct (T₁ τ * (T₂ τ)⁻¹) (F τ) = G τ) :
    IsTransferMatrixFun (fun z ↦ T₁ z * (T₂ z)⁻¹) ∨
      IsTransferMatrixFun (fun z ↦ T₂ z * (T₁ z)⁻¹) := by
  obtain ⟨f₁, hf₁, rfl⟩ := (isTransferMatrixFun_and_hasRealPolyEntries_iff T₁).mp ⟨hT₁, hP₁⟩
  obtain ⟨f₂, hf₂, rfl⟩ := (isTransferMatrixFun_and_hasRealPolyEntries_iff T₂).mp ⟨hT₂, hP₂⟩
  exact linearSingularProd_comparability_aux (f₁.length + f₂.length) le_rfl
    (isReducedLinearSingularList_iff.mp hf₁).1 (isReducedLinearSingularList_iff.mp hf₂).1
    hF hG hFG

/-- **Singular-interval constancy**: if a polynomial transfer matrix $T$ maps a generalized
Herglotz function $G$ via $T(\tau)^{-1} \cdot G(\tau)$ identically to the boundary point
$\pi(J v)$ ($v \in \mathbb{R}^2 \setminus \{0\}$), then $T = T_{L, P_v}$ for some $L \ge 0$. -/
theorem eq_linearSingularFactor_of_transferMatrix_poly_inv_act_eq_const
    {T : ℂ → Matrix (Fin 2) (Fin 2) ℂ} (hT : IsTransferMatrixFun T) (hP : HasRealPolyEntries T)
    {G : UpperHalfPlane → OnePoint ℂ} (hG : IsHerglotz G) {v : Fin 2 → ℝ} (hv : v ≠ 0)
    (hact : ∀ τ : UpperHalfPlane,
      moebiusAct (T τ)⁻¹ (G τ) = projSphere (Complex.ofReal ∘ (symplecticJReal *ᵥ v))) :
    ∃ L : ℝ, 0 ≤ L ∧ T = linearSingularFactor L (orthProjVec v) := by
  obtain ⟨factors, hf_val, rfl⟩ := (isTransferMatrixFun_and_hasRealPolyEntries_iff T).mp ⟨hT, hP⟩
  obtain ⟨hf_pos, _⟩ := isReducedLinearSingularList_iff.mp hf_val
  have hPv : IsRankOneProj (orthProjVec v) := isRankOneProj_orthProjVec hv
  have hfix : ∀ (c : ℝ) (z : ℂ),
      moebiusAct (linearSingularFactor c (orthProjVec v) z)
        (projSphere (Complex.ofReal ∘ (symplecticJReal *ᵥ v))) =
        projSphere (Complex.ofReal ∘ (symplecticJReal *ᵥ v)) := fun c z ↦ by
    let w := symplecticJReal *ᵥ v
    have hPw : orthProjVec v *ᵥ w = 0 :=
      (orthProjVec_mulVec_eq_zero_iff hv w).mpr (by simp [w]; ring)
    rw [moebiusAct_projSphere _ (ofReal_comp_symplecticJReal_mulVec_ne_zero hv)]; congr 1
    have hlift : liftRealMatrix (orthProjVec v) *ᵥ (Complex.ofReal ∘ w) = 0 := by
      ext i
      have hcast : (liftRealMatrix (orthProjVec v) *ᵥ (Complex.ofReal ∘ w)) i =
          (((orthProjVec v *ᵥ w) i : ℝ) : ℂ) := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [hcast]; simp [congrFun hPw i]
    rw [linearSingularFactor_def, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      ← Matrix.mulVec_mulVec, hlift, Matrix.mulVec_zero, smul_zero, add_zero]
  suffices haux : ∀ (f : List (ℝ × Matrix (Fin 2) (Fin 2) ℝ)),
      (∀ s ∈ f, 0 < s.1 ∧ IsRankOneProj s.2) →
      (∀ τ : UpperHalfPlane,
        moebiusAct (linearSingularProd f τ)⁻¹ (G τ) =
          projSphere (Complex.ofReal ∘ (symplecticJReal *ᵥ v))) →
      ∃ L : ℝ, 0 ≤ L ∧ linearSingularProd f = linearSingularFactor L (orthProjVec v) from
    haux factors hf_pos hact
  intro f; induction f using List.reverseRecOn with
  | nil => exact fun _ _ ↦ ⟨0, le_rfl, funext fun _ ↦ by simp [linearSingularFactor_def]⟩
  | append_singleton init q ih =>
    intro hf hact_f
    have hinit : ∀ s ∈ init, 0 < s.1 ∧ IsRankOneProj s.2 :=
      fun s hs ↦ hf s (List.mem_append_left _ hs)
    obtain ⟨hqL, hqP⟩ := hf q (by simp)
    obtain ⟨u, hu, hPu⟩ := isRankOneProj_iff_exists_orthProjVec.mp hqP
    let G₀ : UpperHalfPlane → OnePoint ℂ :=
      fun τ ↦ moebiusAct (linearSingularProd init τ)⁻¹ (G τ)
    have hG₀ : IsHerglotz G₀ := hG.moebiusAct_transferMatrix_inv
      (isTransferMatrixFun_linearSingularProd fun s hs ↦
        ⟨(hinit s hs).1.le, (hinit s hs).2⟩)
    have hpeel : ∀ τ : UpperHalfPlane,
        moebiusAct (linearSingularFactor (-q.1) q.2 τ) (G₀ τ) =
          projSphere (Complex.ofReal ∘ (symplecticJReal *ᵥ v)) := fun τ ↦ by
      have hd_init := det_linearSingularProd (fun s hs ↦ (hinit s hs).2) τ
      have hd_q := det_linearSingularFactor (-q.1) hqP τ
      have h := hact_f τ
      rw [linearSingularProd_append, linearSingularProd_singleton, Matrix.mul_inv_rev,
        linearSingularFactor_inv q.1 hqP,
        moebiusAct_mul (by simp [hd_q]) (by simp [hd_init])] at h
      exact h
    have hP_eq : q.2 = orthProjVec v := by
      have hlim := hG₀.tendsto_linearSingularFactor_neg_act_imagAxis hqL hu
      rw [← hPu, show (fun y : ℝ ↦
          moebiusAct (linearSingularFactor (-q.1) q.2 (imagAxis y)) (G₀ (imagAxis y))) =
        fun _ : ℝ ↦ projSphere (Complex.ofReal ∘ (symplecticJReal *ᵥ v)) from
        funext fun y ↦ hpeel (imagAxis y)] at hlim
      rw [hPu]
      exact orthProjVec_eq_of_projSphere_symplecticJReal_eq hu hv
        (tendsto_nhds_unique hlim tendsto_const_nhds)
    have hG₀_eq : ∀ τ : UpperHalfPlane,
        G₀ τ = projSphere (Complex.ofReal ∘ (symplecticJReal *ᵥ v)) := fun τ ↦ by
      have h := congrArg (moebiusAct (linearSingularFactor q.1 (orthProjVec v) τ)) (hpeel τ)
      have hd_q := det_linearSingularFactor q.1 hPv τ
      rw [hP_eq, ← linearSingularFactor_inv q.1 hPv τ,
        moebiusAct_moebiusAct_inv (by simp [hd_q]), hfix q.1 τ] at h
      exact h
    obtain ⟨L₀, hL₀, hinit_eq⟩ := ih hinit hG₀_eq
    refine ⟨L₀ + q.1, add_nonneg hL₀ hqL.le, funext fun z ↦ ?_⟩
    rw [linearSingularProd_append, linearSingularProd_singleton, hinit_eq, hP_eq,
      linearSingularFactor_mul_same L₀ q.1 hPv]

end CanonicalSystem
