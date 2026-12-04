module

public import PaperLib.Geometry.SymplecticFloer.CylinderHamiltonian
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.Norm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Finite-dimensional Galerkin loop space, action functional, and gradient formula. -/

public section

namespace TauCeti

open Filter MeasureTheory Set Topology
open scoped BigOperators ContDiff InnerProductSpace Interval

section GalerkinSpace

/-- Non-positive Fourier modes $k \in \{-N, \dots, 0\}$ in $\mathbb{C}^n$ with. -/
abbrev GalerkinY (n N : ℕ) : Type :=
  EuclideanSpace ℝ (Fin (N + 1) × Fin n × Fin 2)

/-- Positive Fourier modes $k \in \{1, \dots, N\}$ in $\mathbb{C}^n$ with $H^{1/2}$ weights. -/
abbrev GalerkinZ (n N : ℕ) : Type :=
  EuclideanSpace ℝ (Fin N × Fin n × Fin 2)

/-- The finite-dimensional Galerkin space $V_N = Y_N \oplus Z_N$ endowed with the. -/
abbrev GalerkinV (n N : ℕ) : Type :=
  WithLp 2 (GalerkinY n N × GalerkinZ n N)

/-- The $H^{1/2}$ weight $w_k = 1$ for $k = 0$ and $w_k = 2\pi |k|$ for $k \neq 0$. -/
noncomputable def galerkinWeight (k : ℤ) : ℝ :=
  if k = 0 then 1 else 2 * Real.pi * |(k : ℝ)|

@[simp]
lemma galerkinWeight_zero : galerkinWeight 0 = 1 := by
  simp [galerkinWeight]

lemma galerkinWeight_of_ne_zero {k : ℤ} (hk : k ≠ 0) :
    galerkinWeight k = 2 * Real.pi * |(k : ℝ)| := by
  simp [galerkinWeight, hk]

lemma galerkinWeight_pos (k : ℤ) : 0 < galerkinWeight k := by
  by_cases hk : k = 0
  · simp [hk]
  · rw [galerkinWeight_of_ne_zero hk]
    have hka : (0 : ℝ) < |(k : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hk)
    positivity

lemma one_le_galerkinWeight (k : ℤ) : 1 ≤ galerkinWeight k := by
  by_cases hk : k = 0
  · simp [hk]
  · rw [galerkinWeight_of_ne_zero hk]
    have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
      have : (1 : ℤ) ≤ |k| := Int.one_le_abs hk
      have hcast : ((1 : ℤ) : ℝ) ≤ (|k| : ℝ) := by exact_mod_cast this
      simpa [Int.cast_abs] using hcast
    have hpi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
    nlinarith

lemma galerkinWeight_pos_nat (m : ℕ) :
    galerkinWeight ((m : ℤ) + 1) = 2 * Real.pi * ((m : ℝ) + 1) := by
  have hne : (m : ℤ) + 1 ≠ 0 := by omega
  rw [galerkinWeight_of_ne_zero hne]
  have hnn : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
  have hcast : (((m : ℤ) + 1 : ℤ) : ℝ) = (m : ℝ) + 1 := by push_cast; rfl
  rw [hcast, abs_of_nonneg hnn]

private lemma icc_eq_union_neg_pos (N : ℕ) :
    Finset.Icc (-(N : ℤ)) (N : ℤ) =
      Finset.Icc (-(N : ℤ)) 0 ∪ Finset.Icc 1 (N : ℤ) := by
  ext k
  simp only [Finset.mem_Icc, Finset.mem_union]
  omega

private lemma disjoint_icc_neg_pos (N : ℕ) :
    Disjoint (Finset.Icc (-(N : ℤ)) 0) (Finset.Icc 1 (N : ℤ)) := by
  rw [Finset.disjoint_left]
  intro k hk1 hk2
  simp only [Finset.mem_Icc] at hk1 hk2
  omega

/-- Extraction of the $k$-th complex Fourier coefficient from an element of. -/
noncomputable def modeCoeff (n N : ℕ) (k : ℤ) :
    GalerkinV n N →L[ℝ] EuclideanSpace ℂ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦
        if h1 : -(N : ℤ) ≤ k ∧ k ≤ 0 then
          let i : Fin (N + 1) := ⟨(-k).toNat, by omega⟩
          let s : ℝ := (Real.sqrt (galerkinWeight k))⁻¹
          WithLp.toLp 2 fun j : Fin n ↦
            ⟨s * WithLp.fst u (i, j, 0), s * WithLp.fst u (i, j, 1)⟩
        else if h2 : 1 ≤ k ∧ k ≤ (N : ℤ) then
          let m : Fin N := ⟨(k - 1).toNat, by omega⟩
          let s : ℝ := (Real.sqrt (galerkinWeight k))⁻¹
          WithLp.toLp 2 fun j : Fin n ↦
            ⟨s * WithLp.snd u (m, j, 0), s * WithLp.snd u (m, j, 1)⟩
        else 0
      map_add' := fun u v ↦ by
        split_ifs with h1 h2
        · ext j; exact Complex.ext (by simp [mul_add]) (by simp [mul_add])
        · ext j; exact Complex.ext (by simp [mul_add]) (by simp [mul_add])
        · simp
      map_smul' := fun a u ↦ by
        split_ifs with h1 h2
        · ext j
          exact Complex.ext (by simp [Complex.real_smul]; ring) (by simp [Complex.real_smul]; ring)
        · ext j
          exact Complex.ext (by simp [Complex.real_smul]; ring) (by simp [Complex.real_smul]; ring)
        · simp }

lemma modeCoeff_eq_zero_of_not_mem {n N : ℕ} {k : ℤ}
    (hk : k ∉ Finset.Icc (-(N : ℤ)) (N : ℤ)) (u : GalerkinV n N) :
    modeCoeff n N k u = 0 := by
  simp only [Finset.mem_Icc] at hk
  have h1 : ¬(-(N : ℤ) ≤ k ∧ k ≤ 0) := by omega
  have h2 : ¬(1 ≤ k ∧ k ≤ (N : ℤ)) := by omega
  simp [modeCoeff, h1, h2]

lemma modeCoeff_neg_apply {n N : ℕ} (i : Fin (N + 1)) (u : GalerkinV n N) (j : Fin n) :
    modeCoeff n N (-(i.1 : ℤ)) u j =
      ⟨(Real.sqrt (galerkinWeight (-(i.1 : ℤ))))⁻¹ * WithLp.fst u (i, j, 0),
       (Real.sqrt (galerkinWeight (-(i.1 : ℤ))))⁻¹ * WithLp.fst u (i, j, 1)⟩ := by
  have h1 : -(N : ℤ) ≤ -(i.1 : ℤ) ∧ -(i.1 : ℤ) ≤ 0 := ⟨by omega, by omega⟩
  simp [modeCoeff, h1]

lemma modeCoeff_pos_apply {n N : ℕ} (m : Fin N) (u : GalerkinV n N) (j : Fin n) :
    modeCoeff n N ((m.1 : ℤ) + 1) u j =
      ⟨(Real.sqrt (galerkinWeight ((m.1 : ℤ) + 1)))⁻¹ * WithLp.snd u (m, j, 0),
       (Real.sqrt (galerkinWeight ((m.1 : ℤ) + 1)))⁻¹ * WithLp.snd u (m, j, 1)⟩ := by
  have h1 : ¬(-(N : ℤ) ≤ (m.1 : ℤ) + 1 ∧ (m.1 : ℤ) + 1 ≤ 0) := by omega
  have h2 : 1 ≤ (m.1 : ℤ) + 1 ∧ (m.1 : ℤ) + 1 ≤ (N : ℤ) := ⟨by omega, by omega⟩
  have hm : (⟨(((m.1 : ℤ) + 1) - 1).toNat, by omega⟩ : Fin N) = m := by
    ext; simp
  rw [modeCoeff]
  simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    dite_eq_right h1, dite_eq_left h2, WithLp.ofLp_toLp, hm]

lemma modeCoeff_eq_zero_of_fst_zero {n N : ℕ} {k : ℤ} {u : GalerkinV n N}
    (hfst : WithLp.fst u = 0) (hk : k ≤ 0) : modeCoeff n N k u = 0 := by
  by_cases hlo : -(N : ℤ) ≤ k
  · have h1 : -(N : ℤ) ≤ k ∧ k ≤ 0 := ⟨hlo, hk⟩
    ext j
    exact Complex.ext (by simp [modeCoeff, h1, hfst]) (by simp [modeCoeff, h1, hfst])
  · exact modeCoeff_eq_zero_of_not_mem (by simp only [Finset.mem_Icc]; omega) u

lemma modeCoeff_eq_zero_of_snd_zero {n N : ℕ} {k : ℤ} {u : GalerkinV n N}
    (hsnd : WithLp.snd u = 0) (hk : 1 ≤ k) : modeCoeff n N k u = 0 := by
  by_cases hhi : k ≤ (N : ℤ)
  · have h1 : ¬(-(N : ℤ) ≤ k ∧ k ≤ 0) := by omega
    have h2 : 1 ≤ k ∧ k ≤ (N : ℤ) := ⟨hk, hhi⟩
    ext j
    exact Complex.ext (by simp [modeCoeff, h1, h2, hsnd]) (by simp [modeCoeff, h1, h2, hsnd])
  · exact modeCoeff_eq_zero_of_not_mem (by simp only [Finset.mem_Icc]; omega) u

/-- Reconstruction of an element of `GalerkinV n N` from a sequence of complex. -/
noncomputable def fromCoeffs (n N : ℕ) (b : ℤ → EuclideanSpace ℂ (Fin n)) : GalerkinV n N :=
  WithLp.toLp 2
    (WithLp.toLp 2 fun p : Fin (N + 1) × Fin n × Fin 2 ↦
      let k : ℤ := -(p.1.1 : ℤ)
      Real.sqrt (galerkinWeight k) *
        if p.2.2 = 0 then (b k p.2.1).re else (b k p.2.1).im,
     WithLp.toLp 2 fun p : Fin N × Fin n × Fin 2 ↦
      let k : ℤ := (p.1.1 : ℤ) + 1
      Real.sqrt (galerkinWeight k) *
        if p.2.2 = 0 then (b k p.2.1).re else (b k p.2.1).im)

@[simp]
lemma modeCoeff_fromCoeffs {n N : ℕ} {k : ℤ}
    (hk : k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)) (b : ℤ → EuclideanSpace ℂ (Fin n)) :
    modeCoeff n N k (fromCoeffs n N b) = b k := by
  simp only [Finset.mem_Icc] at hk
  have hw_pos : 0 < Real.sqrt (galerkinWeight k) := Real.sqrt_pos.mpr (galerkinWeight_pos k)
  by_cases hk0 : k ≤ 0
  · let i : Fin (N + 1) := ⟨(-k).toNat, by omega⟩
    have hki : -(i.1 : ℤ) = k := by dsimp [i]; omega
    ext j
    rw [← hki, modeCoeff_neg_apply]
    exact Complex.ext
      (by simp [fromCoeffs, hki, inv_mul_cancel_left₀ hw_pos.ne'])
      (by simp [fromCoeffs, hki, inv_mul_cancel_left₀ hw_pos.ne'])
  · let m : Fin N := ⟨(k - 1).toNat, by omega⟩
    have hkm : (m.1 : ℤ) + 1 = k := by dsimp [m]; omega
    ext j
    rw [← hkm, modeCoeff_pos_apply]
    exact Complex.ext
      (by simp [fromCoeffs, hkm, inv_mul_cancel_left₀ hw_pos.ne'])
      (by simp [fromCoeffs, hkm, inv_mul_cancel_left₀ hw_pos.ne'])

@[simp]
lemma fromCoeffs_modeCoeff {n N : ℕ} (u : GalerkinV n N) :
    fromCoeffs n N (fun k ↦ modeCoeff n N k u) = u := by
  apply WithLp.ofLp_injective
  apply Prod.ext
  · ext ⟨i, j, c⟩
    have hw_pos : 0 < Real.sqrt (galerkinWeight (-(i.1 : ℤ))) :=
      Real.sqrt_pos.mpr (galerkinWeight_pos _)
    fin_cases c
    · simp [fromCoeffs, modeCoeff_neg_apply, mul_inv_cancel_left₀ hw_pos.ne']
    · simp [fromCoeffs, modeCoeff_neg_apply, mul_inv_cancel_left₀ hw_pos.ne']
  · ext ⟨m, j, c⟩
    have hw_pos : 0 < Real.sqrt (galerkinWeight ((m.1 : ℤ) + 1)) :=
      Real.sqrt_pos.mpr (galerkinWeight_pos _)
    fin_cases c
    · simp [fromCoeffs, modeCoeff_pos_apply, mul_inv_cancel_left₀ hw_pos.ne']
    · simp [fromCoeffs, modeCoeff_pos_apply, mul_inv_cancel_left₀ hw_pos.ne']

lemma galerkinV_ext_modeCoeff {n N : ℕ} {u v : GalerkinV n N}
    (h : ∀ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), modeCoeff n N k u = modeCoeff n N k v) :
    u = v := by
  rw [← fromCoeffs_modeCoeff u, ← fromCoeffs_modeCoeff v]
  apply WithLp.ofLp_injective
  apply Prod.ext
  · ext ⟨i, j, c⟩
    have hmem : -(i.1 : ℤ) ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
      simp only [Finset.mem_Icc]; omega
    simp [fromCoeffs, h _ hmem]
  · ext ⟨m, j, c⟩
    have hmem : (m.1 : ℤ) + 1 ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
      simp only [Finset.mem_Icc]; omega
    simp [fromCoeffs, h _ hmem]

/-- Insertion of a single complex Fourier mode $k$ into `GalerkinV n N` as a. -/
noncomputable def modeInsert (n N : ℕ) (k : ℤ) :
    EuclideanSpace ℂ (Fin n) →L[ℝ] GalerkinV n N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ fromCoeffs n N (fun l ↦ if l = k then v else 0)
      map_add' := fun v₁ v₂ ↦ by
        apply galerkinV_ext_modeCoeff
        intro l hl
        simp only [map_add, modeCoeff_fromCoeffs hl]
        split_ifs <;> simp
      map_smul' := fun a v ↦ by
        apply galerkinV_ext_modeCoeff
        intro l hl
        simp only [RingHom.id_apply, map_smul, modeCoeff_fromCoeffs hl]
        split_ifs <;> simp }

lemma fromCoeffs_eq_sum_modeInsert {n N : ℕ} (b : ℤ → EuclideanSpace ℂ (Fin n)) :
    fromCoeffs n N b = ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), modeInsert n N k (b k) := by
  apply galerkinV_ext_modeCoeff
  intro l hl
  rw [modeCoeff_fromCoeffs hl, map_sum]
  rw [Finset.sum_eq_single l]
  · simp [modeInsert, modeCoeff_fromCoeffs hl]
  · intro k _ hkl
    simp [modeInsert, modeCoeff_fromCoeffs hl, Ne.symm hkl]
  · intro hnot
    exact absurd hl hnot

lemma inner_galerkinY {n N : ℕ} (u v : GalerkinV n N) :
    ⟪WithLp.fst u, WithLp.fst v⟫_ℝ =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) 0,
        galerkinWeight k * realInnerC (modeCoeff n N k u) (modeCoeff n N k v) := by
  have hsum_fin :
      ⟪WithLp.fst u, WithLp.fst v⟫_ℝ =
        ∑ i : Fin (N + 1),
          galerkinWeight (-(i.1 : ℤ)) *
            realInnerC (modeCoeff n N (-(i.1 : ℤ)) u) (modeCoeff n N (-(i.1 : ℤ)) v) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simp only [Pi.star_apply, star_trivial]
    rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun i _ ↦ Fintype.sum_prod_type _]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [realInnerC_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fin.sum_univ_two, modeCoeff_neg_apply, modeCoeff_neg_apply]
    have hw_pos : 0 < galerkinWeight (-(i.1 : ℤ)) := galerkinWeight_pos _
    have hsq : galerkinWeight (-(i.1 : ℤ)) *
        ((Real.sqrt (galerkinWeight (-(i.1 : ℤ))))⁻¹ *
          (Real.sqrt (galerkinWeight (-(i.1 : ℤ))))⁻¹) = 1 := by
      have hsr : Real.sqrt (galerkinWeight (-(i.1 : ℤ))) *
          Real.sqrt (galerkinWeight (-(i.1 : ℤ))) = galerkinWeight (-(i.1 : ℤ)) :=
        Real.mul_self_sqrt hw_pos.le
      rw [← mul_inv, hsr, mul_inv_cancel₀ hw_pos.ne']
    have halg :
        galerkinWeight (-(i.1 : ℤ)) *
          ((Real.sqrt (galerkinWeight (-(i.1 : ℤ))))⁻¹ * WithLp.fst u (i, j, 0) *
            ((Real.sqrt (galerkinWeight (-(i.1 : ℤ))))⁻¹ * WithLp.fst v (i, j, 0)) +
           (Real.sqrt (galerkinWeight (-(i.1 : ℤ))))⁻¹ * WithLp.fst u (i, j, 1) *
            ((Real.sqrt (galerkinWeight (-(i.1 : ℤ))))⁻¹ * WithLp.fst v (i, j, 1))) =
        (galerkinWeight (-(i.1 : ℤ)) *
          ((Real.sqrt (galerkinWeight (-(i.1 : ℤ))))⁻¹ *
            (Real.sqrt (galerkinWeight (-(i.1 : ℤ))))⁻¹)) *
          (WithLp.fst v (i, j, 0) * WithLp.fst u (i, j, 0) +
           WithLp.fst v (i, j, 1) * WithLp.fst u (i, j, 1)) := by ring
    dsimp only
    rw [halg, hsq, one_mul]
  rw [hsum_fin]
  refine Finset.sum_bij (fun (i : Fin (N + 1)) _ ↦ -(i.1 : ℤ)) ?_ ?_ ?_ ?_
  · intro i _; simp only [Finset.mem_Icc]; omega
  · intro i₁ _ i₂ _ h; ext; omega
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    exact ⟨⟨(-k).toNat, by omega⟩, Finset.mem_univ _, by simp; omega⟩
  · intro _ _; rfl

lemma inner_galerkinZ {n N : ℕ} (u v : GalerkinV n N) :
    ⟪WithLp.snd u, WithLp.snd v⟫_ℝ =
      ∑ k ∈ Finset.Icc 1 (N : ℤ),
        galerkinWeight k * realInnerC (modeCoeff n N k u) (modeCoeff n N k v) := by
  have hsum_fin :
      ⟪WithLp.snd u, WithLp.snd v⟫_ℝ =
        ∑ m : Fin N,
          galerkinWeight ((m.1 : ℤ) + 1) *
            realInnerC (modeCoeff n N ((m.1 : ℤ) + 1) u) (modeCoeff n N ((m.1 : ℤ) + 1) v) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simp only [Pi.star_apply, star_trivial]
    rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun m _ ↦ Fintype.sum_prod_type _]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [realInnerC_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fin.sum_univ_two, modeCoeff_pos_apply, modeCoeff_pos_apply]
    have hw_pos : 0 < galerkinWeight ((m.1 : ℤ) + 1) := galerkinWeight_pos _
    have hsq : galerkinWeight ((m.1 : ℤ) + 1) *
        ((Real.sqrt (galerkinWeight ((m.1 : ℤ) + 1)))⁻¹ *
          (Real.sqrt (galerkinWeight ((m.1 : ℤ) + 1)))⁻¹) = 1 := by
      have hsr : Real.sqrt (galerkinWeight ((m.1 : ℤ) + 1)) *
          Real.sqrt (galerkinWeight ((m.1 : ℤ) + 1)) = galerkinWeight ((m.1 : ℤ) + 1) :=
        Real.mul_self_sqrt hw_pos.le
      rw [← mul_inv, hsr, mul_inv_cancel₀ hw_pos.ne']
    have halg :
        galerkinWeight ((m.1 : ℤ) + 1) *
          ((Real.sqrt (galerkinWeight ((m.1 : ℤ) + 1)))⁻¹ * WithLp.snd u (m, j, 0) *
            ((Real.sqrt (galerkinWeight ((m.1 : ℤ) + 1)))⁻¹ * WithLp.snd v (m, j, 0)) +
           (Real.sqrt (galerkinWeight ((m.1 : ℤ) + 1)))⁻¹ * WithLp.snd u (m, j, 1) *
            ((Real.sqrt (galerkinWeight ((m.1 : ℤ) + 1)))⁻¹ * WithLp.snd v (m, j, 1))) =
        (galerkinWeight ((m.1 : ℤ) + 1) *
          ((Real.sqrt (galerkinWeight ((m.1 : ℤ) + 1)))⁻¹ *
            (Real.sqrt (galerkinWeight ((m.1 : ℤ) + 1)))⁻¹)) *
          (WithLp.snd v (m, j, 0) * WithLp.snd u (m, j, 0) +
           WithLp.snd v (m, j, 1) * WithLp.snd u (m, j, 1)) := by ring
    dsimp only
    rw [halg, hsq, one_mul]
  rw [hsum_fin]
  refine Finset.sum_bij (fun (m : Fin N) _ ↦ (m.1 : ℤ) + 1) ?_ ?_ ?_ ?_
  · intro m _; simp only [Finset.mem_Icc]; omega
  · intro m₁ _ m₂ _ h; ext; omega
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    exact ⟨⟨(k - 1).toNat, by omega⟩, Finset.mem_univ _, by simp; omega⟩
  · intro _ _; rfl

lemma inner_galerkinV {n N : ℕ} (u v : GalerkinV n N) :
    ⟪u, v⟫_ℝ =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        galerkinWeight k * realInnerC (modeCoeff n N k u) (modeCoeff n N k v) := by
  rw [WithLp.prod_inner_apply]
  change ⟪WithLp.fst u, WithLp.fst v⟫_ℝ + ⟪WithLp.snd u, WithLp.snd v⟫_ℝ = _
  rw [inner_galerkinY, inner_galerkinZ, icc_eq_union_neg_pos,
    Finset.sum_union (disjoint_icc_neg_pos N)]

lemma norm_sq_galerkinY {n N : ℕ} (u : GalerkinV n N) :
    ‖WithLp.fst u‖ ^ 2 =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) 0, galerkinWeight k * ‖modeCoeff n N k u‖ ^ 2 := by
  have h := real_inner_self_eq_norm_sq (WithLp.fst u)
  rw [← h, inner_galerkinY]
  refine Finset.sum_congr rfl fun k _ ↦ by rw [realInnerC_self]

lemma norm_sq_galerkinZ {n N : ℕ} (u : GalerkinV n N) :
    ‖WithLp.snd u‖ ^ 2 =
      ∑ k ∈ Finset.Icc 1 (N : ℤ), galerkinWeight k * ‖modeCoeff n N k u‖ ^ 2 := by
  have h := real_inner_self_eq_norm_sq (WithLp.snd u)
  rw [← h, inner_galerkinZ]
  refine Finset.sum_congr rfl fun k _ ↦ by rw [realInnerC_self]

lemma norm_sq_galerkinZ_fin {n N : ℕ} (u : GalerkinV n N) :
    ‖WithLp.snd u‖ ^ 2 =
      ∑ m : Fin N, 2 * Real.pi * ((m.1 : ℝ) + 1) * ‖modeCoeff n N ((m.1 : ℤ) + 1) u‖ ^ 2 := by
  rw [norm_sq_galerkinZ]
  symm
  refine Finset.sum_bij (fun (m : Fin N) _ ↦ (m.1 : ℤ) + 1) ?_ ?_ ?_ ?_
  · intro m _; simp only [Finset.mem_Icc]; omega
  · intro m₁ _ m₂ _ h; ext; omega
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    exact ⟨⟨(k - 1).toNat, by omega⟩, Finset.mem_univ _, by simp; omega⟩
  · intro m _
    rw [galerkinWeight_pos_nat]

lemma norm_sq_galerkinV {n N : ℕ} (u : GalerkinV n N) :
    ‖u‖ ^ 2 =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), galerkinWeight k * ‖modeCoeff n N k u‖ ^ 2 := by
  have h := real_inner_self_eq_norm_sq u
  rw [← h, inner_galerkinV]
  refine Finset.sum_congr rfl fun k _ ↦ by rw [realInnerC_self]

lemma norm_modeCoeff_le {n N : ℕ} (k : ℤ) (u : GalerkinV n N) :
    ‖modeCoeff n N k u‖ ≤ ‖u‖ := by
  by_cases hk : k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)
  · have hsq : ‖modeCoeff n N k u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
      rw [norm_sq_galerkinV]
      have h1 : ‖modeCoeff n N k u‖ ^ 2 ≤ galerkinWeight k * ‖modeCoeff n N k u‖ ^ 2 := by
        nlinarith [one_le_galerkinWeight k, sq_nonneg ‖modeCoeff n N k u‖]
      exact h1.trans (Finset.single_le_sum
        (f := fun l : ℤ ↦ galerkinWeight l * ‖modeCoeff n N l u‖ ^ 2)
        (fun l _ ↦ mul_nonneg (galerkinWeight_pos l).le (sq_nonneg _)) hk)
    exact le_of_sq_le_sq hsq (norm_nonneg u)
  · rw [modeCoeff_eq_zero_of_not_mem hk, norm_zero]
    exact norm_nonneg u

end GalerkinSpace

section GalerkinLoop

/-- The trigonometric loop $x_u(t) = z_0 + \sum_{k = -N}^N e^{2\pi i k t} u_k$. -/
noncomputable def galerkinLoop {n N : ℕ} (z₀ : EuclideanSpace ℂ (Fin n))
    (u : GalerkinV n N) (t : ℝ) : EuclideanSpace ℂ (Fin n) :=
  z₀ + ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), fourierExp k t • modeCoeff n N k u

lemma galerkinLoop_def {n N : ℕ} (z₀ : EuclideanSpace ℂ (Fin n))
    (u : GalerkinV n N) (t : ℝ) :
    galerkinLoop z₀ u t =
      z₀ + ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), fourierExp k t • modeCoeff n N k u := by rfl

/-- Total Fourier coefficients of `galerkinLoop z₀ u`, shifting mode $0$ by $z_0$. -/
noncomputable def totalCoeff {n N : ℕ} (z₀ : EuclideanSpace ℂ (Fin n))
    (u : GalerkinV n N) (k : ℤ) : EuclideanSpace ℂ (Fin n) :=
  if k = 0 then z₀ + modeCoeff n N 0 u else modeCoeff n N k u

@[simp]
lemma totalCoeff_zero {n N : ℕ} (z₀ : EuclideanSpace ℂ (Fin n)) (u : GalerkinV n N) :
    totalCoeff z₀ u 0 = z₀ + modeCoeff n N 0 u := by
  simp [totalCoeff]

@[simp]
lemma totalCoeff_of_ne_zero {n N : ℕ} (z₀ : EuclideanSpace ℂ (Fin n)) (u : GalerkinV n N)
    {k : ℤ} (hk : k ≠ 0) :
    totalCoeff z₀ u k = modeCoeff n N k u := by
  simp [totalCoeff, hk]

lemma totalCoeff_eq_zero_of_gt {n N : ℕ} (z₀ : EuclideanSpace ℂ (Fin n))
    (u : GalerkinV n N) {k : ℤ} (hk : (N : ℤ) < |k|) :
    totalCoeff z₀ u k = 0 := by
  have hk0 : k ≠ 0 := by
    intro h0; subst h0; simp at hk; omega
  have hnot : k ∉ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
    simp only [Finset.mem_Icc]
    rw [lt_abs] at hk
    omega
  simp [totalCoeff, hk0, modeCoeff_eq_zero_of_not_mem hnot]

lemma galerkinLoop_eq_sum_totalCoeff {n N : ℕ} (z₀ : EuclideanSpace ℂ (Fin n))
    (u : GalerkinV n N) (t : ℝ) :
    galerkinLoop z₀ u t =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), fourierExp k t • totalCoeff z₀ u k := by
  have h0 : (0 : ℤ) ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
    simp only [Finset.mem_Icc]; omega
  rw [galerkinLoop, ← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ _ h0]
  simp only [totalCoeff, ↓reduceIte, fourierExp_zero_freq, one_smul]
  rw [add_assoc]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hne : k ≠ 0 := (Finset.mem_erase.mp hk).1
  simp [hne]

/-- The linear evaluation map $u \mapsto \sum_{k=-N}^N e^{2\pi i k t} u_k$. -/
noncomputable def galerkinEvalCLM (n N : ℕ) (t : ℝ) :
    GalerkinV n N →L[ℝ] EuclideanSpace ℂ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦
        ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), fourierExp k t • modeCoeff n N k u
      map_add' := fun u v ↦ by
        simp [map_add, smul_add, Finset.sum_add_distrib]
      map_smul' := fun a u ↦ by
        simp only [RingHom.id_apply, map_smul, Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [smul_comm] }

lemma galerkinLoop_eq_add_evalCLM {n N : ℕ} (z₀ : EuclideanSpace ℂ (Fin n))
    (u : GalerkinV n N) (t : ℝ) :
    galerkinLoop z₀ u t = z₀ + galerkinEvalCLM n N t u := by
  simp [galerkinLoop, galerkinEvalCLM]

lemma norm_galerkinEvalCLM_le (n N : ℕ) (t : ℝ) :
    ‖galerkinEvalCLM n N t‖ ≤ (2 * N + 1 : ℝ) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
  dsimp [galerkinEvalCLM]
  calc
    ‖∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), fourierExp k t • modeCoeff n N k u‖
      ≤ ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ‖fourierExp k t • modeCoeff n N k u‖ :=
        norm_sum_le _ _
    _ = ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ‖modeCoeff n N k u‖ := by
        refine Finset.sum_congr rfl fun k _ ↦ by rw [norm_smul, norm_fourierExp, one_mul]
    _ ≤ ∑ _k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ‖u‖ :=
        Finset.sum_le_sum fun k _ ↦ norm_modeCoeff_le k u
    _ = ((Finset.Icc (-(N : ℤ)) (N : ℤ)).card : ℝ) * ‖u‖ := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = (2 * N + 1 : ℝ) * ‖u‖ := by
        congr 1
        rw [Int.card_Icc]
        have h : (N : ℤ) + 1 - -(N : ℤ) = ((2 * N + 1 : ℕ) : ℤ) := by omega
        rw [h, Int.toNat_natCast]
        push_cast
        ring

lemma contDiff_fourierExp (k : ℤ) : ContDiff ℝ ∞ (fourierExp k) := by
  have heq : fourierExp k = fun t : ℝ ↦
      Complex.exp (((2 : ℂ) * Real.pi * Complex.I * (k : ℂ)) * (t : ℂ)) := by
    ext t
    rw [fourierExp_def]
  rw [heq]
  exact Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)

lemma contDiff_galerkinLoop_uncurry {n N : ℕ} (z₀ : EuclideanSpace ℂ (Fin n)) :
    ContDiff ℝ ∞ (fun p : GalerkinV n N × ℝ ↦ galerkinLoop z₀ p.1 p.2) := by
  unfold galerkinLoop
  refine contDiff_const.add (ContDiff.sum fun k _ ↦ ?_)
  exact ((contDiff_fourierExp k).comp contDiff_snd).smul
    ((modeCoeff n N k).contDiff.comp contDiff_fst)

lemma continuous_galerkinLoop {n N : ℕ} (z₀ : EuclideanSpace ℂ (Fin n)) (u : GalerkinV n N) :
    Continuous (galerkinLoop z₀ u) :=
  (contDiff_galerkinLoop_uncurry z₀).continuous.comp (continuous_const.prodMk continuous_id)

lemma firstProjCLM_complex_smul {n : ℕ} [NeZero n] (c : ℂ) (v : EuclideanSpace ℂ (Fin n)) :
    firstProjCLM n (c • v) = c • firstProjCLM n v := by
  ext j
  by_cases hj : j = 0 <;> simp [hj]

lemma restProjCLM_complex_smul {n : ℕ} [NeZero n] (c : ℂ) (v : EuclideanSpace ℂ (Fin n)) :
    restProjCLM n (c • v) = c • restProjCLM n v := by
  ext j
  by_cases hj : j = 0 <;> simp [hj]

lemma integral_firstSq_galerkinLoop {n N : ℕ} [NeZero n]
    (z₀ : EuclideanSpace ℂ (Fin n)) (u : GalerkinV n N) :
    ∫ t in (0 : ℝ)..1, firstSq (galerkinLoop z₀ u t) =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), firstSq (totalCoeff z₀ u k) := by
  have hpt : ∀ t : ℝ,
      firstSq (galerkinLoop z₀ u t) =
        ‖∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          fourierExp k t • firstProjCLM n (totalCoeff z₀ u k)‖ ^ 2 := by
    intro t
    rw [← norm_sq_firstProjCLM (n := n), galerkinLoop_eq_sum_totalCoeff, map_sum]
    have hsum :
        ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), firstProjCLM n (fourierExp k t • totalCoeff z₀ u k) =
          ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            fourierExp k t • firstProjCLM n (totalCoeff z₀ u k) :=
      Finset.sum_congr rfl fun k _ ↦ firstProjCLM_complex_smul _ _
    rw [hsum]
  simp_rw [hpt]
  rw [integral_norm_sq_trigPoly]
  refine Finset.sum_congr rfl fun k _ ↦ norm_sq_firstProjCLM (n := n) _

lemma integral_restSq_galerkinLoop {n N : ℕ} [NeZero n]
    (z₀ : EuclideanSpace ℂ (Fin n)) (u : GalerkinV n N) :
    ∫ t in (0 : ℝ)..1, restSq (galerkinLoop z₀ u t) =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), restSq (totalCoeff z₀ u k) := by
  have hpt : ∀ t : ℝ,
      restSq (galerkinLoop z₀ u t) =
        ‖∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          fourierExp k t • restProjCLM n (totalCoeff z₀ u k)‖ ^ 2 := by
    intro t
    rw [← norm_sq_restProjCLM (n := n), galerkinLoop_eq_sum_totalCoeff, map_sum]
    have hsum :
        ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), restProjCLM n (fourierExp k t • totalCoeff z₀ u k) =
          ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            fourierExp k t • restProjCLM n (totalCoeff z₀ u k) :=
      Finset.sum_congr rfl fun k _ ↦ restProjCLM_complex_smul _ _
    rw [hsum]
  simp_rw [hpt]
  rw [integral_norm_sq_trigPoly]
  refine Finset.sum_congr rfl fun k _ ↦ norm_sq_restProjCLM (n := n) _

end GalerkinLoop

section ActionAndGradient

/-- The finite-dimensional Galerkin Hamiltonian action functional $\Phi_N(u) =. -/
noncomputable def galerkinAction {n N : ℕ} (Hbar : EuclideanSpace ℂ (Fin n) → ℝ)
    (z₀ : EuclideanSpace ℂ (Fin n)) (u : GalerkinV n N) : ℝ :=
  (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), Real.pi * (k : ℝ) * ‖modeCoeff n N k u‖ ^ 2) -
    ∫ t in (0 : ℝ)..1, Hbar (galerkinLoop z₀ u t)

lemma galerkinAction_def {n N : ℕ} (Hbar : EuclideanSpace ℂ (Fin n) → ℝ)
    (z₀ : EuclideanSpace ℂ (Fin n)) (u : GalerkinV n N) :
    galerkinAction Hbar z₀ u =
      (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), Real.pi * (k : ℝ) * ‖modeCoeff n N k u‖ ^ 2) -
        ∫ t in (0 : ℝ)..1, Hbar (galerkinLoop z₀ u t) := by rfl

/-- The exact $H^{1/2}$-weighted gradient $\nabla \Phi_N(u) \in V_N$. -/
noncomputable def galerkinGrad {n N : ℕ} (Hbar : EuclideanSpace ℂ (Fin n) → ℝ)
    (z₀ : EuclideanSpace ℂ (Fin n)) (u : GalerkinV n N) : GalerkinV n N :=
  fromCoeffs n N fun k ↦
    (galerkinWeight k)⁻¹ •
      ((2 * Real.pi * (k : ℝ)) • modeCoeff n N k u -
        ∫ t in (0 : ℝ)..1, fourierExp (-k) t • gradC Hbar (galerkinLoop z₀ u t))

lemma modeCoeff_galerkinGrad {n N : ℕ} (Hbar : EuclideanSpace ℂ (Fin n) → ℝ)
    (z₀ : EuclideanSpace ℂ (Fin n)) (u : GalerkinV n N)
    {k : ℤ} (hk : k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)) :
    modeCoeff n N k (galerkinGrad Hbar z₀ u) =
      (galerkinWeight k)⁻¹ •
        ((2 * Real.pi * (k : ℝ)) • modeCoeff n N k u -
          ∫ t in (0 : ℝ)..1, fourierExp (-k) t • gradC Hbar (galerkinLoop z₀ u t)) :=
  modeCoeff_fromCoeffs hk _

lemma galerkinAction_quadratic_eq_totalCoeff {n N : ℕ} (z₀ : EuclideanSpace ℂ (Fin n))
    (u : GalerkinV n N) :
    (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), Real.pi * (k : ℝ) * ‖modeCoeff n N k u‖ ^ 2) =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), Real.pi * (k : ℝ) * ‖totalCoeff z₀ u k‖ ^ 2 := by
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : k = 0
  · subst hk; simp
  · simp [totalCoeff, hk]

lemma hasFDerivAt_galerkinAction {n N : ℕ} {Hbar : EuclideanSpace ℂ (Fin n) → ℝ}
    (hHbar : ContDiff ℝ (2 : ℕ∞) Hbar) (z₀ : EuclideanSpace ℂ (Fin n)) (u : GalerkinV n N) :
    HasFDerivAt (galerkinAction Hbar z₀) (innerSL ℝ (galerkinGrad Hbar z₀ u)) u := by
  have hquad_term : ∀ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      HasFDerivAt (fun v : GalerkinV n N ↦ Real.pi * (k : ℝ) * ‖modeCoeff n N k v‖ ^ 2)
        ((Real.pi * (k : ℝ)) •
          (realInnerCLM ((2 : ℝ) • modeCoeff n N k u)).comp (modeCoeff n N k)) u := by
    intro k _
    have hsq := (hasFDerivAt_norm_sq_complex (modeCoeff n N k u)).comp u
      (modeCoeff n N k).hasFDerivAt
    exact hsq.const_mul (Real.pi * (k : ℝ))
  have hquad := HasFDerivAt.sum hquad_term
  have hF_cd : ContDiffOn ℝ 1
      (Function.uncurry fun (v : GalerkinV n N) (t : ℝ) ↦ Hbar (galerkinLoop z₀ v t))
      (Set.univ ×ˢ [[(0 : ℝ), 1]]) := by
    have hcd : ContDiff ℝ (1 : ℕ∞) (fun p : GalerkinV n N × ℝ ↦ Hbar (galerkinLoop z₀ p.1 p.2)) :=
      (hHbar.of_le (by simp)).comp ((contDiff_galerkinLoop_uncurry z₀).of_le (by simp))
    exact hcd.contDiffOn
  have hint_fderiv := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
    (x₀ := u) (u := Set.univ) Filter.univ_mem hF_cd
  have hsub := hquad.sub hint_fderiv
  have hCLM_eq :
      (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          (Real.pi * (k : ℝ)) •
            (realInnerCLM ((2 : ℝ) • modeCoeff n N k u)).comp (modeCoeff n N k)) -
        (∫ t in (0 : ℝ)..1, fderiv ℝ (fun v ↦ Hbar (galerkinLoop z₀ v t)) u) =
      innerSL ℝ (galerkinGrad Hbar z₀ u) := by
    ext h
    simp only [sub_apply, sum_apply, smul_apply,
      ContinuousLinearMap.comp_apply, realInnerCLM_apply, realInnerC_real_smul_left,
      smul_eq_mul, innerSL_apply_apply]
    have hfderiv_t : ∀ t : ℝ,
        fderiv ℝ (fun v ↦ Hbar (galerkinLoop z₀ v t)) u =
          (realInnerCLM (gradC Hbar (galerkinLoop z₀ u t))).comp (galerkinEvalCLM n N t) := by
      intro t
      have h1 : HasFDerivAt (fun v ↦ galerkinLoop z₀ v t) (galerkinEvalCLM n N t) u := by
        have heq : (fun v ↦ galerkinLoop z₀ v t) = fun v ↦ z₀ + galerkinEvalCLM n N t v :=
          funext fun v ↦ galerkinLoop_eq_add_evalCLM z₀ v t
        rw [heq]
        exact (galerkinEvalCLM n N t).hasFDerivAt.const_add z₀
      have h2 : HasFDerivAt Hbar (realInnerCLM (gradC Hbar (galerkinLoop z₀ u t)))
          (galerkinLoop z₀ u t) :=
        hasFDerivAt_gradC (hHbar.differentiable (by simp) _)
      exact (h2.comp u h1).fderiv
    have hgrad_cont : Continuous (fun t : ℝ ↦ gradC Hbar (galerkinLoop z₀ u t)) :=
      (contDiff_gradC (k := (1 : ℕ∞)) hHbar).continuous.comp (continuous_galerkinLoop z₀ u)
    have hfderiv_cont : Continuous (fun t : ℝ ↦
        fderiv ℝ (fun v ↦ Hbar (galerkinLoop z₀ v t)) u) := by
      simp_rw [hfderiv_t]
      have hL1 : Continuous (fun t : ℝ ↦ realInnerCLM (gradC Hbar (galerkinLoop z₀ u t))) :=
        contDiff_realInnerCLM.continuous.comp hgrad_cont
      have hL2 : Continuous (fun t : ℝ ↦ galerkinEvalCLM n N t) := by
        let smulOp : ℂ →L[ℝ] (EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n)) :=
          LinearMap.toContinuousLinearMap
            { toFun := fun c ↦ LinearMap.toContinuousLinearMap
                { toFun := fun v ↦ c • v
                  map_add' := fun _ _ ↦ smul_add _ _ _
                  map_smul' := fun a v ↦ (smul_comm a c v).symm }
              map_add' := fun c₁ c₂ ↦ by
                apply ContinuousLinearMap.ext; intro v; exact add_smul c₁ c₂ v
              map_smul' := fun a c ↦ by
                apply ContinuousLinearMap.ext; intro v; exact smul_assoc a c v }
        have heq : (fun t : ℝ ↦ galerkinEvalCLM n N t) =
            fun t ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
              (smulOp (fourierExp k t)).comp (modeCoeff n N k) := by
          ext t v
          simp [galerkinEvalCLM, smulOp]
        rw [heq]
        refine continuous_finsetSum _ fun k _ ↦ ?_
        have hmul : Continuous (fun t : ℝ ↦ smulOp (fourierExp k t)) :=
          smulOp.continuous.comp (continuous_fourierExp k)
        exact ((ContinuousLinearMap.compL ℝ (GalerkinV n N) (EuclideanSpace ℂ (Fin n))
          (EuclideanSpace ℂ (Fin n))).flip (modeCoeff n N k)).continuous.comp hmul
      exact (ContinuousLinearMap.compL ℝ (GalerkinV n N)
        (EuclideanSpace ℂ (Fin n)) ℝ).continuous₂.comp₂ hL1 hL2
    have hcomm :
        (∫ t in (0 : ℝ)..1, fderiv ℝ (fun v ↦ Hbar (galerkinLoop z₀ v t)) u) h =
          ∫ t in (0 : ℝ)..1, fderiv ℝ (fun v ↦ Hbar (galerkinLoop z₀ v t)) u h :=
      ((ContinuousLinearMap.apply ℝ ℝ h).intervalIntegral_comp_comm
        (hfderiv_cont.intervalIntegrable 0 1)).symm
    rw [hcomm]
    have hint_eval :
        (∫ t in (0 : ℝ)..1, fderiv ℝ (fun v ↦ Hbar (galerkinLoop z₀ v t)) u h) =
          ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            realInnerC (∫ t in (0 : ℝ)..1, fourierExp (-k) t • gradC Hbar (galerkinLoop z₀ u t))
              (modeCoeff n N k h) := by
      have hpt : ∀ t : ℝ,
          fderiv ℝ (fun v ↦ Hbar (galerkinLoop z₀ v t)) u h =
            ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
              realInnerC (fourierExp (-k) t • gradC Hbar (galerkinLoop z₀ u t))
                (modeCoeff n N k h) := by
        intro t
        rw [hfderiv_t t, ContinuousLinearMap.comp_apply, realInnerCLM_apply]
        dsimp [galerkinEvalCLM]
        rw [realInnerC_sum_right]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [realInnerC_smul_unit, star_fourierExp]
      simp_rw [hpt]
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hintk : IntervalIntegrable
            (fun t ↦ fourierExp (-k) t • gradC Hbar (galerkinLoop z₀ u t)) volume 0 1 :=
          ((continuous_fourierExp (-k)).smul hgrad_cont).intervalIntegrable 0 1
        have h' := (realInnerCLM (modeCoeff n N k h)).intervalIntegral_comp_comm hintk
        simpa [realInnerCLM_apply, realInnerC_comm] using h'
      · intro k _
        refine Continuous.intervalIntegrable ?_ 0 1
        exact ((realInnerCLM (modeCoeff n N k h)).continuous.comp
          ((continuous_fourierExp (-k)).smul hgrad_cont)).congr fun t ↦ by
            simp [realInnerCLM_apply, realInnerC_comm]
    rw [hint_eval, inner_galerkinV, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [modeCoeff_galerkinGrad Hbar z₀ u hk, realInnerC_real_smul_left]
    have hw_ne : galerkinWeight k ≠ 0 := (galerkinWeight_pos k).ne'
    rw [mul_inv_cancel_left₀ hw_ne, realInnerC_sub_left, realInnerC_real_smul_left]
    ring
  rw [hCLM_eq] at hsub
  have hfun_eq :
      ((∑ i ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), fun v ↦ Real.pi * (i : ℝ) * ‖modeCoeff n N i v‖ ^ 2) -
        fun v ↦ ∫ t in (0 : ℝ)..1, Hbar (galerkinLoop z₀ v t)) = galerkinAction Hbar z₀ := by
    ext v
    simp [galerkinAction]
  rwa [hfun_eq] at hsub

lemma differentiable_galerkinGrad_and_bound {n N : ℕ} {Hbar : EuclideanSpace ℂ (Fin n) → ℝ}
    {L : ℝ} (hL : 0 ≤ L) (hHbar : ContDiff ℝ (2 : ℕ∞) Hbar)
    (hHbar_hess : ∀ z, ‖fderiv ℝ (gradC Hbar) z‖ ≤ L) (z₀ : EuclideanSpace ℂ (Fin n)) :
    Differentiable ℝ (galerkinGrad (N := N) Hbar z₀) ∧
      ∃ L_N : ℝ, 0 ≤ L_N ∧ ∀ u : GalerkinV n N,
        ‖fderiv ℝ (galerkinGrad Hbar z₀) u‖ ≤ L_N := by
  have hgradC_cd : ContDiff ℝ (1 : ℕ∞) (gradC Hbar) := contDiff_gradC (k := (1 : ℕ∞)) hHbar
  let g : ℤ → GalerkinV n N → EuclideanSpace ℂ (Fin n) :=
    fun k u ↦ ∫ t in (0 : ℝ)..1, fourierExp (-k) t • gradC Hbar (galerkinLoop z₀ u t)
  have hg_hasFDeriv : ∀ k : ℤ, ∀ u : GalerkinV n N,
      HasFDerivAt (g k)
        (∫ t in (0 : ℝ)..1,
          fderiv ℝ (fun v ↦ fourierExp (-k) t • gradC Hbar (galerkinLoop z₀ v t)) u) u := by
    intro k u
    have hcd : ContDiff ℝ (1 : ℕ∞) (fun p : GalerkinV n N × ℝ ↦
        fourierExp (-k) p.2 • gradC Hbar (galerkinLoop z₀ p.1 p.2)) :=
      (((contDiff_fourierExp (-k)).of_le (by simp)).comp contDiff_snd).smul
        (hgradC_cd.comp ((contDiff_galerkinLoop_uncurry z₀).of_le (by simp)))
    exact intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
      (x₀ := u) (u := Set.univ) Filter.univ_mem hcd.contDiffOn
  have hg_norm : ∀ k : ℤ, ∀ u : GalerkinV n N,
      ‖fderiv ℝ (g k) u‖ ≤ L * (2 * N + 1 : ℝ) := by
    intro k u
    rw [(hg_hasFDeriv k u).fderiv]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := L * (2 * N + 1 : ℝ))
      fun t _ ↦ ?_).trans ?_
    · let smulCLM : EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n) :=
        LinearMap.mkContinuous
          { toFun := fun v ↦ fourierExp (-k) t • v
            map_add' := fun _ _ ↦ smul_add _ _ _
            map_smul' := fun a v ↦ (smul_comm a (fourierExp (-k) t) v).symm }
          1
          fun v ↦ by
            change ‖fourierExp (-k) t • v‖ ≤ 1 * ‖v‖
            rw [norm_smul, norm_fourierExp, one_mul]
      have hsmul_norm : ‖smulCLM‖ ≤ 1 :=
        LinearMap.mkContinuous_norm_le _ zero_le_one _
      have h1 : HasFDerivAt (fun v ↦ galerkinLoop z₀ v t) (galerkinEvalCLM n N t) u := by
        have heq : (fun v ↦ galerkinLoop z₀ v t) = fun v ↦ z₀ + galerkinEvalCLM n N t v :=
          funext fun v ↦ galerkinLoop_eq_add_evalCLM z₀ v t
        rw [heq]
        exact (galerkinEvalCLM n N t).hasFDerivAt.const_add z₀
      have h2 : HasFDerivAt (gradC Hbar) (fderiv ℝ (gradC Hbar) (galerkinLoop z₀ u t))
          (galerkinLoop z₀ u t) :=
        (hgradC_cd.differentiable (by simp) _).hasFDerivAt
      have h3 : HasFDerivAt (fun v ↦ fourierExp (-k) t • gradC Hbar (galerkinLoop z₀ v t))
          (smulCLM.comp ((fderiv ℝ (gradC Hbar) (galerkinLoop z₀ u t)).comp
            (galerkinEvalCLM n N t))) u :=
        smulCLM.hasFDerivAt.comp u (h2.comp u h1)
      rw [h3.fderiv]
      calc
        ‖smulCLM.comp ((fderiv ℝ (gradC Hbar) (galerkinLoop z₀ u t)).comp
            (galerkinEvalCLM n N t))‖
          ≤ ‖smulCLM‖ * ‖(fderiv ℝ (gradC Hbar) (galerkinLoop z₀ u t)).comp
              (galerkinEvalCLM n N t)‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 1 * (‖fderiv ℝ (gradC Hbar) (galerkinLoop z₀ u t)‖ * ‖galerkinEvalCLM n N t‖) := by
            gcongr
            exact ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 1 * (L * (2 * N + 1 : ℝ)) := by
            gcongr
            · exact hHbar_hess _
            · exact norm_galerkinEvalCLM_le n N t
        _ = L * (2 * N + 1 : ℝ) := one_mul _
    · simp
  have hgrad_eq : galerkinGrad Hbar z₀ = fun u ↦
      ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        modeInsert n N k ((galerkinWeight k)⁻¹ •
          ((2 * Real.pi * (k : ℝ)) • modeCoeff n N k u - g k u)) := by
    ext u
    rw [galerkinGrad, fromCoeffs_eq_sum_modeInsert]
  have hterm_diff : ∀ k : ℤ, ∀ u : GalerkinV n N,
      HasFDerivAt
        (fun v ↦ modeInsert n N k ((galerkinWeight k)⁻¹ •
          ((2 * Real.pi * (k : ℝ)) • modeCoeff n N k v - g k v)))
        ((modeInsert n N k).comp ((galerkinWeight k)⁻¹ •
          ((2 * Real.pi * (k : ℝ)) • modeCoeff n N k - fderiv ℝ (g k) u))) u := by
    intro k u
    have hlin : HasFDerivAt (fun v ↦ (2 * Real.pi * (k : ℝ)) • modeCoeff n N k v)
        ((2 * Real.pi * (k : ℝ)) • modeCoeff n N k) u :=
      ((2 * Real.pi * (k : ℝ)) • modeCoeff n N k).hasFDerivAt
    have hgk : HasFDerivAt (g k) (fderiv ℝ (g k) u) u :=
      (hg_hasFDeriv k u).differentiableAt.hasFDerivAt
    have hsub := hlin.sub hgk
    have hsc := hsub.const_smul (galerkinWeight k)⁻¹
    exact (modeInsert n N k).hasFDerivAt.comp u hsc
  have hgrad_hasFDeriv : ∀ u : GalerkinV n N,
      HasFDerivAt (galerkinGrad Hbar z₀)
        (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          (modeInsert n N k).comp ((galerkinWeight k)⁻¹ •
            ((2 * Real.pi * (k : ℝ)) • modeCoeff n N k - fderiv ℝ (g k) u))) u := by
    intro u
    have h := HasFDerivAt.fun_sum fun k (_ : k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)) ↦
      hterm_diff k u
    rwa [← hgrad_eq] at h
  have hdiff : Differentiable ℝ (galerkinGrad (N := N) Hbar z₀) := fun u ↦
    (hgrad_hasFDeriv u).differentiableAt
  let L_N : ℝ := ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
    ‖modeInsert n N k‖ * (galerkinWeight k)⁻¹ *
      (‖(2 * Real.pi * (k : ℝ)) • modeCoeff n N k‖ + L * (2 * N + 1 : ℝ))
  refine ⟨hdiff, L_N, Finset.sum_nonneg fun k _ ↦ by
      have hw : 0 ≤ (galerkinWeight k)⁻¹ := inv_nonneg.mpr (galerkinWeight_pos k).le
      positivity, fun u ↦ ?_⟩
  rw [(hgrad_hasFDeriv u).fderiv]
  calc
    ‖∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (modeInsert n N k).comp ((galerkinWeight k)⁻¹ •
          ((2 * Real.pi * (k : ℝ)) • modeCoeff n N k - fderiv ℝ (g k) u))‖
      ≤ ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          ‖(modeInsert n N k).comp ((galerkinWeight k)⁻¹ •
            ((2 * Real.pi * (k : ℝ)) • modeCoeff n N k - fderiv ℝ (g k) u))‖ :=
        norm_sum_le _ _
    _ ≤ L_N := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hw : 0 ≤ (galerkinWeight k)⁻¹ := inv_nonneg.mpr (galerkinWeight_pos k).le
        calc
          ‖(modeInsert n N k).comp ((galerkinWeight k)⁻¹ •
              ((2 * Real.pi * (k : ℝ)) • modeCoeff n N k - fderiv ℝ (g k) u))‖
            ≤ ‖modeInsert n N k‖ *
                ‖(galerkinWeight k)⁻¹ •
                  ((2 * Real.pi * (k : ℝ)) • modeCoeff n N k - fderiv ℝ (g k) u)‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ = ‖modeInsert n N k‖ *
                ((galerkinWeight k)⁻¹ *
                  ‖(2 * Real.pi * (k : ℝ)) • modeCoeff n N k - fderiv ℝ (g k) u‖) := by
              rw [norm_smul, Real.norm_of_nonneg hw]
          _ ≤ ‖modeInsert n N k‖ *
                ((galerkinWeight k)⁻¹ *
                  (‖(2 * Real.pi * (k : ℝ)) • modeCoeff n N k‖ + ‖fderiv ℝ (g k) u‖)) := by
              gcongr
              exact norm_sub_le _ _
          _ ≤ ‖modeInsert n N k‖ * (galerkinWeight k)⁻¹ *
                (‖(2 * Real.pi * (k : ℝ)) • modeCoeff n N k‖ + L * (2 * N + 1 : ℝ)) := by
              rw [← mul_assoc]
              gcongr
              exact hg_norm k u

end ActionAndGradient

end TauCeti
